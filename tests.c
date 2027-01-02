/*
 * OSCam self-tests (built via `make tests` / `cmake -DBUILD_TESTS=ON`)
 *
 * Guidelines for tests.c (keep this a single, fast, deterministic file):
 *  - Scope: unit & regression tests against existing public C APIs only.
 *    Never add `#ifdef BUILD_TESTS` hooks or un-static internals in production
 *    files just to test them.
 *  - Include: parsers/formatters/round-trips, security invariants (auth, CSRF,
 *    path safety, bounds), crypto/math/bit helpers, core primitives (locks,
 *    strings, buffers), and targeted regression cases for non-trivial bug fixes.
 *  - Exclude: full daemon/socket/hardware integration tests, timing/sleep or
 *    flaky tests, wall-clock benchmarks, trivial getters, redundant vectors
 *    hitting the same branch, and large embedded blobs.
 *  - Filesystem & threads (exceptions only):
 *    * Disk I/O only when the public API requires a path; use `mkdtemp()`, keep
 *      fixtures tiny, never rely on CWD/repo paths, and clean up + restore
 *      modified `cfg.*` globals on every exit path.
 *    * `pthread` only for concurrency primitives themselves; keep thread and
 *      iteration counts small, check deterministic atomic invariants only, and
 *      join only threads that were created.
 *    * Expensive opt-in checks (e.g. `OSCAM_TEST_SHA1_LARGE=1`) are rare
 *      exceptions and must stay skipped by default.
 *  - Hygiene: guard optional features with exact matching `#ifdef`s, leave zero
 *    leaks/UB/races under ASan/UBSan/TSan/Valgrind, compile cleanly under GCC
 *    and Clang, and report failures via `test_failf()` (never abort mid-suite).
 */
#include "globals.h"

#include "oscam-array.h"
#include "oscam-cache.h"
#include "oscam-chk.h"
#include "oscam-config.h"
#include "oscam-ecm.h"
#include "oscam-emm.h"
#include "oscam-emm-cache.h"
#include "oscam-lock.h"
#include "oscam-reader.h"
#include "oscam-string.h"
#include "oscam-work.h"
#include "oscam-conf-chk.h"
#include "oscam-conf-mk.h"
#include "cscrypt/md5.h"
#include "cscrypt/sha1.h"
#include "cscrypt/sha256.h"
#include "cscrypt/mdc2.h"
#include "cscrypt/aes.h"
#include "cscrypt/fast_aes.h"
#include "cscrypt/des.h"
#include "cscrypt/idea.h"
#include "cscrypt/rc6.h"
#include "cscrypt/bn.h"
#include "oscam-aes.h"
#include "oscam-net.h"
#ifdef MODULE_GBOX
#include "module-gbox.h"
#include "module-gbox-cards.h"
#include "module-gbox-helper.h"
#endif
#ifdef WITH_CARDREADER
#include "reader-common.h"
#include "csctapi/icc_async.h"
#include "readers.h"
#ifdef READER_VIACCESS
#include "csctapi/atr.h"
#endif
#endif
#ifdef WEBIF
#include "module-webif-lib.h"
#include "module-webif-tpl.h"
#endif
#ifdef CW_CYCLE_CHECK
#include "module-cw-cycle-check.h"
#endif

/* Feature availability mirroring config.sh's CONFIG_LIB_* rules */
#if defined(WITH_SSL) || defined(WITH_LIBCRYPTO) || defined(MODULE_CCCAM)
#define TEST_HAS_SHA1 1
#endif
#if defined(READER_NAGRA_MERLIN) || defined(WITH_SIGNING)
#define TEST_HAS_SHA256 1
#endif
#ifdef READER_NAGRA_MERLIN
#define TEST_HAS_MDC2 1
#define TEST_HAS_FAST_AES 1
#endif
#if defined(READER_DRE) || defined(MODULE_SCAM) || defined(READER_VIACCESS) || \
    defined(READER_NAGRA) || defined(READER_NAGRA_MERLIN) || \
    defined(READER_VIDEOGUARD) || defined(READER_CONAX) || defined(READER_TONGFANG)
#define TEST_HAS_DES 1
#endif
#if defined(MODULE_CCCAM) || defined(READER_NAGRA) || defined(READER_NAGRA_MERLIN) || defined(READER_SECA)
#define TEST_HAS_IDEA 1
#endif
#ifdef MODULE_CCCAM
#define TEST_HAS_RC6 1
#endif
#if defined(WITH_SSL) || defined(WITH_LIBCRYPTO) || defined(READER_CONAX) || \
    defined(READER_CRYPTOWORKS) || defined(READER_NAGRA) || defined(READER_NAGRA_MERLIN)
#define TEST_HAS_BIGNUM 1
#endif

/* ========================================================================= */
/*  Shared test runner & reporting helpers                                   */
/* ========================================================================= */

static bool suite_line_open = false;

static void __attribute__((format(printf, 1, 2))) test_failf(const char *fmt, ...)
{
	va_list ap;
	if(suite_line_open)
	{
		printf("[FAIL]\n");
		suite_line_open = false;
	}
	printf("  FAIL: ");
	va_start(ap, fmt);
	vprintf(fmt, ap);
	va_end(ap);
	printf("\n");
	fflush(stdout);
}

static int run_suite(const char *name, int (*fn)(void))
{
	printf("%-42s ", name);
	fflush(stdout);
	suite_line_open = true;
	int failures = fn();
	if(suite_line_open)
	{
		printf("%s\n", failures ? "[FAIL]" : "[OK]");
		suite_line_open = false;
	}
	else if(failures)
	{
		printf("  -> %d failure(s)\n", failures);
	}
	fflush(stdout);
	return failures;
}

static int hex_nibble(char c)
{
	if(c >= '0' && c <= '9') { return c - '0'; }
	if(c >= 'a' && c <= 'f') { return c - 'a' + 10; }
	if(c >= 'A' && c <= 'F') { return c - 'A' + 10; }
	return -1;
}

static int hex_decode(const char *hex, uint8_t *buf, size_t buf_sz)
{
	size_t n = 0;
	while(*hex)
	{
		int hi = hex_nibble(*hex++);
		if(hi < 0) { return -1; }
		int lo = hex_nibble(*hex++);
		if(lo < 0) { return -1; }
		if(n >= buf_sz) { return -1; }
		buf[n++] = (uint8_t)((hi << 4) | lo);
	}
	return (int)n;
}

static void hex_encode(const uint8_t *buf, size_t len, char *out)
{
	static const char digits[] = "0123456789abcdef";
	size_t i;
	for(i = 0; i < len; i++)
	{
		out[i * 2 + 0] = digits[(buf[i] >> 4) & 0xF];
		out[i * 2 + 1] = digits[(buf[i] >> 0) & 0xF];
	}
	out[len * 2] = '\0';
}

static bool hex_equal(const uint8_t *bin, size_t bin_len, const char *hex)
{
	char enc[2 * 256 + 1];
	if(bin_len > 256) { return false; }
	hex_encode(bin, bin_len, enc);
	return strcasecmp(enc, hex) == 0;
}

static void report_mismatch(const char *suite, const char *name,
							const uint8_t *got, size_t got_len,
							const char *expected_hex)
{
	char gothex[2 * 256 + 1];
	if(got_len > 256) { got_len = 256; }
	hex_encode(got, got_len, gothex);
	test_failf("%s [%s]: got %s, expected %s", suite, name, gothex, expected_hex);
}

/* ========================================================================= */
/*  Config parsers, formatters & core utilities                              */
/* ========================================================================= */

struct test_vec
{
	const char *in;  /* Input data */
	const char *out; /* Expected output data (NULL means expect in == out) */
};

typedef void  (CHK_FN)     (char *, void *);
typedef char *(MK_T_FN)    (void *);
typedef void  (CLEAR_FN)   (void *);
typedef bool  (CLONE_FN)   (void *, void *);
typedef bool  (HAS_DATA_FN)(void *);

struct test_type
{
	const char            *desc;
	void                  *data;
	void                  *data_c;
	size_t                 data_sz;
	CHK_FN                *chk_fn;
	MK_T_FN               *mk_t_fn;
	CLEAR_FN              *clear_fn;
	CLONE_FN              *clone_fn;
	HAS_DATA_FN           *has_data_fn;
	const struct test_vec *test_vec;
};

#define DEFINE_TEST_ADAPTERS(NAME, TYPE, NUM_FIELD) \
	static void chk_##NAME##_adapter(char *value, void *data)       { chk_##NAME(value, (TYPE *)data); } \
	static char *mk_t_##NAME##_adapter(void *data)                  { return mk_t_##NAME((TYPE *)data); } \
	static void clear_##NAME##_adapter(void *data)                  { NAME##_clear((TYPE *)data); } \
	static bool clone_##NAME##_adapter(void *src, void *dst)        { return NAME##_clone((TYPE *)src, (TYPE *)dst); } \
	static bool has_data_##NAME##_adapter(void *data)               { return ((TYPE *)data)->NUM_FIELD > 0; }

DEFINE_TEST_ADAPTERS(ecm_whitelist,     ECM_WHITELIST,     ewnum)
DEFINE_TEST_ADAPTERS(ecm_hdr_whitelist, ECM_HDR_WHITELIST, ehnum)
DEFINE_TEST_ADAPTERS(tuntab,            TUNTAB,            ttnum)
DEFINE_TEST_ADAPTERS(ftab,              FTAB,              nfilts)
DEFINE_TEST_ADAPTERS(caidvaluetab,      CAIDVALUETAB,      cvnum)
DEFINE_TEST_ADAPTERS(caidtab,           CAIDTAB,           ctnum)

static void chk_ftab_caid_adapter(char *value, void *data)   { chk_ftab_ex(value, (FTAB *)data, CHK_FTAB_ALLOW_CAID); }
static void chk_ftab_dcheck_adapter(char *value, void *data) { chk_ftab_ex(value, (FTAB *)data, CHK_FTAB_ALLOW_CAID | CHK_FTAB_COMMA_CAIDS); }

#undef DEFINE_TEST_ADAPTERS

static int run_parser_test(struct test_type *t)
{
	int failures = 0;

	memset(t->data, 0, t->data_sz);
	memset(t->data_c, 0, t->data_sz);
	const struct test_vec *vec = t->test_vec;
	while(vec->in)
	{
		char *input_setting = cs_strdup(vec->in);
		t->chk_fn(input_setting, t->data);
		bool clone_required = t->has_data_fn(t->data);
		bool clone_ok = t->clone_fn(t->data, t->data_c);
		bool clone_failed = clone_required && !clone_ok;
		char *generated;
		if(clone_ok)
		{
			t->clear_fn(t->data);
			generated = t->mk_t_fn(t->data_c);
		}
		else
		{
			generated = t->mk_t_fn(t->data);
			t->clear_fn(t->data);
		}

		const char *expected = vec->out ? vec->out : vec->in;
		if(clone_failed)
		{
			test_failf("%s clone failed for input \"%s\"", t->desc, vec->in);
			failures++;
		}
		if(strcmp(expected, generated) != 0)
		{
			test_failf("%s input \"%s\": got \"%s\", expected \"%s\"",
					   t->desc, vec->in, generated, expected);
			failures++;
		}
		free_mk_t(generated);
		free(input_setting);
		vec++;
	}
	t->clear_fn(t->data_c);
	return failures;
}

static int run_config_parser_tests(void)
{
	int failures = 0;

	ECM_WHITELIST ecm_whitelist, ecm_whitelist_c;
	struct test_type ecm_whitelist_test =
	{
		.desc        = "ecmwhitelist",
		.data        = &ecm_whitelist,
		.data_c      = &ecm_whitelist_c,
		.data_sz     = sizeof(ecm_whitelist),
		.chk_fn      = &chk_ecm_whitelist_adapter,
		.mk_t_fn     = &mk_t_ecm_whitelist_adapter,
		.clear_fn    = &clear_ecm_whitelist_adapter,
		.clone_fn    = &clone_ecm_whitelist_adapter,
		.has_data_fn = &has_data_ecm_whitelist_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "0500@043800:70,6E,6C,66,7A,61,67,75,5D,6B;0600@070800:11,22,33,44,55,66;0700:AA,BB,CC,DD,EE;01,02,03,04;0123@456789:01,02,03,04" },
			{ .in = "0500@043800:70,6E,6C,66,7A,61,67,75,5D,6B" },
			{ .in = "0500@043800:70,6E,6C,66" },
			{ .in = "0500@043800:70,6E,6C" },
			{ .in = "0500@043800:70" },
			{ .in = "0500:81,82,83;0600:91" },
			{ .in = "0500:81,82" },
			{ .in = "0500:81" },
			{ .in = "@123456:81" },
			{ .in = "@123456:81;@000789:AA,BB,CC" },
			{ .in = "81" },
			{ .in = "81,82,83" },
			{ .in = "81,82,83,84" },
			{ .in = "0500@043800:70;0600@070800:11;0123@456789:01,02" },
			{ .in = "" },
			{ .in = "0500:81,32;0600:aa,bb", .out = "0500:81,32;0600:AA,BB" },
			{ .in = "500:1,2;60@77:a,b,z,,", .out = "0500:01,02;0060@000077:0A,0B" },
			{ .in = "@ff:81;@bb:11,22",      .out = "@0000FF:81;@0000BB:11,22" },
			{ .in = "@:81",                  .out = "81" },
			{ .in = "81;zzs;;;;;ab",         .out = "81,AB" },
			{ .in = ":@",                    .out = "" },
			{ .in = ",:,@,",                 .out = "" },
			{ .in = "@:",                    .out = "" },
			{ .in = "@:,,",                  .out = "" },
			{ .in = "@:;;;",                 .out = "" },
			{ .in = ",",                     .out = "" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&ecm_whitelist_test);

	ECM_HDR_WHITELIST ecm_hdr_whitelist, ecm_hdr_whitelist_c;
	struct test_type ecm_hdr_whitelist_test =
	{
		.desc        = "ecmhdrwhitelist",
		.data        = &ecm_hdr_whitelist,
		.data_c      = &ecm_hdr_whitelist_c,
		.data_sz     = sizeof(ecm_hdr_whitelist),
		.chk_fn      = &chk_ecm_hdr_whitelist_adapter,
		.mk_t_fn     = &mk_t_ecm_hdr_whitelist_adapter,
		.clear_fn    = &clear_ecm_hdr_whitelist_adapter,
		.clone_fn    = &clone_ecm_hdr_whitelist_adapter,
		.has_data_fn = &has_data_ecm_hdr_whitelist_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "1830@123456:80308F078D,81308F078D;1702@007878:807090C7000000011010008712078400,817090C7000000011010008713078400" },
			{ .in = "1830:80308F078D,81308F078D;1702:807090C7000000011010008712078400,817090C7000000011010008713078400" },
			{ .in = "813061006A00075C00,803061006A00075C00" },
			{ .in = "813061006A00075C00" },
			{ .in = "1122334455667788991011121314151617182021222324252627282930", .out = "1122334455667788991011121314151617182021" },
			{ .in = "1122334455667788991011121314151617182021ABC", .out = "" },
			{ .in = "9999@999999:1122334455667788991011121314151617182021,2233334455667788991011121314151617182021;AAAA@BBBBBB:1122334455667788991011121314151617182021" },
			{ .in = "0500:81,82,83;0600:91" },
			{ .in = "0500:81,82" },
			{ .in = "0500:81" },
			{ .in = "@123456:81" },
			{ .in = "@123456:81;@000789:AA,BB,CC" },
			{ .in = "81" },
			{ .in = "81,82,83" },
			{ .in = "81,82,83,84" },
			{ .in = "0500@043800:70;0600@070800:11;0123@456789:01,02" },
			{ .in = "" },
			{ .in = "00,82,83" },
			{ .in = "0500:81,32;0600:aa,bb",                .out = "0500:81,32;0600:AA,BB" },
			{ .in = "@ff:81;@bb:11,22",                     .out = "@0000FF:81;@0000BB:11,22" },
			{ .in = "0500:,,,;0060@000077:,,;0700:,;0800",  .out = "0800" },
			{ .in = "@:81",                                 .out = "81" },
			{ .in = "81;zzs;;;;;ab",                        .out = "81,AB" },
			{ .in = "81,abc,ab",                            .out = "81,AB" },
			{ .in = "81,zz,ab",                             .out = "81,AB" },
			{ .in = "1830@123456:",                         .out = "" },
			{ .in = "500:1,2;60@77:a,b,z,,",                .out = "" },
			{ .in = ":@",                                   .out = "" },
			{ .in = ",:,@,",                                .out = "" },
			{ .in = "@:",                                   .out = "" },
			{ .in = "@:,,",                                 .out = "" },
			{ .in = "@:;;;",                                .out = "" },
			{ .in = ",",                                    .out = "" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&ecm_hdr_whitelist_test);

	TUNTAB tuntab, tuntab_c;
	struct test_type tuntab_test =
	{
		.desc        = "tuntab",
		.data        = &tuntab,
		.data_c      = &tuntab_c,
		.data_sz     = sizeof(tuntab),
		.chk_fn      = &chk_tuntab_adapter,
		.mk_t_fn     = &mk_t_tuntab_adapter,
		.clear_fn    = &clear_tuntab_adapter,
		.clone_fn    = &clone_tuntab_adapter,
		.has_data_fn = &has_data_tuntab_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "1833.007A:1702,1833.007B:1702,1833.007C:1702,1833.007E:1702,1833.007F:1702,1833.0080:1702,1833.0081:1702,1833.0082:1702,1833.0083:1702,1833.0084:1702" },
			{ .in = "1833.007A:1702,1833.007B:1702,1833.007C:1702,1833.007E:1702" },
			{ .in = "1833.007A:1702" },
			{ .in = "" },
			{ .in = "1833.007A" },
			{ .in = "1833:1702",      .out = "" },
			{ .in = "1833",           .out = "" },
			{ .in = "zzzz.yyyy:tttt", .out = "" },
			{ .in = "zzzz.yyyy",      .out = "" },
			{ .in = ",",              .out = "" },
			{ .in = ".:",             .out = "" },
			{ .in = ":.,",            .out = "" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&tuntab_test);

	FTAB ftab, ftab_c;
	struct test_type ftab_test =
	{
		.desc        = "ftab",
		.data        = &ftab,
		.data_c      = &ftab_c,
		.data_sz     = sizeof(ftab),
		.chk_fn      = &chk_ftab_adapter,
		.mk_t_fn     = &mk_t_ftab_adapter,
		.clear_fn    = &clear_ftab_adapter,
		.clone_fn    = &clone_ftab_adapter,
		.has_data_fn = &has_data_ftab_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "0100:123456,234567;0200:345678,456789" },
			{ .in = "183D:000000,005411" },
			{ .in = "183D:000000" },
			{ .in = "0100:000012" },
			{ .in = "0100:000012;0604:0000BA,000101,00010E,000141" },
			{ .in = "1234:234567;0010:345678,876543" },
			{ .in = "" },
			{ .in = "0200:eeee,tyut,1234", .out = "0200:00EEEE,001234" },
			{ .in = "0200:eeee,tyut",      .out = "0200:00EEEE" },
			{ .in = "1:0",                 .out = "0001:000000" },
			{ .in = "1:0,1,0",             .out = "0001:000000,000001,000000" },
			{ .in = "0:0",                 .out = "" },
			{ .in = "zzzz:",               .out = "" },
			{ .in = "yyyy:rrrr,qqqq",      .out = "" },
			{ .in = ",",                   .out = "" },
			{ .in = ",;,",                 .out = "" },
			{ .in = ";;;",                 .out = "" },
			{ .in = ".:",                  .out = "" },
			{ .in = ":.,",                 .out = "" },
			{ .in = ":;.,",                .out = "" },
			{ .in = ".:;,",                .out = "" },
			{ .in = "0500",                .out = "" },
			{ .in = "0500:023800;0100",    .out = "0500:023800" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&ftab_test);

	struct test_type ftab_caid_test =
	{
		.desc        = "ftab_caid",
		.data        = &ftab,
		.data_c      = &ftab_c,
		.data_sz     = sizeof(ftab),
		.chk_fn      = &chk_ftab_caid_adapter,
		.mk_t_fn     = &mk_t_ftab_adapter,
		.clear_fn    = &clear_ftab_adapter,
		.clone_fn    = &clone_ftab_adapter,
		.has_data_fn = &has_data_ftab_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "0500" },
			{ .in = "0500;0100" },
			{ .in = "09",                          .out = "0009" },
			{ .in = "1234:234567;89;10:345678",    .out = "1234:234567;0089;0010:345678" },
			{ .in = "0500:023800;0100" },
			{ .in = "0500:",                       .out = "" },
			{ .in = "0500:zz",                     .out = "" },
			{ .in = "0500:,,",                     .out = "" },
			{ .in = "10500",                       .out = "" },
			{ .in = "0500,0100",                   .out = "" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&ftab_caid_test);

	struct test_type ftab_dcheck_test =
	{
		.desc        = "ftab_double_check",
		.data        = &ftab,
		.data_c      = &ftab_c,
		.data_sz     = sizeof(ftab),
		.chk_fn      = &chk_ftab_dcheck_adapter,
		.mk_t_fn     = &mk_t_ftab_adapter,
		.clear_fn    = &clear_ftab_adapter,
		.clone_fn    = &clone_ftab_adapter,
		.has_data_fn = &has_data_ftab_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "0100,0500",                   .out = "0100;0500" },
			{ .in = "0500:023800;0100,09",         .out = "0500:023800;0100;0009" },
			{ .in = "0100;0500" },
			{ .in = "0500:;0500:zz;0500:,,;10500", .out = "" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&ftab_dcheck_test);

	CAIDVALUETAB caidvaluetab, caidvaluetab_c;
	struct test_type caidvaluetab_test =
	{
		.desc        = "caidvaluetab",
		.data        = &caidvaluetab,
		.data_c      = &caidvaluetab_c,
		.data_sz     = sizeof(caidvaluetab),
		.chk_fn      = &chk_caidvaluetab_adapter,
		.mk_t_fn     = &mk_t_caidvaluetab_adapter,
		.clear_fn    = &clear_caidvaluetab_adapter,
		.clone_fn    = &clone_caidvaluetab_adapter,
		.has_data_fn = &has_data_caidvaluetab_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "0100:4,0200:3,0300:2,0400:1" },
			{ .in = "0100:4,02:3,03:2,04:1,0500:9999" },
			{ .in = "0100:4" },
			{ .in = "01:4" },
			{ .in = "" },
			{ .in = "0500:10000",          .out = "" },
			{ .in = "0200:eeee,tyut,1234", .out = "0200:0" },
			{ .in = "0200:eeee,tyut",      .out = "0200:0" },
			{ .in = "1:0",                 .out = "01:0" },
			{ .in = "1:0,1,0",             .out = "01:0" },
			{ .in = "0:0",                 .out = "" },
			{ .in = "zzzz:",               .out = "" },
			{ .in = "yyyy:rrrr,qqqq",      .out = "" },
			{ .in = ",",                   .out = "" },
			{ .in = ",:,",                 .out = "" },
			{ .in = ";:;",                 .out = "" },
			{ .in = ".:",                  .out = "" },
			{ .in = ":.,",                 .out = "" },
			{ .in = ":;.,",                .out = "" },
			{ .in = ".:;,",                .out = "" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&caidvaluetab_test);

	CAIDTAB caidtab, caidtab_c;
	struct test_type caidtab_test =
	{
		.desc        = "caidtab",
		.data        = &caidtab,
		.data_c      = &caidtab_c,
		.data_sz     = sizeof(caidtab),
		.chk_fn      = &chk_caidtab_adapter,
		.mk_t_fn     = &mk_t_caidtab_adapter,
		.clear_fn    = &clear_caidtab_adapter,
		.clone_fn    = &clone_caidtab_adapter,
		.has_data_fn = &has_data_caidtab_adapter,
		.test_vec    = (const struct test_vec[])
		{
			{ .in = "0200&FFEE:0300" },
			{ .in = "0200&FF00:0300,0400&00FF:0500" },
			{ .in = "0200&FF00:0300,0400,0500:0600,0600&FF0F:1234" },
			{ .in = "0400&FF00:0500,0600" },
			{ .in = "0702,0722" },
			{ .in = "0702&FFDF" },
			{ .in = "0100" },
			{ .in = "01" },
			{ .in = "" },
			{ .in = "0500:10000",          .out = "0500" },
			{ .in = "1000&5FFFF5:0600",    .out = "1000&FFF5:0600" },
			{ .in = "10000:10000",         .out = "" },
			{ .in = "rrrr&zzzz:mmmm",      .out = "" },
			{ .in = "0:0",                 .out = "" },
			{ .in = "zzzz:",               .out = "" },
			{ .in = "yyyy:rrrr,qqqq",      .out = "" },
			{ .in = ",",                   .out = "" },
			{ .in = ",:,",                 .out = "" },
			{ .in = "&:&",                 .out = "" },
			{ .in = ".:",                  .out = "" },
			{ .in = ":.,",                 .out = "" },
			{ .in = ":&.,",                .out = "" },
			{ .in = ".:&,",                .out = "" },
			{ .in = NULL },
		},
	};
	failures += run_parser_test(&caidtab_test);

	/* End-to-end config callback, serialization/re-parse, and runtime matching */
	{
		struct s_reader rdr;
		ECM_REQUEST er;
		char tok_fb[] = "fallback_percaid", tok_id[] = "ident", sec[] = "global";
		char val_fb[] = "0500:023800;0100;09", val_dc[] = "0100,09", val_plain1[] = "0500", val_plain2[] = "0500";
		char *ser, *rep;

		memset(&rdr, 0, sizeof(rdr));
		memset(&er, 0, sizeof(er));

		chk_reader(tok_fb, val_fb, &rdr);
		ser = mk_t_ftab(&rdr.fallback_percaid);
		if(strcmp(ser, "0500:023800;0100;0009") != 0)
		{
			test_failf("fallback_percaid serialized as \"%s\"", ser);
			failures++;
		}
		rep = cs_strdup(ser);
		free_mk_t(ser);
		chk_reader(tok_fb, rep, &rdr);
		free(rep);

		er.caid = 0x0500; er.prid = 0x023800;
		if(!chk_is_fixed_fallback(&rdr, &er)) { test_failf("fallback_percaid missed 0500:023800"); failures++; }
		er.caid = 0x0500; er.prid = 0x030B00;
		if(chk_is_fixed_fallback(&rdr, &er))  { test_failf("fallback_percaid broadened 0500:023800"); failures++; }
		er.caid = 0x0100; er.prid = 0x000068;
		if(!chk_is_fixed_fallback(&rdr, &er)) { test_failf("fallback_percaid missed CAID-only 0100"); failures++; }
		er.caid = 0x098C; er.prid = 0x000000;
		if(!chk_is_fixed_fallback(&rdr, &er)) { test_failf("fallback_percaid missed wildcard 09"); failures++; }
		er.caid = 0x1830; er.prid = 0x000000;
		if(chk_is_fixed_fallback(&rdr, &er))  { test_failf("fallback_percaid matched unrelated 1830"); failures++; }

		chk_reader(tok_id, val_plain1, &rdr);
		if(rdr.ftab.nfilts != 0)
		{
			test_failf("strict reader ident unexpectedly accepted plain CAID");
			failures++;
		}
		ftab_clear(&rdr.fallback_percaid);
		ftab_clear(&rdr.ftab);

		config_set(sec, "double_check_caid", val_dc);
		ser = mk_t_ftab(&cfg.double_check_caid);
		if(strcmp(ser, "0100;0009") != 0)
		{
			test_failf("double_check_caid serialized as \"%s\"", ser);
			failures++;
		}
		rep = cs_strdup(ser);
		free_mk_t(ser);
		config_set(sec, "double_check_caid", rep);
		free(rep);

		er.caid = 0x0100; er.prid = 0x000068;
		if(!is_double_check_caid(&er, &cfg.double_check_caid)) { test_failf("is_double_check_caid missed 0100"); failures++; }
		er.caid = 0x098C; er.prid = 0x000000;
		if(!is_double_check_caid(&er, &cfg.double_check_caid)) { test_failf("is_double_check_caid missed wildcard 09"); failures++; }
		er.caid = 0x1830; er.prid = 0x000000;
		if(is_double_check_caid(&er, &cfg.double_check_caid))  { test_failf("is_double_check_caid matched unrelated 1830"); failures++; }

		config_set(sec, "disablecrccws_only_for", val_plain2);
		if(cfg.disablecrccws_only_for.nfilts != 0)
		{
			test_failf("strict disablecrccws_only_for unexpectedly accepted plain CAID");
			failures++;
		}
		ftab_clear(&cfg.double_check_caid);
		ftab_clear(&cfg.disablecrccws_only_for);
	}

	return failures;
}

static int run_mk_t_tests(void)
{
	int failures = 0;
	struct s_auth acc;
	char *s;

	memset(&acc, 0, sizeof(acc));
	s = mk_t_allowedtimeframe(&acc);
	if(strcmp(s, "") != 0)
	{
		test_failf("unset allowedtimeframe returned \"%s\"", s);
		failures++;
	}
	free_mk_t(s);

	/* Set flag with empty bitmap must also free and return "" */
	acc.allowedtimeframe_set = 1;
	s = mk_t_allowedtimeframe(&acc);
	if(strcmp(s, "") != 0)
	{
		test_failf("empty-bitmap allowedtimeframe returned \"%s\"", s);
		failures++;
	}
	free_mk_t(s);

	/* Unknown high bit in allowedprotocols must not leak an empty buffer */
	acc.allowedprotocols = (1 << 14);
	s = mk_t_allowedprotocols(&acc);
	if(strcmp(s, "") != 0)
	{
		test_failf("unknown-bit allowedprotocols returned \"%s\"", s);
		failures++;
	}
	free_mk_t(s);

	return failures;
}

static int run_b2i_tests(void)
{
	int failures = 0;
	const uint8_t hi[] = { 0x93, 0xAB, 0xCD, 0xEF };
	const uint8_t ff[] = { 0xFF, 0xFF, 0xFF, 0xFF };

	if(b2i(4, NULL) != 0)            { test_failf("b2i(4, NULL) != 0"); failures++; }
	if(b2i(1, hi) != 0x93U)          { test_failf("b2i(1, hi) mismatch"); failures++; }
	if(b2i(2, hi) != 0x93ABU)        { test_failf("b2i(2, hi) mismatch"); failures++; }
	if(b2i(3, hi) != 0x93ABCDU)      { test_failf("b2i(3, hi) mismatch"); failures++; }
	if(b2i(4, hi) != 0x93ABCDEFU)    { test_failf("b2i(4, hi) mismatch"); failures++; }
	if(b2i(4, ff) != 0xFFFFFFFFU)    { test_failf("b2i(4, ff) mismatch"); failures++; }

	return failures;
}

static int run_hexdump_tests(void)
{
	static const uint8_t data[] = { 0x00, 0x0A, 0xA0, 0xEF };
	static const struct {
		int32_t m, n, len;
		const char *expected;
	} cases[] = {
		{ 0, 4,  9, "000AA0EF" },     /* unspaced, exact fit, uppercase + leading zeros */
		{ 0, 4,  8, "000AA0" },       /* unspaced, truncated */
		{ 0, 4,  3, "" },             /* unspaced, conservative truncation to empty */
		{ 0, 4,  1, "" },             /* unspaced, 1-byte buffer */
		{ 0, 0,  8, "" },             /* unspaced, empty input */
		{ 1, 4, 13, "00 0A A0 EF " }, /* spaced with trailing space, exact fit */
		{ 2, 2,  7, "00 0A " },       /* non-1 truthy m, exact fit */
		{ 1, 4, 12, "00 0A A0 " },    /* spaced, truncated */
		{ 1, 4,  5, "" },             /* spaced, conservative truncation to empty */
		{ 1, 0,  1, "" },             /* spaced, empty input */
	};
	int failures = 0;
	char out[32], expect[32];
	size_t i;

	for(i = 0; i < ARRAY_SIZE(cases); i++)
	{
		size_t exp_len = strlen(cases[i].expected);
		memset(out, 0x55, sizeof(out));
		memset(expect, 0x55, sizeof(expect));
		memcpy(expect, cases[i].expected, exp_len + 1);
		if(cs_hexdump(cases[i].m, data, cases[i].n, out, cases[i].len) != out ||
		   memcmp(out, expect, sizeof(out)) != 0)
		{
			test_failf("cs_hexdump(m=%d, n=%d, len=%d) mismatch (expected \"%s\")",
				(int)cases[i].m, (int)cases[i].n, (int)cases[i].len, cases[i].expected);
			failures++;
		}
	}

	if(cs_hexdump(0, NULL, 4, out, sizeof(out)) != NULL ||
	   cs_hexdump(0, data, 4, NULL, sizeof(out)) != NULL)
	{
		test_failf("cs_hexdump() must return NULL for NULL buf or target");
		failures++;
	}

	{
		char dst[1] = "";
		char src[] = "";
		if(!cs_strncat(dst, src, sizeof(dst)) || dst[0] != '\0')
		{
			test_failf("cs_strncat(\"\", \"\", 1) must succeed and preserve NUL terminator");
			failures++;
		}
	}

	return failures;
}

static int run_b64decode_tests(void)
{
	static const struct {
		const char *in;
		const char *expected;
	} cases[] = {
		{ "YQ==",                 "a" },               /* == padding */
		{ "YWI=",                 "ab" },              /* = padding */
		{ "YWJjLmV4YW1wbGUub3Jn", "abc.example.org" }, /* unpadded multiple of 4 */
	};
	int failures = 0;
	size_t i;

	for(i = 0; i < ARRAY_SIZE(cases); i++)
	{
		char buf[32];
		int32_t len;

		snprintf(buf, sizeof(buf), "%s", cases[i].in);
		len = b64decode((uint8_t *)buf);
		if(len != (int32_t)strlen(cases[i].expected) || strcmp(buf, cases[i].expected) != 0)
		{
			test_failf("b64decode(\"%s\"): got len=%d \"%s\", expected len=%zu \"%s\"",
				cases[i].in, (int)len, buf, strlen(cases[i].expected), cases[i].expected);
			failures++;
		}
	}

	if(b64decode(NULL) != 0)
	{
		test_failf("b64decode(NULL) must return 0");
		failures++;
	}

	return failures;
}

static int run_trim_tests(void)
{
	static const struct {
		const char *in;
		const char *expected;
	} cases[] = {
		{ "\tnice = 5\n",  "nice = 5" },
		{ "\t [reader]",   "[reader]" },
		{ "\r\nabc\r\n",   "abc" },
		{ "\nabc",         "abc" },
		{ "\t a b\tc \t",  "a b\tc" },
	};
	int failures = 0;
	size_t i;

	for(i = 0; i < ARRAY_SIZE(cases); i++)
	{
		char buf[32];
		char *res;

		snprintf(buf, sizeof(buf), "%s", cases[i].in);
		res = trim(buf);
		if(res != buf || strcmp(res, cases[i].expected) != 0)
		{
			test_failf("trim() case %zu: got \"%s\", expected \"%s\"",
				i, res, cases[i].expected);
			failures++;
		}
	}

	return failures;
}

static int run_random_bytes_tests(void)
{
	int failures = 0;
	static const uint32_t test_lens[] = { 1, 7, 8, 16, 32, 64, 255, 256, 257, 600 };
	uint8_t fill_a5[32];
	uint8_t a[32], b[32];
	size_t idx;

	memset(fill_a5, 0xA5, sizeof(fill_a5));

	/* NULL / zero-length boundary guards */
	get_random_bytes(NULL, 0);
	get_random_bytes(NULL, 16);
	if(get_secure_random_bytes(NULL, 0) || get_secure_random_bytes(NULL, 16))
	{
		test_failf("get_secure_random_bytes(NULL, ...) unexpectedly succeeded");
		failures++;
	}
	memset(a, 0xA5, sizeof(a));
	get_random_bytes(a, 0);
	if(!get_secure_random_bytes(a, 0) || memcmp(a, fill_a5, sizeof(a)) != 0)
	{
		test_failf("zero-length random call failed or modified buffer");
		failures++;
	}

	/* Works before and after get_random_bytes_init() */
	memset(a, 0xA5, sizeof(a));
	memset(b, 0xA5, sizeof(b));
	if(!get_secure_random_bytes(a, sizeof(a)))
	{
		test_failf("get_secure_random_bytes failed before init");
		failures++;
	}
	get_random_bytes_init();
	get_random_bytes(b, sizeof(b));
	if(memcmp(a, fill_a5, sizeof(a)) == 0 || memcmp(b, fill_a5, sizeof(b)) == 0)
	{
		test_failf("random output left buffer unchanged");
		failures++;
	}
	if(memcmp(a, b, sizeof(a)) == 0)
	{
		test_failf("consecutive 32-byte random outputs were identical");
		failures++;
	}

	/* Sentinel bounds across chunk boundaries (including > 256 bytes) */
	for(idx = 0; idx < ARRAY_SIZE(test_lens); idx++)
	{
		uint32_t len = test_lens[idx];
		uint8_t guarded[1 + 600 + 1];
		memset(guarded, 0xA5, sizeof(guarded));
		if(!get_secure_random_bytes(guarded + 1, len))
		{
			test_failf("get_secure_random_bytes(len=%u) failed", len);
			failures++;
			continue;
		}
		if(guarded[0] != 0xA5 || guarded[1 + len] != 0xA5)
		{
			test_failf("get_secure_random_bytes(len=%u) overwrote sentinel byte", len);
			failures++;
		}
		if(len >= 32 && (memcmp(guarded + 1, fill_a5, 32) == 0
			|| memcmp(guarded + 1 + len - 32, fill_a5, 32) == 0))
		{
			test_failf("get_secure_random_bytes(len=%u) left head or tail unchanged", len);
			failures++;
		}
		memset(guarded, 0x5A, sizeof(guarded));
		get_random_bytes(guarded + 1, len);
		if(guarded[0] != 0x5A || guarded[1 + len] != 0x5A)
		{
			test_failf("get_random_bytes(len=%u) overwrote sentinel byte", len);
			failures++;
		}
	}

	return failures;
}

#ifdef CW_CYCLE_CHECK
extern CS_MUTEX_LOCK cwcycle_lock;

static uint8_t test_checkcwcycle(struct s_client *cl, ECM_REQUEST *er, struct s_reader *rdr,
								 uint8_t *cw, int8_t rc, uint8_t cycletime_fr, uint8_t next_cw_cycle_fr)
{
#ifdef CS_CACHEEX_AIO
	return checkcwcycle(cl, er, rdr, cw, rc, cycletime_fr, next_cw_cycle_fr, 0);
#else
	return checkcwcycle(cl, er, rdr, cw, rc, cycletime_fr, next_cw_cycle_fr);
#endif
}

static int run_cwcycle_tests(void)
{
	int failures = 0;

	CAIDTAB saved_caidtab = cfg.cwcycle_check_caidtab;
	int8_t saved_enable = cfg.cwcycle_check_enable;
	int8_t saved_onbad = cfg.onbadcycle;
	int8_t saved_dropold = cfg.cwcycle_dropold;
	int32_t saved_maxlist = cfg.maxcyclelist;
	int32_t saved_keeptime = cfg.keepcycletime;
	int8_t saved_sensitive = cfg.cwcycle_sensitive;
	int8_t saved_usecwcfromce = cfg.cwcycle_usecwcfromce;
	uint32_t saved_ctimeout = cfg.ctimeout;
	uint32_t saved_ftimeout = cfg.ftimeout;

	cs_lock_create(__func__, &cwcycle_lock, "cwcycle_lock", 5000);

	char caids[] = "0D98";
	memset(&cfg.cwcycle_check_caidtab, 0, sizeof(cfg.cwcycle_check_caidtab));
	chk_caidtab(caids, &cfg.cwcycle_check_caidtab);
	cfg.cwcycle_check_enable = 1;
	cfg.onbadcycle = 1;
	cfg.cwcycle_dropold = 1;
	cfg.maxcyclelist = 500;
	cfg.keepcycletime = 15;
	cfg.cwcycle_sensitive = 4;
	cfg.ctimeout = CS_CLIENT_TIMEOUT;
	cfg.ftimeout = CS_CLIENT_TIMEOUT / 2;

	uint8_t cw1[16] = {
		0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
		0x99, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF, 0x12
	};
	uint8_t cw2_same_cw0[16] = {
		0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
		0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87, 0x98
	};
	time_t base_t = time(NULL) - 120;

	/* 1. New entry with cwcycle_usecwcfromce=0 and CacheEX cycle hints -> cwc LEARN, no OK count */
	{
		struct s_auth acc;
		struct s_client cl;
		ECM_REQUEST er;
		memset(&acc, 0, sizeof(acc));
		memset(&cl, 0, sizeof(cl));
		memset(&er, 0, sizeof(er));
		snprintf(acc.usr, sizeof(acc.usr), "cwc_test_user");
		cl.typ = 'c';
		cl.account = &acc;

		er.caid = 0x0D98;
		er.prid = 0x000004;
		er.srvid = 0x1331;
		er.ecm[0] = 0x80;
		er.ecmlen = 0x80;
		er.ecmd5[0] = 0x01;
		er.tps.time = base_t;

		cfg.cwcycle_usecwcfromce = 0;
		uint8_t ok = test_checkcwcycle(&cl, &er, NULL, cw1, E_FOUND, 10, 0);
		if(!ok || strcmp(er.cwc_msg_log, "cwc LEARN") != 0
			|| cl.cwcycledok != 0 || cl.cwcycledchecked != 0
			|| acc.cwcycledok != 0 || acc.cwcycledchecked != 0)
		{
			test_failf("new entry cwcycle_usecwcfromce=0: ok=%u log='%s' cl=%d/%d acc=%d/%d",
					   ok, er.cwc_msg_log, cl.cwcycledok, cl.cwcycledchecked,
					   acc.cwcycledok, acc.cwcycledchecked);
			failures++;
		}
	}

	/* 2. New entry with cwcycle_usecwcfromce=1 and CacheEX cycle hints -> cwc OK(CE), Stage 3 active */
	{
		struct s_auth acc;
		struct s_client cl;
		ECM_REQUEST er;
		memset(&acc, 0, sizeof(acc));
		memset(&cl, 0, sizeof(cl));
		memset(&er, 0, sizeof(er));
		snprintf(acc.usr, sizeof(acc.usr), "cwc_test_user");
		cl.typ = 'c';
		cl.account = &acc;

		er.caid = 0x0D98;
		er.prid = 0x000004;
		er.srvid = 0x1332;
		er.ecm[0] = 0x80;
		er.ecmlen = 0x80;
		er.ecmd5[0] = 0x02;
		er.tps.time = base_t;

		cfg.cwcycle_usecwcfromce = 1;
		uint8_t ok = test_checkcwcycle(&cl, &er, NULL, cw1, E_FOUND, 10, 0);
		if(!ok || strcmp(er.cwc_msg_log, "cwc OK(CE)") != 0
			|| cl.cwcycledok != 1 || cl.cwcycledchecked != 1
			|| acc.cwcycledok != 1 || acc.cwcycledchecked != 1)
		{
			test_failf("new entry cwcycle_usecwcfromce=1: ok=%u log='%s' cl=%d/%d acc=%d/%d",
					   ok, er.cwc_msg_log, cl.cwcycledok, cl.cwcycledchecked,
					   acc.cwcycledok, acc.cwcycledchecked);
			failures++;
		}

		/* Subsequent CW matching CW0 (nextcyclecw=0) verifies Stage 3 was activated */
		er.ecmd5[0] = 0x03;
		er.tps.time = base_t + 10;
		er.cwc_msg_log[0] = '\0';
		cfg.cwcycle_usecwcfromce = 0;
		ok = test_checkcwcycle(&cl, &er, NULL, cw2_same_cw0, E_FOUND, 0, 2);
		if(!ok || strcmp(er.cwc_msg_log, "cwc OK") != 0
			|| cl.cwcycledok != 2 || cl.cwcycledchecked != 2
			|| acc.cwcycledok != 2 || acc.cwcycledchecked != 2)
		{
			test_failf("stage 3 follow-up after CE seed: ok=%u log='%s' cl=%d/%d acc=%d/%d",
					   ok, er.cwc_msg_log, cl.cwcycledok, cl.cwcycledchecked,
					   acc.cwcycledok, acc.cwcycledchecked);
			failures++;
		}
	}

	cfg.keepcycletime = 0;
	cleanupcwcycle();
	caidtab_clear(&cfg.cwcycle_check_caidtab);
	cfg.cwcycle_check_caidtab = saved_caidtab;
	cfg.cwcycle_check_enable = saved_enable;
	cfg.onbadcycle = saved_onbad;
	cfg.cwcycle_dropold = saved_dropold;
	cfg.maxcyclelist = saved_maxlist;
	cfg.keepcycletime = saved_keeptime;
	cfg.cwcycle_sensitive = saved_sensitive;
	cfg.cwcycle_usecwcfromce = saved_usecwcfromce;
	cfg.ctimeout = saved_ctimeout;
	cfg.ftimeout = saved_ftimeout;
	cs_lock_destroy(__func__, &cwcycle_lock);

	return failures;
}
#endif /* CW_CYCLE_CHECK */

static int run_cache_tests(void)
{
	int failures = 0;

	int32_t saved_max_cache_time = cfg.max_cache_time;
#ifdef CW_CYCLE_CHECK
	int8_t saved_cwc_enable = cfg.cwcycle_check_enable;
#endif
#ifdef CS_CACHEEX
	struct s_client dummy_first_client;
	memset(&dummy_first_client, 0, sizeof(dummy_first_client));
	struct s_client *saved_first_client = first_client;
	struct s_reader *saved_first_active_reader = first_active_reader;
	cs_lock_create(__func__, &clientlist_lock, "clientlist_lock", 5000);
	cs_lock_create(__func__, &readerlist_lock, "readerlist_lock", 5000);
	first_client = &dummy_first_client;
	first_active_reader = NULL;
#endif
#ifdef CS_CACHEEX_AIO
	uint8_t saved_lg_only = cfg.cacheex_localgenerated_only;
	cfg.cacheex_localgenerated_only = 0;
#endif

	cfg.max_cache_time = 15;
#ifdef CW_CYCLE_CHECK
	cfg.cwcycle_check_enable = 0;
#endif

	init_cache();

	uint8_t cw[16] = {
		0x10, 0x20, 0x30, 0x60, 0x40, 0x50, 0x60, 0xF0,
		0x11, 0x22, 0x33, 0x66, 0x44, 0x55, 0x66, 0xFF
	};

	struct s_auth peer_acc;
	struct s_client peer, cl;
	ECM_REQUEST in, req;
	memset(&peer_acc, 0, sizeof(peer_acc));
	memset(&peer, 0, sizeof(peer));
	memset(&cl, 0, sizeof(cl));
	memset(&in, 0, sizeof(in));
	memset(&req, 0, sizeof(req));

	snprintf(peer_acc.usr, sizeof(peer_acc.usr), "cache_test_peer");
	peer.typ = 'c';
	peer.account = &peer_acc;
	peer.grp = 0x04;

	in.rc = E_CACHEEX;
	in.caid = 0x1830;
	in.prid = 0x003411;
	in.srvid = 0x0011;
	in.grp = 0x04;
	in.csp_hash = 0x12345678U;
	in.ecm[0] = 0x80;
	in.cacheex_src = &peer;
	memcpy(in.cw, cw, sizeof(cw));

	add_cache(&in);

	/* Lookup with distinct req metadata to ensure check_cache() copies cw metadata */
	req.caid = 0x1843;
	req.prid = 0x000000;
	req.srvid = 0x006F;
	req.csp_hash = 0x12345678U;
	req.ecm[0] = 0x80;
	cl.grp = 0x04;

	ECM_REQUEST *ecm = check_cache(&req, &cl);
	if(!ecm)
	{
		test_failf("check_cache() returned NULL for matching csp_hash/grp");
		failures++;
	}
	else
	{
		if(ecm->caid != 0x1830 || ecm->prid != 0x003411 || ecm->srvid != 0x0011)
		{
			test_failf("check_cache() metadata mismatch: got %04X:%06X:%04X, expected 1830:003411:0011",
					   ecm->caid, ecm->prid, ecm->srvid);
			failures++;
		}
		if(ecm->grp != 0x04 || ecm->cacheex_src != &peer || memcmp(ecm->cw, cw, sizeof(cw)) != 0)
		{
			test_failf("check_cache() payload/source mismatch (grp=%" PRIu64 " src=%p)",
					   (uint64_t)ecm->grp, (void *)ecm->cacheex_src);
			failures++;
		}
		NULLFREE(ecm);
	}

	/* Non-matching client group must not see cached entry */
	cl.grp = 0x08;
	ecm = check_cache(&req, &cl);
	if(ecm)
	{
		test_failf("check_cache() leaked entry to unrelated group");
		NULLFREE(ecm);
		failures++;
	}

	free_cache();

	cfg.max_cache_time = saved_max_cache_time;
#ifdef CW_CYCLE_CHECK
	cfg.cwcycle_check_enable = saved_cwc_enable;
#endif
#ifdef CS_CACHEEX_AIO
	cfg.cacheex_localgenerated_only = saved_lg_only;
#endif
#ifdef CS_CACHEEX
	first_client = saved_first_client;
	first_active_reader = saved_first_active_reader;
	cs_lock_destroy(__func__, &readerlist_lock);
	cs_lock_destroy(__func__, &clientlist_lock);
#endif
	return failures;
}

/* ========================================================================= */
/*  Concurrency primitives (CS_MUTEX_LOCK rwlock)                            */
/* ========================================================================= */

/* Atomic test counters and handoff flags with POSIX mutex fallback for old GCC. */
#if defined(__ATOMIC_SEQ_CST)
static int32_t test_shared_load(const int32_t *value)
{
	return __atomic_load_n(value, __ATOMIC_SEQ_CST);
}

static void test_shared_store(int32_t *value, int32_t new_value)
{
	__atomic_store_n(value, new_value, __ATOMIC_SEQ_CST);
}

static int32_t test_shared_add(int32_t *value, int32_t delta)
{
	return __atomic_add_fetch(value, delta, __ATOMIC_SEQ_CST);
}
#else
static pthread_mutex_t test_shared_state_mutex = PTHREAD_MUTEX_INITIALIZER;

static int32_t test_shared_load(const int32_t *value)
{
	int32_t result;
	SAFE_MUTEX_LOCK_NOLOG(&test_shared_state_mutex);
	result = *value;
	SAFE_MUTEX_UNLOCK_NOLOG(&test_shared_state_mutex);
	return result;
}

static void test_shared_store(int32_t *value, int32_t new_value)
{
	SAFE_MUTEX_LOCK_NOLOG(&test_shared_state_mutex);
	*value = new_value;
	SAFE_MUTEX_UNLOCK_NOLOG(&test_shared_state_mutex);
}

static int32_t test_shared_add(int32_t *value, int32_t delta)
{
	int32_t result;
	SAFE_MUTEX_LOCK_NOLOG(&test_shared_state_mutex);
	*value += delta;
	result = *value;
	SAFE_MUTEX_UNLOCK_NOLOG(&test_shared_state_mutex);
	return result;
}
#endif

struct rwlock_test_ctx
{
	CS_MUTEX_LOCK lock;
	int32_t active_readers;
	int32_t active_writers;
	int32_t violations;
	uint64_t shared_a;
	uint64_t shared_b;
};

static void *rwlock_test_reader(void *arg)
{
	struct rwlock_test_ctx *ctx = (struct rwlock_test_ctx *)arg;
	int32_t i;
	for(i = 0; i < 400; i++)
	{
		cs_readlock(__func__, &ctx->lock);
		test_shared_add(&ctx->active_readers, 1);
		if(test_shared_load(&ctx->active_writers) != 0)
			{ test_shared_add(&ctx->violations, 1); }
		if(ctx->shared_a != ctx->shared_b)
			{ test_shared_add(&ctx->violations, 1); }
		sched_yield();
		test_shared_add(&ctx->active_readers, -1);
		cs_readunlock(__func__, &ctx->lock);
	}
	return NULL;
}

static void *rwlock_test_writer(void *arg)
{
	struct rwlock_test_ctx *ctx = (struct rwlock_test_ctx *)arg;
	int32_t i;
	for(i = 0; i < 200; i++)
	{
		if(i & 1) { cs_writelock_nolog(__func__, &ctx->lock); }
		else      { cs_writelock(__func__, &ctx->lock); }

		int32_t w = test_shared_add(&ctx->active_writers, 1);
		int32_t r = test_shared_load(&ctx->active_readers);
		if(w != 1 || r != 0)
			{ test_shared_add(&ctx->violations, 1); }

		ctx->shared_a++;
		sched_yield();
		ctx->shared_b++;
		if(ctx->shared_a != ctx->shared_b)
			{ test_shared_add(&ctx->violations, 1); }

		test_shared_add(&ctx->active_writers, -1);
		if(i & 1) { cs_writeunlock_nolog(__func__, &ctx->lock); }
		else      { cs_writeunlock(__func__, &ctx->lock); }
	}
	return NULL;
}

static int run_rwlock_tests(void)
{
	int failures = 0;
	struct rwlock_test_ctx ctx;
	memset(&ctx, 0, sizeof(ctx));
	cs_lock_create(__func__, &ctx.lock, "test_rwlock", 5000);

	/* Try-lock semantics */
	if(cs_try_readlock(__func__, &ctx.lock) != 0)  { test_failf("try_readlock #1 failed"); failures++; }
	if(cs_try_readlock(__func__, &ctx.lock) != 0)  { test_failf("try_readlock #2 failed"); failures++; }
	if(cs_try_writelock(__func__, &ctx.lock) == 0) { test_failf("try_writelock succeeded with 2 readers"); failures++; }
	cs_readunlock(__func__, &ctx.lock);
	if(cs_try_writelock(__func__, &ctx.lock) == 0) { test_failf("try_writelock succeeded with 1 reader"); failures++; }
	cs_readunlock(__func__, &ctx.lock);

	if(cs_try_writelock(__func__, &ctx.lock) != 0) { test_failf("try_writelock failed when unlocked"); failures++; }
	if(cs_try_readlock(__func__, &ctx.lock) == 0)  { test_failf("try_readlock succeeded under writer"); failures++; }
	if(cs_try_writelock(__func__, &ctx.lock) == 0) { test_failf("nested try_writelock succeeded"); failures++; }
	cs_writeunlock(__func__, &ctx.lock);

	/* Bounded concurrent readers + writers invariant check */
	pthread_t readers[4], writers[4];
	bool reader_ok[4] = { false, false, false, false };
	bool writer_ok[4] = { false, false, false, false };
	uint64_t expected_writes = 0;
	int32_t i;

	for(i = 0; i < 4; i++)
	{
		if(pthread_create(&readers[i], NULL, rwlock_test_reader, &ctx) == 0)
			{ reader_ok[i] = true; }
		else
			{ test_failf("pthread_create reader %d failed", i); failures++; }

		if(pthread_create(&writers[i], NULL, rwlock_test_writer, &ctx) == 0)
			{ writer_ok[i] = true; expected_writes += 200; }
		else
			{ test_failf("pthread_create writer %d failed", i); failures++; }
	}
	for(i = 0; i < 4; i++)
	{
		if(reader_ok[i]) { pthread_join(readers[i], NULL); }
		if(writer_ok[i]) { pthread_join(writers[i], NULL); }
	}

	if(ctx.violations != 0 || ctx.shared_a != expected_writes || ctx.shared_b != expected_writes)
	{
		test_failf("violations=%d shared_a=%" PRIu64 " shared_b=%" PRIu64 " expected=%" PRIu64,
				   ctx.violations, ctx.shared_a, ctx.shared_b, expected_writes);
		failures++;
	}

	cs_lock_destroy(__func__, &ctx.lock);
	return failures;
}

struct reader_cleanup_test_ctx {
	struct s_reader rdr;
	struct s_client cl;
	int32_t teardown_finished;
	int32_t turn_order;
	int32_t *turn_counter;
	int32_t *abort_wait;
};

static void *reader_cleanup_test_worker(void *arg)
{
	struct reader_cleanup_test_ctx *ctx = (struct reader_cleanup_test_ctx *)arg;
	int i;
	if(ctx->turn_counter)
	{
		while(test_shared_load(ctx->turn_counter) < ctx->turn_order &&
		      !(ctx->abort_wait && test_shared_load(ctx->abort_wait)))
		{
			sched_yield();
		}
	}
	else
	{
		for(i = 0; i < 64; i++)
		{
			sched_yield();
		}
	}
	test_shared_store(&ctx->teardown_finished, 1);
	reader_cleanup_done(&ctx->rdr, &ctx->cl);
	if(ctx->turn_counter)
	{
		test_shared_add(ctx->turn_counter, 1);
	}
	return NULL;
}

static int run_reader_cleanup_sync_tests(void)
{
	int failures = 0;
	struct s_reader rdr;
	struct s_client cl1, cl2;
	memset(&rdr, 0, sizeof(rdr));
	memset(&cl1, 0, sizeof(cl1));
	memset(&cl2, 0, sizeof(cl2));

	/* 1. NULL and unregistered fast paths return true immediately */
	if(!reader_cleanup_wait(NULL, &cl1, 100) ||
	   !reader_cleanup_wait(&rdr, NULL, 100) ||
	   !reader_cleanup_wait(&rdr, &cl1, 100))
	{
		test_failf("NULL or unregistered reader_cleanup_wait returned false");
		failures++;
	}

	/* 2. Wrong client cannot release ownership; matching client releases it and clears rdr->client */
	if(!reader_cleanup_register(&rdr, &cl1) || rdr.client != &cl1)
	{
		test_failf("reader_cleanup_register(&rdr, &cl1) failed");
		failures++;
	}
	reader_cleanup_done(&rdr, &cl2);
	if(reader_cleanup_wait(&rdr, &cl1, 0) || rdr.client != &cl1)
	{
		test_failf("wrong client released reader cleanup ownership or cleared rdr->client");
		failures++;
	}
	reader_cleanup_done(&rdr, &cl1);
	if(!reader_cleanup_wait(&rdr, &cl1, 0) || rdr.client != NULL)
	{
		test_failf("completed reader cleanup still blocked or left dangling rdr->client");
		failures++;
	}

	/* 3. Re-registration after cleanup ignores late stale notifications without touching new rdr->client */
	if(!reader_cleanup_register(&rdr, &cl2) || rdr.client != &cl2)
	{
		test_failf("reader_cleanup_register(&rdr, &cl2) failed");
		failures++;
	}
	reader_cleanup_done(&rdr, &cl1);
	if(reader_cleanup_wait(&rdr, &cl2, 0) || rdr.client != &cl2)
	{
		test_failf("stale client notification cleared new owner or rdr->client");
		failures++;
	}
	reader_cleanup_done(&rdr, &cl2);
	if(!reader_cleanup_wait(&rdr, &cl2, 0) || rdr.client != NULL)
	{
		test_failf("new owner completion did not unblock waiter or clear rdr->client");
		failures++;
	}

	/* 4. Concurrent multi-reader handoff: waiter never returns before teardown completes */
	struct reader_cleanup_test_ctx ctx[4];
	pthread_t threads[4];
	bool thread_ok[4] = { false, false, false, false };
	int i;
	memset(ctx, 0, sizeof(ctx));
	for(i = 0; i < 4; i++)
	{
		if(!reader_cleanup_register(&ctx[i].rdr, &ctx[i].cl))
		{
			test_failf("reader_cleanup_register worker %d failed", i);
			failures++;
			continue;
		}
		if(pthread_create(&threads[i], NULL, reader_cleanup_test_worker, &ctx[i]) == 0)
		{
			thread_ok[i] = true;
		}
		else
		{
			reader_cleanup_done(&ctx[i].rdr, &ctx[i].cl);
			test_failf("pthread_create reader_cleanup worker %d failed", i);
			failures++;
		}
	}
	for(i = 0; i < 4; i++)
	{
		if(!thread_ok[i]) { continue; }
		bool ok = reader_cleanup_wait(&ctx[i].rdr, &ctx[i].cl, 2000);
		int32_t finished = test_shared_load(&ctx[i].teardown_finished);
		if(!ok || finished != 1 || ctx[i].rdr.client != NULL)
		{
			test_failf("worker %d handoff failed: wait=%d teardown_finished=%" PRId32 " client=%p",
				i, ok, finished, (void *)ctx[i].rdr.client);
			failures++;
		}
		pthread_join(threads[i], NULL);
	}

	/* 5. stop_cardreader(), retire_cardreader(), retiring blocks, and restart_cardreader_by_id() */
	{
		extern CS_MUTEX_LOCK system_lock;
		LLIST *saved_configured = configured_readers;
		struct s_reader *saved_active = first_active_reader;

		cs_lock_create(__func__, &system_lock, "test_system_lock", 5000);
		cs_lock_create(__func__, &readerlist_lock, "test_readerlist_lock", 5000);
		configured_readers = ll_create("test_configured_readers");
		first_active_reader = NULL;

		if(!configured_readers)
		{
			test_failf("ll_create(test_configured_readers) failed");
			failures++;
		}
		else
		{
			struct s_reader trdr;
			memset(&trdr, 0, sizeof(trdr));
			snprintf(trdr.label, sizeof(trdr.label), "sync-test-rdr");
			snprintf(trdr.device, sizeof(trdr.device), "127.0.0.1");
			trdr.enable = 1;
			trdr.active = 1;
			trdr.client = &cl1;
			first_active_reader = &trdr;
			ll_append(configured_readers, &trdr);

			/* Idle stop clears enable, active list, and client */
			if(!stop_cardreader(NULL) || !stop_cardreader(&trdr) ||
			   trdr.enable != 0 || trdr.active != 0 || trdr.client != NULL || first_active_reader != NULL)
			{
				test_failf("stop_cardreader(idle) failed: enable=%d active=%d client=%p",
					trdr.enable, trdr.active, (void *)trdr.client);
				failures++;
			}

			/* Async restart by unique cleanup_id skips 0, missing, disabled, and already-owned readers */
			uint64_t trdr_id = reader_cleanup_get_id(&trdr);
			if(!trdr_id || reader_cleanup_get_id(NULL) != 0 ||
			   reader_cleanup_get_id(&trdr) != trdr_id)
			{
				test_failf("reader_cleanup_get_id returned invalid or unstable id");
				failures++;
			}
			if(restart_cardreader_by_id(0) != 0 ||
			   restart_cardreader_by_id(UINT64_MAX) != 0 ||
			   restart_cardreader_by_id(trdr_id) != 0)
			{
				test_failf("restart_cardreader_by_id started missing or disabled reader");
				failures++;
			}

			/* Duplicate labels still resolve distinctly by cleanup_id */
			{
				struct s_reader dup_rdr;
				memset(&dup_rdr, 0, sizeof(dup_rdr));
				snprintf(dup_rdr.label, sizeof(dup_rdr.label), "sync-test-rdr");
				dup_rdr.enable = 1;
				dup_rdr.card_status = CARD_INSERTED;
				trdr.enable = 0;
				trdr.card_status = CARD_INSERTED;
				uint64_t dup_id = reader_cleanup_get_id(&dup_rdr);
				ll_append(configured_readers, &dup_rdr);
				if(!dup_id || dup_id == trdr_id)
				{
					test_failf("duplicate-label reader did not receive distinct cleanup_id");
					failures++;
				}
				/* device is empty so restart_cardreader_int resets state without spawning a thread */
				if(restart_cardreader_by_id(dup_id) != 0 ||
				   dup_rdr.card_status != UNKNOWN || trdr.card_status != CARD_INSERTED)
				{
					test_failf("restart_cardreader_by_id did not target exact duplicate-label reader: trdr=%d dup=%d",
						trdr.card_status, dup_rdr.card_status);
					failures++;
				}
				ll_remove(configured_readers, &dup_rdr);
				trdr.card_status = UNKNOWN;
			}

			trdr.enable = 1;
			if(!reader_cleanup_register(&trdr, &cl2) || restart_cardreader_by_id(trdr_id) != 0)
			{
				test_failf("restart_cardreader_by_id started reader with active owner");
				failures++;
			}
			reader_cleanup_done(&trdr, &cl2);

			/* Retiring state is mutually exclusive and blocks registration & concurrent restarts */
			if(!retire_cardreader(&trdr) || !reader_cleanup_is_retiring(&trdr))
			{
				test_failf("retire_cardreader(idle) failed or did not keep retiring set");
				failures++;
			}
			if(retire_cardreader(&trdr) || reader_cleanup_try_retire(&trdr))
			{
				test_failf("second retire_cardreader/try_retire succeeded while already retiring");
				failures++;
			}
			trdr.enable = 1;
			if(reader_cleanup_register(&trdr, &cl1) || trdr.client != NULL ||
			   restart_cardreader(&trdr, 0) != 0 ||
			   restart_cardreader(&trdr, 1) != 0 ||
			   restart_cardreader_by_id(trdr_id) != 0)
			{
				test_failf("retiring reader allowed registration or restart");
				failures++;
			}
			reader_cleanup_set_retiring(&trdr, false);
			if(!reader_cleanup_register(&trdr, &cl1))
			{
				test_failf("registration failed after clearing retiring state");
				failures++;
			}

			/* Deferred restart handoff: armed while owned -> late done() requests restart once */
			if(!reader_cleanup_try_retire(&trdr) ||
			   reader_cleanup_unretire_and_arm(&trdr, true, true) != false ||
			   reader_cleanup_is_retiring(&trdr))
			{
				test_failf("unretire_and_arm(owned, arm) unexpected state");
				failures++;
			}
			if(!reader_cleanup_done(&trdr, &cl1) || reader_cleanup_done(&trdr, &cl1))
			{
				test_failf("late reader_cleanup_done did not request deferred restart exactly once");
				failures++;
			}

			/* Unattempted enabled reader that lost ownership during retirement restarts immediately */
			if(!reader_cleanup_try_retire(&trdr) ||
			   reader_cleanup_unretire_and_arm(&trdr, true, false) != true ||
			   reader_cleanup_is_retiring(&trdr))
			{
				test_failf("unretire_and_arm(unowned, check_unowned) did not trigger immediate restart");
				failures++;
			}

			/* Unattempted enabled reader still owned during rollback stays running without arming deferred restart */
			if(!reader_cleanup_register(&trdr, &cl1) ||
			   !reader_cleanup_try_retire(&trdr) ||
			   reader_cleanup_unretire_and_arm(&trdr, true, false) != false ||
			   reader_cleanup_done(&trdr, &cl1) != false)
			{
				test_failf("unretire_and_arm(owned, !arm) unexpectedly armed deferred restart");
				failures++;
			}

			/* Temporary retirement + rollback preserves a previously armed deferred restart */
			if(!reader_cleanup_register(&trdr, &cl1) ||
			   reader_cleanup_unretire_and_arm(&trdr, true, true) != false ||
			   !reader_cleanup_try_retire(&trdr) ||
			   reader_cleanup_unretire_and_arm(&trdr, true, false) != false ||
			   reader_cleanup_done(&trdr, &cl1) != true)
			{
				test_failf("temporary retirement lost previously armed deferred restart on rollback");
				failures++;
			}

			/* Active retirement still suppresses deferred restart if cleanup completes while retiring */
			if(!reader_cleanup_register(&trdr, &cl1) ||
			   reader_cleanup_unretire_and_arm(&trdr, true, true) != false ||
			   !reader_cleanup_try_retire(&trdr) ||
			   reader_cleanup_done(&trdr, &cl1) != false)
			{
				test_failf("active retirement failed to suppress deferred restart");
				failures++;
			}
			reader_cleanup_set_retiring(&trdr, false);

			/* reader_cleanup_abort_init atomically removes from active list and releases ownership */
			if(!reader_cleanup_register(&trdr, &cl1))
			{
				test_failf("registration failed before abort_init test");
				failures++;
			}
			trdr.active = 1;
			first_active_reader = &trdr;
			reader_cleanup_abort_init(&trdr, &cl1);
			if(trdr.active != 0 || first_active_reader != NULL ||
			   trdr.client != NULL || !reader_cleanup_wait(&trdr, &cl1, 0))
			{
				test_failf("reader_cleanup_abort_init left stale active/client/owner state");
				failures++;
			}

			/* 5b. Batch wait: out-of-order concurrent completion under one shared deadline */
			{
				struct reader_cleanup_test_ctx bctx[4];
				struct s_reader *brdrs[4];
				struct s_client *bcls[4];
				bool bdone[4] = { false, false, false, false };
				pthread_t bthreads[4];
				bool bthread_ok[4] = { false, false, false, false };
				static const int32_t order[4] = { 3, 1, 2, 0 };
				int32_t turn = 0;
				int32_t abort_wait = 0;
				memset(bctx, 0, sizeof(bctx));

				for(i = 0; i < 4; i++)
				{
					bctx[i].turn_order = order[i];
					bctx[i].turn_counter = &turn;
					bctx[i].abort_wait = &abort_wait;
					brdrs[i] = &bctx[i].rdr;
					bcls[i] = &bctx[i].cl;
					if(!reader_cleanup_register(brdrs[i], bcls[i]))
					{
						test_shared_store(&abort_wait, 1);
						test_failf("batch register worker %d failed", i);
						failures++;
						continue;
					}
					if(pthread_create(&bthreads[i], NULL, reader_cleanup_test_worker, &bctx[i]) == 0)
					{
						bthread_ok[i] = true;
					}
					else
					{
						test_shared_store(&abort_wait, 1);
						reader_cleanup_done(brdrs[i], bcls[i]);
						test_failf("pthread_create batch worker %d failed", i);
						failures++;
					}
				}

				struct timespec bdeadline;
				reader_cleanup_deadline(&bdeadline, 2000);
				bool batch_ok = reader_cleanup_wait_batch(brdrs, bcls, bdone, 4, &bdeadline);
				if(!batch_ok)
				{
					test_shared_store(&abort_wait, 1);
					test_failf("reader_cleanup_wait_batch timed out on out-of-order workers");
					failures++;
				}
				for(i = 0; i < 4; i++)
				{
					if(!bthread_ok[i]) { continue; }
					int32_t finished = test_shared_load(&bctx[i].teardown_finished);
					if(!bdone[i] || finished != 1 || reader_cleanup_owner(brdrs[i]) != NULL || brdrs[i]->client != NULL)
					{
						test_failf("batch worker %d incomplete: done=%d finished=%" PRId32 " owner=%p",
							i, bdone[i], finished, (void *)reader_cleanup_owner(brdrs[i]));
						failures++;
					}
					pthread_join(bthreads[i], NULL);
				}

				/* Batch wait partial timeout + empty/NULL fast paths */
				struct timespec zero_dl;
				reader_cleanup_deadline(&zero_dl, 0);
				if(!reader_cleanup_wait_batch(NULL, NULL, NULL, 0, &zero_dl) ||
				   !reader_cleanup_wait_batch(brdrs, bcls, bdone, 0, &zero_dl))
				{
					test_failf("empty reader_cleanup_wait_batch returned false");
					failures++;
				}

				struct s_reader pr[3];
				struct s_client pc[3];
				struct s_reader *pr_ptrs[3] = { &pr[0], &pr[1], &pr[2] };
				struct s_client *pc_ptrs[3] = { &pc[0], &pc[1], &pc[2] };
				bool pdone[3] = { true, false, true };
				memset(pr, 0, sizeof(pr));
				memset(pc, 0, sizeof(pc));
				reader_cleanup_register(&pr[0], &pc[0]);
				reader_cleanup_register(&pr[1], &pc[1]);
				reader_cleanup_register(&pr[2], &pc[2]);
				reader_cleanup_done(&pr[1], &pc[1]);
				reader_cleanup_deadline(&zero_dl, 0);
				if(reader_cleanup_wait_batch(pr_ptrs, pc_ptrs, pdone, 3, &zero_dl) != false ||
				   pdone[0] != false || pdone[1] != true || pdone[2] != false)
				{
					test_failf("partial batch timeout state mismatch: done=[%d,%d,%d]",
						pdone[0], pdone[1], pdone[2]);
					failures++;
				}
				if(reader_cleanup_wait_until(&pr[0], &pc[0], &zero_dl) != false)
				{
					test_failf("reader_cleanup_wait_until returned true for owned reader");
					failures++;
				}
				reader_cleanup_done(&pr[0], &pc[0]);
				reader_cleanup_done(&pr[2], &pc[2]);
				if(!reader_cleanup_wait_until(&pr[0], &pc[0], &zero_dl))
				{
					test_failf("reader_cleanup_wait_until returned false after cleanup_done");
					failures++;
				}
			}

			/* 5c. Separated stop request, finish, self-stop rejection, and partial batch failure */
			{
				struct s_reader sr[3];
				struct s_client sc[3];
				struct s_client *out_owner = NULL;
				memset(sr, 0, sizeof(sr));
				memset(sc, 0, sizeof(sc));
				snprintf(sr[0].label, sizeof(sr[0].label), "batch-r0");
				snprintf(sr[1].label, sizeof(sr[1].label), "batch-r1");
				snprintf(sr[2].label, sizeof(sr[2].label), "batch-r2");

				/* Idle reader -> READER_STOP_DONE */
				sr[0].enable = 1;
				sr[0].active = 1;
				sr[0].tcp_connected = 1;
				sr[0].card_status = CARD_INSERTED;
				first_active_reader = &sr[0];
				if(request_stop_cardreader(&sr[0], &out_owner) != READER_STOP_DONE ||
				   out_owner != NULL || sr[0].enable != 0 || sr[0].active != 0 ||
				   sr[0].tcp_connected != 0 || sr[0].card_status != UNKNOWN ||
				   first_active_reader != NULL)
				{
					test_failf("request_stop_cardreader(idle) left stale state");
					failures++;
				}

				/* Already-exiting owner (unlinked client) -> READER_STOP_PENDING, finish deferred until done */
				sr[0].enable = 1;
				sr[0].active = 1;
				sr[0].tcp_connected = 1;
				sr[0].card_status = CARD_INSERTED;
				first_active_reader = &sr[0];
				if(!reader_cleanup_register(&sr[0], &sc[0]))
				{
					test_failf("register failed for pending stop test");
					failures++;
				}
				if(request_stop_cardreader(&sr[0], &out_owner) != READER_STOP_PENDING ||
				   out_owner != &sc[0] || sr[0].enable != 0 || sr[0].active != 0 ||
				   sr[0].client != &sc[0] || first_active_reader != NULL)
				{
					test_failf("request_stop_cardreader(pending) unexpected state");
					failures++;
				}
				finish_stop_cardreader(&sr[0]);
				if(sr[0].tcp_connected != 1 || sr[0].client != &sc[0])
				{
					test_failf("finish_stop_cardreader cleared state while still owned");
					failures++;
				}
				reader_cleanup_done(&sr[0], &sc[0]);
				finish_stop_cardreader(&sr[0]);
				if(sr[0].tcp_connected != 0 || sr[0].card_status != UNKNOWN || sr[0].client != NULL)
				{
					test_failf("finish_stop_cardreader did not clear state after owner finished");
					failures++;
				}

				/* Partial batch dispatch failure via self-stop on reader 1 leaves reader 1 & 2 operational */
				if(pthread_key_create(&getclient, NULL) == 0)
				{
					sr[0].enable = 1; sr[0].active = 1; sr[0].next = &sr[1];
					sr[1].enable = 1; sr[1].active = 1; sr[1].next = &sr[2];
					sr[2].enable = 1; sr[2].active = 1; sr[2].next = NULL;
					first_active_reader = &sr[0];

					reader_cleanup_register(&sr[0], &sc[0]);
					reader_cleanup_register(&sr[1], &sc[1]);
					reader_cleanup_register(&sr[2], &sc[2]);
					pthread_setspecific(getclient, &sc[1]);

					struct s_reader *batch_rdrs[3] = { &sr[0], &sr[1], &sr[2] };
					struct s_client *batch_owners[3] = { NULL, NULL, NULL };
					uint8_t batch_states[3] = { READER_STOP_NONE, READER_STOP_NONE, READER_STOP_NONE };

					int32_t failed_idx = request_stop_cardreaders(batch_rdrs, 3, batch_owners, batch_states);
					pthread_setspecific(getclient, NULL);
					pthread_key_delete(getclient);
					memset(&getclient, 0, sizeof(getclient));

					if(failed_idx != 1 ||
					   batch_states[0] != READER_STOP_PENDING || batch_owners[0] != &sc[0] ||
					   batch_states[1] != READER_STOP_FAILED  || batch_owners[1] != NULL   ||
					   batch_states[2] != READER_STOP_NONE    || batch_owners[2] != NULL   ||
					   sr[0].enable != 0 || sr[0].active != 0 ||
					   sr[1].enable != 1 || sr[1].active != 1 ||
					   sr[2].enable != 1 || sr[2].active != 1)
					{
						test_failf("partial batch dispatch mismatch: failed_idx=%d states=[%u,%u,%u] enable=[%d,%d,%d] active=[%d,%d,%d]",
							failed_idx, batch_states[0], batch_states[1], batch_states[2],
							sr[0].enable, sr[1].enable, sr[2].enable,
							sr[0].active, sr[1].active, sr[2].active);
						failures++;
					}

					reader_cleanup_done(&sr[0], &sc[0]);
					reader_cleanup_done(&sr[1], &sc[1]);
					reader_cleanup_done(&sr[2], &sc[2]);
					first_active_reader = NULL;
					sr[0].next = sr[1].next = sr[2].next = NULL;
				}
				else
				{
					test_failf("pthread_key_create(getclient) failed");
					failures++;
				}
			}

			ll_destroy(&configured_readers);
		}

		configured_readers = saved_configured;
		first_active_reader = saved_active;
		cs_lock_destroy(__func__, &readerlist_lock);
		cs_lock_destroy(__func__, &system_lock);
	}

	/* 6. add_job() failure on ACTION_ECM_ANSWER_CACHE frees outer payload only (no er_cache double-free) */
	{
		struct s_client dead_cl;
		struct s_write_from_cache *wfc = NULL;
		ECM_REQUEST *ecm = NULL;
		memset(&dead_cl, 0, sizeof(dead_cl));
		dead_cl.kill = 1;
		if(!cs_malloc(&wfc, sizeof(*wfc)) || !cs_malloc(&ecm, sizeof(*ecm)))
		{
			NULLFREE(wfc);
			NULLFREE(ecm);
			test_failf("allocation failed for add_job cacheex test");
			failures++;
		}
		else
		{
			wfc->er_cache = ecm;
			if(add_job(&dead_cl, ACTION_ECM_ANSWER_CACHE, wfc, sizeof(*wfc)) != 0)
			{
				test_failf("add_job succeeded on killed client");
				failures++;
			}
			/* Caller must still own and safely free ecm (er_cache) without double-free */
			ecm->caid = 0x0500;
			NULLFREE(ecm);
		}
	}

	return failures;
}

/* ========================================================================= */
/*  Crypto: hashes (MD5, SHA1, SHA256, MDC2)                                 */
/* ========================================================================= */

struct hash_vec
{
	const char *name;
	const char *input;
	size_t      input_rep; /* 0 or 1 = single */
	const char *expected;
};

static uint8_t *materialize_hash_input(const struct hash_vec *v, size_t *out_len)
{
	size_t il = strlen(v->input);
	size_t rep = v->input_rep ? v->input_rep : 1;
	size_t total = il * rep;
	uint8_t *in = calloc(1, total + 1);
	if(in)
	{
		size_t i;
		for(i = 0; i < rep; i++) { memcpy(in + i * il, v->input, il); }
	}
	*out_len = total;
	return in;
}

/* RFC 1321 Appendix A.5 */
static int run_md5_tests(void)
{
	static const struct hash_vec vec[] = {
		{ "empty",      "",                                                              0, "d41d8cd98f00b204e9800998ecf8427e" },
		{ "a",          "a",                                                             0, "0cc175b9c0f1b6a831c399e269772661" },
		{ "abc",        "abc",                                                           0, "900150983cd24fb0d6963f7d28e17f72" },
		{ "msgdigest",  "message digest",                                                0, "f96b697d7cb7938d525a2f31aaf161d0" },
		{ "alphabet",   "abcdefghijklmnopqrstuvwxyz",                                    0, "c3fcd3d76192e4007dfb496cca67e13b" },
		{ "alphanum62", "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", 0, "d174ab98d277d9f5a5611c2c9f419d9f" },
		{ "8x10digits", "1234567890",                                                    8, "57edf4a22be3c955ac49da2e2107b67a" },
		{ NULL, NULL, 0, NULL }
	};
	int failures = 0;
	const struct hash_vec *v;
	for(v = vec; v->name; v++)
	{
		size_t total;
		uint8_t *in = materialize_hash_input(v, &total);
		if(!in) { test_failf("MD5 alloc failed"); return failures + 1; }
		uint8_t md[16];
		MD5(in, total, md);
		free(in);
		if(!hex_equal(md, 16, v->expected))
			{ report_mismatch("MD5", v->name, md, 16, v->expected); failures++; }
	}
	/* __md5_crypt ($1$): verified via `openssl passwd -1 -salt 12345678 password` */
	char out[64];
	__md5_crypt("password", "$1$12345678", out);
	if(strcmp(out, "$1$12345678$o2n/JiO/h5VviOInWJ4OQ/") != 0)
	{
		test_failf("__md5_crypt got '%s', expected '$1$12345678$o2n/JiO/h5VviOInWJ4OQ/'", out);
		failures++;
	}
	return failures;
}

#ifdef TEST_HAS_SHA1
/* FIPS 180-1 oneshot + streaming split */
static int run_sha1_tests(void)
{
	static const struct hash_vec vec[] = {
		{ "empty",  "",                                                         0, "da39a3ee5e6b4b0d3255bfef95601890afd80709" },
		{ "abc",    "abc",                                                      0, "a9993e364706816aba3e25717850c26c9cd0d89d" },
		{ "448bit", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 0, "84983e441c3bd26ebaae4aa1f95129e5e54670f1" },
		{ "fox",    "The quick brown fox jumps over the lazy dog",              0, "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12" },
		{ "1M_a",   "a",                                                  1000000, "34aa973cd4c4daa4f61eeb2bdbad27316534016f" },
		{ NULL, NULL, 0, NULL }
	};
	int failures = 0;
	const struct hash_vec *v;
	for(v = vec; v->name; v++)
	{
		size_t total;
		uint8_t *in = materialize_hash_input(v, &total);
		if(!in) { test_failf("SHA1 alloc failed"); return failures + 1; }
		uint8_t md1[20], md2[20];
		SHA_CTX c;

		SHA1_Init(&c);
		if(total) { SHA1_Update(&c, in, total); }
		SHA1_Final(md1, &c);

		SHA1_Init(&c);
		if(total > 0)
		{
			SHA1_Update(&c, in, 1);
			if(total > 1) { SHA1_Update(&c, in + 1, total - 1); }
		}
		SHA1_Final(md2, &c);
		free(in);

		if(!hex_equal(md1, 20, v->expected))
			{ report_mismatch("SHA1 oneshot", v->name, md1, 20, v->expected); failures++; }
		if(!hex_equal(md2, 20, v->expected))
			{ report_mismatch("SHA1 streaming", v->name, md2, 20, v->expected); failures++; }
	}
	return failures;
}

static int run_sha1_input_tests(void)
{
	static const size_t sizes[]  = { 0, 1, 55, 56, 57, 63, 64, 65, 127, 128, 129, 255 };
	static const size_t chunks[] = { 1, 7, 63, 64, 65, 255 };
	union { uint32_t align; uint8_t bytes[259]; } input;
	uint8_t saved[sizeof(input.bytes)], expected[20], got[20];
	int failures = 0;
	size_t i, offset, n, c, prefix;

	for(i = 0; i < sizeof(saved); i++) { saved[i] = (uint8_t)(i * 37 + 11); }
	for(offset = 1; offset <= 3; offset++)
	{
		for(n = 0; n < ARRAY_SIZE(sizes); n++)
		{
			SHA_CTX reference;
			SHA1_Init(&reference);
			for(i = 0; i < sizes[n]; i++) { SHA1_Update(&reference, saved + offset + i, 1); }
			SHA1_Final(expected, &reference);
			for(c = 0; c < ARRAY_SIZE(chunks); c++)
			{
				for(prefix = 0; prefix <= 1 && prefix <= sizes[n]; prefix++)
				{
					SHA_CTX context;
					memcpy(input.bytes, saved, sizeof(saved));
					SHA1_Init(&context);
					if(prefix) { SHA1_Update(&context, input.bytes + offset, prefix); }
					size_t pos = prefix;
					while(pos < sizes[n])
					{
						size_t count = sizes[n] - pos;
						if(count > chunks[c]) { count = chunks[c]; }
						SHA1_Update(&context, input.bytes + offset + pos, count);
						pos += count;
					}
					SHA1_Final(got, &context);
					if(memcmp(expected, got, sizeof(got)) || memcmp(input.bytes, saved, sizeof(saved)))
					{
						test_failf("SHA1 input preservation offset=%zu size=%zu chunk=%zu prefix=%zu",
								   offset, sizes[n], chunks[c], prefix);
						failures++;
					}
				}
			}
		}
	}

	/* Const storage also catches writes on hosts that map it read-only. */
	static const uint8_t readonly[] =
		"0123456789abcdef0123456789abcdef0123456789abcdef"
		"0123456789abcdef0123456789abcdef0123456789abcdef"
		"0123456789abcdef0123456789abcdef0123456789abcdef";
	SHA_CTX context, reference;
	SHA1_Init(&reference);
	for(i = 0; i < 128; i++) { SHA1_Update(&reference, readonly + 1 + i, 1); }
	SHA1_Final(expected, &reference);
	SHA1_Init(&context);
	SHA1_Update(&context, readonly + 1, 128);
	SHA1_Final(got, &context);
	if(memcmp(expected, got, sizeof(got)) != 0)
		{ test_failf("SHA1 const unaligned input mismatch"); failures++; }

#if !defined(WITH_SSL) && !defined(WITH_LIBCRYPTO)
	SHA1_Init(&reference);
	SHA1_Update(&reference, readonly + 1, 64);
	SHA1_Init(&context);
	SHA1_Transform(context.state, readonly + 1);
	if(memcmp(reference.state, context.state, sizeof(context.state)) != 0)
		{ test_failf("SHA1 direct transform of const unaligned input mismatch"); failures++; }
#endif
	return failures;
}

#if !defined(WITH_SSL) && !defined(WITH_LIBCRYPTO)
static int run_sha1_length_tests(void)
{
	int failures = 0;
	SHA_CTX context, before;
	const uint8_t byte = 0;
	size_t prefix, i;

	memset(&context, 0xa5, sizeof(context));
	SHA1_Init(&context);
	for(prefix = 0; prefix < 2; prefix++)
	{
		memcpy(&before, &context, sizeof(context));
		SHA1_Update(&context, NULL, 0);
		if(memcmp(&context, &before, sizeof(context)) != 0)
			{ test_failf("SHA1 NULL/zero update modified state (prefix=%zu)", prefix); failures++; }
		SHA1_Update(&context, &byte, 1);
	}

	const uint32_t high[] = { 7, UINT32_MAX };
	for(i = 0; i < ARRAY_SIZE(high); i++)
	{
		memset(&context, 0, sizeof(context));
		SHA1_Init(&context);
		context.count[0] = UINT32_C(0xfffffff8);
		context.count[1] = high[i];
		SHA1_Update(&context, &byte, 1);
		if(context.count[0] != 0 || context.count[1] != (uint32_t)(high[i] + 1))
			{ test_failf("SHA1 bit-count carry failed for high=%" PRIu32, high[i]); failures++; }
	}

	/* Optional 512 MiB regression check (documented in README.build) */
	const char *large = getenv("OSCAM_TEST_SHA1_LARGE");
	if(!large || strcmp(large, "1") != 0) { return failures; }

	const size_t size = (size_t)512 * 1024 * 1024;
	uint8_t *data = malloc(size + 1);
	if(!data) { test_failf("SHA1 512 MiB allocation failed"); return failures + 1; }
	static const char *expected[] = {
		"5b088492c9f4778f409b7ae61477dec124c99033",
		"3e1bb536d18494c32e66ef9f479d65bbe0d863de"
	};
	size_t extra;
	for(extra = 0; extra < 2; extra++)
	{
		uint8_t digest[SHA_DIGEST_LENGTH];
		memset(data, 0, size + extra);
		SHA1_Init(&context);
		SHA1_Update(&context, data, size + extra);
		if(context.count[0] != extra * 8 || context.count[1] != 1)
			{ test_failf("SHA1 512 MiB + %zu bit-count mismatch", extra); failures++; }
		SHA1_Final(digest, &context);
		if(!hex_equal(digest, sizeof(digest), expected[extra]))
			{ report_mismatch("SHA1 large", extra ? "512M+1" : "512M", digest, sizeof(digest), expected[extra]); failures++; }
	}
	free(data);
	return failures;
}
#endif
#endif /* TEST_HAS_SHA1 */

#ifdef TEST_HAS_SHA256
/* NIST FIPS 180-2 */
static int run_sha256_tests(void)
{
	static const struct hash_vec vec[] = {
		{ "empty",  "",                                                         0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" },
		{ "abc",    "abc",                                                      0, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" },
		{ "448bit", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 0, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" },
		{ "1M_a",   "a",                                                  1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" },
		{ NULL, NULL, 0, NULL }
	};
	int failures = 0;
	const struct hash_vec *v;
	for(v = vec; v->name; v++)
	{
		size_t total;
		uint8_t *in = materialize_hash_input(v, &total);
		if(!in) { test_failf("SHA256 alloc failed"); return failures + 1; }
		uint8_t md[32];
		mbedtls_sha256_context c;
		mbedtls_sha256_init(&c);
		mbedtls_sha256_starts(&c, 0);
		if(total > 1)
		{
			mbedtls_sha256_update(&c, in, total / 2);
			mbedtls_sha256_update(&c, in + total / 2, total - total / 2);
		}
		else if(total == 1)
		{
			mbedtls_sha256_update(&c, in, 1);
		}
		mbedtls_sha256_finish(&c, md);
		mbedtls_sha256_free(&c);
		free(in);

		if(!hex_equal(md, 32, v->expected))
			{ report_mismatch("SHA256", v->name, md, 32, v->expected); failures++; }
	}
	return failures;
}
#endif /* TEST_HAS_SHA256 */

#ifdef TEST_HAS_MDC2
static int run_mdc2_tests(void)
{
	int failures = 0;
	MDC2_CTX c;
	uint8_t md[MDC2_DIGEST_LENGTH];
	const char *msg = "Now is the time for all ";
	const char *kat = "42e50cd224baceba760bdd2bd409281a";

	MDC2_Init(&c);
	MDC2_Final(md, &c);
	if(!hex_equal(md, MDC2_DIGEST_LENGTH, "52525252525252522525252525252525"))
		{ report_mismatch("MDC2", "empty", md, MDC2_DIGEST_LENGTH, "52525252525252522525252525252525"); failures++; }

	MDC2_Init(&c);
	MDC2_Update(&c, (const unsigned char *)msg, strlen(msg));
	MDC2_Final(md, &c);
	if(!hex_equal(md, MDC2_DIGEST_LENGTH, kat))
		{ report_mismatch("MDC2", "oneshot", md, MDC2_DIGEST_LENGTH, kat); failures++; }

	MDC2_Init(&c);
	MDC2_Update(&c, (const unsigned char *)msg, 5);
	MDC2_Update(&c, (const unsigned char *)msg + 5, strlen(msg) - 5);
	MDC2_Final(md, &c);
	if(!hex_equal(md, MDC2_DIGEST_LENGTH, kat))
		{ report_mismatch("MDC2", "streaming", md, MDC2_DIGEST_LENGTH, kat); failures++; }

	return failures;
}
#endif

/* ========================================================================= */
/*  Crypto: AES (ECB, CBC, AesCtx, void* wrappers, Viaccess key list)        */
/* ========================================================================= */

/* Shared NIST SP 800-38A vectors */
#define NIST_AES128_KEY      "2b7e151628aed2a6abf7158809cf4f3c"
#define NIST_AES192_KEY      "8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b"
#define NIST_AES256_KEY      "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4"
#define NIST_AES_CBC_IV      "000102030405060708090a0b0c0d0e0f"
#define NIST_AES_PT1         "6bc1bee22e409f96e93d7e117393172a"
#define NIST_AES_PT2         "ae2d8a571e03ac9c9eb76fac45af8e51"
#define NIST_AES_PT4         NIST_AES_PT1 NIST_AES_PT2 \
                             "30c81c46a35ce411e5fbc1191a0a52ef" \
                             "f69f2445df4f9b17ad2b417be66c3710"
#define NIST_AES128_ECB_CT1  "3ad77bb40d7a3660a89ecaf32466ef97"
#define NIST_AES128_ECB_CT2  "f5d3d58503b9699de785895a96fdbaaf"
#define NIST_AES128_CBC_CT2  "7649abac8119b246cee98e9b12e9197d" \
                             "5086cb9b507219ee95db113a917678b2"
#define NIST_AES128_CBC_CT4  NIST_AES128_CBC_CT2 \
                             "73bed6b8e3c1743b7116e69e22229516" \
                             "3ff1caa1681fac09120eca307586e1a7"

struct aes_vec
{
	const char *name;
	const char *key_hex;
	const char *iv_hex;
	const char *pt_hex;
	const char *ct_hex;
};

static int aes_key_bits_from_hex(const char *hex)
{
	size_t n = strlen(hex) / 2;
	if(n == 16) { return 128; }
	if(n == 24) { return 192; }
	if(n == 32) { return 256; }
	return -1;
}

static int run_aes_tests(void)
{
	int failures = 0;

	/* 1. AES_encrypt / AES_decrypt (ECB: 128/192/256-bit) */
	static const struct aes_vec ecb_vec[] = {
		{ "AES128-ECB blk1", NIST_AES128_KEY, NULL, NIST_AES_PT1, NIST_AES128_ECB_CT1 },
		{ "AES128-ECB blk2", NIST_AES128_KEY, NULL, NIST_AES_PT2, NIST_AES128_ECB_CT2 },
		{ "AES192-ECB F.1.3", NIST_AES192_KEY, NULL, NIST_AES_PT1, "bd334f1d6e45f25ff712a214571fa5cc" },
		{ "AES256-ECB blk1", NIST_AES256_KEY, NULL, NIST_AES_PT1, "f3eed1bdb5d2a03c064b5a7e3db181f8" },
		{ NULL, NULL, NULL, NULL, NULL }
	};
	const struct aes_vec *v;
	for(v = ecb_vec; v->name; v++)
	{
		int bits = aes_key_bits_from_hex(v->key_hex);
		uint8_t key[32], pt[16], expct[16], got[16];
		AES_KEY ek, dk;
		hex_decode(v->key_hex, key, sizeof(key));
		hex_decode(v->pt_hex, pt, sizeof(pt));
		hex_decode(v->ct_hex, expct, sizeof(expct));

		AES_set_encrypt_key(key, bits, &ek);
		AES_encrypt(pt, got, &ek);
		if(memcmp(got, expct, 16) != 0)
			{ report_mismatch("AES-ECB enc", v->name, got, 16, v->ct_hex); failures++; }

		AES_set_decrypt_key(key, bits, &dk);
		AES_decrypt(expct, got, &dk);
		if(memcmp(got, pt, 16) != 0)
			{ report_mismatch("AES-ECB dec", v->name, got, 16, v->pt_hex); failures++; }
	}

	/* 2. AES_cbc_encrypt: single & chunked IV chaining for both encrypt and decrypt */
	static const struct aes_vec cbc_vec[] = {
		{ "AES128-CBC F.2.1", NIST_AES128_KEY, NIST_AES_CBC_IV, NIST_AES_PT4, NIST_AES128_CBC_CT4 },
		{ "AES256-CBC F.2.5", NIST_AES256_KEY, NIST_AES_CBC_IV, NIST_AES_PT1, "f58c4c04d6e5f1ba779eabfb5f7bfbd6" },
		{ NULL, NULL, NULL, NULL, NULL }
	};
	for(v = cbc_vec; v->name; v++)
	{
		int bits = aes_key_bits_from_hex(v->key_hex);
		size_t len = strlen(v->pt_hex) / 2, off;
		uint8_t key[32], iv[16], iv_work[16], pt[64], expct[64], got[64];
		AES_KEY ek, dk;
		hex_decode(v->key_hex, key, sizeof(key));
		hex_decode(v->iv_hex, iv, sizeof(iv));
		hex_decode(v->pt_hex, pt, sizeof(pt));
		hex_decode(v->ct_hex, expct, sizeof(expct));

		AES_set_encrypt_key(key, bits, &ek);
		AES_set_decrypt_key(key, bits, &dk);

		memcpy(iv_work, iv, 16);
		AES_cbc_encrypt(pt, got, len, &ek, iv_work, AES_ENCRYPT);
		if(memcmp(got, expct, len) != 0)
			{ report_mismatch("AES-CBC enc-single", v->name, got, len, v->ct_hex); failures++; }

		memcpy(iv_work, iv, 16);
		AES_cbc_encrypt(expct, got, len, &dk, iv_work, AES_DECRYPT);
		if(memcmp(got, pt, len) != 0)
			{ report_mismatch("AES-CBC dec-single", v->name, got, len, v->pt_hex); failures++; }

		if(len >= 32)
		{
			memcpy(iv_work, iv, 16);
			memset(got, 0, sizeof(got));
			for(off = 0; off < len; off += 16)
				{ AES_cbc_encrypt(pt + off, got + off, 16, &ek, iv_work, AES_ENCRYPT); }
			if(memcmp(got, expct, len) != 0)
				{ report_mismatch("AES-CBC enc-chunked", v->name, got, len, v->ct_hex); failures++; }

			memcpy(iv_work, iv, 16);
			memset(got, 0, sizeof(got));
			for(off = 0; off < len; off += 16)
				{ AES_cbc_encrypt(expct + off, got + off, 16, &dk, iv_work, AES_DECRYPT); }
			if(memcmp(got, pt, len) != 0)
				{ report_mismatch("AES-CBC dec-chunked", v->name, got, len, v->pt_hex); failures++; }
		}
	}

	/* 3. AesCtxIni / AesEncrypt / AesDecrypt (ECB + CBC) + oscam-aes.c void* wrappers */
	{
		uint8_t key[16], iv[16], pt[32], ct_ecb[32], ct_cbc[32], got[32];
		hex_decode(NIST_AES128_KEY, key, 16);
		hex_decode(NIST_AES_CBC_IV, iv, 16);
		hex_decode(NIST_AES_PT1 NIST_AES_PT2, pt, 32);
		hex_decode(NIST_AES128_ECB_CT1 NIST_AES128_ECB_CT2, ct_ecb, 32);
		hex_decode(NIST_AES128_CBC_CT2, ct_cbc, 32);

#ifdef TEST_HAS_FAST_AES
		AesCtx c;
		AesCtxIni(&c, NULL, key, KEY128, EBC);
		AesEncrypt(&c, pt, got, 16);
		if(memcmp(got, ct_ecb, 16) != 0)
			{ report_mismatch("AesCtx-ECB enc", "F.1.1", got, 16, NIST_AES128_ECB_CT1); failures++; }
		AesCtxIni(&c, NULL, key, KEY128, EBC);
		AesDecrypt(&c, ct_ecb, got, 16);
		if(memcmp(got, pt, 16) != 0)
			{ report_mismatch("AesCtx-ECB dec", "F.1.1", got, 16, NIST_AES_PT1); failures++; }

		AesCtxIni(&c, iv, key, KEY128, CBC);
		AesEncrypt(&c, pt, got, 32);
		if(memcmp(got, ct_cbc, 32) != 0)
			{ report_mismatch("AesCtx-CBC enc", "F.2.1", got, 32, NIST_AES128_CBC_CT2); failures++; }
		AesCtxIni(&c, iv, key, KEY128, CBC);
		AesDecrypt(&c, ct_cbc, got, 32);
		if(memcmp(got, pt, 32) != 0)
			{ report_mismatch("AesCtx-CBC dec", "F.2.1", got, 32, NIST_AES_PT1 NIST_AES_PT2); failures++; }
#endif

		/* 4. oscam-aes.c void* wrappers */
		char key_ascii[17];
		memcpy(key_ascii, key, 16);
		key_ascii[16] = '\0';
		struct aes_keys *ak = NULL;
		if(!aes_set_key_alloc(&ak, key_ascii))
		{
			test_failf("aes_set_key_alloc failed");
			return failures + 1;
		}
		uint8_t iv_work[16];

		memcpy(got, pt, 32);
		memcpy(iv_work, iv, 16);
		aes_cbc_encrypt(ak, got, 32, iv_work);
		if(memcmp(got, ct_cbc, 32) != 0)
			{ report_mismatch("aes_cbc_encrypt", "F.2.1", got, 32, NIST_AES128_CBC_CT2); failures++; }

		memcpy(got, ct_cbc, 32);
		memcpy(iv_work, iv, 16);
		aes_cbc_decrypt(ak, got, 32, iv_work);
		if(memcmp(got, pt, 32) != 0)
			{ report_mismatch("aes_cbc_decrypt", "F.2.1", got, 32, NIST_AES_PT1 NIST_AES_PT2); failures++; }

		memcpy(got, pt, 32);
		aes_encrypt_idx(ak, got, 32);
		if(memcmp(got, ct_ecb, 32) != 0)
			{ report_mismatch("aes_encrypt_idx", "F.1.1", got, 32, NIST_AES128_ECB_CT1 NIST_AES128_ECB_CT2); failures++; }

		memcpy(got, ct_ecb, 32);
		aes_decrypt(ak, got, 32);
		if(memcmp(got, pt, 32) != 0)
			{ report_mismatch("aes_decrypt", "F.1.1", got, 32, NIST_AES_PT1 NIST_AES_PT2); failures++; }

		NULLFREE(ak);
	}

	return failures;
}

#ifdef READER_VIACCESS
static int run_aes_key_list_tests(void)
{
	int failures = 0;
	AES_ENTRY *list = NULL;
	uint8_t key1[16], key2[16], pt[16], ct[16], work[16];
	hex_decode(NIST_AES128_KEY, key1, 16);
	hex_decode(NIST_AES_CBC_IV, key2, 16);

	add_aes_entry(&list, 0x0500, 0x043800, 0, key1);
	add_aes_entry(&list, 0x0600, 0x070800, 1, key2);

	int h1 = aes_present(list, 0x0500, 0x043800, 0);
	int h2 = aes_present(list, 0x0600, 0x070800, 1);
	int hmiss = aes_present(list, 0x1234, 0x000000, 0);
	if(!h1 || !h2 || hmiss)
		{ test_failf("aes_present unexpected h1=%d h2=%d hmiss=%d", h1, h2, hmiss); failures++; }

	hex_decode(NIST_AES_PT1, pt, 16);
	AES_KEY ek;
	AES_set_encrypt_key(key1, 128, &ek);
	AES_encrypt(pt, ct, &ek);

	memcpy(work, ct, 16);
	int rc = aes_decrypt_from_list(list, 0x0500, 0x043800, 0, work, 16);
	if(rc < 0 || memcmp(work, pt, 16) != 0)
		{ report_mismatch("aes_decrypt_from_list", "rt", work, 16, NIST_AES_PT1); failures++; }

	aes_clear_entries(&list);
	return failures;
}

#ifdef WITH_CARDREADER
#define TEST_VIA_TRACE_CAP 32
#define TEST_VIA_MAX_ECM_PAYLOAD 255
#define TEST_VIA_LONG_CAND_BODY_LEN 124
#define TEST_VIA_LONG_CAND_SUBMIT_LEN 115
#define TEST_VIA_LONG_PAIR_PAYLOAD_LEN 252

struct test_via_cmd_entry {
	uint8_t hdr[5];
	int32_t len;
};

struct test_via_counts {
	int total;
	int prov_sel;
	int geo;
	int ins88;
	int c0;
	int fac;
	int other;
};

struct test_via_card {
	uint8_t cw[16];
	uint16_t number_ecm;
	int fail_first_c0;
	int total_calls;
	int prov_sel_calls;
	int geo_calls;
	int c0_calls;
	int ins88_calls;
	int fac_calls;
	int other_calls;
	bool fail_ins24;
	bool fail_insf8;
	bool fail_fac;
	bool use_prov0;
	bool skip_info_issuers;
	uint8_t mutate_ecmending_on_c0; /* 0: off, 1: set 0, 2: set 1 on rejected C0 */
	uint8_t emm_sw1;
	uint8_t emm_sw2;
	int ins1c_calls;
	uint8_t ca28_mode; /* 0: 90 00, 1: refused 90 40, 2: truncated 1-byte reply */
	int ca28_calls;
	int32_t last_ca28_len;
	/* Captured CA 88 ECM command length & payload */
	uint8_t last_ins88_p3;
	int32_t last_ins88_len;
	uint8_t last_ins88_payload[TEST_VIA_MAX_ECM_PAYLOAD];
	size_t last_ins88_payload_len;
	bool ins88_len_error;
	/* Bounded command trace (opt-in after setup) */
	bool trace_enabled;
	struct test_via_cmd_entry trace[TEST_VIA_TRACE_CAP];
	size_t trace_len;
	bool trace_overflow;
};

static int32_t test_via_card_write(struct s_reader *reader, const uint8_t *buf,
	uint8_t *cta_res, uint16_t *cta_lr, int32_t l)
{
	struct test_via_card *st = (struct test_via_card *)reader->crdr_data;

	st->total_calls++;
	if(st->trace_enabled)
	{
		if(st->trace_len < TEST_VIA_TRACE_CAP)
		{
			struct test_via_cmd_entry *e = &st->trace[st->trace_len++];
			size_t hdr_copy = (l > 0) ? ((size_t)l < sizeof(e->hdr) ? (size_t)l : sizeof(e->hdr)) : 0;
			memset(e->hdr, 0, sizeof(e->hdr));
			if(hdr_copy > 0)
			{
				memcpy(e->hdr, buf, hdr_copy);
			}
			e->len = l;
		}
		else
		{
			st->trace_overflow = true;
		}
	}

	if(l < 5)
	{
		st->other_calls++;
		st->ins88_len_error = true;
		cta_res[0] = 0x67; cta_res[1] = 0x00; *cta_lr = 2;
		return 1;
	}

	if(buf[0] == 0xca && buf[1] == 0x24 && st->fail_ins24)
	{
		st->other_calls++;
		return 1;
	}
	if(buf[0] == 0xca && buf[1] == 0x28)
	{
		st->ca28_calls++;
		st->other_calls++;
		st->last_ca28_len = l;
		if(st->ca28_mode == 2)
		{
			cta_res[0] = 0x90; *cta_lr = 1;
			return 0;
		}
		if(st->ca28_mode == 1)
		{
			cta_res[0] = 0x90; cta_res[1] = 0x40; *cta_lr = 2;
			return 0;
		}
		cta_res[0] = 0x90; cta_res[1] = 0x00; *cta_lr = 2;
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0xa4 && buf[2] == 0x00 && st->skip_info_issuers)
	{
		st->other_calls++;
		cta_res[0] = 0x90; cta_res[1] = 0x40; *cta_lr = 2;
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0xa4 && buf[2] == 0x04)
	{
		st->prov_sel_calls++;
		cta_res[0] = 0x90; cta_res[1] = 0x00; *cta_lr = 2;
		return 0;
	}

	if(buf[0] == 0x87 && buf[1] == 0x02 && l >= 8 && buf[7] == 0x11 && st->fail_fac)
	{
		st->fac_calls++;
		return 1;
	}
	if(buf[0] == 0x87 && buf[1] == 0x06)
	{
		st->fac_calls++;
		cta_res[0] = 0x00;
		cta_res[1] = 0x00;
		cta_res[2] = (uint8_t)(st->number_ecm >> 8);
		cta_res[3] = (uint8_t)(st->number_ecm & 0xFF);
		cta_res[4] = 0x90; cta_res[5] = 0x00; *cta_lr = 6;
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0x1c)
	{
		st->ins1c_calls++;
		st->other_calls++;
		cta_res[0] = st->emm_sw1 ? st->emm_sw1 : 0x90;
		cta_res[1] = st->emm_sw1 ? st->emm_sw2 : 0x00;
		*cta_lr = 2;
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0xb8)
	{
		st->other_calls++;
		uint8_t len = buf[4];
		memset(cta_res, 0x01, len);
		cta_res[len] = 0x90; cta_res[len + 1] = 0x00;
		*cta_lr = (uint16_t)(len + 2);
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0xa4 && buf[2] == 0x02)
	{
		st->other_calls++;
		cta_res[0] = 0x90; cta_res[1] = 0x40; *cta_lr = 2;
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0xf8)
	{
		st->geo_calls++;
		if(st->fail_insf8)
		{
			return 1;
		}
		cta_res[0] = 0x90; cta_res[1] = 0x00; *cta_lr = 2;
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0x88)
	{
		st->ins88_calls++;
		st->last_ins88_p3 = buf[4];
		st->last_ins88_len = l;
		st->last_ins88_payload_len = 0;
		if((size_t)(l - 5) > sizeof(st->last_ins88_payload) || (l - 5) != (int32_t)buf[4])
		{
			st->ins88_len_error = true;
			cta_res[0] = 0x67; cta_res[1] = 0x00; *cta_lr = 2;
			return 1;
		}
		st->last_ins88_payload_len = (size_t)(l - 5);
		if(st->last_ins88_payload_len > 0)
		{
			memcpy(st->last_ins88_payload, buf + 5, st->last_ins88_payload_len);
		}
		cta_res[0] = 0x90; cta_res[1] = 0x00; *cta_lr = 2;
		return 0;
	}
	if(buf[0] == 0xca && buf[1] == 0xc0)
	{
		if(buf[4] == 0x1a)
		{
			st->other_calls++;
			memset(cta_res, 0, 26);
			if(st->use_prov0)
			{
				cta_res[0] = 0x00; cta_res[1] = 0x00; cta_res[2] = 0x00;
			}
			else
			{
				cta_res[0] = 0x03; cta_res[1] = 0x0b; cta_res[2] = 0x00;
			}
			cta_res[10] = 0x09;
			cta_res[11] = 0x08;
			cta_res[12] = 0x01;
			cta_res[26] = 0x90; cta_res[27] = 0x00;
			*cta_lr = 28;
			return 0;
		}
		if(buf[4] == 0x12)
		{
			st->c0_calls++;
			if(st->c0_calls <= st->fail_first_c0)
			{
				if(st->mutate_ecmending_on_c0)
				{
					reader_set_ecmending(reader, (uint8_t)(st->mutate_ecmending_on_c0 - 1));
				}
				cta_res[0] = 0x90; cta_res[1] = 0x40; *cta_lr = 2;
				return 0;
			}
			cta_res[0] = 0xea;
			cta_res[1] = 0x10;
			memcpy(cta_res + 2, st->cw, 16);
			cta_res[18] = 0x90; cta_res[19] = 0x00;
			*cta_lr = 20;
			return 0;
		}
	}

	st->other_calls++;
	cta_res[0] = 0x90; cta_res[1] = 0x00; *cta_lr = 2;
	return 0;
}

static int32_t test_via_run_ecm(struct s_reader *rdr, const uint8_t *payload, size_t plen, struct s_ecm_answer *ea)
{
	ECM_REQUEST er;
	size_t sct = plen + 1;
	memset(&er, 0, sizeof(er));
	er.ecm[0] = 0x80;
	er.ecm[1] = (uint8_t)(0x70 | ((sct >> 8) & 0x0F));
	er.ecm[2] = (uint8_t)(sct & 0xFF);
	memcpy(er.ecm + 4, payload, plen);
	er.ecmlen = (int16_t)(4 + plen);
	memset(ea, 0, sizeof(*ea));
	return reader_viaccess.do_ecm(rdr, &er, ea);
}

static void test_via_apply_3des(struct s_reader *rdr, uint8_t cw[16])
{
	des(cw, rdr->key_schedule1, 0);
	des(cw, rdr->key_schedule2, 1);
	des(cw, rdr->key_schedule1, 0);
	des(cw + 8, rdr->key_schedule1, 0);
	des(cw + 8, rdr->key_schedule2, 1);
	des(cw + 8, rdr->key_schedule1, 0);
}

static int run_viaccess_nano98_tests(void)
{
	static const struct s_cardreader mock_crdr = {
		.desc = "test-viaccess",
		.card_write = test_via_card_write,
	};
	static const uint8_t raw_atr[ATR_MAX_SIZE] = {
		0x3f, 0x77, 0x18, 0x00, 0x00, 0xc2, 0x14, 0x00, 0xc1, 0x68, 0x90, 0x00
	};
	static const uint8_t prov_hdr[5] = { 0x90, 0x03, 0x03, 0x0b, 0x09 };
	int failures = 0;
	struct s_reader rdr;
	struct test_via_card card;
	ATR atr;
	struct s_ecm_answer ea;
	uint8_t des_k1[8], des_k2[8];

	memset(&rdr, 0, sizeof(rdr));
	memset(&card, 0, sizeof(card));
	snprintf(rdr.label, sizeof(rdr.label), "test-via");
	rdr.crdr = &mock_crdr;
	rdr.crdr_data = &card;

	if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
	   reader_viaccess.card_init(&rdr, &atr) != OK)
	{
		test_failf("viaccess card_init failed");
		NULLFREE(rdr.csystem_data);
		return 1;
	}

	hex_decode("133457799bbcdff1", des_k1, 8);
	hex_decode("0e329232ea6d0d73", des_k2, 8);
	des_set_key(des_k1, rdr.key_schedule1);
	des_set_key(des_k2, rdr.key_schedule2);
	rdr.initCA28 = 1;

	/* KAT vectors & bidirectional index switching (0x21 <-> fallback) on D9/0A offset 16 */
	static const struct {
		const char *label;
		uint8_t idx;
		const char *in_hex;
		const char *exp_hex;
	} vecs[] = {
		{ "zero/0x21",      0x21, "00000000000000000000000000000000", "ef1dc8ff5629f474bfa3ee50aa7cf083" },
		{ "zero/fallback",  0x00, "00000000000000000000000000000000", "e81b240ad87f32292c24ac038289ab7d" },
		{ "allff/0x21",     0x21, "ffffffffffffffffffffffffffffffff", "6b4f5ff7d505110996ed6f0104272d06" },
		{ "allff/fallback", 0x05, "ffffffffffffffffffffffffffffffff", "3d1e3066616c8f436a288e7f10fcf586" },
		{ "hibits/0x21",    0x21, "808182838485868788898a8b8c8d8e8f", "70c9429238124155c73d071f86b8980f" },
		{ "hibits/fb",      0xff, "808182838485868788898a8b8c8d8e8f", "5e60878bb3f2148b69c4b3f3d0d3bf71" },
	};
	size_t i;
	for(i = 0; i < sizeof(vecs) / sizeof(vecs[0]); i++)
	{
		uint8_t p[5 + 26] = { 0 }, exp[16];
		memcpy(p, prov_hdr, 5);
		p[5 + 0] = 0xD9; p[5 + 1] = 0x0A;
		p[5 + 16] = 0x98; p[5 + 17] = 0x08; p[5 + 25] = vecs[i].idx;
		hex_decode(vecs[i].in_hex, card.cw, 16);
		hex_decode(vecs[i].exp_hex, exp, 16);
		if(test_via_run_ecm(&rdr, p, sizeof(p), &ea) != OK || memcmp(ea.cw, exp, 16) != 0)
		{
			report_mismatch("viaccess nano98", vecs[i].label, ea.cw, 16, vecs[i].exp_hex);
			failures++;
		}
	}

	/* Layouts 2 & 3, overlap precedence, false-positive guard, and truncation across all 3 layouts */
	{
		uint8_t exp21[16], exp21_e0[16], expfb[16];
		hex_decode("000102030405060708090a0b0c0d0e0f", card.cw, 16);
		hex_decode("e9d2db3a11a792b388f5498b7a62d5e9", exp21, 16);
		hex_decode("ca2224abf87ce6e39453f95651b118b9", expfb, 16);
		memcpy(exp21_e0, exp21, 16);
		test_via_apply_3des(&rdr, exp21_e0);

		/* Layout 2: D9/0A offset 19 (exact length 29) */
		uint8_t p_d9_19[5 + 29] = { 0 };
		memcpy(p_d9_19, prov_hdr, 5);
		p_d9_19[5 + 0] = 0xD9; p_d9_19[5 + 1] = 0x0A;
		p_d9_19[5 + 19] = 0x98; p_d9_19[5 + 20] = 0x08; p_d9_19[5 + 28] = 0x21;
		if(test_via_run_ecm(&rdr, p_d9_19, sizeof(p_d9_19), &ea) != OK || memcmp(ea.cw, exp21, 16) != 0)
			{ test_failf("viaccess nano98 D9 offset-19 layout failed"); failures++; }

		/* Layout 3: E0/02 offset 4 (exact length 14, with valid CA28/3DES keys configured) */
		uint8_t p_e0_4[5 + 14] = { 0 };
		memcpy(p_e0_4, prov_hdr, 5);
		p_e0_4[5 + 0] = 0xE0; p_e0_4[5 + 1] = 0x02; p_e0_4[5 + 2] = 0x0F; p_e0_4[5 + 3] = 0x02;
		p_e0_4[5 + 4] = 0x98; p_e0_4[5 + 5] = 0x08; p_e0_4[5 + 13] = 0x21;
		if(test_via_run_ecm(&rdr, p_e0_4, sizeof(p_e0_4), &ea) != OK || memcmp(ea.cw, exp21_e0, 16) != 0)
			{ test_failf("viaccess nano98 E0 offset-4 layout failed"); failures++; }

		/* Overlap precedence (len 29: offset 16=0x21, offset 19=0x77 -> offset 19 wins) */
		uint8_t p_ovl[5 + 29] = { 0 };
		memcpy(p_ovl, p_d9_19, sizeof(p_ovl));
		p_ovl[5 + 16] = 0x98; p_ovl[5 + 17] = 0x08; p_ovl[5 + 25] = 0x21;
		p_ovl[5 + 28] = 0x77;
		if(test_via_run_ecm(&rdr, p_ovl, sizeof(p_ovl), &ea) != OK || memcmp(ea.cw, expfb, 16) != 0)
			{ test_failf("viaccess nano98 overlap precedence failed"); failures++; }

		/* False-positive guard (len 26: valid offset 16=0x21 containing 98 08 at 19..20) */
		if(test_via_run_ecm(&rdr, p_ovl, 5 + 26, &ea) != OK || memcmp(ea.cw, exp21, 16) != 0)
			{ test_failf("viaccess nano98 inner 98 08 false-rejected valid offset-16 payload"); failures++; }

		/* Truncation boundaries across all 3 layouts (including trailing 0x98 and truncated D9/0A) */
		const struct { const char *name; const uint8_t *buf; size_t len; } truncs[] = {
			{ "D9/0A len 11",       p_ovl,   5 + 11 },
			{ "D9@16 trailing 98",  p_ovl,   5 + 17 },
			{ "D9@16 header only",  p_ovl,   5 + 18 },
			{ "D9@16 len 25",       p_ovl,   5 + 25 },
			{ "D9@19 trailing 98",  p_d9_19, 5 + 20 },
			{ "D9@19 header only",  p_d9_19, 5 + 21 },
			{ "D9@19 len 28",       p_d9_19, 5 + 28 },
			{ "E0@4 trailing 98",   p_e0_4,  5 + 5  },
			{ "E0@4 header only",   p_e0_4,  5 + 6  },
			{ "E0@4 len 13",        p_e0_4,  5 + 13 },
		};
		for(i = 0; i < sizeof(truncs) / sizeof(truncs[0]); i++)
		{
			int prev_writes = card.ins88_calls;
			if(test_via_run_ecm(&rdr, truncs[i].buf, truncs[i].len, &ea) != ERROR ||
			   card.ins88_calls != prev_writes)
			{
				test_failf("viaccess nano98 truncation (%s) not rejected before I/O", truncs[i].name);
				failures++;
			}
		}
	}

	/* Candidate isolation: failed Nano 98 candidate followed by valid plain candidate */
	{
		uint8_t sub1[5 + 26] = { 0 }, sub2[5 + 18] = { 0 };
		uint8_t multi[2 + sizeof(sub1) + 2 + sizeof(sub2)], raw[16];
		hex_decode("000102030405060708090a0b0c0d0e0f", raw, 16);
		memcpy(card.cw, raw, 16);

		memcpy(sub1, prov_hdr, 5);
		sub1[5 + 0] = 0xD9; sub1[5 + 1] = 0x0A;
		sub1[5 + 16] = 0x98; sub1[5 + 17] = 0x08; sub1[5 + 25] = 0x21;

		memcpy(sub2, prov_hdr, 5);
		sub2[5 + 0] = 0xEA; sub2[5 + 1] = 0x10;

		size_t pos = 0;
		multi[pos++] = 0x80; multi[pos++] = (uint8_t)sizeof(sub1);
		memcpy(multi + pos, sub1, sizeof(sub1)); pos += sizeof(sub1);
		multi[pos++] = 0x80; multi[pos++] = (uint8_t)sizeof(sub2);
		memcpy(multi + pos, sub2, sizeof(sub2)); pos += sizeof(sub2);

		card.c0_calls = 0;
		card.fail_first_c0 = 1;
		if(test_via_run_ecm(&rdr, multi, pos, &ea) != OK || memcmp(ea.cw, raw, 16) != 0)
			{ test_failf("viaccess nano98 leaked state across failed candidate"); failures++; }
		card.fail_first_c0 = 0;
	}

	/* Combined processing order (D2/AES -> Nano 98 -> E0/3DES -> SubECM) & failed post-AES */
	{
		uint8_t aes_key[16], card_cw[16], expected[16], zero[16] = { 0 }, rw[16];
		AES_KEY ek;
		hex_decode("00112233445566778899aabbccddeeff", aes_key, 16);
		AES_set_encrypt_key(aes_key, 128, &ek);
		AES_encrypt(zero, card_cw, &ek);
		add_aes_entry(&rdr.aes_list, 0x0500, 0x030B00, 2, aes_key);

		/* Step 2 (D2/AES) -> 00..00 -> Step 3 (Nano 98 0x21) -> Step 4 (E0/3DES) -> Step 5 (SubECM) */
		hex_decode("ef1dc8ff5629f474bfa3ee50aa7cf083", expected, 16);
		test_via_apply_3des(&rdr, expected);
		memcpy(rw, expected, 16);
		memcpy(expected, rw + 4, 4);     memcpy(expected + 4, rw, 4);
		memcpy(expected + 8, rw + 12, 4); memcpy(expected + 12, rw + 8, 4);

		uint8_t p[4 + 9 + 26] = { 0 };
		p[0] = 0xD2; p[1] = 0x02; p[2] = 0x0d; p[3] = 0x02;
		p[4] = 0x40; p[5] = 0x07; p[6] = 0x03; p[7] = 0x0b; p[8] = 0x00;
		p[9] = 0x09; p[10] = 0x00; p[11] = 0x01; p[12] = 0x01;
		p[13 + 0] = 0xD9; p[13 + 1] = 0x0A;
		p[13 + 12] = 0xE0; p[13 + 13] = 0x02; p[13 + 14] = 0x0F; p[13 + 15] = 0x02;
		p[13 + 16] = 0x98; p[13 + 17] = 0x08; p[13 + 25] = 0x21;

		memcpy(card.cw, card_cw, 16);
		if(test_via_run_ecm(&rdr, p, sizeof(p), &ea) != OK || memcmp(ea.cw, expected, 16) != 0)
			{ test_failf("viaccess combined D2->Nano98->E0->SubECM order failed"); failures++; }

		/* Failed post-AES must return ERROR and preserve error msglog */
		aes_clear_entries(&rdr.aes_list);
		rdr.initCA28 = 0;
		if(test_via_run_ecm(&rdr, p, sizeof(p), &ea) != ERROR || strstr(ea.msglog, "Missing AES key") == NULL)
			{ test_failf("viaccess failed post-AES did not fail closed"); failures++; }
	}

	aes_clear_entries(&rdr.aes_list);
	NULLFREE(rdr.csystem_data);
	return failures;
}

static void test_via_build_long_sub(uint8_t out[9 + 18], uint16_t ecm_num, uint8_t ending)
{
	memset(out, 0, 9 + 18);
	out[0] = 0x40; out[1] = 0x07;
	out[2] = 0x03; out[3] = 0x0b; out[4] = 0x00;
	out[5] = 0x09;
	out[6] = (uint8_t)(ecm_num >> 8);
	out[7] = (uint8_t)(ecm_num & 0xFF);
	out[8] = ending;
	out[9] = 0xEA; out[10] = 0x10;
}

static int run_viaccess_ecmending_tests(void)
{
	static const struct s_cardreader mock_crdr = {
		.desc = "test-viaccess",
		.card_write = test_via_card_write,
	};
	static const uint8_t raw_atr[ATR_MAX_SIZE] = {
		0x3f, 0x77, 0x18, 0x00, 0x00, 0xc2, 0x14, 0x00, 0xc1, 0x68, 0x90, 0x00
	};
	int failures = 0;
	struct s_reader rdr;
	struct test_via_card card;
	ATR atr;
	struct s_ecm_answer ea;
	uint8_t raw_cw[16], swapped_cw[16];
	size_t i;

	/* 1. Config parser validation: genuine 0/1 option, default 0 on empty/invalid */
	{
		static const struct { const char *val; uint8_t exp; } cfg_cases[] = {
			{ "",    0 }, { "0",   0 }, { "1",  1 }, { " 1 ", 1 }, { " 0 ", 0 },
			{ "2",   0 }, { "-1",  0 }, { "01", 0 }, { "10",  0 }, { "1x",  0 }, { "abc", 0 },
		};
		memset(&rdr, 0, sizeof(rdr));
		snprintf(rdr.label, sizeof(rdr.label), "test-via-cfg");
		for(i = 0; i < sizeof(cfg_cases) / sizeof(cfg_cases[0]); i++)
		{
			char buf[16];
			snprintf(buf, sizeof(buf), "%s", cfg_cases[i].val);
			reader_set_ecmending(&rdr, (cfg_cases[i].exp == 0) ? 1 : 0); /* ensure handler actually writes it */
			chk_reader("ecmending", buf, &rdr);
			if(reader_get_ecmending(&rdr) != cfg_cases[i].exp)
			{
				test_failf("chk_reader(ecmending='%s') -> %u, expected %u",
					cfg_cases[i].val, reader_get_ecmending(&rdr), cfg_cases[i].exp);
				failures++;
			}
		}
	}

	hex_decode("00112233445566778899aabbccddeeff", raw_cw, 16);
	memcpy(swapped_cw, raw_cw + 4, 4);      memcpy(swapped_cw + 4, raw_cw, 4);
	memcpy(swapped_cw + 8, raw_cw + 12, 4); memcpy(swapped_cw + 12, raw_cw + 8, 4);

	/* 2. Card with reported number_ecm = 0x0567 */
	memset(&rdr, 0, sizeof(rdr));
	memset(&card, 0, sizeof(card));
	snprintf(rdr.label, sizeof(rdr.label), "test-via-end");
	rdr.crdr = &mock_crdr;
	rdr.crdr_data = &card;
	card.number_ecm = 0x0567;
	memcpy(card.cw, raw_cw, 16);

	if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
	   reader_viaccess.card_init(&rdr, &atr) != OK)
	{
		test_failf("viaccess card_init failed (number_ecm=0x0567)");
		NULLFREE(rdr.csystem_data);
		return failures + 1;
	}

	static const struct {
		uint8_t mode;
		uint16_t ecm_num;
		uint8_t ending;
		int32_t exp_rc;
		bool exp_swap;
	} sel_cases[] = {
		{ 0, 0x0567, 0x00, OK,    false },
		{ 0, 0x0567, 0x01, ERROR, false },
		{ 0, 0x0567, 0xFF, OK,    false },
		{ 0, 0x0567, 0x02, OK,    false },
		{ 0, 0x0568, 0x00, ERROR, false },
		{ 1, 0x0567, 0x00, ERROR, false },
		{ 1, 0x0567, 0x01, OK,    true  },
		{ 1, 0x0567, 0xFF, OK,    false },
		{ 1, 0x0567, 0x02, OK,    false },
		{ 1, 0x0568, 0x01, ERROR, false },
	};
	for(i = 0; i < sizeof(sel_cases) / sizeof(sel_cases[0]); i++)
	{
		uint8_t sub[9 + 18];
		int prev_writes = card.ins88_calls;
		int prev_fac = card.fac_calls;
		reader_set_ecmending(&rdr, sel_cases[i].mode);
		test_via_build_long_sub(sub, sel_cases[i].ecm_num, sel_cases[i].ending);
		int32_t rc = test_via_run_ecm(&rdr, sub, sizeof(sub), &ea);
		if(rc != sel_cases[i].exp_rc)
		{
			test_failf("ecmending=%u num=%04x end=%02x: rc=%d expected %d",
				sel_cases[i].mode, sel_cases[i].ecm_num, sel_cases[i].ending, rc, sel_cases[i].exp_rc);
			failures++;
		}
		else if(rc == OK)
		{
			const uint8_t *exp_cw = sel_cases[i].exp_swap ? swapped_cw : raw_cw;
			if(memcmp(ea.cw, exp_cw, 16) != 0)
			{
				test_failf("ecmending=%u end=%02x: unexpected CW swap state",
					sel_cases[i].mode, sel_cases[i].ending);
				failures++;
			}
		}
		else if(card.ins88_calls != prev_writes || card.fac_calls != prev_fac)
		{
			test_failf("ecmending=%u num=%04x end=%02x: skipped candidate triggered card I/O (ins88=%d fac=%d)",
				sel_cases[i].mode, sel_cases[i].ecm_num, sel_cases[i].ending,
				card.ins88_calls - prev_writes, card.fac_calls - prev_fac);
			failures++;
		}
	}

	/* 3. Multi-candidate long ECM with both ending 00 and ending 01 for 0x0567 */
	{
		uint8_t sub00[9 + 18], sub01[9 + 18], multi[2 + sizeof(sub00) + 2 + sizeof(sub01)];
		test_via_build_long_sub(sub00, 0x0567, 0x00);
		test_via_build_long_sub(sub01, 0x0567, 0x01);
		size_t pos = 0;
		multi[pos++] = 0x80; multi[pos++] = (uint8_t)sizeof(sub00);
		memcpy(multi + pos, sub00, sizeof(sub00)); pos += sizeof(sub00);
		multi[pos++] = 0x80; multi[pos++] = (uint8_t)sizeof(sub01);
		memcpy(multi + pos, sub01, sizeof(sub01)); pos += sizeof(sub01);

		reader_set_ecmending(&rdr, 0);
		if(test_via_run_ecm(&rdr, multi, pos, &ea) != OK || memcmp(ea.cw, raw_cw, 16) != 0)
			{ test_failf("ecmending=0 multi-candidate did not select ending 00"); failures++; }

		reader_set_ecmending(&rdr, 1);
		if(test_via_run_ecm(&rdr, multi, pos, &ea) != OK || memcmp(ea.cw, swapped_cw, 16) != 0)
			{ test_failf("ecmending=1 multi-candidate did not select ending 01 with swap"); failures++; }
	}

	/* 4. Short ECM (90 03) unaffected by ecmending=0 or 1 */
	{
		uint8_t short_ecm[5 + 18] = { 0 };
		short_ecm[0] = 0x90; short_ecm[1] = 0x03;
		short_ecm[2] = 0x03; short_ecm[3] = 0x0b; short_ecm[4] = 0x09;
		short_ecm[5] = 0xEA; short_ecm[6] = 0x10;
		for(i = 0; i < 2; i++)
		{
			reader_set_ecmending(&rdr, (uint8_t)i);
			if(test_via_run_ecm(&rdr, short_ecm, sizeof(short_ecm), &ea) != OK ||
			   memcmp(ea.cw, raw_cw, 16) != 0)
				{ test_failf("short ECM affected by ecmending=%zu", i); failures++; }
		}
	}

	NULLFREE(rdr.csystem_data);

	/* 5. Card without reported number_ecm (0): both ending 00 and 01 eligible in both modes */
	memset(&rdr, 0, sizeof(rdr));
	memset(&card, 0, sizeof(card));
	snprintf(rdr.label, sizeof(rdr.label), "test-via-nonum");
	rdr.crdr = &mock_crdr;
	rdr.crdr_data = &card;
	card.number_ecm = 0;
	memcpy(card.cw, raw_cw, 16);

	if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
	   reader_viaccess.card_init(&rdr, &atr) != OK)
	{
		test_failf("viaccess card_init failed (number_ecm=0)");
		NULLFREE(rdr.csystem_data);
		return failures + 1;
	}
	for(i = 0; i < 4; i++)
	{
		uint8_t sub[9 + 18];
		uint8_t mode = (uint8_t)(i >> 1);
		uint8_t ending = (uint8_t)(i & 1);
		reader_set_ecmending(&rdr, mode);
		test_via_build_long_sub(sub, 0x0567, ending);
		const uint8_t *exp_cw = (ending == 0x01) ? swapped_cw : raw_cw;
		if(test_via_run_ecm(&rdr, sub, sizeof(sub), &ea) != OK || memcmp(ea.cw, exp_cw, 16) != 0)
		{
			test_failf("number_ecm=0 ecmending=%u end=%02x failed", mode, ending);
			failures++;
		}
	}

	NULLFREE(rdr.csystem_data);
	return failures;
}

static bool test_via_schedules_zero(const struct s_reader *rdr)
{
	static const uint32_t zeros[32] = { 0 };
	return memcmp(rdr->key_schedule1, zeros, sizeof(zeros)) == 0 &&
	       memcmp(rdr->key_schedule2, zeros, sizeof(zeros)) == 0;
}

static int run_viaccess_e0_reset_tests(void)
{
	static const struct s_cardreader mock_crdr = {
		.desc = "test-viaccess",
		.card_write = test_via_card_write,
	};
	static const uint8_t raw_atr[ATR_MAX_SIZE] = {
		0x3f, 0x77, 0x18, 0x00, 0x00, 0xc2, 0x14, 0x00, 0xc1, 0x68, 0x90, 0x00
	};
	static const uint8_t boxkey[4] = { 0x11, 0x22, 0x33, 0x44 };
	uint8_t des_key[16], raw_cw[16], e0_cw[16];
	uint8_t e0_ecm[5 + 4 + 18] = { 0 };
	int failures = 0;
	struct s_reader rdr;
	struct test_via_card card;
	ATR atr;
	struct s_ecm_answer ea;

	hex_decode("133457799bbcdff10e329232ea6d0d73", des_key, 16);
	hex_decode("00112233445566778899aabbccddeeff", raw_cw, 16);

	e0_ecm[0] = 0x90; e0_ecm[1] = 0x03; e0_ecm[2] = 0x03; e0_ecm[3] = 0x0b; e0_ecm[4] = 0x09;
	e0_ecm[5] = 0xE0; e0_ecm[6] = 0x02; e0_ecm[7] = 0x0F; e0_ecm[8] = 0x02;
	e0_ecm[9] = 0xEA; e0_ecm[10] = 0x10;

	memset(&rdr, 0, sizeof(rdr));
	memset(&card, 0, sizeof(card));
	snprintf(rdr.label, sizeof(rdr.label), "test-via-e0");
	rdr.crdr = &mock_crdr;
	rdr.crdr_data = &card;
	memcpy(rdr.boxkey, boxkey, sizeof(boxkey));
	rdr.boxkey_length = sizeof(boxkey);
	memcpy(rdr.des_key, des_key, sizeof(des_key));
	rdr.des_key_length = sizeof(des_key);
	memcpy(card.cw, raw_cw, 16);

	/* 1. Initial card_init + card_info succeeds and activates CA 28 / E0 */
	if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
	   reader_viaccess.card_init(&rdr, &atr) != OK)
	{
		test_failf("viaccess E0 test: initial card_init failed");
		NULLFREE(rdr.csystem_data);
		return 1;
	}
	card.skip_info_issuers = true;
	if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 1 || test_via_schedules_zero(&rdr))
		{ test_failf("viaccess E0 test: initial card_info did not initialize CA 28"); failures++; }

	memcpy(e0_cw, raw_cw, 16);
	test_via_apply_3des(&rdr, e0_cw);
	if(test_via_run_ecm(&rdr, e0_ecm, sizeof(e0_ecm), &ea) != OK || memcmp(ea.cw, e0_cw, 16) != 0)
		{ test_failf("viaccess E0 test: initial E0 ECM did not apply 3DES"); failures++; }

	/* 2. Card reset via card_init clears E0 state and schedules while keeping configured keys */
	card.skip_info_issuers = false;
	NULLFREE(rdr.csystem_data);
	if(reader_viaccess.card_init(&rdr, &atr) != OK)
		{ test_failf("viaccess E0 test: reset card_init failed"); failures++; }
	if(rdr.initCA28 != 0 || !test_via_schedules_zero(&rdr))
		{ test_failf("viaccess E0 test: card_init left stale E0 readiness or schedules"); failures++; }
	if(rdr.boxkey_length != sizeof(boxkey) || memcmp(rdr.boxkey, boxkey, sizeof(boxkey)) != 0 ||
	   rdr.des_key_length != sizeof(des_key) || memcmp(rdr.des_key, des_key, sizeof(des_key)) != 0)
		{ test_failf("viaccess E0 test: card_init clobbered configured boxkey/des_key"); failures++; }

	/* 3. Early card_info failure leaves E0 inactive; subsequent E0 ECM must not run stale 3DES */
	card.fail_ins24 = true;
	if(reader_viaccess.card_info(&rdr) != ERROR)
		{ test_failf("viaccess E0 test: expected early card_info failure"); failures++; }
	if(rdr.initCA28 != 0 || !test_via_schedules_zero(&rdr))
		{ test_failf("viaccess E0 test: failed card_info left E0 state non-zero"); failures++; }
	if(test_via_run_ecm(&rdr, e0_ecm, sizeof(e0_ecm), &ea) != OK ||
	   memcmp(ea.cw, raw_cw, 16) != 0 || strstr(ea.msglog, "no valid boxkey") == NULL)
		{ test_failf("viaccess E0 test: stale 3DES ran after reset + failed card_info"); failures++; }

	/* 4. Subsequent successful card_info re-enables CA 28 using preserved keys */
	card.fail_ins24 = false;
	card.skip_info_issuers = true;
	if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 1 || test_via_schedules_zero(&rdr))
		{ test_failf("viaccess E0 test: recovery card_info failed to re-enable CA 28"); failures++; }
	if(test_via_run_ecm(&rdr, e0_ecm, sizeof(e0_ecm), &ea) != OK || memcmp(ea.cw, e0_cw, 16) != 0)
		{ test_failf("viaccess E0 test: E0 ECM failed after CA 28 recovery"); failures++; }

	/* 5. Direct card_info refresh that fails early on a live card preserves active E0 state */
	card.fail_ins24 = true;
	if(reader_viaccess.card_info(&rdr) != ERROR || rdr.initCA28 != 1 || test_via_schedules_zero(&rdr))
		{ test_failf("viaccess E0 test: early live card_info failure clobbered active E0 state"); failures++; }
	if(test_via_run_ecm(&rdr, e0_ecm, sizeof(e0_ecm), &ea) != OK || memcmp(ea.cw, e0_cw, 16) != 0)
		{ test_failf("viaccess E0 test: E0 ECM failed after transient live card_info error"); failures++; }

	/* 6. Explicit CA 28 refusal (90 40) and truncated 1-byte CA 28 reply keep E0 inactive */
	card.fail_ins24 = false;
	if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 1)
		{ test_failf("viaccess E0 test: card_info before CA 28 refusal test failed"); failures++; }
	card.ca28_mode = 1;
	if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 0 || !test_via_schedules_zero(&rdr))
		{ test_failf("viaccess E0 test: CA 28 refusal left stale E0 state"); failures++; }
	if(test_via_run_ecm(&rdr, e0_ecm, sizeof(e0_ecm), &ea) != OK || memcmp(ea.cw, raw_cw, 16) != 0)
		{ test_failf("viaccess E0 test: 3DES ran after CA 28 refusal"); failures++; }

	card.ca28_mode = 0;
	if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 1)
		{ test_failf("viaccess E0 test: card_info before truncated CA 28 test failed"); failures++; }
	card.ca28_mode = 2;
	if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 0 || !test_via_schedules_zero(&rdr))
		{ test_failf("viaccess E0 test: truncated CA 28 reply left stale E0 state"); failures++; }
	card.ca28_mode = 0;

	/* 7. Oversized boxkey (>4) and short des_key (<16) skip CA 28 safely without over-read */
	{
		static const struct { uint8_t bk_len; uint8_t dk_len; } bad_lens[] = {
			{ 8,  16 },
			{ 16, 16 },
			{ 4,  8  },
		};
		size_t i;
		for(i = 0; i < sizeof(bad_lens) / sizeof(bad_lens[0]); i++)
		{
			int prev_ca28 = card.ca28_calls;
			rdr.boxkey_length = bad_lens[i].bk_len;
			rdr.des_key_length = bad_lens[i].dk_len;
			if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 0 ||
			   !test_via_schedules_zero(&rdr) || card.ca28_calls != prev_ca28)
			{
				test_failf("viaccess E0 test: invalid key lengths (%u/%u) should skip CA 28",
					bad_lens[i].bk_len, bad_lens[i].dk_len);
				failures++;
			}
		}
		rdr.boxkey_length = sizeof(boxkey);
		rdr.des_key_length = sizeof(des_key);
	}

	/* 8. card_done clears E0 state and schedules while keeping configured keys */
	if(reader_viaccess.card_info(&rdr) != OK || rdr.initCA28 != 1 || card.last_ca28_len != 9)
		{ test_failf("viaccess E0 test: card_info before card_done failed (ca28_len=%d)", card.last_ca28_len); failures++; }
	if(!reader_viaccess.card_done)
		{ test_failf("viaccess E0 test: reader_viaccess.card_done is NULL"); failures++; }
	else
	{
		reader_viaccess.card_done(&rdr);
		if(rdr.initCA28 != 0 || !test_via_schedules_zero(&rdr))
			{ test_failf("viaccess E0 test: card_done left stale E0 state"); failures++; }
		if(rdr.boxkey_length != sizeof(boxkey) || rdr.des_key_length != sizeof(des_key))
			{ test_failf("viaccess E0 test: card_done clobbered configured keys"); failures++; }
	}

	NULLFREE(rdr.csystem_data);
	return failures;
}

static struct test_via_counts test_via_snapshot_counts(const struct test_via_card *card)
{
	struct test_via_counts c;
	c.total = card->total_calls;
	c.prov_sel = card->prov_sel_calls;
	c.geo = card->geo_calls;
	c.ins88 = card->ins88_calls;
	c.c0 = card->c0_calls;
	c.fac = card->fac_calls;
	c.other = card->other_calls;
	return c;
}

static struct test_via_counts test_via_diff_counts(const struct test_via_counts *after,
	const struct test_via_counts *before)
{
	struct test_via_counts d;
	d.total = after->total - before->total;
	d.prov_sel = after->prov_sel - before->prov_sel;
	d.geo = after->geo - before->geo;
	d.ins88 = after->ins88 - before->ins88;
	d.c0 = after->c0 - before->c0;
	d.fac = after->fac - before->fac;
	d.other = after->other - before->other;
	return d;
}

static void test_via_prepare_capture(struct test_via_card *card)
{
	card->last_ins88_p3 = 0;
	card->last_ins88_len = 0;
	memset(card->last_ins88_payload, 0, sizeof(card->last_ins88_payload));
	card->last_ins88_payload_len = 0;
	card->ins88_len_error = false;
	card->trace_len = 0;
	card->trace_overflow = false;
	card->trace_enabled = true;
}

static size_t test_via_build_full_candidate(uint8_t out[TEST_VIA_LONG_CAND_BODY_LEN],
	uint16_t ecm_num, uint8_t ending, uint8_t marker)
{
	size_t pos = 0, i;

	/* Long provider field (9 bytes): 40 07 <prov:3> <key:1> <ecm_num:2> <ending:1> */
	out[pos++] = 0x40; out[pos++] = 0x07;
	out[pos++] = 0x03; out[pos++] = 0x0b; out[pos++] = 0x00;
	out[pos++] = 0x09;
	out[pos++] = (uint8_t)(ecm_num >> 8);
	out[pos++] = (uint8_t)(ecm_num & 0xFF);
	out[pos++] = ending;

	/* DE/04 (6 bytes) */
	out[pos++] = 0xDE; out[pos++] = 0x04;
	out[pos++] = marker;
	out[pos++] = (uint8_t)(marker ^ 0x01);
	out[pos++] = (uint8_t)(marker ^ 0x02);
	out[pos++] = (uint8_t)(marker ^ 0x03);

	/* E0/02 (4 bytes) */
	out[pos++] = 0xE0; out[pos++] = 0x02;
	out[pos++] = (uint8_t)(0x10 | (marker & 0x0F));
	out[pos++] = 0x02;

	/* Three E2/03 fields (15 bytes total) */
	for(i = 0; i < 3; i++)
	{
		out[pos++] = 0xE2; out[pos++] = 0x03;
		out[pos++] = (uint8_t)(marker + (uint8_t)(i * 3));
		out[pos++] = (uint8_t)(marker + (uint8_t)(i * 3 + 1));
		out[pos++] = (uint8_t)(marker + (uint8_t)(i * 3 + 2));
	}

	/* D8/3C opaque synthetic test data (62 bytes: 2 + 60) */
	out[pos++] = 0xD8; out[pos++] = 0x3C;
	for(i = 0; i < 60; i++)
	{
		out[pos++] = (uint8_t)(marker ^ (uint8_t)(0x40 + i));
	}

	/* EA/10 (18 bytes: 2 + 16) */
	out[pos++] = 0xEA; out[pos++] = 0x10;
	for(i = 0; i < 16; i++)
	{
		out[pos++] = (uint8_t)(marker + (uint8_t)(0x80 + i));
	}

	/* F0/08 (10 bytes: 2 + 8) */
	out[pos++] = 0xF0; out[pos++] = 0x08;
	for(i = 0; i < 8; i++)
	{
		out[pos++] = (uint8_t)(marker ^ (uint8_t)(0xC0 + i));
	}

	return pos;
}

static size_t test_via_build_full_pair(uint8_t out[TEST_VIA_LONG_PAIR_PAYLOAD_LEN],
	uint16_t ecm_num, uint8_t marker0, uint8_t marker1)
{
	size_t pos = 0, len;

	out[pos++] = 0x80;
	out[pos++] = TEST_VIA_LONG_CAND_BODY_LEN;
	len = test_via_build_full_candidate(out + pos, ecm_num, 0x00, marker0);
	if(len != TEST_VIA_LONG_CAND_BODY_LEN) { return 0; }
	pos += len;

	out[pos++] = 0x80;
	out[pos++] = TEST_VIA_LONG_CAND_BODY_LEN;
	len = test_via_build_full_candidate(out + pos, ecm_num, 0x01, marker1);
	if(len != TEST_VIA_LONG_CAND_BODY_LEN) { return 0; }
	pos += len;

	return pos;
}

static bool test_via_trace_matches_expected(const struct test_via_card *card, bool expect_prov,
	char *first_unexp, size_t first_unexp_sz)
{
	size_t exp_count = expect_prov ? 3 : 2;
	size_t i;

	for(i = 0; i < card->trace_len; i++)
	{
		const struct test_via_cmd_entry *e = &card->trace[i];
		bool ok = false;
		if(i < exp_count)
		{
			size_t slot = expect_prov ? i : (i + 1);
			if(slot == 0)
			{
				ok = (e->len == 8 && e->hdr[0] == 0xca && e->hdr[1] == 0xa4 && e->hdr[2] == 0x04);
			}
			else if(slot == 1)
			{
				ok = (e->len == 5 + TEST_VIA_LONG_CAND_SUBMIT_LEN && e->hdr[0] == 0xca && e->hdr[1] == 0x88);
			}
			else if(slot == 2)
			{
				ok = (e->len == 5 && e->hdr[0] == 0xca && e->hdr[1] == 0xc0 && e->hdr[4] == 0x12);
			}
		}
		if(!ok)
		{
			snprintf(first_unexp, first_unexp_sz, "#%zu %02X %02X %02X %02X %02X (len=%d)",
				i, e->hdr[0], e->hdr[1], e->hdr[2], e->hdr[3], e->hdr[4], e->len);
			return false;
		}
	}

	if(card->trace_overflow)
	{
		snprintf(first_unexp, first_unexp_sz, "trace overflow");
		return false;
	}
	if(card->trace_len != exp_count)
	{
		snprintf(first_unexp, first_unexp_sz, "none (only %zu/%zu commands)", card->trace_len, exp_count);
		return false;
	}
	snprintf(first_unexp, first_unexp_sz, "none");
	return true;
}

static void test_via_cleanup_mock(struct s_reader *rdr)
{
	if(reader_viaccess.card_done)
	{
		reader_viaccess.card_done(rdr);
	}
	NULLFREE(rdr->csystem_data);
}

static int test_via_init_e0_mock(struct s_reader *rdr, struct test_via_card *card,
	const char *label, uint16_t number_ecm, const uint8_t raw_cw[16],
	uint8_t e0_cw[16], uint8_t e0_swapped_cw[16])
{
	static const struct s_cardreader mock_crdr = {
		.desc = "test-viaccess",
		.card_write = test_via_card_write,
	};
	static const uint8_t raw_atr[ATR_MAX_SIZE] = {
		0x3f, 0x77, 0x18, 0x00, 0x00, 0xc2, 0x14, 0x00, 0xc1, 0x68, 0x90, 0x00
	};
	static const uint8_t boxkey[4] = { 0x11, 0x22, 0x33, 0x44 };
	uint8_t des_key[16];
	ATR atr;

	hex_decode("133457799bbcdff10e329232ea6d0d73", des_key, 16);

	memset(rdr, 0, sizeof(*rdr));
	memset(card, 0, sizeof(*card));
	snprintf(rdr->label, sizeof(rdr->label), "%s", label);
	rdr->crdr = &mock_crdr;
	rdr->crdr_data = card;
	memcpy(rdr->boxkey, boxkey, sizeof(boxkey));
	rdr->boxkey_length = sizeof(boxkey);
	memcpy(rdr->des_key, des_key, sizeof(des_key));
	rdr->des_key_length = sizeof(des_key);
	card->number_ecm = number_ecm;
	memcpy(card->cw, raw_cw, 16);

	if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
	   reader_viaccess.card_init(rdr, &atr) != OK)
	{
		test_failf("viaccess multi-candidate (%s): card_init failed", label);
		test_via_cleanup_mock(rdr);
		return 1;
	}

	card->skip_info_issuers = true;
	if(reader_viaccess.card_info(rdr) != OK || rdr->initCA28 != 1 || test_via_schedules_zero(rdr))
	{
		test_failf("viaccess multi-candidate (%s): card_info failed to initialize E0/CA 28", label);
		test_via_cleanup_mock(rdr);
		return 1;
	}

	memcpy(e0_cw, raw_cw, 16);
	test_via_apply_3des(rdr, e0_cw);
	memcpy(e0_swapped_cw, e0_cw + 4, 4);      memcpy(e0_swapped_cw + 4, e0_cw, 4);
	memcpy(e0_swapped_cw + 8, e0_cw + 12, 4); memcpy(e0_swapped_cw + 12, e0_cw + 8, 4);
	return 0;
}

static int run_viaccess_multicand_tests(void)
{
	int failures = 0;
	uint8_t raw_cw[16], e0_cw[16], e0_swapped_cw[16];
	uint8_t pair[TEST_VIA_LONG_PAIR_PAYLOAD_LEN];
	struct s_reader rdr;
	struct test_via_card card;
	struct s_ecm_answer ea;
	uint8_t mode;

	hex_decode("00112233445566778899aabbccddeeff", raw_cw, 16);

	/* Test 1: Complete 256-byte ECM (4-byte header + 252-byte payload) with two 124-byte candidates */
	{
		static const uint8_t cand_markers[2] = { 0xA1, 0x5B };
		size_t pair_len = test_via_build_full_pair(pair, 0x0567, cand_markers[0], cand_markers[1]);
		if(pair_len != sizeof(pair))
		{
			test_failf("viaccess 256-byte pair builder produced %zu bytes, expected %zu",
				pair_len, sizeof(pair));
			return 1;
		}

		if(test_via_init_e0_mock(&rdr, &card, "test-via-mc1", 0x0567, raw_cw, e0_cw, e0_swapped_cw) != 0)
		{
			return 1;
		}

		for(mode = 0; mode < 2; mode++)
		{
			const uint8_t *exp_slice = (mode == 0) ? (pair + 2 + 9) : (pair + 2 + TEST_VIA_LONG_CAND_BODY_LEN + 2 + 9);
			const uint8_t *other_slice = (mode == 0) ? (pair + 2 + TEST_VIA_LONG_CAND_BODY_LEN + 2 + 9) : (pair + 2 + 9);
			const uint8_t *exp_cw = (mode == 0) ? e0_cw : e0_swapped_cw;
			uint8_t exp_marker = cand_markers[mode];
			uint8_t other_marker = cand_markers[mode ^ 1];
			int exp_prov = (mode == 0) ? 1 : 0;
			int exp_total = exp_prov + 2;
			struct test_via_counts before, after, d;
			char first_unexp[64];
			bool trace_ok;
			int32_t rc;

			reader_set_ecmending(&rdr, mode);
			test_via_prepare_capture(&card);
			before = test_via_snapshot_counts(&card);
			rc = test_via_run_ecm(&rdr, pair, pair_len, &ea);
			after = test_via_snapshot_counts(&card);
			d = test_via_diff_counts(&after, &before);
			trace_ok = test_via_trace_matches_expected(&card, exp_prov == 1, first_unexp, sizeof(first_unexp));

			if(rc != OK || memcmp(ea.cw, exp_cw, 16) != 0)
			{
				test_failf("viaccess 256-byte ECM selector=%u: rc=%d (expected OK) or CW mismatch",
					(unsigned int)mode, rc);
				failures++;
			}
			if(ea.msglog[0] != '\0')
			{
				test_failf("viaccess 256-byte ECM selector=%u: unexpected stale msglog '%s'",
					(unsigned int)mode, ea.msglog);
				failures++;
			}
			if(card.ins88_len_error || card.trace_overflow)
			{
				test_failf("viaccess 256-byte ECM selector=%u: mock capture error (len_err=%d trace_ovf=%d)",
					(unsigned int)mode, card.ins88_len_error ? 1 : 0, card.trace_overflow ? 1 : 0);
				failures++;
			}
			if(d.prov_sel != exp_prov || d.geo != 0 || d.ins88 != 1 || d.c0 != 1 ||
			   d.fac != 0 || d.other != 0 || d.total != exp_total || !trace_ok)
			{
				test_failf("viaccess 256-byte ECM selector=%u: counts prov=%d(exp %d) geo=%d(exp 0) "
					"ins88=%d(exp 1) c0=%d(exp 1) fac=%d(exp 0) other=%d(exp 0) total=%d(exp %d) "
					"first_unexpected=%s",
					(unsigned int)mode, d.prov_sel, exp_prov, d.geo, d.ins88, d.c0,
					d.fac, d.other, d.total, exp_total, first_unexp);
				failures++;
			}
			if(card.last_ins88_p3 != TEST_VIA_LONG_CAND_SUBMIT_LEN ||
			   card.last_ins88_len != 5 + TEST_VIA_LONG_CAND_SUBMIT_LEN ||
			   card.last_ins88_payload_len != TEST_VIA_LONG_CAND_SUBMIT_LEN)
			{
				test_failf("viaccess 256-byte ECM selector=%u: length mismatch hdr_p3=%u cb_len=%d payload_len=%zu (expected %d/%d/%d)",
					(unsigned int)mode, (unsigned int)card.last_ins88_p3, card.last_ins88_len,
					card.last_ins88_payload_len, TEST_VIA_LONG_CAND_SUBMIT_LEN,
					5 + TEST_VIA_LONG_CAND_SUBMIT_LEN, TEST_VIA_LONG_CAND_SUBMIT_LEN);
				failures++;
			}
			else if(card.last_ins88_payload[0] != 0xDE || card.last_ins88_payload[1] != 0x04 ||
			        card.last_ins88_payload[TEST_VIA_LONG_CAND_SUBMIT_LEN - 10] != 0xF0 ||
			        card.last_ins88_payload[TEST_VIA_LONG_CAND_SUBMIT_LEN - 9] != 0x08 ||
			        card.last_ins88_payload[2] != exp_marker ||
			        card.last_ins88_payload[2] == other_marker ||
			        card.last_ins88_payload[TEST_VIA_LONG_CAND_SUBMIT_LEN - 8] != (uint8_t)(exp_marker ^ 0xC0) ||
			        memcmp(card.last_ins88_payload, exp_slice, TEST_VIA_LONG_CAND_SUBMIT_LEN) != 0 ||
			        memcmp(card.last_ins88_payload, other_slice, TEST_VIA_LONG_CAND_SUBMIT_LEN) == 0)
			{
				test_failf("viaccess 256-byte ECM selector=%u: submitted 115-byte body did not match selected candidate slice",
					(unsigned int)mode);
				failures++;
			}
		}

		test_via_cleanup_mock(&rdr);
	}

	/* Test 2: Successful repeated requests reuse provider cache and avoid extra card traffic */
	for(mode = 0; mode < 2; mode++)
	{
		unsigned int req;

		if(test_via_init_e0_mock(&rdr, &card, "test-via-mc2", 0x0567, raw_cw, e0_cw, e0_swapped_cw) != 0)
		{
			failures++;
			continue;
		}
		reader_set_ecmending(&rdr, mode);

		for(req = 1; req <= 3; req++)
		{
			uint8_t m0 = (uint8_t)(0x10 + req * 0x11);
			uint8_t m1 = (uint8_t)(0x80 + req * 0x11);
			size_t pair_len = test_via_build_full_pair(pair, 0x0567, m0, m1);
			const uint8_t *exp_slice = (mode == 0) ? (pair + 2 + 9) : (pair + 2 + TEST_VIA_LONG_CAND_BODY_LEN + 2 + 9);
			const uint8_t *exp_cw = (mode == 0) ? e0_cw : e0_swapped_cw;
			uint8_t exp_marker = (mode == 0) ? m0 : m1;
			int exp_prov = (req == 1) ? 1 : 0;
			int exp_total = (req == 1) ? 3 : 2;
			struct test_via_counts before, after, d;
			char first_unexp[64];
			bool trace_ok;
			int32_t rc;

			if(pair_len != sizeof(pair))
			{
				test_failf("viaccess traffic req=%u selector=%u: pair builder produced %zu bytes, expected %zu",
					req, (unsigned int)mode, pair_len, sizeof(pair));
				failures++;
				continue;
			}

			test_via_prepare_capture(&card);
			before = test_via_snapshot_counts(&card);
			rc = test_via_run_ecm(&rdr, pair, pair_len, &ea);
			after = test_via_snapshot_counts(&card);
			d = test_via_diff_counts(&after, &before);
			trace_ok = test_via_trace_matches_expected(&card, req == 1, first_unexp, sizeof(first_unexp));

			if(rc != OK || memcmp(ea.cw, exp_cw, 16) != 0 || ea.msglog[0] != '\0')
			{
				test_failf("viaccess traffic req=%u selector=%u: rc=%d (expected OK), CW mismatch, or stale msglog",
					req, (unsigned int)mode, rc);
				failures++;
			}
			if(card.ins88_len_error || card.trace_overflow ||
			   d.prov_sel != exp_prov || d.geo != 0 || d.ins88 != 1 || d.c0 != 1 ||
			   d.fac != 0 || d.other != 0 || d.total != exp_total || !trace_ok)
			{
				test_failf("viaccess traffic req=%u selector=%u: "
					"expected [prov=%d geo=0 ins88=1 c0=1 fac=0 other=0 total=%d] "
					"got [prov=%d geo=%d ins88=%d c0=%d fac=%d other=%d total=%d] "
					"first_unexpected=%s",
					req, (unsigned int)mode, exp_prov, exp_total,
					d.prov_sel, d.geo, d.ins88, d.c0, d.fac, d.other, d.total,
					first_unexp);
				failures++;
			}
			if(card.last_ins88_p3 != TEST_VIA_LONG_CAND_SUBMIT_LEN ||
			   card.last_ins88_len != 5 + TEST_VIA_LONG_CAND_SUBMIT_LEN ||
			   card.last_ins88_payload_len != TEST_VIA_LONG_CAND_SUBMIT_LEN ||
			   card.last_ins88_payload[2] != exp_marker ||
			   card.last_ins88_payload[TEST_VIA_LONG_CAND_SUBMIT_LEN - 8] != (uint8_t)(exp_marker ^ 0xC0) ||
			   memcmp(card.last_ins88_payload, exp_slice, TEST_VIA_LONG_CAND_SUBMIT_LEN) != 0)
			{
				test_failf("viaccess traffic req=%u selector=%u: new marker %02X did not reach mock intact",
					req, (unsigned int)mode, (unsigned int)exp_marker);
				failures++;
			}
		}

		test_via_cleanup_mock(&rdr);
	}

	return failures;
}

static int run_viaccess_cache_edge_tests(void)
{
	static const struct s_cardreader mock_crdr = {
		.desc = "test-viaccess",
		.card_write = test_via_card_write,
	};
	static const uint8_t raw_atr[ATR_MAX_SIZE] = {
		0x3f, 0x77, 0x18, 0x00, 0x00, 0xc2, 0x14, 0x00, 0xc1, 0x68, 0x90, 0x00
	};
	int failures = 0;
	struct s_reader rdr;
	struct test_via_card card;
	ATR atr;
	struct s_ecm_answer ea;
	uint8_t raw_cw[16];

	hex_decode("00112233445566778899aabbccddeeff", raw_cw, 16);

	/* 1. Provider 000000 must still trigger initial CA A4, reuse cache, and re-select after rejection */
	{
		uint8_t ecm0[5 + 18] = { 0 };
		ecm0[0] = 0x90; ecm0[1] = 0x03; ecm0[2] = 0x00; ecm0[3] = 0x00; ecm0[4] = 0x09;
		ecm0[5] = 0xEA; ecm0[6] = 0x10;

		memset(&rdr, 0, sizeof(rdr));
		memset(&card, 0, sizeof(card));
		snprintf(rdr.label, sizeof(rdr.label), "test-via-p0");
		rdr.crdr = &mock_crdr;
		rdr.crdr_data = &card;
		card.use_prov0 = true;
		memcpy(card.cw, raw_cw, 16);

		if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
		   reader_viaccess.card_init(&rdr, &atr) != OK)
		{
			test_failf("viaccess cache edge: card_init failed for provider 000000");
			test_via_cleanup_mock(&rdr);
			return 1;
		}

		if(test_via_run_ecm(&rdr, ecm0, sizeof(ecm0), &ea) != OK ||
		   card.prov_sel_calls != 1 || memcmp(ea.cw, raw_cw, 16) != 0)
			{ test_failf("viaccess cache edge: provider 000000 first ECM missed CA A4 (prov_sel=%d)", card.prov_sel_calls); failures++; }

		if(test_via_run_ecm(&rdr, ecm0, sizeof(ecm0), &ea) != OK || card.prov_sel_calls != 1)
			{ test_failf("viaccess cache edge: provider 000000 second ECM did not reuse cache (prov_sel=%d)", card.prov_sel_calls); failures++; }

		card.c0_calls = 0;
		card.fail_first_c0 = 1;
		if(test_via_run_ecm(&rdr, ecm0, sizeof(ecm0), &ea) != ERROR)
			{ test_failf("viaccess cache edge: expected rejected ECM for provider 000000"); failures++; }
		card.fail_first_c0 = 0;

		if(test_via_run_ecm(&rdr, ecm0, sizeof(ecm0), &ea) != OK || card.prov_sel_calls != 2)
			{ test_failf("viaccess cache edge: provider 000000 did not re-select after rejection (prov_sel=%d)", card.prov_sel_calls); failures++; }

		test_via_cleanup_mock(&rdr);
	}

	/* 2. Geo cache (CA F8) hit/miss, geo_keynr change, and insf8 transport-error full reset */
	/* 3. Short ECM key #1 does not trigger SubECM CW swap */
	/* 4. D2 pre-AES 0b/0f without EA 10 */
	{
		memset(&rdr, 0, sizeof(rdr));
		memset(&card, 0, sizeof(card));
		snprintf(rdr.label, sizeof(rdr.label), "test-via-geo");
		rdr.crdr = &mock_crdr;
		rdr.crdr_data = &card;
		memcpy(card.cw, raw_cw, 16);

		if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
		   reader_viaccess.card_init(&rdr, &atr) != OK)
		{
			test_failf("viaccess cache edge: card_init failed for geo/D2 tests");
			test_via_cleanup_mock(&rdr);
			return failures + 1;
		}

		uint8_t geo_ecm[5 + 4 + 18] = { 0 };
		geo_ecm[0] = 0x90; geo_ecm[1] = 0x03; geo_ecm[2] = 0x03; geo_ecm[3] = 0x0b; geo_ecm[4] = 0x09;
		geo_ecm[5] = 0x9F; geo_ecm[6] = 0x02; geo_ecm[7] = 0x11; geo_ecm[8] = 0x22;
		geo_ecm[9] = 0xEA; geo_ecm[10] = 0x10;

		if(test_via_run_ecm(&rdr, geo_ecm, sizeof(geo_ecm), &ea) != OK ||
		   card.prov_sel_calls != 1 || card.geo_calls != 1)
			{ test_failf("viaccess cache edge: initial geo ECM prov=%d geo=%d", card.prov_sel_calls, card.geo_calls); failures++; }

		/* Same geo + same keynr -> cache hit */
		if(test_via_run_ecm(&rdr, geo_ecm, sizeof(geo_ecm), &ea) != OK ||
		   card.prov_sel_calls != 1 || card.geo_calls != 1)
			{ test_failf("viaccess cache edge: identical geo ECM missed cache (prov=%d geo=%d)", card.prov_sel_calls, card.geo_calls); failures++; }

		/* Same geo + different keynr -> re-sends CA F8 only */
		geo_ecm[4] = 0x08;
		if(test_via_run_ecm(&rdr, geo_ecm, sizeof(geo_ecm), &ea) != OK ||
		   card.prov_sel_calls != 1 || card.geo_calls != 2)
			{ test_failf("viaccess cache edge: keynr change did not refresh CA F8 (prov=%d geo=%d)", card.prov_sel_calls, card.geo_calls); failures++; }

		/* Transport error on CA F8 must clear provid_valid too */
		geo_ecm[8] = 0x33;
		card.fail_insf8 = true;
		if(test_via_run_ecm(&rdr, geo_ecm, sizeof(geo_ecm), &ea) != ERROR)
			{ test_failf("viaccess cache edge: insf8 transport error did not return ERROR"); failures++; }
		card.fail_insf8 = false;
		if(test_via_run_ecm(&rdr, geo_ecm, sizeof(geo_ecm), &ea) != OK ||
		   card.prov_sel_calls != 2 || card.geo_calls != 4)
			{ test_failf("viaccess cache edge: insf8 error did not reset full cache (prov=%d geo=%d)", card.prov_sel_calls, card.geo_calls); failures++; }

		/* Short ECM with key #1 must NOT swap CW */
		uint8_t short_k1[5 + 18] = { 0 };
		short_k1[0] = 0x90; short_k1[1] = 0x03; short_k1[2] = 0x03; short_k1[3] = 0x0b; short_k1[4] = 0x01;
		short_k1[5] = 0xEA; short_k1[6] = 0x10;
		if(test_via_run_ecm(&rdr, short_k1, sizeof(short_k1), &ea) != OK || memcmp(ea.cw, raw_cw, 16) != 0)
			{ test_failf("viaccess cache edge: short ECM with key #1 unexpectedly swapped CW"); failures++; }

		/* D2 0x0b without EA 10: allowed when no transform runs (no aes_list or FF dummy key), rejected when real key or 0x0f */
		uint8_t d2_0b_no_ea[4 + 5 + 10] = { 0 };
		d2_0b_no_ea[0] = 0xD2; d2_0b_no_ea[1] = 0x02; d2_0b_no_ea[2] = 0x0b; d2_0b_no_ea[3] = 0x02;
		d2_0b_no_ea[4] = 0x90; d2_0b_no_ea[5] = 0x03; d2_0b_no_ea[6] = 0x03; d2_0b_no_ea[7] = 0x0b; d2_0b_no_ea[8] = 0x09;
		d2_0b_no_ea[9] = 0xF0; d2_0b_no_ea[10] = 0x08;

		/* No aes_list: reaches card, preserves Missing AES key msglog */
		if(test_via_run_ecm(&rdr, d2_0b_no_ea, sizeof(d2_0b_no_ea), &ea) != OK ||
		   strstr(ea.msglog, "Missing AES key") == NULL)
			{ test_failf("viaccess cache edge: D2 0b without EA 10 and no aes_list failed"); failures++; }

		/* FF dummy key (card decrypts itself): reaches card cleanly */
		uint8_t dummy_ff[16];
		memset(dummy_ff, 0xFF, sizeof(dummy_ff));
		add_aes_entry(&rdr.aes_list, 0x0500, 0x030B00, 2, dummy_ff);
		if(test_via_run_ecm(&rdr, d2_0b_no_ea, sizeof(d2_0b_no_ea), &ea) != OK || ea.msglog[0] != '\0')
			{ test_failf("viaccess cache edge: D2 0b without EA 10 and FF dummy key failed"); failures++; }
		aes_clear_entries(&rdr.aes_list);

		/* Real AES key: rejected before CA 88 with msglog set */
		uint8_t real_aes[16];
		hex_decode("00112233445566778899aabbccddeeff", real_aes, 16);
		add_aes_entry(&rdr.aes_list, 0x0500, 0x030B00, 2, real_aes);
		int prev_ins88 = card.ins88_calls;
		if(test_via_run_ecm(&rdr, d2_0b_no_ea, sizeof(d2_0b_no_ea), &ea) != ERROR ||
		   card.ins88_calls != prev_ins88 || strstr(ea.msglog, "missing EA/10") == NULL)
			{ test_failf("viaccess cache edge: D2 0b without EA 10 and real key not rejected cleanly"); failures++; }

		/* D2 0x0f without EA 10: always rejected before CA 88 with msglog set */
		d2_0b_no_ea[2] = 0x0f;
		prev_ins88 = card.ins88_calls;
		if(test_via_run_ecm(&rdr, d2_0b_no_ea, sizeof(d2_0b_no_ea), &ea) != ERROR ||
		   card.ins88_calls != prev_ins88 || strstr(ea.msglog, "missing EA/10") == NULL)
			{ test_failf("viaccess cache edge: D2 0f without EA 10 not rejected cleanly"); failures++; }

		aes_clear_entries(&rdr.aes_list);
		test_via_cleanup_mock(&rdr);
	}

	/* 5. Deferred number_ecm refresh: fallback candidate must still run even if FAC would fail */
	{
		uint8_t sub1[9 + 18], sub2[9 + 18], multi[2 + sizeof(sub1) + 2 + sizeof(sub2)];
		test_via_build_long_sub(sub1, 0x0567, 0x00);
		test_via_build_long_sub(sub2, 0x0567, 0xFF);
		size_t pos = 0;
		multi[pos++] = 0x80; multi[pos++] = (uint8_t)sizeof(sub1);
		memcpy(multi + pos, sub1, sizeof(sub1)); pos += sizeof(sub1);
		multi[pos++] = 0x80; multi[pos++] = (uint8_t)sizeof(sub2);
		memcpy(multi + pos, sub2, sizeof(sub2)); pos += sizeof(sub2);

		memset(&rdr, 0, sizeof(rdr));
		memset(&card, 0, sizeof(card));
		snprintf(rdr.label, sizeof(rdr.label), "test-via-defer");
		rdr.crdr = &mock_crdr;
		rdr.crdr_data = &card;
		card.number_ecm = 0x0567;
		memcpy(card.cw, raw_cw, 16);

		if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
		   reader_viaccess.card_init(&rdr, &atr) != OK)
		{
			test_failf("viaccess cache edge: card_init failed for deferred refresh test");
			test_via_cleanup_mock(&rdr);
			return failures + 1;
		}
		card.skip_info_issuers = true;
		if(reader_viaccess.card_info(&rdr) != OK)
		{
			test_failf("viaccess cache edge: card_info failed for deferred refresh test");
			test_via_cleanup_mock(&rdr);
			return failures + 1;
		}

		card.fac_calls = 0;
		card.ins88_calls = 0;
		card.c0_calls = 0;
		card.fail_first_c0 = 1;
		card.fail_fac = true;
		if(test_via_run_ecm(&rdr, multi, pos, &ea) != OK ||
		   card.ins88_calls != 2 || card.fac_calls != 0 || memcmp(ea.cw, raw_cw, 16) != 0)
		{
			test_failf("viaccess cache edge: deferred refresh failed fallback (ins88=%d fac=%d)",
				card.ins88_calls, card.fac_calls);
			failures++;
		}

		/* 6. All eligible candidates rejected -> post-loop refresh + single retry succeeds, re-arming cooldown */
		{
			uint8_t rot1[9 + 18], rot2[9 + 18], rot_multi[2 + sizeof(rot1) + 2 + sizeof(rot2)];
			test_via_build_long_sub(rot1, 0x0567, 0x00);
			test_via_build_long_sub(rot2, 0x0568, 0x00);
			size_t rpos = 0;
			rot_multi[rpos++] = 0x80; rot_multi[rpos++] = (uint8_t)sizeof(rot1);
			memcpy(rot_multi + rpos, rot1, sizeof(rot1)); rpos += sizeof(rot1);
			rot_multi[rpos++] = 0x80; rot_multi[rpos++] = (uint8_t)sizeof(rot2);
			memcpy(rot_multi + rpos, rot2, sizeof(rot2)); rpos += sizeof(rot2);

			card.fail_fac = false;
			card.number_ecm = 0x0568; /* card rotated after init */
			card.fac_calls = 0;
			card.ins88_calls = 0;
			card.c0_calls = 0;
			card.fail_first_c0 = 1;
			if(test_via_run_ecm(&rdr, rot_multi, rpos, &ea) != OK ||
			   card.fac_calls != 1 || card.ins88_calls != 2 ||
			   ea.msglog[0] != '\0' || memcmp(ea.cw, raw_cw, 16) != 0)
			{
				test_failf("viaccess cache edge: post-rejection refresh+retry failed (fac=%d ins88=%d msg='%s')",
					card.fac_calls, card.ins88_calls, ea.msglog);
				failures++;
			}

			/* Cooldown must now be active again: mismatched ECM must not query FAC */
			uint8_t mism[9 + 18];
			test_via_build_long_sub(mism, 0x0569, 0x00);
			card.fail_first_c0 = 0;
			if(test_via_run_ecm(&rdr, mism, sizeof(mism), &ea) != ERROR || card.fac_calls != 1)
			{
				test_failf("viaccess cache edge: cooldown did not re-arm after refresh (fac=%d)", card.fac_calls);
				failures++;
			}
		}

		/* 7. Skipped candidate followed by trailing 00 00 -> refresh + retry succeeds */
		{
			uint8_t pad_sub[9 + 18], pad_ecm[2 + sizeof(pad_sub) + 2];
			test_via_build_long_sub(pad_sub, 0x0569, 0x00);
			pad_ecm[0] = 0x80; pad_ecm[1] = (uint8_t)sizeof(pad_sub);
			memcpy(pad_ecm + 2, pad_sub, sizeof(pad_sub));
			pad_ecm[2 + sizeof(pad_sub)] = 0x00;
			pad_ecm[3 + sizeof(pad_sub)] = 0x00;

			if(reader_viaccess.card_info(&rdr) != OK)
				{ test_failf("viaccess cache edge: card_info failed before trailing-00 refresh test"); failures++; }
			card.number_ecm = 0x0569;
			card.fac_calls = 0;
			card.ins88_calls = 0;
			card.c0_calls = 0;
			card.fail_first_c0 = 0;
			if(test_via_run_ecm(&rdr, pad_ecm, sizeof(pad_ecm), &ea) != OK ||
			   card.fac_calls != 1 || card.ins88_calls != 1 || memcmp(ea.cw, raw_cw, 16) != 0)
			{
				test_failf("viaccess cache edge: trailing-00 refresh+retry failed (fac=%d ins88=%d)",
					card.fac_calls, card.ins88_calls);
				failures++;
			}
		}

		/* 8. Mid-ECM ecmending mutation must not affect remaining candidates in the same request */
		{
			uint8_t snap1[9 + 18], snap2[9 + 18], snap_multi[2 + sizeof(snap1) + 2 + sizeof(snap2)];
			test_via_build_long_sub(snap1, 0x0569, 0x00);
			test_via_build_long_sub(snap2, 0x0569, 0x00);
			size_t spos = 0;
			snap_multi[spos++] = 0x80; snap_multi[spos++] = (uint8_t)sizeof(snap1);
			memcpy(snap_multi + spos, snap1, sizeof(snap1)); spos += sizeof(snap1);
			snap_multi[spos++] = 0x80; snap_multi[spos++] = (uint8_t)sizeof(snap2);
			memcpy(snap_multi + spos, snap2, sizeof(snap2)); spos += sizeof(snap2);

			reader_set_ecmending(&rdr, 0);
			card.ins88_calls = 0;
			card.c0_calls = 0;
			card.fail_first_c0 = 1;
			card.mutate_ecmending_on_c0 = 2; /* flip to 1 on first C0 rejection */
			if(test_via_run_ecm(&rdr, snap_multi, spos, &ea) != OK ||
			   card.ins88_calls != 2 || reader_get_ecmending(&rdr) != 1 ||
			   memcmp(ea.cw, raw_cw, 16) != 0)
			{
				test_failf("viaccess cache edge: mid-ECM ecmending mutation broke snapshot (ins88=%d end=%u)",
					card.ins88_calls, reader_get_ecmending(&rdr));
				failures++;
			}
			card.mutate_ecmending_on_c0 = 0;

			/* Also verify the snapshot is retained across an ECM-number refresh retry */
			uint8_t rsnap1[9 + 18], rsnap2[9 + 18], rsnap_multi[2 + sizeof(rsnap1) + 2 + sizeof(rsnap2)];
			test_via_build_long_sub(rsnap1, 0x0569, 0x00);
			test_via_build_long_sub(rsnap2, 0x056B, 0x00);
			size_t rspos = 0;
			rsnap_multi[rspos++] = 0x80; rsnap_multi[rspos++] = (uint8_t)sizeof(rsnap1);
			memcpy(rsnap_multi + rspos, rsnap1, sizeof(rsnap1)); rspos += sizeof(rsnap1);
			rsnap_multi[rspos++] = 0x80; rsnap_multi[rspos++] = (uint8_t)sizeof(rsnap2);
			memcpy(rsnap_multi + rspos, rsnap2, sizeof(rsnap2)); rspos += sizeof(rsnap2);

			if(reader_viaccess.card_info(&rdr) != OK)
				{ test_failf("viaccess cache edge: card_info failed before retry-snapshot test"); failures++; }
			reader_set_ecmending(&rdr, 0);
			card.number_ecm = 0x056B;
			card.fac_calls = 0;
			card.ins88_calls = 0;
			card.c0_calls = 0;
			card.fail_first_c0 = 1;
			card.mutate_ecmending_on_c0 = 2;
			if(test_via_run_ecm(&rdr, rsnap_multi, rspos, &ea) != OK ||
			   card.fac_calls != 1 || card.ins88_calls != 2 || reader_get_ecmending(&rdr) != 1 ||
			   memcmp(ea.cw, raw_cw, 16) != 0)
			{
				test_failf("viaccess cache edge: retry did not retain snapshotted ecmending (fac=%d ins88=%d end=%u)",
					card.fac_calls, card.ins88_calls, reader_get_ecmending(&rdr));
				failures++;
			}
			card.mutate_ecmending_on_c0 = 0;
			reader_set_ecmending(&rdr, 0);
		}

		/* 9. Direct viaccess_do_emm: encrypted CA 1C status codes and 98 00 unconditional refresh */
		{
			EMM_PACKET ep;
			static const uint8_t emm_payload[] = {
				0x90, 0x03, 0x03, 0x0b, 0x09,
				0x92, 0x08, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
				0x81, 0x02, 0xaa, 0xbb,
				0xf0, 0x08, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
			};
			memset(&ep, 0, sizeof(ep));
			ep.type = GLOBAL;
			ep.emm[0] = 0x8a;
			ep.emm[1] = 0x70;
			ep.emm[2] = (uint8_t)sizeof(emm_payload);
			memcpy(ep.emm + 3, emm_payload, sizeof(emm_payload));
			ep.emmlen = (int16_t)(3 + sizeof(emm_payload));

			/* 90 00 -> written (1) */
			card.emm_sw1 = 0x90; card.emm_sw2 = 0x00;
			if(reader_viaccess.do_emm(&rdr, &ep) != 1)
				{ test_failf("viaccess EMM: CA 1C 90 00 did not return 1"); failures++; }

			/* 90 40 -> skipped (2) */
			card.emm_sw1 = 0x90; card.emm_sw2 = 0x40;
			if(reader_viaccess.do_emm(&rdr, &ep) != 2)
				{ test_failf("viaccess EMM: CA 1C 90 40 did not return 2 (skipped)"); failures++; }

			/* 90 02 -> error (0) */
			card.emm_sw1 = 0x90; card.emm_sw2 = 0x02;
			if(reader_viaccess.do_emm(&rdr, &ep) != 0)
				{ test_failf("viaccess EMM: CA 1C 90 02 did not return 0 (error)"); failures++; }

			/* 98 00 -> written (1) + unconditional number_ecm refresh even during cooldown */
			card.number_ecm = 0x056A;
			card.fac_calls = 0;
			card.emm_sw1 = 0x98; card.emm_sw2 = 0x00;
			if(reader_viaccess.do_emm(&rdr, &ep) != 1 || card.fac_calls != 1)
				{ test_failf("viaccess EMM: CA 1C 98 00 did not refresh number_ecm (fac=%d)", card.fac_calls); failures++; }

			/* Next ECM with new number_ecm 0x056A succeeds immediately */
			uint8_t new_sub[9 + 18];
			test_via_build_long_sub(new_sub, 0x056A, 0x00);
			card.c0_calls = 0;
			card.fail_first_c0 = 0;
			if(test_via_run_ecm(&rdr, new_sub, sizeof(new_sub), &ea) != OK || memcmp(ea.cw, raw_cw, 16) != 0)
				{ test_failf("viaccess EMM: ECM with refreshed number_ecm 0x056A failed"); failures++; }
		}

		test_via_cleanup_mock(&rdr);
	}

	/* 10. Direct viaccess_do_emm with provider 000000 selects via CA A4 */
	{
		EMM_PACKET ep;
		static const uint8_t emm_p0[] = {
			0x90, 0x03, 0x00, 0x00, 0x09,
			0x92, 0x08, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
			0x81, 0x02, 0xaa, 0xbb,
			0xf0, 0x08, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
		};
		memset(&rdr, 0, sizeof(rdr));
		memset(&card, 0, sizeof(card));
		snprintf(rdr.label, sizeof(rdr.label), "test-via-emmp0");
		rdr.crdr = &mock_crdr;
		rdr.crdr_data = &card;
		card.use_prov0 = true;
		card.emm_sw1 = 0x90; card.emm_sw2 = 0x00;

		if(ATR_InitFromArray(&atr, raw_atr, 12) != ATR_OK ||
		   reader_viaccess.card_init(&rdr, &atr) != OK)
		{
			test_failf("viaccess cache edge: card_init failed for provider 000000 EMM test");
			test_via_cleanup_mock(&rdr);
			return failures + 1;
		}
		memset(&ep, 0, sizeof(ep));
		ep.type = GLOBAL;
		ep.emm[0] = 0x8a; ep.emm[1] = 0x70; ep.emm[2] = (uint8_t)sizeof(emm_p0);
		memcpy(ep.emm + 3, emm_p0, sizeof(emm_p0));
		ep.emmlen = (int16_t)(3 + sizeof(emm_p0));
		if(reader_viaccess.do_emm(&rdr, &ep) != 1 || card.prov_sel_calls != 1)
		{
			test_failf("viaccess EMM: provider 000000 did not select via CA A4 (prov_sel=%d)", card.prov_sel_calls);
			failures++;
		}
		test_via_cleanup_mock(&rdr);
	}

	return failures;
}
#endif
#endif

/* ========================================================================= */
/*  Crypto: DES / 3DES, IDEA, RC6, Bignum                                    */
/* ========================================================================= */

#ifdef TEST_HAS_DES
static int run_des_tests(void)
{
	int failures = 0;

	/* DES ECB single block (FIPS 81 / Stallings) */
	uint8_t s_key[8], s_pt[8], s_ct[8], b8[8];
	hex_decode("133457799bbcdff1", s_key, 8);
	hex_decode("0123456789abcdef", s_pt, 8);
	hex_decode("85e813540f0ab405", s_ct, 8);

	memcpy(b8, s_pt, 8);
	des_ecb_encrypt(b8, s_key, 8);
	if(memcmp(b8, s_ct, 8) != 0)
		{ report_mismatch("DES-ECB enc", "Stallings", b8, 8, "85e813540f0ab405"); failures++; }
	memcpy(b8, s_ct, 8);
	des_ecb_decrypt(b8, s_key, 8);
	if(memcmp(b8, s_pt, 8) != 0)
		{ report_mismatch("DES-ECB dec", "Stallings", b8, 8, "0123456789abcdef"); failures++; }

	/* DES-CBC KAT (verified against OpenSSL des-cbc) */
	{
		uint8_t key[8], iv[8], iv_w[8], pt[16], expct[16], buf[16];
		hex_decode("0123456789abcdef", key, 8);
		hex_decode("1234567890abcdef", iv, 8);
		hex_decode("00000000000000001111111111111111", pt, 16);
		hex_decode("bd661569ae874e2564ac6b48fd53b66d", expct, 16);

		memcpy(buf, pt, 16); memcpy(iv_w, iv, 8);
		des_cbc_encrypt(buf, iv_w, key, 16);
		if(memcmp(buf, expct, 16) != 0)
			{ report_mismatch("DES-CBC enc", "KAT", buf, 16, "bd661569ae874e2564ac6b48fd53b66d"); failures++; }

		memcpy(buf, expct, 16); memcpy(iv_w, iv, 8);
		des_cbc_decrypt(buf, iv_w, key, 16);
		if(memcmp(buf, pt, 16) != 0)
			{ report_mismatch("DES-CBC dec", "KAT", buf, 16, "00000000000000001111111111111111"); failures++; }
	}

	/* 3DES-EDE2-CBC KAT (verified against OpenSSL des-ede-cbc) */
	{
		uint8_t k1[8], k2[8], iv[8], iv_w[8], pt[16], expct[16], buf[16];
		hex_decode("0123456789abcdef", k1, 8);
		hex_decode("fedcba9876543210", k2, 8);
		hex_decode("a1b2c3d4e5f6a7b8", iv, 8);
		hex_decode("00000000000000001111111111111111", pt, 16);
		hex_decode("1da2ecb423be00f72e9fb046777c3ca9", expct, 16);

		memcpy(buf, pt, 16); memcpy(iv_w, iv, 8);
		des_ede2_cbc_encrypt(buf, iv_w, k1, k2, 16);
		if(memcmp(buf, expct, 16) != 0)
			{ report_mismatch("3DES-EDE2-CBC enc", "KAT", buf, 16, "1da2ecb423be00f72e9fb046777c3ca9"); failures++; }

		memcpy(buf, expct, 16); memcpy(iv_w, iv, 8);
		des_ede2_cbc_decrypt(buf, iv_w, k1, k2, 16);
		if(memcmp(buf, pt, 16) != 0)
			{ report_mismatch("3DES-EDE2-CBC dec", "KAT", buf, 16, "00000000000000001111111111111111"); failures++; }
	}

	/* 3DES-ECB3 reversal */
	{
		uint8_t key[16], pt[8], tmp[8];
		hex_decode("0123456789abcdeffedcba9876543210", key, 16);
		hex_decode("1111222233334444", pt, 8);
		memcpy(tmp, pt, 8);
		des_ecb3_encrypt(tmp, key);
		des_ecb3_decrypt(tmp, key);
		if(memcmp(tmp, pt, 8) != 0)
			{ report_mismatch("3DES-ECB3 reversal", "rt", tmp, 8, "1111222233334444"); failures++; }
	}

	/* Raw des() schedule + odd-parity helpers */
	{
		uint32_t ks[32];
		des_set_key(s_key, ks);

		memcpy(b8, s_pt, 8);
		des(b8, ks, 1);
		if(memcmp(b8, s_ct, 8) != 0)
			{ report_mismatch("des() enc", "Stallings", b8, 8, "85e813540f0ab405"); failures++; }
		memcpy(b8, s_ct, 8);
		des(b8, ks, 0);
		if(memcmp(b8, s_pt, 8) != 0)
			{ report_mismatch("des() dec", "Stallings", b8, 8, "0123456789abcdef"); failures++; }

		uint8_t k8[8] = { 0, 1, 2, 3, 4, 5, 6, 7 };
		const uint8_t exp8[8] = { 1, 1, 2, 2, 4, 4, 7, 7 };
		if(check_parity(k8) != 0)
			{ test_failf("check_parity accepted even-parity key"); failures++; }
		des_set_odd_parity(k8);
		if(memcmp(k8, exp8, 8) != 0 || check_parity(k8) != 1)
			{ report_mismatch("des_set_odd_parity", "small", k8, 8, "0101020204040707"); failures++; }
	}
	return failures;
}
#endif /* TEST_HAS_DES */

#ifdef TEST_HAS_IDEA
static int run_idea_tests(void)
{
	int failures = 0;
	uint8_t key[16], pt[8], expct[8], got[8], back[8];
	IDEA_KEY_SCHEDULE ks_e, ks_d;

	/* Lai/Massey Ascom spec KAT */
	hex_decode("00010002000300040005000600070008", key, 16);
	hex_decode("0000000100020003", pt, 8);
	hex_decode("11fbed2b01986de5", expct, 8);
	idea_set_encrypt_key(key, &ks_e);
	idea_set_decrypt_key(&ks_e, &ks_d);

	idea_ecb_encrypt(pt, got, &ks_e);
	if(memcmp(got, expct, 8) != 0)
		{ report_mismatch("IDEA enc", "Ascom", got, 8, "11fbed2b01986de5"); failures++; }
	idea_ecb_encrypt(expct, back, &ks_d);
	if(memcmp(back, pt, 8) != 0)
		{ report_mismatch("IDEA dec", "Ascom", back, 8, "0000000100020003"); failures++; }

	/* CBC reversal */
	uint8_t iv[8], iv_w[8], cbc_pt[16], cbc_buf[16];
	hex_decode("48656c6c6f2c20494445412074657374", cbc_pt, 16);
	hex_decode("a1b2c3d4e5f6a7b8", iv, 8);
	memcpy(cbc_buf, cbc_pt, 16);
	memcpy(iv_w, iv, 8);
	idea_cbc_encrypt(cbc_buf, cbc_buf, 16, &ks_e, iv_w, IDEA_ENCRYPT);
	memcpy(iv_w, iv, 8);
	idea_cbc_encrypt(cbc_buf, cbc_buf, 16, &ks_d, iv_w, IDEA_DECRYPT);
	if(memcmp(cbc_buf, cbc_pt, 16) != 0)
		{ test_failf("IDEA-CBC reversal failed"); failures++; }

	return failures;
}
#endif

#ifdef TEST_HAS_RC6
static int run_rc6_tests(void)
{
	int failures = 0;
	uint8_t key[16], pt[16], expct[16], buf[16];
	RC6KEY S;
	unsigned int in[4], out[4];

	/* RC6-32/20/16 paper Appendix A all-zero KAT */
	hex_decode("00000000000000000000000000000000", key, 16);
	hex_decode("00000000000000000000000000000000", pt, 16);
	hex_decode("8fc3a53656b1f778c129df4e9848a41e", expct, 16);
	rc6_key_setup(key, 16, S);

	memcpy(in, pt, 16);
	rc6_block_encrypt(in, out, 1, S);
	memcpy(buf, out, 16);
	if(memcmp(buf, expct, 16) != 0)
		{ report_mismatch("RC6 enc", "all-zero", buf, 16, "8fc3a53656b1f778c129df4e9848a41e"); failures++; }

	memcpy(in, expct, 16);
	rc6_block_decrypt(in, out, 1, S);
	memcpy(buf, out, 16);
	if(memcmp(buf, pt, 16) != 0)
		{ report_mismatch("RC6 dec", "all-zero", buf, 16, "00000000000000000000000000000000"); failures++; }

	return failures;
}
#endif

#ifdef TEST_HAS_BIGNUM
static int run_bn_tests(void)
{
	int failures = 0;
	BIGNUM *a = BN_new(), *b = BN_new(), *m = BN_new(), *r = BN_new();
	BN_CTX *ctx = BN_CTX_new();

	/* BN_mod_exp: 2^10 mod 1001 = 23; 5^117 mod 19 = 1 (odd moduli for Montgomery) */
	BN_set_word(a, 2); BN_set_word(b, 10); BN_set_word(m, 1001);
	BN_mod_exp(r, a, b, m, ctx);
	if(BN_get_word(r) != 23)
		{ test_failf("BN_mod_exp 2^10 mod 1001 got %lu, expected 23", (unsigned long)BN_get_word(r)); failures++; }

	BN_set_word(a, 5); BN_set_word(b, 117); BN_set_word(m, 19);
	BN_mod_exp(r, a, b, m, ctx);
	if(BN_get_word(r) != 1)
		{ test_failf("BN_mod_exp 5^117 mod 19 got %lu, expected 1", (unsigned long)BN_get_word(r)); failures++; }

	/* BN_num_bytes + BN_bn2bin */
	BN_set_word(a, 0x12345678UL);
	uint8_t out[16] = { 0 };
	int n = BN_num_bytes(a);
	int wrote = BN_bn2bin(a, out);
	if(n != 4 || wrote != 4 || !hex_equal(out, 4, "12345678"))
		{ report_mismatch("BN_bn2bin", "u32", out, 4, "12345678"); failures++; }

	/* BN_mod_inverse: 7^-1 mod 26 = 15 */
	BN_set_word(a, 7); BN_set_word(m, 26);
	if(!BN_mod_inverse(r, a, m, ctx) || BN_get_word(r) != 15)
		{ test_failf("BN_mod_inverse 7^-1 mod 26 got %lu, expected 15", (unsigned long)BN_get_word(r)); failures++; }

	/* BN_mul, BN_add_word, BN_sub_word, BN_copy, BN_cmp */
	BN_set_word(a, 123); BN_set_word(b, 456);
	BN_mul(r, a, b, ctx);
	if(BN_get_word(r) != 56088)
		{ test_failf("BN_mul(123, 456) got %lu", (unsigned long)BN_get_word(r)); failures++; }

	BN_set_word(a, 1000); BN_add_word(a, 23); BN_sub_word(a, 500);
	BN_copy(b, a);
	if(BN_get_word(a) != 523 || BN_cmp(a, b) != 0)
		{ test_failf("BN add/sub/copy/cmp mismatch: a=%lu", (unsigned long)BN_get_word(a)); failures++; }

	BN_free(a); BN_free(b); BN_free(m); BN_free(r); BN_CTX_free(ctx);
	return failures;
}
#endif /* TEST_HAS_BIGNUM */

/* ========================================================================= */
/*  WebIF security, template & HTTP tests                                    */
/* ========================================================================= */
#ifdef WEBIF

static void webif_build_digest_hdr(char *dst, size_t dst_sz,
								   const char *user, const char *pwd,
								   const char *method, const char *hdr_uri,
								   const char *nonce, const char *nc,
								   const char *cnonce, const char *opaque)
{
	uint8_t md5tmp[MD5_DIGEST_LENGTH];
	char a1[(MD5_DIGEST_LENGTH * 2) + 1];
	char a2[(MD5_DIGEST_LENGTH * 2) + 1];
	char resp[(MD5_DIGEST_LENGTH * 2) + 1];
	char buf[512];

	snprintf(buf, sizeof(buf), "%s:%s:%s", user, AUTHREALM, pwd);
	char_to_hex(MD5((uint8_t *)buf, cs_strlen(buf), md5tmp), MD5_DIGEST_LENGTH, (uint8_t *)a1);
	snprintf(buf, sizeof(buf), "%s:%s", method, hdr_uri);
	char_to_hex(MD5((uint8_t *)buf, cs_strlen(buf), md5tmp), MD5_DIGEST_LENGTH, (uint8_t *)a2);
	snprintf(buf, sizeof(buf), "%s:%s:%s:%s:auth:%s", a1, nonce, nc, cnonce, a2);
	char_to_hex(MD5((uint8_t *)buf, cs_strlen(buf), md5tmp), MD5_DIGEST_LENGTH, (uint8_t *)resp);
	snprintf(dst, dst_sz,
			 "Authorization: Digest username=\"%s\", realm=\"%s\", nonce=\"%s\", uri=\"%s\", response=\"%s\", qop=auth, nc=%s, cnonce=\"%s\", opaque=\"%s\"",
			 user, AUTHREALM, nonce, hdr_uri, resp, nc, cnonce, opaque);
}

static int run_webif_auth_tests(void)
{
	int failures = 0;
	char *orig_user = cfg.http_user;
	char *orig_pwd = cfg.http_pwd;

	init_noncelocks();
	cfg.http_user = "testuser";
	cfg.http_pwd = "testpass";

	/* 1. High-bit non-hex opaque must still produce a valid nonce and hex replacement */
	{
		char bad_opaque[(MD5_DIGEST_LENGTH * 2) + 1];
		char nonce_out[(MD5_DIGEST_LENGTH * 2) + 1];
		char expectednonce[(MD5_DIGEST_LENGTH * 2) + 1];
		char out_opaque[(MD5_DIGEST_LENGTH * 2) + 1];
		char authhdr[512];
		IN_ADDR_T addr;

		memset(bad_opaque, 'a', MD5_DIGEST_LENGTH * 2);
		bad_opaque[MD5_DIGEST_LENGTH * 2] = '\0';
		bad_opaque[0] = (char)0x81;
		memset(nonce_out, 0, sizeof(nonce_out));
		memset(&addr, 0, sizeof(addr));

		if(!calculate_nonce(NULL, nonce_out, bad_opaque) || cs_strlen(nonce_out) != MD5_DIGEST_LENGTH * 2)
			{ test_failf("calculate_nonce failed for high-bit opaque"); failures++; }

		webif_build_digest_hdr(authhdr, sizeof(authhdr), cfg.http_user, cfg.http_pwd,
							   "GET", "/status.html", nonce_out, "00000001", "0123456789abcdef", bad_opaque);
		int32_t rc = check_auth(authhdr, (char *)"GET", (char *)"/status.html", addr, expectednonce, out_opaque);

		bool opaque_hex_ok = (cs_strlen(out_opaque) == MD5_DIGEST_LENGTH * 2);
		size_t i;
		for(i = 0; opaque_hex_ok && i < MD5_DIGEST_LENGTH * 2; ++i)
		{
			if(!isxdigit((unsigned char)out_opaque[i])) { opaque_hex_ok = false; }
		}
		if(rc <= 0 || !opaque_hex_ok)
			{ test_failf("check_auth high-bit opaque rc=%d hex_ok=%d", rc, opaque_hex_ok); failures++; }
	}

	/* 2. Digest URI binding, nc replay window, IP binding, and per-bucket cap */
	{
		IN_ADDR_T addr1, addr2;
		memset(&addr1, 0, sizeof(addr1));
		memset(&addr2, 0, sizeof(addr2));
		cs_inet_addr("127.0.0.1", &addr1);
		cs_inet_addr("127.0.0.2", &addr2);

		char valid_opaque[(MD5_DIGEST_LENGTH * 2) + 1];
		char valid_nonce[(MD5_DIGEST_LENGTH * 2) + 1];
		memset(valid_opaque, 0, sizeof(valid_opaque));
		memset(valid_nonce, 0, sizeof(valid_nonce));
		if(!calculate_opaque(addr1, valid_opaque) || !calculate_nonce(NULL, valid_nonce, valid_opaque))
		{
			test_failf("calculate_opaque/calculate_nonce failed");
			failures++;
			goto cleanup;
		}

		struct digest_case
		{
			const char *hdr_uri;
			const char *req_uri;
			const char *nc;
			IN_ADDR_T   addr;
			int32_t     expected_rc;
			const char *label;
		} cases[] = {
			{ "/readers.html",                          "/readers.html?label=foo&action=delete", "00000001", addr1, 0, "query-string mismatch" },
			{ "/favicon.ico",                           "/?action=kill&threadid=0x1",            "00000001", addr1, 0, "root-slash replay" },
			{ "/readers.html?label=foo",                "/readers.html?label=foo",               "00000001", addr1, 1, "exact query match nc=1" },
			{ "/readers.html?label=foo",                "/readers.html?label=foo",               "00000001", addr1, 2, "replay nc=1" },
			{ "/status.html",                           "/status.html",                          "00000003", addr1, 1, "out-of-order nc=3" },
			{ "/status.html",                           "/status.html",                          "00000002", addr1, 1, "out-of-order nc=2" },
			{ "/status.html",                           "/status.html",                          "00000002", addr1, 2, "replay nc=2" },
			{ "http://127.0.0.1:8888/status.html?a=1",  "/status.html?a=1",                      "00000004", addr1, 1, "absolute-URI match" },
			{ "/status.html",                           "/status.html",                          "00000005", addr2, 2, "different client IP" },
		};

		size_t ci;
		for(ci = 0; ci < ARRAY_SIZE(cases); ++ci)
		{
			char authhdr[512];
			char expectednonce[(MD5_DIGEST_LENGTH * 2) + 1];
			char out_opaque[(MD5_DIGEST_LENGTH * 2) + 1];
			webif_build_digest_hdr(authhdr, sizeof(authhdr), cfg.http_user, cfg.http_pwd,
								   "GET", cases[ci].hdr_uri, valid_nonce, cases[ci].nc, "fedcba9876543210", valid_opaque);
			int32_t rc = check_auth(authhdr, (char *)"GET", (char *)cases[ci].req_uri, cases[ci].addr, expectednonce, out_opaque);
			if(rc != cases[ci].expected_rc)
				{ test_failf("digest \"%s\" expected rc=%d, got %d", cases[ci].label, cases[ci].expected_rc, rc); failures++; }
		}

		int k;
		for(k = 0; k < AUTHNONCEMAXPERBUCKET + 40; ++k)
		{
			char cap_opaque[(MD5_DIGEST_LENGTH * 2) + 1];
			char cap_nonce[(MD5_DIGEST_LENGTH * 2) + 1];
			snprintf(cap_opaque, sizeof(cap_opaque), "000000000000000000000000%08x", k);
			if(!calculate_nonce(NULL, cap_nonce, cap_opaque) || cs_strlen(cap_nonce) != MD5_DIGEST_LENGTH * 2)
				{ test_failf("bucket cap nonce generation failed at k=%d", k); failures++; break; }
		}
	}

cleanup:
	cfg.http_user = orig_user;
	cfg.http_pwd = orig_pwd;
	return failures;
}

static bool webif_test_write_file(const char *dir, const char *filename, const char *content, size_t len)
{
	char path[256];
	int n = snprintf(path, sizeof(path), "%s/%s", dir, filename);
	if(n < 0 || (size_t)n >= sizeof(path)) { return false; }
	FILE *fp = fopen(path, "wb");
	if(!fp) { return false; }
	bool ok = (len == 0) || (fwrite(content, 1, len, fp) == len);
	fclose(fp);
	return ok;
}

static void webif_test_remove_file(const char *dir, const char *filename)
{
	char path[256];
	int n = snprintf(path, sizeof(path), "%s/%s", dir, filename);
	if(n > 0 && (size_t)n < sizeof(path)) { unlink(path); }
}

static int run_webif_tpl_tests(void)
{
	int failures = 0;

	/* 1. Disk-template header stripping, placeholder termination, and cycle limits */
	char tmpdir[] = "/tmp/oscam_webif_test_XXXXXX";
	if(!mkdtemp(tmpdir))
	{
		test_failf("mkdtemp failed");
		failures++;
	}
	else
	{
		char *orig_tpl = cfg.http_tpl;
		cfg.http_tpl = tmpdir;

		static const char *const tmp_files[] = {
			"T_HDR_EOF.tpl", "T_HDR_SHORT.tpl", "T_HDR_CHUNK.tpl",
			"T_LONG.tpl", "T_UNCLOSED.tpl", "T_TRAILING.tpl", "_CYCLIC.tpl"
		};

		const char hdr_only[] = "<!--OSCam;12345;1.20;WITH_LB-->";
		if(webif_test_write_file(tmpdir, "T_HDR_EOF.tpl", hdr_only, sizeof(hdr_only) - 1))
		{
			char *raw = tpl_getUnparsedTpl("T_HDR_EOF", 1, "");
			if(!raw || raw[0] != '\0')
				{ test_failf("T_HDR_EOF expected empty, got \"%s\"", raw ? raw : "(null)"); failures++; }
			NULLFREE(raw);
		}
		else { test_failf("write T_HDR_EOF.tpl failed"); failures++; }

		const char hdr_short[] = "<!--OSCam-->body";
		if(webif_test_write_file(tmpdir, "T_HDR_SHORT.tpl", hdr_short, sizeof(hdr_short) - 1))
		{
			char *raw = tpl_getUnparsedTpl("T_HDR_SHORT", 1, "");
			if(!raw || strcmp(raw, "body") != 0)
				{ test_failf("T_HDR_SHORT expected \"body\", got \"%s\"", raw ? raw : "(null)"); failures++; }
			NULLFREE(raw);
		}
		else { test_failf("write T_HDR_SHORT.tpl failed"); failures++; }

		{
			char chunked[1040];
			const char prefix[] = "<!--OSCam;1;1.20-->\n";
			size_t pad = 1024 - (sizeof(prefix) - 1);
			memset(chunked, 'x', pad);
			memcpy(chunked + pad, prefix, sizeof(prefix) - 1);
			memcpy(chunked + 1024, "CHUNK2_OK", 9);
			if(webif_test_write_file(tmpdir, "T_HDR_CHUNK.tpl", chunked, 1024 + 9))
			{
				char *raw = tpl_getUnparsedTpl("T_HDR_CHUNK", 1, "");
				if(!raw || strcmp(raw, "CHUNK2_OK") != 0)
					{ test_failf("T_HDR_CHUNK expected \"CHUNK2_OK\", got \"%s\"", raw ? raw : "(null)"); failures++; }
				NULLFREE(raw);
			}
			else { test_failf("write T_HDR_CHUNK.tpl failed"); failures++; }
		}

		const char long_ph[]  = "A=##OKVAR## B=##LONG_PLACEHOLDER_NAME_OVER_THIRTY_CHARS##";
		const char unclosed[] = "A=##OKVAR## C=##UNCLOSED";
		const char trailing[] = "END=##";
		if(webif_test_write_file(tmpdir, "T_LONG.tpl", long_ph, sizeof(long_ph) - 1)
			&& webif_test_write_file(tmpdir, "T_UNCLOSED.tpl", unclosed, sizeof(unclosed) - 1)
			&& webif_test_write_file(tmpdir, "T_TRAILING.tpl", trailing, sizeof(trailing) - 1))
		{
			struct templatevars *vars = tpl_create();
			if(vars)
			{
				tpl_addVar(vars, TPLADD, "OKVAR", "yes");
				const char *o0 = tpl_getTpl(vars, "T_LONG");
				const char *o1 = tpl_getTpl(vars, "T_UNCLOSED");
				const char *o2 = tpl_getTpl(vars, "T_TRAILING");
				if(strcmp(o0, "A=yes B=##LONG_PLACEHOLDER_NAME_OVER_THIRTY_CHARS##") != 0)
					{ test_failf("T_LONG got \"%s\"", o0); failures++; }
				if(strcmp(o1, "A=yes C=##UNCLOSED") != 0)
					{ test_failf("T_UNCLOSED got \"%s\"", o1); failures++; }
				if(strcmp(o2, "END=##") != 0)
					{ test_failf("T_TRAILING got \"%s\"", o2); failures++; }
				tpl_clear(vars);
			}
			else { test_failf("tpl_create failed"); failures++; }
		}
		else { test_failf("write placeholder templates failed"); failures++; }

		const char cyclic[] = "[##TPL_CYCLIC##]";
		if(webif_test_write_file(tmpdir, "_CYCLIC.tpl", cyclic, sizeof(cyclic) - 1))
		{
			struct templatevars *vars = tpl_create();
			if(vars)
			{
				char *out = tpl_getTpl(vars, "_CYCLIC");
				if(!out || out[0] != '[')
					{ test_failf("_CYCLIC unexpected output"); failures++; }
				tpl_clear(vars);
			}
			else { test_failf("tpl_create failed"); failures++; }
		}
		else { test_failf("write _CYCLIC.tpl failed"); failures++; }

		size_t fi;
		for(fi = 0; fi < ARRAY_SIZE(tmp_files); ++fi) { webif_test_remove_file(tmpdir, tmp_files[fi]); }
		rmdir(tmpdir);
		cfg.http_tpl = orig_tpl;
	}

	/* 2. tpl_addTmp growth beyond initial 64 slots + tpl_printf */
	{
		struct templatevars *vars = tpl_create();
		if(vars)
		{
			int i;
			for(i = 0; i < 100; ++i)
			{
				if(strcmp(urlencode(vars, "a b&c"), "a+b%26c") != 0)
					{ test_failf("urlencode mismatch at iter %d", i); failures++; break; }
			}
			tpl_printf(vars, TPLADD, "PVAL", "n=%d", 42);
			if(strcmp(tpl_getVar(vars, "PVAL"), "n=42") != 0)
				{ test_failf("tpl_printf PVAL mismatch"); failures++; }
			tpl_clear(vars);
		}
		else { test_failf("tpl_create failed"); failures++; }
	}

	/* 3. tpl_getFilePathInSubdir path-traversal rejection */
	{
		static const struct
		{
			const char *subdir;
			const char *name;
			const char *ext;
			const char *expected;
		} path_cases[] = {
			{ "",        "IC_../secret", ".tpl", "" },
			{ "",        "IC_/sub",      ".tpl", "" },
			{ "../etc/", "site",         ".css", "" },
			{ "/etc/",   "site",         ".css", "" },
			{ "dark/",   "site",         ".css", "/etc/tpl/dark/site.css" },
		};
		size_t pi;
		for(pi = 0; pi < ARRAY_SIZE(path_cases); ++pi)
		{
			char outpath[256];
			const char *res = tpl_getFilePathInSubdir("/etc/tpl", path_cases[pi].subdir,
													  path_cases[pi].name, path_cases[pi].ext,
													  outpath, sizeof(outpath));
			if(strcmp(res, path_cases[pi].expected) != 0)
			{
				test_failf("tpl_getFilePathInSubdir(\"%s\", \"%s\") got \"%s\", expected \"%s\"",
						   path_cases[pi].subdir, path_cases[pi].name, res, path_cases[pi].expected);
				failures++;
			}
		}
	}

	return failures;
}

static int run_webif_http_tests(void)
{
	int failures = 0;

	/* 1. parse_modifiedsince (January month index 0) */
	char jan_hdr[] = "If-Modified-Since: Sat, 10 Jan 2026 05:00:00 GMT";
	time_t jan_ts = parse_modifiedsince(jan_hdr);
	if(jan_ts <= 0)
		{ test_failf("parse_modifiedsince failed for January (got %lld)", (long long)jan_ts); failures++; }

	/* 2. parseParams valueless flags */
	char qstr[] = "flag1&key=val+1&flag2&empty=&last=ok";
	struct uriparams p;
	memset(&p, 0, sizeof(p));
	parseParams(&p, qstr);
	if(strcmp(getParam(&p, "key"), "val 1") != 0
		|| strcmp(getParam(&p, "last"), "ok") != 0
		|| strcmp(getParam(&p, "flag1"), "") != 0)
	{
		test_failf("parseParams broken (key=\"%s\" last=\"%s\")", getParam(&p, "key"), getParam(&p, "last"));
		failures++;
	}

	/* 3. urldecode, urlencode(NULL), xml_encode control characters */
	char u1[] = "a%00b%ZZc%2Fd";
	urldecode(u1);
	if(strcmp(u1, "a%00b%ZZc/d") != 0)
		{ test_failf("urldecode got \"%s\"", u1); failures++; }

	struct templatevars *vars = tpl_create();
	if(vars)
	{
		if(strcmp(urlencode(vars, NULL), "") != 0)
			{ test_failf("urlencode(NULL) not empty"); failures++; }
		const char ctrl[] = "A\x01\x07\t\n\r\x1f" "B";
		char *xout = xml_encode(vars, ctrl);
		if(strcmp(xout, "A\t\n&#13;B") != 0)
			{ test_failf("xml_encode control chars got \"%s\"", xout); failures++; }
		tpl_clear(vars);
	}
	else { test_failf("tpl_create failed"); failures++; }

	/* 4. webif_check_csrf_origin() browser-header CSRF validation */
	static const struct
	{
		const char *host;
		const char *origin;
		const char *sec_fetch_site;
		bool        expected;
		const char *label;
	} csrf_cases[] = {
		/* Allowed: non-browser / non-cross-site */
		{ "oscam.local:8888", NULL,                         NULL,          true,  "no headers" },
		{ NULL,               NULL,                         NULL,          true,  "all null" },
		{ "127.0.0.1:8888",   NULL,                         "same-origin", true,  "same-origin no Origin" },
		{ "127.0.0.1:8888",   NULL,                         "same-site",   true,  "same-site no Origin" },
		{ "127.0.0.1:8888",   NULL,                         "none",        true,  "direct nav" },
		/* Allowed: matching Origin + Host (case, default ports, IPv6, null+same-origin) */
		{ "oscam.local:8888", "http://OSCAM.LOCAL:8888",    "same-origin", true,  "case-insensitive host" },
		{ "oscam.local:80",   "http://oscam.local",         "same-origin", true,  "http default port host" },
		{ "oscam.local",      "http://oscam.local:80",      "same-origin", true,  "http default port origin" },
		{ "oscam.local:443",  "https://oscam.local",        "same-origin", true,  "https default port" },
		{ "[::1]:8888",       "https://[::1]:8888",         "same-origin", true,  "IPv6 explicit port" },
		{ "[::1]",            "https://[::1]:443",          "same-origin", true,  "IPv6 default port" },
		{ "oscam.local:8888", "null",                       "same-origin", true,  "null Origin same-origin" },
		/* Blocked: cross-site, untrusted null Origin, scheme/port/host/syntax mismatch */
		{ "oscam.local:8888", "http://oscam.local:8888",    "cross-site",  false, "cross-site fetch" },
		{ "oscam.local:8888", NULL,                         "cross-site",  false, "cross-site no Origin" },
		{ "oscam.local:8888", "null",                       NULL,          false, "null Origin no SFS" },
		{ "oscam.local:8888", "null",                       "none",        false, "null Origin SFS none" },
		{ "oscam.local:8888", "null",                       "same-site",   false, "null Origin same-site" },
		{ "oscam.local:8888", "null",                       "cross-site",  false, "null Origin cross-site" },
		{ "oscam.local:8888", "http://evil.example:8888",   "same-origin", false, "evil host" },
		{ "oscam.local:8888", "http://oscam.local:9999",    "same-origin", false, "port mismatch" },
		{ "oscam.local:80",   "https://oscam.local",        "same-origin", false, "https vs port 80" },
		{ NULL,               "http://oscam.local:8888",    "same-origin", false, "missing Host" },
		{ "oscam.local:8888", "javascript://oscam.local:8888", "same-origin", false, "bad scheme" },
		{ "oscam.local:8888", "http://oscam.local:8888/path",  "same-origin", false, "origin with path" },
		{ "oscam.local:8888", "http://user@oscam.local:8888",  "same-origin", false, "origin with userinfo" },
	};

	size_t ci;
	for(ci = 0; ci < ARRAY_SIZE(csrf_cases); ++ci)
	{
		bool got = webif_check_csrf_origin(csrf_cases[ci].host, csrf_cases[ci].origin, csrf_cases[ci].sec_fetch_site);
		if(got != csrf_cases[ci].expected)
		{
			test_failf("webif_check_csrf_origin \"%s\" expected %d, got %d",
					   csrf_cases[ci].label, csrf_cases[ci].expected, got);
			failures++;
		}
	}

	/* 5. send_headers() Connection / Keep-Alive header formatting */
	{
		extern pthread_key_t getkeepalive;
		if(pthread_key_create(&getkeepalive, NULL) != 0)
		{
			test_failf("pthread_key_create(getkeepalive) failed");
			failures++;
		}
		else
		{
			static const struct
			{
				bool        set_ptr;
				int8_t      enabled;
				int32_t     remaining;
				const char *expect_conn;
				const char *expect_ka;
				const char *label;
			} ka_cases[] = {
				{ true,  1, 99, "Connection: Keep-Alive\r\n", "Keep-Alive: timeout=10, max=99\r\n", "keepalive max=99" },
				{ true,  1, 1,  "Connection: Keep-Alive\r\n", "Keep-Alive: timeout=10, max=1\r\n",  "keepalive max=1" },
				{ true,  1, 0,  "Connection: Keep-Alive\r\n", "Keep-Alive: timeout=10\r\n",         "keepalive no max" },
				{ true,  0, 99, "Connection: close\r\n",      NULL,                                 "disabled" },
				{ false, 0, 0,  "Connection: close\r\n",      NULL,                                 "null tls" },
			};

			size_t ki;
			for(ki = 0; ki < ARRAY_SIZE(ka_cases); ++ki)
			{
				struct s_keepalive ka = { ka_cases[ki].enabled, ka_cases[ki].remaining };
				int fds[2];
				if(pipe(fds) != 0)
				{
					test_failf("pipe() failed for \"%s\"", ka_cases[ki].label);
					failures++;
					continue;
				}
				FILE *wfp = fdopen(fds[1], "w");
				if(!wfp)
				{
					close(fds[0]);
					close(fds[1]);
					test_failf("fdopen() failed for \"%s\"", ka_cases[ki].label);
					failures++;
					continue;
				}

				pthread_setspecific(getkeepalive, ka_cases[ki].set_ptr ? &ka : NULL);
				send_headers(wfp, 200, (char *)"OK", NULL, (char *)"text/plain", 0, 0, NULL, 1);
				fclose(wfp);

				char hdrbuf[1024];
				ssize_t nread = read(fds[0], hdrbuf, sizeof(hdrbuf) - 1);
				close(fds[0]);
				if(nread < 0) { nread = 0; }
				hdrbuf[nread] = '\0';

				if(!strstr(hdrbuf, ka_cases[ki].expect_conn))
				{
					test_failf("send_headers \"%s\" missing \"%s\"", ka_cases[ki].label, ka_cases[ki].expect_conn);
					failures++;
				}
				if(ka_cases[ki].expect_ka)
				{
					if(!strstr(hdrbuf, ka_cases[ki].expect_ka))
					{
						test_failf("send_headers \"%s\" missing \"%s\"", ka_cases[ki].label, ka_cases[ki].expect_ka);
						failures++;
					}
				}
				else if(strstr(hdrbuf, "Keep-Alive:"))
				{
					test_failf("send_headers \"%s\" unexpectedly emitted Keep-Alive header", ka_cases[ki].label);
					failures++;
				}
			}

			pthread_setspecific(getkeepalive, NULL);
			pthread_key_delete(getkeepalive);
		}
	}

	return failures;
}
#endif /* WEBIF */

#ifdef WITH_CARDREADER
struct test_cs_done_data {
	void *nested;
};

static struct {
	int done_calls;
	int close_calls;
	int do_reset_calls;
	bool saw_data;
	bool saw_null_csystem;
	bool done_before_close;
} test_crdr_obs;

static int32_t test_crdr_get_status_ejected(struct s_reader *UNUSED(reader), int *in)
{
	*in = 0;
	return 0;
}

static int32_t test_crdr_do_reset_stop(struct s_reader *reader, struct s_ATR *atr,
	int32_t (*act)(struct s_reader *, struct s_ATR *, uint16_t),
	int32_t (*get_cs)(struct s_reader *, struct s_ATR *))
{
	(void)reader; (void)atr; (void)act; (void)get_cs;
	test_crdr_obs.do_reset_calls++;
	return -1;
}

static int32_t test_crdr_close_ok(struct s_reader *UNUSED(reader))
{
	test_crdr_obs.close_calls++;
	return 0; /* csctapi OK */
}

static int32_t test_crdr_close_err(struct s_reader *UNUSED(reader))
{
	test_crdr_obs.close_calls++;
	return 1; /* csctapi ERROR */
}

static void test_cs_card_done(struct s_reader *reader)
{
	struct test_cs_done_data *d = reader->csystem_data;
	test_crdr_obs.done_calls++;
	test_crdr_obs.done_before_close = (test_crdr_obs.close_calls == 0);
	test_crdr_obs.saw_null_csystem = (reader->csystem == NULL && !reader->csystem_active);
	if(d)
	{
		test_crdr_obs.saw_data = (d->nested != NULL);
		NULLFREE(d->nested);
	}
}

static bool test_crdr_setup(struct s_reader *rdr, const struct s_cardreader *crdr,
	const struct s_cardsystem *cs, int8_t status, int32_t typ, bool with_crdr_data)
{
	struct test_cs_done_data *d = NULL;
	memset(&test_crdr_obs, 0, sizeof(test_crdr_obs));
	memset(rdr, 0, sizeof(*rdr));
	snprintf(rdr->label, sizeof(rdr->label), "test-crdr");
	rdr->crdr = crdr;
	rdr->csystem = cs;
	rdr->csystem_active = true;
	rdr->enable = 1;
	rdr->card_status = status;
	rdr->typ = typ;
	rdr->caid = 0x0900;
	if(!cs_malloc(&d, sizeof(*d))) { return false; }
	if(cs && cs->card_done && !cs_malloc(&d->nested, 32))
	{
		NULLFREE(d);
		return false;
	}
	if(with_crdr_data && !cs_malloc(&rdr->crdr_data, 16))
	{
		NULLFREE(d->nested);
		NULLFREE(d);
		return false;
	}
	rdr->csystem_data = d;
	return true;
}

enum test_crdr_op {
	TEST_OP_EJECT,
	TEST_OP_RESET,
	TEST_OP_CLOSE,
};

static int run_cardreader_card_done_tests(void)
{
	static const struct s_cardreader mock_crdr_ok = {
		.desc = "test-crdr",
		.get_status = test_crdr_get_status_ejected,
		.do_reset = test_crdr_do_reset_stop,
		.close = test_crdr_close_ok,
	};
	static const struct s_cardreader mock_crdr_close_err = {
		.desc = "test-crdr-err",
		.close = test_crdr_close_err,
	};
	static const struct s_cardsystem mock_cs_with_done = {
		.desc = "mock-with-done",
		.card_done = test_cs_card_done,
	};
	static const struct s_cardsystem mock_cs_no_done = {
		.desc = "mock-no-done",
		.card_done = NULL,
	};
	static const struct {
		const char *name;
		enum test_crdr_op op;
		const struct s_cardreader *crdr;
		const struct s_cardsystem *cs;
		int8_t init_status;
		int32_t typ;
		bool repeat;
		int expect_close_calls;
		bool expect_crdr_data_freed;
	} cases[] = {
		{ "eject(CARD_INSERTED)",    TEST_OP_EJECT, &mock_crdr_ok,        &mock_cs_with_done, CARD_INSERTED,  0,        true,  0, false },
		{ "eject(CARD_NEED_INIT)",   TEST_OP_EJECT, &mock_crdr_ok,        &mock_cs_with_done, CARD_NEED_INIT, 0,        false, 0, false },
		{ "reset",                   TEST_OP_RESET, &mock_crdr_ok,        &mock_cs_with_done, CARD_INSERTED,  0,        true,  0, false },
		{ "close",                   TEST_OP_CLOSE, &mock_crdr_ok,        &mock_cs_with_done, CARD_INSERTED,  0,        true,  2, true  },
		{ "close(crdr err)",         TEST_OP_CLOSE, &mock_crdr_close_err, &mock_cs_with_done, CARD_INSERTED,  0,        false, 1, false },
		{ "close(R_SC8in1)",         TEST_OP_CLOSE, &mock_crdr_ok,        &mock_cs_with_done, CARD_INSERTED,  R_SC8in1, false, 1, false },
		{ "close(NULL crdr)",        TEST_OP_CLOSE, NULL,                 &mock_cs_with_done, CARD_INSERTED,  0,        false, 0, false },
		{ "eject(no card_done)",     TEST_OP_EJECT, &mock_crdr_ok,        &mock_cs_no_done,   CARD_INSERTED,  0,        false, 0, false },
		{ "reset(no card_done)",     TEST_OP_RESET, &mock_crdr_ok,        &mock_cs_no_done,   CARD_INSERTED,  0,        false, 0, false },
		{ "close(no card_done)",     TEST_OP_CLOSE, &mock_crdr_ok,        &mock_cs_no_done,   CARD_INSERTED,  0,        false, 1, true  },
	};
	int failures = 0;
	size_t i;

	for(i = 0; i < ARRAY_SIZE(cases); i++)
	{
		struct s_reader rdr;
		bool has_done = (cases[i].cs->card_done != NULL);
		bool with_crdr_data = (cases[i].op == TEST_OP_CLOSE);
		bool crdr_data_ok;
		if(!test_crdr_setup(&rdr, cases[i].crdr, cases[i].cs, cases[i].init_status, cases[i].typ, with_crdr_data))
		{
			test_failf("%s: fixture allocation failed", cases[i].name);
			failures++;
			continue;
		}

		switch(cases[i].op)
		{
			case TEST_OP_EJECT:
				(void)cardreader_do_checkhealth(&rdr);
				if(cases[i].repeat) { (void)cardreader_do_checkhealth(&rdr); }
				break;
			case TEST_OP_RESET:
				cardreader_do_reset(&rdr);
				if(cases[i].repeat) { cardreader_do_reset(&rdr); }
				break;
			case TEST_OP_CLOSE:
				cardreader_close(&rdr);
				if(cases[i].repeat) { cardreader_close(&rdr); }
				break;
		}

		crdr_data_ok = !with_crdr_data || (cases[i].expect_crdr_data_freed ? (rdr.crdr_data == NULL) : (rdr.crdr_data != NULL));
		int expect_reset_calls = (cases[i].op == TEST_OP_RESET) ? (cases[i].repeat ? 2 : 1) : 0;
		if(test_crdr_obs.done_calls != (has_done ? 1 : 0) ||
		   (has_done && (!test_crdr_obs.saw_data || !test_crdr_obs.saw_null_csystem || !test_crdr_obs.done_before_close)) ||
		   test_crdr_obs.close_calls != cases[i].expect_close_calls ||
		   test_crdr_obs.do_reset_calls != expect_reset_calls ||
		   !crdr_data_ok ||
		   rdr.csystem != NULL || rdr.csystem_active || rdr.csystem_data != NULL ||
		   (cases[i].op == TEST_OP_EJECT && rdr.card_status != NO_CARD))
		{
			test_failf("%s: done=%d data=%d null_cs=%d before_close=%d close=%d reset=%d crdr_data_ok=%d status=%d",
				cases[i].name, test_crdr_obs.done_calls, test_crdr_obs.saw_data,
				test_crdr_obs.saw_null_csystem, test_crdr_obs.done_before_close,
				test_crdr_obs.close_calls, test_crdr_obs.do_reset_calls, crdr_data_ok, rdr.card_status);
			failures++;
		}
		NULLFREE(rdr.crdr_data);
	}

	return failures;
}

enum test_reset_action {
	TEST_RESET_NONE,
	TEST_RESET_DISABLE_ON_ACTIVATE,
	TEST_RESET_KILL_ON_ACTIVATE,
	TEST_RESET_EJECT_ON_ACTIVATE,
	TEST_RESET_DISABLE_ON_ACTIVATE_OK,
	TEST_RESET_EJECT_ON_ACTIVATE_OK,
};

static struct {
	int activate_calls;
	int get_status_calls;
	int card_present;
	enum test_reset_action action;
} test_reset_obs;

static int32_t test_reset_get_status(struct s_reader *UNUSED(reader), int *in)
{
	test_reset_obs.get_status_calls++;
	*in = test_reset_obs.card_present;
	return 0; /* csctapi OK */
}

static int32_t test_reset_activate(struct s_reader *reader, struct s_ATR *UNUSED(atr))
{
	test_reset_obs.activate_calls++;
	switch(test_reset_obs.action)
	{
		case TEST_RESET_DISABLE_ON_ACTIVATE:
			reader->enable = 0;
			return 1; /* csctapi ERROR */
		case TEST_RESET_KILL_ON_ACTIVATE:
			if(reader->client) { reader->client->kill = 1; }
			return 1; /* csctapi ERROR */
		case TEST_RESET_EJECT_ON_ACTIVATE:
			test_reset_obs.card_present = 0;
			return 1; /* csctapi ERROR */
		case TEST_RESET_DISABLE_ON_ACTIVATE_OK:
			reader->enable = 0;
			return 0; /* csctapi OK */
		case TEST_RESET_EJECT_ON_ACTIVATE_OK:
			test_reset_obs.card_present = 0;
			return 0; /* csctapi OK */
		case TEST_RESET_NONE:
		default:
			return 1; /* csctapi ERROR */
	}
}

static const struct s_cardsystem test_reset_abort_cs = {
	.desc = "mock-reset-abort",
	.card_done = test_cs_card_done,
};

static int32_t test_reset_do_reset_ok_then_stop(struct s_reader *reader, struct s_ATR *atr,
	int32_t (*act)(struct s_reader *, struct s_ATR *, uint16_t),
	int32_t (*get_cs)(struct s_reader *, struct s_ATR *))
{
	(void)atr; (void)act; (void)get_cs;
	struct test_cs_done_data *d = NULL;
	if(!cs_malloc(&d, sizeof(*d))) { return -1; }
	if(!cs_malloc(&d->nested, 16))
	{
		NULLFREE(d);
		return -1;
	}
	reader->csystem = &test_reset_abort_cs;
	reader->csystem_active = true;
	reader->csystem_data = d;
	reader->enable = 0;
	return 1;
}

#ifdef READER_NAGRA
static struct {
	int activate_calls;
	int fail_on_call;
	bool saw_fast_reset_enabled;
} test_nagra_tunnel_obs;

static int32_t test_nagra_tunnel_card_write(struct s_reader *UNUSED(reader), const uint8_t *UNUSED(cmd),
	uint8_t *rsp, uint16_t *lr, int32_t UNUSED(cmd_len))
{
	rsp[0] = 0x61;
	rsp[1] = 0x10;
	*lr = 2;
	return 0; /* csctapi OK */
}

static int32_t test_nagra_tunnel_activate(struct s_reader *reader, struct s_ATR *UNUSED(atr))
{
	test_nagra_tunnel_obs.activate_calls++;
	if(reader->ins7e11_fast_reset == 1)
		{ test_nagra_tunnel_obs.saw_fast_reset_enabled = true; }
	if(test_nagra_tunnel_obs.fail_on_call > 0 &&
	   test_nagra_tunnel_obs.activate_calls == test_nagra_tunnel_obs.fail_on_call)
		{ return 1; /* csctapi ERROR */ }
	return 0; /* csctapi OK */
}
#endif

static int run_cardreader_reset_cancel_tests(void)
{
	static const struct s_cardreader mock_crdr = {
		.desc = "test-reset-cancel",
		.skip_extra_atr_parsing = 1,
		.get_status = test_reset_get_status,
		.activate = test_reset_activate,
	};
	static const struct s_cardreader mock_crdr_no_status = {
		.desc = "test-no-status",
	};
	static const struct s_cardreader mock_crdr_do_reset_stop = {
		.desc = "test-do-reset-ok-stop",
		.do_reset = test_reset_do_reset_ok_then_stop,
	};
	static const struct {
		const char *name;
		int8_t init_enable;
		int8_t init_kill;
		int init_card_present;
		enum test_reset_action action;
		int expect_activate_calls;
		int8_t expect_status;
		bool expect_last_cleared;
	} cases[] = {
		{ "disabled before reset",       0, 0, 1, TEST_RESET_NONE,                   0, UNKNOWN, false },
		{ "killed before reset",         1, 1, 1, TEST_RESET_NONE,                   0, UNKNOWN, false },
		{ "disabled during activate",    1, 0, 1, TEST_RESET_DISABLE_ON_ACTIVATE,    1, UNKNOWN, false },
		{ "killed during activate",      1, 0, 1, TEST_RESET_KILL_ON_ACTIVATE,       1, UNKNOWN, false },
		{ "ejected before activate",     1, 0, 0, TEST_RESET_NONE,                   0, NO_CARD, true  },
		{ "ejected during activate",     1, 0, 1, TEST_RESET_EJECT_ON_ACTIVATE,      1, NO_CARD, true  },
		{ "disabled after activate ok",  1, 0, 1, TEST_RESET_DISABLE_ON_ACTIVATE_OK, 1, UNKNOWN, false },
		{ "ejected after activate ok",   1, 0, 1, TEST_RESET_EJECT_ON_ACTIVATE_OK,   1, NO_CARD, true  },
	};
	int failures = 0;
	size_t i;

	for(i = 0; i < ARRAY_SIZE(cases); i++)
	{
		struct s_reader rdr;
		struct s_client cl;
		memset(&test_reset_obs, 0, sizeof(test_reset_obs));
		memset(&rdr, 0, sizeof(rdr));
		memset(&cl, 0, sizeof(cl));

		snprintf(rdr.label, sizeof(rdr.label), "test-reset");
		rdr.crdr = &mock_crdr;
		rdr.client = &cl;
		rdr.enable = cases[i].init_enable;
		rdr.card_status = CARD_NEED_INIT;
		cl.kill = cases[i].init_kill;
		cl.lastecm = 123;
		cl.lastemm = 456;

		test_reset_obs.card_present = cases[i].init_card_present;
		test_reset_obs.action = cases[i].action;

		cardreader_do_reset(&rdr);

		bool last_ok = cases[i].expect_last_cleared
			? (cl.lastecm == 0 && cl.lastemm == 0)
			: (cl.lastecm == 123 && cl.lastemm == 456);
		if(test_reset_obs.activate_calls != cases[i].expect_activate_calls ||
		   rdr.card_status != cases[i].expect_status ||
		   rdr.resetalways != 0 ||
		   !last_ok)
		{
			test_failf("%s: activate=%d (exp %d) status=%d (exp %d) resetalways=%d last_ok=%d",
				cases[i].name, test_reset_obs.activate_calls, cases[i].expect_activate_calls,
				rdr.card_status, cases[i].expect_status, rdr.resetalways, last_ok);
			failures++;
		}
	}

	/* ICC_Async_GetStatus() guards NULL crdr and NULL get_status */
	{
		struct s_reader rdr;
		int32_t card = 1;
		memset(&rdr, 0, sizeof(rdr));
		if(ICC_Async_GetStatus(&rdr, &card) == 0)
		{
			test_failf("ICC_Async_GetStatus(NULL crdr) succeeded");
			failures++;
		}
		rdr.crdr = &mock_crdr_no_status;
		if(ICC_Async_GetStatus(&rdr, &card) == 0)
		{
			test_failf("ICC_Async_GetStatus(NULL get_status) succeeded");
			failures++;
		}
	}

	/* cardreader_do_reset() cleans up csystem on early abort after do_reset returns ret > 0 */
	{
		struct s_reader rdr;
		memset(&test_crdr_obs, 0, sizeof(test_crdr_obs));
		memset(&rdr, 0, sizeof(rdr));
		snprintf(rdr.label, sizeof(rdr.label), "test-abort-cleanup");
		rdr.crdr = &mock_crdr_do_reset_stop;
		rdr.enable = 1;
		rdr.card_status = CARD_NEED_INIT;

		cardreader_do_reset(&rdr);

		if(test_crdr_obs.done_calls != 1 || !test_crdr_obs.saw_data || !test_crdr_obs.saw_null_csystem ||
		   rdr.csystem != NULL || rdr.csystem_active || rdr.csystem_data != NULL ||
		   rdr.card_status != UNKNOWN)
		{
			test_failf("abort after do_reset ok: done=%d data=%d null_cs=%d active=%d status=%d",
				test_crdr_obs.done_calls, test_crdr_obs.saw_data, test_crdr_obs.saw_null_csystem,
				rdr.csystem_active, rdr.card_status);
			failures++;
		}
	}

#ifdef READER_NAGRA
	/* reader-nagra tunneled init must restore ins7e11_fast_reset & clear seca_nagra_card on activate error */
	{
		static const struct s_cardreader mock_nagra_crdr = {
			.desc = "test-nagra-tunnel",
			.activate = test_nagra_tunnel_activate,
			.card_write = test_nagra_tunnel_card_write,
		};
		static const uint8_t tunnel_atr[ATR_MAX_SIZE] = {
			0x3B, 0x0A, 0x00, 0x00, 0x00, 0x00, 0x00, 'p', 'p', 0x0A, 0x00, 0x00
		};
		static const struct {
			const char *name;
			int8_t init_fast_reset;
			int fail_on_call;
			int expect_activate_calls;
			int8_t expect_fast_reset;
			int8_t expect_seca_nagra;
		} nagra_cases[] = {
			{ "nagra tunnel fail 1st activate",  0, 1, 1, 0, 0 },
			{ "nagra tunnel fail 2nd activate",  0, 2, 2, 0, 0 },
			{ "nagra tunnel both activate ok",   0, 0, 2, 0, 2 },
			{ "nagra tunnel preserve fast_reset", 1, 1, 1, 1, 0 },
		};
		for(i = 0; i < ARRAY_SIZE(nagra_cases); i++)
		{
			struct s_reader rdr;
			ATR atr;
			memset(&test_nagra_tunnel_obs, 0, sizeof(test_nagra_tunnel_obs));
			memset(&rdr, 0, sizeof(rdr));
			memset(&atr, 0, sizeof(atr));
			snprintf(rdr.label, sizeof(rdr.label), "test-nagra");
			rdr.typ = R_INTERNAL;
			rdr.crdr = &mock_nagra_crdr;
			rdr.detect_seca_nagra_tunneled_card = 1;
			rdr.ins7e11_fast_reset = nagra_cases[i].init_fast_reset;
			test_nagra_tunnel_obs.fail_on_call = nagra_cases[i].fail_on_call;

			if(ATR_InitFromArray(&atr, tunnel_atr, 12) != ATR_OK)
			{
				test_failf("%s: ATR_InitFromArray failed", nagra_cases[i].name);
				failures++;
				continue;
			}
			(void)reader_nagra.card_init(&rdr, &atr);
			NULLFREE(rdr.csystem_data);

			if(test_nagra_tunnel_obs.activate_calls != nagra_cases[i].expect_activate_calls ||
			   !test_nagra_tunnel_obs.saw_fast_reset_enabled ||
			   rdr.ins7e11_fast_reset != nagra_cases[i].expect_fast_reset ||
			   rdr.seca_nagra_card != nagra_cases[i].expect_seca_nagra)
			{
				test_failf("%s: calls=%d (exp %d) saw_fr=%d fr=%d (exp %d) sn=%d (exp %d)",
					nagra_cases[i].name,
					test_nagra_tunnel_obs.activate_calls, nagra_cases[i].expect_activate_calls,
					test_nagra_tunnel_obs.saw_fast_reset_enabled,
					rdr.ins7e11_fast_reset, nagra_cases[i].expect_fast_reset,
					rdr.seca_nagra_card, nagra_cases[i].expect_seca_nagra);
				failures++;
			}
		}
	}
#endif

	return failures;
}
#endif

/* ========================================================================= */
/*  EMM cache dispatch                                                       */
/* ========================================================================= */

static int32_t test_iso_get_emm_type(EMM_PACKET *ep, struct s_reader *UNUSED(rdr))
{
	ep->type = GLOBAL;
	return 1;
}

static int run_emm_cache_dispatch_tests(void)
{
	int failures = 0;
	struct s_cardsystem cs;
	struct s_auth acc;
	struct s_client cl, r1_cl, r2_cl, dummy_first_client;
	struct s_client *saved_first_client = first_client;
	struct s_reader r1, r2;
	EMM_PACKET ep;
	uint8_t md5tmp[MD5_DIGEST_LENGTH];
	char tmpdir[] = "/tmp/oscam-emm-cache-XXXXXX";
	char *saved_emmlogdir = cfg.emmlogdir;
	char p1[256] = "", p2[256] = "", line[512] = "";
	FILE *f;

	memset(&cs, 0, sizeof(cs));
	memset(&acc, 0, sizeof(acc));
	memset(&cl, 0, sizeof(cl));
	memset(&r1_cl, 0, sizeof(r1_cl));
	memset(&r2_cl, 0, sizeof(r2_cl));
	memset(&dummy_first_client, 0, sizeof(dummy_first_client));
	memset(&r1, 0, sizeof(r1));
	memset(&r2, 0, sizeof(r2));
	memset(&ep, 0, sizeof(ep));
	r1_cl.kill = 1;
	r2_cl.kill = 1;

	if(!mkdtemp(tmpdir))
	{
		test_failf("cross-reader cache test: mkdtemp failed");
		return 1;
	}
	cfg.emmlogdir = tmpdir;
	first_client = &dummy_first_client;
	snprintf(p1, sizeof(p1), "%s/cache-r1_global_emm.log", tmpdir);
	snprintf(p2, sizeof(p2), "%s/cache-r2_global_emm.log", tmpdir);

	cs.desc = "test-cache";
	cs.get_emm_type = test_iso_get_emm_type;

	snprintf(acc.usr, sizeof(acc.usr), "test-usr");
	cl.account = &acc;
	cl.grp = 1;
	cl.aureader_list = ll_create("test_cache_au");
	if(!cl.aureader_list)
	{
		test_failf("cross-reader cache test: failed to allocate aureader_list");
		failures++;
	}
	else
	{
		snprintf(r1.label, sizeof(r1.label), "cache-r1");
		r1.client = &r1_cl;
		r1.enable = 1;
		r1.grp = 1;
		r1.caid = 0x1805;
		r1.card_status = CARD_INSERTED;
		r1.csystem = &cs;
		r1.csystem_active = true;
		r1.cachemm = 1;
		r1.rewritemm = 1;
		r1.saveemm = EMM_GLOBAL;

		snprintf(r2.label, sizeof(r2.label), "cache-r2");
		r2.client = &r2_cl;
		r2.enable = 1;
		r2.grp = 1;
		r2.caid = 0x1805;
		r2.card_status = CARD_INSERTED;
		r2.csystem = &cs;
		r2.csystem_active = true;
		r2.cachemm = 1;
		r2.rewritemm = 1;
		r2.saveemm = EMM_GLOBAL;

		ep.caid[0] = 0x18;
		ep.caid[1] = 0x05;
		ep.emmlen = 30;
		ep.emm[0] = 0x82;
		ep.emm[1] = 0x70;
		ep.emm[2] = 27;
		ep.emm[10] = 0x44;
		ep.skip_filter_check = 1;

		/* Seed cache hit on r1 only */
		MD5(ep.emm, SCT_LEN(ep.emm), md5tmp);
		struct s_emmstat *st1 = get_emm_stat(&r1, md5tmp, GLOBAL);
		if(st1) { st1->count = 1; }

		ll_append(cl.aureader_list, &r1);
		ll_append(cl.aureader_list, &r2);

		do_emm(&cl, &ep);

		f = fopen(p1, "r");
		if(!f || !fgets(line, sizeof(line), f) || !strstr(line, "emmcache"))
		{
			test_failf("cross-reader cache test: expected r1 cache hit log");
			failures++;
		}
		if(f) { fclose(f); }

		line[0] = '\0';
		f = fopen(p2, "r");
		if(!f || !fgets(line, sizeof(line), f) || !strstr(line, "written"))
		{
			test_failf("cross-reader cache test: r1 cache hit suppressed delivery to r2");
			failures++;
		}
		if(f) { fclose(f); }

		ll_destroy(&cl.aureader_list);
		ll_destroy_data(&r1.emmstat);
		ll_destroy_data(&r2.emmstat);
	}

	unlink(p1);
	unlink(p2);
	rmdir(tmpdir);
	cfg.emmlogdir = saved_emmlogdir;
	first_client = saved_first_client;

	return failures;
}

#ifdef MODULE_NEWCAMD
static uint32_t run_newcamd_get_cw_case(struct s_client *cl, uint16_t caid, uint32_t init_prid)
{
	ECM_REQUEST *er = NULL;
	if(!cs_malloc(&er, sizeof(ECM_REQUEST)))
		{ return 0xFFFFFFFFU; }

	er->caid = caid;
	er->prid = init_prid;
	er->srvid = 0x1234;
	er->ecmlen = 4;
	er->ecm[0] = 0x00; /* non-0x80/0x81 so get_cw() exits via send_dcw()+free_ecm() after filters */
	er->ecm[1] = 0x00;
	er->ecm[2] = 0x01;
	er->ecm[3] = 0x00;

	cl->last_provid = 0xFFFFFFFFU;
	get_cw(cl, er);
	return cl->last_provid;
}

static int run_newcamd_default_provid_tests(void)
{
	int failures = 0;
	PTAB saved_ptab = cfg.ncd_ptab;
	int8_t saved_mgclient = cfg.ncd_mgclient;
	struct s_client *saved_first_client = first_client;
	struct s_client dummy_first_client;
	struct s_client cl;
	struct s_auth acc;
	struct s_module *mod0;
	struct s_module saved_mod0;
	bool has_key = false;

	memset(&dummy_first_client, 0, sizeof(dummy_first_client));
	memset(&cl, 0, sizeof(cl));
	memset(&acc, 0, sizeof(acc));
	memset(&cfg.ncd_ptab, 0, sizeof(cfg.ncd_ptab));

	first_client = &dummy_first_client;
	snprintf(acc.usr, sizeof(acc.usr), "ncd-test-usr");
	cl.account = &acc;
	cl.grp = 1;
	cl.ncd_server = 1;
	cl.module_idx = 0;
	cl.port_idx = 0;
	mod0 = get_module(&cl);
	saved_mod0 = *mod0;
	memset(mod0, 0, sizeof(*mod0));

	if(pthread_key_create(&getclient, NULL) != 0)
	{
		test_failf("newcamd default provid: pthread_key_create(getclient) failed");
		failures++;
		goto cleanup;
	}
	has_key = true;
	if(pthread_setspecific(getclient, &cl) != 0)
	{
		test_failf("newcamd default provid: pthread_setspecific(getclient) failed");
		failures++;
		goto cleanup;
	}

	/* 1. Single-filter port: match stamps default provid, non-zero prid preserved, cross-CAID stays 0 */
	{
		char portbuf[] = "10000@0100:000068,00006A";
		chk_port_tab(portbuf, &cfg.ncd_ptab);
		mod0->ptab = cfg.ncd_ptab;
		cfg.ncd_mgclient = 1;

		uint32_t got = run_newcamd_get_cw_case(&cl, 0x0100, 0);
		if(got != 0x000068)
		{
			test_failf("single-filter matching CAID: got prid=%06X want 000068", got);
			failures++;
		}

		got = run_newcamd_get_cw_case(&cl, 0x0100, 0x00006A);
		if(got != 0x00006A)
		{
			test_failf("single-filter explicit prid: got prid=%06X want 00006A", got);
			failures++;
		}

		got = run_newcamd_get_cw_case(&cl, 0x098D, 0);
		if(got != 0)
		{
			test_failf("single-filter cross-CAID (mgclient=1): got prid=%06X want 000000", got);
			failures++;
		}

		clear_ptab(&cfg.ncd_ptab);
		memset(&mod0->ptab, 0, sizeof(mod0->ptab));
	}

	/* 2. Multi-filter port: scans all filters for matching CAID and passes chk_sfilter */
	{
		char portbuf[] = "10000@0100:000068;0500:032830";
		chk_port_tab(portbuf, &cfg.ncd_ptab);
		mod0->ptab = cfg.ncd_ptab;
		cfg.ncd_mgclient = 0;

		uint32_t got = run_newcamd_get_cw_case(&cl, 0x0100, 0);
		if(got != 0x000068)
		{
			test_failf("multi-filter 1st CAID: got prid=%06X want 000068", got);
			failures++;
		}

		got = run_newcamd_get_cw_case(&cl, 0x0500, 0);
		if(got != 0x032830)
		{
			test_failf("multi-filter 2nd CAID: got prid=%06X want 032830", got);
			failures++;
		}

		ECM_REQUEST er_chk;
		memset(&er_chk, 0, sizeof(er_chk));
		er_chk.caid = 0x0500;
		er_chk.prid = got;
		if(!chk_sfilter(&er_chk, &cfg.ncd_ptab))
		{
			test_failf("multi-filter 2nd CAID: chk_sfilter rejected stamped prid=%06X", got);
			failures++;
		}

		got = run_newcamd_get_cw_case(&cl, 0x098D, 0);
		if(got != 0)
		{
			test_failf("multi-filter unlisted CAID: got prid=%06X want 000000", got);
			failures++;
		}

		memset(&er_chk, 0, sizeof(er_chk));
		er_chk.caid = 0x098D;
		er_chk.prid = got;
		if(chk_sfilter(&er_chk, &cfg.ncd_ptab))
		{
			test_failf("multi-filter unlisted CAID: chk_sfilter unexpectedly allowed 098D@000000");
			failures++;
		}

		clear_ptab(&cfg.ncd_ptab);
		memset(&mod0->ptab, 0, sizeof(mod0->ptab));
	}

	/* 3. Wildcard CAID 0000, empty nfilts, and zero nprids never stamp a provider */
	{
		struct ncd_port np;
		memset(&np, 0, sizeof(np));
		cfg.ncd_ptab.nports = 1;
		cfg.ncd_ptab.ports[0].s_port = 10000;
		cfg.ncd_ptab.ports[0].ncd = &np;
		mod0->ptab = cfg.ncd_ptab;
		cfg.ncd_mgclient = 1;

		/* Wildcard CAID 0x0000 with non-zero prids[0] */
		np.ncd_ftab.nfilts = 1;
		np.ncd_ftab.filts[0].caid = 0x0000;
		np.ncd_ftab.filts[0].nprids = 1;
		np.ncd_ftab.filts[0].prids[0] = 0x000068;
		if(run_newcamd_get_cw_case(&cl, 0x098D, 0) != 0)
		{
			test_failf("wildcard CAID port unexpectedly stamped provider onto 098D");
			failures++;
		}

		/* Empty nfilts == 0 with stale filts[0] data */
		np.ncd_ftab.nfilts = 0;
		np.ncd_ftab.filts[0].caid = 0x0100;
		np.ncd_ftab.filts[0].nprids = 1;
		np.ncd_ftab.filts[0].prids[0] = 0x000068;
		if(run_newcamd_get_cw_case(&cl, 0x0100, 0) != 0)
		{
			test_failf("empty nfilts port unexpectedly stamped provider");
			failures++;
		}

		/* Matching CAID with nprids == 0 and stale prids[0] data */
		np.ncd_ftab.nfilts = 1;
		np.ncd_ftab.filts[0].caid = 0x0100;
		np.ncd_ftab.filts[0].nprids = 0;
		np.ncd_ftab.filts[0].prids[0] = 0x000068;
		if(run_newcamd_get_cw_case(&cl, 0x0100, 0) != 0)
		{
			test_failf("zero-nprids filter unexpectedly stamped provider");
			failures++;
		}

		/* Oversized nfilts (> 16) is clamped cleanly without OOB read in get_cw() and chk_sfilter() */
		np.ncd_ftab.nfilts = 100;
		np.ncd_ftab.filts[0].caid = 0x0100;
		np.ncd_ftab.filts[0].nprids = 1;
		np.ncd_ftab.filts[0].prids[0] = 0x000068;
		if(run_newcamd_get_cw_case(&cl, 0x098D, 0) != 0)
		{
			test_failf("oversized nfilts unexpectedly stamped provider onto 098D");
			failures++;
		}
		cfg.ncd_mgclient = 0;
		{
			ECM_REQUEST er_nf;
			memset(&er_nf, 0, sizeof(er_nf));
			er_nf.caid = 0x098D;
			er_nf.prid = 0;
			if(chk_sfilter(&er_nf, &cfg.ncd_ptab) != 0)
			{
				test_failf("chk_sfilter unexpectedly allowed 098D with oversized nfilts");
				failures++;
			}
		}

		/* Out-of-bounds port_idx values: -1, nports (off-by-one), CS_MAXPORTS */
		cfg.ncd_mgclient = 0;
		cfg.ncd_ptab.ports[1].ncd = &np; /* ensures off-by-one pi == nports would actually stamp if unguarded */
		mod0->ptab = cfg.ncd_ptab;
		int32_t bad_pis[3] = { -1, 1, CS_MAXPORTS };
		for(int bi = 0; bi < 3; bi++)
		{
			cl.port_idx = bad_pis[bi];
			if(run_newcamd_get_cw_case(&cl, 0x0100, 0) != 0)
			{
				test_failf("OOB port_idx=%d unexpectedly stamped provider", bad_pis[bi]);
				failures++;
			}
			ECM_REQUEST er_oob;
			memset(&er_oob, 0, sizeof(er_oob));
			er_oob.caid = 0x0100;
			er_oob.prid = 0;
			if(chk_sfilter(&er_oob, &cfg.ncd_ptab) != 1)
			{
				test_failf("chk_sfilter failed on OOB port_idx=%d", bad_pis[bi]);
				failures++;
			}
		}
		cfg.ncd_ptab.ports[1].ncd = NULL;

		/* Oversized nports (> CS_MAXPORTS) with port_idx == CS_MAXPORTS is clamped */
		cfg.ncd_ptab.nports = CS_MAXPORTS + 5;
		mod0->ptab = cfg.ncd_ptab;
		cl.port_idx = CS_MAXPORTS;
		if(run_newcamd_get_cw_case(&cl, 0x0100, 0) != 0)
		{
			test_failf("oversized nports with port_idx=CS_MAXPORTS unexpectedly stamped provider");
			failures++;
		}
		{
			ECM_REQUEST er_oob;
			memset(&er_oob, 0, sizeof(er_oob));
			er_oob.caid = 0x0100;
			if(chk_sfilter(&er_oob, &cfg.ncd_ptab) != 1)
			{
				test_failf("chk_sfilter failed on oversized nports with port_idx=CS_MAXPORTS");
				failures++;
			}
		}
		cfg.ncd_ptab.nports = 1;
		mod0->ptab = cfg.ncd_ptab;
		cl.port_idx = 0;

		/* Oversized nprids (> CS_MAXPROV) in chk_sfilter is clamped without OOB read */
		np.ncd_ftab.nfilts = 1;
		np.ncd_ftab.filts[0].caid = 0x0100;
		np.ncd_ftab.filts[0].nprids = CS_MAXPROV + 5;
		np.ncd_ftab.filts[0].prids[0] = 0x000068;
		{
			ECM_REQUEST er_prid;
			memset(&er_prid, 0, sizeof(er_prid));
			er_prid.caid = 0x0100;
			er_prid.prid = 0x000099;
			if(chk_sfilter(&er_prid, &cfg.ncd_ptab) != 0)
			{
				test_failf("chk_sfilter unexpectedly allowed unmatched prid with oversized nprids");
				failures++;
			}
		}

		/* NULL cur_client() in chk_sfilter does not crash */
		pthread_setspecific(getclient, NULL);
		ECM_REQUEST er_null;
		memset(&er_null, 0, sizeof(er_null));
		er_null.caid = 0x0100;
		if(chk_sfilter(&er_null, &cfg.ncd_ptab) != 1)
		{
			test_failf("chk_sfilter failed with NULL cur_client()");
			failures++;
		}
		pthread_setspecific(getclient, &cl);
		cl.port_idx = 0;

		cfg.ncd_ptab.ports[0].ncd = NULL;
		cfg.ncd_ptab.nports = 0;
		memset(&mod0->ptab, 0, sizeof(mod0->ptab));
	}

cleanup:
	if(has_key)
	{
		pthread_setspecific(getclient, NULL);
		pthread_key_delete(getclient);
		memset(&getclient, 0, sizeof(getclient));
	}
	clear_ptab(&cfg.ncd_ptab);
	cfg.ncd_ptab = saved_ptab;
	cfg.ncd_mgclient = saved_mgclient;
	*mod0 = saved_mod0;
	first_client = saved_first_client;
	return failures;
}
#endif

static int run_porttab_parser_tests(void)
{
	int failures = 0;
	PTAB ptab;

	/* 1. chk_port_tab: 20 filters on one port (> 16 capacity) clamps cleanly without heap overflow,
	      and trailing providers on overflow filters do not pollute filts[15] */
	{
		char buf[512];
		size_t pos = (size_t)snprintf(buf, sizeof(buf), "10000@");
		for(int k = 0; k < 20; k++)
		{
			pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s%04X:%06X,%06X",
				k ? ";" : "", (unsigned)(0x0100 + k), (unsigned)(0x000001 + k), (unsigned)(0x000101 + k));
		}
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(buf, &ptab);

		if(ptab.nports != 1 || ptab.ports[0].s_port != 10000 || !ptab.ports[0].ncd ||
		   ptab.ports[0].ncd->ncd_ftab.nfilts != 16)
		{
			test_failf("chk_port_tab >16 filters: nports=%d s_port=%d nfilts=%d",
				ptab.nports, ptab.ports[0].s_port,
				ptab.ports[0].ncd ? ptab.ports[0].ncd->ncd_ftab.nfilts : -1);
			failures++;
		}
		else
		{
			const FILTER *f15 = &ptab.ports[0].ncd->ncd_ftab.filts[15];
			if(f15->caid != 0x010F || f15->nprids != 2 || f15->prids[0] != 0x000010 || f15->prids[1] != 0x000110)
			{
				test_failf("chk_port_tab filts[15] polluted: caid=%04X nprids=%u p0=%06X p1=%06X",
					f15->caid, f15->nprids, f15->prids[0], f15->prids[1]);
				failures++;
			}
			for(int p = 1; p < CS_MAXPORTS; p++)
			{
				if(ptab.ports[p].ncd != NULL)
				{
					test_failf("chk_port_tab allocated unused ports[%d].ncd", p);
					failures++;
					break;
				}
			}
		}
		clear_ptab(&ptab);
	}

	/* 2. chk_port_tab: >CS_MAXPROV (40) providers on one filter clamps to CS_MAXPROV,
	      both within one comma list and across semicolon continuations */
	{
		char buf[512];
		size_t pos = (size_t)snprintf(buf, sizeof(buf), "10000@0100:");
		for(int k = 0; k < 40; k++)
		{
			pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s%06X",
				k ? "," : "", (unsigned)(0x000001 + k));
		}
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(buf, &ptab);

		if(ptab.nports != 1 || !ptab.ports[0].ncd || ptab.ports[0].ncd->ncd_ftab.nfilts != 1 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].nprids != CS_MAXPROV ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].prids[CS_MAXPROV - 1] != (uint32_t)CS_MAXPROV)
		{
			test_failf("chk_port_tab >CS_MAXPROV clamp failed");
			failures++;
		}
		clear_ptab(&ptab);

		/* Semicolon-separated continuation crossing CS_MAXPROV (30 + 4 -> clamped to 32, prids[0] intact) */
		pos = (size_t)snprintf(buf, sizeof(buf), "10000@0100:");
		for(int k = 0; k < 30; k++)
		{
			pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s%06X",
				k ? "," : "", (unsigned)(0x000001 + k));
		}
		pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, ";00001F,000020,000021,000022");
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(buf, &ptab);

		if(ptab.nports != 1 || !ptab.ports[0].ncd || ptab.ports[0].ncd->ncd_ftab.nfilts != 1 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].nprids != CS_MAXPROV ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].prids[0] != 0x000001 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].prids[CS_MAXPROV - 1] != 0x000020)
		{
			test_failf("chk_port_tab continuation >CS_MAXPROV clamp failed");
			failures++;
		}
		clear_ptab(&ptab);
	}

	/* 3. chk_port_tab: multi-filter port followed by second port packs densely into ports[0] and ports[1] */
	{
		char buf[] = "10000{0102030405060708091011121314}@0100:000068;0500:032830,032840;10001@1830:000000";
		static const uint8_t want_key[14] = { 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x10, 0x11, 0x12, 0x13, 0x14 };
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(buf, &ptab);

		if(ptab.nports != 2 ||
		   ptab.ports[0].s_port != 10000 || !ptab.ports[0].ncd ||
		   !ptab.ports[0].ncd->ncd_key_is_set ||
		   memcmp(ptab.ports[0].ncd->ncd_key, want_key, sizeof(want_key)) != 0 ||
		   ptab.ports[0].ncd->ncd_ftab.nfilts != 2 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].caid != 0x0100 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].prids[0] != 0x000068 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[1].caid != 0x0500 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[1].nprids != 2 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[1].prids[1] != 0x032840 ||
		   ptab.ports[1].s_port != 10001 || !ptab.ports[1].ncd ||
		   ptab.ports[1].ncd->ncd_ftab.nfilts != 1 ||
		   ptab.ports[1].ncd->ncd_ftab.filts[0].caid != 0x1830 ||
		   ptab.ports[2].ncd != NULL)
		{
			test_failf("chk_port_tab multi-filter + 2nd port packing mismatch (nports=%d)", ptab.nports);
			failures++;
		}
		clear_ptab(&ptab);
	}

	/* 4. chk_port_tab: >CS_MAXPORTS ports, short DES key (no over-read), bare port, overlong hex (no UB) */
	{
		char buf[1024];
		size_t pos = 0;
		for(int p = 0; p < CS_MAXPORTS + 4; p++)
		{
			pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s%d@0100:000068",
				p ? ";" : "", 10000 + p);
		}
		/* append continuation filter after 36th overflow port; must not attach to ports[31] */
		pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, ";0500:032830");
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(buf, &ptab);

		if(ptab.nports != CS_MAXPORTS || !ptab.ports[CS_MAXPORTS - 1].ncd ||
		   ptab.ports[CS_MAXPORTS - 1].ncd->ncd_ftab.nfilts != 1)
		{
			test_failf("chk_port_tab >CS_MAXPORTS clamp failed: nports=%d last_nfilts=%d",
				ptab.nports, ptab.ports[CS_MAXPORTS - 1].ncd ? ptab.ports[CS_MAXPORTS - 1].ncd->ncd_ftab.nfilts : -1);
			failures++;
		}
		clear_ptab(&ptab);

		/* Short DES key at end of allocation must not over-read past NUL; malformed full-length key clears ncd_key */
		static const uint8_t zero_key[14] = { 0 };
		char *short_key = NULL;
		if(cs_malloc(&short_key, 24))
		{
			snprintf(short_key, 24, "10000{0102}@0100:000068");
			memset(&ptab, 0, sizeof(ptab));
			chk_port_tab(short_key, &ptab);
			if(ptab.nports != 1 || !ptab.ports[0].ncd || ptab.ports[0].ncd->ncd_key_is_set ||
			   memcmp(ptab.ports[0].ncd->ncd_key, zero_key, sizeof(zero_key)) != 0)
			{
				test_failf("chk_port_tab short DES key handling failed");
				failures++;
			}
			clear_ptab(&ptab);
			NULLFREE(short_key);
		}
		{
			char bad_key[] = "10000{01020304050607080910111213ZZ}@0100:000068";
			memset(&ptab, 0, sizeof(ptab));
			chk_port_tab(bad_key, &ptab);
			if(ptab.nports != 1 || !ptab.ports[0].ncd || ptab.ports[0].ncd->ncd_key_is_set ||
			   memcmp(ptab.ports[0].ncd->ncd_key, zero_key, sizeof(zero_key)) != 0)
			{
				test_failf("chk_port_tab malformed full-length DES key did not clear ncd_key");
				failures++;
			}
			clear_ptab(&ptab);
		}

		/* Bare port without @, port = 0, and decimal overflow port (> 32-bit) */
		char bare[] = "10000";
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(bare, &ptab);
		if(ptab.nports != 1 || ptab.ports[0].s_port != 10000 || !ptab.ports[0].ncd ||
		   ptab.ports[0].ncd->ncd_ftab.nfilts != 0 || ptab.ports[0].ncd->ncd_ftab.filts[0].nprids != 0)
		{
			test_failf("chk_port_tab bare port mismatch");
			failures++;
		}
		clear_ptab(&ptab);

		char zero_port[] = "0";
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(zero_port, &ptab);
		if(ptab.nports != 0 || ptab.ports[0].ncd != NULL)
		{
			test_failf("chk_port_tab port=0 mismatch: nports=%d", ptab.nports);
			failures++;
		}
		clear_ptab(&ptab);

		char ovf_port[] = "4294977296@0100:000068"; /* 2^32 + 10000: must not narrow to 10000 */
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(ovf_port, &ptab);
		if(ptab.nports != 0 || ptab.ports[0].ncd != NULL)
		{
			test_failf("chk_port_tab decimal overflow port accepted: nports=%d s_port=%d",
				ptab.nports, ptab.ports[0].s_port);
			failures++;
		}
		clear_ptab(&ptab);

		/* Overlong hex strings must not trigger UBSan shift overflow */
		char longhex[] = "10000@1234567890AB:1234567890ABCDEF";
		memset(&ptab, 0, sizeof(ptab));
		chk_port_tab(longhex, &ptab);
		if(ptab.nports != 1 || !ptab.ports[0].ncd ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].caid != 0x90AB ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].prids[0] != 0xABCDEF)
		{
			test_failf("chk_port_tab overlong hex mismatch");
			failures++;
		}
		clear_ptab(&ptab);
	}

	/* 5. chk_port_camd35_tab: >CS_MAXPROV providers, invalid skipped ports, >CS_MAXPORTS, CAID-only, overlong CAID */
	{
		char buf[512];
		size_t pos = (size_t)snprintf(buf, sizeof(buf), "0;4294977296@0100:000068;12000@1234567890100:");
		for(int k = 0; k < 40; k++)
		{
			pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s%06X",
				k ? "," : "", (unsigned)(0x000001 + k));
		}
		pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, ";12001;12002@0500");
		memset(&ptab, 0, sizeof(ptab));
		chk_port_camd35_tab(buf, &ptab);

		if(ptab.nports != 3 ||
		   ptab.ports[0].s_port != 12000 || !ptab.ports[0].ncd ||
		   ptab.ports[0].ncd->ncd_ftab.nfilts != 0 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].caid != 0x0100 ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].nprids != CS_MAXPROV ||
		   ptab.ports[0].ncd->ncd_ftab.filts[0].prids[CS_MAXPROV - 1] != (uint32_t)CS_MAXPROV ||
		   ptab.ports[1].s_port != 12001 || !ptab.ports[1].ncd ||
		   ptab.ports[2].s_port != 12002 || !ptab.ports[2].ncd ||
		   ptab.ports[2].ncd->ncd_ftab.nfilts != 0 ||
		   ptab.ports[2].ncd->ncd_ftab.filts[0].caid != 0x0500 ||
		   ptab.ports[2].ncd->ncd_ftab.filts[0].nprids != 0 ||
		   ptab.ports[3].ncd != NULL)
		{
			test_failf("chk_port_camd35_tab bounds/skip/CAID-only handling failed (nports=%d)", ptab.nports);
			failures++;
		}
#ifdef MODULE_NEWCAMD
		else
		{
			/* CAID-only CS378x port must keep nfilts == 0 so chk_sfilter does not reject ECMs */
			struct s_client cl_c35;
			memset(&cl_c35, 0, sizeof(cl_c35));
			cl_c35.port_idx = 2;
			if(pthread_key_create(&getclient, NULL) == 0)
			{
				if(pthread_setspecific(getclient, &cl_c35) == 0)
				{
					int8_t saved_mg = cfg.ncd_mgclient;
					cfg.ncd_mgclient = 0;
					ECM_REQUEST er_c35;
					memset(&er_c35, 0, sizeof(er_c35));
					er_c35.caid = 0x0500;
					er_c35.prid = 0x032830;
					if(!chk_sfilter(&er_c35, &ptab))
					{
						test_failf("chk_sfilter rejected ECM on CAID-only CS378x port");
						failures++;
					}
					cfg.ncd_mgclient = saved_mg;
					pthread_setspecific(getclient, NULL);
				}
				else
				{
					test_failf("chk_port_camd35_tab: pthread_setspecific(getclient) failed");
					failures++;
				}
				pthread_key_delete(getclient);
				memset(&getclient, 0, sizeof(getclient));
			}
			else
			{
				test_failf("chk_port_camd35_tab: pthread_key_create(getclient) failed");
				failures++;
			}
		}
#endif
		clear_ptab(&ptab);

		/* >CS_MAXPORTS ports */
		char mbuf[512];
		pos = 0;
		for(int p = 0; p < CS_MAXPORTS + 5; p++)
		{
			pos += (size_t)snprintf(mbuf + pos, sizeof(mbuf) - pos, "%s%d", p ? ";" : "", 12000 + p);
		}
		memset(&ptab, 0, sizeof(ptab));
		chk_port_camd35_tab(mbuf, &ptab);
		if(ptab.nports != CS_MAXPORTS || ptab.ports[CS_MAXPORTS - 1].s_port != 12000 + CS_MAXPORTS - 1)
		{
			test_failf("chk_port_camd35_tab >CS_MAXPORTS clamp failed: nports=%d", ptab.nports);
			failures++;
		}
		clear_ptab(&ptab);
	}

	return failures;
}

#ifdef MODULE_GBOX
static int run_gbox_config_tests(void)
{
	int failures = 0;

	uint8_t saved_full_cfg = cfg.http_full_cfg;
	uint8_t saved_my_vers = cfg.gbox_my_vers;
	uint8_t saved_my_cpu_api = cfg.gbox_my_cpu_api;
	uint32_t saved_password = cfg.gbox_password;
	char sec[] = "gbox";

	/*
	 * Regression: with http_full_cfg=1, invalid or empty values for
	 * my_vers / my_cpu_api previously lacked `return;` and fell through
	 * into fprintf_conf(NULL, ...), causing a NULL FILE* SIGSEGV.
	 */
	cfg.http_full_cfg = 1;

	/* Valid my_vers values (1 and 2 hex digits, mixed case) */
	{
		char v_25[] = "25";
		char v_a[] = "a";
		char v_ff[] = "Ff";
		config_set(sec, "my_vers", v_25);
		if(cfg.gbox_my_vers != 0x25)
		{
			test_failf("gbox my_vers='25': got 0x%02X, expected 0x25", cfg.gbox_my_vers);
			failures++;
		}
		config_set(sec, "my_vers", v_a);
		if(cfg.gbox_my_vers != 0x0A)
		{
			test_failf("gbox my_vers='a': got 0x%02X, expected 0x0A", cfg.gbox_my_vers);
			failures++;
		}
		config_set(sec, "my_vers", v_ff);
		if(cfg.gbox_my_vers != 0xFF)
		{
			test_failf("gbox my_vers='Ff': got 0x%02X, expected 0xFF", cfg.gbox_my_vers);
			failures++;
		}
	}

	/* Invalid / empty my_vers values must fall back to default without crashing */
	{
		const char *bad_vals[] = { "", "02.2A 811.XXDD", "123", "ZZ" };
		size_t i;
		for(i = 0; i < ARRAY_SIZE(bad_vals); i++)
		{
			char buf[32];
			cs_strncpy(buf, bad_vals[i], sizeof(buf));
			cfg.gbox_my_vers = 0x11;
			config_set(sec, "my_vers", buf);
			if(cfg.gbox_my_vers != GBOX_MY_VERS_DEF)
			{
				test_failf("gbox my_vers='%s': got 0x%02X, expected default 0x%02X",
					bad_vals[i], cfg.gbox_my_vers, GBOX_MY_VERS_DEF);
				failures++;
			}
		}
	}

	/* Valid and invalid my_cpu_api values with http_full_cfg=1 */
	{
		char c_40[] = "40";
		char c_5[] = "5";
		config_set(sec, "my_cpu_api", c_40);
		if(cfg.gbox_my_cpu_api != 0x40)
		{
			test_failf("gbox my_cpu_api='40': got 0x%02X, expected 0x40", cfg.gbox_my_cpu_api);
			failures++;
		}
		config_set(sec, "my_cpu_api", c_5);
		if(cfg.gbox_my_cpu_api != 0x05)
		{
			test_failf("gbox my_cpu_api='5': got 0x%02X, expected 0x05", cfg.gbox_my_cpu_api);
			failures++;
		}

		const char *bad_vals[] = { "", "400", "GG" };
		size_t i;
		for(i = 0; i < ARRAY_SIZE(bad_vals); i++)
		{
			char buf[16];
			cs_strncpy(buf, bad_vals[i], sizeof(buf));
			cfg.gbox_my_cpu_api = 0x11;
			config_set(sec, "my_cpu_api", buf);
			if(cfg.gbox_my_cpu_api != GBOX_MY_CPU_API_DEF)
			{
				test_failf("gbox my_cpu_api='%s': got 0x%02X, expected default 0x%02X",
					bad_vals[i], cfg.gbox_my_cpu_api, GBOX_MY_CPU_API_DEF);
				failures++;
			}
		}
	}

	/* my_password valid, empty, and invalid with http_full_cfg=1 */
	{
		char p_ok[] = "1234ABCD";
		char p_empty[] = "";
		char p_bad[] = "nothex!";
		config_set(sec, "my_password", p_ok);
		if(cfg.gbox_password != 0x1234ABCD)
		{
			test_failf("gbox my_password='1234ABCD': got 0x%08X", cfg.gbox_password);
			failures++;
		}
		config_set(sec, "my_password", p_empty);
		if(cfg.gbox_password != 0)
		{
			test_failf("gbox my_password='': got 0x%08X, expected 0", cfg.gbox_password);
			failures++;
		}
		cfg.gbox_password = 0x1234ABCD;
		config_set(sec, "my_password", p_bad);
		if(cfg.gbox_password != 0)
		{
			test_failf("gbox my_password='nothex!': got 0x%08X, expected 0", cfg.gbox_password);
			failures++;
		}
	}

	cfg.http_full_cfg = saved_full_cfg;
	cfg.gbox_my_vers = saved_my_vers;
	cfg.gbox_my_cpu_api = saved_my_cpu_api;
	cfg.gbox_password = saved_password;

	return failures;
}

static int run_gbox_decompress_tests(void)
{
	int failures = 0;

	/* gbox_decompress() 64-bit lzo_uint safety & output buffer bounds */
	uint8_t buf[256];
	uint8_t orig[128];
	size_t i;
	memset(buf, 0, sizeof(buf));
	memset(orig, 0, sizeof(orig));
	for(i = 0; i < 12; i++)
		{ orig[i] = (uint8_t)(0xA0 + i); }
	memcpy(buf, orig, sizeof(orig));

	int32_t packed_len = (int32_t)sizeof(orig);
	gbox_compress(buf, packed_len, &packed_len);

	/* Reject decompression when packed_len <= max_len < unpacked_len (exercises LZO output bound) */
	if(packed_len >= 64)
	{
		test_failf("gbox_compress compressible payload unexpectedly packed to %d bytes", packed_len);
		failures++;
	}
	else
	{
		uint8_t small_buf[256];
		memcpy(small_buf, buf, sizeof(small_buf));
		int32_t small_len = packed_len;
		if(gbox_decompress(small_buf, &small_len, 64) == 0)
		{
			test_failf("gbox_decompress accepted 128-byte payload into max_len=64");
			failures++;
		}
	}

	/* Valid round-trip */
	int32_t unpacked_len = packed_len;
	if(gbox_decompress(buf, &unpacked_len, (int32_t)sizeof(buf)) != 0 ||
	   unpacked_len != (int32_t)sizeof(orig) || memcmp(buf, orig, sizeof(orig)) != 0)
	{
		test_failf("gbox_decompress round-trip failed (len=%d)", unpacked_len);
		failures++;
	}

	/* Reject invalid length < 12 and packed_len > max_len */
	int32_t short_len = 8;
	if(gbox_decompress(buf, &short_len, (int32_t)sizeof(buf)) == 0)
	{
		test_failf("gbox_decompress accepted length < 12");
		failures++;
	}
	int32_t over_len = 100;
	if(gbox_decompress(buf, &over_len, 64) == 0)
	{
		test_failf("gbox_decompress accepted input length > max_len");
		failures++;
	}

	return failures;
}

static int run_gbox_network_policy_tests(void)
{
	int failures = 0;

	/* 1. Fallback errno classification */
	{
		const int fallback_errs[] = { ENETUNREACH, EHOSTUNREACH, EADDRNOTAVAIL, EAFNOSUPPORT, EACCES, EINVAL, ENETDOWN };
		const int non_fallback_errs[] = { 0, EAGAIN, ENOBUFS, EMSGSIZE };
		size_t i;
		for(i = 0; i < ARRAY_SIZE(fallback_errs); i++)
		{
			if(!gbox_is_ipv6_fallback_errno(fallback_errs[i]))
			{
				test_failf("gbox_is_ipv6_fallback_errno(%d) expected true", fallback_errs[i]);
				failures++;
			}
		}
		for(i = 0; i < ARRAY_SIZE(non_fallback_errs); i++)
		{
			if(gbox_is_ipv6_fallback_errno(non_fallback_errs[i]))
			{
				test_failf("gbox_is_ipv6_fallback_errno(%d) expected false", non_fallback_errs[i]);
				failures++;
			}
		}
	}

	/* 2. Address-list selection (family preference & sticky preferred_ip) */
	{
		IN_ADDR_T v4a, v4b, out;
		cs_inet_addr("192.0.2.10", &v4a);
		cs_inet_addr("192.0.2.20", &v4b);

		if(gbox_pick_addr(NULL, 0, AF_INET, NULL, &out))
		{
			test_failf("gbox_pick_addr(empty) unexpectedly succeeded");
			failures++;
		}

		IN_ADDR_T list_v4[2] = { v4a, v4b };
		if(!gbox_pick_addr(list_v4, 2, AF_INET, NULL, &out) || !IP_EQUAL(out, v4a))
		{
			test_failf("gbox_pick_addr(AF_INET) did not pick first IPv4");
			failures++;
		}
		if(!gbox_pick_addr(list_v4, 2, AF_INET, &v4b, &out) || !IP_EQUAL(out, v4b))
		{
			test_failf("gbox_pick_addr(AF_INET, preferred=v4b) did not keep preferred IP");
			failures++;
		}
#ifdef IPV6SUPPORT
		IN_ADDR_T v6a, v6b;
		cs_inet_addr("2001:db8::10", &v6a);
		cs_inet_addr("2001:db8::20", &v6b);
		IN_ADDR_T dual[4] = { v4a, v6a, v4b, v6b };

		/* AF_UNSPEC prefers IPv6 over earlier IPv4 when no preferred IP matches */
		if(!gbox_pick_addr(dual, 4, AF_UNSPEC, NULL, &out) || !IP_EQUAL(out, v6a))
		{
			test_failf("gbox_pick_addr(AF_UNSPEC, dual) did not prefer IPv6");
			failures++;
		}
		/* AF_INET filters out IPv6 */
		if(!gbox_pick_addr(dual, 4, AF_INET, &v6a, &out) || !IP_EQUAL(out, v4a))
		{
			test_failf("gbox_pick_addr(AF_INET, dual) did not select IPv4");
			failures++;
		}
		/* AF_INET6 filters out IPv4 and honors sticky IPv6 */
		if(!gbox_pick_addr(dual, 4, AF_INET6, &v6b, &out) || !IP_EQUAL(out, v6b))
		{
			test_failf("gbox_pick_addr(AF_INET6, dual, preferred=v6b) failed");
			failures++;
		}
		/* AF_INET6 returns false when only IPv4 exists */
		if(gbox_pick_addr(list_v4, 2, AF_INET6, NULL, &out))
		{
			test_failf("gbox_pick_addr(AF_INET6, v4-only) unexpectedly succeeded");
			failures++;
		}
#endif
	}

	/* 3. Incoming IP verification, dual-stack handling, DNS errors, ipv4force, and reconnect throttling */
	{
		enum gbox_ip_action act;

		/* ipv4force=1 + verified IPv6 source -> accept without redirecting outbound or reconnecting */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, false, GBOX_DNS_MATCH, false, false, false, false, true, 1000, 0);
		if(act != GBOX_IP_ACCEPT_KEEP)
		{
			test_failf("ipv4force + verified IPv6 source: got %d, expected ACCEPT_KEEP", act);
			failures++;
		}

		/* Online dual-stack peer with confirmed dest switching family -> keep online & dest */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, false, GBOX_DNS_MATCH, true,
			gbox_dest_is_confirmed(true, 0), false, false, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_KEEP)
		{
			test_failf("online confirmed dest dual-stack switch: got %d, expected ACCEPT_KEEP", act);
			failures++;
		}

		/* Previously confirmed dest stays confirmed after 1 unanswered hello, expires after 2 */
		if(!gbox_dest_is_confirmed(true, 1))
		{
			test_failf("gbox_dest_is_confirmed(true, 1) expected true");
			failures++;
		}
		if(gbox_dest_is_confirmed(true, GBOX_DEST_UNCONFIRMED_HELLOS))
		{
			test_failf("gbox_dest_is_confirmed(true, %d) expected false", GBOX_DEST_UNCONFIRMED_HELLOS);
			failures++;
		}
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, true, GBOX_DNS_MATCH, true,
			gbox_dest_is_confirmed(true, GBOX_DEST_UNCONFIRMED_HELLOS), false, true, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_ADOPT)
		{
			test_failf("expired confirmed dest + verified HelloL from other family: got %d, expected ACCEPT_ADOPT", act);
			failures++;
		}

		/* Offline/unconfirmed valid IPv4 dest receiving a reply (HelloR/HelloC/CW) from verified IPv6 -> keep working IPv4 dest */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, false, GBOX_DNS_MATCH, false, false, true, false, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_KEEP)
		{
			test_failf("unconfirmed valid dest + verified reply from other family: got %d, expected ACCEPT_KEEP", act);
			failures++;
		}

		/* DS-Lite / CGNAT: dead IPv4 dest (unconfirmed) receiving unsolicited HelloL from verified IPv6 -> adopt IPv6 */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, false, GBOX_DNS_MATCH, false, false, false, false, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_ADOPT)
		{
			test_failf("offline unconfirmed dest + unsolicited HelloL from IPv6: got %d, expected ACCEPT_ADOPT", act);
			failures++;
		}
		/* Same even if peer was marked online by earlier unsolicited HelloL without any confirmed reply */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, false, GBOX_DNS_MATCH, true, false, false, false, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_ADOPT)
		{
			test_failf("online unconfirmed dest + repeated HelloL from IPv6: got %d, expected ACCEPT_ADOPT", act);
			failures++;
		}

		/* Offline dual-stack peer: unconfirmed IPv6 dest + verified IPv4 HelloL -> adopt IPv4 */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, true, GBOX_DNS_MATCH, false, false, false, false, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_ADOPT)
		{
			test_failf("offline IPv6 dest + verified IPv4 source: got %d, expected ACCEPT_ADOPT", act);
			failures++;
		}

		/* Offline peer whose old dest left DNS + verified new source -> adopt new source */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, false, GBOX_DNS_NO_MATCH, false, false, false, false, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_ADOPT)
		{
			test_failf("offline old dest stale + verified new IP: got %d, expected ACCEPT_ADOPT", act);
			failures++;
		}

		/* Online peer whose old dest left DNS -> reconnect (and throttle rapid repeats) */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, true, GBOX_DNS_NO_MATCH, true, true, false, false, false, 1000, 0);
		if(act != GBOX_IP_RECONNECT)
		{
			test_failf("online genuine IP change: got %d, expected RECONNECT", act);
			failures++;
		}
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, true, GBOX_DNS_NO_MATCH, true, true, false, false, false, 1005, 1000);
		if(act != GBOX_IP_DROP_THROTTLED)
		{
			test_failf("online IP change within throttle window: got %d, expected DROP_THROTTLED", act);
			failures++;
		}

		/* Transient DNS error on incoming lookup: keep online previously-verified source, drop unverified without reconnect */
		act = gbox_eval_incoming_ip(GBOX_DNS_ERROR, false, GBOX_DNS_NO_MATCH, true, true, false, true, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_KEEP)
		{
			test_failf("DNS error on online previously-verified source: got %d, expected ACCEPT_KEEP", act);
			failures++;
		}
		act = gbox_eval_incoming_ip(GBOX_DNS_ERROR, false, GBOX_DNS_NO_MATCH, true, true, false, false, false, 1000, 0);
		if(act != GBOX_IP_DROP_THROTTLED)
		{
			test_failf("DNS error on unverified source: got %d, expected DROP_THROTTLED", act);
			failures++;
		}
		/* Transient DNS error on proxy lookup must not replace a confirmed destination */
		act = gbox_eval_incoming_ip(GBOX_DNS_MATCH, false, GBOX_DNS_ERROR, true, true, false, true, false, 1000, 0);
		if(act != GBOX_IP_ACCEPT_KEEP)
		{
			test_failf("DNS error on proxy lookup with confirmed dest: got %d, expected ACCEPT_KEEP", act);
			failures++;
		}

		/* Unverified source IP (genuine NO_MATCH) -> first triggers reconnect, repeats within 10s throttled, after 10s allowed */
		act = gbox_eval_incoming_ip(GBOX_DNS_NO_MATCH, true, GBOX_DNS_MATCH, false, false, false, false, false, 1000, 0);
		if(act != GBOX_IP_RECONNECT)
		{
			test_failf("unverified source first attempt: got %d, expected RECONNECT", act);
			failures++;
		}
		act = gbox_eval_incoming_ip(GBOX_DNS_NO_MATCH, true, GBOX_DNS_MATCH, false, false, false, false, false, 1009, 1000);
		if(act != GBOX_IP_DROP_THROTTLED)
		{
			test_failf("unverified source at +9s: got %d, expected DROP_THROTTLED", act);
			failures++;
		}
		act = gbox_eval_incoming_ip(GBOX_DNS_NO_MATCH, true, GBOX_DNS_MATCH, false, false, false, false, false, 1010, 1000);
		if(act != GBOX_IP_RECONNECT)
		{
			test_failf("unverified source at +10s: got %d, expected RECONNECT", act);
			failures++;
		}
	}

	/* 4. Hello retry & IPv6->IPv4 fast fallback timing */
	{
		enum gbox_hello_retry_action r;

		/* Uninitialized -> INIT */
		r = gbox_eval_hello_retry(false, false, false, false, false, true, false, false, 0, 180);
		if(r != GBOX_RETRY_INIT)
		{
			test_failf("retry(uninit): got %d, expected INIT", r);
			failures++;
		}
		/* Online or has_user or ignored -> NONE */
		if(gbox_eval_hello_retry(true, true, false, false, false, true, true, false, 500, 180) != GBOX_RETRY_NONE ||
		   gbox_eval_hello_retry(true, false, true, false, false, true, true, false, 500, 180) != GBOX_RETRY_NONE ||
		   gbox_eval_hello_retry(true, false, false, true, false, true, true, false, 500, 180) != GBOX_RETRY_NONE)
		{
			test_failf("retry(online/has_user/ignored) expected NONE");
			failures++;
		}
		/* Dual-stack IPv6 fast fallback at 10s, suppressed before 10s or after tried or with ipv4force */
		if(gbox_eval_hello_retry(true, false, false, false, false, true, true, false, 9, 180) != GBOX_RETRY_NONE)
		{
			test_failf("retry(v6, 9s) expected NONE");
			failures++;
		}
		if(gbox_eval_hello_retry(true, false, false, false, false, true, true, false, 10, 180) != GBOX_RETRY_IPV6_FALLBACK)
		{
			test_failf("retry(v6, 10s) expected IPV6_FALLBACK");
			failures++;
		}
		if(gbox_eval_hello_retry(true, false, false, false, false, true, true, true, 10, 180) != GBOX_RETRY_NONE)
		{
			test_failf("retry(v6, already tried) expected NONE");
			failures++;
		}
		if(gbox_eval_hello_retry(true, false, false, false, true, true, true, false, 10, 180) != GBOX_RETRY_NONE)
		{
			test_failf("retry(v6, ipv4force=1) expected NONE");
			failures++;
		}
		/* Periodic retry at reconnect_interval */
		if(gbox_eval_hello_retry(true, false, false, false, false, true, false, true, 179, 180) != GBOX_RETRY_NONE)
		{
			test_failf("retry(179s/180s) expected NONE");
			failures++;
		}
		if(gbox_eval_hello_retry(true, false, false, false, false, true, false, true, 180, 180) != GBOX_RETRY_PERIODIC)
		{
			test_failf("retry(180s/180s) expected PERIODIC");
			failures++;
		}
	}

	/* 5. Reconnect state machine: atomic reservation, completion throttle, manual/IP-change overlap, cancel */
	{
		struct gbox_reconnect_state st;
		uint32_t seq1 = 0, seq2 = 0, seq3 = 0, seq4 = 0, claimed = 0;
		bool is_ipc = false;
		memset(&st, 0, sizeof(st));

		/* Initial IP-change reservation succeeds and coalesces concurrent IP-change attempts */
		if(!gbox_reconnect_try_reserve(&st, true, 1000, &seq1) || seq1 != 1)
		{
			test_failf("reconnect_try_reserve(first ipchange) failed");
			failures++;
		}
		if(gbox_reconnect_try_reserve(&st, true, 1020, &seq2))
		{
			test_failf("reconnect_try_reserve() allowed concurrent in-flight ipchange");
			failures++;
		}

		/* Claiming and completing after 8s slow DNS refreshes completion timestamp to 1008 */
		if(!gbox_reconnect_claim(&st, &claimed, &is_ipc) || claimed != seq1 || !is_ipc)
		{
			test_failf("reconnect_claim(ipchange) mismatch (claimed=%u, ipc=%d)", claimed, is_ipc);
			failures++;
		}
		gbox_reconnect_complete(&st, claimed, is_ipc, 1008);

		/* Post-completion throttle window: +9s after completion (1017) blocked even if caller started at 1000 */
		if(gbox_reconnect_try_reserve(&st, true, 1017, &seq2))
		{
			test_failf("reconnect_try_reserve(+9s after completion) was not throttled");
			failures++;
		}
		if(!gbox_reconnect_try_reserve(&st, true, 1018, &seq2) || seq2 != 2)
		{
			test_failf("reconnect_try_reserve(+10s after completion) failed");
			failures++;
		}
		if(!gbox_reconnect_claim(&st, &claimed, &is_ipc) || claimed != seq2 || !is_ipc)
		{
			test_failf("reconnect_claim(second ipchange) failed");
			failures++;
		}
		gbox_reconnect_complete(&st, claimed, is_ipc, 1020);

		/* Overlapping manual reconnect (executing) + newly queued IP-change reconnect */
		if(!gbox_reconnect_try_reserve(&st, false, 2000, &seq3) ||
		   !gbox_reconnect_claim(&st, &claimed, &is_ipc) || claimed != seq3 || is_ipc)
		{
			test_failf("manual reconnect reserve/claim failed");
			failures++;
		}
		if(!gbox_reconnect_try_reserve(&st, true, 2001, &seq4) || seq4 != seq3 + 1)
		{
			test_failf("ipchange reserve during in-flight manual reconnect failed");
			failures++;
		}
		/* Completing the manual reconnect must NOT clear ipchange_seq or overwrite last_ipchange_time */
		gbox_reconnect_complete(&st, seq3, false, 2002);
		if(st.ipchange_seq != seq4 || st.last_ipchange_time != 1020)
		{
			test_failf("manual reconnect completion clobbered queued ipchange state");
			failures++;
		}
		/* Worker next claims the queued IP-change request and completes it at 2009 */
		if(!gbox_reconnect_claim(&st, &claimed, &is_ipc) || claimed != seq4 || !is_ipc)
		{
			test_failf("queued ipchange was not claimed after manual reconnect finished");
			failures++;
		}
		gbox_reconnect_complete(&st, claimed, is_ipc, 2009);
		if(st.ipchange_seq != 0 || st.last_ipchange_time != 2009 ||
		   gbox_reconnect_try_reserve(&st, true, 2018, NULL) ||
		   !gbox_reconnect_try_reserve(&st, true, 2019, &seq1))
		{
			test_failf("ipchange completion after manual overlap failed throttle check");
			failures++;
		}

		/* Failed scheduling cancel: clears pending AND preserves prior completion timestamp for immediate retry */
		gbox_reconnect_cancel(&st, seq1, true);
		if(gbox_reconnect_claim(&st, &claimed, &is_ipc) || st.ipchange_seq != 0 || st.last_ipchange_time != 2009)
		{
			test_failf("reconnect_cancel(sole ipchange) left pending state or clobbered completion time");
			failures++;
		}
		if(!gbox_reconnect_try_reserve(&st, true, 2019, &seq1))
		{
			test_failf("immediate retry after canceled ipchange reservation was unexpectedly throttled");
			failures++;
		}
		gbox_reconnect_cancel(&st, seq1, true);

		/* Superseded cancel must not clobber newer concurrent request */
		if(!gbox_reconnect_try_reserve(&st, false, 3000, &seq1) ||
		   !gbox_reconnect_try_reserve(&st, true, 3000, &seq2))
		{
			test_failf("setup for superseded cancel test failed");
			failures++;
		}
		gbox_reconnect_cancel(&st, seq1, false);
		if(!gbox_reconnect_claim(&st, &claimed, &is_ipc) || claimed != seq2 || !is_ipc)
		{
			test_failf("superseded manual cancel clobbered newer ipchange request");
			failures++;
		}
		gbox_reconnect_complete(&st, claimed, is_ipc, 3005);

		/* Cancelling a newer manual request must NOT drop an earlier queued unclaimed ipchange request */
		if(!gbox_reconnect_try_reserve(&st, true, 3020, &seq1) ||
		   !gbox_reconnect_try_reserve(&st, false, 3020, &seq2))
		{
			test_failf("setup for earlier-queued preservation test failed");
			failures++;
		}
		gbox_reconnect_cancel(&st, seq2, false);
		if(!gbox_reconnect_claim(&st, &claimed, &is_ipc) || claimed != seq1 || !is_ipc)
		{
			test_failf("cancelling newer manual request dropped earlier queued ipchange");
			failures++;
		}
		/* Cancelling a request already claimed by worker is a no-op */
		gbox_reconnect_cancel(&st, seq1, true);
		/* Every claimed sequence must be completed; before completion, claim sees it as still pending */
		if(!gbox_reconnect_claim(&st, &claimed, &is_ipc) || claimed != seq1 || !is_ipc)
		{
			test_failf("uncompleted claimed sequence was unexpectedly cleared before completion");
			failures++;
		}
		gbox_reconnect_complete(&st, claimed, is_ipc, 3025);
		if(st.last_ipchange_time != 3025 || st.ipchange_seq != 0 || gbox_reconnect_claim(&st, &claimed, &is_ipc))
		{
			test_failf("cancel after claim corrupted completion state");
			failures++;
		}

		/* Atomic IP-change destination adoption: published with reservation, base generation, and reader config */
		struct gbox_adopt_target adopt_in;
		struct gbox_adopt_target adopt_out;
		memset(&adopt_in, 0, sizeof(adopt_in));
		cs_inet_addr("203.0.113.55", &adopt_in.ip);
		adopt_in.base_gen = 10;
		adopt_in.port = 12345;
		adopt_in.is_v4 = 1;
		adopt_in.ipv4force = 0;
		cs_strncpy(adopt_in.device, "peer.example.test", sizeof(adopt_in.device));
		uint32_t claimed_manual = 0;
		bool has_meta = false;
		bool has_adopt = false;
		if(!gbox_reconnect_try_reserve_adopt(&st, 4000, true, &adopt_in, &seq1) ||
		   !st.has_adopt_ip || !st.has_ipchange_meta || st.adopt.base_gen != 10 || strcmp(st.adopt.device, "peer.example.test") != 0)
		{
			test_failf("reserve_adopt failed to store adopted IP, generation, and config atomically");
			failures++;
		}
		/* Cancelled reservation clears pending seq, metadata, and adopted target without mutating live peer */
		gbox_reconnect_cancel(&st, seq1, true);
		if(st.has_adopt_ip || st.has_ipchange_meta || gbox_reconnect_claim_ex(&st, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out))
		{
			test_failf("cancel of reserve_adopt left stale adopted target or pending seq");
			failures++;
		}
		/* Manual reconnect running concurrently does NOT consume a queued IP-change's adopted target */
		if(!gbox_reconnect_try_reserve(&st, false, 4010, &seq1) ||
		   !gbox_reconnect_claim_ex(&st, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   is_ipc || !claimed_manual || has_meta || has_adopt)
		{
			test_failf("manual claim unexpectedly reported ipchange or missing manual token");
			failures++;
		}
		adopt_in.base_gen = 12;
		if(!gbox_reconnect_try_reserve_adopt(&st, 4011, true, &adopt_in, &seq2))
		{
			test_failf("reserve_adopt while manual reconnect in flight failed");
			failures++;
		}
		/* Superseded manual reservation + cancel must NOT clear queued IP-change adopt target or leave manual_req pending */
		if(!gbox_reconnect_try_reserve(&st, false, 4011, &seq3))
		{
			test_failf("manual reserve after reserve_adopt failed");
			failures++;
		}
		gbox_reconnect_cancel(&st, seq3, false);
		gbox_reconnect_complete_ex(&st, seq1, false, claimed_manual, true, 4012);
		if(!gbox_reconnect_claim_ex(&st, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   claimed != seq2 || !is_ipc || claimed_manual != 0 || !has_meta || !has_adopt || !adopt_out.is_v4 ||
		   adopt_out.base_gen != 12 || adopt_out.port != 12345 || strcmp(adopt_out.device, "peer.example.test") != 0 ||
		   !IP_EQUAL(adopt_out.ip, adopt_in.ip) || st.has_adopt_ip || st.has_ipchange_meta)
		{
			test_failf("ipchange claim_ex did not deliver and consume adopted target atomically");
			failures++;
		}
		/* Stale destination & config guard: rejects gen change, device change, port change, or ipv4force change */
		if(!gbox_reconnect_can_apply_adopt(has_adopt, 12, &adopt_out, "peer.example.test", 12345, false) ||
		   gbox_reconnect_can_apply_adopt(has_adopt, 13, &adopt_out, "peer.example.test", 12345, false) ||
		   gbox_reconnect_can_apply_adopt(has_adopt, 12, &adopt_out, "other.example.test", 12345, false) ||
		   gbox_reconnect_can_apply_adopt(has_adopt, 12, &adopt_out, "peer.example.test", 54321, false) ||
		   gbox_reconnect_can_apply_adopt(has_adopt, 12, &adopt_out, "peer.example.test", 12345, true) ||
		   gbox_reconnect_can_apply_adopt(false, 12, &adopt_out, "peer.example.test", 12345, false))
		{
			test_failf("gbox_reconnect_can_apply_adopt failed generation/config guard");
			failures++;
		}
		gbox_reconnect_complete_ex(&st, claimed, is_ipc, claimed_manual, true, 4015);

		/* Non-adoption IP-change still carries metadata (base_gen/config); coalescing with an independent manual
		 * reconnect preserves claimed_manual so stale IP-change does not drop manual reconnect or consume throttle */
		adopt_in.base_gen = 20;
		if(!gbox_reconnect_try_reserve_adopt(&st, 4030, false, &adopt_in, &seq1) ||
		   !gbox_reconnect_try_reserve(&st, false, 4030, &seq2))
		{
			test_failf("non-adopt ipchange + manual coalescing setup failed");
			failures++;
		}
		if(!gbox_reconnect_claim_ex(&st, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   claimed != seq2 || !is_ipc || !claimed_manual || !has_meta || has_adopt || adopt_out.base_gen != 20)
		{
			test_failf("coalesced non-adopt ipchange + manual claim did not preserve both manual token and metadata");
			failures++;
		}
		/* Complete without updating throttle (simulating stale ipchange + valid manual reconnect) */
		gbox_reconnect_complete_ex(&st, claimed, is_ipc, claimed_manual, false, 4031);
		if(st.last_ipchange_time != 4015 || st.ipchange_seq != 0 ||
		   gbox_reconnect_claim_ex(&st, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out))
		{
			test_failf("discarded stale ipchange unexpectedly updated throttle or left work pending");
			failures++;
		}

		/* Out-of-order double manual cancel clears pending state completely */
		if(!gbox_reconnect_try_reserve(&st, false, 4050, &seq1) ||
		   !gbox_reconnect_try_reserve(&st, false, 4050, &seq2))
		{
			test_failf("double manual reserve setup failed");
			failures++;
		}
		gbox_reconnect_cancel(&st, seq1, false);
		gbox_reconnect_cancel(&st, seq2, false);
		if(gbox_reconnect_claim_ex(&st, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out))
		{
			test_failf("out-of-order double manual cancel left work pending");
			failures++;
		}

		/* Worker dispatch loop, production kill-abort completion, and post-DNS config-change discard guards:
		 * 1) Killed proxy enters dispatch loop and exits immediately before claiming pending reconnect.
		 * 2) Production gbox_reconnect_abort_if_stopped() completes a claimed sequence when kill is set.
		 * 3) Production gbox_reconnect_finish_if_cfg_changed() discards stale reconnect when reader device/port changes
		 *    during DNS without consuming the IP-change throttle window, leaving a newer queued reconnect claimable.
		 * 4) Live worker with disabled reader drains pending work items and exits loop cleanly. */
		struct s_reader loop_rdr;
		struct s_client loop_cli;
		struct gbox_peer loop_peer;
		memset(&loop_rdr, 0, sizeof(loop_rdr));
		memset(&loop_cli, 0, sizeof(loop_cli));
		memset(&loop_peer, 0, sizeof(loop_peer));
		cs_lock_create(__func__, &loop_peer.lock, "test_gbox_peer_lock", 5000);
		loop_rdr.typ = R_GBOX;
		cs_strncpy(loop_rdr.device, "old.example.test", sizeof(loop_rdr.device));
		loop_rdr.r_port = 1111;
		loop_cli.reader = &loop_rdr;
		loop_cli.gbox = &loop_peer;
		loop_cli.kill = 1;
		gbox_reconnect_try_reserve(&loop_peer.reconnect_state, false, 4100, &seq1);
		gbox_send_reader_hello(&loop_cli);
		if(loop_peer.reconnect_state.claimed_seq != 0 || loop_peer.reconnect_state.done_seq != 0)
		{
			test_failf("killed proxy did not exit dispatch loop before claiming");
			failures++;
		}
		/* Exercise production post-claim kill-abort path directly */
		if(!gbox_reconnect_claim_ex(&loop_peer.reconnect_state, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   claimed != seq1)
		{
			test_failf("expected pending reconnect claim before kill-abort completion");
			failures++;
		}
		loop_cli.kill = 0;
		if(gbox_reconnect_abort_if_stopped(&loop_cli, claimed, is_ipc, claimed_manual))
		{
			test_failf("gbox_reconnect_abort_if_stopped unexpectedly aborted live proxy");
			failures++;
		}
		loop_cli.kill = 1;
		if(!gbox_reconnect_abort_if_stopped(&loop_cli, claimed, is_ipc, claimed_manual))
		{
			test_failf("gbox_reconnect_abort_if_stopped did not abort killed proxy");
			failures++;
		}
		if(loop_peer.reconnect_state.done_seq != seq1 ||
		   gbox_reconnect_claim_ex(&loop_peer.reconnect_state, &claimed, &is_ipc, NULL, NULL, NULL, NULL))
		{
			test_failf("production kill-abort path did not complete claimed reconnect");
			failures++;
		}
		/* Exercise production post-DNS config-change discard path directly */
		loop_cli.kill = 0;
		gbox_reconnect_try_reserve(&loop_peer.reconnect_state, true, 4200, &seq1);
		if(!gbox_reconnect_claim_ex(&loop_peer.reconnect_state, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   claimed != seq1 || !is_ipc)
		{
			test_failf("setup for post-DNS config-change discard test failed");
			failures++;
		}
		if(gbox_reconnect_finish_if_cfg_changed(&loop_cli, &loop_rdr, "old.example.test", 1111, false, claimed, is_ipc, claimed_manual))
		{
			test_failf("gbox_reconnect_finish_if_cfg_changed triggered when config was unchanged");
			failures++;
		}
		/* Simulate WebIf changing reader device & port and queueing a fresh manual reconnect during DNS */
		cs_strncpy(loop_rdr.device, "new.example.test", sizeof(loop_rdr.device));
		loop_rdr.r_port = 2222;
		gbox_reconnect_try_reserve(&loop_peer.reconnect_state, false, 4201, &seq2);
		if(!gbox_reconnect_finish_if_cfg_changed(&loop_cli, &loop_rdr, "old.example.test", 1111, false, claimed, is_ipc, claimed_manual))
		{
			test_failf("gbox_reconnect_finish_if_cfg_changed did not discard reconnect after config change");
			failures++;
		}
		/* Stale seq1 completed without consuming throttle, while new config's seq2 remains claimable */
		if(loop_peer.reconnect_state.done_seq != seq1 || loop_peer.reconnect_state.last_ipchange_time != 0 ||
		   !gbox_reconnect_claim_ex(&loop_peer.reconnect_state, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   claimed != seq2 || is_ipc || !claimed_manual)
		{
			test_failf("post-DNS config-change discard corrupted throttle or lost updated reconnect");
			failures++;
		}
		gbox_reconnect_complete_ex(&loop_peer.reconnect_state, claimed, is_ipc, claimed_manual, true, 4202);
		/* Exercise production post-DNS generation-change guard directly:
		 * (a) Pure IP-change whose addr_gen changed during DNS is discarded without consuming throttle.
		 * (b) Coalesced IP-change + manual request keeps the manual reconnect running while clearing ipchange_valid. */
		if(!gbox_reconnect_try_reserve(&loop_peer.reconnect_state, true, 4250, &seq1) ||
		   !gbox_reconnect_claim_ex(&loop_peer.reconnect_state, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   claimed != seq1 || !is_ipc || claimed_manual != 0)
		{
			test_failf("setup for post-DNS gen-change discard test failed");
			failures++;
		}
		bool ipc_valid = true;
		if(gbox_reconnect_finish_if_gen_changed(&loop_cli, true, &ipc_valid, claimed, is_ipc, claimed_manual) || !ipc_valid)
		{
			test_failf("gbox_reconnect_finish_if_gen_changed triggered when gen was unchanged");
			failures++;
		}
		if(!gbox_reconnect_finish_if_gen_changed(&loop_cli, false, &ipc_valid, claimed, is_ipc, claimed_manual) ||
		   ipc_valid || loop_peer.reconnect_state.done_seq != seq1 || loop_peer.reconnect_state.last_ipchange_time != 0)
		{
			test_failf("post-DNS gen-change did not discard pure IP-change without consuming throttle");
			failures++;
		}
		if(!gbox_reconnect_try_reserve(&loop_peer.reconnect_state, true, 4260, &seq1) ||
		   !gbox_reconnect_try_reserve(&loop_peer.reconnect_state, false, 4260, &seq2) ||
		   !gbox_reconnect_claim_ex(&loop_peer.reconnect_state, &claimed, &is_ipc, &claimed_manual, &has_meta, &has_adopt, &adopt_out) ||
		   claimed != seq2 || !is_ipc || !claimed_manual)
		{
			test_failf("setup for post-DNS gen-change coalesced manual test failed");
			failures++;
		}
		ipc_valid = true;
		if(gbox_reconnect_finish_if_gen_changed(&loop_cli, false, &ipc_valid, claimed, is_ipc, claimed_manual) ||
		   ipc_valid || loop_peer.reconnect_state.done_seq == seq2)
		{
			test_failf("post-DNS gen-change dropped coalesced manual reconnect or left ipchange_valid set");
			failures++;
		}
		gbox_reconnect_complete_ex(&loop_peer.reconnect_state, claimed, is_ipc, claimed_manual, ipc_valid, 4261);
		if(loop_peer.reconnect_state.done_seq != seq2 || loop_peer.reconnect_state.last_ipchange_time != 0)
		{
			test_failf("coalesced manual completion after stale ipchange consumed throttle");
			failures++;
		}
		/* Reader config comparison & online keepalive send guards:
		 * - Unchanged config permits cached-address keepalive send even if DNS failed.
		 * - Changed device, port, or ipv4force suppresses keepalive send. */
		if(!gbox_reader_cfg_matches("host.test", 1234, false, "host.test", 1234, false) ||
		   gbox_reader_cfg_matches("host.test", 1234, false, "other.test", 1234, false) ||
		   gbox_reader_cfg_matches("host.test", 1234, false, "host.test", 4321, false) ||
		   gbox_reader_cfg_matches("host.test", 1234, false, "host.test", 1234, true))
		{
			test_failf("gbox_reader_cfg_matches failed config comparison");
			failures++;
		}
		if(!gbox_keepalive_can_send(true, true, true, "host.test", 1234, false, "host.test", 1234, false) ||
		   gbox_keepalive_can_send(true, true, true, "other.test", 1234, false, "host.test", 1234, false) ||
		   gbox_keepalive_can_send(true, true, true, "host.test", 4321, false, "host.test", 1234, false) ||
		   gbox_keepalive_can_send(true, true, true, "host.test", 1234, true, "host.test", 1234, false) ||
		   gbox_keepalive_can_send(false, true, true, "host.test", 1234, false, "host.test", 1234, false) ||
		   gbox_keepalive_can_send(true, false, true, "host.test", 1234, false, "host.test", 1234, false) ||
		   gbox_keepalive_can_send(true, true, false, "host.test", 1234, false, "host.test", 1234, false))
		{
			test_failf("gbox_keepalive_can_send failed keepalive suppression/allow guard");
			failures++;
		}
		/* End-to-end worker execution: stale IP-change (gen or config mismatch, with no manual request)
		 * is discarded by gbox_send_reader_hello() -> gbox_reconnect_peer_run() without touching peer IP,
		 * resetting peer state, performing DNS, or consuming the throttle window. */
		loop_cli.kill = 0;
		loop_rdr.enable = 1;
		loop_peer.initialized = 1;
		loop_peer.online = 1;
		loop_peer.addr_gen = 5;
		IN_ADDR_T keep_ip;
		cs_inet_addr("198.51.100.77", &keep_ip);
		IP_ASSIGN(loop_cli.ip, keep_ip);
		struct gbox_adopt_target stale_target;
		memset(&stale_target, 0, sizeof(stale_target));
		cs_inet_addr("203.0.113.99", &stale_target.ip);
		stale_target.base_gen = 4; /* stale generation (cur is 5) */
		stale_target.port = 2222;
		stale_target.is_v4 = 1;
		cs_strncpy(stale_target.device, "new.example.test", sizeof(stale_target.device));
		if(!gbox_reconnect_try_reserve_adopt(&loop_peer.reconnect_state, 4300, true, &stale_target, &seq1))
		{
			test_failf("setup for end-to-end stale ipchange worker test failed");
			failures++;
		}
		gbox_send_reader_hello(&loop_cli);
		if(loop_peer.reconnect_state.done_seq != seq1 || loop_peer.reconnect_state.last_ipchange_time != 0 ||
		   !IP_EQUAL(loop_cli.ip, keep_ip) || loop_peer.addr_gen != 5 || !loop_peer.online)
		{
			test_failf("worker did not cleanly discard stale-gen ipchange without side effects");
			failures++;
		}
		/* Same end-to-end check for non-adopt IP-change whose reader config changed before worker ran */
		stale_target.base_gen = 5;
		cs_strncpy(stale_target.device, "stale.example.test", sizeof(stale_target.device));
		if(!gbox_reconnect_try_reserve_adopt(&loop_peer.reconnect_state, 4305, false, &stale_target, &seq2))
		{
			test_failf("setup for end-to-end stale-config non-adopt ipchange test failed");
			failures++;
		}
		gbox_send_reader_hello(&loop_cli);
		if(loop_peer.reconnect_state.done_seq != seq2 || loop_peer.reconnect_state.last_ipchange_time != 0 ||
		   !IP_EQUAL(loop_cli.ip, keep_ip) || loop_peer.addr_gen != 5 || !loop_peer.online)
		{
			test_failf("worker did not cleanly discard stale-config non-adopt ipchange");
			failures++;
		}
		/* Live worker with disabled reader drains card-update/HERE work bits and exits loop cleanly */
		loop_cli.kill = 0;
		loop_rdr.enable = 0;
		loop_peer.initialized = 1;
		loop_peer.online = 1;
		loop_peer.pending_work = 0x38;
		gbox_send_reader_hello(&loop_cli);
		if(loop_peer.pending_work != 0)
		{
			test_failf("worker dispatch loop did not drain pending work on disabled reader");
			failures++;
		}
		cs_lock_destroy(__func__, &loop_peer.lock);

		/* Deferred IPv6->IPv4 fallback generation tracking and stale-gen rejection */
		uint8_t fb_mask = 0;
		uint32_t fb_gen = 0;
		gbox_ipv6_fb_record(&fb_mask, &fb_gen, 0x01, 5);
		gbox_ipv6_fb_record(&fb_mask, &fb_gen, 0x04, 5);
		if(fb_mask != 0x05 || fb_gen != 5)
		{
			test_failf("gbox_ipv6_fb_record did not coalesce same-generation bits");
			failures++;
		}
		/* Older generation failure must not clobber newer generation */
		gbox_ipv6_fb_record(&fb_mask, &fb_gen, 0x08, 4);
		if(fb_mask != 0x05 || fb_gen != 5)
		{
			test_failf("gbox_ipv6_fb_record allowed stale generation to overwrite newer mask");
			failures++;
		}
		/* Newer generation resets stale mask */
		gbox_ipv6_fb_record(&fb_mask, &fb_gen, 0x02, 6);
		if(fb_mask != 0x02 || fb_gen != 6)
		{
			test_failf("gbox_ipv6_fb_record did not reset mask on newer generation");
			failures++;
		}
		/* Wraparound generation handling (0xFFFFFFFF -> 0) */
		fb_mask = 0;
		fb_gen = 0;
		gbox_ipv6_fb_record(&fb_mask, &fb_gen, 0x01, 0xFFFFFFFFu);
		gbox_ipv6_fb_record(&fb_mask, &fb_gen, 0x02, 0u);
		if(fb_mask != 0x02 || fb_gen != 0u)
		{
			test_failf("gbox_ipv6_fb_record failed wraparound comparison");
			failures++;
		}
		/* Stale generation must not switch a newer IPv6 destination */
		if(!gbox_ipv6_fb_can_switch(false, 6, 6) ||
		   gbox_ipv6_fb_can_switch(false, 7, 6) ||
		   gbox_ipv6_fb_can_switch(true, 6, 6))
		{
			test_failf("gbox_ipv6_fb_can_switch failed generation/family guard");
			failures++;
		}
	}

	return failures;
}

static int run_gbox_hello_bounds_tests(void)
{
	int failures = 0;

	init_gbox_cards_list();

	struct gbox_peer peer;
	struct s_reader rdr;
	struct s_client cli;
	memset(&peer, 0, sizeof(peer));
	memset(&rdr, 0, sizeof(rdr));
	memset(&cli, 0, sizeof(cli));
	peer.gbox.id = 0x1234;
	cs_strncpy(rdr.label, "gbox_test", sizeof(rdr.label));
	cs_strncpy(rdr.device, "peer.example.test", sizeof(rdr.device));
	rdr.gbox_maxdist = 2;
	cli.typ = 'p';
	cli.gbox = &peer;
	cli.reader = &rdr;

	/* 1. read_cards_from_hello(): invalid arguments, empty input, truncated headers & counts */
	{
		CAIDTAB ctab;
		memset(&ctab, 0, sizeof(ctab));
		uint8_t dummy[16] = { 0 };

		if(read_cards_from_hello(NULL, dummy, &ctab, 2, &peer) >= 0 ||
		   read_cards_from_hello(dummy, NULL, &ctab, 2, &peer) >= 0 ||
		   read_cards_from_hello(dummy, dummy, NULL, 2, &peer) >= 0 ||
		   read_cards_from_hello(dummy + 4, dummy, &ctab, 2, &peer) >= 0)
		{
			test_failf("read_cards_from_hello() accepted NULL or inverted pointers");
			failures++;
		}

		if(read_cards_from_hello(dummy, dummy, &ctab, 2, &peer) != 0)
		{
			test_failf("read_cards_from_hello(empty) did not return 0");
			failures++;
		}

		/* Truncated provider headers (1..4 bytes) */
		size_t tlen;
		for(tlen = 1; tlen <= 4; tlen++)
		{
			if(read_cards_from_hello(dummy, dummy + tlen, &ctab, 2, &peer) >= 0)
			{
				test_failf("read_cards_from_hello() accepted %zu-byte truncated provider header", tlen);
				failures++;
			}
		}

		/* Matching CAID with card count exceeding remaining bytes */
		uint8_t trunc_match[] = { 0x05, 0x00, 0x03, 0x28, 0x01, 0x01, 0x11, 0x12 }; /* 8 bytes, needs 9 */
		if(read_cards_from_hello(trunc_match, trunc_match + sizeof(trunc_match), &ctab, 2, &peer) >= 0)
		{
			test_failf("read_cards_from_hello() accepted truncated matching card entry");
			failures++;
		}

		uint8_t huge_cnt[] = { 0x05, 0x00, 0x03, 0x28, 0xFF, 0x01, 0x11, 0x12, 0x34 };
		if(read_cards_from_hello(huge_cnt, huge_cnt + sizeof(huge_cnt), &ctab, 2, &peer) >= 0)
		{
			test_failf("read_cards_from_hello() accepted card_count=255 in 9-byte buffer");
			failures++;
		}

		/* Skipped CAID (filtered out by ctab) must still enforce card count bounds */
		char ctab_str[] = "0500,98C0";
		chk_caidtab(ctab_str, &ctab);
		uint8_t trunc_skip[] = { 0x01, 0x00, 0x00, 0x68, 0x02, 0x01, 0x11, 0x12, 0x34 }; /* needs 13 bytes */
		if(read_cards_from_hello(trunc_skip, trunc_skip + sizeof(trunc_skip), &ctab, 2, &peer) >= 0)
		{
			test_failf("read_cards_from_hello() accepted truncated skipped-CAID block");
			failures++;
		}

		/* Valid block followed by truncated block must fail atomically without adding cards */
		uint8_t partial[] = {
			0x05, 0x00, 0x03, 0x28, 0x01, 0x01, 0x21, 0xAA, 0xBB, /* valid */
			0x05, 0x00, 0x04, 0x00, 0x02, 0x02, 0x21, 0xCC, 0xDD  /* missing 2nd card */
		};
		if(read_cards_from_hello(partial, partial + sizeof(partial), &ctab, 2, &peer) >= 0 ||
		   gbox_count_peer_cards(peer.gbox.id) != 0)
		{
			test_failf("read_cards_from_hello() added cards from partially malformed list");
			failures++;
		}

		/* Valid multi-provider payload: matched + maxdist filter + high-bit CAID + skipped CAID + 0-card provider */
		uint8_t valid_cards[] = {
			0x05, 0x00, 0x03, 0x28, 0x02,
				0x01, 0x21, 0x11, 0x11, /* dist=1 <= 2 (accepted) */
				0x02, 0x25, 0x11, 0x12, /* dist=5 > 2 (filtered by maxdist) */
			0x98, 0xC0, 0x00, 0x00, 0x01, /* high-bit CAID (tests unsigned shift) */
				0x03, 0x22, 0x22, 0x22, /* dist=2 <= 2 (accepted) */
			0x01, 0x00, 0x00, 0x68, 0x02, /* skipped by ctab */
				0x01, 0x21, 0x33, 0x33,
				0x02, 0x21, 0x33, 0x34,
			0x18, 0x30, 0x00, 0x00, 0x00  /* 0-card provider entry */
		};
		int16_t cnt = read_cards_from_hello(valid_cards, valid_cards + sizeof(valid_cards), &ctab, 2, &peer);
		if(cnt != 5 || gbox_count_peer_cards(peer.gbox.id) != 2)
		{
			test_failf("read_cards_from_hello(valid): cnt=%d (expected 5), peer_cards=%u (expected 2)",
				(int)cnt, (unsigned)gbox_count_peer_cards(peer.gbox.id));
			failures++;
		}

		caidtab_clear(&ctab);
		gbox_delete_cards(GBOX_DELETE_FROM_PEER, peer.gbox.id);
		if(gbox_count_peer_cards(peer.gbox.id) != 0)
		{
			test_failf("gbox_delete_cards() failed to remove peer cards");
			failures++;
		}
	}

	/* 2. gbox_cmd_hello_rcvd(): footer/hostname bounds, card bounds, MSG_HELLO vs MSG_HELLO1, non-first packets */
	{
		uint8_t buf[RECEIVE_BUFFER_SIZE];
		int32_t len;

		/* Reject NULL / short / oversized inputs */
		memset(buf, 0, sizeof(buf));
		if(gbox_cmd_hello_rcvd(NULL, buf, 22) >= 0 ||
		   gbox_cmd_hello_rcvd(&cli, NULL, 22) >= 0 ||
		   gbox_cmd_hello_rcvd(&cli, buf, 11) >= 0 ||
		   gbox_cmd_hello_rcvd(&cli, buf, RECEIVE_BUFFER_SIZE + 1) >= 0)
		{
			test_failf("gbox_cmd_hello_rcvd() accepted NULL or out-of-range length");
			failures++;
		}

		/* Pre-populate peer state to confirm malformed first packets do not mutate it */
		const uint8_t sentinel_cc[7] = { 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77 };
		memcpy(peer.checkcode, sentinel_cc, 7);
		peer.gbox.minor_version = 0x2A;
		peer.gbox.cpu_api = 0x61;
		peer.next_hello = 0;
		peer.hostname = (uint8_t *)cs_strdup("orig");

		/* MSG_HELLO1 first packet too short for 10-byte footer (header_len=12, needs >= 22) */
		memset(buf, 0, 32);
		gbox_message_header(buf, MSG_HELLO1, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00;
		if(gbox_cmd_hello_rcvd(&cli, buf, 21) >= 0)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO1, len=21) accepted truncated first packet");
			failures++;
		}

		/* MSG_HELLO1 first packet with hostname_len=255 and off-by-one hostname_len */
		memset(buf, 0, 32);
		gbox_message_header(buf, MSG_HELLO1, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00;
		buf[25] = 255;
		if(gbox_cmd_hello_rcvd(&cli, buf, 26) >= 0)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO1) accepted hostname_len=255");
			failures++;
		}
		buf[25] = 5; /* payload_len=26, header_len=12 -> max hostname_len is 26-12-10=4 */
		if(gbox_cmd_hello_rcvd(&cli, buf, 26) >= 0)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO1) accepted off-by-one hostname_len=5 in 26-byte packet");
			failures++;
		}

		/* Compressed MSG_HELLO first packet too short for 10-byte footer (header_len=12, unpacked=21) */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00;
		len = 21;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) >= 0)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO, unpacked=21) accepted truncated first packet");
			failures++;
		}

		/* Compressed MSG_HELLO first packet with off-by-one hostname_len (unpacked=26, max host=4, send 5) */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00;
		buf[25] = 5;
		len = 26;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) >= 0)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO) accepted off-by-one hostname_len");
			failures++;
		}

		/* Compressed MSG_HELLO first packet with valid footer but truncated card payload (4 bytes of cards) */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00;
		buf[12] = 0x05; buf[13] = 0x00; buf[14] = 0x03; buf[15] = 0x28; /* truncated 4-byte card header */
		buf[25] = 0; /* hostname_len=0 -> footer at [16..25], cards at [12..16) */
		len = 26;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) >= 0)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO) accepted truncated card section");
			failures++;
		}

		/* Confirm peer state was untouched by all rejected malformed packets */
		if(!peer.hostname || strcmp((char *)peer.hostname, "orig") != 0 ||
		   memcmp(peer.checkcode, sentinel_cc, 7) != 0 ||
		   peer.gbox.minor_version != 0x2A || peer.gbox.cpu_api != 0x61 || peer.next_hello != 0)
		{
			test_failf("gbox_cmd_hello_rcvd() mutated peer state on rejected malformed packets");
			failures++;
		}

		/* Valid minimum MSG_HELLO first packet (hostname_len=0, 0 cards, unpacked=22, non-last) */
		const uint8_t cc_a[7] = { 0xA1, 0xA2, 0xA3, 0xA4, 0xA5, 0xA6, 0xA7 };
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00;
		memcpy(buf + 12, cc_a, 7);
		buf[19] = 0x25;
		buf[20] = 0x40;
		buf[21] = 0;
		len = 22;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 ||
		   !peer.hostname || peer.hostname[0] != '\0' ||
		   memcmp(peer.checkcode, cc_a, 7) != 0 ||
		   peer.gbox.minor_version != 0x25 || peer.gbox.cpu_api != 0x40 ||
		   peer.next_hello != 1 || peer.total_cards != 0)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO min first packet) failed");
			failures++;
		}

		/* Valid non-first MSG_HELLO packet (packet #1, footer_len==0, 1 card = 9 bytes -> unpacked=21) */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x01;
		buf[12] = 0x05; buf[13] = 0x00; buf[14] = 0x03; buf[15] = 0x28;
		buf[16] = 0x01; buf[17] = 0x01; buf[18] = 0x21; buf[19] = 0xAB; buf[20] = 0xCD;
		len = 21;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 ||
		   peer.next_hello != 2 || peer.total_cards != 1 || gbox_count_peer_cards(peer.gbox.id) != 1)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO non-first packet with 1 card) failed (next=%u, total=%u)",
				peer.next_hello, peer.total_cards);
			failures++;
		}

		/* Truncated non-first MSG_HELLO packet (1 byte short: unpacked=20) must be rejected */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x02;
		buf[12] = 0x05; buf[13] = 0x00; buf[14] = 0x03; buf[15] = 0x28;
		buf[16] = 0x01; buf[17] = 0x01; buf[18] = 0x21; buf[19] = 0xAB; /* missing last byte */
		len = 20;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) >= 0 || peer.next_hello != 2)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO truncated non-first packet) was not rejected");
			failures++;
		}

		/* Single lone garbage byte in non-first packet (unpacked=13) must be rejected */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x02;
		buf[12] = 0xFF;
		len = 13;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) >= 0 || peer.next_hello != 2)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO 1-byte garbage non-first packet) was not rejected");
			failures++;
		}

		/* Legacy non-first packet with 1 trailing byte after a valid card block (unpacked=22) is safely tolerated */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x02;
		buf[12] = 0x18; buf[13] = 0x30; buf[14] = 0x00; buf[15] = 0x00;
		buf[16] = 0x01; buf[17] = 0x02; buf[18] = 0x21; buf[19] = 0xBB; buf[20] = 0xCC;
		buf[21] = 0x00; /* legacy 1-byte trailer */
		len = 22;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 ||
		   peer.next_hello != 3 || peer.total_cards != 2 || gbox_count_peer_cards(peer.gbox.id) != 2)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO non-first packet with 1-byte trailer) failed");
			failures++;
		}

		/* Empty non-first MSG_HELLO packet (unpacked=12, 0 cards) must succeed */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x03;
		len = 12;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 || peer.next_hello != 4)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO empty non-first packet) failed");
			failures++;
		}

		/* Out-of-sync sequence resets next_hello to 0 */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x07; /* expected 4 */
		len = 12;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 || peer.next_hello != 0)
		{
			test_failf("gbox_cmd_hello_rcvd(out-of-sync) did not reset next_hello");
			failures++;
		}

		/* Regression: growing peer->hostname from 0 bytes to 64 bytes must not OOB-read old peer->hostname,
		 * and gbox_delete_cards() frees prior cards cleanly without leaks. */
		char long_host[65];
		memset(long_host, 'h', 64);
		long_host[64] = '\0';
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00;
		memcpy(buf + 12, cc_a, 7);
		buf[19] = 0x2B;
		buf[20] = 0x61;
		memcpy(buf + 21, long_host, 64);
		buf[21 + 64] = 64;
		len = 22 + 64;
		gbox_compress(buf, len, &len);
		if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 ||
		   !peer.hostname || strcmp((char *)peer.hostname, long_host) != 0 ||
		   gbox_count_peer_cards(peer.gbox.id) != 0)
		{
			test_failf("gbox_cmd_hello_rcvd() hostname growth / card cleanup check failed");
			failures++;
		}

		/* MSG_HELLO1 with independent sequence byte (data[11]), arbitrary checkcode, and arbitrary CAID */
		peer.next_hello = 0;
		const uint8_t cc_h1[7] = { 0xFF, 0x23, 0x35, 0x47, 0x59, 0x6B, 0x7D }; /* non-zero low nibble & high bit */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO1, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x00; /* seq=0, independent of checkcode[0]==0xFF */
		memcpy(buf + 12, cc_h1, 7);
		buf[19] = 0x21;
		buf[20] = 0x30;
		buf[21] = 'h';
		buf[22] = '1';
		buf[23] = 2;
		if(gbox_cmd_hello_rcvd(&cli, buf, 24) != 0 ||
		   !peer.hostname || strcmp((char *)peer.hostname, "h1") != 0 ||
		   memcmp(peer.checkcode, cc_h1, 7) != 0 ||
		   peer.gbox.minor_version != 0x21 || peer.gbox.cpu_api != 0x30 || peer.next_hello != 1)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO1 valid first packet) failed");
			failures++;
		}

		/* MSG_HELLO1 non-first packet (header_len=12, seq=1 independent of CAID 0x0500 -> len=21) */
		memset(buf, 0, sizeof(buf));
		gbox_message_header(buf, MSG_HELLO1, 0x11223344, 0x55667788);
		buf[10] = 0x00;
		buf[11] = 0x01; /* seq=1, independent of CAID byte 0x05 */
		buf[12] = 0x05; buf[13] = 0x00; buf[14] = 0x03; buf[15] = 0x28;
		buf[16] = 0x01; buf[17] = 0x01; buf[18] = 0x21; buf[19] = 0xDE; buf[20] = 0xAD;
		if(gbox_cmd_hello_rcvd(&cli, buf, 21) != 0 ||
		   peer.next_hello != 2 || peer.total_cards != 1 || gbox_count_peer_cards(peer.gbox.id) != 1)
		{
			test_failf("gbox_cmd_hello_rcvd(MSG_HELLO1 valid non-first packet) failed");
			failures++;
		}

		/* 3. Final-packet (0x80) classification: HelloR, short non-first last packet (<19), HelloL rev<3.0, Good-Night */
		char tmpdir_tpl[] = "/tmp/oscam_gbox_test_XXXXXX";
		char *tmpdir = mkdtemp(tmpdir_tpl);
		if(!tmpdir)
		{
			test_failf("mkdtemp() failed for gbox final-packet tests");
			failures++;
		}
		else
		{
			char *saved_tmp_dir = cfg.gbox_tmp_dir;
			struct s_client *saved_first_client = first_client;
			cs_lock_create(__func__, &clientlist_lock, "clientlist_lock", 5000);
			first_client = NULL;
			cfg.gbox_tmp_dir = tmpdir;

			/* 3a. Non-first last packet with data[10]==0x01 and payload_len==12 (<19) must NOT be misclassified
			 * as Good-Night or OOB-read data[12..18]. Use uncompressed MSG_HELLO1 so 0xFF poison bytes at
			 * offset 12..18 remain intact (unlike LZO empty stream markers). */
			memset(buf, 0xFF, sizeof(buf));
			gbox_message_header(buf, MSG_HELLO1, 0x11223344, 0x55667788);
			buf[10] = 0x01;
			buf[11] = 0x82; /* seq=2 (matches peer.next_hello==2), last=1 */
			if(gbox_cmd_hello_rcvd(&cli, buf, 12) != 0 ||
			   peer.online != GBOX_PEER_ONLINE || peer.dest_confirmed != 1 ||
			   peer.next_hello != 0 || peer.filtered_cards != 1 || rdr.card_status != CARD_INSERTED)
			{
				test_failf("gbox_cmd_hello_rcvd(short non-first last packet <19) misclassified (online=%d, next=%u)",
					peer.online, peer.next_hello);
				failures++;
			}

			/* 3b. End-to-end Good-Night: build -> compress -> gbox_cmd_hello_rcvd() takes peer offline */
			len = gbox_build_goodnight_packet(buf, GBOX_GOODNIGHT_BUF_SIZE, 0x11223344, 0x55667788, "peer.gn");
			if(len < 0)
			{
				test_failf("gbox_build_goodnight_packet() failed for receive test");
				failures++;
			}
			else
			{
				gbox_compress(buf, len, &len);
				if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 ||
				   peer.online != GBOX_PEER_OFFLINE || peer.dest_confirmed != 0 ||
				   peer.next_hello != 0 || gbox_count_peer_cards(peer.gbox.id) != 0 ||
				   rdr.card_status != CARD_NEED_INIT)
				{
					test_failf("gbox_cmd_hello_rcvd(Good-Night) did not transition peer offline (online=%d, cards=%u)",
						peer.online, (unsigned)gbox_count_peer_cards(peer.gbox.id));
					failures++;
				}
			}

			/* 3c. Legacy HelloL rev < 3.0 (data[10]==0, data[11]==0x80, 7x 0x00 checkcode) brings peer online */
			memset(buf, 0, sizeof(buf));
			gbox_message_header(buf, MSG_HELLO, 0x11223344, 0x55667788);
			buf[10] = 0x00;
			buf[11] = 0x80;
			/* buf[12..18] == 0x00 * 7 */
			buf[19] = 0x22;
			buf[20] = 0x40;
			memcpy(buf + 21, "hl", 2);
			buf[23] = 2;
			len = 24;
			gbox_compress(buf, len, &len);
			if(gbox_cmd_hello_rcvd(&cli, buf, len) != 0 ||
			   peer.online != GBOX_PEER_ONLINE || peer.next_hello != 0 ||
			   rdr.card_status != NO_CARD)
			{
				test_failf("gbox_cmd_hello_rcvd(legacy HelloL rev<3.0) failed (online=%d, status=%d)",
					peer.online, rdr.card_status);
				failures++;
			}

			cfg.gbox_tmp_dir = saved_tmp_dir;
			first_client = saved_first_client;
			cs_lock_destroy(__func__, &clientlist_lock);

			char fpath[256];
			snprintf(fpath, sizeof(fpath), "%s/%s", tmpdir, FILE_GBOX_PEER_ONL);
			unlink(fpath);
			snprintf(fpath, sizeof(fpath), "%s/%s", tmpdir, FILE_SHARED_CARDS_INFO);
			unlink(fpath);
			rmdir(tmpdir);
		}

		NULLFREE(peer.hostname);
	}

	gbox_free_cardlist();
	return failures;
}

static int run_gbox_packet_sizing_tests(void)
{
	int failures = 0;

	uint8_t saved_vers = cfg.gbox_my_vers;
	uint8_t saved_cpu = cfg.gbox_my_cpu_api;
	cfg.gbox_my_vers = 0x25;
	cfg.gbox_my_cpu_api = 0x61;

	/* Prepare 127-byte, 128-byte non-repeating incompressible, and 200-byte hostnames */
	char host127[128];
	char host128[129];
	char host200[201];
	uint32_t rng = 0x13579BDFu;
	size_t i;
	for(i = 0; i < 127; i++)
		{ host127[i] = (char)('a' + (i % 26)); }
	host127[127] = '\0';
	for(i = 0; i < 128; i++)
	{
		rng = rng * 1664525u + 1013904223u;
		host128[i] = (char)(0x21 + ((rng >> 16) % 90u));
	}
	host128[128] = '\0';
	for(i = 0; i < 200; i++)
		{ host200[i] = (char)('A' + (i % 26)); }
	host200[200] = '\0';

	/* 1. gbox_build_here_packet(): bounds, max device length, clamping, NULL hostname */
	{
		uint8_t buf[GBOX_HERE_BUF_SIZE + 16];

		if(gbox_build_here_packet(NULL, sizeof(buf), 0x11223344, 0x55667788, "a") >= 0 ||
		   gbox_build_here_packet(buf, 11, 0x11223344, 0x55667788, "a") >= 0)
		{
			test_failf("gbox_build_here_packet() accepted NULL or undersized buffer");
			failures++;
		}

		int32_t len = gbox_build_here_packet(buf, GBOX_HERE_BUF_SIZE, 0x11223344, 0x55667788, NULL);
		if(len != 12 || b2i(2, buf) != MSG_HERE || buf[0xA] != 0x25 || buf[0xB] != 0x61)
		{
			test_failf("gbox_build_here_packet(NULL hostname) mismatch (len=%d)", len);
			failures++;
		}

		/* Max reader->device length (127 bytes) fits cleanly inside GBOX_HERE_BUF_SIZE */
		memset(buf, 0xAA, sizeof(buf));
		len = gbox_build_here_packet(buf, GBOX_HERE_BUF_SIZE, 0x11223344, 0x55667788, host127);
		if(len != 12 + 127 || memcmp(buf + 12, host127, 127) != 0 || buf[GBOX_HERE_BUF_SIZE] != 0xAA)
		{
			test_failf("gbox_build_here_packet(127-byte device) failed (len=%d)", len);
			failures++;
		}

		/* Overlong hostname (200 bytes) clamps to GBOX_MAX_HOSTNAME_LEN (128) without overflowing */
		memset(buf, 0xBB, sizeof(buf));
		len = gbox_build_here_packet(buf, sizeof(buf), 0x11223344, 0x55667788, host200);
		if(len != 12 + GBOX_MAX_HOSTNAME_LEN ||
		   memcmp(buf + 12, host200, GBOX_MAX_HOSTNAME_LEN) != 0 ||
		   buf[12 + GBOX_MAX_HOSTNAME_LEN] != 0xBB)
		{
			test_failf("gbox_build_here_packet(200-byte hostname) clamp failed (len=%d)", len);
			failures++;
		}

		/* Tighter caller buffer clamps to outbuf_sz - 12 without writing past outbuf_sz */
		memset(buf, 0xCC, sizeof(buf));
		len = gbox_build_here_packet(buf, 20, 0x11223344, 0x55667788, host127);
		if(len != 20 || memcmp(buf + 12, host127, 8) != 0 || buf[20] != 0xCC)
		{
			test_failf("gbox_build_here_packet(outbuf_sz=20) clamp failed (len=%d)", len);
			failures++;
		}
	}

	/* 2. gbox_build_goodnight_packet(): bounds, 128-byte hostname + LZO round-trip, clamping */
	{
		uint8_t buf[GBOX_GOODNIGHT_BUF_SIZE + 16];
		uint8_t orig[GBOX_GOODNIGHT_BUF_SIZE];

		if(gbox_build_goodnight_packet(NULL, sizeof(buf), 0x11223344, 0x55667788, "a") >= 0 ||
		   gbox_build_goodnight_packet(buf, 21, 0x11223344, 0x55667788, "a") >= 0)
		{
			test_failf("gbox_build_goodnight_packet() accepted NULL or undersized buffer");
			failures++;
		}

		int32_t len = gbox_build_goodnight_packet(buf, GBOX_GOODNIGHT_BUF_SIZE, 0x11223344, 0x55667788, NULL);
		if(len != 22 || b2i(2, buf) != MSG_HELLO || buf[10] != 0x01 || buf[11] != 0x80 ||
		   buf[19] != 0x25 || buf[20] != 0x61 || buf[21] != 0)
		{
			test_failf("gbox_build_goodnight_packet(NULL hostname) mismatch (len=%d)", len);
			failures++;
		}

		/* Max 128-byte non-repeating hostname expands under LZO and must still fit GBOX_GOODNIGHT_BUF_SIZE */
		memset(buf, 0xDD, sizeof(buf));
		len = gbox_build_goodnight_packet(buf, GBOX_GOODNIGHT_BUF_SIZE, 0x11223344, 0x55667788, host128);
		if(len != 22 + GBOX_MAX_HOSTNAME_LEN ||
		   memcmp(buf + 21, host128, GBOX_MAX_HOSTNAME_LEN) != 0 ||
		   buf[21 + GBOX_MAX_HOSTNAME_LEN] != GBOX_MAX_HOSTNAME_LEN)
		{
			test_failf("gbox_build_goodnight_packet(128-byte hostname) layout mismatch (len=%d)", len);
			failures++;
		}
		else
		{
			memcpy(orig, buf, (size_t)len);
			int32_t packed_len = len;
			gbox_compress(buf, len, &packed_len);
			if(packed_len < len || packed_len > GBOX_GOODNIGHT_BUF_SIZE ||
			   buf[GBOX_GOODNIGHT_BUF_SIZE] != 0xDD)
			{
				test_failf("gbox_compress(goodnight, 128-byte incompressible host) unexpected size (unpacked=%d, packed=%d)",
					len, packed_len);
				failures++;
			}
			else
			{
				int32_t unpacked_len = packed_len;
				if(gbox_decompress(buf, &unpacked_len, GBOX_GOODNIGHT_BUF_SIZE) != 0 ||
				   unpacked_len != len || memcmp(buf, orig, (size_t)len) != 0)
				{
					test_failf("goodnight 128-byte hostname compress/decompress round-trip failed");
					failures++;
				}
			}
		}

		/* Overlong hostname (200 bytes) clamps to GBOX_MAX_HOSTNAME_LEN (128) */
		memset(buf, 0xEE, sizeof(buf));
		len = gbox_build_goodnight_packet(buf, GBOX_GOODNIGHT_BUF_SIZE, 0x11223344, 0x55667788, host200);
		if(len != 22 + GBOX_MAX_HOSTNAME_LEN ||
		   memcmp(buf + 21, host200, GBOX_MAX_HOSTNAME_LEN) != 0 ||
		   buf[21 + GBOX_MAX_HOSTNAME_LEN] != GBOX_MAX_HOSTNAME_LEN ||
		   buf[22 + GBOX_MAX_HOSTNAME_LEN] != 0xEE)
		{
			test_failf("gbox_build_goodnight_packet(200-byte hostname) clamp failed (len=%d)", len);
			failures++;
		}

		/* Tighter caller buffer clamps to outbuf_sz - 22 without writing past outbuf_sz */
		memset(buf, 0xAA, sizeof(buf));
		len = gbox_build_goodnight_packet(buf, 30, 0x11223344, 0x55667788, host128);
		if(len != 30 || memcmp(buf + 21, host128, 8) != 0 || buf[29] != 8 || buf[30] != 0xAA)
		{
			test_failf("gbox_build_goodnight_packet(outbuf_sz=30) clamp failed (len=%d)", len);
			failures++;
		}
	}

	cfg.gbox_my_vers = saved_vers;
	cfg.gbox_my_cpu_api = saved_cpu;

	return failures;
}
#endif

static int run_net_sockaddr_tests(void)
{
	int failures = 0;
	struct SOCKADDR sa;
	IN_ADDR_T ip_in, ip_out;
	socklen_t len;

	/* IPv4 address round-trip through cs_sockaddr() / cs_sockaddr_ip() */
	cs_inet_addr("127.0.0.1", &ip_in);
	len = cs_sockaddr(&sa, &ip_in, 12345);
	if(!len)
	{
		test_failf("cs_sockaddr(127.0.0.1) returned 0 (errno=%d)", errno);
		failures++;
	}
	else
	{
		ip_out = cs_sockaddr_ip(&sa);
		if(!IP_EQUAL(ip_in, ip_out))
		{
			test_failf("cs_sockaddr_ip(127.0.0.1) mismatch");
			failures++;
		}
		if(ntohs(SIN_GET_PORT(sa)) != 12345)
		{
			test_failf("cs_sockaddr(127.0.0.1) port=%u, expected 12345", ntohs(SIN_GET_PORT(sa)));
			failures++;
		}
	}

#ifdef IPV6SUPPORT
	/* Native IPv6 address round-trip when kernel IPv6 is available */
	cs_inet_addr("2001:db8::42", &ip_in);
	len = cs_sockaddr(&sa, &ip_in, 54321);
	if(cs_ipv6_available())
	{
		if(len != sizeof(struct sockaddr_in6))
		{
			test_failf("cs_sockaddr(2001:db8::42) len=%u, expected %zu", (unsigned)len, sizeof(struct sockaddr_in6));
			failures++;
		}
		else
		{
			struct sockaddr_in6 *sin6 = (struct sockaddr_in6 *)&sa;
			ip_out = cs_sockaddr_ip(&sa);
			if(sin6->sin6_family != AF_INET6 || ntohs(sin6->sin6_port) != 54321 || !IP_EQUAL(ip_in, ip_out))
			{
				test_failf("cs_sockaddr(2001:db8::42) round-trip failed (family=%d port=%u)",
					sin6->sin6_family, ntohs(sin6->sin6_port));
				failures++;
			}
		}
	}
	else if(len != 0 || errno != EAFNOSUPPORT)
	{
		test_failf("cs_sockaddr(2001:db8::42) without kernel IPv6: len=%u errno=%d", (unsigned)len, errno);
		failures++;
	}
#endif

	return failures;
}

/* ========================================================================= */
/*  Entry point                                                              */
/* ========================================================================= */

int run_all_tests(void)
{
	int failures = 0;

	failures += run_suite("config: parsers & formatters",  run_config_parser_tests);
	failures += run_suite("config: port tab bounds",       run_porttab_parser_tests);
	failures += run_suite("config: mk_t formatting/leaks", run_mk_t_tests);
#ifdef MODULE_GBOX
	failures += run_suite("gbox: config parsing & bounds", run_gbox_config_tests);
	failures += run_suite("gbox: decompression bounds",    run_gbox_decompress_tests);
	failures += run_suite("gbox: hello & card bounds",     run_gbox_hello_bounds_tests);
	failures += run_suite("gbox: packet buffer sizing",    run_gbox_packet_sizing_tests);
	failures += run_suite("gbox: IPv6/dual-stack policy",  run_gbox_network_policy_tests);
#endif
	failures += run_suite("net: cs_sockaddr round-trips",  run_net_sockaddr_tests);
	failures += run_suite("core: b2i conversion",          run_b2i_tests);
	failures += run_suite("core: cs_hexdump & cs_strncat", run_hexdump_tests);
	failures += run_suite("core: b64decode termination",   run_b64decode_tests);
	failures += run_suite("core: trim leading whitespace", run_trim_tests);
	failures += run_suite("core: CSPRNG get_random_bytes", run_random_bytes_tests);
#ifdef CW_CYCLE_CHECK
	failures += run_suite("core: CW cycle check",          run_cwcycle_tests);
#endif
	failures += run_suite("core: cache lookup metadata",   run_cache_tests);
	failures += run_suite("core: CS_MUTEX_LOCK rwlock",    run_rwlock_tests);
	failures += run_suite("core: reader cleanup sync",     run_reader_cleanup_sync_tests);
#ifdef WITH_CARDREADER
	failures += run_suite("reader: card_done lifecycle",   run_cardreader_card_done_tests);
	failures += run_suite("reader: reset cancel & eject",  run_cardreader_reset_cancel_tests);
#endif
	failures += run_suite("emm: cross-reader cache dispatch", run_emm_cache_dispatch_tests);
#ifdef MODULE_NEWCAMD
	failures += run_suite("newcamd: default provid & bounds", run_newcamd_default_provid_tests);
#endif

	failures += run_suite("crypto: MD5 & MD5-crypt",       run_md5_tests);
#ifdef TEST_HAS_SHA1
	failures += run_suite("crypto: SHA1",                  run_sha1_tests);
	failures += run_suite("crypto: SHA1 input safety",     run_sha1_input_tests);
#if !defined(WITH_SSL) && !defined(WITH_LIBCRYPTO)
	failures += run_suite("crypto: SHA1 update lengths",   run_sha1_length_tests);
#endif
#endif
#ifdef TEST_HAS_SHA256
	failures += run_suite("crypto: SHA256",                run_sha256_tests);
#endif
#ifdef TEST_HAS_MDC2
	failures += run_suite("crypto: MDC2",                  run_mdc2_tests);
#endif
	failures += run_suite("crypto: AES (ECB/CBC/Ctx/API)", run_aes_tests);
#ifdef READER_VIACCESS
	failures += run_suite("crypto: AES key list",          run_aes_key_list_tests);
#ifdef WITH_CARDREADER
	failures += run_suite("reader: Viaccess Nano 98",      run_viaccess_nano98_tests);
	failures += run_suite("reader: Viaccess ecmending",    run_viaccess_ecmending_tests);
	failures += run_suite("reader: Viaccess E0 reset",     run_viaccess_e0_reset_tests);
	failures += run_suite("reader: Viaccess multi-candidate", run_viaccess_multicand_tests);
	failures += run_suite("reader: Viaccess cache & edges", run_viaccess_cache_edge_tests);
#endif
#endif
#ifdef TEST_HAS_DES
	failures += run_suite("crypto: DES / 3DES",            run_des_tests);
#endif
#ifdef TEST_HAS_IDEA
	failures += run_suite("crypto: IDEA",                  run_idea_tests);
#endif
#ifdef TEST_HAS_RC6
	failures += run_suite("crypto: RC6",                   run_rc6_tests);
#endif
#ifdef TEST_HAS_BIGNUM
	failures += run_suite("crypto: Bignum",                run_bn_tests);
#endif

#ifdef WEBIF
	failures += run_suite("webif: Digest auth & replay",   run_webif_auth_tests);
	failures += run_suite("webif: templates & path safety", run_webif_tpl_tests);
	failures += run_suite("webif: HTTP/URL/XML/CSRF",      run_webif_http_tests);
#endif

	printf("Summary: %d failure(s)\n", failures);
	return failures;
}
