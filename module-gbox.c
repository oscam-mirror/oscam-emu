#define MODULE_LOG_PREFIX "gbox"

#include "globals.h"
#ifdef MODULE_GBOX

#include "module-gbox.h"
#include "module-gbox-helper.h"
#include "module-gbox-sms.h"
#include "module-gbox-cards.h"
#include "module-cccam.h"
#include "module-cccam-data.h"
#include "oscam-failban.h"
#include "oscam-client.h"
#include "oscam-ecm.h"
#include "oscam-lock.h"
#include "oscam-net.h"
#include "oscam-chk.h"
#include "oscam-string.h"
#include "oscam-time.h"
#include "oscam-reader.h"
#include "oscam-files.h"
#include "module-gbox-remm.h"
#include "module-dvbapi.h"
#include "oscam-work.h"

static struct gbox_data local_gbox;
static int8_t local_gbox_initialized = 0;
static pthread_mutex_t local_gbox_init_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t gbox_peer_addr_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t local_gbox_cards_once = PTHREAD_ONCE_INIT;
static uint8_t initial_hello_requested = 0;
static uint8_t local_cards_initialized = 0;
uint8_t local_gbx_rev = 0x30;
uint32_t startup = 0;

#define GBOX_WORK_OFFLINE_HELLO     0x01
#define GBOX_WORK_ONLINE_HELLO      0x02
#define GBOX_WORK_IPV6_FALLBACK     0x04
#define GBOX_WORK_CRD_UPDATE        0x08
#define GBOX_WORK_DELAYED_CRD_UPD   0x10
#define GBOX_WORK_SEND_HERE         0x20

#define GBOX_FB_HELLOL           0x01
#define GBOX_FB_HELLOS           0x02
#define GBOX_FB_HELLOR           0x04
#define GBOX_FB_CHECKCODE        0x08
#define GBOX_FB_HERE             0x10
#define GBOX_FB_GOODBYE          0x20

static uint32_t gbox_add_local_cards(void);
static int32_t gbox_send_ecm(struct s_client *cli, ECM_REQUEST *er);
static void gbox_send_my_checkcode(struct s_client *cli);
static void gbox_send_HERE(struct s_client *cli);
#ifdef IPV6SUPPORT
static void gbox_run_ipv6_fallback(struct s_client *cl, uint8_t fb_mask, uint32_t failed_gen);
#endif
void start_gbx_ticker(void);

static char *gbox_build_tmp_fname(char *buf, size_t buf_sz, const char *fext)
{
	memset(buf, 0, buf_sz);
	const char *slash = "/";

	if(!cfg.gbox_tmp_dir)
	{
		snprintf(buf, buf_sz, "%s%s%s", get_tmp_dir(), slash, fext);
	}
	else
	{
		size_t dir_len = cs_strlen(cfg.gbox_tmp_dir);
		if(dir_len > 0 && cfg.gbox_tmp_dir[dir_len - 1] == '/') { slash = ""; }
		snprintf(buf, buf_sz, "%s%s%s", cfg.gbox_tmp_dir, slash, fext);
	}
	return buf;
}

char *get_gbox_tmp_fname(char *fext)
{
	static char gbox_tmpfile_buf[128];
	return gbox_build_tmp_fname(gbox_tmpfile_buf, sizeof(gbox_tmpfile_buf), fext);
}

static IN_ADDR_T gbox_get_peer_ip(struct s_client *cl)
{
	IN_ADDR_T ip;
	if(cl->typ == 'p')
	{
		SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
		IP_ASSIGN(ip, cl->ip);
		SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
	}
	else
	{
		IP_ASSIGN(ip, cl->ip);
	}
	return ip;
}

uint16_t gbox_get_local_gbox_id(void)
{
	return local_gbox.id;
}

uint32_t gbox_get_local_gbox_password(void)
{
	return local_gbox.password;
}

static uint8_t gbox_get_my_cpu_api (void)
{
	return(cfg.gbox_my_cpu_api);
}

static void write_attack_file (struct s_client *cli, uint8_t txt_id, uint16_t rcvd_id)
{
	if (cfg.dis_attack_txt) {return;}
	char tsbuf[28];
	time_t walltime = cs_time();
	cs_ctime_r(&walltime, tsbuf);
	char *fext= FILE_ATTACK_INFO;
	char *fname = get_gbox_tmp_fname(fext);
	FILE *fhandle = fopen(fname, "a");

	if(!fhandle)
	{
		cs_log("Couldn't open %s: %s", fname, strerror(errno));
		return;
	}

	if(txt_id == GBOX_ATTACK_UNKWN_HDR)
	{
		fprintf(fhandle, "ATTACK ALERT FROM %04X  %s - peer sends unknown Header CMD - %s",
			rcvd_id, cs_inet_ntoa(cli->ip), tsbuf);
	}

	if(txt_id == GBOX_ATTACK_LOCAL_PW)
	{
		fprintf(fhandle, "ATTACK ALERT FROM %04X  %s - peer sends wrong local password - %s",
			rcvd_id, cs_inet_ntoa(cli->ip), tsbuf);
	}

	if(txt_id == GBOX_ATTACK_PEER_IGNORE)
	{
		fprintf(fhandle, "ATTACK ALERT FROM %04X  %s - peer ignored by conf - %s",
			rcvd_id, cs_inet_ntoa(cli->ip), tsbuf);
	}

	if(txt_id == GBOX_ATTACK_PEER_PW)
	{
		fprintf(fhandle, "ATTACK ALERT FROM %04X  %s - peer sends unknown peer password - %s",
			rcvd_id, cs_inet_ntoa(cli->ip), tsbuf);
	}

	if(txt_id == GBOX_ATTACK_AUTH_FAIL)
	{
		fprintf(fhandle, "ATTACK ALERT FROM %04X  %s - authentification failed - %s",
			rcvd_id, cs_inet_ntoa(cli->ip), tsbuf);
	}

	if(txt_id == GBOX_ATTACK_ECM_BLOCKED)
	{
		fprintf(fhandle, "ATTACK ALERT FROM %04X  %s - ECM is blocked - %s",
			rcvd_id, cs_inet_ntoa(cli->ip), tsbuf);
	}

	if(txt_id == GBOX_ATTACK_REMM_REQ_BLOCKED)
	{
		fprintf(fhandle, "ATTACK ALERT FROM %04X  %s - unaccepted peer sent REMM REQ - %s",
			rcvd_id, cs_inet_ntoa(cli->ip), tsbuf);
	}

	fclose(fhandle);
	return;
}

void write_msg_info(struct s_client *cli, uint8_t msg_id, uint8_t txt_id, uint16_t misc)
{
	if (msg_id == MSGID_GSMS && misc == 0x31) {return;}
	char *fext= FILE_MSG_INFO;
	char *fname = get_gbox_tmp_fname(fext);

	if (file_exists(fname))
	{
		char buf[120];
		memset(buf, 0, sizeof(buf));

		if (msg_id == MSGID_ATTACK)
		{
			snprintf(buf, sizeof(buf), "%s %d %04X %d %s %d",
				fname, msg_id, misc, 0, cs_inet_ntoa(cli->ip), txt_id);

			cs_log_dbg(D_READER, "found driver %s - write msg (msg_id = %d - txt-id = %d) Attack Alert from %s %04X",
				fname, msg_id, txt_id, cs_inet_ntoa(cli->ip), misc);
		}
		else
		{
			IN_ADDR_T cli_ip = gbox_get_peer_ip(cli);
			snprintf(buf, sizeof(buf), "%.24s %d %.24s %.24s %s %d",
				fname, msg_id, username(cli), cli->reader->device, cs_inet_ntoa(cli_ip), misc);

			cs_log_dbg(D_READER, "found driver %s - write msg (id = %d) related to %s %s",
				fname, msg_id, username(cli),cli->reader->device);
		}

		char *cmd = buf;
		FILE *p;
		if((p = popen(cmd, "w")) == NULL)
		{
			cs_log("Error popen: %s",fname);
			return;
		}
		if(pclose(p) == -1)
		{
			cs_log("Error pclose(): %s",fname);
			return;
		}
	}
	return;
}

void handle_attack(struct s_client *cli, uint8_t txt_id, uint16_t rcvd_id)
{
	write_attack_file(cli, txt_id, rcvd_id);
	write_msg_info(cli, MSGID_ATTACK, txt_id, rcvd_id);
	return;
}

void gbox_write_peer_onl(void)
{
	char fname[128];
	gbox_build_tmp_fname(fname, sizeof(fname), FILE_GBOX_PEER_ONL);
	FILE *fhandle = fopen(fname, "w");
	if(!fhandle)
	{
		cs_log("Couldn't open %s: %s", fname, strerror(errno));
		return;
	}

	cs_readlock(__func__, &clientlist_lock);

	struct s_client *cl;
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->gbox && cl->typ == 'p')
		{
			struct gbox_peer *peer = cl->gbox;
			IN_ADDR_T peer_ip = gbox_get_peer_ip(cl);
			if (peer->online)
			{
				fprintf(fhandle, "1 %s %s %04X 2.%02X %s\n", cl->reader->device,
					cs_inet_ntoa(peer_ip), peer->gbox.id, peer->gbox.minor_version, cl->reader->description ? cl->reader->description : "");

				if (!peer->onlinestat)
				{
					peer->onlinestat = 1;
					cs_log("comeONLINE: %s %s boxid: %04X (%s) v2.%02X cards:%d", cl->reader->device,
						cs_inet_ntoa(peer_ip), peer->gbox.id, cl->reader->description ? cl->reader->description : "-", peer->gbox.minor_version, peer->filtered_cards);
					write_msg_info(cl, MSGID_COMEONLINE, 0, peer->filtered_cards);
				}
			}
			else
			{
				fprintf(fhandle, "0 %s %s %04X 0.00 %s\n", cl->reader->device, cs_inet_ntoa(peer_ip), peer->gbox.id, cl->reader->description ? cl->reader->description : "");
				if (peer->onlinestat)
				{
					peer->onlinestat = 0;
					cs_log("goneOFFLINE: %s %s boxid: %04X (%s)", cl->reader->device, cs_inet_ntoa(peer_ip), peer->gbox.id, cl->reader->description ? cl->reader->description : "-");
					write_msg_info(cl, MSGID_GONEOFFLINE, 0, 0);
				}
			}
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	fclose(fhandle);
	return;
}

void gbox_write_version(void)
{
	char fname[128];
	gbox_build_tmp_fname(fname, sizeof(fname), FILE_GBOX_VERSION);
	FILE *fhandle = fopen(fname, "w");
	if(!fhandle)
	{
		cs_log("Couldn't open %s: %s", fname, strerror(errno));
		return;
	}
	fprintf(fhandle, "%02X.%02X  my-id: %04X rev: %01X.%01X\n", LOCAL_GBOX_MAJOR_VERSION, cfg.gbox_my_vers, local_gbox.id, local_gbx_rev >> 4, local_gbx_rev & 0xf);
	fclose(fhandle);
}

bool gbox_is_ipv6_fallback_errno(int err)
{
	switch(err)
	{
		case ENETUNREACH:
		case EHOSTUNREACH:
		case EADDRNOTAVAIL:
		case EAFNOSUPPORT:
		case EACCES:
		case EINVAL:
		case ENETDOWN:
			return true;
		default:
			return false;
	}
}

bool gbox_dest_is_confirmed(bool dest_confirmed, uint8_t unanswered_hellos)
{
	return dest_confirmed && unanswered_hellos < GBOX_DEST_UNCONFIRMED_HELLOS;
}

bool gbox_pick_addr(const IN_ADDR_T *addrs, size_t count, int family, const IN_ADDR_T *preferred_ip, IN_ADDR_T *out_ip)
{
	set_null_ip(out_ip);
	if(!addrs || !count)
		{ return false; }

	IN_ADDR_T pref = get_null_ip();
	bool has_pref = false;
	if(preferred_ip)
	{
		pref = *preferred_ip;
		has_pref = IP_ISSET(pref);
	}

	bool found = false;
#ifdef IPV6SUPPORT
	bool found_v6 = false;
#endif
	IN_ADDR_T first_ip = get_null_ip();
	size_t i;

	for(i = 0; i < count; i++)
	{
		IN_ADDR_T candidate = addrs[i];
		if(!IP_ISSET(candidate))
			{ continue; }
#ifdef IPV6SUPPORT
		bool cand_is_v4 = IN6_IS_ADDR_V4MAPPED(&candidate) || IN6_IS_ADDR_V4COMPAT(&candidate);
		if(family == AF_INET && !cand_is_v4)
			{ continue; }
		if(family == AF_INET6 && cand_is_v4)
			{ continue; }
#else
		if(family != AF_INET && family != AF_UNSPEC)
			{ continue; }
#endif
		if(has_pref && IP_EQUAL(candidate, pref))
		{
			IP_ASSIGN(*out_ip, candidate);
			return true;
		}
		if(!found)
		{
			IP_ASSIGN(first_ip, candidate);
			found = true;
#ifdef IPV6SUPPORT
			found_v6 = !cand_is_v4;
#endif
		}
#ifdef IPV6SUPPORT
		else if(family == AF_UNSPEC && !found_v6 && !cand_is_v4)
		{
			IP_ASSIGN(first_ip, candidate);
			found_v6 = true;
		}
#endif
	}

	if(found)
		{ IP_ASSIGN(*out_ip, first_ip); }
	return found;
}

enum gbox_ip_action gbox_eval_incoming_ip(enum gbox_dns_match incoming_match, bool incoming_is_v4,
	enum gbox_dns_match proxy_match, bool peer_online, bool dest_confirmed, bool is_reply,
	bool incoming_was_verified, bool ipv4force, time_t now, time_t last_ipchange_reconnect)
{
	if(incoming_match == GBOX_DNS_ERROR)
	{
		// Never treat a transient DNS lookup failure as an IP change.
		if(peer_online && incoming_was_verified)
			{ return GBOX_IP_ACCEPT_KEEP; }
		return GBOX_IP_DROP_THROTTLED;
	}

	if(incoming_match == GBOX_DNS_MATCH)
	{
		if(ipv4force && !incoming_is_v4)
		{
			// Honor ipv4force for outbound traffic without rejecting a verified IPv6 source.
			return GBOX_IP_ACCEPT_KEEP;
		}
		bool proxy_still_valid = (proxy_match != GBOX_DNS_NO_MATCH);
		if(proxy_still_valid && (dest_confirmed || is_reply))
		{
			// Keep a valid destination that is already confirmed or just proven reachable by a reply.
			return GBOX_IP_ACCEPT_KEEP;
		}
		if(peer_online)
		{
			if(proxy_match == GBOX_DNS_NO_MATCH)
			{
				if(last_ipchange_reconnect && llabs((int64_t)now - (int64_t)last_ipchange_reconnect) < GBOX_IPCHANGE_RECONNECT_MIN)
					{ return GBOX_IP_DROP_THROTTLED; }
				return GBOX_IP_RECONNECT;
			}
			// Online only from unsolicited Hellos without a confirmed destination (e.g. DS-Lite/CGNAT
			// dead IPv4 A record while peer reaches us over IPv6): adopt the verified source.
			return GBOX_IP_ACCEPT_ADOPT;
		}
		return GBOX_IP_ACCEPT_ADOPT;
	}

	// GBOX_DNS_NO_MATCH: incoming IP is not in the peer's current DNS records.
	if(last_ipchange_reconnect && llabs((int64_t)now - (int64_t)last_ipchange_reconnect) < GBOX_IPCHANGE_RECONNECT_MIN)
	{
		return GBOX_IP_DROP_THROTTLED;
	}
	return GBOX_IP_RECONNECT;
}

enum gbox_hello_retry_action gbox_eval_hello_retry(bool initialized, bool online, bool has_user,
	bool ignored, bool ipv4force, bool ipv6_avail, bool cur_ip_is_v6, bool ipv6_fallback_tried,
	int64_t elapsed, int64_t reconnect_interval)
{
	if(!initialized)
		{ return GBOX_RETRY_INIT; }
	if(online || has_user || ignored)
		{ return GBOX_RETRY_NONE; }
	if(reconnect_interval <= 0)
		{ reconnect_interval = DEFAULT_GBOX_RECONNECT; }
	if(elapsed >= reconnect_interval)
		{ return GBOX_RETRY_PERIODIC; }
	if(!ipv4force && ipv6_avail && cur_ip_is_v6 && !ipv6_fallback_tried && elapsed >= GBOX_IPV6_FALLBACK_TIME)
		{ return GBOX_RETRY_IPV6_FALLBACK; }
	return GBOX_RETRY_NONE;
}

static bool gbox_resolve_family(const char *hostname, int family, const IN_ADDR_T *preferred_ip, IN_ADDR_T *out_ip, int *out_gai_err)
{
	set_null_ip(out_ip);
	if(out_gai_err)
		{ *out_gai_err = 0; }
	if(!hostname || !hostname[0])
		{ return false; }

	struct addrinfo hints, *res = NULL, *ai;
	memset(&hints, 0, sizeof(hints));
	hints.ai_socktype = SOCK_DGRAM;
	hints.ai_protocol = IPPROTO_UDP;
	hints.ai_family = family;

	int err = getaddrinfo(hostname, NULL, &hints, &res);
	if(err != 0 || !res)
	{
		if(out_gai_err)
			{ *out_gai_err = err; }
		if(res) { freeaddrinfo(res); }
		return false;
	}

	IN_ADDR_T pref = get_null_ip();
	bool has_pref = false;
	if(preferred_ip)
	{
		pref = *preferred_ip;
		has_pref = IP_ISSET(pref);
	}

	IN_ADDR_T addrs[64];
	size_t count = 0;
	for(ai = res; ai; ai = ai->ai_next)
	{
		if(!ai->ai_addr) { continue; }
		IN_ADDR_T candidate = get_null_ip();
#ifdef IPV6SUPPORT
		if(ai->ai_family == AF_INET)
		{
			cs_in6addr_ipv4map(&candidate, ((const struct sockaddr_in *)ai->ai_addr)->sin_addr.s_addr);
		}
		else if(ai->ai_family == AF_INET6)
		{
			IP_ASSIGN(candidate, ((struct sockaddr_in6 *)ai->ai_addr)->sin6_addr);
		}
		else
		{
			continue;
		}
#else
		if(ai->ai_family == AF_INET)
		{
			candidate = ((const struct sockaddr_in *)ai->ai_addr)->sin_addr.s_addr;
		}
		else
		{
			continue;
		}
#endif
		if(has_pref && IP_EQUAL(candidate, pref))
		{
			IP_ASSIGN(*out_ip, candidate);
			freeaddrinfo(res);
			return true;
		}
		if(count < ARRAY_SIZE(addrs))
		{
			IP_ASSIGN(addrs[count], candidate);
			count++;
		}
	}

	freeaddrinfo(res);
	return gbox_pick_addr(addrs, count, family, preferred_ip, out_ip);
}

static bool gbox_resolve_host_ip(const char *host, bool ipv4force, uint8_t prefer_ipv4, const IN_ADDR_T *current_ip, IN_ADDR_T *out_ip, bool log_err)
{
	set_null_ip(out_ip);
	if(!host || !host[0])
		{ return false; }

	bool ok = false;
	int gai_err = 0;
#ifdef IPV6SUPPORT
	if(ipv4force || !cs_ipv6_available())
	{
		ok = gbox_resolve_family(host, AF_INET, current_ip, out_ip, &gai_err);
	}
	else if(prefer_ipv4)
	{
		ok = gbox_resolve_family(host, AF_INET, current_ip, out_ip, &gai_err);
		if(!ok)
			{ ok = gbox_resolve_family(host, AF_INET6, current_ip, out_ip, &gai_err); }
	}
	else
	{
		ok = gbox_resolve_family(host, AF_UNSPEC, current_ip, out_ip, &gai_err);
	}
#else
	(void)ipv4force;
	(void)prefer_ipv4;
	ok = gbox_resolve_family(host, AF_INET, current_ip, out_ip, &gai_err);
#endif

	if(!ok && log_err)
		{ cs_log("can't resolve %s, error: %s", host, gai_err ? gai_strerror(gai_err) : "unknown"); }
	return ok;
}

static bool gbox_resolve_peer_ip(struct s_reader *rdr, uint8_t prefer_ipv4, const IN_ADDR_T *current_ip, IN_ADDR_T *out_ip, bool log_err)
{
	if(!rdr)
	{
		set_null_ip(out_ip);
		return false;
	}
#ifdef IPV6SUPPORT
	bool ipv4force = (rdr->ipv4force != 0);
#else
	bool ipv4force = false;
#endif
	return gbox_resolve_host_ip(rdr->device, ipv4force, prefer_ipv4, current_ip, out_ip, log_err);
}

static bool gbox_gai_is_no_match(int err)
{
	if(err == EAI_NONAME)
		{ return true; }
#ifdef EAI_NODATA
	if(err == EAI_NODATA)
		{ return true; }
#endif
#ifdef EAI_ADDRFAMILY
	if(err == EAI_ADDRFAMILY)
		{ return true; }
#endif
	return false;
}

static enum gbox_dns_match gbox_host_matches_ip(const char *host, const IN_ADDR_T *ip)
{
	if(!host || !host[0] || !ip)
		{ return GBOX_DNS_NO_MATCH; }

	IN_ADDR_T target = *ip;
	if(!IP_ISSET(target))
		{ return GBOX_DNS_NO_MATCH; }

	int family = AF_INET;
#ifdef IPV6SUPPORT
	bool is_v4 = IN6_IS_ADDR_V4MAPPED(&target) || IN6_IS_ADDR_V4COMPAT(&target);
	family = is_v4 ? AF_INET : AF_INET6;
#endif

	IN_ADDR_T matched_ip;
	int gai_err = 0;
	if(!gbox_resolve_family(host, family, &target, &matched_ip, &gai_err))
	{
		if(gai_err != 0 && !gbox_gai_is_no_match(gai_err))
			{ return GBOX_DNS_ERROR; }
		return GBOX_DNS_NO_MATCH;
	}
	return IP_EQUAL(matched_ip, target) ? GBOX_DNS_MATCH : GBOX_DNS_NO_MATCH;
}

uint16_t gbox_convert_password_to_id(uint32_t password)
{
	return (((password >> 24) & 0xff) ^ ((password >> 8) & 0xff)) << 8 | (((password >> 16) & 0xff) ^ (password & 0xff));
}

static int8_t gbox_remove_all_bad_sids(ECM_REQUEST *er, uint16_t sid)
{
	if (!er)
	{
		return -1;
	}

	struct gbox_card_pending *pending = NULL;
	LL_LOCKITER *li = ll_li_create(er->gbox_cards_pending, 0);

	while ((pending = ll_li_next(li)))
	{
		gbox_remove_bad_sid(pending->id.peer, pending->id.slot, sid);
	}
	ll_li_destroy(li);
	return 0;
}

void gbox_free_cards_pending(ECM_REQUEST *er)
{
	ll_destroy_free_data(&er->gbox_cards_pending);
}

void gbox_init_ecm_request_ext(struct gbox_ecm_request_ext *ere)
{
	ere->gbox_slot = 0;
	ere->gbox_version = 0;
	ere->gbox_rev = 0;
	ere->gbox_type = 0;
}

struct s_client *get_gbox_proxy(uint16_t gbox_id)
{
	struct s_client *cl;
	struct s_client *found = NULL;
	cs_readlock(__func__, &clientlist_lock);

	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->typ == 'p' && cl->gbox && cl->gbox_peer_id == gbox_id)
		{
			found = cl;
			break;
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	return found;
}

static void remove_peer_crd_file_label(const char *label)
{
	if(!label || !label[0])
		{ return; }
	char buff[64];
	char fname[128];
	snprintf(buff, sizeof(buff),"cards_to_%.24s", label);
	gbox_build_tmp_fname(fname, sizeof(fname), buff);

	if(file_exists(fname))
		{
			if(unlink(fname) < 0)
				{
					cs_log("Error removing peer_crd_file %s (errno=%d %s)!", fname, errno, strerror(errno));
				}
		}
}

void remove_peer_crd_file(struct s_client *proxy)
{
	if(!proxy || !proxy->reader)
		{ return; }
	remove_peer_crd_file_label(proxy->reader->label);
}

static int8_t gbox_peer_online(struct gbox_peer *peer, uint8_t online)
{
	if (!peer) { return -1; }

	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	peer->online = online;
	if(online)
		{ peer->ipv6_fallback_tried = 0; }
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	gbox_write_peer_onl();
	return 0;
}

static int8_t gbox_clear_peer(struct gbox_peer *peer)
{
	if (!peer)
	{
		return -1;
	}

	peer->ecm_idx = 0;
	peer->next_hello = 0;
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	peer->authstat = 0;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	peer->crd_crc_change = 1;
	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	peer->dest_confirmed = 0;
	peer->unanswered_hellos = 0;
	set_null_ip(&peer->verified_src_ip);
	peer->verified_src_time = 0;
	peer->last_dns_err_time = 0;
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
	gbox_delete_cards(GBOX_DELETE_FROM_PEER, peer->gbox.id);
	gbox_peer_online(peer, GBOX_PEER_OFFLINE);

	return 0;
}

static int8_t gbox_reinit_proxy(struct s_client *proxy)
{
	if (!proxy)
	{
		return -1;
	}

	struct gbox_peer *peer = proxy->gbox;
	gbox_clear_peer(peer);

	if (!proxy->reader)
	{
		return -1;
	}

	remove_peer_crd_file(proxy);
	proxy->reader->tcp_connected = 0;
	proxy->reader->card_status = CARD_NEED_INIT;
	proxy->reader->last_s = proxy->reader->last_g = 0;

	return 0;
}

//gbox.net doesn't accept slots >18
static uint8_t calc_slot(uint8_t slot)
{
	int8_t i;
	uint8_t cslot = slot;

	for(i=0 ; i < 9 ; i++)
	{
		if(slot > i*18)
			{
				cslot = slot - i*18;
			}
	}
	return cslot;
}

static uint16_t count_send_cards(struct s_client *proxy, struct s_auth *account)
{
	uint16_t nbcards = 0;
	struct gbox_peer *peer = proxy->gbox;
	struct gbox_card *card;
	if(!account) { return 0; }
	if(gbox_count_cards() > 0)
	{
		GBOX_CARDS_ITER *gci = gbox_cards_iter_create();
		while((card = gbox_cards_iter_next(gci)))
		{
			if(chk_ctab(gbox_get_caid(card->caprovid), &account->ctab) && (card->lvl > 0) &&
#ifdef MODULE_CCCAM
				(card->dist <= account->cccmaxhops)  &&
#endif
				(!card->origin_peer || (card->origin_peer && card->origin_peer->gbox.id != peer->gbox.id)))
			{
				if(card->type == GBOX_CARD_TYPE_GBOX)
				{
					nbcards++;
					continue;
				}
				else if(card->type == GBOX_CARD_TYPE_CCCAM) //&& cfg.cc_gbx_reshare_en
				{
					if(proxy->reader->gbox_cccam_reshare < 0)
						{ continue; }
					else
					{
						if(chk_ident_filter(gbox_get_caid(card->caprovid), gbox_get_provid(card->caprovid), &proxy->reader->ccc_gbx_reshare_ident))
						{
							nbcards++;
							continue;
						}
					}
				}
				else if(card->type == GBOX_CARD_TYPE_LOCAL || card->type == GBOX_CARD_TYPE_BETUN || card->type ==  GBOX_CARD_TYPE_PROXY)
				{
					if(proxy->reader->gbox_reshare > 0)
					{
						nbcards++;
						continue;
					}
					else
					{
						continue;
					}
				}

				if(nbcards == MAX_GBOX_CARDS )
				{
					break;
				}
			}
		} // while cards exist
			gbox_cards_iter_destroy(gci);
	}
	return nbcards;
}

static int8_t gbox_send_ex(struct s_client *cli, uint8_t *buf, int32_t l, bool allow_dns, uint32_t *out_failed_gen)
{
	if(!cli || !cli->gbox || !cli->reader || cli->udp_fd <= 0 || !buf || l <= 0)
		{ return -1; }

	struct gbox_peer *peer = cli->gbox;
	struct s_reader *rdr = cli->reader;
	if(rdr->r_port <= 0 || rdr->r_port > 65535)
	{
		cs_log_dbg(D_READER, "invalid port %d for %s", rdr->r_port, rdr->label);
		return -1;
	}

	cs_log_dump_dbg(D_READER, buf, l, "<- data to %s (%d bytes):", rdr->label, l);

	IN_ADDR_T dst_ip;
	uint8_t prefer_ipv4;
	uint32_t gen;
	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	IP_ASSIGN(dst_ip, cli->ip);
	prefer_ipv4 = peer->prefer_ipv4;
	gen = peer->addr_gen;
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

	struct SOCKADDR dst_sa;
	socklen_t dst_sa_len = 0;

	if(allow_dns)
	{
		IN_ADDR_T peer_ip = get_null_ip();
		bool resolved = gbox_resolve_peer_ip(rdr, prefer_ipv4, &dst_ip, &peer_ip, false) && IP_ISSET(peer_ip);
		if(resolved)
		{
			IP_ASSIGN(dst_ip, peer_ip);
		}

		SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
		if(peer->addr_gen != gen)
		{
			// Another thread updated the peer address/family while DNS was running; use the newer address.
			IP_ASSIGN(dst_ip, cli->ip);
			gen = peer->addr_gen;
		}
		else if(resolved)
		{
			dst_sa_len = cs_sockaddr(&dst_sa, &dst_ip, (uint16_t)rdr->r_port);
			if(dst_sa_len)
			{
				if(!IP_EQUAL(cli->ip, dst_ip))
				{
					IP_ASSIGN(cli->ip, dst_ip);
					peer->dest_confirmed = 0;
					peer->unanswered_hellos = 0;
					peer->addr_gen++;
					gen = peer->addr_gen;
				}
				cli->udp_sa = dst_sa;
				cli->udp_sa_len = dst_sa_len;
			}
		}
		SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
	}

	// A temporary lookup failure must not erase the last resolved address.
	if(!IP_ISSET(dst_ip)) { return -1; }

	if(!dst_sa_len)
	{
		dst_sa_len = cs_sockaddr(&dst_sa, &dst_ip, (uint16_t)rdr->r_port);
		if(!dst_sa_len)
		{
			cs_log_dbg(D_READER, "cannot build destination address for %s (%s:%d): %s",
				rdr->label, cs_inet_ntoa(dst_ip), rdr->r_port, strerror(errno));
			return -1;
		}
	}

	gbox_encrypt(buf, l, peer->gbox.password);
	if(sendto(cli->udp_fd, buf, l, 0, (struct sockaddr *)&dst_sa, dst_sa_len) < 0)
	{
		int send_errno = errno;
#ifdef IPV6SUPPORT
		if(!rdr->ipv4force && !IN6_IS_ADDR_V4MAPPED(&dst_ip) && !IN6_IS_ADDR_V4COMPAT(&dst_ip) &&
			gbox_is_ipv6_fallback_errno(send_errno))
		{
			if(!allow_dns)
			{
				if(out_failed_gen)
					{ *out_failed_gen = gen; }
				cs_log_dbg(D_READER, "IPv6 sendto %s (%s:%d) failed (%s), deferring IPv4 fallback",
					rdr->label, cs_inet_ntoa(dst_ip), rdr->r_port, strerror(send_errno));
				return -2;
			}
			IN_ADDR_T v4_ip = get_null_ip();
			if(gbox_resolve_family(rdr->device, AF_INET, NULL, &v4_ip, NULL) && IP_ISSET(v4_ip))
			{
				dst_sa_len = cs_sockaddr(&dst_sa, &v4_ip, (uint16_t)rdr->r_port);
				if(dst_sa_len && sendto(cli->udp_fd, buf, l, 0, (struct sockaddr *)&dst_sa, dst_sa_len) >= 0)
				{
					SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
					if(peer->addr_gen == gen)
					{
						IP_ASSIGN(cli->ip, v4_ip);
						cli->udp_sa = dst_sa;
						cli->udp_sa_len = dst_sa_len;
						peer->prefer_ipv4 = 1;
						peer->dest_confirmed = 0;
						peer->unanswered_hellos = 0;
						peer->addr_gen++;
					}
					SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
					cs_log("IPv6 send to %s (%s:%d) failed (%s), falling back to IPv4 %s",
						rdr->label, cs_inet_ntoa(dst_ip), rdr->r_port, strerror(send_errno), cs_inet_ntoa(v4_ip));
					cs_log_dump_dbg(D_READER, buf, l, "<- encrypted data to %s (%d bytes):", rdr->label, l);
					return 0;
				}
			}
		}
#else
		(void)out_failed_gen;
#endif
		cs_log_dbg(D_READER, "sendto %s (%s:%d) failed (errno=%d %s)",
			rdr->label, cs_inet_ntoa(dst_ip), rdr->r_port, send_errno, strerror(send_errno));
		return -1;
	}
	cs_log_dump_dbg(D_READER, buf, l, "<- encrypted data to %s (%d bytes):", rdr->label, l);
	return 0;
}

void gbox_send(struct s_client *cli, uint8_t *buf, int32_t l)
{
	gbox_send_ex(cli, buf, l, true, NULL);
}

static bool gbox_refresh_peer_addr(struct s_client *cl, bool log_err, const char *rdr_device, int32_t rdr_port, bool rdr_ipv4force)
{
	if(!cl || !cl->gbox || !cl->reader || cl->kill || !rdr_device || rdr_port <= 0 || rdr_port > 65535)
		{ return false; }

	struct gbox_peer *peer = cl->gbox;
	struct s_reader *rdr = cl->reader;

	IN_ADDR_T prev_ip;
	uint8_t prefer_ipv4;
	uint32_t gen;

	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	IP_ASSIGN(prev_ip, cl->ip);
	prefer_ipv4 = peer->prefer_ipv4;
	gen = peer->addr_gen;
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

	IN_ADDR_T peer_ip = get_null_ip();
	bool resolved = gbox_resolve_host_ip(rdr_device, rdr_ipv4force, prefer_ipv4, &prev_ip, &peer_ip, log_err) && IP_ISSET(peer_ip);
	struct SOCKADDR dst_sa;
	socklen_t dst_sa_len = resolved ? cs_sockaddr(&dst_sa, &peer_ip, (uint16_t)rdr_port) : 0;

	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	bool cfg_ok = (!cl->kill && cl->reader == rdr);
	if(cfg_ok)
	{
#ifdef IPV6SUPPORT
		bool cur_ipv4force = (rdr->ipv4force != 0);
#else
		bool cur_ipv4force = false;
#endif
		cfg_ok = gbox_reader_cfg_matches(rdr->device, rdr->r_port, cur_ipv4force, rdr_device, rdr_port, rdr_ipv4force);
	}
	if(cfg_ok && dst_sa_len && peer->addr_gen == gen)
	{
		if(!IP_EQUAL(cl->ip, peer_ip))
		{
			IP_ASSIGN(cl->ip, peer_ip);
			peer->dest_confirmed = 0;
			peer->unanswered_hellos = 0;
			peer->addr_gen++;
		}
		cl->udp_sa = dst_sa;
		cl->udp_sa_len = dst_sa_len;
	}
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
	return cfg_ok;
}

static int8_t gbox_send_hello_packet(struct s_client *cli, int8_t packet, uint8_t *outbuf, uint8_t *ptr, int32_t nbcards, uint8_t hello_stat, uint32_t *out_failed_gen)
{
	if(!cli || !cli->gbox || !cli->reader || !outbuf || !ptr || ptr < outbuf + 11)
		{ return -1; }

	struct gbox_peer *peer = cli->gbox;
	int32_t hostname_len = cfg.gbox_hostname ? (int32_t)cs_strlen(cfg.gbox_hostname) : 0;
	if(hostname_len > GBOX_MAX_HOSTNAME_LEN)
		{ hostname_len = GBOX_MAX_HOSTNAME_LEN; }
	int32_t len;

	gbox_message_header(outbuf, MSG_HELLO, peer->gbox.password, local_gbox.password);

	if(hello_stat > GBOX_STAT_HELLOS) // hello_stat == HelloR
	{
		outbuf[10] = 1;
	}
	else
	{
		outbuf[10] = 0;
	}
	outbuf[11] = packet;

	if((packet & 0x0F) == 0) // first packet
	{
		// Leave headroom inside RECEIVE_BUFFER_SIZE for worst-case LZO1X expansion.
		ptrdiff_t used = ptr - outbuf + 1;
		if(used + 10 + hostname_len > RECEIVE_BUFFER_SIZE - 128)
		{
			cs_log("ERROR: hello packet too large to send to %s (used=%td, hostname_len=%d)",
				cli->reader->label, used, hostname_len);
			return -1;
		}
		memcpy(++ptr, gbox_get_my_checkcode(), 7);

		ptr += 7;
		*ptr = cfg.gbox_my_vers;
		*(++ptr) = gbox_get_my_cpu_api();
		++ptr;
		if(hostname_len > 0)
		{
			memcpy(ptr, cfg.gbox_hostname, hostname_len);
			ptr += hostname_len;
		}
		*ptr = (uint8_t)hostname_len;
	}
	len = (int32_t)(ptr - outbuf + 1);
	if(len > RECEIVE_BUFFER_SIZE - 128)
	{
		cs_log("ERROR: hello packet too large to send to %s (len=%d)", cli->reader->label, len);
		return -1;
	}

	switch(hello_stat)
	{
		case GBOX_STAT_HELLOL:
			if(cfg.log_hello)
				{ cs_log("<- HelloL to %s", cli->reader->label); }
			else
				{ cs_log_dbg(D_READER,"<- HelloL to %s", cli->reader->label); }
			break;

		case GBOX_STAT_HELLOS:
			if(cfg.log_hello)
				{ cs_log("<- HelloS #%d total cards %d to %s", (packet & 0xf) +1, nbcards, cli->reader->label); }
			else
				{ cs_log_dbg(D_READER,"<- HelloS #%d total cards %d to %s", (packet & 0xf) +1, nbcards, cli->reader->label); }
			break;

		case GBOX_STAT_HELLOR:
			if(cfg.log_hello)
				{ cs_log("<- HelloR #%d total cards %d to %s", (packet & 0xf) +1, nbcards, cli->reader->label); }
			else
				{ cs_log_dbg(D_READER,"<- HelloR #%d total cards %d to %s", (packet & 0xf) +1, nbcards, cli->reader->label); }
			break;

		default:
			if(cfg.log_hello)
				{ cs_log("<- hello #%d total cards %d to %s", (packet & 0xf) +1, nbcards, cli->reader->label); }
			else
				{ cs_log_dbg(D_READER,"<- hello #%d total cards %d to %s", (packet & 0xf) +1, nbcards, cli->reader->label); }
			break;
	}
	cs_log_dump_dbg(D_READER, outbuf, len, "<- hello #%d to %s, (len=%d):", (packet & 0xf) +1, cli->reader->label, len);

	gbox_compress(outbuf, len, &len);
	// Never block in DNS while holding peer->lock or gbox_cards_lock.
	return gbox_send_ex(cli, outbuf, len, false, out_failed_gen);
}

static bool gbox_send_hello(struct s_client *proxy, uint8_t hello_stat, uint32_t *out_failed_gen)
{
	if(!proxy)
	{
		cs_log("ERROR: Invalid proxy try to call 'gbox_send_hello'");
		return false;
	}

	struct gbox_peer *peer = proxy->gbox;

	if(!peer)
	{
		cs_log("ERROR: Invalid peer try to call 'gbox_send_hello'");
		return false;
	}

	struct s_auth *account = NULL;
	if(hello_stat > GBOX_STAT_HELLOL)
	{
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		if(peer->my_user)
			{ account = peer->my_user->account; }
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		if(!account)
		{
			cs_log("ERROR: Invalid peer try to call 'gbox_send_hello'");
			return false;
		}
	}

	uint16_t sendcrds = 0;
	uint16_t nbcards = 0;
	uint16_t nbcards_cnt = 0;
	uint8_t packet = 0;
	bool ipv6_fallback_needed = false;
	uint8_t buf[RECEIVE_BUFFER_SIZE];
	uint8_t *ptr = buf + 11;

	struct gbox_card *card;
	memset(buf, 0, sizeof(buf));
	if(gbox_count_cards() > 0)
	{
		if(hello_stat > GBOX_STAT_HELLOL)
		{
			uint16_t nb_send_cards = count_send_cards(proxy, account);

			char buff[64];
			char fname[128];
			snprintf(buff, sizeof(buff),"cards_to_%.24s", proxy->reader->label);
			gbox_build_tmp_fname(fname, sizeof(fname), buff);

			FILE *fhandle = fopen(fname, "w");
			if(!fhandle)
			{
				cs_log("Couldn't open %s: %s", fname, strerror(errno));
				return false;
			}

			fprintf(fhandle, "Cards forwarded to peer %04X - %s\n\n", peer->gbox.id, proxy->reader->label);

			GBOX_CARDS_ITER *gci = gbox_cards_iter_create();
			while((card = gbox_cards_iter_next(gci)))
			{
				//send to user only cards which matching CAID from account and lvl > 0
				//and cccmaxhops from account
				//do not send peer cards back
				if(chk_ctab(gbox_get_caid(card->caprovid), &account->ctab) && (card->lvl > 0) &&
#ifdef MODULE_CCCAM
				(card->dist <= account->cccmaxhops) &&
#endif
				(!card->origin_peer || (card->origin_peer && card->origin_peer->gbox.id != peer->gbox.id)))
			{
				if(card->type == GBOX_CARD_TYPE_GBOX)
				{
					// cs_log_dbg(D_READER,"send to peer gbox-card %04X - level=%d crd-owner=%04X", card->caprovid >> 16, card->lvl, card->id.peer);
					*(++ptr) = card->caprovid >> 24;
					*(++ptr) = card->caprovid >> 16;
					*(++ptr) = card->caprovid >> 8;
					*(++ptr) = card->caprovid & 0xff;
					*(++ptr) = 1; // note: original gbx is more efficient and sends all cards of one caid as package
					*(++ptr) = calc_slot(card->id.slot);
					*(++ptr) = ((card->lvl - 1) << 4) + card->dist + 1;

						fprintf(fhandle, "#%03d Peer Crd to %04X - crd %08X - level %d - dist %d - slot %02d - crd owner %04X\n", ++sendcrds, peer->gbox.id, card->caprovid, card->lvl -1, card->dist + 1, calc_slot(card->id.slot), card->id.peer);
				}
				else if(card->type == GBOX_CARD_TYPE_CCCAM)
				{
					if(proxy->reader->gbox_cccam_reshare < 0)
						{ continue; }
					else
					{
						if(chk_ident_filter(gbox_get_caid(card->caprovid), gbox_get_provid(card->caprovid), &proxy->reader->ccc_gbx_reshare_ident))
						{
							if(proxy->reader->gbox_cccam_reshare > proxy->reader->gbox_reshare)
							{
								proxy->reader->gbox_cccam_reshare = proxy->reader->gbox_reshare;
							}
							// cs_log_dbg(D_READER,"send to peer %04X - ccc-card %04X - level=%d crd-owner=%04X", peer->gbox.id, card->caprovid >> 16, proxy->reader->gbox_cccam_reshare, card->id.peer);
						*(++ptr) = card->caprovid >> 24;
						*(++ptr) = card->caprovid >> 16;
						*(++ptr) = card->caprovid >> 8;
						*(++ptr) = card->caprovid & 0xff;
						*(++ptr) = 1;
						*(++ptr) = calc_slot(card->id.slot);
						*(++ptr) = ((proxy->reader->gbox_cccam_reshare) << 4) + card->dist + 1;

							fprintf(fhandle, "#%03d CCCM crd to %04X - crd %08X - level %d - dist %d - slot %02d - crd owner %04X\n", ++sendcrds, peer->gbox.id, card->caprovid, proxy->reader->gbox_cccam_reshare, card->dist + 1, calc_slot(card->id.slot), card->id.peer);
						}
						else
						{ continue; }
					}
				}
				else if(card->type == GBOX_CARD_TYPE_LOCAL || card->type == GBOX_CARD_TYPE_BETUN || card->type ==  GBOX_CARD_TYPE_PROXY)
				{
					if(proxy->reader->gbox_reshare > 0)
					{
					//cs_log_dbg(D_READER,"send local crd %04X reshare=%d crd-owner=%04X", card->caprovid >> 16, proxy->reader->gbox_reshare, card->id.peer);
					*(++ptr) = card->caprovid >> 24;
					*(++ptr) = card->caprovid >> 16;
					*(++ptr) = card->caprovid >> 8;
					*(++ptr) = card->caprovid & 0xff;
					*(++ptr) = 1;
					*(++ptr) = calc_slot(card->id.slot);
					*(++ptr) = ((proxy->reader->gbox_reshare - 1) << 4) + card->dist + 1;

						fprintf(fhandle, "#%03d Locl Crd to %04X - crd %08X - level %d - dist %d - slot %02d - crd owner %04X\n", ++sendcrds, peer->gbox.id, card->caprovid, proxy->reader->gbox_reshare - 1, card->dist + 1, calc_slot(card->id.slot), card->id.peer);
					}
					else
					{
						cs_log_dbg(D_READER,"WARNING: local card %04X NOT be shared - !! reshare=%d !! crd-owner=%04X", card->caprovid >> 16, proxy->reader->gbox_reshare, card->id.peer);
						continue;
					}
				}

				*(++ptr) = card->id.peer >> 8;
				*(++ptr) = card->id.peer & 0xff;
				nbcards++;
				nbcards_cnt++;

				if(nbcards_cnt == MAX_GBOX_CARDS)
				{
					cs_log("max card limit [%d] send to peer %04X is exceeded", MAX_GBOX_CARDS, peer->gbox.id);
					break;
				}

				if(nbcards_cnt == nb_send_cards)
				{
					break;
				}

				if(nbcards == 74)
				{
					if(gbox_send_hello_packet(proxy, packet, buf, ptr, nbcards, hello_stat, out_failed_gen) == -2)
						{ ipv6_fallback_needed = true; }
					packet++;
					nbcards = 0;
					ptr = buf + 11;
					memset(buf, 0, sizeof(buf));
				}
			}
		} // while cards exist

		gbox_cards_iter_destroy(gci);
		fclose(fhandle);
	} // end if > HelloL
	else
		{
			GBOX_CARDS_ITER *gci = gbox_cards_iter_create();
			while((card = gbox_cards_iter_next(gci)))
			{
				if(card->lvl > 0 && card->type != GBOX_CARD_TYPE_CCCAM && card->type != GBOX_CARD_TYPE_GBOX)
				{
					if(proxy->reader->gbox_reshare > 0)
					{
						*(++ptr) = card->caprovid >> 24;
						*(++ptr) = card->caprovid >> 16;
						*(++ptr) = card->caprovid >> 8;
						*(++ptr) = card->caprovid & 0xff;
						*(++ptr) = 1;
						*(++ptr) = calc_slot(card->id.slot);
						*(++ptr) = ((proxy->reader->gbox_reshare - 1) << 4) + card->dist + 1;
						*(++ptr) = card->id.peer >> 8;
						*(++ptr) = card->id.peer & 0xff;
					}
						nbcards++;
					if(nbcards >= GBOX_MAX_LOCAL_CARDS )
					{
						cs_log("gbox_send_HelloL - local crds = %d - max allowed = %d ", nbcards, GBOX_MAX_LOCAL_CARDS);
						break;
					}
				}
			} // end while local cards exist
			gbox_cards_iter_destroy(gci);
		} // end if HelloL
	}// end if gbox_count_cards > 0

	if(gbox_send_hello_packet(proxy, 0x80 | packet, buf, ptr, nbcards, hello_stat, out_failed_gen) == -2) //last packet has bit 0x80 set
		{ ipv6_fallback_needed = true; }
	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	if(peer->unanswered_hellos < 0xff)
		{ peer->unanswered_hellos++; }
	if(!gbox_dest_is_confirmed(peer->dest_confirmed != 0, peer->unanswered_hellos))
		{ peer->dest_confirmed = 0; }
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
	return ipv6_fallback_needed;
}

bool gbox_reconnect_try_reserve(struct gbox_reconnect_state *st, bool is_ipchange, time_t now, uint32_t *out_seq)
{
	if(!st)
		{ return false; }

	if(is_ipchange)
	{
		if(st->ipchange_seq > st->done_seq)
			{ return false; }
		if(st->last_ipchange_time && llabs((int64_t)now - (int64_t)st->last_ipchange_time) < GBOX_IPCHANGE_RECONNECT_MIN)
			{ return false; }
		st->req_seq++;
		st->ipchange_seq = st->req_seq;
		st->has_adopt_ip = 0;
		st->has_ipchange_meta = 0;
		if(out_seq)
			{ *out_seq = st->req_seq; }
		return true;
	}

	st->req_seq++;
	st->manual_req++;
	if(out_seq)
		{ *out_seq = st->req_seq; }
	return true;
}

bool gbox_reconnect_try_reserve_adopt(struct gbox_reconnect_state *st, time_t now, bool adopt_ip, const struct gbox_adopt_target *target, uint32_t *out_seq)
{
	if(!gbox_reconnect_try_reserve(st, true, now, out_seq))
		{ return false; }

	if(target)
	{
		st->has_ipchange_meta = 1;
		st->adopt = *target;
		if(adopt_ip)
		{
			IN_ADDR_T tmp_ip = target->ip;
			if(IP_ISSET(tmp_ip))
			{
				st->has_adopt_ip = 1;
				IP_ASSIGN(st->adopt.ip, tmp_ip);
			}
		}
	}
	return true;
}

void gbox_reconnect_cancel(struct gbox_reconnect_state *st, uint32_t seq, bool is_ipchange)
{
	if(!st || !seq || seq <= st->claimed_seq)
		{ return; }

	if(is_ipchange && st->ipchange_seq == seq)
	{
		st->ipchange_seq = 0;
		st->has_adopt_ip = 0;
		st->has_ipchange_meta = 0;
	}
	else if(!is_ipchange && st->manual_req > st->manual_claimed)
	{
		st->manual_req--;
	}

	if(st->ipchange_seq <= st->claimed_seq && st->manual_req <= st->manual_claimed)
	{
		st->req_seq = st->claimed_seq;
	}
	else if(st->req_seq == seq)
	{
		st->req_seq--;
	}
}

bool gbox_reconnect_claim_ex(struct gbox_reconnect_state *st, uint32_t *claimed_seq, bool *claimed_ipchange, uint32_t *claimed_manual, bool *out_has_meta, bool *out_has_adopt, struct gbox_adopt_target *out_adopt)
{
	if(claimed_manual)
		{ *claimed_manual = 0; }
	if(out_has_meta)
		{ *out_has_meta = false; }
	if(out_has_adopt)
		{ *out_has_adopt = false; }
	if(out_adopt)
		{ memset(out_adopt, 0, sizeof(*out_adopt)); }
	if(!st || st->req_seq <= st->done_seq)
		{ return false; }

	uint32_t seq = st->req_seq;
	bool is_ipchange = (st->ipchange_seq > st->done_seq && st->ipchange_seq <= seq);
	uint32_t manual_val = (st->manual_req > st->manual_done) ? st->manual_req : 0;
	if(seq > st->claimed_seq)
		{ st->claimed_seq = seq; }
	if(st->manual_req > st->manual_claimed)
		{ st->manual_claimed = st->manual_req; }
	if(is_ipchange && st->has_ipchange_meta)
	{
		if(out_has_meta)
			{ *out_has_meta = true; }
		if(out_has_adopt)
			{ *out_has_adopt = (st->has_adopt_ip != 0); }
		if(out_adopt)
			{ *out_adopt = st->adopt; }
		st->has_adopt_ip = 0;
		st->has_ipchange_meta = 0;
	}
	if(claimed_seq)
		{ *claimed_seq = seq; }
	if(claimed_ipchange)
		{ *claimed_ipchange = is_ipchange; }
	if(claimed_manual)
		{ *claimed_manual = manual_val; }
	return true;
}

bool gbox_reconnect_claim(struct gbox_reconnect_state *st, uint32_t *claimed_seq, bool *claimed_ipchange)
{
	return gbox_reconnect_claim_ex(st, claimed_seq, claimed_ipchange, NULL, NULL, NULL, NULL);
}

bool gbox_reader_cfg_matches(const char *dev_a, int32_t port_a, bool ipv4force_a, const char *dev_b, int32_t port_b, bool ipv4force_b)
{
	if(!dev_a || !dev_b)
		{ return false; }
	return (strcmp(dev_a, dev_b) == 0 && port_a == port_b && ipv4force_a == ipv4force_b);
}

bool gbox_keepalive_can_send(bool proxy_alive, bool reader_enabled, bool peer_online, const char *cur_device, int32_t cur_port, bool cur_ipv4force, const char *orig_device, int32_t orig_port, bool orig_ipv4force)
{
	if(!proxy_alive || !reader_enabled || !peer_online)
		{ return false; }
	return gbox_reader_cfg_matches(cur_device, cur_port, cur_ipv4force, orig_device, orig_port, orig_ipv4force);
}

bool gbox_reconnect_can_apply_adopt(bool has_adopt, uint32_t cur_gen, const struct gbox_adopt_target *target, const char *cur_device, int32_t cur_port, bool cur_ipv4force)
{
	if(!has_adopt || !target || !cur_device)
		{ return false; }
	if(cur_gen != target->base_gen)
		{ return false; }
	return gbox_reader_cfg_matches(cur_device, cur_port, cur_ipv4force, target->device, target->port, target->ipv4force != 0);
}

void gbox_reconnect_complete_ex(struct gbox_reconnect_state *st, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual, bool update_throttle, time_t now)
{
	if(!st || !claimed_seq)
		{ return; }

	if(claimed_seq > st->done_seq)
		{ st->done_seq = claimed_seq; }
	if(claimed_manual > st->manual_done)
		{ st->manual_done = claimed_manual; }
	if(claimed_ipchange)
	{
		if(update_throttle)
			{ st->last_ipchange_time = now; }
		if(st->ipchange_seq <= claimed_seq)
		{
			st->ipchange_seq = 0;
			st->has_adopt_ip = 0;
			st->has_ipchange_meta = 0;
		}
	}
}

void gbox_reconnect_complete(struct gbox_reconnect_state *st, uint32_t claimed_seq, bool claimed_ipchange, time_t now)
{
	uint32_t manual_val = (st && st->manual_claimed > st->manual_done) ? st->manual_claimed : 0;
	gbox_reconnect_complete_ex(st, claimed_seq, claimed_ipchange, manual_val, true, now);
}

bool gbox_reconnect_abort_if_stopped(struct s_client *cl, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual)
{
	if(!cl || !cl->gbox)
		{ return true; }
	if(!cl->kill && cl->reader)
		{ return false; }
	if(claimed_seq)
	{
		struct gbox_peer *peer = cl->gbox;
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, false, 0);
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	}
	return true;
}

bool gbox_reconnect_finish_if_cfg_changed(struct s_client *cl, const struct s_reader *rdr, const char *orig_device, int32_t orig_port, bool orig_ipv4force, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual)
{
	if(!cl || !cl->gbox || !rdr || !orig_device)
		{ return true; }
#ifdef IPV6SUPPORT
	bool cur_ipv4force = (rdr->ipv4force != 0);
#else
	bool cur_ipv4force = false;
#endif
	if(gbox_reader_cfg_matches(rdr->device, rdr->r_port, cur_ipv4force, orig_device, orig_port, orig_ipv4force))
		{ return false; }

	if(claimed_seq)
	{
		struct gbox_peer *peer = cl->gbox;
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, false, 0);
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	}
	return true;
}

bool gbox_reconnect_finish_if_gen_changed(struct s_client *cl, bool gen_unchanged, bool *ipchange_valid, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual)
{
	if(gen_unchanged)
		{ return false; }

	if(ipchange_valid)
		{ *ipchange_valid = false; }

	if(claimed_ipchange && !claimed_manual)
	{
		if(cl && cl->gbox && claimed_seq)
		{
			struct gbox_peer *peer = cl->gbox;
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, false, 0);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		}
		return true;
	}
	return false;
}

void gbox_ipv6_fb_record(uint8_t *fb_mask, uint32_t *fb_gen, uint8_t fb_bit, uint32_t failed_gen)
{
	if(!fb_mask || !fb_gen || !fb_bit)
		{ return; }
	if(*fb_mask && (int32_t)(failed_gen - *fb_gen) < 0)
		{ return; }
	if(!*fb_mask || failed_gen != *fb_gen)
	{
		*fb_mask = 0;
		*fb_gen = failed_gen;
	}
	*fb_mask |= fb_bit;
}

bool gbox_ipv6_fb_can_switch(bool cur_is_v4, uint32_t cur_gen, uint32_t failed_gen)
{
	return !cur_is_v4 && cur_gen == failed_gen;
}

#ifdef IPV6SUPPORT
static void gbox_note_ipv6_fallback(struct gbox_peer *peer, uint8_t fb_bit, uint32_t failed_gen)
{
	if(!peer || !fb_bit)
		{ return; }
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	gbox_ipv6_fb_record(&peer->ipv6_fallback_mask, &peer->ipv6_fallback_gen, fb_bit, failed_gen);
	if(peer->ipv6_fallback_mask)
		{ peer->pending_work |= GBOX_WORK_IPV6_FALLBACK; }
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
}

static uint8_t gbox_hello_stat_to_fb_bit(uint8_t hello_stat)
{
	if(hello_stat == GBOX_STAT_HELLOL)
		{ return GBOX_FB_HELLOL; }
	if(hello_stat == GBOX_STAT_HELLOR)
		{ return GBOX_FB_HELLOR; }
	return GBOX_FB_HELLOS;
}
#endif

static void gbox_dispatch_pending_work(uint16_t peer_id)
{
	if(peer_id == NO_GBOX_ID)
		{ return; }

	struct s_client *cl;
	cs_readlock(__func__, &clientlist_lock);
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->typ == 'p' && cl->gbox && cl->gbox_peer_id == peer_id && !cl->kill)
		{
			struct gbox_peer *peer = cl->gbox;
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			bool has_work = (peer->pending_work != 0);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			if(has_work)
				{ add_job(cl, ACTION_READER_GBOX_HELLO, NULL, 0); }
			break;
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
}

static bool gbox_schedule_peer_work(uint16_t peer_id, uint8_t work_bit)
{
	if(peer_id == NO_GBOX_ID || !work_bit)
		{ return false; }

	bool scheduled = false;
	struct s_client *cl;
	cs_readlock(__func__, &clientlist_lock);
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->typ == 'p' && cl->gbox && cl->gbox_peer_id == peer_id && !cl->kill)
		{
			struct gbox_peer *peer = cl->gbox;
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			peer->pending_work |= work_bit;
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			if(add_job(cl, ACTION_READER_GBOX_HELLO, NULL, 0))
				{ scheduled = true; }
			break;
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	return scheduled;
}

static void gbox_reconnect_peer_run(struct s_client *cl, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual, bool has_meta, bool has_adopt, const struct gbox_adopt_target *adopt)
{
	if(gbox_reconnect_abort_if_stopped(cl, claimed_seq, claimed_ipchange, claimed_manual))
		{ return; }

	struct gbox_peer *peer = cl->gbox;
	struct s_reader *rdr = cl->reader;

	if(!rdr->enable)
	{
		cs_writelock(__func__, &peer->lock);
		gbox_reinit_proxy(cl);
		cs_writeunlock(__func__, &peer->lock);
		if(claimed_seq)
		{
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, false, 0);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		}
		return;
	}

	char rdr_device[128];
	cs_strncpy(rdr_device, rdr->device, sizeof(rdr_device));
	int32_t rdr_port = rdr->r_port;
#ifdef IPV6SUPPORT
	bool rdr_ipv4force = (rdr->ipv4force != 0);
#else
	bool rdr_ipv4force = false;
#endif

	IN_ADDR_T prev_ip;
	uint8_t prefer_ipv4;
	uint32_t gen;
	bool ipchange_valid = claimed_ipchange;

	IN_ADDR_T adopted_ip = get_null_ip();
	struct SOCKADDR adopt_sa;
	socklen_t adopt_sa_len = 0;
	if(claimed_ipchange && has_meta && has_adopt && adopt)
	{
		adopted_ip = adopt->ip;
		if(IP_ISSET(adopted_ip) && rdr_port > 0 && rdr_port <= 65535)
			{ adopt_sa_len = cs_sockaddr(&adopt_sa, &adopted_ip, (uint16_t)rdr_port); }
	}

	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	if(claimed_ipchange && has_meta && adopt)
	{
		ipchange_valid = gbox_reconnect_can_apply_adopt(true, peer->addr_gen, adopt, rdr_device, rdr_port, rdr_ipv4force);
		if(ipchange_valid && has_adopt && IP_ISSET(adopted_ip))
		{
			IP_ASSIGN(cl->ip, adopted_ip);
			if(adopt_sa_len)
			{
				cl->udp_sa = adopt_sa;
				cl->udp_sa_len = adopt_sa_len;
			}
#ifdef IPV6SUPPORT
			if(!rdr_ipv4force)
				{ peer->prefer_ipv4 = adopt->is_v4 ? 1 : 0; }
#endif
			peer->dest_confirmed = 0;
			peer->unanswered_hellos = 0;
			peer->addr_gen++;
		}
	}
	IP_ASSIGN(prev_ip, cl->ip);
	prefer_ipv4 = peer->prefer_ipv4;
	gen = peer->addr_gen;
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

	if(claimed_ipchange && !ipchange_valid && !claimed_manual)
	{
		// Obsolete IP-change reconnect with no independently requested manual reconnect:
		// discard without resetting peer state or consuming the throttle window.
		if(claimed_seq)
		{
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, false, 0);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		}
		return;
	}

	IN_ADDR_T peer_ip = get_null_ip();
	struct SOCKADDR dst_sa;
	socklen_t dst_sa_len = 0;
	if(gbox_resolve_host_ip(rdr_device, rdr_ipv4force, prefer_ipv4, &prev_ip, &peer_ip, true) && IP_ISSET(peer_ip) &&
		rdr_port > 0 && rdr_port <= 65535)
	{
		dst_sa_len = cs_sockaddr(&dst_sa, &peer_ip, (uint16_t)rdr_port);
	}

	bool ipv6_fallback = false;
	uint32_t failed_gen = 0;
	uint8_t hello_stat = GBOX_STAT_HELLOL;

	cs_writelock(__func__, &peer->lock);
	if(cl->kill || cl->reader != rdr)
	{
		cs_writeunlock(__func__, &peer->lock);
		if(claimed_seq)
		{
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, false, 0);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		}
		return;
	}
	if(!rdr->enable)
	{
		gbox_reinit_proxy(cl);
		cs_writeunlock(__func__, &peer->lock);
		if(claimed_seq)
		{
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, false, 0);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		}
		return;
	}
	if(gbox_reconnect_finish_if_cfg_changed(cl, rdr, rdr_device, rdr_port, rdr_ipv4force, claimed_seq, claimed_ipchange, claimed_manual))
	{
		cs_writeunlock(__func__, &peer->lock);
		return;
	}

	bool gen_unchanged = false;
	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	gen_unchanged = (peer->addr_gen == gen);
	if(gen_unchanged && dst_sa_len)
	{
		IP_ASSIGN(cl->ip, peer_ip);
		cl->udp_sa = dst_sa;
		cl->udp_sa_len = dst_sa_len;
		peer->addr_gen++;
	}
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

	if(gbox_reconnect_finish_if_gen_changed(cl, gen_unchanged, &ipchange_valid, claimed_seq, claimed_ipchange, claimed_manual))
	{
		cs_writeunlock(__func__, &peer->lock);
		return;
	}

	gbox_reinit_proxy(cl);
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	peer->last_hello = time(NULL);
	bool has_user_account = (peer->my_user && peer->my_user->account);
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	hello_stat = has_user_account ? GBOX_STAT_HELLOS : GBOX_STAT_HELLOL;
	cs_log("reconnect %s  peer: %04X", username(cl), peer->gbox.id);
	ipv6_fallback = gbox_send_hello(cl, hello_stat, &failed_gen);
	cs_writeunlock(__func__, &peer->lock);

#ifdef IPV6SUPPORT
	if(ipv6_fallback)
		{ gbox_run_ipv6_fallback(cl, gbox_hello_stat_to_fb_bit(hello_stat), failed_gen); }
#else
	(void)ipv6_fallback;
	(void)failed_gen;
	(void)hello_stat;
#endif
	if(claimed_seq)
	{
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		gbox_reconnect_complete_ex(&peer->reconnect_state, claimed_seq, claimed_ipchange, claimed_manual, ipchange_valid, time(NULL));
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	}
	return;
}

static bool gbox_schedule_ipchange_reconnect(const struct s_client *expected_proxy, const struct gbox_peer *expected_peer, uint16_t gbox_id, bool adopt_ip, const IN_ADDR_T *new_ip, bool incoming_is_v4, const char *expected_device, int32_t expected_port, bool expected_ipv4force, uint32_t base_gen)
{
	if(!expected_proxy || !expected_peer || gbox_id == NO_GBOX_ID || !expected_device)
		{ return false; }

	bool scheduled = false;
	struct s_client *cl;
	cs_readlock(__func__, &clientlist_lock);
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl == expected_proxy && cl->gbox == expected_peer && cl->typ == 'p' &&
			cl->gbox_peer_id == gbox_id && !cl->kill && cl->reader)
		{
			struct gbox_peer *peer = cl->gbox;
#ifdef IPV6SUPPORT
			bool cur_ipv4force = (cl->reader->ipv4force != 0);
#else
			bool cur_ipv4force = false;
#endif
			if(!gbox_reader_cfg_matches(cl->reader->device, cl->reader->r_port, cur_ipv4force,
				expected_device, expected_port, expected_ipv4force))
				{ break; }

			struct gbox_adopt_target target;
			memset(&target, 0, sizeof(target));
			target.base_gen = base_gen;
			target.port = expected_port;
			target.is_v4 = incoming_is_v4 ? 1 : 0;
			target.ipv4force = expected_ipv4force ? 1 : 0;
			cs_strncpy(target.device, expected_device, sizeof(target.device));
			if(adopt_ip && new_ip)
			{
				IN_ADDR_T tmp_ip = *new_ip;
				IP_ASSIGN(target.ip, tmp_ip);
			}

			uint32_t seq = 0;
			bool reserved = false;
			// Lock order: clientlist_lock -> gbox_peer_addr_lock -> local_gbox_init_lock.
			SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
			if(peer->addr_gen == base_gen)
			{
				SAFE_MUTEX_LOCK(&local_gbox_init_lock);
				reserved = gbox_reconnect_try_reserve_adopt(&peer->reconnect_state, time(NULL),
					adopt_ip && new_ip, &target, &seq);
				SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			}
			SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
			if(!reserved)
				{ break; }

			if(add_job(cl, ACTION_READER_GBOX_HELLO, NULL, 0))
			{
				scheduled = true;
			}
			else
			{
				SAFE_MUTEX_LOCK(&local_gbox_init_lock);
				gbox_reconnect_cancel(&peer->reconnect_state, seq, true);
				SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			}
			break;
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	return scheduled;
}

void restart_gbox_peer(char *rdrlabel, uint8_t allrdr, uint16_t gbox_id)
{
	struct s_client *cl;

	cs_readlock(__func__, &clientlist_lock);
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->gbox && cl->typ == 'p' && cl->gbox_peer_id != NO_GBOX_ID && !cl->kill &&
			((rdrlabel && cl->reader && !strcmp(rdrlabel, cl->reader->label)) ||
			allrdr || (gbox_id && cl->gbox_peer_id == gbox_id)))
		{
			struct gbox_peer *peer = cl->gbox;
			uint32_t seq = 0;
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			bool reserved = gbox_reconnect_try_reserve(&peer->reconnect_state, false, time(NULL), &seq);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			if(reserved && !add_job(cl, ACTION_READER_GBOX_HELLO, NULL, 0))
			{
				SAFE_MUTEX_LOCK(&local_gbox_init_lock);
				gbox_reconnect_cancel(&peer->reconnect_state, seq, false);
				SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			}
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
}

static void *gbox_server(struct s_client *cli, uint8_t *UNUSED(b), int32_t l)
{
	if(l > 0)
	{
		cs_log("gbox_server %s/%d", cli->reader->label, cli->port);
		//gbox_check_header_recvd(cli, NULL, b, l);
	}
	return NULL;
}

char *gbox_username(struct s_client *client)
{
	if(!client)
	{
		return "anonymous";
	}

	if(client->reader)
	{
		if(client->reader->r_usr[0])
		{
			return client->reader->r_usr;
		}
	}
	return "anonymous";
}

static int8_t gbox_disconnect_double_peers(struct s_client *cli)
{
	struct s_client *cl;
	cs_writelock(__func__, &clientlist_lock);

	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->typ == 'c' && cl->gbox_peer_id == cli->gbox_peer_id && cl != cli)
		{
			cl->reader = NULL;
			cl->gbox = NULL;
			cs_log_dbg(D_READER, "disconnected double client %s - %s", username(cl), cs_inet_ntoa(cli->ip));
			//cs_log("disconnected double client %s - %s",username(cl), cs_inet_ntoa(cli->ip));
			cs_disconnect_client(cl);
		}
	}
	cs_writeunlock(__func__, &clientlist_lock);
	return 0;
}

static int8_t gbox_auth_client(struct s_client *cli, uint32_t gbox_password)
{
	if(!cli) { return -1; }

	uint16_t gbox_id = gbox_convert_password_to_id(gbox_password);
	struct s_client *cl = get_gbox_proxy(gbox_id);

	if(cl && cl->typ == 'p' && cl->gbox && cl->reader)
	{
		struct gbox_peer *peer = cl->gbox;
		struct s_auth *account = get_account_by_name(gbox_username(cl));

		if ((peer->gbox.password == gbox_password) && account)
		{
			cli->crypted = 1; // display as crypted
			cli->gbox = cl->gbox; // point to the same gbox as proxy
			cli->reader = cl->reader; // point to the same reader as proxy
			cli->gbox_peer_id = cl->gbox_peer_id; // signal authenticated
			gbox_disconnect_double_peers(cli);
			cs_auth_client(cli, account, NULL);
			cli->account = account;
			cli->grp = account->grp;
			cli->lastecm = time(NULL);
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			peer->my_user = cli;
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			return 0;
		}
	}
	return -1;
}

static void gbox_server_init(struct s_client *cl)
{
	cs_writelock(__func__, &clientlist_lock);
	if(!cl->init_done)
	{
		if(IP_ISSET(cl->ip))
		{
			cs_log("new connection from %s", cs_inet_ntoa(cl->ip));
		}
		// We cannot authenticate here, because we don't know gbox pw
		cl->gbox_peer_id = NO_GBOX_ID;
		cl->init_done = 1;
		cl->last = time((time_t *)0);
		start_gbx_ticker();
	}
	cs_writeunlock(__func__, &clientlist_lock);
	return;
}

static uint16_t gbox_decode_cmd(uint8_t *buf)
{
	return buf[0] << 8 | buf[1];
}

int8_t gbox_message_header(uint8_t *buf, uint16_t cmd, uint32_t peer_password, uint32_t local_password)
{
	if (!buf) { return -1; }
	i2b_buf(2, cmd, buf);
	i2b_buf(4, peer_password, buf + 2);
	if (cmd == MSG_CW) { return 0; }
	i2b_buf(4, local_password, buf + 6);
	return 0;
}

static int16_t gbox_validate_hello_cards(const uint8_t *ptr, const uint8_t *len)
{
	if(!ptr || !len || ptr > len)
		{ return -1; }

	int32_t total_cards = 0;
	const uint8_t *scan = ptr;
	while(scan < len)
	{
		if(len - scan < 5)
			{ return -1; }

		uint8_t card_count = scan[4];
		ptrdiff_t block_len = 5 + (ptrdiff_t)card_count * 4;
		if(len - scan < block_len)
			{ return -1; }

		total_cards += card_count;
		if(total_cards > INT16_MAX)
			{ return -1; }

		scan += block_len;
	}
	return (int16_t)total_cards;
}

// returns number of cards in a hello packet or -1 in case of error
int16_t read_cards_from_hello(uint8_t *ptr, uint8_t *len, CAIDTAB *ctab, uint8_t maxdist, struct gbox_peer *peer)
{
	if(!ctab)
		{ return -1; }

	int16_t ncards_in_msg = gbox_validate_hello_cards(ptr, len);
	if(ncards_in_msg < 0)
		{ return -1; }

	while(ptr < len)
	{
		uint32_t caprovid = ((uint32_t)ptr[0] << 24) | ((uint32_t)ptr[1] << 16) | ((uint32_t)ptr[2] << 8) | ptr[3];
		uint8_t card_count = ptr[4];

		//caid check
		if(chk_ctab(gbox_get_caid(caprovid), ctab))
		{
			uint8_t *block_end = ptr + 5 + (ptrdiff_t)card_count * 4;
			ptr += 5;

			// for all cards of current caid/provid,
			while(ptr < block_end)
			{
				if((ptr[1] & 0xf) <= maxdist)
				{
					gbox_add_card(((uint16_t)ptr[2] << 8) | ptr[3], caprovid, ptr[0], ptr[1] >> 4, ptr[1] & 0xf, GBOX_CARD_TYPE_GBOX, peer);
				}
				ptr += 4; // next card
			} // end while cards for provider
		}
		else
		{
			ptr += 5 + (ptrdiff_t)card_count * 4; // skip cards because caid
		}
	} // end while < len
	return ncards_in_msg;
}

// returns 1 if checkcode changed / 0 if not
static uint8_t gbox_checkcode_recvd(struct s_client *cli, uint8_t *checkcode, uint8_t updcrc)
{
	struct gbox_peer *peer = cli->gbox;
	if(memcmp(peer->checkcode, checkcode, 7))
	{
		if (updcrc)
			{
				cs_log_dump_dbg(D_READER, peer->checkcode, 7, "-> old checkcode from %04X %s:", peer->gbox.id, cli->reader->label);
				cs_log_dump_dbg(D_READER, checkcode, 7, "-> new checkcode from %04X %s:", peer->gbox.id, cli->reader->label);
				memcpy(peer->checkcode, checkcode, 7);
			}
		return 1;
	}
	return 0;
}

static void disable_remm(struct s_client *cli)
{
	if (cli->reader->blockemm & 0x80) // if remm marker bit set
	{
		struct gbox_peer *peer = cli->gbox;
		cs_log("-> Disable REMM Req for %04X %s %s", peer->gbox.id, cli->reader->label, cli->reader->device);
		cli->reader->gbox_remm_peer = 0;
		cli->reader->blockemm = 15;
		write_msg_info(cli, MSGID_REMM, 0, 0);
	}
	return;
}

static void gbox_revd_goodnight(struct s_client *cli)
{
	cs_log("-> Good Night received from %s %s", cli->reader->label, cli->reader->device);
	disable_remm(cli);
	write_msg_info(cli, MSGID_GOODNIGHT, 0, 0);
	gbox_reinit_proxy(cli);
	gbox_write_share_cards_info();
	gbox_update_my_checkcode();
	//gbox_send_peer_crd_update();
	cli->last = time((time_t *)0);
	return;
}

static void gbox_send_my_checkcode(struct s_client *cli)
{
	struct gbox_peer *peer = cli->gbox;
	uint8_t outbuf[20];
	uint32_t failed_gen = 0;
	gbox_message_header(outbuf, MSG_CHECKCODE, peer->gbox.password, local_gbox.password);
	memcpy(outbuf + 10, gbox_get_my_checkcode(), 7);
	int8_t rc = gbox_send_ex(cli, outbuf, 17, false, &failed_gen);
#ifdef IPV6SUPPORT
	if(rc == -2)
		{ gbox_note_ipv6_fallback(peer, GBOX_FB_CHECKCODE, failed_gen); }
#else
	(void)rc;
	(void)failed_gen;
#endif
	cs_log_dump_dbg(D_READER, gbox_get_my_checkcode(), 7, "<- my checkcode to %s:", cli->reader->label);
	IN_ADDR_T cli_ip = gbox_get_peer_ip(cli);
		if (cfg.log_hello)
			{ cs_log("<- HelloC my checkcode to %s (%s:%d)", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port);}
		else
			{ cs_log_dbg(D_READER,"<- HelloC my checkcode to %s (%s:%d)", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port);}
	return;
}

int32_t gbox_cmd_hello_rcvd(struct s_client *cli, uint8_t *data, int32_t n)
{
	if (!cli || !cli->gbox || !cli->reader || !data || n < 12 || n > RECEIVE_BUFFER_SIZE) { return -1; }

	struct gbox_peer *peer = cli->gbox;
	int16_t cards_number = 0;
	int32_t payload_len = n;
	// Both MSG_HELLO (LZO-compressed) and MSG_HELLO1 (uncompressed) use the 12-byte
	// header [cmd:2][my_pw:4][peer_pw:4][hello_stat:1][packet_seq_flags:1].
	const int32_t header_len = 12;
	int32_t hostname_len = 0;
	int32_t footer_len = 0;
	uint8_t *ptr = NULL;
	uint8_t *cards_end = NULL;
	uint8_t diffcheck = 0;
	uint8_t is_helloL = 0;

	if(!(gbox_decode_cmd(data) == MSG_HELLO1))
	{
		if(gbox_decompress(data, &payload_len, RECEIVE_BUFFER_SIZE) < 0)
			{ return -1; }
		cs_log_dump_dbg(D_READER, data, payload_len, "-> data decompressed (%d bytes):", payload_len);
	}
	else
	{
		cs_log_dump_dbg(D_READER, data, payload_len, "decrypted data (%d bytes):", payload_len);
	}
	ptr = data + header_len;

	if ((data[11] & 0xf) != peer->next_hello) // out of sync hellos
	{
		cs_log("-> out of sync hello from %s %s, expected: %02X, received: %02X",
				username(cli), cli->reader->device, peer->next_hello, data[11] & 0xf);

		peer->next_hello = 0;
		uint32_t failed_gen = 0;
		bool fb = gbox_send_hello(cli, GBOX_STAT_HELLOL, &failed_gen);
#ifdef IPV6SUPPORT
		if(fb)
			{ gbox_note_ipv6_fallback(peer, GBOX_FB_HELLOL, failed_gen); }
#else
		(void)fb;
		(void)failed_gen;
#endif
		return 0;
	}

	if (!(data[11] & 0xf)) // is first packet
	{
		// Footer layout: 7-byte checkcode + minor_version + cpu_api + hostname + 1-byte hostname_len.
		if(payload_len < header_len + 10)
		{
			cs_log_dbg(D_READER, "-> truncated hello first packet from %s %s (len=%d)",
				username(cli), cli->reader->device, payload_len);
			return -1;
		}
		hostname_len = data[payload_len - 1];
		footer_len = hostname_len + 2 + 7 + 1;
		if(footer_len > payload_len - header_len)
		{
			cs_log_dbg(D_READER, "-> invalid hello hostname length %d from %s %s (payload_len=%d)",
				hostname_len, username(cli), cli->reader->device, payload_len);
			return -1;
		}
	}

	cards_end = data + payload_len - footer_len;
	if(gbox_validate_hello_cards(ptr, cards_end) < 0)
	{
		// Tolerate a single trailing byte on non-first packets from legacy peers when valid card blocks precede it.
		if((data[11] & 0xf) != 0 && cards_end - ptr > 1 && gbox_validate_hello_cards(ptr, cards_end - 1) >= 0)
		{
			cards_end--;
		}
		else
		{
			cs_log_dbg(D_READER, "-> malformed hello card list from %s %s (payload_len=%d, footer_len=%d)",
				username(cli), cli->reader->device, payload_len, footer_len);
			return -1;
		}
	}

	if (!(data[11] & 0xf)) // is first packet
	{
		uint8_t *footer = cards_end;
		uint8_t *hostname_ptr = footer + 9;
		bool hostname_diff = !peer->hostname ||
			(int32_t)cs_strlen((char *)peer->hostname) != hostname_len ||
			(hostname_len > 0 && memcmp(peer->hostname, hostname_ptr, hostname_len) != 0);

		gbox_delete_cards(GBOX_DELETE_FROM_PEER, peer->gbox.id);

		if(peer->hostname && hostname_diff)
		{
			cs_log("WARNING - Received Hello from Peer %04X - hostname in cfg is different to received hostname", peer->gbox.id);
		}

		if(hostname_diff)
		{
			NULLFREE(peer->hostname);
			if(!cs_malloc(&peer->hostname, hostname_len + 1))
			{
				return -1;
			}
			if(hostname_len > 0)
			{
				memcpy(peer->hostname, hostname_ptr, hostname_len);
			}
			peer->hostname[hostname_len] = '\0';
		}

		diffcheck = gbox_checkcode_recvd(cli, footer, 1);
		if(diffcheck)
		{
			peer->crd_crc_change = 1;
			cs_log_dbg(D_READER,"-> first packet of hello from %04X - diffcheck=1 -> peer-card changed", peer->gbox.id);
		}
		peer->gbox.minor_version = footer[7];
		peer->gbox.cpu_api = footer[8];
		peer->total_cards = 0;
	}

	// read cards from hello
	cards_number = read_cards_from_hello(ptr, cards_end, &cli->reader->ctab, cli->reader->gbox_maxdist, peer);

	if (cards_number < 0)
		{ return -1; }
	else
		{
			peer->total_cards += cards_number;
			cs_log_dbg(D_READER,"-> Hello packet no. %d received - %d unfiltered card(s) - from %s %s", (data[11] & 0xF) + 1, cards_number, username(cli), cli->reader->device);
		}

	if(peer->crd_crc_change && cards_number)
		{ gbox_update_my_checkcode(); }

	if(data[11] & 0x80) // last packet
	{
		uint8_t tmpbuf[8];
		memset(&tmpbuf[0], 0xff, 7);

		if(data[10] == 0x01 && payload_len >= 19 && !memcmp(data + 12, tmpbuf, 7)) // good night message
		{
			gbox_revd_goodnight(cli);
		}
		else // last packet of Hello
		{
			IN_ADDR_T cli_ip = gbox_get_peer_ip(cli);
			peer->filtered_cards = gbox_count_peer_cards(peer->gbox.id);

			if(!data[10])
			{
				memset(&tmpbuf[0], 0, 7);
				if(data[11] == 0x80 && payload_len >= 19 && !memcmp(data + 12, tmpbuf, 7)) //is HelloL rev < 3.0
				{
					gbox_peer_online(peer, GBOX_PEER_ONLINE);
					if(cfg.log_hello)
						{ cs_log("-> HelloL from %s (%s:%d) v2.%02X", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version);}
					else
						{ cs_log_dbg(D_READER,"-> HelloL from %s (%s:%d) v2.%02X", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version);}
				}
				else
				{
					if(peer->crd_crc_change)
						{
							peer->crd_crc_change = 0;
							cs_log_dbg(D_READER,"-> last packet of HelloS from %04X, peer-card changed -> write shared cards.info", peer->gbox.id);
							if(peer->filtered_cards)
								{
									gbox_write_share_cards_info();
								}
							if(!peer->online)
								{
									is_helloL = 1;
									gbox_peer_online(peer, GBOX_PEER_ONLINE);
									if(cfg.log_hello)
										{ cs_log("-> HelloL from %s (%s:%d) v2.%02X with %d cards", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version, peer->filtered_cards); }
									else
										{cs_log_dbg(D_READER,"-> HelloL from %s (%s:%d) v2.%02X with %d cards", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version, peer->filtered_cards); }
								}
						}
					if(!is_helloL)
						{
							if(cfg.log_hello)
								{ cs_log("-> HelloS from %s (%s:%d) v2.%02X with %d cards", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version, peer->filtered_cards); }
							else
								{ cs_log_dbg(D_READER,"-> HelloS in %d packets from %s (%s:%d) v2.%02X with %d cards filtered to %d cards", (data[0x0B] & 0x0f)+1, cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version, peer->total_cards, peer->filtered_cards); }
						}
				}
				cli->last = time((time_t *)0);
				uint32_t failed_gen = 0;
				bool fb = gbox_send_hello(cli, GBOX_STAT_HELLOR, &failed_gen);
#ifdef IPV6SUPPORT
				if(fb)
					{ gbox_note_ipv6_fallback(peer, GBOX_FB_HELLOR, failed_gen); }
#else
				(void)fb;
				(void)failed_gen;
#endif
			}
			else
			{
				SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
				peer->dest_confirmed = 1;
				peer->unanswered_hellos = 0;
				SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
				if(peer->crd_crc_change)
					{
						peer->crd_crc_change = 0;
						cs_log_dbg(D_READER,"-> last packet of HelloR from %04X, peer-card changed -> write shared cards.info", peer->gbox.id);
						if(peer->filtered_cards)
							{
								gbox_write_share_cards_info();
							}
						if(!peer->online)
							{
								gbox_peer_online(peer, GBOX_PEER_ONLINE);
							}
					}
			cli->last = time((time_t *)0);

				if (cfg.log_hello)
					{ cs_log("-> HelloR from %s (%s:%d) v2.%02X with %d cards", cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version, peer->filtered_cards); }
				else
					{ cs_log_dbg(D_READER,"-> HelloR in %d packets from %s (%s:%d) v2.%02X with %d cards filtered to %d cards", (data[0x0B] & 0x0f)+1, cli->reader->label, cs_inet_ntoa(cli_ip), cli->reader->r_port, peer->gbox.minor_version, peer->total_cards, peer->filtered_cards);}
//				cs_sleepms(1000); //add some delay like gbox.net?
				gbox_send_my_checkcode(cli);
			}

			if(!peer->online)
			{
				gbox_peer_online(peer, GBOX_PEER_ONLINE);
				uint32_t failed_gen = 0;
				bool fb = gbox_send_hello(cli, GBOX_STAT_HELLOS, &failed_gen);
#ifdef IPV6SUPPORT
				if(fb)
					{ gbox_note_ipv6_fallback(peer, GBOX_FB_HELLOS, failed_gen); }
#else
				(void)fb;
				(void)failed_gen;
#endif
			}

			cli->reader->tcp_connected = CARD_INSERTED;

			if(!peer->filtered_cards)
			{
				cli->reader->card_status = NO_CARD;
			}
			else
			{
				cli->reader->card_status = CARD_INSERTED;
			}
		}
			peer->crd_crc_change = 0;
			peer->next_hello = 0;
			cli->last = time((time_t *)0);
	}
	else
	{
		peer->next_hello++;
	}

	return 0;
}

uint8_t get_peer_onl_status(uint16_t peer_id)
{
	cs_readlock(__func__, &clientlist_lock);
	struct s_client *cl;
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->gbox && cl->typ == 'p')
		{
			struct gbox_peer *peer = cl->gbox;
			if((peer->gbox.id == peer_id) && peer->online)
			{
				cs_readunlock(__func__, &clientlist_lock);
				return 1;
			}
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	return 0;
}

static int8_t is_blocked_peer(uint16_t peer_id)
{
	int i;
	if (cfg.gbox_block_ecm_num > 0)
	{
		for (i = 0; i < cfg.gbox_block_ecm_num; i++)
		{
			if (cfg.gbox_block_ecm[i] == peer_id)
			{
				return 1;
			}
		}
	}
	return 0;
}

int8_t check_peer_ignored(uint16_t peer_id)
{
	int i;
	if (cfg.gbox_ignored_peer_num > 0)
	{
		for (i = 0; i < cfg.gbox_ignored_peer_num; i++)
		{
			if (cfg.gbox_ignored_peer[i] == peer_id)
			{
				return 1;
			}
		}
	}
	return 0;
}

// Returns -1 while a configured reader is initializing, 0 for an unknown
// password, and 1 once the matching reader and its initial cards are ready.
static int8_t validate_peerpass(uint32_t rcvd_peer_pw)
{
	struct s_client *cli;
	int8_t valid = 0;
	cs_readlock(__func__, &clientlist_lock);
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);

	for(cli = first_client; cli; cli = cli->next)
	{
		if(cli->reader && cli->reader->typ == R_GBOX && cli->reader->client == cli)
		{
			struct s_reader *rdr = cli->reader;

			if (rcvd_peer_pw == a2i(rdr->r_pwd, 4))
			{
				struct gbox_peer *peer = cli->gbox;
				valid = peer && peer->initialized ? 1 : -1;
				break;
			} // valid peerpass
		}
	}
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	cs_readunlock(__func__, &clientlist_lock);
	return valid;
}

static int8_t gbox_incoming_ecm(struct s_client *cli, uint8_t *data, int32_t n)
{
	if(!cli || !cli->gbox || !data || !cli->reader) { return -1; }

	struct gbox_peer *peer;
	struct s_client *cl;
	uint8_t diffcheck = 0;

	peer = cli->gbox;
	if(!peer)
	{
		return -1;
	}
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	cl = peer->my_user;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	if(!cl)
	{
		return -1;
	}

	if(n < 21)
	{
		return -1;
	}

	int32_t sct_len = ((data[19] & 0x0f) << 8) | data[20];
	int32_t ecmlen = sct_len + 3;

	// No ECMs with length < MIN_LENGTH expected
	if(sct_len < MIN_ECM_LENGTH || ecmlen > MAX_ECM_SIZE)
	{
		return -1;
	}

	int32_t dist = data[n - 15];

	// GBOX_MAX_HOPS not violated
	if(dist + 1 > GBOX_MAXHOPS)
	{
		cs_log("-> incoming ECM distance: %d > max ECM distance: %d", dist + 1, GBOX_MAXHOPS);
		return -1;
	}

	// ECM must not take more hops than allowed by gbox_reshare
	if(dist + 1 > cli->reader->gbox_reshare)
	{
		cs_log("-> incoming ECM dist: %d more than allowed from specified gbox_reshare: %d", dist + 1, cli->reader->gbox_reshare);
		return -1;
	}

	// Validate ECM, 10-byte metadata, card entries (at least 1), routing bytes, distance, and 14-byte checkcodes
	int32_t card_bytes = (data[16] ? data[16] : 1) * 3;
	if(18 + ecmlen + 10 + card_bytes + dist + 15 > n)
	{
		return -1;
	}

	// Check for blocked peers
	uint16_t requesting_peer = b2i(2, data + 18 + ecmlen);

	if (is_blocked_peer(requesting_peer))
	{
		handle_attack(cli, GBOX_ATTACK_ECM_BLOCKED, requesting_peer);
		cs_log("ECM from peer %04X blocked by config", requesting_peer);
		return -1;
	}

	ECM_REQUEST *er;
	if(!(er = get_ecmtask()))
	{
		return -1;
	}

	struct gbox_ecm_request_ext *ere;
	if(!cs_malloc(&ere, sizeof(struct gbox_ecm_request_ext)))
	{
		NULLFREE(er);
		return -1;
	}

	uint8_t *ecm = data + 18; // offset of ECM in gbx message

	er->src_data = ere;
	gbox_init_ecm_request_ext(ere);

	if(peer->ecm_idx == 100)
	{
		peer->ecm_idx = 0;
	}

	er->idx = peer->ecm_idx++;
	er->ecmlen = ecmlen;

	er->pid = b2i(2, data + 10);
	er->srvid = b2i(2, data + 12);

	if(ecm[er->ecmlen + 5] == 0x05)
	{
		er->caid = (ecm[er->ecmlen + 5] << 8);
	}
	else
	{
		er->caid = b2i(2, ecm + er->ecmlen + 5);
	}

	memcpy(er->ecm, data + 18, er->ecmlen);

	er->gbox_ecm_src_peer = b2i(2, ecm + er->ecmlen); //boxid which ORIGINALLY broadcasted the ECM
	ere->gbox_version = ecm[er->ecmlen + 2];
	ere->gbox_rev = ecm[er->ecmlen + 3];
	ere->gbox_type = ecm[er->ecmlen + 4];
	uint32_t caprovid = b2i(4, ecm + er->ecmlen + 5);
	er->gbox_cw_src_peer = b2i(2, ecm + er->ecmlen + 10); //boxid to send ECM to (cw source peer)
	ere->gbox_slot = ecm[er->ecmlen + 12];
	diffcheck = gbox_checkcode_recvd(cl, data + n - 14, 0);
	er->gbox_crc = gbox_get_checksum(&er->ecm[0], er->ecmlen);
	er->gbox_ecm_dist = data[n - 15] + 1;

	memcpy(&ere->gbox_routing_info[0], &data[n - 15 - er->gbox_ecm_dist + 1], er->gbox_ecm_dist - 1);

	er->caid = gbox_get_caid(caprovid);
	er->prid = gbox_get_provid(caprovid);

	peer->gbox_rev = ecm[er->ecmlen + 3];

	cs_log_dbg(D_READER,"-> ECM (->%d) - ecm-requesting-peer: %04X - cw_src_peer: %04X caid: %04X sid: %04X from_peer: %04X rev: %01X.%01X (%s:%d)",
			er->gbox_ecm_dist, er->gbox_ecm_src_peer, er->gbox_cw_src_peer, er->caid, er->srvid, peer->gbox.id, peer->gbox_rev >> 4,
			peer->gbox_rev & 0xf, peer->hostname, cli->port);

	get_cw(cl, er);

	// checkcode did not match gbox->peer checkcode
	if(diffcheck)
	{
		cs_log_dbg(D_READER,"checkcode in ECM CHANGED - Peer %04X ", peer->gbox.id);
		uint32_t failed_gen = 0;
		bool fb = gbox_send_hello(cli, GBOX_STAT_HELLOS, &failed_gen); //peer will send back HelloR with cards, new checkcode etc
#ifdef IPV6SUPPORT
		if(fb)
			{ gbox_note_ipv6_fallback(peer, GBOX_FB_HELLOS, failed_gen); }
#else
		(void)fb;
		(void)failed_gen;
#endif
	}
	return 0;
}

static uint32_t gbox_get_pending_time(ECM_REQUEST *er, uint16_t peer_id, uint8_t slot)
{
	if(!er)
	{
		return 0;
	}

	uint32_t ret_time = 0;
	struct gbox_card_pending *pending = NULL;
	LL_LOCKITER *li = ll_li_create(er->gbox_cards_pending, 0);

	while((pending = ll_li_next(li)))
	{
		if ((pending->id.peer == peer_id) && (pending->id.slot == slot))
		{
			ret_time = pending->pending_time;
			er->gbox_cw_src_peer = peer_id;
			break;
		}
	}
	ll_li_destroy(li);
	return ret_time;
}

static int32_t gbox_chk_recvd_dcw(struct s_client *cli, uint8_t *dcw, int32_t *rc, uint8_t *data, int32_t n)
{
	if(!cli || gbox_decode_cmd(data) != MSG_CW || n < 44)
	{
		return -1;
	}

	int i;
	uint16_t id_card = 0;
	struct s_client *proxy;

	if(cli->typ != 'p')
	{
		proxy = get_gbox_proxy(cli->gbox_peer_id);
	}
	else
	{
		proxy = cli;
	}

	if (!proxy || !proxy->reader)
	{
		cs_log("error, gbox_chk_recvd_dcw, proxy not found");
		gbox_send_goodbye(cli);
		return -1;
	}

	proxy->last = time((time_t *)0);
	*rc = 1;
	memcpy(dcw, data + 14, 16);
	uint32_t crc = b2i(4, data + 30);
	char tmp[33];
	cs_log_dbg(D_READER,"-> CW (->%d) received cw: %s from CW-source-peer=%04X, caid=%04X, slot= %d, ecm_pid=%04X, sid=%04X, crc=%08X, cw-src-type=%d, cw-dist=%d, hw-type=%d, rev=%01X.%01X, chid=%04X", data[42] & 0x0f,
			cs_hexdump(0, dcw, 16, tmp, sizeof(tmp)), data[10] << 8 | data[11], data[34] << 8 | data[35], data[36], data[6] << 8 | data[7],
			data[8] << 8 | data[9], crc, data[41], data[42] & 0x0f, data[42] >> 4, data[43] >> 4,
			data[43] & 0x0f, data[37] << 8 | data[38]);

	struct timeb t_now;
	cs_ftime(&t_now);
	int64_t cw_time = GBOX_DEFAULT_CW_TIME;

	for(i = 0; i < cfg.max_pending; i++)
	{
		if(proxy->ecmtask[i].gbox_crc == crc)
		{
			id_card = b2i(2, data + 10);
			cw_time = comp_timeb(&t_now, &proxy->ecmtask[i].tps) - gbox_get_pending_time(&proxy->ecmtask[i], id_card, data[36]);
			gbox_add_good_sid(id_card, proxy->ecmtask[i].caid, data[36], proxy->ecmtask[i].srvid, cw_time);
			gbox_remove_all_bad_sids(&proxy->ecmtask[i], proxy->ecmtask[i].srvid);

			if(proxy->ecmtask[i].gbox_ecm_status == GBOX_ECM_NEW_REQ || proxy->ecmtask[i].gbox_ecm_status == GBOX_ECM_ANSWERED)
			{
				return -1;
			}

			proxy->ecmtask[i].gbox_ecm_status = GBOX_ECM_ANSWERED;
			proxy->ecmtask[i].gbox_cw_src_peer = id_card;
			proxy->reader->currenthops = gbox_get_crd_dist_lev(id_card) & 0xf;
			proxy->reader->gbox_cw_src_peer = id_card;
			proxy->reader->gbox_crd_slot_lev = (data[36] << 4) | ((gbox_get_crd_dist_lev(id_card) >> 4) & 0xf);
			*rc = 1;
			return proxy->ecmtask[i].idx;
		}
	}

	// late answers from other peers,timing not possible
	gbox_add_good_sid(id_card, data[34] << 8 | data[35], data[36], data[8] << 8 | data[9], GBOX_DEFAULT_CW_TIME);
	cs_log_dbg(D_READER, "no task found for crc=%08x", crc);

	return -1;
}

static int8_t gbox_received_dcw(struct s_client *cli, uint8_t *data, int32_t n)
{
	int32_t rc = 0, i = 0, idx = 0;
	uint8_t dcw[16];

	idx = gbox_chk_recvd_dcw(cli, dcw, &rc, data, n);

	if(idx < 0) // no dcw received
	{
		return -1;
	}

	if(!idx)
	{
		idx = cli->last_idx;
	}

	cli->reader->last_g = time((time_t *)0); // for reconnect timeout

	for(i = 0; i < cfg.max_pending; i++)
	{
		if(cli->ecmtask[i].idx == idx)
		{
			cli->pending--;
			casc_check_dcw(cli->reader, i, rc, dcw);
			return 0;
		}
	}
	return -1;
}

static void gbox_send_peer_crd_update(void)
{
	struct s_client *cl;

	cs_readlock(__func__, &clientlist_lock);
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->gbox && cl->typ == 'p' && cl->gbox_peer_id != NO_GBOX_ID && !cl->kill &&
			!check_peer_ignored(cl->gbox_peer_id))
		{
			struct gbox_peer *peer = cl->gbox;
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			bool is_online = (peer->online != 0);
			if(is_online)
				{ peer->pending_work |= GBOX_WORK_CRD_UPDATE; }
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			if(is_online)
				{ add_job(cl, ACTION_READER_GBOX_HELLO, NULL, 0); }
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	return;
}

int32_t gbox_recv_cmd_switch(struct s_client *proxy, uint8_t *data, int32_t n)
{
	if (!data || !proxy)
	{
		return -1;
	}

	uint16_t cmd = gbox_decode_cmd(data);
	uint8_t diffcheck = 0;
	//struct gbox_peer *peer = proxy->gbox;

	switch(cmd)
	{
		case MSG_HERE:
			cs_log_dbg(D_READER,"-> HERE? from %s %s - check reader port: %d might be wrong", username(proxy), proxy->reader->device, proxy->reader->r_port);
			// todo: what to reply??
			break;

		case MSG_GOODBYE:
			cs_log("-> goodbye message from %s %s",username(proxy), proxy->reader->device);
			//msg goodbye is an indication from peer that requested ECM failed (not found/rejected...)
			//TODO: implement on suitable place - rebroadcast ECM to other peers
			write_msg_info(proxy, MSGID_GOODBYE, 0, 0);
			break;

		case MSG_GSMS:
			if(!cfg.gsms_dis)
			{
				cs_log("-> MSG_GSMS from %s %s", username(proxy), proxy->reader->device);
				gbox_send_gsms_ack(proxy);
				write_gsms_msg(proxy, data +16, data[14], data[15]);
				write_msg_info(proxy, MSGID_GSMS, 0, data[14]);
			}
			else
			{
				gsms_unavail();
			}
			break;

		case MSG_GSMS_ACK:
			if(!cfg.gsms_dis)
			{
				cs_log("-> MSG_GSMS_ACK from %s %s", username(proxy), proxy->reader->device);
				write_gsms_ack(proxy);
			}
			else
			{
				gsms_unavail();
			}
			break;

		case MSG_HELLO1:
		case MSG_HELLO:
			if(gbox_cmd_hello_rcvd(proxy, data, n) < 0)
			{
				return -1;
			}
			break;

		case MSG_CW:
			SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
			if(proxy->gbox)
			{
				((struct gbox_peer *)proxy->gbox)->dest_confirmed = 1;
				((struct gbox_peer *)proxy->gbox)->unanswered_hellos = 0;
			}
			SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
			gbox_received_dcw(proxy, data, n);
			break;

		case MSG_CHECKCODE:
			SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
			if(proxy->gbox)
			{
				((struct gbox_peer *)proxy->gbox)->dest_confirmed = 1;
				((struct gbox_peer *)proxy->gbox)->unanswered_hellos = 0;
			}
			SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
			diffcheck = gbox_checkcode_recvd(proxy, data + 10, 0);

			if (cfg.log_hello)
			{
				cs_log("-> HelloC checkcode from %s - %s %s", username(proxy), proxy->reader->device, diffcheck ? "- crc diff":"");
			}
			else
			{
				cs_log_dbg(D_READER,"-> HelloC checkcode from %s - %s %s", username(proxy), proxy->reader->device, diffcheck ? "- crc diff":"");
			}

			if(diffcheck)
				{
					gbox_write_share_cards_info(); //need that for gbox.net peer @ local crd change
					cs_log_dbg(D_READER,"peer %s - %s checkcode changed", username(proxy), proxy->reader->device);
				}
			break;

		case MSG_ECM:
			gbox_incoming_ecm(proxy, data, n);
			break;

		case MSG_REM_EMM:
			//cs_log_dbg(D_EMM,"-> Incoming REMM MSG (%d bytes) from %s - %s", n, username(proxy), proxy->reader->device);
			cs_log_dump_dbg(D_EMM, data, n, "-> gbox incoming REMM MSG - (len=%d bytes):", n);
			gbox_recvd_remm_cmd_switch(proxy, data, n);
			break;

		default:
			cs_log("-> unknown command %04X received from %s %s",
					cmd, username(proxy), proxy->reader->device);

			write_msg_info(proxy, MSGID_UNKNOWNMSG, 0, 0);

			cs_log_dump_dbg(D_READER, data, n, "unknown data (%d bytes) received from %s %s",
							n, username(proxy), proxy->reader->device);
	} // end switch
	return 0;
}

uint8_t add_betatunnel_card(uint16_t caid, uint8_t slot)
{
	int32_t i;
	struct s_client *cli;
	cs_readlock(__func__, &clientlist_lock);

	for(cli = first_client; cli; cli = cli->next)
	{
		TUNTAB *ttab;
		ttab = &cli->ttab;

		for(i = 0; i < ttab->ttnum; i++)
		{
			// Check for Betatunnel on gbox account in oscam.user
			if(cli->gbox && ttab->ttdata && caid == ttab->ttdata[i].bt_caidto)
			{
				gbox_add_card(local_gbox.id, gbox_get_caprovid(ttab->ttdata[i].bt_caidfrom, i), slot, DEFAULT_GBOX_RESHARE, 0, GBOX_CARD_TYPE_BETUN, NULL);
				cs_log_dbg(D_READER, "gbox created betatunnel card for caid: %04X->%04X",	ttab->ttdata[i].bt_caidfrom, caid);
				cs_readunlock(__func__, &clientlist_lock);
				return 1;
			}
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	return 0;
}

static uint32_t gbox_add_local_cards(void)
{
	int32_t i;
	uint32_t prid = 0;
	uint8_t slot = 0;
	uint16_t crdnb = 0;
	uint16_t cccrdnb = 0;
#ifdef MODULE_CCCAM
	LL_ITER it, it2;
	struct cc_card *card = NULL;
	struct cc_data *cc;
	uint32_t checksum = 0;
	uint16_t cc_peer_id = 0;
	struct cc_provider *provider;
	uint8_t *node1 = NULL;
	uint8_t offset = 0;

	gbox_delete_cards(GBOX_DELETE_WITH_TYPE, GBOX_CARD_TYPE_CCCAM);
#endif
	gbox_delete_cards(GBOX_DELETE_WITH_ID, local_gbox.id);
	struct s_client *cl;

	cs_readlock(__func__, &clientlist_lock);
	for(cl = first_client; cl; cl = cl->next)
	{
		if(cl->typ == 'r' && cl->reader && cl->reader->card_status == CARD_INSERTED && cl->reader->enable)
		{
			slot = gbox_next_free_slot(local_gbox.id);

			// SECA, Viaccess and Cryptoworks have multiple providers
			if(caid_is_seca(cl->reader->caid) || caid_is_cryptoworks(cl->reader->caid))
			{
				for(i = 0; i < cl->reader->nprov; i++)
				{
					prid = cl->reader->prid[i][1] << 16 | cl->reader->prid[i][2] << 8 | cl->reader->prid[i][3];
					gbox_add_card(local_gbox.id, gbox_get_caprovid(cl->reader->caid, prid), slot, DEFAULT_GBOX_RESHARE, 0, GBOX_CARD_TYPE_LOCAL, NULL);
				}
			}
			else if(caid_is_viaccess(cl->reader->caid))
			{
				for(i = 1; i < cl->reader->nprov; i++)  //skip via issuer
				{
					prid = cl->reader->prid[i][1] << 16 | cl->reader->prid[i][2] << 8 | cl->reader->prid[i][3];
					gbox_add_card(local_gbox.id, gbox_get_caprovid(cl->reader->caid, prid), slot, DEFAULT_GBOX_RESHARE, 0, GBOX_CARD_TYPE_LOCAL, NULL);
				}
			}
			else
			{
				gbox_add_card(local_gbox.id, gbox_get_caprovid(cl->reader->caid, 0), slot, DEFAULT_GBOX_RESHARE, 0, GBOX_CARD_TYPE_LOCAL, NULL);
				if(chk_is_betatunnel_caid(cl->reader->caid) == 1) // 1702 1722
					{
						if(add_betatunnel_card(cl->reader->caid, gbox_next_free_slot(local_gbox.id)))
							{ crdnb++; }
					}
			}
			crdnb++;
		} // end local readers
#ifdef MODULE_CCCAM
		if(cfg.cc_gbx_reshare_en &&	cfg.cc_reshare > -1 && cl->typ == 'p' && cl->reader && cl->reader->typ == R_CCCAM && cl->cc)
		{
			cc = cl->cc;
			it = ll_iter_create(cc->cards);

			while((card = ll_iter_next(&it)))
			{
				// calculate gbox id from cc node
				node1 = ll_has_elements(card->remote_nodes);
				checksum = ((node1[0] ^ node1[7]) << 8) | ((node1[1] ^ node1[6]) << 24) | (node1[2] ^ node1[5]) | ((node1[3] ^ node1[4]) << 16);
				cc_peer_id = ((((checksum >> 24) & 0xFF) ^ ((checksum >> 8) & 0xFF)) << 8 | (((checksum >> 16) & 0xFF) ^ (checksum & 0xFF))) + offset;

				slot = gbox_next_free_slot(cc_peer_id);

				if(caid_is_seca(card->caid) || caid_is_viaccess(card->caid) || caid_is_cryptoworks(card->caid))
				{
					it2 = ll_iter_create(card->providers);
					while((provider = ll_iter_next(&it2)))
					{
						gbox_add_card(cc_peer_id, gbox_get_caprovid(card->caid, provider->prov), slot, DEFAULT_CCC_GBOX_RESHARE, card->hop, GBOX_CARD_TYPE_CCCAM, NULL);
					}
				}
				else
				{
					gbox_add_card(cc_peer_id, gbox_get_caprovid(card->caid, 0), slot, DEFAULT_CCC_GBOX_RESHARE, card->hop, GBOX_CARD_TYPE_CCCAM, NULL);
				}
				cccrdnb++;
				crdnb++;

				if(slot % 18 == 0)
					{
						//offset++;
						offset += (rand() % 18) +1;
						//cs_log("cccrdnum: %d, slot: %d, offset: %d, caid: %04X, peer: %04X", cccrdnb, slot, offset, card->caid, cc_peer_id);
					}
			}
		} // end cccam
#endif
	} // end for clients

	cs_readunlock(__func__, &clientlist_lock);

	if (cfg.gbox_proxy_cards_num > 0)
	{
		for (i = 0; i < cfg.gbox_proxy_cards_num; i++)
		{
			slot = gbox_next_free_slot(local_gbox.id);
			gbox_add_card(local_gbox.id, cfg.gbox_proxy_card[i], slot, DEFAULT_GBOX_RESHARE, 0, GBOX_CARD_TYPE_PROXY, NULL);
			cs_log_dbg(D_READER,"add proxy card: slot %d %04X:%06X", slot, gbox_get_caid(cfg.gbox_proxy_card[i]), gbox_get_provid(cfg.gbox_proxy_card[i]));
			crdnb++;
		}
	} //end add proxy reader cards

	gbox_update_my_checkcode();
	gbox_write_local_cards_info();
	if (!local_cards_initialized)
		{
			local_cards_initialized = 1;
			if(cfg.cc_gbx_reshare_en)
			{ cs_log("Local gbox cards initialized - cards: %d - filtered cccards: %d", crdnb - cccrdnb, cccrdnb); }
			else
			{ cs_log("Local gbox cards initialized - cards: %d", crdnb); }
		}
	return (cccrdnb << 16) | (crdnb - cccrdnb);
} //end add local gbox cards

void gbx_local_card_stat(uint8_t crdstat, uint16_t caid)
{
	if(crdstat && local_cards_initialized)
	{
		if(crdstat == LOCALCARDEJECTED)
		{
			cs_sleepms(100);
		}
		else if(crdstat == LOCALCARDUP)
		{
			cs_sleepms(2000);
			cs_log("New local card ready - caid = %04X", caid);
		}
		else if(crdstat == LOCALCARDDISABLED)
		{
			cs_log_dbg(D_READER,"Local Gbox Card disabled by WebIF");
		}
		else
		{
			return;
		}

		cs_log("Card update send to peer(s) online - Local/Proxy crd(s):%d", gbox_add_local_cards() & 0xffff);
		//gbox_write_local_cards_info(); //done by gbox_add_local_cards()
		gbox_send_peer_crd_update();
	}
	return;
}

uint8_t chk_gbx_hdr_rcvd(uint16_t rcvd_header_cmd)
{
	switch(rcvd_header_cmd)
	{
		case MSG_HERE:
		case MSG_HELLO1:
		case MSG_HELLO:
		case MSG_GOODBYE:
		case MSG_GSMS:
		case MSG_GSMS_ACK:
		case MSG_CW:
		case MSG_CHECKCODE:
		case MSG_ECM:
		case MSG_REM_EMM:
			return 1;

		default:
			return 0;
	}
}

// returns -1 in case of error, 1 if authentication was performed, 0 else
static int8_t gbox_check_header_recvd(struct s_client *cli, struct s_client *proxy, uint8_t *data, int32_t l)
{
	struct gbox_peer *peer = NULL;
	if (proxy) { peer = proxy->gbox; }

	char tmp[128];
	int32_t n = l;
	uint8_t authentication_done = 0;
	uint16_t peer_recvd_id = 0;
	uint32_t my_received_pw = 0;
	uint32_t peer_received_pw = 0;
	uint16_t rcvd_header_cmd;

	cs_log_dump_dbg(D_READER, data, n, "-> crypted data (%d bytes) from %s:", n, cs_inet_ntoa(cli->ip));
	gbox_decrypt(data, n, local_gbox.password);
	cs_log_dump_dbg(D_READER, data, n, "-> decrypted data (%d bytes) from %s:", n, cs_inet_ntoa(cli->ip));

	peer_received_pw = b2i(4, data + 6);
	my_received_pw = b2i(4, data + 2);
	rcvd_header_cmd = b2i(2, data);

	if(!chk_gbx_hdr_rcvd(rcvd_header_cmd))
		{
		 cs_log("-> ATTACK ALERT from IP %s - Received unknown Header: %02X", cs_inet_ntoa(cli->ip), b2i(2, data));
		//cs_log_dbg(D_READER,"-> received data: %s", cs_hexdump(1, data, n, tmp, sizeof(tmp)));
		cs_log("-> received data: %s", cs_hexdump(1, data, n, tmp, sizeof(tmp)));
		handle_attack(cli, GBOX_ATTACK_UNKWN_HDR, 0);
		return -1;
		}

	if (my_received_pw == local_gbox.password)
	{
		if (gbox_decode_cmd(data) != MSG_CW)
		{
			//peer_received_pw = b2i(4, data + 6);
			peer_recvd_id = gbox_convert_password_to_id(peer_received_pw);

			//cs_log_dbg(D_READER, "-> data from IP: %s", cs_inet_ntoa(cli->ip));
			cs_log_dbg(D_READER, "-> data from peer: %04X data: %s", peer_recvd_id, cs_hexdump(0, data, l, tmp, sizeof(tmp)));
			//cs_log_dbg(D_READER,"my_received pw: %08X - peer_recvd pw: %08X - peer_recvd_id: %04X ", my_received_pw, peer_received_pw, peer_recvd_id);

			if (check_peer_ignored(peer_recvd_id))
			{
				handle_attack(cli, GBOX_ATTACK_PEER_IGNORE, peer_recvd_id);
				cs_log("Peer blocked by conf - ignoring gbox peer_id: %04X",  peer_recvd_id);
				return -1;
			}

			int8_t valid = validate_peerpass(peer_received_pw);
			if(valid < 0)
			{
				// The reader's queued HelloL will start the exchange when ready.
				return -1;
			}
			if(!valid)
			{
				handle_attack(cli, GBOX_ATTACK_PEER_PW, peer_recvd_id);
				cs_log("peer: %04X - peerpass: %08X unknown -> enable reader and check oscam.server->[reader]->password",
					peer_recvd_id, peer_received_pw);

				return -1;
			}

			if (cli->gbox_peer_id == NO_GBOX_ID && gbox_decode_cmd(data) != MSG_HERE)
			//if (cli->gbox_peer_id == NO_GBOX_ID)
			{
				if (gbox_auth_client(cli, peer_received_pw) < 0)
				{
					handle_attack(cli, GBOX_ATTACK_AUTH_FAIL, peer_recvd_id);
					cs_log ("Peer %04X:%s authentication failed. Check user in [account] or {reader] section", peer_recvd_id, cs_inet_ntoa(cli->ip));
					return -1;
				}

				authentication_done = 1;
				proxy = get_gbox_proxy(cli->gbox_peer_id);
				peer = proxy->gbox;
			}

			if (!peer)
			{
				return -1;
			}

			if (peer_received_pw != peer->gbox.password)
			{
				cs_log("gbox peer: %04X sends wrong own password", peer->gbox.id);
				return -1;
			}
		}
		else // is MSG_CW
		{
			cs_log_dbg(D_READER, "-> CW MSG from peer: %04X data: %s",
				cli->gbox_peer_id, cs_hexdump(0, data, l, tmp, sizeof(tmp)));

			if((data[39] != ((local_gbox.id >> 8) & 0xff)) || (data[40] != (local_gbox.id & 0xff)))
			{
				cs_log_dbg(D_READER,"peer: %04X sends CW not to my id: %04X -> forwarding CW to requesting peer %02X%02X ", cli->gbox_peer_id, local_gbox.id, data[39], data[40]);
			}
		}
	}
	else // error my passw
	{
		cs_log("-> ATTACK ALERT from IP %s - received corrupted data - local password: %08X - peer password: %08X", cs_inet_ntoa(cli->ip), my_received_pw, peer_received_pw);
		//cs_log_dbg(D_READER,"-> received data: %s", cs_hexdump(1, data, n, tmp, sizeof(tmp)));
		cs_log("-> received data: %s", cs_hexdump(1, data, n, tmp, sizeof(tmp)));
		handle_attack(cli, GBOX_ATTACK_LOCAL_PW, 0);
		return -1;
	}

	if(!proxy || !peer)
	{
		return -1;
	}

	IN_ADDR_T proxy_ip;
	IN_ADDR_T verified_src_ip;
	time_t verified_src_time;
	time_t last_dns_err_time;
	bool dest_confirmed;
	uint32_t orig_addr_gen;
	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	IP_ASSIGN(proxy_ip, proxy->ip);
	IP_ASSIGN(verified_src_ip, peer->verified_src_ip);
	verified_src_time = peer->verified_src_time;
	last_dns_err_time = peer->last_dns_err_time;
	dest_confirmed = gbox_dest_is_confirmed(peer->dest_confirmed != 0, peer->unanswered_hellos);
	orig_addr_gen = peer->addr_gen;
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

	if(!IP_EQUAL(cli->ip, proxy_ip))
	{
		time_t now = time(NULL);
		char device[128] = "";
		int32_t r_port = 0;
#ifdef IPV6SUPPORT
		bool incoming_is_v4 = IN6_IS_ADDR_V4MAPPED(&cli->ip) || IN6_IS_ADDR_V4COMPAT(&cli->ip);
		bool ipv4force = false;
#else
		bool incoming_is_v4 = true;
		bool ipv4force = false;
#endif
		bool proxy_valid = false;
		cs_readlock(__func__, &clientlist_lock);
		struct s_client *cl_chk;
		for(cl_chk = first_client; cl_chk; cl_chk = cl_chk->next)
		{
			if(cl_chk == proxy && !cl_chk->kill && cl_chk->gbox == peer && cl_chk->reader)
			{
				cs_strncpy(device, cl_chk->reader->device, sizeof(device));
				r_port = cl_chk->reader->r_port;
#ifdef IPV6SUPPORT
				ipv4force = (cl_chk->reader->ipv4force != 0);
#endif
				proxy_valid = true;
				break;
			}
		}
		cs_readunlock(__func__, &clientlist_lock);
		if(!proxy_valid)
			{ return -1; }

		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		bool peer_online = (peer->online != 0);
		time_t last_ipchange_reconnect = peer->reconnect_state.last_ipchange_time;
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);

		bool is_reply = (rcvd_header_cmd == MSG_CW || rcvd_header_cmd == MSG_CHECKCODE ||
			((rcvd_header_cmd == MSG_HELLO || rcvd_header_cmd == MSG_HELLO1) && n >= 12 && data[10] != 0));
		bool incoming_was_verified = IP_ISSET(verified_src_ip) && IP_EQUAL(cli->ip, verified_src_ip);
		bool cache_fresh = incoming_was_verified && verified_src_time &&
			llabs((int64_t)now - (int64_t)verified_src_time) < GBOX_VERIFIED_SRC_TTL;
		bool dns_err_fresh = last_dns_err_time &&
			llabs((int64_t)now - (int64_t)last_dns_err_time) < GBOX_DNS_ERR_TTL;

		enum gbox_ip_action action;
		enum gbox_dns_match ip_match = GBOX_DNS_NO_MATCH;

		if(cache_fresh && ((ipv4force && !incoming_is_v4) || dest_confirmed || is_reply))
		{
			action = GBOX_IP_ACCEPT_KEEP;
		}
		else if(dns_err_fresh)
		{
			ip_match = GBOX_DNS_ERROR;
			action = gbox_eval_incoming_ip(ip_match, incoming_is_v4, GBOX_DNS_ERROR,
				peer_online, dest_confirmed, is_reply, incoming_was_verified, ipv4force,
				now, last_ipchange_reconnect);
		}
		else
		{
			ip_match = gbox_host_matches_ip(device, &cli->ip);
			enum gbox_dns_match proxy_match = (ip_match == GBOX_DNS_MATCH) ?
				gbox_host_matches_ip(device, &proxy_ip) : GBOX_DNS_NO_MATCH;
			time_t lookup_done = time(NULL);

			bool still_alive = false;
			cs_readlock(__func__, &clientlist_lock);
			for(cl_chk = first_client; cl_chk; cl_chk = cl_chk->next)
			{
				if(cl_chk == proxy && !cl_chk->kill && cl_chk->gbox == peer && cl_chk->reader &&
					!strcmp(cl_chk->reader->device, device) && cl_chk->reader->r_port == r_port
#ifdef IPV6SUPPORT
					&& ((cl_chk->reader->ipv4force != 0) == ipv4force)
#endif
				)
				{
					SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
					if(ip_match == GBOX_DNS_ERROR || proxy_match == GBOX_DNS_ERROR)
					{
						peer->last_dns_err_time = lookup_done;
					}
					else
					{
						peer->last_dns_err_time = 0;
					}
					if(ip_match == GBOX_DNS_MATCH)
					{
						IP_ASSIGN(peer->verified_src_ip, cli->ip);
						peer->verified_src_time = lookup_done;
					}
					SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
					still_alive = true;
					break;
				}
			}
			cs_readunlock(__func__, &clientlist_lock);
			if(!still_alive)
				{ return -1; }

			action = gbox_eval_incoming_ip(ip_match, incoming_is_v4, proxy_match,
				peer_online, dest_confirmed, is_reply, incoming_was_verified, ipv4force,
				lookup_done, last_ipchange_reconnect);
		}

		if(action == GBOX_IP_ACCEPT_ADOPT)
		{
			struct SOCKADDR dst_sa;
			socklen_t dst_sa_len = (r_port > 0 && r_port <= 65535) ?
				cs_sockaddr(&dst_sa, &cli->ip, (uint16_t)r_port) : 0;
			bool proxy_alive = false;
			bool adopted = false;
			cs_readlock(__func__, &clientlist_lock);
			for(cl_chk = first_client; cl_chk; cl_chk = cl_chk->next)
			{
				if(cl_chk == proxy && !cl_chk->kill && cl_chk->gbox == peer && cl_chk->reader &&
					!strcmp(cl_chk->reader->device, device) && cl_chk->reader->r_port == r_port
#ifdef IPV6SUPPORT
					&& ((cl_chk->reader->ipv4force != 0) == ipv4force)
#endif
				)
				{
					proxy_alive = true;
					SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
					if(peer->addr_gen == orig_addr_gen)
					{
						IP_ASSIGN(proxy->ip, cli->ip);
						if(dst_sa_len)
						{
							proxy->udp_sa = dst_sa;
							proxy->udp_sa_len = dst_sa_len;
						}
#ifdef IPV6SUPPORT
						if(!ipv4force)
							{ peer->prefer_ipv4 = incoming_is_v4 ? 1 : 0; }
#endif
						peer->dest_confirmed = 0;
						peer->unanswered_hellos = 0;
						peer->addr_gen++;
						adopted = true;
					}
					SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
					break;
				}
			}
			cs_readunlock(__func__, &clientlist_lock);
			if(!proxy_alive)
				{ return -1; }
			if(adopted)
			{
				cs_log("peer %04X (%s) active IP updated to %s",
					cli->gbox_peer_id, device, cs_inet_ntoa(cli->ip));
			}
		}
		else if(action == GBOX_IP_ACCEPT_KEEP)
		{
			cs_log_dbg(D_READER, "peer %04X (%s) verified packet from %s (keeping destination %s)",
				cli->gbox_peer_id, device, cs_inet_ntoa(cli->ip), cs_inet_ntoa(proxy_ip));
		}
		else if(action == GBOX_IP_DROP_THROTTLED)
		{
			cs_log_dbg(D_READER, "IP change reconnect throttled/deferred for peer %04X (source %s)",
				cli->gbox_peer_id, cs_inet_ntoa(cli->ip));
			return -1;
		}
		else // GBOX_IP_RECONNECT
		{
			if(!gbox_schedule_ipchange_reconnect(proxy, peer, cli->gbox_peer_id, ip_match == GBOX_DNS_MATCH, &cli->ip, incoming_is_v4, device, r_port, ipv4force, orig_addr_gen))
			{
				cs_log_dbg(D_READER, "IP change reconnect throttled, pending, or stale for peer %04X (source %s)",
					cli->gbox_peer_id, cs_inet_ntoa(cli->ip));
				return -1;
			}
			cs_log("IP change received - peer %04X. New IP = %s. Reconnecting...", cli->gbox_peer_id, cs_inet_ntoa(cli->ip));
			write_msg_info(cli, MSGID_IPCHANGE, 0, 0);
			return -1;
		}
	}

	bool newly_authenticated = false;
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	if(!peer->authstat)
	{
		peer->authstat = 1;
		newly_authenticated = true;
	}
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	if(newly_authenticated)
	{
		cli->last = time((time_t *)0);
		cs_log("peer %04X authenticated successfully", cli->gbox_peer_id);
	}
	return authentication_done;
}

static int32_t gbox_recv(struct s_client *cli, uint8_t *buf, int32_t l)
{
	uint8_t data[RECEIVE_BUFFER_SIZE];
	int32_t n = l, chkcmd;
	int8_t ret = 0;

	if(!cli->udp_fd || !cli->is_udp || cli->typ != 'c')
	{
		return -1;
	}

	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	int8_t initialized = local_gbox_initialized == 1;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	if(!initialized)
	{
		return -1;
	}

	n = recv_from_udpipe(buf);
	if (n < MIN_GBOX_MESSAGE_LENGTH || n >= RECEIVE_BUFFER_SIZE) // protect against too short or too long messages
	{
		return -1;
	}

	struct s_client *proxy = get_gbox_proxy(cli->gbox_peer_id);

	memcpy(&data[0], buf, n);

	ret = gbox_check_header_recvd(cli, proxy, &data[0], n);
	if (ret < 0)
	{
		return -1;
	}

	// in case of new authentication the proxy gbox can now be found
	if (ret)
	{
		proxy = get_gbox_proxy(cli->gbox_peer_id);
	}

	if (!proxy)
	{
		return -1;
	}

	cli->last = time((time_t *)0);
	cli->gbox = proxy->gbox; // point to the same gbox as proxy
	cli->reader = proxy->reader; // point to the same reader as proxy
	struct gbox_peer *peer = proxy->gbox;
	uint16_t peer_id = proxy->gbox_peer_id;
	cs_writelock(__func__, &peer->lock);
	chkcmd = gbox_recv_cmd_switch(proxy, data, n);
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	bool dispatch_work = (peer->pending_work != 0);
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	cs_writeunlock(__func__, &peer->lock);

	if(dispatch_work)
		{ gbox_dispatch_pending_work(peer_id); }

	if(chkcmd < 0)
	{
		return -1;
	}

	return 0;
}

static uint8_t check_setup( void)
{
#ifdef HAVE_DVBAPI
	if (module_dvbapi_enabled())
		{ return 0x30; } //stb
	else
		{ return 0x50; }
#else
	return 0x50; //server
#endif
}

static void gbox_send_dcw(struct s_client *cl, ECM_REQUEST *er)
{
	if (!cl || !er)
	{
		return;
	}

	struct s_client *cli = get_gbox_proxy(cl->gbox_peer_id);
	if (!cli || !cli->gbox)
	{
		return;
	}
	struct gbox_peer *peer = cli->gbox;

	struct gbox_ecm_request_ext *ere = er->src_data;

	if(er->rc == E_NOTFOUND && cli->reader->gbox_force_remm && ere->gbox_rev >> 4)
	{
		gbox_send_remm_req(cli, er);
		return;
	}

	if(er->rc >= E_NOTFOUND)
	{
		cs_log_dbg(D_READER, "unable to decode!");
		gbox_send_goodbye(cli);
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		bool dispatch_work = (peer->pending_work != 0);
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		if(dispatch_work)
			{ gbox_dispatch_pending_work(cl->gbox_peer_id); }
		return;
	}

	uint8_t buf[60];
	memset(buf, 0, sizeof(buf));

	gbox_message_header(buf, MSG_CW , peer->gbox.password, 0);
	i2b_buf(2, er->pid, buf + 6); // PID
	i2b_buf(2, er->srvid, buf + 8); // SrvID
	i2b_buf(2, er->gbox_cw_src_peer, buf + 10); // From peer - source of cw
	buf[12] = (ere->gbox_slot << 4) | (er->ecm[0] & 0x0f); // slot << 4 | even/odd
	buf[13] = er->caid >> 8; // CAID first byte
	memcpy(buf + 14, er->cw, 16); // CW
	i2b_buf(4, er->gbox_crc, buf + 30); // CRC
	i2b_buf(2, er->caid, buf + 34); // CAID
	buf[36] = ere->gbox_slot; // Slot

	if (buf[34] == 0x06) // if irdeto
	{
		i2b_buf(2, er->chid, buf + 37); // CHID
	}
	else
	{
		if (cfg.gbox_my_vers == 0x2A)
		{
			buf[37] = 0xff; // gbox.net sends 0xff
			buf[38] = 0xff; // gbox.net sends 0xff
		}
		else
		{
			buf[37] = 0; // gbox sends 0
			buf[38] = 0; // gbox sends 0
		}
	}

	i2b_buf(2, er->gbox_ecm_src_peer, buf + 39); // Target peer to recv cw

	if(er->rc == E_CACHE1 || er->rc == E_CACHE2 || er->rc == E_CACHEEX)
		{ buf[41] = 0x03; } // source of cw -> cache
	else
		{ buf[41] = 0x01; } // source of cw -> card, emu

	uint8_t cw_dist = gbox_get_crd_dist_lev(er->gbox_cw_src_peer) & 0xf;

	buf[42] = ((check_setup()) | (cw_dist + 1));
	buf[43] = ere->gbox_rev & 0xf0;

	// This copies the routing info from ECM to cw answer.
	memcpy(&buf[44], &ere->gbox_routing_info, er->gbox_ecm_dist - 1);
	buf[44 + er->gbox_ecm_dist - 1] = er->gbox_ecm_dist - 1;	//act. dist
/*
  uint8_t i;
		for(i = 0; i < er->gbox_ecm_dist; i++)
		{
			buf[44 +i] = i;
		}
*/
	gbox_send(cli, buf, 44 + er->gbox_ecm_dist);

	/*
	char tmp[0x50];
	cs_log("sending dcw to peer : %04x data: %s", er->gbox_ecm_src_peer, cs_hexdump(0, buf, er->gbox_ecm_dist + 44, tmp, sizeof(tmp)));
	*/

	if(ere->gbox_rev >> 4)
		{ gbox_send_remm_req(cli, er); }

	cs_log_dbg(D_READER,"<- CW (<-%d) caid; %04X from cw-source-peer: %04X forward to ecm-requesting-peer: %04X - forwarding peer: %04X %s rev:%01X.%01X port:%d",
			er->gbox_ecm_dist, er->caid, er->gbox_cw_src_peer, er->gbox_ecm_src_peer, peer->gbox.id, cli->reader->label,
			ere->gbox_rev >> 4,	ere->gbox_rev & 0xf, cli->port);
}

static int32_t gbox_send_ecm(struct s_client *cli, ECM_REQUEST *er)
{
	if(!cli || !cli->reader || !er || !er->ecmlen)
	{
		return -1;
	}

	if(!cli->gbox || !cli->reader->tcp_connected)
	{
		cs_log_dbg(D_READER, "%s server not init!", cli->reader->label);
		write_ecm_answer(cli->reader, er, E_NOTFOUND, 0x27, NULL, NULL, 0, NULL);
		return -1;
	}

	struct gbox_peer *peer = cli->gbox;

	if(!peer->filtered_cards)
	{
		cs_log_dbg(D_READER, "Send ECM failed, %s NO CARDS!", cli->reader->label);
		write_ecm_answer(cli->reader, er, E_NOTFOUND, E2_CCCAM_NOCARD, NULL, NULL, 0, NULL);
		return -1;
	}

	if(!peer->online)
	{
		cs_log_dbg(D_READER, "Send ECM failed, peer is OFFLINE!");
		write_ecm_answer(cli->reader, er, E_NOTFOUND, 0x27, NULL, NULL, 0, NULL);
		return -1;
	}

	if(er->gbox_ecm_status == GBOX_ECM_ANSWERED)
	{
		cs_log_dbg(D_READER, "%s replied to this ecm already", cli->reader->label);
	}

	if(er->gbox_ecm_status == GBOX_ECM_NEW_REQ)
	{
		er->gbox_cards_pending = ll_create("pending_gbox_cards");
	}

	uint8_t send_buf[1024];
	int32_t buflen, len1;

	len1 = er->ecmlen + 18; // length till end of ECM

	er->gbox_crc = gbox_get_checksum(&er->ecm[0], er->ecmlen);

	memset(send_buf, 0, sizeof(send_buf));

	uint8_t nb_matching_crds = 0;
	uint32_t current_avg_card_time = 0;

	gbox_message_header(send_buf, MSG_ECM , peer->gbox.password, local_gbox.password);
	i2b_buf(2, er->pid, send_buf + 10);
	i2b_buf(2, er->srvid, send_buf + 12);
	send_buf[14] = 0x00;
	send_buf[15] = 0x00;
	send_buf[17] = 0x00;
	memcpy(send_buf + 18, er->ecm, er->ecmlen);

	if(!er->gbox_ecm_dist)
		{
			er->gbox_ecm_src_peer = local_gbox.id;
			i2b_buf(2, local_gbox.id, send_buf + len1); //local boxid first broadcasted the ECM
			send_buf[len1 + 3] = 0x4;
		}
	else
		{
			i2b_buf(2, er->gbox_ecm_src_peer, send_buf + len1); //forward boxid that originally broadcasted the ECM
			send_buf[len1 + 3] = 0;
		}

	send_buf[len1 + 2] = cfg.gbox_my_vers;

	if(check_valid_remm_peer( peer->gbox.id))
	{
		send_buf[len1 + 3] = local_gbx_rev;
	}

	send_buf[len1 + 4] = gbox_get_my_cpu_api();

	uint32_t caprovid = gbox_get_caprovid(er->caid, er->prid);
	i2b_buf(4, caprovid, send_buf + len1 + 5);

	send_buf[len1 + 9] = 0x00;
	buflen = len1 + 10;

	nb_matching_crds = gbox_get_cards_for_ecm(&send_buf[0], len1 + 10, cli->reader->gbox_maxecmsend, er, &current_avg_card_time, peer->gbox.id, cli->reader->gbox_force_remm);

	buflen += nb_matching_crds * 3;

	if(!nb_matching_crds && er->gbox_ecm_status == GBOX_ECM_NEW_REQ)
	{
		cs_log_dbg(D_READER, "no valid card found for CAID: %04X PROV: %06X", er->caid, er->prid);
		write_ecm_answer(cli->reader, er, E_NOTFOUND, E2_CCCAM_NOCARD, NULL, NULL, 0, NULL);
		return -1;
	}

	if(nb_matching_crds)
	{
		send_buf[16] = nb_matching_crds; // Number of cards the ECM should be forwarded to

		// distance ECM
		uint8_t i;
		for(i = 0; i < er->gbox_ecm_dist + 1; i++)
			{
				send_buf[buflen] = i;
				buflen++;
			}

		memcpy(&send_buf[buflen], gbox_get_my_checkcode(), 7);
		buflen = buflen + 7;
		memcpy(&send_buf[buflen], peer->checkcode, 7);
		buflen = buflen + 7;

		struct gbox_card_pending *pending = NULL;
		struct timeb t_now;
		cs_ftime(&t_now);

		for (i = 0; i < nb_matching_crds; i++)
		{
			if(!cs_malloc(&pending, sizeof(struct gbox_card_pending)))
			{
				cs_log("Can't allocate gbox card pending");
				return -1;
			}
			pending->id.peer = (send_buf[len1+10+i*3] << 8) | send_buf[len1+11+i*3];
			pending->id.slot = send_buf[len1+12+i*3];
			pending->pending_time = comp_timeb(&t_now, &er->tps);

			ll_append(er->gbox_cards_pending, pending);
			cs_log_dbg(D_READER, "matching gbox card(s): %d, ID: %04X, Slot: %02X",
				i + 1, (send_buf[len1 + 10 + i * 3] << 8) | send_buf[len1 + 11 + i * 3], send_buf[len1 + 12 + i * 3]);
		}

		LL_LOCKITER *li = ll_li_create(er->gbox_cards_pending, 0);
		while ((pending = ll_li_next(li)))
		{
			cs_log_dbg(D_READER, "Pending Card ID: %04X Slot: %02X time: %d", pending->id.peer, pending->id.slot, pending->pending_time);
			er->gbox_cw_src_peer = pending->id.peer;
			cs_log_dbg(D_READER,"<- ECM (<-%d) - caid: %04X prov: %06X sid: %04X to cw-src-peer: %04X - ecm_src_peer: %04X",
				gbox_get_crd_dist_lev(er->gbox_cw_src_peer) & 0xf, er->caid, er->prid, er->srvid, er->gbox_cw_src_peer, er->gbox_ecm_src_peer);
		}
		ll_li_destroy(li);

		if(er->gbox_ecm_status == GBOX_ECM_NEW_REQ)
		{
			er->gbox_ecm_status++;
			cli->pending++;
		}

		gbox_send(cli, send_buf, buflen);
		cli->reader->last_s = time((time_t *) 0);
	}
	return 0;
}

// init my gbox with id, password etc
static int8_t init_local_gbox(void)
{
	int32_t i;
	local_gbox.id = 0;
	local_gbox.password = 0;
	init_gbox_cards_list();

	if(!cfg.gbox_port[0])
	{
		cs_log("error, no/invalid port=%d configured in oscam.conf!", cfg.gbox_port[0] ? cfg.gbox_port[0] : 0);
		return -1;
	}

	if(!cfg.gbox_hostname || cs_strlen(cfg.gbox_hostname) > GBOX_MAX_HOSTNAME_LEN)
	{
		cs_log("error, no/invalid hostname '%s' configured in oscam.conf!",
			cfg.gbox_hostname ? cfg.gbox_hostname : "");
		return -1;
	}

	if(!cfg.gbox_password)
	{
		cs_log("error, 'my_password' not configured in oscam.conf!");
		return -1;
	}

	if(!cfg.gbox_reconnect || cfg.gbox_reconnect > GBOX_MAX_RECONNECT || cfg.gbox_reconnect < GBOX_MIN_RECONNECT)
	{
		cs_log("Invalid 'gbox_reconnect = %d' Using default: %d sec", cfg.gbox_reconnect, DEFAULT_GBOX_RECONNECT);
		cfg.gbox_reconnect = DEFAULT_GBOX_RECONNECT;
	}

	local_gbox.password = cfg.gbox_password;
	local_gbox.id = gbox_convert_password_to_id(local_gbox.password);

	if(!local_gbox.id)
	{
		cs_log("invalid 'my_password' %08X -> local gbox id: %04X, choose another 'my_password'",
				cfg.gbox_password, local_gbox.id);
		return -1;
	}

	for(i = 0; i < CS_MAXPORTS; i++)
	{
		if(!cfg.gbox_port[i])
		{
			cs_log("we are online - %d port(s) to monitor", i);
			break;
		}
	}

	gbox_write_version();

	return 1;
}

static int8_t gbox_init_local(struct s_client *cli)
{
	bool just_initialized = false;
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	if(!local_gbox_initialized)
	{
		local_gbox_initialized = init_local_gbox();
		if(local_gbox_initialized < 0)
		{
			cs_log("local gbox initialization failed");
		}
		just_initialized = true;
	}
	int8_t ret = local_gbox_initialized;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	if(just_initialized)
	{
		write_msg_info(cli, MSGID_GBOXONL, 0, ret == 1);
	}
	return ret;
}

static int32_t gbox_peer_init(struct s_client *cli)
{
	if(!cli || cli->typ != 'p' || !cli->reader)
	{
		cs_log("error, wrong call to gbox_peer_init!");
		return -1;
	}

	if(gbox_init_local(cli) != 1)
	{
		return -1;
	}

	struct gbox_peer *peer;
	if(!cs_malloc(&peer, sizeof(struct gbox_peer)))
	{
		return -1;
	}

	struct s_reader *rdr = cli->reader;
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	cli->gbox = peer;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);

	peer->gbox.password = a2i(rdr->r_pwd, 4);
	//cs_log_dbg(D_READER,"peer-reader-label: %s peer-reader-password: %s", cli->reader->label, rdr->r_pwd);
	peer->gbox.id = gbox_convert_password_to_id(peer->gbox.password);

	if (get_gbox_proxy(peer->gbox.id) || peer->gbox.id == NO_GBOX_ID || peer->gbox.id == local_gbox.id)
	{
		cs_log("error, double/invalid gbox id: %04X", peer->gbox.id);
		return -1;
	}
	cs_lock_create(__func__, &peer->lock, "gbox_lock", 5000);

	gbox_clear_peer(peer);

	cli->gbox_peer_id = peer->gbox.id;

	cli->pfd = 0;
	cli->crypted = 1;

	rdr->card_status = CARD_NEED_INIT;
	rdr->tcp_connected = 0;

	set_null_ip(&cli->ip);

	if((cli->udp_fd = cs_socket(SOCK_DGRAM, IPPROTO_UDP)) < 0)
	{
		cs_log("socket creation failed (errno=%d %s)", errno, strerror(errno));
		cli->udp_fd = 0;
		cs_disconnect_client(cli);
		return -1;
	}

	int32_t opt = 1;
	setsockopt(cli->udp_fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));

	set_so_reuseport(cli->udp_fd);

	set_socket_priority(cli->udp_fd, cfg.netprio);

	memset((char *)&cli->udp_sa, 0, sizeof(cli->udp_sa));
	cli->udp_sa_len = 0;

	cli->port = rdr->r_port;
	// UDP socket setup is local; DNS is retried by the initial-hello worker.
	cli->pfd = cli->udp_fd;

	if(!cli->reader->gbox_maxecmsend)
	{
		cli->reader->gbox_maxecmsend = DEFAULT_GBOX_MAX_ECM_SEND;
	}

	if(!cli->reader->gbox_maxdist)
	{
		cli->reader->gbox_maxdist = DEFAULT_GBOX_MAX_DIST;
	}

	// value > GBOX_MAXHOPS not allowed in gbox network
	if(cli->reader->gbox_reshare > GBOX_MAXHOPS)
	{
		cli->reader->gbox_reshare = GBOX_MAXHOPS;
	}

	if(cli->reader->gbox_cccam_reshare > GBOX_MAXHOPS)
	{
		cli->reader->gbox_cccam_reshare = GBOX_MAXHOPS;
	}

	return 0;
}

int32_t gbox_build_here_packet(uint8_t *outbuf, size_t outbuf_sz, uint32_t peer_password, uint32_t local_password, const char *hostname)
{
	if(!outbuf || outbuf_sz < 12)
		{ return -1; }

	size_t max_hostname_len = outbuf_sz - 12;
	if(max_hostname_len > GBOX_MAX_HOSTNAME_LEN)
		{ max_hostname_len = GBOX_MAX_HOSTNAME_LEN; }

	size_t hostname_len = hostname ? cs_strlen(hostname) : 0;
	if(hostname_len > max_hostname_len)
		{ hostname_len = max_hostname_len; }

	gbox_message_header(outbuf, MSG_HERE, peer_password, local_password);
	outbuf[0xA] = cfg.gbox_my_vers;
	outbuf[0xB] = gbox_get_my_cpu_api();
	if(hostname_len > 0)
		{ memcpy(&outbuf[0xC], hostname, hostname_len); }

	return (int32_t)(hostname_len + 0xC);
}

static void gbox_send_HERE(struct s_client *cli)
{
	if(!cli || !cli->gbox || !cli->reader)
		{ return; }

	struct gbox_peer *peer = cli->gbox;
	uint8_t outbuf[GBOX_HERE_BUF_SIZE];
	uint32_t failed_gen = 0;
	int32_t len = gbox_build_here_packet(outbuf, sizeof(outbuf), peer->gbox.password, local_gbox.password, cli->reader->device);
	if(len < 0)
		{ return; }

	int8_t rc = gbox_send_ex(cli, outbuf, len, false, &failed_gen);
	if(rc == 0)
	{
		if(cfg.log_hello)
			{ cs_log("<- send Keep Alive MSG HERE to boxid: %04X - %s", peer->gbox.id, cli->reader->label); }
		else
			{ cs_log_dbg(D_READER,"<- send Keep Alive MSG HERE to boxid: %04X - %s", peer->gbox.id, cli->reader->label); }
		cs_log_dump_dbg(D_READER, outbuf, len, "<- send HERE?, (len=%d):", len);
	}
#ifdef IPV6SUPPORT
	else if(rc == -2)
	{
		gbox_note_ipv6_fallback(peer, GBOX_FB_HERE, failed_gen);
	}
#else
	(void)failed_gen;
#endif
}

uint8_t k = 0;
void gbox_send_idle_msg(void)
{
	if(k > 8) //10s
	{
		struct s_client *cl;

		cs_readlock(__func__, &clientlist_lock);
		for(cl = first_client; cl; cl = cl->next)
		{
			struct gbox_peer *peer = cl->gbox;
			if(peer && cl->typ == 'p' && cl->gbox_peer_id != NO_GBOX_ID && !cl->kill &&
				!check_peer_ignored(cl->gbox_peer_id) && cl->reader && cl->reader->send_offline_cmd)
			{
				SAFE_MUTEX_LOCK(&local_gbox_init_lock);
				bool is_offline = !peer->online;
				if(is_offline)
					{ peer->pending_work |= GBOX_WORK_SEND_HERE; }
				SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
				if(is_offline)
					{ add_job(cl, ACTION_READER_GBOX_HELLO, NULL, 0); }
			}
		}
		cs_readunlock(__func__, &clientlist_lock);
		k = 0;
	}
	else { k++; }
}

static void gbox_init_local_cards(void)
{
	gbox_add_local_cards();
}

#ifdef IPV6SUPPORT
static void gbox_run_ipv6_fallback(struct s_client *cl, uint8_t fb_mask, uint32_t failed_gen)
{
	// Always runs on the owning reader worker thread.
	if(!cl || cl->kill || !cl->gbox || !cl->reader || !fb_mask)
		{ return; }

	struct gbox_peer *peer = cl->gbox;
	struct s_reader *rdr = cl->reader;
	if(!rdr->enable)
		{ return; }

	char rdr_device[128];
	cs_strncpy(rdr_device, rdr->device, sizeof(rdr_device));
	int32_t rdr_port = rdr->r_port;
	bool rdr_ipv4force = (rdr->ipv4force != 0);
	if(rdr_ipv4force || rdr_port <= 0 || rdr_port > 65535)
		{ return; }

	IN_ADDR_T cur_ip;
	uint32_t cur_gen;
	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	IP_ASSIGN(cur_ip, cl->ip);
	cur_gen = peer->addr_gen;
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

	bool cur_is_v4 = IP_ISSET(cur_ip) && (IN6_IS_ADDR_V4MAPPED(&cur_ip) || IN6_IS_ADDR_V4COMPAT(&cur_ip));
	// Do not overwrite a newer IPv6 destination established after the failed send.
	if(!cur_is_v4 && !gbox_ipv6_fb_can_switch(cur_is_v4, cur_gen, failed_gen))
		{ return; }

	IN_ADDR_T v4_ip = get_null_ip();
	struct SOCKADDR dst_sa;
	socklen_t dst_sa_len = 0;

	if(!cur_is_v4)
	{
		if(!gbox_resolve_family(rdr_device, AF_INET, NULL, &v4_ip, NULL) || !IP_ISSET(v4_ip))
			{ return; }
		dst_sa_len = cs_sockaddr(&dst_sa, &v4_ip, (uint16_t)rdr_port);
		if(!dst_sa_len)
			{ return; }
	}

	cs_writelock(__func__, &peer->lock);
	if(!cl->kill && cl->reader == rdr && rdr->enable &&
		gbox_reader_cfg_matches(rdr->device, rdr->r_port, rdr->ipv4force != 0, rdr_device, rdr_port, rdr_ipv4force))
	{
		bool ready_v4 = false;
		bool switched = false;
		SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
		bool now_is_v4 = IP_ISSET(cl->ip) && (IN6_IS_ADDR_V4MAPPED(&cl->ip) || IN6_IS_ADDR_V4COMPAT(&cl->ip));
		if(now_is_v4)
		{
			ready_v4 = true;
		}
		else if(gbox_ipv6_fb_can_switch(now_is_v4, peer->addr_gen, failed_gen) && dst_sa_len)
		{
			IP_ASSIGN(cl->ip, v4_ip);
			cl->udp_sa = dst_sa;
			cl->udp_sa_len = dst_sa_len;
			peer->prefer_ipv4 = 1;
			peer->dest_confirmed = 0;
			peer->unanswered_hellos = 0;
			peer->addr_gen++;
			ready_v4 = true;
			switched = true;
		}
		SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

		if(switched)
		{
			cs_log("IPv6 send to %s failed, falling back to IPv4 %s", rdr->label, cs_inet_ntoa(v4_ip));
		}

		if(ready_v4)
		{
			if(fb_mask & GBOX_FB_HELLOR)
				{ gbox_send_hello(cl, GBOX_STAT_HELLOR, NULL); }
			if(fb_mask & GBOX_FB_HELLOS)
				{ gbox_send_hello(cl, GBOX_STAT_HELLOS, NULL); }
			if(fb_mask & GBOX_FB_HELLOL)
				{ gbox_send_hello(cl, GBOX_STAT_HELLOL, NULL); }
			if(fb_mask & GBOX_FB_CHECKCODE)
				{ gbox_send_my_checkcode(cl); }
			if(fb_mask & GBOX_FB_HERE)
				{ gbox_send_HERE(cl); }
			if(fb_mask & GBOX_FB_GOODBYE)
				{ gbox_send_goodbye(cl); }
		}
	}
	cs_writeunlock(__func__, &peer->lock);
}
#endif

static void gbox_retry_offline_hello(struct s_client *proxy, bool require_no_user)
{
	// Always runs on the owning reader worker thread.
	if(!proxy || proxy->kill || !proxy->gbox || !proxy->reader || !proxy->reader->enable)
		{ return; }

	struct s_reader *rdr = proxy->reader;
	struct gbox_peer *peer = proxy->gbox;
	char rdr_device[128];
	cs_strncpy(rdr_device, rdr->device, sizeof(rdr_device));
	int32_t rdr_port = rdr->r_port;
#ifdef IPV6SUPPORT
	bool rdr_ipv4force = (rdr->ipv4force != 0);
#else
	bool rdr_ipv4force = false;
#endif
	IN_ADDR_T prev_ip;
	uint8_t prefer_ipv4;
	uint32_t gen;

	SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
	IP_ASSIGN(prev_ip, proxy->ip);
	prefer_ipv4 = peer->prefer_ipv4;
	gen = peer->addr_gen;
	SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

	IN_ADDR_T peer_ip = get_null_ip();
#ifdef IPV6SUPPORT
	if(!rdr_ipv4force && cs_ipv6_available())
	{
		// On dual-stack hosts, alternate address family if the other family also resolves.
		uint8_t alt_v4 = !prefer_ipv4;
		if(gbox_resolve_family(rdr_device, alt_v4 ? AF_INET : AF_INET6, NULL, &peer_ip, NULL))
		{
			prefer_ipv4 = alt_v4;
		}
		else
		{
			gbox_resolve_host_ip(rdr_device, rdr_ipv4force, prefer_ipv4, &prev_ip, &peer_ip, false);
		}
	}
	else
#endif
	{
		gbox_resolve_host_ip(rdr_device, rdr_ipv4force, prefer_ipv4, &prev_ip, &peer_ip, false);
	}

	struct SOCKADDR dst_sa;
	socklen_t dst_sa_len = 0;
	if(IP_ISSET(peer_ip) && rdr_port > 0 && rdr_port <= 65535)
	{
		dst_sa_len = cs_sockaddr(&dst_sa, &peer_ip, (uint16_t)rdr_port);
	}

	bool ipv6_fallback = false;
	uint32_t failed_gen = 0;

	cs_writelock(__func__, &peer->lock);
	bool cfg_ok = (!proxy->kill && proxy->reader == rdr && rdr->enable);
	if(cfg_ok)
	{
#ifdef IPV6SUPPORT
		bool cur_ipv4force = (rdr->ipv4force != 0);
#else
		bool cur_ipv4force = false;
#endif
		cfg_ok = gbox_reader_cfg_matches(rdr->device, rdr->r_port, cur_ipv4force, rdr_device, rdr_port, rdr_ipv4force);
	}
	if(cfg_ok)
	{
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		bool still_offline = !peer->online && (!require_no_user || !peer->my_user);
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		if(still_offline)
		{
			if(dst_sa_len)
			{
				SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
				if(peer->addr_gen == gen)
				{
					if(!IP_EQUAL(peer_ip, prev_ip))
					{
						cs_log("%s: resolved ip=%s", rdr_device, cs_inet_ntoa(peer_ip));
						peer->dest_confirmed = 0;
						peer->unanswered_hellos = 0;
					}
					IP_ASSIGN(proxy->ip, peer_ip);
					proxy->udp_sa = dst_sa;
					proxy->udp_sa_len = dst_sa_len;
					peer->prefer_ipv4 = prefer_ipv4;
					peer->addr_gen++;
				}
				SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
			}
			ipv6_fallback = gbox_send_hello(proxy, GBOX_STAT_HELLOL, &failed_gen);
		}
	}
	cs_writeunlock(__func__, &peer->lock);

#ifdef IPV6SUPPORT
	if(ipv6_fallback)
		{ gbox_run_ipv6_fallback(proxy, GBOX_FB_HELLOL, failed_gen); }
#else
	(void)ipv6_fallback;
	(void)failed_gen;
#endif
}

static void gbox_send_online_keepalive(struct s_client *proxy)
{
	// Always runs on the owning reader worker thread.
	if(!proxy || proxy->kill || !proxy->gbox || !proxy->reader || !proxy->reader->enable)
		{ return; }

	struct gbox_peer *peer = proxy->gbox;
	struct s_reader *rdr = proxy->reader;
	char rdr_device[128];
	cs_strncpy(rdr_device, rdr->device, sizeof(rdr_device));
	int32_t rdr_port = rdr->r_port;
#ifdef IPV6SUPPORT
	bool rdr_ipv4force = (rdr->ipv4force != 0);
#else
	bool rdr_ipv4force = false;
#endif
	if(!gbox_refresh_peer_addr(proxy, false, rdr_device, rdr_port, rdr_ipv4force))
		{ return; }

	bool ipv6_fallback = false;
	uint32_t failed_gen = 0;
	cs_writelock(__func__, &peer->lock);
	bool proxy_alive = (!proxy->kill && proxy->reader == rdr);
#ifdef IPV6SUPPORT
	bool cur_ipv4force = (proxy_alive && rdr->ipv4force != 0);
#else
	bool cur_ipv4force = false;
#endif
	if(gbox_keepalive_can_send(proxy_alive, proxy_alive && rdr->enable, peer->online != 0,
		proxy_alive ? rdr->device : NULL, proxy_alive ? rdr->r_port : 0, cur_ipv4force,
		rdr_device, rdr_port, rdr_ipv4force))
	{
		ipv6_fallback = gbox_send_hello(proxy, GBOX_STAT_HELLOS, &failed_gen);
	}
	cs_writeunlock(__func__, &peer->lock);

#ifdef IPV6SUPPORT
	if(ipv6_fallback)
		{ gbox_run_ipv6_fallback(proxy, GBOX_FB_HELLOS, failed_gen); }
#else
	(void)ipv6_fallback;
	(void)failed_gen;
#endif
}

static enum gbox_hello_retry_action gbox_get_reader_hello_action(struct s_client *cli)
{
	if(!cli || cli->kill || !cli->init_done || !cli->reader || !cli->reader->enable || cli->reader->typ != R_GBOX || !cli->gbox || cli->pfd <= 0)
	{
		return GBOX_RETRY_NONE;
	}
	struct gbox_peer *peer = cli->gbox;
	uint8_t requested, initialized;
	int8_t online;
	struct s_client *my_user;
	time_t last_hello;
	uint8_t ipv6_fallback_tried;
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	requested = initial_hello_requested;
	initialized = peer->initialized;
	online = peer->online;
	my_user = peer->my_user;
	last_hello = peer->last_hello;
	ipv6_fallback_tried = peer->ipv6_fallback_tried;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);

	if(!requested)
		{ return GBOX_RETRY_NONE; }

	bool ipv4force = false;
	bool ipv6_avail = false;
	bool cur_ip_is_v6 = false;
#ifdef IPV6SUPPORT
	ipv4force = (cli->reader->ipv4force != 0);
	ipv6_avail = cs_ipv6_available();
	if(initialized && !online && !my_user && !ipv4force && ipv6_avail && !ipv6_fallback_tried)
	{
		IN_ADDR_T cur_ip = gbox_get_peer_ip(cli);
		cur_ip_is_v6 = IP_ISSET(cur_ip) && !IN6_IS_ADDR_V4MAPPED(&cur_ip) && !IN6_IS_ADDR_V4COMPAT(&cur_ip);
	}
#endif
	int64_t elapsed = llabs((int64_t)time(NULL) - (int64_t)last_hello);
	int64_t reconnect = cfg.gbox_reconnect ? (int64_t)cfg.gbox_reconnect : DEFAULT_GBOX_RECONNECT;
	return gbox_eval_hello_retry(initialized != 0, online != 0, my_user != NULL,
		check_peer_ignored(cli->gbox_peer_id) != 0, ipv4force, ipv6_avail,
		cur_ip_is_v6, ipv6_fallback_tried != 0, elapsed, reconnect);
}

int8_t gbox_reader_hello_pending(struct s_client *cli)
{
	if(cli && !cli->kill && cli->reader && cli->reader->typ == R_GBOX && cli->gbox)
	{
		struct gbox_peer *peer = cli->gbox;
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		bool pending = (peer->reconnect_state.req_seq > peer->reconnect_state.done_seq || peer->pending_work != 0);
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
		if(pending)
			{ return 1; }
	}
	enum gbox_hello_retry_action action = gbox_get_reader_hello_action(cli);
	if(action == GBOX_RETRY_NONE)
		{ return 0; }
	if(action == GBOX_RETRY_INIT)
	{
		struct timeb now;
		cs_ftime(&now);
		return comp_timeb(&now, &cli->reader->tcp_block_connect_till) >= 0;
	}
	return 1;
}

void gbox_send_reader_hello(struct s_client *cli)
{
	// This job runs after reader_init(), on the reader's own worker.
	if(!cli || !cli->reader || cli->reader->typ != R_GBOX || !cli->gbox)
		{ return; }

	struct gbox_peer *peer = cli->gbox;
	bool handled_work = false;

	for(;;)
	{
		if(cli->kill || !cli->reader)
			{ return; }

		uint32_t reconnect_seq = 0;
		bool reconnect_ipchange = false;
		uint32_t reconnect_manual = 0;
		bool reconnect_has_meta = false;
		bool reconnect_has_adopt = false;
		struct gbox_adopt_target reconnect_adopt;
		bool do_reconnect = false;
		uint8_t work = 0;
#ifdef IPV6SUPPORT
		uint8_t fb_mask = 0;
		uint32_t fb_gen = 0;
#endif

		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		do_reconnect = gbox_reconnect_claim_ex(&peer->reconnect_state, &reconnect_seq, &reconnect_ipchange,
			&reconnect_manual, &reconnect_has_meta, &reconnect_has_adopt, &reconnect_adopt);
		if(!do_reconnect)
		{
			work = peer->pending_work;
			peer->pending_work = 0;
#ifdef IPV6SUPPORT
			fb_mask = peer->ipv6_fallback_mask;
			fb_gen = peer->ipv6_fallback_gen;
			peer->ipv6_fallback_mask = 0;
#endif
		}
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);

		if(do_reconnect)
		{
			handled_work = true;
			gbox_reconnect_peer_run(cli, reconnect_seq, reconnect_ipchange, reconnect_manual,
				reconnect_has_meta, reconnect_has_adopt, reconnect_has_meta ? &reconnect_adopt : NULL);
			continue;
		}

		if(!work)
			{ break; }

		handled_work = true;
#ifdef IPV6SUPPORT
		if((work & GBOX_WORK_IPV6_FALLBACK) && fb_mask)
		{
			gbox_run_ipv6_fallback(cli, fb_mask, fb_gen);
		}
#endif
		if(work & GBOX_WORK_OFFLINE_HELLO)
		{
			gbox_retry_offline_hello(cli, false);
		}
		if(work & GBOX_WORK_ONLINE_HELLO)
		{
			gbox_send_online_keepalive(cli);
		}
		if(work & GBOX_WORK_CRD_UPDATE)
		{
			bool ipv6_fb = false;
			uint32_t failed_gen = 0;
			cs_writelock(__func__, &peer->lock);
			if(!cli->kill && cli->reader && cli->reader->enable && peer->online)
			{
				ipv6_fb = gbox_send_hello(cli, GBOX_STAT_HELLOS, &failed_gen);
				cli->last = time((time_t *)0);
			}
			cs_writeunlock(__func__, &peer->lock);
#ifdef IPV6SUPPORT
			if(ipv6_fb)
				{ gbox_run_ipv6_fallback(cli, GBOX_FB_HELLOS, failed_gen); }
#else
			(void)ipv6_fb;
			(void)failed_gen;
#endif
		}
		if(work & GBOX_WORK_DELAYED_CRD_UPD)
		{
			bool ipv6_fb = false;
			uint32_t failed_gen = 0;
			cs_writelock(__func__, &peer->lock);
			bool send_delayed = false;
			if(!cli->kill && cli->reader && cli->reader->enable)
			{
				SAFE_MUTEX_LOCK(&local_gbox_init_lock);
				if(peer->online && peer->authstat == 1)
				{
					peer->authstat = 2;
					send_delayed = true;
				}
				SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			}
			if(send_delayed)
			{
				ipv6_fb = gbox_send_hello(cli, GBOX_STAT_HELLOS, &failed_gen);
			}
			cs_writeunlock(__func__, &peer->lock);
#ifdef IPV6SUPPORT
			if(ipv6_fb)
				{ gbox_run_ipv6_fallback(cli, GBOX_FB_HELLOS, failed_gen); }
#else
			(void)ipv6_fb;
			(void)failed_gen;
#endif
		}
		if(work & GBOX_WORK_SEND_HERE)
		{
			cs_writelock(__func__, &peer->lock);
			if(!cli->kill && cli->reader && cli->reader->enable && !peer->online && cli->reader->send_offline_cmd)
				{ gbox_send_HERE(cli); }
			cs_writeunlock(__func__, &peer->lock);
		}
	}

	if(handled_work)
		{ return; }

	enum gbox_hello_retry_action action = gbox_get_reader_hello_action(cli);
	if(action == GBOX_RETRY_NONE) { return; }
	struct s_reader *rdr = cli->reader;

	if(action == GBOX_RETRY_INIT)
	{
		struct timeb now;
		cs_ftime(&now);
		if(comp_timeb(&now, &rdr->tcp_block_connect_till) < 0)
			{ return; }

		char rdr_device[128];
		cs_strncpy(rdr_device, rdr->device, sizeof(rdr_device));
		int32_t rdr_port = rdr->r_port;
#ifdef IPV6SUPPORT
		bool rdr_ipv4force = (rdr->ipv4force != 0);
#else
		bool rdr_ipv4force = false;
#endif
		if(rdr_port <= 0 || rdr_port > 65535)
		{
			block_connect(rdr);
			return;
		}

		IN_ADDR_T prev_ip;
		uint8_t prefer_ipv4;
		uint32_t gen;
		SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
		IP_ASSIGN(prev_ip, cli->ip);
		prefer_ipv4 = peer->prefer_ipv4;
		gen = peer->addr_gen;
		SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

		IN_ADDR_T peer_ip = get_null_ip();
		if(!gbox_resolve_host_ip(rdr_device, rdr_ipv4force, prefer_ipv4, &prev_ip, &peer_ip, true))
		{
			block_connect(rdr);
			return;
		}
		struct SOCKADDR dst_sa;
		socklen_t dst_sa_len = cs_sockaddr(&dst_sa, &peer_ip, (uint16_t)rdr_port);
		if(!dst_sa_len)
		{
			cs_log("cannot build destination address for %s (%s:%d): %s",
				rdr->label, cs_inet_ntoa(peer_ip), rdr_port, strerror(errno));
			block_connect(rdr);
			return;
		}
		bool cfg_ok = (!cli->kill && cli->reader == rdr);
		if(cfg_ok)
		{
#ifdef IPV6SUPPORT
			bool cur_ipv4force = (rdr->ipv4force != 0);
#else
			bool cur_ipv4force = false;
#endif
			cfg_ok = gbox_reader_cfg_matches(rdr->device, rdr->r_port, cur_ipv4force, rdr_device, rdr_port, rdr_ipv4force);
		}
		if(!cfg_ok)
			{ return; }

		if(!IP_EQUAL(peer_ip, prev_ip))
		{
			cs_log("%s: resolved ip=%s", rdr_device, cs_inet_ntoa(peer_ip));
		}
		SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
		if(peer->addr_gen == gen)
		{
			IP_ASSIGN(cli->ip, peer_ip);
			cli->udp_sa = dst_sa;
			cli->udp_sa_len = dst_sa_len;
			peer->addr_gen++;
		}
		SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

		clear_block_delay(rdr);
		if(gbox_get_reader_hello_action(cli) != GBOX_RETRY_INIT) { return; }
		cs_log("proxy %s (fd=%d, peer id=%04X, my id=%04X, my hostname=%s, peer's listen port=%d)",
			rdr_device, cli->udp_fd, peer->gbox.id, local_gbox.id, cfg.gbox_hostname, rdr_port);

		pthread_once(&local_gbox_cards_once, gbox_init_local_cards);
		start_gbx_ticker();
		bool ipv6_fallback = false;
		uint32_t failed_gen = 0;
		cs_writelock(__func__, &peer->lock);
		bool send_ok = (!cli->kill && cli->reader == rdr && rdr->enable);
		if(send_ok)
		{
#ifdef IPV6SUPPORT
			bool cur_ipv4force = (rdr->ipv4force != 0);
#else
			bool cur_ipv4force = false;
#endif
			send_ok = gbox_reader_cfg_matches(rdr->device, rdr->r_port, cur_ipv4force, rdr_device, rdr_port, rdr_ipv4force);
		}
		if(send_ok)
		{
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			peer->initialized = 1;
			peer->last_hello = time(NULL);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			ipv6_fallback = gbox_send_hello(cli, GBOX_STAT_HELLOL, &failed_gen);
		}
		cs_writeunlock(__func__, &peer->lock);
#ifdef IPV6SUPPORT
		if(ipv6_fallback)
			{ gbox_run_ipv6_fallback(cli, GBOX_FB_HELLOL, failed_gen); }
#else
		(void)ipv6_fallback;
		(void)failed_gen;
#endif
		return;
	}

#ifdef IPV6SUPPORT
	if(action == GBOX_RETRY_IPV6_FALLBACK)
	{
		// Fast IPv6 -> IPv4 fallback for dual-stack hosts whose peer only answers on IPv4.
		char rdr_device[128];
		cs_strncpy(rdr_device, rdr->device, sizeof(rdr_device));
		int32_t rdr_port = rdr->r_port;
		bool rdr_ipv4force = (rdr->ipv4force != 0);
		if(rdr_ipv4force || rdr_port <= 0 || rdr_port > 65535)
			{ return; }

		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		peer->ipv6_fallback_tried = 1;
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);

		uint32_t gen;
		SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
		gen = peer->addr_gen;
		SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);

		IN_ADDR_T v4_ip = get_null_ip();
		if(!gbox_resolve_family(rdr_device, AF_INET, NULL, &v4_ip, NULL))
			{ return; }
		struct SOCKADDR dst_sa;
		socklen_t dst_sa_len = cs_sockaddr(&dst_sa, &v4_ip, (uint16_t)rdr_port);
		if(!dst_sa_len)
			{ return; }

		cs_writelock(__func__, &peer->lock);
		if(!cli->kill && cli->reader == rdr && rdr->enable &&
			gbox_reader_cfg_matches(rdr->device, rdr->r_port, rdr->ipv4force != 0, rdr_device, rdr_port, rdr_ipv4force))
		{
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			bool still_offline = !peer->online && !peer->my_user;
			if(still_offline)
				{ peer->last_hello = time(NULL); }
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
			if(still_offline)
			{
				bool switched = false;
				SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
				if(peer->addr_gen == gen)
				{
					IP_ASSIGN(cli->ip, v4_ip);
					cli->udp_sa = dst_sa;
					cli->udp_sa_len = dst_sa_len;
					peer->prefer_ipv4 = 1;
					peer->dest_confirmed = 0;
					peer->unanswered_hellos = 0;
					peer->addr_gen++;
					switched = true;
				}
				SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
				if(switched)
				{
					cs_log("no reply from %s over IPv6, trying IPv4 %s", rdr->label, cs_inet_ntoa(v4_ip));
					gbox_send_hello(cli, GBOX_STAT_HELLOL, NULL);
				}
			}
		}
		cs_writeunlock(__func__, &peer->lock);
		return;
	}
#endif

	// Periodic offline HelloL retry while no inbound peer client exists yet.
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	peer->last_hello = time(NULL);
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	gbox_retry_offline_hello(cli, true);
}

void gbox_send_init_hello(void)
{
	struct s_client *cl;
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	initial_hello_requested = 1;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	cs_readlock(__func__, &clientlist_lock);
	for(cl = first_client; cl; cl = cl->next)
	{
		// The worker may still be initializing, so do not inspect cl->gbox or cl->typ.
		if(cl->reader && cl->reader->typ == R_GBOX && cl->reader->enable && cl->reader->client == cl)
		{
			add_job(cl, ACTION_READER_GBOX_HELLO, NULL, 0);
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
}

static void gbox_peer_idle (struct s_client *cl)
{
	uint32_t ptime_elapsed, etime_elapsed;
	struct s_client *proxy = get_gbox_proxy(cl->gbox_peer_id);

	if (proxy && proxy->gbox)
	{
		struct gbox_peer *peer = proxy->gbox;
		etime_elapsed = llabs(cl->lastecm - time(NULL));

		if (llabs(proxy->last - time(NULL)) > etime_elapsed)
		{
			ptime_elapsed = etime_elapsed;
		}
		else
		{
			ptime_elapsed = llabs(proxy->last - time(NULL));
		}

		if (ptime_elapsed > (cfg.gbox_reconnect *2) && cl->gbox_peer_id != NO_GBOX_ID)
		{
			// gbox peer apparently died without saying goodnight
			cs_writelock(__func__, &peer->lock);

			if (!proxy->kill && proxy->reader && peer->online)
			{
				IN_ADDR_T proxy_ip = gbox_get_peer_ip(proxy);
				disable_remm(cl);
				cs_log("Lost connection to: %s %s - taking peer %04X %s offline",
					proxy->reader->device, cs_inet_ntoa(proxy_ip), cl->gbox_peer_id, username(cl));

				cs_log_dbg(D_READER, "time since last proxy activity: %d sec > %d => lost connection - taking peer %04X - %s offline",
					ptime_elapsed, cfg.gbox_reconnect *2, cl->gbox_peer_id, username(cl));

				write_msg_info(proxy, MSGID_LOSTCONNECT, 0, 0);
				gbox_reinit_proxy(proxy);
				gbox_write_share_cards_info();
				gbox_update_my_checkcode();
			}
			cs_writeunlock(__func__, &peer->lock);
		}

		if (etime_elapsed > cfg.gbox_reconnect && cl->gbox_peer_id != NO_GBOX_ID &&
			!proxy->kill && proxy->reader && proxy->reader->enable && !check_peer_ignored(cl->gbox_peer_id))
		{
			SAFE_MUTEX_LOCK(&local_gbox_init_lock);
			bool is_online = (peer->online != 0);
			SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);

			if (!is_online)
			{
				cs_log_dbg(D_READER, "%04X - %s -> offline - time since last ecm / proxy_act: %d sec / %d sec => trigger HELLOL",
					cl->gbox_peer_id, username(cl), etime_elapsed, ptime_elapsed);
				gbox_schedule_peer_work(cl->gbox_peer_id, GBOX_WORK_OFFLINE_HELLO);
			}
			else
			{
				cs_log_dbg(D_READER, "%04X - %s -> online - time since last ecm /proxy activity: %d sec / %d sec => trigger keepalive HELLOS",
					cl->gbox_peer_id, username(cl), etime_elapsed, ptime_elapsed);
				gbox_schedule_peer_work(cl->gbox_peer_id, GBOX_WORK_ONLINE_HELLO);
			}
		}
	}
	cl->last = time((time_t *)0);
}

int32_t gbox_build_goodnight_packet(uint8_t *outbuf, size_t outbuf_sz, uint32_t peer_password, uint32_t local_password, const char *hostname)
{
	if(!outbuf || outbuf_sz < 22)
		{ return -1; }

	size_t max_hostname_len = outbuf_sz - 22;
	if(max_hostname_len > GBOX_MAX_HOSTNAME_LEN)
		{ max_hostname_len = GBOX_MAX_HOSTNAME_LEN; }

	size_t hostname_len = hostname ? cs_strlen(hostname) : 0;
	if(hostname_len > max_hostname_len)
		{ hostname_len = max_hostname_len; }

	gbox_message_header(outbuf, MSG_HELLO, peer_password, local_password);
	outbuf[10] = 0x01;
	outbuf[11] = 0x80;
	memset(&outbuf[12], 0xff, 7);
	outbuf[19] = cfg.gbox_my_vers;
	outbuf[20] = gbox_get_my_cpu_api();
	if(hostname_len > 0)
		{ memcpy(&outbuf[21], hostname, hostname_len); }
	outbuf[21 + hostname_len] = (uint8_t)hostname_len;

	return (int32_t)(hostname_len + 22);
}

struct gbox_goodnight_target
{
	uint16_t peer_id;
	uint32_t peer_password;
	int32_t udp_fd;
	int32_t r_port;
	bool ipv4force;
	char device[128];
	char label[64];
	IN_ADDR_T dst_ip;
};

void gbox_send_good_night(void)
{
	struct gbox_goodnight_target stack_targets[16];
	struct gbox_goodnight_target *targets = stack_targets;
	size_t matched = 0;
	size_t target_count = 0;
	struct s_client *cli;

	gbox_free_cardlist();
	cs_readlock(__func__, &clientlist_lock);
	for(cli = first_client; cli; cli = cli->next)
	{
		if(cli->gbox && cli->typ == 'p' && cli->gbox_peer_id != NO_GBOX_ID && !cli->kill && cli->reader)
			{ matched++; }
	}
	if(matched > ARRAY_SIZE(stack_targets))
	{
		if(!cs_malloc(&targets, matched * sizeof(*targets)))
		{
			targets = stack_targets;
			matched = ARRAY_SIZE(stack_targets);
		}
	}
	if(matched)
	{
		for(cli = first_client; cli && target_count < matched; cli = cli->next)
		{
			if(cli->gbox && cli->typ == 'p' && cli->gbox_peer_id != NO_GBOX_ID && !cli->kill && cli->reader)
			{
				struct gbox_peer *peer = cli->gbox;
				SAFE_MUTEX_LOCK(&local_gbox_init_lock);
				bool was_online = (peer->online != 0);
				if(was_online)
				{
					peer->online = 0;
					peer->authstat = 0;
				}
				SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
				if(!was_online)
					{ continue; }

				struct gbox_goodnight_target *t = &targets[target_count++];
				t->peer_id = peer->gbox.id;
				t->peer_password = peer->gbox.password;
				t->udp_fd = (cli->udp_fd > 0) ? dup(cli->udp_fd) : -1;
				if(cli->udp_fd > 0 && t->udp_fd < 0)
				{
					cs_log_dbg(D_READER, "good night dup(udp_fd) failed for id: %04X (errno=%d %s)",
						t->peer_id, errno, strerror(errno));
				}
				t->r_port = cli->reader->r_port;
#ifdef IPV6SUPPORT
				t->ipv4force = (cli->reader->ipv4force != 0);
#else
				t->ipv4force = false;
#endif
				cs_strncpy(t->device, cli->reader->device, sizeof(t->device));
				cs_strncpy(t->label, cli->reader->label, sizeof(t->label));
				SAFE_MUTEX_LOCK(&gbox_peer_addr_lock);
				IP_ASSIGN(t->dst_ip, cli->ip);
				SAFE_MUTEX_UNLOCK(&gbox_peer_addr_lock);
				cli->reader->tcp_connected = 0;
				cli->reader->card_status = CARD_NEED_INIT;
				cli->reader->last_s = cli->reader->last_g = 0;
			}
		}
	}
	cs_readunlock(__func__, &clientlist_lock);

	size_t i;
	for(i = 0; i < target_count; i++)
	{
		struct gbox_goodnight_target *t = &targets[i];
		uint8_t outbuf[GBOX_GOODNIGHT_BUF_SIZE];
		int32_t len = gbox_build_goodnight_packet(outbuf, sizeof(outbuf), t->peer_password, local_gbox.password, cfg.gbox_hostname);
		if(len > 0 && t->udp_fd >= 0 && t->r_port > 0 && t->r_port <= 65535 && IP_ISSET(t->dst_ip))
		{
			gbox_compress(outbuf, len, &len);
			gbox_encrypt(outbuf, len, t->peer_password);
			struct SOCKADDR dst_sa;
			socklen_t dst_sa_len = cs_sockaddr(&dst_sa, &t->dst_ip, (uint16_t)t->r_port);
			if(dst_sa_len)
			{
				if(sendto(t->udp_fd, outbuf, len, 0, (struct sockaddr *)&dst_sa, dst_sa_len) >= 0)
				{
					cs_log("<- good night to %s:%d id: %04X", t->device, t->r_port, t->peer_id);
				}
				else
				{
					int send_errno = errno;
					bool sent_v4 = false;
#ifdef IPV6SUPPORT
					if(!t->ipv4force && !IN6_IS_ADDR_V4MAPPED(&t->dst_ip) && !IN6_IS_ADDR_V4COMPAT(&t->dst_ip) &&
						gbox_is_ipv6_fallback_errno(send_errno) && t->device[0])
					{
						IN_ADDR_T v4_ip = get_null_ip();
						if(gbox_resolve_family(t->device, AF_INET, NULL, &v4_ip, NULL) && IP_ISSET(v4_ip))
						{
							struct SOCKADDR v4_sa;
							socklen_t v4_sa_len = cs_sockaddr(&v4_sa, &v4_ip, (uint16_t)t->r_port);
							if(v4_sa_len && sendto(t->udp_fd, outbuf, len, 0, (struct sockaddr *)&v4_sa, v4_sa_len) >= 0)
							{
								cs_log("<- good night to %s:%d id: %04X", t->device, t->r_port, t->peer_id);
								sent_v4 = true;
							}
						}
					}
#endif
					if(!sent_v4)
					{
						cs_log_dbg(D_READER, "good night sendto %s:%d id: %04X failed (errno=%d %s)",
							t->device, t->r_port, t->peer_id, send_errno, strerror(send_errno));
					}
				}
			}
		}
		if(t->udp_fd >= 0)
		{
			close(t->udp_fd);
			t->udp_fd = -1;
		}
		remove_peer_crd_file_label(t->label);
	}

	if(target_count > 0)
		{ gbox_write_peer_onl(); }

	if(targets != stack_targets)
		{ NULLFREE(targets); }
}

void gbox_send_goodbye(struct s_client *cli) // indication that requested ECM failed
{
	if (cfg.gbox_my_vers != 0x2A)
	{
		uint8_t outbuf[15];
		uint32_t failed_gen = 0;
		struct gbox_peer *peer = cli->gbox;
		gbox_message_header(outbuf, MSG_GOODBYE, peer->gbox.password, local_gbox.password);
		cs_log_dbg(D_READER,"<- goodbye - requested ecm failed. Send info to requesting boxid: %04X", peer->gbox.id);
		int8_t rc = gbox_send_ex(cli, outbuf, 10, false, &failed_gen);
#ifdef IPV6SUPPORT
		if(rc == -2)
			{ gbox_note_ipv6_fallback(peer, GBOX_FB_GOODBYE, failed_gen); }
#else
		(void)rc;
		(void)failed_gen;
#endif
	}
	else
	{
		return;
	}
}

static void delayed_crd_update(void)
{
	struct s_client *cli;
	time_t now = time(NULL);

	cs_readlock(__func__, &clientlist_lock);
	for(cli = first_client; cli; cli = cli->next)
	{
		if(cli->gbox && cli->typ == 'p' && cli->gbox_peer_id != NO_GBOX_ID && !cli->kill &&
			!check_peer_ignored(cli->gbox_peer_id))
		{
			uint32_t timediff = llabs(cli->last - now);
			struct gbox_peer *peer = cli->gbox;
			if(timediff > 3)
			{
				SAFE_MUTEX_LOCK(&local_gbox_init_lock);
				bool due = (peer->online && peer->authstat == 1);
				if(due)
					{ peer->pending_work |= GBOX_WORK_DELAYED_CRD_UPD; }
				SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
				if(due)
					{ add_job(cli, ACTION_READER_GBOX_HELLO, NULL, 0); }
			}
		}
	}
	cs_readunlock(__func__, &clientlist_lock);
	return;
}

static pthread_t gbx_tick_thread;
static int32_t gbx_tick_active = 0;
static pthread_cond_t gbx_tick_sleep_cond;
static pthread_mutex_t gbx_tick_sleep_cond_mutex;
static pthread_mutex_t gbx_tick_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t gbx_tick_cond_once = PTHREAD_ONCE_INIT;

static void gbx_tick_cond_init_once(void)
{
	cs_pthread_cond_init(__func__, &gbx_tick_sleep_cond_mutex, &gbx_tick_sleep_cond);
}

static void gbx_tick_mutex_init(void)
{
	pthread_once(&gbx_tick_cond_once, gbx_tick_cond_init_once);
}

static void gbx_ticker(void)
{
	char fname[128];
	gbox_build_tmp_fname(fname, sizeof(fname), FILE_GSMS_TXT);

	while(gbx_tick_active)
	{
		if(file_exists(fname) && !cfg.gsms_dis)
		{
			gbox_init_send_gsms();
		}

		startup++;

		delayed_crd_update();

		if(startup % STATS_WRITE_TIME == 0)
			{
				gbox_write_stats();
			}

		gbox_send_idle_msg();

		sleepms_on_cond(__func__, &gbx_tick_sleep_cond_mutex, &gbx_tick_sleep_cond, 1000);
	}
	pthread_exit(NULL);
}

void start_gbx_ticker(void)
{
	int32_t is_active;

	gbx_tick_mutex_init();
	SAFE_MUTEX_LOCK(&gbx_tick_mutex);

	is_active = gbx_tick_active;
	if(!gbx_tick_active)
	{
		gbx_tick_active = 1;
	}

	if(is_active)
	{
		SAFE_MUTEX_UNLOCK(&gbx_tick_mutex);
		return;
	}

	int32_t ret = start_thread("gbox ticker", (void *)&gbx_ticker, NULL, &gbx_tick_thread, 0, 1);
	if(ret)
	{
		gbx_tick_active = 0;
	}

	SAFE_MUTEX_UNLOCK(&gbx_tick_mutex);
}

void stop_gbx_ticker(void)
{
	SAFE_MUTEX_LOCK(&local_gbox_init_lock);
	initial_hello_requested = 0;
	SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	gbx_tick_mutex_init();
	SAFE_MUTEX_LOCK(&gbx_tick_mutex);

	if(gbx_tick_active)
	{
		gbx_tick_active = 0;
		SAFE_COND_SIGNAL(&gbx_tick_sleep_cond);
		SAFE_THREAD_JOIN(gbx_tick_thread, NULL);
	}

	SAFE_MUTEX_UNLOCK(&gbx_tick_mutex);
}

static void gbox_client_cleanup(struct s_client *cl)
{
	if(!cl || cl->typ != 'c' || cl->gbox_peer_id == NO_GBOX_ID)
		{ return; }

	struct s_client *proxy = get_gbox_proxy(cl->gbox_peer_id);
	if(proxy && proxy->gbox)
	{
		struct gbox_peer *peer = proxy->gbox;
		SAFE_MUTEX_LOCK(&local_gbox_init_lock);
		if(peer->my_user == cl)
			{ peer->my_user = NULL; }
		SAFE_MUTEX_UNLOCK(&local_gbox_init_lock);
	}
}

void module_gbox(struct s_module *ph)
{
	int32_t i;

	for(i = 0; i < CS_MAXPORTS; i++)
	{
		if(!cfg.gbox_port[i])
		{
			break;
		}

		ph->ptab.nports++;
		ph->ptab.ports[i].s_port = cfg.gbox_port[i];
	}

	ph->desc = "gbox";
	ph->num = R_GBOX;
	ph->type = MOD_CONN_UDP;
	ph->large_ecm_support = 1;
	ph->listenertype = LIS_GBOX;
	ph->s_handler = gbox_server;
	ph->s_init = gbox_server_init;
	ph->send_dcw = gbox_send_dcw;
	ph->recv = gbox_recv;
	ph->c_init = gbox_peer_init;
	ph->c_send_ecm = gbox_send_ecm;
	ph->c_send_emm = gbox_send_remm_data;
	ph->s_peer_idle = gbox_peer_idle;
	ph->cleanup = gbox_client_cleanup;
}
#endif
