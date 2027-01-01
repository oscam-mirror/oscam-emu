#ifndef MODULE_GBOX_H_
#define MODULE_GBOX_H_

#ifdef MODULE_GBOX

#define NO_GBOX_ID                   0
#define GBOX_MAXHOPS                 8
#define DEFAULT_GBOX_MAX_DIST        2
#define DEFAULT_GBOX_MAX_ECM_SEND    5
#define DEFAULT_GBOX_RESHARE         2
#define DEFAULT_CCC_GBOX_RESHARE     1
#define DEFAULT_GBOX_RECONNECT     180
#define GBOX_MIN_RECONNECT          60
#define GBOX_MAX_RECONNECT         300
#define GBOX_MAX_LOCAL_CARDS        32
#define GBOX_SID_CONFIRM_TIME     3600
#define GBOX_DEFAULT_CW_TIME       500
#define RECEIVE_BUFFER_SIZE       1024
#define MIN_GBOX_MESSAGE_LENGTH     10 // CMD + pw + pw. TODO: Check if is really min
#define MIN_ECM_LENGTH               8
#define STATS_WRITE_TIME            60 // write stats file every 1 min
#define MAX_GBOX_CARDS            1024 // send max. 1024 cards to peer
#define LOCAL_GBOX_MAJOR_VERSION  0x02
#define GBOX_START_TIME             30
#define GBOX_IPV6_FALLBACK_TIME     10
#define GBOX_IPCHANGE_RECONNECT_MIN 10
#define GBOX_VERIFIED_SRC_TTL       60
#define GBOX_DNS_ERR_TTL             5
#define GBOX_DEST_UNCONFIRMED_HELLOS 2
#define GBOX_MAX_HOSTNAME_LEN      128
#define GBOX_HERE_BUF_SIZE         (12 + GBOX_MAX_HOSTNAME_LEN)
#define GBOX_GOODNIGHT_BUF_SIZE    256

#define MSG_ECM       0x445C
#define MSG_CW        0x4844
#define MSG_HELLO     0xDDAB
#define MSG_HELLO1    0x4849
#define MSG_CHECKCODE 0x41C0
#define MSG_GOODBYE   0x9091
#define MSG_GSMS_ACK  0x9099
#define MSG_GSMS      0x0FFF
#define MSG_HERE      0xA0A1

#define GBOX_ECM_NEW_REQ     0
#define GBOX_ECM_SENT        1
#define GBOX_ECM_ANSWERED    2

#define GBOX_CARD_TYPE_GBOX  0
#define GBOX_CARD_TYPE_LOCAL 1
#define GBOX_CARD_TYPE_BETUN 2
#define GBOX_CARD_TYPE_CCCAM 3
#define GBOX_CARD_TYPE_PROXY 4

#define FILE_GBOX_VERSION       "gbox.ver"
#define FILE_SHARED_CARDS_INFO  "share.info"
#define FILE_BACKUP_CARDS_INFO  "expired.info"
#define FILE_ATTACK_INFO        "attack.txt"
#define FILE_GBOX_PEER_ONL      "share.onl"
#define FILE_STATS              "stats.info"
#define FILE_MSG_INFO           "msg.info"
#define FILE_LOCAL_CARDS_INFO   "sc.info"

#define	MSGID_GOODNIGHT   0
#define	MSGID_GSMS        1
#define	MSGID_GONEOFFLINE 2
#define	MSGID_COMEONLINE  3
#define	MSGID_GOODBYE     4
#define	MSGID_LOSTCONNECT 5
#define	MSGID_ATTACK      6
#define	MSGID_IPCHANGE    7
#define	MSGID_GBOXONL     8
#define	MSGID_UNKNOWNMSG  9
#define	MSGID_REMM       12

#define GBOX_STAT_HELLOL 0
#define GBOX_STAT_HELLOS 1
#define GBOX_STAT_HELLOR 2

#define GBOX_DELETE_FROM_PEER 0
#define GBOX_DELETE_WITH_ID   1
#define GBOX_DELETE_WITH_TYPE 2

#define GBOX_PEER_OFFLINE 0
#define GBOX_PEER_ONLINE  1

#define GBOX_ATTACK_LOCAL_PW         0
#define GBOX_ATTACK_PEER_IGNORE      1
#define GBOX_ATTACK_PEER_PW          2
#define GBOX_ATTACK_AUTH_FAIL        3
#define GBOX_ATTACK_ECM_BLOCKED      4
#define GBOX_ATTACK_REMM_REQ_BLOCKED 5
#define GBOX_ATTACK_UNKWN_HDR        6

#define LOCALCARDEJECTED  1
#define LOCALCARDUP       2
#define LOCALCARDDISABLED 3

struct gbox_srvid
{
	uint16_t sid;
	uint32_t provid_id;
};

struct gbox_good_srvid
{
	struct gbox_srvid srvid;
	time_t last_cw_received;
};

struct gbox_bad_srvid
{
	struct gbox_srvid srvid;
	uint8_t bad_strikes;
};

struct gbox_card_id
{
	uint16_t peer;
	uint8_t slot;
};

struct gbox_card_pending
{
	struct gbox_card_id id;
	uint32_t pending_time;
};

struct gbox_card
{
	struct gbox_card_id id;
	uint32_t caprovid;
	uint8_t dist;
	uint8_t lvl;
	uint8_t type;
	LLIST *badsids; // sids that have failed to decode (struct gbox_srvid)
	LLIST *goodsids; // sids that could be decoded (struct gbox_srvid)
	uint32_t no_cws_returned;
	uint32_t average_cw_time;
	struct gbox_peer *origin_peer;
};

struct gbox_data
{
	uint16_t id;
	uint32_t password;
	uint8_t minor_version;
	uint8_t cpu_api;
};

struct gbox_adopt_target
{
	IN_ADDR_T ip;
	uint32_t base_gen;
	int32_t port;
	uint8_t is_v4;
	uint8_t ipv4force;
	char device[128];
};

struct gbox_reconnect_state
{
	uint32_t req_seq;
	uint32_t claimed_seq;
	uint32_t done_seq;
	uint32_t manual_req;
	uint32_t manual_claimed;
	uint32_t manual_done;
	uint32_t ipchange_seq;
	time_t last_ipchange_time;
	uint8_t has_adopt_ip;
	uint8_t has_ipchange_meta;
	struct gbox_adopt_target adopt;
};

struct gbox_peer
{
	struct gbox_data gbox;
	uint8_t initialized; // Protected by local_gbox_init_lock.
	uint8_t prefer_ipv4; // Protected by gbox_peer_addr_lock.
	uint8_t dest_confirmed; // Protected by gbox_peer_addr_lock.
	uint8_t unanswered_hellos; // Protected by gbox_peer_addr_lock.
	uint32_t addr_gen; // Protected by gbox_peer_addr_lock.
	IN_ADDR_T verified_src_ip; // Protected by gbox_peer_addr_lock.
	time_t verified_src_time; // Protected by gbox_peer_addr_lock.
	time_t last_dns_err_time; // Protected by gbox_peer_addr_lock.
	uint8_t ipv6_fallback_tried; // Protected by local_gbox_init_lock.
	uint8_t pending_work; // Protected by local_gbox_init_lock.
	uint8_t ipv6_fallback_mask; // Protected by local_gbox_init_lock.
	uint32_t ipv6_fallback_gen; // Protected by local_gbox_init_lock.
	struct gbox_reconnect_state reconnect_state; // Protected by local_gbox_init_lock.
	time_t last_hello; // Protected by local_gbox_init_lock.
	uint8_t *hostname;
	uint8_t checkcode[7];
	int8_t online; // Writes protected by local_gbox_init_lock.
	uint8_t onlinestat;
	uint8_t authstat; // Protected by local_gbox_init_lock.
	uint8_t next_hello;
	uint8_t gbox_rev;
	uint8_t crd_crc_change;
	uint8_t ecm_idx;
	CS_MUTEX_LOCK lock;
	struct s_client *my_user;
	uint16_t filtered_cards;
	uint16_t total_cards;
	uint32_t last_remm_crc;
};

struct gbox_ecm_request_ext
{
	uint8_t gbox_slot;
	uint8_t gbox_version;
	uint8_t gbox_rev;
	uint8_t gbox_type;
	uint8_t gbox_routing_info[GBOX_MAXHOPS];
};

enum gbox_dns_match
{
	GBOX_DNS_MATCH = 0,
	GBOX_DNS_NO_MATCH,
	GBOX_DNS_ERROR
};

enum gbox_ip_action
{
	GBOX_IP_ACCEPT_KEEP = 0,
	GBOX_IP_ACCEPT_ADOPT,
	GBOX_IP_RECONNECT,
	GBOX_IP_DROP_THROTTLED
};

enum gbox_hello_retry_action
{
	GBOX_RETRY_NONE = 0,
	GBOX_RETRY_INIT,
	GBOX_RETRY_IPV6_FALLBACK,
	GBOX_RETRY_PERIODIC
};

void handle_attack(struct s_client *cli, uint8_t txt_id, uint16_t rcvd_id);
char *get_gbox_tmp_fname(char *fext);
uint16_t gbox_get_local_gbox_id(void);
uint16_t gbox_convert_password_to_id(uint32_t password);
uint8_t get_peer_onl_status(uint16_t peer_id);
int8_t check_peer_ignored(uint16_t peer_id);
uint32_t gbox_get_local_gbox_password(void);
bool gbox_is_ipv6_fallback_errno(int err);
bool gbox_dest_is_confirmed(bool dest_confirmed, uint8_t unanswered_hellos);
bool gbox_pick_addr(const IN_ADDR_T *addrs, size_t count, int family, const IN_ADDR_T *preferred_ip, IN_ADDR_T *out_ip);
enum gbox_ip_action gbox_eval_incoming_ip(enum gbox_dns_match incoming_match, bool incoming_is_v4, enum gbox_dns_match proxy_match, bool peer_online, bool dest_confirmed, bool is_reply, bool incoming_was_verified, bool ipv4force, time_t now, time_t last_ipchange_reconnect);
enum gbox_hello_retry_action gbox_eval_hello_retry(bool initialized, bool online, bool has_user, bool ignored, bool ipv4force, bool ipv6_avail, bool cur_ip_is_v6, bool ipv6_fallback_tried, int64_t elapsed, int64_t reconnect_interval);
bool gbox_reconnect_try_reserve(struct gbox_reconnect_state *st, bool is_ipchange, time_t now, uint32_t *out_seq);
bool gbox_reconnect_try_reserve_adopt(struct gbox_reconnect_state *st, time_t now, bool adopt_ip, const struct gbox_adopt_target *target, uint32_t *out_seq);
void gbox_reconnect_cancel(struct gbox_reconnect_state *st, uint32_t seq, bool is_ipchange);
bool gbox_reconnect_claim(struct gbox_reconnect_state *st, uint32_t *claimed_seq, bool *claimed_ipchange);
bool gbox_reconnect_claim_ex(struct gbox_reconnect_state *st, uint32_t *claimed_seq, bool *claimed_ipchange, uint32_t *claimed_manual, bool *out_has_meta, bool *out_has_adopt, struct gbox_adopt_target *out_adopt);
bool gbox_reader_cfg_matches(const char *dev_a, int32_t port_a, bool ipv4force_a, const char *dev_b, int32_t port_b, bool ipv4force_b);
bool gbox_keepalive_can_send(bool proxy_alive, bool reader_enabled, bool peer_online, const char *cur_device, int32_t cur_port, bool cur_ipv4force, const char *orig_device, int32_t orig_port, bool orig_ipv4force);
bool gbox_reconnect_can_apply_adopt(bool has_adopt, uint32_t cur_gen, const struct gbox_adopt_target *target, const char *cur_device, int32_t cur_port, bool cur_ipv4force);
bool gbox_reconnect_abort_if_stopped(struct s_client *cl, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual);
bool gbox_reconnect_finish_if_cfg_changed(struct s_client *cl, const struct s_reader *rdr, const char *orig_device, int32_t orig_port, bool orig_ipv4force, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual);
bool gbox_reconnect_finish_if_gen_changed(struct s_client *cl, bool gen_unchanged, bool *ipchange_valid, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual);
void gbox_reconnect_complete_ex(struct gbox_reconnect_state *st, uint32_t claimed_seq, bool claimed_ipchange, uint32_t claimed_manual, bool update_throttle, time_t now);
void gbox_reconnect_complete(struct gbox_reconnect_state *st, uint32_t claimed_seq, bool claimed_ipchange, time_t now);
void gbox_ipv6_fb_record(uint8_t *fb_mask, uint32_t *fb_gen, uint8_t fb_bit, uint32_t failed_gen);
bool gbox_ipv6_fb_can_switch(bool cur_is_v4, uint32_t cur_gen, uint32_t failed_gen);
void gbox_send(struct s_client *cli, uint8_t *buf, int32_t l);
int8_t gbox_message_header(uint8_t *buf, uint16_t cmd, uint32_t peer_password, uint32_t local_password);
int32_t gbox_build_here_packet(uint8_t *outbuf, size_t outbuf_sz, uint32_t peer_password, uint32_t local_password, const char *hostname);
int32_t gbox_build_goodnight_packet(uint8_t *outbuf, size_t outbuf_sz, uint32_t peer_password, uint32_t local_password, const char *hostname);
int16_t read_cards_from_hello(uint8_t *ptr, uint8_t *len, CAIDTAB *ctab, uint8_t maxdist, struct gbox_peer *peer);
int32_t gbox_cmd_hello_rcvd(struct s_client *cli, uint8_t *data, int32_t n);
void gbox_free_cards_pending(ECM_REQUEST *er);
void gbox_send_good_night(void);
void gbox_send_goodbye(struct s_client *cli);
void restart_gbox_peer(char *rdrlabel, uint8_t all, uint16_t gbox_id);
void write_msg_info(struct s_client *cli, uint8_t msg_id, uint8_t txt_id, uint16_t misc);
void gbox_write_version(void);
extern void gbx_local_card_stat(uint8_t crdstat, uint16_t caid);
extern void gbox_send_init_hello(void);
int8_t gbox_reader_hello_pending(struct s_client *cli);
void gbox_send_reader_hello(struct s_client *cli);
extern void stop_gbx_ticker(void);
#else
static inline void gbox_free_cards_pending(ECM_REQUEST *UNUSED(er)) { }
static inline void gbox_send_good_night(void) { }
static inline void gbx_local_card_stat(uint8_t UNUSED(crdstat), uint16_t UNUSED(caid) ) { }
static inline void gbox_send_init_hello(void) { }
static inline int8_t gbox_reader_hello_pending(struct s_client *UNUSED(cli)) { return 0; }
static inline void gbox_send_reader_hello(struct s_client *UNUSED(cli)) { }
static inline void stop_gbx_ticker(void) { }

#endif

#endif
