/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_TRUST_H
#define TA_RUNTIME_TRUST_H

#include "ta/format_v0.h"
#include "ta_runtime/format.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Parsed view of a .tatrust ("TATR") document */
typedef struct ta_trust_doc_view_s {
    ta_trust_header_t  header;
    ta_trust_grant_t  *grants;
    ta_trust_revoke_t *revokes;
    ta_strpool_view_t  strings;
    uint8_t            body_hash[TA_HASH_SIZE];
    uint8_t            sig_alg;
    uint8_t            signature[TA_SIG_SIZE];
} ta_trust_doc_view_t;

ta_status_t ta_parse_trust_doc(const uint8_t *data, size_t len,
                               ta_trust_doc_view_t *out_view);
void ta_trust_doc_view_free(ta_trust_doc_view_t *view);

/* Builder input for creating & signing a .tatrust document */
typedef struct ta_trust_grant_spec_s {
    uint8_t     subject_pubkey[TA_PUBKEY_SIZE];
    uint8_t     allowed_roles; /* TA_TRUST_ROLE_* bitmask */
    uint8_t     scope_kind;    /* TA_TRUST_SCOPE_EXACT or PREFIX */
    const char *scope;
    uint64_t    not_after_unix; /* 0 = inherit expires_unix */
} ta_trust_grant_spec_t;

typedef struct ta_trust_revoke_spec_s {
    uint8_t     target_kind; /* TA_TRUST_REVOKE_KEY_ID or PAYLOAD_HASH */
    uint8_t     target_hash[TA_HASH_SIZE];
    const char *reason;      /* optional, may be NULL */
} ta_trust_revoke_spec_t;

typedef struct ta_trust_build_input_s {
    uint64_t                      seq_no;
    uint64_t                      issued_unix;
    uint64_t                      expires_unix; /* 0 = no expiry */
    uint8_t                       issuer_pk[TA_PUBKEY_SIZE];
    uint8_t                       issuer_sk[TA_SECKEY_SIZE];
    const ta_trust_grant_spec_t  *grants;
    uint32_t                      grant_count;
    const ta_trust_revoke_spec_t *revokes;
    uint32_t                      revoke_count;
} ta_trust_build_input_t;

ta_status_t ta_build_trust_doc(const ta_trust_build_input_t *in,
                               ta_buf_t *out_buf);

/* Offline trust store (TUF-inspired root -> delegator -> publisher + revocations) */
typedef struct ta_trust_store_s ta_trust_store_t;

ta_trust_store_t *ta_trust_store_create(void);
void ta_trust_store_destroy(ta_trust_store_t *store);

/* Explicitly trust an Ed25519 root public key (unrestricted scope "*") */
ta_status_t ta_trust_store_add_root(ta_trust_store_t *store,
                                    const uint8_t root_pk[TA_PUBKEY_SIZE]);

/*
 * Verifies a .tatrust document against the store's currently trusted roots/delegators,
 * enforces narrowing scope delegation, and ingests its grants and revocations.
 * now_unix == 0 disables wall-clock expiry checks (for deterministic offline tests).
 */
ta_status_t ta_trust_store_add_doc(ta_trust_store_t *store,
                                   const uint8_t *doc_bytes, size_t doc_len,
                                   uint64_t now_unix);

/*
 * Adds a set of .tatrust documents independently of their order: documents are retried until
 * no more can be added, so a delegation may come before the grant of its issuer.
 * out_statuses (optional, `count` entries) receives each document's final status:
 *   TA_OK                 accepted, and its issuer still holds an active chain to a root;
 *   TA_ERR_TRUST_REVOKED / TA_ERR_TRUST_EXPIRED
 *                         its issuer's chain is revoked or expired (whether the document was
 *                         rejected or added before the revocation, its grants are inactive);
 *   any other error       the document is invalid or its issuer was never authorized.
 * Returns TA_OK when every document is TA_OK, REVOKED or EXPIRED (a revoked delegation does not
 * invalidate the rest of the set), otherwise the status of the first failing document.
 */
ta_status_t ta_trust_store_add_docs(ta_trust_store_t *store,
                                    const uint8_t *const *docs, const size_t *doc_lens,
                                    size_t count, uint64_t now_unix,
                                    ta_status_t *out_statuses);

/*
 * Verifies that a TASG signature section contains a valid, non-revoked, non-expired
 * Ed25519 signature over `payload_hash` by a key authorized for `subject_id`
 * (library_id for .tadyn, or "<family>/<name>" for .tapkg) and `required_role`.
 */
ta_status_t ta_trust_store_verify_sig(const ta_trust_store_t *store,
                                      const char *subject_id,
                                      const uint8_t payload_hash[TA_HASH_SIZE],
                                      const ta_sig_view_t *sig_view,
                                      uint8_t required_role,
                                      uint64_t now_unix);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_TRUST_H */
