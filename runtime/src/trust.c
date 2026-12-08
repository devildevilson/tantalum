/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/trust.h"
#include "ta_runtime/crypto.h"

#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Little-endian cursor & buffer helpers
 * ============================================================================ */

static uint16_t rd_u16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static uint32_t rd_u32(const uint8_t *p) {
    return (uint32_t)p[0]
         | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16)
         | ((uint32_t)p[3] << 24);
}

static uint64_t rd_u64(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) {
        v |= ((uint64_t)p[i] << (i * 8));
    }
    return v;
}

static bool buf_push(ta_buf_t *b, const void *src, size_t n) {
    if (n > SIZE_MAX - b->len) return false;
    size_t need = b->len + n;
    if (need > b->cap) {
        size_t ncap = b->cap ? b->cap : 256u;
        while (ncap < need) ncap *= 2u;
        uint8_t *p = realloc(b->data, ncap);
        if (!p) return false;
        b->data = p;
        b->cap = ncap;
    }
    if (n > 0) {
        memcpy(b->data + b->len, src, n);
        b->len += n;
    }
    return true;
}

static bool buf_u8(ta_buf_t *b, uint8_t v) { return buf_push(b, &v, 1); }
static bool buf_u16(ta_buf_t *b, uint16_t v) {
    uint8_t le[2] = { (uint8_t)(v & 0xFFu), (uint8_t)((v >> 8) & 0xFFu) };
    return buf_push(b, le, 2);
}
static bool buf_u32(ta_buf_t *b, uint32_t v) {
    uint8_t le[4] = {
        (uint8_t)(v & 0xFFu), (uint8_t)((v >> 8) & 0xFFu),
        (uint8_t)((v >> 16) & 0xFFu), (uint8_t)((v >> 24) & 0xFFu)
    };
    return buf_push(b, le, 4);
}
static bool buf_u64(ta_buf_t *b, uint64_t v) {
    uint8_t le[8];
    for (int i = 0; i < 8; ++i) le[i] = (uint8_t)((v >> (i * 8)) & 0xFFu);
    return buf_push(b, le, 8);
}

/* ============================================================================
 * .tatrust ("TATR") Parser & Builder
 * ============================================================================ */

void ta_trust_doc_view_free(ta_trust_doc_view_t *view) {
    if (!view) return;
    free(view->grants);
    free(view->revokes);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_trust_doc(const uint8_t *data, size_t len,
                               ta_trust_doc_view_t *out_view) {
    if (!data || !out_view) return TA_ERR_INVALID_ARG;
    memset(out_view, 0, sizeof(*out_view));

    if (len < TA_WIRE_TRUST_HEADER_SIZE + TA_WIRE_TRUST_SIG_TAIL_SIZE) {
        return TA_ERR_TRUNCATED;
    }

    size_t body_len = len - TA_WIRE_TRUST_SIG_TAIL_SIZE;
    const uint8_t *tail = data + body_len;

    if (memcmp(data, TA_MAGIC_TRUST, 4) != 0) {
        return TA_ERR_BAD_MAGIC;
    }

    ta_trust_header_t *h = &out_view->header;
    h->format_version = rd_u16(data + 4);
    h->reserved       = rd_u16(data + 6);
    h->seq_no         = rd_u64(data + 8);
    h->issued_unix    = rd_u64(data + 16);
    h->expires_unix   = rd_u64(data + 24);
    memcpy(h->issuer_key_id, data + 32, TA_HASH_SIZE);
    h->grant_count    = rd_u32(data + 64);
    h->revoke_count   = rd_u32(data + 68);
    h->string_count   = rd_u32(data + 72);

    if (h->format_version != TA_FORMAT_VERSION_V1) return TA_ERR_UNSUPPORTED_VERSION;
    if (h->reserved != 0) return TA_ERR_NONZERO_RESERVED;

    /* Validate signature tail */
    out_view->sig_alg = tail[0];
    if (tail[1] != 0 || tail[2] != 0 || tail[3] != 0) return TA_ERR_NONZERO_RESERVED;
    if (out_view->sig_alg != TA_SIG_ALG_ED25519) return TA_ERR_INVALID_KIND;
    memcpy(out_view->signature, tail + 4, TA_SIG_SIZE);

    uint64_t tables_sz = (uint64_t)h->grant_count * TA_WIRE_TRUST_GRANT_SIZE
                       + (uint64_t)h->revoke_count * TA_WIRE_TRUST_REVOKE_SIZE;
    if (tables_sz > body_len - TA_WIRE_TRUST_HEADER_SIZE) {
        return TA_ERR_TRUNCATED;
    }

    size_t pos = TA_WIRE_TRUST_HEADER_SIZE;
    ta_status_t st = TA_OK;

    if (h->grant_count > 0) {
        out_view->grants = calloc(h->grant_count, sizeof(ta_trust_grant_t));
        if (!out_view->grants) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->grant_count; ++i) {
            ta_trust_grant_t *g = &out_view->grants[i];
            memcpy(g->subject_pubkey, data + pos, TA_PUBKEY_SIZE);
            g->allowed_roles  = data[pos + 32];
            g->scope_kind     = data[pos + 33];
            g->reserved       = rd_u16(data + pos + 34);
            g->scope_str      = rd_u32(data + pos + 36);
            g->not_after_unix = rd_u64(data + pos + 40);
            pos += TA_WIRE_TRUST_GRANT_SIZE;

            if (g->reserved != 0) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
            if (g->allowed_roles == 0 || (g->allowed_roles & ~TA_TRUST_ROLES_KNOWN_MASK) != 0) {
                st = TA_ERR_INVALID_FLAGS; goto fail;
            }
            if (g->scope_kind != TA_TRUST_SCOPE_EXACT && g->scope_kind != TA_TRUST_SCOPE_PREFIX) {
                st = TA_ERR_INVALID_KIND; goto fail;
            }
        }
    }

    if (h->revoke_count > 0) {
        out_view->revokes = calloc(h->revoke_count, sizeof(ta_trust_revoke_t));
        if (!out_view->revokes) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->revoke_count; ++i) {
            ta_trust_revoke_t *r = &out_view->revokes[i];
            r->target_kind = data[pos];
            memcpy(r->reserved, data + pos + 1, 3);
            memcpy(r->target_hash, data + pos + 4, TA_HASH_SIZE);
            r->reason_str  = rd_u32(data + pos + 36);
            pos += TA_WIRE_TRUST_REVOKE_SIZE;

            if (r->reserved[0] || r->reserved[1] || r->reserved[2]) {
                st = TA_ERR_NONZERO_RESERVED; goto fail;
            }
            if (r->target_kind != TA_TRUST_REVOKE_KEY_ID &&
                r->target_kind != TA_TRUST_REVOKE_PAYLOAD_HASH) {
                st = TA_ERR_INVALID_KIND; goto fail;
            }
        }
    }

    st = ta_strpool_parse(data + pos, body_len - pos, h->string_count, &out_view->strings);
    if (st != TA_OK) goto fail;

    for (uint32_t i = 0; i < h->grant_count; ++i) {
        if (out_view->grants[i].scope_str == 0 || out_view->grants[i].scope_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }
    for (uint32_t i = 0; i < h->revoke_count; ++i) {
        if (out_view->revokes[i].reason_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }

    ta_sha256(data, body_len, out_view->body_hash);
    return TA_OK;

fail:
    ta_trust_doc_view_free(out_view);
    return st;
}

static int cmp_cstr_ptr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static uint32_t find_str_idx(const char *const *strs, uint32_t cnt, const char *s) {
    if (!s || !s[0]) return 0;
    for (uint32_t i = 0; i < cnt; ++i) {
        if (strcmp(strs[i], s) == 0) return i;
    }
    return UINT32_MAX;
}

ta_status_t ta_build_trust_doc(const ta_trust_build_input_t *in, ta_buf_t *out_buf) {
    if (!in || !out_buf) return TA_ERR_INVALID_ARG;
    if ((in->grant_count > 0 && !in->grants) || (in->revoke_count > 0 && !in->revokes)) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    uint32_t max_strs = 1u + in->grant_count + in->revoke_count;
    const char **strs = calloc(max_strs, sizeof(const char *));
    if (!strs) return TA_ERR_OUT_OF_MEMORY;
    uint32_t scnt = 0;
    strs[scnt++] = "";

    ta_status_t st = TA_OK;
    for (uint32_t i = 0; i < in->grant_count; ++i) {
        if (!in->grants[i].scope || !in->grants[i].scope[0]) {
            st = TA_ERR_INVALID_ARG; goto fail;
        }
        strs[scnt++] = in->grants[i].scope;
    }
    for (uint32_t i = 0; i < in->revoke_count; ++i) {
        if (in->revokes[i].reason && in->revokes[i].reason[0]) {
            strs[scnt++] = in->revokes[i].reason;
        }
    }

    qsort(strs, scnt, sizeof(const char *), cmp_cstr_ptr);
    uint32_t w = 1;
    for (uint32_t i = 1; i < scnt; ++i) {
        if (strcmp(strs[i], strs[w - 1]) != 0) strs[w++] = strs[i];
    }
    scnt = w;

    uint8_t issuer_key_id[TA_HASH_SIZE];
    ta_ed25519_key_id(in->issuer_pk, issuer_key_id);

    if (!buf_push(out_buf, TA_MAGIC_TRUST, 4) ||
        !buf_u16(out_buf, TA_FORMAT_VERSION_V1) ||
        !buf_u16(out_buf, 0) ||
        !buf_u64(out_buf, in->seq_no) ||
        !buf_u64(out_buf, in->issued_unix) ||
        !buf_u64(out_buf, in->expires_unix) ||
        !buf_push(out_buf, issuer_key_id, TA_HASH_SIZE) ||
        !buf_u32(out_buf, in->grant_count) ||
        !buf_u32(out_buf, in->revoke_count) ||
        !buf_u32(out_buf, scnt)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    for (uint32_t i = 0; i < in->grant_count; ++i) {
        const ta_trust_grant_spec_t *g = &in->grants[i];
        uint32_t sidx = find_str_idx(strs, scnt, g->scope);
        if (!buf_push(out_buf, g->subject_pubkey, TA_PUBKEY_SIZE) ||
            !buf_u8(out_buf, g->allowed_roles) ||
            !buf_u8(out_buf, g->scope_kind) ||
            !buf_u16(out_buf, 0) ||
            !buf_u32(out_buf, sidx) ||
            !buf_u64(out_buf, g->not_after_unix)) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    uint8_t z3[3] = {0, 0, 0};
    for (uint32_t i = 0; i < in->revoke_count; ++i) {
        const ta_trust_revoke_spec_t *r = &in->revokes[i];
        uint32_t ridx = (r->reason && r->reason[0]) ? find_str_idx(strs, scnt, r->reason) : 0u;
        if (!buf_u8(out_buf, r->target_kind) ||
            !buf_push(out_buf, z3, 3) ||
            !buf_push(out_buf, r->target_hash, TA_HASH_SIZE) ||
            !buf_u32(out_buf, ridx)) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    /* String pool */
    uint32_t off = 0;
    if (!buf_u32(out_buf, 0)) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    for (uint32_t i = 0; i < scnt; ++i) {
        off += (uint32_t)strlen(strs[i]);
        if (!buf_u32(out_buf, off)) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    }
    for (uint32_t i = 0; i < scnt; ++i) {
        if (!buf_push(out_buf, strs[i], strlen(strs[i]))) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    /* Sign body_hash */
    uint8_t body_hash[TA_HASH_SIZE];
    ta_sha256(out_buf->data, out_buf->len, body_hash);
    uint8_t sig[TA_SIG_SIZE];
    st = ta_ed25519_sign_trust(body_hash, in->issuer_sk, sig);
    if (st != TA_OK) goto fail;

    if (!buf_u8(out_buf, TA_SIG_ALG_ED25519) ||
        !buf_push(out_buf, z3, 3) ||
        !buf_push(out_buf, sig, TA_SIG_SIZE)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    free(strs);
    return TA_OK;

fail:
    free(strs);
    ta_buf_free(out_buf);
    return st;
}

/* ============================================================================
 * Offline Trust Store
 * ============================================================================ */

typedef struct stored_grant_s {
    uint8_t  pubkey[TA_PUBKEY_SIZE];
    uint8_t  key_id[TA_HASH_SIZE];
    uint8_t  allowed_roles;
    uint8_t  scope_kind;
    char    *scope;
    uint64_t not_after_unix; /* 0 = no expiry */
} stored_grant_t;

typedef struct stored_revoke_s {
    uint8_t target_kind;
    uint8_t target_hash[TA_HASH_SIZE];
} stored_revoke_t;

struct ta_trust_store_s {
    stored_grant_t  *grants;
    size_t           grant_count;
    size_t           grant_cap;
    stored_revoke_t *revokes;
    size_t           revoke_count;
    size_t           revoke_cap;
};

ta_trust_store_t *ta_trust_store_create(void) {
    return calloc(1, sizeof(ta_trust_store_t));
}

void ta_trust_store_destroy(ta_trust_store_t *store) {
    if (!store) return;
    for (size_t i = 0; i < store->grant_count; ++i) {
        free(store->grants[i].scope);
    }
    free(store->grants);
    free(store->revokes);
    free(store);
}

static bool scope_matches(uint8_t kind, const char *scope, const char *subject) {
    if (!scope || !subject) return false;
    if (kind == TA_TRUST_SCOPE_PREFIX) {
        if (strcmp(scope, "*") == 0) return true;
        size_t slen = strlen(scope);
        return strncmp(subject, scope, slen) == 0;
    }
    if (kind == TA_TRUST_SCOPE_EXACT) {
        return strcmp(subject, scope) == 0;
    }
    return false;
}

/* Returns true iff child scope is strictly within (or equal to) parent scope */
static bool scope_is_narrowed(uint8_t parent_kind, const char *parent_scope,
                              uint8_t child_kind, const char *child_scope) {
    if (parent_kind == TA_TRUST_SCOPE_PREFIX && strcmp(parent_scope, "*") == 0) {
        return true;
    }
    if (child_kind == TA_TRUST_SCOPE_PREFIX && strcmp(child_scope, "*") == 0) {
        return false; /* Only unrestricted root can grant "*" */
    }
    if (parent_kind == TA_TRUST_SCOPE_EXACT) {
        return child_kind == TA_TRUST_SCOPE_EXACT && strcmp(parent_scope, child_scope) == 0;
    }
    /* parent_kind == PREFIX (non-wildcard) */
    size_t plen = strlen(parent_scope);
    return strncmp(child_scope, parent_scope, plen) == 0;
}

static uint64_t min_expiry(uint64_t a, uint64_t b) {
    if (a == 0) return b;
    if (b == 0) return a;
    return a < b ? a : b;
}

static bool is_revoked(const ta_trust_store_t *store, uint8_t kind, const uint8_t hash[TA_HASH_SIZE]) {
    for (size_t i = 0; i < store->revoke_count; ++i) {
        if (store->revokes[i].target_kind == kind &&
            memcmp(store->revokes[i].target_hash, hash, TA_HASH_SIZE) == 0) {
            return true;
        }
    }
    return false;
}

static ta_status_t store_append_grant(ta_trust_store_t *store,
                                      const uint8_t pk[TA_PUBKEY_SIZE],
                                      uint8_t roles, uint8_t scope_kind,
                                      const char *scope, uint64_t not_after) {
    if (store->grant_count == store->grant_cap) {
        size_t ncap = store->grant_cap ? store->grant_cap * 2u : 16u;
        stored_grant_t *p = realloc(store->grants, ncap * sizeof(stored_grant_t));
        if (!p) return TA_ERR_OUT_OF_MEMORY;
        store->grants = p;
        store->grant_cap = ncap;
    }
    size_t slen = strlen(scope);
    char *scopy = malloc(slen + 1u);
    if (!scopy) return TA_ERR_OUT_OF_MEMORY;
    memcpy(scopy, scope, slen + 1u);

    stored_grant_t *g = &store->grants[store->grant_count++];
    memcpy(g->pubkey, pk, TA_PUBKEY_SIZE);
    ta_ed25519_key_id(pk, g->key_id);
    g->allowed_roles = roles;
    g->scope_kind = scope_kind;
    g->scope = scopy;
    g->not_after_unix = not_after;
    return TA_OK;
}

static ta_status_t store_append_revoke(ta_trust_store_t *store,
                                       uint8_t kind, const uint8_t hash[TA_HASH_SIZE]) {
    if (is_revoked(store, kind, hash)) return TA_OK;
    if (store->revoke_count == store->revoke_cap) {
        size_t ncap = store->revoke_cap ? store->revoke_cap * 2u : 16u;
        stored_revoke_t *p = realloc(store->revokes, ncap * sizeof(stored_revoke_t));
        if (!p) return TA_ERR_OUT_OF_MEMORY;
        store->revokes = p;
        store->revoke_cap = ncap;
    }
    stored_revoke_t *r = &store->revokes[store->revoke_count++];
    r->target_kind = kind;
    memcpy(r->target_hash, hash, TA_HASH_SIZE);
    return TA_OK;
}

ta_status_t ta_trust_store_add_root(ta_trust_store_t *store,
                                    const uint8_t root_pk[TA_PUBKEY_SIZE]) {
    if (!store || !root_pk) return TA_ERR_INVALID_ARG;
    return store_append_grant(store, root_pk, TA_TRUST_ROLES_KNOWN_MASK,
                              TA_TRUST_SCOPE_PREFIX, "*", 0);
}

ta_status_t ta_trust_store_add_doc(ta_trust_store_t *store,
                                   const uint8_t *doc_bytes, size_t doc_len,
                                   uint64_t now_unix) {
    if (!store || !doc_bytes) return TA_ERR_INVALID_ARG;

    ta_trust_doc_view_t doc;
    ta_status_t st = ta_parse_trust_doc(doc_bytes, doc_len, &doc);
    if (st != TA_OK) return st;

    if (now_unix != 0 && doc.header.expires_unix != 0 && now_unix > doc.header.expires_unix) {
        ta_trust_doc_view_free(&doc);
        return TA_ERR_TRUST_EXPIRED;
    }

    if (is_revoked(store, TA_TRUST_REVOKE_KEY_ID, doc.header.issuer_key_id)) {
        ta_trust_doc_view_free(&doc);
        return TA_ERR_TRUST_REVOKED;
    }

    /* Find active delegator grant matching issuer_key_id */
    const stored_grant_t *issuer = NULL;
    bool saw_expired = false;
    for (size_t i = 0; i < store->grant_count; ++i) {
        const stored_grant_t *g = &store->grants[i];
        if (memcmp(g->key_id, doc.header.issuer_key_id, TA_HASH_SIZE) != 0) continue;
        if ((g->allowed_roles & TA_TRUST_ROLE_DELEGATOR) == 0) continue;
        if (now_unix != 0 && g->not_after_unix != 0 && now_unix > g->not_after_unix) {
            saw_expired = true;
            continue;
        }
        issuer = g;
        break;
    }
    if (!issuer) {
        ta_trust_doc_view_free(&doc);
        return saw_expired ? TA_ERR_TRUST_EXPIRED : TA_ERR_TRUST_UNAUTHORIZED;
    }

    /* Verify Ed25519 signature of .tatrust */
    st = ta_ed25519_verify_trust(doc.body_hash, issuer->pubkey, doc.signature);
    if (st != TA_OK) {
        ta_trust_doc_view_free(&doc);
        return st;
    }

    /* Snapshot issuer fields before reallocating store->grants */
    uint8_t parent_kind = issuer->scope_kind;
    uint64_t parent_exp = min_expiry(issuer->not_after_unix, doc.header.expires_unix);
    char *parent_scope = malloc(strlen(issuer->scope) + 1u);
    if (!parent_scope) {
        ta_trust_doc_view_free(&doc);
        return TA_ERR_OUT_OF_MEMORY;
    }
    strcpy(parent_scope, issuer->scope);

    /* Validate narrowing for EVERY grant before mutating store (atomic fail-closed) */
    for (uint32_t i = 0; i < doc.header.grant_count; ++i) {
        ta_str_slice_t s;
        if (!ta_strpool_get(&doc.strings, doc.grants[i].scope_str, &s)) {
            st = TA_ERR_INVALID_INDEX; goto done;
        }
        char scope_buf[512];
        if (s.len >= sizeof(scope_buf)) { st = TA_ERR_INVALID_INDEX; goto done; }
        memcpy(scope_buf, s.ptr, s.len);
        scope_buf[s.len] = '\0';

        if (!scope_is_narrowed(parent_kind, parent_scope, doc.grants[i].scope_kind, scope_buf)) {
            st = TA_ERR_TRUST_UNAUTHORIZED;
            goto done;
        }
    }

    /* Apply revocations first, then grants */
    for (uint32_t i = 0; i < doc.header.revoke_count; ++i) {
        st = store_append_revoke(store, doc.revokes[i].target_kind, doc.revokes[i].target_hash);
        if (st != TA_OK) goto done;
    }

    for (uint32_t i = 0; i < doc.header.grant_count; ++i) {
        ta_str_slice_t s;
        ta_strpool_get(&doc.strings, doc.grants[i].scope_str, &s);
        char scope_buf[512];
        memcpy(scope_buf, s.ptr, s.len);
        scope_buf[s.len] = '\0';

        uint64_t eff_exp = min_expiry(parent_exp, doc.grants[i].not_after_unix);
        st = store_append_grant(store, doc.grants[i].subject_pubkey,
                                doc.grants[i].allowed_roles,
                                doc.grants[i].scope_kind, scope_buf, eff_exp);
        if (st != TA_OK) goto done;
    }

    st = TA_OK;

done:
    free(parent_scope);
    ta_trust_doc_view_free(&doc);
    return st;
}

static uint8_t sig_role_to_trust_bit(uint8_t sig_role) {
    if (sig_role == TA_SIG_ROLE_PUBLISHER) return TA_TRUST_ROLE_PUBLISHER;
    if (sig_role == TA_SIG_ROLE_BUILDER_ATTESTATION) return TA_TRUST_ROLE_BUILDER_ATTESTATION;
    return 0;
}

ta_status_t ta_trust_store_verify_sig(const ta_trust_store_t *store,
                                      const char *subject_id,
                                      const uint8_t payload_hash[TA_HASH_SIZE],
                                      const ta_sig_view_t *sig_view,
                                      uint8_t required_role,
                                      uint64_t now_unix) {
    if (!store || !subject_id || !payload_hash || !sig_view) {
        return TA_ERR_INVALID_ARG;
    }

    /* Payload revocation has absolute priority */
    if (is_revoked(store, TA_TRUST_REVOKE_PAYLOAD_HASH, payload_hash)) {
        return TA_ERR_TRUST_REVOKED;
    }

    bool saw_revoked = false;
    bool saw_expired = false;
    bool saw_bad_sig = false;

    for (uint16_t i = 0; i < sig_view->header.sig_count; ++i) {
        const ta_sig_entry_t *se = &sig_view->entries[i];
        if (required_role != 0 && se->role != required_role) continue;
        uint8_t needed_bit = sig_role_to_trust_bit(se->role);
        if (needed_bit == 0) continue;

        if (is_revoked(store, TA_TRUST_REVOKE_KEY_ID, se->key_id)) {
            saw_revoked = true;
            continue;
        }

        for (size_t g_idx = 0; g_idx < store->grant_count; ++g_idx) {
            const stored_grant_t *g = &store->grants[g_idx];
            if (memcmp(g->key_id, se->key_id, TA_HASH_SIZE) != 0) continue;
            if ((g->allowed_roles & needed_bit) == 0) continue;
            if (!scope_matches(g->scope_kind, g->scope, subject_id)) continue;
            if (now_unix != 0 && g->not_after_unix != 0 && now_unix > g->not_after_unix) {
                saw_expired = true;
                continue;
            }
            if (ta_ed25519_verify_artifact(payload_hash, g->pubkey, se->role, se->signature) == TA_OK) {
                return TA_OK;
            }
            saw_bad_sig = true;
        }
    }

    if (saw_bad_sig) return TA_ERR_SIG_INVALID;
    if (saw_revoked) return TA_ERR_TRUST_REVOKED;
    if (saw_expired) return TA_ERR_TRUST_EXPIRED;
    return TA_ERR_TRUST_UNAUTHORIZED;
}
