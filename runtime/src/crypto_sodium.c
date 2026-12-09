/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/crypto.h"

#include <sodium.h>
#include <string.h>

_Static_assert(sizeof(crypto_hash_sha256_state) <= sizeof(ta_sha256_ctx_t),
               "ta_sha256_ctx_t opaque buffer too small for libsodium state");
_Static_assert(crypto_hash_sha256_BYTES == TA_HASH_SIZE,
               "SHA-256 digest size mismatch");
_Static_assert(crypto_sign_ed25519_PUBLICKEYBYTES == TA_PUBKEY_SIZE,
               "Ed25519 pubkey size mismatch");
_Static_assert(crypto_sign_ed25519_SECRETKEYBYTES == TA_SECKEY_SIZE,
               "Ed25519 seckey size mismatch");
_Static_assert(crypto_sign_ed25519_BYTES == TA_SIG_SIZE,
               "Ed25519 signature size mismatch");

ta_status_t ta_crypto_init(void) {
    if (sodium_init() < 0) {
        return TA_ERR_CRYPTO_INIT;
    }
    return TA_OK;
}

void ta_sha256_init(ta_sha256_ctx_t *ctx) {
    crypto_hash_sha256_state state;
    crypto_hash_sha256_init(&state);
    memcpy(ctx->opaque, &state, sizeof(state));
}

void ta_sha256_update(ta_sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    crypto_hash_sha256_state state;
    memcpy(&state, ctx->opaque, sizeof(state));
    if (len > 0 && data != NULL) {
        crypto_hash_sha256_update(&state, data, (unsigned long long)len);
    }
    memcpy(ctx->opaque, &state, sizeof(state));
}

void ta_sha256_final(ta_sha256_ctx_t *ctx, uint8_t out_hash[TA_HASH_SIZE]) {
    crypto_hash_sha256_state state;
    memcpy(&state, ctx->opaque, sizeof(state));
    crypto_hash_sha256_final(&state, out_hash);
    sodium_memzero(&state, sizeof(state));
    sodium_memzero(ctx->opaque, sizeof(ctx->opaque));
}

void ta_sha256(const uint8_t *data, size_t len, uint8_t out_hash[TA_HASH_SIZE]) {
    crypto_hash_sha256(out_hash, data, (unsigned long long)len);
}

void ta_sha256_update_u16le(ta_sha256_ctx_t *ctx, uint16_t v) {
    uint8_t b[2];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8) & 0xFFu);
    ta_sha256_update(ctx, b, sizeof(b));
}

void ta_sha256_update_u32le(ta_sha256_ctx_t *ctx, uint32_t v) {
    uint8_t b[4];
    b[0] = (uint8_t)(v & 0xFFu);
    b[1] = (uint8_t)((v >> 8) & 0xFFu);
    b[2] = (uint8_t)((v >> 16) & 0xFFu);
    b[3] = (uint8_t)((v >> 24) & 0xFFu);
    ta_sha256_update(ctx, b, sizeof(b));
}

void ta_sha256_update_u64le(ta_sha256_ctx_t *ctx, uint64_t v) {
    uint8_t b[8];
    for (int i = 0; i < 8; ++i) {
        b[i] = (uint8_t)((v >> (i * 8)) & 0xFFu);
    }
    ta_sha256_update(ctx, b, sizeof(b));
}

ta_status_t ta_ed25519_keypair(uint8_t out_pk[TA_PUBKEY_SIZE],
                               uint8_t out_sk[TA_SECKEY_SIZE]) {
    if (!out_pk || !out_sk) {
        return TA_ERR_INVALID_ARG;
    }
    if (ta_crypto_init() != TA_OK) {
        return TA_ERR_CRYPTO_INIT;
    }
    crypto_sign_ed25519_keypair(out_pk, out_sk);
    return TA_OK;
}

void ta_ed25519_key_id(const uint8_t pk[TA_PUBKEY_SIZE],
                       uint8_t out_key_id[TA_HASH_SIZE]) {
    ta_sha256(pk, TA_PUBKEY_SIZE, out_key_id);
}

/*
 * Build signing message per spec/01-artifact-format-v0.md §5.7:
 *   "tantalum-artifact-sig-v1\0" || payload_hash(32) || key_id(32) || role(1)
 */
static void build_sig_message(const uint8_t payload_hash[TA_HASH_SIZE],
                              const uint8_t key_id[TA_HASH_SIZE],
                              uint8_t role,
                              uint8_t out_msg[TA_DOMAIN_SIG_V1_LEN + TA_HASH_SIZE * 2 + 1]) {
    size_t off = 0;
    memcpy(out_msg + off, TA_DOMAIN_SIG_V1, TA_DOMAIN_SIG_V1_LEN);
    off += TA_DOMAIN_SIG_V1_LEN;
    memcpy(out_msg + off, payload_hash, TA_HASH_SIZE);
    off += TA_HASH_SIZE;
    memcpy(out_msg + off, key_id, TA_HASH_SIZE);
    off += TA_HASH_SIZE;
    out_msg[off] = role;
}

ta_status_t ta_ed25519_sign_artifact(const uint8_t payload_hash[TA_HASH_SIZE],
                                     const uint8_t pk[TA_PUBKEY_SIZE],
                                     const uint8_t sk[TA_SECKEY_SIZE],
                                     uint8_t role,
                                     uint8_t out_sig[TA_SIG_SIZE]) {
    if (!payload_hash || !pk || !sk || !out_sig) {
        return TA_ERR_INVALID_ARG;
    }
    if (ta_crypto_init() != TA_OK) {
        return TA_ERR_CRYPTO_INIT;
    }
    if (role != TA_SIG_ROLE_PUBLISHER && role != TA_SIG_ROLE_BUILDER_ATTESTATION) {
        return TA_ERR_INVALID_KIND;
    }
    uint8_t key_id[TA_HASH_SIZE];
    ta_ed25519_key_id(pk, key_id);

    uint8_t msg[TA_DOMAIN_SIG_V1_LEN + TA_HASH_SIZE * 2 + 1];
    build_sig_message(payload_hash, key_id, role, msg);

    if (crypto_sign_ed25519_detached(out_sig, NULL, msg, sizeof(msg), sk) != 0) {
        return TA_ERR_SIG_INVALID;
    }
    return TA_OK;
}

ta_status_t ta_ed25519_verify_artifact(const uint8_t payload_hash[TA_HASH_SIZE],
                                       const uint8_t pk[TA_PUBKEY_SIZE],
                                       uint8_t role,
                                       const uint8_t sig[TA_SIG_SIZE]) {
    if (!payload_hash || !pk || !sig) {
        return TA_ERR_INVALID_ARG;
    }
    if (ta_crypto_init() != TA_OK) {
        return TA_ERR_CRYPTO_INIT;
    }
    if (role != TA_SIG_ROLE_PUBLISHER && role != TA_SIG_ROLE_BUILDER_ATTESTATION) {
        return TA_ERR_INVALID_KIND;
    }
    uint8_t key_id[TA_HASH_SIZE];
    ta_ed25519_key_id(pk, key_id);

    uint8_t msg[TA_DOMAIN_SIG_V1_LEN + TA_HASH_SIZE * 2 + 1];
    build_sig_message(payload_hash, key_id, role, msg);

    if (crypto_sign_ed25519_verify_detached(sig, msg, sizeof(msg), pk) != 0) {
        return TA_ERR_SIG_INVALID;
    }
    return TA_OK;
}

ta_status_t ta_ed25519_sign_trust(const uint8_t body_hash[TA_HASH_SIZE],
                                  const uint8_t sk[TA_SECKEY_SIZE],
                                  uint8_t out_sig[TA_SIG_SIZE]) {
    if (!body_hash || !sk || !out_sig) return TA_ERR_INVALID_ARG;
    if (ta_crypto_init() != TA_OK) return TA_ERR_CRYPTO_INIT;
    uint8_t msg[TA_DOMAIN_TRUST_V1_LEN + TA_HASH_SIZE];
    memcpy(msg, TA_DOMAIN_TRUST_V1, TA_DOMAIN_TRUST_V1_LEN);
    memcpy(msg + TA_DOMAIN_TRUST_V1_LEN, body_hash, TA_HASH_SIZE);
    if (crypto_sign_ed25519_detached(out_sig, NULL, msg, sizeof(msg), sk) != 0) {
        return TA_ERR_SIG_INVALID;
    }
    return TA_OK;
}

ta_status_t ta_ed25519_verify_trust(const uint8_t body_hash[TA_HASH_SIZE],
                                    const uint8_t pk[TA_PUBKEY_SIZE],
                                    const uint8_t sig[TA_SIG_SIZE]) {
    if (!body_hash || !pk || !sig) return TA_ERR_INVALID_ARG;
    if (ta_crypto_init() != TA_OK) return TA_ERR_CRYPTO_INIT;
    uint8_t msg[TA_DOMAIN_TRUST_V1_LEN + TA_HASH_SIZE];
    memcpy(msg, TA_DOMAIN_TRUST_V1, TA_DOMAIN_TRUST_V1_LEN);
    memcpy(msg + TA_DOMAIN_TRUST_V1_LEN, body_hash, TA_HASH_SIZE);
    if (crypto_sign_ed25519_verify_detached(sig, msg, sizeof(msg), pk) != 0) {
        return TA_ERR_SIG_INVALID;
    }
    return TA_OK;
}

void ta_hex_encode(const uint8_t *in, size_t in_len, char *out_hex_nul) {
    static const char hex_chars[] = "0123456789abcdef";
    for (size_t i = 0; i < in_len; ++i) {
        out_hex_nul[i * 2]     = hex_chars[(in[i] >> 4) & 0x0Fu];
        out_hex_nul[i * 2 + 1] = hex_chars[in[i] & 0x0Fu];
    }
    out_hex_nul[in_len * 2] = '\0';
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

bool ta_hex_decode(const char *hex, uint8_t *out, size_t out_len) {
    if (!hex || !out) {
        return false;
    }
    if (strlen(hex) != out_len * 2) {
        return false;
    }
    for (size_t i = 0; i < out_len; ++i) {
        int hi = hex_nibble(hex[i * 2]);
        int lo = hex_nibble(hex[i * 2 + 1]);
        if (hi < 0 || lo < 0) {
            return false;
        }
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return true;
}
