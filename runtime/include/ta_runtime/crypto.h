/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_CRYPTO_H
#define TA_RUNTIME_CRYPTO_H

#include "ta/format_v0.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ta_sha256_ctx_s {
    uint8_t opaque[256];
} ta_sha256_ctx_t;

ta_status_t ta_crypto_init(void);

void ta_sha256_init(ta_sha256_ctx_t *ctx);
void ta_sha256_update(ta_sha256_ctx_t *ctx, const uint8_t *data, size_t len);
void ta_sha256_final(ta_sha256_ctx_t *ctx, uint8_t out_hash[TA_HASH_SIZE]);
void ta_sha256(const uint8_t *data, size_t len, uint8_t out_hash[TA_HASH_SIZE]);

/* Convenience helpers for hashing little-endian fixed-width integers */
void ta_sha256_update_u16le(ta_sha256_ctx_t *ctx, uint16_t v);
void ta_sha256_update_u32le(ta_sha256_ctx_t *ctx, uint32_t v);
void ta_sha256_update_u64le(ta_sha256_ctx_t *ctx, uint64_t v);

/* Ed25519 key generation, key_id = SHA-256(pubkey), artifact signing & verification */
ta_status_t ta_ed25519_keypair(uint8_t out_pk[TA_PUBKEY_SIZE],
                               uint8_t out_sk[TA_SECKEY_SIZE]);

void ta_ed25519_key_id(const uint8_t pk[TA_PUBKEY_SIZE],
                       uint8_t out_key_id[TA_HASH_SIZE]);

ta_status_t ta_ed25519_sign_artifact(const uint8_t payload_hash[TA_HASH_SIZE],
                                     const uint8_t pk[TA_PUBKEY_SIZE],
                                     const uint8_t sk[TA_SECKEY_SIZE],
                                     uint8_t role,
                                     uint8_t out_sig[TA_SIG_SIZE]);

ta_status_t ta_ed25519_verify_artifact(const uint8_t payload_hash[TA_HASH_SIZE],
                                       const uint8_t pk[TA_PUBKEY_SIZE],
                                       uint8_t role,
                                       const uint8_t sig[TA_SIG_SIZE]);

/* .tatrust document signing & verification: Ed25519("tantalum-trust-v1\0" || body_hash) */
ta_status_t ta_ed25519_sign_trust(const uint8_t body_hash[TA_HASH_SIZE],
                                  const uint8_t sk[TA_SECKEY_SIZE],
                                  uint8_t out_sig[TA_SIG_SIZE]);

ta_status_t ta_ed25519_verify_trust(const uint8_t body_hash[TA_HASH_SIZE],
                                    const uint8_t pk[TA_PUBKEY_SIZE],
                                    const uint8_t sig[TA_SIG_SIZE]);

/* Hex helpers */
void ta_hex_encode(const uint8_t *in, size_t in_len, char *out_hex_nul);
bool ta_hex_decode(const char *hex, uint8_t *out, size_t out_len);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_CRYPTO_H */
