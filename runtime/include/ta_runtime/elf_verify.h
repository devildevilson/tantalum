/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_ELF_VERIFY_H
#define TA_RUNTIME_ELF_VERIFY_H

#include "ta/format_v0.h"
#include "ta_runtime/format.h"
#include "ta_runtime/trust.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ta_elf_verify_result_s {
    ta_manifest_view_t manifest;
    ta_sig_view_t      sig;
    bool               has_sig;
    bool               sig_verified;
    uint8_t            payload_hash[TA_HASH_SIZE];
    uint32_t           pt_load_count;
    uint32_t           ta_section_count;
} ta_elf_verify_result_t;

typedef struct ta_elf_verify_opts_s {
    /* Optional single Ed25519 public key; if non-NULL, requires valid signature by this key */
    const uint8_t          *required_pubkey;
    /* Optional required role (0 = any valid role, or TA_SIG_ROLE_*) */
    uint8_t                 required_role;
    /* Optional offline trust store (.tatrust chain + revocations) */
    const ta_trust_store_t *trust_store;
    /* Optional current UNIX timestamp for expiry checks (0 = ignore expiry) */
    uint64_t                now_unix;
} ta_elf_verify_opts_t;

/*
 * Pure-data verification of a .tadyn TAELF (ELF64) dynamic library artifact
 * (Steps 1-4 of std::lib::read). Executes zero bytes of the input buffer.
 * Fail-closed on any violation.
 */
ta_status_t ta_verify_tadyn_bytes(const uint8_t *bytes, size_t len,
                                  const ta_elf_verify_opts_t *opts,
                                  ta_elf_verify_result_t *out_result);

void ta_elf_verify_result_free(ta_elf_verify_result_t *res);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_ELF_VERIFY_H */
