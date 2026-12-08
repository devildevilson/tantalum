/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_PKG_H
#define TA_RUNTIME_PKG_H

#include "ta/format_v0.h"
#include "ta_runtime/format.h"
#include "ta_runtime/trust.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ta_pkg_manifest_view_s {
    ta_pkg_header_t      header;
    ta_pkg_file_entry_t *files;
    ta_pkg_dep_entry_t  *deps;
    ta_strpool_view_t    strings;
    uint8_t              revision_hash[TA_HASH_SIZE];
} ta_pkg_manifest_view_t;

ta_status_t ta_parse_pkg_manifest(const uint8_t *data, size_t len,
                                  ta_pkg_manifest_view_t *out_view);
void ta_pkg_manifest_view_free(ta_pkg_manifest_view_t *view);

/* Input descriptors for building a canonical .tapkg (tar + zstd) */
typedef struct ta_pkg_input_file_s {
    const char    *path; /* e.g. "cfg/package.tavl", "lib/linux-x86_64-v1/foo.tadyn" */
    const uint8_t *data;
    size_t         len;
} ta_pkg_input_file_t;

typedef struct ta_pkg_dep_spec_s {
    const char *family;
    const char *name;
    const char *ref;
    uint8_t     expected_api[TA_HASH_SIZE];
    uint8_t     has_api_hash;
} ta_pkg_dep_spec_t;

typedef struct ta_pkg_build_input_s {
    const char                *family;
    const char                *name;
    const char                *version_tag;
    const ta_pkg_input_file_t *files;
    uint32_t                   file_count;
    const ta_pkg_dep_spec_t   *deps;
    uint32_t                   dep_count;
    /* Optional Ed25519 signing key (set sign = true to emit pkg.sig) */
    bool                       sign;
    uint8_t                    signer_pk[TA_PUBKEY_SIZE];
    uint8_t                    signer_sk[TA_SECKEY_SIZE];
    uint8_t                    signer_role;
    uint64_t                   timestamp_unix;
} ta_pkg_build_input_t;

ta_status_t ta_pkg_build(const ta_pkg_build_input_t *in,
                         ta_buf_t *out_tapkg,
                         uint8_t out_revision_hash[TA_HASH_SIZE]);

typedef struct ta_pkg_verify_opts_s {
    const uint8_t          *required_pubkey;
    uint8_t                 required_role;
    const ta_trust_store_t *trust_store;
    uint64_t                now_unix;
} ta_pkg_verify_opts_t;

typedef struct ta_pkg_verify_result_s {
    uint8_t                *manifest_raw;
    ta_pkg_manifest_view_t  manifest;
    ta_sig_view_t           sig;
    bool                    has_sig;
    bool                    sig_verified;
    uint8_t                 revision_hash[TA_HASH_SIZE];
} ta_pkg_verify_result_t;

/*
 * Streaming verification of a .tapkg (canonical ustar tar + zstd):
 *   - checks pkg.manifest is entry #0 and pkg.sig (if present) is entry #1
 *   - verifies signature / trust_store against "<family>/<name>"
 *   - rejects .., leading /, non-regular files, .tasec, unknown dirs, out-of-order entries
 *   - verifies exact size and SHA-256 of every file in the archive
 */
ta_status_t ta_pkg_verify_bytes(const uint8_t *bytes, size_t len,
                                const ta_pkg_verify_opts_t *opts,
                                ta_pkg_verify_result_t *out_res);

void ta_pkg_verify_result_free(ta_pkg_verify_result_t *res);

/* Classifies a relative path into TA_PKG_ROLE_* (0 if invalid/forbidden) */
uint8_t ta_pkg_classify_path(const char *path);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_PKG_H */
