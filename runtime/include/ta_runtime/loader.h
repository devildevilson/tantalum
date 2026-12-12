/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_LOADER_H
#define TA_RUNTIME_LOADER_H

#include "ta/format_v0.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/error_registry.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ta_import_provider_s {
    const char        *alias;
    const char        *block;
    const uint8_t     *api_hash;          /* 32-byte expected SHA-256 of provider API */
    const void *const *fn_ptrs;           /* native entry pointers indexed by fn_idx */
    uint32_t           fn_count;
    const char        *library_id;        /* optional provider library_id (required for PUBLISHER_ONLY) */
    const uint8_t     *payload_hash;      /* optional 32-byte provider payload_hash (required for EXACT_PAYLOAD_HASH) */
    int                publisher_verified;/* non-zero if provider's publisher signature passed trust check */
} ta_import_provider_t;

typedef struct ta_lib_read_opts_s {
    const ta_elf_verify_opts_t *verify_opts;       /* optional pubkey & role policy */
    ta_error_registry_t        *error_registry;    /* required if artifact has .ta.errors */
    const ta_import_provider_t *providers;
    uint32_t                    provider_count;
    uint32_t                    max_errors_per_lib; /* 0 => default cap (65536) */
} ta_lib_read_opts_t;

typedef struct ta_lib_handle_s ta_lib_handle_t;

/* The host serializes lifecycle operations and keeps providers alive until close. */
/* Verify, map and bind a library without running init() or publishing its exports. */
ta_status_t ta_lib_prepare(const uint8_t *bytes, size_t len,
                           const ta_lib_read_opts_t *opts, ta_lib_handle_t **out_handle);
/* Snapshot a regular file from offset zero. The caller retains the descriptor and offset. */
ta_status_t ta_lib_prepare_fd(int fd, const ta_lib_read_opts_t *opts, ta_lib_handle_t **out_handle);
ta_status_t ta_lib_prepare_file(const char *path,
                                const ta_lib_read_opts_t *opts, ta_lib_handle_t **out_handle);

/* Run init() once. A failed handle can only be closed. */
ta_status_t ta_lib_activate(ta_lib_handle_t *handle, uint32_t *out_init_error);

/* For a trusted graph loader wiring imports before activation. Do not invoke the
 * address until the provider has activated, and keep it alive while bound. */
void *ta_lib_get_binding_fn(const ta_lib_handle_t *handle, const char *export_name, uint32_t fn_idx);

/* Bind an embedded export without publishing it. The view borrows the handle
 * and the caller's alias and block. Only verified publisher signatures qualify. */
ta_status_t ta_import_provider_from_handle(ta_lib_handle_t *handle, const char *alias,
                                           const char *block, ta_import_provider_t *out);

/* Inspect an embedded contract while the handle is prepared or active. The view borrows the handle. */
const ta_export_view_t *ta_lib_get_export_contract(const ta_lib_handle_t *handle, const char *export_name);

/*
 * Trusted loader std::lib::read(bytes, policy) — Steps 1-8 without dlopen.
 * Verifies container, payload_hash, signature and embedded exports BEFORE
 * mapping or executing a single instruction.
 * On TA_ERR_INIT_FAILED, *out_init_error receives the non-zero error returned by init().
 */
ta_status_t ta_lib_read(const uint8_t *bytes, size_t len,
                        const ta_lib_read_opts_t *opts,
                        ta_lib_handle_t **out_handle,
                        uint32_t *out_init_error);

/* Convenience file wrapper: reads the image once, then prepares and activates it. */
ta_status_t ta_lib_open(const char *path,
                        const ta_lib_read_opts_t *opts,
                        ta_lib_handle_t **out_handle,
                        uint32_t *out_init_error);

/* Resolve a published export by (export_name, fn_idx) after activation. */
void *ta_lib_get_fn(const ta_lib_handle_t *handle,
                    const char *export_name,
                    uint32_t fn_idx);

/* Resolve exported function address by (export_name, fn_name) using embedded TAEX */
void *ta_lib_get_fn_by_name(const ta_lib_handle_t *handle,
                            const char *export_name,
                            const char *fn_name);

const uint8_t *ta_lib_payload_hash(const ta_lib_handle_t *handle);

/* After all users have stopped, run fini() for an active handle and release it.
 * A prepared handle or one whose init() failed is released without fini(). */
ta_status_t ta_lib_close(ta_lib_handle_t *handle, uint32_t *out_fini_error);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_LOADER_H */
