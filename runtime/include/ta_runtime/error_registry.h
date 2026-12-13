/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_ERROR_REGISTRY_H
#define TA_RUNTIME_ERROR_REGISTRY_H

#include "ta/format_v0.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ta_error_registry_s ta_error_registry_t;

ta_error_registry_t *ta_error_registry_create(void);
void ta_error_registry_destroy(ta_error_registry_t *reg);

/*
 * Interns a canonical technical error key into a dense non-zero 32-bit ID.
 * Identical keys always yield the same ID across all loaded libraries/instances.
 * The key string is copied internally and remains valid even after library unload.
 */
ta_status_t ta_error_intern(ta_error_registry_t *reg,
                            const char *canonical_key,
                            uint32_t *out_error_id);

/*
 * Interns a canonical key along with technical owner library ID and error path
 * (e.g. owner="std/io", path="abc::def::err1") for `ta::error_str` & `ta::error_owner`.
 */
ta_status_t ta_error_intern_with_meta(ta_error_registry_t *reg,
                                      const char *canonical_key,
                                      const char *owner, size_t owner_len,
                                      const char *path, size_t path_len,
                                      uint32_t *out_error_id);

ta_status_t ta_error_intern_origin(ta_error_registry_t *reg, const char *canonical_key,
                                   const char *owner, size_t owner_len,
                                   const char *module, size_t module_len,
                                   const char *path, size_t path_len,
                                   uint32_t *out_error_id);

const char *ta_error_lookup_module(ta_error_registry_t *reg, uint32_t error_id);

/*
 * Looks up the technical canonical key for an interned 32-bit error ID.
 * Returns NULL for 0 (no error) or unknown IDs.
 */
const char *ta_error_lookup(ta_error_registry_t *reg, uint32_t error_id);

/* Looks up the technical error path (e.g. "abc::def::err1") or owner (e.g. "std/io"). */
const char *ta_error_lookup_path(ta_error_registry_t *reg, uint32_t error_id);
const char *ta_error_lookup_owner(ta_error_registry_t *reg, uint32_t error_id);

/* Canonical key formatters matching spec/01-artifact-format-v0.md §5.5 */
ta_status_t ta_error_format_public_key(const char *block_name, size_t block_len,
                                       const uint8_t api_hash[TA_HASH_SIZE],
                                       const char *path, size_t path_len,
                                       char *out_buf, size_t out_cap);

ta_status_t ta_error_format_internal_key(const uint8_t payload_hash[TA_HASH_SIZE],
                                         const char *path, size_t path_len,
                                         char *out_buf, size_t out_cap);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_ERROR_REGISTRY_H */
