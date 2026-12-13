/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */
#ifndef TA_RUNTIME_CONTEXT_H
#define TA_RUNTIME_CONTEXT_H

#include "ta_runtime/loader.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Trusted, in-memory plan. Indices are zero-based, dependencies first.
 * An edge selects one export block of an existing instance. */
typedef struct {
    const char *alias;
    const char *block;
    uint32_t    provider;
} ta_context_edge_t;

typedef struct {
    const char              *path;
    const char              *library_id;
    const uint8_t           *payload_hash; /* optional additional 32-byte pin */
    const ta_context_edge_t *edges;
    uint32_t                 edge_count;
} ta_context_image_t;

typedef struct {
    const char *key;
    const char *owner;
    const char *path;
    const char *module;
} ta_static_error_t;

/* Already mapped executable. Slot and hook ranges are disjoint whole pages.
 * Only dynamically bound slots belong here. Static errors are in ID order from 1. */
typedef struct {
    const ta_context_edge_t *edges;
    uint32_t                 edge_count;
    const uint8_t           *imports;
    size_t                   imports_size;
    const uint8_t           *errors;
    size_t                   errors_size;
    uint64_t                *import_slots;
    size_t                   import_bytes;
    uint32_t                *error_slots;
    size_t                   error_bytes;
    uint64_t                *hooks;
    size_t                   hook_bytes;
    const ta_static_error_t *static_errors;
    uint32_t                 static_error_count;
} ta_program_image_t;

typedef struct ta_context_s ta_context_t;

/* Synchronous, single-owner lifecycle. Paths are relative to directory.
 * On failure no handle escapes. failed_image == count denotes the program.
 * A non-null program can be bound only once, even if activation fails. */
ta_status_t ta_context_prepare(const char *directory, const ta_context_image_t *images,
                               uint32_t count, const ta_program_image_t *program,
                               const ta_elf_verify_opts_t *verify, ta_context_t **out,
                               uint32_t *failed_image);
/* On failure the context is closed and *ctx cleared, including reverse-order rollback. */
ta_status_t ta_context_activate(ta_context_t **ctx, uint32_t *failed_image, uint32_t *init_error);
void *ta_context_get_fn(const ta_context_t *ctx, uint32_t image, const char *block, uint32_t fn);
ta_error_registry_t *ta_context_errors(ta_context_t *ctx);
/* Close every image and return the first nonzero fini error, if any. */
uint32_t ta_context_close(ta_context_t *ctx);

#ifdef __cplusplus
}
#endif
#endif
