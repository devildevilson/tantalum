/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */
#ifndef TA_BOOT_H
#define TA_BOOT_H

#include "ta_runtime/context.h"

/* Private linker/bootstrap handoff, not a serialized artifact format. */
typedef struct {
    const ta_context_image_t *images;
    uint32_t                  image_count;
    ta_program_image_t        program;
    const uint8_t           (*roots)[TA_PUBKEY_SIZE];
    size_t                    root_count;
    const uint8_t *const     *documents;
    const size_t             *document_sizes;
    size_t                    document_count;
} ta_boot_plan_t;

extern const ta_boot_plan_t __ta_boot_plan;
typedef struct {
    const uint8_t *ptr;
    uint64_t len;
} ta_arg_view_t;
extern uint32_t __ta_exe_entry_v0(const ta_arg_view_t *args, uint64_t argc, uint32_t *payload);

#endif
