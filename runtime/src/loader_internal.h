/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */
#ifndef TA_LOADER_INTERNAL_H
#define TA_LOADER_INTERNAL_H

#include "ta_runtime/context.h"

ta_status_t ta_lib_check_image(const ta_lib_handle_t *h, const ta_context_image_t *image);
ta_status_t ta_image_bind_self(const ta_program_image_t *program, const ta_lib_read_opts_t *opts);

#endif
