/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_OBJ_H
#define TA_RUNTIME_OBJ_H

#include "ta/format_v0.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/format.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ta_obj_meta_view_s {
    ta_obj_header_t       header;
    ta_obj_export_frag_t *export_frags;
    ta_obj_import_req_t  *import_reqs;
    ta_obj_link_id_req_t *link_id_reqs;
    uint32_t             *dep_lib_strs;
    ta_strpool_view_t     strings;
} ta_obj_meta_view_t;

ta_status_t ta_parse_obj_meta(const uint8_t *data, size_t len,
                              ta_obj_meta_view_t *out_view);
void ta_obj_meta_view_free(ta_obj_meta_view_t *view);

typedef struct ta_obj_export_frag_spec_s {
    const char *block_name;
    const char *abi_profile;
    const char *export_fn_name;
    const char *elf_sym;
} ta_obj_export_frag_spec_t;

typedef struct ta_obj_import_req_spec_s {
    const char *alias;
    const char *block;
    uint8_t     expected_api_hash[TA_HASH_SIZE];
    uint32_t    fn_idx;
    const char *fn_name;
    const char *local_sym;
} ta_obj_import_req_spec_t;

typedef struct ta_obj_link_id_req_spec_s {
    const char *domain_key;
    const char *entity_key; /* NULL or "" when is_domain_count == 1 */
    const char *target_sym;
    uint64_t    target_offset;
    uint8_t     is_domain_count;
} ta_obj_link_id_req_spec_t;

typedef struct ta_obj_meta_build_input_s {
    uint8_t                          kind; /* TA_OBJ_KIND_TAOBJ or TA_OBJ_KIND_TALIB */
    const char                      *target_triplet;
    const char                      *compiler_id;
    const char                      *module_or_lib_id;
    const ta_obj_export_frag_spec_t *export_frags;
    uint32_t                         export_frag_count;
    const ta_obj_import_req_spec_t  *import_reqs;
    uint32_t                         import_req_count;
    const ta_obj_link_id_req_spec_t *link_id_reqs;
    uint32_t                         link_id_req_count;
    const char *const               *dep_libs;
    uint32_t                         dep_lib_count;
} ta_obj_meta_build_input_t;

ta_status_t ta_build_obj_meta(const ta_obj_meta_build_input_t *in,
                              ta_buf_t *out_buf);

typedef struct ta_obj_verify_result_s {
    uint8_t            *meta_raw;
    ta_obj_meta_view_t  meta;
    ta_sig_view_t       sig;
    bool                has_sig;
    bool                sig_verified;
    uint8_t             payload_hash[TA_HASH_SIZE];
} ta_obj_verify_result_t;

/* Pure-data verifier for TAELF ET_REL (.taobj and .talib) */
ta_status_t ta_verify_obj_bytes(const uint8_t *bytes, size_t len,
                                const ta_elf_verify_opts_t *opts,
                                ta_obj_verify_result_t *out_res);

void ta_obj_verify_result_free(ta_obj_verify_result_t *res);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_OBJ_H */
