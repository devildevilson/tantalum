/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#ifndef TA_RUNTIME_FORMAT_H
#define TA_RUNTIME_FORMAT_H

#include "ta/format_v0.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

const char *ta_status_str(ta_status_t st);

/* Borrowed view over a validated canonical string pool */
typedef struct ta_strpool_view_s {
    const uint8_t *offs_bytes; /* little-endian u32[count + 1] */
    const uint8_t *str_bytes;
    uint32_t       count;
    uint32_t       total_bytes;
} ta_strpool_view_t;

typedef struct ta_str_slice_s {
    const char *ptr; /* NOT guaranteed NUL-terminated */
    uint32_t    len;
} ta_str_slice_t;

ta_status_t ta_strpool_parse(const uint8_t *buf, size_t len,
                             uint32_t string_count,
                             ta_strpool_view_t *out_pool);

bool ta_strpool_get(const ta_strpool_view_t *pool, uint32_t idx,
                    ta_str_slice_t *out_str);

typedef struct ta_fn_param_spec_s {
    uint32_t type_id;
    uint8_t  pass_mode;
} ta_fn_param_spec_t;

typedef struct ta_export_field_info_s {
    uint32_t name_str;
    uint32_t type_id;
    uint32_t offset;
    uint32_t default_const; /* CLASS: 1-based ConstDef index of the field default, 0 = none */
} ta_export_field_info_t;

typedef struct ta_export_enum_variant_info_s {
    uint32_t name_str;
    uint8_t  is_composite; /* `enum flags`: a combination of other variants */
    uint64_t value;        /* two's complement bits of the underlying integer */
} ta_export_enum_variant_info_t;

typedef struct ta_export_const_elem_info_s {
    uint32_t name_str;  /* 0 = positional */
    uint32_t const_ref; /* 1-based ConstDef index, smaller than the owner's */
} ta_export_const_elem_info_t;

typedef struct ta_export_const_info_s {
    uint8_t                      kind;      /* ta_const_kind_t */
    uint32_t                     type_id;
    uint64_t                     bits;      /* INT / FLOAT */
    const uint8_t               *bytes;     /* BYTES: points into the parsed block */
    uint32_t                     len;       /* BYTES */
    uint32_t                     elem_count; /* AGG */
    ta_export_const_elem_info_t *elems;      /* AGG */
} ta_export_const_info_t;

/* An exported module constant: its name and its value, ConstDef[const_ref - 1] */
typedef struct ta_export_value_info_s {
    uint32_t name_str;
    uint32_t const_ref;
} ta_export_value_info_t;

/* Decoded summary of a validated TAEX export block */
typedef struct ta_export_fn_info_s {
    uint32_t            name_str;
    uint32_t            calling_conv_str; /* 0 = inherit ExportHeader.target_cc */
    uint16_t            flags;
    uint32_t            ret_type_id;
    uint32_t            param_count;
    ta_fn_param_spec_t *params;
} ta_export_fn_info_t;

typedef struct ta_export_type_info_s {
    uint8_t                 kind;
    uint32_t                name_str;
    uint32_t                abi_profile_str;
    uint32_t                size;
    uint32_t                align;
    uint32_t                elem_type_id; /* VIEW / REF / UNIQUE / SHARED */
    uint8_t                 is_mut;       /* VIEW / REF */
    uint8_t                 tag_bytes;    /* VARIANT */
    uint32_t                payload_off;  /* VARIANT */
    uint32_t                alt_count;    /* VARIANT */
    uint32_t               *alt_type_ids; /* VARIANT */
    uint32_t                field_count;
    ta_export_field_info_t *fields;
    uint32_t                iface_idx;    /* RUNTIME_IFACE */
    uint8_t                 ownership;    /* RUNTIME_IFACE (ta_runtime_iface_ownership_t) */
    uint64_t                array_len;    /* ARRAY */
    uint32_t                fn_ret_tid;   /* FN_PTR */
    uint32_t                fn_param_cnt; /* FN_PTR */
    ta_fn_param_spec_t     *fn_params;    /* FN_PTR */
    uint8_t                 enum_flags;   /* ENUM (TA_ENUM_FLAG_*); underlying type in elem_type_id */
    uint32_t                variant_count; /* ENUM */
    ta_export_enum_variant_info_t *variants; /* ENUM, declaration order */
    uint32_t                impl_iface_count; /* CLASS: interfaces it implements */
    uint32_t               *impl_ifaces;      /* CLASS: IfaceDef indices, increasing */
} ta_export_type_info_t;

typedef struct ta_export_iface_field_info_s {
    uint32_t name_str;
    uint32_t type_id;
    uint8_t  is_mut;
} ta_export_iface_field_info_t;

typedef struct ta_export_iface_method_info_s {
    uint32_t            name_str;
    uint8_t             receiver_mode;
    uint32_t            ret_type_id;
    uint32_t            param_count;
    ta_fn_param_spec_t *params;
} ta_export_iface_method_info_t;

typedef struct ta_export_iface_info_s {
    uint32_t                       name_str;
    uint32_t                       field_count;
    ta_export_iface_field_info_t  *fields;
    uint32_t                       method_count;
    ta_export_iface_method_info_t *methods;
} ta_export_iface_info_t;

typedef struct ta_export_view_s {
    ta_export_header_t      header;
    uint8_t                 exec_api_hash[TA_HASH_SIZE];
    ta_dep_api_ref_t       *dep_apis;
    ta_export_type_info_t  *types;
    uint32_t               *iface_name_strs;
    ta_export_iface_info_t *ifaces;
    ta_export_fn_info_t    *fns;
    uint32_t               *pub_error_strs;
    ta_export_const_info_t *consts;
    ta_export_value_info_t *values;
    ta_strpool_view_t       strings;
} ta_export_view_t;

ta_status_t ta_parse_export_block(const uint8_t *data, size_t len,
                                  ta_export_view_t *out_view);
void ta_export_view_free(ta_export_view_t *view);

/* Decoded view of a validated TAMN manifest section */
typedef struct ta_manifest_view_s {
    ta_manifest_header_t header;
    ta_export_entry_t   *exports;
    ta_strpool_view_t    strings;
} ta_manifest_view_t;

ta_status_t ta_parse_manifest(const uint8_t *data, size_t len,
                              ta_manifest_view_t *out_view);
void ta_manifest_view_free(ta_manifest_view_t *view);

/* Decoded view of a validated TASG signature section */
typedef struct ta_sig_view_s {
    ta_sig_header_t header;
    ta_sig_entry_t *entries;
} ta_sig_view_t;

ta_status_t ta_parse_sig_section(const uint8_t *data, size_t len,
                                 ta_sig_view_t *out_view);
void ta_sig_view_free(ta_sig_view_t *view);

/* Decoded view of TABD (.ta.bindings) */
typedef struct ta_bindings_view_s {
    ta_binding_header_t header;
    ta_fn_binding_t    *fn_bindings;
    ta_meta_binding_t  *meta_bindings;
} ta_bindings_view_t;

ta_status_t ta_parse_bindings(const uint8_t *data, size_t len,
                              ta_bindings_view_t *out_view);
void ta_bindings_view_free(ta_bindings_view_t *view);

/* Decoded view of TAIM (.ta.imports) */
typedef struct ta_imports_view_s {
    ta_import_header_t header;
    ta_import_lib_t   *libs;
    ta_import_sym_t   *syms;
    uint8_t           *exact_hashes; /* exact_hash_count * TA_HASH_SIZE */
    ta_strpool_view_t  strings;
} ta_imports_view_t;

ta_status_t ta_parse_imports(const uint8_t *data, size_t len,
                             ta_imports_view_t *out_view);
void ta_imports_view_free(ta_imports_view_t *view);

/* Decoded view of TAER (.ta.errors) */
typedef struct ta_errors_view_s {
    ta_error_header_t     header;
    ta_error_key_entry_t *entries;
    ta_strpool_view_t     strings;
} ta_errors_view_t;

ta_status_t ta_parse_errors(const uint8_t *data, size_t len,
                            ta_errors_view_t *out_view);
void ta_errors_view_free(ta_errors_view_t *view);

/* Key file (.takey / .tasec) codecs */
ta_status_t ta_encode_pubkey_file(const uint8_t pk[TA_PUBKEY_SIZE],
                                  uint8_t out_buf[TA_WIRE_PUBKEY_FILE_SIZE]);
ta_status_t ta_decode_pubkey_file(const uint8_t *data, size_t len,
                                  uint8_t out_pk[TA_PUBKEY_SIZE]);

ta_status_t ta_encode_seckey_file(const uint8_t pk[TA_PUBKEY_SIZE],
                                  const uint8_t sk[TA_SECKEY_SIZE],
                                  uint8_t out_buf[TA_WIRE_SECKEY_FILE_SIZE]);
ta_status_t ta_decode_seckey_file(const uint8_t *data, size_t len,
                                  uint8_t out_pk[TA_PUBKEY_SIZE],
                                  uint8_t out_sk[TA_SECKEY_SIZE]);

/* Canonical builders for tooling & conformance tests */
typedef struct ta_buf_s {
    uint8_t *data;
    size_t   len;
    size_t   cap;
} ta_buf_t;

void ta_buf_free(ta_buf_t *buf);

typedef struct ta_type_field_spec_s {
    const char *name; /* may be "" for anonymous tuple element */
    uint32_t    type_id;
    uint32_t    offset;
    uint32_t    default_const; /* CLASS only: 1-based index into consts, 0 = no default */
} ta_type_field_spec_t;

typedef struct ta_enum_variant_spec_s {
    const char *name;
    uint64_t    value;
    uint8_t     is_composite;
} ta_enum_variant_spec_t;

typedef struct ta_const_elem_spec_s {
    const char *name;      /* NULL or "" = positional */
    uint32_t    const_ref; /* 1-based index into consts, smaller than the owner's */
} ta_const_elem_spec_t;

typedef struct ta_const_spec_s {
    uint8_t                     kind;    /* ta_const_kind_t */
    uint32_t                    type_id;
    uint64_t                    bits;    /* INT / FLOAT */
    const uint8_t              *bytes;   /* BYTES */
    uint32_t                    len;     /* BYTES */
    const ta_const_elem_spec_t *elems;   /* AGG */
    uint32_t                    elem_count;
} ta_const_spec_t;

typedef struct ta_value_spec_s {
    const char *name;      /* the constant's name in the block, e.g. "max_len" or "limits::max" */
    uint32_t    const_ref; /* 1-based index into consts */
} ta_value_spec_t;

typedef struct ta_type_spec_s {
    uint8_t                     kind;         /* TA_TYPE_KIND_CLASS, TUPLE, VIEW, VARIANT, UNIQUE, SHARED, RUNTIME_IFACE */
    const char                 *name;
    const char                 *abi_profile;  /* CLASS only: NULL -> inherit header abi */
    uint32_t                    size;
    uint32_t                    align;
    uint32_t                    elem_type_id; /* VIEW / UNIQUE / SHARED */
    uint8_t                     is_mut;       /* VIEW only */
    uint8_t                     tag_bytes;    /* VARIANT only (0, 1, 2, 4) */
    uint32_t                    payload_off;  /* VARIANT only */
    const uint32_t             *alt_type_ids; /* VARIANT only */
    uint32_t                    alt_count;    /* VARIANT only */
    const ta_type_field_spec_t *fields;
    uint32_t                    field_count;
    uint32_t                    iface_idx;    /* RUNTIME_IFACE only */
    uint8_t                     ownership;    /* RUNTIME_IFACE only */
    uint64_t                    array_len;    /* ARRAY only */
    uint32_t                    fn_ret_tid;   /* FN_PTR only */
    const ta_fn_param_spec_t   *fn_params;    /* FN_PTR only */
    uint32_t                    fn_param_cnt; /* FN_PTR only */
    uint8_t                     enum_flags;   /* ENUM only; underlying integer type in elem_type_id */
    const ta_enum_variant_spec_t *variants;   /* ENUM only, declaration order */
    uint32_t                    variant_count;
    const uint32_t             *impl_ifaces;  /* CLASS only: IfaceDef indices it implements, increasing */
    uint32_t                    impl_iface_count;
} ta_type_spec_t;

typedef struct ta_iface_field_spec_s {
    const char *name;
    uint32_t    type_id;
    uint8_t     is_mut;
} ta_iface_field_spec_t;

typedef struct ta_iface_method_spec_s {
    const char               *name;
    uint8_t                   receiver_mode;
    uint32_t                  ret_type_id;
    const ta_fn_param_spec_t *params;
    uint32_t                  param_count;
} ta_iface_method_spec_t;

typedef struct ta_iface_spec_s {
    const char                   *name;
    const ta_iface_field_spec_t  *fields;
    uint32_t                      field_count;
    const ta_iface_method_spec_t *methods;
    uint32_t                      method_count;
} ta_iface_spec_t;

typedef struct ta_fn_spec_s {
    const char               *name;
    const char               *calling_conv; /* NULL = inherit ExportHeader.target_cc */
    uint16_t                  flags;
    uint32_t                  ret_type_id;
    const ta_fn_param_spec_t *params;
    uint32_t                  param_count;
} ta_fn_spec_t;

typedef struct ta_export_build_input_s {
    const char            *target_triplet; /* e.g. "linux-x86_64-v1" or custom ASCII */
    const char            *abi_profile;    /* e.g. "std", "C" ("native" forbidden) */
    const char            *target_cc;      /* e.g. "sysv_amd64" */
    const ta_type_spec_t  *types;
    uint32_t               type_count;
    const ta_fn_spec_t    *fns;
    uint32_t               fn_count;
    const char *const     *pub_errors;
    uint32_t               pub_error_count;
    const ta_iface_spec_t *ifaces;
    uint32_t               iface_count;
    const ta_const_spec_t *consts;     /* field defaults and constants, referenced 1-based */
    uint32_t               const_count;
    const ta_value_spec_t *values;     /* exported module constants */
    uint32_t               value_count;
} ta_export_build_input_t;

/* Builds a strictly canonical TAEX block (sorts strings, fns, errors automatically) */
ta_status_t ta_build_export_block(const ta_export_build_input_t *in,
                                  ta_buf_t *out_buf,
                                  uint8_t out_api_hash[TA_HASH_SIZE]);

typedef struct ta_manifest_export_spec_s {
    const char *name;
    const char *section_name; /* NULL if is_embedded == 0 */
    const char *abi_profile;  /* e.g. "std", "C" */
    uint8_t     is_embedded;
    uint8_t     has_compile_layer;
    uint8_t     exec_api_hash[TA_HASH_SIZE];
    uint8_t     compile_api_hash[TA_HASH_SIZE];
} ta_manifest_export_spec_t;

typedef struct ta_manifest_build_input_s {
    uint16_t                         flags;
    const char                      *target_triplet; /* e.g. "linux-x86_64-v1" */
    const char                      *cpu_features;   /* NULL or "" = baseline */
    const char                      *library_id;
    const char                      *version_tag;
    uint64_t                         init_rva;
    uint64_t                         fini_rva;
    const ta_manifest_export_spec_t *exports;
    uint32_t                         export_count;
    uint32_t                         import_lib_count;
    uint32_t                         import_slot_count;
    uint32_t                         error_slot_count;
} ta_manifest_build_input_t;

ta_status_t ta_build_manifest(const ta_manifest_build_input_t *in,
                              ta_buf_t *out_buf);

ta_status_t ta_build_sig_section(const uint8_t payload_hash[TA_HASH_SIZE],
                                 const ta_sig_entry_t *entries,
                                 uint16_t sig_count,
                                 ta_buf_t *out_buf);

ta_status_t ta_build_bindings(const ta_fn_binding_t *fn_bindings,
                              uint32_t fn_bind_count,
                              const ta_meta_binding_t *meta_bindings,
                              uint32_t meta_bind_count,
                              ta_buf_t *out_buf);

typedef struct ta_import_sym_spec_s {
    uint32_t    fn_idx;
    const char *fn_name;
    uint32_t    slot_idx;
} ta_import_sym_spec_t;

typedef struct ta_import_lib_spec_s {
    const char                 *alias;
    const char                 *block;
    uint8_t                     expected_api_hash[TA_HASH_SIZE];
    uint8_t                     policy_kind;
    const char                 *required_lib_id; /* NULL if any */
    const ta_import_sym_spec_t *syms;
    uint32_t                    sym_count;
    const uint8_t              *exact_hashes;     /* exact_hash_count * TA_HASH_SIZE */
    uint32_t                    exact_hash_count;
} ta_import_lib_spec_t;

ta_status_t ta_build_imports(const ta_import_lib_spec_t *libs,
                             uint32_t lib_count,
                             ta_buf_t *out_buf);

typedef struct ta_error_key_spec_s {
    uint8_t     kind;
    uint32_t    owner_idx;
    const char *path;
    uint32_t    slot_idx;
    const char *module;   /* the declaring module; NULL or "" = none */
} ta_error_key_spec_t;

ta_status_t ta_build_errors(const ta_error_key_spec_t *entries,
                            uint32_t entry_count,
                            ta_buf_t *out_buf);

#ifdef __cplusplus
}
#endif

#endif /* TA_RUNTIME_FORMAT_H */
