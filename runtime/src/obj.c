/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/obj.h"
#include "ta_runtime/crypto.h"

#include <elf.h>
#include <stdlib.h>
#include <string.h>

#ifndef STT_GNU_IFUNC
#define STT_GNU_IFUNC 10
#endif

#ifndef R_X86_64_IRELATIVE
#define R_X86_64_IRELATIVE 37
#endif

static uint16_t rd_u16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static uint32_t rd_u32(const uint8_t *p) {
    return (uint32_t)p[0]
         | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16)
         | ((uint32_t)p[3] << 24);
}

static uint64_t rd_u64(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) v |= ((uint64_t)p[i] << (i * 8));
    return v;
}

static bool buf_push(ta_buf_t *b, const void *src, size_t n) {
    if (n > SIZE_MAX - b->len) return false;
    size_t need = b->len + n;
    if (need > b->cap) {
        size_t ncap = b->cap ? b->cap : 256u;
        while (ncap < need) ncap *= 2u;
        uint8_t *p = realloc(b->data, ncap);
        if (!p) return false;
        b->data = p;
        b->cap = ncap;
    }
    if (n > 0) {
        memcpy(b->data + b->len, src, n);
        b->len += n;
    }
    return true;
}

static bool buf_u8(ta_buf_t *b, uint8_t v) { return buf_push(b, &v, 1); }
static bool buf_u16(ta_buf_t *b, uint16_t v) {
    uint8_t le[2] = { (uint8_t)(v & 0xFFu), (uint8_t)((v >> 8) & 0xFFu) };
    return buf_push(b, le, 2);
}
static bool buf_u32(ta_buf_t *b, uint32_t v) {
    uint8_t le[4] = {
        (uint8_t)(v & 0xFFu), (uint8_t)((v >> 8) & 0xFFu),
        (uint8_t)((v >> 16) & 0xFFu), (uint8_t)((v >> 24) & 0xFFu)
    };
    return buf_push(b, le, 4);
}
static bool buf_u64(ta_buf_t *b, uint64_t v) {
    uint8_t le[8];
    for (int i = 0; i < 8; ++i) le[i] = (uint8_t)((v >> (i * 8)) & 0xFFu);
    return buf_push(b, le, 8);
}

static bool valid_ascii_ident(const char *s, size_t max_len) {
    if (!s || !s[0]) return false;
    size_t n = strlen(s);
    if (n > max_len) return false;
    for (size_t i = 0; i < n; ++i) {
        uint8_t ch = (uint8_t)s[i];
        if (ch < 0x21u || ch > 0x7Eu) return false;
    }
    return true;
}

static ta_status_t parse_ascii_field(const uint8_t *raw, size_t field_sz,
                                     char *out_nul, ta_status_t bad_err) {
    size_t len = 0;
    while (len < field_sz && raw[len] != 0) {
        if (raw[len] < 0x21u || raw[len] > 0x7Eu) return bad_err;
        out_nul[len] = (char)raw[len];
        len++;
    }
    if (len == 0) return bad_err;
    out_nul[len] = '\0';
    for (size_t i = len; i < field_sz; ++i) {
        if (raw[i] != 0) return TA_ERR_NONZERO_RESERVED;
    }
    return TA_OK;
}

static bool push_ascii_field(ta_buf_t *b, const char *s, size_t field_sz) {
    uint8_t padded[64];
    if (field_sz > sizeof(padded) || !valid_ascii_ident(s, field_sz)) return false;
    memset(padded, 0, field_sz);
    memcpy(padded, s, strlen(s));
    return buf_push(b, padded, field_sz);
}

/* ============================================================================
 * .ta.obj ("TAOB") Parser & Builder
 * ============================================================================ */

void ta_obj_meta_view_free(ta_obj_meta_view_t *view) {
    if (!view) return;
    free(view->export_frags);
    free(view->import_reqs);
    free(view->link_id_reqs);
    free(view->dep_lib_strs);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_obj_meta(const uint8_t *data, size_t len,
                              ta_obj_meta_view_t *out_view) {
    if (!data || !out_view) return TA_ERR_INVALID_ARG;
    memset(out_view, 0, sizeof(*out_view));

    if (len < TA_WIRE_OBJ_HEADER_SIZE) return TA_ERR_TRUNCATED;
    if (memcmp(data, TA_MAGIC_OBJ, 4) != 0) return TA_ERR_BAD_MAGIC;

    ta_obj_header_t *h = &out_view->header;
    h->format_version = rd_u16(data + 4);
    h->kind           = data[6];
    h->reserved       = data[7];
    if (h->format_version != TA_FORMAT_VERSION_V1) return TA_ERR_UNSUPPORTED_VERSION;
    if (h->kind != TA_OBJ_KIND_TAOBJ && h->kind != TA_OBJ_KIND_TALIB) return TA_ERR_INVALID_KIND;
    if (h->reserved != 0) return TA_ERR_NONZERO_RESERVED;

    ta_status_t st = parse_ascii_field(data + 8, TA_TRIPLET_SIZE, h->target_triplet, TA_ERR_BAD_TARGET);
    if (st != TA_OK) return st;
    st = parse_ascii_field(data + 40, TA_COMPILER_ID_SIZE, h->compiler_id, TA_ERR_BAD_TARGET);
    if (st != TA_OK) return st;

    h->module_or_lib_str = rd_u32(data + 72);
    h->export_frag_count = rd_u32(data + 76);
    h->import_req_count  = rd_u32(data + 80);
    h->link_id_req_count = rd_u32(data + 84);
    h->dep_lib_count     = rd_u32(data + 88);
    h->string_count      = rd_u32(data + 92);

    uint64_t tables_sz = (uint64_t)h->export_frag_count * TA_WIRE_OBJ_EXPORT_FRAG_SIZE
                       + (uint64_t)h->import_req_count * TA_WIRE_OBJ_IMPORT_REQ_SIZE
                       + (uint64_t)h->link_id_req_count * TA_WIRE_OBJ_LINK_ID_REQ_SIZE
                       + (uint64_t)h->dep_lib_count * TA_WIRE_OBJ_DEP_LIB_SIZE;
    if (tables_sz > len - TA_WIRE_OBJ_HEADER_SIZE) return TA_ERR_TRUNCATED;

    size_t pos = TA_WIRE_OBJ_HEADER_SIZE;

    if (h->export_frag_count > 0) {
        out_view->export_frags = calloc(h->export_frag_count, sizeof(ta_obj_export_frag_t));
        if (!out_view->export_frags) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->export_frag_count; ++i) {
            ta_obj_export_frag_t *ef = &out_view->export_frags[i];
            ef->block_name_str = rd_u32(data + pos);
            st = parse_ascii_field(data + pos + 4, TA_ABI_PROFILE_SIZE, ef->abi_profile, TA_ERR_BAD_ABI_PROFILE);
            if (st != TA_OK) goto fail;
            if (strcmp(ef->abi_profile, TA_ABI_PROFILE_NATIVE) == 0) {
                st = TA_ERR_BAD_ABI_PROFILE; goto fail;
            }
            ef->export_fn_name_str = rd_u32(data + pos + 20);
            ef->elf_sym_str        = rd_u32(data + pos + 24);
            pos += TA_WIRE_OBJ_EXPORT_FRAG_SIZE;
        }
    }

    if (h->import_req_count > 0) {
        out_view->import_reqs = calloc(h->import_req_count, sizeof(ta_obj_import_req_t));
        if (!out_view->import_reqs) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->import_req_count; ++i) {
            ta_obj_import_req_t *ir = &out_view->import_reqs[i];
            ir->alias_str = rd_u32(data + pos);
            ir->block_str = rd_u32(data + pos + 4);
            memcpy(ir->expected_api_hash, data + pos + 8, TA_HASH_SIZE);
            ir->fn_idx        = rd_u32(data + pos + 40);
            ir->fn_name_str   = rd_u32(data + pos + 44);
            ir->local_sym_str = rd_u32(data + pos + 48);
            pos += TA_WIRE_OBJ_IMPORT_REQ_SIZE;
        }
    }

    if (h->link_id_req_count > 0) {
        out_view->link_id_reqs = calloc(h->link_id_req_count, sizeof(ta_obj_link_id_req_t));
        if (!out_view->link_id_reqs) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->link_id_req_count; ++i) {
            ta_obj_link_id_req_t *lr = &out_view->link_id_reqs[i];
            lr->domain_key_str  = rd_u32(data + pos);
            lr->entity_key_str  = rd_u32(data + pos + 4);
            lr->target_sym_str  = rd_u32(data + pos + 8);
            lr->target_offset   = rd_u64(data + pos + 12);
            lr->is_domain_count = data[pos + 20];
            memcpy(lr->reserved, data + pos + 21, 7);
            pos += TA_WIRE_OBJ_LINK_ID_REQ_SIZE;

            if (lr->is_domain_count > 1) { st = TA_ERR_INVALID_FLAGS; goto fail; }
            for (int z = 0; z < 7; ++z) {
                if (lr->reserved[z] != 0) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
            }
        }
    }

    if (h->dep_lib_count > 0) {
        out_view->dep_lib_strs = calloc(h->dep_lib_count, sizeof(uint32_t));
        if (!out_view->dep_lib_strs) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->dep_lib_count; ++i) {
            out_view->dep_lib_strs[i] = rd_u32(data + pos);
            pos += TA_WIRE_OBJ_DEP_LIB_SIZE;
        }
    }

    st = ta_strpool_parse(data + pos, len - pos, h->string_count, &out_view->strings);
    if (st != TA_OK) goto fail;

    if (h->module_or_lib_str == 0 || h->module_or_lib_str >= h->string_count) {
        st = TA_ERR_INVALID_INDEX; goto fail;
    }
    for (uint32_t i = 0; i < h->export_frag_count; ++i) {
        const ta_obj_export_frag_t *ef = &out_view->export_frags[i];
        if (ef->block_name_str == 0 || ef->block_name_str >= h->string_count ||
            ef->export_fn_name_str == 0 || ef->export_fn_name_str >= h->string_count ||
            ef->elf_sym_str == 0 || ef->elf_sym_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }
    for (uint32_t i = 0; i < h->import_req_count; ++i) {
        const ta_obj_import_req_t *ir = &out_view->import_reqs[i];
        if (ir->alias_str == 0 || ir->alias_str >= h->string_count ||
            ir->block_str == 0 || ir->block_str >= h->string_count ||
            ir->fn_name_str == 0 || ir->fn_name_str >= h->string_count ||
            ir->local_sym_str == 0 || ir->local_sym_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }
    for (uint32_t i = 0; i < h->link_id_req_count; ++i) {
        const ta_obj_link_id_req_t *lr = &out_view->link_id_reqs[i];
        if (lr->domain_key_str == 0 || lr->domain_key_str >= h->string_count ||
            lr->target_sym_str == 0 || lr->target_sym_str >= h->string_count ||
            lr->entity_key_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
        if (lr->is_domain_count == 1 && lr->entity_key_str != 0) {
            st = TA_ERR_INVALID_FLAGS; goto fail;
        }
        if (lr->is_domain_count == 0 && lr->entity_key_str == 0) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }
    for (uint32_t i = 0; i < h->dep_lib_count; ++i) {
        if (out_view->dep_lib_strs[i] == 0 || out_view->dep_lib_strs[i] >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }

    return TA_OK;

fail:
    ta_obj_meta_view_free(out_view);
    return st;
}

static int cmp_cstr_ptr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static uint32_t find_str_idx(const char *const *strs, uint32_t cnt, const char *s) {
    if (!s || !s[0]) return 0;
    for (uint32_t i = 0; i < cnt; ++i) {
        if (strcmp(strs[i], s) == 0) return i;
    }
    return UINT32_MAX;
}

ta_status_t ta_build_obj_meta(const ta_obj_meta_build_input_t *in, ta_buf_t *out_buf) {
    if (!in || !out_buf || !in->module_or_lib_id || !in->module_or_lib_id[0]) {
        return TA_ERR_INVALID_ARG;
    }
    if (in->kind != TA_OBJ_KIND_TAOBJ && in->kind != TA_OBJ_KIND_TALIB) {
        return TA_ERR_INVALID_KIND;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    const char *triplet = (in->target_triplet && in->target_triplet[0])
                              ? in->target_triplet : TA_TRIPLET_LINUX_X86_64_V1;
    const char *comp_id = (in->compiler_id && in->compiler_id[0])
                              ? in->compiler_id : "ta-proto-0.1";
    if (!valid_ascii_ident(triplet, TA_TRIPLET_SIZE) ||
        !valid_ascii_ident(comp_id, TA_COMPILER_ID_SIZE)) {
        return TA_ERR_BAD_TARGET;
    }

    uint32_t max_strs = 2u + in->export_frag_count * 3u + in->import_req_count * 4u
                      + in->link_id_req_count * 3u + in->dep_lib_count;
    const char **strs = calloc(max_strs, sizeof(const char *));
    if (!strs) return TA_ERR_OUT_OF_MEMORY;
    uint32_t scnt = 0;
    strs[scnt++] = "";
    strs[scnt++] = in->module_or_lib_id;

    ta_status_t st = TA_OK;
    for (uint32_t i = 0; i < in->export_frag_count; ++i) {
        const ta_obj_export_frag_spec_t *e = &in->export_frags[i];
        const char *abi = (e->abi_profile && e->abi_profile[0]) ? e->abi_profile : TA_ABI_PROFILE_STD;
        if (!valid_ascii_ident(abi, TA_ABI_PROFILE_SIZE) || strcmp(abi, TA_ABI_PROFILE_NATIVE) == 0) {
            st = TA_ERR_BAD_ABI_PROFILE; goto fail;
        }
        if (!e->block_name || !e->export_fn_name || !e->elf_sym) { st = TA_ERR_INVALID_ARG; goto fail; }
        strs[scnt++] = e->block_name;
        strs[scnt++] = e->export_fn_name;
        strs[scnt++] = e->elf_sym;
    }
    for (uint32_t i = 0; i < in->import_req_count; ++i) {
        const ta_obj_import_req_spec_t *r = &in->import_reqs[i];
        if (!r->alias || !r->block || !r->fn_name || !r->local_sym) { st = TA_ERR_INVALID_ARG; goto fail; }
        strs[scnt++] = r->alias;
        strs[scnt++] = r->block;
        strs[scnt++] = r->fn_name;
        strs[scnt++] = r->local_sym;
    }
    for (uint32_t i = 0; i < in->link_id_req_count; ++i) {
        const ta_obj_link_id_req_spec_t *l = &in->link_id_reqs[i];
        if (!l->domain_key || !l->target_sym) { st = TA_ERR_INVALID_ARG; goto fail; }
        if (!l->is_domain_count && (!l->entity_key || !l->entity_key[0])) {
            st = TA_ERR_INVALID_ARG; goto fail;
        }
        strs[scnt++] = l->domain_key;
        if (!l->is_domain_count) strs[scnt++] = l->entity_key;
        strs[scnt++] = l->target_sym;
    }
    for (uint32_t i = 0; i < in->dep_lib_count; ++i) {
        if (!in->dep_libs[i] || !in->dep_libs[i][0]) { st = TA_ERR_INVALID_ARG; goto fail; }
        strs[scnt++] = in->dep_libs[i];
    }

    qsort(strs, scnt, sizeof(const char *), cmp_cstr_ptr);
    uint32_t w = 1;
    for (uint32_t i = 1; i < scnt; ++i) {
        if (strcmp(strs[i], strs[w - 1]) != 0) strs[w++] = strs[i];
    }
    scnt = w;

    if (!buf_push(out_buf, TA_MAGIC_OBJ, 4) ||
        !buf_u16(out_buf, TA_FORMAT_VERSION_V1) ||
        !buf_u8(out_buf, in->kind) ||
        !buf_u8(out_buf, 0) ||
        !push_ascii_field(out_buf, triplet, TA_TRIPLET_SIZE) ||
        !push_ascii_field(out_buf, comp_id, TA_COMPILER_ID_SIZE) ||
        !buf_u32(out_buf, find_str_idx(strs, scnt, in->module_or_lib_id)) ||
        !buf_u32(out_buf, in->export_frag_count) ||
        !buf_u32(out_buf, in->import_req_count) ||
        !buf_u32(out_buf, in->link_id_req_count) ||
        !buf_u32(out_buf, in->dep_lib_count) ||
        !buf_u32(out_buf, scnt)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    for (uint32_t i = 0; i < in->export_frag_count; ++i) {
        const ta_obj_export_frag_spec_t *e = &in->export_frags[i];
        const char *abi = (e->abi_profile && e->abi_profile[0]) ? e->abi_profile : TA_ABI_PROFILE_STD;
        if (!buf_u32(out_buf, find_str_idx(strs, scnt, e->block_name)) ||
            !push_ascii_field(out_buf, abi, TA_ABI_PROFILE_SIZE) ||
            !buf_u32(out_buf, find_str_idx(strs, scnt, e->export_fn_name)) ||
            !buf_u32(out_buf, find_str_idx(strs, scnt, e->elf_sym))) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    for (uint32_t i = 0; i < in->import_req_count; ++i) {
        const ta_obj_import_req_spec_t *r = &in->import_reqs[i];
        if (!buf_u32(out_buf, find_str_idx(strs, scnt, r->alias)) ||
            !buf_u32(out_buf, find_str_idx(strs, scnt, r->block)) ||
            !buf_push(out_buf, r->expected_api_hash, TA_HASH_SIZE) ||
            !buf_u32(out_buf, r->fn_idx) ||
            !buf_u32(out_buf, find_str_idx(strs, scnt, r->fn_name)) ||
            !buf_u32(out_buf, find_str_idx(strs, scnt, r->local_sym))) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    uint8_t z7[7] = {0, 0, 0, 0, 0, 0, 0};
    for (uint32_t i = 0; i < in->link_id_req_count; ++i) {
        const ta_obj_link_id_req_spec_t *l = &in->link_id_reqs[i];
        uint32_t eidx = l->is_domain_count ? 0u : find_str_idx(strs, scnt, l->entity_key);
        if (!buf_u32(out_buf, find_str_idx(strs, scnt, l->domain_key)) ||
            !buf_u32(out_buf, eidx) ||
            !buf_u32(out_buf, find_str_idx(strs, scnt, l->target_sym)) ||
            !buf_u64(out_buf, l->target_offset) ||
            !buf_u8(out_buf, l->is_domain_count ? 1u : 0u) ||
            !buf_push(out_buf, z7, 7)) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    for (uint32_t i = 0; i < in->dep_lib_count; ++i) {
        if (!buf_u32(out_buf, find_str_idx(strs, scnt, in->dep_libs[i]))) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    uint32_t off = 0;
    if (!buf_u32(out_buf, 0)) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    for (uint32_t i = 0; i < scnt; ++i) {
        off += (uint32_t)strlen(strs[i]);
        if (!buf_u32(out_buf, off)) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    }
    for (uint32_t i = 0; i < scnt; ++i) {
        if (!buf_push(out_buf, strs[i], strlen(strs[i]))) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    free(strs);
    return TA_OK;

fail:
    free(strs);
    ta_buf_free(out_buf);
    return st;
}

/* ============================================================================
 * TAELF ET_REL (.taobj / .talib) Pure-Data Verifier
 * ============================================================================ */

void ta_obj_verify_result_free(ta_obj_verify_result_t *res) {
    if (!res) return;
    ta_obj_meta_view_free(&res->meta);
    free(res->meta_raw);
    ta_sig_view_free(&res->sig);
    memset(res, 0, sizeof(*res));
}

typedef struct rel_hash_sec_s {
    const char *name;
    Elf64_Shdr  shdr;
    uint32_t    index;   /* position in the section header table (bound into payload_hash) */
} rel_hash_sec_t;

static bool range_ok(uint64_t off, uint64_t sz, size_t total) {
    return off <= total && sz <= total - off;
}

static bool is_excluded_rel_ta_sec(const char *name) {
    return strcmp(name, TA_SEC_SIG) == 0 ||
           strcmp(name, TA_SEC_DOC) == 0 ||
           strcmp(name, TA_SEC_HINTS) == 0;
}

static bool is_excluded_rel_sec(const char *name) {
    return is_excluded_rel_ta_sec(name) ||
           strcmp(name, ".shstrtab") == 0;
}

ta_status_t ta_verify_obj_bytes(const uint8_t *bytes, size_t len,
                                const ta_elf_verify_opts_t *opts,
                                ta_obj_verify_result_t *out_res) {
    if (!bytes || !out_res) return TA_ERR_INVALID_ARG;
    memset(out_res, 0, sizeof(*out_res));

    if (ta_crypto_init() != TA_OK) return TA_ERR_CRYPTO_INIT;
    if (len < sizeof(Elf64_Ehdr)) return TA_ERR_ELF_FORMAT;

    Elf64_Ehdr ehdr;
    memcpy(&ehdr, bytes, sizeof(ehdr));
    if (memcmp(ehdr.e_ident, ELFMAG, SELFMAG) != 0 ||
        ehdr.e_ident[EI_CLASS] != ELFCLASS64 ||
        ehdr.e_ident[EI_DATA] != ELFDATA2LSB ||
        ehdr.e_type != ET_REL ||
        ehdr.e_machine != EM_X86_64 ||
        ehdr.e_shnum == 0 ||
        ehdr.e_shentsize != sizeof(Elf64_Shdr) ||
        ehdr.e_shstrndx >= ehdr.e_shnum ||
        !range_ok(ehdr.e_shoff, (uint64_t)ehdr.e_shnum * sizeof(Elf64_Shdr), len)) {
        return TA_ERR_ELF_FORMAT;
    }

    Elf64_Shdr shstr_hdr;
    memcpy(&shstr_hdr, bytes + ehdr.e_shoff + (size_t)ehdr.e_shstrndx * sizeof(Elf64_Shdr),
           sizeof(shstr_hdr));
    if (shstr_hdr.sh_type == SHT_NOBITS || !range_ok(shstr_hdr.sh_offset, shstr_hdr.sh_size, len) ||
        shstr_hdr.sh_size == 0) {
        return TA_ERR_ELF_FORMAT;
    }
    const char *shstrtab = (const char *)(bytes + shstr_hdr.sh_offset);
    if (shstrtab[shstr_hdr.sh_size - 1] != '\0') return TA_ERR_ELF_FORMAT;

    rel_hash_sec_t *hsecs = calloc(ehdr.e_shnum, sizeof(rel_hash_sec_t));
    if (!hsecs) return TA_ERR_OUT_OF_MEMORY;
    const char **seen_ta_names = calloc(ehdr.e_shnum, sizeof(const char *));
    if (!seen_ta_names) { free(hsecs); return TA_ERR_OUT_OF_MEMORY; }
    bool *hashed = calloc(ehdr.e_shnum, sizeof(bool));
    if (!hashed) { free(seen_ta_names); free(hsecs); return TA_ERR_OUT_OF_MEMORY; }
    uint32_t hsec_cnt = 0;
    uint32_t seen_ta_cnt = 0;

    bool found_obj = false, found_sig = false;
    Elf64_Shdr obj_shdr = {0}, sig_shdr = {0};
    ta_status_t st = TA_OK;

    for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
        Elf64_Shdr sh;
        memcpy(&sh, bytes + ehdr.e_shoff + (size_t)i * sizeof(Elf64_Shdr), sizeof(sh));
        if (sh.sh_name >= shstr_hdr.sh_size) { st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail; }
        const char *sname = shstrtab + sh.sh_name;

        if (sh.sh_type != SHT_NOBITS && !range_ok(sh.sh_offset, sh.sh_size, len)) {
            st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
        }
        if ((sh.sh_flags & SHF_WRITE) && (sh.sh_flags & SHF_EXECINSTR)) {
            st = TA_ERR_ELF_WX_SEGMENT; goto fail;
        }
        if (sh.sh_type == SHT_INIT_ARRAY || sh.sh_type == SHT_FINI_ARRAY ||
            sh.sh_type == SHT_PREINIT_ARRAY) {
            st = TA_ERR_ELF_FORBIDDEN_INIT_FINI; goto fail;
        }
        if (sh.sh_type == SHT_SYMTAB || sh.sh_type == SHT_DYNSYM) {
            size_t cnt = (size_t)(sh.sh_size / sizeof(Elf64_Sym));
            for (size_t s = 0; s < cnt; ++s) {
                Elf64_Sym sym;
                memcpy(&sym, bytes + sh.sh_offset + s * sizeof(Elf64_Sym), sizeof(sym));
                if (ELF64_ST_TYPE(sym.st_info) == STT_GNU_IFUNC) {
                    st = TA_ERR_ELF_FORBIDDEN_IFUNC; goto fail;
                }
            }
        }
        if (sh.sh_type == SHT_RELA) {
            size_t cnt = (size_t)(sh.sh_size / sizeof(Elf64_Rela));
            for (size_t r = 0; r < cnt; ++r) {
                Elf64_Rela rela;
                memcpy(&rela, bytes + sh.sh_offset + r * sizeof(Elf64_Rela), sizeof(rela));
                if (ELF64_R_TYPE(rela.r_info) == R_X86_64_IRELATIVE) {
                    st = TA_ERR_ELF_FORBIDDEN_IFUNC; goto fail;
                }
            }
        } else if (sh.sh_type == SHT_REL) {
            size_t cnt = (size_t)(sh.sh_size / sizeof(Elf64_Rel));
            for (size_t r = 0; r < cnt; ++r) {
                Elf64_Rel rel;
                memcpy(&rel, bytes + sh.sh_offset + r * sizeof(Elf64_Rel), sizeof(rel));
                if (ELF64_R_TYPE(rel.r_info) == R_X86_64_IRELATIVE) {
                    st = TA_ERR_ELF_FORBIDDEN_IFUNC; goto fail;
                }
            }
        }

        if (strncmp(sname, ".ta.", 4) == 0) {
            for (uint32_t t = 0; t < seen_ta_cnt; ++t) {
                if (strcmp(seen_ta_names[t], sname) == 0) {
                    st = TA_ERR_ELF_FORMAT; goto fail;
                }
            }
            seen_ta_names[seen_ta_cnt++] = sname;

            if (sh.sh_type == SHT_RELA || sh.sh_type == SHT_REL) {
                st = TA_ERR_ELF_FORMAT; goto fail;
            }
            if (is_excluded_rel_ta_sec(sname) &&
                (sh.sh_type != SHT_PROGBITS ||
                 (sh.sh_flags & (SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR)) != 0)) {
                st = TA_ERR_ELF_FORMAT; goto fail;
            }
        } else if (strcmp(sname, ".shstrtab") == 0) {
            if (sh.sh_type != SHT_STRTAB || (sh.sh_flags & SHF_ALLOC) != 0) {
                st = TA_ERR_ELF_FORMAT; goto fail;
            }
        }

        if (strcmp(sname, TA_SEC_OBJ) == 0) {
            if (sh.sh_type != SHT_PROGBITS) { st = TA_ERR_ELF_FORMAT; goto fail; }
            found_obj = true;
            obj_shdr = sh;
        } else if (strcmp(sname, TA_SEC_SIG) == 0) {
            found_sig = true;
            sig_shdr = sh;
        }

        if (strcmp(sname, ".shstrtab") == 0) {
            /* Exactly one .shstrtab, and it is the table the header points to: a second,
             * unhashed STRTAB under this name could otherwise stand in for a hashed one. */
            if (i != ehdr.e_shstrndx) { st = TA_ERR_ELF_FORMAT; goto fail; }
        }
        if (sh.sh_type == SHT_SYMTAB_SHNDX) { st = TA_ERR_ELF_FORMAT; goto fail; }

        if (!is_excluded_rel_sec(sname)) {
            hsecs[hsec_cnt].name = sname;
            hsecs[hsec_cnt].shdr = sh;
            hsecs[hsec_cnt].index = i;
            hashed[i] = true;
            hsec_cnt++;
        } else if (sh.sh_link != 0 || sh.sh_info != 0) {
            /* Unhashed metadata sections never link to anything. */
            st = TA_ERR_ELF_FORMAT; goto fail;
        }
    }
    /* e_shstrndx is either the unique unhashed .shstrtab or a hashed table (LLVM merges section
     * names into .strtab); in both cases the names of hashed sections are hashed explicitly. */
    if (ehdr.e_shstrndx == 0) { st = TA_ERR_ELF_FORMAT; goto fail; }

    /* Every section reference inside hashed data must resolve to a hashed section. Section
     * indices (sh_link, sh_info, st_shndx, group members) are raw numbers, so payload_hash binds
     * each section to its index and no reference may point at an unhashed one. */
    for (uint32_t k = 0; k < hsec_cnt; ++k) {
        const Elf64_Shdr *sh = &hsecs[k].shdr;
        if (sh->sh_link != 0 && (sh->sh_link >= ehdr.e_shnum || !hashed[sh->sh_link])) {
            st = TA_ERR_ELF_FORMAT; goto fail;
        }
        bool info_is_index = sh->sh_type == SHT_REL || sh->sh_type == SHT_RELA ||
                             (sh->sh_flags & SHF_INFO_LINK) != 0;
        if (info_is_index && sh->sh_info != 0 &&
            (sh->sh_info >= ehdr.e_shnum || !hashed[sh->sh_info])) {
            st = TA_ERR_ELF_FORMAT; goto fail;
        }
        if (sh->sh_type == SHT_SYMTAB) {
            size_t cnt = (size_t)(sh->sh_size / sizeof(Elf64_Sym));
            for (size_t si = 0; si < cnt; ++si) {
                Elf64_Sym sym;
                memcpy(&sym, bytes + sh->sh_offset + si * sizeof(Elf64_Sym), sizeof(sym));
                if (sym.st_shndx == SHN_XINDEX) { st = TA_ERR_ELF_FORMAT; goto fail; }
                if (sym.st_shndx != SHN_UNDEF && sym.st_shndx < SHN_LORESERVE &&
                    (sym.st_shndx >= ehdr.e_shnum || !hashed[sym.st_shndx])) {
                    st = TA_ERR_ELF_FORMAT; goto fail;
                }
            }
        } else if (sh->sh_type == SHT_GROUP) {
            size_t cnt = (size_t)(sh->sh_size / sizeof(uint32_t));
            for (size_t gi = 1; gi < cnt; ++gi) {
                uint32_t member;
                memcpy(&member, bytes + sh->sh_offset + gi * sizeof(uint32_t), sizeof(member));
                if (member == 0 || member >= ehdr.e_shnum || !hashed[member]) {
                    st = TA_ERR_ELF_FORMAT; goto fail;
                }
            }
        }
    }

    if (!found_obj || obj_shdr.sh_type == SHT_NOBITS) {
        st = TA_ERR_MISSING_REQUIRED_SECTION; goto fail;
    }

    out_res->meta_raw = malloc((size_t)obj_shdr.sh_size);
    if (!out_res->meta_raw) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    memcpy(out_res->meta_raw, bytes + obj_shdr.sh_offset, (size_t)obj_shdr.sh_size);
    st = ta_parse_obj_meta(out_res->meta_raw, (size_t)obj_shdr.sh_size, &out_res->meta);
    if (st != TA_OK) goto fail;

    /* Compute deterministic payload_hash for ET_REL (.taobj / .talib) */
    ta_sha256_ctx_t hctx;
    ta_sha256_init(&hctx);
    ta_sha256_update(&hctx, (const uint8_t *)TA_DOMAIN_PAYLOAD_V1, TA_DOMAIN_PAYLOAD_V1_LEN);
    ta_sha256_update_u16le(&hctx, ehdr.e_type);
    ta_sha256_update_u16le(&hctx, ehdr.e_machine);
    ta_sha256_update_u32le(&hctx, ehdr.e_flags);

    /* Sections in header-table order (hsecs is filled by ascending index), each bound to its
     * index: references between sections are raw indices, so the index is part of the content. */
    for (uint32_t i = 0; i < hsec_cnt; ++i) {
        uint32_t nlen = (uint32_t)strlen(hsecs[i].name);
        ta_sha256_update_u32le(&hctx, hsecs[i].index);
        ta_sha256_update_u32le(&hctx, nlen);
        ta_sha256_update(&hctx, (const uint8_t *)hsecs[i].name, nlen);
        ta_sha256_update_u32le(&hctx, hsecs[i].shdr.sh_type);
        ta_sha256_update_u64le(&hctx, hsecs[i].shdr.sh_flags);
        ta_sha256_update_u32le(&hctx, hsecs[i].shdr.sh_link);
        ta_sha256_update_u32le(&hctx, hsecs[i].shdr.sh_info);
        ta_sha256_update_u64le(&hctx, hsecs[i].shdr.sh_addralign);
        ta_sha256_update_u64le(&hctx, hsecs[i].shdr.sh_entsize);
        ta_sha256_update_u64le(&hctx, hsecs[i].shdr.sh_size);
        if (hsecs[i].shdr.sh_type != SHT_NOBITS) {
            ta_sha256_update(&hctx, bytes + hsecs[i].shdr.sh_offset, (size_t)hsecs[i].shdr.sh_size);
        }
    }
    ta_sha256_final(&hctx, out_res->payload_hash);

    if (found_sig) {
        st = ta_parse_sig_section(bytes + sig_shdr.sh_offset, (size_t)sig_shdr.sh_size, &out_res->sig);
        if (st != TA_OK) goto fail;
        out_res->has_sig = true;
    }

    if (opts && opts->required_pubkey) {
        if (!found_sig) { st = TA_ERR_SIG_NOT_FOUND; goto fail; }
        uint8_t wanted_kid[TA_HASH_SIZE];
        ta_ed25519_key_id(opts->required_pubkey, wanted_kid);
        bool matched = false, ok = false;
        for (uint16_t i = 0; i < out_res->sig.header.sig_count; ++i) {
            const ta_sig_entry_t *se = &out_res->sig.entries[i];
            if (memcmp(se->key_id, wanted_kid, TA_HASH_SIZE) != 0) continue;
            if (opts->required_role != 0 && se->role != opts->required_role) continue;
            matched = true;
            if (ta_ed25519_verify_artifact(out_res->payload_hash, opts->required_pubkey,
                                           se->role, se->signature) == TA_OK) {
                ok = true; break;
            }
        }
        if (!matched) { st = TA_ERR_SIG_NOT_FOUND; goto fail; }
        if (!ok) { st = TA_ERR_SIG_INVALID; goto fail; }
        out_res->sig_verified = true;
    }

    if (opts && opts->trust_store) {
        if (!found_sig) { st = TA_ERR_SIG_NOT_FOUND; goto fail; }
        ta_str_slice_t id_s;
        ta_strpool_get(&out_res->meta.strings, out_res->meta.header.module_or_lib_str, &id_s);
        char id_buf[512];
        if (id_s.len >= sizeof(id_buf)) { st = TA_ERR_INVALID_INDEX; goto fail; }
        memcpy(id_buf, id_s.ptr, id_s.len);
        id_buf[id_s.len] = '\0';
        st = ta_trust_store_verify_sig(opts->trust_store, id_buf, out_res->payload_hash,
                                       &out_res->sig, opts->required_role, opts->now_unix);
        if (st != TA_OK) goto fail;
        out_res->sig_verified = true;
    }

    free(hsecs);
    free((void *)seen_ta_names);
    free(hashed);
    return TA_OK;

fail:
    free(hsecs);
    free((void *)seen_ta_names);
    free(hashed);
    ta_obj_verify_result_free(out_res);
    return st;
}
