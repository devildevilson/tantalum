/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/format.h"
#include "ta_runtime/crypto.h"

#include <stdlib.h>
#include <string.h>

const char *ta_status_str(ta_status_t st) {
    switch (st) {
        case TA_OK:                           return "OK";
        case TA_ERR_INVALID_ARG:              return "invalid argument";
        case TA_ERR_OUT_OF_MEMORY:            return "out of memory";
        case TA_ERR_TRUNCATED:                return "truncated input";
        case TA_ERR_TRAILING_BYTES:           return "unexpected trailing bytes";
        case TA_ERR_BAD_MAGIC:                return "invalid magic";
        case TA_ERR_UNSUPPORTED_VERSION:      return "unsupported format version";
        case TA_ERR_NONZERO_RESERVED:         return "non-zero reserved field";
        case TA_ERR_BAD_TARGET:               return "unsupported target triplet";
        case TA_ERR_BAD_ABI_PROFILE:          return "invalid abi profile";
        case TA_ERR_BAD_STRING_POOL:          return "malformed string pool";
        case TA_ERR_BAD_UTF8:                 return "invalid UTF-8 string";
        case TA_ERR_UNSORTED_TABLE:           return "table not strictly canonically sorted";
        case TA_ERR_INVALID_INDEX:            return "out-of-range table/string index";
        case TA_ERR_INVALID_KIND:             return "invalid discriminant/kind";
        case TA_ERR_INVALID_FLAGS:            return "invalid or inconsistent flags";
        case TA_ERR_ELF_FORMAT:               return "invalid ELF64 container";
        case TA_ERR_ELF_WX_SEGMENT:           return "W^X violation (writable+executable)";
        case TA_ERR_ELF_FORBIDDEN_INIT_FINI:  return "forbidden ELF init/fini section or dynamic tag";
        case TA_ERR_ELF_FORBIDDEN_IFUNC:      return "forbidden GNU IFUNC or IRELATIVE relocation";
        case TA_ERR_ELF_OVERLAP_OR_OOB:       return "overlapping or out-of-bounds ELF segment/section";
        case TA_ERR_MISSING_REQUIRED_SECTION: return "missing required .ta.* section";
        case TA_ERR_HASH_MISMATCH:            return "cryptographic hash mismatch";
        case TA_ERR_SIG_INVALID:              return "invalid cryptographic signature";
        case TA_ERR_SIG_NOT_FOUND:            return "no matching trusted signature found";
        case TA_ERR_CRYPTO_INIT:              return "crypto backend initialization failed";
        case TA_ERR_MAP_FAILED:               return "memory mapping or mprotect failed";
        case TA_ERR_UNSUPPORTED_RELOC:        return "unsupported ELF relocation";
        case TA_ERR_UNRESOLVED_IMPORT:        return "unresolved library/service import";
        case TA_ERR_INIT_FAILED:              return "library init() returned error";
        case TA_ERR_IO:                       return "I/O error";
        case TA_ERR_TRUST_UNAUTHORIZED:       return "signer not authorized for subject scope";
        case TA_ERR_TRUST_REVOKED:            return "key or artifact payload has been revoked";
        case TA_ERR_TRUST_EXPIRED:            return "trust document or grant has expired";
        case TA_ERR_PKG_FORMAT:               return "malformed .tapkg archive or manifest";
        case TA_ERR_PKG_FORBIDDEN_FILE:       return "forbidden path or file (.tasec/traversal/non-regular) in .tapkg";
        case TA_ERR_PKG_COMPRESS:             return "zstd compression or decompression failed";
        case TA_ERR_INVALID_STATE:            return "operation is not valid in the current lifecycle state";
        default:                              return "unknown error";
    }
}

/* ============================================================================
 * Little-endian bounds-checked cursor reader
 * ============================================================================ */

typedef struct cursor_s {
    const uint8_t *buf;
    size_t         len;
    size_t         pos;
} cursor_t;

static bool cur_read_bytes(cursor_t *c, uint8_t *out, size_t n) {
    if (n > c->len - c->pos) {
        return false;
    }
    if (n > 0) {
        memcpy(out, c->buf + c->pos, n);
        c->pos += n;
    }
    return true;
}

static bool cur_read_u8(cursor_t *c, uint8_t *out) {
    if (c->pos >= c->len) return false;
    *out = c->buf[c->pos++];
    return true;
}

static bool cur_read_u16(cursor_t *c, uint16_t *out) {
    uint8_t b[2];
    if (!cur_read_bytes(c, b, 2)) return false;
    *out = (uint16_t)((uint16_t)b[0] | ((uint16_t)b[1] << 8));
    return true;
}

static bool cur_read_u32(cursor_t *c, uint32_t *out) {
    uint8_t b[4];
    if (!cur_read_bytes(c, b, 4)) return false;
    *out = (uint32_t)b[0]
         | ((uint32_t)b[1] << 8)
         | ((uint32_t)b[2] << 16)
         | ((uint32_t)b[3] << 24);
    return true;
}

static bool cur_read_u64(cursor_t *c, uint64_t *out) {
    uint8_t b[8];
    if (!cur_read_bytes(c, b, 8)) return false;
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) {
        v |= ((uint64_t)b[i] << (i * 8));
    }
    *out = v;
    return true;
}

static uint32_t load_u32le(const uint8_t *p) {
    return (uint32_t)p[0]
         | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16)
         | ((uint32_t)p[3] << 24);
}

static bool is_all_zero(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        if (p[i] != 0) return false;
    }
    return true;
}

static bool is_valid_ascii_ident_str(const char *s, size_t max_len) {
    if (!s || s[0] == '\0') return false;
    size_t n = strlen(s);
    if (n > max_len) return false;
    for (size_t i = 0; i < n; ++i) {
        uint8_t ch = (uint8_t)s[i];
        if (ch < 0x21u || ch > 0x7Eu) return false;
    }
    return true;
}

static ta_status_t cur_read_ascii_field(cursor_t *c, char *out_nul,
                                        size_t field_size, ta_status_t bad_char_err) {
    uint8_t raw[64];
    if (field_size > sizeof(raw)) return TA_ERR_INVALID_ARG;
    if (!cur_read_bytes(c, raw, field_size)) return TA_ERR_TRUNCATED;

    size_t len = 0;
    while (len < field_size && raw[len] != 0) {
        if (raw[len] < 0x21u || raw[len] > 0x7Eu) {
            return bad_char_err;
        }
        out_nul[len] = (char)raw[len];
        len++;
    }
    if (len == 0) {
        return bad_char_err;
    }
    out_nul[len] = '\0';
    for (size_t i = len; i < field_size; ++i) {
        if (raw[i] != 0) {
            return TA_ERR_NONZERO_RESERVED;
        }
    }
    return TA_OK;
}

/* ============================================================================
 * Strict UTF-8 validation & bytewise slice comparison
 * ============================================================================ */

static bool is_valid_utf8(const uint8_t *s, size_t len) {
    size_t i = 0;
    while (i < len) {
        uint8_t b0 = s[i];
        if (b0 == 0x00u) {
            return false; /* forbid embedded NUL in string pool */
        } else if (b0 < 0x80u) {
            i += 1;
        } else if ((b0 & 0xE0u) == 0xC0u) {
            if (i + 1 >= len) return false;
            uint8_t b1 = s[i + 1];
            if ((b1 & 0xC0u) != 0x80u) return false;
            uint32_t cp = ((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(b1 & 0x3Fu);
            if (cp < 0x80u) return false; /* overlong */
            i += 2;
        } else if ((b0 & 0xF0u) == 0xE0u) {
            if (i + 2 >= len) return false;
            uint8_t b1 = s[i + 1], b2 = s[i + 2];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return false;
            uint32_t cp = ((uint32_t)(b0 & 0x0Fu) << 12)
                        | ((uint32_t)(b1 & 0x3Fu) << 6)
                        | (uint32_t)(b2 & 0x3Fu);
            if (cp < 0x800u || (cp >= 0xD800u && cp <= 0xDFFFu)) return false;
            i += 3;
        } else if ((b0 & 0xF8u) == 0xF0u) {
            if (i + 3 >= len) return false;
            uint8_t b1 = s[i + 1], b2 = s[i + 2], b3 = s[i + 3];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) {
                return false;
            }
            uint32_t cp = ((uint32_t)(b0 & 0x07u) << 18)
                        | ((uint32_t)(b1 & 0x3Fu) << 12)
                        | ((uint32_t)(b2 & 0x3Fu) << 6)
                        | (uint32_t)(b3 & 0x3Fu);
            if (cp < 0x10000u || cp > 0x10FFFFu) return false;
            i += 4;
        } else {
            return false;
        }
    }
    return true;
}

static int cmp_slices(ta_str_slice_t a, ta_str_slice_t b) {
    uint32_t min_len = a.len < b.len ? a.len : b.len;
    if (min_len > 0) {
        int r = memcmp(a.ptr, b.ptr, min_len);
        if (r != 0) return r;
    }
    if (a.len < b.len) return -1;
    if (a.len > b.len) return 1;
    return 0;
}

/* ============================================================================
 * Canonical String Pool
 * ============================================================================ */

ta_status_t ta_strpool_parse(const uint8_t *buf, size_t len,
                             uint32_t string_count,
                             ta_strpool_view_t *out_pool) {
    if (!buf || !out_pool) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_pool, 0, sizeof(*out_pool));

    /* Offset table has (string_count + 1) u32 entries */
    uint64_t offs_entries = (uint64_t)string_count + 1u;
    if (offs_entries > (UINT64_MAX / 4u)) {
        return TA_ERR_BAD_STRING_POOL;
    }
    size_t offs_bytes_len = (size_t)(offs_entries * 4u);
    if (offs_bytes_len > len) {
        return TA_ERR_TRUNCATED;
    }

    const uint8_t *offs_ptr = buf;
    const uint8_t *str_ptr  = buf + offs_bytes_len;
    size_t remaining        = len - offs_bytes_len;

    uint32_t first_off = load_u32le(offs_ptr);
    if (first_off != 0u) {
        return TA_ERR_BAD_STRING_POOL;
    }

    uint32_t prev_off = 0u;
    ta_str_slice_t prev_slice = { NULL, 0 };

    for (uint32_t i = 0; i < string_count; ++i) {
        uint32_t cur_off  = load_u32le(offs_ptr + (size_t)i * 4u);
        uint32_t next_off = load_u32le(offs_ptr + (size_t)(i + 1u) * 4u);
        if (next_off < cur_off || (size_t)next_off > remaining) {
            return TA_ERR_BAD_STRING_POOL;
        }
        uint32_t slen = next_off - cur_off;
        const uint8_t *sdata = str_ptr + cur_off;

        /* Convention: index 0 must be empty string "" */
        if (i == 0 && slen != 0u) {
            return TA_ERR_BAD_STRING_POOL;
        }
        if (!is_valid_utf8(sdata, slen)) {
            return TA_ERR_BAD_UTF8;
        }

        ta_str_slice_t cur_slice = { (const char *)sdata, slen };
        if (i > 0 && cmp_slices(prev_slice, cur_slice) >= 0) {
            return TA_ERR_UNSORTED_TABLE;
        }
        prev_slice = cur_slice;
        prev_off = next_off;
    }

    if (string_count == 0) {
        if (remaining != 0) {
            return TA_ERR_TRAILING_BYTES;
        }
    } else if ((size_t)prev_off != remaining) {
        return TA_ERR_TRAILING_BYTES;
    }

    out_pool->offs_bytes  = offs_ptr;
    out_pool->str_bytes   = str_ptr;
    out_pool->count       = string_count;
    out_pool->total_bytes = prev_off;
    return TA_OK;
}

bool ta_strpool_get(const ta_strpool_view_t *pool, uint32_t idx,
                    ta_str_slice_t *out_str) {
    if (!pool || !out_str || idx >= pool->count) {
        return false;
    }
    uint32_t start = load_u32le(pool->offs_bytes + (size_t)idx * 4u);
    uint32_t end   = load_u32le(pool->offs_bytes + (size_t)(idx + 1u) * 4u);
    out_str->ptr = (const char *)(pool->str_bytes + start);
    out_str->len = end - start;
    return true;
}

static bool valid_type_id(uint32_t tid, uint32_t type_count) {
    if (tid <= TA_TYPE_BUILTIN_MAX_DEFINED) {
        return true;
    }
    if (tid >= TA_TYPE_USER_BASE && (tid - TA_TYPE_USER_BASE) < type_count) {
        return true;
    }
    return false;
}

/* Built-in integer types that may underlie an ENUM TypeDef. */
static bool is_enum_underlying(uint32_t tid) {
    return (tid >= TA_TYPE_I8 && tid <= TA_TYPE_U64) || tid == TA_TYPE_USIZE || tid == TA_TYPE_ISIZE;
}

static uint32_t enum_underlying_size(uint32_t tid) {
    switch (tid) {
        case TA_TYPE_I8: case TA_TYPE_U8: return 1u;
        case TA_TYPE_I16: case TA_TYPE_U16: return 2u;
        case TA_TYPE_I32: case TA_TYPE_U32: return 4u;
        default: return 8u;
    }
}

/* Whether constant `idx` may stand for a value of `tid`: an INT for bool, integers, error,
   pointer or an ENUM; a FLOAT for f32/f64; BYTES for view(u8); an AGG for a class, tuple or
   array. The constant's own type must be `tid`. */
static bool const_fits_type(const ta_export_view_t *v, uint32_t idx, uint32_t tid) {
    const ta_export_const_info_t *k = &v->consts[idx];
    if (k->type_id != tid) return false;
    const ta_export_type_info_t *t = tid >= TA_TYPE_USER_BASE ? &v->types[tid - TA_TYPE_USER_BASE] : NULL;
    switch (k->kind) {
        case TA_CONST_INT:
            if (t) return t->kind == TA_TYPE_KIND_ENUM || t->kind == TA_TYPE_KIND_FLAGS;
            return tid == TA_TYPE_BOOL || is_enum_underlying(tid) || tid == TA_TYPE_ERROR ||
                   (tid == TA_TYPE_POINTER && k->bits == 0);
        case TA_CONST_FLOAT:
            return tid == TA_TYPE_F32 || tid == TA_TYPE_F64;
        case TA_CONST_BYTES:
            return t && t->kind == TA_TYPE_KIND_VIEW && !t->is_mut && t->elem_type_id == TA_TYPE_U8;
        case TA_CONST_AGG:
            return t && (t->kind == TA_TYPE_KIND_CLASS || t->kind == TA_TYPE_KIND_TUPLE || t->kind == TA_TYPE_KIND_ARRAY);
        default:
            return false;
    }
}

static bool valid_pass_mode(uint8_t m) {
    return m <= TA_PASS_COPY;
}

/* ============================================================================
 * TAEX Export Block Parser & Validator
 * ============================================================================ */

void ta_export_view_free(ta_export_view_t *view) {
    if (!view) return;
    if (view->types) {
        for (uint32_t i = 0; i < view->header.type_count; ++i) {
            free(view->types[i].fields);
            free(view->types[i].alt_type_ids);
            free(view->types[i].fn_params);
            free(view->types[i].variants);
            free(view->types[i].impl_ifaces);
        }
    }
    if (view->consts) {
        for (uint32_t i = 0; i < view->header.const_count; ++i) {
            free(view->consts[i].elems);
        }
        free(view->consts);
    }
    free(view->values);
    if (view->fns) {
        for (uint32_t i = 0; i < view->header.fn_count; ++i) {
            free(view->fns[i].params);
        }
    }
    if (view->ifaces) {
        for (uint32_t i = 0; i < view->header.iface_count; ++i) {
            free(view->ifaces[i].fields);
            if (view->ifaces[i].methods) {
                for (uint32_t m = 0; m < view->ifaces[i].method_count; ++m) {
                    free(view->ifaces[i].methods[m].params);
                }
                free(view->ifaces[i].methods);
            }
        }
        free(view->ifaces);
    }
    free(view->dep_apis);
    free(view->types);
    free(view->iface_name_strs);
    free(view->fns);
    free(view->pub_error_strs);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_export_block(const uint8_t *data, size_t len,
                                  ta_export_view_t *out_view) {
    if (!data || !out_view) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_view, 0, sizeof(*out_view));

    cursor_t c = { data, len, 0 };
    uint8_t magic[4];
    if (!cur_read_bytes(&c, magic, 4)) {
        return TA_ERR_TRUNCATED;
    }
    if (memcmp(magic, TA_MAGIC_EXPORT, 4) != 0) {
        return TA_ERR_BAD_MAGIC;
    }

    ta_export_header_t *h = &out_view->header;
    if (!cur_read_u16(&c, &h->format_version) ||
        !cur_read_u16(&c, &h->reserved)) {
        return TA_ERR_TRUNCATED;
    }
    if (h->format_version != TA_EXPORT_FORMAT_VERSION) {
        return TA_ERR_UNSUPPORTED_VERSION;
    }
    if (h->reserved != 0) {
        return TA_ERR_NONZERO_RESERVED;
    }

    ta_status_t st = cur_read_ascii_field(&c, h->target_triplet, TA_TRIPLET_SIZE, TA_ERR_BAD_TARGET);
    if (st != TA_OK) return st;

    st = cur_read_ascii_field(&c, h->abi_profile, TA_ABI_PROFILE_SIZE, TA_ERR_BAD_ABI_PROFILE);
    if (st != TA_OK) return st;
    /* abi(native) is forbidden for public export blocks */
    if (strcmp(h->abi_profile, TA_ABI_PROFILE_NATIVE) == 0) {
        return TA_ERR_BAD_ABI_PROFILE;
    }

    st = cur_read_ascii_field(&c, h->target_cc, TA_CC_SIZE, TA_ERR_BAD_TARGET);
    if (st != TA_OK) return st;

    if (!cur_read_u32(&c, &h->dep_api_count) ||
        !cur_read_u32(&c, &h->type_count) ||
        !cur_read_u32(&c, &h->iface_count) ||
        !cur_read_u32(&c, &h->fn_count) ||
        !cur_read_u32(&c, &h->pub_error_count) ||
        !cur_read_u32(&c, &h->const_count) ||
        !cur_read_u32(&c, &h->value_count) ||
        !cur_read_u32(&c, &h->string_count)) {
        return TA_ERR_TRUNCATED;
    }

    /* 1. DepApiRef[] */
    if (h->dep_api_count > 0) {
        if ((uint64_t)h->dep_api_count * TA_WIRE_DEP_API_REF_SIZE > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->dep_apis = calloc(h->dep_api_count, sizeof(ta_dep_api_ref_t));
        if (!out_view->dep_apis) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->dep_api_count; ++i) {
            if (!cur_read_bytes(&c, out_view->dep_apis[i].api_hash, TA_HASH_SIZE) ||
                !cur_read_u32(&c, &out_view->dep_apis[i].block_name_str)) {
                st = TA_ERR_TRUNCATED;
                goto fail;
            }
            if (i > 0 && memcmp(out_view->dep_apis[i - 1].api_hash,
                                out_view->dep_apis[i].api_hash, TA_HASH_SIZE) >= 0) {
                st = TA_ERR_UNSORTED_TABLE;
                goto fail;
            }
        }
    }

    /* 2. TypeDef[] */
    if (h->type_count > 0) {
        if ((uint64_t)h->type_count * 8u > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->types = calloc(h->type_count, sizeof(ta_export_type_info_t));
        if (!out_view->types) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->type_count; ++i) {
            uint8_t kind = 0, res[3];
            uint32_t name_str = 0;
            if (!cur_read_u8(&c, &kind) || !cur_read_bytes(&c, res, 3) ||
                !cur_read_u32(&c, &name_str)) {
                st = TA_ERR_TRUNCATED;
                goto fail;
            }
            if (!is_all_zero(res, 3)) {
                st = TA_ERR_NONZERO_RESERVED;
                goto fail;
            }
            out_view->types[i].kind = kind;
            out_view->types[i].name_str = name_str;

            switch (kind) {
                case TA_TYPE_KIND_CLASS: {
                    uint32_t prof_str = 0;
                    uint32_t sz = 0, al = 0, flags = 0;
                    uint32_t p_cnt = 0, f_cnt = 0, i_cnt = 0;
                    if (!cur_read_u32(&c, &prof_str) ||
                        !cur_read_u32(&c, &sz) || !cur_read_u32(&c, &al) ||
                        !cur_read_u32(&c, &flags) || !cur_read_u32(&c, &p_cnt) ||
                        !cur_read_u32(&c, &f_cnt) || !cur_read_u32(&c, &i_cnt)) {
                        st = TA_ERR_TRUNCATED;
                        goto fail;
                    }
                    if (prof_str >= h->string_count) { st = TA_ERR_INVALID_INDEX; goto fail; }
                    if (al == 0 || (al & (al - 1u)) != 0) { st = TA_ERR_INVALID_KIND; goto fail; }
                    out_view->types[i].abi_profile_str = prof_str;
                    out_view->types[i].size = sz;
                    out_view->types[i].align = al;
                    for (uint32_t k = 0; k < p_cnt; ++k) {
                        uint32_t tid = 0, off = 0;
                        if (!cur_read_u32(&c, &tid) || !cur_read_u32(&c, &off)) { st = TA_ERR_TRUNCATED; goto fail; }
                        if (!valid_type_id(tid, h->type_count)) { st = TA_ERR_INVALID_INDEX; goto fail; }
                    }
                    if (f_cnt > 0) {
                        if ((uint64_t)f_cnt * 16u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                        out_view->types[i].fields = calloc(f_cnt, sizeof(ta_export_field_info_t));
                        if (!out_view->types[i].fields) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                        out_view->types[i].field_count = f_cnt;
                    }
                    for (uint32_t k = 0; k < f_cnt; ++k) {
                        uint32_t fname = 0, tid = 0, off = 0, dflt = 0;
                        if (!cur_read_u32(&c, &fname) || !cur_read_u32(&c, &tid) || !cur_read_u32(&c, &off) ||
                            !cur_read_u32(&c, &dflt)) {
                            st = TA_ERR_TRUNCATED; goto fail;
                        }
                        if (fname == 0 || fname >= h->string_count || !valid_type_id(tid, h->type_count) ||
                            dflt > h->const_count) {
                            st = TA_ERR_INVALID_INDEX; goto fail;
                        }
                        out_view->types[i].fields[k].name_str = fname;
                        out_view->types[i].fields[k].type_id = tid;
                        out_view->types[i].fields[k].offset = off;
                        out_view->types[i].fields[k].default_const = dflt;
                    }
                    if (i_cnt > 0) {
                        if ((uint64_t)i_cnt * 4u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                        out_view->types[i].impl_ifaces = calloc(i_cnt, sizeof(uint32_t));
                        if (!out_view->types[i].impl_ifaces) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                        out_view->types[i].impl_iface_count = i_cnt;
                    }
                    for (uint32_t k = 0; k < i_cnt; ++k) {
                        uint32_t if_idx = 0;
                        if (!cur_read_u32(&c, &if_idx)) { st = TA_ERR_TRUNCATED; goto fail; }
                        if (if_idx >= h->iface_count) { st = TA_ERR_INVALID_INDEX; goto fail; }
                        /* canonical: strictly increasing */
                        if (k > 0 && if_idx <= out_view->types[i].impl_ifaces[k - 1]) { st = TA_ERR_UNSORTED_TABLE; goto fail; }
                        out_view->types[i].impl_ifaces[k] = if_idx;
                    }
                    break;
                }
                case TA_TYPE_KIND_OPAQUE: {
                    uint32_t flags = 0;
                    if (!cur_read_u32(&c, &flags)) { st = TA_ERR_TRUNCATED; goto fail; }
                    break;
                }
                case TA_TYPE_KIND_TUPLE: {
                    uint32_t sz = 0, al = 0, cnt = 0;
                    if (!cur_read_u32(&c, &sz) || !cur_read_u32(&c, &al) || !cur_read_u32(&c, &cnt)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    out_view->types[i].size = sz;
                    out_view->types[i].align = al;
                    if (cnt > 0) {
                        if ((uint64_t)cnt * 12u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                        out_view->types[i].fields = calloc(cnt, sizeof(ta_export_field_info_t));
                        if (!out_view->types[i].fields) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                        out_view->types[i].field_count = cnt;
                    }
                    for (uint32_t k = 0; k < cnt; ++k) {
                        uint32_t ename = 0, tid = 0, off = 0;
                        if (!cur_read_u32(&c, &ename) || !cur_read_u32(&c, &tid) || !cur_read_u32(&c, &off)) {
                            st = TA_ERR_TRUNCATED; goto fail;
                        }
                        if (ename >= h->string_count || !valid_type_id(tid, h->type_count)) {
                            st = TA_ERR_INVALID_INDEX; goto fail;
                        }
                        out_view->types[i].fields[k].name_str = ename;
                        out_view->types[i].fields[k].type_id = tid;
                        out_view->types[i].fields[k].offset = off;
                    }
                    break;
                }
                case TA_TYPE_KIND_UNION: {
                    uint32_t sz = 0, al = 0, cnt = 0;
                    if (!cur_read_u32(&c, &sz) || !cur_read_u32(&c, &al) || !cur_read_u32(&c, &cnt)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (al == 0 || (al & (al - 1u)) != 0) { st = TA_ERR_INVALID_KIND; goto fail; }
                    out_view->types[i].size = sz;
                    out_view->types[i].align = al;
                    if (cnt > 0) {
                        if ((uint64_t)cnt * 8u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                        out_view->types[i].fields = calloc(cnt, sizeof(ta_export_field_info_t));
                        if (!out_view->types[i].fields) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                        out_view->types[i].field_count = cnt;
                    }
                    for (uint32_t k = 0; k < cnt; ++k) {
                        uint32_t aname = 0, tid = 0;
                        if (!cur_read_u32(&c, &aname) || !cur_read_u32(&c, &tid)) {
                            st = TA_ERR_TRUNCATED; goto fail;
                        }
                        if (aname == 0 || aname >= h->string_count || !valid_type_id(tid, h->type_count)) {
                            st = TA_ERR_INVALID_INDEX; goto fail;
                        }
                        out_view->types[i].fields[k].name_str = aname;
                        out_view->types[i].fields[k].type_id = tid;
                        out_view->types[i].fields[k].offset = 0;
                    }
                    break;
                }
                case TA_TYPE_KIND_VARIANT: {
                    uint32_t sz = 0, al = 0, poff = 0, cnt = 0;
                    uint8_t tbytes = 0, r3[3];
                    if (!cur_read_u32(&c, &sz) || !cur_read_u32(&c, &al) ||
                        !cur_read_u8(&c, &tbytes) || !cur_read_bytes(&c, r3, 3) ||
                        !cur_read_u32(&c, &poff) || !cur_read_u32(&c, &cnt)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (!is_all_zero(r3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                    if (tbytes != 0 && tbytes != 1 && tbytes != 2 && tbytes != 4) {
                        st = TA_ERR_INVALID_KIND; goto fail;
                    }
                    out_view->types[i].size = sz;
                    out_view->types[i].align = al;
                    out_view->types[i].tag_bytes = tbytes;
                    out_view->types[i].payload_off = poff;
                    if (cnt > 0) {
                        if ((uint64_t)cnt * 4u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                        out_view->types[i].alt_type_ids = calloc(cnt, sizeof(uint32_t));
                        if (!out_view->types[i].alt_type_ids) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                        out_view->types[i].alt_count = cnt;
                    }
                    for (uint32_t k = 0; k < cnt; ++k) {
                        uint32_t tid = 0;
                        if (!cur_read_u32(&c, &tid)) { st = TA_ERR_TRUNCATED; goto fail; }
                        if (!valid_type_id(tid, h->type_count)) { st = TA_ERR_INVALID_INDEX; goto fail; }
                        out_view->types[i].alt_type_ids[k] = tid;
                    }
                    break;
                }
                case TA_TYPE_KIND_VIEW:
                case TA_TYPE_KIND_REF: {
                    uint32_t tid = 0;
                    uint8_t is_mut = 0, r3[3];
                    if (!cur_read_u32(&c, &tid) || !cur_read_u8(&c, &is_mut) || !cur_read_bytes(&c, r3, 3)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (!is_all_zero(r3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                    if (is_mut > 1 || !valid_type_id(tid, h->type_count)) { st = TA_ERR_INVALID_INDEX; goto fail; }
                    out_view->types[i].elem_type_id = tid;
                    out_view->types[i].is_mut = is_mut;
                    out_view->types[i].size = (kind == TA_TYPE_KIND_VIEW) ? 16u : 8u;
                    out_view->types[i].align = 8u;
                    break;
                }
                case TA_TYPE_KIND_FLAGS: {
                    uint32_t tid = 0;
                    if (!cur_read_u32(&c, &tid)) { st = TA_ERR_TRUNCATED; goto fail; }
                    if (tid < TA_TYPE_USER_BASE || !valid_type_id(tid, h->type_count)) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                    out_view->types[i].elem_type_id = tid; /* size and align: those of the enum */
                    break;
                }
                case TA_TYPE_KIND_UNIQUE:
                case TA_TYPE_KIND_SHARED: {
                    uint32_t tid = 0;
                    if (!cur_read_u32(&c, &tid)) { st = TA_ERR_TRUNCATED; goto fail; }
                    if (!valid_type_id(tid, h->type_count)) { st = TA_ERR_INVALID_INDEX; goto fail; }
                    out_view->types[i].elem_type_id = tid;
                    out_view->types[i].size = (kind == TA_TYPE_KIND_UNIQUE) ? 16u : 8u;
                    out_view->types[i].align = 8u;
                    break;
                }
                case TA_TYPE_KIND_RUNTIME_IFACE: {
                    uint32_t if_idx = 0;
                    uint8_t own = 0, r3[3];
                    if (!cur_read_u32(&c, &if_idx) || !cur_read_u8(&c, &own) || !cur_read_bytes(&c, r3, 3)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (!is_all_zero(r3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                    if (if_idx >= h->iface_count || own > TA_OWN_MUT_BORROW) { st = TA_ERR_INVALID_INDEX; goto fail; }
                    out_view->types[i].iface_idx = if_idx;
                    out_view->types[i].ownership = own;
                    out_view->types[i].size = 16u;
                    out_view->types[i].align = 8u;
                    break;
                }
                case TA_TYPE_KIND_ARRAY: {
                    uint32_t etid = 0, sz = 0, al = 0;
                    uint64_t alen = 0;
                    if (!cur_read_u32(&c, &etid) || !cur_read_u64(&c, &alen) ||
                        !cur_read_u32(&c, &sz) || !cur_read_u32(&c, &al)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (!valid_type_id(etid, h->type_count) || al == 0 || (al & (al - 1u)) != 0) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                    out_view->types[i].elem_type_id = etid;
                    out_view->types[i].array_len = alen;
                    out_view->types[i].size = sz;
                    out_view->types[i].align = al;
                    break;
                }
                case TA_TYPE_KIND_FN_PTR: {
                    if (strcmp(h->abi_profile, TA_ABI_PROFILE_C) != 0) { st = TA_ERR_BAD_ABI_PROFILE; goto fail; }
                    uint32_t rtid = 0, pcnt = 0;
                    if (!cur_read_u32(&c, &rtid) || !cur_read_u32(&c, &pcnt)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (!valid_type_id(rtid, h->type_count)) { st = TA_ERR_INVALID_INDEX; goto fail; }
                    if ((uint64_t)pcnt * 8u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                    out_view->types[i].fn_ret_tid = rtid;
                    out_view->types[i].fn_param_cnt = pcnt;
                    out_view->types[i].size = 8u;
                    out_view->types[i].align = 8u;
                    if (pcnt > 0) {
                        out_view->types[i].fn_params = calloc(pcnt, sizeof(ta_fn_param_spec_t));
                        if (!out_view->types[i].fn_params) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                    }
                    for (uint32_t p = 0; p < pcnt; ++p) {
                        uint32_t ptid = 0;
                        uint8_t pm = 0, pr3[3];
                        if (!cur_read_u32(&c, &ptid) || !cur_read_u8(&c, &pm) || !cur_read_bytes(&c, pr3, 3)) {
                            st = TA_ERR_TRUNCATED; goto fail;
                        }
                        if (!is_all_zero(pr3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                        if (!valid_type_id(ptid, h->type_count) || pm > TA_PASS_MUT_VALUE) {
                            st = TA_ERR_INVALID_INDEX; goto fail;
                        }
                        out_view->types[i].fn_params[p].type_id = ptid;
                        out_view->types[i].fn_params[p].pass_mode = pm;
                    }
                    break;
                }
                case TA_TYPE_KIND_ENUM: {
                    uint32_t utid = 0, vcnt = 0;
                    uint8_t eflags = 0, r3[3];
                    if (!cur_read_u32(&c, &utid) || !cur_read_u8(&c, &eflags) || !cur_read_bytes(&c, r3, 3) ||
                        !cur_read_u32(&c, &vcnt)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (!is_all_zero(r3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                    if (!is_enum_underlying(utid) || (eflags & ~TA_ENUM_FLAG_FLAGS) != 0) {
                        st = TA_ERR_INVALID_KIND; goto fail;
                    }
                    if ((uint64_t)vcnt * 16u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                    out_view->types[i].elem_type_id = utid;
                    out_view->types[i].enum_flags = eflags;
                    out_view->types[i].size = enum_underlying_size(utid);
                    out_view->types[i].align = enum_underlying_size(utid);
                    if (vcnt > 0) {
                        out_view->types[i].variants = calloc(vcnt, sizeof(ta_export_enum_variant_info_t));
                        if (!out_view->types[i].variants) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                        out_view->types[i].variant_count = vcnt;
                    }
                    for (uint32_t k = 0; k < vcnt; ++k) {
                        uint32_t vname = 0;
                        uint8_t comp = 0, vr3[3];
                        uint64_t val = 0;
                        if (!cur_read_u32(&c, &vname) || !cur_read_u8(&c, &comp) || !cur_read_bytes(&c, vr3, 3) ||
                            !cur_read_u64(&c, &val)) {
                            st = TA_ERR_TRUNCATED; goto fail;
                        }
                        if (!is_all_zero(vr3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                        if (comp > 1 || (comp && !(eflags & TA_ENUM_FLAG_FLAGS))) { st = TA_ERR_INVALID_KIND; goto fail; }
                        out_view->types[i].variants[k].name_str = vname;
                        out_view->types[i].variants[k].is_composite = comp;
                        out_view->types[i].variants[k].value = val;
                    }
                    break;
                }
                case TA_TYPE_KIND_EXTERNAL_TYPE: {
                    uint32_t dep_idx = 0, rname = 0;
                    if (!cur_read_u32(&c, &dep_idx) || !cur_read_u32(&c, &rname)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (dep_idx >= h->dep_api_count || rname == 0 || rname >= h->string_count) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                    break;
                }
                default:
                    st = TA_ERR_INVALID_KIND;
                    goto fail;
            }
        }
    }

    /* 3. IfaceDef[] */
    if (h->iface_count > 0) {
        if ((uint64_t)h->iface_count * 12u > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->iface_name_strs = calloc(h->iface_count, sizeof(uint32_t));
        out_view->ifaces = calloc(h->iface_count, sizeof(ta_export_iface_info_t));
        if (!out_view->iface_name_strs || !out_view->ifaces) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->iface_count; ++i) {
            uint32_t name_str = 0, f_cnt = 0, m_cnt = 0;
            if (!cur_read_u32(&c, &name_str) || !cur_read_u32(&c, &f_cnt) || !cur_read_u32(&c, &m_cnt)) {
                st = TA_ERR_TRUNCATED; goto fail;
            }
            out_view->iface_name_strs[i] = name_str;
            out_view->ifaces[i].name_str = name_str;
            if (f_cnt > 0) {
                if ((uint64_t)f_cnt * 12u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                out_view->ifaces[i].fields = calloc(f_cnt, sizeof(ta_export_iface_field_info_t));
                if (!out_view->ifaces[i].fields) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                out_view->ifaces[i].field_count = f_cnt;
            }
            for (uint32_t k = 0; k < f_cnt; ++k) {
                uint32_t fname = 0, tid = 0;
                uint8_t is_mut = 0, r3[3];
                if (!cur_read_u32(&c, &fname) || !cur_read_u32(&c, &tid) ||
                    !cur_read_u8(&c, &is_mut) || !cur_read_bytes(&c, r3, 3)) {
                    st = TA_ERR_TRUNCATED; goto fail;
                }
                if (!is_all_zero(r3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                if (fname == 0 || fname >= h->string_count || is_mut > 1 || !valid_type_id(tid, h->type_count)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
                out_view->ifaces[i].fields[k].name_str = fname;
                out_view->ifaces[i].fields[k].type_id = tid;
                out_view->ifaces[i].fields[k].is_mut = is_mut;
            }
            if (m_cnt > 0) {
                if ((uint64_t)m_cnt * 16u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                out_view->ifaces[i].methods = calloc(m_cnt, sizeof(ta_export_iface_method_info_t));
                if (!out_view->ifaces[i].methods) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                out_view->ifaces[i].method_count = m_cnt;
            }
            for (uint32_t k = 0; k < m_cnt; ++k) {
                uint32_t mname = 0, ret_tid = 0, p_cnt = 0;
                uint8_t rcv = 0, r3[3];
                if (!cur_read_u32(&c, &mname) || !cur_read_u8(&c, &rcv) || !cur_read_bytes(&c, r3, 3) ||
                    !cur_read_u32(&c, &ret_tid) || !cur_read_u32(&c, &p_cnt)) {
                    st = TA_ERR_TRUNCATED; goto fail;
                }
                if (!is_all_zero(r3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                if (mname == 0 || mname >= h->string_count || !valid_pass_mode(rcv) ||
                    !valid_type_id(ret_tid, h->type_count)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
                out_view->ifaces[i].methods[k].name_str = mname;
                out_view->ifaces[i].methods[k].receiver_mode = rcv;
                out_view->ifaces[i].methods[k].ret_type_id = ret_tid;
                if (p_cnt > 0) {
                    if ((uint64_t)p_cnt * 8u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                    out_view->ifaces[i].methods[k].params = calloc(p_cnt, sizeof(ta_fn_param_spec_t));
                    if (!out_view->ifaces[i].methods[k].params) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                    out_view->ifaces[i].methods[k].param_count = p_cnt;
                }
                for (uint32_t p = 0; p < p_cnt; ++p) {
                    uint32_t ptid = 0;
                    uint8_t pm = 0, pr3[3];
                    if (!cur_read_u32(&c, &ptid) || !cur_read_u8(&c, &pm) || !cur_read_bytes(&c, pr3, 3)) {
                        st = TA_ERR_TRUNCATED; goto fail;
                    }
                    if (!is_all_zero(pr3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
                    if (!valid_type_id(ptid, h->type_count) || !valid_pass_mode(pm)) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                    out_view->ifaces[i].methods[k].params[p].type_id = ptid;
                    out_view->ifaces[i].methods[k].params[p].pass_mode = pm;
                }
            }
        }
    }

    /* 4. FnDef[] */
    if (h->fn_count > 0) {
        if ((uint64_t)h->fn_count * 20u > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->fns = calloc(h->fn_count, sizeof(ta_export_fn_info_t));
        if (!out_view->fns) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->fn_count; ++i) {
            ta_export_fn_info_t *fn = &out_view->fns[i];
            uint16_t fn_res = 0;
            if (!cur_read_u32(&c, &fn->name_str) ||
                !cur_read_u32(&c, &fn->calling_conv_str) ||
                !cur_read_u16(&c, &fn->flags) ||
                !cur_read_u16(&c, &fn_res) ||
                !cur_read_u32(&c, &fn->ret_type_id) ||
                !cur_read_u32(&c, &fn->param_count)) {
                st = TA_ERR_TRUNCATED;
                goto fail;
            }
            if (fn_res != 0) {
                st = TA_ERR_NONZERO_RESERVED;
                goto fail;
            }
            if (fn->calling_conv_str >= h->string_count) {
                st = TA_ERR_INVALID_INDEX;
                goto fail;
            }
            if ((fn->flags & ~TA_FN_FLAGS_KNOWN_MASK) != 0) {
                st = TA_ERR_INVALID_FLAGS;
                goto fail;
            }
            if (!valid_type_id(fn->ret_type_id, h->type_count)) {
                st = TA_ERR_INVALID_INDEX;
                goto fail;
            }
            if ((uint64_t)fn->param_count * 8u > (len - c.pos)) {
                st = TA_ERR_TRUNCATED;
                goto fail;
            }
            if (fn->param_count > 0) {
                fn->params = calloc(fn->param_count, sizeof(ta_fn_param_spec_t));
                if (!fn->params) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
            for (uint32_t p = 0; p < fn->param_count; ++p) {
                uint32_t ptid = 0;
                uint8_t pm = 0, pr3[3];
                if (!cur_read_u32(&c, &ptid) || !cur_read_u8(&c, &pm) || !cur_read_bytes(&c, pr3, 3)) {
                    st = TA_ERR_TRUNCATED;
                    goto fail;
                }
                if (!is_all_zero(pr3, 3)) {
                    st = TA_ERR_NONZERO_RESERVED;
                    goto fail;
                }
                if (!valid_type_id(ptid, h->type_count) || !valid_pass_mode(pm)) {
                    st = TA_ERR_INVALID_INDEX;
                    goto fail;
                }
                fn->params[p].type_id = ptid;
                fn->params[p].pass_mode = pm;
            }
        }
    }

    /* A method: `Class.method`, its receiver first. */
    for (uint32_t i = 0; i < h->fn_count; ++i) {
        const ta_export_fn_info_t *fn = &out_view->fns[i];
        if ((fn->flags & TA_FN_FLAG_METHOD) == 0) continue;
        if (fn->param_count == 0 || fn->params[0].type_id < TA_TYPE_USER_BASE ||
            (fn->params[0].pass_mode != TA_PASS_VALUE && fn->params[0].pass_mode != TA_PASS_MUT_VALUE)) {
            st = TA_ERR_INVALID_KIND;
            goto fail;
        }
    }

    /* 5. PubErrorDef[] */
    if (h->pub_error_count > 0) {
        if ((uint64_t)h->pub_error_count * TA_WIRE_PUB_ERROR_DEF_SIZE > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->pub_error_strs = calloc(h->pub_error_count, sizeof(uint32_t));
        if (!out_view->pub_error_strs) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->pub_error_count; ++i) {
            if (!cur_read_u32(&c, &out_view->pub_error_strs[i])) {
                st = TA_ERR_TRUNCATED;
                goto fail;
            }
        }
    }

    /* 6. ConstDef[]: field default values; an aggregate refers only to earlier entries */
    if (h->const_count > 0) {
        if ((uint64_t)h->const_count * 12u > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->consts = calloc(h->const_count, sizeof(ta_export_const_info_t));
        if (!out_view->consts) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->const_count; ++i) {
            ta_export_const_info_t *k = &out_view->consts[i];
            uint8_t r3[3];
            if (!cur_read_u8(&c, &k->kind) || !cur_read_bytes(&c, r3, 3) || !cur_read_u32(&c, &k->type_id)) {
                st = TA_ERR_TRUNCATED; goto fail;
            }
            if (!is_all_zero(r3, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
            if (!valid_type_id(k->type_id, h->type_count)) { st = TA_ERR_INVALID_INDEX; goto fail; }
            switch (k->kind) {
                case TA_CONST_INT:
                case TA_CONST_FLOAT:
                    if (!cur_read_u64(&c, &k->bits)) { st = TA_ERR_TRUNCATED; goto fail; }
                    break;
                case TA_CONST_BYTES: {
                    if (!cur_read_u32(&c, &k->len)) { st = TA_ERR_TRUNCATED; goto fail; }
                    uint64_t padded = ((uint64_t)k->len + 3u) & ~(uint64_t)3u;
                    if (padded > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                    k->bytes = data + c.pos;
                    if (!is_all_zero(data + c.pos + k->len, (size_t)(padded - k->len))) {
                        st = TA_ERR_NONZERO_RESERVED; goto fail;
                    }
                    c.pos += (size_t)padded;
                    break;
                }
                case TA_CONST_AGG: {
                    if (!cur_read_u32(&c, &k->elem_count)) { st = TA_ERR_TRUNCATED; goto fail; }
                    if ((uint64_t)k->elem_count * 8u > (len - c.pos)) { st = TA_ERR_TRUNCATED; goto fail; }
                    if (k->elem_count > 0) {
                        k->elems = calloc(k->elem_count, sizeof(ta_export_const_elem_info_t));
                        if (!k->elems) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
                    }
                    for (uint32_t e = 0; e < k->elem_count; ++e) {
                        if (!cur_read_u32(&c, &k->elems[e].name_str) || !cur_read_u32(&c, &k->elems[e].const_ref)) {
                            st = TA_ERR_TRUNCATED; goto fail;
                        }
                        if (k->elems[e].const_ref == 0 || k->elems[e].const_ref > i) {
                            st = TA_ERR_INVALID_INDEX; goto fail;
                        }
                    }
                    break;
                }
                default:
                    st = TA_ERR_INVALID_KIND;
                    goto fail;
            }
        }
    }

    /* 6b. ValueDef[]: exported constants, by name */
    if (h->value_count > 0) {
        if ((uint64_t)h->value_count * TA_WIRE_VALUE_DEF_SIZE > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->values = calloc(h->value_count, sizeof(ta_export_value_info_t));
        if (!out_view->values) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->value_count; ++i) {
            ta_export_value_info_t *v = &out_view->values[i];
            if (!cur_read_u32(&c, &v->name_str) || !cur_read_u32(&c, &v->const_ref)) {
                st = TA_ERR_TRUNCATED; goto fail;
            }
            if (v->const_ref == 0 || v->const_ref > h->const_count) { st = TA_ERR_INVALID_INDEX; goto fail; }
        }
    }

    /* 7. String Pool (must consume exact remainder) */
    st = ta_strpool_parse(data + c.pos, len - c.pos, h->string_count, &out_view->strings);
    if (st != TA_OK) {
        goto fail;
    }

    /* 7. Validate string indices & strict canonical sorting of named tables */
    for (uint32_t i = 0; i < h->dep_api_count; ++i) {
        if (out_view->dep_apis[i].block_name_str == 0 ||
            out_view->dep_apis[i].block_name_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
    }

    /* Because string_pool itself is strictly sorted by UTF-8 bytes, strict ascending
       order of string keys is equivalent to strictly ascending string indices! */
    for (uint32_t i = 0; i < h->type_count; ++i) {
        uint32_t s = out_view->types[i].name_str;
        if (s == 0 || s >= h->string_count) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        if (i > 0 && out_view->types[i - 1].name_str >= s) {
            st = TA_ERR_UNSORTED_TABLE;
            goto fail;
        }
    }
    for (uint32_t i = 0; i < h->iface_count; ++i) {
        uint32_t s = out_view->iface_name_strs[i];
        if (s == 0 || s >= h->string_count) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        if (i > 0 && out_view->iface_name_strs[i - 1] >= s) {
            st = TA_ERR_UNSORTED_TABLE;
            goto fail;
        }
    }
    for (uint32_t i = 0; i < h->fn_count; ++i) {
        uint32_t s = out_view->fns[i].name_str;
        if (s == 0 || s >= h->string_count) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        if (i > 0 && out_view->fns[i - 1].name_str >= s) {
            st = TA_ERR_UNSORTED_TABLE;
            goto fail;
        }
        /* A method is named `<class>.<method>` after the CLASS of its receiver. */
        if (out_view->fns[i].flags & TA_FN_FLAG_METHOD) {
            const ta_export_type_info_t *rt = &out_view->types[out_view->fns[i].params[0].type_id - TA_TYPE_USER_BASE];
            ta_str_slice_t fs, cs;
            if (rt->kind != TA_TYPE_KIND_CLASS ||
                !ta_strpool_get(&out_view->strings, s, &fs) ||
                !ta_strpool_get(&out_view->strings, rt->name_str, &cs) ||
                fs.len <= cs.len + 1u || memcmp(fs.ptr, cs.ptr, cs.len) != 0 || fs.ptr[cs.len] != '.' ||
                memchr(fs.ptr + cs.len + 1u, '.', fs.len - cs.len - 1u) != NULL) {
                st = TA_ERR_INVALID_KIND;
                goto fail;
            }
        }
    }
    for (uint32_t i = 0; i < h->pub_error_count; ++i) {
        uint32_t s = out_view->pub_error_strs[i];
        if (s == 0 || s >= h->string_count) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        if (i > 0 && out_view->pub_error_strs[i - 1] >= s) {
            st = TA_ERR_UNSORTED_TABLE;
            goto fail;
        }
    }
    for (uint32_t i = 0; i < h->value_count; ++i) {
        uint32_t s = out_view->values[i].name_str;
        if (s == 0 || s >= h->string_count) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        if (i > 0 && out_view->values[i - 1].name_str >= s) {
            st = TA_ERR_UNSORTED_TABLE;
            goto fail;
        }
    }
    for (uint32_t i = 0; i < h->type_count; ++i) {
        ta_export_type_info_t *t = &out_view->types[i];
        if (t->kind == TA_TYPE_KIND_FLAGS) {
            const ta_export_type_info_t *e = &out_view->types[t->elem_type_id - TA_TYPE_USER_BASE];
            if (e->kind != TA_TYPE_KIND_ENUM || !(e->enum_flags & TA_ENUM_FLAG_FLAGS)) {
                st = TA_ERR_INVALID_KIND;
                goto fail;
            }
            t->size = e->size;
            t->align = e->align;
        }
        for (uint32_t k = 0; k < t->variant_count; ++k) {
            if (t->variants[k].name_str == 0 || t->variants[k].name_str >= h->string_count) {
                st = TA_ERR_INVALID_INDEX;
                goto fail;
            }
        }
        if (t->kind != TA_TYPE_KIND_CLASS) continue;
        for (uint32_t k = 0; k < t->field_count; ++k) {
            uint32_t d = t->fields[k].default_const;
            if (d != 0 && !const_fits_type(out_view, d - 1u, t->fields[k].type_id)) {
                st = TA_ERR_INVALID_KIND;
                goto fail;
            }
        }
    }
    for (uint32_t i = 0; i < h->const_count; ++i) {
        const ta_export_const_info_t *k = &out_view->consts[i];
        if (!const_fits_type(out_view, i, k->type_id)) {
            st = TA_ERR_INVALID_KIND;
            goto fail;
        }
        for (uint32_t e = 0; e < k->elem_count; ++e) {
            if (k->elems[e].name_str >= h->string_count) {
                st = TA_ERR_INVALID_INDEX;
                goto fail;
            }
        }
    }

    ta_sha256(data, len, out_view->exec_api_hash);
    return TA_OK;

fail:
    ta_export_view_free(out_view);
    return st;
}

/* ============================================================================
 * TAMN Manifest Parser & Validator
 * ============================================================================ */

void ta_manifest_view_free(ta_manifest_view_t *view) {
    if (!view) return;
    free(view->exports);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_manifest(const uint8_t *data, size_t len,
                              ta_manifest_view_t *out_view) {
    if (!data || !out_view) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_view, 0, sizeof(*out_view));

    cursor_t c = { data, len, 0 };
    uint8_t magic[4];
    if (!cur_read_bytes(&c, magic, 4)) {
        return TA_ERR_TRUNCATED;
    }
    if (memcmp(magic, TA_MAGIC_MANIFEST, 4) != 0) {
        return TA_ERR_BAD_MAGIC;
    }

    ta_manifest_header_t *h = &out_view->header;
    if (!cur_read_u16(&c, &h->format_version) ||
        !cur_read_u16(&c, &h->flags)) {
        return TA_ERR_TRUNCATED;
    }
    if (h->format_version != TA_FORMAT_VERSION_V1) {
        return TA_ERR_UNSUPPORTED_VERSION;
    }
    if ((h->flags & ~TA_MANIFEST_FLAGS_KNOWN_MASK) != 0) {
        return TA_ERR_INVALID_FLAGS;
    }

    ta_status_t st = cur_read_ascii_field(&c, h->target_triplet, TA_TRIPLET_SIZE, TA_ERR_BAD_TARGET);
    if (st != TA_OK) return st;

    if (!cur_read_u32(&c, &h->cpu_features_str) ||
        !cur_read_u32(&c, &h->library_id_str) ||
        !cur_read_u32(&c, &h->version_tag_str) ||
        !cur_read_u32(&c, &h->reserved0) ||
        !cur_read_u64(&c, &h->init_rva) ||
        !cur_read_u64(&c, &h->fini_rva) ||
        !cur_read_u32(&c, &h->export_count) ||
        !cur_read_u32(&c, &h->import_lib_count) ||
        !cur_read_u32(&c, &h->import_slot_count) ||
        !cur_read_u32(&c, &h->error_slot_count) ||
        !cur_read_u32(&c, &h->string_count)) {
        return TA_ERR_TRUNCATED;
    }

    if (h->reserved0 != 0) {
        return TA_ERR_NONZERO_RESERVED;
    }
    bool has_init = (h->flags & TA_MANIFEST_FLAG_HAS_INIT) != 0;
    bool has_fini = (h->flags & TA_MANIFEST_FLAG_HAS_FINI) != 0;
    if ((has_init && h->init_rva == 0) || (!has_init && h->init_rva != 0) ||
        (has_fini && h->fini_rva == 0) || (!has_fini && h->fini_rva != 0)) {
        return TA_ERR_INVALID_FLAGS;
    }

    if (h->export_count > 0) {
        if ((uint64_t)h->export_count * TA_WIRE_EXPORT_ENTRY_SIZE > (len - c.pos)) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        out_view->exports = calloc(h->export_count, sizeof(ta_export_entry_t));
        if (!out_view->exports) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t i = 0; i < h->export_count; ++i) {
            ta_export_entry_t *e = &out_view->exports[i];
            if (!cur_read_u32(&c, &e->name_str) ||
                !cur_read_u32(&c, &e->section_name_str)) {
                st = TA_ERR_TRUNCATED;
                goto fail;
            }
            st = cur_read_ascii_field(&c, e->abi_profile, TA_ABI_PROFILE_SIZE, TA_ERR_BAD_ABI_PROFILE);
            if (st != TA_OK) goto fail;
            if (strcmp(e->abi_profile, TA_ABI_PROFILE_NATIVE) == 0) {
                st = TA_ERR_BAD_ABI_PROFILE;
                goto fail;
            }
            if (!cur_read_u8(&c, &e->is_embedded) ||
                !cur_read_u8(&c, &e->has_compile_layer) ||
                !cur_read_u16(&c, &e->reserved) ||
                !cur_read_bytes(&c, e->exec_api_hash, TA_HASH_SIZE) ||
                !cur_read_bytes(&c, e->compile_api_hash, TA_HASH_SIZE)) {
                st = TA_ERR_TRUNCATED;
                goto fail;
            }
            if (e->reserved != 0) {
                st = TA_ERR_NONZERO_RESERVED;
                goto fail;
            }
            /* A binary library has no compile layer: templates and const fn ship as source. */
            if (e->is_embedded > 1 || e->has_compile_layer != 0) {
                st = TA_ERR_INVALID_FLAGS;
                goto fail;
            }
            if (!is_all_zero(e->compile_api_hash, TA_HASH_SIZE)) {
                st = TA_ERR_NONZERO_RESERVED;
                goto fail;
            }
        }
    }

    st = ta_strpool_parse(data + c.pos, len - c.pos, h->string_count, &out_view->strings);
    if (st != TA_OK) {
        goto fail;
    }

    if (h->cpu_features_str >= h->string_count ||
        h->library_id_str == 0 || h->library_id_str >= h->string_count ||
        h->version_tag_str >= h->string_count) {
        st = TA_ERR_INVALID_INDEX;
        goto fail;
    }

    for (uint32_t i = 0; i < h->export_count; ++i) {
        const ta_export_entry_t *e = &out_view->exports[i];
        if (e->name_str == 0 || e->name_str >= h->string_count ||
            e->section_name_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        if (i > 0 && out_view->exports[i - 1].name_str >= e->name_str) {
            st = TA_ERR_UNSORTED_TABLE;
            goto fail;
        }
        if (e->is_embedded == 0) {
            if (e->section_name_str != 0) {
                st = TA_ERR_INVALID_FLAGS;
                goto fail;
            }
        } else {
            ta_str_slice_t sec_s;
            if (e->section_name_str == 0 ||
                !ta_strpool_get(&out_view->strings, e->section_name_str, &sec_s)) {
                st = TA_ERR_INVALID_INDEX;
                goto fail;
            }
            size_t pfx_len = strlen(TA_SEC_EXPORT_PFX);
            if (sec_s.len <= pfx_len || memcmp(sec_s.ptr, TA_SEC_EXPORT_PFX, pfx_len) != 0) {
                st = TA_ERR_INVALID_INDEX;
                goto fail;
            }
        }
    }

    return TA_OK;

fail:
    ta_manifest_view_free(out_view);
    return st;
}

/* ============================================================================
 * TASG Signature Section Parser & Builder
 * ============================================================================ */

void ta_sig_view_free(ta_sig_view_t *view) {
    if (!view) return;
    free(view->entries);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_sig_section(const uint8_t *data, size_t len,
                                 ta_sig_view_t *out_view) {
    if (!data || !out_view) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_view, 0, sizeof(*out_view));

    cursor_t c = { data, len, 0 };
    uint8_t magic[4];
    if (!cur_read_bytes(&c, magic, 4)) {
        return TA_ERR_TRUNCATED;
    }
    if (memcmp(magic, TA_MAGIC_SIG, 4) != 0) {
        return TA_ERR_BAD_MAGIC;
    }

    ta_sig_header_t *h = &out_view->header;
    if (!cur_read_u16(&c, &h->format_version) ||
        !cur_read_u16(&c, &h->sig_count) ||
        !cur_read_bytes(&c, h->payload_hash, TA_HASH_SIZE)) {
        return TA_ERR_TRUNCATED;
    }
    if (h->format_version != TA_FORMAT_VERSION_V1) {
        return TA_ERR_UNSUPPORTED_VERSION;
    }

    size_t expected_len = TA_WIRE_SIG_HEADER_SIZE + (size_t)h->sig_count * TA_WIRE_SIG_ENTRY_SIZE;
    if (len < expected_len) {
        return TA_ERR_TRUNCATED;
    }
    if (len > expected_len) {
        return TA_ERR_TRAILING_BYTES;
    }

    if (h->sig_count > 0) {
        out_view->entries = calloc(h->sig_count, sizeof(ta_sig_entry_t));
        if (!out_view->entries) {
            return TA_ERR_OUT_OF_MEMORY;
        }
        for (uint16_t i = 0; i < h->sig_count; ++i) {
            ta_sig_entry_t *e = &out_view->entries[i];
            if (!cur_read_u8(&c, &e->alg) ||
                !cur_read_u8(&c, &e->role) ||
                !cur_read_u16(&c, &e->reserved) ||
                !cur_read_bytes(&c, e->key_id, TA_HASH_SIZE) ||
                !cur_read_u64(&c, &e->timestamp_unix) ||
                !cur_read_bytes(&c, e->signature, TA_SIG_SIZE)) {
                ta_sig_view_free(out_view);
                return TA_ERR_TRUNCATED;
            }
            if (e->reserved != 0) {
                ta_sig_view_free(out_view);
                return TA_ERR_NONZERO_RESERVED;
            }
            if (e->alg != TA_SIG_ALG_ED25519 ||
                (e->role != TA_SIG_ROLE_PUBLISHER && e->role != TA_SIG_ROLE_BUILDER_ATTESTATION)) {
                ta_sig_view_free(out_view);
                return TA_ERR_INVALID_KIND;
            }
        }
    }

    return TA_OK;
}

/* ============================================================================
 * TABD (.ta.bindings), TAIM (.ta.imports), TAER (.ta.errors) Parsers
 * ============================================================================ */

void ta_bindings_view_free(ta_bindings_view_t *view) {
    if (!view) return;
    free(view->fn_bindings);
    free(view->meta_bindings);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_bindings(const uint8_t *data, size_t len,
                              ta_bindings_view_t *out_view) {
    if (!data || !out_view) return TA_ERR_INVALID_ARG;
    memset(out_view, 0, sizeof(*out_view));

    cursor_t c = { data, len, 0 };
    uint8_t magic[4];
    if (!cur_read_bytes(&c, magic, 4)) return TA_ERR_TRUNCATED;
    if (memcmp(magic, TA_MAGIC_BINDINGS, 4) != 0) return TA_ERR_BAD_MAGIC;

    ta_binding_header_t *h = &out_view->header;
    if (!cur_read_u16(&c, &h->format_version) ||
        !cur_read_u16(&c, &h->reserved) ||
        !cur_read_u32(&c, &h->fn_bind_count) ||
        !cur_read_u32(&c, &h->meta_bind_count)) {
        return TA_ERR_TRUNCATED;
    }
    if (h->format_version != TA_FORMAT_VERSION_V1) return TA_ERR_UNSUPPORTED_VERSION;
    if (h->reserved != 0) return TA_ERR_NONZERO_RESERVED;

    uint64_t expected = (uint64_t)TA_WIRE_BINDING_HEADER_SIZE
                      + (uint64_t)h->fn_bind_count * TA_WIRE_FN_BINDING_SIZE
                      + (uint64_t)h->meta_bind_count * TA_WIRE_META_BINDING_SIZE;
    if ((uint64_t)len < expected) return TA_ERR_TRUNCATED;
    if ((uint64_t)len > expected) return TA_ERR_TRAILING_BYTES;

    if (h->fn_bind_count > 0) {
        out_view->fn_bindings = calloc(h->fn_bind_count, sizeof(ta_fn_binding_t));
        if (!out_view->fn_bindings) return TA_ERR_OUT_OF_MEMORY;
        for (uint32_t i = 0; i < h->fn_bind_count; ++i) {
            ta_fn_binding_t *fb = &out_view->fn_bindings[i];
            if (!cur_read_u32(&c, &fb->export_idx) ||
                !cur_read_u32(&c, &fb->fn_idx) ||
                !cur_read_u64(&c, &fb->code_rva) ||
                !cur_read_u64(&c, &fb->unified_rva)) {
                ta_bindings_view_free(out_view);
                return TA_ERR_TRUNCATED;
            }
        }
    }

    if (h->meta_bind_count > 0) {
        out_view->meta_bindings = calloc(h->meta_bind_count, sizeof(ta_meta_binding_t));
        if (!out_view->meta_bindings) {
            ta_bindings_view_free(out_view);
            return TA_ERR_OUT_OF_MEMORY;
        }
        for (uint32_t i = 0; i < h->meta_bind_count; ++i) {
            ta_meta_binding_t *mb = &out_view->meta_bindings[i];
            if (!cur_read_u32(&c, &mb->export_idx) ||
                !cur_read_u32(&c, &mb->type_idx) ||
                !cur_read_u64(&c, &mb->meta_rva)) {
                ta_bindings_view_free(out_view);
                return TA_ERR_TRUNCATED;
            }
        }
    }

    return TA_OK;
}

void ta_imports_view_free(ta_imports_view_t *view) {
    if (!view) return;
    free(view->libs);
    free(view->syms);
    free(view->exact_hashes);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_imports(const uint8_t *data, size_t len,
                             ta_imports_view_t *out_view) {
    if (!data || !out_view) return TA_ERR_INVALID_ARG;
    memset(out_view, 0, sizeof(*out_view));

    cursor_t c = { data, len, 0 };
    uint8_t magic[4];
    if (!cur_read_bytes(&c, magic, 4)) return TA_ERR_TRUNCATED;
    if (memcmp(magic, TA_MAGIC_IMPORTS, 4) != 0) return TA_ERR_BAD_MAGIC;

    ta_import_header_t *h = &out_view->header;
    if (!cur_read_u16(&c, &h->format_version) ||
        !cur_read_u16(&c, &h->reserved) ||
        !cur_read_u32(&c, &h->lib_count) ||
        !cur_read_u32(&c, &h->sym_count) ||
        !cur_read_u32(&c, &h->exact_hash_count) ||
        !cur_read_u32(&c, &h->string_count)) {
        return TA_ERR_TRUNCATED;
    }
    if (h->format_version != TA_FORMAT_VERSION_V1) return TA_ERR_UNSUPPORTED_VERSION;
    if (h->reserved != 0) return TA_ERR_NONZERO_RESERVED;

    uint64_t tables_sz = (uint64_t)h->lib_count * TA_WIRE_IMPORT_LIB_SIZE
                       + (uint64_t)h->sym_count * TA_WIRE_IMPORT_SYM_SIZE
                       + (uint64_t)h->exact_hash_count * TA_HASH_SIZE;
    if (tables_sz > (uint64_t)(len - c.pos)) return TA_ERR_TRUNCATED;

    ta_status_t st = TA_OK;
    if (h->lib_count > 0) {
        out_view->libs = calloc(h->lib_count, sizeof(ta_import_lib_t));
        if (!out_view->libs) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->lib_count; ++i) {
            ta_import_lib_t *lb = &out_view->libs[i];
            if (!cur_read_u32(&c, &lb->alias_str) ||
                !cur_read_u32(&c, &lb->block_str) ||
                !cur_read_bytes(&c, lb->expected_api_hash, TA_HASH_SIZE) ||
                !cur_read_u8(&c, &lb->policy_kind) ||
                !cur_read_bytes(&c, lb->reserved, 3) ||
                !cur_read_u32(&c, &lb->required_lib_id) ||
                !cur_read_u32(&c, &lb->exact_hash_off) ||
                !cur_read_u32(&c, &lb->exact_hash_cnt) ||
                !cur_read_u32(&c, &lb->sym_off) ||
                !cur_read_u32(&c, &lb->sym_cnt)) {
                st = TA_ERR_TRUNCATED; goto fail;
            }
            if (!is_all_zero(lb->reserved, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
            if (lb->policy_kind > TA_POLICY_EXACT_PAYLOAD_HASH) { st = TA_ERR_INVALID_KIND; goto fail; }
            if ((uint64_t)lb->exact_hash_off + lb->exact_hash_cnt > h->exact_hash_count ||
                (uint64_t)lb->sym_off + lb->sym_cnt > h->sym_count) {
                st = TA_ERR_INVALID_INDEX; goto fail;
            }
        }
    }

    if (h->sym_count > 0) {
        out_view->syms = calloc(h->sym_count, sizeof(ta_import_sym_t));
        if (!out_view->syms) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->sym_count; ++i) {
            if (!cur_read_u32(&c, &out_view->syms[i].fn_idx) ||
                !cur_read_u32(&c, &out_view->syms[i].fn_name_str) ||
                !cur_read_u32(&c, &out_view->syms[i].slot_idx)) {
                st = TA_ERR_TRUNCATED; goto fail;
            }
        }
    }

    if (h->exact_hash_count > 0) {
        out_view->exact_hashes = calloc(h->exact_hash_count, TA_HASH_SIZE);
        if (!out_view->exact_hashes) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        if (!cur_read_bytes(&c, out_view->exact_hashes, (size_t)h->exact_hash_count * TA_HASH_SIZE)) {
            st = TA_ERR_TRUNCATED; goto fail;
        }
    }

    st = ta_strpool_parse(data + c.pos, len - c.pos, h->string_count, &out_view->strings);
    if (st != TA_OK) goto fail;

    for (uint32_t i = 0; i < h->lib_count; ++i) {
        const ta_import_lib_t *lb = &out_view->libs[i];
        if (lb->alias_str == 0 || lb->alias_str >= h->string_count ||
            lb->block_str == 0 || lb->block_str >= h->string_count ||
            lb->required_lib_id >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
        if (i > 0 && out_view->libs[i - 1].alias_str >= lb->alias_str) {
            st = TA_ERR_UNSORTED_TABLE; goto fail;
        }
    }
    for (uint32_t i = 0; i < h->sym_count; ++i) {
        if (out_view->syms[i].fn_name_str == 0 ||
            out_view->syms[i].fn_name_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }

    return TA_OK;

fail:
    ta_imports_view_free(out_view);
    return st;
}

void ta_errors_view_free(ta_errors_view_t *view) {
    if (!view) return;
    free(view->entries);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_errors(const uint8_t *data, size_t len,
                            ta_errors_view_t *out_view) {
    if (!data || !out_view) return TA_ERR_INVALID_ARG;
    memset(out_view, 0, sizeof(*out_view));

    cursor_t c = { data, len, 0 };
    uint8_t magic[4];
    if (!cur_read_bytes(&c, magic, 4)) return TA_ERR_TRUNCATED;
    if (memcmp(magic, TA_MAGIC_ERRORS, 4) != 0) return TA_ERR_BAD_MAGIC;

    ta_error_header_t *h = &out_view->header;
    if (!cur_read_u16(&c, &h->format_version) ||
        !cur_read_u16(&c, &h->reserved) ||
        !cur_read_u32(&c, &h->entry_count) ||
        !cur_read_u32(&c, &h->string_count)) {
        return TA_ERR_TRUNCATED;
    }
    if (h->format_version != TA_ERRORS_FORMAT_VERSION) return TA_ERR_UNSUPPORTED_VERSION;
    if (h->reserved != 0) return TA_ERR_NONZERO_RESERVED;

    if ((uint64_t)h->entry_count * TA_WIRE_ERROR_KEY_ENTRY_SIZE > (uint64_t)(len - c.pos)) {
        return TA_ERR_TRUNCATED;
    }

    ta_status_t st = TA_OK;
    if (h->entry_count > 0) {
        out_view->entries = calloc(h->entry_count, sizeof(ta_error_key_entry_t));
        if (!out_view->entries) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->entry_count; ++i) {
            ta_error_key_entry_t *e = &out_view->entries[i];
            if (!cur_read_u8(&c, &e->kind) ||
                !cur_read_bytes(&c, e->reserved, 3) ||
                !cur_read_u32(&c, &e->owner_idx) ||
                !cur_read_u32(&c, &e->path_str) ||
                !cur_read_u32(&c, &e->module_str) ||
                !cur_read_u32(&c, &e->slot_idx)) {
                st = TA_ERR_TRUNCATED; goto fail;
            }
            if (!is_all_zero(e->reserved, 3)) { st = TA_ERR_NONZERO_RESERVED; goto fail; }
            if (e->kind > TA_ERR_INTERNAL_FILE) { st = TA_ERR_INVALID_KIND; goto fail; }
        }
    }

    st = ta_strpool_parse(data + c.pos, len - c.pos, h->string_count, &out_view->strings);
    if (st != TA_OK) goto fail;

    for (uint32_t i = 0; i < h->entry_count; ++i) {
        if (out_view->entries[i].path_str == 0 ||
            out_view->entries[i].path_str >= h->string_count ||
            out_view->entries[i].module_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }

    return TA_OK;

fail:
    ta_errors_view_free(out_view);
    return st;
}

/* ============================================================================
 * .takey / .tasec Key File Codecs
 * ============================================================================ */

ta_status_t ta_encode_pubkey_file(const uint8_t pk[TA_PUBKEY_SIZE],
                                  uint8_t out_buf[TA_WIRE_PUBKEY_FILE_SIZE]) {
    if (!pk || !out_buf) return TA_ERR_INVALID_ARG;
    memcpy(out_buf, TA_MAGIC_PUBKEY, 4);
    out_buf[4] = (uint8_t)(TA_FORMAT_VERSION_V1 & 0xFFu);
    out_buf[5] = (uint8_t)((TA_FORMAT_VERSION_V1 >> 8) & 0xFFu);
    out_buf[6] = TA_SIG_ALG_ED25519;
    out_buf[7] = 0;
    memcpy(out_buf + 8, pk, TA_PUBKEY_SIZE);
    return TA_OK;
}

ta_status_t ta_decode_pubkey_file(const uint8_t *data, size_t len,
                                  uint8_t out_pk[TA_PUBKEY_SIZE]) {
    if (!data || !out_pk) return TA_ERR_INVALID_ARG;
    if (len < TA_WIRE_PUBKEY_FILE_SIZE) return TA_ERR_TRUNCATED;
    if (len > TA_WIRE_PUBKEY_FILE_SIZE) return TA_ERR_TRAILING_BYTES;
    if (memcmp(data, TA_MAGIC_PUBKEY, 4) != 0) return TA_ERR_BAD_MAGIC;
    uint16_t ver = (uint16_t)((uint16_t)data[4] | ((uint16_t)data[5] << 8));
    if (ver != TA_FORMAT_VERSION_V1) return TA_ERR_UNSUPPORTED_VERSION;
    if (data[6] != TA_SIG_ALG_ED25519) return TA_ERR_INVALID_KIND;
    if (data[7] != 0) return TA_ERR_NONZERO_RESERVED;
    memcpy(out_pk, data + 8, TA_PUBKEY_SIZE);
    return TA_OK;
}

ta_status_t ta_encode_seckey_file(const uint8_t pk[TA_PUBKEY_SIZE],
                                  const uint8_t sk[TA_SECKEY_SIZE],
                                  uint8_t out_buf[TA_WIRE_SECKEY_FILE_SIZE]) {
    if (!pk || !sk || !out_buf) return TA_ERR_INVALID_ARG;
    memcpy(out_buf, TA_MAGIC_SECKEY, 4);
    out_buf[4] = (uint8_t)(TA_FORMAT_VERSION_V1 & 0xFFu);
    out_buf[5] = (uint8_t)((TA_FORMAT_VERSION_V1 >> 8) & 0xFFu);
    out_buf[6] = TA_SIG_ALG_ED25519;
    out_buf[7] = 0;
    memcpy(out_buf + 8, pk, TA_PUBKEY_SIZE);
    memcpy(out_buf + 8 + TA_PUBKEY_SIZE, sk, TA_SECKEY_SIZE);
    return TA_OK;
}

ta_status_t ta_decode_seckey_file(const uint8_t *data, size_t len,
                                  uint8_t out_pk[TA_PUBKEY_SIZE],
                                  uint8_t out_sk[TA_SECKEY_SIZE]) {
    if (!data || !out_pk || !out_sk) return TA_ERR_INVALID_ARG;
    if (len < TA_WIRE_SECKEY_FILE_SIZE) return TA_ERR_TRUNCATED;
    if (len > TA_WIRE_SECKEY_FILE_SIZE) return TA_ERR_TRAILING_BYTES;
    if (memcmp(data, TA_MAGIC_SECKEY, 4) != 0) return TA_ERR_BAD_MAGIC;
    uint16_t ver = (uint16_t)((uint16_t)data[4] | ((uint16_t)data[5] << 8));
    if (ver != TA_FORMAT_VERSION_V1) return TA_ERR_UNSUPPORTED_VERSION;
    if (data[6] != TA_SIG_ALG_ED25519) return TA_ERR_INVALID_KIND;
    if (data[7] != 0) return TA_ERR_NONZERO_RESERVED;
    memcpy(out_pk, data + 8, TA_PUBKEY_SIZE);
    memcpy(out_sk, data + 8 + TA_PUBKEY_SIZE, TA_SECKEY_SIZE);
    return TA_OK;
}

void ta_buf_free(ta_buf_t *buf) {
    if (!buf) return;
    free(buf->data);
    buf->data = NULL;
    buf->len = 0;
    buf->cap = 0;
}

static bool buf_reserve(ta_buf_t *b, size_t add) {
    if (add > SIZE_MAX - b->len) return false;
    size_t need = b->len + add;
    if (need <= b->cap) return true;
    size_t ncap = b->cap ? b->cap : 128;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2) {
            ncap = need;
            break;
        }
        ncap *= 2;
    }
    uint8_t *p = realloc(b->data, ncap);
    if (!p) return false;
    b->data = p;
    b->cap = ncap;
    return true;
}

static bool buf_push_bytes(ta_buf_t *b, const void *src, size_t n) {
    if (!buf_reserve(b, n)) return false;
    if (n > 0) {
        memcpy(b->data + b->len, src, n);
        b->len += n;
    }
    return true;
}

static bool buf_push_u8(ta_buf_t *b, uint8_t v) {
    return buf_push_bytes(b, &v, 1);
}

static bool buf_push_u16(ta_buf_t *b, uint16_t v) {
    uint8_t le[2] = { (uint8_t)(v & 0xFFu), (uint8_t)((v >> 8) & 0xFFu) };
    return buf_push_bytes(b, le, 2);
}

static bool buf_push_u32(ta_buf_t *b, uint32_t v) {
    uint8_t le[4] = {
        (uint8_t)(v & 0xFFu),
        (uint8_t)((v >> 8) & 0xFFu),
        (uint8_t)((v >> 16) & 0xFFu),
        (uint8_t)((v >> 24) & 0xFFu)
    };
    return buf_push_bytes(b, le, 4);
}

static bool buf_push_u64(ta_buf_t *b, uint64_t v) {
    uint8_t le[8];
    for (int i = 0; i < 8; ++i) {
        le[i] = (uint8_t)((v >> (i * 8)) & 0xFFu);
    }
    return buf_push_bytes(b, le, 8);
}

static bool buf_push_ascii_field(ta_buf_t *b, const char *s, size_t field_size) {
    uint8_t padded[64];
    if (field_size > sizeof(padded) || !is_valid_ascii_ident_str(s, field_size)) {
        return false;
    }
    memset(padded, 0, field_size);
    memcpy(padded, s, strlen(s));
    return buf_push_bytes(b, padded, field_size);
}

/* Simple canonical string set builder */
typedef struct strset_s {
    const char **items;
    uint32_t     count;
    uint32_t     cap;
} strset_t;

static void strset_free(strset_t *s) {
    free(s->items);
    s->items = NULL;
    s->count = 0;
    s->cap = 0;
}

static int cmp_cstr_ptr(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa, sb);
}

static bool strset_add(strset_t *s, const char *str) {
    if (!str) str = "";
    if (!is_valid_utf8((const uint8_t *)str, strlen(str))) {
        return false;
    }
    if (s->count == s->cap) {
        uint32_t ncap = s->cap ? s->cap * 2 : 16;
        const char **p = realloc(s->items, (size_t)ncap * sizeof(const char *));
        if (!p) return false;
        s->items = p;
        s->cap = ncap;
    }
    s->items[s->count++] = str;
    return true;
}

static void strset_finalize(strset_t *s) {
    if (s->count <= 1) return;
    qsort(s->items, s->count, sizeof(const char *), cmp_cstr_ptr);
    uint32_t w = 1;
    for (uint32_t i = 1; i < s->count; ++i) {
        if (strcmp(s->items[i], s->items[w - 1]) != 0) {
            s->items[w++] = s->items[i];
        }
    }
    s->count = w;
}

static uint32_t strset_index(const strset_t *s, const char *str) {
    if (!str || str[0] == '\0') return 0;
    uint32_t lo = 0, hi = s->count;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        int cmp = strcmp(s->items[mid], str);
        if (cmp == 0) return mid;
        if (cmp < 0) lo = mid + 1;
        else hi = mid;
    }
    return UINT32_MAX;
}

static bool buf_push_strpool(ta_buf_t *b, const strset_t *s) {
    uint32_t off = 0;
    if (!buf_push_u32(b, 0)) return false;
    for (uint32_t i = 0; i < s->count; ++i) {
        size_t slen = strlen(s->items[i]);
        if (slen > UINT32_MAX - off) return false;
        off += (uint32_t)slen;
        if (!buf_push_u32(b, off)) return false;
    }
    for (uint32_t i = 0; i < s->count; ++i) {
        size_t slen = strlen(s->items[i]);
        if (!buf_push_bytes(b, s->items[i], slen)) return false;
    }
    return true;
}

static int cmp_fn_spec_ptr(const void *a, const void *b) {
    const ta_fn_spec_t *fa = *(const ta_fn_spec_t *const *)a;
    const ta_fn_spec_t *fb = *(const ta_fn_spec_t *const *)b;
    return strcmp(fa->name, fb->name);
}

static int cmp_value_spec_ptr(const void *a, const void *b) {
    const ta_value_spec_t *va = *(const ta_value_spec_t *const *)a;
    const ta_value_spec_t *vb = *(const ta_value_spec_t *const *)b;
    return strcmp(va->name, vb->name);
}

ta_status_t ta_build_export_block(const ta_export_build_input_t *in,
                                  ta_buf_t *out_buf,
                                  uint8_t out_api_hash[TA_HASH_SIZE]) {
    if (!in || !out_buf) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    const char *triplet = (in->target_triplet && in->target_triplet[0])
                              ? in->target_triplet : TA_TRIPLET_LINUX_X86_64_V1;
    const char *abi = (in->abi_profile && in->abi_profile[0])
                          ? in->abi_profile : TA_ABI_PROFILE_STD;
    const char *cc = (in->target_cc && in->target_cc[0])
                         ? in->target_cc : TA_CC_SYSV_AMD64;

    if (!is_valid_ascii_ident_str(triplet, TA_TRIPLET_SIZE) ||
        !is_valid_ascii_ident_str(cc, TA_CC_SIZE)) {
        return TA_ERR_BAD_TARGET;
    }
    if (!is_valid_ascii_ident_str(abi, TA_ABI_PROFILE_SIZE) ||
        strcmp(abi, TA_ABI_PROFILE_NATIVE) == 0) {
        return TA_ERR_BAD_ABI_PROFILE;
    }

    strset_t strs = {0};
    const ta_fn_spec_t **sorted_fns = NULL;
    const char **sorted_errs = NULL;
    const ta_value_spec_t **sorted_values = NULL;
    ta_status_t st = TA_OK;

    if (!strset_add(&strs, "")) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }

    if (in->type_count > 0) {
        if (!in->types) { st = TA_ERR_INVALID_ARG; goto fail; }
        for (uint32_t i = 0; i < in->type_count; ++i) {
            const ta_type_spec_t *t = &in->types[i];
            if (!t->name || t->name[0] == '\0') { st = TA_ERR_INVALID_ARG; goto fail; }
            if (i > 0 && strcmp(in->types[i - 1].name, t->name) >= 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
            if (t->kind != TA_TYPE_KIND_CLASS && t->kind != TA_TYPE_KIND_TUPLE &&
                t->kind != TA_TYPE_KIND_UNION &&
                t->kind != TA_TYPE_KIND_VIEW && t->kind != TA_TYPE_KIND_REF &&
                t->kind != TA_TYPE_KIND_VARIANT &&
                t->kind != TA_TYPE_KIND_UNIQUE && t->kind != TA_TYPE_KIND_SHARED &&
                t->kind != TA_TYPE_KIND_RUNTIME_IFACE &&
                t->kind != TA_TYPE_KIND_ARRAY && t->kind != TA_TYPE_KIND_FN_PTR &&
                t->kind != TA_TYPE_KIND_ENUM && t->kind != TA_TYPE_KIND_FLAGS) {
                st = TA_ERR_INVALID_KIND; goto fail;
            }
            if (!strset_add(&strs, t->name)) { st = TA_ERR_BAD_UTF8; goto fail; }
            if (t->kind == TA_TYPE_KIND_ENUM) {
                if (!is_enum_underlying(t->elem_type_id) || (t->enum_flags & ~TA_ENUM_FLAG_FLAGS) != 0) {
                    st = TA_ERR_INVALID_KIND; goto fail;
                }
                if (t->variant_count && !t->variants) { st = TA_ERR_INVALID_ARG; goto fail; }
                for (uint32_t k = 0; k < t->variant_count; ++k) {
                    const ta_enum_variant_spec_t *v = &t->variants[k];
                    if (!v->name || v->name[0] == '\0' || v->is_composite > 1 ||
                        (v->is_composite && !(t->enum_flags & TA_ENUM_FLAG_FLAGS))) {
                        st = TA_ERR_INVALID_ARG; goto fail;
                    }
                    if (!strset_add(&strs, v->name)) { st = TA_ERR_BAD_UTF8; goto fail; }
                }
            }
            if (t->kind == TA_TYPE_KIND_RUNTIME_IFACE) {
                if (t->iface_idx >= in->iface_count || t->ownership > TA_OWN_MUT_BORROW) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
            }
            if (t->kind == TA_TYPE_KIND_VIEW || t->kind == TA_TYPE_KIND_REF) {
                if (t->is_mut > 1 || !valid_type_id(t->elem_type_id, in->type_count)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
            }
            if (t->kind == TA_TYPE_KIND_FLAGS) {
                uint32_t e = t->elem_type_id - TA_TYPE_USER_BASE;
                if (t->elem_type_id < TA_TYPE_USER_BASE || e >= in->type_count ||
                    in->types[e].kind != TA_TYPE_KIND_ENUM || !(in->types[e].enum_flags & TA_ENUM_FLAG_FLAGS)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
            }
            if (t->kind == TA_TYPE_KIND_UNIQUE || t->kind == TA_TYPE_KIND_SHARED ||
                t->kind == TA_TYPE_KIND_ARRAY) {
                if (!valid_type_id(t->elem_type_id, in->type_count)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
            }
            if (t->kind == TA_TYPE_KIND_FN_PTR) {
                if (strcmp(abi, TA_ABI_PROFILE_C) != 0) { st = TA_ERR_BAD_ABI_PROFILE; goto fail; }
                if (!valid_type_id(t->fn_ret_tid, in->type_count)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
                if (t->fn_param_cnt && !t->fn_params) { st = TA_ERR_INVALID_ARG; goto fail; }
                for (uint32_t p = 0; p < t->fn_param_cnt; ++p) {
                    if (!valid_type_id(t->fn_params[p].type_id, in->type_count) ||
                        t->fn_params[p].pass_mode > TA_PASS_MUT_VALUE) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                }
            }
            if (t->kind == TA_TYPE_KIND_VARIANT) {
                if (t->tag_bytes != 0 && t->tag_bytes != 1 && t->tag_bytes != 2 && t->tag_bytes != 4) {
                    st = TA_ERR_INVALID_KIND; goto fail;
                }
                for (uint32_t k = 0; k < t->alt_count; ++k) {
                    if (!valid_type_id(t->alt_type_ids[k], in->type_count)) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                }
            }
            if (t->impl_iface_count != 0 && (t->kind != TA_TYPE_KIND_CLASS || !t->impl_ifaces)) {
                st = TA_ERR_INVALID_ARG; goto fail;
            }
            for (uint32_t k = 0; k < t->impl_iface_count; ++k) {
                if (t->impl_ifaces[k] >= in->iface_count) { st = TA_ERR_INVALID_INDEX; goto fail; }
                if (k > 0 && t->impl_ifaces[k] <= t->impl_ifaces[k - 1]) { st = TA_ERR_UNSORTED_TABLE; goto fail; }
            }
            if (t->kind == TA_TYPE_KIND_CLASS && t->abi_profile && t->abi_profile[0] != '\0') {
                if (strcmp(t->abi_profile, TA_ABI_PROFILE_NATIVE) == 0) {
                    st = TA_ERR_BAD_ABI_PROFILE; goto fail;
                }
                if (!strset_add(&strs, t->abi_profile)) { st = TA_ERR_BAD_UTF8; goto fail; }
            }
            for (uint32_t k = 0; k < t->field_count; ++k) {
                const char *fn = t->fields[k].name;
                if (t->kind == TA_TYPE_KIND_CLASS && (!fn || fn[0] == '\0')) {
                    st = TA_ERR_INVALID_ARG; goto fail;
                }
                if (fn && fn[0] != '\0') {
                    if (!strset_add(&strs, fn)) { st = TA_ERR_BAD_UTF8; goto fail; }
                }
                if (!valid_type_id(t->fields[k].type_id, in->type_count) ||
                    (t->fields[k].default_const != 0 &&
                     (t->kind != TA_TYPE_KIND_CLASS || t->fields[k].default_const > in->const_count))) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
            }
        }
    }

    if (in->const_count > 0) {
        if (!in->consts) { st = TA_ERR_INVALID_ARG; goto fail; }
        for (uint32_t i = 0; i < in->const_count; ++i) {
            const ta_const_spec_t *k = &in->consts[i];
            if (!valid_type_id(k->type_id, in->type_count)) { st = TA_ERR_INVALID_INDEX; goto fail; }
            if (k->kind < TA_CONST_INT || k->kind > TA_CONST_AGG) { st = TA_ERR_INVALID_KIND; goto fail; }
            if (k->kind == TA_CONST_BYTES && k->len && !k->bytes) { st = TA_ERR_INVALID_ARG; goto fail; }
            if (k->kind == TA_CONST_AGG) {
                if (k->elem_count && !k->elems) { st = TA_ERR_INVALID_ARG; goto fail; }
                for (uint32_t e = 0; e < k->elem_count; ++e) {
                    if (k->elems[e].const_ref == 0 || k->elems[e].const_ref > i) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                    if (k->elems[e].name && k->elems[e].name[0] != '\0' &&
                        !strset_add(&strs, k->elems[e].name)) {
                        st = TA_ERR_BAD_UTF8; goto fail;
                    }
                }
            }
        }
    }

    if (in->iface_count > 0) {
        if (!in->ifaces) { st = TA_ERR_INVALID_ARG; goto fail; }
        for (uint32_t i = 0; i < in->iface_count; ++i) {
            const ta_iface_spec_t *ifc = &in->ifaces[i];
            if (!ifc->name || ifc->name[0] == '\0') { st = TA_ERR_INVALID_ARG; goto fail; }
            if (i > 0 && strcmp(in->ifaces[i - 1].name, ifc->name) >= 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
            if (!strset_add(&strs, ifc->name)) { st = TA_ERR_BAD_UTF8; goto fail; }
            for (uint32_t k = 0; k < ifc->field_count; ++k) {
                if (!ifc->fields[k].name || ifc->fields[k].name[0] == '\0') {
                    st = TA_ERR_INVALID_ARG; goto fail;
                }
                if (!strset_add(&strs, ifc->fields[k].name)) { st = TA_ERR_BAD_UTF8; goto fail; }
                if (ifc->fields[k].is_mut > 1 || !valid_type_id(ifc->fields[k].type_id, in->type_count)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
            }
            for (uint32_t k = 0; k < ifc->method_count; ++k) {
                const ta_iface_method_spec_t *m = &ifc->methods[k];
                if (!m->name || m->name[0] == '\0') { st = TA_ERR_INVALID_ARG; goto fail; }
                if (!strset_add(&strs, m->name)) { st = TA_ERR_BAD_UTF8; goto fail; }
                if (!valid_pass_mode(m->receiver_mode) || !valid_type_id(m->ret_type_id, in->type_count)) {
                    st = TA_ERR_INVALID_INDEX; goto fail;
                }
                for (uint32_t p = 0; p < m->param_count; ++p) {
                    if (!valid_type_id(m->params[p].type_id, in->type_count) ||
                        !valid_pass_mode(m->params[p].pass_mode)) {
                        st = TA_ERR_INVALID_INDEX; goto fail;
                    }
                }
            }
        }
    }

    if (in->fn_count > 0) {
        sorted_fns = calloc(in->fn_count, sizeof(const ta_fn_spec_t *));
        if (!sorted_fns) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < in->fn_count; ++i) {
            if (!in->fns[i].name || in->fns[i].name[0] == '\0') {
                st = TA_ERR_INVALID_ARG; goto fail;
            }
            sorted_fns[i] = &in->fns[i];
            if (!strset_add(&strs, in->fns[i].name)) { st = TA_ERR_BAD_UTF8; goto fail; }
            if (in->fns[i].calling_conv && in->fns[i].calling_conv[0] != '\0') {
                if (!strset_add(&strs, in->fns[i].calling_conv)) { st = TA_ERR_BAD_UTF8; goto fail; }
            }
        }
        qsort(sorted_fns, in->fn_count, sizeof(const ta_fn_spec_t *), cmp_fn_spec_ptr);
        for (uint32_t i = 1; i < in->fn_count; ++i) {
            if (strcmp(sorted_fns[i - 1]->name, sorted_fns[i]->name) == 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
        }
    }

    if (in->pub_error_count > 0) {
        sorted_errs = calloc(in->pub_error_count, sizeof(const char *));
        if (!sorted_errs) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < in->pub_error_count; ++i) {
            if (!in->pub_errors[i] || in->pub_errors[i][0] == '\0') {
                st = TA_ERR_INVALID_ARG; goto fail;
            }
            sorted_errs[i] = in->pub_errors[i];
            if (!strset_add(&strs, in->pub_errors[i])) { st = TA_ERR_BAD_UTF8; goto fail; }
        }
        qsort(sorted_errs, in->pub_error_count, sizeof(const char *), cmp_cstr_ptr);
        for (uint32_t i = 1; i < in->pub_error_count; ++i) {
            if (strcmp(sorted_errs[i - 1], sorted_errs[i]) == 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
        }
    }

    if (in->value_count > 0) {
        if (!in->values) { st = TA_ERR_INVALID_ARG; goto fail; }
        sorted_values = calloc(in->value_count, sizeof(const ta_value_spec_t *));
        if (!sorted_values) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < in->value_count; ++i) {
            const ta_value_spec_t *v = &in->values[i];
            if (!v->name || v->name[0] == '\0') { st = TA_ERR_INVALID_ARG; goto fail; }
            if (v->const_ref == 0 || v->const_ref > in->const_count) { st = TA_ERR_INVALID_INDEX; goto fail; }
            sorted_values[i] = v;
            if (!strset_add(&strs, v->name)) { st = TA_ERR_BAD_UTF8; goto fail; }
        }
        qsort(sorted_values, in->value_count, sizeof(const ta_value_spec_t *), cmp_value_spec_ptr);
        for (uint32_t i = 1; i < in->value_count; ++i) {
            if (strcmp(sorted_values[i - 1]->name, sorted_values[i]->name) == 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
        }
    }

    strset_finalize(&strs);

    /* Header (104 bytes) */
    if (!buf_push_bytes(out_buf, TA_MAGIC_EXPORT, 4) ||
        !buf_push_u16(out_buf, TA_EXPORT_FORMAT_VERSION) ||
        !buf_push_u16(out_buf, 0) ||
        !buf_push_ascii_field(out_buf, triplet, TA_TRIPLET_SIZE) ||
        !buf_push_ascii_field(out_buf, abi, TA_ABI_PROFILE_SIZE) ||
        !buf_push_ascii_field(out_buf, cc, TA_CC_SIZE) ||
        !buf_push_u32(out_buf, 0) || /* dep_api_count */
        !buf_push_u32(out_buf, in->type_count) ||
        !buf_push_u32(out_buf, in->iface_count) ||
        !buf_push_u32(out_buf, in->fn_count) ||
        !buf_push_u32(out_buf, in->pub_error_count) ||
        !buf_push_u32(out_buf, in->const_count) ||
        !buf_push_u32(out_buf, in->value_count) ||
        !buf_push_u32(out_buf, strs.count)) {
        st = TA_ERR_OUT_OF_MEMORY;
        goto fail;
    }

    /* TypeDef[] */
    for (uint32_t i = 0; i < in->type_count; ++i) {
        const ta_type_spec_t *t = &in->types[i];
        uint8_t z3[3] = {0, 0, 0};
        uint32_t nidx = strset_index(&strs, t->name);
        if (!buf_push_u8(out_buf, t->kind) ||
            !buf_push_bytes(out_buf, z3, 3) ||
            !buf_push_u32(out_buf, nidx)) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        if (t->kind == TA_TYPE_KIND_CLASS) {
            uint32_t pidx = (t->abi_profile && t->abi_profile[0])
                                ? strset_index(&strs, t->abi_profile) : 0u;
            uint32_t al = t->align ? t->align : 1u;
            if (!buf_push_u32(out_buf, pidx) ||
                !buf_push_u32(out_buf, t->size) ||
                !buf_push_u32(out_buf, al) ||
                !buf_push_u32(out_buf, 0) || /* flags */
                !buf_push_u32(out_buf, 0) || /* parent_cnt */
                !buf_push_u32(out_buf, t->field_count) ||
                !buf_push_u32(out_buf, t->impl_iface_count)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
            for (uint32_t k = 0; k < t->field_count; ++k) {
                uint32_t fidx = strset_index(&strs, t->fields[k].name);
                if (!buf_push_u32(out_buf, fidx) ||
                    !buf_push_u32(out_buf, t->fields[k].type_id) ||
                    !buf_push_u32(out_buf, t->fields[k].offset) ||
                    !buf_push_u32(out_buf, t->fields[k].default_const)) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
            for (uint32_t k = 0; k < t->impl_iface_count; ++k) {
                if (!buf_push_u32(out_buf, t->impl_ifaces[k])) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
        } else if (t->kind == TA_TYPE_KIND_ENUM) {
            if (!buf_push_u32(out_buf, t->elem_type_id) ||
                !buf_push_u8(out_buf, t->enum_flags) ||
                !buf_push_bytes(out_buf, z3, 3) ||
                !buf_push_u32(out_buf, t->variant_count)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
            for (uint32_t k = 0; k < t->variant_count; ++k) {
                if (!buf_push_u32(out_buf, strset_index(&strs, t->variants[k].name)) ||
                    !buf_push_u8(out_buf, t->variants[k].is_composite) ||
                    !buf_push_bytes(out_buf, z3, 3) ||
                    !buf_push_u64(out_buf, t->variants[k].value)) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
        } else if (t->kind == TA_TYPE_KIND_TUPLE) {
            uint32_t al = t->align ? t->align : 1u;
            if (!buf_push_u32(out_buf, t->size) ||
                !buf_push_u32(out_buf, al) ||
                !buf_push_u32(out_buf, t->field_count)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
            for (uint32_t k = 0; k < t->field_count; ++k) {
                uint32_t eidx = (t->fields[k].name && t->fields[k].name[0])
                                    ? strset_index(&strs, t->fields[k].name) : 0u;
                if (!buf_push_u32(out_buf, eidx) ||
                    !buf_push_u32(out_buf, t->fields[k].type_id) ||
                    !buf_push_u32(out_buf, t->fields[k].offset)) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
        } else if (t->kind == TA_TYPE_KIND_UNION) {
            uint32_t al = t->align ? t->align : 1u;
            if (!buf_push_u32(out_buf, t->size) ||
                !buf_push_u32(out_buf, al) ||
                !buf_push_u32(out_buf, t->field_count)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
            for (uint32_t k = 0; k < t->field_count; ++k) {
                uint32_t fidx = strset_index(&strs, t->fields[k].name);
                if (!buf_push_u32(out_buf, fidx) ||
                    !buf_push_u32(out_buf, t->fields[k].type_id)) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
        } else if (t->kind == TA_TYPE_KIND_FLAGS) {
            if (!buf_push_u32(out_buf, t->elem_type_id)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
        } else if (t->kind == TA_TYPE_KIND_VIEW || t->kind == TA_TYPE_KIND_REF) {
            if (!buf_push_u32(out_buf, t->elem_type_id) ||
                !buf_push_u8(out_buf, t->is_mut) ||
                !buf_push_bytes(out_buf, z3, 3)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
        } else if (t->kind == TA_TYPE_KIND_ARRAY) {
            uint32_t al = t->align ? t->align : 1u;
            if (!buf_push_u32(out_buf, t->elem_type_id) ||
                !buf_push_u64(out_buf, t->array_len) ||
                !buf_push_u32(out_buf, t->size) ||
                !buf_push_u32(out_buf, al)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
        } else if (t->kind == TA_TYPE_KIND_FN_PTR) {
            if (!buf_push_u32(out_buf, t->fn_ret_tid) ||
                !buf_push_u32(out_buf, t->fn_param_cnt)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
            for (uint32_t p = 0; p < t->fn_param_cnt; ++p) {
                if (!buf_push_u32(out_buf, t->fn_params[p].type_id) ||
                    !buf_push_u8(out_buf, t->fn_params[p].pass_mode) ||
                    !buf_push_bytes(out_buf, z3, 3)) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
        } else if (t->kind == TA_TYPE_KIND_UNIQUE || t->kind == TA_TYPE_KIND_SHARED) {
            if (!buf_push_u32(out_buf, t->elem_type_id)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
        } else if (t->kind == TA_TYPE_KIND_RUNTIME_IFACE) {
            if (!buf_push_u32(out_buf, t->iface_idx) ||
                !buf_push_u8(out_buf, t->ownership) ||
                !buf_push_bytes(out_buf, z3, 3)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
        } else if (t->kind == TA_TYPE_KIND_VARIANT) {
            uint32_t al = t->align ? t->align : 1u;
            if (!buf_push_u32(out_buf, t->size) ||
                !buf_push_u32(out_buf, al) ||
                !buf_push_u8(out_buf, t->tag_bytes) ||
                !buf_push_bytes(out_buf, z3, 3) ||
                !buf_push_u32(out_buf, t->payload_off) ||
                !buf_push_u32(out_buf, t->alt_count)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
            for (uint32_t k = 0; k < t->alt_count; ++k) {
                if (!buf_push_u32(out_buf, t->alt_type_ids[k])) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
        }
    }

    /* IfaceDef[] */
    for (uint32_t i = 0; i < in->iface_count; ++i) {
        const ta_iface_spec_t *ifc = &in->ifaces[i];
        uint32_t inidx = strset_index(&strs, ifc->name);
        uint8_t z3[3] = {0, 0, 0};
        if (!buf_push_u32(out_buf, inidx) ||
            !buf_push_u32(out_buf, ifc->field_count) ||
            !buf_push_u32(out_buf, ifc->method_count)) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        for (uint32_t k = 0; k < ifc->field_count; ++k) {
            uint32_t fidx = strset_index(&strs, ifc->fields[k].name);
            if (!buf_push_u32(out_buf, fidx) ||
                !buf_push_u32(out_buf, ifc->fields[k].type_id) ||
                !buf_push_u8(out_buf, ifc->fields[k].is_mut) ||
                !buf_push_bytes(out_buf, z3, 3)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
        }
        for (uint32_t k = 0; k < ifc->method_count; ++k) {
            const ta_iface_method_spec_t *m = &ifc->methods[k];
            uint32_t midx = strset_index(&strs, m->name);
            if (!buf_push_u32(out_buf, midx) ||
                !buf_push_u8(out_buf, m->receiver_mode) ||
                !buf_push_bytes(out_buf, z3, 3) ||
                !buf_push_u32(out_buf, m->ret_type_id) ||
                !buf_push_u32(out_buf, m->param_count)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
            for (uint32_t p = 0; p < m->param_count; ++p) {
                if (!buf_push_u32(out_buf, m->params[p].type_id) ||
                    !buf_push_u8(out_buf, m->params[p].pass_mode) ||
                    !buf_push_bytes(out_buf, z3, 3)) {
                    st = TA_ERR_OUT_OF_MEMORY;
                    goto fail;
                }
            }
        }
    }

    /* FnDef[] */
    for (uint32_t i = 0; i < in->fn_count; ++i) {
        const ta_fn_spec_t *f = sorted_fns[i];
        uint32_t nidx = strset_index(&strs, f->name);
        uint32_t cc_idx = (f->calling_conv && f->calling_conv[0])
                              ? strset_index(&strs, f->calling_conv) : 0u;
        if (!buf_push_u32(out_buf, nidx) ||
            !buf_push_u32(out_buf, cc_idx) ||
            !buf_push_u16(out_buf, f->flags) ||
            !buf_push_u16(out_buf, 0) ||
            !buf_push_u32(out_buf, f->ret_type_id) ||
            !buf_push_u32(out_buf, f->param_count)) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        uint8_t z3[3] = {0, 0, 0};
        for (uint32_t p = 0; p < f->param_count; ++p) {
            if (!buf_push_u32(out_buf, f->params[p].type_id) ||
                !buf_push_u8(out_buf, f->params[p].pass_mode) ||
                !buf_push_bytes(out_buf, z3, 3)) {
                st = TA_ERR_OUT_OF_MEMORY;
                goto fail;
            }
        }
    }

    /* PubErrorDef[] */
    for (uint32_t i = 0; i < in->pub_error_count; ++i) {
        uint32_t eidx = strset_index(&strs, sorted_errs[i]);
        if (!buf_push_u32(out_buf, eidx)) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
    }

    /* ConstDef[] */
    for (uint32_t i = 0; i < in->const_count; ++i) {
        const ta_const_spec_t *k = &in->consts[i];
        uint8_t z3[3] = {0, 0, 0};
        if (!buf_push_u8(out_buf, k->kind) || !buf_push_bytes(out_buf, z3, 3) ||
            !buf_push_u32(out_buf, k->type_id)) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
        bool ok = true;
        if (k->kind == TA_CONST_INT || k->kind == TA_CONST_FLOAT) {
            ok = buf_push_u64(out_buf, k->bits);
        } else if (k->kind == TA_CONST_BYTES) {
            uint32_t pad = (4u - (k->len & 3u)) & 3u;
            ok = buf_push_u32(out_buf, k->len) && (k->len == 0 || buf_push_bytes(out_buf, k->bytes, k->len)) &&
                 (pad == 0 || buf_push_bytes(out_buf, z3, pad));
        } else {
            ok = buf_push_u32(out_buf, k->elem_count);
            for (uint32_t e = 0; ok && e < k->elem_count; ++e) {
                const char *n = k->elems[e].name;
                ok = buf_push_u32(out_buf, (n && n[0]) ? strset_index(&strs, n) : 0u) &&
                     buf_push_u32(out_buf, k->elems[e].const_ref);
            }
        }
        if (!ok) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
    }

    /* ValueDef[] */
    for (uint32_t i = 0; i < in->value_count; ++i) {
        if (!buf_push_u32(out_buf, strset_index(&strs, sorted_values[i]->name)) ||
            !buf_push_u32(out_buf, sorted_values[i]->const_ref)) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
    }

    /* StringPool */
    if (!buf_push_strpool(out_buf, &strs)) {
        st = TA_ERR_OUT_OF_MEMORY;
        goto fail;
    }

    if (out_api_hash) {
        ta_sha256(out_buf->data, out_buf->len, out_api_hash);
    }

    free(sorted_fns);
    free(sorted_errs);
    free(sorted_values);
    strset_free(&strs);
    return TA_OK;

fail:
    free(sorted_fns);
    free(sorted_errs);
    free(sorted_values);
    strset_free(&strs);
    ta_buf_free(out_buf);
    return st;
}

static int cmp_manifest_exp_ptr(const void *a, const void *b) {
    const ta_manifest_export_spec_t *ea = *(const ta_manifest_export_spec_t *const *)a;
    const ta_manifest_export_spec_t *eb = *(const ta_manifest_export_spec_t *const *)b;
    return strcmp(ea->name, eb->name);
}

ta_status_t ta_build_manifest(const ta_manifest_build_input_t *in,
                              ta_buf_t *out_buf) {
    if (!in || !out_buf || !in->library_id || in->library_id[0] == '\0') {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    const char *triplet = (in->target_triplet && in->target_triplet[0])
                              ? in->target_triplet : TA_TRIPLET_LINUX_X86_64_V1;
    if (!is_valid_ascii_ident_str(triplet, TA_TRIPLET_SIZE)) {
        return TA_ERR_BAD_TARGET;
    }

    strset_t strs = {0};
    const ta_manifest_export_spec_t **sorted_exps = NULL;
    ta_status_t st = TA_OK;

    if (!strset_add(&strs, "") ||
        !strset_add(&strs, in->cpu_features ? in->cpu_features : "") ||
        !strset_add(&strs, in->library_id) ||
        !strset_add(&strs, in->version_tag ? in->version_tag : "")) {
        st = TA_ERR_BAD_UTF8;
        goto fail;
    }

    if (in->export_count > 0) {
        sorted_exps = calloc(in->export_count, sizeof(const ta_manifest_export_spec_t *));
        if (!sorted_exps) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < in->export_count; ++i) {
            if (!in->exports[i].name || in->exports[i].name[0] == '\0') {
                st = TA_ERR_INVALID_ARG; goto fail;
            }
            const char *eabi = (in->exports[i].abi_profile && in->exports[i].abi_profile[0])
                                   ? in->exports[i].abi_profile : TA_ABI_PROFILE_STD;
            if (!is_valid_ascii_ident_str(eabi, TA_ABI_PROFILE_SIZE) ||
                strcmp(eabi, TA_ABI_PROFILE_NATIVE) == 0) {
                st = TA_ERR_BAD_ABI_PROFILE; goto fail;
            }
            sorted_exps[i] = &in->exports[i];
            if (!strset_add(&strs, in->exports[i].name)) { st = TA_ERR_BAD_UTF8; goto fail; }
            if (in->exports[i].is_embedded) {
                if (!in->exports[i].section_name || in->exports[i].section_name[0] == '\0') {
                    st = TA_ERR_INVALID_ARG; goto fail;
                }
                if (!strset_add(&strs, in->exports[i].section_name)) { st = TA_ERR_BAD_UTF8; goto fail; }
            }
        }
        qsort(sorted_exps, in->export_count, sizeof(const ta_manifest_export_spec_t *),
              cmp_manifest_exp_ptr);
        for (uint32_t i = 1; i < in->export_count; ++i) {
            if (strcmp(sorted_exps[i - 1]->name, sorted_exps[i]->name) == 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
        }
    }

    strset_finalize(&strs);

    uint32_t cpu_idx = strset_index(&strs, in->cpu_features ? in->cpu_features : "");
    uint32_t lib_idx = strset_index(&strs, in->library_id);
    uint32_t ver_idx = strset_index(&strs, in->version_tag ? in->version_tag : "");

    if (!buf_push_bytes(out_buf, TA_MAGIC_MANIFEST, 4) ||
        !buf_push_u16(out_buf, TA_FORMAT_VERSION_V1) ||
        !buf_push_u16(out_buf, in->flags) ||
        !buf_push_ascii_field(out_buf, triplet, TA_TRIPLET_SIZE) ||
        !buf_push_u32(out_buf, cpu_idx) ||
        !buf_push_u32(out_buf, lib_idx) ||
        !buf_push_u32(out_buf, ver_idx) ||
        !buf_push_u32(out_buf, 0) || /* reserved0 */
        !buf_push_u64(out_buf, in->init_rva) ||
        !buf_push_u64(out_buf, in->fini_rva) ||
        !buf_push_u32(out_buf, in->export_count) ||
        !buf_push_u32(out_buf, in->import_lib_count) ||
        !buf_push_u32(out_buf, in->import_slot_count) ||
        !buf_push_u32(out_buf, in->error_slot_count) ||
        !buf_push_u32(out_buf, strs.count)) {
        st = TA_ERR_OUT_OF_MEMORY;
        goto fail;
    }

    for (uint32_t i = 0; i < in->export_count; ++i) {
        const ta_manifest_export_spec_t *e = sorted_exps[i];
        uint32_t nidx = strset_index(&strs, e->name);
        uint32_t sidx = e->is_embedded ? strset_index(&strs, e->section_name) : 0u;
        const char *eabi = (e->abi_profile && e->abi_profile[0]) ? e->abi_profile : TA_ABI_PROFILE_STD;
        if (!buf_push_u32(out_buf, nidx) ||
            !buf_push_u32(out_buf, sidx) ||
            !buf_push_ascii_field(out_buf, eabi, TA_ABI_PROFILE_SIZE) ||
            !buf_push_u8(out_buf, e->is_embedded) ||
            !buf_push_u8(out_buf, e->has_compile_layer) ||
            !buf_push_u16(out_buf, 0) ||
            !buf_push_bytes(out_buf, e->exec_api_hash, TA_HASH_SIZE) ||
            !buf_push_bytes(out_buf, e->compile_api_hash, TA_HASH_SIZE)) {
            st = TA_ERR_OUT_OF_MEMORY;
            goto fail;
        }
    }

    if (!buf_push_strpool(out_buf, &strs)) {
        st = TA_ERR_OUT_OF_MEMORY;
        goto fail;
    }

    free(sorted_exps);
    strset_free(&strs);
    return TA_OK;

fail:
    free(sorted_exps);
    strset_free(&strs);
    ta_buf_free(out_buf);
    return st;
}

ta_status_t ta_build_sig_section(const uint8_t payload_hash[TA_HASH_SIZE],
                                 const ta_sig_entry_t *entries,
                                 uint16_t sig_count,
                                 ta_buf_t *out_buf) {
    if (!payload_hash || !out_buf || (sig_count > 0 && !entries)) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    if (!buf_push_bytes(out_buf, TA_MAGIC_SIG, 4) ||
        !buf_push_u16(out_buf, TA_FORMAT_VERSION_V1) ||
        !buf_push_u16(out_buf, sig_count) ||
        !buf_push_bytes(out_buf, payload_hash, TA_HASH_SIZE)) {
        ta_buf_free(out_buf);
        return TA_ERR_OUT_OF_MEMORY;
    }

    for (uint16_t i = 0; i < sig_count; ++i) {
        const ta_sig_entry_t *e = &entries[i];
        if (!buf_push_u8(out_buf, e->alg) ||
            !buf_push_u8(out_buf, e->role) ||
            !buf_push_u16(out_buf, 0) ||
            !buf_push_bytes(out_buf, e->key_id, TA_HASH_SIZE) ||
            !buf_push_u64(out_buf, e->timestamp_unix) ||
            !buf_push_bytes(out_buf, e->signature, TA_SIG_SIZE)) {
            ta_buf_free(out_buf);
            return TA_ERR_OUT_OF_MEMORY;
        }
    }

    return TA_OK;
}

ta_status_t ta_build_bindings(const ta_fn_binding_t *fn_bindings,
                              uint32_t fn_bind_count,
                              const ta_meta_binding_t *meta_bindings,
                              uint32_t meta_bind_count,
                              ta_buf_t *out_buf) {
    if (!out_buf || (fn_bind_count > 0 && !fn_bindings) ||
        (meta_bind_count > 0 && !meta_bindings)) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    if (!buf_push_bytes(out_buf, TA_MAGIC_BINDINGS, 4) ||
        !buf_push_u16(out_buf, TA_FORMAT_VERSION_V1) ||
        !buf_push_u16(out_buf, 0) ||
        !buf_push_u32(out_buf, fn_bind_count) ||
        !buf_push_u32(out_buf, meta_bind_count)) {
        ta_buf_free(out_buf);
        return TA_ERR_OUT_OF_MEMORY;
    }

    for (uint32_t i = 0; i < fn_bind_count; ++i) {
        if (!buf_push_u32(out_buf, fn_bindings[i].export_idx) ||
            !buf_push_u32(out_buf, fn_bindings[i].fn_idx) ||
            !buf_push_u64(out_buf, fn_bindings[i].code_rva) ||
            !buf_push_u64(out_buf, fn_bindings[i].unified_rva)) {
            ta_buf_free(out_buf);
            return TA_ERR_OUT_OF_MEMORY;
        }
    }

    for (uint32_t i = 0; i < meta_bind_count; ++i) {
        if (!buf_push_u32(out_buf, meta_bindings[i].export_idx) ||
            !buf_push_u32(out_buf, meta_bindings[i].type_idx) ||
            !buf_push_u64(out_buf, meta_bindings[i].meta_rva)) {
            ta_buf_free(out_buf);
            return TA_ERR_OUT_OF_MEMORY;
        }
    }

    return TA_OK;
}

static int cmp_import_lib_spec_ptr(const void *a, const void *b) {
    const ta_import_lib_spec_t *la = *(const ta_import_lib_spec_t *const *)a;
    const ta_import_lib_spec_t *lb = *(const ta_import_lib_spec_t *const *)b;
    return strcmp(la->alias, lb->alias);
}

ta_status_t ta_build_imports(const ta_import_lib_spec_t *libs,
                             uint32_t lib_count,
                             ta_buf_t *out_buf) {
    if (!out_buf || (lib_count > 0 && !libs)) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    strset_t strs = {0};
    const ta_import_lib_spec_t **sorted = NULL;
    ta_status_t st = TA_OK;
    uint32_t total_syms = 0;
    uint32_t total_exact_hashes = 0;

    if (!strset_add(&strs, "")) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }

    if (lib_count > 0) {
        sorted = calloc(lib_count, sizeof(const ta_import_lib_spec_t *));
        if (!sorted) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < lib_count; ++i) {
            if (!libs[i].alias || !libs[i].alias[0] || !libs[i].block || !libs[i].block[0]) {
                st = TA_ERR_INVALID_ARG; goto fail;
            }
            sorted[i] = &libs[i];
            if (!strset_add(&strs, libs[i].alias) ||
                !strset_add(&strs, libs[i].block) ||
                !strset_add(&strs, libs[i].required_lib_id ? libs[i].required_lib_id : "")) {
                st = TA_ERR_BAD_UTF8; goto fail;
            }
            for (uint32_t s = 0; s < libs[i].sym_count; ++s) {
                if (!libs[i].syms[s].fn_name || !libs[i].syms[s].fn_name[0]) {
                    st = TA_ERR_INVALID_ARG; goto fail;
                }
                if (!strset_add(&strs, libs[i].syms[s].fn_name)) {
                    st = TA_ERR_BAD_UTF8; goto fail;
                }
            }
            total_syms += libs[i].sym_count;
            if (libs[i].exact_hash_count > 0 && !libs[i].exact_hashes) {
                st = TA_ERR_INVALID_ARG; goto fail;
            }
            total_exact_hashes += libs[i].exact_hash_count;
        }
        qsort(sorted, lib_count, sizeof(const ta_import_lib_spec_t *), cmp_import_lib_spec_ptr);
        for (uint32_t i = 1; i < lib_count; ++i) {
            if (strcmp(sorted[i - 1]->alias, sorted[i]->alias) == 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
        }
    }

    strset_finalize(&strs);

    if (!buf_push_bytes(out_buf, TA_MAGIC_IMPORTS, 4) ||
        !buf_push_u16(out_buf, TA_FORMAT_VERSION_V1) ||
        !buf_push_u16(out_buf, 0) ||
        !buf_push_u32(out_buf, lib_count) ||
        !buf_push_u32(out_buf, total_syms) ||
        !buf_push_u32(out_buf, total_exact_hashes) ||
        !buf_push_u32(out_buf, strs.count)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    uint32_t sym_off = 0;
    uint32_t eh_off = 0;
    uint8_t z3[3] = {0, 0, 0};
    for (uint32_t i = 0; i < lib_count; ++i) {
        const ta_import_lib_spec_t *lb = sorted[i];
        uint32_t alias_idx = strset_index(&strs, lb->alias);
        uint32_t block_idx = strset_index(&strs, lb->block);
        uint32_t req_id_idx = lb->required_lib_id ? strset_index(&strs, lb->required_lib_id) : 0u;
        if (!buf_push_u32(out_buf, alias_idx) ||
            !buf_push_u32(out_buf, block_idx) ||
            !buf_push_bytes(out_buf, lb->expected_api_hash, TA_HASH_SIZE) ||
            !buf_push_u8(out_buf, lb->policy_kind) ||
            !buf_push_bytes(out_buf, z3, 3) ||
            !buf_push_u32(out_buf, req_id_idx) ||
            !buf_push_u32(out_buf, eh_off) ||
            !buf_push_u32(out_buf, lb->exact_hash_count) ||
            !buf_push_u32(out_buf, sym_off) ||
            !buf_push_u32(out_buf, lb->sym_count)) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
        sym_off += lb->sym_count;
        eh_off += lb->exact_hash_count;
    }

    for (uint32_t i = 0; i < lib_count; ++i) {
        const ta_import_lib_spec_t *lb = sorted[i];
        for (uint32_t s = 0; s < lb->sym_count; ++s) {
            uint32_t fn_idx_str = strset_index(&strs, lb->syms[s].fn_name);
            if (!buf_push_u32(out_buf, lb->syms[s].fn_idx) ||
                !buf_push_u32(out_buf, fn_idx_str) ||
                !buf_push_u32(out_buf, lb->syms[s].slot_idx)) {
                st = TA_ERR_OUT_OF_MEMORY; goto fail;
            }
        }
    }

    for (uint32_t i = 0; i < lib_count; ++i) {
        const ta_import_lib_spec_t *lb = sorted[i];
        if (lb->exact_hash_count > 0) {
            if (!buf_push_bytes(out_buf, lb->exact_hashes,
                                (size_t)lb->exact_hash_count * TA_HASH_SIZE)) {
                st = TA_ERR_OUT_OF_MEMORY; goto fail;
            }
        }
    }

    if (!buf_push_strpool(out_buf, &strs)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    free(sorted);
    strset_free(&strs);
    return TA_OK;

fail:
    free(sorted);
    strset_free(&strs);
    ta_buf_free(out_buf);
    return st;
}

ta_status_t ta_build_errors(const ta_error_key_spec_t *entries,
                            uint32_t entry_count,
                            ta_buf_t *out_buf) {
    if (!out_buf || (entry_count > 0 && !entries)) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_buf, 0, sizeof(*out_buf));

    strset_t strs = {0};
    ta_status_t st = TA_OK;

    if (!strset_add(&strs, "")) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    for (uint32_t i = 0; i < entry_count; ++i) {
        if (!entries[i].path || !entries[i].path[0]) {
            st = TA_ERR_INVALID_ARG; goto fail;
        }
        if (!strset_add(&strs, entries[i].path)) {
            st = TA_ERR_BAD_UTF8; goto fail;
        }
        if (entries[i].module && entries[i].module[0] && !strset_add(&strs, entries[i].module)) {
            st = TA_ERR_BAD_UTF8; goto fail;
        }
    }
    strset_finalize(&strs);

    if (!buf_push_bytes(out_buf, TA_MAGIC_ERRORS, 4) ||
        !buf_push_u16(out_buf, TA_ERRORS_FORMAT_VERSION) ||
        !buf_push_u16(out_buf, 0) ||
        !buf_push_u32(out_buf, entry_count) ||
        !buf_push_u32(out_buf, strs.count)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    uint8_t z3[3] = {0, 0, 0};
    for (uint32_t i = 0; i < entry_count; ++i) {
        uint32_t pidx = strset_index(&strs, entries[i].path);
        uint32_t midx = (entries[i].module && entries[i].module[0]) ? strset_index(&strs, entries[i].module) : 0u;
        if (!buf_push_u8(out_buf, entries[i].kind) ||
            !buf_push_bytes(out_buf, z3, 3) ||
            !buf_push_u32(out_buf, entries[i].owner_idx) ||
            !buf_push_u32(out_buf, pidx) ||
            !buf_push_u32(out_buf, midx) ||
            !buf_push_u32(out_buf, entries[i].slot_idx)) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    if (!buf_push_strpool(out_buf, &strs)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    strset_free(&strs);
    return TA_OK;

fail:
    strset_free(&strs);
    ta_buf_free(out_buf);
    return st;
}
