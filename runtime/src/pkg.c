/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/pkg.h"
#include "ta_runtime/crypto.h"

#include <stdio.h>
#include <stdlib.h>
#include <ctype.h>
#include <string.h>
#include <zstd.h>

#define TA_TAR_BLOCK 512u
#define TA_PKG_MAX_DECOMPRESSED (256u * 1024u * 1024u) /* 256 MiB safety cap */

/* ============================================================================
 * Helpers
 * ============================================================================ */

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
        size_t ncap = b->cap ? b->cap : 512u;
        while (ncap < need) {
            if (ncap > SIZE_MAX / 2u) { ncap = need; break; }
            ncap *= 2u;
        }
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

static bool has_suffix(const char *s, const char *suf) {
    size_t sl = strlen(s), sufl = strlen(suf);
    return sl >= sufl && strcmp(s + sl - sufl, suf) == 0;
}

/* Case-insensitive substring search (ASCII). */
static bool contains_ci(const char *s, const char *needle) {
    size_t nl = strlen(needle);
    for (; *s; ++s) {
        size_t k = 0;
        while (k < nl && s[k] &&
               tolower((unsigned char)s[k]) == tolower((unsigned char)needle[k])) ++k;
        if (k == nl) return true;
    }
    return false;
}

/* spec/00 §5: <logical_family> and <name> are [a-z0-9][a-z0-9._-]* without "--". */
static bool pkg_ident_ok(const char *s, size_t n) {
    if (n == 0) return false;
    if (!((s[0] >= 'a' && s[0] <= 'z') || (s[0] >= '0' && s[0] <= '9'))) return false;
    for (size_t i = 0; i < n; ++i) {
        char c = s[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '.' || c == '_' || c == '-';
        if (!ok) return false;
        if (c == '-' && i + 1 < n && s[i + 1] == '-') return false;
    }
    return true;
}

static bool is_hex64_lower(const char *s, size_t n) {
    if (n != 64u) return false;
    for (size_t i = 0; i < n; ++i) {
        char c = s[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    }
    return true;
}

/* spec/00 §5: <version_tag> is [A-Za-z0-9._+-]+ and is never exactly 64 lowercase hex chars. */
static bool pkg_version_tag_ok(const char *s, size_t n) {
    if (n == 0 || is_hex64_lower(s, n)) return false;
    for (size_t i = 0; i < n; ++i) {
        char c = s[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
                  c == '.' || c == '_' || c == '+' || c == '-';
        if (!ok) return false;
    }
    return true;
}

/* A dependency <ref> is either a 64-hex revision hash or a version tag. */
static bool pkg_ref_ok(const char *s, size_t n) {
    return is_hex64_lower(s, n) || pkg_version_tag_ok(s, n);
}

uint8_t ta_pkg_classify_path(const char *path) {
    if (!path || path[0] == '\0' || path[0] == '/') return 0;
    size_t len = strlen(path);
    if (len > 255u || path[len - 1] == '/') return 0;

    /* Forbid secret keys anywhere in a .tapkg, including case variants and backups
     * (`x.TASEC`, `x.tasec~`, `x.tasec.bak`). */
    if (contains_ci(path, ".tasec")) return 0;

    /* Validate path segments: no \, no empty //, no . or .., no control chars */
    size_t seg_start = 0;
    for (size_t i = 0; i <= len; ++i) {
        char ch = path[i];
        if (ch == '\\' || (ch != '\0' && (uint8_t)ch < 0x20u)) return 0;
        if (ch == '/' || ch == '\0') {
            size_t seg_len = i - seg_start;
            if (seg_len == 0) return 0;
            if ((seg_len == 1 && path[seg_start] == '.') ||
                (seg_len == 2 && path[seg_start] == '.' && path[seg_start + 1] == '.')) {
                return 0;
            }
            seg_start = i + 1;
        }
    }

    if (strncmp(path, "cfg/", 4) == 0) return TA_PKG_ROLE_CFG;
    if (strncmp(path, "src/", 4) == 0) return TA_PKG_ROLE_SRC;
    if (strncmp(path, "exp/", 4) == 0) return TA_PKG_ROLE_EXP;
    if (strncmp(path, "doc/", 4) == 0) return TA_PKG_ROLE_DOC;
    if (strncmp(path, "lib/", 4) == 0) return TA_PKG_ROLE_LIB;
    if (strncmp(path, "bin/", 4) == 0) return TA_PKG_ROLE_BIN;
    if (strncmp(path, "dbg/", 4) == 0) return TA_PKG_ROLE_DBG;
    if (strncmp(path, "key/", 4) == 0) {
        /* spec/03 §2: key/ holds only public keys and trust documents. */
        if (!has_suffix(path, ".takey") && !has_suffix(path, ".tatrust")) return 0;
        return TA_PKG_ROLE_KEY;
    }
    return 0;
}

static void compute_pkg_revision_hash(const uint8_t *man_bytes, size_t man_len,
                                      uint8_t out_hash[TA_HASH_SIZE]) {
    ta_sha256_ctx_t ctx;
    ta_sha256_init(&ctx);
    ta_sha256_update(&ctx, (const uint8_t *)TA_DOMAIN_PKG_V1, TA_DOMAIN_PKG_V1_LEN);
    ta_sha256_update(&ctx, man_bytes, man_len);
    ta_sha256_final(&ctx, out_hash);
}

/* ============================================================================
 * TAPM (pkg.manifest) Parser
 * ============================================================================ */

void ta_pkg_manifest_view_free(ta_pkg_manifest_view_t *view) {
    if (!view) return;
    free(view->files);
    free(view->deps);
    memset(view, 0, sizeof(*view));
}

ta_status_t ta_parse_pkg_manifest(const uint8_t *data, size_t len,
                                  ta_pkg_manifest_view_t *out_view) {
    if (!data || !out_view) return TA_ERR_INVALID_ARG;
    memset(out_view, 0, sizeof(*out_view));

    if (len < TA_WIRE_PKG_HEADER_SIZE) return TA_ERR_TRUNCATED;
    if (memcmp(data, TA_MAGIC_PKGMN, 4) != 0) return TA_ERR_BAD_MAGIC;

    ta_pkg_header_t *h = &out_view->header;
    h->format_version  = rd_u16(data + 4);
    h->reserved        = rd_u16(data + 6);
    h->family_str      = rd_u32(data + 8);
    h->name_str        = rd_u32(data + 12);
    h->version_tag_str = rd_u32(data + 16);
    h->file_count      = rd_u32(data + 20);
    h->dep_count       = rd_u32(data + 24);
    h->string_count    = rd_u32(data + 28);

    if (h->format_version != TA_FORMAT_VERSION_V1) return TA_ERR_UNSUPPORTED_VERSION;
    if (h->reserved != 0) return TA_ERR_NONZERO_RESERVED;

    uint64_t tables_sz = (uint64_t)h->file_count * TA_WIRE_PKG_FILE_ENTRY_SIZE
                       + (uint64_t)h->dep_count * TA_WIRE_PKG_DEP_ENTRY_SIZE;
    if (tables_sz > len - TA_WIRE_PKG_HEADER_SIZE) return TA_ERR_TRUNCATED;

    size_t pos = TA_WIRE_PKG_HEADER_SIZE;
    ta_status_t st = TA_OK;

    if (h->file_count > 0) {
        out_view->files = calloc(h->file_count, sizeof(ta_pkg_file_entry_t));
        if (!out_view->files) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->file_count; ++i) {
            ta_pkg_file_entry_t *fe = &out_view->files[i];
            fe->path_str = rd_u32(data + pos);
            fe->role     = data[pos + 4];
            memcpy(fe->reserved, data + pos + 5, 3);
            fe->size     = rd_u64(data + pos + 8);
            memcpy(fe->sha256, data + pos + 16, TA_HASH_SIZE);
            pos += TA_WIRE_PKG_FILE_ENTRY_SIZE;

            if (fe->reserved[0] || fe->reserved[1] || fe->reserved[2]) {
                st = TA_ERR_NONZERO_RESERVED; goto fail;
            }
            if (fe->role < TA_PKG_ROLE_CFG || fe->role > TA_PKG_ROLE_KEY) {
                st = TA_ERR_INVALID_KIND; goto fail;
            }
        }
    }

    if (h->dep_count > 0) {
        out_view->deps = calloc(h->dep_count, sizeof(ta_pkg_dep_entry_t));
        if (!out_view->deps) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->dep_count; ++i) {
            ta_pkg_dep_entry_t *de = &out_view->deps[i];
            de->family_str   = rd_u32(data + pos);
            de->name_str     = rd_u32(data + pos + 4);
            de->ref_str      = rd_u32(data + pos + 8);
            memcpy(de->expected_api, data + pos + 12, TA_HASH_SIZE);
            de->has_api_hash = data[pos + 44];
            memcpy(de->reserved, data + pos + 45, 3);
            pos += TA_WIRE_PKG_DEP_ENTRY_SIZE;

            if (de->reserved[0] || de->reserved[1] || de->reserved[2]) {
                st = TA_ERR_NONZERO_RESERVED; goto fail;
            }
            if (de->has_api_hash > 1) { st = TA_ERR_INVALID_FLAGS; goto fail; }
        }
    }

    st = ta_strpool_parse(data + pos, len - pos, h->string_count, &out_view->strings);
    if (st != TA_OK) goto fail;

    if (h->family_str == 0 || h->family_str >= h->string_count ||
        h->name_str == 0 || h->name_str >= h->string_count ||
        h->version_tag_str == 0 || h->version_tag_str >= h->string_count) {
        st = TA_ERR_INVALID_INDEX; goto fail;
    }
    {
        ta_str_slice_t fam, nm, ver;
        ta_strpool_get(&out_view->strings, h->family_str, &fam);
        ta_strpool_get(&out_view->strings, h->name_str, &nm);
        ta_strpool_get(&out_view->strings, h->version_tag_str, &ver);
        if (!pkg_ident_ok(fam.ptr, fam.len) || !pkg_ident_ok(nm.ptr, nm.len) ||
            !pkg_version_tag_ok(ver.ptr, ver.len)) {
            st = TA_ERR_PKG_FORMAT; goto fail;
        }
    }

    for (uint32_t i = 0; i < h->file_count; ++i) {
        uint32_t ps = out_view->files[i].path_str;
        if (ps == 0 || ps >= h->string_count) { st = TA_ERR_INVALID_INDEX; goto fail; }
        if (i > 0 && out_view->files[i - 1].path_str >= ps) {
            st = TA_ERR_UNSORTED_TABLE; goto fail;
        }
        ta_str_slice_t sl;
        ta_strpool_get(&out_view->strings, ps, &sl);
        char pbuf[260];
        if (sl.len >= sizeof(pbuf)) { st = TA_ERR_PKG_FORBIDDEN_FILE; goto fail; }
        memcpy(pbuf, sl.ptr, sl.len);
        pbuf[sl.len] = '\0';
        uint8_t role = ta_pkg_classify_path(pbuf);
        if (role == 0) { st = TA_ERR_PKG_FORBIDDEN_FILE; goto fail; }
        if (role != out_view->files[i].role) { st = TA_ERR_INVALID_KIND; goto fail; }
    }

    for (uint32_t i = 0; i < h->dep_count; ++i) {
        if (out_view->deps[i].family_str == 0 || out_view->deps[i].family_str >= h->string_count ||
            out_view->deps[i].name_str == 0 || out_view->deps[i].name_str >= h->string_count ||
            out_view->deps[i].ref_str == 0 || out_view->deps[i].ref_str >= h->string_count) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
        ta_str_slice_t fam, nm, rf;
        ta_strpool_get(&out_view->strings, out_view->deps[i].family_str, &fam);
        ta_strpool_get(&out_view->strings, out_view->deps[i].name_str, &nm);
        ta_strpool_get(&out_view->strings, out_view->deps[i].ref_str, &rf);
        if (!pkg_ident_ok(fam.ptr, fam.len) || !pkg_ident_ok(nm.ptr, nm.len) ||
            !pkg_ref_ok(rf.ptr, rf.len)) {
            st = TA_ERR_PKG_FORMAT; goto fail;
        }
    }

    compute_pkg_revision_hash(data, len, out_view->revision_hash);
    return TA_OK;

fail:
    ta_pkg_manifest_view_free(out_view);
    return st;
}

/* ============================================================================
 * Canonical POSIX ustar tar writer & reader
 * ============================================================================ */

static bool tar_append_file(ta_buf_t *tar, const char *path, uint32_t mode,
                            const uint8_t *data, size_t len) {
    uint8_t hdr[TA_TAR_BLOCK];
    memset(hdr, 0, sizeof(hdr));

    size_t plen = strlen(path);
    if (plen <= 100u) {
        memcpy(hdr, path, plen);
    } else {
        /* Split at last '/' so prefix <= 155 and name <= 100 */
        const char *slash = strrchr(path, '/');
        if (!slash) return false;
        size_t pfx_len = (size_t)(slash - path);
        size_t name_len = plen - pfx_len - 1u;
        if (pfx_len > 155u || name_len == 0 || name_len > 100u) return false;
        memcpy(hdr + 345, path, pfx_len);
        memcpy(hdr, slash + 1, name_len);
    }

    snprintf((char *)(hdr + 100), 8, "%07o", mode);
    snprintf((char *)(hdr + 108), 8, "%07o", 0u); /* uid = 0 */
    snprintf((char *)(hdr + 116), 8, "%07o", 0u); /* gid = 0 */
    snprintf((char *)(hdr + 124), 12, "%011llo", (unsigned long long)len);
    snprintf((char *)(hdr + 136), 12, "%011o", 0u); /* mtime = 0 (deterministic) */
    memset(hdr + 148, ' ', 8); /* checksum placeholder */
    hdr[156] = '0'; /* regular file */
    memcpy(hdr + 257, "ustar", 6); /* "ustar\0" */
    memcpy(hdr + 263, "00", 2);

    unsigned int chksum = 0;
    for (size_t i = 0; i < TA_TAR_BLOCK; ++i) chksum += hdr[i];
    snprintf((char *)(hdr + 148), 7, "%06o", chksum);
    hdr[155] = ' ';

    if (!buf_push(tar, hdr, TA_TAR_BLOCK)) return false;
    if (len > 0 && !buf_push(tar, data, len)) return false;
    size_t pad = (TA_TAR_BLOCK - (len % TA_TAR_BLOCK)) % TA_TAR_BLOCK;
    if (pad > 0) {
        uint8_t zeros[TA_TAR_BLOCK];
        memset(zeros, 0, pad);
        if (!buf_push(tar, zeros, pad)) return false;
    }
    return true;
}

static bool tar_is_zero_block(const uint8_t blk[TA_TAR_BLOCK]) {
    for (size_t i = 0; i < TA_TAR_BLOCK; ++i) {
        if (blk[i] != 0) return false;
    }
    return true;
}

static bool parse_octal(const uint8_t *p, size_t n, uint64_t *out) {
    uint64_t v = 0;
    size_t i = 0;
    while (i < n && (p[i] == ' ' || p[i] == '\0')) ++i;
    bool any = false;
    while (i < n && p[i] != ' ' && p[i] != '\0') {
        if (p[i] < '0' || p[i] > '7') return false;
        if (v > (UINT64_MAX >> 3)) return false;
        v = (v << 3) | (uint64_t)(p[i] - '0');
        any = true;
        ++i;
    }
    if (!any) return false;
    *out = v;
    return true;
}

static ta_status_t tar_parse_header(const uint8_t hdr[TA_TAR_BLOCK],
                                    char out_path[260],
                                    uint64_t *out_size) {
    uint64_t stored_sum = 0;
    if (!parse_octal(hdr + 148, 8, &stored_sum)) return TA_ERR_PKG_FORMAT;

    unsigned int calc_sum = 0;
    for (size_t i = 0; i < TA_TAR_BLOCK; ++i) {
        calc_sum += (i >= 148 && i < 156) ? (unsigned int)' ' : (unsigned int)hdr[i];
    }
    if (calc_sum != stored_sum) return TA_ERR_PKG_FORMAT;

    /* Only regular files allowed (reject symlinks, hardlinks, dirs, devices) */
    if (hdr[156] != '0' && hdr[156] != '\0') {
        return TA_ERR_PKG_FORBIDDEN_FILE;
    }

    if (!parse_octal(hdr + 124, 12, out_size)) return TA_ERR_PKG_FORMAT;

    /* Reconstruct ustar path (prefix + "/" + name if prefix non-empty) */
    size_t name_len = 0;
    while (name_len < 100 && hdr[name_len] != '\0') ++name_len;
    size_t pfx_len = 0;
    if (memcmp(hdr + 257, "ustar", 5) == 0) {
        while (pfx_len < 155 && hdr[345 + pfx_len] != '\0') ++pfx_len;
    }
    if (name_len == 0) return TA_ERR_PKG_FORMAT;
    if (pfx_len > 0) {
        if (pfx_len + 1 + name_len >= 260) return TA_ERR_PKG_FORMAT;
        memcpy(out_path, hdr + 345, pfx_len);
        out_path[pfx_len] = '/';
        memcpy(out_path + pfx_len + 1, hdr, name_len);
        out_path[pfx_len + 1 + name_len] = '\0';
    } else {
        memcpy(out_path, hdr, name_len);
        out_path[name_len] = '\0';
    }
    return TA_OK;
}

/* ============================================================================
 * .tapkg Builder
 * ============================================================================ */

static int cmp_cstr_ptr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static int cmp_file_ptr(const void *a, const void *b) {
    const ta_pkg_input_file_t *fa = *(const ta_pkg_input_file_t *const *)a;
    const ta_pkg_input_file_t *fb = *(const ta_pkg_input_file_t *const *)b;
    return strcmp(fa->path, fb->path);
}

static uint32_t find_str_idx(const char *const *strs, uint32_t cnt, const char *s) {
    if (!s || !s[0]) return 0;
    for (uint32_t i = 0; i < cnt; ++i) {
        if (strcmp(strs[i], s) == 0) return i;
    }
    return UINT32_MAX;
}

ta_status_t ta_pkg_build(const ta_pkg_build_input_t *in,
                         ta_buf_t *out_tapkg,
                         uint8_t out_revision_hash[TA_HASH_SIZE]) {
    if (!in || !out_tapkg || !in->family || !in->family[0] ||
        !in->name || !in->name[0] || !in->version_tag || !in->version_tag[0]) {
        return TA_ERR_INVALID_ARG;
    }
    if (!pkg_ident_ok(in->family, strlen(in->family)) ||
        !pkg_ident_ok(in->name, strlen(in->name)) ||
        !pkg_version_tag_ok(in->version_tag, strlen(in->version_tag))) {
        return TA_ERR_PKG_FORMAT;
    }
    if ((in->file_count > 0 && !in->files) || (in->dep_count > 0 && !in->deps)) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_tapkg, 0, sizeof(*out_tapkg));

    ta_status_t st = TA_OK;
    const ta_pkg_input_file_t **sorted_files = NULL;
    const char **strs = NULL;
    ta_buf_t man_buf = {0};
    ta_buf_t sig_buf = {0};
    ta_buf_t tar_buf = {0};

    uint32_t max_strs = 4u + in->file_count + in->dep_count * 3u;
    strs = calloc(max_strs, sizeof(const char *));
    if (!strs) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    uint32_t scnt = 0;
    strs[scnt++] = "";
    strs[scnt++] = in->family;
    strs[scnt++] = in->name;
    strs[scnt++] = in->version_tag;

    if (in->file_count > 0) {
        sorted_files = calloc(in->file_count, sizeof(const ta_pkg_input_file_t *));
        if (!sorted_files) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < in->file_count; ++i) {
            if (!in->files[i].path || ta_pkg_classify_path(in->files[i].path) == 0) {
                st = TA_ERR_PKG_FORBIDDEN_FILE; goto fail;
            }
            sorted_files[i] = &in->files[i];
            strs[scnt++] = in->files[i].path;
        }
        qsort(sorted_files, in->file_count, sizeof(const ta_pkg_input_file_t *), cmp_file_ptr);
        for (uint32_t i = 1; i < in->file_count; ++i) {
            if (strcmp(sorted_files[i - 1]->path, sorted_files[i]->path) == 0) {
                st = TA_ERR_UNSORTED_TABLE; goto fail;
            }
        }
    }

    for (uint32_t i = 0; i < in->dep_count; ++i) {
        if (!in->deps[i].family || !in->deps[i].name || !in->deps[i].ref) {
            st = TA_ERR_INVALID_ARG; goto fail;
        }
        if (!pkg_ident_ok(in->deps[i].family, strlen(in->deps[i].family)) ||
            !pkg_ident_ok(in->deps[i].name, strlen(in->deps[i].name)) ||
            !pkg_ref_ok(in->deps[i].ref, strlen(in->deps[i].ref))) {
            st = TA_ERR_PKG_FORMAT; goto fail;
        }
        strs[scnt++] = in->deps[i].family;
        strs[scnt++] = in->deps[i].name;
        strs[scnt++] = in->deps[i].ref;
    }

    qsort(strs, scnt, sizeof(const char *), cmp_cstr_ptr);
    uint32_t w = 1;
    for (uint32_t i = 1; i < scnt; ++i) {
        if (strcmp(strs[i], strs[w - 1]) != 0) strs[w++] = strs[i];
    }
    scnt = w;

    /* Build pkg.manifest ("TAPM") */
    if (!buf_push(&man_buf, TA_MAGIC_PKGMN, 4) ||
        !buf_u16(&man_buf, TA_FORMAT_VERSION_V1) ||
        !buf_u16(&man_buf, 0) ||
        !buf_u32(&man_buf, find_str_idx(strs, scnt, in->family)) ||
        !buf_u32(&man_buf, find_str_idx(strs, scnt, in->name)) ||
        !buf_u32(&man_buf, find_str_idx(strs, scnt, in->version_tag)) ||
        !buf_u32(&man_buf, in->file_count) ||
        !buf_u32(&man_buf, in->dep_count) ||
        !buf_u32(&man_buf, scnt)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    uint8_t z3[3] = {0, 0, 0};
    for (uint32_t i = 0; i < in->file_count; ++i) {
        const ta_pkg_input_file_t *f = sorted_files[i];
        uint8_t fhash[TA_HASH_SIZE];
        ta_sha256(f->data ? f->data : (const uint8_t *)"", f->len, fhash);
        if (!buf_u32(&man_buf, find_str_idx(strs, scnt, f->path)) ||
            !buf_u8(&man_buf, ta_pkg_classify_path(f->path)) ||
            !buf_push(&man_buf, z3, 3) ||
            !buf_u64(&man_buf, (uint64_t)f->len) ||
            !buf_push(&man_buf, fhash, TA_HASH_SIZE)) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    for (uint32_t i = 0; i < in->dep_count; ++i) {
        const ta_pkg_dep_spec_t *d = &in->deps[i];
        if (!buf_u32(&man_buf, find_str_idx(strs, scnt, d->family)) ||
            !buf_u32(&man_buf, find_str_idx(strs, scnt, d->name)) ||
            !buf_u32(&man_buf, find_str_idx(strs, scnt, d->ref)) ||
            !buf_push(&man_buf, d->expected_api, TA_HASH_SIZE) ||
            !buf_u8(&man_buf, d->has_api_hash) ||
            !buf_push(&man_buf, z3, 3)) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    uint32_t off = 0;
    if (!buf_u32(&man_buf, 0)) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    for (uint32_t i = 0; i < scnt; ++i) {
        off += (uint32_t)strlen(strs[i]);
        if (!buf_u32(&man_buf, off)) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    }
    for (uint32_t i = 0; i < scnt; ++i) {
        if (!buf_push(&man_buf, strs[i], strlen(strs[i]))) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
    }

    uint8_t rev_hash[TA_HASH_SIZE];
    compute_pkg_revision_hash(man_buf.data, man_buf.len, rev_hash);

    /* Optionally sign pkg_revision_hash into pkg.sig */
    if (in->sign) {
        ta_sig_entry_t se;
        memset(&se, 0, sizeof(se));
        se.alg = TA_SIG_ALG_ED25519;
        se.role = in->signer_role ? in->signer_role : TA_SIG_ROLE_PUBLISHER;
        ta_ed25519_key_id(in->signer_pk, se.key_id);
        se.timestamp_unix = in->timestamp_unix;
        st = ta_ed25519_sign_artifact(rev_hash, in->signer_pk, in->signer_sk, se.role, se.signature);
        if (st != TA_OK) goto fail;
        st = ta_build_sig_section(rev_hash, &se, 1, &sig_buf);
        if (st != TA_OK) goto fail;
    }

    /* Emit canonical tar: pkg.manifest -> pkg.sig (optional) -> sorted files -> EOF */
    if (!tar_append_file(&tar_buf, "pkg.manifest", 0644u, man_buf.data, man_buf.len)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }
    if (in->sign && !tar_append_file(&tar_buf, "pkg.sig", 0644u, sig_buf.data, sig_buf.len)) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }
    for (uint32_t i = 0; i < in->file_count; ++i) {
        const ta_pkg_input_file_t *f = sorted_files[i];
        uint32_t mode = (ta_pkg_classify_path(f->path) == TA_PKG_ROLE_BIN) ? 0755u : 0644u;
        if (!tar_append_file(&tar_buf, f->path, mode, f->data, f->len)) {
            st = TA_ERR_PKG_FORMAT; goto fail;
        }
    }
    uint8_t eof_blocks[TA_TAR_BLOCK * 2];
    memset(eof_blocks, 0, sizeof(eof_blocks));
    if (!buf_push(&tar_buf, eof_blocks, sizeof(eof_blocks))) {
        st = TA_ERR_OUT_OF_MEMORY; goto fail;
    }

    /* Compress tar with zstd */
    size_t bound = ZSTD_compressBound(tar_buf.len);
    out_tapkg->data = malloc(bound);
    if (!out_tapkg->data) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    size_t zres = ZSTD_compress(out_tapkg->data, bound, tar_buf.data, tar_buf.len, 3);
    if (ZSTD_isError(zres)) {
        st = TA_ERR_PKG_COMPRESS; goto fail;
    }
    out_tapkg->len = zres;
    out_tapkg->cap = bound;

    if (out_revision_hash) memcpy(out_revision_hash, rev_hash, TA_HASH_SIZE);

    free(sorted_files);
    free(strs);
    ta_buf_free(&man_buf);
    ta_buf_free(&sig_buf);
    ta_buf_free(&tar_buf);
    return TA_OK;

fail:
    free(sorted_files);
    free(strs);
    ta_buf_free(&man_buf);
    ta_buf_free(&sig_buf);
    ta_buf_free(&tar_buf);
    ta_buf_free(out_tapkg);
    return st;
}

/* ============================================================================
 * Streaming .tapkg Verifier (zstd stream -> canonical tar -> manifest & sig)
 * ============================================================================ */

void ta_pkg_verify_result_free(ta_pkg_verify_result_t *res) {
    if (!res) return;
    ta_pkg_manifest_view_free(&res->manifest);
    free(res->manifest_raw);
    ta_sig_view_free(&res->sig);
    memset(res, 0, sizeof(*res));
}

static ta_status_t zstd_decompress_stream(const uint8_t *in, size_t in_len,
                                          ta_buf_t *out) {
    memset(out, 0, sizeof(*out));
    ZSTD_DStream *ds = ZSTD_createDStream();
    if (!ds) return TA_ERR_PKG_COMPRESS;

    size_t init_r = ZSTD_initDStream(ds);
    if (ZSTD_isError(init_r)) {
        ZSTD_freeDStream(ds);
        return TA_ERR_PKG_COMPRESS;
    }

    ZSTD_inBuffer zin = { in, in_len, 0 };
    uint8_t chunk[32768];
    ta_status_t st = TA_OK;
    size_t last_ret = 1;

    if (in_len == 0) {
        ZSTD_freeDStream(ds);
        return TA_ERR_TRUNCATED;
    }

    while (zin.pos < zin.size || last_ret != 0) {
        ZSTD_outBuffer zout = { chunk, sizeof(chunk), 0 };
        size_t prev_in = zin.pos;
        size_t ret = ZSTD_decompressStream(ds, &zout, &zin);
        if (ZSTD_isError(ret)) {
            st = TA_ERR_PKG_COMPRESS;
            break;
        }
        last_ret = ret;
        if (out->len + zout.pos > TA_PKG_MAX_DECOMPRESSED) {
            st = TA_ERR_PKG_FORMAT;
            break;
        }
        if (zout.pos > 0 && !buf_push(out, chunk, zout.pos)) {
            st = TA_ERR_OUT_OF_MEMORY;
            break;
        }
        if (ret == 0) {
            if (zin.pos < zin.size) {
                /* Reject trailing garbage after zstd frame */
                st = TA_ERR_TRAILING_BYTES;
            }
            break;
        }
        if (zin.pos == zin.size && zout.pos == 0 && zin.pos == prev_in) {
            /* Input exhausted before zstd frame completed */
            st = TA_ERR_TRUNCATED;
            break;
        }
    }
    if (st == TA_OK && last_ret != 0) {
        st = TA_ERR_TRUNCATED;
    }

    ZSTD_freeDStream(ds);
    if (st != TA_OK) ta_buf_free(out);
    return st;
}

ta_status_t ta_pkg_verify_bytes(const uint8_t *bytes, size_t len,
                                const ta_pkg_verify_opts_t *opts,
                                ta_pkg_verify_result_t *out_res) {
    if (!bytes || !out_res) return TA_ERR_INVALID_ARG;
    memset(out_res, 0, sizeof(*out_res));

    if (ta_crypto_init() != TA_OK) return TA_ERR_CRYPTO_INIT;

    ta_buf_t tar = {0};
    ta_status_t st = zstd_decompress_stream(bytes, len, &tar);
    if (st != TA_OK) return st;

    if (tar.len < TA_TAR_BLOCK || (tar.len % TA_TAR_BLOCK) != 0) {
        st = TA_ERR_PKG_FORMAT;
        goto fail;
    }

    size_t pos = 0;
    uint32_t file_idx = 0;
    bool got_manifest = false;
    bool checked_trust = false;
    bool saw_eof = false;

    while (pos + TA_TAR_BLOCK <= tar.len) {
        const uint8_t *hdr = tar.data + pos;
        if (tar_is_zero_block(hdr)) {
            /* Reject any non-zero trailing data smuggled after the first EOF block */
            for (size_t zpos = pos + TA_TAR_BLOCK; zpos < tar.len; zpos += TA_TAR_BLOCK) {
                if (!tar_is_zero_block(tar.data + zpos)) {
                    st = TA_ERR_TRAILING_BYTES;
                    goto fail;
                }
            }
            saw_eof = true;
            break;
        }

        char entry_path[260];
        uint64_t entry_sz = 0;
        st = tar_parse_header(hdr, entry_path, &entry_sz);
        if (st != TA_OK) goto fail;
        pos += TA_TAR_BLOCK;

        uint64_t padded_sz = ((entry_sz + TA_TAR_BLOCK - 1u) / TA_TAR_BLOCK) * TA_TAR_BLOCK;
        if (padded_sz > tar.len - pos) {
            st = TA_ERR_TRUNCATED;
            goto fail;
        }
        const uint8_t *fdata = tar.data + pos;
        pos += (size_t)padded_sz;

        /* Entry #0 MUST be pkg.manifest */
        if (!got_manifest) {
            if (strcmp(entry_path, "pkg.manifest") != 0) {
                st = TA_ERR_PKG_FORMAT; goto fail;
            }
            out_res->manifest_raw = malloc(entry_sz ? (size_t)entry_sz : 1u);
            if (!out_res->manifest_raw) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
            if (entry_sz > 0) memcpy(out_res->manifest_raw, fdata, (size_t)entry_sz);
            st = ta_parse_pkg_manifest(out_res->manifest_raw, (size_t)entry_sz, &out_res->manifest);
            if (st != TA_OK) goto fail;
            memcpy(out_res->revision_hash, out_res->manifest.revision_hash, TA_HASH_SIZE);
            got_manifest = true;
            continue;
        }

        /* Optional Entry #1: pkg.sig */
        if (!out_res->has_sig && file_idx == 0 && strcmp(entry_path, "pkg.sig") == 0) {
            st = ta_parse_sig_section(fdata, (size_t)entry_sz, &out_res->sig);
            if (st != TA_OK) goto fail;
            out_res->has_sig = true;
            continue;
        }

        /* Verify trust/signature BEFORE accepting payload entries */
        if (!checked_trust) {
            checked_trust = true;
            if (opts && (opts->required_pubkey || opts->trust_store)) {
                if (!out_res->has_sig) { st = TA_ERR_SIG_NOT_FOUND; goto fail; }
            }
            if (opts && opts->required_pubkey) {
                uint8_t wanted_kid[TA_HASH_SIZE];
                ta_ed25519_key_id(opts->required_pubkey, wanted_kid);
                bool matched = false, ok = false;
                for (uint16_t i = 0; i < out_res->sig.header.sig_count; ++i) {
                    const ta_sig_entry_t *se = &out_res->sig.entries[i];
                    if (memcmp(se->key_id, wanted_kid, TA_HASH_SIZE) != 0) continue;
                    if (opts->required_role != 0 && se->role != opts->required_role) continue;
                    matched = true;
                    if (ta_ed25519_verify_artifact(out_res->revision_hash, opts->required_pubkey,
                                                   se->role, se->signature) == TA_OK) {
                        ok = true;
                        break;
                    }
                }
                if (!matched) { st = TA_ERR_SIG_NOT_FOUND; goto fail; }
                if (!ok) { st = TA_ERR_SIG_INVALID; goto fail; }
                out_res->sig_verified = true;
            }
            if (opts && opts->trust_store) {
                ta_str_slice_t fam_s, nam_s;
                ta_strpool_get(&out_res->manifest.strings, out_res->manifest.header.family_str, &fam_s);
                ta_strpool_get(&out_res->manifest.strings, out_res->manifest.header.name_str, &nam_s);
                char subj[512];
                int n = snprintf(subj, sizeof(subj), "%.*s/%.*s",
                                 (int)fam_s.len, fam_s.ptr, (int)nam_s.len, nam_s.ptr);
                if (n < 0 || (size_t)n >= sizeof(subj)) { st = TA_ERR_INVALID_INDEX; goto fail; }
                st = ta_trust_store_verify_sig(opts->trust_store, subj,
                                               out_res->revision_hash, &out_res->sig,
                                               opts->required_role, opts->now_unix);
                if (st != TA_OK) goto fail;
                out_res->sig_verified = true;
            }
        }

        /* Payload entry must strictly match manifest.files[file_idx] */
        if (ta_pkg_classify_path(entry_path) == 0) {
            st = TA_ERR_PKG_FORBIDDEN_FILE; goto fail;
        }
        if (file_idx >= out_res->manifest.header.file_count) {
            st = TA_ERR_PKG_FORMAT; goto fail;
        }
        const ta_pkg_file_entry_t *fe = &out_res->manifest.files[file_idx];
        ta_str_slice_t exp_path;
        ta_strpool_get(&out_res->manifest.strings, fe->path_str, &exp_path);
        if (strlen(entry_path) != exp_path.len ||
            memcmp(entry_path, exp_path.ptr, exp_path.len) != 0) {
            st = TA_ERR_PKG_FORMAT; goto fail;
        }
        if (entry_sz != fe->size) {
            st = TA_ERR_HASH_MISMATCH; goto fail;
        }
        uint8_t actual_hash[TA_HASH_SIZE];
        ta_sha256(fdata, (size_t)entry_sz, actual_hash);
        if (memcmp(actual_hash, fe->sha256, TA_HASH_SIZE) != 0) {
            st = TA_ERR_HASH_MISMATCH; goto fail;
        }
        file_idx++;
    }

    if (!got_manifest || !saw_eof || file_idx != out_res->manifest.header.file_count) {
        st = TA_ERR_PKG_FORMAT;
        goto fail;
    }

    /* Handle 0-file packages where trust check hasn't run inside loop */
    if (!checked_trust && opts && (opts->required_pubkey || opts->trust_store)) {
        if (!out_res->has_sig) { st = TA_ERR_SIG_NOT_FOUND; goto fail; }
        if (opts->required_pubkey) {
            uint8_t wanted_kid[TA_HASH_SIZE];
            ta_ed25519_key_id(opts->required_pubkey, wanted_kid);
            bool matched = false, ok = false;
            for (uint16_t i = 0; i < out_res->sig.header.sig_count; ++i) {
                const ta_sig_entry_t *se = &out_res->sig.entries[i];
                if (memcmp(se->key_id, wanted_kid, TA_HASH_SIZE) != 0) continue;
                if (opts->required_role != 0 && se->role != opts->required_role) continue;
                matched = true;
                if (ta_ed25519_verify_artifact(out_res->revision_hash, opts->required_pubkey,
                                               se->role, se->signature) == TA_OK) {
                    ok = true; break;
                }
            }
            if (!matched) { st = TA_ERR_SIG_NOT_FOUND; goto fail; }
            if (!ok) { st = TA_ERR_SIG_INVALID; goto fail; }
            out_res->sig_verified = true;
        }
        if (opts->trust_store) {
            ta_str_slice_t fam_s, nam_s;
            ta_strpool_get(&out_res->manifest.strings, out_res->manifest.header.family_str, &fam_s);
            ta_strpool_get(&out_res->manifest.strings, out_res->manifest.header.name_str, &nam_s);
            char subj[512];
            int n = snprintf(subj, sizeof(subj), "%.*s/%.*s",
                             (int)fam_s.len, fam_s.ptr, (int)nam_s.len, nam_s.ptr);
            if (n < 0 || (size_t)n >= sizeof(subj)) { st = TA_ERR_INVALID_INDEX; goto fail; }
            st = ta_trust_store_verify_sig(opts->trust_store, subj,
                                           out_res->revision_hash, &out_res->sig,
                                           opts->required_role, opts->now_unix);
            if (st != TA_OK) goto fail;
            out_res->sig_verified = true;
        }
    }

    ta_buf_free(&tar);
    return TA_OK;

fail:
    ta_buf_free(&tar);
    ta_pkg_verify_result_free(out_res);
    return st;
}
