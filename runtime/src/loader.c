/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#define _GNU_SOURCE

#include "loader_internal.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/format.h"

#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

typedef uint32_t (*ta_lifecycle_fn_t)(void);

typedef enum {
    TA_LIB_PREPARED,
    TA_LIB_ACTIVATING,
    TA_LIB_ACTIVE,
    TA_LIB_FAILED,
    TA_LIB_CLOSING
} ta_lib_state_t;

typedef struct embedded_export_rec_s {
    uint32_t         export_idx;
    uint8_t         *raw_copy;
    const void     **functions;
    ta_export_view_t view;
} embedded_export_rec_t;

struct ta_lib_handle_s {
    ta_lib_state_t          state;
    void                  *map_base;
    size_t                 map_span;
    uintptr_t              load_bias;
    char                  *library_id;
    bool                   publisher_verified;
    uint32_t               import_count;
    uint8_t               *manifest_raw;
    ta_manifest_view_t     manifest;
    ta_bindings_view_t     bindings;
    embedded_export_rec_t *embedded_exports;
    uint32_t               embedded_export_count;
    uint8_t                payload_hash[TA_HASH_SIZE];
};

typedef struct ta_rt_view_u8_s {
    const uint8_t *ptr;
    uint64_t       len;
} ta_rt_view_u8_t;

static ta_rt_view_u8_t ta_rt_error_str_cb(void *reg_ptr, uint32_t err_id) {
    ta_rt_view_u8_t v = { NULL, 0 };
    if (!reg_ptr || err_id == 0) return v;
    const char *s = ta_error_lookup_path((ta_error_registry_t *)reg_ptr, err_id);
    if (!s) return v;
    v.ptr = (const uint8_t *)s;
    v.len = (uint64_t)strlen(s);
    return v;
}

static ta_rt_view_u8_t ta_rt_error_owner_cb(void *reg_ptr, uint32_t err_id) {
    ta_rt_view_u8_t v = { NULL, 0 };
    if (!reg_ptr || err_id == 0) return v;
    const char *s = ta_error_lookup_owner((ta_error_registry_t *)reg_ptr, err_id);
    if (!s) return v;
    v.ptr = (const uint8_t *)s;
    v.len = (uint64_t)strlen(s);
    return v;
}

static ta_rt_view_u8_t ta_rt_error_module_cb(void *reg_ptr, uint32_t err_id) {
    ta_rt_view_u8_t v = { NULL, 0 };
    if (!reg_ptr || err_id == 0) return v;
    const char *s = ta_error_lookup_module((ta_error_registry_t *)reg_ptr, err_id);
    if (!s) return v;
    v.ptr = (const uint8_t *)s;
    v.len = (uint64_t)strlen(s);
    return v;
}

static size_t page_align_down(size_t v, size_t pg) {
    return v & ~(pg - 1u);
}

/* A RELRO slot section occupies whole pages of its own, so sealing it never touches other data. */
static bool relro_isolated(const Elf64_Shdr *sh, size_t pg) {
    return sh->sh_size != 0 && (sh->sh_addr % pg) == 0 && (sh->sh_size % pg) == 0;
}

static bool page_align_up_checked(uint64_t v, size_t pg, uint64_t *out) {
    if (v > UINT64_MAX - (uint64_t)(pg - 1u)) return false;
    *out = (v + (uint64_t)(pg - 1u)) & ~((uint64_t)(pg - 1u));
    return true;
}

#define TA_LOADER_MAX_MMAP_SPAN (512ULL * 1024ULL * 1024ULL)

static bool vaddr_in_segment(uint64_t va, uint64_t sz,
                             const Elf64_Phdr *loads, uint32_t load_cnt,
                             Elf64_Word required_flags) {
    if (sz > UINT64_MAX - va) return false;
    uint64_t end = va + sz;
    for (uint32_t i = 0; i < load_cnt; ++i) {
        if ((loads[i].p_flags & required_flags) != required_flags) continue;
        if (loads[i].p_memsz > UINT64_MAX - loads[i].p_vaddr) continue;
        uint64_t seg_end = loads[i].p_vaddr + loads[i].p_memsz;
        if (va >= loads[i].p_vaddr && end <= seg_end) {
            return true;
        }
    }
    return false;
}

static bool find_section(const uint8_t *bytes, const Elf64_Ehdr *ehdr,
                         const char *shstrtab, const char *wanted_name,
                         Elf64_Shdr *out_shdr) {
    for (uint16_t i = 1; i < ehdr->e_shnum; ++i) {
        Elf64_Shdr sh;
        memcpy(&sh, bytes + ehdr->e_shoff + (size_t)i * sizeof(Elf64_Shdr), sizeof(sh));
        const char *sname = shstrtab + sh.sh_name;
        if (strcmp(sname, wanted_name) == 0) {
            *out_shdr = sh;
            return true;
        }
    }
    return false;
}

static void handle_destroy_internal(ta_lib_handle_t *h) {
    if (!h) return;
    if (h->embedded_exports) {
        for (uint32_t i = 0; i < h->embedded_export_count; ++i) {
            ta_export_view_free(&h->embedded_exports[i].view);
            free(h->embedded_exports[i].functions);
            free(h->embedded_exports[i].raw_copy);
        }
        free(h->embedded_exports);
    }
    ta_bindings_view_free(&h->bindings);
    ta_manifest_view_free(&h->manifest);
    free(h->library_id);
    free(h->manifest_raw);
    if (h->map_base && h->map_span > 0) {
        munmap(h->map_base, h->map_span);
    }
    free(h);
}

static ta_status_t bind_imports(const ta_imports_view_t *imports, uint64_t *slots,
                                size_t slot_count, const ta_lib_read_opts_t *opts) {
    for (uint32_t li = 0; li < imports->header.lib_count; ++li) {
        const ta_import_lib_t *lb = &imports->libs[li];
        ta_str_slice_t alias_s, block_s;
        if (!ta_strpool_get(&imports->strings, lb->alias_str, &alias_s) ||
            !ta_strpool_get(&imports->strings, lb->block_str, &block_s)) {
            return TA_ERR_INVALID_INDEX;
        }

        const ta_import_provider_t *prov = NULL;
        if (opts && opts->providers) {
            for (uint32_t pi = 0; pi < opts->provider_count; ++pi) {
                const ta_import_provider_t *cand = &opts->providers[pi];
                if (!cand->alias || !cand->block || !cand->api_hash) continue;
                if (strlen(cand->alias) == alias_s.len &&
                    memcmp(cand->alias, alias_s.ptr, alias_s.len) == 0 &&
                    strlen(cand->block) == block_s.len &&
                    memcmp(cand->block, block_s.ptr, block_s.len) == 0) {
                    prov = cand;
                    break;
                }
            }
        }
        if (!prov) {
            return TA_ERR_UNRESOLVED_IMPORT;
        }
        if (memcmp(prov->api_hash, lb->expected_api_hash, TA_HASH_SIZE) != 0) {
            return TA_ERR_HASH_MISMATCH;
        }

        /* Enforce declared import security policy */
        if (lb->policy_kind == TA_POLICY_PUBLISHER_ONLY) {
            if (!prov->publisher_verified) {
                return TA_ERR_TRUST_UNAUTHORIZED;
            }
            if (lb->required_lib_id != 0) {
                ta_str_slice_t req_id;
                if (!ta_strpool_get(&imports->strings, lb->required_lib_id, &req_id)) {
                    return TA_ERR_INVALID_INDEX;
                }
                if (!prov->library_id ||
                    strlen(prov->library_id) != req_id.len ||
                    memcmp(prov->library_id, req_id.ptr, req_id.len) != 0) {
                    return TA_ERR_TRUST_UNAUTHORIZED;
                }
            }
        } else if (lb->policy_kind == TA_POLICY_EXACT_PAYLOAD_HASH) {
            if (!prov->payload_hash) {
                return TA_ERR_HASH_MISMATCH;
            }
            bool matched_exact = false;
            for (uint32_t hi = 0; hi < lb->exact_hash_cnt; ++hi) {
                const uint8_t *eh = imports->exact_hashes +
                                    (size_t)(lb->exact_hash_off + hi) * TA_HASH_SIZE;
                if (memcmp(prov->payload_hash, eh, TA_HASH_SIZE) == 0) {
                    matched_exact = true;
                    break;
                }
            }
            if (!matched_exact) {
                return TA_ERR_HASH_MISMATCH;
            }
        }

        for (uint32_t si = 0; si < lb->sym_cnt; ++si) {
            const ta_import_sym_t *sym = &imports->syms[lb->sym_off + si];
            if (!slots ||
                sym->slot_idx >= slot_count ||
                sym->fn_idx >= prov->fn_count ||
                !prov->fn_ptrs || !prov->fn_ptrs[sym->fn_idx]) {
                return TA_ERR_UNRESOLVED_IMPORT;
            }
            slots[sym->slot_idx] = (uint64_t)(uintptr_t)prov->fn_ptrs[sym->fn_idx];
        }
    }
    return TA_OK;
}

static ta_status_t bind_errors(const ta_lib_handle_t *h, const ta_errors_view_t *errors,
                               const ta_imports_view_t *imports, uint32_t *eslots,
                               size_t slot_count, const ta_lib_read_opts_t *opts) {
    ta_status_t st;
    for (uint32_t i = 0; i < errors->header.entry_count; ++i) {
        const ta_error_key_entry_t *e = &errors->entries[i];
        if (e->slot_idx >= slot_count) {
            return TA_ERR_INVALID_INDEX;
        }
        ta_str_slice_t path_s;
        if (!ta_strpool_get(&errors->strings, e->path_str, &path_s)) {
            return TA_ERR_INVALID_INDEX;
        }
        ta_str_slice_t mod_s = { "", 0 };
        if (e->module_str != 0 && !ta_strpool_get(&errors->strings, e->module_str, &mod_s)) {
            return TA_ERR_INVALID_INDEX;
        }

        char key_buf[512];
        if (e->kind == TA_ERR_OWN_EXPORT) {
            if (!h) return TA_ERR_INVALID_KIND;
            if (e->owner_idx >= h->manifest.header.export_count) {
                return TA_ERR_INVALID_INDEX;
            }
            const ta_export_entry_t *ex = &h->manifest.exports[e->owner_idx];
            ta_str_slice_t blk_s;
            if (!ta_strpool_get(&h->manifest.strings, ex->name_str, &blk_s)) {
                return TA_ERR_INVALID_INDEX;
            }
            st = ta_error_format_public_key(blk_s.ptr, blk_s.len,
                                            ex->exec_api_hash,
                                            path_s.ptr, path_s.len,
                                            key_buf, sizeof(key_buf));
            if (st != TA_OK) return st;
        } else if (e->kind == TA_ERR_IMPORTED_API) {
            if (!imports || e->owner_idx >= imports->header.lib_count) {
                return TA_ERR_INVALID_INDEX;
            }
            const ta_import_lib_t *lb = &imports->libs[e->owner_idx];
            ta_str_slice_t blk_s;
            if (!ta_strpool_get(&imports->strings, lb->block_str, &blk_s)) {
                return TA_ERR_INVALID_INDEX;
            }
            st = ta_error_format_public_key(blk_s.ptr, blk_s.len,
                                            lb->expected_api_hash,
                                            path_s.ptr, path_s.len,
                                            key_buf, sizeof(key_buf));
            if (st != TA_OK) return st;
        } else { /* TA_ERR_INTERNAL_FILE */
            if (!h || e->kind != TA_ERR_INTERNAL_FILE) return TA_ERR_INVALID_KIND;
            /* Errors of different modules of one image differ: the module is in the key. */
            char scoped[512];
            const char *kp = path_s.ptr;
            size_t kl = path_s.len;
            if (mod_s.len != 0) {
                int n = snprintf(scoped, sizeof(scoped), "%.*s %.*s", (int)mod_s.len, mod_s.ptr,
                                 (int)path_s.len, path_s.ptr);
                if (n < 0 || (size_t)n >= sizeof(scoped)) { return TA_ERR_TRUNCATED; }
                kp = scoped;
                kl = (size_t)n;
            }
            st = ta_error_format_internal_key(h->payload_hash,
                                              kp, kl,
                                              key_buf, sizeof(key_buf));
            if (st != TA_OK) return st;
        }

        // An imported key normally already belongs to the prepared provider.
        ta_str_slice_t owner_s = { "", 0 };
        if (e->kind == TA_ERR_IMPORTED_API) {
            const ta_import_lib_t *lb = &imports->libs[e->owner_idx];
            if (lb->required_lib_id && !ta_strpool_get(&imports->strings, lb->required_lib_id, &owner_s))
                return TA_ERR_INVALID_INDEX;
        } else if (h) {
            ta_strpool_get(&h->manifest.strings, h->manifest.header.library_id_str, &owner_s);
        }
        if (!mod_s.len) mod_s = owner_s;

        uint32_t err_id = 0;
        st = ta_error_intern_origin(opts->error_registry, key_buf,
                                    owner_s.ptr, owner_s.len, mod_s.ptr, mod_s.len,
                                    path_s.ptr, path_s.len, &err_id);
        if (st != TA_OK) return st;
        eslots[e->slot_idx] = err_id;
    }
    return TA_OK;
}

static void bind_hooks(uint8_t *base_p, size_t size, const ta_lib_read_opts_t *opts) {
    for (size_t off = 0; size - off >= 24u;) {
        uint64_t *hooks = (uint64_t *)(base_p + off);
        const bool extended = hooks[0] == 4;
        if (extended && size - off < 32u) return;
        if (extended) hooks[3] = (uint64_t)(uintptr_t)&ta_rt_error_module_cb;
        off += extended ? 32u : 24u;
        hooks[0] = (opts && opts->error_registry) ? (uint64_t)(uintptr_t)opts->error_registry : 0u;
        hooks[1] = (uint64_t)(uintptr_t)&ta_rt_error_str_cb;
        hooks[2] = (uint64_t)(uintptr_t)&ta_rt_error_owner_cb;
    }
}

/* The compiler runtime checks usable AVX state as well as CPUID. Unknown
 * requirements fail closed. Feature names are length-delimited pool slices. */
static bool cpu_supports(const char *name, size_t len) {
#if defined(__x86_64__)
#define FEATURE(f) if (len == sizeof(f) - 1 && !memcmp(name, f, len)) return __builtin_cpu_supports(f) != 0
    FEATURE("sse2");
    FEATURE("sse3");
    FEATURE("ssse3");
    FEATURE("sse4.1");
    FEATURE("sse4.2");
    FEATURE("popcnt");
    FEATURE("aes");
    FEATURE("pclmul");
    FEATURE("bmi");
    FEATURE("bmi2");
    FEATURE("avx");
    FEATURE("avx2");
    FEATURE("fma");
    FEATURE("avx512f");
    FEATURE("avx512bw");
    FEATURE("avx512dq");
    FEATURE("avx512vl");
#undef FEATURE
#else
    (void)name;
    (void)len;
#endif
    return false;
}

static bool compatible_cpu(const ta_manifest_view_t *manifest) {
    if (!manifest->header.cpu_features_str) return true;
    ta_str_slice_t list;
    if (!ta_strpool_get(&manifest->strings, manifest->header.cpu_features_str, &list)) return false;
    size_t start = 0;
    for (size_t i = 0; i <= list.len; ++i) {
        if (i == list.len || list.ptr[i] == ',') {
            if (!cpu_supports(list.ptr + start, i - start)) return false;
            start = i + 1;
        }
    }
    return true;
}

ta_status_t ta_lib_prepare(const uint8_t *bytes, size_t len,
                           const ta_lib_read_opts_t *opts, ta_lib_handle_t **out_handle) {
    if (!out_handle) return TA_ERR_INVALID_ARG;
    *out_handle = NULL;
    if (!bytes) return TA_ERR_INVALID_ARG;

    /* Steps 1-4: Pure-data container, hash, signature & embedded export verification */
    ta_elf_verify_result_t vres;
    ta_status_t st = ta_verify_tadyn_bytes(bytes, len,
                                           opts ? opts->verify_opts : NULL,
                                           &vres);
    if (st != TA_OK) {
        return st;
    }

    Elf64_Ehdr ehdr;
    memcpy(&ehdr, bytes, sizeof(ehdr));

    Elf64_Shdr shstr_hdr;
    memcpy(&shstr_hdr,
           bytes + ehdr.e_shoff + (size_t)ehdr.e_shstrndx * sizeof(Elf64_Shdr),
           sizeof(shstr_hdr));
    const char *shstrtab = (const char *)(bytes + shstr_hdr.sh_offset);

    long pg_l = sysconf(_SC_PAGESIZE);
    size_t pg = (pg_l > 0) ? (size_t)pg_l : 4096u;

    Elf64_Phdr *loads = NULL;
    uint32_t load_cnt = 0;
    ta_imports_view_t imports;
    memset(&imports, 0, sizeof(imports));
    bool has_imports = false;
    ta_errors_view_t errors;
    memset(&errors, 0, sizeof(errors));
    bool has_errors = false;

    ta_lib_handle_t *h = calloc(1, sizeof(*h));
    if (!h) {
        st = TA_ERR_OUT_OF_MEMORY;
        goto fail;
    }
    memcpy(h->payload_hash, vres.payload_hash, TA_HASH_SIZE);

    /* Keep owned copy of .ta.manifest so handle does not borrow caller's bytes */
    Elf64_Shdr man_shdr;
    if (!find_section(bytes, &ehdr, shstrtab, TA_SEC_MANIFEST, &man_shdr)) {
        st = TA_ERR_MISSING_REQUIRED_SECTION;
        goto fail;
    }
    h->manifest_raw = malloc((size_t)man_shdr.sh_size);
    if (!h->manifest_raw) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    memcpy(h->manifest_raw, bytes + man_shdr.sh_offset, (size_t)man_shdr.sh_size);
    st = ta_parse_manifest(h->manifest_raw, (size_t)man_shdr.sh_size, &h->manifest);
    if (st != TA_OK) goto fail;

    /* Step 3 (host compatibility): native loader requires host triplet match */
    if (strcmp(h->manifest.header.target_triplet, TA_TRIPLET_LINUX_X86_64_V1) != 0 ||
        !compatible_cpu(&h->manifest)) {
        st = TA_ERR_BAD_TARGET;
        goto fail;
    }

    ta_str_slice_t id;
    if (!ta_strpool_get(&h->manifest.strings, h->manifest.header.library_id_str, &id)) {
        st = TA_ERR_INVALID_INDEX; goto fail;
    }
    h->library_id = strndup(id.ptr, id.len);
    if (!h->library_id) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    h->publisher_verified = vres.sig_verified && opts && opts->verify_opts &&
                            opts->verify_opts->required_role == TA_SIG_ROLE_PUBLISHER;

    /* Parse .ta.bindings */
    Elf64_Shdr bind_shdr;
    if (!find_section(bytes, &ehdr, shstrtab, TA_SEC_BINDINGS, &bind_shdr)) {
        st = TA_ERR_MISSING_REQUIRED_SECTION;
        goto fail;
    }
    st = ta_parse_bindings(bytes + bind_shdr.sh_offset, (size_t)bind_shdr.sh_size, &h->bindings);
    if (st != TA_OK) goto fail;

    /* Copy & parse embedded exports for name lookup */
    if (h->manifest.header.export_count > 0) {
        h->embedded_exports = calloc(h->manifest.header.export_count, sizeof(embedded_export_rec_t));
        if (!h->embedded_exports) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        for (uint32_t i = 0; i < h->manifest.header.export_count; ++i) {
            const ta_export_entry_t *e = &h->manifest.exports[i];
            if (!e->is_embedded) continue;
            ta_str_slice_t sec_s;
            if (!ta_strpool_get(&h->manifest.strings, e->section_name_str, &sec_s)) {
                st = TA_ERR_INVALID_INDEX; goto fail;
            }
            char sec_name[256];
            if (sec_s.len >= sizeof(sec_name)) { st = TA_ERR_INVALID_INDEX; goto fail; }
            memcpy(sec_name, sec_s.ptr, sec_s.len);
            sec_name[sec_s.len] = '\0';

            Elf64_Shdr eshdr;
            if (!find_section(bytes, &ehdr, shstrtab, sec_name, &eshdr)) {
                st = TA_ERR_MISSING_REQUIRED_SECTION; goto fail;
            }
            embedded_export_rec_t *rec = &h->embedded_exports[h->embedded_export_count];
            rec->export_idx = i;
            rec->raw_copy = malloc((size_t)eshdr.sh_size);
            if (!rec->raw_copy) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
            memcpy(rec->raw_copy, bytes + eshdr.sh_offset, (size_t)eshdr.sh_size);
            st = ta_parse_export_block(rec->raw_copy, (size_t)eshdr.sh_size, &rec->view);
            if (st != TA_OK) {
                free(rec->raw_copy);
                rec->raw_copy = NULL;
                goto fail;
            }
            h->embedded_export_count++;
        }
    }

    /* Collect PT_LOAD segments and compute address span */
    loads = calloc(ehdr.e_phnum ? ehdr.e_phnum : 1u, sizeof(Elf64_Phdr));
    if (!loads) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }

    uint64_t min_va = UINT64_MAX;
    uint64_t max_va = 0;
    for (uint16_t i = 0; i < ehdr.e_phnum; ++i) {
        Elf64_Phdr ph;
        memcpy(&ph, bytes + ehdr.e_phoff + (size_t)i * sizeof(Elf64_Phdr), sizeof(ph));
        if (ph.p_type != PT_LOAD || ph.p_memsz == 0) continue;
        if (ph.p_memsz > UINT64_MAX - ph.p_vaddr) {
            st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
        }
        uint64_t s_lo = page_align_down((size_t)ph.p_vaddr, pg);
        uint64_t s_hi = 0;
        if (!page_align_up_checked(ph.p_vaddr + ph.p_memsz, pg, &s_hi)) {
            st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
        }
        /* Reject page-sharing between segments with conflicting W/X protections */
        for (uint32_t j = 0; j < load_cnt; ++j) {
            if (((loads[j].p_flags ^ ph.p_flags) & (PF_W | PF_X)) == 0) continue;
            uint64_t j_lo = page_align_down((size_t)loads[j].p_vaddr, pg);
            uint64_t j_hi = 0;
            if (!page_align_up_checked(loads[j].p_vaddr + loads[j].p_memsz, pg, &j_hi)) {
                st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
            }
            if (j_lo < s_hi && s_lo < j_hi) {
                st = TA_ERR_ELF_WX_SEGMENT; goto fail;
            }
        }
        loads[load_cnt++] = ph;
        if (s_lo < min_va) min_va = s_lo;
        if (s_hi > max_va) max_va = s_hi;
    }
    if (load_cnt == 0 || max_va <= min_va || (max_va - min_va) > TA_LOADER_MAX_MMAP_SPAN) {
        st = TA_ERR_ELF_FORMAT;
        goto fail;
    }

    /* Verify all executable entry RVAs lie strictly inside PF_X PT_LOAD segments */
    if ((h->manifest.header.flags & TA_MANIFEST_FLAG_HAS_INIT) &&
        !vaddr_in_segment(h->manifest.header.init_rva, 1, loads, load_cnt, PF_X)) {
        st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
    }
    if ((h->manifest.header.flags & TA_MANIFEST_FLAG_HAS_FINI) &&
        !vaddr_in_segment(h->manifest.header.fini_rva, 1, loads, load_cnt, PF_X)) {
        st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
    }
    for (uint32_t i = 0; i < h->bindings.header.fn_bind_count; ++i) {
        const ta_fn_binding_t *fb = &h->bindings.fn_bindings[i];
        if (fb->export_idx >= h->manifest.header.export_count ||
            !vaddr_in_segment(fb->code_rva, 1, loads, load_cnt, PF_X)) {
            st = TA_ERR_INVALID_INDEX; goto fail;
        }
    }

    /* Step 5: Map contiguous virtual span and copy PT_LOAD segments (strict W^X) */
    size_t span = (size_t)(max_va - min_va);
    void *base = mmap(NULL, span, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        st = TA_ERR_MAP_FAILED;
        goto fail;
    }
    h->map_base = base;
    h->map_span = span;
    h->load_bias = (uintptr_t)base - (uintptr_t)min_va;

    for (uint32_t i = 0; i < load_cnt; ++i) {
        const Elf64_Phdr *ph = &loads[i];
        size_t seg_lo = page_align_down((size_t)ph->p_vaddr, pg);
        uint64_t seg_hi_u64 = 0;
        if (!page_align_up_checked(ph->p_vaddr + ph->p_memsz, pg, &seg_hi_u64)) {
            st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
        }
        size_t seg_hi = (size_t)seg_hi_u64;
        void *seg_ptr = (void *)(h->load_bias + seg_lo);
        size_t seg_len = seg_hi - seg_lo;

        if (mprotect(seg_ptr, seg_len, PROT_READ | PROT_WRITE) != 0) {
            st = TA_ERR_MAP_FAILED; goto fail;
        }
        if (ph->p_filesz > 0) {
            memcpy((void *)(h->load_bias + (uintptr_t)ph->p_vaddr),
                   bytes + ph->p_offset, (size_t)ph->p_filesz);
        }

        /* Lock RX and RO segments immediately; RW segments stay RW for relocs/slots */
        if ((ph->p_flags & PF_X) != 0) {
            int prot = ((ph->p_flags & PF_R) ? PROT_READ : 0) | PROT_EXEC;
            if (mprotect(seg_ptr, seg_len, prot) != 0) {
                st = TA_ERR_MAP_FAILED; goto fail;
            }
        } else if ((ph->p_flags & PF_W) == 0) {
            int prot = (ph->p_flags & PF_R) ? PROT_READ : PROT_NONE;
            if (mprotect(seg_ptr, seg_len, prot) != 0) {
                st = TA_ERR_MAP_FAILED; goto fail;
            }
        }
    }

    /* Step 6a: Apply allowed PIC relocations (R_X86_64_RELATIVE only, strictly in RW segments) */
    for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
        Elf64_Shdr sh;
        memcpy(&sh, bytes + ehdr.e_shoff + (size_t)i * sizeof(Elf64_Shdr), sizeof(sh));
        if (sh.sh_type != SHT_RELA && sh.sh_type != SHT_REL) continue;
        if ((sh.sh_flags & SHF_ALLOC) == 0) continue;

        if (sh.sh_type == SHT_REL) {
            st = TA_ERR_UNSUPPORTED_RELOC; goto fail;
        }
        size_t rcnt = (size_t)(sh.sh_size / sizeof(Elf64_Rela));
        for (size_t r = 0; r < rcnt; ++r) {
            Elf64_Rela rela;
            memcpy(&rela, bytes + sh.sh_offset + r * sizeof(Elf64_Rela), sizeof(rela));
            uint32_t rtype = (uint32_t)ELF64_R_TYPE(rela.r_info);
            if (rtype == R_X86_64_NONE) continue;
            if (rtype != R_X86_64_RELATIVE) {
                st = TA_ERR_UNSUPPORTED_RELOC; goto fail;
            }
            if (!vaddr_in_segment(rela.r_offset, 8, loads, load_cnt, PF_W)) {
                st = TA_ERR_UNSUPPORTED_RELOC; goto fail;
            }
            uint64_t val = (uint64_t)(h->load_bias + (uintptr_t)rela.r_addend);
            memcpy((void *)(h->load_bias + (uintptr_t)rela.r_offset), &val, sizeof(val));
        }
    }

    /* Step 6b: Bind .ta.imports -> .ta.import_slots and seal RELRO */
    Elf64_Shdr imp_shdr;
    if (find_section(bytes, &ehdr, shstrtab, TA_SEC_IMPORTS, &imp_shdr)) {
        st = ta_parse_imports(bytes + imp_shdr.sh_offset, (size_t)imp_shdr.sh_size, &imports);
        if (st != TA_OK) goto fail;
        has_imports = true;
        h->import_count = imports.header.lib_count;
    } else if (h->manifest.header.import_lib_count > 0 || h->manifest.header.import_slot_count > 0) {
        st = TA_ERR_MISSING_REQUIRED_SECTION; goto fail;
    }

    if (has_imports && imports.header.lib_count > 0) {
        Elf64_Shdr islot_shdr;
        uint64_t *slots = NULL;
        bool has_islots = false;
        if (imports.header.sym_count > 0 || h->manifest.header.import_slot_count > 0) {
            if (!find_section(bytes, &ehdr, shstrtab, TA_SEC_IMPORT_SLOTS, &islot_shdr)) {
                st = TA_ERR_MISSING_REQUIRED_SECTION; goto fail;
            }
            uint64_t need_bytes = (uint64_t)h->manifest.header.import_slot_count * 8u;
            if (islot_shdr.sh_size < need_bytes ||
                !vaddr_in_segment(islot_shdr.sh_addr, islot_shdr.sh_size, loads, load_cnt, PF_W)) {
                st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
            }
            slots = (uint64_t *)(h->load_bias + (uintptr_t)islot_shdr.sh_addr);
            has_islots = true;
        }

        st = bind_imports(&imports, slots, h->manifest.header.import_slot_count, opts);
        if (st != TA_OK) goto fail;

        /* RELRO: .ta.import_slots must be page-isolated and is always sealed RO before activation */
        if (has_islots) {
            if (!relro_isolated(&islot_shdr, pg)) { st = TA_ERR_ELF_FORMAT; goto fail; }
            if (mprotect((void *)(h->load_bias + (uintptr_t)islot_shdr.sh_addr),
                         (size_t)islot_shdr.sh_size, PROT_READ) != 0) {
                st = TA_ERR_MAP_FAILED; goto fail;
            }
        }
    }

    /* Step 7: Intern .ta.errors -> .ta.error_slots and seal RELRO */
    Elf64_Shdr err_shdr;
    if (find_section(bytes, &ehdr, shstrtab, TA_SEC_ERRORS, &err_shdr)) {
        st = ta_parse_errors(bytes + err_shdr.sh_offset, (size_t)err_shdr.sh_size, &errors);
        if (st != TA_OK) goto fail;
        has_errors = true;
    } else if (h->manifest.header.error_slot_count > 0) {
        st = TA_ERR_MISSING_REQUIRED_SECTION; goto fail;
    }

    if (has_errors && errors.header.entry_count > 0) {
        if (!opts || !opts->error_registry) {
            st = TA_ERR_INVALID_ARG; goto fail;
        }
        uint32_t max_errs = (opts->max_errors_per_lib > 0u) ? opts->max_errors_per_lib : 65536u;
        if (errors.header.entry_count > max_errs) {
            st = TA_ERR_OUT_OF_MEMORY; goto fail;
        }
        Elf64_Shdr eslot_shdr;
        if (!find_section(bytes, &ehdr, shstrtab, TA_SEC_ERROR_SLOTS, &eslot_shdr)) {
            st = TA_ERR_MISSING_REQUIRED_SECTION; goto fail;
        }
        uint64_t need_bytes = (uint64_t)h->manifest.header.error_slot_count * 4u;
        if (eslot_shdr.sh_size < need_bytes ||
            !vaddr_in_segment(eslot_shdr.sh_addr, eslot_shdr.sh_size, loads, load_cnt, PF_W)) {
            st = TA_ERR_ELF_OVERLAP_OR_OOB; goto fail;
        }
        uint32_t *eslots = (uint32_t *)(h->load_bias + (uintptr_t)eslot_shdr.sh_addr);

        st = bind_errors(h, &errors, has_imports ? &imports : NULL, eslots,
                         h->manifest.header.error_slot_count, opts);
        if (st != TA_OK) goto fail;

        /* RELRO: .ta.error_slots must be page-isolated and is always sealed RO before activation */
        if (!relro_isolated(&eslot_shdr, pg)) { st = TA_ERR_ELF_FORMAT; goto fail; }
        if ((eslot_shdr.sh_addr % pg) == 0 && (eslot_shdr.sh_size % pg) == 0) {
            if (mprotect((void *)(h->load_bias + (uintptr_t)eslot_shdr.sh_addr),
                         (size_t)eslot_shdr.sh_size, PROT_READ) != 0) {
                st = TA_ERR_MAP_FAILED; goto fail;
            }
        }
    }

    /* Step 7b: Patch optional .ta.rt_hooks ({ error_registry, error_str_cb, error_owner_cb [, error_module_cb] } per TU) */
    {
        Elf64_Shdr rth_shdr;
        if (find_section(bytes, &ehdr, shstrtab, TA_SEC_RT_HOOKS, &rth_shdr) &&
            rth_shdr.sh_size >= 24u &&
            vaddr_in_segment(rth_shdr.sh_addr, rth_shdr.sh_size, loads, load_cnt, PF_W)) {
            uint8_t *base_p = (uint8_t *)(h->load_bias + (uintptr_t)rth_shdr.sh_addr);
            bind_hooks(base_p, (size_t)rth_shdr.sh_size, opts);
            /* RELRO: .ta.rt_hooks must be page-isolated and is always sealed RO before activation */
            if (!relro_isolated(&rth_shdr, pg)) { st = TA_ERR_ELF_FORMAT; goto fail; }
            {
                if (mprotect((void *)(h->load_bias + (uintptr_t)rth_shdr.sh_addr),
                             (size_t)rth_shdr.sh_size, PROT_READ) != 0) {
                    st = TA_ERR_MAP_FAILED; goto fail;
                }
            }
        }
    }

    free(loads);
    ta_imports_view_free(&imports);
    ta_errors_view_free(&errors);
    ta_elf_verify_result_free(&vres);
    h->state = TA_LIB_PREPARED;
    *out_handle = h;
    return TA_OK;

fail:
    free(loads);
    ta_imports_view_free(&imports);
    ta_errors_view_free(&errors);
    ta_elf_verify_result_free(&vres);
    handle_destroy_internal(h);
    return st;
}

ta_status_t ta_lib_activate(ta_lib_handle_t *handle, uint32_t *out_init_error) {
    if (out_init_error) *out_init_error = 0;
    if (!handle) return TA_ERR_INVALID_ARG;
    if (handle->state != TA_LIB_PREPARED) return TA_ERR_INVALID_STATE;

    handle->state = TA_LIB_ACTIVATING;
    if (handle->manifest.header.flags & TA_MANIFEST_FLAG_HAS_INIT) {
        uintptr_t fn_addr = handle->load_bias + (uintptr_t)handle->manifest.header.init_rva;
        ta_lifecycle_fn_t init_fn = NULL;
        memcpy(&init_fn, &fn_addr, sizeof(init_fn));
        uint32_t rc = init_fn();
        if (rc != 0) {
            if (out_init_error) *out_init_error = rc;
            handle->state = TA_LIB_FAILED;
            return TA_ERR_INIT_FAILED;
        }
    }
    handle->state = TA_LIB_ACTIVE;
    return TA_OK;
}

static ta_status_t activate_and_publish(ta_lib_handle_t *handle, ta_lib_handle_t **out_handle,
                                        uint32_t *out_init_error) {
    ta_status_t st = ta_lib_activate(handle, out_init_error);
    if (st != TA_OK) {
        handle_destroy_internal(handle);
        return st;
    }
    *out_handle = handle;
    return TA_OK;
}

ta_status_t ta_lib_read(const uint8_t *bytes, size_t len,
                        const ta_lib_read_opts_t *opts,
                        ta_lib_handle_t **out_handle,
                        uint32_t *out_init_error) {
    if (out_init_error) *out_init_error = 0;
    if (!out_handle) return TA_ERR_INVALID_ARG;
    *out_handle = NULL;
    ta_lib_handle_t *handle = NULL;
    ta_status_t st = ta_lib_prepare(bytes, len, opts, &handle);
    return st == TA_OK ? activate_and_publish(handle, out_handle, out_init_error) : st;
}

ta_status_t ta_lib_prepare_fd(int fd, const ta_lib_read_opts_t *opts, ta_lib_handle_t **out_handle) {
    if (!out_handle) return TA_ERR_INVALID_ARG;
    *out_handle = NULL;
    struct stat info;
    if (fstat(fd, &info) || !S_ISREG(info.st_mode) || info.st_size < 0) return TA_ERR_IO;
    size_t size = (size_t)info.st_size;
    uint8_t *buf = malloc(size ? size : 1);
    if (!buf) return TA_ERR_OUT_OF_MEMORY;
    for (size_t pos = 0; pos < size;) {
        ssize_t n = pread(fd, buf + pos, size - pos, (off_t)pos);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) { free(buf); return TA_ERR_IO; }
        pos += (size_t)n;
    }
    /* Verification and mapping consume the same private snapshot. */
    ta_status_t st = ta_lib_prepare(buf, size, opts, out_handle);
    free(buf);
    return st;
}

ta_status_t ta_lib_prepare_file(const char *path,
                                const ta_lib_read_opts_t *opts, ta_lib_handle_t **out_handle) {
    if (!out_handle) return TA_ERR_INVALID_ARG;
    *out_handle = NULL;
    if (!path) return TA_ERR_INVALID_ARG;
    int fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return TA_ERR_IO;
    ta_status_t st = ta_lib_prepare_fd(fd, opts, out_handle);
    close(fd);
    return st;
}

ta_status_t ta_lib_open(const char *path,
                        const ta_lib_read_opts_t *opts,
                        ta_lib_handle_t **out_handle,
                        uint32_t *out_init_error) {
    if (out_init_error) *out_init_error = 0;
    if (!out_handle) return TA_ERR_INVALID_ARG;
    *out_handle = NULL;
    ta_lib_handle_t *handle = NULL;
    ta_status_t st = ta_lib_prepare_file(path, opts, &handle);
    return st == TA_OK ? activate_and_publish(handle, out_handle, out_init_error) : st;
}

static bool find_export_idx(const ta_lib_handle_t *h, const char *export_name,
                            uint32_t *out_idx) {
    if (!h || !export_name) return false;
    size_t nlen = strlen(export_name);
    for (uint32_t i = 0; i < h->manifest.header.export_count; ++i) {
        ta_str_slice_t s;
        if (ta_strpool_get(&h->manifest.strings, h->manifest.exports[i].name_str, &s) &&
            s.len == nlen && memcmp(s.ptr, export_name, nlen) == 0) {
            *out_idx = i;
            return true;
        }
    }
    return false;
}

void *ta_lib_get_binding_fn(const ta_lib_handle_t *handle, const char *export_name, uint32_t fn_idx) {
    if (!handle || (handle->state != TA_LIB_PREPARED && handle->state != TA_LIB_ACTIVE)) {
        return NULL;
    }
    uint32_t exp_idx = 0;
    if (!find_export_idx(handle, export_name, &exp_idx)) {
        return NULL;
    }
    for (uint32_t i = 0; i < handle->bindings.header.fn_bind_count; ++i) {
        const ta_fn_binding_t *fb = &handle->bindings.fn_bindings[i];
        if (fb->export_idx == exp_idx && fb->fn_idx == fn_idx) {
            return (void *)(handle->load_bias + (uintptr_t)fb->code_rva);
        }
    }
    return NULL;
}

void *ta_lib_get_fn(const ta_lib_handle_t *handle, const char *export_name, uint32_t fn_idx) {
    if (!handle || handle->state != TA_LIB_ACTIVE) return NULL;
    return ta_lib_get_binding_fn(handle, export_name, fn_idx);
}

const ta_export_view_t *ta_lib_get_export_contract(const ta_lib_handle_t *handle, const char *export_name) {
    if (!handle || (handle->state != TA_LIB_PREPARED && handle->state != TA_LIB_ACTIVE)) return NULL;
    uint32_t exp_idx = 0;
    if (!find_export_idx(handle, export_name, &exp_idx)) return NULL;
    for (uint32_t i = 0; i < handle->embedded_export_count; ++i) {
        if (handle->embedded_exports[i].export_idx == exp_idx) return &handle->embedded_exports[i].view;
    }
    return NULL;
}

void *ta_lib_get_fn_by_name(const ta_lib_handle_t *handle,
                            const char *export_name,
                            const char *fn_name) {
    if (!handle || handle->state != TA_LIB_ACTIVE || !fn_name) return NULL;
    const ta_export_view_t *ev = ta_lib_get_export_contract(handle, export_name);
    if (!ev) return NULL;
    size_t flen = strlen(fn_name);
    for (uint32_t fi = 0; fi < ev->header.fn_count; ++fi) {
        ta_str_slice_t s;
        if (ta_strpool_get(&ev->strings, ev->fns[fi].name_str, &s) &&
            s.len == flen && memcmp(s.ptr, fn_name, flen) == 0) {
            return ta_lib_get_fn(handle, export_name, fi);
        }
    }
    return NULL;
}

const uint8_t *ta_lib_payload_hash(const ta_lib_handle_t *handle) {
    return handle ? handle->payload_hash : NULL;
}

ta_status_t ta_lib_close(ta_lib_handle_t *handle, uint32_t *out_fini_error) {
    if (out_fini_error) *out_fini_error = 0;
    if (!handle) return TA_OK;
    if (handle->state == TA_LIB_ACTIVATING || handle->state == TA_LIB_CLOSING) {
        return TA_ERR_INVALID_STATE;
    }

    bool run_fini = handle->state == TA_LIB_ACTIVE &&
                    (handle->manifest.header.flags & TA_MANIFEST_FLAG_HAS_FINI);
    handle->state = TA_LIB_CLOSING;
    if (run_fini) {
        uintptr_t fn_addr = handle->load_bias + (uintptr_t)handle->manifest.header.fini_rva;
        ta_lifecycle_fn_t fini_fn = NULL;
        memcpy(&fini_fn, &fn_addr, sizeof(fini_fn));
        uint32_t rc = fini_fn();
        if (out_fini_error) *out_fini_error = rc;
    }

    handle_destroy_internal(handle);
    return TA_OK;
}

ta_status_t ta_lib_check_image(const ta_lib_handle_t *h, const ta_context_image_t *image) {
    if (strcmp(h->library_id, image->library_id) || h->import_count != image->edge_count)
        return TA_ERR_UNRESOLVED_IMPORT;
    if (image->payload_hash && memcmp(h->payload_hash, image->payload_hash, TA_HASH_SIZE))
        return TA_ERR_HASH_MISMATCH;
    return TA_OK;
}

ta_status_t ta_import_provider_from_handle(ta_lib_handle_t *h, const char *alias,
                                           const char *block, ta_import_provider_t *out) {
    if (!h || !alias || !block || !out) return TA_ERR_INVALID_ARG;
    const ta_export_view_t *contract = ta_lib_get_export_contract(h, block);
    if (!contract) return TA_ERR_UNRESOLVED_IMPORT;
    for (uint32_t i = 0; i < h->embedded_export_count; ++i) {
        embedded_export_rec_t *rec = &h->embedded_exports[i];
        if (&rec->view != contract) continue;
        uint32_t count = contract->header.fn_count;
        if (count && !rec->functions) {
            rec->functions = calloc(count, sizeof(*rec->functions));
            if (!rec->functions) return TA_ERR_OUT_OF_MEMORY;
            for (uint32_t j = 0; j < h->bindings.header.fn_bind_count; ++j) {
                const ta_fn_binding_t *fn = &h->bindings.fn_bindings[j];
                if (fn->export_idx == rec->export_idx && fn->fn_idx < count)
                    rec->functions[fn->fn_idx] = (void *)(h->load_bias + fn->code_rva);
            }
        }
        *out = (ta_import_provider_t){
            alias, block, h->manifest.exports[rec->export_idx].exec_api_hash,
            rec->functions, count, h->library_id, h->payload_hash, h->publisher_verified
        };
        return TA_OK;
    }
    return TA_ERR_UNRESOLVED_IMPORT;
}

static bool whole_pages(void *ptr, size_t size, size_t pg) {
    return size ? ptr && (uintptr_t)ptr % pg == 0 && size % pg == 0 : !ptr;
}

ta_status_t ta_image_bind_self(const ta_program_image_t *p, const ta_lib_read_opts_t *opts) {
    long pg = sysconf(_SC_PAGESIZE);
    if (pg <= 0 || !whole_pages(p->import_slots, p->import_bytes, pg) ||
        !whole_pages(p->error_slots, p->error_bytes, pg) || !whole_pages(p->hooks, p->hook_bytes, pg))
        return TA_ERR_ELF_FORMAT;

    ta_imports_view_t imports = {0};
    ta_errors_view_t errors = {0};
    ta_status_t st = TA_OK;
    if (p->imports_size) {
        st = ta_parse_imports(p->imports, p->imports_size, &imports);
        if (st != TA_OK) goto done;
    }
    if (imports.header.lib_count != opts->provider_count) {
        st = TA_ERR_UNRESOLVED_IMPORT;
        goto done;
    }
    st = bind_imports(&imports, p->import_slots, p->import_bytes / sizeof(uint64_t), opts);
    if (st != TA_OK) goto done;
    if (p->errors_size) {
        st = ta_parse_errors(p->errors, p->errors_size, &errors);
        if (st != TA_OK) goto done;
        st = bind_errors(NULL, &errors, &imports, p->error_slots, p->error_bytes / sizeof(uint32_t), opts);
        if (st != TA_OK) goto done;
    }
    bind_hooks((uint8_t *)p->hooks, p->hook_bytes, opts);
    if ((p->import_bytes && mprotect(p->import_slots, p->import_bytes, PROT_READ)) ||
        (p->error_bytes && mprotect(p->error_slots, p->error_bytes, PROT_READ)) ||
        (p->hook_bytes && mprotect(p->hooks, p->hook_bytes, PROT_READ)))
        st = TA_ERR_MAP_FAILED;
done:
    ta_errors_view_free(&errors);
    ta_imports_view_free(&imports);
    return st;
}
