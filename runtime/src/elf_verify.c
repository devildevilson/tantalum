/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/elf_verify.h"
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

void ta_elf_verify_result_free(ta_elf_verify_result_t *res) {
    if (!res) return;
    ta_manifest_view_free(&res->manifest);
    ta_sig_view_free(&res->sig);
    memset(res, 0, sizeof(*res));
}

static bool range_in_bounds(uint64_t off, uint64_t sz, size_t total_len) {
    if (off > (uint64_t)total_len) return false;
    if (sz > (uint64_t)total_len - off) return false;
    return true;
}

static bool ranges_overlap(uint64_t a_start, uint64_t a_len,
                           uint64_t b_start, uint64_t b_len) {
    if (a_len == 0 || b_len == 0) return false;
    if (a_start > UINT64_MAX - a_len || b_start > UINT64_MAX - b_len) return true;
    uint64_t a_end = a_start + a_len;
    uint64_t b_end = b_start + b_len;
    return (a_start < b_end) && (b_start < a_end);
}

static bool is_forbidden_dynamic_tag(Elf64_Sxword tag) {
    return tag == DT_INIT ||
           tag == DT_FINI ||
           tag == DT_INIT_ARRAY ||
           tag == DT_FINI_ARRAY ||
           tag == DT_PREINIT_ARRAY;
}

static ta_status_t scan_dynamic_table(const uint8_t *bytes, size_t len,
                                      uint64_t off, uint64_t sz) {
    if (!range_in_bounds(off, sz, len)) {
        return TA_ERR_ELF_OVERLAP_OR_OOB;
    }
    size_t count = (size_t)(sz / sizeof(Elf64_Dyn));
    for (size_t i = 0; i < count; ++i) {
        Elf64_Dyn dyn;
        memcpy(&dyn, bytes + off + i * sizeof(Elf64_Dyn), sizeof(dyn));
        if (dyn.d_tag == DT_NULL) {
            break;
        }
        if (is_forbidden_dynamic_tag(dyn.d_tag)) {
            return TA_ERR_ELF_FORBIDDEN_INIT_FINI;
        }
    }
    return TA_OK;
}

static ta_status_t validate_bindings_section(const uint8_t *data, size_t len) {
    if (len < TA_WIRE_BINDING_HEADER_SIZE) {
        return TA_ERR_TRUNCATED;
    }
    if (memcmp(data, TA_MAGIC_BINDINGS, 4) != 0) {
        return TA_ERR_BAD_MAGIC;
    }
    uint16_t ver = (uint16_t)((uint16_t)data[4] | ((uint16_t)data[5] << 8));
    uint16_t res = (uint16_t)((uint16_t)data[6] | ((uint16_t)data[7] << 8));
    uint32_t fn_cnt = (uint32_t)data[8] | ((uint32_t)data[9] << 8)
                    | ((uint32_t)data[10] << 16) | ((uint32_t)data[11] << 24);
    uint32_t meta_cnt = (uint32_t)data[12] | ((uint32_t)data[13] << 8)
                      | ((uint32_t)data[14] << 16) | ((uint32_t)data[15] << 24);
    if (ver != TA_FORMAT_VERSION_V1) {
        return TA_ERR_UNSUPPORTED_VERSION;
    }
    if (res != 0) {
        return TA_ERR_NONZERO_RESERVED;
    }
    uint64_t expected = (uint64_t)TA_WIRE_BINDING_HEADER_SIZE
                      + (uint64_t)fn_cnt * TA_WIRE_FN_BINDING_SIZE
                      + (uint64_t)meta_cnt * TA_WIRE_META_BINDING_SIZE;
    if ((uint64_t)len < expected) return TA_ERR_TRUNCATED;
    if ((uint64_t)len > expected) return TA_ERR_TRAILING_BYTES;
    return TA_OK;
}

typedef struct hash_sec_ref_s {
    const char *name;
    Elf64_Shdr  shdr;
    bool        hash_bytes;
} hash_sec_ref_t;

static int cmp_hash_sec_ref(const void *a, const void *b) {
    const hash_sec_ref_t *sa = (const hash_sec_ref_t *)a;
    const hash_sec_ref_t *sb = (const hash_sec_ref_t *)b;
    return strcmp(sa->name, sb->name);
}

static bool is_ta_excluded_from_payload_hash(const char *name) {
    return strcmp(name, TA_SEC_SIG) == 0 ||
           strcmp(name, TA_SEC_DOC) == 0 ||
           strcmp(name, TA_SEC_HINTS) == 0;
}

static bool is_ta_size_only_section(const char *name) {
    return strcmp(name, TA_SEC_IMPORT_SLOTS) == 0 ||
           strcmp(name, TA_SEC_ERROR_SLOTS) == 0;
}

static bool is_ta_metadata_progbits_only(const char *name) {
    return strcmp(name, TA_SEC_MANIFEST) == 0 ||
           strcmp(name, TA_SEC_BINDINGS) == 0 ||
           strcmp(name, TA_SEC_SIG) == 0 ||
           strcmp(name, TA_SEC_IMPORTS) == 0 ||
           strcmp(name, TA_SEC_ERRORS) == 0 ||
           strcmp(name, TA_SEC_DOC) == 0 ||
           strcmp(name, TA_SEC_HINTS) == 0 ||
           strncmp(name, TA_SEC_EXPORT_PFX, strlen(TA_SEC_EXPORT_PFX)) == 0;
}

#define TA_MIN_PAGE_SIZE     4096ULL
#define TA_MAX_MMAP_SPAN     (512ULL * 1024ULL * 1024ULL)

static bool page_aligned_bounds(uint64_t va, uint64_t memsz, uint64_t *out_lo, uint64_t *out_hi) {
    if (memsz > UINT64_MAX - va) return false;
    uint64_t end = va + memsz;
    if (end > UINT64_MAX - (TA_MIN_PAGE_SIZE - 1ULL)) return false;
    *out_lo = va & ~(TA_MIN_PAGE_SIZE - 1ULL);
    *out_hi = (end + (TA_MIN_PAGE_SIZE - 1ULL)) & ~(TA_MIN_PAGE_SIZE - 1ULL);
    return true;
}

ta_status_t ta_verify_tadyn_bytes(const uint8_t *bytes, size_t len,
                                  const ta_elf_verify_opts_t *opts,
                                  ta_elf_verify_result_t *out_result) {
    if (!bytes || !out_result) {
        return TA_ERR_INVALID_ARG;
    }
    memset(out_result, 0, sizeof(*out_result));

    if (ta_crypto_init() != TA_OK) {
        return TA_ERR_CRYPTO_INIT;
    }

    /* 1. Validate ELF64 header */
    if (len < sizeof(Elf64_Ehdr)) {
        return TA_ERR_ELF_FORMAT;
    }
    Elf64_Ehdr ehdr;
    memcpy(&ehdr, bytes, sizeof(ehdr));

    if (memcmp(ehdr.e_ident, ELFMAG, SELFMAG) != 0 ||
        ehdr.e_ident[EI_CLASS] != ELFCLASS64 ||
        ehdr.e_ident[EI_DATA] != ELFDATA2LSB ||
        ehdr.e_ident[EI_VERSION] != EV_CURRENT) {
        return TA_ERR_ELF_FORMAT;
    }
    if (ehdr.e_type != ET_DYN || ehdr.e_machine != EM_X86_64 || ehdr.e_version != EV_CURRENT) {
        return TA_ERR_ELF_FORMAT;
    }
    if (ehdr.e_phnum > 0 && ehdr.e_phentsize != sizeof(Elf64_Phdr)) {
        return TA_ERR_ELF_FORMAT;
    }
    if (ehdr.e_shnum == 0 || ehdr.e_shentsize != sizeof(Elf64_Shdr) ||
        ehdr.e_shstrndx >= ehdr.e_shnum) {
        return TA_ERR_ELF_FORMAT;
    }

    uint64_t ph_table_size = (uint64_t)ehdr.e_phnum * sizeof(Elf64_Phdr);
    uint64_t sh_table_size = (uint64_t)ehdr.e_shnum * sizeof(Elf64_Shdr);
    if (!range_in_bounds(ehdr.e_phoff, ph_table_size, len) ||
        !range_in_bounds(ehdr.e_shoff, sh_table_size, len)) {
        return TA_ERR_ELF_OVERLAP_OR_OOB;
    }

    ta_status_t st = TA_OK;
    Elf64_Phdr *loads = NULL;
    uint32_t load_count = 0;
    hash_sec_ref_t *hash_secs = NULL;
    uint32_t hash_sec_count = 0;
    const char **seen_ta_names = NULL;
    uint32_t seen_ta_count = 0;

    if (ehdr.e_phnum > 0) {
        loads = calloc(ehdr.e_phnum, sizeof(Elf64_Phdr));
        if (!loads) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    }

    /* 2. Validate program headers (PT_LOAD strict W^X, page isolation, no overlaps; PT_DYNAMIC) */
    uint64_t min_load_lo = UINT64_MAX;
    uint64_t max_load_hi = 0;
    for (uint16_t i = 0; i < ehdr.e_phnum; ++i) {
        Elf64_Phdr ph;
        memcpy(&ph, bytes + ehdr.e_phoff + (size_t)i * sizeof(Elf64_Phdr), sizeof(ph));

        if (ph.p_type == PT_LOAD) {
            if (ph.p_filesz > ph.p_memsz || !range_in_bounds(ph.p_offset, ph.p_filesz, len)) {
                st = TA_ERR_ELF_OVERLAP_OR_OOB;
                goto fail;
            }
            if (ph.p_align != 0 && (ph.p_align & (ph.p_align - 1ULL)) != 0) {
                st = TA_ERR_ELF_FORMAT;
                goto fail;
            }
            if ((ph.p_flags & PF_W) && (ph.p_flags & PF_X)) {
                st = TA_ERR_ELF_WX_SEGMENT;
                goto fail;
            }
            uint64_t pg_lo = 0, pg_hi = 0;
            if (!page_aligned_bounds(ph.p_vaddr, ph.p_memsz, &pg_lo, &pg_hi)) {
                st = TA_ERR_ELF_OVERLAP_OR_OOB;
                goto fail;
            }
            if (ph.p_memsz > 0) {
                if (pg_lo < min_load_lo) min_load_lo = pg_lo;
                if (pg_hi > max_load_hi) max_load_hi = pg_hi;
            }
            for (uint32_t j = 0; j < load_count; ++j) {
                if (ranges_overlap(loads[j].p_vaddr, loads[j].p_memsz, ph.p_vaddr, ph.p_memsz) ||
                    ranges_overlap(loads[j].p_offset, loads[j].p_filesz, ph.p_offset, ph.p_filesz)) {
                    st = TA_ERR_ELF_OVERLAP_OR_OOB;
                    goto fail;
                }
                if (loads[j].p_memsz > 0 && ph.p_memsz > 0 &&
                    ((loads[j].p_flags ^ ph.p_flags) & (PF_W | PF_X)) != 0) {
                    uint64_t j_lo = 0, j_hi = 0;
                    if (!page_aligned_bounds(loads[j].p_vaddr, loads[j].p_memsz, &j_lo, &j_hi)) {
                        st = TA_ERR_ELF_OVERLAP_OR_OOB;
                        goto fail;
                    }
                    if (ranges_overlap(j_lo, j_hi - j_lo, pg_lo, pg_hi - pg_lo)) {
                        st = TA_ERR_ELF_WX_SEGMENT;
                        goto fail;
                    }
                }
            }
            loads[load_count++] = ph;
        } else if (ph.p_type == PT_DYNAMIC) {
            st = scan_dynamic_table(bytes, len, ph.p_offset, ph.p_filesz);
            if (st != TA_OK) goto fail;
        }
    }
    if (load_count > 0 && max_load_hi > min_load_lo &&
        (max_load_hi - min_load_lo) > TA_MAX_MMAP_SPAN) {
        st = TA_ERR_ELF_OVERLAP_OR_OOB;
        goto fail;
    }
    out_result->pt_load_count = load_count;

    /* 3. Validate section header string table */
    Elf64_Shdr shstr_hdr;
    memcpy(&shstr_hdr,
           bytes + ehdr.e_shoff + (size_t)ehdr.e_shstrndx * sizeof(Elf64_Shdr),
           sizeof(shstr_hdr));
    if (shstr_hdr.sh_type == SHT_NOBITS ||
        !range_in_bounds(shstr_hdr.sh_offset, shstr_hdr.sh_size, len) ||
        shstr_hdr.sh_size == 0) {
        st = TA_ERR_ELF_FORMAT;
        goto fail;
    }
    const char *shstrtab = (const char *)(bytes + shstr_hdr.sh_offset);
    if (shstrtab[shstr_hdr.sh_size - 1] != '\0') {
        st = TA_ERR_ELF_FORMAT;
        goto fail;
    }

    hash_secs = calloc(ehdr.e_shnum, sizeof(hash_sec_ref_t));
    if (!hash_secs) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
    seen_ta_names = calloc(ehdr.e_shnum, sizeof(const char *));
    if (!seen_ta_names) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }

    bool found_manifest = false;
    bool found_bindings = false;
    Elf64_Shdr manifest_shdr = {0};
    Elf64_Shdr bindings_shdr = {0};
    Elf64_Shdr sig_shdr = {0};
    bool found_sig = false;

    /* 4. Scan all sections for bounds, W^X, forbidden init/fini/IFUNC, and .ta.* */
    for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
        Elf64_Shdr sh;
        memcpy(&sh, bytes + ehdr.e_shoff + (size_t)i * sizeof(Elf64_Shdr), sizeof(sh));

        if (sh.sh_name >= shstr_hdr.sh_size) {
            st = TA_ERR_ELF_OVERLAP_OR_OOB;
            goto fail;
        }
        const char *sname = shstrtab + sh.sh_name;

        if (sh.sh_type != SHT_NOBITS) {
            if (!range_in_bounds(sh.sh_offset, sh.sh_size, len)) {
                st = TA_ERR_ELF_OVERLAP_OR_OOB;
                goto fail;
            }
        }

        if ((sh.sh_flags & SHF_WRITE) && (sh.sh_flags & SHF_EXECINSTR)) {
            st = TA_ERR_ELF_WX_SEGMENT;
            goto fail;
        }

        if (sh.sh_type == SHT_INIT_ARRAY ||
            sh.sh_type == SHT_FINI_ARRAY ||
            sh.sh_type == SHT_PREINIT_ARRAY) {
            st = TA_ERR_ELF_FORBIDDEN_INIT_FINI;
            goto fail;
        }

        if (sh.sh_type == SHT_DYNAMIC) {
            st = scan_dynamic_table(bytes, len, sh.sh_offset, sh.sh_size);
            if (st != TA_OK) goto fail;
        }

        if (sh.sh_type == SHT_SYMTAB || sh.sh_type == SHT_DYNSYM) {
            size_t sym_cnt = (size_t)(sh.sh_size / sizeof(Elf64_Sym));
            for (size_t s = 0; s < sym_cnt; ++s) {
                Elf64_Sym sym;
                memcpy(&sym, bytes + sh.sh_offset + s * sizeof(Elf64_Sym), sizeof(sym));
                if (ELF64_ST_TYPE(sym.st_info) == STT_GNU_IFUNC) {
                    st = TA_ERR_ELF_FORBIDDEN_IFUNC;
                    goto fail;
                }
            }
        }

        if (sh.sh_type == SHT_RELA) {
            size_t rel_cnt = (size_t)(sh.sh_size / sizeof(Elf64_Rela));
            for (size_t r = 0; r < rel_cnt; ++r) {
                Elf64_Rela rela;
                memcpy(&rela, bytes + sh.sh_offset + r * sizeof(Elf64_Rela), sizeof(rela));
                if (ELF64_R_TYPE(rela.r_info) == R_X86_64_IRELATIVE) {
                    st = TA_ERR_ELF_FORBIDDEN_IFUNC;
                    goto fail;
                }
            }
        } else if (sh.sh_type == SHT_REL) {
            size_t rel_cnt = (size_t)(sh.sh_size / sizeof(Elf64_Rel));
            for (size_t r = 0; r < rel_cnt; ++r) {
                Elf64_Rel rel;
                memcpy(&rel, bytes + sh.sh_offset + r * sizeof(Elf64_Rel), sizeof(rel));
                if (ELF64_R_TYPE(rel.r_info) == R_X86_64_IRELATIVE) {
                    st = TA_ERR_ELF_FORBIDDEN_IFUNC;
                    goto fail;
                }
            }
        }

        bool is_ta = (strncmp(sname, ".ta.", 4) == 0);
        if (is_ta) {
            /* Reject duplicate .ta.* sections (prevents verify-last vs load-first confusion) */
            for (uint32_t t = 0; t < seen_ta_count; ++t) {
                if (strcmp(seen_ta_names[t], sname) == 0) {
                    st = TA_ERR_ELF_FORMAT;
                    goto fail;
                }
            }
            seen_ta_names[seen_ta_count++] = sname;

            /* Never allow relocation tables masquerading as .ta.* sections */
            if (sh.sh_type == SHT_RELA || sh.sh_type == SHT_REL) {
                st = TA_ERR_ELF_FORMAT;
                goto fail;
            }
            /* Metadata and signature .ta.* sections must be concrete SHT_PROGBITS */
            if (is_ta_metadata_progbits_only(sname) && sh.sh_type != SHT_PROGBITS) {
                st = TA_ERR_ELF_FORMAT;
                goto fail;
            }
            /* Excluded sections (.ta.sig/.ta.doc/.ta.hints) must never be ALLOC/WRITE/EXEC */
            if (is_ta_excluded_from_payload_hash(sname) &&
                (sh.sh_flags & (SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR)) != 0) {
                st = TA_ERR_ELF_FORMAT;
                goto fail;
            }

            out_result->ta_section_count++;
            if (strcmp(sname, TA_SEC_MANIFEST) == 0) {
                found_manifest = true;
                manifest_shdr = sh;
            } else if (strcmp(sname, TA_SEC_BINDINGS) == 0) {
                found_bindings = true;
                bindings_shdr = sh;
            } else if (strcmp(sname, TA_SEC_SIG) == 0) {
                found_sig = true;
                sig_shdr = sh;
            }

            if (!is_ta_excluded_from_payload_hash(sname)) {
                hash_secs[hash_sec_count].name = sname;
                hash_secs[hash_sec_count].shdr = sh;
                hash_secs[hash_sec_count].hash_bytes =
                    (sh.sh_type != SHT_NOBITS) && !is_ta_size_only_section(sname);
                hash_sec_count++;
            }
        } else if (sh.sh_type == SHT_RELA || sh.sh_type == SHT_REL) {
            hash_secs[hash_sec_count].name = sname;
            hash_secs[hash_sec_count].shdr = sh;
            hash_secs[hash_sec_count].hash_bytes = (sh.sh_type != SHT_NOBITS);
            hash_sec_count++;
        }
    }

    if (!found_manifest || !found_bindings) {
        st = TA_ERR_MISSING_REQUIRED_SECTION;
        goto fail;
    }

    /* 5. Parse and validate .ta.manifest and .ta.bindings */
    st = ta_parse_manifest(bytes + manifest_shdr.sh_offset,
                           (size_t)manifest_shdr.sh_size,
                           &out_result->manifest);
    if (st != TA_OK) goto fail;

    st = validate_bindings_section(bytes + bindings_shdr.sh_offset,
                                   (size_t)bindings_shdr.sh_size);
    if (st != TA_OK) goto fail;

    /* 6. Verify embedded export blocks against ExportEntry.exec_api_hash */
    for (uint32_t e = 0; e < out_result->manifest.header.export_count; ++e) {
        const ta_export_entry_t *entry = &out_result->manifest.exports[e];
        if (!entry->is_embedded) {
            continue;
        }
        ta_str_slice_t sec_slice;
        if (!ta_strpool_get(&out_result->manifest.strings, entry->section_name_str, &sec_slice)) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }

        bool found_exp_sec = false;
        Elf64_Shdr exp_shdr = {0};
        for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
            Elf64_Shdr sh;
            memcpy(&sh, bytes + ehdr.e_shoff + (size_t)i * sizeof(Elf64_Shdr), sizeof(sh));
            const char *sname = shstrtab + sh.sh_name;
            if (strlen(sname) == sec_slice.len && memcmp(sname, sec_slice.ptr, sec_slice.len) == 0) {
                found_exp_sec = true;
                exp_shdr = sh;
                break;
            }
        }
        if (!found_exp_sec || exp_shdr.sh_type == SHT_NOBITS) {
            st = TA_ERR_MISSING_REQUIRED_SECTION;
            goto fail;
        }

        ta_export_view_t exp_view;
        st = ta_parse_export_block(bytes + exp_shdr.sh_offset,
                                   (size_t)exp_shdr.sh_size,
                                   &exp_view);
        if (st != TA_OK) goto fail;

        bool hash_ok = (memcmp(exp_view.exec_api_hash, entry->exec_api_hash, TA_HASH_SIZE) == 0);
        bool prof_ok = (strcmp(exp_view.header.abi_profile, entry->abi_profile) == 0);
        bool trip_ok = (strcmp(exp_view.header.target_triplet,
                               out_result->manifest.header.target_triplet) == 0);
        ta_export_view_free(&exp_view);

        if (!trip_ok) {
            st = TA_ERR_BAD_TARGET;
            goto fail;
        }
        if (!prof_ok) {
            st = TA_ERR_BAD_ABI_PROFILE;
            goto fail;
        }
        if (!hash_ok) {
            st = TA_ERR_HASH_MISMATCH;
            goto fail;
        }
    }

    /* 7. Compute deterministic payload_hash per spec §4 */
    ta_sha256_ctx_t hctx;
    ta_sha256_init(&hctx);
    ta_sha256_update(&hctx, (const uint8_t *)TA_DOMAIN_PAYLOAD_V1, TA_DOMAIN_PAYLOAD_V1_LEN);
    ta_sha256_update_u16le(&hctx, ehdr.e_type);
    ta_sha256_update_u16le(&hctx, ehdr.e_machine);
    ta_sha256_update_u32le(&hctx, ehdr.e_flags);

    for (uint32_t i = 0; i < load_count; ++i) {
        ta_sha256_update_u32le(&hctx, loads[i].p_flags);
        ta_sha256_update_u64le(&hctx, loads[i].p_vaddr);
        ta_sha256_update_u64le(&hctx, loads[i].p_memsz);
        ta_sha256_update_u64le(&hctx, loads[i].p_align);
        ta_sha256_update_u64le(&hctx, loads[i].p_filesz);
        if (loads[i].p_offset == 0 && loads[i].p_filesz >= sizeof(Elf64_Ehdr)) {
            /* Mask mutable section-header-table locator fields (e_shoff, e_shnum,
               e_shstrndx) so appending .ta.sig/.ta.doc/.ta.hints never invalidates
               payload_hash when PT_LOAD[0] maps the ELF header. */
            Elf64_Ehdr masked_ehdr;
            memcpy(&masked_ehdr, bytes, sizeof(masked_ehdr));
            masked_ehdr.e_shoff = 0;
            masked_ehdr.e_shnum = 0;
            masked_ehdr.e_shstrndx = 0;
            ta_sha256_update(&hctx, (const uint8_t *)&masked_ehdr, sizeof(masked_ehdr));
            if (loads[i].p_filesz > sizeof(Elf64_Ehdr)) {
                ta_sha256_update(&hctx, bytes + sizeof(Elf64_Ehdr),
                                 (size_t)(loads[i].p_filesz - sizeof(Elf64_Ehdr)));
            }
        } else {
            ta_sha256_update(&hctx, bytes + loads[i].p_offset, (size_t)loads[i].p_filesz);
        }
    }

    if (hash_sec_count > 1) {
        qsort(hash_secs, hash_sec_count, sizeof(hash_sec_ref_t), cmp_hash_sec_ref);
    }
    for (uint32_t i = 0; i < hash_sec_count; ++i) {
        uint32_t nlen = (uint32_t)strlen(hash_secs[i].name);
        ta_sha256_update_u32le(&hctx, nlen);
        ta_sha256_update(&hctx, (const uint8_t *)hash_secs[i].name, nlen);
        ta_sha256_update_u32le(&hctx, hash_secs[i].shdr.sh_type);
        ta_sha256_update_u64le(&hctx, hash_secs[i].shdr.sh_flags);
        ta_sha256_update_u64le(&hctx, hash_secs[i].shdr.sh_addr);
        ta_sha256_update_u64le(&hctx, hash_secs[i].shdr.sh_size);
        if (hash_secs[i].hash_bytes) {
            ta_sha256_update(&hctx, bytes + hash_secs[i].shdr.sh_offset,
                             (size_t)hash_secs[i].shdr.sh_size);
        }
    }

    ta_sha256_final(&hctx, out_result->payload_hash);

    /* 8. Parse and optionally verify .ta.sig against independently computed payload_hash */
    if (found_sig) {
        st = ta_parse_sig_section(bytes + sig_shdr.sh_offset,
                                  (size_t)sig_shdr.sh_size,
                                  &out_result->sig);
        if (st != TA_OK) goto fail;
        out_result->has_sig = true;
    }

    if (opts && opts->required_pubkey) {
        if (!found_sig) {
            st = TA_ERR_SIG_NOT_FOUND;
            goto fail;
        }
        uint8_t wanted_key_id[TA_HASH_SIZE];
        ta_ed25519_key_id(opts->required_pubkey, wanted_key_id);

        bool matched_key = false;
        bool verified = false;
        for (uint16_t i = 0; i < out_result->sig.header.sig_count; ++i) {
            const ta_sig_entry_t *se = &out_result->sig.entries[i];
            if (memcmp(se->key_id, wanted_key_id, TA_HASH_SIZE) != 0) {
                continue;
            }
            if (opts->required_role != 0 && se->role != opts->required_role) {
                continue;
            }
            matched_key = true;
            if (ta_ed25519_verify_artifact(out_result->payload_hash,
                                           opts->required_pubkey,
                                           se->role,
                                           se->signature) == TA_OK) {
                verified = true;
                break;
            }
        }
        if (!matched_key) {
            st = TA_ERR_SIG_NOT_FOUND;
            goto fail;
        }
        if (!verified) {
            st = TA_ERR_SIG_INVALID;
            goto fail;
        }
        out_result->sig_verified = true;
    }

    if (opts && opts->trust_store) {
        if (!found_sig) {
            st = TA_ERR_SIG_NOT_FOUND;
            goto fail;
        }
        ta_str_slice_t lib_s;
        if (!ta_strpool_get(&out_result->manifest.strings,
                            out_result->manifest.header.library_id_str, &lib_s)) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        char lib_id_buf[512];
        if (lib_s.len >= sizeof(lib_id_buf)) {
            st = TA_ERR_INVALID_INDEX;
            goto fail;
        }
        memcpy(lib_id_buf, lib_s.ptr, lib_s.len);
        lib_id_buf[lib_s.len] = '\0';

        st = ta_trust_store_verify_sig(opts->trust_store, lib_id_buf,
                                       out_result->payload_hash,
                                       &out_result->sig,
                                       opts->required_role,
                                       opts->now_unix);
        if (st != TA_OK) goto fail;
        out_result->sig_verified = true;
    }

    free(loads);
    free(hash_secs);
    free((void *)seen_ta_names);
    return TA_OK;

fail:
    free(loads);
    free(hash_secs);
    free((void *)seen_ta_names);
    ta_elf_verify_result_free(out_result);
    return st;
}
