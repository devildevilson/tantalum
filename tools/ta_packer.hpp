/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#ifndef TA_TOOLS_PACKER_HPP
#define TA_TOOLS_PACKER_HPP

#include "ta/format_v0.h"

#include <cstdint>
#include <elf.h>
#include <span>
#include <string>
#include <vector>

namespace ta_tools {

bool elf_find_section(const std::vector<uint8_t> &bytes, const std::string &name, Elf64_Shdr &out);
std::span<const uint8_t> elf_section_data(const std::vector<uint8_t> &bytes, const std::string &name);

struct ElfAddedSection {
    std::string          name;
    uint32_t             sh_type = 1; /* SHT_PROGBITS */
    uint64_t             sh_flags = 0;
    std::vector<uint8_t> data;
};

/*
 * Looks up a defined symbol's st_value (RVA) in an ELF64 ET_DYN/ET_REL image
 * (searches .symtab and .dynsym). Returns false if the name is not defined or is defined at
 * more than one address. With globals_only, only STB_GLOBAL/STB_WEAK symbols of default or
 * protected visibility count: use it for exports, so a sealed (local) internal of another
 * library can never be bound as one.
 */
bool elf_find_symbol_rva(const std::vector<uint8_t> &elf_bytes,
                         const std::string &sym_name,
                         uint64_t &out_rva,
                         bool globals_only = false);

/*
 * Patches a little-endian uint64_t value directly at (sym + offset) inside an
 * ELF64 ET_DYN image's section data (used by ta link for link-time ID domains).
 */
bool elf_patch_symbol_u64(std::vector<uint8_t> &elf_bytes,
                          const std::string &sym_name,
                          uint64_t offset,
                          uint64_t value,
                          std::string &out_err);

// Assigns a nonzero ID to a zero-initialized u32 symbol in .ta.error_slots.
bool elf_assign_error_slot(std::vector<uint8_t> &elf_bytes, const std::string &sym_name,
                           uint32_t value, std::string &out_err);

/*
 * Appends or replaces named non-PT_LOAD sections in an ELF64 ET_DYN or ET_REL
 * image without modifying any existing PT_LOAD offsets or virtual addresses.
 */
bool elf_upsert_sections(const std::vector<uint8_t> &in_elf,
                         const std::vector<ElfAddedSection> &sections,
                         std::vector<uint8_t> &out_elf,
                         std::string &out_err);

} // namespace ta_tools

#endif /* TA_TOOLS_PACKER_HPP */
