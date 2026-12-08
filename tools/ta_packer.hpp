/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#ifndef TA_TOOLS_PACKER_HPP
#define TA_TOOLS_PACKER_HPP

#include "ta/format_v0.h"

#include <cstdint>
#include <string>
#include <vector>

namespace ta_tools {

struct ElfAddedSection {
    std::string          name;
    uint32_t             sh_type = 1; /* SHT_PROGBITS */
    uint64_t             sh_flags = 0;
    std::vector<uint8_t> data;
};

/*
 * Looks up a defined symbol's st_value (RVA) in an ELF64 ET_DYN image
 * (searches .symtab and .dynsym). Returns true if found.
 */
bool elf_find_symbol_rva(const std::vector<uint8_t> &elf_bytes,
                         const std::string &sym_name,
                         uint64_t &out_rva);

/*
 * Appends or replaces named non-PT_LOAD sections in an ELF64 image without
 * modifying any existing PT_LOAD segment offsets or virtual addresses.
 */
bool elf_upsert_sections(const std::vector<uint8_t> &in_elf,
                         const std::vector<ElfAddedSection> &sections,
                         std::vector<uint8_t> &out_elf,
                         std::string &out_err);

} // namespace ta_tools

#endif /* TA_TOOLS_PACKER_HPP */
