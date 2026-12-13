// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_elf_symbols.hpp"

#include <cstring>
#include <elf.h>

namespace ta_tools {

bool elf_global_symbols(const std::vector<uint8_t> &elf, std::vector<std::string> &defined,
                        std::vector<std::string> &undefined) {
    auto fits = [&](uint64_t off, uint64_t len) { return off <= elf.size() && len <= elf.size() - off; };
    Elf64_Ehdr eh{};
    if (!fits(0, sizeof eh)) return false;
    std::memcpy(&eh, elf.data(), sizeof eh);
    if (std::memcmp(eh.e_ident, ELFMAG, SELFMAG) != 0 || eh.e_ident[EI_CLASS] != ELFCLASS64 ||
        eh.e_shentsize != sizeof(Elf64_Shdr) || !fits(eh.e_shoff, uint64_t{eh.e_shnum} * sizeof(Elf64_Shdr))) {
        return false;
    }
    auto section = [&](uint32_t i) {
        Elf64_Shdr sh{};
        std::memcpy(&sh, elf.data() + eh.e_shoff + uint64_t{i} * sizeof sh, sizeof sh);
        return sh;
    };
    for (uint32_t i = 0; i < eh.e_shnum; ++i) {
        const Elf64_Shdr sym = section(i);
        if (sym.sh_type != SHT_SYMTAB) continue;
        if (sym.sh_entsize != sizeof(Elf64_Sym) || !fits(sym.sh_offset, sym.sh_size) || sym.sh_link >= eh.e_shnum) {
            return false;
        }
        const Elf64_Shdr str = section(sym.sh_link);
        if (!fits(str.sh_offset, str.sh_size)) return false;
        for (uint64_t k = 0; k < sym.sh_size / sizeof(Elf64_Sym); ++k) {
            Elf64_Sym s{};
            std::memcpy(&s, elf.data() + sym.sh_offset + k * sizeof s, sizeof s);
            const unsigned bind = ELF64_ST_BIND(s.st_info);
            if ((bind != STB_GLOBAL && bind != STB_WEAK) || s.st_name >= str.sh_size) continue;
            const char *name = reinterpret_cast<const char *>(elf.data() + str.sh_offset + s.st_name);
            const size_t len = strnlen(name, str.sh_size - s.st_name);
            if (len == 0 || len == str.sh_size - s.st_name) continue;
            (s.st_shndx == SHN_UNDEF ? undefined : defined).emplace_back(name, len);
        }
    }
    return true;
}

} // namespace ta_tools
