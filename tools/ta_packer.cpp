/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "ta_packer.hpp"

#include "ta/format_v0.h"

#include <elf.h>
#include <cstring>

namespace ta_tools {

namespace {

bool in_bounds(uint64_t off, uint64_t sz, size_t total) {
    return off <= total && sz <= total - off;
}

} // namespace

bool elf_find_section(const std::vector<uint8_t> &bytes, const std::string &name, Elf64_Shdr &out) {
    Elf64_Ehdr hdr{};
    if (bytes.size() < sizeof(hdr)) return false;
    std::memcpy(&hdr, bytes.data(), sizeof(hdr));
    if (hdr.e_shentsize != sizeof(Elf64_Shdr) || hdr.e_shstrndx >= hdr.e_shnum ||
        !in_bounds(hdr.e_shoff, hdr.e_shnum * sizeof(Elf64_Shdr), bytes.size())) return false;
    auto section = [&](uint16_t i) {
        Elf64_Shdr sh{};
        std::memcpy(&sh, bytes.data() + hdr.e_shoff + i * sizeof(sh), sizeof(sh));
        return sh;
    };
    const auto names = section(hdr.e_shstrndx);
    if (!names.sh_size || !in_bounds(names.sh_offset, names.sh_size, bytes.size())) return false;
    const auto *strings = reinterpret_cast<const char *>(bytes.data() + names.sh_offset);
    if (strings[names.sh_size - 1] != 0) return false;
    for (uint16_t i = 1; i < hdr.e_shnum; ++i) {
        const auto sh = section(i);
        if (sh.sh_name < names.sh_size && name == strings + sh.sh_name) {
            out = sh;
            return true;
        }
    }
    return false;
}

std::span<const uint8_t> elf_section_data(const std::vector<uint8_t> &bytes, const std::string &name) {
    Elf64_Shdr sh{};
    if (!elf_find_section(bytes, name, sh) || sh.sh_type == SHT_NOBITS ||
        !in_bounds(sh.sh_offset, sh.sh_size, bytes.size())) return {};
    return {bytes.data() + sh.sh_offset, sh.sh_size};
}

bool elf_find_symbol_rva(const std::vector<uint8_t> &elf_bytes,
                         const std::string &sym_name,
                         uint64_t &out_rva,
                         bool globals_only) {
    if (elf_bytes.size() < sizeof(Elf64_Ehdr)) return false;
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, elf_bytes.data(), sizeof(ehdr));
    if (std::memcmp(ehdr.e_ident, ELFMAG, SELFMAG) != 0 ||
        ehdr.e_ident[EI_CLASS] != ELFCLASS64 ||
        ehdr.e_shentsize != sizeof(Elf64_Shdr) ||
        ehdr.e_shnum == 0 ||
        !in_bounds(ehdr.e_shoff, static_cast<uint64_t>(ehdr.e_shnum) * sizeof(Elf64_Shdr),
                   elf_bytes.size())) {
        return false;
    }

    /* Every definition is considered, not the first one: sealed .talib internals become
     * STB_LOCAL and may share a name with an export, so a name that resolves to more than one
     * address is ambiguous and rejected. */
    bool found = false;
    uint64_t found_rva = 0;
    for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
        Elf64_Shdr sh{};
        std::memcpy(&sh, elf_bytes.data() + ehdr.e_shoff + i * sizeof(Elf64_Shdr), sizeof(sh));
        if (sh.sh_type != SHT_SYMTAB && sh.sh_type != SHT_DYNSYM) continue;
        if (sh.sh_link >= ehdr.e_shnum) continue;
        if (!in_bounds(sh.sh_offset, sh.sh_size, elf_bytes.size())) continue;

        Elf64_Shdr str_sh{};
        std::memcpy(&str_sh, elf_bytes.data() + ehdr.e_shoff + sh.sh_link * sizeof(Elf64_Shdr),
                    sizeof(str_sh));
        if (!in_bounds(str_sh.sh_offset, str_sh.sh_size, elf_bytes.size()) || str_sh.sh_size == 0) continue;
        const char *strtab = reinterpret_cast<const char *>(elf_bytes.data() + str_sh.sh_offset);
        if (strtab[str_sh.sh_size - 1] != '\0') continue;

        size_t count = static_cast<size_t>(sh.sh_size / sizeof(Elf64_Sym));
        for (size_t s = 0; s < count; ++s) {
            Elf64_Sym sym{};
            std::memcpy(&sym, elf_bytes.data() + sh.sh_offset + s * sizeof(Elf64_Sym), sizeof(sym));
            if (sym.st_shndx == SHN_UNDEF || sym.st_name >= str_sh.sh_size) continue;
            if (ELF64_ST_TYPE(sym.st_info) == STT_SECTION || ELF64_ST_TYPE(sym.st_info) == STT_FILE) continue;
            const unsigned bind = ELF64_ST_BIND(sym.st_info);
            if (globals_only && bind != STB_GLOBAL && bind != STB_WEAK) continue;
            if (globals_only && ELF64_ST_VISIBILITY(sym.st_other) != STV_DEFAULT &&
                ELF64_ST_VISIBILITY(sym.st_other) != STV_PROTECTED) continue;
            const char *name = strtab + sym.st_name;
            if (sym_name != name) continue;
            if (found && found_rva != sym.st_value) return false; /* ambiguous */
            found = true;
            found_rva = sym.st_value;
        }
    }
    if (found) out_rva = found_rva;
    return found;
}

static bool elf_patch_symbol(std::vector<uint8_t> &elf_bytes, const std::string &sym_name,
                             uint64_t offset, uint64_t value, size_t width,
                             bool error_slot, std::string &out_err) {
    if (elf_bytes.size() < sizeof(Elf64_Ehdr)) {
        out_err = "ELF too small";
        return false;
    }
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, elf_bytes.data(), sizeof(ehdr));
    if (ehdr.e_shnum == 0 || ehdr.e_shentsize != sizeof(Elf64_Shdr) ||
        !in_bounds(ehdr.e_shoff, static_cast<uint64_t>(ehdr.e_shnum) * sizeof(Elf64_Shdr),
                   elf_bytes.size())) {
        out_err = "invalid section table";
        return false;
    }

    /* Resolve the target first; a name defined at more than one place is ambiguous. */
    bool found = false;
    Elf64_Sym target{};
    for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
        Elf64_Shdr sh{};
        std::memcpy(&sh, elf_bytes.data() + ehdr.e_shoff + i * sizeof(Elf64_Shdr), sizeof(sh));
        if (sh.sh_type != SHT_SYMTAB && sh.sh_type != SHT_DYNSYM) continue;
        if (sh.sh_link >= ehdr.e_shnum || !in_bounds(sh.sh_offset, sh.sh_size, elf_bytes.size())) continue;

        Elf64_Shdr str_sh{};
        std::memcpy(&str_sh, elf_bytes.data() + ehdr.e_shoff + sh.sh_link * sizeof(Elf64_Shdr),
                    sizeof(str_sh));
        if (!in_bounds(str_sh.sh_offset, str_sh.sh_size, elf_bytes.size()) || str_sh.sh_size == 0) continue;
        const char *strtab = reinterpret_cast<const char *>(elf_bytes.data() + str_sh.sh_offset);
        if (strtab[str_sh.sh_size - 1] != '\0') continue;

        size_t count = static_cast<size_t>(sh.sh_size / sizeof(Elf64_Sym));
        for (size_t s = 0; s < count; ++s) {
            Elf64_Sym sym{};
            std::memcpy(&sym, elf_bytes.data() + sh.sh_offset + s * sizeof(Elf64_Sym), sizeof(sym));
            if (sym.st_shndx == SHN_UNDEF || sym.st_shndx >= ehdr.e_shnum ||
                sym.st_name >= str_sh.sh_size) {
                continue;
            }
            if (sym_name != (strtab + sym.st_name)) continue;
            if (found && (target.st_value != sym.st_value || target.st_shndx != sym.st_shndx)) {
                out_err = "link-time ID target symbol '" + sym_name + "' is defined more than once";
                return false;
            }
            found = true;
            target = sym;
        }
    }
    if (found) {
        {
            const Elf64_Sym &sym = target;
            Elf64_Shdr sec_sh{};
            std::memcpy(&sec_sh, elf_bytes.data() + ehdr.e_shoff + sym.st_shndx * sizeof(Elf64_Shdr),
                        sizeof(sec_sh));
            if (sec_sh.sh_type == SHT_NOBITS) {
                out_err = "link-time ID target symbol '" + sym_name + "' cannot be in SHT_NOBITS (.bss); place in .data/.rodata";
                return false;
            }
            if (ehdr.e_type != ET_REL && sym.st_value < sec_sh.sh_addr) {
                out_err = "symbol address below section start for '" + sym_name + "'";
                return false;
            }
            uint64_t sec_rel = ehdr.e_type == ET_REL ? sym.st_value : sym.st_value - sec_sh.sh_addr;
            if (offset > UINT64_MAX - sec_rel ||
                !in_bounds(sec_rel + offset, width, sec_sh.sh_size)) {
                out_err = "link-time ID target offset out of section bounds for '" + sym_name + "'";
                return false;
            }
            if (!in_bounds(sec_sh.sh_offset, sec_sh.sh_size, elf_bytes.size())) {
                out_err = "link-time ID file offset out of bounds";
                return false;
            }
            uint64_t file_off = sec_sh.sh_offset + sec_rel + offset;
            if (error_slot) {
                const auto invalid_slot = [&] {
                    if (sym.st_size != width || sec_rel % width != 0 || ehdr.e_shstrndx >= ehdr.e_shnum) return true;
                    Elf64_Shdr names{};
                    std::memcpy(&names, elf_bytes.data() + ehdr.e_shoff + ehdr.e_shstrndx * sizeof(names), sizeof(names));
                    constexpr char section_name[] = TA_SEC_ERROR_SLOTS;
                    if (!in_bounds(names.sh_offset, names.sh_size, elf_bytes.size()) ||
                        !in_bounds(sec_sh.sh_name, sizeof(section_name), names.sh_size) ||
                        std::memcmp(elf_bytes.data() + names.sh_offset + sec_sh.sh_name, section_name,
                                    sizeof(section_name)) != 0) return true;
                    const uint64_t zero = 0;
                    return std::memcmp(elf_bytes.data() + file_off, &zero, width) != 0;
                };
                if (invalid_slot()) {
                    out_err = "expected an unassigned error slot for '" + sym_name + "'";
                    return false;
                }
            }
            for (size_t b = 0; b < width; ++b) {
                elf_bytes[static_cast<size_t>(file_off) + b] = static_cast<uint8_t>((value >> (b * 8)) & 0xFFu);
            }
            return true;
        }
    }

    out_err = "link-time ID target symbol not found: " + sym_name;
    return false;
}

bool elf_patch_symbol_u64(std::vector<uint8_t> &elf_bytes, const std::string &sym_name,
                          uint64_t offset, uint64_t value, std::string &out_err) {
    return elf_patch_symbol(elf_bytes, sym_name, offset, value, sizeof(value), false, out_err);
}

bool elf_assign_error_slot(std::vector<uint8_t> &elf_bytes, const std::string &sym_name,
                           uint32_t value, std::string &out_err) {
    if (value == 0) {
        out_err = "error slot ID must be nonzero";
        return false;
    }
    return elf_patch_symbol(elf_bytes, sym_name, 0, value, sizeof(value), true, out_err);
}

bool elf_upsert_sections(const std::vector<uint8_t> &in_elf,
                         const std::vector<ElfAddedSection> &sections,
                         std::vector<uint8_t> &out_elf,
                         std::string &out_err) {
    if (in_elf.size() < sizeof(Elf64_Ehdr)) {
        out_err = "input file too small for ELF64 header";
        return false;
    }
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, in_elf.data(), sizeof(ehdr));
    if (std::memcmp(ehdr.e_ident, ELFMAG, SELFMAG) != 0 ||
        ehdr.e_ident[EI_CLASS] != ELFCLASS64 ||
        ehdr.e_ident[EI_DATA] != ELFDATA2LSB ||
        (ehdr.e_type != ET_DYN && ehdr.e_type != ET_REL) ||
        ehdr.e_machine != EM_X86_64) {
        out_err = "input is not a little-endian x86-64 ELF64 ET_DYN/ET_REL";
        return false;
    }
    if (ehdr.e_shnum == 0 || ehdr.e_shentsize != sizeof(Elf64_Shdr) ||
        ehdr.e_shstrndx >= ehdr.e_shnum ||
        !in_bounds(ehdr.e_shoff, static_cast<uint64_t>(ehdr.e_shnum) * sizeof(Elf64_Shdr),
                   in_elf.size())) {
        out_err = "invalid ELF64 section header table";
        return false;
    }

    std::vector<Elf64_Shdr> shdrs(ehdr.e_shnum);
    std::memcpy(shdrs.data(), in_elf.data() + ehdr.e_shoff,
                static_cast<size_t>(ehdr.e_shnum) * sizeof(Elf64_Shdr));

    // Copy by value: `shdrs` grows via push_back below, which would invalidate a reference.
    const Elf64_Shdr old_shstr_hdr = shdrs[ehdr.e_shstrndx];
    if (!in_bounds(old_shstr_hdr.sh_offset, old_shstr_hdr.sh_size, in_elf.size()) ||
        old_shstr_hdr.sh_size == 0) {
        out_err = "invalid .shstrtab section";
        return false;
    }

    std::vector<uint8_t> new_shstrtab(
        in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr_hdr.sh_offset),
        in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr_hdr.sh_offset + old_shstr_hdr.sh_size));
    if (new_shstrtab.back() != '\0') {
        new_shstrtab.push_back('\0');
    }

    out_elf = in_elf;

    auto align8 = [&]() {
        while (out_elf.size() % 8 != 0) out_elf.push_back(0);
    };

    const char *old_shstr = reinterpret_cast<const char *>(in_elf.data() + old_shstr_hdr.sh_offset);

    for (const auto &sec : sections) {
        align8();
        Elf64_Off data_off = out_elf.size();
        out_elf.insert(out_elf.end(), sec.data.begin(), sec.data.end());

        int existing_idx = -1;
        for (size_t i = 1; i < shdrs.size(); ++i) {
            if (i < ehdr.e_shnum && shdrs[i].sh_name < old_shstr_hdr.sh_size) {
                if (sec.name == (old_shstr + shdrs[i].sh_name)) {
                    existing_idx = static_cast<int>(i);
                    break;
                }
            }
        }

        if (existing_idx >= 0) {
            shdrs[static_cast<size_t>(existing_idx)].sh_type = sec.sh_type;
            shdrs[static_cast<size_t>(existing_idx)].sh_flags = sec.sh_flags;
            shdrs[static_cast<size_t>(existing_idx)].sh_offset = data_off;
            shdrs[static_cast<size_t>(existing_idx)].sh_size = sec.data.size();
            shdrs[static_cast<size_t>(existing_idx)].sh_addralign = 8;
        } else {
            Elf64_Word name_off = static_cast<Elf64_Word>(new_shstrtab.size());
            new_shstrtab.insert(new_shstrtab.end(), sec.name.begin(), sec.name.end());
            new_shstrtab.push_back('\0');

            Elf64_Shdr nsh{};
            nsh.sh_name = name_off;
            nsh.sh_type = sec.sh_type;
            nsh.sh_flags = sec.sh_flags;
            nsh.sh_offset = data_off;
            nsh.sh_size = sec.data.size();
            nsh.sh_addralign = 8;
            shdrs.push_back(nsh);
        }
    }

    align8();
    shdrs[ehdr.e_shstrndx].sh_offset = out_elf.size();
    shdrs[ehdr.e_shstrndx].sh_size = new_shstrtab.size();
    out_elf.insert(out_elf.end(), new_shstrtab.begin(), new_shstrtab.end());

    align8();
    ehdr.e_shoff = out_elf.size();
    ehdr.e_shnum = static_cast<Elf64_Half>(shdrs.size());
    size_t sht_bytes = shdrs.size() * sizeof(Elf64_Shdr);
    size_t sht_pos = out_elf.size();
    out_elf.resize(sht_pos + sht_bytes);
    std::memcpy(out_elf.data() + sht_pos, shdrs.data(), sht_bytes);

    std::memcpy(out_elf.data(), &ehdr, sizeof(ehdr));
    return true;
}

} // namespace ta_tools
