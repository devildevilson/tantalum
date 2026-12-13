// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#ifndef TA_TOOLS_ELF_SYMBOLS_HPP
#define TA_TOOLS_ELF_SYMBOLS_HPP

#include <cstdint>
#include <string>
#include <vector>

namespace ta_tools {

// The global and weak symbols of an ELF64 relocatable object (a .taobj or .talib): those it
// defines and those it leaves undefined. False if the bytes are not such an object.
bool elf_global_symbols(const std::vector<uint8_t> &elf, std::vector<std::string> &defined,
                        std::vector<std::string> &undefined);

} // namespace ta_tools

#endif // TA_TOOLS_ELF_SYMBOLS_HPP
