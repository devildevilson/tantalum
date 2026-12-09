// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_LEXER_HPP
#define TA_COMPILER_LEXER_HPP

#include "token.hpp"

#include <string>
#include <vector>

namespace ta_comp {

struct lex_result {
  std::vector<token> tokens;
  std::string error;
  bool ok() const { return error.empty(); }
};

lex_result lex_source(const std::string &src, uint32_t file_id = 0);

} // namespace ta_comp

#endif // TA_COMPILER_LEXER_HPP
