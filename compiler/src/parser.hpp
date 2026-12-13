// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_PARSER_HPP
#define TA_COMPILER_PARSER_HPP

#include "ast.hpp"
#include "token.hpp"

#include <string>
#include <vector>

namespace ta_comp {

struct parse_result {
  module_ast mod;
  std::string error;
  bool ok() const { return error.empty(); }
};

parse_result parse_tokens(const std::vector<token> &tokens);

// Resolve out-of-line implementations after merging the files of the module.
std::string bind_implementations(module_ast &m);

} // namespace ta_comp

#endif // TA_COMPILER_PARSER_HPP
