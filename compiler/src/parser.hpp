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

// A function declared in an `export` block and defined outside of it is that export: its
// definition takes the block and its `abi`, and a default value written only in the
// declaration. Run on a whole module, after its files are merged.
void bind_export_declarations(module_ast &m);

} // namespace ta_comp

#endif // TA_COMPILER_PARSER_HPP
