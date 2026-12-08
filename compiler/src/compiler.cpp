// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "ta_compiler/compiler.hpp"

#include "codegen_llvm.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include "sema.hpp"

namespace ta_comp {

compile_output compile_source(const std::string &source, const compile_options &opts) {
  compile_output out;

  auto lex = lex_source(source);
  if (!lex.ok()) {
    out.error = "lex error: " + lex.error;
    return out;
  }

  auto parsed = parse_tokens(lex.tokens);
  if (!parsed.ok()) {
    out.error = "parse error: " + parsed.error;
    return out;
  }

  auto sema = analyze_module(parsed.mod, opts.include_tests);
  if (!sema.ok()) {
    out.error = "sema error: " + sema.error;
    return out;
  }

  return emit_llvm_taobj(sema, opts);
}

} // namespace ta_comp
