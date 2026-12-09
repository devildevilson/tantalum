// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_TOKEN_HPP
#define TA_COMPILER_TOKEN_HPP

#include <cstdint>
#include <string>

namespace ta_comp {

struct source_loc {
  uint32_t line = 1;
  uint32_t col = 1;
  uint32_t file_id = 0; // 0 = primary source, 1..N = extra_sources / imported source modules
};

enum class token_kind {
  eof,
  semi, // explicit ';' or ASI-inserted virtual ';'

  ident,
  int_lit,
  float_lit,
  string_lit,
  char_lit,

  // Keywords
  kw_module,
  kw_import,
  kw_mod,
  kw_using,
  kw_namespace,
  kw_export,
  kw_abi,
  kw_as,
  kw_fn,
  kw_ctor,
  kw_dtor,
  kw_copy,
  kw_swap,
  kw_default,
  kw_delete,
  kw_class,
  kw_union,
  kw_interface,
  kw_from,
  kw_impl,
  kw_mut,
  kw_ref,
  kw_move,
  kw_const,
  kw_static,
  kw_unsafe,
  kw_fn_ptr,
  kw_any,
  kw_type,
  kw_meta,
  kw_enum,
  kw_pure,
  kw_vaargs,
  kw_vatypes,
  kw_match,
  kw_is,
  kw_array,
  kw_error,
  kw_variant,
  kw_view,
  kw_unique,
  kw_shared,
  kw_runtime,
  kw_if,
  kw_else,
  kw_or,
  kw_while,
  kw_for,
  kw_do,
  kw_with,
  kw_return,
  kw_break,
  kw_continue,
  kw_defer,
  kw_errdefer,
  kw_true,
  kw_false,
  kw_null,
  kw_self,
  kw_this,
  kw_test,

  // Punctuation & operators
  lparen,     // (
  rparen,     // )
  lbrace,     // {
  rbrace,     // }
  lbracket,   // [
  rbracket,   // ]
  comma,      // ,
  colon,      // :
  colon_colon,// ::
  colon_eq,   // :=
  dot,        // .
  dot_dot,    // ..
  dot_dot_eq, // ..=
  dot_dot_dot,// ...
  eq,         // =
  eq_eq,      // ==
  bang,       // !
  bang_eq,    // !=
  tilde,      // ~
  question,   // ?
  lt,         // <
  lt_eq,      // <=
  gt,         // >
  gt_eq,      // >=
  plus,       // +
  plus_eq,    // +=
  minus,      // -
  minus_eq,   // -=
  star,       // *
  star_eq,    // *=
  slash,      // /
  slash_eq,   // /=
  percent,    // %
  percent_eq, // %=
  amp,        // &
  amp_eq,     // &=
  amp_amp,    // &&
  pipe,       // |
  pipe_eq,    // |=
  pipe_pipe,  // ||
  caret,      // ^
  caret_eq,   // ^=
  shl,        // <<
  shl_eq,     // <<=
  shr,        // >>
  shr_eq      // >>=
};

struct token {
  token_kind kind = token_kind::eof;
  std::string text;
  uint64_t int_val = 0;
  double float_val = 0.0;
  source_loc loc;
  bool is_virtual_semi = false;
  std::string lit_prefix; // optional prefix on string_lit / char_lit (e.g. "c8", "r", "rc16", "u8")
};

const char *token_kind_name(token_kind k);

} // namespace ta_comp

#endif // TA_COMPILER_TOKEN_HPP
