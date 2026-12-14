// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_AST_HPP
#define TA_COMPILER_AST_HPP

#include "token.hpp"

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace ta_comp {

struct type_expr;
struct expr;
struct stmt;
struct fn_decl;

using type_ptr = std::unique_ptr<type_expr>;
using expr_ptr = std::unique_ptr<expr>;
using stmt_ptr = std::unique_ptr<stmt>;

enum class type_expr_kind {
  named,    // i32, point, self, number, ...
  any_t,      // any
  type_kw,    // type
  vatypes_kw, // vatypes
  as_param,   // as a
  tuple,    // {i32, f64}
  view,     // view(T) or view(mut T)
  array,    // array(T, N)
  applied,  // my_box(i32), ring(T, N), container(i32)
  variant,    // variant(T, error)
  ref_t,      // ref T | ref mut T | mut ref T
  unique,       // unique T
  shared,       // shared T
  runtime_iface,// runtime I | runtime mut I
  typeof_t,     // ta::typeof(expr)
  index_t,      // Ts[i]
  meta_type_t,  // f.type, m.ret_type, (meta foo).ret_type
  flags_t,      // flags(E)
  ternary_t,    // cond ? A : B in type position
  fn_any_t,         // fn (any callable interface constraint)
  fn_iface_t,       // fn(P...) : R | pure fn(P...) : R
  fn_ptr_t,         // thin 8-byte function pointer: fn_ptr(P...) : R
  infer_type_param  // T : type nested inside view(T : type), array(T : type, ...), my_box(T : type), etc.
};

struct type_arg {
  bool is_expr = false;
  type_ptr type;
  expr_ptr expr_val;
};

struct type_expr {
  type_expr_kind kind = type_expr_kind::named;
  source_loc loc;
  std::string name;              // named / as_param target / applied template name
  bool is_mut = false;           // view(mut T) / runtime mut I
  bool is_pure = false;          // pure fn(...) : R
  std::vector<type_ptr> args;    // tuple elems / view elem / array elem / variant alts / unique inner / fn params
  std::vector<bool> fn_param_is_mut; // for fn_iface_t parameter mutability
  type_ptr fn_ret_type;          // for fn_iface_t return type (nullptr => unit)
  std::vector<expr_ptr> expr_args; // array length expr
  std::vector<type_arg> app_args;  // applied template args (types or const exprs)
  std::vector<std::string> field_names; // optional named tuple type fields `{a : i32, b : f64}`
};

enum class expr_kind {
  int_lit,
  float_lit,
  bool_lit,
  null_lit,
  string_lit,
  char_lit,
  ident,
  this_expr,
  tuple_lit,  // {e1, e2}
  unary,      // -e, !e
  move_expr,  // move x
  binary,     // a + b, a == b, ...
  in_op,      // flag in mask
  ternary,    // cond ? then_e : else_e
  or_else,    // expr or fallback | expr or return [err] | expr or { ... }
  is_type,    // a is f64, a is number, T is my_iface
  type_value, // view(mut i32), array(i32, 4), etc. passed as `type` argument
  type_ctor,  // explicit MyClass{...} construction
  meta_expr,  // meta T / meta fn / meta(X)
  lambda,     // fn [captures](params) : R { body }
  call,             // f(a, b) or i64(x)
  field,            // x.f or x.0
  index,            // x[i]
  spread,           // ...tup in call args or tuple literal
  default_arg_expr, // `default` in call args `foo(1, default, 3)`
  infer_const_param // N : const usize nested inside array(T : type, N : const usize) / ring(T, N : const usize)
};

struct expr {
  expr_kind kind = expr_kind::int_lit;
  source_loc loc;
  uint64_t int_val = 0;
  double float_val = 0.0;
  bool bool_val = false;
  std::string text;          // ident / string_lit / char_lit / field name
  std::string lit_prefix;    // optional prefix on string_lit / char_lit (e.g. "c8", "r", "rc16")
  token_kind op = token_kind::eof;
  expr_ptr lhs;
  expr_ptr rhs;
  expr_ptr else_expr;        // for ternary
  bool or_is_return = false; // for or_else: `expr or return [rhs]`
  bool or_is_block = false;  // for or_else: `expr or { or_body }`
  std::vector<stmt_ptr> or_body;
  type_ptr target_type;      // for is_type / type_value / type_ctor
  std::vector<expr_ptr> elems; // tuple_lit / call args / type_ctor args
  std::vector<std::string> elem_names; // optional named tuple elements `{b := 10}`
  std::shared_ptr<fn_decl> lambda_fn;  // for expr_kind::lambda
};

enum class stmt_kind {
  var_decl,      // a := expr | a : mut = expr | a : T = expr | a : mut T = expr
  local_fn,      // fn counter [mut n : i32 = 0] () : i32 { ... }
  tuple_destr,       // {a, b} := expr | {a : mut, b} := expr
  destructure_assign,// {a, b} = expr
  assign,            // lhs = rhs (or +=, -=, *=, /=, %=, <<=, >>=)
  expr_stmt,
  return_stmt,
  if_stmt,
  match_stmt,
  while_stmt,
  for_range,         // for i := start..end { ... } or ..=
  for_each,          // for x := container { ... } or const for x := tup { ... }
  for_c,             // for init; cond; step { ... }
  defer_stmt,        // defer { ... } | errdefer { ... } | defer stmt
  unsafe_block,      // unsafe { ... }
  static_decl,       // static hits : mut i32 = 0 (inside function body, exposed as fn_name::hits)
  do_block,          // do { ... }
  with_stmt,     // with allocator = impl { ... }
  break_stmt,
  continue_stmt
};

struct match_arm {
  source_loc loc;
  bool is_else = false;
  bool is_value_arm = false;
  type_ptr type;       // variant/enum/error-path arm when !is_else && !is_value_arm
  expr_ptr value_expr; // integer/char/error literal arm when is_value_arm == true
  std::vector<stmt_ptr> body;
};

struct stmt {
  stmt_kind kind = stmt_kind::expr_stmt;
  source_loc loc;
  std::string name;             // var_decl / for_range / for_each loop var
  std::vector<std::string> names; // tuple_destr / destructure_assign names
  std::vector<bool> names_mut;  // per-binding mutability in `{a : mut, b} := expr`
  bool is_mut = false;
  bool is_const_if = false;     // `const if ...`
  bool is_const_for = false;    // `const for ...`
  bool with_remainder = false; // parser lowers the rest of the block into this statement
  bool is_errdefer = false;     // `errdefer` vs `defer`
  type_ptr type;                // optional explicit type in var_decl
  expr_ptr expr1;               // init / cond / lhs / return val / range start / iterable / match subject
  expr_ptr expr2;               // rhs / range end
  stmt_ptr init_stmt;           // for_c init statement
  stmt_ptr step_stmt;           // for_c step statement
  token_kind assign_op = token_kind::eq;
  bool range_inclusive = false;
  std::vector<stmt_ptr> body;
  std::vector<stmt_ptr> else_body;
  std::vector<match_arm> match_arms;
  std::shared_ptr<fn_decl> local_fn_decl; // for stmt_kind::local_fn
};

enum class capture_kind {
  by_val,      // [x] or [mut x]
  by_move,     // [move x]
  by_ref,      // [&x]
  init_field,  // [n := expr] | [mut n := expr] | [n : T = expr] | [mut n : T = expr]
  default_val, // [=]
  default_ref  // [&]
};

struct capture_decl {
  source_loc loc;
  capture_kind kind = capture_kind::by_val;
  std::string name;
  bool is_mut = false;
  type_ptr type;
  expr_ptr init;
};

struct param_decl {
  source_loc loc;
  std::string name;
  bool is_mut = false;
  bool is_copy = false;
  bool is_move = false;
  bool is_const = false;
  bool is_type_param = false;
  bool is_vaargs = false;
  bool is_vatypes = false;
  bool is_this = false;
  type_ptr type;
  expr_ptr default_expr; // optional default value `port : u16 = 8080` / `N : const usize = 16`
  type_ptr default_type; // optional default type `T : type = i32`
};

struct field_decl {
  source_loc loc;
  std::string name;
  bool is_mut = false;
  type_ptr type;
  expr_ptr default_expr; // optional default value `a : i32 = 4`
};

// A body kept in a module representation and read when it is first needed. `src` is null once
// the body is in place (or when it never was elsewhere).
struct lazy_body_source {
  virtual ~lazy_body_source() = default;
  virtual bool load(uint32_t index, std::vector<stmt_ptr> &out, std::string &error) = 0;
  virtual std::string where() const = 0; // the file, for a diagnostic
};
struct lazy_body {
  std::shared_ptr<lazy_body_source> src;
  uint32_t index = 0;
};

struct fn_decl {
  source_loc loc;
  std::string name;
  std::string owner_class;   // non-empty for methods inside class/impl
  std::string export_block;  // non-empty if exported (e.g. "v1")
  std::string export_abi;    // e.g. "std", "C"
  std::string ns_prefix;     // namespace prefix if inside namespace
  std::vector<capture_decl> captures; // optional `[...]` captures on stateful fn / lambda
  std::vector<param_decl> params;
  type_ptr ret_type;         // nullptr => unit
  std::vector<stmt_ptr> body;
  lazy_body lazy;            // the body, until it is read from a module representation
  bool has_body = true;
  bool is_dtor = false;
  bool is_ctor = false;
  bool is_copy = false;
  bool is_move = false;
  bool is_swap = false;
  bool is_const_fn = false;
  bool is_pure = false;
  bool is_unsafe = false;
  bool is_literal_op = false;
  std::string literal_prefix; // for `fn operator <prefix>(s : view(u8)) : R`
  bool is_deleted = false;
  bool is_defaulted = false;
};

struct interface_decl {
  source_loc loc;
  std::string name;
  std::string ns_prefix;
  std::string export_block;
  std::vector<param_decl> template_params;
  std::vector<type_ptr> parents;
  std::vector<field_decl> fields;
  std::vector<fn_decl> methods;
};

struct class_decl {
  source_loc loc;
  std::string name;
  std::string ns_prefix;
  std::string export_block;
  std::string export_abi;
  std::string abi_profile = "native";
  bool has_explicit_abi = false;
  bool is_union = false;
  std::vector<param_decl> template_params;
  type_ptr from_iface;               // non-null for `class C from I` or `class C from I(T)`
  std::vector<type_ptr> ifaces;      // `class C : I1, I2(T)`
  std::vector<field_decl> fields;
  std::vector<fn_decl> methods;
};

struct impl_decl {
  std::string ns_prefix;
  std::string export_block;
  bool current_scope = false;
  source_loc loc;
  std::string class_name;
  std::vector<param_decl> template_params; // `impl my_box(T : type)`
  std::vector<fn_decl> methods;
};

struct using_decl {
  source_loc loc;
  std::string alias;
  std::string ns_prefix;
  std::string export_block;
  type_ptr target;
};

struct import_decl {
  source_loc loc;
  bool is_source_mod = false;   // `import mod foo` vs `import lib::v1`
  bool is_logical_path = false; // `import <family>/<name>[::<ns_or_export>] [as alias]`
  std::string primary;          // lib, mod, or logical `<family>/<name>`
  std::string block;            // optional export block or namespace after `::`
  std::string alias;            // explicit `as alias` or default last segment
};

struct enum_variant_decl {
  source_loc loc;
  std::string name;
  expr_ptr value_expr; // optional explicit value
};

struct enum_decl {
  source_loc loc;
  std::string name;
  std::string ns_prefix;
  std::string export_block;
  bool is_flags = false;
  type_ptr underlying_type; // optional `: u8` / `: u32`
  std::vector<enum_variant_decl> variants;
};

struct error_decl {
  source_loc loc;
  std::string path; // e.g. "oom" or "parse::eof"
  std::string ns_prefix;
  std::string export_block;
};

struct const_decl {
  source_loc loc;
  std::string name;
  std::string ns_prefix;
  std::string export_block;
  type_ptr type; // optional explicit type (`pi : const f64 = ...` or `pi : const = ...`)
  expr_ptr init;
};

struct static_decl {
  source_loc loc;
  std::string name;
  std::string ns_prefix;
  std::string export_block;
  bool is_mut = false;
  type_ptr type;
  expr_ptr init;
};

struct test_decl {
  source_loc loc;
  std::string name;
  std::vector<stmt_ptr> body;
  lazy_body lazy;
};

struct module_ast {
  std::string module_name;
  std::vector<std::string> source_files; // indexed by source_loc::file_id
  std::vector<import_decl> imports;
  std::vector<using_decl> usings;
  std::vector<error_decl> errors;
  std::vector<const_decl> consts;
  std::vector<static_decl> statics;
  std::vector<enum_decl> enums;
  std::vector<interface_decl> interfaces;
  std::vector<class_decl> classes;
  std::vector<std::string> export_blocks; // qualified names, including empty blocks
  std::vector<impl_decl> impls;
  std::vector<fn_decl> functions;
  std::vector<test_decl> tests;
  // Re-exported symbols inside `export v1 abi(std) { detail::helper }`
  struct reexport {
    source_loc loc;
    std::string block_name;
    std::string abi_profile;
    std::string target_name;
  };
  std::vector<reexport> reexports;

  // Top-level `const if <cond> { ... } else { ... }`
  struct top_if_const {
    source_loc loc;
    expr_ptr cond;
    std::unique_ptr<module_ast> then_mod;
    std::unique_ptr<module_ast> else_mod;
  };
  std::vector<top_if_const> top_if_consts;
};

} // namespace ta_comp

#endif // TA_COMPILER_AST_HPP
