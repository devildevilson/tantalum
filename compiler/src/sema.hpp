// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_SEMA_HPP
#define TA_COMPILER_SEMA_HPP

#include "ast.hpp"
#include "ta_compiler/compiler.hpp"

#include <array>
#include <cstdint>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

namespace ta_comp {

enum class sem_type_kind {
  unit,
  bool_t,
  i8, u8, i16, u16, i32, u32, i64, u64,
  f32, f64,
  usize, isize,
  pointer,
  error_t,
  class_t,
  tuple_t,
  view_t,
  array_t
};

struct ct_const_val {
  uint32_t type_id = 0;
  int64_t int_val = 0;
  double float_val = 0.0;
  bool bool_val = false;
};

struct sem_field {
  std::string name;
  uint32_t type_id = 0;
  uint32_t offset = 0;
  bool is_mut = false;
};

struct sem_type {
  sem_type_kind kind = sem_type_kind::unit;
  std::string name;
  std::string abi_profile;
  bool has_explicit_abi = false;
  std::string export_block;
  std::string export_name;
  uint32_t size = 0;
  uint32_t align = 1;
  uint32_t elem_type_id = 0;   // view_t & array_t
  bool is_mut_view = false;    // view(mut T) vs view(T)
  uint64_t array_len = 0;      // array(T, N)
  std::vector<sem_field> fields; // for class_t, tuple_t, view_t
  std::set<std::string> implemented_ifaces; // verified interfaces for class_t
};

struct sem_param {
  std::string name;
  uint32_t type_id = 0;
  bool is_mut = false;
  bool is_this = false;
};

struct sem_fn {
  std::string source_name;  // logical name
  std::string elf_symbol;   // unique ELF symbol name
  std::string export_block; // non-empty if exported (e.g. "v1")
  std::string export_abi;   // e.g. "std", "C"
  std::string export_name;  // name inside export block
  std::string owner_class;
  std::vector<sem_param> params;
  uint32_t ret_type_id = 0;
  const std::vector<stmt_ptr> *body = nullptr;
  bool is_test = false;
  std::string test_title;
  bool is_extern = false;
  bool is_lib_import = false;
  bool is_used = false;
  std::string import_alias;
  std::string import_block;
  std::array<uint8_t, 32> import_api_hash{};
  uint32_t import_fn_idx = 0;
  std::string import_fn_name;
  std::unordered_map<std::string, uint32_t> ct_types;
  std::unordered_map<std::string, ct_const_val> ct_consts;
};

struct sem_import_req {
  std::string alias;
  std::string block;
  std::array<uint8_t, 32> expected_api_hash{};
  uint32_t fn_idx = 0;
  std::string fn_name;
  std::string local_sym;
};

enum class expr_builtin_op {
  none,
  view_from_agg,   // arr.view() / arr.view_mut() / tup.view() / tup.view_mut()
  view_to_ro,      // mut_view.view()
  view_slice,      // v.slice(start, end)
  unsafe_view,     // unsafe_view(T, ptr, len)
  unsafe_view_mut, // unsafe_view_mut(T, ptr, len)
  sizeof_op,
  alignof_op
};

struct expr_info {
  uint32_t type_id = 0;
  bool is_const_int = false;
  int64_t const_int = 0;
  bool is_const_float = false;
  double const_float = 0.0;
  bool is_const_bool = false;
  bool const_bool = false;
  bool is_scalar_cast = false;
  bool is_assert = false;
  bool is_method_call = false;
  bool is_tuple_ctor = false;
  bool is_array_lit = false;
  bool is_const_field = false; // e.g. arr.len / tup.len
  expr_builtin_op builtin = expr_builtin_op::none;
  uint32_t field_index = 0;
  uint32_t target_elem_tid = 0; // for unsafe_view / index
  std::string resolved_symbol;
  std::vector<uint32_t> runtime_arg_indices; // call arg indices passed at runtime
  std::vector<bool> runtime_arg_is_mut;      // pass arg by pointer (mut borrow)
};

struct stmt_info {
  uint32_t var_type_id = 0;
  std::vector<uint32_t> destr_type_ids;
  int const_if_taken = 0; // 0=runtime, 1=then, 2=else
  uint32_t iter_src_tid = 0;
  uint32_t iter_elem_tid = 0;
};

struct sema_result {
  std::string module_name;
  std::vector<sem_type> types;
  std::vector<sem_fn> functions;
  std::vector<sem_import_req> import_reqs;
  // Per-function expression & statement annotations (keyed by elf_symbol so
  // monomorphized specializations of the same AST body get distinct types!)
  std::unordered_map<std::string, std::unordered_map<const expr *, expr_info>> fn_expr_info;
  std::unordered_map<std::string, std::unordered_map<const stmt *, stmt_info>> fn_stmt_info;
  std::string error;

  bool ok() const { return error.empty(); }
};

struct resolved_source_module {
  std::string mod_name;
  module_ast ast;
};

struct sema_context {
  std::string target_triplet = "linux-x86_64-v1";
  const std::vector<imported_export_input> *library_exports = nullptr;
  const std::vector<resolved_source_module> *source_modules = nullptr;
};

bool is_signed_int(sem_type_kind k);
bool is_unsigned_int(sem_type_kind k);
bool is_int_type(sem_type_kind k);
bool is_float_type(sem_type_kind k);
bool is_numeric_type(sem_type_kind k);

sema_result analyze_module(const module_ast &ast, bool include_tests, const sema_context &ctx = {});

} // namespace ta_comp

#endif // TA_COMPILER_SEMA_HPP
