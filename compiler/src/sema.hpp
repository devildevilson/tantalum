// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_SEMA_HPP
#define TA_COMPILER_SEMA_HPP

#include "ast.hpp"

#include <cstdint>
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
  tuple_t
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
  uint32_t size = 0;
  uint32_t align = 1;
  std::vector<sem_field> fields; // for class_t & tuple_t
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
  uint32_t field_index = 0;
  std::string resolved_symbol;
};

struct stmt_info {
  uint32_t var_type_id = 0;
  std::vector<uint32_t> destr_type_ids;
};

struct sema_result {
  std::string module_name;
  std::vector<sem_type> types;
  std::vector<sem_fn> functions;
  // Per-function expression & statement annotations (keyed by elf_symbol so
  // monomorphized specializations of the same AST body get distinct types!)
  std::unordered_map<std::string, std::unordered_map<const expr *, expr_info>> fn_expr_info;
  std::unordered_map<std::string, std::unordered_map<const stmt *, stmt_info>> fn_stmt_info;
  std::string error;

  bool ok() const { return error.empty(); }
};

bool is_signed_int(sem_type_kind k);
bool is_unsigned_int(sem_type_kind k);
bool is_int_type(sem_type_kind k);
bool is_float_type(sem_type_kind k);
bool is_numeric_type(sem_type_kind k);

sema_result analyze_module(const module_ast &ast, bool include_tests);

} // namespace ta_comp

#endif // TA_COMPILER_SEMA_HPP
