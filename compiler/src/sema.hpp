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
  array_t,
  variant_t,
  unique_t,
  shared_t,
  runtime_iface_t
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
  const expr *default_expr = nullptr; // optional default value `a : i32 = 4`
};

struct sem_ctor_info {
  std::string elf_symbol;
  std::vector<uint32_t> param_types;
  std::vector<bool> param_is_mut;
  std::vector<bool> param_is_move;
  bool returns_error = false;
  bool is_deleted = false;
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
  std::vector<uint32_t> variant_alts; // variant(T0, T1, ...)
  uint8_t variant_tag_bytes = 0;      // 0, 1, 2, or 4
  uint32_t variant_payload_off = 0;
  uint32_t variant_payload_size = 0;
  uint32_t shared_payload_off = 0;    // shared_t: offset of T inside [strong_count|deleter|T]
  uint32_t shared_block_size = 0;     // shared_t: total heap block size
  uint32_t shared_block_align = 8;    // shared_t: total heap block alignment
  uint32_t runtime_iface_idx = 0;     // runtime_iface_t: index into sema_result::ifaces
  uint8_t runtime_own = 0;            // runtime_iface_t: ta_runtime_iface_ownership_t
  std::string dtor_symbol;            // class_t custom dtor ELF symbol
  bool dtor_returns_error = false;    // class_t custom dtor returns `error`
  std::vector<sem_ctor_info> ctors;   // class_t custom constructors
  bool default_ctor_deleted = false;
  bool has_custom_default_ctor = false;
  std::string default_ctor_symbol;
  bool default_ctor_returns_error = false;
  bool copy_deleted = false;
  std::string copy_symbol;
  bool move_deleted = false;
  std::string move_symbol;
  bool can_default_construct = true;
  bool needs_drop = false;            // transitive RAII drop needed
  bool drop_has_error = false;        // transitive drop_effect == error
  bool is_move_only = false;          // transitive move-only ownership
  std::vector<sem_field> fields; // for class_t, tuple_t, view_t
  std::set<std::string> implemented_ifaces; // verified interfaces for class_t
};

struct sem_param {
  std::string name;
  uint32_t type_id = 0;
  bool is_mut = false;
  bool is_move = false;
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
  bool is_ctor = false;
  bool is_copy = false;
  bool is_move = false;
  uint32_t ctor_class_tid = 0;
  std::vector<bool> ctor_field_auto_default; // fields pre-initialized from default_expr before ctor body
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

struct sem_error_def {
  std::string source_name;
  std::string path;
  std::string export_block;
  std::string slot_symbol;
};

struct sem_import_req {
  std::string alias;
  std::string block;
  std::array<uint8_t, 32> expected_api_hash{};
  uint32_t fn_idx = 0;
  std::string fn_name;
  std::string local_sym;
};

struct sem_iface_method {
  std::string name;
  bool receiver_mut = false;
  std::vector<uint32_t> param_types;
  std::vector<bool> param_is_mut;
  std::vector<bool> param_is_move;
  uint32_t ret_type = 0;
};

struct sem_iface {
  std::string name;
  std::string export_block;
  std::string export_name;
  std::vector<sem_field> fields;
  std::vector<sem_iface_method> methods;
};

struct sem_witness {
  uint32_t class_tid = 0;
  uint32_t iface_idx = 0;
  std::string global_sym;
  std::vector<uint64_t> field_offsets;
  std::vector<std::string> method_symbols;
};

enum class expr_builtin_op {
  none,
  view_from_agg,      // arr.view() / arr.view_mut() / tup.view() / tup.view_mut()
  view_to_ro,         // mut_view.view()
  view_slice,         // v.slice(start, end)
  unsafe_view,        // unsafe_view(T, ptr, len)
  unsafe_view_mut,    // unsafe_view_mut(T, ptr, len)
  make_unique,        // unique(T, init)
  make_shared,        // shared(T, init)
  smart_get,          // u.get() / s.get()
  shared_clone,       // s.clone()
  shared_strong_count,// s.strong_count()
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
  bool is_ctor_call = false;       // calls custom ctor `resolved_symbol`
  bool ctor_returns_error = false; // custom ctor returns `error` -> expression produces variant(C, error)
  bool is_all_fields_ctor = false; // builds class fields from field_arg_indices / defaults
  uint32_t ctor_class_tid = 0;
  std::vector<uint32_t> field_arg_indices; // per-field arg index into e->elems (UINT32_MAX = default)
  bool is_const_field = false; // e.g. arr.len / tup.len / Ts.len
  bool is_error_slot = false;  // global u32 error slot in .ta.error_slots
  bool is_fn_args_tuple = false; // built-in `args` tuple
  bool is_runtime_variant_is = false; // `v is T` on variant
  bool is_smart_deref = false; // auto-deref through unique T / shared T
  bool is_runtime_field = false; // dynamic field access through runtime I
  bool is_runtime_method = false; // dynamic method call through runtime I
  uint32_t runtime_iface_idx = 0; // iface index for runtime field/method
  bool uses_with_alloc = false; // make_unique / make_shared bound to `with allocator = impl`
  uint32_t with_alloc_tid = 0;
  uint32_t with_alloc_ret_tid = 0;
  std::string with_alloc_fn_sym;
  std::string with_free_fn_sym;
  uint32_t variant_alt_index = 0;
  expr_builtin_op builtin = expr_builtin_op::none;
  uint32_t field_index = 0;
  uint32_t target_elem_tid = 0; // for unsafe_view / index / make_unique / make_shared
  std::string resolved_symbol;
  std::vector<uint32_t> runtime_arg_indices; // call arg indices passed at runtime
  std::vector<bool> runtime_arg_is_mut;      // pass arg by pointer (mut borrow)
  // For `vaargs` calls: if va_param_slot != UINT32_MAX, arguments [va_arg_start .. va_arg_start+va_arg_count)
  // are packed into a tuple of type `va_tuple_tid` at runtime parameter position `va_param_slot`.
  uint32_t va_param_slot = UINT32_MAX;
  uint32_t va_arg_start = 0;
  uint32_t va_arg_count = 0;
  uint32_t va_tuple_tid = 0;
};

struct const_for_iter {
  std::string sub_key;
  bool is_type_iter = false;
  uint32_t elem_tid = 0;
  uint32_t field_idx = 0;
};

struct match_arm_info {
  bool is_else = false;
  uint32_t alt_index = 0;
  uint32_t arm_tid = 0;
};

struct stmt_info {
  uint32_t var_type_id = 0;
  bool var_direct_ctor = false;
  bool var_ctor_returns_error = false;
  uint32_t var_ctor_class_tid = 0;
  std::string var_ctor_sym;
  bool is_ctor_first_init = false;
  uint32_t ctor_init_field_idx = UINT32_MAX;
  std::vector<uint32_t> destr_type_ids;
  int const_if_taken = 0; // 0=runtime, 1=then, 2=else
  // Variant narrowing on `if v is T { ... } else { ... }`
  std::string narrow_var;
  uint32_t narrow_src_tid = 0;
  uint32_t narrow_then_tid = 0;
  uint32_t narrow_then_alt = 0;
  bool has_else_narrow = false;
  uint32_t narrow_else_tid = 0;
  uint32_t narrow_else_alt = 0;
  // `match v { T0 { ... } T1 { ... } }`
  uint32_t match_src_tid = 0;
  std::string match_var;
  std::vector<match_arm_info> match_arms;
  // `for x in ...` and `for const x in ...`
  uint32_t iter_src_tid = 0;
  uint32_t iter_elem_tid = 0;
  bool is_const_for_type_tuple = false;
  std::vector<const_for_iter> const_for_iters;
};

struct sema_result {
  std::string module_name;
  std::vector<sem_type> types;
  std::vector<sem_iface> ifaces;
  std::vector<sem_witness> witnesses;
  std::vector<sem_fn> functions;
  std::vector<sem_error_def> errors;
  std::vector<sem_import_req> import_reqs;
  std::string alloc_fn_sym;
  std::string free_fn_sym;
  uint32_t alloc_ret_tid = 0;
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
