// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_SEMA_HPP
#define TA_COMPILER_SEMA_HPP

#include "ast.hpp"
#include "tavl.hpp"
#include "ta_compiler/compiler.hpp"

#include <array>
#include <cstdint>
#include <deque>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

namespace ta_comp {

enum class sem_type_kind {
  unit,
  bool_t,
  i8, u8, i16, u16, i32, u32, i64, u64, i128, u128,
  c8, c16, c32,
  f32, f64,
  usize, isize,
  pointer,
  error_t,
  class_t,
  union_t,
  tuple_t,
  view_t,
  array_t,
  variant_t,
  ref_t,
  fn_ptr_t,
  unique_t,
  shared_t,
  runtime_iface_t,
  enum_t,
  flags_t
};

struct ct_const_val {
  uint32_t type_id = 0;
  int64_t int_val = 0;
  double float_val = 0.0;
  bool bool_val = false;
  bool is_str = false;  // a byte string: `F : const view(u8)`
  std::string str_val;
};

struct sem_enum_variant {
  std::string name;
  int64_t value = 0;
  bool is_composite_mask = false;
};

struct sem_field {
  std::string name;
  uint32_t type_id = 0;
  uint32_t offset = 0;
  bool is_mut = false;
  bool is_ref_capture = false;        // hidden pointer to outer local of type `type_id`
  const expr *default_expr = nullptr; // optional default value `a : i32 = 4`
};

struct sem_ctor_info {
  std::vector<std::string> param_names;
  std::string elf_symbol;
  std::vector<uint32_t> param_types;
  std::vector<bool> param_is_mut;
  std::vector<bool> param_is_copy;
  std::vector<bool> param_is_move;
  std::vector<const expr *> param_defaults;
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
  std::string tmpl_origin_name; // for instantiated template classes (enables nested pattern inference!)
  std::vector<uint32_t> tmpl_origin_types; // type args (UINT32_MAX when slot is a const arg)
  std::vector<int64_t> tmpl_origin_consts; // const args
  std::vector<bool> tmpl_origin_is_const;  // true if slot k was a const arg
  uint32_t size = 0;
  uint32_t align = 1;
  uint32_t elem_type_id = 0;   // view_t, array_t, ref_t, unique_t, shared_t
  bool is_mut_view = false;    // view(mut T) vs view(T)
  bool is_mut_ref = false;     // ref mut T vs ref T
  bool contains_ref = false;   // transitive: holds ref/view/non-owning runtime I/ref-capture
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
  uint32_t underlying_tid = 0;        // enum_t / flags_t underlying integer type
  bool is_flags_enum = false;         // enum_t declared as `enum flags`
  uint64_t all_flags_mask = 0;        // enum_t / flags_t union of all valid flag bits
  std::vector<sem_enum_variant> enum_variants;
  std::string dtor_symbol;            // class_t custom dtor ELF symbol
  bool dtor_returns_error = false;    // class_t custom dtor returns `error`
  std::vector<sem_ctor_info> ctors;   // class_t custom constructors
  bool fields_ctor_replaced = false;
  bool default_ctor_deleted = false;
  bool default_ctor_defaulted = false;
  bool has_custom_default_ctor = false;
  std::string default_ctor_symbol;
  bool default_ctor_returns_error = false;
  bool dtor_defaulted = false;
  bool copy_deleted = false;
  bool copy_defaulted = false;
  std::string copy_symbol;
  bool move_deleted = false;
  bool move_defaulted = false;
  std::string move_symbol;
  bool swap_deleted = false;
  bool swap_defaulted = false;
  std::string swap_symbol;
  bool is_named_tuple = false;
  bool is_fn_functor = false;         // zero-sized unique functor for top-level fn
  std::string fn_functor_symbol;      // underlying ELF symbol for direct static call
  bool is_lambda_class = false;       // synthesized functor class for lambda / stateful fn
  bool has_ref_capture = false;       // contains [&x] capture -> cannot escape scope
  bool can_default_construct = true;
  bool needs_drop = false;            // transitive RAII drop needed
  bool drop_has_error = false;        // transitive drop_effect == error
  bool is_move_only = false;          // transitive move-only ownership
  std::vector<sem_field> fields; // for class_t, union_t, tuple_t, view_t
  std::set<std::string> implemented_ifaces; // verified interfaces for class_t
  uint32_t base_class_tid = UINT32_MAX;     // single parent class for `class Derived : Base`
  std::string base_class_name;
  uint32_t base_field_count = 0;            // number of inherited prefix fields from base class
  std::vector<uint32_t> fn_ptr_params;      // fn_ptr_t parameter types
  std::vector<bool> fn_ptr_param_mut;       // fn_ptr_t parameter mutability
  uint32_t fn_ptr_ret = 0;                  // fn_ptr_t return type
};

struct sem_param {
  std::string name;
  uint32_t type_id = 0;
  bool is_mut = false;
  bool is_copy = false;
  bool is_move = false;
  bool is_this = false;
  const expr *default_expr = nullptr;
};

struct sem_fn {
  std::string source_name;  // logical name
  std::string elf_symbol;   // unique ELF symbol name
  uint32_t src_scope = UINT32_MAX; // declared in an imported source module: its scope there
  const fn_decl *pure_decl = nullptr; // imported body to materialize only during constant evaluation
  std::string inst_name;    // a template instance: the template's name
  std::string inst_caller;  // ... the function whose call first asked for it, and where
  source_loc inst_loc{};
  std::string inst_file;
  // Declared by an imported module: its name and the export block of the declaration there. The
  // function is called through that block's binary contract when `is_lib_import` is set.
  std::string decl_module;
  std::string decl_block;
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
  bool is_swap = false;
  bool is_pure = false;
  bool is_unsafe = false;
  bool is_fn_thunk = false;           // forwarding operator() thunk for zero-sized fn functor
  bool is_const_fn = false;           // a `const fn` instance: evaluated at compile time, never emitted
  std::string thunk_target_sym;
  uint32_t ctor_class_tid = 0;
  std::vector<bool> ctor_field_auto_default; // fields pre-initialized from default_expr before ctor body
  bool is_extern = false;
  bool is_lib_import = false;
  bool is_method_export = false;      // a method exported as `Class.method` (TA_FN_FLAG_METHOD)
  bool is_used = false;
  bool is_forward_decl = false;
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
  std::string path;          // inside the module declaring it: the name a program prints
  std::string export_block;
  std::string slot_symbol;
  std::string decl_module;   // declared by a module imported from its source
  std::string decl_alias;    // declared by a library imported through its .taexp, bound by this alias
  // Of a module this one does not import itself (reached through another module's imports): the
  // object names it only if it is used.
  bool lazy = false;
  bool used = false;
};

struct sem_link_id_req {
  std::string domain_key;
  std::string entity_key;
  std::string slot_symbol;
  bool is_domain_count = false;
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
  bool is_pure = false;
  bool is_unsafe = false;
  std::vector<uint32_t> param_types;
  std::vector<bool> param_is_mut;
  std::vector<bool> param_is_copy;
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
  seq_get,            // v.get(i) / v.get_mut(i) / arr.get(i) / arr.get_mut(i) -> variant(ref [mut] T, void)
  unsafe_view,        // unsafe_view(T, ptr, len)
  unsafe_view_mut,    // unsafe_view_mut(T, ptr, len)
  make_unique,        // unique(T, init)
  make_shared,        // shared(T, init)
  smart_get,          // u.get() / s.get()
  smart_borrow,       // u.borrow() / s.borrow() / u.borrow_mut()
  shared_clone,       // s.clone()
  shared_strong_count,// s.strong_count()
  sizeof_op,
  alignof_op,
  lenof_op,
  swap_op,
  class_to_tuple,
  link_id_slot,
  meta_field_get,
  meta_field_set,
  str_eq,
  str_ne,
  enum_name_op,
  enum_from_name_op,
  construct_op,
  destroy_op,
  view_as_op,
  view_as_mut_op,
  error_str_op,
  error_owner_op,
  error_module_op,
  syscall_op          // ta::syscall(n, args...) -> i64 (unsafe, linux-x86_64)
};

struct lambda_cap_init {
  uint32_t field_idx = 0;
  uint32_t tid = 0;
  bool is_ref = false;
  bool is_move = false;
  bool use_default = false;
  std::string outer_var;
  const expr *init_expr = nullptr;
};

struct sem_global_functor {
  std::string source_name;
  std::string global_sym;
  uint32_t class_tid = 0;
  bool is_mut = false;
};

struct sem_const_elem {
  bool is_int = false;
  bool is_float = false;
  bool is_bool = false;
  bool is_str = false;
  int64_t ival = 0;
  double fval = 0.0;
  bool bval = false;
  std::string sval;
};

struct sem_module_const {
  std::string source_name;
  std::string global_sym;
  std::string export_block; // non-empty: the constant is in that block's binary contract
  uint32_t type_id = 0;
  bool is_array = false;
  sem_const_elem scalar;
  std::vector<sem_const_elem> array_elems;
};

struct sem_static_var {
  std::string source_name; // e.g. "counter" or "ns::counter" or "foo::hits"
  std::string global_sym;
  uint32_t type_id = 0;
  bool is_mut = false;
  bool zero_init = false;
  sem_const_elem init;
  bool is_module_level = false; // a static of a module, not of a function
  bool is_extern = false;       // a static of an imported module: its storage is that module's
};

struct call_arg_source {
  enum class kind_t { expr_arg, spread_field, default_arg, va_pack } kind = kind_t::expr_arg;
  uint32_t elem_idx = 0;          // index into call->elems
  uint32_t spread_field = 0;      // field index inside call->elems[elem_idx]->lhs
  uint32_t field_tid = 0;         // concrete type of spread field / default
  const expr *def_expr = nullptr; // for default_arg
  bool by_ptr = false;
};

struct expr_info {
  uint32_t type_id = 0;
  bool is_const_int = false;
  int64_t const_int = 0;
  bool is_const_float = false;
  double const_float = 0.0;
  bool is_const_bool = false;
  bool const_bool = false;
  bool is_const_str = false;
  std::string const_str;
  uint32_t str_elem_tid = 0; // element type for string_lit (u8, c8, c16, c32)
  std::vector<uint16_t> utf16_units;
  std::vector<uint32_t> utf32_units;
  bool is_module_const = false; // module-level const array/aggregate global
  uint32_t or_src_tid = 0;
  uint32_t or_err_alt = 0;
  uint32_t or_ok_alt = 0;
  bool or_src_is_bare_err = false;
  bool or_src_is_void_opt = false; // `variant(T, void) or ...`
  const expr *or_block_yield_expr = nullptr;
  const tavl_value *tavl_val = nullptr;
  int ternary_const_taken = 0; // 0=runtime, 1=const then, 2=const else
  uint32_t enum_tid = 0;       // enum type for enum_name / enum_from_name / flags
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
  bool is_const_field = false; // e.g. arr.len / tup.len
  bool is_tuple_const_index = false; // e.g. tup[0] with compile-time constant index
  bool is_error_slot = false;  // global u32 error slot in .ta.error_slots
  bool is_fn_args_tuple = false; // built-in `args` tuple
  bool is_runtime_variant_is = false; // `v is T` on variant
  bool is_smart_deref = false; // auto-deref through unique T / shared T
  bool is_runtime_field = false; // dynamic field access through runtime I
  bool is_runtime_method = false; // dynamic method call through runtime I
  bool is_functor_call = false;  // receiver is e->lhs directly (not e->lhs->lhs)
  bool is_direct_fn_call = false; // static call on zero-sized fn functor (no `this` passed)
  bool is_op_overload = false;    // binary / unary / index resolved to `operator...` method
  bool is_literal_op_call = false; // string/char literal resolved to `fn operator <prefix>`
  bool is_global_functor = false; // identifier referring to top-level stateful functor global
  bool is_static_var = false;     // identifier referring to module/function `static` global
  bool is_fn_addr_of = false;     // taking raw `fn_ptr` address of a free function
  bool is_fn_ptr_call = false;    // indirect call through raw `fn_ptr(...)`
  bool is_union_field = false;    // reading/writing a `union` field (unsafe)
  bool is_lambda_ctor = false;    // lambda construction
  std::vector<lambda_cap_init> lambda_caps;
  uint32_t runtime_iface_idx = 0; // iface index for runtime field/method
  bool uses_with_alloc = false; // make_unique / make_shared bound to `with allocator = impl`
  uint32_t with_alloc_tid = 0;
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
  // Unified call argument sources when call uses `...spread` or default parameter values
  std::vector<call_arg_source> call_args;
  // Expanded `vaargs` elements when variadic call also uses `...spread`
  std::vector<call_arg_source> va_pack_elems;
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
  int64_t enum_val = 0;
  std::string error_sym; // for `match e { io::eof { ... } }`
};

struct stmt_info {
  uint32_t var_type_id = 0;
  bool is_ct_only = false; // compile-time only binding (e.g. `m := meta T`)
  bool var_tuple_to_class = false;
  std::vector<uint32_t> var_tuple_field_map; // per-class-field index in src tuple (UINT32_MAX = default)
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
  // `match v { T0 { ... } T1 { ... } }` or `match e { E::A { ... } ... }`
  uint32_t match_src_tid = 0;
  std::string match_var;
  bool is_enum_match = false;
  bool is_int_match = false;
  bool is_error_match = false;
  std::vector<match_arm_info> match_arms;
  // Compound operator overload assignment (`a += b` -> `a.operator+=(b)`)
  bool is_op_assign = false;
  std::string op_assign_sym;
  bool op_assign_rhs_by_ptr = false;
  // `for x in ...` and `const for x in ...`
  uint32_t iter_src_tid = 0;
  uint32_t iter_elem_tid = 0;
  bool is_iter_for = false;
  std::string iter_init_sym;
  std::string iter_next_sym;
  uint32_t iter_state_tid = 0;
  uint32_t iter_res_tid = 0;
  uint32_t iter_elem_alt = 0;
  bool is_const_for_type_tuple = false;
  std::vector<const_for_iter> const_for_iters;
  // `stmt_kind::local_fn`
  std::vector<lambda_cap_init> local_fn_caps;
};

struct sema_result {
  std::string module_name;
  // std::deque: push_back never invalidates references to existing elements.
  // The analyzer holds `const sem_type &` across intern_*_type() calls in many places;
  // with std::vector a reallocation turned those into heap-use-after-free.
  std::deque<sem_type> types;
  // Field defaults of classes imported from binary contracts, rebuilt as literal expressions;
  // `sem_field::default_expr` points into them.
  std::vector<expr_ptr> synthetic_exprs;
  std::vector<sem_iface> ifaces;
  std::vector<sem_witness> witnesses;
  std::vector<sem_fn> functions;
  std::vector<sem_global_functor> global_functors;
  std::vector<sem_module_const> module_consts;
  std::vector<sem_static_var> static_vars;
  bool uses_rt_hooks = false;
  std::vector<sem_error_def> errors;
  // Exported declarations a binary contract cannot carry (templates, `const fn`): export block ->
  // "<kind> <name>". A module having them is a source library.
  std::map<std::string, std::vector<std::string>> source_only_exports;
  std::vector<sem_link_id_req> link_id_reqs;
  std::vector<sem_import_req> import_reqs;
  std::vector<compiled_import> library_imports;
  // Direct imports after top-level const if, including those only used in unspecialized bodies.
  std::vector<import_decl> module_imports;
  std::vector<std::string> selection_report;
  // The branch each top-level `const if` of the module took, in the order they were evaluated.
  std::vector<bool> top_if_choices;
  // Wall time of the analysis steps, in milliseconds.
  std::vector<std::pair<std::string, double>> phase_ms;
  // Counters of the analysis: name, value (a count or milliseconds, as the name says).
  std::vector<std::pair<std::string, double>> stats;
  std::string alloc_fn_sym;
  std::string free_fn_sym;
  uint32_t alloc_ret_tid = 0;
  // Per-function expression & statement annotations (keyed by elf_symbol so
  // monomorphized specializations of the same AST body get distinct types!)
  std::unordered_map<std::string, std::unordered_map<const expr *, expr_info>> fn_expr_info;
  std::unordered_map<std::string, std::unordered_map<const stmt *, stmt_info>> fn_stmt_info;
  std::string error;
  std::string error_file;
  uint32_t error_line = 0;
  uint32_t error_col = 0;

  bool ok() const { return error.empty(); }
};

struct resolved_source_module {
  std::string mod_name;
  module_ast ast;
  bool bound = false; // read from its HIR: its `impl` blocks are already bound
  // Its names are resolved: each name of the module in its bodies already carries the module's
  // prefix, so they are checked without making the module's names visible unqualified.
  bool names_resolved = false;
};

struct sema_context {
  std::string target_triplet = "linux-x86_64-v1";
  std::string source_name = "<input>";
  const tavl_value *build_config = nullptr;
  const std::vector<imported_export_input> *library_exports = nullptr;
  const std::vector<resolved_source_module> *source_modules = nullptr;
  bool selection_report = false;
  bool local_unit = false; // own export blocks may be bound to a separate provider
};

bool is_signed_int(sem_type_kind k);
bool is_unsigned_int(sem_type_kind k);
bool is_int_type(sem_type_kind k);
bool is_char_type(sem_type_kind k);
bool is_float_type(sem_type_kind k);
bool is_numeric_type(sem_type_kind k);

inline bool param_passed_by_ptr(const sem_param &p, const sem_fn &fn) {
  // An explicit ref is a pointer-valued parameter. Only receivers and
  // the source object of a lifecycle hook are represented as indirect places.
  return p.is_this || ((fn.is_copy || fn.is_move || fn.is_swap) && !p.is_copy && !p.is_move);
}

sema_result analyze_module(const module_ast &ast, bool include_tests, const sema_context &ctx = {});

} // namespace ta_comp

#endif // TA_COMPILER_SEMA_HPP
