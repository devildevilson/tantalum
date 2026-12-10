// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#pragma once

#include "sema.hpp"
#include "ct_int.hpp"

#include "ta/format_v0.h"
#include "ta_runtime/format.h"

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>

namespace ta_comp {

inline uint32_t round_up(uint32_t v, uint32_t align) {
  return (v + align - 1u) & ~(align - 1u);
}

inline std::string sanitize_sym(const std::string &s) {
  std::string out;
  out.reserve(s.size());
  for (char c : s) {
    if (c == ':') out.push_back('_');
    else out.push_back(c);
  }
  return out;
}

inline std::string make_fn_elf_sym(const std::string &mod_name,
                            const std::string &exp_blk,
                            const std::string &ns_pfx,
                            const std::string &owner_class,
                            const std::string &name) {
  std::string s = "__ta_m_" + sanitize_sym(mod_name);
  if (!owner_class.empty()) {
    s += "__c_" + sanitize_sym(owner_class) + "__" + sanitize_sym(name);
  } else {
    if (!exp_blk.empty()) s += "__e_" + sanitize_sym(exp_blk);
    if (!ns_pfx.empty()) s += "__n_" + sanitize_sym(ns_pfx);
    s += "__" + sanitize_sym(name);
  }
  return s;
}

inline std::string pool_str(const ta_strpool_view_t &pool, uint32_t idx) {
  ta_str_slice_t sl{};
  if (!ta_strpool_get(&pool, idx, &sl)) return {};
  return std::string(sl.ptr, sl.len);
}

struct flat_iface {
  std::string name;
  std::vector<sem_field> fields;
  struct method_sig {
    std::string name;
    bool receiver_mut = false;
    bool is_pure = false;
    bool is_unsafe = false;
    std::vector<uint32_t> param_types;
    std::vector<bool> param_is_mut;
    std::vector<bool> param_is_copy;
    std::vector<bool> param_is_move;
    uint32_t ret_type = 0;
    const fn_decl *default_body = nullptr;
  };
  std::vector<method_sig> methods;
};

struct borrow_origin {
  std::string root_var;
  std::string field_name;
  uint32_t root_scope = 0;
  bool is_param = false;
  bool is_mut = false;
  // The borrow-holding variables it was copied through, innermost last (`rr := r` with `r`
  // borrowing `x`: a borrow of `x` via `r`). While the copy lives they are reborrowed: using them
  // conflicts as using `x` would.
  std::vector<std::string> via;
  // Copied from a variable that already held it: the copy does not access the borrowed memory.
  bool inherited = false;
  // Copied from this `ref` / `view` variable just now: the copy accesses what it points at.
  std::string reborrow_src;
};

struct var_binding {
  uint32_t type_id = 0;
  bool is_mut = false;
  bool is_const_int = false;
  int64_t const_int = 0;
  bool is_const_float = false;
  double const_float = 0.0;
  bool is_const_bool = false;
  bool const_bool = false;
  bool is_const_str = false;
  std::string const_str;
  const tavl_value *tavl_val = nullptr;
  bool is_moved = false;
  bool maybe_moved = false; // moved on some paths only: its destructor may still run
  bool is_borrow_param = false;
  bool is_param = false;
  bool is_pinned_borrow = false;
  std::string parent_pin_var;
  std::vector<borrow_origin> borrows;
  bool is_narrow_alias = false;
  std::string narrow_origin_name;
  // Owner (`unique`/`shared`) whose memory belongs to the local/parameter allocator variable
  // named here (allocated inside `with allocator = ...`, or returned by a call that was given
  // that allocator): it must not outlive the allocator.
  std::string alloc_bound_to;
};

inline var_binding make_var_binding(uint32_t tid, bool is_mut = false, bool is_borrow_param = false,
                                    bool is_param = false) {
  var_binding vb{};
  vb.type_id = tid;
  vb.is_mut = is_mut;
  vb.is_borrow_param = is_borrow_param;
  vb.is_param = is_param;
  return vb;
}


// RAII scope & state guards to prevent unbalanced stack/flag leaks on early returns
template <typename T>
class value_guard {
public:
  value_guard(T &slot, T new_val) : slot_(slot), saved_(std::move(slot)) {
    slot_ = std::move(new_val);
  }
  explicit value_guard(T &slot) : slot_(slot), saved_(slot) {}
  ~value_guard() { slot_ = std::move(saved_); }
  value_guard(const value_guard &) = delete;
  value_guard &operator=(const value_guard &) = delete;
private:
  T &slot_;
  T saved_;
};

class scope_guard {
public:
  explicit scope_guard(std::vector<std::unordered_map<std::string, var_binding>> &scopes)
      : scopes_(scopes) {
    scopes_.emplace_back();
  }
  ~scope_guard() { scopes_.pop_back(); }
  scope_guard(const scope_guard &) = delete;
  scope_guard &operator=(const scope_guard &) = delete;
private:
  std::vector<std::unordered_map<std::string, var_binding>> &scopes_;
};

template <typename StackT>
class stack_push_guard {
public:
  template <typename ValT>
  stack_push_guard(StackT &st, ValT &&val) : st_(st) {
    st_.push_back(std::forward<ValT>(val));
  }
  ~stack_push_guard() { st_.pop_back(); }
  stack_push_guard(const stack_push_guard &) = delete;
  stack_push_guard &operator=(const stack_push_guard &) = delete;
private:
  StackT &st_;
};

template <typename VecT>
class vec_size_guard {
public:
  explicit vec_size_guard(VecT &vec) : vec_(vec), saved_size_(vec.size()) {}
  ~vec_size_guard() { vec_.resize(saved_size_); }
  vec_size_guard(const vec_size_guard &) = delete;
  vec_size_guard &operator=(const vec_size_guard &) = delete;
private:
  VecT &vec_;
  size_t saved_size_;
};

class analyzer {
public:
  analyzer(const module_ast &ast, bool include_tests, const sema_context &ctx)
      : ast_(ast), include_tests_(include_tests), ctx_(ctx) {}

  sema_result run();

private:
  const module_ast &ast_;

  bool include_tests_ = false;

  sema_context ctx_;

  sema_result res_;

  // Builtin type IDs
  uint32_t tid_unit_ = 0, tid_bool_ = 1, tid_i8_ = 2, tid_u8_ = 3;

  uint32_t tid_i16_ = 4, tid_u16_ = 5, tid_i32_ = 6, tid_u32_ = 7;

  uint32_t tid_i64_ = 8, tid_u64_ = 9, tid_f32_ = 10, tid_f64_ = 11;

  uint32_t tid_usize_ = 12, tid_isize_ = 13, tid_ptr_ = 14, tid_err_ = 15;

  uint32_t tid_i128_ = 16, tid_u128_ = 17, tid_c8_ = 18, tid_c16_ = 19, tid_c32_ = 20;

  std::unordered_map<std::string, uint32_t> named_types_;

  std::unordered_map<std::string, const type_expr *> using_map_;

  std::unordered_map<std::string, const interface_decl *> iface_ast_;

  std::unordered_map<std::string, const interface_decl *> iface_templates_;

  std::unordered_map<std::string, const class_decl *> class_templates_;

  std::unordered_map<std::string, std::vector<const impl_decl *>> impl_templates_;

  std::unordered_map<std::string, flat_iface> flat_ifaces_;

  std::unordered_map<std::string, uint32_t> iface_idx_by_name_;

  std::unordered_map<uint64_t, uint32_t> witness_cache_;

  std::unordered_map<std::string, std::set<std::string>> iface_ancestors_;

  std::unordered_map<std::string, std::vector<size_t>> fn_overloads_; // full name -> res_.functions indices

  std::unordered_map<std::string, size_t> error_by_name_; // error path -> res_.errors index

  std::unordered_map<std::string, std::vector<const fn_decl *>> generic_overloads_;

  std::unordered_map<std::string, size_t> mono_cache_; // canonical key -> res_.functions index

  std::unordered_map<std::string, size_t> methods_;    // "Class::method" -> res_.functions index

  // Active function checking state
  std::string cur_fn_sym_;

  std::string cur_fn_source_name_;

  std::string cur_owner_class_;

  bool cur_fn_is_pure_ = false;

  // Flattened top-level declarations (after evaluating top-level `if const`)
  std::vector<const import_decl *> flat_imports_;

  std::vector<const using_decl *> flat_usings_;

  std::vector<const error_decl *> flat_errors_;

  std::vector<const const_decl *> flat_consts_;

  std::vector<const static_decl *> flat_statics_;

  std::unordered_map<std::string, size_t> static_var_by_name_;

  std::unordered_map<std::string, std::unordered_map<std::string, size_t>> fn_local_statics_;

  std::vector<const enum_decl *> flat_enums_;

  std::unordered_map<std::string, size_t> module_const_by_name_;

  std::vector<const interface_decl *> flat_interfaces_;

  std::vector<const class_decl *> flat_classes_;

  std::vector<const impl_decl *> flat_impls_;

  std::vector<const fn_decl *> flat_functions_;

  std::vector<const test_decl *> flat_tests_;

  std::vector<const module_ast::reexport *> flat_reexports_;

  // `ta::build` TAVL config & link-time ID dedup cache
  tavl_value fallback_build_root_;

  const tavl_value *build_root_ = nullptr;

  uint32_t build_type_id_ = 0;

  std::unordered_map<std::string, std::string> link_id_cache_;

  // `const fn` declarations & compile-time unified `meta` descriptors
  std::unordered_map<std::string, const fn_decl *> const_fns_;

  enum class ct_meta_kind {
    none,
    type_meta,    // meta T / meta ta::build
    fn_meta,      // meta foo (unified functor view)
    field_list,   // (meta T).fields
    field_meta,   // f in fields
    method_list,  // (meta T).methods / (meta foo).methods
    method_meta,  // m in methods
    param_list,   // m.params / (meta foo).params
    param_meta,   // p in params
    variant_list, // (meta E).variants
    variant_meta  // v in variants
  };

  struct ct_meta_val {
    ct_meta_kind kind = ct_meta_kind::none;
    uint32_t target_tid = 0;
    size_t fn_idx = SIZE_MAX;
    uint32_t member_idx = 0;
    const tavl_value *tavl_root = nullptr;
  };

  struct ct_eval_val {
    enum class kind_t { unit_v, bool_v, int_v, float_v, str_v, type_v, array_v } kind = kind_t::unit_v;
    uint32_t type_id = 0;
    bool bval = false;
    int64_t ival = 0;
    double fval = 0.0;
    std::string sval;
    std::vector<ct_eval_val> elems;
    ct_eval_val() = default;
    ct_eval_val(kind_t k, uint32_t tid, bool b, int64_t iv, double fv, std::string sv,
                std::vector<ct_eval_val> el = {})
        : kind(k), type_id(tid), bval(b), ival(iv), fval(fv), sval(std::move(sv)), elems(std::move(el)) {}
  };

  std::unordered_map<std::string, ct_meta_val> cur_ct_metas_;

  std::unordered_map<const expr *, ct_meta_val> expr_meta_;

  uint32_t cur_ret_type_ = 0;

  bool cur_is_test_ = false;

  bool cur_in_ctor_ = false;

  bool cur_is_copy_or_move_ = false;

  uint32_t cur_ctor_class_tid_ = 0;

  std::vector<bool> cur_ctor_inited_;

  bool direct_ctor_ctx_ = false;

  std::set<uint32_t> checked_default_classes_;

  int loop_depth_ = 0;

  int defer_depth_ = 0;

  int unsafe_depth_ = 0;

  uint32_t const_for_counter_ = 0;

  uint32_t lambda_counter_ = 0;

  std::unordered_map<std::string, uint32_t> fn_functor_types_;
  // Parameter type of each argument of a free function call, by argument index.
  std::unordered_map<const expr *, std::unordered_map<size_t, uint32_t>> call_param_tids_;

  std::unordered_map<std::string, size_t> global_functor_by_name_;

  std::unordered_map<std::string, size_t> literal_ops_;

  std::set<std::string> checked_fn_syms_;

  std::vector<sem_param> cur_fn_params_;

  std::unordered_map<std::string, uint32_t> cur_ct_types_;

  std::unordered_map<std::string, ct_const_val> cur_ct_consts_;

  bool in_mut_lvalue_ctx_ = false;

  uint32_t for_iter_counter_ = 0;

  struct stmt_frame {
    const std::vector<stmt_ptr> *stmts = nullptr;
    size_t next_idx = 0;
    bool is_loop_body = false;
    uint32_t loop_scope_depth = 0;
    const expr *loop_cond = nullptr;
  };

  std::vector<stmt_frame> remaining_stmts_stack_;
  // While a condition / match subject is checked, the bodies of that statement still run later:
  // borrows used there are live at the condition.
  struct pending_bodies_guard {
    std::vector<stmt_frame> &stack;
    size_t saved;
    pending_bodies_guard(std::vector<stmt_frame> &st, uint32_t depth,
                         std::initializer_list<const std::vector<stmt_ptr> *> bodies)
        : stack(st), saved(st.size()) {
      for (const auto *b : bodies) {
        if (b && !b->empty()) stack.push_back(stmt_frame{b, 0, false, depth, nullptr});
      }
    }
    void add(const std::vector<stmt_ptr> *b, uint32_t depth) {
      if (b && !b->empty()) stack.push_back(stmt_frame{b, 0, false, depth, nullptr});
    }
    ~pending_bodies_guard() { stack.resize(saved); }
  };
  // A narrowed variable (`if v is T`) passed where the whole variant may be written.
  bool check_narrowed_mut_arg(const expr *arg, uint32_t param_tid);
  // Borrows of a value of `e` stored as `target_tid`: a `ref` made from an lvalue also borrows
  // the lvalue's own storage, not just the references inside it.
  std::vector<borrow_origin> borrows_for(const expr *e, uint32_t target_tid, bool as_mut);

  // Back edge of a loop: a variable that lives across iterations must not still be moved when
  // control returns to the loop head (end of the body or `continue`), unless it already was.
  // Per variable: 0 not moved, 1 moved, 2 moved on some paths.
  using moved_snapshot = std::vector<std::unordered_map<std::string, uint8_t>>;
  struct loop_move_ctx {
    moved_snapshot entry;
    std::string iter_var;   // per-iteration loop variable (fresh binding each iteration)
    size_t iter_scope = 0;
  };
  std::vector<loop_move_ctx> loop_move_stack_;
  std::string next_loop_iter_var_;
  bool check_loop_back_edge(const loop_move_ctx &ctx, source_loc loc);
  // A loop condition / step runs on every iteration: it must not move an outer variable.
  bool check_no_new_moves(const moved_snapshot &before, source_loc loc, const char *what);
  bool check_move_vs_pending_defers(const std::string &vname, source_loc loc);

  std::vector<const stmt *> active_defers_;

  struct active_with_alloc {
    uint32_t tid = 0;
    uint32_t ret_tid = 0;
    std::string alloc_sym;
    std::string free_sym;
    std::string local_alloc; // root variable of a local/parameter allocator ("" for a static)
  };

  std::vector<active_with_alloc> with_alloc_stack_;
  // The one expression that may yield an allocator-bound owner: the initializer of the variable
  // being declared, or the operand of `return` (`alloc_slot_is_return_`). A declaration learns the
  // allocator through `alloc_init_bound_`.
  const expr *alloc_init_slot_ = nullptr;
  bool alloc_slot_is_return_ = false;
  std::string alloc_init_bound_;
  std::string alloc_bound_of(const std::string &name) const;
  bool check_not_alloc_bound(const std::string &name, source_loc loc, const char *what);
  // `e` yields an owner bound to allocator variable `alloc_root`.
  bool bind_alloc_result(const expr *e, const std::string &alloc_root);
  // Replacing or moving allocator variable `name` while owners allocated from it are alive
  // would leave their deleters pointing at a destroyed / moved allocator.
  bool check_alloc_not_in_use(const std::string &name, source_loc loc, const char *what);

  std::vector<std::unordered_map<std::string, var_binding>> scopes_;

  struct ct_env {
    std::vector<std::unordered_map<std::string, ct_eval_val>> frames;
    int steps = 0;
    int depth = 0;
    bool did_return = false;
    bool did_break = false;
    bool did_continue = false;
    ct_eval_val ret_val{};

    ct_eval_val *find(const std::string &name) {
      for (size_t i = frames.size(); i > 0; --i) {
        auto it = frames[i - 1].find(name);
        if (it != frames[i - 1].end()) return &it->second;
      }
      return nullptr;
    }
  };

  struct expanded_call_arg {
    bool is_spread = false;
    uint32_t elem_idx = 0;
    uint32_t spread_field = 0;
    uint32_t spread_tid = 0;
    const expr *ast_expr = nullptr;
  };

  struct overload_arg_rank {
    int tier = 0; // 6=default lit exact, 5=exact concrete/type/const, 4=nominal iface, 3=coercion, 2=numeric iface, 1=any/fn, 0=variadic
    std::string iface_name;
    int sub_tier = 0; // within tier 2: signed/unsigned/float(2) > integral(1) > number(0); within tier 1: fn(1) > any(0)
  };

  struct overload_candidate {
    bool is_template = false;
    size_t concrete_idx = 0;
    const fn_decl *tmpl = nullptr;
    std::vector<overload_arg_rank> arg_ranks;
  };


  struct call_borrow_access {
    std::string root_var;
    std::string field_name;
    bool is_mut = false;
  };


  bool ok() const;
  void fail(source_loc loc, const std::string &msg);
  // A diagnostic of a check MIR analyses also make. Returns true when it was only recorded
  // (shadow mode): the caller goes on checking as if nothing was wrong.
  bool fail_flow(flow_check kind, source_loc loc, const std::string &msg);
  void init_builtin_types();
  uint32_t materialize_tavl_type(const tavl_value &v);
  expr_info make_tavl_expr_info(const tavl_value &v, uint32_t tid);
  void init_build_config();
  bool flatten_top_level(const module_ast &m);
  void compute_union_layout(sem_type &st);
  uint32_t intern_fn_ptr_type(const std::vector<uint32_t> &params,
                              const std::vector<bool> &param_mut,
                              uint32_t ret_tid);
  bool is_derived_from(uint32_t derived_tid, uint32_t base_tid) const;
  bool lookup_class_method(uint32_t class_tid, const std::string &mname, size_t &out_idx, std::string &out_key) const;
  bool register_single_static(const std::string &qual_name, const std::string &global_sym,
                              const std::string &fn_sym, const std::string &local_name,
                              bool is_mut, const type_expr *type_ast, const expr *init_ast,
                              source_loc loc);
  bool scan_fn_local_statics(const std::vector<stmt_ptr> &stmts,
                             const std::string &fn_src_name,
                             const std::string &fn_sym);
  bool register_all_static_vars();
  void compute_struct_layout(sem_type &st);
  uint32_t intern_tuple_type(const std::vector<uint32_t> &elem_tids);
  uint32_t intern_named_tuple_type(const std::vector<uint32_t> &elem_tids,
                                   const std::vector<std::string> &field_names);
  uint32_t tuple_type_for_class_or_tuple(uint32_t tid);
  uint32_t intern_view_type(uint32_t elem_tid, bool is_mut);
  uint32_t intern_ref_type(uint32_t elem_tid, bool is_mut);
  uint32_t strip_ref(uint32_t tid) const;
  uint32_t intern_array_type(uint32_t elem_tid, uint64_t len);
  uint32_t intern_unique_type(uint32_t elem_tid);
  uint32_t intern_shared_type(uint32_t elem_tid, source_loc loc);
  uint32_t register_sem_iface(const std::string &canon_name, const flat_iface &fi,
                              const std::string &exp_blk, const std::string &exp_name);
  uint32_t intern_runtime_iface_type(uint32_t iface_idx, uint8_t own);
  bool iface_is_prefix(uint32_t parent_idx, uint32_t child_idx) const;
  uint32_t intern_fn_iface(const std::vector<uint32_t> &param_tids,
                           const std::vector<bool> &param_is_mut,
                           uint32_t ret_tid,
                           bool receiver_mut,
                           bool is_pure);
  bool is_canonical_fn_iface(uint32_t iface_idx) const;
  bool class_matches_fn_iface(uint32_t class_tid, uint32_t iface_idx) const;
  uint32_t get_or_create_fn_functor_type(size_t fn_idx);
  bool class_implements_iface_idx(uint32_t class_tid, uint32_t iface_idx) const;
  bool can_coerce_to_runtime_iface(uint32_t actual_tid, uint32_t target_tid) const;
  uint32_t ensure_witness(uint32_t class_tid, uint32_t iface_idx, source_loc loc);
  void recompute_all_drop_props();
  bool type_is_swappable(uint32_t tid, int depth = 0) const;
  bool validate_defaulted_special_ops();
  bool validate_shared_types();
  bool is_homogeneous_tuple(const sem_type &t, uint32_t &out_elem_tid) const;
  uint32_t intern_variant_type(const std::vector<uint32_t> &alts, source_loc loc);
  int find_variant_alt(uint32_t variant_tid, uint32_t candidate_tid) const;
  int find_variant_matching_alt(uint32_t variant_tid, uint32_t candidate_tid) const;
  uint32_t intern_flags_type(uint32_t enum_tid, source_loc loc);
  bool eval_enum_init_expr(const expr *e,
                           const std::unordered_map<std::string, int64_t> &local_vals,
                           int64_t &out_val);
  bool register_enum_decls();
  bool type_forbids_pure_param(uint32_t tid) const;
  bool validate_pure_signature(const sem_fn &sf, source_loc loc);
  bool types_assignable(uint32_t actual_tid, uint32_t expected_tid) const;
  bool eval_static_int_expr(const expr *e,
                            const std::unordered_map<std::string, ct_const_val> *ct_consts,
                            int64_t &out_val);
  std::string resolve_iface_type_name(
      const type_expr *te,
      const std::unordered_map<std::string, uint32_t> *ct_types,
      const std::unordered_map<std::string, ct_const_val> *ct_consts,
      bool fn_receiver_mut = false);
  std::string instantiate_template_iface(
      const type_expr *te,
      const std::unordered_map<std::string, uint32_t> *outer_ct_types,
      const std::unordered_map<std::string, ct_const_val> *outer_ct_consts);
  uint32_t instantiate_template_class(
      const type_expr *te,
      const std::unordered_map<std::string, uint32_t> *outer_ct_types,
      const std::unordered_map<std::string, ct_const_val> *outer_ct_consts);
  uint32_t resolve_type(const type_expr *te, const std::string &self_class,
                        const std::unordered_map<std::string, uint32_t> *param_types = nullptr,
                        int depth = 0,
                        const std::unordered_map<std::string, uint32_t> *local_types = nullptr,
                        const std::unordered_map<std::string, const type_expr *> *local_usings = nullptr,
                        const std::unordered_map<std::string, uint32_t> *ct_types = nullptr,
                        const std::unordered_map<std::string, ct_const_val> *ct_consts = nullptr);
  bool load_library_import(const import_decl &imp);
  static std::string qual_in_source_mod(const std::string &alias,
                                        const std::string &exp_blk,
                                        const std::string &ns_pfx,
                                        const std::string &name,
                                        const std::string &scope_filter = "");
  bool load_source_module_import(const import_decl &imp);
  bool check_type_exportable(uint32_t tid, const std::string &ctx_name, std::set<uint32_t> &seen);
  bool verify_export_abis();
  bool flatten_interface(const std::string &name, std::set<std::string> &visiting);
  static bool is_numeric_iface_name(const std::string &n);
  bool register_module_consts();
  bool is_iface_constraint_type(const type_expr *te) const;
  bool has_infer_pattern(const type_expr *te) const;
  bool match_type_pattern(const type_expr *pat, uint32_t actual_tid,
                          std::unordered_map<std::string, uint32_t> &ct_types,
                          std::unordered_map<std::string, ct_const_val> &ct_consts,
                          source_loc loc);
  bool is_template_fn(const fn_decl &f) const;
  bool register_special_class_op(const fn_decl &f, sem_fn &sf, const std::string &owner_class);
  bool register_method_with_ct(const fn_decl &f, const std::string &owner_class,
                               const std::unordered_map<std::string, uint32_t> &ct_types,
                               const std::unordered_map<std::string, ct_const_val> &ct_consts);
  bool register_function(const fn_decl &f, const std::string &owner_class);
  bool verify_class_implements_by_name(const std::string &cname,
                                       const std::string &iface_name,
                                       source_loc loc);
  bool type_satisfies_constraint(uint32_t tid, const type_expr *constraint,
                                 const std::unordered_map<std::string, uint32_t> *ct_types,
                                 const std::unordered_map<std::string, ct_const_val> *ct_consts);
  expr_info check_expr_no_move(const expr *e);
  std::vector<size_t> collect_class_methods(uint32_t tid) const;
  std::vector<sem_param> collect_non_this_params(size_t fn_idx) const;
  bool eval_meta_expr(const expr *e, ct_meta_val &out);
  bool resolve_meta_type_expr(const expr *e, uint32_t &out_tid);
  bool eval_meta_value_prop(const ct_meta_val &mv, const std::string &prop, source_loc loc, expr_info &ei);
  bool eval_outer_const_arg(const expr *e, const std::unordered_map<std::string, ct_const_val> *ct_consts,
                            ct_eval_val &out);
  static uint32_t ct_int_bit_width(sem_type_kind k);
  static int64_t wrap_ct_int(uint64_t u, sem_type_kind k);
  // Width and signedness of an integer-like type (enum/flags via the underlying type,
  // c8/c16/c32 as unsigned); false if `tid` is not integer-like.
  bool ct_int_kind_of(uint32_t tid, ct_int::kind &out) const;
  // Pending unary `-` applied directly to this literal (lets `-128` fit i8).
  const expr *negated_literal_ = nullptr;
  bool eval_ct_expr(const expr *e, ct_env &env, ct_eval_val &out);
  // Integer operation of the const fn interpreter with runtime semantics (wrap / trap -> error).
  bool ct_eval_int_op(token_kind op, const ct_eval_val &l, ct_eval_val r, source_loc loc, ct_eval_val &out);
  // Value-preserving retype of an integer const fn value (implicit conversion); fails if the
  // value does not fit `dst`.
  bool ct_eval_int_retype(ct_eval_val &v, uint32_t dst, source_loc loc);
  bool eval_ct_block(const std::vector<stmt_ptr> &stmts, ct_env &env);
  bool eval_ct_stmt(const stmt *s, ct_env &env);
  bool eval_const_fn(const fn_decl &fn, const std::vector<ct_eval_val> &args,
                     source_loc call_loc, ct_eval_val &out_val, int depth);
  bool is_type_expr_arg(const expr *ae);
  uint32_t resolve_expr_as_type(const expr *ae);
  bool expand_call_args(const expr *call_e, std::vector<expanded_call_arg> &out, bool &used_spread);
  expr_info check_default_arg_expr(const expr *def_e, uint32_t expected_tid);
  bool instantiate_and_check_template_call(const fn_decl &tmpl, const std::string &cname,
                                           const expr *call_expr, uint32_t expected_tid,
                                           expr_info &out_ei);
  bool overload_arg_better(const overload_arg_rank &a, const overload_arg_rank &b) const;
  bool overload_candidate_better(const overload_candidate &a, const overload_candidate &b) const;
  int concrete_arg_tier(const expr *ae, uint32_t actual_tid, uint32_t param_tid) const;
  bool probe_concrete_overload(size_t fn_idx, const expr *call_expr, overload_candidate &out_cand);
  bool probe_template_overload(const fn_decl &tmpl, const expr *call_expr,
                               uint32_t expected_tid, overload_candidate &out_cand);
  expr_info check_concrete_fn_call(size_t fn_idx, const std::string &cname, const expr *e);
  bool resolve_allocator_service(source_loc loc);
  bool is_fn_symbol_pure(const std::string &sym) const;
  bool check_pure_drop_allowed(uint32_t tid, source_loc loc);
  bool check_fn_allows_drop_error(uint32_t tid, source_loc loc);
  void mark_var_moved(const std::string &name);
  bool check_value_consumed(const expr *e, uint32_t tid);
  bool prepare_assignment_coercion(const expr *src_e, uint32_t actual_tid, uint32_t expected_tid);
  moved_snapshot capture_moved() const;
  void restore_moved(const moved_snapshot &snap);
  void merge_moved_or(const moved_snapshot &a, const moved_snapshot &b);
  static bool block_always_exits(const std::vector<stmt_ptr> &stmts);
  // True if control can never reach the end of `stmts`: every path returns or loops forever.
  // Uses the branch chosen by `if const` and match exhaustiveness recorded while checking.
  bool block_always_returns(const std::vector<stmt_ptr> &stmts) const;
  bool stmt_always_returns(const stmt *s) const;
  var_binding *lookup_var(const std::string &name);
  bool check_class_field_defaults(uint32_t tid);
  int match_custom_ctor(const sem_type &ct, const std::vector<expr_ptr> &elems,
                        std::vector<expr_info> &out_arg_infos);
  bool check_class_construct(const expr *e, uint32_t class_tid, bool allow_custom_ctor, expr_info &ei);
  void collect_free_idents_expr(const expr *e,
                                std::set<std::string> &bound,
                                std::vector<std::string> &out,
                                std::set<std::string> &seen);
  void collect_free_idents_stmts(const std::vector<stmt_ptr> &stmts,
                                 const std::set<std::string> &outer_bound,
                                 std::vector<std::string> &out,
                                 std::set<std::string> &seen);
  bool has_this_field(const std::string &name) const;
  bool synthesize_lambda_or_local_fn(const fn_decl &lf,
                                     std::vector<lambda_cap_init> &out_caps,
                                     uint32_t &out_class_tid,
                                     bool &out_is_mut);
  expr_info check_callable_invoke(const expr *e, const expr *callee_e);
  bool check_function_body(size_t fn_idx);
  bool check_stmt_list(const std::vector<stmt_ptr> &stmts, bool is_loop = false,
                       const expr *loop_cond = nullptr);
  bool check_block(const std::vector<stmt_ptr> &stmts);
  bool check_stmt(const stmt *s);
  var_binding *lookup_var_with_scope(const std::string &name, uint32_t &out_scope);
  static std::string op_method_name(token_kind op, bool is_unary);
  bool is_addressable_lvalue(const expr *e);
  static bool expr_uses_var(const expr *e, const std::string &vname);
  static bool stmt_uses_var(const stmt *s, const std::string &vname);
  bool is_var_used_later(const std::string &vname, uint32_t decl_scope) const;
  static bool borrows_overlap(const std::string &v1, const std::string &f1,
                              const std::string &v2, const std::string &f2);
  bool extract_direct_lvalue_path(const expr *e, std::string &out_root, std::string &out_field);
  std::vector<borrow_origin> extract_expr_borrows(const expr *e, bool as_mut);
  // The type element `i` of a tuple, array or class literal is stored as (UINT32_MAX: unknown).
  uint32_t aggregate_elem_type(const expr *e, size_t i);
  // `via`: the holders a new borrow is taken through (they are suspended, not in conflict).
  // `rebinds`: a new value for a reference or view variable itself; its copies keep their target.
  bool check_borrow_conflict(source_loc loc, const std::string &target_var,
                             const std::string &target_field, bool want_mut,
                             const std::string &ignore_var = "",
                             const std::string &ignore_var2 = "",
                             const std::vector<std::string> *via = nullptr, bool rebinds = false);
  bool check_call_aliasing(source_loc loc, const std::vector<call_borrow_access> &acc);
  // Taking the borrows `bs` (a new value stored somewhere): a new borrow accesses its memory, a
  // reborrow the variable it goes through; a borrow copied from a holder accesses nothing.
  bool check_new_borrows(source_loc loc, const std::vector<borrow_origin> &bs, const std::string &ignore_var = "");
  // A `ref` variable used as a whole (`f(r)`): conflicts with the copies of it still in use.
  bool check_ref_var_use(const expr *e, bool want_mut);
  // Storing a value that carries `rhs` borrows into the lvalue `dst` (whose declared type is
  // `dst_decl_tid`): every origin must outlive the destination and must not conflict with live
  // borrows; the destination's root variable then holds the origins (`replace` for a plain
  // assignment, appended for a possible store by a callee).
  bool check_borrow_store(source_loc loc, const expr *dst, uint32_t dst_decl_tid,
                          std::vector<borrow_origin> rhs, bool replace);
  struct call_effect_arg {
    const expr *arg = nullptr;  // nullptr: default argument / spread (not tracked)
    uint32_t param_tid = 0;
    bool by_ptr = false;        // the argument's address is passed
    bool writable = false;      // the callee may write through it
  };
  // Side effects of a call on borrows: arguments that carry borrows join the same-call aliasing
  // check, and anything the callee can reach from one argument may be stored into another
  // writable argument whose target holds references.
  bool check_call_borrow_effects(source_loc loc, const std::vector<call_effect_arg> &args,
                                 std::vector<call_borrow_access> &acc);
  // Allocator variable a call result is bound to: the root of a `mut` argument of an allocator
  // class (one with allocate/free), when the result owns memory ("" otherwise).
  std::string call_result_alloc(const std::vector<call_effect_arg> &args, uint32_t result_tid);
  bool check_lvalue_mutable(const expr *e);
  expr_info record_expr(const expr *e, const expr_info &ei);
  expr_info check_expr(const expr *e, uint32_t expected_tid);
};

} // namespace ta_comp
