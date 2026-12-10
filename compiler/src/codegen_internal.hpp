// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#pragma once

#include "codegen_llvm.hpp"

#include "ta/format_v0.h"
#include "ta_runtime/format.h"
#include "ta_runtime/obj.h"

#include <elf.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/Error.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>

#include <algorithm>
#include <cstring>
#include <map>
#include <set>
#include <unordered_map>

namespace ta_comp {

namespace mir {
struct body;
struct module;
}

class llvm_emitter {
public:
  llvm_emitter(const sema_result &sema, const compile_options &opts, const mir::module *mir = nullptr)
      : sema_(sema), opts_(opts), mir_(mir) {}

  compile_output emit();

private:
  const sema_result &sema_;

  const compile_options &opts_;

  const mir::module *mir_ = nullptr; // bodies to emit through the MIR backend

  LLVMContextRef ctx_ = nullptr;

  LLVMModuleRef mod_ = nullptr;

  LLVMBuilderRef builder_ = nullptr;

  std::string err_;

  std::vector<LLVMTypeRef> llvm_types_;

  std::unordered_map<std::string, LLVMValueRef> fn_vals_;

  std::unordered_map<std::string, LLVMTypeRef> fn_types_;

  std::unordered_map<std::string, const sem_fn *> fn_by_sym_;

  std::unordered_map<std::string, LLVMValueRef> err_globals_;

  std::unordered_map<std::string, LLVMValueRef> lid_globals_;

  std::unordered_map<std::string, LLVMValueRef> global_functor_vals_;

  std::unordered_map<std::string, LLVMValueRef> module_const_vals_;

  std::unordered_map<std::string, LLVMValueRef> static_var_vals_;

  LLVMValueRef rt_hooks_global_ = nullptr;

  std::unordered_map<uint32_t, LLVMValueRef> unique_deleters_;

  std::unordered_map<uint32_t, LLVMValueRef> shared_deleters_;

  std::unordered_map<uint64_t, LLVMValueRef> unique_with_deleters_;

  std::unordered_map<uint64_t, LLVMValueRef> shared_with_deleters_;

  std::unordered_map<uint64_t, LLVMValueRef> witness_globals_;

  struct local_slot {
    LLVMValueRef ptr = nullptr;
    uint32_t tid = 0;
    LLVMValueRef alive_flag = nullptr; // i1* if owned droppable (or narrowed alias sharing parent's flag)
  };

  struct drop_item {
    LLVMValueRef ptr = nullptr;
    uint32_t tid = 0;
    LLVMValueRef alive_flag = nullptr;
  };

  struct cleanup_item {
    enum class kind_t { drop, defer, errdefer };
    kind_t kind = kind_t::drop;
    drop_item drop{};
    const stmt *defer_stmt = nullptr;
  };

  struct scope_frame {
    std::unordered_map<std::string, local_slot> vars;
    std::vector<cleanup_item> cleanups; // unified LIFO stack of RAII drops + defer + errdefer
  };

  struct loop_ctx {
    LLVMBasicBlockRef cont_bb = nullptr;
    LLVMBasicBlockRef break_bb = nullptr;
    size_t scope_depth = 0;
  };

  // Per-function codegen state
  const sem_fn *cur_fn_ = nullptr;

  const std::unordered_map<const expr *, expr_info> *cur_einfo_ = nullptr;

  const std::unordered_map<const stmt *, stmt_info> *cur_sinfo_ = nullptr;

  LLVMValueRef cur_llvm_fn_ = nullptr;

  LLVMValueRef fn_drop_err_slot_ = nullptr; // i32* storing first non-zero dtor error in this function

  std::vector<LLVMValueRef> cur_ctor_field_flags_; // i1* per field for fallible `ctor : error`

  std::vector<LLVMValueRef> with_alloc_ptrs_;

  std::vector<scope_frame> scopes_;

  std::vector<loop_ctx> loop_stack_;

  LLVMValueRef udivrem128_fn_ = nullptr;

  struct abi_slot_desc {
    enum class mode_t { direct, by_ptr, coerced_single, coerced_pair, indirect_sret, indirect_byval, ignore };
    mode_t mode = mode_t::direct;
    LLVMTypeRef ty0 = nullptr;
    LLVMTypeRef ty1 = nullptr;
    uint32_t orig_tid = 0;
    unsigned llvm_arg_idx = 0; // 0-based index into LLVM function parameter list
  };

  struct fn_abi_desc {
    bool is_c_abi = false;
    abi_slot_desc ret;
    std::vector<abi_slot_desc> params;
  };

  std::unordered_map<std::string, fn_abi_desc> fn_abis_;

  enum class sysv_eb_class : uint8_t { no_class = 0, sse = 1, integer = 2, memory = 3 };


  void cleanup();
  LLVMTypeRef ptr_type();
  LLVMTypeRef view_struct_type();
  LLVMTypeRef unique_struct_type();
  LLVMTypeRef make_aligned_blob_type(uint32_t sz, uint32_t al, const char *named);
  LLVMValueRef get_trap_fn();
  void emit_runtime_trap(const char *bb_prefix);
  void emit_bounds_check(LLVMValueRef idx_val, LLVMValueRef len_val);
  LLVMValueRef make_view_value(LLVMValueRef ptr_val, LLVMValueRef len_val);
  void build_llvm_types();
  void declare_error_slots();
  LLVMTypeRef variant_tag_llvm_type(uint8_t tag_bytes);
  void declare_global_functors();
  LLVMValueRef make_const_str_view_for_elem(const std::string &utf8, uint32_t elem_tid);
  void declare_static_vars();
  void declare_module_consts();
  void declare_rt_hooks();
  void declare_link_id_slots();
  LLVMValueRef emit_str_lit_view(const std::string &s);
  LLVMValueRef emit_tavl_const(const tavl_value &v, uint32_t tid);
  LLVMValueRef maybe_wrap_variant(LLVMValueRef val, uint32_t actual_tid, uint32_t expected_tid);
  LLVMValueRef emit_variant_read_tag(LLVMValueRef var_ptr, uint32_t vtid);
  LLVMValueRef emit_variant_payload_ptr(LLVMValueRef var_ptr, uint32_t vtid);
  LLVMValueRef emit_variant_extract_payload(LLVMValueRef var_ptr, uint32_t vtid, uint32_t alt_tid);
  void emit_freestanding_mem_builtins();
  LLVMValueRef get_or_emit_udivrem128();
  static uint32_t int_kind_bits(sem_type_kind k);
  LLVMValueRef emit_int_div_rem(LLVMValueRef l, LLVMValueRef r, sem_type_kind k, bool is_rem);
  LLVMValueRef emit_checked_int_div_rem(LLVMValueRef l, LLVMValueRef r, sem_type_kind k, bool is_rem);
  LLVMValueRef emit_checked_int_shift(LLVMValueRef l, LLVMValueRef r, sem_type_kind k, bool is_right);
  bool fn_pure_has_mut_param(const sem_fn &sf) const;
  bool fn_pure_reads_memory(const sem_fn &sf) const;
  static sysv_eb_class merge_sysv_eb(sysv_eb_class a, sysv_eb_class b);
  void classify_sysv_rec(uint32_t tid, uint32_t base_off, sysv_eb_class eb[2], bool eb_has_f64[2]);
  abi_slot_desc classify_c_aggregate(uint32_t tid, bool is_return);
  abi_slot_desc compute_std_ret_abi(uint32_t ret_tid);
  LLVMTypeRef abi_ret_llvm_type(const abi_slot_desc &rabi);
  LLVMValueRef uncoerce_abi_ret(LLVMValueRef raw_ret, uint32_t ret_tid, const abi_slot_desc &rabi);
  fn_abi_desc compute_fn_abi(const sem_fn &sf);
  LLVMValueRef load_incoming_param(const abi_slot_desc &pd, uint32_t tid, const std::string &name);
  LLVMValueRef emit_direct_abi_call(const std::string &sym, const std::vector<LLVMValueRef> &args, uint32_t ret_tid);
  void declare_functions();
  void emit_witness_tables();
  bool build_exported_taexps(std::vector<emitted_export_block> &out_exps, std::string &out_err);
  LLVMValueRef create_entry_alloca_type(LLVMTypeRef ty, const std::string &name);
  LLVMValueRef create_entry_alloca(uint32_t tid, const std::string &name);
  local_slot lookup_local(const std::string &name);
  bool block_terminated();
  static uint32_t round_up_u32(uint32_t v, uint32_t al);
  void record_drop_error(LLVMValueRef err_val, LLVMValueRef err_slot);
  LLVMValueRef get_or_emit_unique_deleter(uint32_t elem_tid);
  LLVMValueRef get_or_emit_shared_deleter(uint32_t elem_tid);
  LLVMValueRef get_or_emit_unique_with_deleter(uint32_t alloc_tid,
                                               const std::string &free_sym,
                                               uint32_t elem_tid);
  LLVMValueRef get_or_emit_shared_with_deleter(uint32_t alloc_tid,
                                               const std::string &free_sym,
                                               uint32_t elem_tid);
  void emit_drop_in_place(LLVMValueRef ptr, uint32_t tid, LLVMValueRef err_slot);
  void emit_drop_checked(const drop_item &item);
  LLVMValueRef compute_return_err_cond(LLVMValueRef ret_val, uint32_t ret_tid);
  void emit_scope_drops(size_t down_to_depth, LLVMValueRef base_err_cond = nullptr, bool is_fn_exit = false);
  void register_owned_local(const std::string &name, LLVMValueRef slot, uint32_t tid);
  void emit_abi_ret(LLVMValueRef val, uint32_t ret_tid);
  void emit_ret_merging_drop_err(LLVMValueRef ret_val, uint32_t ret_tid);
  LLVMValueRef emit_smart_payload_ptr(const expr *smart_e);
  // `unique(T, init)` / `shared(T, init)`: allocates, stores `init` (dropped into `drop_err_slot`
  // when the allocation fails) and returns the `variant(owner, error)` value.
  struct smart_alloc_desc {
    LLVMValueRef ctx = nullptr; // the allocator of `with allocator = a`
    uint32_t alloc_tid = 0;
    uint32_t alloc_ret_tid = 0;
    std::string alloc_sym;
    std::string free_sym;
  };
  LLVMValueRef emit_make_smart(bool is_unique, uint32_t elem_tid, uint32_t res_tid, LLVMValueRef init_val,
                               const smart_alloc_desc *with_alloc, LLVMValueRef drop_err_slot);
  // `s.clone()` / `s.strong_count()` on a `shared T` or `shared runtime I` value.
  LLVMValueRef emit_error_hook_view(LLVMValueRef ev, bool owner, uint32_t res_tid);
  LLVMValueRef emit_shared_clone(LLVMValueRef sval, uint32_t stid);
  LLVMValueRef emit_shared_strong_count(LLVMValueRef sval, uint32_t stid);
  LLVMValueRef lookup_witness(uint32_t class_tid, uint32_t iface_idx);
  bool emit_runtime_data_and_wit(const expr *rt_e, LLVMValueRef &out_data, LLVMValueRef &out_wit);
  // The data pointer and witness of the `runtime I` value `rv` of type `rtid`.
  void runtime_data_and_wit(LLVMValueRef rv, uint32_t rtid, LLVMValueRef &out_data, LLVMValueRef &out_wit);
  // The `runtime I` value from a data pointer (or control block) and a witness.
  LLVMValueRef pack_runtime(LLVMValueRef data, LLVMValueRef wit);
  // The `runtime I` value of type `target_tid` made from `src` of type `actual_tid`: for a class
  // borrowed as `runtime I`, `src` is the address of the object.
  LLVMValueRef make_runtime_value(LLVMValueRef src, uint32_t actual_tid, uint32_t target_tid);
  // Method `method` of interface `iface` through a witness; `args` follow the receiver, those of
  // parameters passed by pointer as addresses.
  LLVMValueRef emit_virtual_call(LLVMValueRef data, LLVMValueRef wit, uint32_t iface, uint32_t method,
                                 const std::vector<LLVMValueRef> &args, const std::vector<bool> &by_ptr);
  // Address of field `field_index` of interface data through a witness.
  LLVMValueRef runtime_field_ptr(LLVMValueRef data, LLVMValueRef wit, uint32_t field_index);
  LLVMValueRef emit_coerce_to_runtime(const expr *src_e, uint32_t actual_tid, uint32_t target_tid);
  LLVMValueRef maybe_deref_ref(LLVMValueRef v, uint32_t &tid);
  LLVMValueRef emit_expr_coerced(const expr *src_e, uint32_t expected_tid);
  bool type_has_custom_copy(uint32_t tid, int depth = 0) const;
  bool type_has_custom_move(uint32_t tid, int depth = 0) const;
  bool type_has_custom_swap(uint32_t tid, int depth = 0) const;
  LLVMValueRef emit_load_or_copy(LLVMValueRef ptr, uint32_t tid);
  LLVMValueRef emit_move_from_ptr(LLVMValueRef ptr, uint32_t tid);
  void emit_swap_in_place(LLVMValueRef ptr_a, LLVMValueRef ptr_b, uint32_t tid);
  LLVMValueRef emit_field_default(uint32_t class_tid, size_t fi);
  LLVMValueRef emit_default_value(uint32_t tid);
  void emit_fallible_ctor_rollback(LLVMValueRef err_val);
  LLVMValueRef emit_class_ctor_expr(const expr *e, const expr_info &ei);
  bool emit_function_body(const sem_fn &sf);
  bool emit_mir_body(const sem_fn &sf, const mir::body &b); // MIR backend (mir/mir_llvm.cpp)
  bool emit_block(const std::vector<stmt_ptr> &stmts);
  LLVMValueRef emit_outer_var_ptr(const std::string &vname, uint32_t &out_tid);
  LLVMValueRef emit_lambda_value(uint32_t ctid, const std::vector<lambda_cap_init> &caps);
  LLVMValueRef emit_lvalue_ptr(const expr *e, uint32_t &out_tid);
  bool emit_stmt(const stmt *s);
  LLVMValueRef emit_view_elem_eq(LLVMValueRef l, LLVMValueRef r, LLVMTypeRef elem_ty);
  LLVMValueRef emit_view_u8_eq(LLVMValueRef l, LLVMValueRef r);
  LLVMValueRef emit_expr(const expr *e);
};

} // namespace ta_comp
