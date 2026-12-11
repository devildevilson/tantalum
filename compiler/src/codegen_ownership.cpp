// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_internal.hpp"

namespace ta_comp {

LLVMValueRef llvm_emitter::create_entry_alloca_type(LLVMTypeRef ty, const std::string &name) {
  LLVMBasicBlockRef cur_bb = LLVMGetInsertBlock(builder_);
  LLVMBasicBlockRef entry = LLVMGetEntryBasicBlock(cur_llvm_fn_);
  LLVMValueRef first = LLVMGetFirstInstruction(entry);
  if (first) LLVMPositionBuilderBefore(builder_, first);
  else LLVMPositionBuilderAtEnd(builder_, entry);
  LLVMValueRef a = LLVMBuildAlloca(builder_, ty, name.c_str());
  LLVMPositionBuilderAtEnd(builder_, cur_bb);
  return a;
}


LLVMValueRef llvm_emitter::create_entry_alloca(uint32_t tid, const std::string &name) {
  LLVMValueRef a = create_entry_alloca_type(llvm_types_[tid], name);
  uint32_t al = sema_.types[tid].align ? sema_.types[tid].align : 1u;
  LLVMSetAlignment(a, al);
  return a;
}


uint32_t llvm_emitter::round_up_u32(uint32_t v, uint32_t al) {
  return (v + al - 1u) & ~(al - 1u);
}


void llvm_emitter::record_drop_error(LLVMValueRef err_val, LLVMValueRef err_slot) {
  if (!err_slot || !err_val) return;
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMValueRef cur = LLVMBuildLoad2(builder_, i32_ty, err_slot, "derr.cur");
  LLVMValueRef is_zero = LLVMBuildICmp(builder_, LLVMIntEQ, cur, LLVMConstInt(i32_ty, 0, 0), "derr.z");
  LLVMValueRef next = LLVMBuildSelect(builder_, is_zero, err_val, cur, "derr.keep");
  LLVMBuildStore(builder_, next, err_slot);
}


LLVMValueRef llvm_emitter::get_or_emit_unique_deleter(uint32_t elem_tid) {
  auto it = unique_deleters_.find(elem_tid);
  if (it != unique_deleters_.end()) return it->second;

  const auto &et = sema_.types[elem_tid];
  bool has_err = et.drop_has_error;
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMTypeRef ret_ty = has_err ? i32_ty : LLVMVoidTypeInContext(ctx_);
  LLVMTypeRef p_ty = ptr_type();
  LLVMTypeRef fty = LLVMFunctionType(ret_ty, &p_ty, 1, 0);

  std::string dname = "__ta_del_u_" + std::to_string(elem_tid);
  LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
  LLVMSetLinkage(dfn, LLVMPrivateLinkage);
  unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
  if (nounwind_kind != 0) {
    LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                            LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
  }
  unique_deleters_[elem_tid] = dfn;

  // Save current builder/function state
  LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
  LLVMValueRef saved_fn = cur_llvm_fn_;
  const sem_fn *saved_sem_fn = cur_fn_;

  cur_llvm_fn_ = dfn;
  cur_fn_ = nullptr;
  LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
  LLVMPositionBuilderAtEnd(builder_, entry);

  LLVMValueRef err_slot = nullptr;
  if (has_err) {
    err_slot = LLVMBuildAlloca(builder_, i32_ty, "del.err");
    LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), err_slot);
  }

  LLVMValueRef data_ptr = LLVMGetParam(dfn, 0);
  emit_drop_in_place(data_ptr, elem_tid, err_slot);

  // Call allocator free(raw_ptr, total_size, hdr_align); non-zero free error traps immediately
  // Heap block layout for default unique T: [pad | del_fn (at data_ptr - 8) | T (at data_ptr)]
  uint32_t eal = et.align ? et.align : 1u;
  uint32_t hdr_align = (eal > 8u) ? eal : 8u;
  uint32_t hdr_off = round_up_u32(8u, hdr_align);
  uint32_t total_size = round_up_u32(hdr_off + (et.size ? et.size : 1u), hdr_align);
  LLVMValueRef neg_off = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-static_cast<int64_t>(hdr_off)), 1);
  LLVMValueRef raw_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), data_ptr, &neg_off, 1, "u.raw");
  LLVMValueRef free_args[3] = {
      raw_ptr,
      LLVMConstInt(i64_ty, total_size, 0),
      LLVMConstInt(i64_ty, hdr_align, 0)
  };
  LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(sema_.free_fn_sym),
                                     fn_vals_.at(sema_.free_fn_sym), free_args, 3, "ferr");
  LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
  LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
  LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
  LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

  LLVMPositionBuilderAtEnd(builder_, trap_bb);
  LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
  LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
  LLVMBuildUnreachable(builder_);

  LLVMPositionBuilderAtEnd(builder_, done_bb);
  if (has_err) {
    LLVMValueRef rv = LLVMBuildLoad2(builder_, i32_ty, err_slot, "del.rv");
    LLVMBuildRet(builder_, rv);
  } else {
    LLVMBuildRetVoid(builder_);
  }

  cur_llvm_fn_ = saved_fn;
  cur_fn_ = saved_sem_fn;
  if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
  return dfn;
}


LLVMValueRef llvm_emitter::get_or_emit_shared_deleter(uint32_t elem_tid) {
  auto it = shared_deleters_.find(elem_tid);
  if (it != shared_deleters_.end()) return it->second;

  const auto &et = sema_.types[elem_tid];
  uint32_t eal = et.align ? et.align : 1u;
  uint32_t blk_align = (eal > 8u) ? eal : 8u;
  uint32_t pay_off = round_up_u32(16u, eal);
  uint32_t blk_size = round_up_u32(pay_off + et.size, blk_align);

  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMTypeRef p_ty = ptr_type();
  LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);

  std::string dname = "__ta_del_s_" + std::to_string(elem_tid);
  LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
  LLVMSetLinkage(dfn, LLVMPrivateLinkage);
  unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
  if (nounwind_kind != 0) {
    LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                            LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
  }
  shared_deleters_[elem_tid] = dfn;

  LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
  LLVMValueRef saved_fn = cur_llvm_fn_;
  const sem_fn *saved_sem_fn = cur_fn_;

  cur_llvm_fn_ = dfn;
  cur_fn_ = nullptr;
  LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
  LLVMPositionBuilderAtEnd(builder_, entry);

  LLVMValueRef blk_ptr = LLVMGetParam(dfn, 0);
  LLVMValueRef off_v = LLVMConstInt(i64_ty, pay_off, 0);
  LLVMValueRef pay_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk_ptr, &off_v, 1, "s.pay");
  emit_drop_in_place(pay_ptr, elem_tid, nullptr);

  LLVMValueRef free_args[3] = {
      blk_ptr,
      LLVMConstInt(i64_ty, blk_size, 0),
      LLVMConstInt(i64_ty, blk_align, 0)
  };
  LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(sema_.free_fn_sym),
                                     fn_vals_.at(sema_.free_fn_sym), free_args, 3, "ferr");
  LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
  LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
  LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
  LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

  LLVMPositionBuilderAtEnd(builder_, trap_bb);
  LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
  LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
  LLVMBuildUnreachable(builder_);

  LLVMPositionBuilderAtEnd(builder_, done_bb);
  LLVMBuildRetVoid(builder_);

  cur_llvm_fn_ = saved_fn;
  cur_fn_ = saved_sem_fn;
  if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
  return dfn;
}


LLVMValueRef llvm_emitter::get_or_emit_unique_with_deleter(uint32_t alloc_tid,
                                             const std::string &free_sym,
                                             uint32_t elem_tid) {
  uint64_t key = (static_cast<uint64_t>(alloc_tid) << 32) | static_cast<uint64_t>(elem_tid);
  auto it = unique_with_deleters_.find(key);
  if (it != unique_with_deleters_.end()) return it->second;

  const auto &et = sema_.types[elem_tid];
  bool has_err = et.drop_has_error;
  uint32_t eal = et.align ? et.align : 1u;
  uint32_t hdr_align = (eal > 8u) ? eal : 8u;
  // Heap block layout for with-alloc unique T: [alloc_ctx (at raw+0) | ... | del_fn (at data-8) | T (at raw+hdr_off)]
  uint32_t hdr_off = round_up_u32(16u, hdr_align);
  uint32_t total_size = round_up_u32(hdr_off + (et.size ? et.size : 1u), hdr_align);

  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMTypeRef ret_ty = has_err ? i32_ty : LLVMVoidTypeInContext(ctx_);
  LLVMTypeRef p_ty = ptr_type();
  LLVMTypeRef fty = LLVMFunctionType(ret_ty, &p_ty, 1, 0);

  std::string dname = "__ta_del_uw_" + std::to_string(alloc_tid) + "_" + std::to_string(elem_tid);
  LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
  LLVMSetLinkage(dfn, LLVMPrivateLinkage);
  unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
  if (nounwind_kind != 0) {
    LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                            LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
  }
  unique_with_deleters_[key] = dfn;

  LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
  LLVMValueRef saved_fn = cur_llvm_fn_;
  const sem_fn *saved_sem_fn = cur_fn_;

  cur_llvm_fn_ = dfn;
  cur_fn_ = nullptr;
  LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
  LLVMPositionBuilderAtEnd(builder_, entry);

  LLVMValueRef err_slot = nullptr;
  if (has_err) {
    err_slot = LLVMBuildAlloca(builder_, i32_ty, "del.err");
    LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), err_slot);
  }

  LLVMValueRef data_ptr = LLVMGetParam(dfn, 0);
  emit_drop_in_place(data_ptr, elem_tid, err_slot);

  LLVMValueRef neg_off = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-static_cast<int64_t>(hdr_off)), 1);
  LLVMValueRef raw_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), data_ptr, &neg_off, 1, "uw.raw");
  LLVMValueRef arena_this = LLVMBuildLoad2(builder_, p_ty, raw_ptr, "uw.ctx");

  LLVMValueRef free_args[4] = {
      arena_this,
      raw_ptr,
      LLVMConstInt(i64_ty, total_size, 0),
      LLVMConstInt(i64_ty, hdr_align, 0)
  };
  LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(free_sym),
                                     fn_vals_.at(free_sym), free_args, 4, "ferr");
  LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
  LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
  LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
  LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

  LLVMPositionBuilderAtEnd(builder_, trap_bb);
  LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
  LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
  LLVMBuildUnreachable(builder_);

  LLVMPositionBuilderAtEnd(builder_, done_bb);
  if (has_err) {
    LLVMValueRef rv = LLVMBuildLoad2(builder_, i32_ty, err_slot, "del.rv");
    LLVMBuildRet(builder_, rv);
  } else {
    LLVMBuildRetVoid(builder_);
  }

  cur_llvm_fn_ = saved_fn;
  cur_fn_ = saved_sem_fn;
  if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
  return dfn;
}


LLVMValueRef llvm_emitter::get_or_emit_shared_with_deleter(uint32_t alloc_tid,
                                             const std::string &free_sym,
                                             uint32_t elem_tid) {
  uint64_t key = (static_cast<uint64_t>(alloc_tid) << 32) | static_cast<uint64_t>(elem_tid);
  auto it = shared_with_deleters_.find(key);
  if (it != shared_with_deleters_.end()) return it->second;

  const auto &et = sema_.types[elem_tid];
  uint32_t eal = et.align ? et.align : 1u;
  uint32_t blk_align = (eal > 8u) ? eal : 8u;
  uint32_t pay_off = round_up_u32(16u, eal);
  uint32_t base_blk_sz = round_up_u32(pay_off + et.size, blk_align);
  uint32_t ctx_off = round_up_u32(base_blk_sz, 8u);
  uint32_t total_size = round_up_u32(ctx_off + 8u, blk_align);

  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMTypeRef p_ty = ptr_type();
  LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);

  std::string dname = "__ta_del_sw_" + std::to_string(alloc_tid) + "_" + std::to_string(elem_tid);
  LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
  LLVMSetLinkage(dfn, LLVMPrivateLinkage);
  unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
  if (nounwind_kind != 0) {
    LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                            LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
  }
  shared_with_deleters_[key] = dfn;

  LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
  LLVMValueRef saved_fn = cur_llvm_fn_;
  const sem_fn *saved_sem_fn = cur_fn_;

  cur_llvm_fn_ = dfn;
  cur_fn_ = nullptr;
  LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
  LLVMPositionBuilderAtEnd(builder_, entry);

  LLVMValueRef blk_ptr = LLVMGetParam(dfn, 0);
  LLVMValueRef off_v = LLVMConstInt(i64_ty, pay_off, 0);
  LLVMValueRef pay_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk_ptr, &off_v, 1, "sw.pay");
  emit_drop_in_place(pay_ptr, elem_tid, nullptr);

  LLVMValueRef off_ctx = LLVMConstInt(i64_ty, ctx_off, 0);
  LLVMValueRef ctx_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk_ptr, &off_ctx, 1, "sw.cslot");
  LLVMValueRef arena_this = LLVMBuildLoad2(builder_, p_ty, ctx_slot, "sw.ctx");

  LLVMValueRef free_args[4] = {
      arena_this,
      blk_ptr,
      LLVMConstInt(i64_ty, total_size, 0),
      LLVMConstInt(i64_ty, blk_align, 0)
  };
  LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(free_sym),
                                     fn_vals_.at(free_sym), free_args, 4, "ferr");
  LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
  LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
  LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
  LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

  LLVMPositionBuilderAtEnd(builder_, trap_bb);
  LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
  LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
  LLVMBuildUnreachable(builder_);

  LLVMPositionBuilderAtEnd(builder_, done_bb);
  LLVMBuildRetVoid(builder_);

  cur_llvm_fn_ = saved_fn;
  cur_fn_ = saved_sem_fn;
  if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
  return dfn;
}


void llvm_emitter::emit_drop_in_place(LLVMValueRef ptr, uint32_t tid, LLVMValueRef err_slot) {
  const auto &t = sema_.types[tid];
  if (!t.needs_drop) return;

  switch (t.kind) {
    case sem_type_kind::class_t: {
      if (!t.dtor_symbol.empty()) {
        LLVMValueRef dcallee = fn_vals_.at(t.dtor_symbol);
        LLVMTypeRef dfty = fn_types_.at(t.dtor_symbol);
        if (t.dtor_returns_error) {
          LLVMValueRef derr = LLVMBuildCall2(builder_, dfty, dcallee, &ptr, 1, "dtor.err");
          record_drop_error(derr, err_slot);
        } else {
          LLVMBuildCall2(builder_, dfty, dcallee, &ptr, 1, "");
        }
      }
      for (size_t i = t.fields.size(); i > t.base_field_count; --i) {
        size_t fi = i - 1;
        if (!sema_.types[t.fields[fi].type_id].needs_drop) continue;
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                                static_cast<unsigned>(fi), "drop.fld");
        emit_drop_in_place(fptr, t.fields[fi].type_id, err_slot);
      }
      if (t.base_class_tid != UINT32_MAX && sema_.types[t.base_class_tid].needs_drop) {
        emit_drop_in_place(ptr, t.base_class_tid, err_slot);
      }
      break;
    }

    case sem_type_kind::tuple_t: {
      for (size_t i = t.fields.size(); i > 0; --i) {
        size_t fi = i - 1;
        if (!sema_.types[t.fields[fi].type_id].needs_drop) continue;
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                                static_cast<unsigned>(fi), "drop.tup");
        emit_drop_in_place(fptr, t.fields[fi].type_id, err_slot);
      }
      break;
    }

    case sem_type_kind::array_t: {
      if (t.array_len == 0 || !sema_.types[t.elem_type_id].needs_drop) break;
      LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
      LLVMValueRef idx_slot = create_entry_alloca_type(i64_ty, "drop.arr.i");
      LLVMBuildStore(builder_, LLVMConstInt(i64_ty, t.array_len, 0), idx_slot);
      LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "da.cond");
      LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "da.body");
      LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "da.end");
      LLVMBuildBr(builder_, cond_bb);
      LLVMPositionBuilderAtEnd(builder_, cond_bb);
      LLVMValueRef cur = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "da.i");
      LLVMValueRef nz = LLVMBuildICmp(builder_, LLVMIntNE, cur, LLVMConstInt(i64_ty, 0, 0), "da.nz");
      LLVMBuildCondBr(builder_, nz, body_bb, end_bb);
      LLVMPositionBuilderAtEnd(builder_, body_bb);
      LLVMValueRef dec = LLVMBuildSub(builder_, cur, LLVMConstInt(i64_ty, 1, 0), "da.dec");
      LLVMBuildStore(builder_, dec, idx_slot);
      LLVMValueRef eptr = LLVMBuildGEP2(builder_, llvm_types_[t.elem_type_id], ptr, &dec, 1, "da.ep");
      emit_drop_in_place(eptr, t.elem_type_id, err_slot);
      LLVMBuildBr(builder_, cond_bb);
      LLVMPositionBuilderAtEnd(builder_, end_bb);
      break;
    }

    case sem_type_kind::variant_t: {
      LLVMValueRef tag = emit_variant_read_tag(ptr, tid);
      LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dv.end");
      std::vector<std::pair<uint32_t, LLVMBasicBlockRef>> arms;
      for (uint32_t a = 0; a < t.variant_alts.size(); ++a) {
        if (sema_.types[t.variant_alts[a]].needs_drop) {
          arms.push_back({a, LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dv.arm")});
        }
      }
      LLVMValueRef sw = LLVMBuildSwitch(builder_, tag, end_bb, static_cast<unsigned>(arms.size()));
      LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
      for (const auto &[a, abb] : arms) {
        LLVMAddCase(sw, LLVMConstInt(i32_ty, a, 0), abb);
      }
      for (const auto &[a, abb] : arms) {
        LLVMPositionBuilderAtEnd(builder_, abb);
        LLVMValueRef pptr = emit_variant_payload_ptr(ptr, tid);
        emit_drop_in_place(pptr, t.variant_alts[a], err_slot);
        LLVMBuildBr(builder_, end_bb);
      }
      LLVMPositionBuilderAtEnd(builder_, end_bb);
      break;
    }

    case sem_type_kind::unique_t: {
      LLVMValueRef uval = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "du.val");
      LLVMValueRef dptr = LLVMBuildExtractValue(builder_, uval, 0, "du.ptr");
      LLVMValueRef del  = LLVMBuildExtractValue(builder_, uval, 1, "du.del");
      LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, dptr, LLVMConstNull(ptr_type()), "du.nn");
      LLVMBasicBlockRef run_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "du.run");
      LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "du.done");
      LLVMBuildCondBr(builder_, nn, run_bb, done_bb);

      LLVMPositionBuilderAtEnd(builder_, run_bb);
      LLVMTypeRef p_ty = ptr_type();
      if (t.drop_has_error) {
        LLVMTypeRef dty = LLVMFunctionType(LLVMInt32TypeInContext(ctx_), &p_ty, 1, 0);
        LLVMValueRef derr = LLVMBuildCall2(builder_, dty, del, &dptr, 1, "du.err");
        record_drop_error(derr, err_slot);
      } else {
        LLVMTypeRef dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
        LLVMBuildCall2(builder_, dty, del, &dptr, 1, "");
      }
      LLVMBuildBr(builder_, done_bb);
      LLVMPositionBuilderAtEnd(builder_, done_bb);
      break;
    }

    case sem_type_kind::shared_t: {
      LLVMValueRef blk = LLVMBuildLoad2(builder_, ptr_type(), ptr, "ds.blk");
      LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, blk, LLVMConstNull(ptr_type()), "ds.nn");
      LLVMBasicBlockRef dec_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ds.dec");
      LLVMBasicBlockRef free_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ds.free");
      LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ds.done");
      LLVMBuildCondBr(builder_, nn, dec_bb, done_bb);

      LLVMPositionBuilderAtEnd(builder_, dec_bb);
      LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
      LLVMValueRef prev = LLVMBuildAtomicRMW(builder_, LLVMAtomicRMWBinOpSub, blk,
                                             LLVMConstInt(i64_ty, 1, 0),
                                             LLVMAtomicOrderingAcquireRelease, 0);
      LLVMSetAlignment(prev, 8);
      LLVMValueRef is_last = LLVMBuildICmp(builder_, LLVMIntEQ, prev, LLVMConstInt(i64_ty, 1, 0), "ds.last");
      LLVMBuildCondBr(builder_, is_last, free_bb, done_bb);

      LLVMPositionBuilderAtEnd(builder_, free_bb);
      LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
      LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk, &off8, 1, "ds.dslot");
      LLVMValueRef del = LLVMBuildLoad2(builder_, ptr_type(), del_slot, "ds.del");
      LLVMTypeRef p_ty = ptr_type();
      LLVMTypeRef dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
      LLVMBuildCall2(builder_, dty, del, &blk, 1, "");
      LLVMBuildBr(builder_, done_bb);

      LLVMPositionBuilderAtEnd(builder_, done_bb);
      break;
    }

    case sem_type_kind::runtime_iface_t: {
      if (t.runtime_own == TA_OWN_UNIQUE) {
        // 16-byte layout { data_ptr, wit_ptr }; deleter lives at *(ptr*)(data_ptr - 8)
        LLVMValueRef uval = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "dru.val");
        LLVMValueRef dptr = LLVMBuildExtractValue(builder_, uval, 0, "dru.ptr");
        LLVMValueRef wit  = LLVMBuildExtractValue(builder_, uval, 1, "dru.wit");
        LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, dptr, LLVMConstNull(ptr_type()), "dru.nn");
        LLVMBasicBlockRef run_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.run");
        LLVMBasicBlockRef fall_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.fall");
        LLVMBasicBlockRef inf_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.inf");
        LLVMBasicBlockRef done_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.done");
        LLVMBuildCondBr(builder_, nn, run_bb, done_bb);

        LLVMPositionBuilderAtEnd(builder_, run_bb);
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
        LLVMTypeRef p_ty = ptr_type();
        LLVMValueRef neg8 = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-8LL), 1);
        LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), dptr, &neg8, 1, "dru.dslot");
        LLVMValueRef del = LLVMBuildLoad2(builder_, p_ty, del_slot, "dru.del");
        LLVMValueRef off12 = LLVMConstInt(i64_ty, 12, 0);
        LLVMValueRef fslot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wit, &off12, 1, "dru.fslot");
        LLVMValueRef wflags = LLVMBuildLoad2(builder_, i32_ty, fslot, "dru.flags");
        LLVMValueRef has_err = LLVMBuildICmp(builder_, LLVMIntNE,
                                             LLVMBuildAnd(builder_, wflags, LLVMConstInt(i32_ty, 1, 0), "dru.ebit"),
                                             LLVMConstInt(i32_ty, 0, 0), "dru.haserr");
        LLVMBuildCondBr(builder_, has_err, fall_bb, inf_bb);

        LLVMPositionBuilderAtEnd(builder_, fall_bb);
        LLVMTypeRef f_dty = LLVMFunctionType(i32_ty, &p_ty, 1, 0);
        LLVMValueRef rc = LLVMBuildCall2(builder_, f_dty, del, &dptr, 1, "dru.rc");
        if (err_slot) {
          LLVMValueRef cur_e = LLVMBuildLoad2(builder_, i32_ty, err_slot, "dru.ce");
          LLVMValueRef keep_cur = LLVMBuildICmp(builder_, LLVMIntNE, cur_e, LLVMConstInt(i32_ty, 0, 0), "dru.k");
          LLVMValueRef next_e = LLVMBuildSelect(builder_, keep_cur, cur_e, rc, "dru.ne");
          LLVMBuildStore(builder_, next_e, err_slot);
        }
        LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, inf_bb);
        LLVMTypeRef v_dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
        LLVMBuildCall2(builder_, v_dty, del, &dptr, 1, "");
        LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, done_bb);
      } else if (t.runtime_own == TA_OWN_SHARED) {
        LLVMValueRef sval = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "drs.val");
        LLVMValueRef blk = LLVMBuildExtractValue(builder_, sval, 0, "drs.blk");
        LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, blk, LLVMConstNull(ptr_type()), "drs.nn");
        LLVMBasicBlockRef dec_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drs.dec");
        LLVMBasicBlockRef free_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drs.free");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drs.done");
        LLVMBuildCondBr(builder_, nn, dec_bb, done_bb);
        LLVMPositionBuilderAtEnd(builder_, dec_bb);
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef prev = LLVMBuildAtomicRMW(builder_, LLVMAtomicRMWBinOpSub, blk,
                                               LLVMConstInt(i64_ty, 1, 0),
                                               LLVMAtomicOrderingAcquireRelease, 0);
        LLVMSetAlignment(prev, 8);
        LLVMValueRef is_last = LLVMBuildICmp(builder_, LLVMIntEQ, prev, LLVMConstInt(i64_ty, 1, 0), "drs.last");
        LLVMBuildCondBr(builder_, is_last, free_bb, done_bb);
        LLVMPositionBuilderAtEnd(builder_, free_bb);
        LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
        LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk, &off8, 1, "drs.dslot");
        LLVMValueRef del = LLVMBuildLoad2(builder_, ptr_type(), del_slot, "drs.del");
        LLVMTypeRef p_ty = ptr_type();
        LLVMTypeRef dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
        LLVMBuildCall2(builder_, dty, del, &blk, 1, "");
        LLVMBuildBr(builder_, done_bb);
        LLVMPositionBuilderAtEnd(builder_, done_bb);
      }
      break;
    }

    default:
      break;
  }
}


LLVMValueRef llvm_emitter::lookup_witness(uint32_t class_tid, uint32_t iface_idx) {
  uint64_t key = (static_cast<uint64_t>(class_tid) << 32) | static_cast<uint64_t>(iface_idx);
  return witness_globals_.at(key);
}


void llvm_emitter::runtime_data_and_wit(LLVMValueRef rv, uint32_t rtid, LLVMValueRef &out_data, LLVMValueRef &out_wit) {
  const auto &rt = sema_.types[rtid];
  if (rt.runtime_own == TA_OWN_UNIQUE) {
    out_data = LLVMBuildExtractValue(builder_, rv, 0, "rt.data");
    out_wit  = LLVMBuildExtractValue(builder_, rv, 1, "rt.wit");
    return;
  }
  if (rt.runtime_own == TA_OWN_SHARED) {
    LLVMValueRef blk = LLVMBuildExtractValue(builder_, rv, 0, "rt.blk");
    out_wit          = LLVMBuildExtractValue(builder_, rv, 1, "rt.wit");
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
    LLVMValueRef pslot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), out_wit, &off8, 1, "rt.poff.p");
    LLVMValueRef poff32 = LLVMBuildLoad2(builder_, i32_ty, pslot, "rt.poff32");
    LLVMValueRef poff64 = LLVMBuildZExt(builder_, poff32, i64_ty, "rt.poff64");
    out_data = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk, &poff64, 1, "rt.data");
    return;
  }
  // TA_OWN_BORROW / TA_OWN_MUT_BORROW
  out_data = LLVMBuildExtractValue(builder_, rv, 0, "rt.data");
  out_wit  = LLVMBuildExtractValue(builder_, rv, 1, "rt.wit");
}

LLVMValueRef llvm_emitter::pack_runtime(LLVMValueRef a, LLVMValueRef b) {
  LLVMValueRef v = LLVMGetUndef(unique_struct_type());
  v = LLVMBuildInsertValue(builder_, v, a, 0, "rt.f0");
  v = LLVMBuildInsertValue(builder_, v, b, 1, "rt.f1");
  return v;
}

LLVMValueRef llvm_emitter::make_runtime_value(LLVMValueRef src, uint32_t actual_tid, uint32_t target_tid) {
  const auto &at = sema_.types[actual_tid];
  const auto &et = sema_.types[target_tid];
  const uint32_t ti = et.runtime_iface_idx;
  const uint8_t town = et.runtime_own;
  if (town == TA_OWN_BORROW || town == TA_OWN_MUT_BORROW) {
    if (at.kind == sem_type_kind::class_t) return pack_runtime(src, lookup_witness(actual_tid, ti));
    if (at.kind == sem_type_kind::ref_t) return pack_runtime(src, lookup_witness(at.elem_type_id, ti));
    if (at.kind == sem_type_kind::unique_t) {
      return pack_runtime(LLVMBuildExtractValue(builder_, src, 0, "u.p"), lookup_witness(at.elem_type_id, ti));
    }
    if (at.kind == sem_type_kind::shared_t) {
      LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), at.shared_payload_off, 0);
      LLVMValueRef dptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), src, &off_v, 1, "s.p");
      return pack_runtime(dptr, lookup_witness(at.elem_type_id, ti));
    }
    if (at.kind == sem_type_kind::runtime_iface_t) {
      LLVMValueRef dptr = nullptr, wptr = nullptr;
      runtime_data_and_wit(src, actual_tid, dptr, wptr);
      return pack_runtime(dptr, wptr);
    }
  }
  if (town == TA_OWN_UNIQUE && at.kind == sem_type_kind::unique_t) {
    return pack_runtime(LLVMBuildExtractValue(builder_, src, 0, "u.p"), lookup_witness(at.elem_type_id, ti));
  }
  if (town == TA_OWN_SHARED && at.kind == sem_type_kind::shared_t) {
    return pack_runtime(src, lookup_witness(at.elem_type_id, ti));
  }
  return src; // a `runtime` value of the same ownership: the witness prefix is reused
}

LLVMValueRef llvm_emitter::emit_virtual_call(LLVMValueRef dptr, LLVMValueRef wptr, uint32_t iface, uint32_t method,
                                             const std::vector<LLVMValueRef> &rest, const std::vector<bool> &by_ptr,
                                             LLVMValueRef sret_dest) {
  const auto &meth = sema_.ifaces[iface].methods[method];
  abi_slot_desc rabi = compute_std_ret_abi(meth.ret_type);
  const bool sret = rabi.mode == abi_slot_desc::mode_t::indirect_sret;
  std::vector<LLVMValueRef> args;
  std::vector<LLVMTypeRef> ptypes;
  LLVMValueRef sret_slot = nullptr;
  if (sret) {
    sret_slot = sret_dest ? sret_dest : create_entry_alloca(meth.ret_type, "sret.tmp");
    args.push_back(sret_slot);
    ptypes.push_back(ptr_type());
  }
  args.push_back(dptr);
  ptypes.push_back(ptr_type());
  for (size_t k = 0; k < rest.size(); ++k) {
    ptypes.push_back(by_ptr[k] ? ptr_type() : llvm_types_[meth.param_types[k]]);
    args.push_back(rest[k]);
  }
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMValueRef off24 = LLVMConstInt(i64_ty, 24u, 0);
  LLVMValueRef moff_p = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &off24, 1, "rm.moff.p");
  LLVMValueRef m_base = LLVMBuildLoad2(builder_, i64_ty, moff_p, "rm.mbase");
  LLVMValueRef m_pos = LLVMBuildAdd(builder_, m_base, LLVMConstInt(i64_ty, 8u * method, 0), "rm.pos");
  LLVMValueRef m_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &m_pos, 1, "rm.slot");
  LLVMValueRef fn_ptr = LLVMBuildLoad2(builder_, ptr_type(), m_slot, "rm.fn");
  LLVMTypeRef fty = LLVMFunctionType(abi_ret_llvm_type(rabi), ptypes.data(), static_cast<unsigned>(ptypes.size()), 0);
  const char *res_name = (sret || sema_.types[meth.ret_type].kind == sem_type_kind::unit) ? "" : "rcall";
  LLVMValueRef call_ret = LLVMBuildCall2(builder_, fty, fn_ptr, args.data(), static_cast<unsigned>(args.size()), res_name);
  if (sret) {
    add_sret_call_attrs(call_ret, meth.ret_type);
    if (sret_dest) return nullptr;
    return LLVMBuildLoad2(builder_, llvm_types_[meth.ret_type], sret_slot, "sret.ld");
  }
  return uncoerce_abi_ret(call_ret, meth.ret_type, rabi);
}

LLVMValueRef llvm_emitter::runtime_field_ptr(LLVMValueRef dptr, LLVMValueRef wptr, uint32_t field_index) {
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMValueRef off_pos = LLVMConstInt(i64_ty, 32u + 8u * field_index, 0);
  LLVMValueRef off_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &off_pos, 1, "rf.off.p");
  LLVMValueRef byte_off = LLVMBuildLoad2(builder_, i64_ty, off_slot, "rf.off");
  return LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), dptr, &byte_off, 1, "rf.ptr");
}


bool llvm_emitter::type_has_custom_swap(uint32_t tid, int depth) const {
  if (depth > 32) return false;
  const auto &t = sema_.types[tid];
  if (t.kind == sem_type_kind::class_t) {
    if (!t.swap_symbol.empty()) return true;
    for (const auto &f : t.fields) {
      if (type_has_custom_swap(f.type_id, depth + 1)) return true;
    }
  } else if (t.kind == sem_type_kind::tuple_t) {
    for (const auto &f : t.fields) {
      if (type_has_custom_swap(f.type_id, depth + 1)) return true;
    }
  } else if (t.kind == sem_type_kind::array_t) {
    return t.array_len > 0 && type_has_custom_swap(t.elem_type_id, depth + 1);
  }
  return false;
}


void llvm_emitter::emit_swap_in_place(LLVMValueRef ptr_a, LLVMValueRef ptr_b, uint32_t tid) {
  const auto &t = sema_.types[tid];
  if (t.kind == sem_type_kind::class_t && !t.swap_symbol.empty()) {
    LLVMValueRef sargs[2] = {ptr_a, ptr_b};
    LLVMBuildCall2(builder_, fn_types_.at(t.swap_symbol), fn_vals_.at(t.swap_symbol), sargs, 2, "");
    return;
  }
  if ((t.kind == sem_type_kind::class_t && !t.fields.empty()) ||
      (t.kind == sem_type_kind::tuple_t && type_has_custom_swap(tid))) {
    for (size_t fi = 0; fi < t.fields.size(); ++fi) {
      LLVMValueRef fa = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr_a,
                                            static_cast<unsigned>(fi), "sw.fa");
      LLVMValueRef fb = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr_b,
                                            static_cast<unsigned>(fi), "sw.fb");
      emit_swap_in_place(fa, fb, t.fields[fi].type_id);
    }
    return;
  }
  if (t.kind == sem_type_kind::array_t && type_has_custom_swap(tid)) {
    for (uint64_t i = 0; i < t.array_len; ++i) {
      LLVMValueRef idx = LLVMConstInt(LLVMInt64TypeInContext(ctx_), i, 0);
      LLVMValueRef ea = LLVMBuildGEP2(builder_, llvm_types_[t.elem_type_id], ptr_a, &idx, 1, "sw.ea");
      LLVMValueRef eb = LLVMBuildGEP2(builder_, llvm_types_[t.elem_type_id], ptr_b, &idx, 1, "sw.eb");
      emit_swap_in_place(ea, eb, t.elem_type_id);
    }
    return;
  }
  LLVMValueRef va = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr_a, "sw.a");
  LLVMValueRef vb = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr_b, "sw.b");
  LLVMBuildStore(builder_, vb, ptr_a);
  LLVMBuildStore(builder_, va, ptr_b);
}


} // namespace ta_comp
