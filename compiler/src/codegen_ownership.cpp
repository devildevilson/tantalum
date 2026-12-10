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


llvm_emitter::local_slot llvm_emitter::lookup_local(const std::string &name) {
  for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
    auto fit = it->vars.find(name);
    if (fit != it->vars.end()) return fit->second;
  }
  return {};
}


bool llvm_emitter::block_terminated() {
  LLVMBasicBlockRef bb = LLVMGetInsertBlock(builder_);
  return LLVMGetBasicBlockTerminator(bb) != nullptr;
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


void llvm_emitter::emit_drop_checked(const drop_item &item) {
  if (!sema_.types[item.tid].needs_drop) return;
  if (!item.alive_flag) {
    emit_drop_in_place(item.ptr, item.tid, fn_drop_err_slot_);
    return;
  }
  LLVMValueRef alive = LLVMBuildLoad2(builder_, LLVMInt1TypeInContext(ctx_), item.alive_flag, "is.alive");
  LLVMBasicBlockRef run_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drop.run");
  LLVMBasicBlockRef skip_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drop.skip");
  LLVMBuildCondBr(builder_, alive, run_bb, skip_bb);
  LLVMPositionBuilderAtEnd(builder_, run_bb);
  LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 0, 0), item.alive_flag);
  emit_drop_in_place(item.ptr, item.tid, fn_drop_err_slot_);
  LLVMBuildBr(builder_, skip_bb);
  LLVMPositionBuilderAtEnd(builder_, skip_bb);
}


LLVMValueRef llvm_emitter::compute_return_err_cond(LLVMValueRef ret_val, uint32_t ret_tid) {
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMValueRef cond = nullptr;
  if (ret_val) {
    const auto &rt = sema_.types[ret_tid];
    if (rt.kind == sem_type_kind::error_t) {
      cond = LLVMBuildICmp(builder_, LLVMIntNE, ret_val, LLVMConstInt(i32_ty, 0, 0), "ret.iserr");
    } else if (rt.kind == sem_type_kind::variant_t) {
      for (size_t i = 0; i < rt.variant_alts.size(); ++i) {
        if (sema_.types[rt.variant_alts[i]].kind == sem_type_kind::error_t) {
          LLVMValueRef tmp = create_entry_alloca(ret_tid, "edef.ret");
          LLVMBuildStore(builder_, ret_val, tmp);
          LLVMValueRef tag = emit_variant_read_tag(tmp, ret_tid);
          cond = LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                               LLVMConstInt(i32_ty, static_cast<unsigned long long>(i), 0), "ret.iserr");
          break;
        }
      }
    }
  }
  if (fn_drop_err_slot_) {
    LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "edef.derr");
    LLVMValueRef dnz = LLVMBuildICmp(builder_, LLVMIntNE, derr, LLVMConstInt(i32_ty, 0, 0), "edef.dnz");
    cond = cond ? LLVMBuildOr(builder_, cond, dnz, "edef.anyerr") : dnz;
  }
  return cond;
}


void llvm_emitter::emit_scope_drops(size_t down_to_depth, LLVMValueRef base_err_cond, bool is_fn_exit) {
  // Shrink scopes_ while unwinding each frame so outer defer/errdefer NEVER sees
  // shadowed variables from inner scopes; restore scopes_ afterwards for sibling CFG branches.
  std::vector<scope_frame> saved(
      scopes_.begin() + static_cast<std::ptrdiff_t>(down_to_depth), scopes_.end());
  for (size_t idx = saved.size(); idx > 0; --idx) {
    scopes_.resize(down_to_depth + idx);
    const auto &cl = saved[idx - 1].cleanups;
    for (size_t i = cl.size(); i > 0; --i) {
      const auto &item = cl[i - 1];
      if (item.kind == cleanup_item::kind_t::drop) {
        emit_drop_checked(item.drop);
      } else if (item.kind == cleanup_item::kind_t::defer) {
        emit_block(item.defer_stmt->body);
      } else {
        // Dynamically combine base_err_cond with live fn_drop_err_slot_ != 0
        // so errors raised by inner dtor() : error during unwinding trigger outer errdefer!
        LLVMValueRef cond = base_err_cond;
        if (is_fn_exit && fn_drop_err_slot_) {
          LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
          LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "edef.derr");
          LLVMValueRef dnz = LLVMBuildICmp(builder_, LLVMIntNE, derr, LLVMConstInt(i32_ty, 0, 0), "edef.dnz");
          cond = cond ? LLVMBuildOr(builder_, cond, dnz, "edef.dyn") : dnz;
        }
        if (cond != nullptr) {
          LLVMBasicBlockRef run_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errdef.run");
          LLVMBasicBlockRef skip_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errdef.skip");
          LLVMBuildCondBr(builder_, cond, run_bb, skip_bb);
          LLVMPositionBuilderAtEnd(builder_, run_bb);
          emit_block(item.defer_stmt->body);
          if (!block_terminated()) LLVMBuildBr(builder_, skip_bb);
          LLVMPositionBuilderAtEnd(builder_, skip_bb);
        }
      }
    }
  }
  scopes_.resize(down_to_depth);
  for (auto &sf : saved) scopes_.push_back(std::move(sf));
}


void llvm_emitter::register_owned_local(const std::string &name, LLVMValueRef slot, uint32_t tid) {
  LLVMValueRef alive = nullptr;
  if (sema_.types[tid].needs_drop) {
    alive = create_entry_alloca_type(LLVMInt1TypeInContext(ctx_), name + ".alive");
    LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), alive);
    cleanup_item ci;
    ci.kind = cleanup_item::kind_t::drop;
    ci.drop = {slot, tid, alive};
    scopes_.back().cleanups.push_back(ci);
  }
  scopes_.back().vars[name] = {slot, tid, alive};
}


void llvm_emitter::emit_ret_merging_drop_err(LLVMValueRef ret_val, uint32_t ret_tid) {
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  if (cur_fn_->is_test) {
    LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "test.derr");
    LLVMBuildRet(builder_, derr);
    return;
  }
  const auto &rt = sema_.types[ret_tid];
  if (rt.kind == sem_type_kind::unit) {
    LLVMBuildRetVoid(builder_);
    return;
  }
  if (rt.kind == sem_type_kind::error_t) {
    LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "ret.derr");
    LLVMValueRef ok_ret = LLVMBuildICmp(builder_, LLVMIntEQ, ret_val, LLVMConstInt(i32_ty, 0, 0), "ret.ok");
    LLVMValueRef final_err = LLVMBuildSelect(builder_, ok_ret, derr, ret_val, "ret.final");
    emit_abi_ret(final_err, ret_tid);
    return;
  }
  if (rt.kind == sem_type_kind::variant_t) {
    int err_alt = -1;
    for (size_t i = 0; i < rt.variant_alts.size(); ++i) {
      if (sema_.types[rt.variant_alts[i]].kind == sem_type_kind::error_t) {
        err_alt = static_cast<int>(i);
        break;
      }
    }
    if (err_alt >= 0) {
      LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "ret.derr");
      LLVMValueRef has_derr = LLVMBuildICmp(builder_, LLVMIntNE, derr, LLVMConstInt(i32_ty, 0, 0), "has.derr");
      LLVMValueRef rslot = create_entry_alloca(ret_tid, "ret.var");
      LLVMBuildStore(builder_, ret_val, rslot);
      LLVMValueRef rtag = emit_variant_read_tag(rslot, ret_tid);
      LLVMValueRef not_err = LLVMBuildICmp(builder_, LLVMIntNE, rtag,
                                           LLVMConstInt(i32_ty, static_cast<unsigned long long>(err_alt), 0),
                                           "ret.noterr");
      LLVMValueRef override_c = LLVMBuildAnd(builder_, has_derr, not_err, "ret.ovr");

      LLVMBasicBlockRef ovr_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ret.derr.ovr");
      LLVMBasicBlockRef keep_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ret.derr.keep");
      LLVMBuildCondBr(builder_, override_c, ovr_bb, keep_bb);

      LLVMPositionBuilderAtEnd(builder_, ovr_bb);
      if (rt.needs_drop) {
        emit_drop_in_place(rslot, ret_tid, nullptr);
      }
      LLVMValueRef wrapped = maybe_wrap_variant(derr, rt.variant_alts[static_cast<size_t>(err_alt)], ret_tid);
      emit_abi_ret(wrapped, ret_tid);

      LLVMPositionBuilderAtEnd(builder_, keep_bb);
      emit_abi_ret(ret_val, ret_tid);
      return;
    }
  }
  emit_abi_ret(ret_val, ret_tid);
}


LLVMValueRef llvm_emitter::emit_smart_payload_ptr(const expr *smart_e) {
  uint32_t stid = cur_einfo_->at(smart_e).type_id;
  const auto &st = sema_.types[stid];
  LLVMValueRef sval = emit_expr(smart_e);
  if (!sval) return nullptr;
  if (st.kind == sem_type_kind::unique_t) {
    return LLVMBuildExtractValue(builder_, sval, 0, "u.ptr");
  }
  if (st.kind == sem_type_kind::shared_t) {
    LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), st.shared_payload_off, 0);
    return LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), sval, &off_v, 1, "s.pay");
  }
  return nullptr;
}


LLVMValueRef llvm_emitter::lookup_witness(uint32_t class_tid, uint32_t iface_idx) {
  uint64_t key = (static_cast<uint64_t>(class_tid) << 32) | static_cast<uint64_t>(iface_idx);
  return witness_globals_.at(key);
}


bool llvm_emitter::emit_runtime_data_and_wit(const expr *rt_e, LLVMValueRef &out_data, LLVMValueRef &out_wit) {
  uint32_t rtid = cur_einfo_->at(rt_e).type_id;
  LLVMValueRef rv = emit_expr(rt_e);
  if (!rv) return false;
  runtime_data_and_wit(rv, rtid, out_data, out_wit);
  return true;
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
                                             const std::vector<LLVMValueRef> &rest, const std::vector<bool> &by_ptr) {
  const auto &meth = sema_.ifaces[iface].methods[method];
  std::vector<LLVMValueRef> args;
  std::vector<LLVMTypeRef> ptypes;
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
  abi_slot_desc rabi = compute_std_ret_abi(meth.ret_type);
  LLVMTypeRef fty = LLVMFunctionType(abi_ret_llvm_type(rabi), ptypes.data(), static_cast<unsigned>(ptypes.size()), 0);
  const char *res_name = (sema_.types[meth.ret_type].kind == sem_type_kind::unit) ? "" : "rcall";
  LLVMValueRef call_ret = LLVMBuildCall2(builder_, fty, fn_ptr, args.data(), static_cast<unsigned>(args.size()), res_name);
  return uncoerce_abi_ret(call_ret, meth.ret_type, rabi);
}

LLVMValueRef llvm_emitter::runtime_field_ptr(LLVMValueRef dptr, LLVMValueRef wptr, uint32_t field_index) {
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMValueRef off_pos = LLVMConstInt(i64_ty, 32u + 8u * field_index, 0);
  LLVMValueRef off_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &off_pos, 1, "rf.off.p");
  LLVMValueRef byte_off = LLVMBuildLoad2(builder_, i64_ty, off_slot, "rf.off");
  return LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), dptr, &byte_off, 1, "rf.ptr");
}


LLVMValueRef llvm_emitter::emit_coerce_to_runtime(const expr *src_e, uint32_t actual_tid, uint32_t target_tid) {
  if (actual_tid == target_tid) return emit_expr(src_e);
  const auto &at = sema_.types[actual_tid];
  const uint8_t town = sema_.types[target_tid].runtime_own;
  if ((town == TA_OWN_BORROW || town == TA_OWN_MUT_BORROW) && at.kind == sem_type_kind::class_t) {
    // A class is borrowed by address: its own place, or a temporary holding its value.
    uint32_t ltid = 0;
    LLVMValueRef dptr = emit_lvalue_ptr(src_e, ltid);
    if (!dptr) {
      LLVMValueRef oval = emit_expr(src_e);
      if (!oval) return nullptr;
      dptr = create_entry_alloca(actual_tid, "rt.tmp");
      LLVMBuildStore(builder_, oval, dptr);
    }
    return make_runtime_value(dptr, actual_tid, target_tid);
  }
  LLVMValueRef v = emit_expr(src_e);
  if (!v) return nullptr;
  return make_runtime_value(v, actual_tid, target_tid);
}


LLVMValueRef llvm_emitter::maybe_deref_ref(LLVMValueRef v, uint32_t &tid) {
  while (tid < sema_.types.size() && sema_.types[tid].kind == sem_type_kind::ref_t) {
    uint32_t inner = sema_.types[tid].elem_type_id;
    v = emit_load_or_copy(v, inner);
    tid = inner;
  }
  return v;
}


LLVMValueRef llvm_emitter::emit_expr_coerced(const expr *src_e, uint32_t expected_tid) {
  uint32_t actual_tid = cur_einfo_->at(src_e).type_id;
  if (actual_tid == expected_tid) return emit_expr(src_e);
  const auto &at = sema_.types[actual_tid];
  const auto &et = sema_.types[expected_tid];
  if (et.kind == sem_type_kind::ref_t) {
    if (at.kind == sem_type_kind::ref_t) {
      return emit_expr(src_e); // ref mut T -> ref T
    }
    uint32_t ltid = 0;
    LLVMValueRef p = emit_lvalue_ptr(src_e, ltid);
    if (!p) { err_ = "failed to emit lvalue address for ref"; return nullptr; }
    return p;
  }
  if (et.kind == sem_type_kind::runtime_iface_t) {
    return emit_coerce_to_runtime(src_e, actual_tid, expected_tid);
  }
  if (at.kind == sem_type_kind::tuple_t && et.kind == sem_type_kind::tuple_t &&
      at.fields.size() == et.fields.size()) {
    LLVMValueRef src = emit_expr(src_e);
    if (!src) return nullptr;
    LLVMValueRef dst = LLVMGetUndef(llvm_types_[expected_tid]);
    for (size_t i = 0; i < at.fields.size(); ++i) {
      LLVMValueRef fv = LLVMBuildExtractValue(builder_, src, static_cast<unsigned>(i), "tc.e");
      dst = LLVMBuildInsertValue(builder_, dst, fv, static_cast<unsigned>(i), "tc.i");
    }
    return dst;
  }
  if (et.kind == sem_type_kind::variant_t) {
    // Exact match first
    for (uint32_t atid : et.variant_alts) {
      if (atid == actual_tid) {
        LLVMValueRef v = emit_expr(src_e);
        if (!v) return nullptr;
        return maybe_wrap_variant(v, actual_tid, expected_tid);
      }
    }
    // Coercible ref_t alternative (from ref mut T -> ref T, Derived -> ref Base, or lvalue T -> ref [mut] T)
    auto is_same_or_derived = [&](uint32_t sub_tid, uint32_t base_tid) -> bool {
      uint32_t cur = sub_tid;
      while (cur != UINT32_MAX) {
        if (cur == base_tid) return true;
        if (sema_.types[cur].kind != sem_type_kind::class_t) break;
        cur = sema_.types[cur].base_class_tid;
      }
      return false;
    };
    for (uint32_t atid : et.variant_alts) {
      const auto &alt = sema_.types[atid];
      if (alt.kind == sem_type_kind::ref_t) {
        if (at.kind == sem_type_kind::ref_t && is_same_or_derived(at.elem_type_id, alt.elem_type_id)) {
          LLVMValueRef v = emit_expr(src_e);
          if (!v) return nullptr;
          return maybe_wrap_variant(v, atid, expected_tid);
        }
        if (is_same_or_derived(actual_tid, alt.elem_type_id)) {
          uint32_t ltid = 0;
          LLVMValueRef p = emit_lvalue_ptr(src_e, ltid);
          if (!p) { err_ = "failed to emit lvalue address for variant ref"; return nullptr; }
          return maybe_wrap_variant(p, atid, expected_tid);
        }
      }
    }
    // Coercible flags(E) alternative from single enum flag E
    for (uint32_t atid : et.variant_alts) {
      if (sema_.types[atid].kind == sem_type_kind::flags_t &&
          sema_.types[atid].elem_type_id == actual_tid) {
        LLVMValueRef v = emit_expr(src_e);
        if (!v) return nullptr;
        return maybe_wrap_variant(v, atid, expected_tid);
      }
    }
    // Auto-deref ref T matching non-ref T alternative inside variant
    if (at.kind == sem_type_kind::ref_t) {
      for (uint32_t atid : et.variant_alts) {
        if (atid == at.elem_type_id) {
          LLVMValueRef v = emit_expr(src_e);
          if (!v) return nullptr;
          uint32_t dtid = actual_tid;
          v = maybe_deref_ref(v, dtid);
          return maybe_wrap_variant(v, dtid, expected_tid);
        }
      }
    }
    // Coercible runtime_iface_t alternative
    for (uint32_t atid : et.variant_alts) {
      if (sema_.types[atid].kind == sem_type_kind::runtime_iface_t) {
        LLVMValueRef cv = emit_coerce_to_runtime(src_e, actual_tid, atid);
        if (!cv) return nullptr;
        return maybe_wrap_variant(cv, atid, expected_tid);
      }
    }
  }
  LLVMValueRef v = emit_expr(src_e);
  if (!v) return nullptr;
  if (at.kind == sem_type_kind::ref_t) {
    uint32_t dtid = actual_tid;
    v = maybe_deref_ref(v, dtid);
    return maybe_wrap_variant(v, dtid, expected_tid);
  }
  return maybe_wrap_variant(v, actual_tid, expected_tid);
}


bool llvm_emitter::type_has_custom_copy(uint32_t tid, int depth) const {
  if (depth > 32) return false;
  const auto &t = sema_.types[tid];
  if (t.kind == sem_type_kind::class_t) {
    if (!t.copy_symbol.empty()) return true;
    for (const auto &f : t.fields) {
      if (type_has_custom_copy(f.type_id, depth + 1)) return true;
    }
  } else if (t.kind == sem_type_kind::tuple_t) {
    for (const auto &f : t.fields) {
      if (type_has_custom_copy(f.type_id, depth + 1)) return true;
    }
  }
  return false;
}


bool llvm_emitter::type_has_custom_move(uint32_t tid, int depth) const {
  if (depth > 32) return false;
  const auto &t = sema_.types[tid];
  if (t.kind == sem_type_kind::class_t) {
    if (!t.move_symbol.empty()) return true;
    for (const auto &f : t.fields) {
      if (type_has_custom_move(f.type_id, depth + 1)) return true;
    }
  } else if (t.kind == sem_type_kind::tuple_t) {
    for (const auto &f : t.fields) {
      if (type_has_custom_move(f.type_id, depth + 1)) return true;
    }
  }
  return false;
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


LLVMValueRef llvm_emitter::emit_load_or_copy(LLVMValueRef ptr, uint32_t tid) {
  const auto &t = sema_.types[tid];
  if (t.kind == sem_type_kind::class_t && !t.copy_symbol.empty()) {
    LLVMValueRef tmp = create_entry_alloca(tid, "copy.tmp");
    LLVMValueRef args[2] = {tmp, ptr};
    LLVMBuildCall2(builder_, fn_types_.at(t.copy_symbol), fn_vals_.at(t.copy_symbol), args, 2, "");
    return LLVMBuildLoad2(builder_, llvm_types_[tid], tmp, "copy.ld");
  }
  if ((t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) &&
      type_has_custom_copy(tid)) {
    LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
    for (size_t fi = 0; fi < t.fields.size(); ++fi) {
      LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                              static_cast<unsigned>(fi), "cp.f");
      LLVMValueRef fv = emit_load_or_copy(fptr, t.fields[fi].type_id);
      agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "cp.ins");
    }
    return agg;
  }
  return LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "ld");
}


LLVMValueRef llvm_emitter::emit_move_from_ptr(LLVMValueRef ptr, uint32_t tid) {
  const auto &t = sema_.types[tid];
  if (t.kind == sem_type_kind::class_t && !t.move_symbol.empty()) {
    LLVMValueRef tmp = create_entry_alloca(tid, "move.tmp");
    LLVMValueRef margs[2] = {tmp, ptr};
    LLVMBuildCall2(builder_, fn_types_.at(t.move_symbol), fn_vals_.at(t.move_symbol), margs, 2, "");
    return LLVMBuildLoad2(builder_, llvm_types_[tid], tmp, "mv.ld");
  }
  if ((t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) &&
      type_has_custom_move(tid)) {
    LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
    for (size_t fi = 0; fi < t.fields.size(); ++fi) {
      LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                              static_cast<unsigned>(fi), "mv.f");
      LLVMValueRef fv = emit_move_from_ptr(fptr, t.fields[fi].type_id);
      agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "mv.ins");
    }
    return agg;
  }
  return LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "mv.ld");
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


LLVMValueRef llvm_emitter::emit_field_default(uint32_t class_tid, size_t fi) {
  const auto &ct = sema_.types[class_tid];
  const auto &f = ct.fields[fi];
  if (f.default_expr) {
    const auto *saved_e = cur_einfo_;
    auto it = sema_.fn_expr_info.find("__field_defaults__" + ct.name);
    cur_einfo_ = (it != sema_.fn_expr_info.end()) ? &it->second : nullptr;
    LLVMValueRef v = emit_expr_coerced(f.default_expr, f.type_id);
    cur_einfo_ = saved_e;
    return v;
  }
  return emit_default_value(f.type_id);
}


LLVMValueRef llvm_emitter::emit_default_value(uint32_t tid) {
  const auto &t = sema_.types[tid];
  if (t.kind == sem_type_kind::unit) return LLVMConstInt(LLVMInt8TypeInContext(ctx_), 0, 0);
  if (t.kind == sem_type_kind::class_t) {
    if (t.has_custom_default_ctor && !t.default_ctor_returns_error) {
      LLVMValueRef slot = create_entry_alloca(tid, "def.cls");
      LLVMBuildCall2(builder_, fn_types_.at(t.default_ctor_symbol),
                     fn_vals_.at(t.default_ctor_symbol), &slot, 1, "");
      return LLVMBuildLoad2(builder_, llvm_types_[tid], slot, "def.ld");
    }
    if (t.fields.empty()) return LLVMConstNull(llvm_types_[tid]);
    LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
    for (size_t fi = 0; fi < t.fields.size(); ++fi) {
      LLVMValueRef fv = emit_field_default(tid, fi);
      if (!fv) return nullptr;
      agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "def.ins");
    }
    return agg;
  }
  if (t.kind == sem_type_kind::tuple_t) {
    if (t.fields.empty()) return LLVMConstNull(llvm_types_[tid]);
    LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
    for (size_t fi = 0; fi < t.fields.size(); ++fi) {
      LLVMValueRef fv = emit_default_value(t.fields[fi].type_id);
      if (!fv) return nullptr;
      agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "tdef.ins");
    }
    return agg;
  }
  return LLVMConstNull(llvm_types_[tid]);
}


void llvm_emitter::emit_fallible_ctor_rollback(LLVMValueRef err_val) {
  if (!cur_fn_ || !cur_fn_->is_ctor || cur_ctor_field_flags_.empty()) return;
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMValueRef is_err = LLVMBuildICmp(builder_, LLVMIntNE, err_val, LLVMConstInt(i32_ty, 0, 0), "ctor.iserr");
  LLVMBasicBlockRef rb_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.rb");
  LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.ok");
  LLVMBuildCondBr(builder_, is_err, rb_bb, ok_bb);

  LLVMPositionBuilderAtEnd(builder_, rb_bb);
  auto tls = lookup_local("this");
  const auto &ct = sema_.types[cur_fn_->ctor_class_tid];
  for (size_t i = ct.fields.size(); i > 0; --i) {
    size_t fi = i - 1;
    if (!sema_.types[ct.fields[fi].type_id].needs_drop) continue;
    LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[cur_fn_->ctor_class_tid],
                                            tls.ptr, static_cast<unsigned>(fi), "rb.fld");
    emit_drop_checked({fptr, ct.fields[fi].type_id, cur_ctor_field_flags_[fi]});
  }
  LLVMBuildBr(builder_, ok_bb);
  LLVMPositionBuilderAtEnd(builder_, ok_bb);
}


LLVMValueRef llvm_emitter::emit_class_ctor_expr(const expr *e, const expr_info &ei) {
  if (ei.is_ctor_call) {
    LLVMValueRef cls_slot = create_entry_alloca(ei.ctor_class_tid, "ctor.cls");
    std::vector<LLVMValueRef> args;
    std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
    args.push_back(cls_slot);
    const sem_fn *callee_sem = fn_by_sym_.count(ei.resolved_symbol) ? fn_by_sym_.at(ei.resolved_symbol) : nullptr;
    for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
      uint32_t aidx = ei.runtime_arg_indices[k];
      bool pass_mut = (k < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[k];
      if (pass_mut) {
        uint32_t ltid = 0;
        LLVMValueRef aptr = emit_lvalue_ptr(e->elems[aidx].get(), ltid);
        if (!aptr) {
          LLVMValueRef av = emit_expr(e->elems[aidx].get());
          if (!av) return nullptr;
          ltid = cur_einfo_->at(e->elems[aidx].get()).type_id;
          aptr = create_entry_alloca(ltid, "tmp_ctor_arg");
          LLVMBuildStore(builder_, av, aptr);
          if (sema_.types[ltid].needs_drop) temp_drops.push_back({aptr, ltid});
        }
        args.push_back(aptr);
      } else {
        uint32_t exp_pt = (callee_sem && (k + 1) < callee_sem->params.size())
                              ? callee_sem->params[k + 1].type_id
                              : cur_einfo_->at(e->elems[aidx].get()).type_id;
        LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), exp_pt);
        if (!av) return nullptr;
        args.push_back(av);
      }
    }
    LLVMValueRef callee = fn_vals_.at(ei.resolved_symbol);
    LLVMTypeRef fty = fn_types_.at(ei.resolved_symbol);
    if (ei.ctor_returns_error) {
      LLVMValueRef cerr = LLVMBuildCall2(builder_, fty, callee, args.data(),
                                         static_cast<unsigned>(args.size()), "ctor.err");
      for (size_t i = temp_drops.size(); i > 0; --i) {
        emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
      }
      LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
      LLVMValueRef is_ok = LLVMBuildICmp(builder_, LLVMIntEQ, cerr, LLVMConstInt(i32_ty, 0, 0), "ctor.ok");
      LLVMValueRef vslot = create_entry_alloca(ei.type_id, "ctor.vres");
      LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ct.ok");
      LLVMBasicBlockRef err_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ct.err");
      LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ct.done");
      LLVMBuildCondBr(builder_, is_ok, ok_bb, err_bb);

      LLVMPositionBuilderAtEnd(builder_, ok_bb);
      LLVMValueRef obj = LLVMBuildLoad2(builder_, llvm_types_[ei.ctor_class_tid], cls_slot, "ct.obj");
      LLVMBuildStore(builder_, maybe_wrap_variant(obj, ei.ctor_class_tid, ei.type_id), vslot);
      LLVMBuildBr(builder_, done_bb);

      LLVMPositionBuilderAtEnd(builder_, err_bb);
      const auto &vt = sema_.types[ei.type_id];
      uint32_t err_tid = vt.variant_alts[1];
      LLVMBuildStore(builder_, maybe_wrap_variant(cerr, err_tid, ei.type_id), vslot);
      LLVMBuildBr(builder_, done_bb);

      LLVMPositionBuilderAtEnd(builder_, done_bb);
      return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], vslot, "ct.vout");
    }
    LLVMBuildCall2(builder_, fty, callee, args.data(), static_cast<unsigned>(args.size()), "");
    for (size_t i = temp_drops.size(); i > 0; --i) {
      emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
    }
    return LLVMBuildLoad2(builder_, llvm_types_[ei.ctor_class_tid], cls_slot, "ctor.obj");
  }

  if (ei.is_all_fields_ctor) {
    const auto &ct = sema_.types[ei.ctor_class_tid];
    if (ct.fields.empty()) return LLVMConstNull(llvm_types_[ei.ctor_class_tid]);
    LLVMValueRef agg = LLVMGetUndef(llvm_types_[ei.ctor_class_tid]);
    for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
      LLVMValueRef fv = nullptr;
      if (fi < ei.field_arg_indices.size() && ei.field_arg_indices[fi] != UINT32_MAX) {
        fv = emit_expr_coerced(e->elems[ei.field_arg_indices[fi]].get(), ct.fields[fi].type_id);
      } else {
        fv = emit_field_default(ei.ctor_class_tid, fi);
      }
      if (!fv) return nullptr;
      agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "af.ins");
    }
    return agg;
  }
  return nullptr;
}


} // namespace ta_comp
