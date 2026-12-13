// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_internal.hpp"

namespace ta_comp {

LLVMValueRef llvm_emitter::maybe_wrap_variant(LLVMValueRef val, uint32_t actual_tid, uint32_t expected_tid) {
  if (actual_tid == expected_tid) return val;
  const auto &vt = sema_.types[expected_tid];
  if (vt.kind != sem_type_kind::variant_t) return val;
  int alt_idx = -1;
  for (size_t i = 0; i < vt.variant_alts.size(); ++i) {
    if (vt.variant_alts[i] == actual_tid) { alt_idx = static_cast<int>(i); break; }
  }
  if (alt_idx < 0) return val;

  LLVMValueRef slot = create_entry_alloca(expected_tid, "var.wrap");
  LLVMBuildStore(builder_, LLVMConstNull(llvm_types_[expected_tid]), slot);
  if (vt.variant_tag_bytes > 0) {
    LLVMTypeRef tty = variant_tag_llvm_type(vt.variant_tag_bytes);
    LLVMBuildStore(builder_, LLVMConstInt(tty, static_cast<unsigned long long>(alt_idx), 0), slot);
  }
  if (sema_.types[actual_tid].kind != sem_type_kind::unit && val) {
    LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), vt.variant_payload_off, 0);
    LLVMValueRef pptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), slot, &off_v, 1, "var.pay");
    LLVMBuildStore(builder_, val, pptr);
  }
  return LLVMBuildLoad2(builder_, llvm_types_[expected_tid], slot, "var.val");
}


LLVMValueRef llvm_emitter::emit_view_elem_eq(LLVMValueRef l, LLVMValueRef r, LLVMTypeRef elem_ty) {
  LLVMTypeRef i1_ty = LLVMInt1TypeInContext(ctx_);
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMValueRef lp = LLVMBuildExtractValue(builder_, l, 0, "se.lp");
  LLVMValueRef ll = LLVMBuildExtractValue(builder_, l, 1, "se.ll");
  LLVMValueRef rp = LLVMBuildExtractValue(builder_, r, 0, "se.rp");
  LLVMValueRef rl = LLVMBuildExtractValue(builder_, r, 1, "se.rl");
  LLVMValueRef res_slot = create_entry_alloca_type(i1_ty, "se.res");
  LLVMValueRef idx_slot = create_entry_alloca_type(i64_ty, "se.idx");
  LLVMBuildStore(builder_, LLVMConstInt(i1_ty, 0, 0), res_slot);
  LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
  LLVMValueRef len_eq = LLVMBuildICmp(builder_, LLVMIntEQ, ll, rl, "se.leq");
  LLVMBasicBlockRef loop_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.loop");
  LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.body");
  LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.step");
  LLVMBasicBlockRef eq_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.eq");
  LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.done");
  LLVMBuildCondBr(builder_, len_eq, loop_bb, done_bb);

  LLVMPositionBuilderAtEnd(builder_, loop_bb);
  LLVMValueRef ci = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "se.i");
  LLVMValueRef more = LLVMBuildICmp(builder_, LLVMIntULT, ci, ll, "se.more");
  LLVMBuildCondBr(builder_, more, body_bb, eq_bb);

  LLVMPositionBuilderAtEnd(builder_, body_bb);
  LLVMValueRef lb = LLVMBuildLoad2(builder_, elem_ty, LLVMBuildGEP2(builder_, elem_ty, lp, &ci, 1, "se.lbp"), "se.lb");
  LLVMValueRef rb = LLVMBuildLoad2(builder_, elem_ty, LLVMBuildGEP2(builder_, elem_ty, rp, &ci, 1, "se.rbp"), "se.rb");
  LLVMValueRef beq = LLVMBuildICmp(builder_, LLVMIntEQ, lb, rb, "se.beq");
  LLVMBuildCondBr(builder_, beq, step_bb, done_bb);

  LLVMPositionBuilderAtEnd(builder_, step_bb);
  LLVMBuildStore(builder_, LLVMBuildAdd(builder_, ci, LLVMConstInt(i64_ty, 1, 0), "se.ni"), idx_slot);
  LLVMBuildBr(builder_, loop_bb);

  LLVMPositionBuilderAtEnd(builder_, eq_bb);
  LLVMBuildStore(builder_, LLVMConstInt(i1_ty, 1, 0), res_slot);
  LLVMBuildBr(builder_, done_bb);

  LLVMPositionBuilderAtEnd(builder_, done_bb);
  return LLVMBuildLoad2(builder_, i1_ty, res_slot, "se.out");
}


// The runtime hook returns the path, owner or declaring module for error code `ev`,
// or an empty view when no hook is registered.
LLVMValueRef llvm_emitter::emit_error_hook_view(LLVMValueRef ev, unsigned slot, uint32_t res_tid) {
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef arr_ty = LLVMArrayType2(i64_ty, 4);
  LLVMValueRef idx0[2] = {LLVMConstInt(i64_ty, 0, 0), LLVMConstInt(i64_ty, 0, 0)};
  LLVMValueRef idx_fn[2] = {
      LLVMConstInt(i64_ty, 0, 0),
      LLVMConstInt(i64_ty, slot, 0)
  };
  LLVMValueRef reg_i = LLVMBuildLoad2(builder_, i64_ty,
                                      LLVMBuildGEP2(builder_, arr_ty, rt_hooks_global_, idx0, 2, "rh.regp"),
                                      "rh.regi");
  LLVMSetVolatile(reg_i, 1);
  LLVMValueRef fn_i  = LLVMBuildLoad2(builder_, i64_ty,
                                      LLVMBuildGEP2(builder_, arr_ty, rt_hooks_global_, idx_fn, 2, "rh.fnp"),
                                      "rh.fni");
  LLVMSetVolatile(fn_i, 1);
  LLVMValueRef has_fn = LLVMBuildICmp(builder_, LLVMIntNE, fn_i, LLVMConstInt(i64_ty, 0, 0), "rh.ok");
  LLVMValueRef res_slot = create_entry_alloca(res_tid, "rh.res");
  LLVMBuildStore(builder_, LLVMConstNull(view_struct_type()), res_slot);

  LLVMBasicBlockRef call_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "rh.call");
  LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "rh.done");
  LLVMBuildCondBr(builder_, has_fn, call_bb, done_bb);

  LLVMPositionBuilderAtEnd(builder_, call_bb);
  LLVMValueRef reg_p = LLVMBuildIntToPtr(builder_, reg_i, ptr_type(), "rh.reg");
  LLVMValueRef fn_p  = LLVMBuildIntToPtr(builder_, fn_i, ptr_type(), "rh.fn");
  LLVMTypeRef ptypes[2] = {ptr_type(), i32_ty};
  LLVMTypeRef fty = LLVMFunctionType(view_struct_type(), ptypes, 2, 0);
  LLVMValueRef cargs[2] = {reg_p, ev};
  LLVMValueRef rv = LLVMBuildCall2(builder_, fty, fn_p, cargs, 2, "rh.v");
  LLVMBuildStore(builder_, rv, res_slot);
  LLVMBuildBr(builder_, done_bb);

  LLVMPositionBuilderAtEnd(builder_, done_bb);
  return LLVMBuildLoad2(builder_, view_struct_type(), res_slot, "rh.out");
}

LLVMValueRef llvm_emitter::emit_shared_clone(LLVMValueRef sval, uint32_t stid) {
  LLVMValueRef blk = (sema_.types[stid].kind == sem_type_kind::runtime_iface_t)
                         ? LLVMBuildExtractValue(builder_, sval, 0, "rs.blk")
                         : sval;
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMValueRef rmw = LLVMBuildAtomicRMW(builder_, LLVMAtomicRMWBinOpAdd, blk,
                                        LLVMConstInt(i64_ty, 1, 0),
                                        LLVMAtomicOrderingMonotonic, 0);
  LLVMSetAlignment(rmw, 8);
  return sval;
}

LLVMValueRef llvm_emitter::emit_shared_strong_count(LLVMValueRef sval, uint32_t stid) {
  LLVMValueRef blk = (sema_.types[stid].kind == sem_type_kind::runtime_iface_t)
                         ? LLVMBuildExtractValue(builder_, sval, 0, "rs.blk")
                         : sval;
  LLVMValueRef ld = LLVMBuildLoad2(builder_, LLVMInt64TypeInContext(ctx_), blk, "s.cnt");
  LLVMSetAlignment(ld, 8);
  LLVMSetOrdering(ld, LLVMAtomicOrderingAcquire);
  return ld;
}

LLVMValueRef llvm_emitter::emit_make_smart(bool is_u, uint32_t elem_tid, uint32_t res_tid, LLVMValueRef init_val,
                                           const smart_alloc_desc *wa, LLVMValueRef drop_err_slot,
                                           const sem_fn *ctor, std::vector<LLVMValueRef> ctor_args) {
  const auto &et = sema_.types[elem_tid];
  const auto &ret_vt = sema_.types[res_tid];
  uint32_t owner_tid = ret_vt.variant_alts[0];
  uint32_t err_tid   = ret_vt.variant_alts[1];

  uint64_t alloc_sz = 0, alloc_al = 0;
  uint32_t uw_hdr_off = 0, sw_ctx_off = 0;
  if (is_u) {
    uint32_t eal = et.align ? et.align : 1u;
    uint32_t hdr_align = (eal > 8u) ? eal : 8u;
    uw_hdr_off = wa ? round_up_u32(16u, hdr_align) : round_up_u32(8u, hdr_align);
    alloc_sz = round_up_u32(uw_hdr_off + (et.size ? et.size : 1u), hdr_align);
    alloc_al = hdr_align;
  } else {
    uint32_t base_blk_sz = sema_.types[owner_tid].shared_block_size;
    uint32_t blk_al = sema_.types[owner_tid].shared_block_align;
    if (wa) {
      sw_ctx_off = round_up_u32(base_blk_sz, 8u);
      alloc_sz = round_up_u32(sw_ctx_off + 8u, blk_al);
      alloc_al = blk_al;
    } else {
      alloc_sz = base_blk_sz;
      alloc_al = blk_al;
    }
  }

  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  uint32_t alloc_ret_tid = wa ? wa->alloc_ret_tid : sema_.alloc_ret_tid;
  LLVMValueRef a_res = nullptr;
  if (wa) {
    LLVMValueRef a_args[3] = {
        wa->ctx,
        LLVMConstInt(i64_ty, alloc_sz, 0),
        LLVMConstInt(i64_ty, alloc_al, 0)
    };
    a_res = LLVMBuildCall2(builder_, fn_types_.at(wa->alloc_sym),
                           fn_vals_.at(wa->alloc_sym), a_args, 3, "alloc.res");
  } else {
    LLVMValueRef a_args[2] = {LLVMConstInt(i64_ty, alloc_sz, 0), LLVMConstInt(i64_ty, alloc_al, 0)};
    a_res = LLVMBuildCall2(builder_, fn_types_.at(sema_.alloc_fn_sym),
                           fn_vals_.at(sema_.alloc_fn_sym), a_args, 2, "alloc.res");
  }
  LLVMValueRef a_slot = create_entry_alloca(alloc_ret_tid, "alloc.slot");
  LLVMBuildStore(builder_, a_res, a_slot);

  const auto &avt = sema_.types[alloc_ret_tid];
  uint32_t ptr_alt = 0, err_alt = 1;
  for (uint32_t a = 0; a < avt.variant_alts.size(); ++a) {
    if (sema_.types[avt.variant_alts[a]].kind == sem_type_kind::pointer) ptr_alt = a;
    if (sema_.types[avt.variant_alts[a]].kind == sem_type_kind::error_t) err_alt = a;
  }

  LLVMValueRef atag = emit_variant_read_tag(a_slot, alloc_ret_tid);
  LLVMValueRef is_ok = LLVMBuildICmp(builder_, LLVMIntEQ, atag,
                                     LLVMConstInt(i32_ty, ptr_alt, 0), "alloc.ok");
  LLVMValueRef res_slot = create_entry_alloca(res_tid, "mk.res");

  LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.ok");
  LLVMBasicBlockRef oom_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.oom");
  LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.done");
  LLVMBuildCondBr(builder_, is_ok, ok_bb, oom_bb);

  LLVMPositionBuilderAtEnd(builder_, ok_bb);
  LLVMValueRef raw_ptr = emit_variant_extract_payload(a_slot, alloc_ret_tid,
                                                      avt.variant_alts[ptr_alt]);
  if (ctor) {
    const uint32_t offset = is_u ? uw_hdr_off : sema_.types[owner_tid].shared_payload_off;
    LLVMValueRef off = LLVMConstInt(i64_ty, offset, 0);
    ctor_args[0] = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &off, 1, "ctor.this");
    const auto &sym = ctor->elf_symbol;
    LLVMValueRef err = emit_abi_call(fn_vals_.at(sym), fn_types_.at(sym), fn_abis_.at(sym),
                                     ctor_args, ctor->ret_type_id);
    if (ctor->ret_type_id == err_tid) {
      auto ready = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.ready");
      auto failed = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.failed");
      LLVMBuildCondBr(builder_, LLVMBuildIsNull(builder_, err, "ctor.ok"), ready, failed);
      LLVMPositionBuilderAtEnd(builder_, failed);
      // The constructor rolled back its own live fields. There is no complete object to drop.
      const auto &sym_free = wa ? wa->free_sym : sema_.free_fn_sym;
      LLVMValueRef release[] = {wa ? wa->ctx : nullptr, raw_ptr, LLVMConstInt(i64_ty, alloc_sz, 0),
                                LLVMConstInt(i64_ty, alloc_al, 0)};
      auto ferr = LLVMBuildCall2(builder_, fn_types_.at(sym_free), fn_vals_.at(sym_free),
                                 wa ? release : release + 1, wa ? 4 : 3, "ctor.free");
      auto trap = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.free.trap");
      auto rollback = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.rollback");
      LLVMBuildCondBr(builder_, LLVMBuildIsNull(builder_, ferr, "free.ok"), rollback, trap);
      LLVMPositionBuilderAtEnd(builder_, trap);
      emit_runtime_trap("ctor.free");
      LLVMPositionBuilderAtEnd(builder_, rollback);
      LLVMBuildStore(builder_, maybe_wrap_variant(err, err_tid, res_tid), res_slot);
      LLVMBuildBr(builder_, done_bb);
      LLVMPositionBuilderAtEnd(builder_, ready);
    }
  }
  if (is_u) {
    LLVMValueRef off_v = LLVMConstInt(i64_ty, uw_hdr_off, 0);
    LLVMValueRef data_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &off_v, 1, "u.data");
    LLVMValueRef del_fn = nullptr;
    if (wa) {
      LLVMBuildStore(builder_, wa->ctx, raw_ptr);
      del_fn = get_or_emit_unique_with_deleter(wa->alloc_tid, wa->free_sym, elem_tid);
    } else {
      del_fn = get_or_emit_unique_deleter(elem_tid);
    }
    // Store deleter right before payload at *(data_ptr - 8) so 16B `unique runtime I` can drop uniformly
    LLVMValueRef neg8 = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-8LL), 1);
    LLVMValueRef del_hdr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), data_ptr, &neg8, 1, "u.dhdr");
    LLVMBuildStore(builder_, del_fn, del_hdr);
    if (init_val && et.kind != sem_type_kind::unit) {
      LLVMBuildStore(builder_, init_val, data_ptr);
    }
    LLVMValueRef uval = LLVMGetUndef(unique_struct_type());
    uval = LLVMBuildInsertValue(builder_, uval, data_ptr, 0, "u.p");
    uval = LLVMBuildInsertValue(builder_, uval, del_fn, 1, "u.d");
    LLVMValueRef wrapped = maybe_wrap_variant(uval, owner_tid, res_tid);
    LLVMBuildStore(builder_, wrapped, res_slot);
  } else {
    // [strong_count : u64 (0) | deleter : ptr (8) | pad | T (shared_payload_off) | (optional ctx_ptr)]
    LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 1, 0), raw_ptr);
    LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
    LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &off8, 1, "s.dslot");
    LLVMValueRef del_fn = wa
                              ? get_or_emit_shared_with_deleter(wa->alloc_tid, wa->free_sym, elem_tid)
                              : get_or_emit_shared_deleter(elem_tid);
    LLVMBuildStore(builder_, del_fn, del_slot);
    if (init_val && et.kind != sem_type_kind::unit) {
      LLVMValueRef offp = LLVMConstInt(i64_ty, sema_.types[owner_tid].shared_payload_off, 0);
      LLVMValueRef pay_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &offp, 1, "s.pay");
      LLVMBuildStore(builder_, init_val, pay_ptr);
    }
    if (wa) {
      LLVMValueRef offc = LLVMConstInt(i64_ty, sw_ctx_off, 0);
      LLVMValueRef ctx_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &offc, 1, "sw.cslot");
      LLVMBuildStore(builder_, wa->ctx, ctx_slot);
    }
    LLVMValueRef wrapped = maybe_wrap_variant(raw_ptr, owner_tid, res_tid);
    LLVMBuildStore(builder_, wrapped, res_slot);
  }
  LLVMBuildBr(builder_, done_bb);

  LLVMPositionBuilderAtEnd(builder_, oom_bb);
  // No call consumed the by-value arguments when allocation failed.
  if (ctor) {
    for (size_t i = ctor->params.size(); i-- > 1;) {
      const auto &p = ctor->params[i];
      if (param_passed_by_ptr(p, *ctor) || !sema_.types[p.type_id].needs_drop) continue;
      auto tmp = create_entry_alloca(p.type_id, "oom.arg");
      LLVMBuildStore(builder_, ctor_args[i], tmp);
      emit_drop_in_place(tmp, p.type_id, drop_err_slot);
    }
  }
  if (et.needs_drop && init_val) {
    LLVMValueRef dtmp = create_entry_alloca(elem_tid, "oom.drop");
    LLVMBuildStore(builder_, init_val, dtmp);
    emit_drop_in_place(dtmp, elem_tid, drop_err_slot);
  }
  LLVMValueRef err_code = emit_variant_extract_payload(a_slot, alloc_ret_tid,
                                                       avt.variant_alts[err_alt]);
  LLVMValueRef wrapped_err = maybe_wrap_variant(err_code, err_tid, res_tid);
  LLVMBuildStore(builder_, wrapped_err, res_slot);
  LLVMBuildBr(builder_, done_bb);

  LLVMPositionBuilderAtEnd(builder_, done_bb);
  return LLVMBuildLoad2(builder_, llvm_types_[res_tid], res_slot, "mk.out");
}

} // namespace ta_comp
