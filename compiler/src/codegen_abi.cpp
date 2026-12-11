// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_internal.hpp"

#include <functional>

namespace ta_comp {

LLVMValueRef llvm_emitter::get_trap_fn() {
  LLVMValueRef f = LLVMGetNamedFunction(mod_, "llvm.trap");
  if (!f) {
    LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
    f = LLVMAddFunction(mod_, "llvm.trap", fty);
  }
  return f;
}


void llvm_emitter::emit_runtime_trap(const char *bb_prefix) {
  if (cur_fn_ && cur_fn_->is_test) {
    LLVMBuildRet(builder_, LLVMConstInt(LLVMInt32TypeInContext(ctx_), 2, 0));
  } else {
    LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
    LLVMBuildCall2(builder_, fty, get_trap_fn(), nullptr, 0, "");
    LLVMBuildUnreachable(builder_);
  }
  (void)bb_prefix;
}


void llvm_emitter::emit_freestanding_mem_builtins() {
  LLVMTypeRef pty = ptr_type();
  LLVMTypeRef i8_ty = LLVMInt8TypeInContext(ctx_);
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);

  auto setup_fn = [&](const char *name, LLVMTypeRef fty) -> LLVMValueRef {
    LLVMValueRef fn = LLVMGetNamedFunction(mod_, name);
    if (fn && LLVMGetFirstBasicBlock(fn) != nullptr) return nullptr; // already defined
    if (!fn) fn = LLVMAddFunction(mod_, name, fty);
    LLVMSetLinkage(fn, LLVMWeakAnyLinkage);
    LLVMSetVisibility(fn, LLVMHiddenVisibility);
    if (nounwind_kind != 0) {
      LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                              LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
    }
    LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                            LLVMCreateStringAttribute(ctx_, "no-builtins", 11, "", 0));
    return fn;
  };

  // The loops below run unoptimized (they are added after the optimization passes), so they keep
  // their counters in phi nodes and move 8 bytes at a time, then the remaining bytes one by one.
  LLVMValueRef c0 = LLVMConstInt(i64_ty, 0, 0);
  LLVMValueRef c1 = LLVMConstInt(i64_ty, 1, 0);
  LLVMValueRef c3 = LLVMConstInt(i64_ty, 3, 0);
  auto add_phi = [&](LLVMValueRef phi, LLVMValueRef v, LLVMBasicBlockRef from) { LLVMAddIncoming(phi, &v, &from, 1); };
  auto load_at = [&](LLVMTypeRef ty, LLVMValueRef base, LLVMValueRef idx) {
    LLVMValueRef p = LLVMBuildGEP2(builder_, ty, base, &idx, 1, "");
    LLVMValueRef v = LLVMBuildLoad2(builder_, ty, p, "");
    LLVMSetAlignment(v, 1);
    return v;
  };
  auto store_at = [&](LLVMTypeRef ty, LLVMValueRef v, LLVMValueRef base, LLVMValueRef idx) {
    LLVMValueRef p = LLVMBuildGEP2(builder_, ty, base, &idx, 1, "");
    LLVMSetAlignment(LLVMBuildStore(builder_, v, p), 1);
  };
  // Forward loops over words [0, len / 8) and bytes [len & ~7, len): `word(i)` and `byte(k)` emit
  // one step at the current position.
  auto forward = [&](LLVMValueRef fn, LLVMBasicBlockRef from, LLVMValueRef len, LLVMBasicBlockRef done,
                     const std::function<void(LLVMValueRef)> &word, const std::function<void(LLVMValueRef)> &byte) {
    LLVMBasicBlockRef wc = LLVMAppendBasicBlockInContext(ctx_, fn, "w.c");
    LLVMBasicBlockRef wb = LLVMAppendBasicBlockInContext(ctx_, fn, "w.b");
    LLVMBasicBlockRef bc = LLVMAppendBasicBlockInContext(ctx_, fn, "b.c");
    LLVMBasicBlockRef bb = LLVMAppendBasicBlockInContext(ctx_, fn, "b.b");
    LLVMValueRef nw = LLVMBuildLShr(builder_, len, c3, "nw");
    LLVMValueRef k0 = LLVMBuildShl(builder_, nw, c3, "k0");
    LLVMBuildBr(builder_, wc);
    LLVMPositionBuilderAtEnd(builder_, wc);
    LLVMValueRef i = LLVMBuildPhi(builder_, i64_ty, "i");
    add_phi(i, c0, from);
    LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntULT, i, nw, ""), wb, bc);
    LLVMPositionBuilderAtEnd(builder_, wb);
    word(i);
    add_phi(i, LLVMBuildAdd(builder_, i, c1, ""), wb);
    LLVMBuildBr(builder_, wc);
    LLVMPositionBuilderAtEnd(builder_, bc);
    LLVMValueRef k = LLVMBuildPhi(builder_, i64_ty, "k");
    add_phi(k, k0, wc);
    LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntULT, k, len, ""), bb, done);
    LLVMPositionBuilderAtEnd(builder_, bb);
    byte(k);
    add_phi(k, LLVMBuildAdd(builder_, k, c1, ""), bb);
    LLVMBuildBr(builder_, bc);
  };

  // 1. ptr @memset(ptr %dst, i32 %val, i64 %len)
  {
    LLVMTypeRef ps[3] = {pty, i32_ty, i64_ty};
    LLVMValueRef fn = setup_fn("memset", LLVMFunctionType(pty, ps, 3, 0));
    if (fn) {
      LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
      LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
      LLVMPositionBuilderAtEnd(builder_, entry);
      LLVMValueRef dst = LLVMGetParam(fn, 0);
      LLVMValueRef bval = LLVMBuildTrunc(builder_, LLVMGetParam(fn, 1), i8_ty, "b");
      LLVMValueRef wval = LLVMBuildMul(builder_, LLVMBuildZExt(builder_, bval, i64_ty, ""),
                                       LLVMConstInt(i64_ty, 0x0101010101010101ull, 0), "w");
      forward(fn, entry, LLVMGetParam(fn, 2), done,
              [&](LLVMValueRef i) { store_at(i64_ty, wval, dst, i); },
              [&](LLVMValueRef k) { store_at(i8_ty, bval, dst, k); });
      LLVMPositionBuilderAtEnd(builder_, done);
      LLVMBuildRet(builder_, dst);
    }
  }

  // 2. ptr @memcpy(ptr %dst, ptr %src, i64 %len)
  {
    LLVMTypeRef ps[3] = {pty, pty, i64_ty};
    LLVMValueRef fn = setup_fn("memcpy", LLVMFunctionType(pty, ps, 3, 0));
    if (fn) {
      LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
      LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
      LLVMPositionBuilderAtEnd(builder_, entry);
      LLVMValueRef dst = LLVMGetParam(fn, 0);
      LLVMValueRef src = LLVMGetParam(fn, 1);
      forward(fn, entry, LLVMGetParam(fn, 2), done,
              [&](LLVMValueRef i) { store_at(i64_ty, load_at(i64_ty, src, i), dst, i); },
              [&](LLVMValueRef k) { store_at(i8_ty, load_at(i8_ty, src, k), dst, k); });
      LLVMPositionBuilderAtEnd(builder_, done);
      LLVMBuildRet(builder_, dst);
    }
  }

  // 3. ptr @memmove(ptr %dst, ptr %src, i64 %len): forward when the destination starts first,
  // otherwise from the end (the tail bytes, then the words). Each word is read before it is
  // written, so overlapping parts already copied are never read again.
  {
    LLVMTypeRef ps[3] = {pty, pty, i64_ty};
    LLVMValueRef fn = setup_fn("memmove", LLVMFunctionType(pty, ps, 3, 0));
    if (fn) {
      LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
      LLVMBasicBlockRef fwd = LLVMAppendBasicBlockInContext(ctx_, fn, "fwd");
      LLVMBasicBlockRef bc = LLVMAppendBasicBlockInContext(ctx_, fn, "bwd.b.c");
      LLVMBasicBlockRef bb = LLVMAppendBasicBlockInContext(ctx_, fn, "bwd.b.b");
      LLVMBasicBlockRef wc = LLVMAppendBasicBlockInContext(ctx_, fn, "bwd.w.c");
      LLVMBasicBlockRef wb = LLVMAppendBasicBlockInContext(ctx_, fn, "bwd.w.b");
      LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
      LLVMPositionBuilderAtEnd(builder_, entry);
      LLVMValueRef dst = LLVMGetParam(fn, 0);
      LLVMValueRef src = LLVMGetParam(fn, 1);
      LLVMValueRef len = LLVMGetParam(fn, 2);
      LLVMValueRef di = LLVMBuildPtrToInt(builder_, dst, i64_ty, "di");
      LLVMValueRef si = LLVMBuildPtrToInt(builder_, src, i64_ty, "si");
      LLVMValueRef nw = LLVMBuildLShr(builder_, len, c3, "nw");
      LLVMValueRef k0 = LLVMBuildShl(builder_, nw, c3, "k0");
      LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntUGT, di, si, "bwd"), bc, fwd);

      LLVMPositionBuilderAtEnd(builder_, fwd);
      forward(fn, fwd, len, done,
              [&](LLVMValueRef i) { store_at(i64_ty, load_at(i64_ty, src, i), dst, i); },
              [&](LLVMValueRef k) { store_at(i8_ty, load_at(i8_ty, src, k), dst, k); });

      LLVMPositionBuilderAtEnd(builder_, bc);
      LLVMValueRef k = LLVMBuildPhi(builder_, i64_ty, "k");
      add_phi(k, len, entry);
      LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntUGT, k, k0, ""), bb, wc);
      LLVMPositionBuilderAtEnd(builder_, bb);
      LLVMValueRef kp = LLVMBuildSub(builder_, k, c1, "");
      store_at(i8_ty, load_at(i8_ty, src, kp), dst, kp);
      add_phi(k, kp, bb);
      LLVMBuildBr(builder_, bc);

      LLVMPositionBuilderAtEnd(builder_, wc);
      LLVMValueRef i = LLVMBuildPhi(builder_, i64_ty, "i");
      add_phi(i, nw, bc);
      LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntNE, i, c0, ""), wb, done);
      LLVMPositionBuilderAtEnd(builder_, wb);
      LLVMValueRef ip = LLVMBuildSub(builder_, i, c1, "");
      store_at(i64_ty, load_at(i64_ty, src, ip), dst, ip);
      add_phi(i, ip, wb);
      LLVMBuildBr(builder_, wc);

      LLVMPositionBuilderAtEnd(builder_, done);
      LLVMBuildRet(builder_, dst);
    }
  }

  // 4. i32 @memcmp / @bcmp (only if referenced by LLVM optimizer)
  for (const char *cname : {"memcmp", "bcmp"}) {
    if (!LLVMGetNamedFunction(mod_, cname)) continue;
    LLVMTypeRef ps[3] = {pty, pty, i64_ty};
    LLVMValueRef fn = setup_fn(cname, LLVMFunctionType(i32_ty, ps, 3, 0));
    if (!fn) continue;
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
    LLVMBasicBlockRef cond = LLVMAppendBasicBlockInContext(ctx_, fn, "cond");
    LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(ctx_, fn, "body");
    LLVMBasicBlockRef diff = LLVMAppendBasicBlockInContext(ctx_, fn, "diff");
    LLVMBasicBlockRef step = LLVMAppendBasicBlockInContext(ctx_, fn, "step");
    LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
    LLVMPositionBuilderAtEnd(builder_, entry);
    LLVMValueRef a = LLVMGetParam(fn, 0);
    LLVMValueRef b = LLVMGetParam(fn, 1);
    LLVMValueRef len = LLVMGetParam(fn, 2);
    LLVMValueRef idx_slot = LLVMBuildAlloca(builder_, i64_ty, "i");
    LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
    LLVMBuildBr(builder_, cond);
    LLVMPositionBuilderAtEnd(builder_, cond);
    LLVMValueRef i = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "iv");
    LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntULT, i, len, "c"), body, done);
    LLVMPositionBuilderAtEnd(builder_, body);
    LLVMValueRef ap = LLVMBuildGEP2(builder_, i8_ty, a, &i, 1, "ap");
    LLVMValueRef bp = LLVMBuildGEP2(builder_, i8_ty, b, &i, 1, "bp");
    LLVMValueRef av = LLVMBuildZExt(builder_, LLVMBuildLoad2(builder_, i8_ty, ap, "ab"), i32_ty, "ai");
    LLVMValueRef bv = LLVMBuildZExt(builder_, LLVMBuildLoad2(builder_, i8_ty, bp, "bb"), i32_ty, "bi");
    LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntNE, av, bv, "ne"), diff, step);
    LLVMPositionBuilderAtEnd(builder_, diff);
    LLVMBuildRet(builder_, LLVMBuildSub(builder_, av, bv, "d"));
    LLVMPositionBuilderAtEnd(builder_, step);
    LLVMBuildStore(builder_, LLVMBuildAdd(builder_, i, LLVMConstInt(i64_ty, 1, 0), "ni"), idx_slot);
    LLVMBuildBr(builder_, cond);
    LLVMPositionBuilderAtEnd(builder_, done);
    LLVMBuildRet(builder_, LLVMConstInt(i32_ty, 0, 0));
  }
}


LLVMValueRef llvm_emitter::get_or_emit_udivrem128() {
  if (udivrem128_fn_) return udivrem128_fn_;
  LLVMTypeRef i128_ty = LLVMInt128TypeInContext(ctx_);
  LLVMTypeRef i32_ty  = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef ret_elems[2] = {i128_ty, i128_ty};
  LLVMTypeRef ret_ty = LLVMStructTypeInContext(ctx_, ret_elems, 2, 0);
  LLVMTypeRef p_tys[2] = {i128_ty, i128_ty};
  LLVMTypeRef fty = LLVMFunctionType(ret_ty, p_tys, 2, 0);
  LLVMValueRef fn = LLVMAddFunction(mod_, "__ta_udivrem128", fty);
  LLVMSetLinkage(fn, LLVMPrivateLinkage);
  unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
  if (nounwind_kind != 0) {
    LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                            LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
  }
  udivrem128_fn_ = fn;

  LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
  LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
  LLVMBasicBlockRef loop  = LLVMAppendBasicBlockInContext(ctx_, fn, "loop");
  LLVMBasicBlockRef sub_b = LLVMAppendBasicBlockInContext(ctx_, fn, "sub");
  LLVMBasicBlockRef next  = LLVMAppendBasicBlockInContext(ctx_, fn, "next");
  LLVMBasicBlockRef done  = LLVMAppendBasicBlockInContext(ctx_, fn, "done");

  LLVMPositionBuilderAtEnd(builder_, entry);
  LLVMValueRef num = LLVMGetParam(fn, 0);
  LLVMValueRef den = LLVMGetParam(fn, 1);
  LLVMValueRef q_slot = LLVMBuildAlloca(builder_, i128_ty, "q");
  LLVMValueRef r_slot = LLVMBuildAlloca(builder_, i128_ty, "r");
  LLVMValueRef i_slot = LLVMBuildAlloca(builder_, i32_ty, "i");
  LLVMBuildStore(builder_, LLVMConstInt(i128_ty, 0, 0), q_slot);
  LLVMBuildStore(builder_, LLVMConstInt(i128_ty, 0, 0), r_slot);
  LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 128, 0), i_slot);
  LLVMBuildBr(builder_, loop);

  LLVMPositionBuilderAtEnd(builder_, loop);
  LLVMValueRef cnt = LLVMBuildLoad2(builder_, i32_ty, i_slot, "cnt");
  LLVMValueRef bit_idx = LLVMBuildSub(builder_, cnt, LLVMConstInt(i32_ty, 1, 0), "bidx");
  LLVMBuildStore(builder_, bit_idx, i_slot);
  LLVMValueRef r_cur = LLVMBuildLoad2(builder_, i128_ty, r_slot, "rc");
  LLVMValueRef r_shl = LLVMBuildShl(builder_, r_cur, LLVMConstInt(i128_ty, 1, 0), "rsh");
  LLVMValueRef bidx128 = LLVMBuildZExt(builder_, bit_idx, i128_ty, "b128");
  LLVMValueRef n_bit = LLVMBuildAnd(builder_, LLVMBuildLShr(builder_, num, bidx128, "nsh"),
                                    LLVMConstInt(i128_ty, 1, 0), "nbit");
  LLVMValueRef r_new = LLVMBuildOr(builder_, r_shl, n_bit, "rn");
  LLVMBuildStore(builder_, r_new, r_slot);
  LLVMValueRef ge = LLVMBuildICmp(builder_, LLVMIntUGE, r_new, den, "ge");
  LLVMBuildCondBr(builder_, ge, sub_b, next);

  LLVMPositionBuilderAtEnd(builder_, sub_b);
  LLVMValueRef r_sub = LLVMBuildSub(builder_, r_new, den, "rsub");
  LLVMBuildStore(builder_, r_sub, r_slot);
  LLVMValueRef q_cur = LLVMBuildLoad2(builder_, i128_ty, q_slot, "qc");
  LLVMValueRef q_bit = LLVMBuildShl(builder_, LLVMConstInt(i128_ty, 1, 0), bidx128, "qbit");
  LLVMBuildStore(builder_, LLVMBuildOr(builder_, q_cur, q_bit, "qn"), q_slot);
  LLVMBuildBr(builder_, next);

  LLVMPositionBuilderAtEnd(builder_, next);
  LLVMValueRef more = LLVMBuildICmp(builder_, LLVMIntNE, bit_idx, LLVMConstInt(i32_ty, 0, 0), "more");
  LLVMBuildCondBr(builder_, more, loop, done);

  LLVMPositionBuilderAtEnd(builder_, done);
  LLVMValueRef q_fin = LLVMBuildLoad2(builder_, i128_ty, q_slot, "qf");
  LLVMValueRef r_fin = LLVMBuildLoad2(builder_, i128_ty, r_slot, "rf");
  LLVMValueRef res = LLVMGetUndef(ret_ty);
  res = LLVMBuildInsertValue(builder_, res, q_fin, 0, "res0");
  res = LLVMBuildInsertValue(builder_, res, r_fin, 1, "res1");
  LLVMBuildRet(builder_, res);

  if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
  return fn;
}


uint32_t llvm_emitter::int_kind_bits(sem_type_kind k) {
  switch (k) {
    case sem_type_kind::i8:  case sem_type_kind::u8:  case sem_type_kind::c8:  return 8u;
    case sem_type_kind::i16: case sem_type_kind::u16: case sem_type_kind::c16: return 16u;
    case sem_type_kind::i32: case sem_type_kind::u32: case sem_type_kind::c32: return 32u;
    case sem_type_kind::i64: case sem_type_kind::u64:
    case sem_type_kind::isize: case sem_type_kind::usize: return 64u;
    case sem_type_kind::i128: case sem_type_kind::u128: return 128u;
    default: return 64u;
  }
}


// `l / r` or `l % r` for operands already known to be valid (r != 0, not MIN / -1).
LLVMValueRef llvm_emitter::emit_int_div_rem(LLVMValueRef l, LLVMValueRef r, sem_type_kind k, bool is_rem) {
  LLVMTypeRef ty = LLVMTypeOf(l);
  bool is_sgn = is_signed_int(k);
  uint32_t bits = int_kind_bits(k);
  LLVMValueRef zero = LLVMConstInt(ty, 0, 0);
  if (bits == 128u) {
    LLVMValueRef helper = get_or_emit_udivrem128();
    LLVMTypeRef i128_ty = LLVMInt128TypeInContext(ctx_);
    LLVMTypeRef ret_elems[2] = {i128_ty, i128_ty};
    LLVMTypeRef hty = LLVMFunctionType(LLVMStructTypeInContext(ctx_, ret_elems, 2, 0),
                                       ret_elems, 2, 0);
    if (!is_sgn) {
      LLVMValueRef args[2] = {l, r};
      LLVMValueRef qr = LLVMBuildCall2(builder_, hty, helper, args, 2, "udr128");
      return LLVMBuildExtractValue(builder_, qr, is_rem ? 1u : 0u, is_rem ? "urem128" : "udiv128");
    }
    LLVMValueRef l_neg = LLVMBuildICmp(builder_, LLVMIntSLT, l, zero, "ln");
    LLVMValueRef r_neg = LLVMBuildICmp(builder_, LLVMIntSLT, r, zero, "rn");
    LLVMValueRef abs_l = LLVMBuildSelect(builder_, l_neg, LLVMBuildNeg(builder_, l, "nl"), l, "al");
    LLVMValueRef abs_r = LLVMBuildSelect(builder_, r_neg, LLVMBuildNeg(builder_, r, "nr"), r, "ar");
    LLVMValueRef args[2] = {abs_l, abs_r};
    LLVMValueRef qr = LLVMBuildCall2(builder_, hty, helper, args, 2, "sdr128");
    LLVMValueRef raw = LLVMBuildExtractValue(builder_, qr, is_rem ? 1u : 0u, "sr128");
    LLVMValueRef need_neg = is_rem ? l_neg : LLVMBuildXor(builder_, l_neg, r_neg, "qneg");
    return LLVMBuildSelect(builder_, need_neg, LLVMBuildNeg(builder_, raw, "nres"), raw,
                           is_rem ? "srem128" : "sdiv128");
  }

  if (is_rem) {
    return is_sgn ? LLVMBuildSRem(builder_, l, r, "srem") : LLVMBuildURem(builder_, l, r, "urem");
  }
  return is_sgn ? LLVMBuildSDiv(builder_, l, r, "sdiv") : LLVMBuildUDiv(builder_, l, r, "udiv");
}


bool llvm_emitter::fn_pure_has_mut_param(const sem_fn &sf) const {
  for (const auto &p : sf.params) {
    const auto &pt = sema_.types[p.type_id];
    if (p.is_mut) return true;
    if (pt.kind == sem_type_kind::ref_t && pt.is_mut_ref) return true;
    if (pt.kind == sem_type_kind::view_t && pt.is_mut_view) return true;
    if (pt.kind == sem_type_kind::pointer) return true;
    if (pt.kind == sem_type_kind::runtime_iface_t &&
        (pt.runtime_own == TA_OWN_MUT_BORROW || pt.runtime_own == TA_OWN_UNIQUE)) {
      return true;
    }
  }
  return false;
}


bool llvm_emitter::fn_pure_reads_memory(const sem_fn &sf) const {
  if (sf.is_extern) return true;
  for (const auto &p : sf.params) {
    const auto &pt = sema_.types[p.type_id];
    if (param_passed_by_ptr(p, pt, sf.is_copy)) return true;
    if (pt.kind == sem_type_kind::view_t || pt.kind == sem_type_kind::runtime_iface_t ||
        pt.kind == sem_type_kind::unique_t || pt.kind == sem_type_kind::shared_t ||
        pt.kind == sem_type_kind::ref_t ||
        pt.kind == sem_type_kind::pointer || pt.is_move_only) {
      return true;
    }
  }
  auto eit = sema_.fn_expr_info.find(sf.elf_symbol);
  if (eit != sema_.fn_expr_info.end()) {
    for (const auto &[ep, ei] : eit->second) {
      (void)ep;
      if (ei.is_error_slot || ei.is_const_str ||
          ei.builtin == expr_builtin_op::link_id_slot ||
          ei.builtin == expr_builtin_op::enum_name_op ||
          ei.builtin == expr_builtin_op::enum_from_name_op ||
          ei.builtin == expr_builtin_op::str_eq ||
          ei.builtin == expr_builtin_op::str_ne) {
        return true;
      }
    }
  }
  return false;
}


llvm_emitter::sysv_eb_class llvm_emitter::merge_sysv_eb(sysv_eb_class a, sysv_eb_class b) {
  if (a == b) return a;
  if (a == sysv_eb_class::no_class) return b;
  if (b == sysv_eb_class::no_class) return a;
  if (a == sysv_eb_class::memory || b == sysv_eb_class::memory) return sysv_eb_class::memory;
  if (a == sysv_eb_class::integer || b == sysv_eb_class::integer) return sysv_eb_class::integer;
  return sysv_eb_class::sse;
}


void llvm_emitter::classify_sysv_rec(uint32_t tid, uint32_t base_off, sysv_eb_class eb[2], bool eb_has_f64[2]) {
  const auto &t = sema_.types[tid];
  auto add_range = [&](uint32_t off, uint32_t sz, sysv_eb_class cls, bool is_f64) {
    if (sz == 0) return;
    uint32_t end = off + sz;
    if (off < 8u && end > 0u) {
      eb[0] = merge_sysv_eb(eb[0], cls);
      if (is_f64) eb_has_f64[0] = true;
    }
    if (end > 8u && off < 16u) {
      eb[1] = merge_sysv_eb(eb[1], cls);
      if (is_f64) eb_has_f64[1] = true;
    }
  };
  switch (t.kind) {
    case sem_type_kind::unit: return;
    case sem_type_kind::bool_t:
    case sem_type_kind::i8: case sem_type_kind::u8: case sem_type_kind::c8:
    case sem_type_kind::i16: case sem_type_kind::u16: case sem_type_kind::c16:
    case sem_type_kind::i32: case sem_type_kind::u32: case sem_type_kind::c32:
    case sem_type_kind::i64: case sem_type_kind::u64:
    case sem_type_kind::isize: case sem_type_kind::usize:
    case sem_type_kind::i128: case sem_type_kind::u128:
    case sem_type_kind::pointer: case sem_type_kind::error_t:
    case sem_type_kind::ref_t: case sem_type_kind::shared_t: case sem_type_kind::fn_ptr_t:
      add_range(base_off, t.size, sysv_eb_class::integer, false);
      return;
    case sem_type_kind::f32:
      add_range(base_off, 4u, sysv_eb_class::sse, false);
      return;
    case sem_type_kind::f64:
      add_range(base_off, 8u, sysv_eb_class::sse, true);
      return;
    case sem_type_kind::enum_t:
    case sem_type_kind::flags_t:
      classify_sysv_rec(t.underlying_tid, base_off, eb, eb_has_f64);
      return;
    case sem_type_kind::view_t:
    case sem_type_kind::unique_t:
    case sem_type_kind::runtime_iface_t:
      add_range(base_off, 16u, sysv_eb_class::integer, false);
      return;
    case sem_type_kind::class_t:
    case sem_type_kind::tuple_t:
      for (const auto &f : t.fields) {
        classify_sysv_rec(f.type_id, base_off + f.offset, eb, eb_has_f64);
      }
      return;
    case sem_type_kind::union_t:
      for (const auto &f : t.fields) {
        classify_sysv_rec(f.type_id, base_off, eb, eb_has_f64);
      }
      return;
    case sem_type_kind::variant_t:
      add_range(base_off, t.size, sysv_eb_class::integer, false);
      return;
    case sem_type_kind::array_t: {
      uint32_t esz = sema_.types[t.elem_type_id].size;
      for (uint64_t k = 0; k < t.array_len && base_off + k * esz < 16u; ++k) {
        classify_sysv_rec(t.elem_type_id, static_cast<uint32_t>(base_off + k * esz), eb, eb_has_f64);
      }
      return;
    }
  }
}


llvm_emitter::abi_slot_desc llvm_emitter::classify_c_aggregate(uint32_t tid, bool is_return) {
  abi_slot_desc d;
  d.orig_tid = tid;
  const auto &t = sema_.types[tid];
  bool is_agg = (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t ||
                 t.kind == sem_type_kind::union_t || t.kind == sem_type_kind::variant_t ||
                 t.kind == sem_type_kind::array_t || t.kind == sem_type_kind::view_t ||
                 t.kind == sem_type_kind::unique_t || t.kind == sem_type_kind::runtime_iface_t);
  if (!is_agg) {
    d.mode = abi_slot_desc::mode_t::direct;
    d.ty0 = llvm_types_[tid];
    return d;
  }
  if (t.size == 0) {
    d.mode = is_return ? abi_slot_desc::mode_t::direct : abi_slot_desc::mode_t::ignore;
    d.ty0 = is_return ? LLVMVoidTypeInContext(ctx_) : nullptr;
    return d;
  }
  if (t.size > 16u) {
    d.mode = is_return ? abi_slot_desc::mode_t::indirect_sret : abi_slot_desc::mode_t::indirect_byval;
    d.ty0 = ptr_type();
    return d;
  }
  sysv_eb_class eb[2] = {sysv_eb_class::no_class, sysv_eb_class::no_class};
  bool eb_f64[2] = {false, false};
  classify_sysv_rec(tid, 0, eb, eb_f64);
  if (eb[0] == sysv_eb_class::memory || eb[1] == sysv_eb_class::memory) {
    d.mode = is_return ? abi_slot_desc::mode_t::indirect_sret : abi_slot_desc::mode_t::indirect_byval;
    d.ty0 = ptr_type();
    return d;
  }
  auto eb_type = [&](int idx, uint32_t bytes) -> LLVMTypeRef {
    if (eb[idx] == sysv_eb_class::sse) {
      if (eb_f64[idx]) return LLVMDoubleTypeInContext(ctx_);
      if (bytes <= 4u) return LLVMFloatTypeInContext(ctx_);
      return LLVMVectorType(LLVMFloatTypeInContext(ctx_), 2);
    }
    return LLVMIntTypeInContext(ctx_, bytes * 8u);
  };
  if (t.size <= 8u) {
    d.mode = abi_slot_desc::mode_t::coerced_single;
    d.ty0 = eb_type(0, t.size);
    return d;
  }
  d.mode = abi_slot_desc::mode_t::coerced_pair;
  d.ty0 = eb_type(0, 8u);
  d.ty1 = eb_type(1, t.size - 8u);
  return d;
}


// An aggregate too large for two registers: the standard ABI returns it through a hidden pointer
// to the caller's slot, so neither side copies it as one LLVM value.
bool llvm_emitter::returned_by_sret(uint32_t tid) const {
  const auto &t = sema_.types[tid];
  if (t.size <= 16u) return false;
  return t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t ||
         t.kind == sem_type_kind::union_t || t.kind == sem_type_kind::variant_t ||
         t.kind == sem_type_kind::array_t;
}


// Bytes a copy of a `tid` value writes: a class stops at the end of its last field, since a derived
// object may keep its own fields in the tail padding of its base.
uint32_t llvm_emitter::copy_size(uint32_t tid) const {
  const auto &t = sema_.types[tid];
  if (t.kind != sem_type_kind::class_t) return t.size;
  uint32_t end = 0;
  for (const auto &f : t.fields) {
    uint32_t fsz = f.is_ref_capture ? 8u : sema_.types[f.type_id].size;
    if (f.offset + fsz > end) end = f.offset + fsz;
  }
  return end;
}


void llvm_emitter::emit_copy_bytes(LLVMValueRef dst, LLVMValueRef src, uint32_t tid, bool may_overlap) {
  const uint32_t n = copy_size(tid);
  if (n == 0) return;
  const unsigned al = sema_.types[tid].align ? sema_.types[tid].align : 1u;
  LLVMValueRef len = LLVMConstInt(LLVMInt64TypeInContext(ctx_), n, 0);
  if (may_overlap) {
    LLVMBuildMemMove(builder_, dst, al, src, al, len);
  } else {
    LLVMBuildMemCpy(builder_, dst, al, src, al, len);
  }
}


llvm_emitter::abi_slot_desc llvm_emitter::compute_std_ret_abi(uint32_t ret_tid) {
  abi_slot_desc d;
  d.orig_tid = ret_tid;
  const auto &rt = sema_.types[ret_tid];
  if (returned_by_sret(ret_tid)) {
    d.mode = abi_slot_desc::mode_t::indirect_sret;
    d.ty0 = ptr_type();
  } else if (rt.kind == sem_type_kind::variant_t && rt.size >= 1u && rt.size <= 8u &&
      llvm_types_[ret_tid] != LLVMIntTypeInContext(ctx_, rt.size * 8u)) {
    d.mode = abi_slot_desc::mode_t::coerced_single;
    d.ty0 = LLVMIntTypeInContext(ctx_, rt.size * 8u);
  } else if (rt.kind == sem_type_kind::variant_t && rt.size >= 9u && rt.size <= 16u &&
             (rt.align ? rt.align : 1u) <= 8u && !(rt.size == 16u && rt.align == 8u)) {
    d.mode = abi_slot_desc::mode_t::coerced_pair;
    d.ty0 = LLVMInt64TypeInContext(ctx_);
    d.ty1 = LLVMIntTypeInContext(ctx_, (rt.size - 8u) * 8u);
  } else {
    d.mode = abi_slot_desc::mode_t::direct;
    d.ty0 = llvm_types_[ret_tid];
  }
  return d;
}


LLVMTypeRef llvm_emitter::abi_ret_llvm_type(const abi_slot_desc &rabi) {
  if (rabi.mode == abi_slot_desc::mode_t::indirect_sret) return LLVMVoidTypeInContext(ctx_);
  if (rabi.mode == abi_slot_desc::mode_t::coerced_pair) {
    LLVMTypeRef pair_t[2] = {rabi.ty0, rabi.ty1};
    return LLVMStructTypeInContext(ctx_, pair_t, 2, 0);
  }
  return rabi.ty0;
}


LLVMValueRef llvm_emitter::uncoerce_abi_ret(LLVMValueRef raw_ret, uint32_t ret_tid, const abi_slot_desc &rabi) {
  if (rabi.mode != abi_slot_desc::mode_t::coerced_single &&
      rabi.mode != abi_slot_desc::mode_t::coerced_pair) {
    return raw_ret;
  }
  uint32_t sz = sema_.types[ret_tid].size;
  uint32_t al = sema_.types[ret_tid].align ? sema_.types[ret_tid].align : 1u;
  if (al < 8u) al = 8u;
  LLVMValueRef raw = create_entry_alloca_type(
      LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.cr");
  LLVMSetAlignment(raw, al);
  if (rabi.mode == abi_slot_desc::mode_t::coerced_single) {
    LLVMBuildStore(builder_, raw_ret, raw);
  } else {
    LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 0, "abi.cr0"), raw);
    LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
    LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "abi.crp1");
    LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 1, "abi.cr1"), p1);
  }
  return LLVMBuildLoad2(builder_, llvm_types_[ret_tid], raw, "abi.cr.ld");
}


llvm_emitter::fn_abi_desc llvm_emitter::compute_fn_abi(const sem_fn &sf) {
  fn_abi_desc desc;
  desc.is_c_abi = (sf.export_abi == "C");
  desc.ret = desc.is_c_abi ? classify_c_aggregate(sf.ret_type_id, true)
                           : compute_std_ret_abi(sf.ret_type_id);

  unsigned cur_arg = (desc.ret.mode == abi_slot_desc::mode_t::indirect_sret) ? 1u : 0u;
  desc.params.reserve(sf.params.size());
  for (const auto &p : sf.params) {
    abi_slot_desc pd;
    pd.orig_tid = p.type_id;
    pd.llvm_arg_idx = cur_arg;
    bool by_ptr = param_passed_by_ptr(p, sema_.types[p.type_id], sf.is_copy, desc.is_c_abi);
    if (by_ptr) {
      pd.mode = abi_slot_desc::mode_t::by_ptr;
      pd.ty0 = ptr_type();
      cur_arg += 1u;
    } else if (desc.is_c_abi) {
      pd = classify_c_aggregate(p.type_id, false);
      pd.llvm_arg_idx = cur_arg;
      if (pd.mode == abi_slot_desc::mode_t::coerced_pair) cur_arg += 2u;
      else if (pd.mode != abi_slot_desc::mode_t::ignore) cur_arg += 1u;
    } else {
      pd.mode = abi_slot_desc::mode_t::direct;
      pd.ty0 = llvm_types_[p.type_id];
      cur_arg += 1u;
    }
    desc.params.push_back(pd);
  }
  return desc;
}

LLVMTypeRef llvm_emitter::abi_function_type(const fn_abi_desc &abi) {
  std::vector<LLVMTypeRef> params;
  if (abi.ret.mode == abi_slot_desc::mode_t::indirect_sret) params.push_back(ptr_type());
  for (const auto &param : abi.params) {
    if (param.mode == abi_slot_desc::mode_t::ignore) continue;
    params.push_back(param.ty0);
    if (param.mode == abi_slot_desc::mode_t::coerced_pair) params.push_back(param.ty1);
  }
  return LLVMFunctionType(abi_ret_llvm_type(abi.ret), params.data(), static_cast<unsigned>(params.size()), 0);
}


void llvm_emitter::emit_abi_ret(LLVMValueRef val, uint32_t ret_tid) {
  const auto &rabi = fn_abis_.at(cur_fn_->elf_symbol).ret;
  if (rabi.mode == abi_slot_desc::mode_t::direct) {
    if (sema_.types[ret_tid].kind == sem_type_kind::unit || sema_.types[ret_tid].size == 0) {
      LLVMBuildRetVoid(builder_);
    } else {
      LLVMBuildRet(builder_, val);
    }
    return;
  }
  if (rabi.mode == abi_slot_desc::mode_t::indirect_sret) {
    LLVMBuildRetVoid(builder_);
    return;
  }
  uint32_t sz = sema_.types[ret_tid].size;
  uint32_t al = sema_.types[ret_tid].align ? sema_.types[ret_tid].align : 1u;
  if (al < 8u) al = 8u;
  LLVMValueRef tmp = create_entry_alloca_type(
      LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.ret");
  LLVMSetAlignment(tmp, al);
  LLVMBuildStore(builder_, val, tmp);
  if (rabi.mode == abi_slot_desc::mode_t::coerced_single) {
    LLVMValueRef cv = LLVMBuildLoad2(builder_, rabi.ty0, tmp, "abi.ret.v");
    LLVMBuildRet(builder_, cv);
    return;
  }
  // coerced_pair
  LLVMValueRef v0 = LLVMBuildLoad2(builder_, rabi.ty0, tmp, "abi.ret.0");
  LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
  LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), tmp, &off8, 1, "abi.ret.p1");
  LLVMValueRef v1 = LLVMBuildLoad2(builder_, rabi.ty1, p1, "abi.ret.1");
  LLVMTypeRef pair_t[2] = {rabi.ty0, rabi.ty1};
  LLVMTypeRef psty = LLVMStructTypeInContext(ctx_, pair_t, 2, 0);
  LLVMValueRef agg = LLVMGetUndef(psty);
  agg = LLVMBuildInsertValue(builder_, agg, v0, 0, "abi.ret.i0");
  agg = LLVMBuildInsertValue(builder_, agg, v1, 1, "abi.ret.i1");
  LLVMBuildRet(builder_, agg);
}


// The `sret` attribute of a call's hidden result pointer (its first argument).
void llvm_emitter::add_sret_call_attrs(LLVMValueRef call, uint32_t ret_tid) {
  unsigned sret_kind = LLVMGetEnumAttributeKindForName("sret", 4);
  unsigned align_kind = LLVMGetEnumAttributeKindForName("align", 5);
  if (sret_kind == 0) return;
  LLVMAddCallSiteAttribute(call, 1, LLVMCreateTypeAttribute(ctx_, sret_kind, llvm_types_[ret_tid]));
  if (align_kind != 0) {
    uint32_t al = sema_.types[ret_tid].align ? sema_.types[ret_tid].align : 1u;
    LLVMAddCallSiteAttribute(call, 1, LLVMCreateEnumAttribute(ctx_, align_kind, al));
  }
}


// Call with source-level argument values (a `by_ptr` parameter gets a pointer),
// lowered to the callee's ABI (sret, byval, coerced registers). Returns the result as a value of
// `ret_tid` (the raw `void` call for a unit result); with `sret_dest`, a callee returning through a
// hidden pointer writes the result there and nullptr is returned.
LLVMValueRef llvm_emitter::emit_abi_call(LLVMValueRef callee, LLVMTypeRef fty, const fn_abi_desc &cabi,
                                        const std::vector<LLVMValueRef> &args, uint32_t ret_tid,
                                        LLVMValueRef sret_dest) {
  std::vector<LLVMValueRef> lowered_args;
  std::vector<std::pair<unsigned, uint32_t>> byval_sites;
  LLVMValueRef sret_slot = nullptr;
  if (cabi.ret.mode == abi_slot_desc::mode_t::indirect_sret) {
    sret_slot = sret_dest ? sret_dest : create_entry_alloca(ret_tid, "sret.tmp");
    lowered_args.push_back(sret_slot);
  }
  for (size_t pi = 0; pi < args.size(); ++pi) {
    if (pi < cabi.params.size()) {
      const auto &pd = cabi.params[pi];
      if (pd.mode == abi_slot_desc::mode_t::ignore) continue;
      if (pd.mode == abi_slot_desc::mode_t::indirect_byval) {
        LLVMValueRef bv_slot = create_entry_alloca(pd.orig_tid, "byval.arg");
        LLVMBuildStore(builder_, args[pi], bv_slot);
        byval_sites.push_back({static_cast<unsigned>(lowered_args.size() + 1u), pd.orig_tid});
        lowered_args.push_back(bv_slot);
        continue;
      }
      if (pd.mode == abi_slot_desc::mode_t::coerced_single ||
          pd.mode == abi_slot_desc::mode_t::coerced_pair) {
        uint32_t sz = sema_.types[pd.orig_tid].size;
        uint32_t al = sema_.types[pd.orig_tid].align ? sema_.types[pd.orig_tid].align : 1u;
        if (al < 8u) al = 8u;
        LLVMValueRef raw = create_entry_alloca_type(
            LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.arg");
        LLVMSetAlignment(raw, al);
        LLVMBuildStore(builder_, args[pi], raw);
        lowered_args.push_back(LLVMBuildLoad2(builder_, pd.ty0, raw, "abi.a0"));
        if (pd.mode == abi_slot_desc::mode_t::coerced_pair) {
          LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
          LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "abi.ap1");
          lowered_args.push_back(LLVMBuildLoad2(builder_, pd.ty1, p1, "abi.a1"));
        }
        continue;
      }
    }
    lowered_args.push_back(args[pi]);
  }
  bool llvm_ret_void = (cabi.ret.mode == abi_slot_desc::mode_t::indirect_sret) ||
                       (sema_.types[ret_tid].kind == sem_type_kind::unit) ||
                       (cabi.is_c_abi && sema_.types[ret_tid].size == 0);
  const char *res_name = llvm_ret_void ? "" : "call";
  LLVMValueRef raw_ret = LLVMBuildCall2(builder_, fty, callee,
                                        lowered_args.empty() ? nullptr : lowered_args.data(),
                                        static_cast<unsigned>(lowered_args.size()), res_name);
  unsigned byval_kind = LLVMGetEnumAttributeKindForName("byval", 5);
  unsigned align_kind = LLVMGetEnumAttributeKindForName("align", 5);
  if (sret_slot) add_sret_call_attrs(raw_ret, ret_tid);
  for (const auto &[cidx, btid] : byval_sites) {
    if (byval_kind != 0) {
      LLVMAddCallSiteAttribute(raw_ret, cidx, LLVMCreateTypeAttribute(ctx_, byval_kind, llvm_types_[btid]));
      if (align_kind != 0) {
        uint32_t al = sema_.types[btid].align ? sema_.types[btid].align : 1u;
        LLVMAddCallSiteAttribute(raw_ret, cidx, LLVMCreateEnumAttribute(ctx_, align_kind, al));
      }
    }
  }
  LLVMValueRef call_ret = raw_ret;
  if (sret_dest) {
    call_ret = nullptr; // the result is already in place
  } else if (sret_slot) {
    call_ret = LLVMBuildLoad2(builder_, llvm_types_[ret_tid], sret_slot, "sret.ld");
  } else if (cabi.ret.mode == abi_slot_desc::mode_t::coerced_single ||
             cabi.ret.mode == abi_slot_desc::mode_t::coerced_pair) {
    uint32_t sz = sema_.types[ret_tid].size;
    uint32_t al = sema_.types[ret_tid].align ? sema_.types[ret_tid].align : 1u;
    if (al < 8u) al = 8u;
    LLVMValueRef raw = create_entry_alloca_type(
        LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.cr");
    LLVMSetAlignment(raw, al);
    if (cabi.ret.mode == abi_slot_desc::mode_t::coerced_single) {
      LLVMBuildStore(builder_, raw_ret, raw);
    } else {
      LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 0, "abi.cr0"), raw);
      LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
      LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "abi.crp1");
      LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 1, "abi.cr1"), p1);
    }
    call_ret = LLVMBuildLoad2(builder_, llvm_types_[ret_tid], raw, "abi.cr.ld");
  } else if (cabi.is_c_abi && sema_.types[ret_tid].size == 0 &&
             sema_.types[ret_tid].kind != sem_type_kind::unit) {
    call_ret = LLVMConstNull(llvm_types_[ret_tid]);
  }
  return call_ret;
}


// Value of an incoming parameter passed by value, reassembled from its ABI form.
LLVMValueRef llvm_emitter::load_incoming_param(const abi_slot_desc &pd, uint32_t tid, const std::string &name) {
  if (pd.mode == abi_slot_desc::mode_t::ignore) return LLVMConstNull(llvm_types_[tid]);
  LLVMValueRef arg = LLVMGetParam(cur_llvm_fn_, pd.llvm_arg_idx);
  if (pd.mode == abi_slot_desc::mode_t::indirect_byval) {
    return LLVMBuildLoad2(builder_, llvm_types_[tid], arg, "byval.ld");
  }
  if (pd.mode == abi_slot_desc::mode_t::coerced_single || pd.mode == abi_slot_desc::mode_t::coerced_pair) {
    uint32_t sz = sema_.types[tid].size;
    uint32_t al = sema_.types[tid].align ? sema_.types[tid].align : 1u;
    if (al < 8u) al = 8u;
    LLVMValueRef raw = create_entry_alloca_type(
        LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), name + ".raw");
    LLVMSetAlignment(raw, al);
    LLVMBuildStore(builder_, arg, raw);
    if (pd.mode == abi_slot_desc::mode_t::coerced_pair) {
      LLVMValueRef arg1 = LLVMGetParam(cur_llvm_fn_, pd.llvm_arg_idx + 1u);
      LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
      LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "arg.p1");
      LLVMBuildStore(builder_, arg1, p1);
    }
    return LLVMBuildLoad2(builder_, llvm_types_[tid], raw, "arg.unp");
  }
  return arg;
}


} // namespace ta_comp
