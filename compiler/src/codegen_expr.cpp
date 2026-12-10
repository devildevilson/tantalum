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


LLVMValueRef llvm_emitter::emit_view_u8_eq(LLVMValueRef l, LLVMValueRef r) {
  return emit_view_elem_eq(l, r, LLVMInt8TypeInContext(ctx_));
}


LLVMValueRef llvm_emitter::emit_expr(const expr *e) {
  const auto &ei = cur_einfo_->at(e);
  LLVMTypeRef lty = llvm_types_[ei.type_id];

  // Compile-time constant folding straight to LLVM constants!
  sem_type_kind rk = sema_.types[ei.type_id].kind;
  if (ei.is_const_int && (is_int_type(rk) || is_char_type(rk) ||
                          rk == sem_type_kind::enum_t || rk == sem_type_kind::flags_t)) {
    sem_type_kind uk = (rk == sem_type_kind::enum_t || rk == sem_type_kind::flags_t)
                           ? sema_.types[sema_.types[ei.type_id].underlying_tid].kind
                           : rk;
    return LLVMConstInt(lty, static_cast<unsigned long long>(ei.const_int),
                        is_signed_int(uk) ? 1 : 0);
  }
  if (ei.is_const_float && is_float_type(sema_.types[ei.type_id].kind)) {
    return LLVMConstReal(lty, ei.const_float);
  }
  if (ei.is_const_bool && sema_.types[ei.type_id].kind == sem_type_kind::bool_t) {
    return LLVMConstInt(LLVMInt1TypeInContext(ctx_), ei.const_bool ? 1 : 0, 0);
  }
  if (ei.is_const_str && sema_.types[ei.type_id].kind == sem_type_kind::view_t) {
    return make_const_str_view_for_elem(ei.const_str, sema_.types[ei.type_id].elem_type_id);
  }
  if (ei.tavl_val != nullptr) {
    return emit_tavl_const(*ei.tavl_val, ei.type_id);
  }

  switch (e->kind) {
    case expr_kind::int_lit:
      // Only 128-bit literals above INT64_MAX reach here (others are folded constants).
      return LLVMConstInt(lty, static_cast<unsigned long long>(e->int_val), 0);
    case expr_kind::null_lit:
      return LLVMConstPointerNull(ptr_type());

    case expr_kind::string_lit:
    case expr_kind::char_lit: {
      if (ei.is_literal_op_call) {
        LLVMValueRef sv = emit_str_lit_view(ei.const_str);
        LLVMValueRef callee = fn_vals_.at(ei.resolved_symbol);
        LLVMTypeRef fty = fn_types_.at(ei.resolved_symbol);
        const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "litop";
        return LLVMBuildCall2(builder_, fty, callee, &sv, 1, rname);
      }
      return emit_str_lit_view(e->text);
    }

    case expr_kind::this_expr:
    case expr_kind::ident: {
      if (ei.is_fn_addr_of) {
        return fn_vals_.at(ei.resolved_symbol);
      }
      if (ei.is_static_var) {
        LLVMValueRef g = static_var_vals_.at(ei.resolved_symbol);
        return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], g, "stat.ld");
      }
      if (ei.is_error_slot) {
        LLVMValueRef g = err_globals_.at(ei.resolved_symbol);
        return LLVMBuildLoad2(builder_, LLVMInt32TypeInContext(ctx_), g, "err_id");
      }
      if (sema_.types[ei.type_id].is_fn_functor) {
        return LLVMConstNull(lty);
      }
      if (ei.is_fn_args_tuple) {
        LLVMValueRef agg = LLVMGetUndef(lty);
        unsigned idx = 0;
        for (const auto &p : cur_fn_->params) {
          if (p.is_this) continue;
          auto pls = lookup_local(p.name);
          LLVMValueRef pv = LLVMBuildLoad2(builder_, llvm_types_[pls.tid], pls.ptr, "arg.ld");
          agg = LLVMBuildInsertValue(builder_, agg, pv, idx++, "args.ins");
        }
        return agg;
      }
      if (e->kind == expr_kind::ident && sema_.types[ei.type_id].kind == sem_type_kind::ref_t) {
        if (ei.resolved_symbol == "__implicit_this_field") {
          auto tls = lookup_local("this");
          LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tls.tid], tls.ptr,
                                                  ei.field_index, "this_ref.p");
          return LLVMBuildLoad2(builder_, ptr_type(), fptr, "this_ref.ld");
        }
        auto ls = lookup_local(e->text);
        return LLVMBuildLoad2(builder_, ptr_type(), ls.ptr, "ref.ld");
      }
      uint32_t ltid = 0;
      LLVMValueRef ptr = emit_lvalue_ptr(e, ltid);
      return emit_load_or_copy(ptr, ltid);
    }

    case expr_kind::lambda:
      return emit_lambda_value(ei.type_id, ei.lambda_caps);

    case expr_kind::move_expr: {
      auto ls = lookup_local(ei.resolved_symbol);
      if (!ls.ptr) { err_ = "unknown variable in move codegen"; return nullptr; }
      if (ls.alive_flag) {
        LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 0, 0), ls.alive_flag);
      }
      return emit_move_from_ptr(ls.ptr, ls.tid);
    }

    case expr_kind::is_type: {
      if (ei.is_runtime_variant_is) {
        uint32_t vtid = cur_einfo_->at(e->lhs.get()).type_id;
        uint32_t ltid = 0;
        LLVMValueRef vptr = emit_lvalue_ptr(e->lhs.get(), ltid);
        if (!vptr) {
          LLVMValueRef vval = emit_expr(e->lhs.get());
          if (!vval) return nullptr;
          vptr = create_entry_alloca(vtid, "is.tmp");
          LLVMBuildStore(builder_, vval, vptr);
        }
        LLVMValueRef tag = emit_variant_read_tag(vptr, vtid);
        return LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                             LLVMConstInt(LLVMInt32TypeInContext(ctx_), ei.variant_alt_index, 0),
                             "var.is");
      }
      return LLVMConstInt(LLVMInt1TypeInContext(ctx_), ei.const_bool ? 1 : 0, 0);
    }

    case expr_kind::index: {
      if (ei.is_op_overload) {
        std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
        uint32_t otid = 0;
        LLVMValueRef optr = emit_lvalue_ptr(e->lhs.get(), otid);
        if (!optr) {
          LLVMValueRef oval = emit_expr(e->lhs.get());
          if (!oval) return nullptr;
          otid = cur_einfo_->at(e->lhs.get()).type_id;
          optr = create_entry_alloca(otid, "opidx.this");
          LLVMBuildStore(builder_, oval, optr);
          if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
        }
        const sem_fn *callee_sem = fn_by_sym_.at(ei.resolved_symbol);
        uint32_t kt = callee_sem->params[1].type_id;
        bool by_ptr = !ei.runtime_arg_is_mut.empty() && ei.runtime_arg_is_mut[0];
        LLVMValueRef karg = nullptr;
        if (by_ptr) {
          uint32_t kltid = 0;
          karg = emit_lvalue_ptr(e->rhs.get(), kltid);
          if (!karg || kltid != kt) {
            LLVMValueRef kv = emit_expr_coerced(e->rhs.get(), kt);
            if (!kv) return nullptr;
            karg = create_entry_alloca(kt, "opidx.k");
            LLVMBuildStore(builder_, kv, karg);
            if (sema_.types[kt].needs_drop) temp_drops.push_back({karg, kt});
          }
        } else {
          karg = emit_expr_coerced(e->rhs.get(), kt);
          if (!karg) return nullptr;
        }
        LLVMValueRef cargs[2] = {optr, karg};
        const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "opidx";
        LLVMValueRef rv = LLVMBuildCall2(builder_, fn_types_.at(ei.resolved_symbol),
                                         fn_vals_.at(ei.resolved_symbol), cargs, 2, rname);
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        return rv;
      }
      uint32_t etid = 0;
      LLVMValueRef ptr = emit_lvalue_ptr(e, etid);
      if (ptr) {
        return emit_load_or_copy(ptr, etid);
      }
      if (ei.is_tuple_const_index) {
        LLVMValueRef base = emit_expr(e->lhs.get());
        if (!base) return nullptr;
        return LLVMBuildExtractValue(builder_, base, ei.field_index, "tup.ext");
      }
      return nullptr;
    }

    case expr_kind::type_ctor:
      if (sema_.types[ei.type_id].kind == sem_type_kind::union_t) {
        if (e->elems.empty()) return LLVMConstNull(lty);
        LLVMValueRef uslot = create_entry_alloca(ei.type_id, "union.init");
        LLVMBuildStore(builder_, LLVMConstNull(lty), uslot);
        LLVMValueRef fv = emit_expr_coerced(e->elems[0].get(), ei.target_elem_tid);
        if (!fv) return nullptr;
        LLVMBuildStore(builder_, fv, uslot);
        return LLVMBuildLoad2(builder_, lty, uslot, "union.val");
      }
      return emit_class_ctor_expr(e, ei);

    case expr_kind::tuple_lit: {
      if (sema_.types[ei.type_id].kind == sem_type_kind::union_t) {
        if (e->elems.empty()) return LLVMConstNull(lty);
        LLVMValueRef uslot = create_entry_alloca(ei.type_id, "union.init");
        LLVMBuildStore(builder_, LLVMConstNull(lty), uslot);
        LLVMValueRef fv = emit_expr_coerced(e->elems[0].get(), ei.target_elem_tid);
        if (!fv) return nullptr;
        LLVMBuildStore(builder_, fv, uslot);
        return LLVMBuildLoad2(builder_, lty, uslot, "union.val");
      }
      if (ei.is_ctor_call || ei.is_all_fields_ctor) {
        return emit_class_ctor_expr(e, ei);
      }
      if (e->elems.empty()) {
        return emit_default_value(ei.type_id);
      }
      const auto &dt = sema_.types[ei.type_id];
      LLVMValueRef agg = LLVMGetUndef(lty);
      unsigned out_idx = 0;
      for (size_t i = 0; i < e->elems.size(); ++i) {
        if (e->elems[i]->kind == expr_kind::spread) {
          const expr *tup_e = e->elems[i]->lhs.get();
          uint32_t tup_tid = cur_einfo_->at(tup_e).type_id;
          const auto &st = sema_.types[tup_tid];
          uint32_t ltid = 0;
          LLVMValueRef lptr = emit_lvalue_ptr(tup_e, ltid);
          LLVMValueRef rval = nullptr;
          if (!lptr) {
            rval = emit_expr(tup_e);
            if (!rval) return nullptr;
          }
          for (size_t j = 0; j < st.fields.size(); ++j) {
            uint32_t ftid = st.fields[j].type_id;
            uint32_t exp_etid = (dt.kind == sem_type_kind::array_t)
                                    ? dt.elem_type_id
                                    : (out_idx < dt.fields.size() ? dt.fields[out_idx].type_id : ftid);
            LLVMValueRef fv = nullptr;
            if (lptr) {
              LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[tup_tid], lptr,
                                                    static_cast<unsigned>(j), "sp.p");
              fv = emit_load_or_copy(fp, ftid);
            } else {
              fv = LLVMBuildExtractValue(builder_, rval, static_cast<unsigned>(j), "sp.e");
            }
            if (!fv) return nullptr;
            fv = maybe_deref_ref(fv, ftid);
            if (sema_.types[ftid].kind == sem_type_kind::ref_t) ftid = sema_.types[ftid].elem_type_id;
            fv = maybe_wrap_variant(fv, ftid, exp_etid);
            agg = LLVMBuildInsertValue(builder_, agg, fv, out_idx++, "ins");
          }
        } else {
          uint32_t exp_etid = (dt.kind == sem_type_kind::array_t)
                                  ? dt.elem_type_id
                                  : (out_idx < dt.fields.size() ? dt.fields[out_idx].type_id
                                                                : cur_einfo_->at(e->elems[i].get()).type_id);
          LLVMValueRef ev = emit_expr_coerced(e->elems[i].get(), exp_etid);
          if (!ev) return nullptr;
          agg = LLVMBuildInsertValue(builder_, agg, ev, out_idx++, "ins");
        }
      }
      return agg;
    }

    case expr_kind::field: {
      if (ei.is_union_field) {
        uint32_t btid = 0;
        LLVMValueRef uptr = emit_lvalue_ptr(e->lhs.get(), btid);
        if (!uptr) {
          LLVMValueRef uval = emit_expr(e->lhs.get());
          if (!uval) return nullptr;
          uint32_t utid = cur_einfo_->at(e->lhs.get()).type_id;
          uptr = create_entry_alloca(utid, "union.tmp");
          LLVMBuildStore(builder_, uval, uptr);
        }
        return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], uptr, "union.fld");
      }
      if (ei.is_smart_deref || ei.is_runtime_field) {
        uint32_t ftid = 0;
        LLVMValueRef fptr = emit_lvalue_ptr(e, ftid);
        if (!fptr) return nullptr;
        return emit_load_or_copy(fptr, ftid);
      }
      // Prefer direct GEP+load when base is an lvalue so reading `a.x` never invokes `copy(a)`!
      uint32_t btid = 0;
      LLVMValueRef bptr = emit_lvalue_ptr(e->lhs.get(), btid);
      if (bptr) {
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], bptr, ei.field_index, "fld.p");
        return emit_load_or_copy(fptr, ei.type_id);
      }
      LLVMValueRef base = emit_expr(e->lhs.get());
      if (!base) return nullptr;
      return LLVMBuildExtractValue(builder_, base, ei.field_index, "ext");
    }

    case expr_kind::unary: {
      if (ei.is_op_overload) {
        std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
        uint32_t otid = 0;
        LLVMValueRef optr = emit_lvalue_ptr(e->lhs.get(), otid);
        if (!optr) {
          LLVMValueRef oval = emit_expr(e->lhs.get());
          if (!oval) return nullptr;
          otid = cur_einfo_->at(e->lhs.get()).type_id;
          optr = create_entry_alloca(otid, "opun.this");
          LLVMBuildStore(builder_, oval, optr);
          if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
        }
        const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "opun";
        LLVMValueRef rv = LLVMBuildCall2(builder_, fn_types_.at(ei.resolved_symbol),
                                         fn_vals_.at(ei.resolved_symbol), &optr, 1, rname);
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        return rv;
      }
      LLVMValueRef v = emit_expr(e->lhs.get());
      if (!v) return nullptr;
      uint32_t vtid = cur_einfo_->at(e->lhs.get()).type_id;
      v = maybe_deref_ref(v, vtid);
      if (e->op == token_kind::minus) {
        return is_float_type(sema_.types[ei.type_id].kind)
                   ? LLVMBuildFNeg(builder_, v, "fneg")
                   : LLVMBuildNeg(builder_, v, "neg");
      }
      if (e->op == token_kind::bang) {
        return LLVMBuildXor(builder_, v, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), "not");
      }
      if (e->op == token_kind::tilde) {
        LLVMValueRef inv = LLVMBuildNot(builder_, v, "bnot");
        const auto &et = sema_.types[ei.type_id];
        if (et.kind == sem_type_kind::flags_t) {
          inv = LLVMBuildAnd(builder_, inv, LLVMConstInt(lty, et.all_flags_mask, 0), "fnot");
        }
        return inv;
      }
      return nullptr;
    }

    case expr_kind::in_op: {
      LLVMValueRef lv = emit_expr(e->lhs.get());
      LLVMValueRef rv = emit_expr(e->rhs.get());
      if (!lv || !rv) return nullptr;
      LLVMValueRef masked = LLVMBuildAnd(builder_, rv, lv, "in.and");
      return LLVMBuildICmp(builder_, LLVMIntEQ, masked, lv, "in.eq");
    }

    case expr_kind::ternary: {
      if (ei.ternary_const_taken == 1) {
        return emit_expr_coerced(e->rhs.get(), ei.type_id);
      }
      if (ei.ternary_const_taken == 2) {
        return emit_expr_coerced(e->else_expr.get(), ei.type_id);
      }
      LLVMValueRef cond = emit_expr(e->lhs.get());
      if (!cond) return nullptr;
      bool is_unit = (sema_.types[ei.type_id].kind == sem_type_kind::unit);
      LLVMValueRef res_slot = is_unit ? nullptr : create_entry_alloca(ei.type_id, "tern.res");
      LLVMBasicBlockRef then_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "tern.then");
      LLVMBasicBlockRef else_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "tern.else");
      LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "tern.done");
      LLVMBuildCondBr(builder_, cond, then_bb, else_bb);

      LLVMPositionBuilderAtEnd(builder_, then_bb);
      LLVMValueRef tv = emit_expr_coerced(e->rhs.get(), ei.type_id);
      if (!is_unit && tv) LLVMBuildStore(builder_, tv, res_slot);
      if (!block_terminated()) LLVMBuildBr(builder_, done_bb);

      LLVMPositionBuilderAtEnd(builder_, else_bb);
      LLVMValueRef ev = emit_expr_coerced(e->else_expr.get(), ei.type_id);
      if (!is_unit && ev) LLVMBuildStore(builder_, ev, res_slot);
      if (!block_terminated()) LLVMBuildBr(builder_, done_bb);

      LLVMPositionBuilderAtEnd(builder_, done_bb);
      return is_unit ? nullptr : LLVMBuildLoad2(builder_, lty, res_slot, "tern.out");
    }

    case expr_kind::or_else: {
      LLVMValueRef lv = emit_expr(e->lhs.get());
      if (!lv) return nullptr;
      LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
      bool is_unit = (sema_.types[ei.type_id].kind == sem_type_kind::unit);
      LLVMValueRef res_slot = is_unit ? nullptr : create_entry_alloca(ei.type_id, "or.res");
      LLVMValueRef vslot = nullptr;
      LLVMValueRef is_err = nullptr;
      if (ei.or_src_is_bare_err) {
        is_err = LLVMBuildICmp(builder_, LLVMIntNE, lv, LLVMConstInt(i32_ty, 0, 0), "or.iserr");
      } else {
        vslot = create_entry_alloca(ei.or_src_tid, "or.var");
        LLVMBuildStore(builder_, lv, vslot);
        LLVMValueRef tag = emit_variant_read_tag(vslot, ei.or_src_tid);
        is_err = LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                               LLVMConstInt(i32_ty, ei.or_err_alt, 0), "or.iserr");
      }

      LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "or.ok");
      LLVMBasicBlockRef err_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "or.err");
      LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "or.done");
      LLVMBuildCondBr(builder_, is_err, err_bb, ok_bb);

      // Success branch: extract payload T (if not unit / bare error)
      LLVMPositionBuilderAtEnd(builder_, ok_bb);
      if (!ei.or_src_is_bare_err && !is_unit) {
        uint32_t ok_alt_tid = sema_.types[ei.or_src_tid].variant_alts[ei.or_ok_alt];
        LLVMValueRef pay = emit_variant_extract_payload(vslot, ei.or_src_tid, ok_alt_tid);
        if (ok_alt_tid != ei.type_id) {
          uint32_t ptid = ok_alt_tid;
          pay = maybe_deref_ref(pay, ptid);
        }
        LLVMBuildStore(builder_, pay, res_slot);
      }
      LLVMBuildBr(builder_, done_bb);

      // Error/absent branch: bind `err : error` (unless void-opt) and execute return / block / fallback
      LLVMPositionBuilderAtEnd(builder_, err_bb);
      uint32_t err_tid = ei.or_src_is_bare_err
                             ? ei.or_src_tid
                             : sema_.types[ei.or_src_tid].variant_alts[ei.or_err_alt];
      LLVMValueRef err_val = nullptr;
      scopes_.emplace_back();
      if (!ei.or_src_is_void_opt) {
        err_val = ei.or_src_is_bare_err
                      ? lv
                      : emit_variant_extract_payload(vslot, ei.or_src_tid, err_tid);
        LLVMValueRef err_slot = create_entry_alloca_type(i32_ty, "or.errval");
        LLVMBuildStore(builder_, err_val, err_slot);
        scopes_.back().vars["err"] = {err_slot, err_tid, nullptr};
      }

      if (e->or_is_return) {
        LLVMValueRef ret_v = nullptr;
        if (!e->rhs) {
          if (!ei.or_src_is_void_opt) {
            ret_v = maybe_wrap_variant(err_val, err_tid, cur_fn_->ret_type_id);
          }
        } else {
          ret_v = emit_expr_coerced(e->rhs.get(), cur_fn_->ret_type_id);
        }
        scopes_.pop_back();
        LLVMValueRef err_cond = compute_return_err_cond(ret_v, cur_fn_->ret_type_id);
        emit_scope_drops(0, err_cond, /*is_fn_exit=*/true);
        emit_fallible_ctor_rollback(ret_v);
        emit_ret_merging_drop_err(ret_v, cur_fn_->ret_type_id);
      } else if (e->or_is_block) {
        size_t n = e->or_body.size();
        size_t limit = ei.or_block_yield_expr ? (n - 1) : n;
        for (size_t k = 0; k < limit; ++k) {
          if (block_terminated()) break;
          if (!emit_stmt(e->or_body[k].get())) { scopes_.pop_back(); return nullptr; }
        }
        if (!block_terminated()) {
          if (ei.or_block_yield_expr && !is_unit) {
            LLVMValueRef yv = emit_expr_coerced(ei.or_block_yield_expr, ei.type_id);
            if (yv) LLVMBuildStore(builder_, yv, res_slot);
          }
          emit_scope_drops(scopes_.size() - 1);
          LLVMBuildBr(builder_, done_bb);
        }
        scopes_.pop_back();
      } else {
        LLVMValueRef fv = emit_expr_coerced(e->rhs.get(), ei.type_id);
        if (!is_unit && fv) LLVMBuildStore(builder_, fv, res_slot);
        emit_scope_drops(scopes_.size() - 1);
        scopes_.pop_back();
        if (!block_terminated()) LLVMBuildBr(builder_, done_bb);
      }

      LLVMPositionBuilderAtEnd(builder_, done_bb);
      return is_unit ? nullptr : LLVMBuildLoad2(builder_, lty, res_slot, "or.out");
    }

    case expr_kind::binary: {
      if (ei.is_op_overload) {
        std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
        uint32_t otid = 0;
        LLVMValueRef optr = emit_lvalue_ptr(e->lhs.get(), otid);
        if (!optr) {
          LLVMValueRef oval = emit_expr(e->lhs.get());
          if (!oval) return nullptr;
          otid = cur_einfo_->at(e->lhs.get()).type_id;
          optr = create_entry_alloca(otid, "opbin.this");
          LLVMBuildStore(builder_, oval, optr);
          if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
        }
        const sem_fn *callee_sem = fn_by_sym_.at(ei.resolved_symbol);
        uint32_t rt = callee_sem->params[1].type_id;
        bool by_ptr = !ei.runtime_arg_is_mut.empty() && ei.runtime_arg_is_mut[0];
        LLVMValueRef rarg = nullptr;
        if (by_ptr) {
          uint32_t rltid = 0;
          rarg = emit_lvalue_ptr(e->rhs.get(), rltid);
          if (!rarg || rltid != rt) {
            LLVMValueRef rv = emit_expr_coerced(e->rhs.get(), rt);
            if (!rv) return nullptr;
            rarg = create_entry_alloca(rt, "opbin.rhs");
            LLVMBuildStore(builder_, rv, rarg);
            if (sema_.types[rt].needs_drop) temp_drops.push_back({rarg, rt});
          }
        } else {
          rarg = emit_expr_coerced(e->rhs.get(), rt);
          if (!rarg) return nullptr;
        }
        LLVMValueRef cargs[2] = {optr, rarg};
        const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "opbin";
        LLVMValueRef rv = LLVMBuildCall2(builder_, fn_types_.at(ei.resolved_symbol),
                                         fn_vals_.at(ei.resolved_symbol), cargs, 2, rname);
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        return rv;
      }
      LLVMValueRef l = emit_expr(e->lhs.get());
      LLVMValueRef r = emit_expr(e->rhs.get());
      if (!l || !r) return nullptr;
      uint32_t ltid = cur_einfo_->at(e->lhs.get()).type_id;
      uint32_t rtid = cur_einfo_->at(e->rhs.get()).type_id;
      l = maybe_deref_ref(l, ltid);
      r = maybe_deref_ref(r, rtid);
      if (ei.builtin == expr_builtin_op::str_eq || ei.builtin == expr_builtin_op::str_ne) {
        LLVMTypeRef ety = (ei.target_elem_tid < llvm_types_.size())
                              ? llvm_types_[ei.target_elem_tid]
                              : LLVMInt8TypeInContext(ctx_);
        LLVMValueRef is_eq = emit_view_elem_eq(l, r, ety);
        if (ei.builtin == expr_builtin_op::str_ne) {
          return LLVMBuildXor(builder_, is_eq, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), "se.ne");
        }
        return is_eq;
      }
      sem_type_kind lk = sema_.types[ltid].kind;
      if (lk == sem_type_kind::enum_t || lk == sem_type_kind::flags_t) {
        lk = sema_.types[sema_.types[ltid].underlying_tid].kind;
      }
      bool is_flt = is_float_type(lk);
      bool is_sgn = is_signed_int(lk);

      switch (e->op) {
        case token_kind::plus:    return is_flt ? LLVMBuildFAdd(builder_, l, r, "fadd") : LLVMBuildAdd(builder_, l, r, "add");
        case token_kind::minus:   return is_flt ? LLVMBuildFSub(builder_, l, r, "fsub") : LLVMBuildSub(builder_, l, r, "sub");
        case token_kind::star:    return is_flt ? LLVMBuildFMul(builder_, l, r, "fmul") : LLVMBuildMul(builder_, l, r, "mul");
        case token_kind::slash:
          if (is_flt) return LLVMBuildFDiv(builder_, l, r, "fdiv");
          return emit_checked_int_div_rem(l, r, lk, false);
        case token_kind::percent:
          return emit_checked_int_div_rem(l, r, lk, true);
        case token_kind::amp:
        case token_kind::amp_amp:   return LLVMBuildAnd(builder_, l, r, "and");
        case token_kind::pipe:
        case token_kind::pipe_pipe: return LLVMBuildOr(builder_, l, r, "or");
        case token_kind::caret:     return LLVMBuildXor(builder_, l, r, "xor");
        case token_kind::shl:       return emit_checked_int_shift(l, r, lk, false);
        case token_kind::shr:       return emit_checked_int_shift(l, r, lk, true);
        case token_kind::eq_eq:     return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOEQ, l, r, "feq") : LLVMBuildICmp(builder_, LLVMIntEQ, l, r, "eq");
        case token_kind::bang_eq:   return is_flt ? LLVMBuildFCmp(builder_, LLVMRealONE, l, r, "fne") : LLVMBuildICmp(builder_, LLVMIntNE, l, r, "ne");
        case token_kind::lt:        return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOLT, l, r, "flt") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSLT : LLVMIntULT, l, r, "lt");
        case token_kind::lt_eq:     return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOLE, l, r, "fle") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSLE : LLVMIntULE, l, r, "le");
        case token_kind::gt:        return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOGT, l, r, "fgt") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSGT : LLVMIntUGT, l, r, "gt");
        case token_kind::gt_eq:     return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOGE, l, r, "fge") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSGE : LLVMIntUGE, l, r, "ge");
        default: return nullptr;
      }
    }

    case expr_kind::call: {
      // Built-in assert(cond) -> returns 1 from test fn on failure
      if (ei.is_assert) {
        LLVMValueRef cond = emit_expr(e->elems[0].get());
        if (!cond) return nullptr;
        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "assert.fail");
        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "assert.ok");
        LLVMBuildCondBr(builder_, cond, ok_bb, fail_bb);

        LLVMPositionBuilderAtEnd(builder_, fail_bb);
        if (cur_fn_->is_test) {
          LLVMBuildRet(builder_, LLVMConstInt(LLVMInt32TypeInContext(ctx_), 1, 0));
        } else {
          LLVMBuildUnreachable(builder_);
        }

        LLVMPositionBuilderAtEnd(builder_, ok_bb);
        return nullptr;
      }

      // Built-in view / unsafe_view / slice operations
      if (ei.builtin == expr_builtin_op::view_to_ro) {
        return emit_expr(e->lhs->lhs.get());
      }
      if (ei.builtin == expr_builtin_op::view_from_agg) {
        uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
        const auto &st = sema_.types[stid];
        uint32_t ltid = 0;
        LLVMValueRef base_ptr = emit_lvalue_ptr(e->lhs->lhs.get(), ltid);
        if (!base_ptr) {
          LLVMValueRef oval = emit_expr(e->lhs->lhs.get());
          if (!oval) return nullptr;
          base_ptr = create_entry_alloca(stid, "tmp_view_src");
          LLVMBuildStore(builder_, oval, base_ptr);
        }
        uint64_t n = (st.kind == sem_type_kind::array_t) ? st.array_len : st.fields.size();
        return make_view_value(base_ptr, LLVMConstInt(LLVMInt64TypeInContext(ctx_), n, 0));
      }
      if (ei.builtin == expr_builtin_op::view_slice) {
        LLVMValueRef vval = emit_expr(e->lhs->lhs.get());
        LLVMValueRef s_val = emit_expr(e->elems[0].get());
        LLVMValueRef e_val = emit_expr(e->elems[1].get());
        if (!vval || !s_val || !e_val) return nullptr;
        LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, vval, 0, "sl.ptr");
        LLVMValueRef len_v = LLVMBuildExtractValue(builder_, vval, 1, "sl.len");
        // Check start <= end && end <= len
        LLVMValueRef c1 = LLVMBuildICmp(builder_, LLVMIntULE, s_val, e_val, "sl.c1");
        LLVMValueRef c2 = LLVMBuildICmp(builder_, LLVMIntULE, e_val, len_v, "sl.c2");
        LLVMValueRef ok_c = LLVMBuildAnd(builder_, c1, c2, "sl.ok");
        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sl.trap");
        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sl.cont");
        LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
        LLVMPositionBuilderAtEnd(builder_, fail_bb);
        emit_runtime_trap("slice");
        LLVMPositionBuilderAtEnd(builder_, ok_bb);
        LLVMValueRef new_ptr = LLVMBuildGEP2(builder_, llvm_types_[ei.target_elem_tid], ptr_v, &s_val, 1, "sl.nptr");
        LLVMValueRef new_len = LLVMBuildSub(builder_, e_val, s_val, "sl.nlen");
        return make_view_value(new_ptr, new_len);
      }
      if (ei.builtin == expr_builtin_op::seq_get) {
        uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
        while (sema_.types[stid].kind == sem_type_kind::ref_t) {
          stid = sema_.types[stid].elem_type_id;
        }
        const auto &st = sema_.types[stid];
        LLVMValueRef idx_v = emit_expr(e->elems[0].get());
        if (!idx_v) return nullptr;
        uint32_t itid = cur_einfo_->at(e->elems[0].get()).type_id;
        idx_v = maybe_deref_ref(idx_v, itid);

        LLVMValueRef ptr_v = nullptr;
        LLVMValueRef len_v = nullptr;
        if (st.kind == sem_type_kind::view_t) {
          LLVMValueRef vval = emit_expr(e->lhs->lhs.get());
          if (!vval) return nullptr;
          uint32_t l_tid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
          vval = maybe_deref_ref(vval, l_tid);
          ptr_v = LLVMBuildExtractValue(builder_, vval, 0, "sg.ptr");
          len_v = LLVMBuildExtractValue(builder_, vval, 1, "sg.len");
        } else {
          uint32_t btid = 0;
          ptr_v = emit_lvalue_ptr(e->lhs->lhs.get(), btid);
          if (!ptr_v) {
            LLVMValueRef oval = emit_expr(e->lhs->lhs.get());
            if (!oval) return nullptr;
            ptr_v = create_entry_alloca(stid, "sg.arr");
            LLVMBuildStore(builder_, oval, ptr_v);
          }
          len_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), st.array_len, 0);
        }

        LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "sg.res");
        LLVMValueRef in_b = LLVMBuildICmp(builder_, LLVMIntULT, idx_v, len_v, "sg.ok");
        LLVMBasicBlockRef hit_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sg.hit");
        LLVMBasicBlockRef miss_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sg.miss");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sg.end");
        LLVMBuildCondBr(builder_, in_b, hit_bb, miss_bb);

        const auto &vt = sema_.types[ei.type_id];
        uint32_t ref_tid = vt.variant_alts[0];
        uint32_t void_tid = vt.variant_alts[1];

        LLVMPositionBuilderAtEnd(builder_, hit_bb);
        LLVMValueRef ep = LLVMBuildGEP2(builder_, llvm_types_[ei.target_elem_tid], ptr_v, &idx_v, 1, "sg.ep");
        LLVMBuildStore(builder_, maybe_wrap_variant(ep, ref_tid, ei.type_id), res_slot);
        LLVMBuildBr(builder_, end_bb);

        LLVMPositionBuilderAtEnd(builder_, miss_bb);
        LLVMBuildStore(builder_, maybe_wrap_variant(LLVMConstInt(LLVMInt8TypeInContext(ctx_), 0, 0), void_tid, ei.type_id), res_slot);
        LLVMBuildBr(builder_, end_bb);

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "sg.out");
      }
      if (ei.builtin == expr_builtin_op::link_id_slot) {
        LLVMValueRef g = lid_globals_.at(ei.resolved_symbol);
        LLVMValueRef ld = LLVMBuildLoad2(builder_, LLVMInt64TypeInContext(ctx_), g, "lid");
        LLVMSetVolatile(ld, 1);
        LLVMSetAlignment(ld, 8);
        return ld;
      }
      if (ei.builtin == expr_builtin_op::meta_field_get) {
        uint32_t btid = 0;
        LLVMValueRef optr = emit_lvalue_ptr(e->elems[0].get(), btid);
        if (optr) {
          LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], optr, ei.field_index, "mf.p");
          return emit_load_or_copy(fptr, ei.type_id);
        }
        LLVMValueRef oval = emit_expr(e->elems[0].get());
        if (!oval) return nullptr;
        return LLVMBuildExtractValue(builder_, oval, ei.field_index, "mf.ext");
      }
      if (ei.builtin == expr_builtin_op::meta_field_set) {
        uint32_t btid = 0;
        LLVMValueRef optr = emit_lvalue_ptr(e->elems[0].get(), btid);
        if (!optr) { err_ = "meta field set requires mutable lvalue"; return nullptr; }
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], optr, ei.field_index, "mfs.p");
        LLVMValueRef val = emit_expr_coerced(e->elems[1].get(), ei.target_elem_tid);
        if (!val) return nullptr;
        if (sema_.types[ei.target_elem_tid].needs_drop) {
          emit_drop_in_place(fptr, ei.target_elem_tid, fn_drop_err_slot_);
        }
        LLVMBuildStore(builder_, val, fptr);
        return nullptr;
      }
      if (ei.builtin == expr_builtin_op::swap_op) {
        uint32_t t0 = 0, t1 = 0;
        LLVMValueRef p0 = emit_lvalue_ptr(e->elems[0].get(), t0);
        LLVMValueRef p1 = emit_lvalue_ptr(e->elems[1].get(), t1);
        if (!p0 || !p1) return nullptr;
        emit_swap_in_place(p0, p1, ei.target_elem_tid);
        return nullptr;
      }
      if (ei.builtin == expr_builtin_op::class_to_tuple) {
        uint32_t src_tid = ei.target_elem_tid;
        uint32_t dst_tid = ei.type_id;
        if (src_tid == dst_tid) {
          return emit_expr(e->elems[0].get());
        }
        const auto &ct = sema_.types[src_tid];
        uint32_t ltid = 0;
        LLVMValueRef src_ptr = emit_lvalue_ptr(e->elems[0].get(), ltid);
        LLVMValueRef src_val = nullptr;
        if (!src_ptr) {
          src_val = emit_expr(e->elems[0].get());
          if (!src_val) return nullptr;
        }
        LLVMValueRef agg = LLVMGetUndef(llvm_types_[dst_tid]);
        for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
          LLVMValueRef fv = nullptr;
          if (src_ptr) {
            LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[src_tid], src_ptr,
                                                    static_cast<unsigned>(fi), "c2t.p");
            fv = emit_load_or_copy(fptr, ct.fields[fi].type_id);
          } else {
            fv = LLVMBuildExtractValue(builder_, src_val, static_cast<unsigned>(fi), "c2t.e");
          }
          if (!fv) return nullptr;
          agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "c2t.ins");
        }
        return agg;
      }
      if (ei.builtin == expr_builtin_op::error_str_op || ei.builtin == expr_builtin_op::error_owner_op) {
        LLVMValueRef ev = emit_expr(e->elems[0].get());
        if (!ev) return nullptr;
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
        LLVMTypeRef arr_ty = LLVMArrayType2(i64_ty, 3);
        LLVMValueRef idx0[2] = {LLVMConstInt(i64_ty, 0, 0), LLVMConstInt(i64_ty, 0, 0)};
        LLVMValueRef idx_fn[2] = {
            LLVMConstInt(i64_ty, 0, 0),
            LLVMConstInt(i64_ty, ei.builtin == expr_builtin_op::error_str_op ? 1 : 2, 0)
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
        LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "rh.res");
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
      if (ei.builtin == expr_builtin_op::enum_name_op) {
        LLVMValueRef ev = emit_expr(e->elems[0].get());
        if (!ev) return nullptr;
        const auto &et = sema_.types[ei.enum_tid];
        LLVMTypeRef ety = llvm_types_[ei.enum_tid];
        sem_type_kind uk = sema_.types[et.underlying_tid].kind;
        LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "ename.res");
        LLVMBasicBlockRef def_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ename.def");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ename.done");
        std::set<int64_t> seen_vals;
        unsigned ncases = 0;
        for (const auto &v : et.enum_variants) {
          if (!v.is_composite_mask) ++ncases;
        }
        LLVMValueRef sw = LLVMBuildSwitch(builder_, ev, def_bb, ncases);
        for (const auto &v : et.enum_variants) {
          if (v.is_composite_mask) continue;
          if (!seen_vals.insert(v.value).second) continue;
          LLVMBasicBlockRef cbb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ename.c");
          LLVMAddCase(sw, LLVMConstInt(ety, static_cast<unsigned long long>(v.value),
                                       is_signed_int(uk) ? 1 : 0), cbb);
          LLVMPositionBuilderAtEnd(builder_, cbb);
          LLVMBuildStore(builder_, emit_str_lit_view(v.name), res_slot);
          LLVMBuildBr(builder_, done_bb);
        }
        LLVMPositionBuilderAtEnd(builder_, def_bb);
        LLVMBuildStore(builder_, emit_str_lit_view(""), res_slot);
        LLVMBuildBr(builder_, done_bb);
        LLVMPositionBuilderAtEnd(builder_, done_bb);
        return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "ename.out");
      }
      if (ei.builtin == expr_builtin_op::enum_from_name_op) {
        LLVMValueRef sv = emit_expr(e->elems[1].get());
        if (!sv) return nullptr;
        const auto &et = sema_.types[ei.enum_tid];
        LLVMTypeRef ety = llvm_types_[ei.enum_tid];
        sem_type_kind uk = sema_.types[et.underlying_tid].kind;
        const auto &vt = sema_.types[ei.type_id];
        uint32_t err_tid = vt.variant_alts[1];
        LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "efrom.res");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "efrom.done");
        for (const auto &v : et.enum_variants) {
          if (v.is_composite_mask) continue;
          LLVMValueRef lit = emit_str_lit_view(v.name);
          LLVMValueRef eq = emit_view_u8_eq(sv, lit);
          LLVMBasicBlockRef hit_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "efrom.hit");
          LLVMBasicBlockRef next_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "efrom.next");
          LLVMBuildCondBr(builder_, eq, hit_bb, next_bb);
          LLVMPositionBuilderAtEnd(builder_, hit_bb);
          LLVMValueRef ev = LLVMConstInt(ety, static_cast<unsigned long long>(v.value),
                                         is_signed_int(uk) ? 1 : 0);
          LLVMBuildStore(builder_, maybe_wrap_variant(ev, ei.enum_tid, ei.type_id), res_slot);
          LLVMBuildBr(builder_, done_bb);
          LLVMPositionBuilderAtEnd(builder_, next_bb);
        }
        LLVMValueRef err_code = LLVMBuildLoad2(builder_, LLVMInt32TypeInContext(ctx_),
                                               err_globals_.at(ei.resolved_symbol), "efrom.err");
        LLVMBuildStore(builder_, maybe_wrap_variant(err_code, err_tid, ei.type_id), res_slot);
        LLVMBuildBr(builder_, done_bb);
        LLVMPositionBuilderAtEnd(builder_, done_bb);
        return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "efrom.out");
      }
      if (ei.builtin == expr_builtin_op::construct_op) {
        uint32_t ttid = ei.target_elem_tid;
        const auto &tt = sema_.types[ttid];
        LLVMValueRef buf = emit_expr(e->elems[1].get());
        if (!buf) return nullptr;
        LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, buf, 0, "cst.ptr");
        LLVMValueRef len_v = LLVMBuildExtractValue(builder_, buf, 1, "cst.len");
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "cst.addr");
        uint64_t align_mask = (tt.align > 1) ? static_cast<uint64_t>(tt.align - 1u) : 0u;
        LLVMValueRef c_sz = LLVMBuildICmp(builder_, LLVMIntUGE, len_v, LLVMConstInt(i64_ty, tt.size, 0), "cst.csz");
        LLVMValueRef c_al = LLVMBuildICmp(builder_, LLVMIntEQ,
                                          LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "cst.rem"),
                                          LLVMConstInt(i64_ty, 0, 0), "cst.cal");
        LLVMValueRef ok_c = LLVMBuildAnd(builder_, c_sz, c_al, "cst.c12");
        if (tt.size > 0) {
          LLVMValueRef c_nn = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "cst.nn");
          ok_c = LLVMBuildAnd(builder_, ok_c, c_nn, "cst.ok");
        }
        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.trap");
        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.cont");
        LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
        LLVMPositionBuilderAtEnd(builder_, fail_bb);
        emit_runtime_trap("construct");
        LLVMPositionBuilderAtEnd(builder_, ok_bb);

        if (ei.ctor_returns_error) {
          uint32_t vtid = cur_einfo_->at(e->elems[2].get()).type_id;
          LLVMValueRef vval = emit_expr(e->elems[2].get());
          if (!vval) return nullptr;
          LLVMValueRef vslot = create_entry_alloca(vtid, "cst.vres");
          LLVMBuildStore(builder_, vval, vslot);
          LLVMValueRef vtag = emit_variant_read_tag(vslot, vtid);
          LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
          LLVMValueRef is_ok = LLVMBuildICmp(builder_, LLVMIntEQ, vtag, LLVMConstInt(i32_ty, 0, 0), "cst.isok");
          LLVMValueRef err_out = create_entry_alloca_type(i32_ty, "cst.errout");
          LLVMBasicBlockRef w_ok  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.wok");
          LLVMBasicBlockRef w_err = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.werr");
          LLVMBasicBlockRef w_end = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.wend");
          LLVMBuildCondBr(builder_, is_ok, w_ok, w_err);
          LLVMPositionBuilderAtEnd(builder_, w_ok);
          if (tt.kind != sem_type_kind::unit && tt.size > 0) {
            LLVMValueRef pay = emit_variant_extract_payload(vslot, vtid, ttid);
            LLVMBuildStore(builder_, pay, ptr_v);
          }
          LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), err_out);
          LLVMBuildBr(builder_, w_end);
          LLVMPositionBuilderAtEnd(builder_, w_err);
          uint32_t err_tid = sema_.types[vtid].variant_alts[1];
          LLVMValueRef ecode = emit_variant_extract_payload(vslot, vtid, err_tid);
          LLVMBuildStore(builder_, ecode, err_out);
          LLVMBuildBr(builder_, w_end);
          LLVMPositionBuilderAtEnd(builder_, w_end);
          return LLVMBuildLoad2(builder_, i32_ty, err_out, "cst.err");
        }
        if (tt.kind != sem_type_kind::unit && tt.size > 0) {
          LLVMValueRef init_v = emit_expr_coerced(e->elems[2].get(), ttid);
          if (!init_v) return nullptr;
          LLVMBuildStore(builder_, init_v, ptr_v);
        }
        return nullptr;
      }
      if (ei.builtin == expr_builtin_op::destroy_op) {
        uint32_t ttid = ei.target_elem_tid;
        const auto &tt = sema_.types[ttid];
        LLVMValueRef buf = emit_expr(e->elems[1].get());
        if (!buf) return nullptr;
        LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, buf, 0, "dst.ptr");
        LLVMValueRef len_v = LLVMBuildExtractValue(builder_, buf, 1, "dst.len");
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "dst.addr");
        uint64_t align_mask = (tt.align > 1) ? static_cast<uint64_t>(tt.align - 1u) : 0u;
        LLVMValueRef c_sz = LLVMBuildICmp(builder_, LLVMIntUGE, len_v, LLVMConstInt(i64_ty, tt.size, 0), "dst.csz");
        LLVMValueRef c_al = LLVMBuildICmp(builder_, LLVMIntEQ,
                                          LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "dst.rem"),
                                          LLVMConstInt(i64_ty, 0, 0), "dst.cal");
        LLVMValueRef ok_c = LLVMBuildAnd(builder_, c_sz, c_al, "dst.c12");
        if (tt.size > 0) {
          LLVMValueRef c_nn = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "dst.nn");
          ok_c = LLVMBuildAnd(builder_, ok_c, c_nn, "dst.ok");
        }
        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dst.trap");
        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dst.cont");
        LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
        LLVMPositionBuilderAtEnd(builder_, fail_bb);
        emit_runtime_trap("destroy");
        LLVMPositionBuilderAtEnd(builder_, ok_bb);

        if (ei.ctor_returns_error) {
          LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
          LLVMValueRef eslot = create_entry_alloca_type(i32_ty, "dst.eslot");
          LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), eslot);
          emit_drop_in_place(ptr_v, ttid, eslot);
          return LLVMBuildLoad2(builder_, i32_ty, eslot, "dst.err");
        }
        if (tt.needs_drop) {
          emit_drop_in_place(ptr_v, ttid, nullptr);
        }
        return nullptr;
      }
      if (ei.builtin == expr_builtin_op::view_as_op || ei.builtin == expr_builtin_op::view_as_mut_op) {
        uint32_t ttid = ei.target_elem_tid;
        const auto &tt = sema_.types[ttid];
        LLVMValueRef buf = emit_expr(e->elems[1].get());
        if (!buf) return nullptr;
        LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, buf, 0, "vas.ptr");
        LLVMValueRef len_v = LLVMBuildExtractValue(builder_, buf, 1, "vas.len");
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "vas.addr");
        uint64_t align_mask = (tt.align > 1) ? static_cast<uint64_t>(tt.align - 1u) : 0u;
        LLVMValueRef sz_c = LLVMConstInt(i64_ty, tt.size, 0);
        LLVMValueRef c_rem = LLVMBuildICmp(builder_, LLVMIntEQ,
                                           LLVMBuildURem(builder_, len_v, sz_c, "vas.mod"),
                                           LLVMConstInt(i64_ty, 0, 0), "vas.crem");
        LLVMValueRef c_lz = LLVMBuildICmp(builder_, LLVMIntEQ, len_v, LLVMConstInt(i64_ty, 0, 0), "vas.lz");
        LLVMValueRef c_nn = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "vas.nn");
        LLVMValueRef c_al = LLVMBuildICmp(builder_, LLVMIntEQ,
                                          LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "vas.am"),
                                          LLVMConstInt(i64_ty, 0, 0), "vas.cal");
        LLVMValueRef c_ptr_ok = LLVMBuildOr(builder_, c_lz, LLVMBuildAnd(builder_, c_nn, c_al, "vas.na"), "vas.pok");
        LLVMValueRef ok_c = LLVMBuildAnd(builder_, c_rem, c_ptr_ok, "vas.ok");
        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "vas.trap");
        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "vas.cont");
        LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
        LLVMPositionBuilderAtEnd(builder_, fail_bb);
        emit_runtime_trap("view_as");
        LLVMPositionBuilderAtEnd(builder_, ok_bb);
        LLVMValueRef count = LLVMBuildUDiv(builder_, len_v, sz_c, "vas.cnt");
        return make_view_value(ptr_v, count);
      }
      if (ei.builtin == expr_builtin_op::unsafe_view || ei.builtin == expr_builtin_op::unsafe_view_mut) {
        LLVMValueRef ptr_v = emit_expr(e->elems[1].get());
        LLVMValueRef len_v = emit_expr(e->elems[2].get());
        if (!ptr_v || !len_v) return nullptr;
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "uv.addr");
        const auto &et = sema_.types[ei.target_elem_tid];
        uint64_t align_mask = (et.align > 1) ? static_cast<uint64_t>(et.align - 1u) : 0u;
        uint64_t max_elems = (et.size > 0) ? (UINT64_MAX / et.size) : UINT64_MAX;

        // 1. len == 0 || addr != 0
        LLVMValueRef len_zero = LLVMBuildICmp(builder_, LLVMIntEQ, len_v, LLVMConstInt(i64_ty, 0, 0), "uv.lz");
        LLVMValueRef non_null = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "uv.nn");
        LLVMValueRef c_null = LLVMBuildOr(builder_, len_zero, non_null, "uv.cnull");
        // 2. (addr & (align - 1)) == 0
        LLVMValueRef rem = LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "uv.rem");
        LLVMValueRef c_align = LLVMBuildICmp(builder_, LLVMIntEQ, rem, LLVMConstInt(i64_ty, 0, 0), "uv.calign");
        // 3. len <= max_elems (no byte size overflow)
        LLVMValueRef c_ovf = LLVMBuildICmp(builder_, LLVMIntULE, len_v, LLVMConstInt(i64_ty, max_elems, 0), "uv.covf");

        LLVMValueRef ok_all = LLVMBuildAnd(builder_, LLVMBuildAnd(builder_, c_null, c_align, "uv.c12"), c_ovf, "uv.ok");
        LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "uv.trap");
        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "uv.cont");
        LLVMBuildCondBr(builder_, ok_all, ok_bb, fail_bb);
        LLVMPositionBuilderAtEnd(builder_, fail_bb);
        emit_runtime_trap("unsafe_view");
        LLVMPositionBuilderAtEnd(builder_, ok_bb);
        return make_view_value(ptr_v, len_v);
      }

      // Smart pointer built-ins: `.get()`, `.clone()`, `.strong_count()`, `unique(T, init)`, `shared(T, init)`
      if (ei.builtin == expr_builtin_op::smart_get) {
        LLVMValueRef pptr = emit_smart_payload_ptr(e->lhs->lhs.get());
        if (!pptr) return nullptr;
        return LLVMBuildLoad2(builder_, llvm_types_[ei.target_elem_tid], pptr, "sp.get");
      }
      if (ei.builtin == expr_builtin_op::shared_clone) {
        uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
        LLVMValueRef sval = emit_expr(e->lhs->lhs.get());
        if (!sval) return nullptr;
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
      if (ei.builtin == expr_builtin_op::shared_strong_count) {
        uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
        LLVMValueRef sval = emit_expr(e->lhs->lhs.get());
        if (!sval) return nullptr;
        LLVMValueRef blk = (sema_.types[stid].kind == sem_type_kind::runtime_iface_t)
                               ? LLVMBuildExtractValue(builder_, sval, 0, "rs.blk")
                               : sval;
        LLVMValueRef ld = LLVMBuildLoad2(builder_, LLVMInt64TypeInContext(ctx_), blk, "s.cnt");
        LLVMSetAlignment(ld, 8);
        LLVMSetOrdering(ld, LLVMAtomicOrderingAcquire);
        return ld;
      }
      if (ei.builtin == expr_builtin_op::make_unique || ei.builtin == expr_builtin_op::make_shared) {
        bool is_u = (ei.builtin == expr_builtin_op::make_unique);
        uint32_t elem_tid = ei.target_elem_tid;
        const auto &et = sema_.types[elem_tid];
        const auto &ret_vt = sema_.types[ei.type_id];
        uint32_t owner_tid = ret_vt.variant_alts[0];
        uint32_t err_tid   = ret_vt.variant_alts[1];

        LLVMValueRef init_val = (et.kind != sem_type_kind::unit)
                                    ? emit_expr_coerced(e->elems[1].get(), elem_tid)
                                    : nullptr;
        if (!init_val && et.kind != sem_type_kind::unit) return nullptr;

        uint64_t alloc_sz = 0, alloc_al = 0;
        uint32_t uw_hdr_off = 0, sw_ctx_off = 0;
        if (is_u) {
          uint32_t eal = et.align ? et.align : 1u;
          uint32_t hdr_align = (eal > 8u) ? eal : 8u;
          uw_hdr_off = ei.uses_with_alloc ? round_up_u32(16u, hdr_align)
                                          : round_up_u32(8u, hdr_align);
          alloc_sz = round_up_u32(uw_hdr_off + (et.size ? et.size : 1u), hdr_align);
          alloc_al = hdr_align;
        } else {
          uint32_t base_blk_sz = sema_.types[owner_tid].shared_block_size;
          uint32_t blk_al = sema_.types[owner_tid].shared_block_align;
          if (ei.uses_with_alloc) {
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
        uint32_t alloc_ret_tid = ei.uses_with_alloc ? ei.with_alloc_ret_tid : sema_.alloc_ret_tid;
        LLVMValueRef a_res = nullptr;
        if (ei.uses_with_alloc) {
          LLVMValueRef a_args[3] = {
              with_alloc_ptrs_.back(),
              LLVMConstInt(i64_ty, alloc_sz, 0),
              LLVMConstInt(i64_ty, alloc_al, 0)
          };
          a_res = LLVMBuildCall2(builder_, fn_types_.at(ei.with_alloc_fn_sym),
                                 fn_vals_.at(ei.with_alloc_fn_sym), a_args, 3, "alloc.res");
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
        LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "mk.res");

        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.ok");
        LLVMBasicBlockRef oom_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.oom");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.done");
        LLVMBuildCondBr(builder_, is_ok, ok_bb, oom_bb);

        LLVMPositionBuilderAtEnd(builder_, ok_bb);
        LLVMValueRef raw_ptr = emit_variant_extract_payload(a_slot, alloc_ret_tid,
                                                            avt.variant_alts[ptr_alt]);
        if (is_u) {
          LLVMValueRef off_v = LLVMConstInt(i64_ty, uw_hdr_off, 0);
          LLVMValueRef data_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &off_v, 1, "u.data");
          LLVMValueRef del_fn = nullptr;
          if (ei.uses_with_alloc) {
            LLVMBuildStore(builder_, with_alloc_ptrs_.back(), raw_ptr);
            del_fn = get_or_emit_unique_with_deleter(ei.with_alloc_tid, ei.with_free_fn_sym, elem_tid);
          } else {
            del_fn = get_or_emit_unique_deleter(elem_tid);
          }
          // Store deleter right before payload at *(data_ptr - 8) so 16B `unique runtime I` can drop uniformly
          LLVMValueRef neg8 = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-8LL), 1);
          LLVMValueRef del_hdr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), data_ptr, &neg8, 1, "u.dhdr");
          LLVMBuildStore(builder_, del_fn, del_hdr);
          if (et.kind != sem_type_kind::unit) {
            LLVMBuildStore(builder_, init_val, data_ptr);
          }
          LLVMValueRef uval = LLVMGetUndef(unique_struct_type());
          uval = LLVMBuildInsertValue(builder_, uval, data_ptr, 0, "u.p");
          uval = LLVMBuildInsertValue(builder_, uval, del_fn, 1, "u.d");
          LLVMValueRef wrapped = maybe_wrap_variant(uval, owner_tid, ei.type_id);
          LLVMBuildStore(builder_, wrapped, res_slot);
        } else {
          // [strong_count : u64 (0) | deleter : ptr (8) | pad | T (shared_payload_off) | (optional ctx_ptr)]
          LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 1, 0), raw_ptr);
          LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
          LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &off8, 1, "s.dslot");
          LLVMValueRef del_fn = ei.uses_with_alloc
                                    ? get_or_emit_shared_with_deleter(ei.with_alloc_tid, ei.with_free_fn_sym, elem_tid)
                                    : get_or_emit_shared_deleter(elem_tid);
          LLVMBuildStore(builder_, del_fn, del_slot);
          if (et.kind != sem_type_kind::unit) {
            LLVMValueRef offp = LLVMConstInt(i64_ty, sema_.types[owner_tid].shared_payload_off, 0);
            LLVMValueRef pay_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &offp, 1, "s.pay");
            LLVMBuildStore(builder_, init_val, pay_ptr);
          }
          if (ei.uses_with_alloc) {
            LLVMValueRef offc = LLVMConstInt(i64_ty, sw_ctx_off, 0);
            LLVMValueRef ctx_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &offc, 1, "sw.cslot");
            LLVMBuildStore(builder_, with_alloc_ptrs_.back(), ctx_slot);
          }
          LLVMValueRef wrapped = maybe_wrap_variant(raw_ptr, owner_tid, ei.type_id);
          LLVMBuildStore(builder_, wrapped, res_slot);
        }
        LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, oom_bb);
        if (et.needs_drop && init_val) {
          LLVMValueRef dtmp = create_entry_alloca(elem_tid, "oom.drop");
          LLVMBuildStore(builder_, init_val, dtmp);
          emit_drop_in_place(dtmp, elem_tid, fn_drop_err_slot_);
        }
        LLVMValueRef err_code = emit_variant_extract_payload(a_slot, alloc_ret_tid,
                                                             avt.variant_alts[err_alt]);
        LLVMValueRef wrapped_err = maybe_wrap_variant(err_code, err_tid, ei.type_id);
        LLVMBuildStore(builder_, wrapped_err, res_slot);
        LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, done_bb);
        return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "mk.out");
      }

      // Explicit scalar cast `i64(x)` / `f64(x)` / `usize(ptr)` / `pointer(addr)` ...
      if (ei.is_scalar_cast) {
        LLVMValueRef src = emit_expr(e->elems[0].get());
        if (!src) return nullptr;
        uint32_t stid = cur_einfo_->at(e->elems[0].get()).type_id;
        src = maybe_deref_ref(src, stid);
        uint32_t dtid = ei.type_id;
        if (stid == dtid) return src;

        sem_type_kind sk = sema_.types[stid].kind;
        sem_type_kind dk = sema_.types[dtid].kind;
        if (sk == sem_type_kind::enum_t || sk == sem_type_kind::flags_t) {
          sk = sema_.types[sema_.types[stid].underlying_tid].kind;
        }
        if (dk == sem_type_kind::enum_t || dk == sem_type_kind::flags_t) {
          dk = sema_.types[sema_.types[dtid].underlying_tid].kind;
        }
        if (sk == sem_type_kind::c8) sk = sem_type_kind::u8;
        else if (sk == sem_type_kind::c16) sk = sem_type_kind::u16;
        else if (sk == sem_type_kind::c32) sk = sem_type_kind::u32;
        if (dk == sem_type_kind::c8) dk = sem_type_kind::u8;
        else if (dk == sem_type_kind::c16) dk = sem_type_kind::u16;
        else if (dk == sem_type_kind::c32) dk = sem_type_kind::u32;
        LLVMTypeRef dty = llvm_types_[dtid];

        if (sk == sem_type_kind::pointer && is_int_type(dk)) {
          return LLVMBuildPtrToInt(builder_, src, dty, "ptoi");
        }
        if (is_int_type(sk) && dk == sem_type_kind::pointer) {
          return LLVMBuildIntToPtr(builder_, src, dty, "itop");
        }
        if (dk == sem_type_kind::bool_t) {
          if (sk == sem_type_kind::pointer) {
            return LLVMBuildICmp(builder_, LLVMIntNE, src, LLVMConstNull(ptr_type()), "ptob");
          }
          if (is_float_type(sk)) return LLVMBuildFCmp(builder_, LLVMRealONE, src, LLVMConstReal(llvm_types_[stid], 0.0), "ftob");
          return LLVMBuildICmp(builder_, LLVMIntNE, src, LLVMConstInt(llvm_types_[stid], 0, 0), "itob");
        }
        if (is_int_type(sk) && is_int_type(dk)) {
          uint32_t sb = sema_.types[stid].size * 8u;
          uint32_t db = sema_.types[dtid].size * 8u;
          if (db < sb) return LLVMBuildTrunc(builder_, src, dty, "trunc");
          if (db > sb) return is_signed_int(sk) ? LLVMBuildSExt(builder_, src, dty, "sext")
                                                : LLVMBuildZExt(builder_, src, dty, "zext");
          return src;
        }
        if (sk == sem_type_kind::bool_t && is_int_type(dk)) {
          return LLVMBuildZExt(builder_, src, dty, "btoi");
        }
        if (is_int_type(sk) && is_float_type(dk)) {
          return is_signed_int(sk) ? LLVMBuildSIToFP(builder_, src, dty, "sitofp")
                                   : LLVMBuildUIToFP(builder_, src, dty, "uitofp");
        }
        if (is_float_type(sk) && is_int_type(dk)) {
          return is_signed_int(dk) ? LLVMBuildFPToSI(builder_, src, dty, "fptosi")
                                   : LLVMBuildFPToUI(builder_, src, dty, "fptoui");
        }
        if (is_float_type(sk) && is_float_type(dk)) {
          return (dk == sem_type_kind::f64) ? LLVMBuildFPExt(builder_, src, dty, "fpext")
                                            : LLVMBuildFPTrunc(builder_, src, dty, "fptrunc");
        }
        return src;
      }

      // Raw 8-byte `fn_ptr(P...) : R` indirect call (inside `unsafe`)
      if (ei.is_fn_ptr_call) {
        LLVMValueRef fn_p = emit_expr(e->lhs.get());
        if (!fn_p) return nullptr;
        uint32_t fn_p_tid = cur_einfo_->at(e->lhs.get()).type_id;
        fn_p = maybe_deref_ref(fn_p, fn_p_tid);
        const auto &fpt = sema_.types[ei.target_elem_tid];
        std::vector<LLVMTypeRef> ptypes;
        std::vector<LLVMValueRef> cargs;
        std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
        for (size_t i = 0; i < fpt.fn_ptr_params.size(); ++i) {
          uint32_t pt = fpt.fn_ptr_params[i];
          bool by_ptr = (i < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[i];
          ptypes.push_back(by_ptr ? ptr_type() : llvm_types_[pt]);
          if (by_ptr) {
            uint32_t ltid = 0;
            LLVMValueRef aptr = emit_lvalue_ptr(e->elems[i].get(), ltid);
            if (!aptr || ltid != pt) {
              LLVMValueRef av = emit_expr_coerced(e->elems[i].get(), pt);
              if (!av) return nullptr;
              aptr = create_entry_alloca(pt, "fp.arg");
              LLVMBuildStore(builder_, av, aptr);
              if (sema_.types[pt].needs_drop) temp_drops.push_back({aptr, pt});
            }
            cargs.push_back(aptr);
          } else {
            LLVMValueRef av = emit_expr_coerced(e->elems[i].get(), pt);
            if (!av) return nullptr;
            cargs.push_back(av);
          }
        }
        abi_slot_desc rabi = compute_std_ret_abi(fpt.fn_ptr_ret);
        LLVMTypeRef fty = LLVMFunctionType(abi_ret_llvm_type(rabi),
                                           ptypes.empty() ? nullptr : ptypes.data(),
                                           static_cast<unsigned>(ptypes.size()), 0);
        const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "fpcall";
        LLVMValueRef rv = LLVMBuildCall2(builder_, fty, fn_p,
                                         cargs.empty() ? nullptr : cargs.data(),
                                         static_cast<unsigned>(cargs.size()), rname);
        rv = uncoerce_abi_ret(rv, fpt.fn_ptr_ret, rabi);
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        return rv;
      }

      // Dynamic method dispatch on `runtime I` / `runtime mut I` / `unique runtime I` / `shared runtime I`
      if (ei.is_runtime_method) {
        const expr *recv_e = ei.is_functor_call ? e->lhs.get() : e->lhs->lhs.get();
        LLVMValueRef dptr = nullptr, wptr = nullptr;
        if (!emit_runtime_data_and_wit(recv_e, dptr, wptr)) return nullptr;
        const auto &ifc = sema_.ifaces[ei.runtime_iface_idx];
        const auto &meth = ifc.methods[ei.field_index];

        std::vector<LLVMValueRef> args;
        std::vector<LLVMTypeRef> ptypes;
        std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
        args.push_back(dptr);
        ptypes.push_back(ptr_type());

        for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
          uint32_t aidx = ei.runtime_arg_indices[k];
          uint32_t pt = meth.param_types[k];
          bool pass_mut = (k < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[k];
          if (pass_mut) {
            ptypes.push_back(ptr_type());
            uint32_t ltid = 0;
            LLVMValueRef aptr = emit_lvalue_ptr(e->elems[aidx].get(), ltid);
            if (!aptr) {
              LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), pt);
              if (!av) return nullptr;
              aptr = create_entry_alloca(pt, "tmp_rt_arg");
              LLVMBuildStore(builder_, av, aptr);
              if (sema_.types[pt].needs_drop) temp_drops.push_back({aptr, pt});
            }
            args.push_back(aptr);
          } else {
            ptypes.push_back(llvm_types_[pt]);
            LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), pt);
            if (!av) return nullptr;
            args.push_back(av);
          }
        }

        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef off24 = LLVMConstInt(i64_ty, 24u, 0);
        LLVMValueRef moff_p = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &off24, 1, "rm.moff.p");
        LLVMValueRef m_base = LLVMBuildLoad2(builder_, i64_ty, moff_p, "rm.mbase");
        LLVMValueRef m_pos = LLVMBuildAdd(builder_, m_base, LLVMConstInt(i64_ty, 8u * ei.field_index, 0), "rm.pos");
        LLVMValueRef m_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &m_pos, 1, "rm.slot");
        LLVMValueRef fn_ptr = LLVMBuildLoad2(builder_, ptr_type(), m_slot, "rm.fn");
        abi_slot_desc rabi = compute_std_ret_abi(meth.ret_type);
        LLVMTypeRef fty = LLVMFunctionType(abi_ret_llvm_type(rabi),
                                           ptypes.data(), static_cast<unsigned>(ptypes.size()), 0);
        const char *res_name = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "rcall";
        LLVMValueRef call_ret = LLVMBuildCall2(builder_, fty, fn_ptr,
                                               args.data(), static_cast<unsigned>(args.size()), res_name);
        call_ret = uncoerce_abi_ret(call_ret, meth.ret_type, rabi);
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        return call_ret;
      }

      // Compile-time no-op intrinsic (e.g. ta::static_assert)
      if (ei.resolved_symbol.empty() && !ei.is_scalar_cast && !ei.is_runtime_method &&
          ei.builtin == expr_builtin_op::none) {
        return nullptr;
      }

      // Method or free function call (uses runtime_arg_indices to omit `type`/`const` args!)
      std::vector<LLVMValueRef> args;
      std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
      if (ei.is_method_call) {
        const expr *recv_e = ei.is_functor_call ? e->lhs.get() : e->lhs->lhs.get();
        if (ei.is_smart_deref) {
          LLVMValueRef pptr = emit_smart_payload_ptr(recv_e);
          if (!pptr) return nullptr;
          args.push_back(pptr);
        } else {
          uint32_t otid = 0;
          LLVMValueRef optr = emit_lvalue_ptr(recv_e, otid);
          if (!optr) {
            // Rvalue receiver: spill into temp alloca and drop after call if needed
            LLVMValueRef oval = emit_expr(recv_e);
            otid = cur_einfo_->at(recv_e).type_id;
            optr = create_entry_alloca(otid, "tmp_this");
            LLVMBuildStore(builder_, oval, optr);
            if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
          }
          args.push_back(optr);
        }
      }
      const sem_fn *callee_sem = fn_by_sym_.count(ei.resolved_symbol) ? fn_by_sym_.at(ei.resolved_symbol) : nullptr;
      size_t p_offset = ei.is_method_call ? 1u : 0u;
      if (!ei.call_args.empty()) {
        struct spread_eval_entry {
          uint32_t tup_tid = 0;
          LLVMValueRef lval_ptr = nullptr;
          LLVMValueRef rval = nullptr;
        };
        std::unordered_map<uint32_t, spread_eval_entry> spread_cache;
        auto get_spread_entry = [&](uint32_t elem_idx) -> spread_eval_entry * {
          auto it = spread_cache.find(elem_idx);
          if (it != spread_cache.end()) return &it->second;
          const expr *tup_e = e->elems[elem_idx]->lhs.get();
          spread_eval_entry ent{};
          ent.tup_tid = cur_einfo_->at(tup_e).type_id;
          uint32_t ltid = 0;
          ent.lval_ptr = emit_lvalue_ptr(tup_e, ltid);
          if (!ent.lval_ptr) {
            ent.rval = emit_expr(tup_e);
            if (!ent.rval) return nullptr;
            if (sema_.types[ent.tup_tid].needs_drop) {
              ent.lval_ptr = create_entry_alloca(ent.tup_tid, "tmp_spread");
              LLVMBuildStore(builder_, ent.rval, ent.lval_ptr);
              temp_drops.push_back({ent.lval_ptr, ent.tup_tid});
            }
          }
          auto [ins_it, _] = spread_cache.emplace(elem_idx, ent);
          return &ins_it->second;
        };

        auto emit_spread_field_val = [&](const call_arg_source &ca, uint32_t exp_pt, bool by_ptr) -> LLVMValueRef {
          auto *ent = get_spread_entry(ca.elem_idx);
          if (!ent) return nullptr;
          uint32_t ftid = sema_.types[ent->tup_tid].fields[ca.spread_field].type_id;
          if (by_ptr) {
            if (ent->lval_ptr && ftid == exp_pt) {
              return LLVMBuildStructGEP2(builder_, llvm_types_[ent->tup_tid], ent->lval_ptr,
                                         ca.spread_field, "sp.p");
            }
            LLVMValueRef fv = nullptr;
            if (ent->lval_ptr) {
              LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[ent->tup_tid], ent->lval_ptr,
                                                    ca.spread_field, "sp.p");
              fv = emit_load_or_copy(fp, ftid);
            } else {
              fv = LLVMBuildExtractValue(builder_, ent->rval, ca.spread_field, "sp.v");
            }
            if (!fv) return nullptr;
            uint32_t cur_tid = ftid;
            if (sema_.types[cur_tid].kind == sem_type_kind::ref_t && sema_.types[exp_pt].kind != sem_type_kind::ref_t) {
              fv = maybe_deref_ref(fv, cur_tid);
              cur_tid = sema_.types[cur_tid].elem_type_id;
            }
            fv = maybe_wrap_variant(fv, cur_tid, exp_pt);
            LLVMValueRef tmp = create_entry_alloca(exp_pt, "tmp_sp_arg");
            LLVMBuildStore(builder_, fv, tmp);
            if (sema_.types[exp_pt].needs_drop) temp_drops.push_back({tmp, exp_pt});
            return tmp;
          }
          LLVMValueRef fv = nullptr;
          if (ent->lval_ptr) {
            LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[ent->tup_tid], ent->lval_ptr,
                                                  ca.spread_field, "sp.p");
            fv = emit_load_or_copy(fp, ftid);
          } else {
            fv = LLVMBuildExtractValue(builder_, ent->rval, ca.spread_field, "sp.v");
          }
          if (!fv) return nullptr;
          uint32_t cur_tid = ftid;
          if (sema_.types[cur_tid].kind == sem_type_kind::ref_t && sema_.types[exp_pt].kind != sem_type_kind::ref_t) {
            fv = maybe_deref_ref(fv, cur_tid);
            cur_tid = sema_.types[cur_tid].elem_type_id;
          }
          return maybe_wrap_variant(fv, cur_tid, exp_pt);
        };

        for (size_t k = 0; k < ei.call_args.size(); ++k) {
          const auto &ca = ei.call_args[k];
          uint32_t exp_pt = (callee_sem && (p_offset + k) < callee_sem->params.size())
                                ? callee_sem->params[p_offset + k].type_id
                                : ca.field_tid;
          if (ca.kind == call_arg_source::kind_t::va_pack) {
            const auto &vtup = sema_.types[ei.va_tuple_tid];
            LLVMValueRef pack = ei.va_pack_elems.empty()
                                    ? LLVMConstNull(llvm_types_[ei.va_tuple_tid])
                                    : LLVMGetUndef(llvm_types_[ei.va_tuple_tid]);
            for (uint32_t j = 0; j < ei.va_pack_elems.size(); ++j) {
              const auto &ve = ei.va_pack_elems[j];
              uint32_t vftid = vtup.fields[j].type_id;
              LLVMValueRef vv = nullptr;
              if (ve.kind == call_arg_source::kind_t::spread_field) {
                vv = emit_spread_field_val(ve, vftid, false);
              } else {
                vv = emit_expr_coerced(e->elems[ve.elem_idx].get(), vftid);
              }
              if (!vv) return nullptr;
              pack = LLVMBuildInsertValue(builder_, pack, vv, j, "va.ins");
            }
            args.push_back(pack);
            continue;
          }
          if (ca.kind == call_arg_source::kind_t::spread_field) {
            LLVMValueRef av = emit_spread_field_val(ca, exp_pt, ca.by_ptr);
            if (!av) return nullptr;
            args.push_back(av);
            continue;
          }
          const expr *src_e = (ca.kind == call_arg_source::kind_t::default_arg)
                                  ? ca.def_expr
                                  : e->elems[ca.elem_idx].get();
          const auto *saved_einfo = cur_einfo_;
          if (ca.kind == call_arg_source::kind_t::default_arg) {
            auto ceit = sema_.fn_expr_info.find(ei.resolved_symbol);
            if (ceit != sema_.fn_expr_info.end() && ceit->second.count(ca.def_expr)) {
              cur_einfo_ = &ceit->second;
            }
          }
          if (ca.by_ptr) {
            uint32_t ltid = 0;
            LLVMValueRef aptr = (ca.kind == call_arg_source::kind_t::expr_arg)
                                    ? emit_lvalue_ptr(src_e, ltid)
                                    : nullptr;
            if (!aptr || ltid != exp_pt) {
              LLVMValueRef av = emit_expr_coerced(src_e, exp_pt);
              cur_einfo_ = saved_einfo;
              if (!av) return nullptr;
              aptr = create_entry_alloca(exp_pt, "tmp_arg");
              LLVMBuildStore(builder_, av, aptr);
              if (sema_.types[exp_pt].needs_drop) temp_drops.push_back({aptr, exp_pt});
            } else {
              cur_einfo_ = saved_einfo;
            }
            args.push_back(aptr);
          } else {
            LLVMValueRef av = emit_expr_coerced(src_e, exp_pt);
            cur_einfo_ = saved_einfo;
            if (!av) return nullptr;
            args.push_back(av);
          }
        }
        // Ensure any 0-field spread expressions still execute once
        for (uint32_t idx = 0; idx < e->elems.size(); ++idx) {
          if (e->elems[idx]->kind == expr_kind::spread && !spread_cache.count(idx)) {
            if (!get_spread_entry(idx)) return nullptr;
          }
        }
      } else {
        for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
          uint32_t aidx = ei.runtime_arg_indices[k];
          if (aidx == UINT32_MAX && k == ei.va_param_slot) {
            // Pack variadic `vaargs` arguments into tuple `va_tuple_tid`
            const auto &vtup = sema_.types[ei.va_tuple_tid];
            LLVMValueRef pack = (ei.va_arg_count == 0)
                                    ? LLVMConstNull(llvm_types_[ei.va_tuple_tid])
                                    : LLVMGetUndef(llvm_types_[ei.va_tuple_tid]);
            for (uint32_t j = 0; j < ei.va_arg_count; ++j) {
              const expr *ae = e->elems[ei.va_arg_start + j].get();
              LLVMValueRef av = emit_expr(ae);
              if (!av) return nullptr;
              av = maybe_wrap_variant(av, cur_einfo_->at(ae).type_id, vtup.fields[j].type_id);
              pack = LLVMBuildInsertValue(builder_, pack, av, j, "va.ins");
            }
            args.push_back(pack);
            continue;
          }
          bool pass_mut = (k < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[k];
          uint32_t exp_pt = (callee_sem && (p_offset + k) < callee_sem->params.size())
                                ? callee_sem->params[p_offset + k].type_id
                                : cur_einfo_->at(e->elems[aidx].get()).type_id;
          if (pass_mut) {
            uint32_t ltid = 0;
            LLVMValueRef aptr = emit_lvalue_ptr(e->elems[aidx].get(), ltid);
            if (!aptr || ltid != exp_pt) {
              // Rvalue or coerced value passed to immutable borrow parameter: spill to temp alloca & drop after call
              LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), exp_pt);
              if (!av) return nullptr;
              aptr = create_entry_alloca(exp_pt, "tmp_arg");
              LLVMBuildStore(builder_, av, aptr);
              if (sema_.types[exp_pt].needs_drop) temp_drops.push_back({aptr, exp_pt});
            }
            args.push_back(aptr);
          } else {
            LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), exp_pt);
            if (!av) return nullptr;
            args.push_back(av);
          }
        }
      }

      LLVMValueRef callee = fn_vals_.at(ei.resolved_symbol);
      LLVMTypeRef fty = fn_types_.at(ei.resolved_symbol);
      const auto &cabi = fn_abis_.at(ei.resolved_symbol);
      std::vector<LLVMValueRef> lowered_args;
      std::vector<std::pair<unsigned, uint32_t>> byval_sites;
      LLVMValueRef sret_slot = nullptr;
      if (cabi.ret.mode == abi_slot_desc::mode_t::indirect_sret) {
        sret_slot = create_entry_alloca(ei.type_id, "sret.tmp");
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
                           (sema_.types[ei.type_id].kind == sem_type_kind::unit) ||
                           (cabi.is_c_abi && sema_.types[ei.type_id].size == 0);
      const char *res_name = llvm_ret_void ? "" : "call";
      LLVMValueRef raw_ret = LLVMBuildCall2(builder_, fty, callee,
                                            lowered_args.empty() ? nullptr : lowered_args.data(),
                                            static_cast<unsigned>(lowered_args.size()), res_name);
      unsigned sret_kind  = LLVMGetEnumAttributeKindForName("sret", 4);
      unsigned byval_kind = LLVMGetEnumAttributeKindForName("byval", 5);
      unsigned align_kind = LLVMGetEnumAttributeKindForName("align", 5);
      if (sret_slot && sret_kind != 0) {
        LLVMAddCallSiteAttribute(raw_ret, 1, LLVMCreateTypeAttribute(ctx_, sret_kind, llvm_types_[ei.type_id]));
        if (align_kind != 0) {
          uint32_t al = sema_.types[ei.type_id].align ? sema_.types[ei.type_id].align : 1u;
          LLVMAddCallSiteAttribute(raw_ret, 1, LLVMCreateEnumAttribute(ctx_, align_kind, al));
        }
      }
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
      if (sret_slot) {
        call_ret = LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], sret_slot, "sret.ld");
      } else if (cabi.ret.mode == abi_slot_desc::mode_t::coerced_single ||
                 cabi.ret.mode == abi_slot_desc::mode_t::coerced_pair) {
        uint32_t sz = sema_.types[ei.type_id].size;
        uint32_t al = sema_.types[ei.type_id].align ? sema_.types[ei.type_id].align : 1u;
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
        call_ret = LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], raw, "abi.cr.ld");
      } else if (cabi.is_c_abi && sema_.types[ei.type_id].size == 0 &&
                 sema_.types[ei.type_id].kind != sem_type_kind::unit) {
        call_ret = LLVMConstNull(llvm_types_[ei.type_id]);
      }
      for (size_t i = temp_drops.size(); i > 0; --i) {
        emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
      }
      return call_ret;
    }

    default:
      err_ = "unsupported expression in LLVM codegen";
      return nullptr;
  }
}


} // namespace ta_comp
