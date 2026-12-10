// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_internal.hpp"

namespace ta_comp {

bool llvm_emitter::emit_function_body(const sem_fn &sf) {
  cur_fn_ = &sf;
  cur_llvm_fn_ = fn_vals_.at(sf.elf_symbol);

  // Forwarding operator() thunk for zero-sized named function functors (used in WitnessTable)
  if (sf.is_fn_thunk) {
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "entry");
    LLVMPositionBuilderAtEnd(builder_, entry);
    std::vector<LLVMValueRef> fargs;
    for (size_t i = 1; i < sf.params.size(); ++i) {
      fargs.push_back(LLVMGetParam(cur_llvm_fn_, static_cast<unsigned>(i)));
    }
    LLVMValueRef target = fn_vals_.at(sf.thunk_target_sym);
    LLVMTypeRef tfty = fn_types_.at(sf.thunk_target_sym);
    bool is_void = (sema_.types[sf.ret_type_id].kind == sem_type_kind::unit);
    LLVMValueRef rv = LLVMBuildCall2(builder_, tfty, target,
                                     fargs.empty() ? nullptr : fargs.data(),
                                     static_cast<unsigned>(fargs.size()),
                                     is_void ? "" : "thunk.ret");
    if (is_void) LLVMBuildRetVoid(builder_);
    else LLVMBuildRet(builder_, rv);
    return true;
  }

  auto eit = sema_.fn_expr_info.find(sf.elf_symbol);
  auto sit = sema_.fn_stmt_info.find(sf.elf_symbol);
  cur_einfo_ = (eit != sema_.fn_expr_info.end()) ? &eit->second : nullptr;
  cur_sinfo_ = (sit != sema_.fn_stmt_info.end()) ? &sit->second : nullptr;

  LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "entry");
  LLVMPositionBuilderAtEnd(builder_, entry);

  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  fn_drop_err_slot_ = LLVMBuildAlloca(builder_, i32_ty, "__ta_drop_err");
  LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), fn_drop_err_slot_);

  scopes_.clear();
  scopes_.emplace_back();
  loop_stack_.clear();
  with_alloc_ptrs_.clear();
  cur_ctor_field_flags_.clear();

  const auto &fabi = fn_abis_.at(sf.elf_symbol);
  for (size_t i = 0; i < sf.params.size(); ++i) {
    const auto &p = sf.params[i];
    const auto &pd = fabi.params[i];
    if (pd.mode == abi_slot_desc::mode_t::ignore) {
      LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
      LLVMBuildStore(builder_, LLVMConstNull(llvm_types_[p.type_id]), slot);
      register_owned_local(p.name, slot, p.type_id);
      continue;
    }
    LLVMValueRef arg = LLVMGetParam(cur_llvm_fn_, pd.llvm_arg_idx);
    if (p.is_this) {
      scopes_.back().vars["this"] = {arg, p.type_id, nullptr};
    } else if (pd.mode == abi_slot_desc::mode_t::by_ptr) {
      scopes_.back().vars[p.name] = {arg, p.type_id, nullptr};
    } else if (pd.mode == abi_slot_desc::mode_t::indirect_byval) {
      LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
      LLVMValueRef loaded = LLVMBuildLoad2(builder_, llvm_types_[p.type_id], arg, "byval.ld");
      LLVMBuildStore(builder_, loaded, slot);
      register_owned_local(p.name, slot, p.type_id);
    } else if (pd.mode == abi_slot_desc::mode_t::coerced_single ||
               pd.mode == abi_slot_desc::mode_t::coerced_pair) {
      uint32_t sz = sema_.types[p.type_id].size;
      uint32_t al = sema_.types[p.type_id].align ? sema_.types[p.type_id].align : 1u;
      if (al < 8u) al = 8u;
      LLVMValueRef raw = create_entry_alloca_type(
          LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), p.name + ".raw");
      LLVMSetAlignment(raw, al);
      LLVMBuildStore(builder_, arg, raw);
      if (pd.mode == abi_slot_desc::mode_t::coerced_pair) {
        LLVMValueRef arg1 = LLVMGetParam(cur_llvm_fn_, pd.llvm_arg_idx + 1u);
        LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
        LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "arg.p1");
        LLVMBuildStore(builder_, arg1, p1);
      }
      LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
      LLVMValueRef val = LLVMBuildLoad2(builder_, llvm_types_[p.type_id], raw, "arg.unp");
      LLVMBuildStore(builder_, val, slot);
      register_owned_local(p.name, slot, p.type_id);
    } else {
      LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
      LLVMBuildStore(builder_, arg, slot);
      register_owned_local(p.name, slot, p.type_id);
    }
  }

  // For `ctor`: pre-initialize fields that have `default_expr` top-to-bottom before body
  if (sf.is_ctor) {
    const auto &ct = sema_.types[sf.ctor_class_tid];
    if (sema_.types[sf.ret_type_id].kind == sem_type_kind::error_t) {
      LLVMTypeRef i1_ty = LLVMInt1TypeInContext(ctx_);
      for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
        LLVMValueRef fl = create_entry_alloca_type(i1_ty, "finit." + std::to_string(fi));
        LLVMBuildStore(builder_, LLVMConstInt(i1_ty, 0, 0), fl);
        cur_ctor_field_flags_.push_back(fl);
      }
    }
    auto tls = lookup_local("this");
    for (size_t fi = 0; fi < sf.ctor_field_auto_default.size(); ++fi) {
      if (!sf.ctor_field_auto_default[fi]) continue;
      LLVMValueRef fv = emit_field_default(sf.ctor_class_tid, fi);
      if (!fv) return false;
      LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[sf.ctor_class_tid],
                                              tls.ptr, static_cast<unsigned>(fi), "def.fld");
      LLVMBuildStore(builder_, fv, fptr);
      if (!cur_ctor_field_flags_.empty()) {
        LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), cur_ctor_field_flags_[fi]);
      }
    }
  }

  if (sf.body) {
    for (const auto &s : *sf.body) {
      if (block_terminated()) break;
      if (!emit_stmt(s.get())) return false;
    }
  }

  if (!block_terminated()) {
    emit_scope_drops(0, nullptr, /*is_fn_exit=*/true);
    if (sf.is_test) {
      emit_ret_merging_drop_err(nullptr, sf.ret_type_id);
    } else if (sema_.types[sf.ret_type_id].kind == sem_type_kind::unit) {
      LLVMBuildRetVoid(builder_);
    } else if (sema_.types[sf.ret_type_id].kind == sem_type_kind::error_t) {
      // `: error` functions may fall off the end: that is success (null error)
      emit_ret_merging_drop_err(LLVMConstNull(llvm_types_[sf.ret_type_id]), sf.ret_type_id);
    } else {
      // Sema proves every path of a value-returning function returns; whatever is left here
      // (e.g. the exit of `while true`) is unreachable, and must never yield a zero/null value.
      LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
      LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
      LLVMBuildUnreachable(builder_);
    }
  }
  return true;
}


bool llvm_emitter::emit_block(const std::vector<stmt_ptr> &stmts) {
  scopes_.emplace_back();
  for (const auto &s : stmts) {
    if (block_terminated()) break;
    if (!emit_stmt(s.get())) { scopes_.pop_back(); return false; }
  }
  if (!block_terminated()) {
    emit_scope_drops(scopes_.size() - 1);
  }
  scopes_.pop_back();
  return true;
}


LLVMValueRef llvm_emitter::emit_outer_var_ptr(const std::string &vname, uint32_t &out_tid) {
  auto ls = lookup_local(vname);
  if (ls.ptr) {
    out_tid = ls.tid;
    return ls.ptr;
  }
  if (cur_fn_ && !cur_fn_->owner_class.empty()) {
    auto tls = lookup_local("this");
    const auto &oct = sema_.types[tls.tid];
    for (uint32_t fi = 0; fi < oct.fields.size(); ++fi) {
      if (oct.fields[fi].name == vname) {
        out_tid = oct.fields[fi].type_id;
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tls.tid], tls.ptr, fi, "ocap.f");
        if (oct.fields[fi].is_ref_capture) {
          return LLVMBuildLoad2(builder_, ptr_type(), fptr, "ocap.rp");
        }
        return fptr;
      }
    }
  }
  return nullptr;
}


LLVMValueRef llvm_emitter::emit_lambda_value(uint32_t ctid, const std::vector<lambda_cap_init> &caps) {
  if (caps.empty()) return LLVMConstNull(llvm_types_[ctid]);
  LLVMValueRef agg = LLVMGetUndef(llvm_types_[ctid]);
  for (const auto &cap : caps) {
    LLVMValueRef fv = nullptr;
    if (cap.is_ref) {
      uint32_t otid = 0;
      fv = emit_outer_var_ptr(cap.outer_var, otid);
      if (!fv) { err_ = "failed to resolve ref-captured variable '" + cap.outer_var + "'"; return nullptr; }
    } else if (cap.is_move) {
      auto ls = lookup_local(cap.outer_var);
      if (!ls.ptr) { err_ = "failed to resolve moved capture '" + cap.outer_var + "'"; return nullptr; }
      if (ls.alive_flag) {
        LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 0, 0), ls.alive_flag);
      }
      fv = emit_move_from_ptr(ls.ptr, cap.tid);
    } else if (cap.use_default) {
      fv = emit_default_value(cap.tid);
    } else if (cap.init_expr) {
      fv = emit_expr_coerced(cap.init_expr, cap.tid);
    } else {
      uint32_t otid = 0;
      LLVMValueRef optr = emit_outer_var_ptr(cap.outer_var, otid);
      if (!optr) { err_ = "failed to resolve captured variable '" + cap.outer_var + "'"; return nullptr; }
      fv = emit_load_or_copy(optr, cap.tid);
    }
    if (!fv) return nullptr;
    agg = LLVMBuildInsertValue(builder_, agg, fv, cap.field_idx, "lam.ins");
  }
  return agg;
}


LLVMValueRef llvm_emitter::emit_lvalue_ptr(const expr *e, uint32_t &out_tid) {
  if (e->kind == expr_kind::this_expr) {
    auto ls = lookup_local("this");
    out_tid = ls.tid;
    return ls.ptr;
  }
  if (e->kind == expr_kind::ident) {
    auto ei = cur_einfo_->at(e);
    if (ei.is_module_const) {
      out_tid = ei.type_id;
      return module_const_vals_.at(ei.resolved_symbol);
    }
    if (ei.is_static_var) {
      out_tid = ei.type_id;
      return static_var_vals_.at(ei.resolved_symbol);
    }
    if (ei.is_global_functor) {
      out_tid = ei.type_id;
      return global_functor_vals_.at(ei.resolved_symbol);
    }
    if (ei.resolved_symbol == "__implicit_this_field") {
      auto tls = lookup_local("this");
      LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tls.tid], tls.ptr, ei.field_index, "this_fld");
      if (ei.is_ref_capture_field) {
        out_tid = ei.type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), fptr, "rcap.ptr");
      }
      if (sema_.types[ei.type_id].kind == sem_type_kind::ref_t) {
        out_tid = sema_.types[ei.type_id].elem_type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), fptr, "this_ref.p");
      }
      out_tid = ei.type_id;
      return fptr;
    }
    auto ls = lookup_local(e->text);
    if (ls.ptr && sema_.types[ls.tid].kind == sem_type_kind::ref_t) {
      out_tid = sema_.types[ls.tid].elem_type_id;
      return LLVMBuildLoad2(builder_, ptr_type(), ls.ptr, "ref.deref");
    }
    out_tid = ls.tid;
    return ls.ptr;
  }
  if (e->kind == expr_kind::field) {
    auto ei = cur_einfo_->at(e);
    if (ei.is_union_field) {
      uint32_t btid = 0;
      LLVMValueRef uptr = emit_lvalue_ptr(e->lhs.get(), btid);
      if (!uptr) return nullptr;
      out_tid = ei.type_id;
      return uptr;
    }
    if (ei.is_runtime_field) {
      LLVMValueRef dptr = nullptr, wptr = nullptr;
      if (!emit_runtime_data_and_wit(e->lhs.get(), dptr, wptr)) return nullptr;
      LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
      LLVMValueRef off_pos = LLVMConstInt(i64_ty, 32u + 8u * ei.field_index, 0);
      LLVMValueRef off_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &off_pos, 1, "rf.off.p");
      LLVMValueRef byte_off = LLVMBuildLoad2(builder_, i64_ty, off_slot, "rf.off");
      out_tid = ei.type_id;
      LLVMValueRef rptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), dptr, &byte_off, 1, "rf.ptr");
      if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
        out_tid = sema_.types[out_tid].elem_type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), rptr, "rf.ref");
      }
      return rptr;
    }
    if (ei.is_smart_deref) {
      LLVMValueRef pptr = emit_smart_payload_ptr(e->lhs.get());
      if (!pptr) return nullptr;
      out_tid = ei.type_id;
      LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[ei.target_elem_tid], pptr, ei.field_index, "sp.fld");
      if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
        out_tid = sema_.types[out_tid].elem_type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), fptr, "sp.ref");
      }
      return fptr;
    }
    uint32_t base_tid = 0;
    LLVMValueRef base_ptr = emit_lvalue_ptr(e->lhs.get(), base_tid);
    if (!base_ptr) return nullptr;
    out_tid = ei.type_id;
    LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[base_tid], base_ptr, ei.field_index, "fld");
    if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
      out_tid = sema_.types[out_tid].elem_type_id;
      return LLVMBuildLoad2(builder_, ptr_type(), fptr, "fld.ref");
    }
    return fptr;
  }
  if (e->kind == expr_kind::index) {
    const auto &ei = cur_einfo_->at(e);
    if (ei.is_op_overload) {
      if (sema_.types[ei.type_id].kind == sem_type_kind::ref_t) {
        LLVMValueRef p = emit_expr(e);
        if (!p) return nullptr;
        out_tid = sema_.types[ei.type_id].elem_type_id;
        return p;
      }
      return nullptr;
    }
    if (ei.is_tuple_const_index) {
      uint32_t btid = 0;
      LLVMValueRef base_ptr = emit_lvalue_ptr(e->lhs.get(), btid);
      if (!base_ptr) return nullptr;
      out_tid = ei.type_id;
      LLVMValueRef tptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], base_ptr, ei.field_index, "tup.idx");
      if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
        out_tid = sema_.types[out_tid].elem_type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), tptr, "tup.ref");
      }
      return tptr;
    }
    uint32_t src_tid = cur_einfo_->at(e->lhs.get()).type_id;
    while (sema_.types[src_tid].kind == sem_type_kind::ref_t) {
      src_tid = sema_.types[src_tid].elem_type_id;
    }
    const auto &st = sema_.types[src_tid];
    LLVMValueRef idx_val = emit_expr(e->rhs.get());
    if (!idx_val) return nullptr;
    uint32_t rtid = cur_einfo_->at(e->rhs.get()).type_id;
    idx_val = maybe_deref_ref(idx_val, rtid);

    LLVMValueRef data_ptr = nullptr;
    LLVMValueRef len_val = nullptr;
    if (st.kind == sem_type_kind::view_t) {
      LLVMValueRef vval = emit_expr(e->lhs.get());
      if (!vval) return nullptr;
      uint32_t l_tid = cur_einfo_->at(e->lhs.get()).type_id;
      vval = maybe_deref_ref(vval, l_tid);
      data_ptr = LLVMBuildExtractValue(builder_, vval, 0, "v.ptr");
      len_val  = LLVMBuildExtractValue(builder_, vval, 1, "v.len");
    } else {
      uint32_t btid = 0;
      data_ptr = emit_lvalue_ptr(e->lhs.get(), btid);
      if (!data_ptr) {
        LLVMValueRef oval = emit_expr(e->lhs.get());
        if (!oval) return nullptr;
        data_ptr = create_entry_alloca(src_tid, "tmp_seq");
        LLVMBuildStore(builder_, oval, data_ptr);
      }
      uint64_t n = (st.kind == sem_type_kind::array_t) ? st.array_len : st.fields.size();
      len_val = LLVMConstInt(LLVMInt64TypeInContext(ctx_), n, 0);
    }

    emit_bounds_check(idx_val, len_val);
    out_tid = ei.type_id;
    LLVMValueRef eptr = LLVMBuildGEP2(builder_, llvm_types_[ei.type_id], data_ptr, &idx_val, 1, "el_ptr");
    if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
      out_tid = sema_.types[out_tid].elem_type_id;
      return LLVMBuildLoad2(builder_, ptr_type(), eptr, "el.ref");
    }
    return eptr;
  }
  if (e->kind == expr_kind::call) {
    auto eit = cur_einfo_->find(e);
    if (eit != cur_einfo_->end() && sema_.types[eit->second.type_id].kind == sem_type_kind::ref_t) {
      LLVMValueRef p = emit_expr(e);
      if (!p) return nullptr;
      out_tid = sema_.types[eit->second.type_id].elem_type_id;
      return p;
    }
  }
  return nullptr;
}


bool llvm_emitter::emit_stmt(const stmt *s) {
  switch (s->kind) {
    case stmt_kind::var_decl: {
      const auto &si = cur_sinfo_->at(s);
      if (si.is_ct_only) return true;
      uint32_t tid = si.var_type_id;
      if (si.var_tuple_to_class) {
        uint32_t src_tid = cur_einfo_->at(s->expr1.get()).type_id;
        const auto &ct = sema_.types[tid];
        uint32_t btid = 0;
        LLVMValueRef src_ptr = emit_lvalue_ptr(s->expr1.get(), btid);
        LLVMValueRef src_val = nullptr;
        if (!src_ptr) {
          src_val = emit_expr(s->expr1.get());
          if (!src_val) return false;
        }
        LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
        for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
          LLVMValueRef fv = nullptr;
          uint32_t ti = si.var_tuple_field_map[fi];
          if (ti == UINT32_MAX) {
            fv = emit_field_default(tid, fi);
          } else if (src_ptr) {
            LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[src_tid], src_ptr, ti, "t2c.p");
            fv = emit_load_or_copy(fptr, ct.fields[fi].type_id);
          } else {
            fv = LLVMBuildExtractValue(builder_, src_val, ti, "t2c.e");
          }
          if (!fv) return false;
          agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "t2c.ins");
        }
        LLVMValueRef slot = create_entry_alloca(tid, s->name);
        LLVMBuildStore(builder_, agg, slot);
        register_owned_local(s->name, slot, tid);
        return true;
      }
      LLVMValueRef val = emit_expr_coerced(s->expr1.get(), tid);
      if (!val) return false;
      LLVMValueRef slot = create_entry_alloca(tid, s->name);
      LLVMBuildStore(builder_, val, slot);
      register_owned_local(s->name, slot, tid);
      return true;
    }

    case stmt_kind::tuple_destr: {
      LLVMValueRef tval = emit_expr(s->expr1.get());
      if (!tval) return false;
      const auto &tids = cur_sinfo_->at(s).destr_type_ids;
      for (size_t i = 0; i < s->names.size(); ++i) {
        LLVMValueRef elem = LLVMBuildExtractValue(builder_, tval, static_cast<unsigned>(i), "tup_el");
        if (s->names[i] == "_") {
          if (sema_.types[tids[i]].needs_drop) {
            LLVMValueRef dtmp = create_entry_alloca(tids[i], "destr.disc");
            LLVMBuildStore(builder_, elem, dtmp);
            emit_drop_in_place(dtmp, tids[i], fn_drop_err_slot_);
          }
          continue;
        }
        LLVMValueRef slot = create_entry_alloca(tids[i], s->names[i]);
        LLVMBuildStore(builder_, elem, slot);
        register_owned_local(s->names[i], slot, tids[i]);
      }
      return true;
    }

    case stmt_kind::destructure_assign: {
      // Evaluate RHS completely before writing any LHS slots (so `{a, b} = {b, a}` swaps cleanly!)
      LLVMValueRef tval = emit_expr(s->expr1.get());
      if (!tval) return false;
      const auto &tids = cur_sinfo_->at(s).destr_type_ids;
      for (size_t i = 0; i < s->names.size(); ++i) {
        LLVMValueRef elem = LLVMBuildExtractValue(builder_, tval, static_cast<unsigned>(i), "da_el");
        if (s->names[i] == "_") {
          if (sema_.types[tids[i]].needs_drop) {
            LLVMValueRef dtmp = create_entry_alloca(tids[i], "da.disc");
            LLVMBuildStore(builder_, elem, dtmp);
            emit_drop_in_place(dtmp, tids[i], fn_drop_err_slot_);
          }
          continue;
        }
        auto ls = lookup_local(s->names[i]);
        if (!ls.ptr) { err_ = "unknown local in destructuring assignment: " + s->names[i]; return false; }
        if (sema_.types[ls.tid].kind == sem_type_kind::ref_t) {
          uint32_t etid = sema_.types[ls.tid].elem_type_id;
          LLVMValueRef target_p = LLVMBuildLoad2(builder_, ptr_type(), ls.ptr, "da.refp");
          if (sema_.types[etid].needs_drop) {
            emit_drop_in_place(target_p, etid, fn_drop_err_slot_);
          }
          LLVMBuildStore(builder_, maybe_wrap_variant(elem, tids[i], etid), target_p);
        } else if (ls.alive_flag) {
          emit_drop_checked({ls.ptr, ls.tid, ls.alive_flag});
          LLVMBuildStore(builder_, maybe_wrap_variant(elem, tids[i], ls.tid), ls.ptr);
          LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), ls.alive_flag);
        } else {
          if (sema_.types[ls.tid].needs_drop) {
            emit_drop_in_place(ls.ptr, ls.tid, fn_drop_err_slot_);
          }
          LLVMBuildStore(builder_, maybe_wrap_variant(elem, tids[i], ls.tid), ls.ptr);
        }
      }
      return true;
    }

    case stmt_kind::assign: {
      const stmt_info *asi = nullptr;
      if (cur_sinfo_) {
        auto it = cur_sinfo_->find(s);
        if (it != cur_sinfo_->end()) asi = &it->second;
      }
      if (asi && asi->is_op_assign) {
        uint32_t ltid = 0;
        LLVMValueRef lptr = emit_lvalue_ptr(s->expr1.get(), ltid);
        if (!lptr) { err_ = "failed to emit operator assignment lvalue"; return false; }
        const sem_fn *callee_sem = fn_by_sym_.at(asi->op_assign_sym);
        uint32_t pt = callee_sem->params[1].type_id;
        LLVMValueRef rarg = nullptr;
        std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
        if (asi->op_assign_rhs_by_ptr) {
          uint32_t rltid = 0;
          rarg = emit_lvalue_ptr(s->expr2.get(), rltid);
          if (!rarg || rltid != pt) {
            LLVMValueRef rv = emit_expr_coerced(s->expr2.get(), pt);
            if (!rv) return false;
            rarg = create_entry_alloca(pt, "opas.tmp");
            LLVMBuildStore(builder_, rv, rarg);
            if (sema_.types[pt].needs_drop) temp_drops.push_back({rarg, pt});
          }
        } else {
          rarg = emit_expr_coerced(s->expr2.get(), pt);
          if (!rarg) return false;
        }
        LLVMValueRef cargs[2] = {lptr, rarg};
        LLVMBuildCall2(builder_, fn_types_.at(asi->op_assign_sym), fn_vals_.at(asi->op_assign_sym),
                       cargs, 2, "");
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        return true;
      }
      if (s->assign_op == token_kind::eq && s->expr1->kind == expr_kind::ident) {
        auto ls = lookup_local(s->expr1->text);
        if (ls.ptr && ls.alive_flag && sema_.types[ls.tid].kind != sem_type_kind::ref_t) {
          LLVMValueRef rval = emit_expr_coerced(s->expr2.get(), ls.tid);
          if (!rval) return false;
          emit_drop_checked({ls.ptr, ls.tid, ls.alive_flag});
          LLVMBuildStore(builder_, rval, ls.ptr);
          LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), ls.alive_flag);
          return true;
        }
      }
      uint32_t ltid = 0;
      LLVMValueRef lptr = emit_lvalue_ptr(s->expr1.get(), ltid);
      if (!lptr) { err_ = "failed to emit lvalue address"; return false; }
      LLVMValueRef rval = emit_expr_coerced(s->expr2.get(), ltid);
      if (!rval) return false;
      bool is_first_init = (asi != nullptr && asi->is_ctor_first_init);
      if (s->assign_op != token_kind::eq) {
        LLVMValueRef cur_v = LLVMBuildLoad2(builder_, llvm_types_[ltid], lptr, "lhs_cur");
        sem_type_kind k = sema_.types[ltid].kind;
        if (s->assign_op == token_kind::plus_eq) {
          rval = is_float_type(k) ? LLVMBuildFAdd(builder_, cur_v, rval, "fadd")
                                  : LLVMBuildAdd(builder_, cur_v, rval, "add");
        } else if (s->assign_op == token_kind::minus_eq) {
          rval = is_float_type(k) ? LLVMBuildFSub(builder_, cur_v, rval, "fsub")
                                  : LLVMBuildSub(builder_, cur_v, rval, "sub");
        } else if (s->assign_op == token_kind::star_eq) {
          rval = is_float_type(k) ? LLVMBuildFMul(builder_, cur_v, rval, "fmul")
                                  : LLVMBuildMul(builder_, cur_v, rval, "mul");
        } else if (s->assign_op == token_kind::slash_eq) {
          rval = is_float_type(k) ? LLVMBuildFDiv(builder_, cur_v, rval, "fdiv")
                                  : emit_checked_int_div_rem(cur_v, rval, k, false);
        } else if (s->assign_op == token_kind::percent_eq) {
          rval = emit_checked_int_div_rem(cur_v, rval, k, true);
        } else if (s->assign_op == token_kind::shl_eq) {
          rval = emit_checked_int_shift(cur_v, rval, k, false);
        } else if (s->assign_op == token_kind::shr_eq) {
          rval = emit_checked_int_shift(cur_v, rval, k, true);
        } else if (s->assign_op == token_kind::pipe_eq) {
          rval = LLVMBuildOr(builder_, cur_v, rval, "bor");
        } else if (s->assign_op == token_kind::amp_eq) {
          rval = LLVMBuildAnd(builder_, cur_v, rval, "band");
        } else if (s->assign_op == token_kind::caret_eq) {
          rval = LLVMBuildXor(builder_, cur_v, rval, "bxor");
        }
      } else if (!is_first_init && sema_.types[ltid].needs_drop) {
        emit_drop_in_place(lptr, ltid, fn_drop_err_slot_);
      }
      if (sema_.types[ltid].kind == sem_type_kind::class_t && !sema_.types[ltid].fields.empty()) {
        // Store class fields individually so writing through `ref mut Base` never clobbers
        // Derived fields packed into Base's tail padding!
        auto store_class_fields = [&](auto &self, LLVMValueRef val, LLVMValueRef dst_ptr, uint32_t tid) -> void {
          const auto &ct = sema_.types[tid];
          if (ct.kind == sem_type_kind::class_t && !ct.fields.empty()) {
            for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
              LLVMValueRef fv = LLVMBuildExtractValue(builder_, val, static_cast<unsigned>(fi), "sf.v");
              LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[tid], dst_ptr,
                                                    static_cast<unsigned>(fi), "sf.p");
              self(self, fv, fp, ct.fields[fi].type_id);
            }
          } else {
            LLVMBuildStore(builder_, val, dst_ptr);
          }
        };
        store_class_fields(store_class_fields, rval, lptr, ltid);
      } else {
        LLVMBuildStore(builder_, rval, lptr);
      }
      if (is_first_init && !cur_ctor_field_flags_.empty() &&
          asi->ctor_init_field_idx < cur_ctor_field_flags_.size()) {
        LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0),
                       cur_ctor_field_flags_[asi->ctor_init_field_idx]);
      }
      return true;
    }

    case stmt_kind::expr_stmt: {
      bool is_bare_lval = (s->expr1->kind == expr_kind::ident ||
                           s->expr1->kind == expr_kind::field ||
                           s->expr1->kind == expr_kind::index ||
                           s->expr1->kind == expr_kind::this_expr);
      uint32_t etid = cur_einfo_->at(s->expr1.get()).type_id;
      if (is_bare_lval && sema_.types[etid].needs_drop) {
        // Bare droppable lvalue statement (e.g. `u;`): do NOT copy-load and double-free it!
        return true;
      }
      LLVMValueRef v = emit_expr(s->expr1.get());
      if (!err_.empty()) return false;
      if (v && !is_bare_lval && sema_.types[etid].needs_drop) {
        LLVMValueRef tmp = create_entry_alloca(etid, "disc.tmp");
        LLVMBuildStore(builder_, v, tmp);
        emit_drop_in_place(tmp, etid, fn_drop_err_slot_);
      }
      return true;
    }

    case stmt_kind::return_stmt: {
      if (!s->expr1) {
        emit_scope_drops(0, nullptr, /*is_fn_exit=*/true);
        emit_ret_merging_drop_err(nullptr, cur_fn_->ret_type_id);
      } else {
        LLVMValueRef v = emit_expr_coerced(s->expr1.get(), cur_fn_->ret_type_id);
        if (!v) return false;
        LLVMValueRef err_cond = compute_return_err_cond(v, cur_fn_->ret_type_id);
        emit_scope_drops(0, err_cond, /*is_fn_exit=*/true);
        emit_fallible_ctor_rollback(v);
        emit_ret_merging_drop_err(v, cur_fn_->ret_type_id);
      }
      return true;
    }

    case stmt_kind::if_stmt: {
      const stmt_info *si_ptr = nullptr;
      if (cur_sinfo_) {
        auto sit = cur_sinfo_->find(s);
        if (sit != cur_sinfo_->end()) si_ptr = &sit->second;
      }
      if (s->is_const_if && si_ptr) {
        if (si_ptr->const_if_taken == 1) {
          return emit_block(s->body);
        }
        if (si_ptr->const_if_taken == 2) {
          return s->else_body.empty() ? true : emit_block(s->else_body);
        }
      }
      LLVMValueRef cond = emit_expr(s->expr1.get());
      if (!cond) return false;
      {
        uint32_t ctid = cur_einfo_->at(s->expr1.get()).type_id;
        cond = maybe_deref_ref(cond, ctid);
      }
      LLVMBasicBlockRef then_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.then");
      LLVMBasicBlockRef else_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.else");
      LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.end");
      LLVMBuildCondBr(builder_, cond, then_bb, s->else_body.empty() ? end_bb : else_bb);

      // Save original variant variable slot (including alive_flag!) before entering narrowed scopes
      local_slot orig_ls{};
      if (si_ptr && !si_ptr->narrow_var.empty()) {
        orig_ls = lookup_local(si_ptr->narrow_var);
      }

      LLVMPositionBuilderAtEnd(builder_, then_bb);
      if (si_ptr && !si_ptr->narrow_var.empty() && orig_ls.ptr) {
        scopes_.emplace_back();
        if (sema_.types[si_ptr->narrow_then_tid].kind != sem_type_kind::unit) {
          LLVMValueRef pptr = emit_variant_payload_ptr(orig_ls.ptr, si_ptr->narrow_src_tid);
          scopes_.back().vars[si_ptr->narrow_var] = {pptr, si_ptr->narrow_then_tid, orig_ls.alive_flag};
        }
        for (const auto &bs : s->body) {
          if (block_terminated()) break;
          if (!emit_stmt(bs.get())) { scopes_.pop_back(); return false; }
        }
        if (!block_terminated()) emit_scope_drops(scopes_.size() - 1);
        scopes_.pop_back();
      } else {
        if (!emit_block(s->body)) return false;
      }
      if (!block_terminated()) LLVMBuildBr(builder_, end_bb);

      if (!s->else_body.empty()) {
        LLVMPositionBuilderAtEnd(builder_, else_bb);
        if (si_ptr && si_ptr->has_else_narrow && !si_ptr->narrow_var.empty() && orig_ls.ptr) {
          scopes_.emplace_back();
          if (sema_.types[si_ptr->narrow_else_tid].kind != sem_type_kind::unit) {
            LLVMValueRef pptr = emit_variant_payload_ptr(orig_ls.ptr, si_ptr->narrow_src_tid);
            scopes_.back().vars[si_ptr->narrow_var] = {pptr, si_ptr->narrow_else_tid, orig_ls.alive_flag};
          }
          for (const auto &bs : s->else_body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) { scopes_.pop_back(); return false; }
          }
          if (!block_terminated()) emit_scope_drops(scopes_.size() - 1);
          scopes_.pop_back();
        } else {
          if (!emit_block(s->else_body)) return false;
        }
        if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
      } else {
        LLVMDeleteBasicBlock(else_bb);
      }

      LLVMPositionBuilderAtEnd(builder_, end_bb);
      return true;
    }

    case stmt_kind::match_stmt: {
      const auto &si = cur_sinfo_->at(s);
      if (si.is_error_match) {
        LLVMValueRef ev = emit_expr(s->expr1.get());
        if (!ev) return false;
        LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
        LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errm.end");
        int else_idx = -1;
        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          if (si.match_arms[i].is_else) else_idx = static_cast<int>(i);
        }
        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          if (si.match_arms[i].is_else) continue;
          LLVMValueRef g = err_globals_.at(si.match_arms[i].error_sym);
          LLVMValueRef target_id = LLVMBuildLoad2(builder_, i32_ty, g, "errm.id");
          LLVMValueRef cmp = LLVMBuildICmp(builder_, LLVMIntEQ, ev, target_id, "errm.eq");
          LLVMBasicBlockRef hit_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errm.hit");
          LLVMBasicBlockRef next_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errm.next");
          LLVMBuildCondBr(builder_, cmp, hit_bb, next_bb);
          LLVMPositionBuilderAtEnd(builder_, hit_bb);
          if (!emit_block(s->match_arms[i].body)) return false;
          if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
          LLVMPositionBuilderAtEnd(builder_, next_bb);
        }
        if (else_idx >= 0) {
          if (!emit_block(s->match_arms[static_cast<size_t>(else_idx)].body)) return false;
        }
        if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }
      if (si.is_enum_match || si.is_int_match) {
        uint32_t etid = si.match_src_tid;
        LLVMValueRef ev = emit_expr(s->expr1.get());
        if (!ev) return false;
        LLVMTypeRef ety = llvm_types_[etid];
        bool is_sgn = si.is_enum_match
                          ? is_signed_int(sema_.types[sema_.types[etid].underlying_tid].kind)
                          : is_signed_int(sema_.types[etid].kind);
        LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "em.end");
        std::vector<LLVMBasicBlockRef> arm_bbs;
        LLVMBasicBlockRef default_bb = nullptr;
        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          LLVMBasicBlockRef bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "em.arm");
          arm_bbs.push_back(bb);
          if (si.match_arms[i].is_else) default_bb = bb;
        }
        LLVMBasicBlockRef unreach_bb = nullptr;
        if (!default_bb) {
          if (si.is_enum_match) {
            unreach_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "em.unreach");
            default_bb = unreach_bb;
          } else {
            default_bb = end_bb;
          }
        }
        LLVMValueRef sw = LLVMBuildSwitch(builder_, ev, default_bb,
                                          static_cast<unsigned>(s->match_arms.size()));
        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          if (!si.match_arms[i].is_else) {
            LLVMAddCase(sw, LLVMConstInt(ety, static_cast<unsigned long long>(si.match_arms[i].enum_val),
                                         is_sgn ? 1 : 0),
                        arm_bbs[i]);
          }
        }
        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          LLVMPositionBuilderAtEnd(builder_, arm_bbs[i]);
          if (!emit_block(s->match_arms[i].body)) return false;
          if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
        }
        if (unreach_bb) {
          LLVMPositionBuilderAtEnd(builder_, unreach_bb);
          LLVMBuildUnreachable(builder_);
        }
        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }
      uint32_t vtid = si.match_src_tid;
      local_slot orig_ls{};
      bool owns_temp = false;
      if (!si.match_var.empty()) {
        orig_ls = lookup_local(si.match_var);
      }
      if (!orig_ls.ptr) {
        LLVMValueRef vval = emit_expr(s->expr1.get());
        if (!vval) return false;
        orig_ls.ptr = create_entry_alloca(vtid, "match.tmp");
        orig_ls.tid = vtid;
        LLVMBuildStore(builder_, vval, orig_ls.ptr);
        if (sema_.types[vtid].needs_drop) {
          owns_temp = true;
          scopes_.emplace_back();
          LLVMValueRef alive = create_entry_alloca_type(LLVMInt1TypeInContext(ctx_), "match.alive");
          LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), alive);
          orig_ls.alive_flag = alive;
          cleanup_item ci;
          ci.kind = cleanup_item::kind_t::drop;
          ci.drop = {orig_ls.ptr, vtid, alive};
          scopes_.back().cleanups.push_back(ci);
        }
      }
      LLVMValueRef vptr = orig_ls.ptr;
      LLVMValueRef tag = emit_variant_read_tag(vptr, vtid);

      LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "match.end");
      std::vector<LLVMBasicBlockRef> arm_bbs;
      LLVMBasicBlockRef default_bb = nullptr;
      for (size_t i = 0; i < s->match_arms.size(); ++i) {
        LLVMBasicBlockRef bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "match.arm");
        arm_bbs.push_back(bb);
        if (si.match_arms[i].is_else) default_bb = bb;
      }
      LLVMBasicBlockRef unreach_bb = nullptr;
      if (!default_bb) {
        unreach_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "match.unreach");
        default_bb = unreach_bb;
      }

      LLVMValueRef sw = LLVMBuildSwitch(builder_, tag, default_bb,
                                        static_cast<unsigned>(s->match_arms.size()));
      LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
      for (size_t i = 0; i < s->match_arms.size(); ++i) {
        if (!si.match_arms[i].is_else) {
          LLVMAddCase(sw, LLVMConstInt(i32_ty, si.match_arms[i].alt_index, 0), arm_bbs[i]);
        }
      }

      for (size_t i = 0; i < s->match_arms.size(); ++i) {
        LLVMPositionBuilderAtEnd(builder_, arm_bbs[i]);
        const auto &ai = si.match_arms[i];
        if (!ai.is_else && !si.match_var.empty()) {
          scopes_.emplace_back();
          if (sema_.types[ai.arm_tid].kind != sem_type_kind::unit) {
            LLVMValueRef pptr = emit_variant_payload_ptr(vptr, vtid);
            scopes_.back().vars[si.match_var] = {pptr, ai.arm_tid, orig_ls.alive_flag};
          }
          for (const auto &bs : s->match_arms[i].body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) {
              scopes_.pop_back();
              if (owns_temp) scopes_.pop_back();
              return false;
            }
          }
          if (!block_terminated()) emit_scope_drops(scopes_.size() - 1);
          scopes_.pop_back();
        } else {
          if (!emit_block(s->match_arms[i].body)) {
            if (owns_temp) scopes_.pop_back();
            return false;
          }
        }
        if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
      }

      if (unreach_bb) {
        LLVMPositionBuilderAtEnd(builder_, unreach_bb);
        LLVMBuildUnreachable(builder_);
      }
      LLVMPositionBuilderAtEnd(builder_, end_bb);
      if (owns_temp) {
        emit_scope_drops(scopes_.size() - 1);
        scopes_.pop_back();
      }
      return true;
    }

    case stmt_kind::while_stmt: {
      LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "while.cond");
      LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "while.body");
      LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "while.end");

      LLVMBuildBr(builder_, cond_bb);
      LLVMPositionBuilderAtEnd(builder_, cond_bb);
      LLVMValueRef cond = emit_expr(s->expr1.get());
      if (!cond) return false;
      {
        uint32_t ctid = cur_einfo_->at(s->expr1.get()).type_id;
        cond = maybe_deref_ref(cond, ctid);
      }
      LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

      LLVMPositionBuilderAtEnd(builder_, body_bb);
      loop_stack_.push_back({cond_bb, end_bb, scopes_.size()});
      bool ok_b = emit_block(s->body);
      loop_stack_.pop_back();
      if (!ok_b) return false;
      if (!block_terminated()) LLVMBuildBr(builder_, cond_bb);

      LLVMPositionBuilderAtEnd(builder_, end_bb);
      return true;
    }

    case stmt_kind::for_range: {
      uint32_t it_tid = cur_sinfo_->at(s).var_type_id;
      LLVMTypeRef ity = llvm_types_[it_tid];
      LLVMValueRef start_v = emit_expr(s->expr1.get());
      LLVMValueRef end_v = emit_expr(s->expr2.get());
      if (!start_v || !end_v) return false;

      LLVMValueRef iv_slot = create_entry_alloca(it_tid, s->name + ".idx");
      LLVMValueRef user_slot = s->is_mut ? create_entry_alloca(it_tid, s->name) : iv_slot;
      LLVMBuildStore(builder_, start_v, iv_slot);

      bool is_signed = is_signed_int(sema_.types[it_tid].kind);
      LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.body");
      LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.step");
      LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.end");

      if (s->range_inclusive) {
        LLVMValueRef init_ok = LLVMBuildICmp(builder_, is_signed ? LLVMIntSLE : LLVMIntULE,
                                             start_v, end_v, "for.init.cmp");
        LLVMBuildCondBr(builder_, init_ok, body_bb, end_bb);

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        LLVMValueRef cur_i = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i");
        if (s->is_mut) {
          LLVMBuildStore(builder_, cur_i, user_slot);
        }
        size_t outer_depth = scopes_.size();
        scopes_.emplace_back();
        scopes_.back().vars[s->name] = {user_slot, it_tid, nullptr};
        loop_stack_.push_back({step_bb, end_bb, outer_depth});
        bool ok_b = true;
        for (const auto &bs : s->body) {
          if (block_terminated()) break;
          if (!emit_stmt(bs.get())) { ok_b = false; break; }
        }
        loop_stack_.pop_back();
        if (ok_b && !block_terminated()) emit_scope_drops(outer_depth);
        scopes_.pop_back();
        if (!ok_b) return false;
        if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

        LLVMBasicBlockRef inc_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.inc");
        LLVMPositionBuilderAtEnd(builder_, step_bb);
        LLVMValueRef cur_s = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i2");
        LLVMValueRef at_end = LLVMBuildICmp(builder_, LLVMIntEQ, cur_s, end_v, "for.atend");
        LLVMBuildCondBr(builder_, at_end, end_bb, inc_bb);

        LLVMPositionBuilderAtEnd(builder_, inc_bb);
        LLVMValueRef next_i = LLVMBuildAdd(builder_, cur_s, LLVMConstInt(ity, 1, 0), "for.next");
        LLVMBuildStore(builder_, next_i, iv_slot);
        LLVMBuildBr(builder_, body_bb);
      } else {
        LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.cond");
        LLVMBuildBr(builder_, cond_bb);
        LLVMPositionBuilderAtEnd(builder_, cond_bb);
        LLVMValueRef cur_i = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i");
        LLVMValueRef cond = LLVMBuildICmp(builder_, is_signed ? LLVMIntSLT : LLVMIntULT,
                                          cur_i, end_v, "for.cmp");
        LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        if (s->is_mut) {
          LLVMBuildStore(builder_, cur_i, user_slot);
        }
        size_t outer_depth = scopes_.size();
        scopes_.emplace_back();
        scopes_.back().vars[s->name] = {user_slot, it_tid, nullptr};
        loop_stack_.push_back({step_bb, end_bb, outer_depth});
        bool ok_b = true;
        for (const auto &bs : s->body) {
          if (block_terminated()) break;
          if (!emit_stmt(bs.get())) { ok_b = false; break; }
        }
        loop_stack_.pop_back();
        if (ok_b && !block_terminated()) emit_scope_drops(outer_depth);
        scopes_.pop_back();
        if (!ok_b) return false;
        if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

        LLVMPositionBuilderAtEnd(builder_, step_bb);
        LLVMValueRef cur_s = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i2");
        LLVMValueRef next_i = LLVMBuildAdd(builder_, cur_s, LLVMConstInt(ity, 1, 0), "for.next");
        LLVMBuildStore(builder_, next_i, iv_slot);
        LLVMBuildBr(builder_, cond_bb);
      }

      LLVMPositionBuilderAtEnd(builder_, end_bb);
      return true;
    }

    case stmt_kind::for_each: {
      const auto &si = cur_sinfo_->at(s);
      if (s->is_const_for) {
        LLVMValueRef tup_val = nullptr;
        LLVMValueRef tup_ptr = nullptr;
        if (!si.is_const_for_type_tuple) {
          if (s->is_mut) {
            uint32_t ltid = 0;
            tup_ptr = emit_lvalue_ptr(s->expr1.get(), ltid);
            if (!tup_ptr) return false;
          } else {
            tup_val = emit_expr(s->expr1.get());
            if (!tup_val) return false;
          }
        }
        const auto *saved_e = cur_einfo_;
        const auto *saved_s = cur_sinfo_;
        for (const auto &it : si.const_for_iters) {
          auto eit = sema_.fn_expr_info.find(it.sub_key);
          auto sit = sema_.fn_stmt_info.find(it.sub_key);
          cur_einfo_ = (eit != sema_.fn_expr_info.end()) ? &eit->second : nullptr;
          cur_sinfo_ = (sit != sema_.fn_stmt_info.end()) ? &sit->second : nullptr;

          scopes_.emplace_back();
          if (!it.is_type_iter) {
            if (s->is_mut) {
              LLVMValueRef eptr = LLVMBuildStructGEP2(builder_, llvm_types_[si.iter_src_tid],
                                                      tup_ptr, it.field_idx, "fc.mp");
              scopes_.back().vars[s->name] = {eptr, it.elem_tid, nullptr};
            } else {
              LLVMValueRef ev = LLVMBuildExtractValue(builder_, tup_val, it.field_idx, "fc.el");
              LLVMValueRef slot = create_entry_alloca(it.elem_tid, s->name);
              LLVMBuildStore(builder_, ev, slot);
              scopes_.back().vars[s->name] = {slot, it.elem_tid, nullptr};
            }
          }
          bool ok_b = true;
          for (const auto &bs : s->body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) { ok_b = false; break; }
          }
          if (ok_b && !block_terminated()) emit_scope_drops(scopes_.size() - 1);
          scopes_.pop_back();
          if (!ok_b) {
            cur_einfo_ = saved_e;
            cur_sinfo_ = saved_s;
            return false;
          }
        }
        cur_einfo_ = saved_e;
        cur_sinfo_ = saved_s;
        return true;
      }
      // Zero-cost stack iterator protocol loop (`iter()` / `iter_mut()` + `next()`)
      if (si.is_iter_for) {
        scopes_.emplace_back();
        size_t iter_scope_depth = scopes_.size() - 1;
        uint32_t btid = 0;
        LLVMValueRef recv_ptr = emit_lvalue_ptr(s->expr1.get(), btid);
        if (!recv_ptr) {
          LLVMValueRef oval = emit_expr(s->expr1.get());
          if (!oval) { scopes_.pop_back(); return false; }
          uint32_t stid = cur_einfo_->at(s->expr1.get()).type_id;
          recv_ptr = create_entry_alloca(stid, "for.src");
          LLVMBuildStore(builder_, oval, recv_ptr);
          register_owned_local("__for_src_tmp", recv_ptr, stid);
        }
        LLVMValueRef it_val = LLVMBuildCall2(builder_, fn_types_.at(si.iter_init_sym),
                                             fn_vals_.at(si.iter_init_sym), &recv_ptr, 1, "for.it.v");
        LLVMValueRef it_slot = create_entry_alloca(si.iter_state_tid, "for.it");
        LLVMBuildStore(builder_, it_val, it_slot);
        register_owned_local("__for_it_state", it_slot, si.iter_state_tid);

        LLVMValueRef res_slot = create_entry_alloca(si.iter_res_tid, "for.res");
        LLVMBasicBlockRef hdr_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fi.hdr");
        LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fi.body");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fi.end");

        LLVMBuildBr(builder_, hdr_bb);
        LLVMPositionBuilderAtEnd(builder_, hdr_bb);
        LLVMValueRef nxt_raw = LLVMBuildCall2(builder_, fn_types_.at(si.iter_next_sym),
                                              fn_vals_.at(si.iter_next_sym), &it_slot, 1, "fi.nxt");
        LLVMValueRef nxt = uncoerce_abi_ret(nxt_raw, si.iter_res_tid, fn_abis_.at(si.iter_next_sym).ret);
        LLVMBuildStore(builder_, nxt, res_slot);
        LLVMValueRef tag = emit_variant_read_tag(res_slot, si.iter_res_tid);
        LLVMValueRef has_elem = LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                                              LLVMConstInt(LLVMInt32TypeInContext(ctx_), si.iter_elem_alt, 0),
                                              "fi.has");
        LLVMBuildCondBr(builder_, has_elem, body_bb, end_bb);

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        LLVMValueRef eval = emit_variant_extract_payload(res_slot, si.iter_res_tid, si.iter_elem_tid);
        LLVMValueRef el_slot = create_entry_alloca(si.iter_elem_tid, s->name);
        LLVMBuildStore(builder_, eval, el_slot);

        size_t body_depth = scopes_.size();
        scopes_.emplace_back();
        register_owned_local(s->name, el_slot, si.iter_elem_tid);
        loop_stack_.push_back({hdr_bb, end_bb, body_depth});
        bool ok_b = true;
        for (const auto &bs : s->body) {
          if (block_terminated()) break;
          if (!emit_stmt(bs.get())) { ok_b = false; break; }
        }
        loop_stack_.pop_back();
        if (ok_b && !block_terminated()) {
          emit_scope_drops(body_depth);
          LLVMBuildBr(builder_, hdr_bb);
        }
        scopes_.pop_back();
        if (!ok_b) { scopes_.pop_back(); return false; }

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        emit_scope_drops(iter_scope_depth);
        scopes_.pop_back();
        return true;
      }
      uint32_t eff_src_tid = si.iter_src_tid;
      while (sema_.types[eff_src_tid].kind == sem_type_kind::ref_t) {
        eff_src_tid = sema_.types[eff_src_tid].elem_type_id;
      }
      const auto &st = sema_.types[eff_src_tid];
      LLVMValueRef data_ptr = nullptr;
      LLVMValueRef len_val = nullptr;
      if (st.kind == sem_type_kind::view_t) {
        LLVMValueRef vval = emit_expr(s->expr1.get());
        if (!vval) return false;
        uint32_t vtid = si.iter_src_tid;
        vval = maybe_deref_ref(vval, vtid);
        data_ptr = LLVMBuildExtractValue(builder_, vval, 0, "fe.ptr");
        len_val  = LLVMBuildExtractValue(builder_, vval, 1, "fe.len");
      } else {
        uint32_t btid = 0;
        data_ptr = emit_lvalue_ptr(s->expr1.get(), btid);
        if (!data_ptr) {
          LLVMValueRef oval = emit_expr(s->expr1.get());
          if (!oval) return false;
          data_ptr = create_entry_alloca(eff_src_tid, "fe.seq");
          LLVMBuildStore(builder_, oval, data_ptr);
        }
        uint64_t n = (st.kind == sem_type_kind::array_t) ? st.array_len : st.fields.size();
        len_val = LLVMConstInt(LLVMInt64TypeInContext(ctx_), n, 0);
      }

      LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
      LLVMValueRef idx_slot = create_entry_alloca(12 /* usize */, "fe.idx");
      LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
      LLVMValueRef el_slot = create_entry_alloca(si.iter_elem_tid, s->name);

      LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.cond");
      LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.body");
      LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.step");
      LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.end");

      LLVMBuildBr(builder_, cond_bb);
      LLVMPositionBuilderAtEnd(builder_, cond_bb);
      LLVMValueRef cur_i = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "fe.i");
      LLVMValueRef cond = LLVMBuildICmp(builder_, LLVMIntULT, cur_i, len_val, "fe.cmp");
      LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

      LLVMPositionBuilderAtEnd(builder_, body_bb);
      LLVMValueRef eptr = LLVMBuildGEP2(builder_, llvm_types_[si.iter_elem_tid], data_ptr, &cur_i, 1, "fe.ep");
      size_t outer_depth = scopes_.size();
      scopes_.emplace_back();
      if (s->is_mut) {
        scopes_.back().vars[s->name] = {eptr, si.iter_elem_tid, nullptr};
      } else {
        LLVMValueRef eval = LLVMBuildLoad2(builder_, llvm_types_[si.iter_elem_tid], eptr, "fe.ev");
        LLVMBuildStore(builder_, eval, el_slot);
        scopes_.back().vars[s->name] = {el_slot, si.iter_elem_tid, nullptr};
      }
      loop_stack_.push_back({step_bb, end_bb, outer_depth});
      bool ok_b = true;
      for (const auto &bs : s->body) {
        if (block_terminated()) break;
        if (!emit_stmt(bs.get())) { ok_b = false; break; }
      }
      loop_stack_.pop_back();
      if (ok_b && !block_terminated()) emit_scope_drops(outer_depth);
      scopes_.pop_back();
      if (!ok_b) return false;
      if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

      LLVMPositionBuilderAtEnd(builder_, step_bb);
      LLVMValueRef cur_s = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "fe.i2");
      LLVMValueRef next_i = LLVMBuildAdd(builder_, cur_s, LLVMConstInt(i64_ty, 1, 0), "fe.next");
      LLVMBuildStore(builder_, next_i, idx_slot);
      LLVMBuildBr(builder_, cond_bb);

      LLVMPositionBuilderAtEnd(builder_, end_bb);
      return true;
    }

    case stmt_kind::local_fn: {
      const auto &si = cur_sinfo_->at(s);
      LLVMValueRef v = emit_lambda_value(si.var_type_id, si.local_fn_caps);
      if (!v) return false;
      LLVMValueRef slot = create_entry_alloca(si.var_type_id, s->name);
      LLVMBuildStore(builder_, v, slot);
      register_owned_local(s->name, slot, si.var_type_id);
      return true;
    }

    case stmt_kind::for_c: {
      size_t init_depth = scopes_.size();
      scopes_.emplace_back();
      if (s->init_stmt && !emit_stmt(s->init_stmt.get())) {
        scopes_.pop_back();
        return false;
      }
      LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.cond");
      LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.body");
      LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.step");
      LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.end");

      LLVMBuildBr(builder_, cond_bb);
      LLVMPositionBuilderAtEnd(builder_, cond_bb);
      if (s->expr1) {
        LLVMValueRef cond = emit_expr(s->expr1.get());
        if (!cond) { scopes_.pop_back(); return false; }
        uint32_t ctid = cur_einfo_->at(s->expr1.get()).type_id;
        cond = maybe_deref_ref(cond, ctid);
        LLVMBuildCondBr(builder_, cond, body_bb, end_bb);
      } else {
        LLVMBuildBr(builder_, body_bb);
      }

      LLVMPositionBuilderAtEnd(builder_, body_bb);
      size_t body_outer_depth = scopes_.size();
      loop_stack_.push_back({step_bb, end_bb, body_outer_depth});
      bool ok_b = emit_block(s->body);
      loop_stack_.pop_back();
      if (!ok_b) { scopes_.pop_back(); return false; }
      if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

      LLVMPositionBuilderAtEnd(builder_, step_bb);
      if (s->step_stmt && !emit_stmt(s->step_stmt.get())) {
        scopes_.pop_back();
        return false;
      }
      if (!block_terminated()) LLVMBuildBr(builder_, cond_bb);

      LLVMPositionBuilderAtEnd(builder_, end_bb);
      emit_scope_drops(init_depth);
      scopes_.pop_back();
      return true;
    }

    case stmt_kind::defer_stmt: {
      cleanup_item ci;
      ci.kind = s->is_errdefer ? cleanup_item::kind_t::errdefer : cleanup_item::kind_t::defer;
      ci.defer_stmt = s;
      scopes_.back().cleanups.push_back(ci);
      return true;
    }

    case stmt_kind::unsafe_block:
      return emit_block(s->body);

    case stmt_kind::static_decl:
      return true;

    case stmt_kind::do_block:
      return emit_block(s->body);

    case stmt_kind::with_stmt: {
      uint32_t atid = 0;
      LLVMValueRef aptr = emit_lvalue_ptr(s->expr1.get(), atid);
      if (!aptr) { err_ = "failed to get address of allocator in 'with'"; return false; }
      with_alloc_ptrs_.push_back(aptr);
      bool ok_b = emit_block(s->body);
      with_alloc_ptrs_.pop_back();
      return ok_b;
    }

    case stmt_kind::break_stmt:
      emit_scope_drops(loop_stack_.back().scope_depth);
      LLVMBuildBr(builder_, loop_stack_.back().break_bb);
      return true;

    case stmt_kind::continue_stmt:
      emit_scope_drops(loop_stack_.back().scope_depth);
      LLVMBuildBr(builder_, loop_stack_.back().cont_bb);
      return true;
  }
  return true;
}


} // namespace ta_comp
