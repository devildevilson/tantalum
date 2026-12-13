// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// MIR -> LLVM. Every local gets an entry-block slot (mem2reg turns them into SSA values), every
// basic block an LLVM block. Types, ABI, function declarations and traps are shared with the
// syntax-tree code generator.

#include "../codegen_internal.hpp"
#include "mir.hpp"

namespace ta_comp {

bool llvm_emitter::emit_mir_body(const sem_fn &sf, const mir::body &b) {
  using namespace mir;

  cur_fn_ = &sf;
  cur_llvm_fn_ = fn_vals_.at(sf.elf_symbol);

  // A local class has the access rights of this member function.
  struct gen {
    llvm_emitter &em;
    const sem_fn &sf;
    const body &b;
    std::vector<LLVMValueRef> slots;
    std::vector<LLVMBasicBlockRef> bbs;
    // Locals whose address is taken somewhere in the body (a borrow, a view, an argument): a call
    // never writes its result straight into them, since the callee might see them through it.
    std::vector<bool> addr_taken;
    bool sret_return = false; // `_0` is the caller's slot passed as a hidden pointer

    bool fail(const std::string &msg) {
      em.err_ = "MIR backend: " + sf.source_name + ": " + msg;
      return false;
    }

    const sem_type &type(uint32_t tid) const { return em.sema_.types[tid]; }
    bool is_void(uint32_t tid) const { return type(tid).kind == sem_type_kind::unit; }

    // Integer-like kind: enum / flags as their underlying type, characters as unsigned.
    sem_type_kind value_kind(uint32_t tid) const {
      sem_type_kind k = type(tid).kind;
      if (k == sem_type_kind::enum_t || k == sem_type_kind::flags_t) k = type(type(tid).underlying_tid).kind;
      if (k == sem_type_kind::c8) return sem_type_kind::u8;
      if (k == sem_type_kind::c16) return sem_type_kind::u16;
      if (k == sem_type_kind::c32) return sem_type_kind::u32;
      return k;
    }

    LLVMBuilderRef bld() const { return em.builder_; }
    LLVMTypeRef lty(uint32_t tid) const { return em.llvm_types_[tid]; }
    LLVMTypeRef i1() const { return LLVMInt1TypeInContext(em.ctx_); }

    // ---------------------------------------------------------------------
    // Places and operands

    LLVMValueRef place_ptr(const place &p) {
      LLVMValueRef ptr = nullptr;
      uint32_t tid = 0;
      switch (p.base) {
        case base_kind::local:
          ptr = slots[p.index];
          tid = b.locals[p.index].type_id;
          break;
        case base_kind::static_var:
          ptr = em.static_var_vals_.at(em.sema_.static_vars[p.index].global_sym);
          tid = em.sema_.static_vars[p.index].type_id;
          break;
        case base_kind::module_const:
          ptr = em.module_const_vals_.at(em.sema_.module_consts[p.index].global_sym);
          tid = em.sema_.module_consts[p.index].type_id;
          break;
        case base_kind::global_functor:
          ptr = em.global_functor_vals_.at(em.sema_.global_functors[p.index].global_sym);
          tid = em.sema_.global_functors[p.index].class_tid;
          break;
      }
      LLVMBuilderRef B = bld();
      for (const auto &pe : p.proj) {
        switch (pe.kind) {
          case proj_kind::field:
            ptr = LLVMBuildStructGEP2(B, lty(tid), ptr, pe.a, "");
            // A lambda's reference capture holds the address of the captured place.
            if (type(tid).kind == sem_type_kind::class_t && type(tid).fields[pe.a].is_ref_capture) {
              ptr = LLVMBuildLoad2(B, em.ptr_type(), ptr, "");
            }
            break;
          case proj_kind::deref:
            // `ref T` is a pointer, `unique T` starts with the payload pointer, `shared T`
            // points to its control block with the payload at a fixed offset.
            ptr = LLVMBuildLoad2(B, em.ptr_type(), ptr, "");
            if (type(tid).kind == sem_type_kind::shared_t) {
              LLVMValueRef off = LLVMConstInt(LLVMInt64TypeInContext(em.ctx_), type(tid).shared_payload_off, 0);
              ptr = LLVMBuildGEP2(B, LLVMInt8TypeInContext(em.ctx_), ptr, &off, 1, "");
            }
            break;
          case proj_kind::downcast:
            ptr = em.emit_variant_payload_ptr(ptr, tid);
            break;
          case proj_kind::upcast:
          case proj_kind::union_field:
            break; // the same address
          case proj_kind::view_data: {
            LLVMValueRef dp = LLVMBuildStructGEP2(B, lty(tid), ptr, 0, "");
            ptr = LLVMBuildLoad2(B, em.ptr_type(), dp, "");
            break;
          }
          case proj_kind::dyn_field: {
            LLVMValueRef rv = LLVMBuildLoad2(B, lty(tid), ptr, "");
            LLVMValueRef data = nullptr, wit = nullptr;
            em.runtime_data_and_wit(rv, tid, data, wit);
            ptr = em.runtime_field_ptr(data, wit, static_cast<uint32_t>(pe.c));
            break;
          }
          case proj_kind::index:
          case proj_kind::const_index: {
            LLVMValueRef idx = pe.kind == proj_kind::index
                                   ? LLVMBuildLoad2(B, lty(b.locals[pe.a].type_id), slots[pe.a], "")
                                   : LLVMConstInt(LLVMInt64TypeInContext(em.ctx_), pe.c, 0);
            if (type(tid).kind == sem_type_kind::view_t) {
              LLVMValueRef dp = LLVMBuildStructGEP2(B, lty(tid), ptr, 0, "");
              ptr = LLVMBuildLoad2(B, em.ptr_type(), dp, "");
            }
            ptr = LLVMBuildGEP2(B, lty(pe.type_id), ptr, &idx, 1, "");
            break;
          }
          default:
            fail("projection not supported yet");
            return nullptr;
        }
        tid = pe.type_id;
      }
      return ptr;
    }

    // Stores `v` of type `tid`; classes field by field, so writing through a pointer to a base
    // class never clobbers derived fields placed in the base's tail padding.
    void store_value(LLVMValueRef v, LLVMValueRef ptr, uint32_t tid) {
      const auto &t = type(tid);
      if (t.kind == sem_type_kind::class_t && !t.fields.empty()) {
        for (unsigned fi = 0; fi < t.fields.size(); ++fi) {
          LLVMValueRef fv = LLVMBuildExtractValue(bld(), v, fi, "");
          LLVMValueRef fp = LLVMBuildStructGEP2(bld(), lty(tid), ptr, fi, "");
          store_value(fv, fp, t.fields[fi].type_id);
        }
        return;
      }
      LLVMBuildStore(bld(), v, ptr);
    }

    bool big(uint32_t tid) const { return em.returned_by_sret(tid); }

    static bool through_union(const place &p) {
      for (const auto &pe : p.proj) {
        if (pe.kind == proj_kind::union_field) return true;
      }
      return false;
    }

    void note_addr(const place &p) {
      if (p.base == base_kind::local) addr_taken[p.index] = true;
    }

    void find_taken_addresses() {
      addr_taken.assign(b.locals.size(), false);
      for (const auto &blk : b.blocks) {
        for (const auto &st : blk.stmts) {
          if (st.kind != statement_kind::assign) continue;
          const auto &rv = st.rv;
          switch (rv.kind) {
            case rvalue_kind::ref:
            case rvalue_kind::make_view: note_addr(rv.p); break;
            case rvalue_kind::make_runtime:
              if (rv.ops[0].kind != operand_kind::constant) note_addr(rv.ops[0].p);
              break;
            case rvalue_kind::aggregate: {
              const auto &at = type(rv.type_id);
              if (at.kind != sem_type_kind::class_t) break;
              for (size_t i = 0; i < rv.ops.size() && i < at.fields.size(); ++i) {
                if (at.fields[i].is_ref_capture) note_addr(rv.ops[i].p);
              }
              break;
            }
            default: break;
          }
        }
        const auto &t = blk.term;
        if (t.kind != terminator_kind::call) continue;
        for (const auto &a : t.args) {
          if (a.kind != operand_kind::constant) note_addr(a.p);
        }
      }
    }

    // Where a call returning through a hidden pointer writes its result: the destination itself
    // when it is a local no one else can see, otherwise a temporary copied there afterwards.
    LLVMValueRef sret_target(const place &dest, uint32_t tid, bool &direct) {
      direct = dest.proj.empty() && dest.base == base_kind::local && !addr_taken[dest.index] &&
               !b.locals[dest.index].is_ref_param && slots[dest.index];
      if (direct) return slots[dest.index];
      return em.create_entry_alloca(tid, "sret.tmp");
    }

    bool finish_sret(const place &dest, LLVMValueRef tmp, uint32_t tid, bool direct) {
      if (direct) return true;
      LLVMValueRef dp = place_ptr(dest);
      if (!dp) return false;
      em.emit_copy_bytes(dp, tmp, tid, false);
      return true;
    }

    // A large aggregate is written into its destination part by part, which is right only when
    // no operand reads the destination: a local no one else can see, not named by an operand.
    bool builds_in_place(const mir::statement &st) const {
      const place &d = st.dst;
      if (d.base != base_kind::local || addr_taken[d.index] || b.locals[d.index].is_ref_param) return false;
      for (const auto &o : st.rv.ops) {
        if (o.kind != operand_kind::constant && o.p.base == base_kind::local && o.p.index == d.index) return false;
      }
      const auto ak = st.rv.ak;
      return ak == aggregate_kind::tuple || ak == aggregate_kind::class_ || ak == aggregate_kind::lambda ||
             ak == aggregate_kind::array || ak == aggregate_kind::variant;
    }

    // Writes operand `o` of type `tid` to `ptr`: a large one as bytes.
    bool put(const operand &o, uint32_t tid, LLVMValueRef ptr) {
      if (is_void(tid)) return true;
      if (o.kind != operand_kind::constant && big(tid)) {
        LLVMValueRef src = place_ptr(o.p);
        if (!src) return false;
        em.emit_copy_bytes(ptr, src, tid, false);
        return true;
      }
      bool ok = true;
      LLVMValueRef v = value(o, ok);
      if (!ok) return false;
      store_value(v, ptr, tid);
      return true;
    }

    bool aggregate_in_place(const rvalue &rv, const place &dst) {
      LLVMValueRef dp = place_ptr(dst);
      if (!dp) return false;
      const auto &at = type(rv.type_id);
      LLVMBuilderRef B = bld();
      if (rv.ak == aggregate_kind::variant) {
        // Zeroed, then the tag and the payload, as `variant` builds it.
        LLVMBuildMemSet(B, dp, LLVMConstInt(LLVMInt8TypeInContext(em.ctx_), 0, 0),
                        LLVMConstInt(LLVMInt64TypeInContext(em.ctx_), at.size, 0), at.align ? at.align : 1u);
        if (at.variant_tag_bytes > 0) {
          LLVMBuildStore(B, LLVMConstInt(em.variant_tag_llvm_type(at.variant_tag_bytes), rv.aux, 0), dp);
        }
        if (rv.ops.empty()) return true;
        return put(rv.ops[0], operand_type(b, em.sema_, rv.ops[0]), em.emit_variant_payload_ptr(dp, rv.type_id));
      }
      for (unsigned i = 0; i < rv.ops.size(); ++i) {
        LLVMValueRef fp = nullptr;
        if (at.kind == sem_type_kind::array_t) {
          LLVMValueRef idx = LLVMConstInt(LLVMInt64TypeInContext(em.ctx_), i, 0);
          fp = LLVMBuildGEP2(B, lty(at.elem_type_id), dp, &idx, 1, "");
        } else {
          fp = LLVMBuildStructGEP2(B, lty(rv.type_id), dp, i, "");
        }
        if (at.kind == sem_type_kind::class_t && at.fields[i].is_ref_capture) {
          LLVMValueRef addr = place_ptr(rv.ops[i].p); // a reference capture stores the address
          if (!addr) return false;
          LLVMBuildStore(B, addr, fp);
          continue;
        }
        if (!put(rv.ops[i], operand_type(b, em.sema_, rv.ops[i]), fp)) return false;
      }
      return true;
    }

    // nullptr also for a unit value (it has no representation)
    LLVMValueRef load_place(const place &p, bool &ok) {
      uint32_t tid = place_type(b, em.sema_, p);
      if (is_void(tid)) return nullptr;
      LLVMValueRef ptr = place_ptr(p);
      if (!ptr) {
        ok = false;
        return nullptr;
      }
      return LLVMBuildLoad2(bld(), lty(tid), ptr, "");
    }

    LLVMValueRef constant(const const_value &c, bool &ok) {
      switch (c.kind) {
        case const_kind::int_: {
          bool sgn = is_signed_int(value_kind(c.type_id));
          return LLVMConstInt(lty(c.type_id), static_cast<unsigned long long>(c.i), sgn ? 1 : 0);
        }
        case const_kind::float_: return LLVMConstReal(lty(c.type_id), c.f);
        case const_kind::bool_: return LLVMConstInt(i1(), c.b ? 1 : 0, 0);
        case const_kind::unit: return nullptr;
        case const_kind::zero:
        case const_kind::null: return LLVMConstNull(lty(c.type_id));
        case const_kind::fn_ref: return em.fn_vals_.at(em.sema_.functions[c.fn].elf_symbol);
        case const_kind::str:
          return c.elem_tid == UINT32_MAX ? em.emit_str_lit_view(c.s) : em.make_const_str_view_for_elem(c.s, c.elem_tid);
        default:
          ok = false;
          fail("constant kind not supported yet");
          return nullptr;
      }
    }

    LLVMValueRef value(const operand &o, bool &ok) {
      if (o.kind == operand_kind::constant) return constant(o.c, ok);
      return load_place(o.p, ok);
    }

    // ---------------------------------------------------------------------
    // Rvalues

    LLVMValueRef binary(const rvalue &rv, bool &ok) {
      LLVMValueRef l = value(rv.ops[0], ok);
      LLVMValueRef r = value(rv.ops[1], ok);
      if (!ok) return nullptr;
      uint32_t otid = operand_type(b, em.sema_, rv.ops[0]);
      sem_type_kind k = value_kind(otid);
      const bool flt = is_float_type(k);
      const bool sgn = is_signed_int(k);
      LLVMBuilderRef B = bld();
      switch (rv.bop) {
        case binop::add: return flt ? LLVMBuildFAdd(B, l, r, "") : LLVMBuildAdd(B, l, r, "");
        case binop::sub: return flt ? LLVMBuildFSub(B, l, r, "") : LLVMBuildSub(B, l, r, "");
        case binop::mul: return flt ? LLVMBuildFMul(B, l, r, "") : LLVMBuildMul(B, l, r, "");
        case binop::div: return flt ? LLVMBuildFDiv(B, l, r, "") : em.emit_int_div_rem(l, r, k, false);
        case binop::rem: return flt ? LLVMBuildFRem(B, l, r, "") : em.emit_int_div_rem(l, r, k, true);
        case binop::band: return LLVMBuildAnd(B, l, r, "");
        case binop::bor: return LLVMBuildOr(B, l, r, "");
        case binop::bxor: return LLVMBuildXor(B, l, r, "");
        case binop::shl: return LLVMBuildShl(B, l, r, "");
        case binop::shr: return sgn ? LLVMBuildAShr(B, l, r, "") : LLVMBuildLShr(B, l, r, "");
        case binop::eq: return flt ? LLVMBuildFCmp(B, LLVMRealOEQ, l, r, "") : LLVMBuildICmp(B, LLVMIntEQ, l, r, "");
        case binop::ne: return flt ? LLVMBuildFCmp(B, LLVMRealONE, l, r, "") : LLVMBuildICmp(B, LLVMIntNE, l, r, "");
        case binop::lt:
          return flt ? LLVMBuildFCmp(B, LLVMRealOLT, l, r, "") : LLVMBuildICmp(B, sgn ? LLVMIntSLT : LLVMIntULT, l, r, "");
        case binop::le:
          return flt ? LLVMBuildFCmp(B, LLVMRealOLE, l, r, "") : LLVMBuildICmp(B, sgn ? LLVMIntSLE : LLVMIntULE, l, r, "");
        case binop::gt:
          return flt ? LLVMBuildFCmp(B, LLVMRealOGT, l, r, "") : LLVMBuildICmp(B, sgn ? LLVMIntSGT : LLVMIntUGT, l, r, "");
        case binop::ge:
          return flt ? LLVMBuildFCmp(B, LLVMRealOGE, l, r, "") : LLVMBuildICmp(B, sgn ? LLVMIntSGE : LLVMIntUGE, l, r, "");
        case binop::div_ok: {
          LLVMTypeRef ty = LLVMTypeOf(l);
          LLVMValueRef ok_v = LLVMBuildICmp(B, LLVMIntNE, r, LLVMConstInt(ty, 0, 0), "div.nz");
          if (sgn) {
            LLVMValueRef int_min = LLVMBuildShl(B, LLVMConstInt(ty, 1, 0),
                                                LLVMConstInt(ty, llvm_emitter::int_kind_bits(k) - 1u, 0), "");
            LLVMValueRef ovf = LLVMBuildAnd(B, LLVMBuildICmp(B, LLVMIntEQ, l, int_min, ""),
                                            LLVMBuildICmp(B, LLVMIntEQ, r, LLVMConstAllOnes(ty), ""), "div.ovf");
            ok_v = LLVMBuildAnd(B, ok_v, LLVMBuildNot(B, ovf, ""), "div.ok");
          }
          return ok_v;
        }
        case binop::shift_ok:
          return LLVMBuildICmp(B, LLVMIntULT, r, LLVMConstInt(LLVMTypeOf(r), llvm_emitter::int_kind_bits(k), 0),
                               "sh.ok");
      }
      ok = false;
      fail("binary operator");
      return nullptr;
    }

    LLVMValueRef unary(const rvalue &rv, bool &ok) {
      LLVMValueRef v = value(rv.ops[0], ok);
      if (!ok) return nullptr;
      switch (rv.uop) {
        case unop::neg:
          return is_float_type(value_kind(rv.type_id)) ? LLVMBuildFNeg(bld(), v, "") : LLVMBuildNeg(bld(), v, "");
        case unop::lnot: return LLVMBuildXor(bld(), v, LLVMConstInt(i1(), 1, 0), "");
        case unop::bitnot: return LLVMBuildNot(bld(), v, "");
      }
      ok = false;
      return nullptr;
    }

    LLVMValueRef cast(const rvalue &rv, bool &ok) {
      LLVMValueRef v = value(rv.ops[0], ok);
      if (!ok) return nullptr;
      uint32_t stid = operand_type(b, em.sema_, rv.ops[0]);
      uint32_t dtid = rv.type_id;
      sem_type_kind sk = value_kind(stid);
      sem_type_kind dk = value_kind(dtid);
      LLVMTypeRef dty = lty(dtid);
      LLVMBuilderRef B = bld();
      switch (rv.ck) {
        case cast_kind::enum_to_int:
        case cast_kind::int_to_enum:
        case cast_kind::int_to_int: {
          uint32_t sb = type(stid).size * 8u;
          uint32_t db = type(dtid).size * 8u;
          if (db < sb) return LLVMBuildTrunc(B, v, dty, "");
          if (db > sb) return is_signed_int(sk) ? LLVMBuildSExt(B, v, dty, "") : LLVMBuildZExt(B, v, dty, "");
          return v;
        }
        case cast_kind::int_to_bool: return LLVMBuildICmp(B, LLVMIntNE, v, LLVMConstNull(LLVMTypeOf(v)), "");
        case cast_kind::ptr_to_int: return LLVMBuildPtrToInt(B, v, dty, "");
        case cast_kind::int_to_ptr: return LLVMBuildIntToPtr(B, v, dty, "");
        case cast_kind::bool_to_int: return LLVMBuildZExt(B, v, dty, "");
        case cast_kind::int_to_float:
          return is_signed_int(sk) ? LLVMBuildSIToFP(B, v, dty, "") : LLVMBuildUIToFP(B, v, dty, "");
        case cast_kind::float_to_int:
          return is_signed_int(dk) ? LLVMBuildFPToSI(B, v, dty, "") : LLVMBuildFPToUI(B, v, dty, "");
        case cast_kind::float_to_float:
          return dk == sem_type_kind::f64 ? LLVMBuildFPExt(B, v, dty, "") : LLVMBuildFPTrunc(B, v, dty, "");
        default:
          ok = false;
          fail("cast kind not supported yet");
          return nullptr;
      }
    }

    // A variant value: zeroed, then its tag and payload.
    LLVMValueRef variant(const rvalue &rv, bool &ok) {
      const auto &vt = type(rv.type_id);
      LLVMValueRef pay = rv.ops.empty() ? nullptr : value(rv.ops[0], ok);
      if (!ok) return nullptr;
      LLVMValueRef slot = em.create_entry_alloca(rv.type_id, "var.wrap");
      LLVMBuildStore(bld(), LLVMConstNull(lty(rv.type_id)), slot);
      if (vt.variant_tag_bytes > 0) {
        LLVMBuildStore(bld(), LLVMConstInt(em.variant_tag_llvm_type(vt.variant_tag_bytes), rv.aux, 0), slot);
      }
      if (pay) LLVMBuildStore(bld(), pay, em.emit_variant_payload_ptr(slot, rv.type_id));
      return LLVMBuildLoad2(bld(), lty(rv.type_id), slot, "");
    }

    LLVMValueRef aggregate(const rvalue &rv, bool &ok) {
      if (rv.ak == aggregate_kind::variant) return variant(rv, ok);
      if (rv.ak != aggregate_kind::tuple && rv.ak != aggregate_kind::class_ && rv.ak != aggregate_kind::lambda &&
          rv.ak != aggregate_kind::array) {
        ok = false;
        fail("aggregate kind not supported yet");
        return nullptr;
      }
      if (rv.ops.empty()) return LLVMConstNull(lty(rv.type_id));
      LLVMValueRef agg = LLVMGetUndef(lty(rv.type_id));
      const auto &at = type(rv.type_id);
      for (unsigned i = 0; i < rv.ops.size(); ++i) {
        if (at.kind == sem_type_kind::class_t && at.fields[i].is_ref_capture) {
          LLVMValueRef addr = place_ptr(rv.ops[i].p); // a reference capture stores the address
          if (!addr) {
            ok = false;
            return nullptr;
          }
          agg = LLVMBuildInsertValue(bld(), agg, addr, i, "");
          continue;
        }
        LLVMValueRef v = value(rv.ops[i], ok);
        if (!ok) return nullptr;
        agg = LLVMBuildInsertValue(bld(), agg, v, i, "");
      }
      return agg;
    }

    LLVMValueRef make_view(const rvalue &rv, bool &ok) {
      LLVMValueRef ptr = place_ptr(rv.p);
      if (!ptr) {
        ok = false;
        return nullptr;
      }
      const auto &st = type(place_type(b, em.sema_, rv.p));
      if (st.kind != sem_type_kind::array_t && st.kind != sem_type_kind::tuple_t) {
        ok = false;
        fail("view of a non-array");
        return nullptr;
      }
      const uint64_t n = st.kind == sem_type_kind::array_t ? st.array_len : st.fields.size();
      return em.make_view_value(ptr, LLVMConstInt(LLVMInt64TypeInContext(em.ctx_), n, 0));
    }

    LLVMValueRef intrinsic(const rvalue &rv, bool &ok) {
      std::vector<LLVMValueRef> v;
      for (const auto &o : rv.ops) {
        v.push_back(value(o, ok));
        if (!ok) return nullptr;
      }
      const uint32_t st = operand_type(b, em.sema_, rv.ops[0]);
      LLVMBuilderRef B = bld();
      LLVMTypeRef i64_ty = LLVMInt64TypeInContext(em.ctx_);
      auto c64 = [&](uint64_t x) { return LLVMConstInt(i64_ty, x, 0); };
      auto align_mask = [&](uint32_t tid) {
        const auto &t = type(tid);
        return c64(t.align > 1 ? static_cast<uint64_t>(t.align - 1u) : 0u);
      };
      switch (static_cast<intrinsic_id>(rv.aux)) {
        case intrinsic_id::shared_clone: return em.emit_shared_clone(v[0], st);
        case intrinsic_id::strong_count: return em.emit_shared_strong_count(v[0], st);
        case intrinsic_id::view_ro: return v[0];
        case intrinsic_id::str_eq:
          return em.emit_view_elem_eq(v[0], v[1], rv.aux2 == UINT32_MAX ? LLVMInt8TypeInContext(em.ctx_) : lty(rv.aux2));
        case intrinsic_id::view_sub: {
          LLVMValueRef ptr = LLVMBuildExtractValue(B, v[0], 0, "");
          LLVMValueRef start = v[1];
          LLVMValueRef np = LLVMBuildGEP2(B, lty(type(st).elem_type_id), ptr, &start, 1, "");
          return em.make_view_value(np, LLVMBuildSub(B, v[2], v[1], ""));
        }
        case intrinsic_id::raw_view: return em.make_view_value(v[0], v[1]);
        case intrinsic_id::raw_view_ok: {
          const auto &et = type(rv.aux2);
          const uint64_t max_elems = et.size > 0 ? (UINT64_MAX / et.size) : UINT64_MAX;
          LLVMValueRef addr = LLVMBuildPtrToInt(B, v[0], i64_ty, "");
          LLVMValueRef c_null = LLVMBuildOr(B, LLVMBuildICmp(B, LLVMIntEQ, v[1], c64(0), ""),
                                            LLVMBuildICmp(B, LLVMIntNE, addr, c64(0), ""), "");
          LLVMValueRef c_align = LLVMBuildICmp(B, LLVMIntEQ, LLVMBuildAnd(B, addr, align_mask(rv.aux2), ""), c64(0), "");
          LLVMValueRef c_ovf = LLVMBuildICmp(B, LLVMIntULE, v[1], c64(max_elems), "");
          return LLVMBuildAnd(B, LLVMBuildAnd(B, c_null, c_align, ""), c_ovf, "");
        }
        case intrinsic_id::view_as: {
          const auto &et = type(type(rv.type_id).elem_type_id);
          LLVMValueRef ptr = LLVMBuildExtractValue(B, v[0], 0, "");
          LLVMValueRef len = LLVMBuildExtractValue(B, v[0], 1, "");
          return em.make_view_value(ptr, LLVMBuildUDiv(B, len, c64(et.size), ""));
        }
        case intrinsic_id::view_as_ok: {
          const auto &et = type(rv.aux2);
          LLVMValueRef ptr = LLVMBuildExtractValue(B, v[0], 0, "");
          LLVMValueRef len = LLVMBuildExtractValue(B, v[0], 1, "");
          LLVMValueRef addr = LLVMBuildPtrToInt(B, ptr, i64_ty, "");
          LLVMValueRef c_rem = LLVMBuildICmp(B, LLVMIntEQ, LLVMBuildURem(B, len, c64(et.size), ""), c64(0), "");
          LLVMValueRef c_lz = LLVMBuildICmp(B, LLVMIntEQ, len, c64(0), "");
          LLVMValueRef c_nn = LLVMBuildICmp(B, LLVMIntNE, addr, c64(0), "");
          LLVMValueRef c_al = LLVMBuildICmp(B, LLVMIntEQ, LLVMBuildAnd(B, addr, align_mask(rv.aux2), ""), c64(0), "");
          LLVMValueRef c_ptr = LLVMBuildOr(B, c_lz, LLVMBuildAnd(B, c_nn, c_al, ""), "");
          return LLVMBuildAnd(B, c_rem, c_ptr, "");
        }
        case intrinsic_id::place_ok: {
          const auto &tt = type(rv.aux2);
          LLVMValueRef ptr = LLVMBuildExtractValue(B, v[0], 0, "");
          LLVMValueRef len = LLVMBuildExtractValue(B, v[0], 1, "");
          LLVMValueRef addr = LLVMBuildPtrToInt(B, ptr, i64_ty, "");
          LLVMValueRef c_sz = LLVMBuildICmp(B, LLVMIntUGE, len, c64(tt.size), "");
          LLVMValueRef c_al = LLVMBuildICmp(B, LLVMIntEQ, LLVMBuildAnd(B, addr, align_mask(rv.aux2), ""), c64(0), "");
          LLVMValueRef ok_c = LLVMBuildAnd(B, c_sz, c_al, "");
          if (tt.size > 0) ok_c = LLVMBuildAnd(B, ok_c, LLVMBuildICmp(B, LLVMIntNE, addr, c64(0), ""), "");
          return ok_c;
        }
        case intrinsic_id::error_str:
        case intrinsic_id::error_owner:
        case intrinsic_id::error_module: {
          const auto hook = static_cast<intrinsic_id>(rv.aux);
          return em.emit_error_hook_view(v[0], hook == intrinsic_id::error_str ? 1 :
                                              hook == intrinsic_id::error_owner ? 2 : 3, rv.type_id);
        }
        default: break;
      }
      ok = false;
      fail("intrinsic not supported");
      return nullptr;
    }

    LLVMValueRef rvalue_value(const rvalue &rv, bool &ok) {
      switch (rv.kind) {
        case rvalue_kind::use: return value(rv.ops[0], ok);
        case rvalue_kind::binary: return binary(rv, ok);
        case rvalue_kind::unary: return unary(rv, ok);
        case rvalue_kind::cast: return cast(rv, ok);
        case rvalue_kind::aggregate: return aggregate(rv, ok);
        case rvalue_kind::ref: {
          LLVMValueRef ptr = place_ptr(rv.p);
          if (!ptr) ok = false;
          return ptr;
        }
        case rvalue_kind::make_view: return make_view(rv, ok);
        case rvalue_kind::discriminant: {
          LLVMValueRef ptr = place_ptr(rv.p);
          if (!ptr) {
            ok = false;
            return nullptr;
          }
          return em.emit_variant_read_tag(ptr, place_type(b, em.sema_, rv.p));
        }
        case rvalue_kind::error_slot:
          return LLVMBuildLoad2(bld(), lty(rv.type_id), em.err_globals_.at(em.sema_.errors[rv.aux].slot_symbol), "");
        case rvalue_kind::make_runtime: {
          const uint32_t st = operand_type(b, em.sema_, rv.ops[0]);
          LLVMValueRef src = nullptr;
          if (type(st).kind == sem_type_kind::class_t) {
            src = place_ptr(rv.ops[0].p); // borrowed by address
          } else {
            src = value(rv.ops[0], ok);
          }
          if (!ok || !src) {
            ok = false;
            return nullptr;
          }
          return em.make_runtime_value(src, st, rv.type_id);
        }
        case rvalue_kind::intrinsic: return intrinsic(rv, ok);
        case rvalue_kind::link_id: {
          LLVMValueRef ld = LLVMBuildLoad2(bld(), LLVMInt64TypeInContext(em.ctx_),
                                           em.lid_globals_.at(em.sema_.link_id_reqs[rv.aux].slot_symbol), "lid");
          LLVMSetVolatile(ld, 1);
          LLVMSetAlignment(ld, 8);
          return ld;
        }
        default:
          ok = false;
          fail("rvalue kind not supported yet");
          return nullptr;
      }
    }

    // ---------------------------------------------------------------------
    // Statements and terminators

    bool statement(const mir::statement &st) {
      switch (st.kind) {
        case statement_kind::assign: {
          // A large aggregate is copied as bytes, not loaded as one LLVM value.
          if (st.rv.kind == rvalue_kind::use && st.rv.ops[0].kind != operand_kind::constant && big(st.rv.type_id)) {
            LLVMValueRef src = place_ptr(st.rv.ops[0].p);
            LLVMValueRef dst = src ? place_ptr(st.dst) : nullptr;
            if (!dst) return false;
            em.emit_copy_bytes(dst, src, st.rv.type_id, through_union(st.rv.ops[0].p) || through_union(st.dst));
            return true;
          }
          if (st.rv.kind == rvalue_kind::aggregate && big(st.rv.type_id) && !st.rv.ops.empty() &&
              builds_in_place(st)) {
            return aggregate_in_place(st.rv, st.dst);
          }
          bool ok = true;
          LLVMValueRef v = rvalue_value(st.rv, ok);
          if (!ok) return false;
          if (is_void(st.rv.type_id)) return true;
          LLVMValueRef ptr = place_ptr(st.dst);
          if (!ptr) return false;
          store_value(v, ptr, st.rv.type_id);
          return true;
        }
        case statement_kind::storage_live:
        case statement_kind::storage_dead:
        case statement_kind::nop:
        case statement_kind::fake_read:
        case statement_kind::pin:
          return true;
        case statement_kind::set_drop_flag:
          return fail("drop flags not supported yet");
      }
      return true;
    }

    bool terminator(const mir::terminator &t) {
      LLVMBuilderRef B = bld();
      switch (t.kind) {
        case terminator_kind::goto_:
          LLVMBuildBr(B, bbs[t.target]);
          return true;
        case terminator_kind::switch_int: {
          bool ok = true;
          LLVMValueRef d = value(t.discr, ok);
          if (!ok) return false;
          uint32_t dtid = operand_type(b, em.sema_, t.discr);
          if (type(dtid).kind == sem_type_kind::bool_t && t.cases.size() == 1 && t.cases[0].value == 0) {
            LLVMBuildCondBr(B, d, bbs[t.otherwise], bbs[t.cases[0].target]);
            return true;
          }
          bool sgn = is_signed_int(value_kind(dtid));
          LLVMValueRef sw = LLVMBuildSwitch(B, d, bbs[t.otherwise], static_cast<unsigned>(t.cases.size()));
          for (const auto &c : t.cases) {
            LLVMAddCase(sw, LLVMConstInt(LLVMTypeOf(d), static_cast<unsigned long long>(c.value), sgn ? 1 : 0),
                        bbs[c.target]);
          }
          return true;
        }
        case terminator_kind::call: {
          if (t.ck == callee_kind::intrinsic) return intrinsic_call(t);
          if (t.ck == callee_kind::virtual_) return virtual_call(t);
          if (t.ck == callee_kind::fn_ptr) return fn_ptr_call(t);
          if (t.ck != callee_kind::direct) return fail("indirect calls not supported yet");
          const sem_fn &callee = em.sema_.functions[t.fn];
          std::vector<LLVMValueRef> args;
          bool ok = true;
          for (size_t i = 0; i < t.args.size(); ++i) {
            const auto &a = t.args[i];
            const auto &p = callee.params[i];
            if (param_passed_by_ptr(p, callee)) {
              if (a.kind == operand_kind::constant) return fail("constant passed by pointer");
              LLVMValueRef ptr = place_ptr(a.p);
              if (!ptr) return false;
              args.push_back(ptr);
            } else {
              args.push_back(value(a, ok));
              if (!ok) return false;
            }
          }
          return abi_call(t, em.fn_vals_.at(callee.elf_symbol), em.fn_types_.at(callee.elf_symbol),
                          em.fn_abis_.at(callee.elf_symbol), args, callee.ret_type_id);
        }
        case terminator_kind::return_: {
          uint32_t rtid = b.locals[return_local].type_id;
          if (is_void(rtid) || sret_return) {
            em.emit_abi_ret(nullptr, rtid);
          } else {
            LLVMValueRef v = LLVMBuildLoad2(B, lty(rtid), slots[return_local], "ret");
            em.emit_abi_ret(v, rtid);
          }
          return true;
        }
        case terminator_kind::trap:
          if (t.trap == trap_kind::missing_return) {
            LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(em.ctx_), nullptr, 0, 0);
            LLVMBuildCall2(B, trap_ty, em.get_trap_fn(), nullptr, 0, "");
            LLVMBuildUnreachable(B);
          } else {
            em.emit_runtime_trap("mir");
          }
          return true;
        case terminator_kind::unreachable:
          LLVMBuildUnreachable(B);
          return true;
        case terminator_kind::drop: {
          // The first error of a fallible destructor goes to the body's drop-error local.
          LLVMValueRef derr = t.type_args.empty() ? drop_error_slot() : place_ptr(t.dest);
          em.emit_drop_in_place(place_ptr(t.drop_place), place_type(b, em.sema_, t.drop_place), derr);
          LLVMBuildBr(B, bbs[t.target]);
          return true;
        }
        case terminator_kind::none:
          return fail("block without terminator");
      }
      return fail("terminator");
    }

    LLVMValueRef drop_error_slot() const {
      for (size_t i = 0; i < b.locals.size(); ++i) {
        if (b.locals[i].kind == local_kind::drop_error) return slots[i];
      }
      return nullptr;
    }

    bool abi_call(const mir::terminator &t, LLVMValueRef callee, LLVMTypeRef fty, const fn_abi_desc &abi,
                  const std::vector<LLVMValueRef> &args, uint32_t ret_tid) {
      if (abi.ret.mode == abi_slot_desc::mode_t::indirect_sret) {
        bool direct = false;
        LLVMValueRef to = sret_target(t.dest, ret_tid, direct);
        em.emit_abi_call(callee, fty, abi, args, ret_tid, to);
        if (!finish_sret(t.dest, to, ret_tid, direct)) return false;
      } else {
        LLVMValueRef rv = em.emit_abi_call(callee, fty, abi, args, ret_tid);
        if (!is_void(ret_tid)) {
          LLVMValueRef dst = place_ptr(t.dest);
          if (!dst) return false;
          store_value(rv, dst, ret_tid);
        }
      }
      LLVMBuildBr(bld(), bbs[t.target]);
      return true;
    }

    bool fn_ptr_call(const mir::terminator &t) {
      bool ok = true;
      LLVMValueRef fp = value(t.callee, ok);
      if (!ok) return false;
      const auto &fpt = type(operand_type(b, em.sema_, t.callee));
      sem_fn signature;
      signature.export_abi = "C";
      signature.ret_type_id = fpt.fn_ptr_ret;
      std::vector<LLVMValueRef> args;
      for (size_t i = 0; i < t.args.size(); ++i) {
        sem_param param;
        param.type_id = fpt.fn_ptr_params[i];
        signature.params.push_back(param);
        LLVMValueRef arg = value(t.args[i], ok);
        if (!ok || !arg) return false;
        args.push_back(arg);
      }
      const auto abi = em.compute_fn_abi(signature);
      return abi_call(t, fp, em.abi_function_type(abi), abi, args, signature.ret_type_id);
    }

    bool virtual_call(const mir::terminator &t) {
      bool ok = true;
      LLVMValueRef recv = value(t.callee, ok);
      if (!ok) return false;
      LLVMValueRef data = nullptr, wit = nullptr;
      em.runtime_data_and_wit(recv, operand_type(b, em.sema_, t.callee), data, wit);
      const auto &m = em.sema_.ifaces[t.iface].methods[t.method];
      std::vector<LLVMValueRef> args;
      for (const auto &operand : t.args) {
        LLVMValueRef a = value(operand, ok);
        if (!ok || !a) return false;
        args.push_back(a);
      }
      if (em.returned_by_sret(m.ret_type)) {
        bool direct = false;
        LLVMValueRef to = sret_target(t.dest, m.ret_type, direct);
        em.emit_virtual_call(data, wit, t.iface, t.method, args, to);
        if (!finish_sret(t.dest, to, m.ret_type, direct)) return false;
        LLVMBuildBr(bld(), bbs[t.target]);
        return true;
      }
      LLVMValueRef rv = em.emit_virtual_call(data, wit, t.iface, t.method, args, nullptr);
      if (!is_void(m.ret_type)) {
        LLVMValueRef dp = place_ptr(t.dest);
        if (!dp) return false;
        store_value(rv, dp, m.ret_type);
      }
      LLVMBuildBr(bld(), bbs[t.target]);
      return true;
    }

    bool intrinsic_call(const mir::terminator &t) {
      const auto id = static_cast<intrinsic_id>(t.fn);
      if (id == intrinsic_id::swap) {
        LLVMValueRef pa = place_ptr(t.args[0].p);
        LLVMValueRef pb = place_ptr(t.args[1].p);
        if (!pa || !pb) return false;
        // Field by field for a class: a base seen through a derived object keeps its tail.
        em.emit_swap_in_place(pa, pb, t.type_args[0]);
        LLVMBuildBr(bld(), bbs[t.target]);
        return true;
      }
      if (id == intrinsic_id::syscall) {
        // Linux x86-64: number in rax, arguments in rdi, rsi, rdx, r10, r8, r9; the kernel
        // clobbers rcx and r11. The call may read and write any memory it is given.
        static const char *const regs[] = {"{rax}", "{rdi}", "{rsi}", "{rdx}", "{r10}", "{r8}", "{r9}"};
        LLVMTypeRef i64 = LLVMInt64TypeInContext(em.ctx_);
        std::vector<LLVMValueRef> args;
        std::vector<LLVMTypeRef> types;
        std::string constraints = "={rax}";
        for (size_t i = 0; i < t.args.size(); ++i) {
          bool ok = true;
          LLVMValueRef v = value(t.args[i], ok);
          if (!ok) return false;
          const sem_type_kind k = value_kind(operand_type(b, em.sema_, t.args[i]));
          if (k == sem_type_kind::pointer) {
            v = LLVMBuildPtrToInt(bld(), v, i64, "");
          } else if (LLVMGetIntTypeWidth(LLVMTypeOf(v)) < 64) {
            v = is_signed_int(k) ? LLVMBuildSExt(bld(), v, i64, "") : LLVMBuildZExt(bld(), v, i64, "");
          }
          args.push_back(v);
          types.push_back(i64);
          constraints += ",";
          constraints += regs[i];
        }
        constraints += ",~{rcx},~{r11},~{memory}";
        LLVMTypeRef fty = LLVMFunctionType(i64, types.data(), static_cast<unsigned>(types.size()), 0);
        static const char asm_text[] = "syscall";
        LLVMValueRef fn = LLVMGetInlineAsm(fty, asm_text, sizeof(asm_text) - 1, constraints.data(), constraints.size(), 1, 0,
                                           LLVMInlineAsmDialectATT, 0);
        LLVMValueRef r = LLVMBuildCall2(bld(), fty, fn, args.data(), static_cast<unsigned>(args.size()), "");
        LLVMValueRef dp = place_ptr(t.dest);
        if (!dp) return false;
        LLVMBuildStore(bld(), r, dp);
        LLVMBuildBr(bld(), bbs[t.target]);
        return true;
      }
      if (id != intrinsic_id::make_unique && id != intrinsic_id::make_shared) return fail("intrinsic call");
      const uint32_t et = t.type_args[0];
      const bool with = t.type_args[1] != 0;
      bool ok = true;
      LLVMValueRef init = nullptr;
      const sem_fn *ctor = nullptr;
      std::vector<LLVMValueRef> args;
      if (t.type_args.size() == 3) {
        ctor = &em.sema_.functions[t.type_args[2]];
        args.push_back(nullptr); // receiver provided after allocation
        for (size_t i = 1; i < ctor->params.size(); ++i) {
          const auto &a = t.args[i - 1];
          args.push_back(param_passed_by_ptr(ctor->params[i], *ctor) ? place_ptr(a.p) : value(a, ok));
          if (!ok || !args.back()) return false;
        }
      } else if (type(et).kind != sem_type_kind::unit) {
        init = value(t.args[0], ok);
        if (!ok) return false;
      }
      llvm_emitter::smart_alloc_desc wa;
      if (with) {
        const place &ap = t.args.back().p;
        wa.ctx = place_ptr(ap);
        if (!wa.ctx) return false;
        wa.alloc_tid = place_type(b, em.sema_, ap);
        uint32_t af = 0, ff = 0;
        if (!allocator_fns(em.sema_, wa.alloc_tid, af, ff)) return fail("allocator methods");
        wa.alloc_ret_tid = em.sema_.functions[af].ret_type_id;
        wa.alloc_sym = em.sema_.functions[af].elf_symbol;
        wa.free_sym = em.sema_.functions[ff].elf_symbol;
      }
      const uint32_t rt = place_type(b, em.sema_, t.dest);
      LLVMValueRef v = em.emit_make_smart(id == intrinsic_id::make_unique, et, rt, init, with ? &wa : nullptr,
                                          drop_error_slot(), ctor, std::move(args));
      LLVMValueRef dp = place_ptr(t.dest);
      if (!v || !dp) return false;
      LLVMBuildStore(bld(), v, dp);
      LLVMBuildBr(bld(), bbs[t.target]);
      return true;
    }

    bool run() {
      LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(em.ctx_, em.cur_llvm_fn_, "entry");
      LLVMPositionBuilderAtEnd(bld(), entry);

      const auto &fabi = em.fn_abis_.at(sf.elf_symbol);
      sret_return = fabi.ret.mode == abi_slot_desc::mode_t::indirect_sret;
      slots.assign(b.locals.size(), nullptr);
      if (sret_return) slots[return_local] = LLVMGetParam(em.cur_llvm_fn_, 0);
      for (size_t i = 0; i < b.locals.size(); ++i) {
        const auto &ld = b.locals[i];
        if (is_void(ld.type_id) || ld.is_ref_param || slots[i]) continue;
        std::string name = ld.name.empty() ? "_" + std::to_string(i) : ld.name;
        slots[i] = em.create_entry_alloca(ld.type_id, name);
      }

      find_taken_addresses();

      // A parameter passed by pointer has no slot of its own: its place is the caller's object.
      for (uint32_t i = 0; i < b.arg_count; ++i) {
        const auto &pd = fabi.params[i];
        const auto &ld = b.locals[i + 1];
        if ((pd.mode == abi_slot_desc::mode_t::by_ptr) != ld.is_ref_param) return fail("parameter passing mismatch");
        if (ld.is_ref_param) {
          slots[i + 1] = LLVMGetParam(em.cur_llvm_fn_, pd.llvm_arg_idx);
          continue;
        }
        if (!slots[i + 1]) continue;
        LLVMBuildStore(bld(), em.load_incoming_param(pd, ld.type_id, ld.name), slots[i + 1]);
      }

      bbs.resize(b.blocks.size());
      for (size_t i = 0; i < b.blocks.size(); ++i) {
        bbs[i] = LLVMAppendBasicBlockInContext(em.ctx_, em.cur_llvm_fn_, ("bb" + std::to_string(i)).c_str());
      }
      LLVMBuildBr(bld(), bbs[0]);

      for (size_t i = 0; i < b.blocks.size(); ++i) {
        LLVMPositionBuilderAtEnd(bld(), bbs[i]);
        for (const auto &st : b.blocks[i].stmts) {
          if (!statement(st)) return false;
        }
        if (!terminator(b.blocks[i].term)) return false;
      }
      return true;
    }
  };

  gen g{*this, sf, b, {}, {}, {}, false};
  return g.run();
}

} // namespace ta_comp
