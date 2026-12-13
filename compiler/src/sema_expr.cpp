// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"

namespace ta_comp {

expr_info analyzer::record_expr(const expr *e, const expr_info &ei) {
  res_.fn_expr_info[cur_fn_sym_][e] = ei;
  return ei;
}


expr_info analyzer::check_expr(const expr *e, uint32_t expected_tid) {
  expr_info ei{};

  switch (e->kind) {
    case expr_kind::int_lit: {
      uint32_t tid = tid_i32_;
      if (expected_tid != UINT32_MAX) {
        if (is_int_type(res_.types[expected_tid].kind)) {
          tid = expected_tid;
        } else if (res_.types[expected_tid].kind == sem_type_kind::variant_t) {
          const auto &vt = res_.types[expected_tid];
          if (find_variant_alt(expected_tid, tid_i32_) >= 0) {
            tid = tid_i32_;
          } else {
            uint32_t only_int = UINT32_MAX;
            int cnt = 0;
            for (uint32_t at : vt.variant_alts) {
              if (is_int_type(res_.types[at].kind) && res_.types[at].kind != sem_type_kind::error_t) {
                only_int = at;
                cnt++;
              }
            }
            if (cnt == 1) tid = only_int;
          }
        }
      }
      const bool negated = (negated_literal_ == e);
      negated_literal_ = nullptr;
      ct_int::kind lk{};
      if (tid == tid_i32_ && expected_tid == UINT32_MAX &&
          !ct_int::literal_fits(e->int_val, negated, {32, false})) {
        // An untyped literal too large for the default i32 takes the first type that holds it.
        tid = ct_int::literal_fits(e->int_val, negated, {64, false}) ? tid_i64_ : tid_u64_;
      }
      if (ct_int_kind_of(tid, lk) && !ct_int::literal_fits(e->int_val, negated, lk)) {
        fail(e->loc, "integer literal " + std::string(negated ? "-" : "") + std::to_string(e->int_val) +
                     " does not fit in " + res_.types[tid].name);
        return ei;
      }
      ei.type_id = tid;
      int64_t cv = 0;
      if (ct_int_kind_of(tid, lk) &&
          ct_int::from_wide(static_cast<ct_int::wide>(e->int_val), lk, cv) == ct_int::status::ok) {
        ei.is_const_int = true;
        ei.const_int = cv;
      } else if (!ct_int_kind_of(tid, lk)) {
        ei.is_const_int = true;
        ei.const_int = static_cast<int64_t>(e->int_val);
      }
      // else: a 128-bit literal above INT64_MAX; code generation emits it from int_val
      return record_expr(e, ei);
    }

    case expr_kind::float_lit: {
      uint32_t tid = tid_f64_;
      if (expected_tid != UINT32_MAX) {
        if (is_float_type(res_.types[expected_tid].kind)) {
          tid = expected_tid;
        } else if (res_.types[expected_tid].kind == sem_type_kind::variant_t) {
          const auto &vt = res_.types[expected_tid];
          if (find_variant_alt(expected_tid, tid_f64_) >= 0) {
            tid = tid_f64_;
          } else {
            for (uint32_t at : vt.variant_alts) {
              if (is_float_type(res_.types[at].kind)) { tid = at; break; }
            }
          }
        }
      }
      ei.type_id = tid;
      ei.is_const_float = true;
      ei.const_float = e->float_val;
      return record_expr(e, ei);
    }

    case expr_kind::bool_lit:
      ei.type_id = tid_bool_;
      ei.is_const_bool = true;
      ei.const_bool = e->bool_val;
      return record_expr(e, ei);

    case expr_kind::null_lit:
      if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::fn_ptr_t) {
        ei.type_id = expected_tid;
      } else {
        ei.type_id = tid_ptr_;
      }
      return record_expr(e, ei);

    case expr_kind::string_lit: {
      const std::string &pfx = e->lit_prefix;
      if (pfx.empty() || pfx == "r") {
        ei.type_id = intern_view_type(tid_u8_, false);
        ei.str_elem_tid = tid_u8_;
        ei.is_const_str = true;
        ei.const_str = e->text;
        return record_expr(e, ei);
      }
      if (pfx == "c" || pfx == "c8" || pfx == "rc" || pfx == "rc8") {
        ei.type_id = intern_view_type(tid_c8_, false);
        ei.str_elem_tid = tid_c8_;
        ei.is_const_str = true;
        ei.const_str = e->text;
        return record_expr(e, ei);
      }
      if (pfx == "c16" || pfx == "rc16" || pfx == "c32" || pfx == "rc32") {
        bool is_16 = (pfx == "c16" || pfx == "rc16");
        // Decode validated UTF-8 into code points
        size_t pos = 0;
        while (pos < e->text.size()) {
          uint8_t b0 = static_cast<uint8_t>(e->text[pos]);
          uint32_t cp = 0;
          if (b0 < 0x80u) { cp = b0; pos += 1; }
          else if ((b0 & 0xE0u) == 0xC0u && pos + 2 <= e->text.size()) {
            cp = ((b0 & 0x1Fu) << 6) | (static_cast<uint8_t>(e->text[pos + 1]) & 0x3Fu);
            pos += 2;
          } else if ((b0 & 0xF0u) == 0xE0u && pos + 3 <= e->text.size()) {
            cp = ((b0 & 0x0Fu) << 12) | ((static_cast<uint8_t>(e->text[pos + 1]) & 0x3Fu) << 6) |
                 (static_cast<uint8_t>(e->text[pos + 2]) & 0x3Fu);
            pos += 3;
          } else if ((b0 & 0xF8u) == 0xF0u && pos + 4 <= e->text.size()) {
            cp = ((b0 & 0x07u) << 18) | ((static_cast<uint8_t>(e->text[pos + 1]) & 0x3Fu) << 12) |
                 ((static_cast<uint8_t>(e->text[pos + 2]) & 0x3Fu) << 6) |
                 (static_cast<uint8_t>(e->text[pos + 3]) & 0x3Fu);
            pos += 4;
          } else {
            fail(e->loc, "invalid UTF-8 byte sequence in " + pfx + " string literal");
            return ei;
          }
          if (is_16) {
            if (cp <= 0xFFFFu) {
              ei.utf16_units.push_back(static_cast<uint16_t>(cp));
            } else {
              uint32_t u = cp - 0x10000u;
              ei.utf16_units.push_back(static_cast<uint16_t>(0xD800u + (u >> 10)));
              ei.utf16_units.push_back(static_cast<uint16_t>(0xDC00u + (u & 0x3FFu)));
            }
          } else {
            ei.utf32_units.push_back(cp);
          }
        }
        ei.str_elem_tid = is_16 ? tid_c16_ : tid_c32_;
        ei.type_id = intern_view_type(ei.str_elem_tid, false);
        ei.is_const_str = true;
        ei.const_str = e->text;
        return record_expr(e, ei);
      }
      auto lit_it = literal_ops_.find(pfx);
      if (lit_it != literal_ops_.end()) {
        res_.functions[lit_it->second].is_used = true;
        const auto &sf = res_.functions[lit_it->second];
        if (cur_fn_is_pure_ && !sf.is_pure) {
          fail(e->loc, "pure function cannot invoke non-pure literal operator '" + pfx + "'");
          return ei;
        }
        ei.type_id = sf.ret_type_id;
        ei.str_elem_tid = tid_u8_;
        ei.const_str = e->text;
        ei.is_literal_op_call = true;
        ei.resolved_symbol = sf.elf_symbol;
        return record_expr(e, ei);
      }
      fail(e->loc, "unknown string literal prefix '" + pfx + "'");
      return ei;
    }

    case expr_kind::char_lit: {
      const std::string &pfx = e->lit_prefix;
      uint64_t cp = e->int_val;
      if (pfx.empty()) {
        if (cp <= 0x7Fu) ei.type_id = tid_u8_;
        else if (cp <= 0xFFFFu) ei.type_id = tid_u16_;
        else ei.type_id = tid_u32_;
      } else if (pfx == "u8") {
        if (cp > 0xFFu) { fail(e->loc, "character exceeds u8 range"); return ei; }
        ei.type_id = tid_u8_;
      } else if (pfx == "u16") {
        if (cp > 0xFFFFu) { fail(e->loc, "character exceeds u16 range"); return ei; }
        ei.type_id = tid_u16_;
      } else if (pfx == "u32") {
        if (cp > 0x10FFFFu) { fail(e->loc, "character exceeds Unicode range"); return ei; }
        ei.type_id = tid_u32_;
      } else if (pfx == "c8") {
        if (cp > 0x7Fu) { fail(e->loc, "non-ASCII character does not fit in single c8 code unit"); return ei; }
        ei.type_id = tid_c8_;
      } else if (pfx == "c16") {
        if (cp > 0xFFFFu) { fail(e->loc, "astral code point does not fit in single c16 code unit; use c32"); return ei; }
        ei.type_id = tid_c16_;
      } else if (pfx == "c32") {
        if (cp > 0x10FFFFu) { fail(e->loc, "character exceeds Unicode range"); return ei; }
        ei.type_id = tid_c32_;
      } else {
        auto lit_it = literal_ops_.find(pfx);
        if (lit_it != literal_ops_.end()) {
          res_.functions[lit_it->second].is_used = true;
          const auto &sf = res_.functions[lit_it->second];
          if (cur_fn_is_pure_ && !sf.is_pure) {
            fail(e->loc, "pure function cannot invoke non-pure literal operator '" + pfx + "'");
            return ei;
          }
          ei.type_id = sf.ret_type_id;
          ei.str_elem_tid = tid_u8_;
          ei.const_str = e->text;
          ei.is_literal_op_call = true;
          ei.resolved_symbol = sf.elf_symbol;
          return record_expr(e, ei);
        }
        fail(e->loc, "unknown char literal prefix '" + pfx + "'");
        return ei;
      }
      ei.is_const_int = true;
      ei.const_int = static_cast<int64_t>(cp);
      return record_expr(e, ei);
    }

    case expr_kind::this_expr: {
      auto *vb = lookup_var("this");
      if (!vb) {
        fail(e->loc, "'this' used outside method");
        return ei;
      }
      if (cur_in_ctor_) {
        for (size_t fi = 0; fi < cur_ctor_inited_.size(); ++fi) {
          if (!cur_ctor_inited_[fi]) {
            fail(e->loc, "cannot use 'this' before all fields are initialized (missing '" +
                         res_.types[cur_ctor_class_tid_].fields[fi].name + "')");
            return ei;
          }
        }
      }
      ei.type_id = vb->type_id;
      return record_expr(e, ei);
    }

    case expr_kind::meta_expr: {
      ct_meta_val mv{};
      if (!eval_meta_expr(e, mv)) return ei;
      ei.type_id = tid_unit_;
      return record_expr(e, ei);
    }

    case expr_kind::ident: {
      if (cur_ct_metas_.count(e->text)) {
        expr_meta_[e] = cur_ct_metas_.at(e->text);
        ei.type_id = tid_unit_;
        return record_expr(e, ei);
      }
      auto *vb = lookup_var(e->text);
      if (vb) {
        if (expected_tid != UINT32_MAX && !check_narrowed_mut_ref(e, expected_tid)) return ei;
        ei.type_id = vb->type_id;
        ei.is_const_int = vb->is_const_int;
        ei.const_int = vb->const_int;
        ei.is_const_float = vb->is_const_float;
        ei.const_float = vb->const_float;
        ei.is_const_bool = vb->is_const_bool;
        ei.const_bool = vb->const_bool;
        ei.is_const_str = vb->is_const_str;
        ei.const_str = vb->const_str;
        ei.tavl_val = vb->tavl_val;
        return record_expr(e, ei);
      }
      // Compiler-provided `ta::*` compile-time values
      if (e->text == "ta::build") {
        return record_expr(e, make_tavl_expr_info(*build_root_, build_type_id_));
      }
      if (e->text == "ta::file") {
        ei.type_id = intern_view_type(tid_u8_, false);
        ei.is_const_str = true;
        ei.const_str = (e->loc.file_id < ast_.source_files.size())
                           ? ast_.source_files[e->loc.file_id]
                           : ctx_.source_name;
        return record_expr(e, ei);
      }
      if (e->text == "ta::line") {
        ei.type_id = tid_u32_;
        ei.is_const_int = true;
        ei.const_int = static_cast<int64_t>(e->loc.line);
        return record_expr(e, ei);
      }
      if (e->text == "ta::fn_name") {
        ei.type_id = intern_view_type(tid_u8_, false);
        ei.is_const_str = true;
        ei.const_str = cur_fn_source_name_;
        return record_expr(e, ei);
      }
      if (e->text == "ta::module_name") {
        ei.type_id = intern_view_type(tid_u8_, false);
        ei.is_const_str = true;
        ei.const_str = ast_.module_name;
        return record_expr(e, ei);
      }
      // Built-in `args` tuple of the current function's runtime arguments
      if (e->text == "args") {
        std::vector<uint32_t> ptids;
        for (const auto &p : cur_fn_params_) {
          if (!p.is_this) ptids.push_back(p.type_id);
        }
        ei.type_id = intern_tuple_type(ptids);
        ei.is_fn_args_tuple = true;
        return record_expr(e, ei);
      }
      // Declared `error` symbol (loads process-unique u32 ID from .ta.error_slots)
      auto erit = error_by_name_.find(e->text);
      if (erit != error_by_name_.end()) {
        ei.type_id = tid_err_;
        ei.is_error_slot = true;
        ei.resolved_symbol = res_.errors[erit->second].slot_symbol;
        res_.errors[erit->second].used = true;
        return record_expr(e, ei);
      }
      // Inside a class method, allow direct unqualified field access
      if (!cur_owner_class_.empty()) {
        const auto &ct = res_.types[named_types_.at(cur_owner_class_)];
        for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
          if (ct.fields[fi].name == e->text) {
            if (cur_in_ctor_ && fi < cur_ctor_inited_.size() && !cur_ctor_inited_[fi]) {
              fail(e->loc, "read of uninitialized field '" + e->text + "' inside constructor");
              return ei;
            }
            ei.type_id = ct.fields[fi].type_id;
            ei.field_index = fi;
            ei.resolved_symbol = "__implicit_this_field";
            return record_expr(e, ei);
          }
        }
      }
      // Function-local or module-level `static` variable (`hits`, `foo::hits`, `counter`)
      {
        size_t sidx = SIZE_MAX;
        auto flit = fn_local_statics_.find(cur_fn_sym_);
        if (flit != fn_local_statics_.end()) {
          auto sit = flit->second.find(e->text);
          if (sit != flit->second.end()) sidx = sit->second;
        }
        if (sidx == SIZE_MAX) {
          auto sit = static_var_by_name_.find(e->text);
          if (sit != static_var_by_name_.end()) sidx = sit->second;
        }
        if (sidx != SIZE_MAX) {
          const auto &sv = res_.static_vars[sidx];
          if (cur_fn_is_pure_ && sv.is_mut) {
            fail(e->loc, "pure function cannot read mutable static variable '" + sv.source_name + "'");
            return ei;
          }
          ei.type_id = sv.type_id;
          ei.is_static_var = true;
          ei.resolved_symbol = sv.global_sym;
          return record_expr(e, ei);
        }
      }
      // Top-level module constant (`math::pi`, `crc::table`)
      {
        auto mcit = module_const_by_name_.find(e->text);
        if (mcit != module_const_by_name_.end()) {
          const auto &mc = res_.module_consts[mcit->second];
          ei.type_id = mc.type_id;
          if (mc.is_array) {
            ei.is_module_const = true;
            ei.resolved_symbol = mc.global_sym;
          } else {
            if (mc.scalar.is_int) { ei.is_const_int = true; ei.const_int = mc.scalar.ival; }
            else if (mc.scalar.is_float) { ei.is_const_float = true; ei.const_float = mc.scalar.fval; }
            else if (mc.scalar.is_bool) { ei.is_const_bool = true; ei.const_bool = mc.scalar.bval; }
            else if (mc.scalar.is_str) { ei.is_const_str = true; ei.const_str = mc.scalar.sval; }
          }
          return record_expr(e, ei);
        }
      }
      // Top-level stateful functor lookup (`fn counter [mut n : i32 = 0] () : i32 { ... }`)
      {
        auto gfit = global_functor_by_name_.find(e->text);
        if (gfit != global_functor_by_name_.end()) {
          const auto &gf = res_.global_functors[gfit->second];
          if (cur_fn_is_pure_) {
            for (const auto &fld : res_.types[gf.class_tid].fields) {
              if (fld.is_mut) {
                fail(e->loc, "pure function cannot access stateful functor '" + e->text + "' with mutable captures");
                return ei;
              }
            }
          }
          ei.type_id = gf.class_tid;
          ei.is_global_functor = true;
          ei.resolved_symbol = gf.global_sym;
          return record_expr(e, ei);
        }
      }
      // Enum variant lookup: `color::red` or `perm::rw`
      {
        auto sep = e->text.rfind("::");
        if (sep != std::string::npos) {
          std::string ename = e->text.substr(0, sep);
          std::string vname = e->text.substr(sep + 2);
          auto eit = named_types_.find(ename);
          if (eit != named_types_.end() && res_.types[eit->second].kind == sem_type_kind::enum_t) {
            const auto &et = res_.types[eit->second];
            for (const auto &v : et.enum_variants) {
              if (v.name == vname) {
                ei.type_id = v.is_composite_mask ? intern_flags_type(eit->second, e->loc) : eit->second;
                ei.is_const_int = true;
                ei.const_int = v.value;
                return record_expr(e, ei);
              }
            }
            fail(e->loc, "enum '" + ename + "' has no variant '" + vname + "'");
            return ei;
          }
        }
      }
      // Function-as-value: a C ABI address or a zero-sized Tantalum functor.
      {
        auto fit = fn_overloads_.find(e->text);
        if (fit != fn_overloads_.end() && !fit->second.empty()) {
          if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::fn_ptr_t) {
            const auto &fpt = res_.types[expected_tid];
            size_t chosen = SIZE_MAX;
            for (size_t fidx : fit->second) {
              const auto &sf = res_.functions[fidx];
              if (sf.export_abi != "C" || sf.is_const_fn || !sf.owner_class.empty()) continue;
              if (sf.params.size() != fpt.fn_ptr_params.size() || sf.ret_type_id != fpt.fn_ptr_ret) continue;
              bool ok_sig = true;
              for (size_t pi = 0; pi < sf.params.size(); ++pi) {
                bool pm = (pi < fpt.fn_ptr_param_mut.size()) && fpt.fn_ptr_param_mut[pi];
                if (sf.params[pi].type_id != fpt.fn_ptr_params[pi] || sf.params[pi].is_mut != pm ||
                    sf.params[pi].is_copy || sf.params[pi].is_move) {
                  ok_sig = false;
                  break;
                }
              }
              if (ok_sig) {
                chosen = fidx;
                break;
              }
            }
            if (chosen == SIZE_MAX) {
              fail(e->loc, "no matching abi(C) function '" + e->text + "' for " + fpt.name);
              return ei;
            }
            res_.functions[chosen].is_used = true;
            ei.type_id = expected_tid;
            ei.is_fn_addr_of = true;
            ei.resolved_symbol = res_.functions[chosen].elf_symbol;
            return record_expr(e, ei);
          }
          size_t chosen = SIZE_MAX;
          if (fit->second.size() == 1) {
            chosen = fit->second[0];
          } else if (expected_tid != UINT32_MAX &&
                     res_.types[expected_tid].kind == sem_type_kind::runtime_iface_t) {
            uint32_t ti = res_.types[expected_tid].runtime_iface_idx;
            for (size_t fidx : fit->second) {
              uint32_t ftid = get_or_create_fn_functor_type(fidx);
              if (class_implements_iface_idx(ftid, ti)) {
                if (chosen != SIZE_MAX) {
                  fail(e->loc, "ambiguous function value '" + e->text + "'");
                  return ei;
                }
                chosen = fidx;
              }
            }
          }
          if (chosen == SIZE_MAX) {
            fail(e->loc, "ambiguous overloaded function '" + e->text + "' used as value");
            return ei;
          }
          ei.type_id = get_or_create_fn_functor_type(chosen);
          return record_expr(e, ei);
        }
      }
      fail(e->loc, "unknown identifier: " + e->text);
      return ei;
    }

    case expr_kind::lambda: {
      std::vector<lambda_cap_init> caps;
      uint32_t ctid = 0;
      bool is_mut = false;
      if (!synthesize_lambda_or_local_fn(*e->lambda_fn, caps, ctid, is_mut)) return ei;
      ei.type_id = ctid;
      ei.is_lambda_ctor = true;
      ei.lambda_caps = std::move(caps);
      return record_expr(e, ei);
    }

    case expr_kind::move_expr: {
      if (!e->lhs || e->lhs->kind != expr_kind::ident) {
        fail(e->loc, "'move' requires a variable name");
        return ei;
      }
      const std::string &vname = e->lhs->text;
      auto *vb = lookup_var(vname);
      if (!vb) {
        fail(e->loc, "unknown variable in 'move': " + vname);
        return ei;
      }
      if (vname == "this" || vb->is_borrow_param) {
        fail(e->loc, "cannot move out of borrowed parameter '" + vname + "'");
        return ei;
      }
      uint32_t vtid = vb->type_id;
      if (res_.types[vtid].move_deleted) {
        fail(e->loc, "move operation of type '" + res_.types[vtid].name + "' is deleted");
        return ei;
      }
      {
        std::string bound = alloc_bound_of(vname);
        if (!bound.empty() && !bind_alloc_result(e, bound)) return ei;
      }
      ei.type_id = vtid;
      ei.resolved_symbol = vname;
      return record_expr(e, ei);
    }

    case expr_kind::type_ctor: {
      uint32_t target_tid = resolve_type(e->target_type.get(), cur_owner_class_);
      if (!ok()) return ei;
      if (target_tid == tid_unit_ && e->elems.empty()) {
        ei.type_id = tid_unit_;
        return record_expr(e, ei);
      }
      if (res_.types[target_tid].kind == sem_type_kind::flags_t) {
        if (!e->elems.empty()) {
          fail(e->loc, "flags(E){} only supports empty default construction (use '|' to combine flags)");
          return ei;
        }
        ei.type_id = target_tid;
        ei.is_const_int = true;
        ei.const_int = 0;
        return record_expr(e, ei);
      }
      if (res_.types[target_tid].kind == sem_type_kind::union_t) {
        const auto &ut = res_.types[target_tid];
        if (e->elems.empty()) {
          ei.type_id = target_tid;
          ei.is_tuple_ctor = true;
          return record_expr(e, ei);
        }
        if (e->elems.size() != 1 || e->elem_names.empty() || e->elem_names[0].empty()) {
          fail(e->loc, "union initializer for '" + ut.name + "' must be empty '{}' or name exactly one field '{field := val}'");
          return ei;
        }
        uint32_t fidx = UINT32_MAX;
        for (uint32_t fi = 0; fi < ut.fields.size(); ++fi) {
          if (ut.fields[fi].name == e->elem_names[0]) { fidx = fi; break; }
        }
        if (fidx == UINT32_MAX) {
          fail(e->loc, "union '" + ut.name + "' has no field '" + e->elem_names[0] + "'");
          return ei;
        }
        uint32_t ftid = ut.fields[fidx].type_id;
        expr_info fi_info = check_expr(e->elems[0].get(), ftid);
        if (!ok()) return ei;
        if (!types_assignable(fi_info.type_id, ftid)) {
          fail(e->elems[0]->loc, "union field '" + e->elem_names[0] + "' initializer type mismatch");
          return ei;
        }
        ei.type_id = target_tid;
        ei.is_union_field = true;
        ei.field_index = fidx;
        ei.target_elem_tid = ftid;
        return record_expr(e, ei);
      }
      if (res_.types[target_tid].kind == sem_type_kind::class_t) {
        bool saved_dc = direct_ctor_ctx_;
        direct_ctor_ctx_ = false;
        bool ok_c = check_class_construct(e, target_tid, ei);
        direct_ctor_ctx_ = saved_dc;
        if (!ok_c) return ei;
        return record_expr(e, ei);
      }
      if (res_.types[target_tid].kind != sem_type_kind::tuple_t) {
        fail(e->loc, "explicit T{...} construction requires a class or tuple type, got " +
                     res_.types[target_tid].name);
        return ei;
      }
      expected_tid = target_tid;
      [[fallthrough]];
    }

    case expr_kind::tuple_lit: {
      bool allow_custom = direct_ctor_ctx_;
      direct_ctor_ctx_ = false;

      // Fixed array construction when expected_tid is array(T, N) (supports `...tup` spread!)
      if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::array_t) {
        const auto &at = res_.types[expected_tid];
        if (e->elems.empty()) {
          if (!check_implicit_default(expected_tid, e->loc)) return ei;
          ei.type_id = expected_tid;
          ei.is_array_lit = true;
          return record_expr(e, ei);
        }
        size_t total_elems = 0;
        for (size_t i = 0; i < e->elems.size(); ++i) {
          if (e->elems[i]->kind == expr_kind::spread) {
            expr_info si = check_expr(e->elems[i]->lhs.get(), UINT32_MAX);
            if (!ok()) return ei;
            const auto &st = res_.types[si.type_id];
            if (st.kind != sem_type_kind::tuple_t) {
              fail(e->elems[i]->loc, "spread '...' in array literal requires a tuple, got " + st.name);
              return ei;
            }
            record_expr(e->elems[i].get(), si);
            for (const auto &f : st.fields) {
              if (!types_assignable(f.type_id, at.elem_type_id)) {
                fail(e->elems[i]->loc, "spread element type mismatch in array literal");
                return ei;
              }
              total_elems++;
            }
          } else {
            expr_info ai = check_expr(e->elems[i].get(), at.elem_type_id);
            if (!ok()) return ei;
            if (!types_assignable(ai.type_id, at.elem_type_id)) {
              fail(e->elems[i]->loc, "array element type mismatch");
              return ei;
            }
            if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, at.elem_type_id)) return ei;
            total_elems++;
          }
        }
        if (total_elems != at.array_len) {
          fail(e->loc, "array initializer length mismatch: expected " +
                       std::to_string(at.array_len) + ", got " + std::to_string(total_elems));
          return ei;
        }
        ei.type_id = expected_tid;
        ei.is_array_lit = true;
        return record_expr(e, ei);
      }

      // Union construction: `{}` (zero-init) or `{field := val}` (single active field init)
      if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::union_t) {
        const auto &ut = res_.types[expected_tid];
        if (e->elems.empty()) {
          ei.type_id = expected_tid;
          ei.is_tuple_ctor = true;
          return record_expr(e, ei);
        }
        if (e->elems.size() != 1 || e->elem_names.empty() || e->elem_names[0].empty()) {
          fail(e->loc, "union initializer for '" + ut.name + "' must be empty '{}' or name exactly one field '{field := val}'");
          return ei;
        }
        uint32_t fidx = UINT32_MAX;
        for (uint32_t fi = 0; fi < ut.fields.size(); ++fi) {
          if (ut.fields[fi].name == e->elem_names[0]) { fidx = fi; break; }
        }
        if (fidx == UINT32_MAX) {
          fail(e->loc, "union '" + ut.name + "' has no field '" + e->elem_names[0] + "'");
          return ei;
        }
        uint32_t ftid = ut.fields[fidx].type_id;
        expr_info fi_info = check_expr(e->elems[0].get(), ftid);
        if (!ok()) return ei;
        if (!types_assignable(fi_info.type_id, ftid)) {
          fail(e->elems[0]->loc, "union field '" + e->elem_names[0] + "' initializer type mismatch: expected " +
                                 res_.types[ftid].name + ", got " + res_.types[fi_info.type_id].name);
          return ei;
        }
        ei.type_id = expected_tid;
        ei.is_union_field = true;
        ei.field_index = fidx;
        ei.target_elem_tid = ftid;
        return record_expr(e, ei);
      }

      if (e->elems.empty() && expected_tid != UINT32_MAX &&
          res_.types[expected_tid].kind == sem_type_kind::variant_t) {
        if (find_variant_alt(expected_tid, tid_unit_) < 0) {
          const auto &alts = res_.types[expected_tid].variant_alts;
          if (allow_custom && alts.size() == 2 && alts[1] == tid_err_ &&
              res_.types[alts[0]].default_ctor_returns_error) {
            if (!check_class_construct(e, alts[0], ei)) return ei;
            return record_expr(e, ei);
          }
          fail(e->loc, "cannot default-construct a variant without a void alternative; specify an alternative explicitly");
          return ei;
        }
        ei.type_id = tid_unit_;
        ei.is_tuple_ctor = true;
        return record_expr(e, ei);
      }

      // Class construction (including direct `variant(C, error) = {...}` for fallible ctor!)
      uint32_t target_cls = UINT32_MAX;
      if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::class_t) {
        target_cls = expected_tid;
      } else if (allow_custom && expected_tid != UINT32_MAX &&
                 res_.types[expected_tid].kind == sem_type_kind::variant_t) {
        for (uint32_t atid : res_.types[expected_tid].variant_alts) {
          if (res_.types[atid].kind == sem_type_kind::class_t) {
            target_cls = atid;
            break;
          }
        }
      }
      if (target_cls != UINT32_MAX) {
        if (!check_class_construct(e, target_cls, ei)) return ei;
        return record_expr(e, ei);
      }

      // Default construction for scalar from `{}` when expected_tid is scalar/variant(unit)
      if (e->elems.empty() && expected_tid != UINT32_MAX) {
        if (res_.types[expected_tid].kind == sem_type_kind::ref_t) {
          fail(e->loc, "cannot default-construct non-null reference type '" + res_.types[expected_tid].name + "'");
          return ei;
        }
        if (!check_implicit_default(expected_tid, e->loc)) return ei;
        ei.type_id = expected_tid;
        ei.is_tuple_ctor = true;
        return record_expr(e, ei);
      }

      bool has_named = false;
      bool has_positional = false;
      for (size_t i = 0; i < e->elems.size(); ++i) {
        if (i < e->elem_names.size() && !e->elem_names[i].empty()) has_named = true;
        else has_positional = true;
      }
      if (has_named && has_positional) {
        fail(e->loc, "cannot mix named and positional elements in tuple literal");
        return ei;
      }
      const sem_type *target = expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::tuple_t
                                  ? &res_.types[expected_tid] : nullptr;
      if (target && has_named && target->is_named_tuple) {
        ei.field_arg_indices.assign(target->fields.size(), UINT32_MAX);
      }
      std::vector<uint32_t> elem_tids;
      std::set<std::string> seen_names;
      size_t out_idx = 0;
      for (size_t i = 0; i < e->elems.size(); ++i) {
        if (e->elems[i]->kind == expr_kind::spread) {
          if (has_named) {
            fail(e->elems[i]->loc, "spread '...' cannot be mixed with named tuple elements");
            return ei;
          }
          expr_info si = check_expr(e->elems[i]->lhs.get(), UINT32_MAX);
          if (!ok()) return ei;
          const auto &st = res_.types[si.type_id];
          if (st.kind != sem_type_kind::tuple_t) {
            fail(e->elems[i]->loc, "spread '...' requires a tuple expression, got " + st.name);
            return ei;
          }
          record_expr(e->elems[i].get(), si);
          for (const auto &f : st.fields) {
            elem_tids.push_back(f.type_id);
            out_idx++;
          }
          continue;
        }
        if (has_named && !seen_names.insert(e->elem_names[i]).second) {
          fail(e->elems[i]->loc, "duplicate field name '" + e->elem_names[i] + "' in named tuple");
          return ei;
        }
        uint32_t sub_exp = UINT32_MAX;
        if (target && has_named && target->is_named_tuple) {
          const auto &name = e->elem_names[i];
          const auto &fields = target->fields;
          auto it = std::find_if(fields.begin(), fields.end(), [&](const auto &f) { return f.name == name; });
          if (it == fields.end()) {
            fail(e->elems[i]->loc, "unknown tuple field '" + name + "'");
            return ei;
          }
          ei.field_arg_indices[it - fields.begin()] = static_cast<uint32_t>(i);
          sub_exp = it->type_id;
        } else if (target && out_idx < target->fields.size()) {
          sub_exp = target->fields[out_idx].type_id;
        }
        expr_info ai = check_expr(e->elems[i].get(), sub_exp);
        if (!ok()) return ei;
        uint32_t dst_tid = (sub_exp != UINT32_MAX) ? sub_exp : ai.type_id;
        if (!types_assignable(ai.type_id, dst_tid)) {
          fail(e->elems[i]->loc, "tuple initializer type mismatch: expected " + res_.types[dst_tid].name +
                               ", got " + res_.types[ai.type_id].name);
          return ei;
        }
        if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, dst_tid)) return ei;
        elem_tids.push_back(dst_tid);
        out_idx++;
      }
      if (target) {
        if (elem_tids.size() != target->fields.size()) {
          fail(e->loc, "tuple initializer arity mismatch for " + target->name);
          return ei;
        }
        for (size_t i = 0; i < elem_tids.size(); ++i) {
          size_t arg = ei.field_arg_indices.empty() ? i : ei.field_arg_indices[i];
          if (arg >= elem_tids.size() || !types_assignable(elem_tids[arg], target->fields[i].type_id)) {
            fail(e->loc, "tuple initializer type mismatch for field '" + target->fields[i].name + "'");
            return ei;
          }
        }
        ei.type_id = expected_tid;
      } else {
        ei.type_id = has_named ? intern_named_tuple_type(elem_tids, e->elem_names)
                               : intern_tuple_type(elem_tids);
      }
      return record_expr(e, ei);
    }

    case expr_kind::unary: {
      if (e->op == token_kind::minus && e->lhs && e->lhs->kind == expr_kind::int_lit) {
        negated_literal_ = e->lhs.get();
      }
      expr_info li = check_expr(e->lhs.get(), expected_tid);
      negated_literal_ = nullptr;
      if (!ok()) return ei;
      uint32_t eff_ltid = strip_ref(li.type_id);
      if (res_.types[eff_ltid].kind == sem_type_kind::class_t) {
        std::string opm = op_method_name(e->op, true);
        if (!opm.empty()) {
          std::string mkey = res_.types[eff_ltid].name + "::" + opm;
          auto mit = methods_.find(mkey);
          if (mit != methods_.end()) {
            res_.functions[mit->second].is_used = true;
            const sem_fn sm = res_.functions[mit->second];
            if (cur_fn_is_pure_ && !sm.is_pure) {
              fail(e->loc, "pure function cannot call non-pure operator '" + mkey + "'");
              return ei;
            }
            if (sm.is_unsafe && unsafe_depth_ == 0) {
              fail(e->loc, "calling unsafe operator '" + mkey + "' requires an 'unsafe' block or 'unsafe fn'");
              return ei;
            }
            if (sm.params.size() != 1 || !sm.params[0].is_this) {
              fail(e->loc, "unary operator '" + mkey + "' must take only 'this'");
              return ei;
            }
            if (sm.params[0].is_mut && !check_lvalue_mutable(e->lhs.get())) return ei;
            ei.type_id = sm.ret_type_id;
            ei.is_op_overload = true;
            ei.resolved_symbol = sm.elf_symbol;
            return record_expr(e, ei);
          }
        }
      }
      if (e->op == token_kind::minus) {
        if (!is_numeric_type(res_.types[eff_ltid].kind)) {
          fail(e->loc, "unary '-' requires numeric operand");
          return ei;
        }
        ei.type_id = eff_ltid;
        ct_int::kind nk{};
        if (li.is_const_int && ct_int_kind_of(eff_ltid, nk)) {
          int64_t v = 0;
          if (ct_int::negate(li.const_int, nk, v) == ct_int::status::ok) {
            ei.is_const_int = true;
            ei.const_int = v;
          }
        }
        if (li.is_const_float) { ei.is_const_float = true; ei.const_float = -li.const_float; }
        return record_expr(e, ei);
      }
      if (e->op == token_kind::bang) {
        if (eff_ltid != tid_bool_) {
          fail(e->loc, "unary '!' requires explicit 'bool' operand");
          return ei;
        }
        ei.type_id = tid_bool_;
        if (li.is_const_bool) { ei.is_const_bool = true; ei.const_bool = !li.const_bool; }
        return record_expr(e, ei);
      }
      if (e->op == token_kind::tilde) {
        const auto &lt = res_.types[eff_ltid];
        if (is_int_type(lt.kind)) {
          ei.type_id = eff_ltid;
          ct_int::kind nk{};
          int64_t v = 0;
          if (li.is_const_int && ct_int_kind_of(eff_ltid, nk) &&
              ct_int::bit_not(li.const_int, nk, v) == ct_int::status::ok) {
            ei.is_const_int = true;
            ei.const_int = v;
          }
          return record_expr(e, ei);
        }
        if ((lt.kind == sem_type_kind::enum_t && lt.is_flags_enum) ||
            lt.kind == sem_type_kind::flags_t) {
          uint32_t etid = (lt.kind == sem_type_kind::enum_t) ? eff_ltid : lt.elem_type_id;
          uint32_t ftid = intern_flags_type(etid, e->loc);
          if (!ok()) return ei;
          uint64_t mask = res_.types[etid].all_flags_mask;
          ei.type_id = ftid;
          ei.enum_tid = etid;
          if (li.is_const_int) {
            ei.is_const_int = true;
            ei.const_int = static_cast<int64_t>((~static_cast<uint64_t>(li.const_int)) & mask);
          }
          return record_expr(e, ei);
        }
        fail(e->loc, "unary '~' requires integer or flags(E) operand, got " + lt.name);
        return ei;
      }
      fail(e->loc, "unsupported unary operator");
      return ei;
    }

    case expr_kind::in_op: {
      expr_info li = check_expr(e->lhs.get(), UINT32_MAX);
      if (!ok()) return ei;
      expr_info ri = check_expr(e->rhs.get(), UINT32_MAX);
      if (!ok()) return ei;
      const auto &rt = res_.types[ri.type_id];
      if (rt.kind != sem_type_kind::flags_t) {
        fail(e->rhs->loc, "'in' operator requires a flags(E) right-hand operand, got " + rt.name);
        return ei;
      }
      if (li.type_id != rt.elem_type_id && li.type_id != ri.type_id) {
        fail(e->lhs->loc, "'in' operator left-hand operand must be " +
                          res_.types[rt.elem_type_id].name + " or " + rt.name +
                          ", got " + res_.types[li.type_id].name);
        return ei;
      }
      ei.type_id = tid_bool_;
      ei.enum_tid = rt.elem_type_id;
      if (li.is_const_int && ri.is_const_int) {
        uint64_t lv = static_cast<uint64_t>(li.const_int);
        uint64_t rv = static_cast<uint64_t>(ri.const_int);
        ei.is_const_bool = true;
        ei.const_bool = ((rv & lv) == lv);
      }
      return record_expr(e, ei);
    }

    case expr_kind::ternary: {
      expr_info ci = check_expr(e->lhs.get(), tid_bool_);
      if (!ok()) return ei;
      if (ci.type_id != tid_bool_) {
        fail(e->lhs->loc, "ternary condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
        return ei;
      }
      if (ci.is_const_bool) {
        expr_info chosen = check_expr(ci.const_bool ? e->rhs.get() : e->else_expr.get(), expected_tid);
        if (!ok()) return ei;
        chosen.ternary_const_taken = ci.const_bool ? 1 : 2;
        return record_expr(e, chosen);
      }
      expr_info ti = check_expr(e->rhs.get(), expected_tid);
      if (!ok()) return ei;
      expr_info fi = check_expr(e->else_expr.get(), expected_tid != UINT32_MAX ? expected_tid : ti.type_id);
      if (!ok()) return ei;
      if (ti.type_id != fi.type_id) {
        if (e->rhs->kind == expr_kind::int_lit && is_int_type(res_.types[fi.type_id].kind)) {
          ti = check_expr(e->rhs.get(), fi.type_id);
        } else if (e->rhs->kind == expr_kind::float_lit && is_float_type(res_.types[fi.type_id].kind)) {
          ti = check_expr(e->rhs.get(), fi.type_id);
        } else if (e->else_expr->kind == expr_kind::int_lit && is_int_type(res_.types[ti.type_id].kind)) {
          fi = check_expr(e->else_expr.get(), ti.type_id);
        } else if (e->else_expr->kind == expr_kind::float_lit && is_float_type(res_.types[ti.type_id].kind)) {
          fi = check_expr(e->else_expr.get(), ti.type_id);
        } else if (expected_tid != UINT32_MAX &&
                   types_assignable(ti.type_id, expected_tid) &&
                   types_assignable(fi.type_id, expected_tid)) {
          ti.type_id = expected_tid;
          fi.type_id = expected_tid;
        } else if (types_assignable(ti.type_id, fi.type_id)) {
          ti.type_id = fi.type_id;
        } else if (types_assignable(fi.type_id, ti.type_id)) {
          fi.type_id = ti.type_id;
        } else {
          fail(e->loc, "ternary branches have incompatible types: " +
                       res_.types[ti.type_id].name + " vs " + res_.types[fi.type_id].name);
          return ei;
        }
      }
      ei.type_id = ti.type_id;
      ei.ternary_const_taken = 0;
      return record_expr(e, ei);
    }

    case expr_kind::or_else: {
      expr_info li = check_expr(e->lhs.get(), UINT32_MAX);
      if (!ok()) return ei;
      const auto &lt = res_.types[li.type_id];
      bool is_bare_err = (lt.kind == sem_type_kind::error_t);
      bool is_void_opt = false;
      uint32_t ok_tid = tid_unit_;
      uint32_t ok_alt = 0, err_alt = 0;
      if (is_bare_err) {
        ok_tid = tid_unit_;
      } else if (lt.kind == sem_type_kind::variant_t && lt.variant_alts.size() == 2) {
        if (lt.variant_alts[0] == tid_err_) { err_alt = 0; ok_alt = 1; ok_tid = lt.variant_alts[1]; }
        else if (lt.variant_alts[1] == tid_err_) { err_alt = 1; ok_alt = 0; ok_tid = lt.variant_alts[0]; }
        else if (lt.variant_alts[0] == tid_unit_) { err_alt = 0; ok_alt = 1; ok_tid = lt.variant_alts[1]; is_void_opt = true; }
        else if (lt.variant_alts[1] == tid_unit_) { err_alt = 1; ok_alt = 0; ok_tid = lt.variant_alts[0]; is_void_opt = true; }
        else {
          fail(e->lhs->loc, "'or' requires 'error', 'variant(T, error)', or 'variant(T, void)', got " + lt.name);
          return ei;
        }
      } else {
        fail(e->lhs->loc, "'or' requires 'error', 'variant(T, error)', or 'variant(T, void)', got " + lt.name);
        return ei;
      }
      ei.or_src_tid = li.type_id;
      ei.or_src_is_bare_err = is_bare_err;
      ei.or_src_is_void_opt = is_void_opt;
      ei.or_ok_alt = ok_alt;
      ei.or_err_alt = err_alt;
      ei.type_id = ok_tid;

      // Bind `err : error` inside the `or` handler scope (unless source is `variant(T, void)`)
      scopes_.emplace_back();
      if (!is_void_opt) {
        scopes_.back()["err"] = make_var_binding(tid_err_, false);
      }

      if (e->or_is_return) {
        if (defer_depth_ > 0) {
          scopes_.pop_back();
          fail(e->loc, "'or return' is not allowed inside 'defer' / 'errdefer'");
          return ei;
        }
        if (cur_is_test_) {
          scopes_.pop_back();
          fail(e->loc, "'or return' is not allowed directly inside a test block");
          return ei;
        }
        if (!e->rhs) {
          if (is_void_opt) {
            if (cur_ret_type_ != tid_unit_) {
              scopes_.pop_back();
              fail(e->loc, "'or return' on variant(T, void) requires explicit return expression for function returning " +
                           res_.types[cur_ret_type_].name);
              return ei;
            }
          } else if (!types_assignable(tid_err_, cur_ret_type_)) {
            scopes_.pop_back();
            fail(e->loc, "'or return' cannot return 'error' from function returning " +
                         res_.types[cur_ret_type_].name);
            return ei;
          }
        } else {
          expr_info ri = check_expr(e->rhs.get(), cur_ret_type_);
          if (!ok()) { scopes_.pop_back(); return ei; }
          if (!types_assignable(ri.type_id, cur_ret_type_)) {
            scopes_.pop_back();
            fail(e->rhs->loc, "'or return' type mismatch: expected " +
                              res_.types[cur_ret_type_].name + ", got " + res_.types[ri.type_id].name);
            return ei;
          }
          if (!prepare_assignment_coercion(e->rhs.get(), ri.type_id, cur_ret_type_)) {
            scopes_.pop_back();
            return ei;
          }
        }
        scopes_.pop_back();
        return record_expr(e, ei);
      }

      if (e->or_is_block) {
        if (block_always_exits(e->or_body)) {
          for (const auto &bs : e->or_body) {
            if (!check_stmt(bs.get())) { scopes_.pop_back(); return ei; }
          }
          scopes_.pop_back();
          return record_expr(e, ei);
        }
        if (is_bare_err || e == or_discarded_) {
          for (const auto &bs : e->or_body) {
            if (!check_stmt(bs.get())) { scopes_.pop_back(); return ei; }
          }
          ei.type_id = tid_unit_; // a discarded success value is dropped where it is produced
          scopes_.pop_back();
          return record_expr(e, ei);
        }
        if (e->or_body.empty() || e->or_body.back()->kind != stmt_kind::expr_stmt) {
          scopes_.pop_back();
          fail(e->loc, "'or { ... }' block must either exit (return/break/continue) or end with a fallback value of type " +
                       res_.types[ok_tid].name);
          return ei;
        }
        for (size_t k = 0; k + 1 < e->or_body.size(); ++k) {
          if (!check_stmt(e->or_body[k].get())) { scopes_.pop_back(); return ei; }
        }
        const expr *yield_e = e->or_body.back()->expr1.get();
        uint32_t y_exp = (res_.types[ok_tid].kind == sem_type_kind::ref_t)
                             ? res_.types[ok_tid].elem_type_id
                             : ok_tid;
        expr_info yi = check_expr(yield_e, y_exp);
        if (!ok()) { scopes_.pop_back(); return ei; }
        if (res_.types[ok_tid].kind == sem_type_kind::ref_t &&
            res_.types[yi.type_id].kind != sem_type_kind::ref_t &&
            !is_addressable_lvalue(yield_e)) {
          ok_tid = res_.types[ok_tid].elem_type_id;
          ei.type_id = ok_tid;
        }
        if (!types_assignable(yi.type_id, ok_tid)) {
          scopes_.pop_back();
          fail(yield_e->loc, "'or { ... }' fallback type mismatch: expected " +
                             res_.types[ok_tid].name + ", got " + res_.types[yi.type_id].name);
          return ei;
        }
        if (!prepare_assignment_coercion(yield_e, yi.type_id, ok_tid)) {
          scopes_.pop_back();
          return ei;
        }
        ei.or_block_yield_expr = yield_e;
        scopes_.pop_back();
        return record_expr(e, ei);
      }

      // `expr or fallback_expr`
      if (is_bare_err) {
        scopes_.pop_back();
        fail(e->loc, "bare 'error' only supports 'or return ...' or 'or { ... }'");
        return ei;
      }
      uint32_t fb_exp = (res_.types[ok_tid].kind == sem_type_kind::ref_t)
                            ? res_.types[ok_tid].elem_type_id
                            : ok_tid;
      expr_info fi = check_expr(e->rhs.get(), fb_exp);
      if (!ok()) { scopes_.pop_back(); return ei; }
      if (res_.types[ok_tid].kind == sem_type_kind::ref_t &&
          res_.types[fi.type_id].kind != sem_type_kind::ref_t &&
          !is_addressable_lvalue(e->rhs.get())) {
        // Non-addressable fallback value (e.g. `map.get(k) or -1`) auto-derefs `ref T` -> `T`
        ok_tid = res_.types[ok_tid].elem_type_id;
        ei.type_id = ok_tid;
      }
      if (!types_assignable(fi.type_id, ok_tid)) {
        scopes_.pop_back();
        fail(e->rhs->loc, "'or' fallback type mismatch: expected " +
                          res_.types[ok_tid].name + ", got " + res_.types[fi.type_id].name);
        return ei;
      }
      if (!prepare_assignment_coercion(e->rhs.get(), fi.type_id, ok_tid)) {
        scopes_.pop_back();
        return ei;
      }
      scopes_.pop_back();
      return record_expr(e, ei);
    }

    case expr_kind::binary: {
      bool is_cmp = (e->op == token_kind::eq_eq || e->op == token_kind::bang_eq ||
                     e->op == token_kind::lt || e->op == token_kind::lt_eq ||
                     e->op == token_kind::gt || e->op == token_kind::gt_eq);
      bool is_logic = (e->op == token_kind::amp_amp || e->op == token_kind::pipe_pipe);

      uint32_t lhs_exp = is_logic ? tid_bool_ : (is_cmp ? UINT32_MAX : expected_tid);
      expr_info li = check_expr(e->lhs.get(), lhs_exp);
      if (!ok()) return ei;
      uint32_t eff_ltid = strip_ref(li.type_id);

      // Class operator overloading: `a + b` -> `a.operator+(b)`, etc.
      if (!is_logic && res_.types[eff_ltid].kind == sem_type_kind::class_t) {
        std::string opm = op_method_name(e->op, false);
        if (!opm.empty()) {
          std::string mkey = res_.types[eff_ltid].name + "::" + opm;
          auto mit = methods_.find(mkey);
          if (mit == methods_.end()) {
            fail(e->loc, "class '" + res_.types[eff_ltid].name + "' does not define '" + opm + "'");
            return ei;
          }
          res_.functions[mit->second].is_used = true;
          const sem_fn sm = res_.functions[mit->second];
          if (cur_fn_is_pure_ && !sm.is_pure) {
            fail(e->loc, "pure function cannot call non-pure operator '" + mkey + "'");
            return ei;
          }
          if (sm.is_unsafe && unsafe_depth_ == 0) {
            fail(e->loc, "calling unsafe operator '" + mkey + "' requires an 'unsafe' block or 'unsafe fn'");
            return ei;
          }
          if (sm.params.size() != 2 || !sm.params[0].is_this) {
            fail(e->loc, "binary operator '" + mkey + "' must take (this, rhs)");
            return ei;
          }
          if (sm.params[0].is_mut && !check_lvalue_mutable(e->lhs.get())) return ei;
          uint32_t pt = sm.params[1].type_id;
          expr_info ri = check_expr(e->rhs.get(), pt);
          if (!ok()) return ei;
          if (!types_assignable(ri.type_id, pt)) {
            fail(e->loc, "argument type mismatch calling '" + mkey + "': expected " +
                         res_.types[pt].name + ", got " + res_.types[ri.type_id].name);
            return ei;
          }
          bool by_ptr = sm.params[1].is_this;
          if (!by_ptr && !prepare_assignment_coercion(e->rhs.get(), ri.type_id, pt)) return ei;
          ei.type_id = sm.ret_type_id;
          ei.is_op_overload = true;
          ei.resolved_symbol = sm.elf_symbol;
          ei.runtime_arg_is_mut.push_back(by_ptr);
          return record_expr(e, ei);
        }
      }

      // If LHS was an untyped literal and RHS has a concrete type, adapt; else pass eff_ltid
      expr_info ri = check_expr(e->rhs.get(), is_logic ? tid_bool_ : eff_ltid);
      if (!ok()) return ei;
      uint32_t eff_rtid = strip_ref(ri.type_id);

      if (is_logic) {
        if (eff_ltid != tid_bool_ || eff_rtid != tid_bool_) {
          fail(e->loc, "logical operator requires explicit 'bool' operands");
          return ei;
        }
        ei.type_id = tid_bool_;
        if (li.is_const_bool && ri.is_const_bool) {
          ei.is_const_bool = true;
          ei.const_bool = (e->op == token_kind::amp_amp) ? (li.const_bool && ri.const_bool)
                                                         : (li.const_bool || ri.const_bool);
        }
        return record_expr(e, ei);
      }

      // Bitwise ops on `enum flags` and `flags(E)` -> always produce `flags(E)`!
      if (e->op == token_kind::pipe || e->op == token_kind::amp || e->op == token_kind::caret) {
        const auto &lt = res_.types[eff_ltid];
        const auto &rt = res_.types[eff_rtid];
        auto flag_enum_of = [&](const sem_type &t, uint32_t tid) -> uint32_t {
          if (t.kind == sem_type_kind::enum_t && t.is_flags_enum) return tid;
          if (t.kind == sem_type_kind::flags_t) return t.elem_type_id;
          return UINT32_MAX;
        };
        uint32_t le = flag_enum_of(lt, eff_ltid);
        uint32_t re = flag_enum_of(rt, eff_rtid);
        if (le != UINT32_MAX || re != UINT32_MAX) {
          if (le == UINT32_MAX || re == UINT32_MAX || le != re) {
            fail(e->loc, "bitwise flag operator requires matching enum flags types: " +
                         lt.name + " vs " + rt.name);
            return ei;
          }
          uint32_t ftid = intern_flags_type(le, e->loc);
          if (!ok()) return ei;
          ei.type_id = ftid;
          ei.enum_tid = le;
          if (li.is_const_int && ri.is_const_int) {
            uint64_t a = static_cast<uint64_t>(li.const_int);
            uint64_t b = static_cast<uint64_t>(ri.const_int);
            uint64_t r = (e->op == token_kind::pipe) ? (a | b) :
                         (e->op == token_kind::amp)  ? (a & b) : (a ^ b);
            ei.is_const_int = true;
            ei.const_int = static_cast<int64_t>(r);
          }
          return record_expr(e, ei);
        }
      }

      if (eff_ltid != eff_rtid) {
        // Allow untyped literal on LHS to adopt RHS concrete type, or `E` <-> `flags(E)` equality
        if (e->lhs->kind == expr_kind::int_lit && is_int_type(res_.types[eff_rtid].kind)) {
          li = check_expr(e->lhs.get(), eff_rtid);
          eff_ltid = strip_ref(li.type_id);
        } else if (e->lhs->kind == expr_kind::float_lit && is_float_type(res_.types[eff_rtid].kind)) {
          li = check_expr(e->lhs.get(), eff_rtid);
          eff_ltid = strip_ref(li.type_id);
        } else if (e->lhs->kind == expr_kind::null_lit &&
                   res_.types[eff_rtid].kind == sem_type_kind::fn_ptr_t) {
          li = check_expr(e->lhs.get(), eff_rtid);
          eff_ltid = strip_ref(li.type_id);
        } else if (e->rhs->kind == expr_kind::null_lit &&
                   res_.types[eff_ltid].kind == sem_type_kind::fn_ptr_t) {
          ri = check_expr(e->rhs.get(), eff_ltid);
          eff_rtid = strip_ref(ri.type_id);
        } else if ((e->op == token_kind::eq_eq || e->op == token_kind::bang_eq) &&
                   ((res_.types[eff_ltid].kind == sem_type_kind::flags_t &&
                     res_.types[eff_ltid].elem_type_id == eff_rtid) ||
                    (res_.types[eff_rtid].kind == sem_type_kind::flags_t &&
                     res_.types[eff_rtid].elem_type_id == eff_ltid))) {
          // Allow `flags(E) == E` / `E == flags(E)` comparison
        } else {
          fail(e->loc, "binary operator requires matching explicit types: " +
                       res_.types[eff_ltid].name + " vs " + res_.types[eff_rtid].name);
          return ei;
        }
      }

      if (is_cmp) {
        if ((e->op == token_kind::eq_eq || e->op == token_kind::bang_eq) &&
            res_.types[eff_ltid].kind == sem_type_kind::view_t &&
            (res_.types[eff_ltid].elem_type_id == tid_u8_ ||
             is_char_type(res_.types[res_.types[eff_ltid].elem_type_id].kind))) {
          ei.type_id = tid_bool_;
          ei.target_elem_tid = res_.types[eff_ltid].elem_type_id;
          if (li.is_const_str && ri.is_const_str) {
            ei.is_const_bool = true;
            ei.const_bool = (e->op == token_kind::eq_eq) ? (li.const_str == ri.const_str)
                                                         : (li.const_str != ri.const_str);
          } else {
            ei.builtin = (e->op == token_kind::eq_eq) ? expr_builtin_op::str_eq
                                                      : expr_builtin_op::str_ne;
          }
          return record_expr(e, ei);
        }
        ei.type_id = tid_bool_;
        ct_int::kind ck{};
        if (li.is_const_int && ri.is_const_int && ct_int_kind_of(eff_ltid, ck)) {
          ei.is_const_bool = true;
          ct_int::cmp c = ct_int::cmp::eq;
          switch (e->op) {
            case token_kind::eq_eq:   c = ct_int::cmp::eq; break;
            case token_kind::bang_eq: c = ct_int::cmp::ne; break;
            case token_kind::lt:      c = ct_int::cmp::lt; break;
            case token_kind::lt_eq:   c = ct_int::cmp::le; break;
            case token_kind::gt:      c = ct_int::cmp::gt; break;
            case token_kind::gt_eq:   c = ct_int::cmp::ge; break;
            default: break;
          }
          ei.const_bool = ct_int::compare(c, li.const_int, ri.const_int, ck);
        } else if (li.is_const_bool && ri.is_const_bool) {
          ei.is_const_bool = true;
          ei.const_bool = (e->op == token_kind::eq_eq) ? (li.const_bool == ri.const_bool)
                                                       : (li.const_bool != ri.const_bool);
        }
        return record_expr(e, ei);
      }

      if (!is_numeric_type(res_.types[eff_ltid].kind)) {
        fail(e->loc, "arithmetic operator requires numeric operands");
        return ei;
      }
      ei.type_id = eff_ltid;
      // Compile-time constant folding
      ct_int::kind ak{};
      if (li.is_const_int && ri.is_const_int && ct_int_kind_of(eff_ltid, ak)) {
        bool known = true;
        ct_int::op o = ct_int::op::add;
        switch (e->op) {
          case token_kind::plus:    o = ct_int::op::add; break;
          case token_kind::minus:   o = ct_int::op::sub; break;
          case token_kind::star:    o = ct_int::op::mul; break;
          case token_kind::slash:   o = ct_int::op::div; break;
          case token_kind::percent: o = ct_int::op::rem; break;
          case token_kind::amp:     o = ct_int::op::band; break;
          case token_kind::pipe:    o = ct_int::op::bor; break;
          case token_kind::caret:   o = ct_int::op::bxor; break;
          case token_kind::shl:     o = ct_int::op::shl; break;
          case token_kind::shr:     o = ct_int::op::shr; break;
          default: known = false; break;
        }
        int64_t v = 0;
        ct_int::status cs = known ? ct_int::binop(o, li.const_int, ri.const_int, ak, v)
                                  : ct_int::status::not_representable;
        if (cs == ct_int::status::ok) {
          ei.is_const_int = true;
          ei.const_int = v;
        } else if (known && cs != ct_int::status::not_representable) {
          // The same operation traps at run time: a constant expression that always traps is an error.
          fail(e->loc, std::string(ct_int::message(cs)) + " (" + res_.types[eff_ltid].name + ")");
          return ei;
        }
      } else if (li.is_const_float && ri.is_const_float) {
        ei.is_const_float = true;
        switch (e->op) {
          case token_kind::plus:  ei.const_float = li.const_float + ri.const_float; break;
          case token_kind::minus: ei.const_float = li.const_float - ri.const_float; break;
          case token_kind::star:  ei.const_float = li.const_float * ri.const_float; break;
          case token_kind::slash: ei.const_float = li.const_float / ri.const_float; break;
          default: ei.is_const_float = false; break;
        }
      }
      return record_expr(e, ei);
    }

    case expr_kind::is_type: {
      // `lhs is TargetType`:
      //   - runtime tag test if `lhs` has type `variant(...)`
      //   - compile-time bool if `lhs` is a `type` parameter, type name, or non-variant value!
      uint32_t lhs_tid = UINT32_MAX;
      bool lhs_is_type_param = false;
      if (is_type_expr_arg(e->lhs.get())) {
        lhs_tid = resolve_expr_as_type(e->lhs.get());
        lhs_is_type_param = true;
      } else {
        // Special case inside `ctor`: allow reading initialized `this.field` without triggering full-`this` check
      if (cur_in_ctor_ && e->lhs->kind == expr_kind::this_expr) {
        const auto &ct = res_.types[cur_ctor_class_tid_];
        for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
          if (ct.fields[fi].name == e->text) {
            if (fi < cur_ctor_inited_.size() && !cur_ctor_inited_[fi]) {
              fail(e->loc, "read of uninitialized field '" + e->text + "' inside constructor");
              return ei;
            }
            expr_info ti{};
            ti.type_id = cur_ctor_class_tid_;
            record_expr(e->lhs.get(), ti);
            ei.type_id = ct.fields[fi].type_id;
            ei.field_index = fi;
            return record_expr(e, ei);
          }
        }
      }
      expr_info li = check_expr(e->lhs.get(), UINT32_MAX);
        if (!ok()) return ei;
        lhs_tid = li.type_id;
      }
      if (!ok()) return ei;

      const type_expr *tt = e->target_type.get();
      if (!lhs_is_type_param && res_.types[lhs_tid].kind == sem_type_kind::variant_t) {
        uint32_t rhs_tid = resolve_type(tt, cur_owner_class_);
        if (!ok()) return ei;
        int alt_idx = find_variant_alt(lhs_tid, rhs_tid);
        if (alt_idx < 0) {
          fail(e->loc, "type '" + res_.types[rhs_tid].name + "' is not an alternative of " +
                       res_.types[lhs_tid].name);
          return ei;
        }
        ei.type_id = tid_bool_;
        ei.is_runtime_variant_is = true;
        ei.variant_alt_index = static_cast<uint32_t>(alt_idx);
        return record_expr(e, ei);
      }

      bool matched = false;
      if (is_iface_constraint_type(tt)) {
        matched = type_satisfies_constraint(lhs_tid, tt, &cur_ct_types_, &cur_ct_consts_);
      } else {
        uint32_t rhs_tid = resolve_type(tt, cur_owner_class_);
        if (!ok()) return ei;
        matched = (lhs_tid == rhs_tid);
      }
      ei.type_id = tid_bool_;
      ei.is_const_bool = true;
      ei.const_bool = matched;
      return record_expr(e, ei);
    }

    case expr_kind::index: {
      // Compile-time `meta` sequence indexing: `(meta T).fields[0]`, `.methods[0]`, `.params[0]`
      {
        ct_meta_val mv{};
        std::string saved_err = res_.error;
        bool is_m = eval_meta_expr(e, mv);
        if (!ok()) return ei;
        if (is_m) {
          ei.type_id = tid_unit_;
          return record_expr(e, ei);
        }
        res_.error = std::move(saved_err);
      }
      // Special case inside `ctor`: allow reading initialized `this.field` without triggering full-`this` check
      if (cur_in_ctor_ && e->lhs->kind == expr_kind::this_expr) {
        const auto &ct = res_.types[cur_ctor_class_tid_];
        for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
          if (ct.fields[fi].name == e->text) {
            if (fi < cur_ctor_inited_.size() && !cur_ctor_inited_[fi]) {
              fail(e->loc, "read of uninitialized field '" + e->text + "' inside constructor");
              return ei;
            }
            expr_info ti{};
            ti.type_id = cur_ctor_class_tid_;
            record_expr(e->lhs.get(), ti);
            ei.type_id = ct.fields[fi].type_id;
            ei.field_index = fi;
            return record_expr(e, ei);
          }
        }
      }
      expr_info li = check_expr(e->lhs.get(), UINT32_MAX);
      if (!ok()) return ei;
      uint32_t eff_ltid = strip_ref(li.type_id);
      const auto &lt = res_.types[eff_ltid];
      // Class indexing operator overload: `a[k]` -> `operator[]` (const) or `operator[]_mut` (mut)
      if (lt.kind == sem_type_kind::class_t) {
        std::string mkey_ro = lt.name + "::operator[]";
        std::string mkey_rw = lt.name + "::operator[]_mut";
        auto it_ro = methods_.find(mkey_ro);
        auto it_rw = methods_.find(mkey_rw);
        size_t chosen = SIZE_MAX;
        std::string chosen_key;
        if (in_mut_lvalue_ctx_ && it_rw != methods_.end()) {
          chosen = it_rw->second;
          chosen_key = mkey_rw;
        } else if (!in_mut_lvalue_ctx_ && it_ro != methods_.end()) {
          chosen = it_ro->second;
          chosen_key = mkey_ro;
        } else if (it_rw != methods_.end()) {
          chosen = it_rw->second;
          chosen_key = mkey_rw;
        } else if (it_ro != methods_.end()) {
          chosen = it_ro->second;
          chosen_key = mkey_ro;
        } else {
          fail(e->loc, "class '" + lt.name + "' does not define 'operator[]'");
          return ei;
        }
        res_.functions[chosen].is_used = true;
        const sem_fn sm = res_.functions[chosen];
        if (cur_fn_is_pure_ && !sm.is_pure) {
          fail(e->loc, "pure function cannot call non-pure operator '" + chosen_key + "'");
          return ei;
        }
        if (sm.is_unsafe && unsafe_depth_ == 0) {
          fail(e->loc, "calling unsafe operator '" + chosen_key + "' requires an 'unsafe' block or 'unsafe fn'");
          return ei;
        }
        if (sm.params.size() != 2 || !sm.params[0].is_this) {
          fail(e->loc, "index operator '" + chosen_key + "' must take (this, index)");
          return ei;
        }
        if (sm.params[0].is_mut && !check_lvalue_mutable(e->lhs.get())) return ei;
        uint32_t kt = sm.params[1].type_id;
        bool prev_mlc = in_mut_lvalue_ctx_;
        in_mut_lvalue_ctx_ = false;
        expr_info ki = check_expr(e->rhs.get(), kt);
        in_mut_lvalue_ctx_ = prev_mlc;
        if (!ok()) return ei;
        if (!types_assignable(ki.type_id, kt)) {
          fail(e->rhs->loc, "index type mismatch calling '" + chosen_key + "': expected " +
                            res_.types[kt].name + ", got " + res_.types[ki.type_id].name);
          return ei;
        }
        bool by_ptr = sm.params[1].is_this;
        if (!by_ptr && !prepare_assignment_coercion(e->rhs.get(), ki.type_id, kt)) return ei;
        ei.type_id = sm.ret_type_id;
        ei.is_op_overload = true;
        ei.resolved_symbol = sm.elf_symbol;
        ei.runtime_arg_is_mut.push_back(by_ptr);
        return record_expr(e, ei);
      }

      expr_info ri = check_expr(e->rhs.get(), tid_usize_);
      if (!ok()) return ei;
      if (lt.kind == sem_type_kind::tuple_t && ri.is_const_int &&
          is_int_type(res_.types[ri.type_id].kind)) {
        if (ri.const_int < 0 || static_cast<size_t>(ri.const_int) >= lt.fields.size()) {
          fail(e->rhs->loc, "tuple index " + std::to_string(ri.const_int) + " out of bounds (len " +
                            std::to_string(lt.fields.size()) + ")");
          return ei;
        }
        uint32_t fidx = static_cast<uint32_t>(ri.const_int);
        ei.type_id = lt.fields[fidx].type_id;
        ei.target_elem_tid = ei.type_id;
        ei.field_index = fidx;
        ei.is_tuple_const_index = true;
        if (li.tavl_val) {
          const tavl_value *child = nullptr;
          if ((li.tavl_val->kind == tavl_kind::object_v ||
               (li.tavl_val->kind == tavl_kind::tuple_v && li.tavl_val->is_named_tuple)) &&
              fidx < li.tavl_val->fields.size()) {
            child = &li.tavl_val->fields[fidx].second;
          } else if ((li.tavl_val->kind == tavl_kind::tuple_v || li.tavl_val->kind == tavl_kind::array_v) &&
                     fidx < li.tavl_val->elems.size()) {
            child = &li.tavl_val->elems[fidx];
          }
          if (child) {
            expr_info tei = make_tavl_expr_info(*child, ei.type_id);
            tei.target_elem_tid = ei.type_id;
            tei.field_index = fidx;
            tei.is_tuple_const_index = true;
            return record_expr(e, tei);
          }
        }
        return record_expr(e, ei);
      }
      if (ri.type_id != tid_usize_) {
        fail(e->rhs->loc, "index expression must be 'usize', got " + res_.types[ri.type_id].name);
        return ei;
      }
      uint32_t elem_tid = UINT32_MAX;
      if (lt.kind == sem_type_kind::view_t || lt.kind == sem_type_kind::array_t) {
        elem_tid = lt.elem_type_id;
        // Compile-time bounds checks when sequence length & index are known at compile time
        if (ri.is_const_int) {
          if (lt.kind == sem_type_kind::array_t) {
            if (ri.const_int < 0 || static_cast<uint64_t>(ri.const_int) >= lt.array_len) {
              fail(e->rhs->loc, "array index " + std::to_string(ri.const_int) +
                                " out of bounds (len " + std::to_string(lt.array_len) + ")");
              return ei;
            }
          } else if (lt.kind == sem_type_kind::view_t && li.is_const_str) {
            size_t slen = (li.str_elem_tid == tid_c16_) ? li.utf16_units.size()
                          : (li.str_elem_tid == tid_c32_) ? li.utf32_units.size()
                                                          : li.const_str.size();
            if (ri.const_int < 0 || static_cast<size_t>(ri.const_int) >= slen) {
              fail(e->rhs->loc, "string literal index " + std::to_string(ri.const_int) +
                                " out of bounds (len " + std::to_string(slen) + ")");
              return ei;
            }
          }
        }
      } else if (!is_homogeneous_tuple(lt, elem_tid)) {
        fail(e->loc, "cannot index into non-view / heterogeneous type " + lt.name +
                     " with non-constant index");
        return ei;
      }
      if (li.tavl_val && li.tavl_val->kind == tavl_kind::array_v && ri.is_const_int &&
          ri.const_int >= 0 && static_cast<size_t>(ri.const_int) < li.tavl_val->elems.size()) {
        expr_info tei = make_tavl_expr_info(li.tavl_val->elems[static_cast<size_t>(ri.const_int)], elem_tid);
        tei.target_elem_tid = elem_tid;
        return record_expr(e, tei);
      }
      if (li.is_module_const && e->lhs->kind == expr_kind::ident &&
          module_const_by_name_.count(e->lhs->text) && ri.is_const_int) {
        const auto &mc = res_.module_consts[module_const_by_name_.at(e->lhs->text)];
        if (mc.is_array && ri.const_int >= 0 &&
            static_cast<size_t>(ri.const_int) < mc.array_elems.size()) {
          const auto &ce = mc.array_elems[static_cast<size_t>(ri.const_int)];
          ei.type_id = elem_tid;
          ei.target_elem_tid = elem_tid;
          if (ce.is_int) { ei.is_const_int = true; ei.const_int = ce.ival; }
          else if (ce.is_float) { ei.is_const_float = true; ei.const_float = ce.fval; }
          else if (ce.is_bool) { ei.is_const_bool = true; ei.const_bool = ce.bval; }
          else if (ce.is_str) { ei.is_const_str = true; ei.const_str = ce.sval; }
          return record_expr(e, ei);
        }
      }
      ei.type_id = elem_tid;
      ei.target_elem_tid = elem_tid;
      return record_expr(e, ei);
    }

    case expr_kind::field: {
      // Compile-time `meta` property / sub-sequence access: `(meta T).name`, `.fields`, `f.offset`, etc.
      {
        ct_meta_val sub_mv{};
        std::string saved_err = res_.error;
        bool is_sub = eval_meta_expr(e, sub_mv);
        if (!ok()) return ei;
        if (is_sub) {
          ei.type_id = tid_unit_;
          return record_expr(e, ei);
        }
        res_.error = saved_err;
        ct_meta_val base_mv{};
        bool is_base_meta = eval_meta_expr(e->lhs.get(), base_mv);
        if (!ok()) return ei;
        if (is_base_meta) {
          if (!eval_meta_value_prop(base_mv, e->text, e->loc, ei)) return ei;
          return record_expr(e, ei);
        }
        res_.error = std::move(saved_err);
      }
      if (e->text == "len" && is_type_expr_arg(e->lhs.get())) {
        fail(e->loc, "a type has no '.len' property, use ta::lenof(T)");
        return ei;
      }
      // Special case inside `ctor`: allow reading initialized `this.field` without triggering full-`this` check
      if (cur_in_ctor_ && e->lhs->kind == expr_kind::this_expr) {
        const auto &ct = res_.types[cur_ctor_class_tid_];
        for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
          if (ct.fields[fi].name == e->text) {
            if (fi < cur_ctor_inited_.size() && !cur_ctor_inited_[fi]) {
              fail(e->loc, "read of uninitialized field '" + e->text + "' inside constructor");
              return ei;
            }
            expr_info ti{};
            ti.type_id = cur_ctor_class_tid_;
            record_expr(e->lhs.get(), ti);
            ei.type_id = ct.fields[fi].type_id;
            ei.field_index = fi;
            return record_expr(e, ei);
          }
        }
      }
      expr_info li = check_expr(e->lhs.get(), UINT32_MAX);
      if (!ok()) return ei;
      uint32_t eff_ltid = strip_ref(li.type_id);
      const auto &lt = res_.types[eff_ltid];
      // Compile-time `.len` on array(T, N) or ANY tuple (homogeneous, vaargs, args, ...)
      if (e->text == "len") {
        if (li.is_const_str && lt.kind == sem_type_kind::view_t && res_.types[lt.elem_type_id].size == 1) {
          // a compile-time byte string: `(meta T).name.len`, `F.len` for `F : const view(u8)`
          ei.type_id = tid_usize_;
          ei.is_const_int = true;
          ei.const_int = static_cast<int64_t>(li.const_str.size());
          ei.is_const_field = true;
          return record_expr(e, ei);
        }
        if (lt.kind == sem_type_kind::array_t) {
          ei.type_id = tid_usize_;
          ei.is_const_int = true;
          ei.const_int = static_cast<int64_t>(lt.array_len);
          ei.is_const_field = true;
          return record_expr(e, ei);
        }
        if (lt.kind == sem_type_kind::tuple_t &&
            std::none_of(lt.fields.begin(), lt.fields.end(), [](const auto &f) { return f.name == "len"; })) {
          ei.type_id = tid_usize_;
          ei.is_const_int = true;
          ei.const_int = static_cast<int64_t>(lt.fields.size());
          ei.is_const_field = true;
          return record_expr(e, ei);
        }
      }
      if (lt.kind == sem_type_kind::runtime_iface_t) {
        const auto &ifc = res_.ifaces[lt.runtime_iface_idx];
        for (uint32_t fi = 0; fi < ifc.fields.size(); ++fi) {
          if (ifc.fields[fi].name == e->text) {
            ei.type_id = ifc.fields[fi].type_id;
            ei.field_index = fi;
            ei.is_runtime_field = true;
            ei.runtime_iface_idx = lt.runtime_iface_idx;
            return record_expr(e, ei);
          }
        }
        fail(e->loc, "interface '" + ifc.name + "' has no field '" + e->text + "'");
        return ei;
      }
      if (lt.kind == sem_type_kind::unique_t || lt.kind == sem_type_kind::shared_t) {
        const auto &et = res_.types[lt.elem_type_id];
        if (et.kind != sem_type_kind::class_t && et.kind != sem_type_kind::tuple_t &&
            et.kind != sem_type_kind::view_t) {
          fail(e->loc, "field access on non-composite inner type " + et.name);
          return ei;
        }
        for (uint32_t fi = 0; fi < et.fields.size(); ++fi) {
          if (et.fields[fi].name == e->text) {
            ei.type_id = et.fields[fi].type_id;
            ei.field_index = fi;
            ei.is_smart_deref = true;
            ei.target_elem_tid = lt.elem_type_id;
            return record_expr(e, ei);
          }
        }
        fail(e->loc, "type '" + et.name + "' has no field '" + e->text + "'");
        return ei;
      }
      if (lt.kind == sem_type_kind::union_t) {
        if (unsafe_depth_ == 0) {
          fail(e->loc, "accessing field '" + e->text + "' of union '" + lt.name + "' requires an 'unsafe' block or 'unsafe fn'");
          return ei;
        }
        for (uint32_t fi = 0; fi < lt.fields.size(); ++fi) {
          if (lt.fields[fi].name == e->text) {
            ei.type_id = lt.fields[fi].type_id;
            ei.field_index = fi;
            ei.is_union_field = true;
            return record_expr(e, ei);
          }
        }
        fail(e->loc, "union '" + lt.name + "' has no field '" + e->text + "'");
        return ei;
      }
      if (lt.kind != sem_type_kind::class_t && lt.kind != sem_type_kind::tuple_t &&
          lt.kind != sem_type_kind::view_t) {
        fail(e->loc, "field access on non-composite type " + lt.name);
        return ei;
      }
      for (uint32_t fi = 0; fi < lt.fields.size(); ++fi) {
        if (lt.fields[fi].name == e->text) {
          if (li.tavl_val) {
            const tavl_value *child = nullptr;
            if ((li.tavl_val->kind == tavl_kind::object_v ||
                 (li.tavl_val->kind == tavl_kind::tuple_v && li.tavl_val->is_named_tuple)) &&
                fi < li.tavl_val->fields.size()) {
              child = &li.tavl_val->fields[fi].second;
            } else if (li.tavl_val->kind == tavl_kind::tuple_v && fi < li.tavl_val->elems.size()) {
              child = &li.tavl_val->elems[fi];
            }
            if (child) {
              expr_info tei = make_tavl_expr_info(*child, lt.fields[fi].type_id);
              tei.field_index = fi;
              return record_expr(e, tei);
            }
          }
          ei.type_id = lt.fields[fi].type_id;
          ei.field_index = fi;
          return record_expr(e, ei);
        }
      }
      // Allow positional `.0`, `.1` access on named tuples as well
      if (lt.kind == sem_type_kind::tuple_t && !e->text.empty() &&
          std::all_of(e->text.begin(), e->text.end(), [](unsigned char ch) { return std::isdigit(ch); })) {
        size_t idx = std::stoull(e->text);
        if (idx < lt.fields.size()) {
          ei.type_id = lt.fields[idx].type_id;
          ei.field_index = static_cast<uint32_t>(idx);
          return record_expr(e, ei);
        }
      }
      fail(e->loc, "type '" + lt.name + "' has no field '" + e->text + "'");
      return ei;
    }

    case expr_kind::call: {
      // 1. Method / built-in property call: obj.method(args...)
      if (e->lhs->kind == expr_kind::field) {
        // 1m. Compile-time `meta` field operations: `f.get(obj)` and `f.set(obj, val)`
        {
          ct_meta_val fmv{};
          std::string saved_err = res_.error;
          bool is_fm = eval_meta_expr(e->lhs->lhs.get(), fmv);
          if (!ok()) return ei;
          if (is_fm && fmv.kind == ct_meta_kind::type_meta && e->lhs->text == "has_method") {
            // `(meta T).has_method("name")`: a compile-time bool, for `const if`
            if (e->elems.size() != 1) {
              fail(e->loc, "(meta T).has_method(name) expects 1 argument");
              return ei;
            }
            expr_info ni = check_expr(e->elems[0].get(), UINT32_MAX);
            if (!ok()) return ei;
            if (!ni.is_const_str) {
              fail(e->elems[0]->loc, "(meta T).has_method(name) needs a compile-time string");
              return ei;
            }
            bool found = false;
            for (size_t mi : collect_class_methods(fmv.target_tid)) {
              const std::string &sn = res_.functions[mi].source_name;
              const std::string suffix = "::" + ni.const_str;
              found = found || (sn.size() > suffix.size() && sn.compare(sn.size() - suffix.size(), suffix.size(), suffix) == 0);
            }
            ei.type_id = tid_bool_;
            ei.is_const_bool = true;
            ei.const_bool = found;
            return record_expr(e, ei);
          }
          if (is_fm) {
            if (fmv.kind != ct_meta_kind::field_meta) {
              fail(e->loc, "method '." + e->lhs->text + "()' is only valid on a meta field descriptor");
              return ei;
            }
            const auto &ct = res_.types[fmv.target_tid];
            const auto &fld = ct.fields[fmv.member_idx];
            if (e->lhs->text == "get") {
              if (e->elems.size() != 1) {
                fail(e->loc, "meta field .get(obj) expects 1 argument");
                return ei;
              }
              expr_info oi = check_expr(e->elems[0].get(), UINT32_MAX);
              if (!ok()) return ei;
              if (strip_ref(oi.type_id) != fmv.target_tid) {
                fail(e->elems[0]->loc, "meta field .get(obj) type mismatch: expected " +
                                       ct.name + ", got " + res_.types[oi.type_id].name);
                return ei;
              }
              if (oi.tavl_val) {
                const tavl_value *child = nullptr;
                if ((oi.tavl_val->kind == tavl_kind::object_v ||
                     (oi.tavl_val->kind == tavl_kind::tuple_v && oi.tavl_val->is_named_tuple)) &&
                    fmv.member_idx < oi.tavl_val->fields.size()) {
                  child = &oi.tavl_val->fields[fmv.member_idx].second;
                } else if (oi.tavl_val->kind == tavl_kind::tuple_v &&
                           fmv.member_idx < oi.tavl_val->elems.size()) {
                  child = &oi.tavl_val->elems[fmv.member_idx];
                }
                if (child) {
                  return record_expr(e, make_tavl_expr_info(*child, fld.type_id));
                }
              }
              ei.type_id = fld.type_id;
              ei.field_index = fmv.member_idx;
              ei.builtin = expr_builtin_op::meta_field_get;
              return record_expr(e, ei);
            }
            if (e->lhs->text == "set") {
              if (e->elems.size() != 2) {
                fail(e->loc, "meta field .set(obj, val) expects 2 arguments");
                return ei;
              }
              if (!check_lvalue_mutable(e->elems[0].get())) return ei;
              expr_info oi = check_expr(e->elems[0].get(), UINT32_MAX);
              if (!ok()) return ei;
              if (strip_ref(oi.type_id) != fmv.target_tid) {
                fail(e->elems[0]->loc, "meta field .set(obj, val) receiver type mismatch: expected " +
                                       ct.name + ", got " + res_.types[oi.type_id].name);
                return ei;
              }
              expr_info vi = check_expr(e->elems[1].get(), fld.type_id);
              if (!ok()) return ei;
              if (!types_assignable(vi.type_id, fld.type_id)) {
                fail(e->elems[1]->loc, "meta field .set(obj, val) value type mismatch: expected " +
                                       res_.types[fld.type_id].name + ", got " +
                                       res_.types[vi.type_id].name);
                return ei;
              }
              if (!prepare_assignment_coercion(e->elems[1].get(), vi.type_id, fld.type_id)) return ei;
              ei.type_id = tid_unit_;
              ei.field_index = fmv.member_idx;
              ei.target_elem_tid = fld.type_id;
              ei.builtin = expr_builtin_op::meta_field_set;
              return record_expr(e, ei);
            }
            fail(e->loc, "unknown meta field method '." + e->lhs->text + "()'");
            return ei;
          }
          res_.error = std::move(saved_err);
        }

        expr_info obj_i = check_expr(e->lhs->lhs.get(), UINT32_MAX);
        if (!ok()) return ei;
        uint32_t obj_tid = strip_ref(obj_i.type_id);
        const auto &ot = res_.types[obj_tid];
        const std::string &mname = e->lhs->text;

        // 1a. Built-in `.view()` and `.view_mut()` on array(T, N), homogeneous tuple, or view(mut T)
        if (mname == "view" || mname == "view_mut") {
          if (!e->elems.empty()) {
            fail(e->loc, "." + mname + "() takes no arguments");
            return ei;
          }
          bool want_mut = (mname == "view_mut");
          if (ot.kind == sem_type_kind::view_t) {
            if (want_mut && !ot.is_mut_view) {
              fail(e->loc, "cannot obtain view(mut T) from immutable " + ot.name);
              return ei;
            }
            ei.type_id = intern_view_type(ot.elem_type_id, want_mut);
            ei.builtin = expr_builtin_op::view_to_ro;
            return record_expr(e, ei);
          }
          uint32_t elem_tid = UINT32_MAX;
          if (ot.kind == sem_type_kind::array_t) {
            elem_tid = ot.elem_type_id;
          } else if (!is_homogeneous_tuple(ot, elem_tid)) {
            fail(e->loc, "cannot create view() from heterogeneous or non-sequence type " + ot.name);
            return ei;
          }
          if (want_mut && !check_lvalue_mutable(e->lhs->lhs.get())) {
            return ei;
          }
          ei.type_id = intern_view_type(elem_tid, want_mut);
          ei.builtin = expr_builtin_op::view_from_agg;
          ei.target_elem_tid = elem_tid;
          return record_expr(e, ei);
        }

        // 1b. Built-in `v.slice(start, end)` and `v.get(i)` / `v.get_mut(i)` on view / array
        if (mname == "slice" && ot.kind == sem_type_kind::view_t) {
          if (e->elems.size() != 2) {
            fail(e->loc, ".slice(start, end) expects 2 'usize' arguments");
            return ei;
          }
          expr_info a0 = check_expr(e->elems[0].get(), tid_usize_);
          expr_info a1 = check_expr(e->elems[1].get(), tid_usize_);
          if (!ok()) return ei;
          if (a0.type_id != tid_usize_ || a1.type_id != tid_usize_) {
            fail(e->loc, ".slice(start, end) arguments must be 'usize'");
            return ei;
          }
          ei.type_id = obj_i.type_id;
          ei.builtin = expr_builtin_op::view_slice;
          ei.target_elem_tid = ot.elem_type_id;
          return record_expr(e, ei);
        }
        if ((mname == "get" || mname == "get_mut") &&
            (ot.kind == sem_type_kind::view_t || ot.kind == sem_type_kind::array_t)) {
          if (e->elems.size() != 1) {
            fail(e->loc, "." + mname + "(index) expects 1 'usize' argument");
            return ei;
          }
          bool want_mut = (mname == "get_mut");
          if (want_mut) {
            if (ot.kind == sem_type_kind::view_t) {
              if (!ot.is_mut_view) {
                fail(e->loc, "cannot call .get_mut() on read-only " + ot.name);
                return ei;
              }
            } else {
              if (!check_lvalue_mutable(e->lhs->lhs.get())) return ei;
            }
          }
          expr_info ai = check_expr(e->elems[0].get(), tid_usize_);
          if (!ok()) return ei;
          if (ai.type_id != tid_usize_) {
            fail(e->elems[0]->loc, "." + mname + " index must be 'usize', got " + res_.types[ai.type_id].name);
            return ei;
          }
          uint32_t rtid = intern_ref_type(ot.elem_type_id, want_mut);
          ei.type_id = intern_variant_type({rtid, tid_unit_}, e->loc);
          ei.builtin = expr_builtin_op::seq_get;
          ei.target_elem_tid = ot.elem_type_id;
          return record_expr(e, ei);
        }

        // 1b2. Dynamic dispatch & built-ins on `runtime I` / `runtime mut I` / `unique runtime I` / `shared runtime I`
        if (ot.kind == sem_type_kind::runtime_iface_t) {
          if (ot.runtime_own == TA_OWN_SHARED) {
            if (mname == "clone") {
              if (!e->elems.empty()) { fail(e->loc, ".clone() takes no arguments"); return ei; }
              ei.type_id = obj_i.type_id;
              ei.builtin = expr_builtin_op::shared_clone;
              return record_expr(e, ei);
            }
            if (mname == "strong_count") {
              if (!e->elems.empty()) { fail(e->loc, ".strong_count() takes no arguments"); return ei; }
              ei.type_id = tid_u64_;
              ei.builtin = expr_builtin_op::shared_strong_count;
              return record_expr(e, ei);
            }
          }
          const auto &ifc = res_.ifaces[ot.runtime_iface_idx];
          uint32_t found_mi = UINT32_MAX;
          for (uint32_t mi = 0; mi < ifc.methods.size(); ++mi) {
            if (ifc.methods[mi].name == mname) { found_mi = mi; break; }
          }
          if (found_mi == UINT32_MAX) {
            fail(e->loc, "interface '" + ifc.name + "' has no method '" + mname + "'");
            return ei;
          }
          const auto m = ifc.methods[found_mi];
          if (cur_fn_is_pure_ && !m.is_pure) {
            fail(e->loc, "pure function cannot call non-pure interface method '" + ifc.name + "::" + mname + "'");
            return ei;
          }
          if (m.is_unsafe && unsafe_depth_ == 0) {
            fail(e->loc, "calling unsafe interface method '" + ifc.name + "::" + mname + "' requires an 'unsafe' block or 'unsafe fn'");
            return ei;
          }
          if (m.receiver_mut) {
            if (ot.runtime_own == TA_OWN_BORROW) {
              fail(e->loc, "cannot call mutating method '" + mname + "' through immutable " +
                           ot.name + "; use 'runtime mut ...'");
              return ei;
            }
            if (ot.runtime_own == TA_OWN_SHARED) {
              fail(e->loc, "cannot call mutating method '" + mname + "' through immutable " + ot.name);
              return ei;
            }
            if (ot.runtime_own == TA_OWN_UNIQUE && !check_lvalue_mutable(e->lhs->lhs.get())) {
              return ei;
            }
          }
          if (e->elems.size() != m.param_types.size()) {
            fail(e->loc, "wrong argument count calling '" + ifc.name + "::" + mname + "'");
            return ei;
          }
          for (size_t i = 0; i < e->elems.size(); ++i) {
            uint32_t pt = m.param_types[i];
            expr_info ai = check_expr(e->elems[i].get(), pt);
            if (!ok()) return ei;
            if (!types_assignable(ai.type_id, pt)) {
              fail(e->elems[i]->loc, "argument type mismatch calling '" + ifc.name + "::" + mname + "'");
              return ei;
            }
            if (!prepare_arg_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
            ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
            ei.runtime_arg_is_mut.push_back(false);
          }
          ei.type_id = m.ret_type;
          ei.is_method_call = true;
          ei.is_runtime_method = true;
          ei.runtime_iface_idx = ot.runtime_iface_idx;
          ei.field_index = found_mi;
          return record_expr(e, ei);
        }

        // 1c. Smart pointer built-in methods & auto-deref method calls on `unique T` / `shared T`
        if (ot.kind == sem_type_kind::unique_t || ot.kind == sem_type_kind::shared_t) {
          uint32_t elem_tid = ot.elem_type_id;
          if (mname == "borrow" || mname == "borrow_mut") {
            const expr *owner = e->lhs->lhs.get();
            const bool exclusive = mname == "borrow_mut";
            if (!e->elems.empty()) {
              fail(e->loc, "." + mname + "() takes no arguments");
              return ei;
            }
            if (!is_addressable_lvalue(owner)) {
              fail(e->loc, "cannot borrow the payload of a temporary owner");
              return ei;
            }
            if (exclusive && ot.kind != sem_type_kind::unique_t) {
              fail(e->loc, ".borrow_mut() requires a unique owner");
              return ei;
            }
            if (exclusive && !check_lvalue_mutable(owner)) return ei;
            ei.type_id = intern_ref_type(elem_tid, exclusive);
            ei.builtin = expr_builtin_op::smart_borrow;
            ei.target_elem_tid = elem_tid;
            return record_expr(e, ei);
          }
          if (mname == "get") {
            if (!e->elems.empty()) {
              fail(e->loc, ".get() takes no arguments");
              return ei;
            }
            if (res_.types[elem_tid].is_move_only) {
              fail(e->loc, "cannot copy move-only inner type '" + res_.types[elem_tid].name +
                           "' via .get(); access fields or methods directly");
              return ei;
            }
            ei.type_id = elem_tid;
            ei.builtin = expr_builtin_op::smart_get;
            ei.target_elem_tid = elem_tid;
            return record_expr(e, ei);
          }
          if (mname == "clone" && ot.kind == sem_type_kind::shared_t) {
            if (!e->elems.empty()) {
              fail(e->loc, ".clone() takes no arguments");
              return ei;
            }
            if (e->lhs->lhs->kind == expr_kind::ident) {
              std::string a = alloc_bound_of(e->lhs->lhs->text);
              if (!a.empty() && !bind_alloc_result(e, a)) return ei;
            }
            ei.type_id = obj_i.type_id;
            ei.builtin = expr_builtin_op::shared_clone;
            ei.target_elem_tid = elem_tid;
            return record_expr(e, ei);
          }
          if (mname == "strong_count" && ot.kind == sem_type_kind::shared_t) {
            if (!e->elems.empty()) {
              fail(e->loc, ".strong_count() takes no arguments");
              return ei;
            }
            ei.type_id = tid_u64_;
            ei.builtin = expr_builtin_op::shared_strong_count;
            ei.target_elem_tid = elem_tid;
            return record_expr(e, ei);
          }
          const auto &et = res_.types[elem_tid];
          if (et.kind != sem_type_kind::class_t) {
            fail(e->loc, "method '" + mname + "' not found on " + ot.name);
            return ei;
          }
          size_t midx = 0;
          std::string mkey;
          if (!lookup_class_method(elem_tid, mname, midx, mkey)) {
            fail(e->loc, "unknown method '" + et.name + "::" + mname + "'");
            return ei;
          }
          res_.functions[midx].is_used = true;
          const auto sm = res_.functions[midx];
          if (sm.is_unsafe && unsafe_depth_ == 0) {
            fail(e->loc, "calling unsafe method '" + mkey + "' requires an 'unsafe' block or 'unsafe fn'");
            return ei;
          }
          if (sm.params.empty() || !sm.params[0].is_this) {
            fail(e->loc, "internal error: method missing receiver");
            return ei;
          }
          if (sm.params[0].is_mut) {
            if (ot.kind == sem_type_kind::shared_t) {
              fail(e->loc, "cannot call mutating method '" + mname + "' through immutable " + ot.name);
              return ei;
            }
            if (!check_lvalue_mutable(e->lhs->lhs.get())) return ei;
          }
          if (e->elems.size() != sm.params.size() - 1) {
            fail(e->loc, "wrong argument count calling '" + mkey + "'");
            return ei;
          }
          for (size_t i = 0; i < e->elems.size(); ++i) {
            uint32_t pt = sm.params[i + 1].type_id;
            expr_info ai = check_expr(e->elems[i].get(), pt);
            if (!ok()) return ei;
            if (!types_assignable(ai.type_id, pt)) {
              fail(e->elems[i]->loc, "argument type mismatch calling '" + mkey + "'");
              return ei;
            }
            bool by_ptr = param_passed_by_ptr(sm.params[i + 1], sm);
            if (!by_ptr) {
              if (!prepare_arg_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
            }
            ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
            ei.runtime_arg_is_mut.push_back(by_ptr);
          }
          ei.type_id = sm.ret_type_id;
          ei.is_method_call = true;
          ei.is_smart_deref = true;
          ei.target_elem_tid = elem_tid;
          ei.resolved_symbol = sm.elf_symbol;
          return record_expr(e, ei);
        }

        if (ot.kind == sem_type_kind::tuple_t) {
          return check_callable_invoke(e, e->lhs.get());
        }
        if (ot.kind != sem_type_kind::class_t && ot.kind != sem_type_kind::enum_t &&
            ot.kind != sem_type_kind::flags_t) {
          fail(e->loc, "method call on non-class type " + ot.name);
          return ei;
        }
        size_t midx = 0;
        std::string mkey;
        if (!lookup_class_method(obj_tid, mname, midx, mkey)) {
          // Check if `mname` is a callable field on the class (e.g. `holder.cb(5)`)
          for (const auto &f : ot.fields) {
            if (f.name == mname) {
              return check_callable_invoke(e, e->lhs.get());
            }
          }
          fail(e->loc, "unknown method '" + ot.name + "::" + mname + "'");
          return ei;
        }
        res_.functions[midx].is_used = true;
        const auto sm = res_.functions[midx];
        if (cur_fn_is_pure_ && !sm.is_pure) {
          fail(e->loc, "pure function cannot call non-pure method '" + mkey + "'");
          return ei;
        }
        if (sm.is_unsafe && unsafe_depth_ == 0) {
          fail(e->loc, "calling unsafe method '" + mkey + "' requires an 'unsafe' block or 'unsafe fn'");
          return ei;
        }
        if (sm.params.empty() || !sm.params[0].is_this) {
          fail(e->loc, "internal error: method missing receiver");
          return ei;
        }
        if (sm.params[0].is_mut && !check_mutable_operand(e->lhs->lhs.get())) {
          return ei;
        }
        // The receiver and the arguments, for the allocator a result is bound to.
        std::vector<call_effect_arg> meffects;
        {
          auto rit = res_.fn_expr_info[cur_fn_sym_].find(e->lhs->lhs.get());
          if (rit != res_.fn_expr_info[cur_fn_sym_].end()) {
            meffects.push_back({e->lhs->lhs.get(), strip_ref(rit->second.type_id), sm.params[0].is_mut});
          }
        }
        std::vector<expanded_call_arg> eargs;
        bool used_spread = false;
        if (!expand_call_args(e, eargs, used_spread)) return ei;
        size_t n_params = sm.params.size() - 1;
        size_t min_req = n_params;
        while (min_req > 0 && sm.params[min_req].default_expr != nullptr) min_req--;
        if (eargs.size() < min_req || eargs.size() > n_params) {
          fail(e->loc, "wrong argument count calling '" + mkey + "'");
          return ei;
        }
        bool used_default = (eargs.size() < n_params);
        std::vector<call_arg_source> call_srcs;
        for (size_t i = 0; i < n_params; ++i) {
          uint32_t pt = sm.params[i + 1].type_id;
          bool want_rm = (res_.types[pt].kind == sem_type_kind::ref_t && res_.types[pt].is_mut_ref);
          bool by_ptr = param_passed_by_ptr(sm.params[i + 1], sm);
          bool is_exp_def = (i < eargs.size() && !eargs[i].is_spread &&
                       eargs[i].ast_expr && eargs[i].ast_expr->kind == expr_kind::default_arg_expr);
          if (is_exp_def) used_default = true;
          if (i < eargs.size() && !is_exp_def) {
            const auto &ea = eargs[i];
            if (ea.is_spread) {
              if (!types_assignable(ea.spread_tid, pt)) {
                fail(ea.ast_expr->loc, "argument type mismatch calling '" + mkey + "'");
                return ei;
              }
              if (!by_ptr && !check_spread_argument(ea, pt)) return ei;
              call_srcs.push_back({call_arg_source::kind_t::spread_field, ea.elem_idx, ea.spread_field,
                                   ea.spread_tid, nullptr, by_ptr});
              ei.runtime_arg_indices.push_back(ea.elem_idx);
              ei.runtime_arg_is_mut.push_back(by_ptr);
            } else {
              bool prev_mlc = in_mut_lvalue_ctx_;
              if (want_rm) in_mut_lvalue_ctx_ = true;
              expr_info ai = check_expr(ea.ast_expr, pt);
              in_mut_lvalue_ctx_ = prev_mlc;
              if (!ok()) return ei;
              if (!types_assignable(ai.type_id, pt)) {
                fail(ea.ast_expr->loc, "argument type mismatch calling '" + mkey + "'");
                return ei;
              }
              if (!by_ptr) {
                if (!prepare_arg_coercion(ea.ast_expr, ai.type_id, pt)) return ei;
              }
              meffects.push_back({ea.ast_expr, pt,
                                  want_rm ||
                                      (res_.types[pt].kind == sem_type_kind::view_t && res_.types[pt].is_mut_view)});
              call_srcs.push_back({call_arg_source::kind_t::expr_arg, ea.elem_idx, 0,
                                   ai.type_id, nullptr, by_ptr});
              ei.runtime_arg_indices.push_back(ea.elem_idx);
              ei.runtime_arg_is_mut.push_back(by_ptr);
            }
          } else {
            const expr *def_e = sm.params[i + 1].default_expr;
            if (!def_e) {
              fail(e->loc, "parameter '" + sm.params[i + 1].name + "' of '" + mkey + "' has no default value");
              return ei;
            }
            expr_info di = check_default_arg_expr(def_e, pt);
            if (!ok()) return ei;
            if (!types_assignable(di.type_id, pt)) {
              fail(def_e->loc, "default value type mismatch calling '" + mkey + "'");
              return ei;
            }
            call_srcs.push_back({call_arg_source::kind_t::default_arg, UINT32_MAX, 0, pt, def_e, by_ptr});
            ei.runtime_arg_indices.push_back(UINT32_MAX);
            ei.runtime_arg_is_mut.push_back(by_ptr);
          }
        }
        {
          std::string ra = call_result_alloc(meffects, sm.ret_type_id);
          if (!ra.empty() && !bind_alloc_result(e, ra)) return ei;
        }
        if (used_spread || used_default) {
          ei.call_args = std::move(call_srcs);
        }
        ei.type_id = sm.ret_type_id;
        ei.is_method_call = true;
        ei.resolved_symbol = sm.elf_symbol;
        return record_expr(e, ei);
      }

      if (e->lhs->kind == expr_kind::type_value && e->lhs->target_type) {
        uint32_t cast_tid = resolve_type(e->lhs->target_type.get(), cur_owner_class_);
        if (!ok()) return ei;
        if (res_.types[cast_tid].kind == sem_type_kind::flags_t && e->elems.size() == 1) {
          expr_info ai = check_expr(e->elems[0].get(), UINT32_MAX);
          if (!ok()) return ei;
          if (!is_int_type(res_.types[ai.type_id].kind) &&
              res_.types[ai.type_id].kind != sem_type_kind::enum_t &&
              res_.types[ai.type_id].kind != sem_type_kind::flags_t) {
            fail(e->loc, "cannot cast non-integer type to " + res_.types[cast_tid].name);
            return ei;
          }
          ei.type_id = cast_tid;
          ei.is_scalar_cast = true;
          if (ai.is_const_int) { ei.is_const_int = true; ei.const_int = ai.const_int; }
          return record_expr(e, ei);
        }
      }
      if (e->lhs->kind != expr_kind::ident) {
        return check_callable_invoke(e, e->lhs.get());
      }
      const std::string &cname = e->lhs->text;

      // 1b. Calling a local variable, parameter, implicit `this` field, or top-level stateful functor
      if (lookup_var(cname) != nullptr || global_functor_by_name_.count(cname) || has_this_field(cname)) {
        return check_callable_invoke(e, e->lhs.get());
      }

      // 2. Built-in `assert(cond)`
      if (cname == "assert") {
        if (e->elems.size() != 1) {
          fail(e->loc, "assert() expects exactly 1 bool argument");
          return ei;
        }
        expr_info ai = check_expr(e->elems[0].get(), tid_bool_);
        if (!ok()) return ei;
        if (ai.type_id != tid_bool_) {
          fail(e->elems[0]->loc, "assert() requires explicit 'bool' argument");
          return ei;
        }
        ei.type_id = tid_unit_;
        ei.is_assert = true;
        return record_expr(e, ei);
      }

      // 2a. Compile-time diagnostics: `ta::compile_error("msg")` and `ta::static_assert(cond[, "msg"])`
      if (cname == "ta::compile_error") {
        if (e->elems.size() != 1) {
          fail(e->loc, "ta::compile_error(msg) expects 1 compile-time string argument");
          return ei;
        }
        expr_info mi = check_expr(e->elems[0].get(), UINT32_MAX);
        if (!ok()) return ei;
        if (!mi.is_const_str) {
          fail(e->elems[0]->loc, "ta::compile_error requires a compile-time string");
          return ei;
        }
        fail(e->loc, "compile_error: " + mi.const_str);
        return ei;
      }
      if (cname == "ta::static_assert") {
        if (e->elems.empty() || e->elems.size() > 2) {
          fail(e->loc, "ta::static_assert(cond[, msg]) expects 1 or 2 arguments");
          return ei;
        }
        expr_info ci = check_expr(e->elems[0].get(), tid_bool_);
        if (!ok()) return ei;
        if (ci.type_id != tid_bool_ || !ci.is_const_bool) {
          fail(e->elems[0]->loc, "ta::static_assert condition must be a compile-time 'bool'");
          return ei;
        }
        std::string msg;
        if (e->elems.size() == 2) {
          expr_info mi = check_expr(e->elems[1].get(), UINT32_MAX);
          if (!ok()) return ei;
          if (!mi.is_const_str) {
            fail(e->elems[1]->loc, "ta::static_assert message must be a compile-time string");
            return ei;
          }
          msg = mi.const_str;
        }
        if (!ci.const_bool) {
          fail(e->loc, msg.empty() ? "static_assert failed" : ("static_assert failed: " + msg));
          return ei;
        }
        ei.type_id = tid_unit_;
        return record_expr(e, ei);
      }

      // 2a2. Linker domain IDs: `ta::link_id("domain", "key") : u64` & `ta::link_count("domain") : u64`
      if (cname == "ta::link_id" || cname == "ta::link_count") {
        bool is_cnt = (cname == "ta::link_count");
        if (e->elems.size() != (is_cnt ? 1u : 2u)) {
          fail(e->loc, is_cnt ? "ta::link_count(domain) expects 1 string argument"
                              : "ta::link_id(domain, key) expects 2 string arguments");
          return ei;
        }
        expr_info di = check_expr(e->elems[0].get(), UINT32_MAX);
        if (!ok()) return ei;
        if (!di.is_const_str || di.const_str.empty()) {
          fail(e->elems[0]->loc, cname + " domain must be a non-empty compile-time string");
          return ei;
        }
        std::string key_str;
        if (!is_cnt) {
          expr_info ki = check_expr(e->elems[1].get(), UINT32_MAX);
          if (!ok()) return ei;
          if (!ki.is_const_str || ki.const_str.empty()) {
            fail(e->elems[1]->loc, "ta::link_id key must be a non-empty compile-time string");
            return ei;
          }
          key_str = ki.const_str;
        }
        std::string ckey = (is_cnt ? "C:" : "K:") + di.const_str + "\x1f" + key_str;
        std::string sym;
        auto it = link_id_cache_.find(ckey);
        if (it != link_id_cache_.end()) {
          sym = it->second;
        } else {
          sym = "__ta_lid_slot_" + sanitize_sym(ast_.module_name) + "_" +
                std::to_string(res_.link_id_reqs.size());
          link_id_cache_[ckey] = sym;
          res_.link_id_reqs.push_back({di.const_str, key_str, sym, is_cnt});
        }
        ei.type_id = tid_u64_;
        ei.builtin = expr_builtin_op::link_id_slot;
        ei.resolved_symbol = sym;
        return record_expr(e, ei);
      }

      // Type queries do not evaluate or move the operand.
      if (cname == "ta::sizeof" || cname == "ta::alignof" || cname == "ta::lenof") {
        if (e->elems.size() != 1) {
          fail(e->loc, cname + "(T_or_expr) expects 1 argument");
          return ei;
        }
        uint32_t ttid = 0;
        if (is_type_expr_arg(e->elems[0].get())) {
          ttid = resolve_expr_as_type(e->elems[0].get());
        } else {
          expr_info arg_i = check_expr_no_move(e->elems[0].get());
          ttid = arg_i.type_id;
        }
        if (!ok()) return ei;
        ei.type_id = tid_usize_;
        ei.is_const_int = true;
        if (cname == "ta::lenof") {
          if (!field_count(ttid, e->loc, ei.const_int)) return ei;
          ei.builtin = expr_builtin_op::lenof_op;
          return record_expr(e, ei);
        }
        ei.const_int = (cname == "ta::sizeof") ? static_cast<int64_t>(res_.types[ttid].size)
                                               : static_cast<int64_t>(res_.types[ttid].align);
        ei.builtin = (cname == "ta::sizeof") ? expr_builtin_op::sizeof_op : expr_builtin_op::alignof_op;
        return record_expr(e, ei);
      }

      // 2c. Explicit unsafe raw-pointer constructors: `ta::unsafe_view(T, ptr, len)` / `ta::unsafe_view_mut(T, ptr, len)`
      if (cname == "ta::unsafe_view" || cname == "ta::unsafe_view_mut") {
        if (unsafe_depth_ == 0) {
          fail(e->loc, cname + " requires an 'unsafe' block or 'unsafe fn'");
          return ei;
        }
        if (cur_fn_is_pure_) {
          fail(e->loc, cname + " is not allowed inside a 'pure fn'");
          return ei;
        }
        if (e->elems.size() != 3) {
          fail(e->loc, cname + "(T, ptr, len) expects 3 arguments");
          return ei;
        }
        uint32_t elem_tid = resolve_expr_as_type(e->elems[0].get());
        if (!ok()) return ei;
        if (res_.types[elem_tid].has_ref_capture) {
          fail(e->loc, "lambda with reference capture '[&...]' cannot be moved to heap via '" + cname + "'");
          return ei;
        }
        expr_info pi = check_expr(e->elems[1].get(), tid_ptr_);
        expr_info li = check_expr(e->elems[2].get(), tid_usize_);
        if (!ok()) return ei;
        if (pi.type_id != tid_ptr_) {
          fail(e->elems[1]->loc, cname + " second argument must be 'pointer'");
          return ei;
        }
        if (li.type_id != tid_usize_) {
          fail(e->elems[2]->loc, cname + " third argument must be 'usize'");
          return ei;
        }
        bool is_mut = (cname == "ta::unsafe_view_mut");
        ei.type_id = intern_view_type(elem_tid, is_mut);
        ei.builtin = is_mut ? expr_builtin_op::unsafe_view_mut : expr_builtin_op::unsafe_view;
        ei.target_elem_tid = elem_tid;
        return record_expr(e, ei);
      }

      // 2c1. Raw Linux system call: `ta::syscall(n, a1, ..., a6) : i64` returns the kernel's
      // result as is (a negated errno on failure). Arguments are integers of at most 64 bits
      // or pointers, widened to 64 bits by their signedness.
      if (cname == "ta::syscall") {
        if (unsafe_depth_ == 0) {
          fail(e->loc, "ta::syscall requires an 'unsafe' block or 'unsafe fn'");
          return ei;
        }
        if (cur_fn_is_pure_) {
          fail(e->loc, "ta::syscall is not allowed inside a 'pure fn'");
          return ei;
        }
        if (e->elems.empty() || e->elems.size() > 7) {
          fail(e->loc, "ta::syscall(n, args...) expects a call number and at most 6 arguments");
          return ei;
        }
        for (size_t i = 0; i < e->elems.size(); ++i) {
          expr_info ai = check_expr(e->elems[i].get(), tid_i64_);
          if (!ok()) return ei;
          const auto k = res_.types[ai.type_id].kind;
          const bool word = (is_int_type(k) && k != sem_type_kind::i128 && k != sem_type_kind::u128) ||
                            (i > 0 && k == sem_type_kind::pointer);
          if (!word) {
            fail(e->elems[i]->loc, i == 0 ? "ta::syscall number must be an integer"
                                          : "ta::syscall argument must be an integer of at most 64 bits or a pointer");
            return ei;
          }
        }
        ei.type_id = tid_i64_;
        ei.builtin = expr_builtin_op::syscall_op;
        return record_expr(e, ei);
      }

      // 2c2. Built-in `ta::tuple(obj)` — converts class instance to named tuple of its fields
      if (cname == "ta::tuple") {
        if (e->elems.size() != 1) {
          fail(e->loc, "ta::tuple(obj) expects 1 argument");
          return ei;
        }
        expr_info oi = check_expr(e->elems[0].get(), UINT32_MAX);
        if (!ok()) return ei;
        const auto &ot = res_.types[oi.type_id];
        if (ot.kind != sem_type_kind::class_t && ot.kind != sem_type_kind::tuple_t) {
          fail(e->elems[0]->loc, "ta::tuple(obj) requires a class or tuple value, got " + ot.name);
          return ei;
        }
        if (!check_value_consumed(e->elems[0].get(), oi.type_id)) return ei;
        ei.type_id = tuple_type_for_class_or_tuple(oi.type_id);
        ei.builtin = expr_builtin_op::class_to_tuple;
        ei.target_elem_tid = oi.type_id;
        return record_expr(e, ei);
      }

      // 2c3. Built-in `swap(a, b)` — swaps two mutable lvalues of identical type
      if (cname == "swap") {
        if (e->elems.size() != 2) {
          fail(e->loc, "swap(a, b) expects exactly 2 mutable arguments");
          return ei;
        }
        bool prev_mlc = in_mut_lvalue_ctx_;
        in_mut_lvalue_ctx_ = true;
        for (const auto &se : e->elems) {
          std::string rv, rf;
          if (extract_direct_lvalue_path(se.get(), rv, rf) && !check_not_alloc_bound(rv, se->loc, "swap")) return ei;
        }
        bool m0 = check_lvalue_mutable(e->elems[0].get());
        bool m1 = m0 && check_lvalue_mutable(e->elems[1].get());
        if (!m1) { in_mut_lvalue_ctx_ = prev_mlc; return ei; }
        expr_info ai = check_expr(e->elems[0].get(), UINT32_MAX);
        if (!ok()) { in_mut_lvalue_ctx_ = prev_mlc; return ei; }
        expr_info bi = check_expr(e->elems[1].get(), ai.type_id);
        in_mut_lvalue_ctx_ = prev_mlc;
        if (!ok()) return ei;
        uint32_t eff_a = strip_ref(ai.type_id);
        uint32_t eff_b = strip_ref(bi.type_id);
        if (eff_a != eff_b) {
          fail(e->loc, "swap(a, b) requires matching types, got " +
                       res_.types[eff_a].name + " and " + res_.types[eff_b].name);
          return ei;
        }
        if (!type_is_swappable(eff_a)) {
          fail(e->loc, "type '" + res_.types[eff_a].name + "' is not swappable");
          return ei;
        }
        ei.type_id = tid_unit_;
        ei.builtin = expr_builtin_op::swap_op;
        ei.target_elem_tid = eff_a;
        return record_expr(e, ei);
      }

      // 2c3b. Runtime error registry inspection: path, owner and declaring module
      if (cname == "ta::error_str" || cname == "ta::error_owner" || cname == "ta::error_module") {
        if (e->elems.size() != 1) {
          fail(e->loc, cname + "(e) expects 1 'error' argument");
          return ei;
        }
        expr_info ai = check_expr(e->elems[0].get(), tid_err_);
        if (!ok()) return ei;
        if (ai.type_id != tid_err_) {
          fail(e->elems[0]->loc, cname + " requires an 'error' value, got " + res_.types[ai.type_id].name);
          return ei;
        }
        res_.uses_rt_hooks = true;
        ei.type_id = intern_view_type(tid_u8_, false);
        ei.builtin = (cname == "ta::error_str") ? expr_builtin_op::error_str_op
                   : (cname == "ta::error_module") ? expr_builtin_op::error_module_op
                                                   : expr_builtin_op::error_owner_op;
        return record_expr(e, ei);
      }

      // 2c4. Enum <-> string built-ins: `ta::enum_name(val)` & `ta::enum_from_name(E, s)`
      if (cname == "ta::enum_name") {
        if (e->elems.size() != 1) {
          fail(e->loc, "ta::enum_name(val) expects 1 enum argument");
          return ei;
        }
        expr_info ai = check_expr(e->elems[0].get(), UINT32_MAX);
        if (!ok()) return ei;
        const auto &et = res_.types[ai.type_id];
        if (et.kind != sem_type_kind::enum_t) {
          fail(e->elems[0]->loc, "ta::enum_name requires an enum value, got " + et.name);
          return ei;
        }
        ei.type_id = intern_view_type(tid_u8_, false);
        ei.enum_tid = ai.type_id;
        if (ai.is_const_int) {
          std::string found;
          for (const auto &v : et.enum_variants) {
            if (!v.is_composite_mask && v.value == ai.const_int) { found = v.name; break; }
          }
          ei.is_const_str = true;
          ei.const_str = std::move(found);
        } else {
          ei.builtin = expr_builtin_op::enum_name_op;
        }
        return record_expr(e, ei);
      }

      if (cname == "ta::enum_from_name") {
        if (e->elems.size() != 2) {
          fail(e->loc, "ta::enum_from_name(E, name) expects 2 arguments");
          return ei;
        }
        uint32_t etid = resolve_expr_as_type(e->elems[0].get());
        if (!ok()) return ei;
        if (res_.types[etid].kind != sem_type_kind::enum_t) {
          fail(e->elems[0]->loc, "ta::enum_from_name first argument must be an enum type, got " +
                                 res_.types[etid].name);
          return ei;
        }
        uint32_t str_tid = intern_view_type(tid_u8_, false);
        expr_info si = check_expr(e->elems[1].get(), str_tid);
        if (!ok()) return ei;
        if (!types_assignable(si.type_id, str_tid)) {
          fail(e->elems[1]->loc, "ta::enum_from_name second argument must be view(u8), got " +
                                 res_.types[si.type_id].name);
          return ei;
        }
        // Ensure an internal error slot exists for unknown enum name failures
        std::string err_key = "__ta_enum_invalid_name";
        std::string err_sym;
        if (error_by_name_.count(err_key)) {
          err_sym = res_.errors[error_by_name_.at(err_key)].slot_symbol;
        } else {
          sem_error_def sed;
          sed.source_name = err_key;
          sed.path = err_key;
          sed.slot_symbol = "__ta_err_" + sanitize_sym(ast_.module_name) + "_enum_parse";
          size_t eidx = res_.errors.size();
          res_.errors.push_back(sed);
          error_by_name_[err_key] = eidx;
          err_sym = sed.slot_symbol;
        }
        ei.type_id = intern_variant_type({etid, tid_err_}, e->loc);
        if (!ok()) return ei;
        ei.builtin = expr_builtin_op::enum_from_name_op;
        ei.enum_tid = etid;
        ei.resolved_symbol = err_sym;
        return record_expr(e, ei);
      }

      // 2c5. Checked byte-buffer placement construction & view rebinding:
      //      `ta::construct(T, buf, init)`, `ta::destroy(T, buf)`, `ta::view_as(T, buf)`, `ta::view_as_mut(T, buf)`
      if (cname == "ta::construct") {
        if (cur_fn_is_pure_) {
          fail(e->loc, "ta::construct is not allowed inside a 'pure fn'");
          return ei;
        }
        if (e->elems.size() != 3) {
          fail(e->loc, "ta::construct(T, buf, init) expects 3 arguments");
          return ei;
        }
        uint32_t ttid = resolve_expr_as_type(e->elems[0].get());
        if (!ok()) return ei;
        uint32_t mut_u8_view = intern_view_type(tid_u8_, true);
        expr_info bi = check_expr(e->elems[1].get(), mut_u8_view);
        if (!ok()) return ei;
        if (bi.type_id != mut_u8_view) {
          fail(e->elems[1]->loc, "ta::construct buffer must be view(mut u8), got " + res_.types[bi.type_id].name);
          return ei;
        }
        bool prev_dc = direct_ctor_ctx_;
        direct_ctor_ctx_ = true;
        expr_info ii = check_expr(e->elems[2].get(), ttid);
        direct_ctor_ctx_ = prev_dc;
        if (!ok()) return ei;
        bool fallible = false;
        if (res_.types[ii.type_id].kind == sem_type_kind::variant_t &&
            res_.types[ii.type_id].variant_alts.size() == 2 &&
            res_.types[ii.type_id].variant_alts[0] == ttid &&
            res_.types[ii.type_id].variant_alts[1] == tid_err_) {
          fallible = true;
        } else if (!types_assignable(ii.type_id, ttid)) {
          fail(e->elems[2]->loc, "ta::construct initializer type mismatch: expected " +
                                 res_.types[ttid].name + ", got " + res_.types[ii.type_id].name);
          return ei;
        } else {
          if (!prepare_assignment_coercion(e->elems[2].get(), ii.type_id, ttid)) return ei;
        }
        ei.type_id = fallible ? tid_err_ : tid_unit_;
        ei.builtin = expr_builtin_op::construct_op;
        ei.target_elem_tid = ttid;
        ei.ctor_returns_error = fallible;
        return record_expr(e, ei);
      }

      if (cname == "ta::destroy") {
        if (cur_fn_is_pure_) {
          fail(e->loc, "ta::destroy is not allowed inside a 'pure fn'");
          return ei;
        }
        if (e->elems.size() != 2) {
          fail(e->loc, "ta::destroy(T, buf) expects 2 arguments");
          return ei;
        }
        uint32_t ttid = resolve_expr_as_type(e->elems[0].get());
        if (!ok()) return ei;
        uint32_t mut_u8_view = intern_view_type(tid_u8_, true);
        expr_info bi = check_expr(e->elems[1].get(), mut_u8_view);
        if (!ok()) return ei;
        if (bi.type_id != mut_u8_view) {
          fail(e->elems[1]->loc, "ta::destroy buffer must be view(mut u8), got " + res_.types[bi.type_id].name);
          return ei;
        }
        bool has_err = res_.types[ttid].drop_has_error;
        ei.type_id = has_err ? tid_err_ : tid_unit_;
        ei.builtin = expr_builtin_op::destroy_op;
        ei.target_elem_tid = ttid;
        ei.ctor_returns_error = has_err;
        return record_expr(e, ei);
      }

      if (cname == "ta::view_as" || cname == "ta::view_as_mut") {
        bool is_mut = (cname == "ta::view_as_mut");
        if (is_mut && cur_fn_is_pure_) {
          fail(e->loc, "ta::view_as_mut is not allowed inside a 'pure fn'");
          return ei;
        }
        if (e->elems.size() != 2) {
          fail(e->loc, cname + "(T, buf) expects 2 arguments");
          return ei;
        }
        uint32_t ttid = resolve_expr_as_type(e->elems[0].get());
        if (!ok()) return ei;
        if (res_.types[ttid].size == 0) {
          fail(e->elems[0]->loc, cname + " cannot rebind zero-sized type '" + res_.types[ttid].name + "'");
          return ei;
        }
        uint32_t req_buf = intern_view_type(tid_u8_, is_mut);
        expr_info bi = check_expr(e->elems[1].get(), req_buf);
        if (!ok()) return ei;
        if (!types_assignable(bi.type_id, req_buf)) {
          fail(e->elems[1]->loc, cname + " buffer must be " + res_.types[req_buf].name +
                                 ", got " + res_.types[bi.type_id].name);
          return ei;
        }
        ei.type_id = intern_view_type(ttid, is_mut);
        ei.builtin = is_mut ? expr_builtin_op::view_as_mut_op : expr_builtin_op::view_as_op;
        ei.target_elem_tid = ttid;
        return record_expr(e, ei);
      }

      // 2d. Heap ownership constructors: `unique(T, init)` / `shared(T, init)`
      if (cname == "unique" || cname == "shared") {
        if (cur_fn_is_pure_) {
          fail(e->loc, "heap allocation '" + cname + "(...)' is not allowed inside a 'pure fn'");
          return ei;
        }
        if (e->elems.size() != 2) {
          fail(e->loc, cname + "(T, init) expects 2 arguments");
          return ei;
        }
        uint32_t elem_tid = resolve_expr_as_type(e->elems[0].get());
        if (!ok()) return ei;
        if (res_.types[elem_tid].has_ref_capture) {
          fail(e->loc, "lambda with reference capture '[&...]' cannot be moved to heap via '" + cname + "'");
          return ei;
        }
        expr_info init_i = check_expr(e->elems[1].get(), elem_tid);
        if (!ok()) return ei;
        // A direct constructor writes into the allocation. Its error joins the allocation error.
        const bool direct = init_i.is_ctor_call && init_i.ctor_class_tid == elem_tid;
        if (!direct && !types_assignable(init_i.type_id, elem_tid)) {
          fail(e->elems[1]->loc, cname + " initializer type mismatch: expected " +
                                 res_.types[elem_tid].name + ", got " +
                                 res_.types[init_i.type_id].name);
          return ei;
        }
        if (!direct && !prepare_assignment_coercion(e->elems[1].get(), init_i.type_id, elem_tid)) return ei;
        uint32_t owner_tid = (cname == "unique") ? intern_unique_type(elem_tid)
                                                 : intern_shared_type(elem_tid, e->loc);
        if (!ok()) return ei;
        if (!with_alloc_stack_.empty()) {
          const auto &wa = with_alloc_stack_.back();
          if (!wa.local_alloc.empty() && !bind_alloc_result(e, wa.local_alloc)) return ei;
          ei.uses_with_alloc = true;
          ei.with_alloc_tid = wa.tid;
          ei.with_alloc_fn_sym = wa.alloc_sym;
          ei.with_free_fn_sym = wa.free_sym;
        } else {
          if (!resolve_allocator_service(e->loc)) return ei;
        }
        ei.type_id = intern_variant_type({owner_tid, tid_err_}, e->loc);
        ei.builtin = (cname == "unique") ? expr_builtin_op::make_unique
                                         : expr_builtin_op::make_shared;
        ei.target_elem_tid = elem_tid;
        return record_expr(e, ei);
      }

      // 3. Explicit scalar cast: `i64(x)`, `f64(x)`, `u32(x)`, `bool(x)` (including `using` & `T : type`!)
      uint32_t cast_tid = UINT32_MAX;
      if (cur_ct_types_.count(cname)) {
        cast_tid = cur_ct_types_.at(cname);
      } else if (named_types_.count(cname)) {
        cast_tid = named_types_.at(cname);
      } else if (using_map_.count(cname)) {
        cast_tid = resolve_type(using_map_.at(cname), cur_owner_class_);
        if (!ok()) return ei;
      }
      if (cast_tid != UINT32_MAX &&
          (is_numeric_type(res_.types[cast_tid].kind) ||
           is_char_type(res_.types[cast_tid].kind) ||
           res_.types[cast_tid].kind == sem_type_kind::bool_t ||
           res_.types[cast_tid].kind == sem_type_kind::pointer ||
           res_.types[cast_tid].kind == sem_type_kind::enum_t ||
           res_.types[cast_tid].kind == sem_type_kind::flags_t)) {
        if (e->elems.size() != 1) {
          fail(e->loc, "explicit cast '" + cname + "(...)' requires 1 argument");
          return ei;
        }
        // An integer literal argument takes the target type directly (and is range-checked
        // against it): `u64(18446744073709551615)`, `i8(-128)`.
        const expr *arg0 = e->elems[0].get();
        const bool lit_arg = arg0->kind == expr_kind::int_lit ||
                             (arg0->kind == expr_kind::unary && arg0->op == token_kind::minus && arg0->lhs &&
                              arg0->lhs->kind == expr_kind::int_lit);
        const bool int_target = is_int_type(res_.types[cast_tid].kind) || is_char_type(res_.types[cast_tid].kind);
        expr_info ai = check_expr(arg0, (lit_arg && int_target) ? cast_tid : UINT32_MAX);
        if (!ok()) return ei;
        const auto &src_t = res_.types[strip_ref(ai.type_id)];
        bool ok_src = is_numeric_type(src_t.kind) ||
                      is_char_type(src_t.kind) ||
                      src_t.kind == sem_type_kind::bool_t ||
                      src_t.kind == sem_type_kind::pointer ||
                      src_t.kind == sem_type_kind::enum_t ||
                      src_t.kind == sem_type_kind::flags_t;
        if (!ok_src) {
          fail(e->loc, "cannot cast non-scalar type to " + cname);
          return ei;
        }
        ei.type_id = cast_tid;
        ei.is_scalar_cast = true;
        if (ai.is_const_int && (is_int_type(res_.types[ei.type_id].kind) ||
                                is_char_type(res_.types[ei.type_id].kind) ||
                                res_.types[ei.type_id].kind == sem_type_kind::enum_t ||
                                res_.types[ei.type_id].kind == sem_type_kind::flags_t)) {
          // CT == RT: integer casts truncate / sign- / zero-extend exactly like the runtime
          ct_int::kind sk{}, dk{};
          int64_t v = ai.const_int;
          if (ct_int_kind_of(ai.type_id, sk) && ct_int_kind_of(ei.type_id, dk)) {
            if (ct_int::convert(ai.const_int, sk, dk, v) == ct_int::status::ok) {
              ei.is_const_int = true;
              ei.const_int = v;
            }
          } else {
            ei.is_const_int = true;
            ei.const_int = ai.const_int;
          }
        } else if (ai.is_const_int && is_float_type(res_.types[ei.type_id].kind)) {
          ei.is_const_float = true;
          ei.const_float = static_cast<double>(ai.const_int);
        } else if (ai.is_const_float && is_int_type(res_.types[ei.type_id].kind)) {
          ei.is_const_int = true;
          ei.const_int = static_cast<int64_t>(ai.const_float);
        }
        return record_expr(e, ei);
      }

      // 3b. Compile-time `const fn` call (guaranteed compile-time evaluation, zero runtime code!)
      if (const_fns_.count(cname)) {
        const fn_decl *cfn = const_fns_.at(cname);
        // Inside a `const fn` body a value `const fn` is called like any function: the call runs
        // in the interpreter with the caller.
        if (cur_is_const_fn_ && is_value_const_fn(*cfn)) {
          uint32_t cidx = 0;
          if (!const_fn_instance(*cfn, cidx)) return ei;
          return check_concrete_fn_call(cidx, cname, e);
        }
        std::vector<ct_eval_val> cargs;
        for (const auto &arg_e : e->elems) {
          ct_eval_val av;
          if (!eval_outer_const_arg(arg_e.get(), &cur_ct_consts_, av)) {
            if (ok()) fail(arg_e->loc, "call to 'const fn " + cname + "' requires compile-time constant arguments");
            return ei;
          }
          cargs.push_back(std::move(av));
        }
        ct_eval_val rv;
        if (!eval_const_fn(*cfn, cargs, e->loc, rv, 0)) return ei;
        ei.type_id = rv.type_id;
        if (rv.kind == ct_eval_val::kind_t::bool_v)  { ei.is_const_bool = true; ei.const_bool = rv.bval; }
        else if (rv.kind == ct_eval_val::kind_t::int_v)   { ei.is_const_int = true; ei.const_int = rv.ival; }
        else if (rv.kind == ct_eval_val::kind_t::float_v) { ei.is_const_float = true; ei.const_float = rv.fval; }
        else if (rv.kind == ct_eval_val::kind_t::str_v)   { ei.is_const_str = true; ei.const_str = rv.sval; }
        else if (rv.kind == ct_eval_val::kind_t::type_v) {
          fail(e->loc, "const fn '" + cname + "' returns a 'type' and cannot be used as a runtime value");
          return ei;
        }
        return record_expr(e, ei);
      }

      // 4. Unified overload resolution across concrete & template candidates
      auto fit = fn_overloads_.find(cname);
      auto git = generic_overloads_.find(cname);
      size_t n_conc = (fit != fn_overloads_.end()) ? fit->second.size() : 0;
      size_t n_tmpl = (git != generic_overloads_.end()) ? git->second.size() : 0;
      if (n_conc + n_tmpl == 0) {
        // A const fn body may be checked before ordinary functions are registered; only const
        // fns can be called from it anyway.
        if (cur_is_const_fn_) {
          fail(e->loc, "cannot call non-const function '" + cname + "' inside const fn");
          return ei;
        }
        fail(e->loc, "unknown function: " + cname);
        return ei;
      }
      // Single-candidate fast paths preserve rich per-argument error diagnostics
      if (n_conc == 1 && n_tmpl == 0) {
        return check_concrete_fn_call(fit->second[0], cname, e);
      }
      if (n_conc == 0 && n_tmpl == 1) {
        if (!instantiate_and_check_template_call(*git->second[0], cname, e, expected_tid, ei)) {
          return ei;
        }
        return record_expr(e, ei);
      }

      // Multiple overloads: probe all candidates and select unique most-specific match
      std::vector<overload_candidate> viable;
      if (fit != fn_overloads_.end()) {
        for (size_t fidx : fit->second) {
          overload_candidate c;
          if (probe_concrete_overload(fidx, e, c)) viable.push_back(std::move(c));
        }
      }
      if (git != generic_overloads_.end()) {
        for (const fn_decl *td : git->second) {
          overload_candidate c;
          if (probe_template_overload(*td, e, expected_tid, c)) viable.push_back(std::move(c));
        }
      }
      if (viable.empty()) {
        fail(e->loc, "no matching overload for call to '" + cname + "'");
        return ei;
      }
      int winner = -1;
      for (size_t i = 0; i < viable.size(); ++i) {
        bool beats_all = true;
        for (size_t j = 0; j < viable.size(); ++j) {
          if (i == j) continue;
          if (!overload_candidate_better(viable[i], viable[j])) {
            beats_all = false;
            break;
          }
        }
        if (beats_all) { winner = static_cast<int>(i); break; }
      }
      if (winner < 0) {
        fail(e->loc, "ambiguous call to overloaded function '" + cname + "'");
        return ei;
      }
      const auto &w = viable[static_cast<size_t>(winner)];
      if (!w.is_template) {
        return check_concrete_fn_call(w.concrete_idx, cname, e);
      }
      if (!instantiate_and_check_template_call(*w.tmpl, cname, e, expected_tid, ei)) {
        return ei;
      }
      return record_expr(e, ei);
    }

    case expr_kind::spread:
      fail(e->loc, "spread '...expr' is only valid inside function calls or tuple/array literals");
      return ei;

    case expr_kind::default_arg_expr:
      fail(e->loc, "'default' is only valid as a call argument");
      return ei;

    default:
      fail(e->loc, "unsupported expression in v0");
      return ei;
  }
}


} // namespace ta_comp
