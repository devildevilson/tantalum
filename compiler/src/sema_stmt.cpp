// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"

namespace ta_comp {

bool analyzer::check_function_body_nested(size_t fn_idx) {
  value_guard g_fn_sym(cur_fn_sym_);
  value_guard g_fn_sname(cur_fn_source_name_);
  value_guard g_owner(cur_owner_class_);
  value_guard g_pure(cur_fn_is_pure_);
  value_guard g_ret(cur_ret_type_);
  value_guard g_test(cur_is_test_);
  value_guard g_const_fn(cur_is_const_fn_);
  value_guard g_in_ctor(cur_in_ctor_);
  value_guard g_is_cm(cur_is_copy_or_move_);
  value_guard g_ctor_tid(cur_ctor_class_tid_);
  value_guard g_ctor_init(cur_ctor_inited_);
  value_guard g_ct_types(cur_ct_types_);
  value_guard g_ct_consts(cur_ct_consts_);
  value_guard g_fn_params(cur_fn_params_);
  value_guard g_scopes(scopes_);
  value_guard g_loop(loop_depth_, 0);
  value_guard g_unsafe(unsafe_depth_);
  value_guard g_defer(defer_depth_, 0);
  value_guard g_with_alloc(with_alloc_stack_);
  value_guard g_ct_metas(cur_ct_metas_);
  value_guard g_expr_meta(expr_meta_);
  return check_function_body(fn_idx);
}


bool analyzer::check_function_body(size_t fn_idx) {
  ++timing_.bodies;
  src_scope_guard g_src(*this, res_.functions[fn_idx].src_scope);
  // Copy metadata fields before body checking (res_.functions may reallocate on mono!)
  cur_fn_sym_ = res_.functions[fn_idx].elf_symbol;
  checked_fn_syms_.insert(cur_fn_sym_);
  cur_ct_metas_.clear();
  expr_meta_.clear();
  cur_fn_source_name_ = res_.functions[fn_idx].is_test
                            ? res_.functions[fn_idx].test_title
                            : res_.functions[fn_idx].source_name;
  cur_owner_class_ = res_.functions[fn_idx].owner_class;
  cur_fn_is_pure_ = res_.functions[fn_idx].is_pure;
  unsafe_depth_ = res_.functions[fn_idx].is_unsafe ? 1 : 0;
  cur_ret_type_ = res_.functions[fn_idx].ret_type_id;
  cur_is_test_ = res_.functions[fn_idx].is_test;
  cur_is_const_fn_ = res_.functions[fn_idx].is_const_fn;
  cur_in_ctor_ = res_.functions[fn_idx].is_ctor || res_.functions[fn_idx].is_copy || res_.functions[fn_idx].is_move;
  cur_is_copy_or_move_ = res_.functions[fn_idx].is_copy || res_.functions[fn_idx].is_move;
  cur_ctor_class_tid_ = res_.functions[fn_idx].ctor_class_tid;
  cur_ctor_inited_.clear();
  if (cur_in_ctor_) {
    const auto &ct = res_.types[cur_ctor_class_tid_];
    cur_ctor_inited_.assign(ct.fields.size(), false);
    res_.functions[fn_idx].ctor_field_auto_default.assign(ct.fields.size(), false);
    if (res_.functions[fn_idx].is_ctor) {
      for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
        if (ct.fields[fi].default_expr != nullptr) {
          cur_ctor_inited_[fi] = true;
          res_.functions[fn_idx].ctor_field_auto_default[fi] = true;
        }
      }
    }
  }
  cur_ct_types_ = res_.functions[fn_idx].ct_types;
  cur_ct_consts_ = res_.functions[fn_idx].ct_consts;
  const auto *body = res_.functions[fn_idx].body;
  auto params = res_.functions[fn_idx].params;
  cur_fn_params_ = params;

  scopes_.clear();
  scopes_.emplace_back();
  with_alloc_stack_.clear();
  // Inject compile-time `const` template parameters as constant immutable bindings
  for (const auto &[cname, cv] : cur_ct_consts_) {
    var_binding vb{};
    vb.type_id = cv.type_id;
    vb.is_mut = false;
    const auto &tk = res_.types[cv.type_id].kind;
    if (is_int_type(tk)) { vb.is_const_int = true; vb.const_int = cv.int_val; }
    else if (is_float_type(tk)) { vb.is_const_float = true; vb.const_float = cv.float_val; }
    else if (tk == sem_type_kind::bool_t) { vb.is_const_bool = true; vb.const_bool = cv.bool_val; }
    else if (cv.is_str) { vb.is_const_str = true; vb.const_str = cv.str_val; }
    scopes_.back()[cname] = vb;
  }
  for (const auto &p : params) {
    if (p.default_expr) {
      expr_info di = check_default_arg_expr(p.default_expr, p.type_id);
      if (!ok()) return false;
      if (!types_assignable(di.type_id, p.type_id)) {
        fail(p.default_expr->loc, "default value type mismatch for parameter '" + p.name +
                                  "': expected " + res_.types[p.type_id].name +
                                  ", got " + res_.types[di.type_id].name);
        return false;
      }
    }
    bool is_borrow = param_passed_by_ptr(p, res_.functions[fn_idx]);
    if (!is_borrow && cur_fn_is_pure_ && res_.types[p.type_id].needs_drop) {
      fail({}, "pure function cannot own parameter '" + p.name + "' with a destructor");
      return false;
    }
    if (!is_borrow && !check_fn_allows_drop_error(p.type_id, {})) return false;
    scopes_.back()[p.name] = make_var_binding(p.type_id, p.is_mut, is_borrow);
  }

  // Body locals go in a scope of their own, apart from the parameters.
  {
    scope_guard body_scope(scopes_);
    if (body) {
      for (const auto &bs : *body) {
        if (!check_stmt(bs.get())) return false;
      }
    }
  }

  if (cur_in_ctor_ && (!body || !block_always_exits(*body))) {
    const auto &ct = res_.types[cur_ctor_class_tid_];
    for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
      if (!cur_ctor_inited_[fi]) {
        fail({}, "constructor of class '" + ct.name + "' does not initialize field '" +
                 ct.fields[fi].name + "'");
        return false;
      }
    }
  }
  cur_in_ctor_ = false;
  cur_is_copy_or_move_ = false;
  unsafe_depth_ = 0;
  return true;
}


bool analyzer::check_stmt_list(const std::vector<stmt_ptr> &stmts) {
  for (const auto &s : stmts) {
    if (!check_stmt(s.get())) return false;
  }
  return true;
}


bool analyzer::check_block(const std::vector<stmt_ptr> &stmts) {
  scope_guard sg(scopes_);
  return check_stmt_list(stmts);
}


bool analyzer::check_stmt(const stmt *s) {
  switch (s->kind) {
    case stmt_kind::var_decl: {
      // Compile-time meta variable binding: `m := meta T` / `fs := (meta T).fields`
      if (!s->type && !s->is_mut) {
        ct_meta_val mv{};
        std::string saved_err = res_.error;
        bool is_m = eval_meta_expr(s->expr1.get(), mv);
        if (!ok()) return false;
        if (is_m) {
          cur_ct_metas_[s->name] = mv;
          auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
          si.is_ct_only = true;
          si.var_type_id = tid_unit_;
          return true;
        }
        res_.error = std::move(saved_err);
      }
      // Compile-time type variable binding: `T := cond ? abc_t : def_t` / `T := ta::typeof(x)`
      if (!s->type && !s->is_mut && is_type_expr_arg(s->expr1.get())) {
        uint32_t ttid = resolve_expr_as_type(s->expr1.get());
        if (!ok()) return false;
        cur_ct_types_[s->name] = ttid;
        auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
        si.is_ct_only = true;
        si.var_type_id = tid_unit_;
        return true;
      }
      uint32_t expected = 0;
      bool has_explicit = (s->type != nullptr);
      bool is_inferred_ref = false;
      bool inferred_ref_mut = false;
      if (has_explicit) {
        if (s->type->kind == type_expr_kind::ref_t && s->type->args.empty()) {
          is_inferred_ref = true;
          inferred_ref_mut = s->type->is_mut;
          has_explicit = false;
        } else {
          expected = resolve_type(s->type.get(), cur_owner_class_);
          if (!ok()) return false;
        }
      }
      bool want_mut_ref_ctx = (is_inferred_ref && inferred_ref_mut) ||
                              (has_explicit && res_.types[expected].kind == sem_type_kind::ref_t &&
                               res_.types[expected].is_mut_ref);
      bool prev_dc = direct_ctor_ctx_;
      bool prev_mlc = in_mut_lvalue_ctx_;
      direct_ctor_ctx_ = has_explicit;
      if (want_mut_ref_ctx) in_mut_lvalue_ctx_ = true;
      const expr *init_slot = s->expr1.get();
      if (init_slot && init_slot->kind == expr_kind::or_else) init_slot = init_slot->lhs.get();
      value_guard slot_g(alloc_init_slot_, init_slot);
      value_guard slot_ret_g(alloc_slot_is_return_, false);
      value_guard bound_g(alloc_init_bound_, std::string{});
      expr_info ei = check_expr(s->expr1.get(), has_explicit ? expected : UINT32_MAX);
      std::string init_bound = alloc_init_bound_;
      direct_ctor_ctx_ = prev_dc;
      in_mut_lvalue_ctx_ = prev_mlc;
      if (!ok()) return false;
      if (is_inferred_ref) {
        uint32_t base_tid = strip_ref(ei.type_id);
        expected = intern_ref_type(base_tid, inferred_ref_mut);
        has_explicit = true;
      }

      // Tuple-to-class conversion: `c : my_class = tup` (named or positional tuple value!)
      if (has_explicit && !types_assignable(ei.type_id, expected) &&
          res_.types[expected].kind == sem_type_kind::class_t &&
          res_.types[ei.type_id].kind == sem_type_kind::tuple_t) {
        const auto &ct = res_.types[expected];
        if (ct.fields_ctor_replaced) {
          fail(s->loc, "tuple conversion would bypass the constructor of '" + ct.name + "'");
          return false;
        }
        const auto &tt = res_.types[ei.type_id];
        std::vector<uint32_t> fmap(ct.fields.size(), UINT32_MAX);
        if (tt.is_named_tuple) {
          for (size_t ti = 0; ti < tt.fields.size(); ++ti) {
            uint32_t found_fi = UINT32_MAX;
            for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
              if (ct.fields[fi].name == tt.fields[ti].name) { found_fi = fi; break; }
            }
            if (found_fi == UINT32_MAX) {
              fail(s->loc, "tuple field '" + tt.fields[ti].name + "' does not exist in class '" + ct.name + "'");
              return false;
            }
            if (tt.fields[ti].type_id != ct.fields[found_fi].type_id) {
              fail(s->loc, "tuple field '" + tt.fields[ti].name + "' type mismatch converting to '" +
                           ct.name + "': expected " + res_.types[ct.fields[found_fi].type_id].name +
                           ", got " + res_.types[tt.fields[ti].type_id].name);
              return false;
            }
            fmap[found_fi] = static_cast<uint32_t>(ti);
          }
        } else {
          if (tt.fields.size() > ct.fields.size()) {
            fail(s->loc, "tuple arity (" + std::to_string(tt.fields.size()) +
                         ") exceeds field count of class '" + ct.name + "'");
            return false;
          }
          for (size_t i = 0; i < tt.fields.size(); ++i) {
            if (tt.fields[i].type_id != ct.fields[i].type_id) {
              fail(s->loc, "tuple element " + std::to_string(i) + " type mismatch converting to '" +
                           ct.name + "': expected " + res_.types[ct.fields[i].type_id].name +
                           ", got " + res_.types[tt.fields[i].type_id].name);
              return false;
            }
            fmap[i] = static_cast<uint32_t>(i);
          }
        }
        for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
          if (fmap[fi] == UINT32_MAX && !ct.fields[fi].default_expr &&
              !res_.types[ct.fields[fi].type_id].can_default_construct) {
            fail(s->loc, "missing field '" + ct.fields[fi].name +
                         "' converting tuple to class '" + ct.name + "'");
            return false;
          }
          if (fmap[fi] == UINT32_MAX && !ct.fields[fi].default_expr &&
              !check_implicit_default(ct.fields[fi].type_id, s->loc)) return false;
        }
        if (!check_value_consumed(s->expr1.get(), ei.type_id)) return false;
        if (!check_fn_allows_drop_error(expected, s->loc)) return false;
        auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
        si.var_type_id = expected;
        si.var_tuple_to_class = true;
        si.var_tuple_field_map = std::move(fmap);
        scopes_.back()[s->name] = make_var_binding(expected, s->is_mut);
        return true;
      }

      if (has_explicit && !types_assignable(ei.type_id, expected)) {
        std::string hint;
        if (res_.types[expected].kind == sem_type_kind::class_t) {
          hint = " (use '{...}' or '" + res_.types[expected].name + "{...}' for explicit construction)";
        }
        fail(s->loc, "type mismatch in declaration of '" + s->name + "': expected " +
                     res_.types[expected].name + ", got " + res_.types[ei.type_id].name + hint);
        return false;
      }
      uint32_t vtid = has_explicit ? expected : ei.type_id;
      if (!prepare_assignment_coercion(s->expr1.get(), ei.type_id, vtid)) return false;
      if (!check_fn_allows_drop_error(vtid, s->loc)) return false;
      res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = vtid;
      var_binding vb = make_var_binding(vtid, s->is_mut);
      vb.alloc_bound_to = std::move(init_bound);
      if (!s->is_mut) {
        vb.is_const_int = ei.is_const_int;
        vb.const_int = ei.const_int;
        vb.is_const_float = ei.is_const_float;
        vb.const_float = ei.const_float;
        vb.is_const_bool = ei.is_const_bool;
        vb.const_bool = ei.const_bool;
        vb.is_const_str = ei.is_const_str;
        vb.const_str = ei.const_str;
        vb.tavl_val = ei.tavl_val;
      }
      scopes_.back()[s->name] = std::move(vb);
      return true;
    }

    case stmt_kind::tuple_destr: {
      expr_info ei = check_expr(s->expr1.get(), UINT32_MAX);
      if (!ok()) return false;
      if (!check_value_consumed(s->expr1.get(), ei.type_id)) return false;
      const auto &tt = res_.types[ei.type_id];
      if (tt.kind != sem_type_kind::tuple_t && tt.kind != sem_type_kind::class_t) {
        fail(s->loc, "cannot destructure non-tuple/non-class type " + tt.name);
        return false;
      }
      if (tt.fields.size() != s->names.size()) {
        fail(s->loc, "destructuring arity mismatch");
        return false;
      }
      stmt_info si;
      for (size_t i = 0; i < s->names.size(); ++i) {
        uint32_t ft = tt.fields[i].type_id;
        if (!check_fn_allows_drop_error(ft, s->loc)) return false;
        si.destr_type_ids.push_back(ft);
        bool is_m = (i < s->names_mut.size()) && s->names_mut[i];
        if (s->names[i] != "_") scopes_.back()[s->names[i]] = make_var_binding(ft, is_m);
      }
      res_.fn_stmt_info[cur_fn_sym_][s] = std::move(si);
      return true;
    }

    case stmt_kind::destructure_assign: {
      expr_info ei = check_expr(s->expr1.get(), UINT32_MAX);
      if (!ok()) return false;
      const auto &tt = res_.types[ei.type_id];
      if (tt.kind != sem_type_kind::tuple_t && tt.kind != sem_type_kind::class_t) {
        fail(s->loc, "cannot destructure-assign non-tuple/non-class type " + tt.name);
        return false;
      }
      if (tt.fields.size() != s->names.size()) {
        fail(s->loc, "destructuring assignment arity mismatch");
        return false;
      }
      if (!check_value_consumed(s->expr1.get(), ei.type_id)) return false;
      stmt_info si;
      for (size_t i = 0; i < s->names.size(); ++i) {
        uint32_t ft = tt.fields[i].type_id;
        if (!check_fn_allows_drop_error(ft, s->loc)) return false;
        si.destr_type_ids.push_back(ft);
        if (s->names[i] == "_") continue;
        auto *vb = lookup_var(s->names[i]);
        if (!vb) {
          fail(s->loc, "unknown variable '" + s->names[i] + "' in destructuring assignment");
          return false;
        }
        bool lhs_is_mut_ref = (res_.types[vb->type_id].kind == sem_type_kind::ref_t &&
                               res_.types[vb->type_id].is_mut_ref);
        if (!vb->is_mut && !lhs_is_mut_ref) {
          fail(s->loc, "cannot assign to immutable variable '" + s->names[i] + "'");
          return false;
        }
        uint32_t eff_dst = strip_ref(vb->type_id);
        if (!types_assignable(ft, eff_dst)) {
          fail(s->loc, "type mismatch in destructuring assignment to '" + s->names[i] +
                       "': expected " + res_.types[eff_dst].name +
                       ", got " + res_.types[ft].name);
          return false;
        }
      }
      res_.fn_stmt_info[cur_fn_sym_][s] = std::move(si);
      return true;
    }

    case stmt_kind::assign: {
      // Inside `ctor`/`copy`/`move`: first assignment to a field of `this` initializes it!
      if (cur_in_ctor_) {
        uint32_t ctor_fi = UINT32_MAX;
        const auto &ct = res_.types[cur_ctor_class_tid_];
        if (s->expr1->kind == expr_kind::ident && !lookup_var(s->expr1->text)) {
          for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
            if (ct.fields[fi].name == s->expr1->text) { ctor_fi = fi; break; }
          }
        } else if (s->expr1->kind == expr_kind::field &&
                   s->expr1->lhs && s->expr1->lhs->kind == expr_kind::this_expr) {
          for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
            if (ct.fields[fi].name == s->expr1->text) { ctor_fi = fi; break; }
          }
        }
        if (ctor_fi != UINT32_MAX) {
          uint32_t ftid = ct.fields[ctor_fi].type_id;
          bool was_inited = cur_ctor_inited_[ctor_fi];
          if (!was_inited && s->assign_op != token_kind::eq) {
            fail(s->loc, "cannot use compound assignment on uninitialized field '" +
                         ct.fields[ctor_fi].name + "'");
            return false;
          }
          // Check RHS BEFORE marking field initialized (so `b = b + 1` catches uninitialized read!)
          expr_info ri = check_expr(s->expr2.get(), ftid);
          if (!ok()) return false;
          if (!types_assignable(ri.type_id, ftid)) {
            fail(s->loc, "type mismatch initializing field '" + ct.fields[ctor_fi].name + "': expected " +
                         res_.types[ftid].name + ", got " + res_.types[ri.type_id].name);
            return false;
          }
          if (!prepare_assignment_coercion(s->expr2.get(), ri.type_id, ftid)) return false;

          // Record LHS expr_info so codegen emits the exact field pointer on `this`
          expr_info li{};
          li.type_id = ftid;
          li.field_index = ctor_fi;
          if (s->expr1->kind == expr_kind::ident) {
            li.resolved_symbol = "__implicit_this_field";
          } else {
            expr_info ti{};
            ti.type_id = cur_ctor_class_tid_;
            record_expr(s->expr1->lhs.get(), ti);
          }
          record_expr(s->expr1.get(), li);

          if (!was_inited) {
            cur_ctor_inited_[ctor_fi] = true;
            auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
            si.is_ctor_first_init = true;
            si.ctor_init_field_idx = ctor_fi;
          }
          return true;
        }
      }

      uint32_t lhs_tid = 0;
      {
        bool prev_mlc = in_mut_lvalue_ctx_;
        in_mut_lvalue_ctx_ = true;
        bool mut_ok = check_lvalue_mutable(s->expr1.get());
        if (!mut_ok) { in_mut_lvalue_ctx_ = prev_mlc; return false; }
        expr_info li = check_expr(s->expr1.get(), UINT32_MAX);
        in_mut_lvalue_ctx_ = prev_mlc;
        if (!ok()) return false;
        lhs_tid = li.type_id;
      }
      uint32_t eff_lhs_tid = strip_ref(lhs_tid);
      // Compound operator overloading on classes (`a += b` -> `a.operator+=(b)`)
      if (s->assign_op != token_kind::eq && res_.types[eff_lhs_tid].kind == sem_type_kind::class_t) {
        std::string opm = op_method_name(s->assign_op, false);
        std::string mkey = res_.types[eff_lhs_tid].name + "::" + opm;
        auto mit = methods_.find(mkey);
        if (mit == methods_.end()) {
          fail(s->loc, "class '" + res_.types[eff_lhs_tid].name + "' does not define '" + opm + "'");
          return false;
        }
        res_.functions[mit->second].is_used = true;
        const sem_fn sm = res_.functions[mit->second];
        if (cur_fn_is_pure_ && !sm.is_pure) {
          fail(s->loc, "pure function cannot call non-pure operator '" + mkey + "'");
          return false;
        }
        if (sm.is_unsafe && unsafe_depth_ == 0) {
          fail(s->loc, "calling unsafe operator '" + mkey + "' requires an 'unsafe' block or 'unsafe fn'");
          return false;
        }
        if (sm.params.size() != 2 || !sm.params[0].is_this || !sm.params[0].is_mut) {
          fail(s->loc, "operator '" + mkey + "' must take (this : mut self, rhs)");
          return false;
        }
        uint32_t pt = sm.params[1].type_id;
        expr_info ri = check_expr(s->expr2.get(), pt);
        if (!ok()) return false;
        if (!types_assignable(ri.type_id, pt)) {
          fail(s->loc, "argument type mismatch calling '" + mkey + "': expected " +
                       res_.types[pt].name + ", got " + res_.types[ri.type_id].name);
          return false;
        }
        bool by_ptr = sm.params[1].is_this;
        if (!by_ptr && !prepare_assignment_coercion(s->expr2.get(), ri.type_id, pt)) return false;
        auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
        si.is_op_assign = true;
        si.op_assign_sym = sm.elf_symbol;
        si.op_assign_rhs_by_ptr = by_ptr;
        return true;
      }
      expr_info ri = check_expr(s->expr2.get(), eff_lhs_tid);
      if (!ok()) return false;
      if (s->assign_op == token_kind::pipe_eq || s->assign_op == token_kind::amp_eq ||
          s->assign_op == token_kind::caret_eq) {
        const auto &lt = res_.types[eff_lhs_tid];
        uint32_t eff_rhs_tid = strip_ref(ri.type_id);
        bool ok_bit = (is_int_type(lt.kind) && eff_rhs_tid == eff_lhs_tid) ||
                      (lt.kind == sem_type_kind::flags_t &&
                       (eff_rhs_tid == eff_lhs_tid || eff_rhs_tid == lt.elem_type_id));
        if (!ok_bit) {
          fail(s->loc, "bitwise compound assignment requires matching integer or flags(E) types: " +
                       lt.name + " vs " + res_.types[ri.type_id].name);
          return false;
        }
        return true;
      }
      if (s->assign_op == token_kind::percent_eq || s->assign_op == token_kind::shl_eq ||
          s->assign_op == token_kind::shr_eq) {
        if (!is_int_type(res_.types[eff_lhs_tid].kind)) {
          fail(s->loc, "compound integer assignment requires integer type, got " +
                       res_.types[eff_lhs_tid].name);
          return false;
        }
      } else if (s->assign_op != token_kind::eq) {
        if (!is_numeric_type(res_.types[eff_lhs_tid].kind)) {
          fail(s->loc, "compound arithmetic assignment requires numeric type, got " +
                       res_.types[eff_lhs_tid].name);
          return false;
        }
      }
      if (!types_assignable(ri.type_id, eff_lhs_tid)) {
        fail(s->loc, "type mismatch in assignment: " + res_.types[eff_lhs_tid].name +
                     " vs " + res_.types[ri.type_id].name);
        return false;
      }
      if (!prepare_assignment_coercion(s->expr2.get(), ri.type_id, eff_lhs_tid)) return false;
      return true;
    }

    case stmt_kind::expr_stmt: {
      const expr *prev_discarded = or_discarded_;
      or_discarded_ = (s->expr1->kind == expr_kind::or_else && s->expr1->or_is_block) ? s->expr1.get() : nullptr;
      expr_info ei = check_expr(s->expr1.get(), UINT32_MAX);
      or_discarded_ = prev_discarded;
      if (!ok()) return false;
      // An error is never dropped silently: it is propagated or handled with `or`, or
      // discarded explicitly with `or {}`.
      const auto &rt = res_.types[ei.type_id];
      bool carries_error = rt.kind == sem_type_kind::error_t;
      if (rt.kind == sem_type_kind::variant_t) {
        for (uint32_t alt : rt.variant_alts) carries_error = carries_error || alt == tid_err_;
      }
      if (carries_error) {
        fail(s->expr1->loc, "result of type " + rt.name +
                            " is ignored: handle the error with 'or' ('or return', 'or { ... }', 'or {}' to discard it)" +
                            (rt.kind == sem_type_kind::variant_t && rt.variant_alts.size() > 2 ? " or 'match'" : ""));
        return false;
      }
      bool is_bare_lval = (s->expr1->kind == expr_kind::ident ||
                           s->expr1->kind == expr_kind::field ||
                           s->expr1->kind == expr_kind::index ||
                           s->expr1->kind == expr_kind::this_expr);
      if (!is_bare_lval && res_.types[ei.type_id].needs_drop) {
        if (!check_fn_allows_drop_error(ei.type_id, s->loc)) return false;
      }
      return true;
    }

    case stmt_kind::local_fn: {
      if (scopes_.back().count(s->name)) {
        fail(s->loc, "duplicate local variable/functor '" + s->name + "'");
        return false;
      }
      std::vector<lambda_cap_init> caps;
      uint32_t ctid = 0;
      bool is_mut = false;
      if (!synthesize_lambda_or_local_fn(*s->local_fn_decl, caps, ctid, is_mut)) return false;
      if (!check_fn_allows_drop_error(ctid, s->loc)) return false;
      auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
      si.var_type_id = ctid;
      si.local_fn_caps = std::move(caps);
      scopes_.back()[s->name] = make_var_binding(ctid, is_mut);
      return true;
    }

    case stmt_kind::return_stmt: {
      if (defer_depth_ > 0) {
        fail(s->loc, "'return' is not allowed inside 'defer' / 'errdefer'");
        return false;
      }
      if (cur_is_test_) {
        fail(s->loc, "'return' not allowed directly inside test block (use assert)");
        return false;
      }
      if (!s->expr1) {
        if (cur_ret_type_ != tid_unit_) {
          fail(s->loc, "missing return value for function returning " + res_.types[cur_ret_type_].name);
          return false;
        }
        return true;
      }
      bool prev_mlc = in_mut_lvalue_ctx_;
      if (res_.types[cur_ret_type_].kind == sem_type_kind::ref_t && res_.types[cur_ret_type_].is_mut_ref) {
        in_mut_lvalue_ctx_ = true;
      }
      expr_info ei{};
      {
        value_guard slot_g(alloc_init_slot_, static_cast<const expr *>(s->expr1.get()));
        value_guard slot_ret_g(alloc_slot_is_return_, true);
        ei = check_expr(s->expr1.get(), cur_ret_type_);
      }
      in_mut_lvalue_ctx_ = prev_mlc;
      if (!ok()) return false;
      if (s->expr1->kind == expr_kind::ident) {
        // Implicit move of a local on return
        std::string bound = alloc_bound_of(s->expr1->text);
        if (!bound.empty()) {
          value_guard slot_g(alloc_init_slot_, static_cast<const expr *>(s->expr1.get()));
          value_guard slot_ret_g(alloc_slot_is_return_, true);
          if (!bind_alloc_result(s->expr1.get(), bound)) return false;
        }
      }
      if (!types_assignable(ei.type_id, cur_ret_type_)) {
        fail(s->loc, "return type mismatch: expected " + res_.types[cur_ret_type_].name +
                     ", got " + res_.types[ei.type_id].name);
        return false;
      }
      if (!prepare_assignment_coercion(s->expr1.get(), ei.type_id, cur_ret_type_)) return false;
      return true;
    }

    case stmt_kind::if_stmt: {
      expr_info ci = check_expr(s->expr1.get(), tid_bool_);
      if (!ok()) return false;
      if (strip_ref(ci.type_id) != tid_bool_) {
        fail(s->expr1->loc, "if condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
        return false;
      }
      if (s->is_const_if) {
        if (!ci.is_const_bool) {
          fail(s->expr1->loc, "'const if' condition must be a compile-time bool constant");
          return false;
        }
        if (ci.const_bool) {
          res_.fn_stmt_info[cur_fn_sym_][s].const_if_taken = 1;
          return check_block(s->body);
        } else {
          res_.fn_stmt_info[cur_fn_sym_][s].const_if_taken = 2;
          if (!s->else_body.empty()) return check_block(s->else_body);
          return true;
        }
      }
      // Flow-sensitive variant narrowing on `if v is T { ... } else { ... }`!
      auto before_ctor_init = cur_ctor_inited_;
      if (ci.is_runtime_variant_is && s->expr1->kind == expr_kind::is_type &&
          s->expr1->lhs && s->expr1->lhs->kind == expr_kind::ident) {
        std::string vname = s->expr1->lhs->text;
        uint32_t vtid = res_.fn_expr_info[cur_fn_sym_][s->expr1->lhs.get()].type_id;
        const auto &vt = res_.types[vtid];
        uint32_t alt_idx = ci.variant_alt_index;
        uint32_t alt_tid = vt.variant_alts[alt_idx];
        auto *orig_vb = lookup_var(vname);
        bool orig_mut = orig_vb ? orig_vb->is_mut : false;
        bool orig_borrow = orig_vb ? orig_vb->is_borrow_param : false;

        stmt_info si;
        si.narrow_var = vname;
        si.narrow_src_tid = vtid;
        si.narrow_then_tid = alt_tid;
        si.narrow_then_alt = alt_idx;

        // Check then-branch with `vname` narrowed to `alt_tid`
        scopes_.emplace_back();
        var_binding nvb = make_var_binding(alt_tid, orig_mut, orig_borrow);
        nvb.is_narrow_alias = true;
        scopes_.back()[vname] = std::move(nvb);
        bool ok_then = check_stmt_list(s->body);
        scopes_.pop_back();
        if (!ok_then) return false;

        // Check else-branch (if 2-alternative variant, narrow to remaining alternative!)
        if (!s->else_body.empty()) {
          bool is_chained_if = (s->else_body.size() == 1 && s->else_body[0]->kind == stmt_kind::if_stmt);
          if (!is_chained_if && vt.variant_alts.size() == 2) {
            uint32_t other_alt = 1u - alt_idx;
            uint32_t other_tid = vt.variant_alts[other_alt];
            si.has_else_narrow = true;
            si.narrow_else_tid = other_tid;
            si.narrow_else_alt = other_alt;
            scopes_.emplace_back();
            var_binding evb = make_var_binding(other_tid, orig_mut, orig_borrow);
            evb.is_narrow_alias = true;
            scopes_.back()[vname] = std::move(evb);
            bool ok_else = check_stmt_list(s->else_body);
            scopes_.pop_back();
            if (!ok_else) return false;
          } else {
            if (!check_block(s->else_body)) return false;
          }
        }
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(si);
        return true;
      }
      if (!check_block(s->body)) return false;
      auto ctor_then = cur_ctor_inited_;
      bool then_exits = block_always_exits(s->body);
      cur_ctor_inited_ = before_ctor_init;
      auto ctor_else = before_ctor_init;
      bool else_exits = false;
      if (!s->else_body.empty()) {
        if (!check_block(s->else_body)) return false;
        ctor_else = cur_ctor_inited_;
        else_exits = block_always_exits(s->else_body);
      }
      if (then_exits && !else_exits) {
        cur_ctor_inited_ = ctor_else;
      } else if (!then_exits && else_exits) {
        cur_ctor_inited_ = ctor_then;
      } else if (!then_exits && !else_exits) {
        for (size_t fi = 0; fi < cur_ctor_inited_.size(); ++fi) {
          cur_ctor_inited_[fi] = ctor_then[fi] && ctor_else[fi];
        }
      }
      return true;
    }

    case stmt_kind::match_stmt: {
      expr_info si = check_expr(s->expr1.get(), UINT32_MAX);
      if (!ok()) return false;
      const auto &vt = res_.types[si.type_id];
      if (vt.kind == sem_type_kind::enum_t) {
        stmt_info minfo;
        minfo.match_src_tid = si.type_id;
        minfo.is_enum_match = true;
        std::vector<bool> covered(vt.enum_variants.size(), false);
        bool has_else = false;
        for (const auto &arm : s->match_arms) {
          match_arm_info ai;
          ai.is_else = arm.is_else;
          if (arm.is_else) {
            if (has_else) { fail(arm.loc, "duplicate 'else' arm in match"); return false; }
            has_else = true;
            minfo.match_arms.push_back(ai);
            if (!check_block(arm.body)) return false;
            continue;
          }
          if (!arm.type || arm.type->kind != type_expr_kind::named) {
            fail(arm.loc, "enum match arm must be an enum variant name (e.g. " + vt.name + "::...)");
            return false;
          }
          std::string raw = arm.type->name;
          std::string vname = raw;
          auto sep = raw.rfind("::");
          if (sep != std::string::npos) {
            std::string pfx = raw.substr(0, sep);
            if (pfx != vt.name) {
              fail(arm.loc, "match arm '" + raw + "' does not belong to enum '" + vt.name + "'");
              return false;
            }
            vname = raw.substr(sep + 2);
          }
          int found_vi = -1;
          for (size_t vi = 0; vi < vt.enum_variants.size(); ++vi) {
            if (vt.enum_variants[vi].name == vname) { found_vi = static_cast<int>(vi); break; }
          }
          if (found_vi < 0) {
            fail(arm.loc, "enum '" + vt.name + "' has no variant '" + vname + "'");
            return false;
          }
          if (vt.enum_variants[static_cast<size_t>(found_vi)].is_composite_mask) {
            fail(arm.loc, "cannot match single flag '" + vt.name + "' against composite mask '" + vname + "'");
            return false;
          }
          if (covered[static_cast<size_t>(found_vi)]) {
            fail(arm.loc, "duplicate match arm for enum variant '" + vname + "'");
            return false;
          }
          covered[static_cast<size_t>(found_vi)] = true;
          ai.enum_val = vt.enum_variants[static_cast<size_t>(found_vi)].value;
          minfo.match_arms.push_back(ai);
          if (!check_block(arm.body)) return false;
        }
        if (!has_else) {
          for (size_t vi = 0; vi < vt.enum_variants.size(); ++vi) {
            if (vt.enum_variants[vi].is_composite_mask) continue;
            if (!covered[vi]) {
              fail(s->loc, "non-exhaustive enum match: missing variant '" +
                           vt.name + "::" + vt.enum_variants[vi].name + "'");
              return false;
            }
          }
        }
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(minfo);
        return true;
      }
      if (vt.kind == sem_type_kind::error_t) {
        stmt_info minfo;
        minfo.match_src_tid = si.type_id;
        minfo.is_error_match = true;
        bool has_else = false;
        std::set<std::string> seen_errs;
        for (const auto &arm : s->match_arms) {
          match_arm_info ai;
          ai.is_else = arm.is_else;
          if (arm.is_else) {
            if (has_else) { fail(arm.loc, "duplicate 'else' arm in match"); return false; }
            has_else = true;
            minfo.match_arms.push_back(ai);
            if (!check_block(arm.body)) return false;
            continue;
          }
          if (!arm.type || arm.type->kind != type_expr_kind::named) {
            fail(arm.loc, "error match arm must be a declared error name");
            return false;
          }
          auto erit = error_by_name_.find(arm.type->name);
          if (erit == error_by_name_.end()) {
            fail(arm.loc, "unknown error '" + arm.type->name + "' in match arm");
            return false;
          }
          if (!seen_errs.insert(arm.type->name).second) {
            fail(arm.loc, "duplicate match arm for error '" + arm.type->name + "'");
            return false;
          }
          ai.error_sym = res_.errors[erit->second].slot_symbol;
          res_.errors[erit->second].used = true;
          minfo.match_arms.push_back(ai);
          if (!check_block(arm.body)) return false;
        }
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(minfo);
        return true;
      }
      if (is_int_type(vt.kind) || is_char_type(vt.kind) || vt.kind == sem_type_kind::bool_t) {
        stmt_info minfo;
        minfo.match_src_tid = si.type_id;
        minfo.is_int_match = true;
        bool has_else = false;
        std::set<int64_t> seen_vals;
        for (const auto &arm : s->match_arms) {
          match_arm_info ai;
          ai.is_else = arm.is_else;
          if (arm.is_else) {
            if (has_else) { fail(arm.loc, "duplicate 'else' arm in match"); return false; }
            has_else = true;
            minfo.match_arms.push_back(ai);
            if (!check_block(arm.body)) return false;
            continue;
          }
          if (!arm.is_value_arm || !arm.value_expr) {
            fail(arm.loc, "integer/char/bool match arm must be a compile-time constant literal");
            return false;
          }
          expr_info vi = check_expr(arm.value_expr.get(), si.type_id);
          if (!ok()) return false;
          if (vi.type_id != si.type_id || (!vi.is_const_int && !vi.is_const_bool)) {
            fail(arm.loc, "match arm value must be a compile-time constant of type " + vt.name);
            return false;
          }
          int64_t val = vi.is_const_bool ? (vi.const_bool ? 1 : 0) : vi.const_int;
          if (!seen_vals.insert(val).second) {
            fail(arm.loc, "duplicate match arm value " + std::to_string(val));
            return false;
          }
          ai.enum_val = val;
          minfo.match_arms.push_back(ai);
          if (!check_block(arm.body)) return false;
        }
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(minfo);
        return true;
      }
      if (vt.kind != sem_type_kind::variant_t) {
        fail(s->expr1->loc, "'match' subject must be a variant(...), enum, error, or integer/char/bool, got " + vt.name);
        return false;
      }
      stmt_info minfo;
      minfo.match_src_tid = si.type_id;
      bool orig_mut = false;
      bool orig_borrow = false;
      if (s->expr1->kind == expr_kind::ident) {
        minfo.match_var = s->expr1->text;
        if (auto *ovb = lookup_var(minfo.match_var)) {
          orig_mut = ovb->is_mut;
          orig_borrow = ovb->is_borrow_param;
        }
      }

      std::vector<bool> covered(vt.variant_alts.size(), false);
      bool has_else = false;

      for (const auto &arm : s->match_arms) {
        match_arm_info ai;
        ai.is_else = arm.is_else;
        if (arm.is_else) {
          if (has_else) {
            fail(arm.loc, "duplicate 'else' arm in match");
            return false;
          }
          has_else = true;
          minfo.match_arms.push_back(ai);
          if (!check_block(arm.body)) return false;
          continue;
        }
        uint32_t arm_tid = resolve_type(arm.type.get(), cur_owner_class_);
        if (!ok()) return false;
        int aidx = find_variant_alt(si.type_id, arm_tid);
        if (aidx < 0) {
          fail(arm.loc, "type '" + res_.types[arm_tid].name + "' is not an alternative of " + vt.name);
          return false;
        }
        if (covered[static_cast<size_t>(aidx)]) {
          fail(arm.loc, "duplicate match arm for type '" + res_.types[arm_tid].name + "'");
          return false;
        }
        covered[static_cast<size_t>(aidx)] = true;
        ai.alt_index = static_cast<uint32_t>(aidx);
        ai.arm_tid = arm_tid;
        minfo.match_arms.push_back(ai);

        scopes_.emplace_back();
        if (!minfo.match_var.empty()) {
          var_binding avb = make_var_binding(arm_tid, orig_mut, orig_borrow);
          avb.is_narrow_alias = true;
          scopes_.back()[minfo.match_var] = std::move(avb);
        }
        bool ok_arm = check_stmt_list(arm.body);
        scopes_.pop_back();
        if (!ok_arm) return false;
      }

      if (!has_else) {
        for (size_t i = 0; i < covered.size(); ++i) {
          if (!covered[i]) {
            fail(s->loc, "non-exhaustive match: missing alternative '" +
                         res_.types[vt.variant_alts[i]].name + "'");
            return false;
          }
        }
      }
      res_.fn_stmt_info[cur_fn_sym_][s] = std::move(minfo);
      return true;
    }

    case stmt_kind::while_stmt: {
      expr_info ci = check_expr(s->expr1.get(), tid_bool_);
      if (!ok()) return false;
      if (strip_ref(ci.type_id) != tid_bool_) {
        fail(s->expr1->loc, "while condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
        return false;
      }
      loop_depth_++;
      scopes_.emplace_back();
      bool r = check_stmt_list(s->body);
      scopes_.pop_back();
      loop_depth_--;
      return r;
    }

    case stmt_kind::for_range: {
      expr_info si{}, ei{};
      if (s->expr1->kind == expr_kind::int_lit && s->expr2->kind != expr_kind::int_lit) {
        ei = check_expr(s->expr2.get(), UINT32_MAX);
        if (!ok()) return false;
        if (!is_int_type(res_.types[ei.type_id].kind)) {
          fail(s->expr2->loc, "for range end must be integer");
          return false;
        }
        si = check_expr(s->expr1.get(), ei.type_id);
        if (!ok()) return false;
      } else {
        si = check_expr(s->expr1.get(), UINT32_MAX);
        if (!ok()) return false;
        if (!is_int_type(res_.types[si.type_id].kind)) {
          fail(s->expr1->loc, "for range start must be integer");
          return false;
        }
        ei = check_expr(s->expr2.get(), si.type_id);
        if (!ok()) return false;
      }
      if (ei.type_id != si.type_id) {
        fail(s->expr2->loc, "for range bounds must have matching integer types");
        return false;
      }
      if (s->is_const_for) {
        // `const for i := a..b` is unrolled: in each iteration `i` is a compile-time constant
        // (a tuple index, a template or const fn argument, a `const if` operand).
        if (s->is_mut) {
          fail(s->loc, "'const for' over a range cannot be 'mut'");
          return false;
        }
        if (!si.is_const_int || !ei.is_const_int) {
          fail(s->loc, "'const for' range bounds must be compile-time integers");
          return false;
        }
        const int64_t last = s->range_inclusive ? ei.const_int : ei.const_int - 1;
        if (last >= si.const_int && last - si.const_int >= 4096) {
          fail(s->loc, "'const for' range unrolls more than 4096 iterations");
          return false;
        }
        stmt_info finfo;
        finfo.is_const_for_type_tuple = true;
        const std::string parent_sym = cur_fn_sym_;
        const uint32_t fc_id = const_for_counter_++;
        for (int64_t k = si.const_int; k <= last; ++k) {
          const_for_iter it_rec;
          it_rec.sub_key = parent_sym + "#fc" + std::to_string(fc_id) + "_" + std::to_string(k - si.const_int);
          it_rec.is_type_iter = true;
          it_rec.elem_tid = tid_unit_;
          cur_fn_sym_ = it_rec.sub_key;
          value_guard g_meta(expr_meta_); // meta results differ between iterations
          expr_meta_.clear();
          scopes_.emplace_back();
          var_binding vb = make_var_binding(si.type_id, false);
          vb.is_const_int = true;
          vb.const_int = k;
          scopes_.back()[s->name] = vb;
          bool ok_b = true;
          for (const auto &bs : s->body) {
            if (!check_stmt(bs.get())) { ok_b = false; break; }
          }
          scopes_.pop_back();
          cur_fn_sym_ = parent_sym;
          if (!ok_b) return false;
          finfo.const_for_iters.push_back(std::move(it_rec));
        }
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(finfo);
        return true;
      }
      res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = si.type_id;
      scopes_.emplace_back();
      scopes_.back()[s->name] = make_var_binding(si.type_id, s->is_mut);
      loop_depth_++;
      bool r = check_stmt_list(s->body);
      loop_depth_--;
      scopes_.pop_back();
      return r;
    }

    case stmt_kind::for_each: {
      // Compile-time unrolled `const for x := tup { ... }` (supports meta lists, type-tuples & value-tuples!)
      if (s->is_const_for) {
        stmt_info finfo;
        std::string parent_sym = cur_fn_sym_;
        uint32_t fc_id = const_for_counter_++;

        // Case 0: iterating a compile-time `meta` sequence: `(meta T).fields`, `.methods`, `.params`
        {
          ct_meta_val seq_mv{};
          std::string saved_err = res_.error;
          bool is_mseq = eval_meta_expr(s->expr1.get(), seq_mv);
          if (!ok()) return false;
          if (is_mseq) {
            if (s->is_mut) {
              fail(s->loc, "'const for' over a meta sequence cannot be 'mut'");
              return false;
            }
            std::vector<ct_meta_val> elems;
            if (seq_mv.kind == ct_meta_kind::field_list) {
              const auto &t = res_.types[seq_mv.target_tid];
              for (uint32_t k = 0; k < t.fields.size(); ++k) {
                elems.push_back({ct_meta_kind::field_meta, seq_mv.target_tid, SIZE_MAX, k, seq_mv.tavl_root});
              }
            } else if (seq_mv.kind == ct_meta_kind::method_list) {
              if (seq_mv.target_tid == UINT32_MAX) {
                elems.push_back({ct_meta_kind::method_meta, UINT32_MAX, seq_mv.fn_idx, 0, nullptr});
              } else {
                auto meths = collect_class_methods(seq_mv.target_tid);
                for (uint32_t k = 0; k < meths.size(); ++k) {
                  elems.push_back({ct_meta_kind::method_meta, seq_mv.target_tid, meths[k], k, nullptr});
                }
              }
            } else if (seq_mv.kind == ct_meta_kind::param_list) {
              auto ps = collect_non_this_params(seq_mv.fn_idx);
              for (uint32_t k = 0; k < ps.size(); ++k) {
                elems.push_back({ct_meta_kind::param_meta, 0, seq_mv.fn_idx, k, nullptr});
              }
            } else if (seq_mv.kind == ct_meta_kind::variant_list) {
              const auto &et = res_.types[seq_mv.target_tid];
              for (uint32_t k = 0; k < et.enum_variants.size(); ++k) {
                elems.push_back({ct_meta_kind::variant_meta, seq_mv.target_tid, SIZE_MAX, k, nullptr});
              }
            } else {
              fail(s->expr1->loc, "'const for' over meta requires .fields, .methods, .params, or .variants");
              return false;
            }

            finfo.is_const_for_type_tuple = true;
            for (size_t k = 0; k < elems.size(); ++k) {
              const_for_iter it_rec;
              it_rec.sub_key = parent_sym + "#fc" + std::to_string(fc_id) + "_" + std::to_string(k);
              it_rec.is_type_iter = true;
              it_rec.elem_tid = tid_unit_;
              it_rec.field_idx = static_cast<uint32_t>(k);

              cur_fn_sym_ = it_rec.sub_key;
              auto saved_metas = cur_ct_metas_;
              cur_ct_metas_[s->name] = elems[k];
              value_guard g_meta(expr_meta_); // meta results differ between iterations
              expr_meta_.clear();
              bool ok_b = check_block(s->body);
              cur_ct_metas_ = std::move(saved_metas);
              if (!ok_b) { cur_fn_sym_ = parent_sym; return false; }
              finfo.const_for_iters.push_back(std::move(it_rec));
            }
            cur_fn_sym_ = parent_sym;
            res_.fn_stmt_info[cur_fn_sym_][s] = std::move(finfo);
            return true;
          }
          res_.error = std::move(saved_err);
        }

        // Case A: iterating a compile-time type-tuple (`Ts : vatypes`, `ta::tuple(T)`, `{T0, T1}`)
        bool is_type_tuple = false;
        uint32_t src_tid = 0;
        if (is_type_expr_arg(s->expr1.get())) {
          if (s->is_mut) {
            fail(s->loc, "'const for' over a type tuple cannot be 'mut'");
            return false;
          }
          src_tid = resolve_expr_as_type(s->expr1.get());
          if (!ok()) return false;
          if (res_.types[src_tid].kind != sem_type_kind::tuple_t) {
            fail(s->expr1->loc, "'const for' over type expression requires a type tuple");
            return false;
          }
          is_type_tuple = true;
        } else {
          if (s->is_mut && !check_lvalue_mutable(s->expr1.get())) return false;
          expr_info si = check_expr(s->expr1.get(), UINT32_MAX);
          if (!ok()) return false;
          src_tid = si.type_id;
          if (res_.types[src_tid].kind != sem_type_kind::tuple_t) {
            fail(s->expr1->loc, "'const for' requires a tuple (e.g. vaargs, args, ta::tuple(...), or {a, b, ...})");
            return false;
          }
        }

        finfo.iter_src_tid = src_tid;
        finfo.is_const_for_type_tuple = is_type_tuple;
        const auto fields = res_.types[src_tid].fields;

        for (size_t k = 0; k < fields.size(); ++k) {
          const_for_iter it_rec;
          it_rec.sub_key = parent_sym + "#fc" + std::to_string(fc_id) + "_" + std::to_string(k);
          it_rec.is_type_iter = is_type_tuple;
          it_rec.elem_tid = fields[k].type_id;
          it_rec.field_idx = static_cast<uint32_t>(k);

          cur_fn_sym_ = it_rec.sub_key;
          value_guard g_meta(expr_meta_); // meta results differ between iterations
          expr_meta_.clear();
          if (is_type_tuple) {
            auto saved_ct = cur_ct_types_;
            cur_ct_types_[s->name] = fields[k].type_id;
            bool ok_b = check_block(s->body);
            cur_ct_types_ = std::move(saved_ct);
            if (!ok_b) { cur_fn_sym_ = parent_sym; return false; }
          } else {
            scopes_.emplace_back();
            scopes_.back()[s->name] = make_var_binding(fields[k].type_id, s->is_mut);
            bool ok_b = true;
            for (const auto &bs : s->body) {
              if (!check_stmt(bs.get())) { ok_b = false; break; }
            }
            scopes_.pop_back();
            if (!ok_b) { cur_fn_sym_ = parent_sym; return false; }
          }
          finfo.const_for_iters.push_back(std::move(it_rec));
        }
        cur_fn_sym_ = parent_sym;
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(finfo);
        return true;
      }

      expr_info si = check_expr(s->expr1.get(), UINT32_MAX);
      if (!ok()) return false;
      uint32_t eff_src_tid = strip_ref(si.type_id);
      const auto &st = res_.types[eff_src_tid];

      // Zero-cost stack iterator protocol: `class` with `iter(this : self)` / `iter_mut(this : mut self)`
      // returning an iterator class with `next(this : mut self) : variant(Elem, unit|EmptySentinel)`.
      if (st.kind == sem_type_kind::class_t) {
        std::string mname = s->is_mut ? "iter_mut" : "iter";
        std::string mkey = st.name + "::" + mname;
        auto mit = methods_.find(mkey);
        if (mit == methods_.end()) {
          fail(s->expr1->loc, "class '" + st.name + "' does not define '" + mname +
                              "()' for 'for' iteration");
          return false;
        }
        res_.functions[mit->second].is_used = true;
        const sem_fn iter_fn = res_.functions[mit->second];
        if (cur_fn_is_pure_ && !iter_fn.is_pure) {
          fail(s->expr1->loc, "pure function cannot call non-pure iterator method '" + mkey + "'");
          return false;
        }
        if (iter_fn.params.size() != 1 || !iter_fn.params[0].is_this) {
          fail(s->expr1->loc, "iterator method '" + mkey + "' must take only 'this'");
          return false;
        }
        if (iter_fn.params[0].is_mut && !check_lvalue_mutable(s->expr1.get())) return false;
        uint32_t it_tid = iter_fn.ret_type_id;
        const auto &it_t = res_.types[it_tid];
        if (it_t.kind != sem_type_kind::class_t) {
          fail(s->expr1->loc, "iterator method '" + mkey + "' must return an iterator class, got " + it_t.name);
          return false;
        }
        std::string nkey = it_t.name + "::next";
        auto nit = methods_.find(nkey);
        if (nit == methods_.end()) {
          fail(s->expr1->loc, "iterator class '" + it_t.name + "' must define 'fn next(this : mut self) : variant(T, void)'");
          return false;
        }
        res_.functions[nit->second].is_used = true;
        const sem_fn next_fn = res_.functions[nit->second];
        if (cur_fn_is_pure_ && !next_fn.is_pure) {
          fail(s->expr1->loc, "pure function cannot call non-pure iterator method '" + nkey + "'");
          return false;
        }
        if (next_fn.params.size() != 1 || !next_fn.params[0].is_this || !next_fn.params[0].is_mut) {
          fail(s->expr1->loc, "iterator method '" + nkey + "' must take only 'this : mut self'");
          return false;
        }
        uint32_t res_tid = next_fn.ret_type_id;
        const auto &rt = res_.types[res_tid];
        if (rt.kind != sem_type_kind::variant_t || rt.variant_alts.size() != 2) {
          fail(s->expr1->loc, "iterator method '" + nkey + "' must return 'variant(Elem, void)' (2 alternatives), got " + rt.name);
          return false;
        }
        auto is_end_sentinel = [&](uint32_t atid) -> bool {
          const auto &at = res_.types[atid];
          if (at.kind == sem_type_kind::unit) return true;
          if (at.kind == sem_type_kind::class_t && at.fields.empty()) return true;
          return false;
        };
        uint32_t elem_alt = UINT32_MAX;
        if (is_end_sentinel(rt.variant_alts[1]) && !is_end_sentinel(rt.variant_alts[0])) elem_alt = 0;
        else if (is_end_sentinel(rt.variant_alts[0]) && !is_end_sentinel(rt.variant_alts[1])) elem_alt = 1;
        else {
          fail(s->expr1->loc, "iterator method '" + nkey + "' must return 'variant(Elem, void)' with one empty end sentinel");
          return false;
        }
        uint32_t elem_tid = rt.variant_alts[elem_alt];
        if (!check_fn_allows_drop_error(it_tid, s->loc)) return false;
        if (!check_fn_allows_drop_error(elem_tid, s->loc)) return false;

        auto &info = res_.fn_stmt_info[cur_fn_sym_][s];
        info.iter_src_tid = si.type_id;
        info.iter_elem_tid = elem_tid;
        info.is_iter_for = true;
        info.iter_init_sym = iter_fn.elf_symbol;
        info.iter_next_sym = next_fn.elf_symbol;
        info.iter_state_tid = it_tid;
        info.iter_res_tid = res_tid;
        info.iter_elem_alt = elem_alt;

        scopes_.emplace_back();
        bool var_is_mut = s->is_mut ||
                          (res_.types[elem_tid].kind == sem_type_kind::ref_t && res_.types[elem_tid].is_mut_ref);
        scopes_.back()[s->name] = make_var_binding(elem_tid, var_is_mut);
        loop_depth_++;
        bool r = check_stmt_list(s->body);
        loop_depth_--;
        scopes_.pop_back();
        return r;
      }

      uint32_t elem_tid = UINT32_MAX;
      if (st.kind == sem_type_kind::view_t || st.kind == sem_type_kind::array_t) {
        elem_tid = st.elem_type_id;
      } else if (!is_homogeneous_tuple(st, elem_tid)) {
        fail(s->expr1->loc, "'for x := ...' requires view(T), array(T, N), homogeneous tuple, or iterable class");
        return false;
      }
      if (s->is_mut) {
        if (st.kind == sem_type_kind::view_t) {
          if (!st.is_mut_view) {
            fail(s->expr1->loc, "cannot iterate read-only " + st.name + " with ': mut ='");
            return false;
          }
        } else {
          if (!check_lvalue_mutable(s->expr1.get())) return false;
        }
      }
      auto &info = res_.fn_stmt_info[cur_fn_sym_][s];
      info.iter_src_tid = si.type_id;
      info.iter_elem_tid = elem_tid;
      scope_guard loop_sg(scopes_);
      scopes_.back()[s->name] = make_var_binding(elem_tid, s->is_mut);
      value_guard loop_g(loop_depth_, loop_depth_ + 1);
      return check_stmt_list(s->body);
    }

    case stmt_kind::for_c: {
      scope_guard for_sg(scopes_);
      if (s->init_stmt && !check_stmt(s->init_stmt.get())) return false;
      if (s->expr1) {
        expr_info ci = check_expr(s->expr1.get(), tid_bool_);
        if (!ok()) return false;
        if (strip_ref(ci.type_id) != tid_bool_) {
          fail(s->expr1->loc, "for condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
          return false;
        }
      }
      if (s->step_stmt && !check_stmt(s->step_stmt.get())) return false;
      value_guard loop_g(loop_depth_, loop_depth_ + 1);
      return check_stmt_list(s->body);
    }

    case stmt_kind::defer_stmt: {
      if (s->is_errdefer) {
        const auto &rt = res_.types[cur_ret_type_];
        bool can_err = (cur_ret_type_ == tid_err_) ||
                       (rt.kind == sem_type_kind::variant_t && find_variant_alt(cur_ret_type_, tid_err_) >= 0);
        if (!can_err) {
          fail(s->loc, "'errdefer' can only be used inside a function returning 'error' or 'variant(..., error)'");
          return false;
        }
      }
      value_guard defer_g(defer_depth_, defer_depth_ + 1);
      return check_block(s->body);
    }

    case stmt_kind::unsafe_block: {
      if (cur_fn_is_pure_) {
        fail(s->loc, "'unsafe' block is not allowed inside a 'pure fn'");
        return false;
      }
      value_guard unsafe_g(unsafe_depth_, unsafe_depth_ + 1);
      return check_block(s->body);
    }

    case stmt_kind::static_decl: {
      // Concrete function statics were pre-registered in register_all_static_vars(),
      // but monomorphized templates & lambdas register their function-local statics here!
      auto flit = fn_local_statics_.find(cur_fn_sym_);
      if (flit != fn_local_statics_.end() && flit->second.count(s->name)) {
        return true;
      }
      std::string qname = cur_fn_source_name_ + "::" + s->name;
      std::string gsym = "__ta_stat_" + sanitize_sym(cur_fn_sym_) + "__" + s->name;
      return register_single_static(qname, gsym, cur_fn_sym_, s->name, s->is_mut,
                                    s->type.get(), s->expr1.get(), s->loc);
    }

    case stmt_kind::do_block:
      return check_block(s->body);

    case stmt_kind::with_stmt: {
      if (cur_fn_is_pure_) {
        fail(s->loc, "'with' service binding is not allowed inside a 'pure fn'");
        return false;
      }
      if (s->name != "allocator") {
        fail(s->loc, "unsupported service '" + s->name + "' in 'with' (currently supported: 'allocator')");
        return false;
      }
      if (!check_lvalue_mutable(s->expr1.get())) return false;
      expr_info ai = check_expr(s->expr1.get(), UINT32_MAX);
      if (!ok()) return false;
      const uint32_t allocator_tid = strip_ref(ai.type_id);
      const auto &at = res_.types[allocator_tid];
      if (at.kind != sem_type_kind::class_t) {
        fail(s->expr1->loc, "'with allocator = ...' requires a mutable class instance implementing allocate/free, got " + at.name);
        return false;
      }
      auto amit = methods_.find(at.name + "::allocate");
      auto fmit = methods_.find(at.name + "::free");
      if (amit == methods_.end() || fmit == methods_.end()) {
        fail(s->expr1->loc, "allocator class '" + at.name + "' must define methods allocate(this : mut self, usize, usize) : variant(pointer, error) and free(this : mut self, pointer, usize, usize) : error");
        return false;
      }
      auto &af = res_.functions[amit->second];
      auto &ff = res_.functions[fmit->second];
      bool alloc_ok = (af.params.size() == 3 &&
                       af.params[0].is_this && af.params[0].is_mut &&
                       af.params[1].type_id == tid_usize_ && !af.params[1].is_mut &&
                       af.params[2].type_id == tid_usize_ && !af.params[2].is_mut &&
                       res_.types[af.ret_type_id].kind == sem_type_kind::variant_t &&
                       res_.types[af.ret_type_id].variant_alts.size() == 2 &&
                       find_variant_alt(af.ret_type_id, tid_ptr_) >= 0 &&
                       find_variant_alt(af.ret_type_id, tid_err_) >= 0);
      if (!alloc_ok) {
        fail(s->expr1->loc, "method '" + at.name + "::allocate' must have signature (this : mut self, usize, usize) : variant(pointer, error)");
        return false;
      }
      bool free_ok = (ff.params.size() == 4 &&
                      ff.params[0].is_this && ff.params[0].is_mut &&
                      ff.params[1].type_id == tid_ptr_ && !ff.params[1].is_mut &&
                      ff.params[2].type_id == tid_usize_ && !ff.params[2].is_mut &&
                      ff.params[3].type_id == tid_usize_ && !ff.params[3].is_mut &&
                      ff.ret_type_id == tid_err_);
      if (!free_ok) {
        fail(s->expr1->loc, "method '" + at.name + "::free' must have signature (this : mut self, pointer, usize, usize) : error");
        return false;
      }
      af.is_used = true;
      ff.is_used = true;
      res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = allocator_tid;
      std::string alloc_root, alloc_field;
      bool local_alloc = extract_direct_lvalue_path(s->expr1.get(), alloc_root, alloc_field) &&
                         (alloc_root == "this" || lookup_var(alloc_root) != nullptr);
      if (!local_alloc && s->expr1->kind == expr_kind::ident && lookup_var(s->expr1->text)) {
        alloc_root = s->expr1->text; // a `ref mut` to an allocator
        local_alloc = true;
      }
      with_alloc_stack_.push_back({allocator_tid, af.ret_type_id, af.elf_symbol, ff.elf_symbol,
                                   local_alloc ? alloc_root : std::string{}});
      bool r = check_block(s->body);
      with_alloc_stack_.pop_back();
      return r;
    }

    case stmt_kind::break_stmt:
    case stmt_kind::continue_stmt:
      if (defer_depth_ > 0) {
        fail(s->loc, "break/continue is not allowed inside 'defer' / 'errdefer'");
        return false;
      }
      if (loop_depth_ == 0) {
        fail(s->loc, "break/continue outside loop");
        return false;
      }
      return true;
  }
  return true;
}


} // namespace ta_comp
