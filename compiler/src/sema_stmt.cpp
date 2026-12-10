// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"

namespace ta_comp {

bool analyzer::check_function_body(size_t fn_idx) {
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
    bool is_borrow = param_passed_by_ptr(p, res_.types[p.type_id], res_.functions[fn_idx].is_copy,
                                         res_.functions[fn_idx].export_abi == "C");
    if ((p.is_move || p.is_copy) && !check_fn_allows_drop_error(p.type_id, {})) return false;
    // Only parameters referencing caller memory (passed by ptr or carrying ref/view) outlive this stack frame!
    bool param_outlives = is_borrow || res_.types[p.type_id].contains_ref;
    var_binding vb = make_var_binding(p.type_id, p.is_mut, is_borrow, /*is_param=*/param_outlives);
    if (res_.types[p.type_id].contains_ref) {
      borrow_origin bo;
      bo.root_var = p.name;
      bo.root_scope = 0;
      bo.is_param = true;
      bo.is_mut = (res_.types[p.type_id].kind == sem_type_kind::ref_t && res_.types[p.type_id].is_mut_ref) ||
                  (res_.types[p.type_id].kind == sem_type_kind::view_t && res_.types[p.type_id].is_mut_view) ||
                  (res_.types[p.type_id].kind == sem_type_kind::runtime_iface_t &&
                   res_.types[p.type_id].runtime_own == TA_OWN_MUT_BORROW);
      bo.enforce_exclusivity = !(res_.types[p.type_id].kind == sem_type_kind::view_t &&
                                 res_.types[p.type_id].is_mut_view);
      vb.borrows.push_back(std::move(bo));
    }
    scopes_.back()[p.name] = std::move(vb);
  }

  // Put function body locals in scopes_[1] so scope escape checks distinguish
  // function parameters (scope 0) from body-local stack variables (scope 1)!
  {
    scope_guard body_scope(scopes_);
    active_defers_.clear();
    vec_size_guard defer_guard(active_defers_);
    if (body) {
      stack_push_guard frame_guard(remaining_stmts_stack_, stmt_frame{body, 0, false, 0, nullptr});
      for (size_t si = 0; si < body->size(); ++si) {
        remaining_stmts_stack_.back().next_idx = si + 1;
        if (!check_stmt((*body)[si].get())) return false;
      }
    }
  }

  {
    const auto &rt = res_.types[cur_ret_type_];
    if (body && !cur_is_test_ && rt.kind != sem_type_kind::unit && rt.kind != sem_type_kind::error_t &&
        !block_always_returns(*body)) {
      if (!fail_flow(flow_check::return_path, body->empty() ? source_loc{} : body->back()->loc,
                     "function '" + cur_fn_source_name_ + "' returning " + rt.name + " does not return a value on every path")) {
        return false;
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


namespace {

// A `break` that leaves the loop whose body is `stmts` (nested loops own their breaks).
bool breaks_out_of(const std::vector<stmt_ptr> &stmts) {
  for (const auto &s : stmts) {
    switch (s->kind) {
      case stmt_kind::break_stmt:
        return true;
      case stmt_kind::if_stmt:
        if (breaks_out_of(s->body) || breaks_out_of(s->else_body)) return true;
        break;
      case stmt_kind::match_stmt:
        for (const auto &arm : s->match_arms) {
          if (breaks_out_of(arm.body)) return true;
        }
        break;
      case stmt_kind::do_block:
      case stmt_kind::unsafe_block:
      case stmt_kind::with_stmt:
        if (breaks_out_of(s->body)) return true;
        break;
      default:
        break;
    }
  }
  return false;
}

bool is_const_true(const expr *e) {
  return e && e->kind == expr_kind::bool_lit && e->bool_val;
}

} // namespace

bool analyzer::block_always_returns(const std::vector<stmt_ptr> &stmts) const {
  for (const auto &s : stmts) {
    if (stmt_always_returns(s.get())) return true;
  }
  return false;
}

bool analyzer::stmt_always_returns(const stmt *s) const {
  const stmt_info *si = nullptr;
  auto fit = res_.fn_stmt_info.find(cur_fn_sym_);
  if (fit != res_.fn_stmt_info.end()) {
    auto it = fit->second.find(s);
    if (it != fit->second.end()) si = &it->second;
  }
  switch (s->kind) {
    case stmt_kind::return_stmt:
      return true;
    case stmt_kind::if_stmt:
      if (s->is_const_if && si && si->const_if_taken == 1) return block_always_returns(s->body);
      if (s->is_const_if && si && si->const_if_taken == 2) return block_always_returns(s->else_body);
      return !s->else_body.empty() && block_always_returns(s->body) && block_always_returns(s->else_body);
    case stmt_kind::match_stmt: {
      if (s->match_arms.empty()) return false;
      bool has_else = false;
      for (const auto &arm : s->match_arms) {
        if (arm.is_else) has_else = true;
        if (!block_always_returns(arm.body)) return false;
      }
      // enum and variant matches are checked to be exhaustive; int/bool/error ones are not
      return has_else || !si || !(si->is_int_match || si->is_error_match);
    }
    case stmt_kind::do_block:
    case stmt_kind::unsafe_block:
    case stmt_kind::with_stmt:
      return block_always_returns(s->body);
    case stmt_kind::while_stmt:
      return is_const_true(s->expr1.get()) && !breaks_out_of(s->body);
    case stmt_kind::for_c:
      return (!s->expr1 || is_const_true(s->expr1.get())) && !breaks_out_of(s->body);
    default:
      return false;
  }
}

bool analyzer::check_loop_back_edge(const loop_move_ctx &ctx, source_loc loc) {
  for (size_t i = 0; i < ctx.entry.size() && i < scopes_.size(); ++i) {
    for (const auto &[name, was_moved] : ctx.entry[i]) {
      if (was_moved || (i == ctx.iter_scope && name == ctx.iter_var)) continue;
      auto it = scopes_[i].find(name);
      if (it != scopes_[i].end() && it->second.is_moved) {
        if (!fail_flow(flow_check::moved, loc,
                       "variable '" + name + "' is moved inside a loop and would be used again on the next "
                       "iteration; reassign it before the iteration ends or leave the loop after the move")) {
          return false;
        }
      }
    }
  }
  return true;
}


bool analyzer::check_no_new_moves(const moved_snapshot &before, source_loc loc, const char *what) {
  for (size_t i = 0; i < before.size() && i < scopes_.size(); ++i) {
    for (const auto &[name, was_moved] : before[i]) {
      if (was_moved) continue;
      auto it = scopes_[i].find(name);
      if (it != scopes_[i].end() && it->second.is_moved) {
        if (!fail_flow(flow_check::moved, loc, "variable '" + name + "' is moved in " + what + ", which runs on every iteration")) {
          return false;
        }
      }
    }
  }
  return true;
}


bool analyzer::check_stmt_list(const std::vector<stmt_ptr> &stmts, bool is_loop,
                     const expr *loop_cond) {
  uint32_t sdepth = static_cast<uint32_t>(scopes_.size());
  vec_size_guard defer_guard(active_defers_);
  stack_push_guard frame_guard(remaining_stmts_stack_, stmt_frame{&stmts, 0, is_loop, sdepth, loop_cond});
  if (is_loop) {
    loop_move_stack_.push_back({capture_moved(), next_loop_iter_var_, scopes_.empty() ? 0 : scopes_.size() - 1});
    next_loop_iter_var_.clear();
  }
  struct loop_pop {
    std::vector<loop_move_ctx> *stack;
    bool active;
    ~loop_pop() { if (active) stack->pop_back(); }
  } pop_guard{&loop_move_stack_, is_loop};
  for (size_t i = 0; i < stmts.size(); ++i) {
    remaining_stmts_stack_.back().next_idx = i + 1;
    if (!check_stmt(stmts[i].get())) return false;
  }
  if (is_loop && !block_always_exits(stmts)) {
    source_loc end_loc = stmts.empty() ? source_loc{} : stmts.back()->loc;
    if (!check_loop_back_edge(loop_move_stack_.back(), end_loc)) return false;
  }
  return true;
}


bool analyzer::check_block(const std::vector<stmt_ptr> &stmts) {
  scope_guard sg(scopes_);
  return check_stmt_list(stmts, false, nullptr);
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
        }
        if (!check_value_consumed(s->expr1.get(), ei.type_id)) return false;
        if (!check_fn_allows_drop_error(expected, s->loc)) return false;
        auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
        si.var_type_id = expected;
        si.var_tuple_to_class = true;
        si.var_tuple_field_map = std::move(fmap);
        var_binding tvb = make_var_binding(expected, s->is_mut);
        if (res_.types[expected].contains_ref) {
          tvb.borrows = extract_expr_borrows(s->expr1.get(), false, true);
        }
        scopes_.back()[s->name] = std::move(tvb);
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
      // Borrow-checker: extract borrow origins when binding a ref / view / runtime I / iterator / [&x] lambda!
      std::vector<borrow_origin> new_borrows;
      if (res_.types[vtid].contains_ref) {
        bool as_mut = (res_.types[vtid].kind == sem_type_kind::ref_t && res_.types[vtid].is_mut_ref) ||
                      (res_.types[vtid].kind == sem_type_kind::view_t && res_.types[vtid].is_mut_view) ||
                      (res_.types[vtid].kind == sem_type_kind::runtime_iface_t &&
                       res_.types[vtid].runtime_own == TA_OWN_MUT_BORROW);
        bool excl = !(res_.types[vtid].kind == sem_type_kind::view_t && res_.types[vtid].is_mut_view);
        new_borrows = borrows_for(s->expr1.get(), vtid, as_mut, excl);
        for (const auto &bo : new_borrows) {
          if (bo.enforce_exclusivity &&
              !check_borrow_conflict(s->loc, bo.root_var, bo.field_name, bo.is_mut)) {
            return false;
          }
        }
      }
      res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = vtid;
      var_binding vb = make_var_binding(vtid, s->is_mut);
      vb.borrows = std::move(new_borrows);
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
      auto rhs_borrows = res_.types[ei.type_id].contains_ref
                             ? extract_expr_borrows(s->expr1.get(), false, true)
                             : std::vector<borrow_origin>{};
      for (size_t i = 0; i < s->names.size(); ++i) {
        uint32_t ft = tt.fields[i].type_id;
        if (!check_fn_allows_drop_error(ft, s->loc)) return false;
        si.destr_type_ids.push_back(ft);
        bool is_m = (i < s->names_mut.size()) && s->names_mut[i];
        if (s->names[i] != "_") {
          var_binding dvb = make_var_binding(ft, is_m);
          if (res_.types[ft].contains_ref) {
            if (s->expr1->kind == expr_kind::tuple_lit && i < s->expr1->elems.size()) {
              bool as_mut = (res_.types[ft].kind == sem_type_kind::ref_t && res_.types[ft].is_mut_ref) ||
                            (res_.types[ft].kind == sem_type_kind::view_t && res_.types[ft].is_mut_view);
              bool excl = !(res_.types[ft].kind == sem_type_kind::view_t && res_.types[ft].is_mut_view);
              dvb.borrows = extract_expr_borrows(s->expr1->elems[i].get(), as_mut, excl);
            } else {
              dvb.borrows = rhs_borrows;
            }
          }
          scopes_.back()[s->names[i]] = std::move(dvb);
        }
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
        if (!check_borrow_conflict(s->loc, s->names[i], "", true)) return false;
        if (!check_alloc_not_in_use(s->names[i], s->loc, "reassign")) return false;
        uint32_t eff_dst = strip_ref(vb->type_id);
        if (!types_assignable(ft, eff_dst)) {
          fail(s->loc, "type mismatch in destructuring assignment to '" + s->names[i] +
                       "': expected " + res_.types[eff_dst].name +
                       ", got " + res_.types[ft].name);
          return false;
        }
        if (res_.types[ft].contains_ref) {
          // Element `i` of a tuple literal, otherwise anything the whole value borrows.
          const expr *src = s->expr1.get();
          if (src->kind == expr_kind::tuple_lit && i < src->elems.size()) src = src->elems[i].get();
          expr dst_e;
          dst_e.kind = expr_kind::ident;
          dst_e.loc = s->loc;
          dst_e.text = s->names[i];
          uint32_t decl = vb->type_id;
          if (!check_borrow_store(s->loc, &dst_e, decl, extract_expr_borrows(src, false, true), true)) return false;
          vb = lookup_var(s->names[i]);
        }
        vb->is_moved = false;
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

      if (s->expr1->kind == expr_kind::ident && s->assign_op == token_kind::eq &&
          !check_alloc_not_in_use(s->expr1->text, s->loc, "reassign")) {
        return false;
      }
      // Allow re-assigning a previously moved `mut` local variable `x = new_val`
      var_binding *reinit_vb = nullptr;
      if (s->expr1->kind == expr_kind::ident) {
        auto *vb = lookup_var(s->expr1->text);
        if (vb && vb->is_mut && vb->is_moved) {
          reinit_vb = vb;
        }
      }
      uint32_t lhs_tid = 0;
      if (reinit_vb) {
        lhs_tid = reinit_vb->type_id;
        expr_info li{};
        li.type_id = lhs_tid;
        record_expr(s->expr1.get(), li);
      } else {
        bool prev_mlc = in_mut_lvalue_ctx_;
        in_mut_lvalue_ctx_ = true;
        bool mut_ok = check_lvalue_mutable(s->expr1.get());
        if (!mut_ok) { in_mut_lvalue_ctx_ = prev_mlc; return false; }
        expr_info li = check_expr(s->expr1.get(), UINT32_MAX);
        in_mut_lvalue_ctx_ = prev_mlc;
        if (!ok()) return false;
        lhs_tid = li.type_id;
      }
      // Borrow-checker: mutating LHS conflicts with any active borrow on LHS's target!
      if (!reinit_vb) {
        std::string lhs_root, lhs_field;
        if (extract_direct_lvalue_path(s->expr1.get(), lhs_root, lhs_field)) {
          if (!check_borrow_conflict(s->loc, lhs_root, lhs_field, true)) return false;
        } else if (s->expr1->kind == expr_kind::ident) {
          // Mutating through a `ref mut T` variable conflicts with any OTHER borrow of its targets!
          auto *rvb = lookup_var(s->expr1->text);
          if (rvb && res_.types[rvb->type_id].kind == sem_type_kind::ref_t) {
            for (const auto &bo : rvb->borrows) {
              if (!check_borrow_conflict(s->loc, bo.root_var, bo.field_name, true,
                                         s->expr1->text, rvb->parent_pin_var)) {
                return false;
              }
            }
          }
        }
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
        bool by_ptr = param_passed_by_ptr(sm.params[1], res_.types[pt], false);
        if (sm.params[1].is_mut && !sm.params[1].is_copy && !check_lvalue_mutable(s->expr2.get())) return false;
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
      // Borrow-checker: scope escape & exclusivity check when assigning a borrow-holding value into any target!
      if (res_.types[eff_lhs_tid].contains_ref) {
        bool as_mut = (res_.types[eff_lhs_tid].kind == sem_type_kind::view_t &&
                       res_.types[eff_lhs_tid].is_mut_view) ||
                      (res_.types[eff_lhs_tid].kind == sem_type_kind::runtime_iface_t &&
                       res_.types[eff_lhs_tid].runtime_own == TA_OWN_MUT_BORROW);
        bool excl = !(res_.types[eff_lhs_tid].kind == sem_type_kind::view_t &&
                      res_.types[eff_lhs_tid].is_mut_view);
        auto rhs_borrows = borrows_for(s->expr2.get(), eff_lhs_tid, as_mut, excl);
        if (!check_borrow_store(s->loc, s->expr1.get(), lhs_tid, std::move(rhs_borrows), true)) return false;
      }
      if (reinit_vb) reinit_vb->is_moved = false;
      return true;
    }

    case stmt_kind::expr_stmt: {
      expr_info ei = check_expr(s->expr1.get(), UINT32_MAX);
      if (!ok()) return false;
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
      var_binding lvb = make_var_binding(ctid, is_mut);
      for (const auto &cap : si.local_fn_caps) {
        if (cap.is_ref && !cap.outer_var.empty()) {
          uint32_t cs = 0;
          var_binding *ovb = lookup_var_with_scope(cap.outer_var, cs);
          if (ovb) {
            bool cmut = res_.types[ctid].fields[cap.field_idx].is_mut;
            if (!check_borrow_conflict(s->loc, cap.outer_var, "", cmut)) return false;
            lvb.borrows.push_back({cap.outer_var, "", cs, ovb->is_param, cmut, true});
          }
        }
      }
      scopes_.back()[s->name] = std::move(lvb);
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
      if (res_.types[ei.type_id].has_ref_capture) {
        if (!fail_flow(flow_check::borrow_escape, s->loc,
                       "lambda with reference capture '[&...]' cannot escape enclosing function via return")) {
          return false;
        }
      }
      if (!types_assignable(ei.type_id, cur_ret_type_)) {
        fail(s->loc, "return type mismatch: expected " + res_.types[cur_ret_type_].name +
                     ", got " + res_.types[ei.type_id].name);
        return false;
      }
      if (!prepare_assignment_coercion(s->expr1.get(), ei.type_id, cur_ret_type_)) return false;
      if (res_.types[cur_ret_type_].contains_ref) {
        auto ret_borrows = borrows_for(s->expr1.get(), cur_ret_type_, false, true);
        for (const auto &bo : ret_borrows) {
          if (!bo.is_param) {
            if (!fail_flow(flow_check::borrow_escape, s->loc,
                           "cannot return reference/borrow to local variable '" + bo.root_var + "'")) {
              return false;
            }
            break;
          }
        }
      }
      return true;
    }

    case stmt_kind::if_stmt: {
      expr_info ci{};
      {
        pending_bodies_guard pg(remaining_stmts_stack_, static_cast<uint32_t>(scopes_.size()),
                                {&s->body, &s->else_body});
        ci = check_expr(s->expr1.get(), tid_bool_);
      }
      if (!ok()) return false;
      if (strip_ref(ci.type_id) != tid_bool_) {
        fail(s->expr1->loc, "if condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
        return false;
      }
      if (s->is_const_if) {
        if (!ci.is_const_bool) {
          fail(s->expr1->loc, "'if const' condition must be a compile-time bool constant");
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
      moved_snapshot before_if = capture_moved();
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
        var_binding nvb = make_var_binding(alt_tid, orig_mut, orig_borrow,
                                           orig_vb ? orig_vb->is_param : false);
        if (orig_vb) nvb.borrows = orig_vb->borrows;
        nvb.is_narrow_alias = true;
        nvb.narrow_origin_name = vname;
        scopes_.back()[vname] = std::move(nvb);
        bool ok_then = check_stmt_list(s->body, false, nullptr);
        scopes_.pop_back();
        if (!ok_then) return false;
        moved_snapshot after_then = capture_moved();
        bool then_exits = block_always_exits(s->body);

        // Restore before else-branch
        restore_moved(before_if);
        bool else_exits = false;
        moved_snapshot after_else = before_if;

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
            var_binding evb = make_var_binding(other_tid, orig_mut, orig_borrow,
                                               orig_vb ? orig_vb->is_param : false);
            if (orig_vb) evb.borrows = orig_vb->borrows;
            evb.is_narrow_alias = true;
            evb.narrow_origin_name = vname;
            scopes_.back()[vname] = std::move(evb);
            bool ok_else = check_stmt_list(s->else_body, false, nullptr);
            scopes_.pop_back();
            if (!ok_else) return false;
          } else {
            if (!check_block(s->else_body)) return false;
          }
          after_else = capture_moved();
          else_exits = block_always_exits(s->else_body);
        }

        if (then_exits && !else_exits) {
          restore_moved(after_else);
        } else if (!then_exits && else_exits) {
          restore_moved(after_then);
        } else if (!then_exits && !else_exits) {
          merge_moved_or(after_then, after_else);
        }
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(si);
        return true;
      }
      if (!check_block(s->body)) return false;
      moved_snapshot after_then = capture_moved();
      auto ctor_then = cur_ctor_inited_;
      bool then_exits = block_always_exits(s->body);
      restore_moved(before_if);
      cur_ctor_inited_ = before_ctor_init;
      moved_snapshot after_else = before_if;
      auto ctor_else = before_ctor_init;
      bool else_exits = false;
      if (!s->else_body.empty()) {
        if (!check_block(s->else_body)) return false;
        after_else = capture_moved();
        ctor_else = cur_ctor_inited_;
        else_exits = block_always_exits(s->else_body);
      }
      if (then_exits && !else_exits) {
        restore_moved(after_else);
        cur_ctor_inited_ = ctor_else;
      } else if (!then_exits && else_exits) {
        restore_moved(after_then);
        cur_ctor_inited_ = ctor_then;
      } else if (!then_exits && !else_exits) {
        merge_moved_or(after_then, after_else);
        for (size_t fi = 0; fi < cur_ctor_inited_.size(); ++fi) {
          cur_ctor_inited_[fi] = ctor_then[fi] && ctor_else[fi];
        }
      }
      return true;
    }

    case stmt_kind::match_stmt: {
      expr_info si{};
      {
        pending_bodies_guard pg(remaining_stmts_stack_, static_cast<uint32_t>(scopes_.size()), {});
        for (const auto &arm : s->match_arms) pg.add(&arm.body, static_cast<uint32_t>(scopes_.size()));
        si = check_expr(s->expr1.get(), UINT32_MAX);
      }
      if (!ok()) return false;
      const auto &vt = res_.types[si.type_id];
      if (vt.kind == sem_type_kind::enum_t) {
        stmt_info minfo;
        minfo.match_src_tid = si.type_id;
        minfo.is_enum_match = true;
        std::vector<bool> covered(vt.enum_variants.size(), false);
        bool has_else = false;
        moved_snapshot before_match = capture_moved();
        moved_snapshot merged_after = before_match;
        bool any_non_exiting = false;
        for (const auto &arm : s->match_arms) {
          restore_moved(before_match);
          match_arm_info ai;
          ai.is_else = arm.is_else;
          if (arm.is_else) {
            if (has_else) { fail(arm.loc, "duplicate 'else' arm in match"); return false; }
            has_else = true;
            minfo.match_arms.push_back(ai);
            if (!check_block(arm.body)) return false;
            if (!block_always_exits(arm.body)) {
              if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
              else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
            }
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
          if (!block_always_exits(arm.body)) {
            if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
            else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
          }
        }
        restore_moved(any_non_exiting ? merged_after : before_match);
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
        moved_snapshot before_match = capture_moved();
        moved_snapshot merged_after = before_match;
        bool any_non_exiting = false;
        for (const auto &arm : s->match_arms) {
          restore_moved(before_match);
          match_arm_info ai;
          ai.is_else = arm.is_else;
          if (arm.is_else) {
            if (has_else) { fail(arm.loc, "duplicate 'else' arm in match"); return false; }
            has_else = true;
            minfo.match_arms.push_back(ai);
            if (!check_block(arm.body)) return false;
            if (!block_always_exits(arm.body)) {
              if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
              else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
            }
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
          minfo.match_arms.push_back(ai);
          if (!check_block(arm.body)) return false;
          if (!block_always_exits(arm.body)) {
            if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
            else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
          }
        }
        restore_moved(any_non_exiting ? merged_after : before_match);
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(minfo);
        return true;
      }
      if (is_int_type(vt.kind) || is_char_type(vt.kind) || vt.kind == sem_type_kind::bool_t) {
        stmt_info minfo;
        minfo.match_src_tid = si.type_id;
        minfo.is_int_match = true;
        bool has_else = false;
        std::set<int64_t> seen_vals;
        moved_snapshot before_match = capture_moved();
        moved_snapshot merged_after = before_match;
        bool any_non_exiting = false;
        for (const auto &arm : s->match_arms) {
          restore_moved(before_match);
          match_arm_info ai;
          ai.is_else = arm.is_else;
          if (arm.is_else) {
            if (has_else) { fail(arm.loc, "duplicate 'else' arm in match"); return false; }
            has_else = true;
            minfo.match_arms.push_back(ai);
            if (!check_block(arm.body)) return false;
            if (!block_always_exits(arm.body)) {
              if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
              else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
            }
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
          if (!block_always_exits(arm.body)) {
            if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
            else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
          }
        }
        restore_moved(any_non_exiting ? merged_after : before_match);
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
      bool orig_param = false;
      std::vector<borrow_origin> orig_borrows;
      if (s->expr1->kind == expr_kind::ident) {
        minfo.match_var = s->expr1->text;
        if (auto *ovb = lookup_var(minfo.match_var)) {
          orig_mut = ovb->is_mut;
          orig_borrow = ovb->is_borrow_param;
          orig_param = ovb->is_param;
          orig_borrows = ovb->borrows;
        }
      }

      std::vector<bool> covered(vt.variant_alts.size(), false);
      bool has_else = false;
      moved_snapshot before_match = capture_moved();
      moved_snapshot merged_after = before_match;
      bool any_non_exiting = false;

      for (const auto &arm : s->match_arms) {
        restore_moved(before_match);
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
          if (!block_always_exits(arm.body)) {
            if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
            else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
          }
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
          var_binding avb = make_var_binding(arm_tid, orig_mut, orig_borrow, orig_param);
          avb.borrows = orig_borrows;
          avb.is_narrow_alias = true;
          avb.narrow_origin_name = minfo.match_var;
          scopes_.back()[minfo.match_var] = std::move(avb);
        }
        bool ok_arm = check_stmt_list(arm.body, false, nullptr);
        scopes_.pop_back();
        if (!ok_arm) return false;
        if (!block_always_exits(arm.body)) {
          if (!any_non_exiting) { merged_after = capture_moved(); any_non_exiting = true; }
          else { merge_moved_or(merged_after, capture_moved()); merged_after = capture_moved(); }
        }
      }
      restore_moved(any_non_exiting ? merged_after : before_match);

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
      moved_snapshot before_cond = capture_moved();
      expr_info ci{};
      {
        pending_bodies_guard pg(remaining_stmts_stack_, static_cast<uint32_t>(scopes_.size()), {&s->body});
        ci = check_expr(s->expr1.get(), tid_bool_);
      }
      if (!ok()) return false;
      if (!block_always_exits(s->body) && !check_no_new_moves(before_cond, s->expr1->loc, "a loop condition")) {
        return false;
      }
      if (strip_ref(ci.type_id) != tid_bool_) {
        fail(s->expr1->loc, "while condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
        return false;
      }
      loop_depth_++;
      scopes_.emplace_back();
      bool r = check_stmt_list(s->body, true, s->expr1.get());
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
      res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = si.type_id;
      scopes_.emplace_back();
      scopes_.back()[s->name] = make_var_binding(si.type_id, s->is_mut);
      loop_depth_++;
      next_loop_iter_var_ = s->name;
      bool r = check_stmt_list(s->body, true, nullptr);
      loop_depth_--;
      scopes_.pop_back();
      return r;
    }

    case stmt_kind::for_each: {
      // Compile-time unrolled `for const x := tup { ... }` (supports meta lists, type-tuples & value-tuples!)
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
              fail(s->loc, "'for const' over a meta sequence cannot be 'mut'");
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
              fail(s->expr1->loc, "'for const' over meta requires .fields, .methods, .params, or .variants");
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
            fail(s->loc, "'for const' over a type tuple cannot be 'mut'");
            return false;
          }
          src_tid = resolve_expr_as_type(s->expr1.get());
          if (!ok()) return false;
          if (res_.types[src_tid].kind != sem_type_kind::tuple_t) {
            fail(s->expr1->loc, "'for const' over type expression requires a type tuple");
            return false;
          }
          is_type_tuple = true;
        } else {
          if (s->is_mut && !check_lvalue_mutable(s->expr1.get())) return false;
          expr_info si = check_expr(s->expr1.get(), UINT32_MAX);
          if (!ok()) return false;
          src_tid = si.type_id;
          if (res_.types[src_tid].kind != sem_type_kind::tuple_t) {
            fail(s->expr1->loc, "'for const' requires a tuple (e.g. vaargs, args, ta::tuple(...), or {a, b, ...})");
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

        auto iter_borrows = extract_expr_borrows(s->expr1.get(), iter_fn.params[0].is_mut, true);
        for (const auto &bo : iter_borrows) {
          if (!check_borrow_conflict(s->expr1->loc, bo.root_var, bo.field_name, bo.is_mut)) return false;
        }

        auto &info = res_.fn_stmt_info[cur_fn_sym_][s];
        info.iter_src_tid = si.type_id;
        info.iter_elem_tid = elem_tid;
        info.is_iter_for = true;
        info.iter_init_sym = iter_fn.elf_symbol;
        info.iter_next_sym = next_fn.elf_symbol;
        info.iter_state_tid = it_tid;
        info.iter_res_tid = res_tid;
        info.iter_elem_alt = elem_alt;
        info.iter_init_needs_mut = iter_fn.params[0].is_mut;

        scopes_.emplace_back();
        // Pin the iterator borrow for the entire loop body (prevents iterator invalidation!)
        std::string pin_name = "__for_iter_" + std::to_string(for_iter_counter_++);
        var_binding pvb = make_var_binding(it_tid, true);
        pvb.is_pinned_borrow = true;
        pvb.borrows = std::move(iter_borrows);
        scopes_.back()[pin_name] = std::move(pvb);

        bool var_is_mut = s->is_mut ||
                          (res_.types[elem_tid].kind == sem_type_kind::ref_t && res_.types[elem_tid].is_mut_ref);
        var_binding lvb = make_var_binding(elem_tid, var_is_mut);
        lvb.parent_pin_var = pin_name;
        if (res_.types[elem_tid].contains_ref) {
          lvb.borrows = extract_expr_borrows(s->expr1.get(),
                                             res_.types[elem_tid].kind == sem_type_kind::ref_t &&
                                             res_.types[elem_tid].is_mut_ref,
                                             true);
        }
        scopes_.back()[s->name] = std::move(lvb);
        loop_depth_++;
        next_loop_iter_var_ = s->name;
        bool r = check_stmt_list(s->body, true, nullptr);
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
      auto iter_borrows = extract_expr_borrows(s->expr1.get(), s->is_mut, true);
      for (const auto &bo : iter_borrows) {
        if (!check_borrow_conflict(s->expr1->loc, bo.root_var, bo.field_name, bo.is_mut)) return false;
      }
      auto &info = res_.fn_stmt_info[cur_fn_sym_][s];
      info.iter_src_tid = si.type_id;
      info.iter_elem_tid = elem_tid;
      scope_guard loop_sg(scopes_);
      if (!iter_borrows.empty()) {
        std::string pin_name = "__for_iter_" + std::to_string(for_iter_counter_++);
        var_binding pvb = make_var_binding(tid_unit_, false);
        pvb.is_pinned_borrow = true;
        pvb.borrows = std::move(iter_borrows);
        scopes_.back()[pin_name] = std::move(pvb);
      }
      scopes_.back()[s->name] = make_var_binding(elem_tid, s->is_mut);
      value_guard loop_g(loop_depth_, loop_depth_ + 1);
      next_loop_iter_var_ = s->name;
      return check_stmt_list(s->body, true, nullptr);
    }

    case stmt_kind::for_c: {
      scope_guard for_sg(scopes_);
      if (s->init_stmt && !check_stmt(s->init_stmt.get())) return false;
      moved_snapshot before_cond = capture_moved();
      if (s->expr1) {
        expr_info ci = check_expr(s->expr1.get(), tid_bool_);
        if (!ok()) return false;
        if (strip_ref(ci.type_id) != tid_bool_) {
          fail(s->expr1->loc, "for condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
          return false;
        }
      }
      if (s->step_stmt && !check_stmt(s->step_stmt.get())) return false;
      if (!check_no_new_moves(before_cond, s->loc, "a loop condition or step")) return false;
      value_guard loop_g(loop_depth_, loop_depth_ + 1);
      return check_stmt_list(s->body, true, nullptr);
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
      bool r = false;
      {
        value_guard defer_g(defer_depth_, defer_depth_ + 1);
        r = check_block(s->body);
      }
      if (r) active_defers_.push_back(s);
      return r;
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
      const auto &at = res_.types[ai.type_id];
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
      res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = ai.type_id;
      std::string alloc_root, alloc_field;
      bool local_alloc = extract_direct_lvalue_path(s->expr1.get(), alloc_root, alloc_field) &&
                         (alloc_root == "this" || lookup_var(alloc_root) != nullptr);
      if (!local_alloc && s->expr1->kind == expr_kind::ident && lookup_var(s->expr1->text)) {
        alloc_root = s->expr1->text; // a `ref mut` to an allocator
        local_alloc = true;
      }
      with_alloc_stack_.push_back({ai.type_id, af.ret_type_id, af.elf_symbol, ff.elf_symbol,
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
      if (s->kind == stmt_kind::continue_stmt && !loop_move_stack_.empty() &&
          !check_loop_back_edge(loop_move_stack_.back(), s->loc)) {
        return false;
      }
      return true;
  }
  return true;
}


} // namespace ta_comp
