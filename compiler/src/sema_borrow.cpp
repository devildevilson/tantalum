// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"

#include <algorithm>

namespace ta_comp {

bool analyzer::is_fn_symbol_pure(const std::string &sym) const {
  if (sym.empty()) return true;
  for (const auto &f : res_.functions) {
    if (f.elf_symbol == sym) return f.is_pure;
  }
  return false;
}


bool analyzer::check_pure_drop_allowed(uint32_t tid, source_loc loc) {
  if (!cur_fn_is_pure_) return true;
  const auto &t = res_.types[tid];
  if (!t.needs_drop) return true;
  if (t.kind == sem_type_kind::unique_t || t.kind == sem_type_kind::shared_t ||
      (t.kind == sem_type_kind::runtime_iface_t &&
       (t.runtime_own == TA_OWN_UNIQUE || t.runtime_own == TA_OWN_SHARED))) {
    fail(loc, "pure function cannot drop heap-allocated type '" + t.name + "'");
    return false;
  }
  if (!t.dtor_symbol.empty() && !is_fn_symbol_pure(t.dtor_symbol)) {
    fail(loc, "pure function cannot drop type '" + t.name + "' with non-pure destructor");
    return false;
  }
  if (t.kind == sem_type_kind::array_t) {
    return check_pure_drop_allowed(t.elem_type_id, loc);
  }
  if (t.kind == sem_type_kind::variant_t) {
    for (uint32_t atid : t.variant_alts) {
      if (!check_pure_drop_allowed(atid, loc)) return false;
    }
  }
  if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
    for (const auto &f : t.fields) {
      if (!check_pure_drop_allowed(f.type_id, loc)) return false;
    }
  }
  return true;
}


bool analyzer::check_fn_allows_drop_error(uint32_t tid, source_loc loc) {
  if (!check_pure_drop_allowed(tid, loc)) return false;
  if (!res_.types[tid].drop_has_error) return true;
  if (cur_is_test_) return true;
  if (cur_ret_type_ == tid_err_) return true;
  if (res_.types[cur_ret_type_].kind == sem_type_kind::variant_t &&
      find_variant_alt(cur_ret_type_, tid_err_) >= 0) {
    return true;
  }
  fail(loc, "value of type '" + res_.types[tid].name +
            "' has fallible destructor (dtor : error), but enclosing function returns '" +
            res_.types[cur_ret_type_].name + "' instead of 'error' or 'variant(..., error)'");
  return false;
}


void analyzer::mark_var_moved(const std::string &name) {
  for (size_t si = scopes_.size(); si > 0; --si) {
    auto fit = scopes_[si - 1].find(name);
    if (fit != scopes_[si - 1].end()) {
      fit->second.is_moved = true;
      fit->second.maybe_moved = false;
      if (fit->second.is_narrow_alias && !fit->second.narrow_origin_name.empty()) {
        std::string orig = fit->second.narrow_origin_name;
        for (size_t oj = si - 1; oj > 0; --oj) {
          auto ofit = scopes_[oj - 1].find(orig);
          if (ofit != scopes_[oj - 1].end()) {
            ofit->second.is_moved = true;
            ofit->second.maybe_moved = false;
            break;
          }
        }
      }
      return;
    }
  }
}


bool analyzer::check_value_consumed(const expr *e, uint32_t tid) {
  if (!e || !res_.types[tid].is_move_only) return true;
  if (e->kind == expr_kind::ident) {
    fail(e->loc, "type '" + res_.types[tid].name +
                 "' is move-only; use 'move " + e->text + "' to transfer ownership");
    return false;
  }
  if (e->kind == expr_kind::field || e->kind == expr_kind::index) {
    fail(e->loc, "cannot move out of field or element of move-only type '" +
                 res_.types[tid].name + "'");
    return false;
  }
  return true;
}


bool analyzer::prepare_assignment_coercion(const expr *src_e, uint32_t actual_tid, uint32_t expected_tid) {
  uint32_t target_tid = expected_tid;
  if (res_.types[target_tid].kind == sem_type_kind::variant_t) {
    int aidx = find_variant_matching_alt(target_tid, actual_tid);
    if (aidx >= 0) target_tid = res_.types[target_tid].variant_alts[static_cast<size_t>(aidx)];
  }

  const auto &tt = res_.types[target_tid];
  const auto &at = res_.types[actual_tid];
  if (tt.kind == sem_type_kind::ref_t) {
    if (at.kind == sem_type_kind::ref_t) {
      if (tt.is_mut_ref && !at.is_mut_ref) {
        fail(src_e ? src_e->loc : source_loc{}, "cannot bind 'ref mut' from immutable 'ref'");
        return false;
      }
      return ok(); // reference copy/narrowing: does NOT consume!
    }
    if (src_e && !is_addressable_lvalue(src_e)) {
      fail(src_e->loc, "cannot take reference to temporary/rvalue expression");
      return false;
    }
    if (tt.is_mut_ref && src_e && !check_lvalue_mutable(src_e)) return false;
    return ok(); // binding ref T / ref mut T borrows without consuming!
  }
  if (tt.kind == sem_type_kind::runtime_iface_t) {
    uint32_t ti = tt.runtime_iface_idx;
    uint8_t town = tt.runtime_own;
    if (town == TA_OWN_BORROW) {
      if (at.kind == sem_type_kind::class_t) {
        ensure_witness(actual_tid, ti, src_e ? src_e->loc : source_loc{});
      } else if (at.kind == sem_type_kind::ref_t ||
                 at.kind == sem_type_kind::unique_t || at.kind == sem_type_kind::shared_t) {
        ensure_witness(at.elem_type_id, ti, src_e ? src_e->loc : source_loc{});
      }
      return ok(); // borrow: does NOT consume src_e!
    }
    if (town == TA_OWN_MUT_BORROW) {
      bool already_mut_borrow = (at.kind == sem_type_kind::runtime_iface_t &&
                                 at.runtime_own == TA_OWN_MUT_BORROW) ||
                                (at.kind == sem_type_kind::ref_t && at.is_mut_ref);
      bool immutable_fn_ok = false;
      if (at.kind == sem_type_kind::class_t && is_canonical_fn_iface(ti)) {
        auto mit = methods_.find(at.name + "::operator()");
        if (mit != methods_.end() && !res_.functions[mit->second].params[0].is_mut) {
          immutable_fn_ok = true;
        }
      }
      if (!already_mut_borrow && !immutable_fn_ok && src_e && !check_lvalue_mutable(src_e)) return false;
      if (at.kind == sem_type_kind::class_t) {
        ensure_witness(actual_tid, ti, src_e ? src_e->loc : source_loc{});
      } else if (at.kind == sem_type_kind::ref_t || at.kind == sem_type_kind::unique_t) {
        ensure_witness(at.elem_type_id, ti, src_e ? src_e->loc : source_loc{});
      }
      return ok(); // mutable borrow: does NOT consume src_e!
    }
    if (town == TA_OWN_UNIQUE) {
      if (!check_value_consumed(src_e, actual_tid)) return false;
      if (at.kind == sem_type_kind::unique_t) {
        ensure_witness(at.elem_type_id, ti, src_e ? src_e->loc : source_loc{});
      }
      return ok();
    }
    if (town == TA_OWN_SHARED) {
      if (!check_value_consumed(src_e, actual_tid)) return false;
      if (at.kind == sem_type_kind::shared_t) {
        ensure_witness(at.elem_type_id, ti, src_e ? src_e->loc : source_loc{});
      }
      return ok();
    }
  }
  // Auto-deref copy through ref T -> T: forbid copying move-only / copy-deleted types
  if (at.kind == sem_type_kind::ref_t && tt.kind != sem_type_kind::ref_t) {
    const auto &et = res_.types[at.elem_type_id];
    if (et.is_move_only || et.copy_deleted) {
      fail(src_e ? src_e->loc : source_loc{},
           "cannot copy non-copyable type '" + et.name + "' through reference");
      return false;
    }
    return ok();
  }
  return check_value_consumed(src_e, actual_tid);
}


analyzer::moved_snapshot analyzer::capture_moved() const {
  moved_snapshot snap;
  snap.reserve(scopes_.size());
  for (const auto &sc : scopes_) {
    std::unordered_map<std::string, uint8_t> m;
    for (const auto &[k, v] : sc) m[k] = v.is_moved ? (v.maybe_moved ? 2 : 1) : 0;
    snap.push_back(std::move(m));
  }
  return snap;
}


void analyzer::restore_moved(const moved_snapshot &snap) {
  for (size_t i = 0; i < snap.size() && i < scopes_.size(); ++i) {
    for (const auto &[k, mv] : snap[i]) {
      auto it = scopes_[i].find(k);
      if (it != scopes_[i].end()) {
        it->second.is_moved = mv != 0;
        it->second.maybe_moved = mv == 2;
      }
    }
  }
}


void analyzer::merge_moved_or(const moved_snapshot &a, const moved_snapshot &b) {
  for (size_t i = 0; i < scopes_.size(); ++i) {
    for (auto &[k, vb] : scopes_[i]) {
      uint8_t ma = (i < a.size() && a[i].count(k)) ? a[i].at(k) : 0;
      uint8_t mb = (i < b.size() && b[i].count(k)) ? b[i].at(k) : 0;
      vb.is_moved = ma || mb;
      vb.maybe_moved = vb.is_moved && !(ma == 1 && mb == 1);
    }
  }
}


bool analyzer::block_always_exits(const std::vector<stmt_ptr> &stmts) {
  for (const auto &s : stmts) {
    if (s->kind == stmt_kind::return_stmt || s->kind == stmt_kind::break_stmt ||
        s->kind == stmt_kind::continue_stmt) {
      return true;
    }
    if (s->kind == stmt_kind::if_stmt && !s->else_body.empty()) {
      if (block_always_exits(s->body) && block_always_exits(s->else_body)) return true;
    }
    if (s->kind == stmt_kind::match_stmt && !s->match_arms.empty()) {
      bool all_exit = true;
      for (const auto &arm : s->match_arms) {
        if (!block_always_exits(arm.body)) { all_exit = false; break; }
      }
      if (all_exit) return true;
    }
  }
  return false;
}


var_binding *analyzer::lookup_var(const std::string &name) {
  for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
    auto fit = it->find(name);
    if (fit != it->end()) return &fit->second;
  }
  return nullptr;
}


bool analyzer::check_class_field_defaults(uint32_t tid) {
  if (checked_default_classes_.count(tid)) return true;
  checked_default_classes_.insert(tid);
  const auto fields = res_.types[tid].fields;
  const std::string cname = res_.types[tid].name;
  std::string saved_sym = cur_fn_sym_;
  std::string saved_owner = cur_owner_class_;
  bool saved_in_ctor = cur_in_ctor_;
  auto saved_scopes = std::move(scopes_);

  cur_fn_sym_ = "__field_defaults__" + cname;
  cur_owner_class_.clear();
  cur_in_ctor_ = false;
  scopes_.clear();
  scopes_.emplace_back();

  bool all_ok = true;
  for (const auto &f : fields) {
    if (!f.default_expr) continue;
    expr_info di = check_expr(f.default_expr, f.type_id);
    if (!ok()) { all_ok = false; break; }
    if (!types_assignable(di.type_id, f.type_id)) {
      fail(f.default_expr->loc, "default value for field '" + f.name + "' of class '" + cname +
                                "' has wrong type: expected " + res_.types[f.type_id].name +
                                ", got " + res_.types[di.type_id].name);
      all_ok = false;
      break;
    }
    if (!prepare_assignment_coercion(f.default_expr, di.type_id, f.type_id)) {
      all_ok = false;
      break;
    }
  }

  cur_fn_sym_ = std::move(saved_sym);
  cur_owner_class_ = std::move(saved_owner);
  cur_in_ctor_ = saved_in_ctor;
  scopes_ = std::move(saved_scopes);
  return all_ok;
}


// Matches a custom `ctor` overload on `ct` for `elems`, returning index or -1 if none matches.
int analyzer::match_custom_ctor(const sem_type &ct, const std::vector<expr_ptr> &elems,
                      std::vector<expr_info> &out_arg_infos) {
  for (size_t ci_idx = 0; ci_idx < ct.ctors.size(); ++ci_idx) {
    const auto &ci = ct.ctors[ci_idx];
    if (ci.param_types.size() != elems.size()) continue;
    // Probe arg types using candidate parameter types as hints
    std::string saved_err = res_.error;
    std::vector<expr_info> infos;
    bool matched = true;
    for (size_t i = 0; i < elems.size(); ++i) {
      expr_info ai = check_expr(elems[i].get(), ci.param_types[i]);
      if (!ok() || !types_assignable(ai.type_id, ci.param_types[i])) {
        matched = false;
        break;
      }
      infos.push_back(ai);
    }
    if (matched) {
      out_arg_infos = std::move(infos);
      return static_cast<int>(ci_idx);
    }
    res_.error = saved_err;
  }
  return -1;
}


bool analyzer::check_class_construct(const expr *e, uint32_t class_tid, bool allow_custom_ctor, expr_info &ei) {
  const auto &ct = res_.types[class_tid];
  bool has_named = false;
  bool has_positional = false;
  for (size_t i = 0; i < e->elems.size(); ++i) {
    if (i < e->elem_names.size() && !e->elem_names[i].empty()) has_named = true;
    else has_positional = true;
  }
  if (has_named && has_positional) {
    fail(e->loc, "cannot mix named and positional elements in initializer for '" + ct.name + "'");
    return false;
  }

  // 1. Empty `{}` / `T{}` -> default construction
  if (e->elems.empty()) {
    if (ct.default_ctor_deleted) {
      fail(e->loc, "default constructor of class '" + ct.name + "' is deleted");
      return false;
    }
    if (ct.has_custom_default_ctor) {
      if (cur_fn_is_pure_ && !is_fn_symbol_pure(ct.default_ctor_symbol)) {
        fail(e->loc, "pure function cannot invoke non-pure default ctor of '" + ct.name + "'");
        return false;
      }
      ei.is_ctor_call = true;
      ei.ctor_class_tid = class_tid;
      ei.ctor_returns_error = ct.default_ctor_returns_error;
      ei.resolved_symbol = ct.default_ctor_symbol;
      ei.type_id = ct.default_ctor_returns_error
                       ? intern_variant_type({class_tid, tid_err_}, e->loc)
                       : class_tid;
      return ok();
    }
    if (!ct.can_default_construct) {
      fail(e->loc, "class '" + ct.name + "' cannot be default-constructed (missing default initializer or non-defaultable field)");
      return false;
    }
    ei.type_id = class_tid;
    ei.is_all_fields_ctor = true;
    ei.ctor_class_tid = class_tid;
    ei.field_arg_indices.assign(ct.fields.size(), UINT32_MAX);
    return true;
  }

  // 2. Named tuple initialization `{b := 10, a := 3}`
  if (has_named) {
    std::vector<uint32_t> f_args(ct.fields.size(), UINT32_MAX);
    for (size_t i = 0; i < e->elems.size(); ++i) {
      const std::string &fname = e->elem_names[i];
      uint32_t found_fi = UINT32_MAX;
      for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
        if (ct.fields[fi].name == fname) { found_fi = fi; break; }
      }
      if (found_fi == UINT32_MAX) {
        fail(e->elems[i]->loc, "class '" + ct.name + "' has no field named '" + fname + "'");
        return false;
      }
      if (f_args[found_fi] != UINT32_MAX) {
        fail(e->elems[i]->loc, "duplicate initializer for field '" + fname + "'");
        return false;
      }
      uint32_t ftid = ct.fields[found_fi].type_id;
      expr_info ai = check_expr(e->elems[i].get(), ftid);
      if (!ok()) return false;
      if (!types_assignable(ai.type_id, ftid)) {
        fail(e->elems[i]->loc, "field '" + fname + "' type mismatch: expected " +
                               res_.types[ftid].name + ", got " + res_.types[ai.type_id].name);
        return false;
      }
      if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, ftid)) return false;
      f_args[found_fi] = static_cast<uint32_t>(i);
    }
    for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
      if (f_args[fi] == UINT32_MAX) {
        if (!ct.fields[fi].default_expr && !res_.types[ct.fields[fi].type_id].can_default_construct) {
          fail(e->loc, "missing initializer for required field '" + ct.fields[fi].name +
                       "' of class '" + ct.name + "'");
          return false;
        }
      }
    }
    ei.type_id = class_tid;
    ei.is_all_fields_ctor = true;
    ei.ctor_class_tid = class_tid;
    ei.field_arg_indices = std::move(f_args);
    return true;
  }

  // 3. Positional: first try matching a custom `ctor(...)` if direct initialization is allowed
  if (allow_custom_ctor && !ct.ctors.empty()) {
    std::vector<expr_info> arg_infos;
    int ci_idx = match_custom_ctor(ct, e->elems, arg_infos);
    if (ci_idx >= 0) {
      const auto &ci = ct.ctors[static_cast<size_t>(ci_idx)];
      if (ci.is_deleted) {
        fail(e->loc, "matching constructor of class '" + ct.name + "' is deleted");
        return false;
      }
      if (cur_fn_is_pure_ && !is_fn_symbol_pure(ci.elf_symbol)) {
        fail(e->loc, "pure function cannot invoke non-pure ctor of '" + ct.name + "'");
        return false;
      }
      for (size_t i = 0; i < e->elems.size(); ++i) {
        uint32_t pt = ci.param_types[i];
        bool pmut = ci.param_is_mut[i];
        bool pcop = (i < ci.param_is_copy.size()) && ci.param_is_copy[i];
        bool pmov = ci.param_is_move[i];
        if (pmut && !pcop && !check_lvalue_mutable(e->elems[i].get())) return false;
        bool by_ptr = iface_param_passed_by_ptr(pmut, pcop, pmov, res_.types[pt]);
        if (!by_ptr) {
          if (!prepare_assignment_coercion(e->elems[i].get(), arg_infos[i].type_id, pt)) return false;
        }
        ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
        ei.runtime_arg_is_mut.push_back(by_ptr);
      }
      ei.is_ctor_call = true;
      ei.ctor_class_tid = class_tid;
      ei.ctor_returns_error = ci.returns_error;
      ei.resolved_symbol = ci.elf_symbol;
      ei.type_id = ci.returns_error ? intern_variant_type({class_tid, tid_err_}, e->loc) : class_tid;
      return ok();
    }
  }

  // 4. All-fields positional construction (trailing fields with defaults may be omitted)
  if (e->elems.size() > ct.fields.size()) {
    fail(e->loc, "tuple constructor arity mismatch for class '" + ct.name + "'");
    return false;
  }
  std::vector<uint32_t> f_args(ct.fields.size(), UINT32_MAX);
  for (size_t i = 0; i < e->elems.size(); ++i) {
    uint32_t ftid = ct.fields[i].type_id;
    expr_info ai = check_expr(e->elems[i].get(), ftid);
    if (!ok()) return false;
    if (!types_assignable(ai.type_id, ftid)) {
      fail(e->elems[i]->loc, "field '" + ct.fields[i].name + "' type mismatch in tuple constructor");
      return false;
    }
    if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, ftid)) return false;
    f_args[i] = static_cast<uint32_t>(i);
  }
  for (size_t i = e->elems.size(); i < ct.fields.size(); ++i) {
    if (!ct.fields[i].default_expr) {
      fail(e->loc, "missing initializer for field '" + ct.fields[i].name +
                   "' of class '" + ct.name + "' (no default value)");
      return false;
    }
  }
  ei.type_id = class_tid;
  ei.is_all_fields_ctor = true;
  ei.ctor_class_tid = class_tid;
  ei.field_arg_indices = std::move(f_args);
  return true;
}


void analyzer::collect_free_idents_expr(const expr *e,
                              std::set<std::string> &bound,
                              std::vector<std::string> &out,
                              std::set<std::string> &seen) {
  if (!e) return;
  switch (e->kind) {
    case expr_kind::ident:
      if (!bound.count(e->text) && !seen.count(e->text) &&
          (lookup_var(e->text) != nullptr ||
           (!cur_owner_class_.empty() && has_this_field(e->text)))) {
        seen.insert(e->text);
        out.push_back(e->text);
      }
      return;
    case expr_kind::field:
      collect_free_idents_expr(e->lhs.get(), bound, out, seen);
      return;
    case expr_kind::unary:
    case expr_kind::move_expr:
    case expr_kind::is_type:
      collect_free_idents_expr(e->lhs.get(), bound, out, seen);
      return;
    case expr_kind::binary:
    case expr_kind::in_op:
    case expr_kind::index:
      collect_free_idents_expr(e->lhs.get(), bound, out, seen);
      collect_free_idents_expr(e->rhs.get(), bound, out, seen);
      return;
    case expr_kind::ternary:
      collect_free_idents_expr(e->lhs.get(), bound, out, seen);
      collect_free_idents_expr(e->rhs.get(), bound, out, seen);
      collect_free_idents_expr(e->else_expr.get(), bound, out, seen);
      return;
    case expr_kind::or_else:
      collect_free_idents_expr(e->lhs.get(), bound, out, seen);
      {
        std::set<std::string> ob = bound;
        ob.insert("err");
        collect_free_idents_expr(e->rhs.get(), ob, out, seen);
        if (e->or_is_block) collect_free_idents_stmts(e->or_body, ob, out, seen);
      }
      return;
    case expr_kind::call:
      collect_free_idents_expr(e->lhs.get(), bound, out, seen);
      for (const auto &a : e->elems) collect_free_idents_expr(a.get(), bound, out, seen);
      return;
    case expr_kind::tuple_lit:
    case expr_kind::type_ctor:
      for (const auto &a : e->elems) collect_free_idents_expr(a.get(), bound, out, seen);
      return;
    case expr_kind::lambda:
      if (e->lambda_fn) {
        std::set<std::string> inner_b = bound;
        bool has_def = false;
        for (const auto &c : e->lambda_fn->captures) {
          if (c.kind == capture_kind::default_val || c.kind == capture_kind::default_ref) {
            has_def = true;
          } else if (c.kind == capture_kind::init_field) {
            collect_free_idents_expr(c.init.get(), bound, out, seen);
            inner_b.insert(c.name);
          } else {
            if (!bound.count(c.name) && !seen.count(c.name) &&
                (lookup_var(c.name) != nullptr ||
                 (!cur_owner_class_.empty() && has_this_field(c.name)))) {
              seen.insert(c.name);
              out.push_back(c.name);
            }
            inner_b.insert(c.name);
          }
        }
        for (const auto &p : e->lambda_fn->params) inner_b.insert(p.name);
        if (has_def) {
          collect_free_idents_stmts(e->lambda_fn->body, inner_b, out, seen);
        }
      }
      return;
    default:
      return;
  }
}


void analyzer::collect_free_idents_stmts(const std::vector<stmt_ptr> &stmts,
                               const std::set<std::string> &outer_bound,
                               std::vector<std::string> &out,
                               std::set<std::string> &seen) {
  std::set<std::string> bound = outer_bound;
  for (const auto &sp : stmts) {
    if (!sp) continue;
    const stmt *s = sp.get();
    switch (s->kind) {
      case stmt_kind::var_decl:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        bound.insert(s->name);
        break;
      case stmt_kind::local_fn:
        if (s->local_fn_decl) {
          std::set<std::string> ib = bound;
          bool has_def = false;
          for (const auto &c : s->local_fn_decl->captures) {
            if (c.kind == capture_kind::default_val || c.kind == capture_kind::default_ref) {
              has_def = true;
            } else if (c.kind == capture_kind::init_field) {
              collect_free_idents_expr(c.init.get(), bound, out, seen);
              ib.insert(c.name);
            } else {
              if (!bound.count(c.name) && !seen.count(c.name) &&
                  (lookup_var(c.name) != nullptr ||
                   (!cur_owner_class_.empty() && has_this_field(c.name)))) {
                seen.insert(c.name);
                out.push_back(c.name);
              }
              ib.insert(c.name);
            }
          }
          for (const auto &p : s->local_fn_decl->params) ib.insert(p.name);
          if (has_def) collect_free_idents_stmts(s->local_fn_decl->body, ib, out, seen);
        }
        bound.insert(s->name);
        break;
      case stmt_kind::tuple_destr:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        for (const auto &n : s->names) bound.insert(n);
        break;
      case stmt_kind::destructure_assign:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        for (const auto &n : s->names) {
          if (n != "_" && !bound.count(n) && !seen.count(n) && lookup_var(n) != nullptr) {
            seen.insert(n);
            out.push_back(n);
          }
        }
        break;
      case stmt_kind::assign:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        collect_free_idents_expr(s->expr2.get(), bound, out, seen);
        break;
      case stmt_kind::expr_stmt:
      case stmt_kind::return_stmt:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        break;
      case stmt_kind::if_stmt:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        collect_free_idents_stmts(s->body, bound, out, seen);
        collect_free_idents_stmts(s->else_body, bound, out, seen);
        break;
      case stmt_kind::match_stmt:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        for (const auto &arm : s->match_arms) {
          collect_free_idents_stmts(arm.body, bound, out, seen);
        }
        break;
      case stmt_kind::while_stmt:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        collect_free_idents_stmts(s->body, bound, out, seen);
        break;
      case stmt_kind::for_range:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        collect_free_idents_expr(s->expr2.get(), bound, out, seen);
        {
          std::set<std::string> fb = bound;
          fb.insert(s->name);
          collect_free_idents_stmts(s->body, fb, out, seen);
        }
        break;
      case stmt_kind::for_each:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        {
          std::set<std::string> fb = bound;
          fb.insert(s->name);
          collect_free_idents_stmts(s->body, fb, out, seen);
        }
        break;
      case stmt_kind::for_c: {
        std::set<std::string> fb = bound;
        if (s->init_stmt) {
          std::vector<stmt_ptr> tmp;
          // Collect free idents from init_stmt
          if (s->init_stmt->kind == stmt_kind::var_decl) {
            collect_free_idents_expr(s->init_stmt->expr1.get(), fb, out, seen);
            fb.insert(s->init_stmt->name);
          } else {
            collect_free_idents_expr(s->init_stmt->expr1.get(), fb, out, seen);
            collect_free_idents_expr(s->init_stmt->expr2.get(), fb, out, seen);
          }
        }
        collect_free_idents_expr(s->expr1.get(), fb, out, seen);
        if (s->step_stmt) {
          collect_free_idents_expr(s->step_stmt->expr1.get(), fb, out, seen);
          collect_free_idents_expr(s->step_stmt->expr2.get(), fb, out, seen);
        }
        collect_free_idents_stmts(s->body, fb, out, seen);
        break;
      }
      case stmt_kind::defer_stmt:
      case stmt_kind::unsafe_block:
      case stmt_kind::do_block:
        collect_free_idents_stmts(s->body, bound, out, seen);
        break;
      case stmt_kind::with_stmt:
        collect_free_idents_expr(s->expr1.get(), bound, out, seen);
        collect_free_idents_stmts(s->body, bound, out, seen);
        break;
      default:
        break;
    }
  }
}


bool analyzer::has_this_field(const std::string &name) const {
  if (cur_owner_class_.empty()) return false;
  auto it = named_types_.find(cur_owner_class_);
  if (it == named_types_.end()) return false;
  for (const auto &f : res_.types[it->second].fields) {
    if (f.name == name) return true;
  }
  return false;
}


bool analyzer::synthesize_lambda_or_local_fn(const fn_decl &lf,
                                   std::vector<lambda_cap_init> &out_caps,
                                   uint32_t &out_class_tid,
                                   bool &out_is_mut) {
  uint32_t lid = lambda_counter_++;
  std::string cname = "__lambda_" + std::to_string(lid);

  sem_type st;
  st.kind = sem_type_kind::class_t;
  st.name = cname;
  st.abi_profile = "native";
  st.is_lambda_class = true;

  bool has_def_val = false;
  bool has_def_ref = false;
  std::set<std::string> cap_names;
  bool any_mut_val_field = false;

  auto add_outer_capture = [&](const std::string &vname, bool is_ref, bool is_move, bool explicit_mut,
                               source_loc cloc) -> bool {
    if (!cap_names.insert(vname).second) {
      fail(cloc, "duplicate capture '" + vname + "'");
      return false;
    }
    uint32_t vtid = tid_unit_;
    bool vmut = false;
    if (var_binding *vb = lookup_var(vname)) {
      if (vb->is_moved) {
        if (!fail_flow(flow_check::moved, cloc, "cannot capture moved variable '" + vname + "'")) return false;
      }
      vtid = vb->type_id;
      vmut = vb->is_mut;
      if (is_move) {
        if (vb->is_borrow_param) {
          fail(cloc, "cannot move borrowed parameter '" + vname + "' into capture");
          return false;
        }
        if (res_.types[vtid].move_deleted) {
          fail(cloc, "cannot move type '" + res_.types[vtid].name + "' (move is deleted)");
          return false;
        }
        if (!check_move_vs_pending_defers(vname, cloc)) return false;
        if (!check_not_alloc_bound(vname, cloc, "move")) return false;
        vb->is_moved = true;
        vb->maybe_moved = false;
      } else if (!is_ref && res_.types[vtid].is_move_only) {
        fail(cloc, "cannot capture move-only variable '" + vname + "' by value; use '[move " + vname + "]'");
        return false;
      }
    } else if (!cur_owner_class_.empty() && has_this_field(vname)) {
      const auto &oct = res_.types[named_types_.at(cur_owner_class_)];
      for (const auto &f : oct.fields) {
        if (f.name == vname) {
          vtid = f.type_id;
          vmut = f.is_mut;
          break;
        }
      }
      if (is_move) {
        fail(cloc, "cannot move field '" + vname + "' into capture");
        return false;
      }
      if (!is_ref && res_.types[vtid].is_move_only) {
        fail(cloc, "cannot capture move-only field '" + vname + "' by value");
        return false;
      }
    } else {
      fail(cloc, "unknown variable '" + vname + "' in capture list");
      return false;
    }

    if (lf.is_pure) {
      if (explicit_mut) {
        fail(cloc, "pure lambda cannot have mutable capture '" + vname + "'");
        return false;
      }
      if (is_ref && vmut) {
        fail(cloc, "pure lambda cannot capture mutable variable '" + vname + "' by reference");
        return false;
      }
    }

    uint32_t fidx = static_cast<uint32_t>(st.fields.size());
    bool field_mut = is_ref ? vmut : explicit_mut;
    if (!is_ref && field_mut) any_mut_val_field = true;
    if (is_ref) st.has_ref_capture = true;
    st.fields.push_back({vname, vtid, 0, field_mut, is_ref, nullptr});

    lambda_cap_init lci;
    lci.field_idx = fidx;
    lci.tid = vtid;
    lci.is_ref = is_ref;
    lci.is_move = is_move;
    lci.outer_var = vname;
    out_caps.push_back(std::move(lci));
    return true;
  };

  for (const auto &cap : lf.captures) {
    if (cap.kind == capture_kind::default_val) {
      if (has_def_val || has_def_ref) {
        fail(cap.loc, "duplicate default capture ('=' or '&')");
        return false;
      }
      has_def_val = true;
    } else if (cap.kind == capture_kind::default_ref) {
      if (has_def_val || has_def_ref) {
        fail(cap.loc, "duplicate default capture ('=' or '&')");
        return false;
      }
      has_def_ref = true;
    } else if (cap.kind == capture_kind::by_val) {
      if (!add_outer_capture(cap.name, false, false, cap.is_mut, cap.loc)) return false;
    } else if (cap.kind == capture_kind::by_move) {
      if (!add_outer_capture(cap.name, false, true, cap.is_mut, cap.loc)) return false;
    } else if (cap.kind == capture_kind::by_ref) {
      if (!add_outer_capture(cap.name, true, false, false, cap.loc)) return false;
    } else if (cap.kind == capture_kind::init_field) {
      if (!cap_names.insert(cap.name).second) {
        fail(cap.loc, "duplicate capture field '" + cap.name + "'");
        return false;
      }
      if (lf.is_pure && cap.is_mut) {
        fail(cap.loc, "pure lambda cannot have mutable capture field '" + cap.name + "'");
        return false;
      }
      uint32_t ftid = tid_unit_;
      bool use_def = false;
      if (cap.type) {
        ftid = resolve_type(cap.type.get(), cur_owner_class_);
        if (!ok()) return false;
        if (cap.init) {
          bool prev_dc = direct_ctor_ctx_;
          direct_ctor_ctx_ = true;
          expr_info ii = check_expr(cap.init.get(), ftid);
          direct_ctor_ctx_ = prev_dc;
          if (!ok()) return false;
          if (!types_assignable(ii.type_id, ftid)) {
            fail(cap.loc, "capture field '" + cap.name + "' type mismatch: expected " +
                          res_.types[ftid].name + ", got " + res_.types[ii.type_id].name);
            return false;
          }
          if (!prepare_assignment_coercion(cap.init.get(), ii.type_id, ftid)) return false;
        } else {
          if (!res_.types[ftid].can_default_construct) {
            fail(cap.loc, "capture field '" + cap.name + "' has no initializer and cannot be default-constructed");
            return false;
          }
          use_def = true;
        }
      } else if (cap.init) {
        expr_info ii = check_expr(cap.init.get(), UINT32_MAX);
        if (!ok()) return false;
        ftid = ii.type_id;
      } else {
        fail(cap.loc, "capture field '" + cap.name + "' requires a type or initializer");
        return false;
      }
      if (cap.is_mut) any_mut_val_field = true;
      uint32_t fidx = static_cast<uint32_t>(st.fields.size());
      st.fields.push_back({cap.name, ftid, 0, cap.is_mut, false, nullptr});
      lambda_cap_init lci;
      lci.field_idx = fidx;
      lci.tid = ftid;
      lci.use_default = use_def;
      lci.init_expr = cap.init.get();
      out_caps.push_back(std::move(lci));
    }
  }

  if (has_def_val || has_def_ref) {
    std::set<std::string> bound = cap_names;
    bound.insert("this");
    bound.insert("args");
    for (const auto &p : lf.params) bound.insert(p.name);
    std::vector<std::string> auto_names;
    std::set<std::string> seen;
    collect_free_idents_stmts(lf.body, bound, auto_names, seen);
    for (const auto &aname : auto_names) {
      if (!add_outer_capture(aname, has_def_ref, false, false, lf.loc)) return false;
    }
  }

  compute_struct_layout(st);
  uint32_t ctid = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(st));
  named_types_[cname] = ctid;
  recompute_all_drop_props();

  // Synthesize `operator()` method on the lambda class
  sem_fn op;
  op.owner_class = cname;
  op.source_name = cname + "::operator()";
  op.elf_symbol = make_fn_elf_sym(ast_.module_name, "", "", cname, "operator_call");
  op.body = &lf.body;
  op.is_pure = lf.is_pure;
  op.is_unsafe = lf.is_unsafe;
  op.ct_types = cur_ct_types_;
  op.ct_consts = cur_ct_consts_;
  bool recv_mut = any_mut_val_field && !lf.is_pure;
  op.params.push_back({"this", ctid, recv_mut, false, false, true});
  std::unordered_map<std::string, uint32_t> pmap;
  for (const auto &p : lf.params) {
    uint32_t pt = resolve_type(p.type.get(), cname, &pmap);
    if (!ok()) return false;
    op.params.push_back({p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this});
    pmap[p.name] = pt;
  }
  op.ret_type_id = resolve_type(lf.ret_type.get(), cname, &pmap);
  if (!ok()) return false;
  if (!validate_pure_signature(op, lf.loc)) return false;

  size_t op_idx = res_.functions.size();
  res_.functions.push_back(std::move(op));
  methods_[cname + "::operator()"] = op_idx;

  // Save enclosing function checking state via RAII guards and type-check the lambda body immediately
  bool body_ok = false;
  {
    value_guard g_fn_sym(cur_fn_sym_);
    value_guard g_fn_sname(cur_fn_source_name_);
    value_guard g_owner(cur_owner_class_);
    value_guard g_pure(cur_fn_is_pure_);
    value_guard g_ret(cur_ret_type_);
    value_guard g_test(cur_is_test_);
    value_guard g_in_ctor(cur_in_ctor_);
    value_guard g_is_cm(cur_is_copy_or_move_);
    value_guard g_ctor_tid(cur_ctor_class_tid_);
    value_guard g_ctor_init(cur_ctor_inited_);
    value_guard g_ct_types(cur_ct_types_);
    value_guard g_ct_consts(cur_ct_consts_);
    value_guard g_fn_params(cur_fn_params_);
    value_guard g_scopes(scopes_);
    value_guard g_loop(loop_depth_, 0);
    value_guard g_loop_moves(loop_move_stack_, decltype(loop_move_stack_){});
    value_guard g_loop_iter(next_loop_iter_var_, std::string{});
    value_guard g_unsafe(unsafe_depth_);
    value_guard g_defer(defer_depth_, 0);
    value_guard g_rem_stmts(remaining_stmts_stack_, decltype(remaining_stmts_stack_){});
    value_guard g_defers(active_defers_, decltype(active_defers_){});
    value_guard g_with_alloc(with_alloc_stack_);
    value_guard g_ct_metas(cur_ct_metas_);
    value_guard g_expr_meta(expr_meta_);

    body_ok = check_function_body(op_idx);
  }

  if (!body_ok) return false;
  out_class_tid = ctid;
  out_is_mut = recv_mut;
  return true;
}


expr_info analyzer::check_callable_invoke(const expr *e, const expr *callee_e) {
  expr_info ei;
  expr_info ci = check_expr(callee_e, UINT32_MAX);
  if (!ok()) return ei;
  uint32_t eff_ctid = strip_ref(ci.type_id);
  const auto &ct = res_.types[eff_ctid];

  // Case 0: Raw 8-byte `fn_ptr(P...) : R` indirect call (requires `unsafe`)
  if (ct.kind == sem_type_kind::fn_ptr_t) {
    if (unsafe_depth_ == 0) {
      fail(e->loc, "calling raw 'fn_ptr' requires an 'unsafe' block or 'unsafe fn'");
      return ei;
    }
    if (cur_fn_is_pure_) {
      fail(e->loc, "pure function cannot call raw 'fn_ptr'");
      return ei;
    }
    if (e->elems.size() != ct.fn_ptr_params.size()) {
      fail(e->loc, "wrong argument count calling " + ct.name);
      return ei;
    }
    std::vector<call_borrow_access> call_acc;
    for (size_t i = 0; i < e->elems.size(); ++i) {
      uint32_t pt = ct.fn_ptr_params[i];
      bool pmut = (i < ct.fn_ptr_param_mut.size()) && ct.fn_ptr_param_mut[i];
      expr_info ai = check_expr(e->elems[i].get(), pt);
      if (!ok()) return ei;
      if (!types_assignable(ai.type_id, pt)) {
        fail(e->elems[i]->loc, "argument type mismatch calling " + ct.name + ": expected " +
                               res_.types[pt].name + ", got " + res_.types[ai.type_id].name);
        return ei;
      }
      if (pmut && !check_lvalue_mutable(e->elems[i].get())) return ei;
      sem_param tmp_p{"", pt, pmut, false, false, false, nullptr};
      bool by_ptr = param_passed_by_ptr(tmp_p, res_.types[pt], false);
      if (!by_ptr && !prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
      if (by_ptr || res_.types[pt].contains_ref) {
        bool arg_mut = pmut ||
                       (res_.types[pt].kind == sem_type_kind::ref_t && res_.types[pt].is_mut_ref) ||
                       (res_.types[pt].kind == sem_type_kind::view_t && res_.types[pt].is_mut_view);
        auto bs = extract_expr_borrows(e->elems[i].get(), arg_mut);
        for (const auto &bo : bs) {
          call_acc.push_back({bo.root_var, bo.field_name, bo.is_mut});
        }
      }
      ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
      ei.runtime_arg_is_mut.push_back(by_ptr);
    }
    if (!check_call_aliasing(e->loc, call_acc)) return ei;
    ei.type_id = ct.fn_ptr_ret;
    ei.is_fn_ptr_call = true;
    ei.target_elem_tid = eff_ctid;
    return record_expr(e, ei);
  }

  // Case 1: Runtime callable interface (`runtime fn(...)`, `runtime mut fn(...)`, `unique/shared runtime fn(...)`)
  if (ct.kind == sem_type_kind::runtime_iface_t) {
    const auto &ifc = res_.ifaces[ct.runtime_iface_idx];
    uint32_t found_mi = UINT32_MAX;
    for (uint32_t mi = 0; mi < ifc.methods.size(); ++mi) {
      if (ifc.methods[mi].name == "operator()") { found_mi = mi; break; }
    }
    if (found_mi == UINT32_MAX) {
      fail(e->loc, "interface '" + ifc.name + "' is not callable (missing operator())");
      return ei;
    }
    const auto m = ifc.methods[found_mi];
    if (cur_fn_is_pure_ && !m.is_pure) {
      fail(e->loc, "pure function cannot invoke non-pure runtime callable");
      return ei;
    }
    if (m.is_unsafe && unsafe_depth_ == 0) {
      fail(e->loc, "invoking unsafe runtime callable requires an 'unsafe' block or 'unsafe fn'");
      return ei;
    }
    if (m.receiver_mut) {
      if (ct.runtime_own == TA_OWN_BORROW || ct.runtime_own == TA_OWN_SHARED) {
        fail(e->loc, "cannot invoke mutating callable through immutable " + ct.name);
        return ei;
      }
      if (ct.runtime_own == TA_OWN_UNIQUE && !check_lvalue_mutable(callee_e)) return ei;
    }
    if (e->elems.size() != m.param_types.size()) {
      fail(e->loc, "wrong argument count invoking callable");
      return ei;
    }
    for (size_t i = 0; i < e->elems.size(); ++i) {
      uint32_t pt = m.param_types[i];
      bool pmut = (i < m.param_is_mut.size()) && m.param_is_mut[i];
      bool pcop = (i < m.param_is_copy.size()) && m.param_is_copy[i];
      bool pmov = (i < m.param_is_move.size()) && m.param_is_move[i];
      expr_info ai = check_expr(e->elems[i].get(), pt);
      if (!ok()) return ei;
      if (!types_assignable(ai.type_id, pt)) {
        fail(e->elems[i]->loc, "argument type mismatch invoking callable");
        return ei;
      }
      if (pmut && !pcop && !check_lvalue_mutable(e->elems[i].get())) return ei;
      bool by_ptr = iface_param_passed_by_ptr(pmut, pcop, pmov, res_.types[pt]);
      if (!by_ptr) {
        if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
      }
      ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
      ei.runtime_arg_is_mut.push_back(by_ptr);
    }
    ei.type_id = m.ret_type;
    ei.is_method_call = true;
    ei.is_runtime_method = true;
    ei.is_functor_call = true;
    ei.runtime_iface_idx = ct.runtime_iface_idx;
    ei.field_index = found_mi;
    return record_expr(e, ei);
  }

  // Case 2: Smart pointer to callable class (`unique F` / `shared F`)
  bool is_smart = (ct.kind == sem_type_kind::unique_t || ct.kind == sem_type_kind::shared_t);
  uint32_t target_tid = is_smart ? ct.elem_type_id : eff_ctid;
  const auto &tt = res_.types[target_tid];
  if (tt.kind != sem_type_kind::class_t) {
    fail(e->loc, "expression of type '" + ct.name + "' is not callable");
    return ei;
  }
  auto mit = methods_.find(tt.name + "::operator()");
  if (mit == methods_.end()) {
    fail(e->loc, "class '" + tt.name + "' is not callable (missing fn operator())");
    return ei;
  }
  res_.functions[mit->second].is_used = true;
  const sem_fn sm = res_.functions[mit->second];
  if (cur_fn_is_pure_ && !sm.is_pure) {
    fail(e->loc, "pure function cannot invoke non-pure callable '" + tt.name + "'");
    return ei;
  }
  if (sm.is_unsafe && unsafe_depth_ == 0) {
    fail(e->loc, "invoking unsafe callable '" + tt.name + "' requires an 'unsafe' block or 'unsafe fn'");
    return ei;
  }
  if (sm.params.empty() || !sm.params[0].is_this) {
    fail(e->loc, "internal error: operator() missing receiver");
    return ei;
  }
  if (sm.params[0].is_mut) {
    if (ct.kind == sem_type_kind::shared_t) {
      fail(e->loc, "cannot invoke mutating operator() through immutable " + ct.name);
      return ei;
    }
    if (!check_lvalue_mutable(callee_e)) return ei;
  }
  if (e->elems.size() != sm.params.size() - 1) {
    fail(e->loc, "wrong argument count invoking '" + tt.name + "::operator()'");
    return ei;
  }
  for (size_t i = 0; i < e->elems.size(); ++i) {
    uint32_t pt = sm.params[i + 1].type_id;
    expr_info ai = check_expr(e->elems[i].get(), pt);
    if (!ok()) return ei;
    if (!types_assignable(ai.type_id, pt)) {
      fail(e->elems[i]->loc, "argument type mismatch invoking callable");
      return ei;
    }
    if (sm.params[i + 1].is_mut && !sm.params[i + 1].is_copy && !check_lvalue_mutable(e->elems[i].get())) return ei;
    bool by_ptr = param_passed_by_ptr(sm.params[i + 1], res_.types[pt], sm.is_copy);
    if (!by_ptr) {
      if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
    }
    ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
    ei.runtime_arg_is_mut.push_back(by_ptr);
  }
  ei.type_id = sm.ret_type_id;
  if (!is_smart && tt.is_fn_functor) {
    // Zero-overhead direct call to the underlying free function -> 100% LLVM inlining!
    ei.is_direct_fn_call = true;
    ei.is_method_call = false;
    ei.resolved_symbol = tt.fn_functor_symbol;
  } else {
    ei.is_method_call = true;
    ei.is_functor_call = true;
    ei.is_smart_deref = is_smart;
    ei.target_elem_tid = target_tid;
    ei.resolved_symbol = sm.elf_symbol;
  }
  return record_expr(e, ei);
}


// `out_scope` is where the variable's storage lives: for a narrowing alias (`if v is T`), the
// scope of the variable it narrows.
var_binding *analyzer::lookup_var_with_scope(const std::string &name, uint32_t &out_scope) {
  for (size_t i = scopes_.size(); i > 0; --i) {
    auto it = scopes_[i - 1].find(name);
    if (it == scopes_[i - 1].end()) continue;
    out_scope = static_cast<uint32_t>(i - 1);
    const var_binding *cur = &it->second;
    for (size_t j = i - 1; cur->is_narrow_alias && j > 0; --j) {
      auto ot = scopes_[j - 1].find(cur->narrow_origin_name);
      if (ot == scopes_[j - 1].end()) continue;
      out_scope = static_cast<uint32_t>(j - 1);
      cur = &ot->second;
    }
    return &it->second;
  }
  return nullptr;
}


std::string analyzer::op_method_name(token_kind op, bool is_unary) {
  if (is_unary) {
    if (op == token_kind::minus) return "operator_neg";
    if (op == token_kind::tilde) return "operator~";
    return "";
  }
  switch (op) {
    case token_kind::plus:     return "operator+";
    case token_kind::minus:    return "operator-";
    case token_kind::star:     return "operator*";
    case token_kind::slash:    return "operator/";
    case token_kind::percent:  return "operator%";
    case token_kind::eq_eq:    return "operator==";
    case token_kind::bang_eq:  return "operator!=";
    case token_kind::lt:       return "operator<";
    case token_kind::lt_eq:    return "operator<=";
    case token_kind::gt:       return "operator>";
    case token_kind::gt_eq:    return "operator>=";
    case token_kind::plus_eq:  return "operator+=";
    case token_kind::minus_eq: return "operator-=";
    case token_kind::star_eq:  return "operator*=";
    case token_kind::slash_eq:   return "operator/=";
    case token_kind::percent_eq: return "operator%=";
    case token_kind::pipe_eq:    return "operator|=";
    case token_kind::amp_eq:     return "operator&=";
    case token_kind::caret_eq:   return "operator^=";
    case token_kind::shl_eq:     return "operator<<=";
    case token_kind::shr_eq:     return "operator>>=";
    case token_kind::pipe:     return "operator|";
    case token_kind::amp:      return "operator&";
    case token_kind::caret:    return "operator^";
    case token_kind::shl:      return "operator<<";
    case token_kind::shr:      return "operator>>";
    default:                   return "";
  }
}


bool analyzer::is_addressable_lvalue(const expr *e) {
  if (!e) return false;
  if (e->kind == expr_kind::this_expr) return true;
  if (e->kind == expr_kind::ident) {
    if (lookup_var(e->text)) return true;
    if (!cur_owner_class_.empty()) {
      const auto &ct = res_.types[named_types_.at(cur_owner_class_)];
      for (const auto &f : ct.fields) {
        if (f.name == e->text) return true;
      }
    }
    if (global_functor_by_name_.count(e->text)) return true;
    if (module_const_by_name_.count(e->text)) {
      return res_.module_consts[module_const_by_name_.at(e->text)].is_array;
    }
    return false;
  }
  if (e->kind == expr_kind::field) {
    auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
    if (eit != res_.fn_expr_info[cur_fn_sym_].end() && eit->second.is_const_field) return false;
    return is_addressable_lvalue(e->lhs.get());
  }
  if (e->kind == expr_kind::index) {
    auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
    if (eit != res_.fn_expr_info[cur_fn_sym_].end()) {
      if (eit->second.is_op_overload) {
        return res_.types[eit->second.type_id].kind == sem_type_kind::ref_t;
      }
    }
    if (e->lhs) {
      auto lit = res_.fn_expr_info[cur_fn_sym_].find(e->lhs.get());
      if (lit != res_.fn_expr_info[cur_fn_sym_].end()) {
        uint32_t ltid = strip_ref(lit->second.type_id);
        if (res_.types[ltid].kind == sem_type_kind::view_t) return true;
      }
    }
    return is_addressable_lvalue(e->lhs.get());
  }
  if (e->kind == expr_kind::call) {
    auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
    if (eit != res_.fn_expr_info[cur_fn_sym_].end() &&
        res_.types[eit->second.type_id].kind == sem_type_kind::ref_t) {
      return true;
    }
    return false;
  }
  return false;
}


bool analyzer::expr_uses_var(const expr *e, const std::string &vname) {
  if (!e) return false;
  if (e->kind == expr_kind::ident && e->text == vname) return true;
  if (e->lhs && expr_uses_var(e->lhs.get(), vname)) return true;
  if (e->rhs && expr_uses_var(e->rhs.get(), vname)) return true;
  if (e->else_expr && expr_uses_var(e->else_expr.get(), vname)) return true;
  for (const auto &el : e->elems) {
    if (expr_uses_var(el.get(), vname)) return true;
  }
  for (const auto &os : e->or_body) {
    if (stmt_uses_var(os.get(), vname)) return true;
  }
  if (e->lambda_fn) {
    for (const auto &cap : e->lambda_fn->captures) {
      if (cap.name == vname) return true;
      if (cap.init && expr_uses_var(cap.init.get(), vname)) return true;
    }
    for (const auto &bs : e->lambda_fn->body) {
      if (stmt_uses_var(bs.get(), vname)) return true;
    }
  }
  return false;
}


bool analyzer::stmt_uses_var(const stmt *s, const std::string &vname) {
  if (!s) return false;
  if (s->init_stmt && stmt_uses_var(s->init_stmt.get(), vname)) return true;
  if (s->step_stmt && stmt_uses_var(s->step_stmt.get(), vname)) return true;
  if (s->expr1 && expr_uses_var(s->expr1.get(), vname)) return true;
  if (s->expr2 && expr_uses_var(s->expr2.get(), vname)) return true;
  for (const auto &bs : s->body) {
    if (stmt_uses_var(bs.get(), vname)) return true;
  }
  for (const auto &es : s->else_body) {
    if (stmt_uses_var(es.get(), vname)) return true;
  }
  for (const auto &arm : s->match_arms) {
    if (arm.value_expr && expr_uses_var(arm.value_expr.get(), vname)) return true;
    for (const auto &bs : arm.body) {
      if (stmt_uses_var(bs.get(), vname)) return true;
    }
  }
  if (s->local_fn_decl) {
    for (const auto &cap : s->local_fn_decl->captures) {
      if (cap.name == vname) return true;
      if (cap.init && expr_uses_var(cap.init.get(), vname)) return true;
    }
    for (const auto &bs : s->local_fn_decl->body) {
      if (stmt_uses_var(bs.get(), vname)) return true;
    }
  }
  return false;
}


std::string analyzer::alloc_bound_of(const std::string &name) const {
  for (size_t si = scopes_.size(); si > 0; --si) {
    auto it = scopes_[si - 1].find(name);
    if (it == scopes_[si - 1].end()) continue;
    if (!it->second.alloc_bound_to.empty()) return it->second.alloc_bound_to;
    if (!it->second.is_narrow_alias) break; // narrowing aliases share their origin's storage
  }
  return {};
}


bool analyzer::check_not_alloc_bound(const std::string &name, source_loc loc, const char *what) {
  std::string a = alloc_bound_of(name);
  if (a.empty()) return true;
  fail(loc, std::string("cannot ") + what + " '" + name + "': it is allocated by local allocator '" + a +
            "' and must not outlive it");
  return false;
}


bool analyzer::bind_alloc_result(const expr *e, const std::string &alloc_root) {
  if (e == alloc_init_slot_ && e) {
    if (!alloc_slot_is_return_) {
      alloc_init_bound_ = alloc_root;
      return true;
    }
    const var_binding *avb = alloc_root == "this" ? nullptr : lookup_var(alloc_root);
    if (alloc_root == "this" || (avb && avb->is_param)) return true; // the caller owns the allocator
    return fail_flow(flow_check::borrow_escape, e->loc,
                     "cannot return a value allocated by local allocator '" + alloc_root +
                         "': it would outlive the allocator");
  }
  fail(e->loc, "value allocated by local allocator '" + alloc_root +
               "' must directly initialize a local variable or be returned: it cannot outlive the allocator");
  return false;
}


bool analyzer::check_alloc_not_in_use(const std::string &name, source_loc loc, const char *what) {
  for (const auto &sc : scopes_) {
    for (const auto &[vname, vb] : sc) {
      if (vb.alloc_bound_to == name && !vb.is_moved) {
        return fail_flow(flow_check::borrow_conflict, loc,
                         std::string("cannot ") + what + " allocator '" + name + "' while '" + vname +
                             "' allocated from it is alive");
      }
    }
  }
  return true;
}


std::string analyzer::call_result_alloc(const std::vector<call_effect_arg> &args, uint32_t result_tid) {
  if (result_tid == UINT32_MAX || !res_.types[result_tid].needs_drop) return {};
  for (const auto &ca : args) {
    if (!ca.arg || !ca.writable) continue;
    const auto &pt = res_.types[strip_ref(ca.param_tid)];
    if (pt.kind != sem_type_kind::class_t || !methods_.count(pt.name + "::allocate") ||
        !methods_.count(pt.name + "::free")) {
      continue;
    }
    std::string rv, rf;
    if (!extract_direct_lvalue_path(ca.arg, rv, rf)) {
      if (ca.arg->kind != expr_kind::ident) continue;
      rv = ca.arg->text; // a `ref mut` to an allocator
    }
    if (rv == "this" || lookup_var(rv)) return rv;
  }
  return {};
}


bool analyzer::check_move_vs_pending_defers(const std::string &vname, source_loc loc) {
  for (const stmt *ds : active_defers_) {
    if (stmt_uses_var(ds, vname)) {
      if (!fail_flow(flow_check::moved, loc,
                     "cannot move '" + vname + "': a pending defer/errdefer uses it and would run after the move")) {
        return false;
      }
    }
  }
  return true;
}


bool analyzer::is_var_used_later(const std::string &vname, uint32_t decl_scope) const {
  for (const stmt *ds : active_defers_) {
    if (stmt_uses_var(ds, vname)) return true;
  }
  for (size_t fi = remaining_stmts_stack_.size(); fi > 0; --fi) {
    const auto &fr = remaining_stmts_stack_[fi - 1];
    if (!fr.stmts) continue;
    for (size_t i = fr.next_idx; i < fr.stmts->size(); ++i) {
      if (stmt_uses_var((*fr.stmts)[i].get(), vname)) return true;
    }
    // If inside a loop and the borrow was declared outside the loop, earlier statements
    // in the loop body (and the loop condition) execute again on the next iteration!
    if (fr.is_loop_body && decl_scope < fr.loop_scope_depth) {
      if (fr.loop_cond && expr_uses_var(fr.loop_cond, vname)) return true;
      for (size_t i = 0; i < fr.next_idx && i < fr.stmts->size(); ++i) {
        if (stmt_uses_var((*fr.stmts)[i].get(), vname)) return true;
      }
    }
  }
  return false;
}


bool analyzer::borrows_overlap(const std::string &v1, const std::string &f1,
                            const std::string &v2, const std::string &f2) {
  if (v1 != v2) return false;
  if (f1.empty() || f2.empty()) return true;
  return f1 == f2;
}


bool analyzer::extract_direct_lvalue_path(const expr *e, std::string &out_root, std::string &out_field) {
  if (!e) return false;
  if (e->kind == expr_kind::ident) {
    auto *vb = lookup_var(e->text);
    if (!vb) return false;
    // Accessing through a `ref` variable accesses the referenced target via that ref, not a direct var alias.
    if (res_.types[vb->type_id].kind == sem_type_kind::ref_t) return false;
    out_root = e->text;
    out_field.clear();
    return true;
  }
  if (e->kind == expr_kind::this_expr) {
    out_root = "this";
    out_field.clear();
    return true;
  }
  if (e->kind == expr_kind::field && e->lhs) {
    if (e->lhs->kind == expr_kind::ident) {
      auto *vb = lookup_var(e->lhs->text);
      if (!vb) return false;
      const auto &bt = res_.types[vb->type_id];
      if (bt.kind == sem_type_kind::ref_t) return false;
      if (bt.kind == sem_type_kind::class_t || bt.kind == sem_type_kind::tuple_t) {
        out_root = e->lhs->text;
        out_field = e->text;
        return true;
      }
    }
    if (e->lhs->kind == expr_kind::this_expr) {
      out_root = "this";
      out_field = e->text;
      return true;
    }
    return extract_direct_lvalue_path(e->lhs.get(), out_root, out_field);
  }
  if (e->kind == expr_kind::index && e->lhs) {
    return extract_direct_lvalue_path(e->lhs.get(), out_root, out_field);
  }
  return false;
}


uint32_t analyzer::aggregate_elem_type(const expr *e, size_t i) {
  auto &einfo = res_.fn_expr_info[cur_fn_sym_];
  auto it = einfo.find(e);
  if (it == einfo.end()) return UINT32_MAX;
  const auto &ei = it->second;
  if (ei.is_ctor_call) {
    if (ei.ctor_class_tid >= res_.types.size()) return UINT32_MAX;
    for (const auto &ci : res_.types[ei.ctor_class_tid].ctors) {
      if (ci.elf_symbol == ei.resolved_symbol && i < ci.param_types.size()) return ci.param_types[i];
    }
    return UINT32_MAX;
  }
  if (ei.type_id >= res_.types.size()) return UINT32_MAX;
  const auto &t = res_.types[ei.type_id];
  if (!ei.field_arg_indices.empty() && t.kind == sem_type_kind::class_t) {
    for (size_t fi = 0; fi < ei.field_arg_indices.size() && fi < t.fields.size(); ++fi) {
      if (ei.field_arg_indices[fi] == i) return t.fields[fi].type_id;
    }
    return UINT32_MAX;
  }
  if (t.kind == sem_type_kind::array_t) return t.elem_type_id;
  if (t.kind == sem_type_kind::tuple_t && e->elem_names.empty() && i < t.fields.size()) return t.fields[i].type_id;
  return UINT32_MAX;
}


std::vector<borrow_origin> analyzer::extract_expr_borrows(const expr *e, bool as_mut) {
  std::vector<borrow_origin> out;
  if (!e) return out;
  if (e->kind == expr_kind::ident) {
    uint32_t sc = 0;
    var_binding *vb = lookup_var_with_scope(e->text, sc);
    if (!vb) {
      // Unqualified field of `this` (also a lambda capture): borrowed through the receiver.
      if (!cur_owner_class_.empty() && has_this_field(e->text)) {
        out.push_back({"this", e->text, 0, true, as_mut, {}, false, {}});
      }
      return out;
    }
    if (res_.types[vb->type_id].contains_ref) {
      // A copy of a reference or a view reborrows through it; a copy of an object holding
      // them only shares what it holds.
      const auto k = res_.types[vb->type_id].kind;
      const bool reborrow = k == sem_type_kind::ref_t || k == sem_type_kind::view_t;
      for (auto bo : vb->borrows) {
        if (!as_mut) bo.is_mut = false;
        bo.inherited = true;
        bo.reborrow_src = reborrow ? e->text : "";
        if (reborrow) bo.via.push_back(e->text);
        out.push_back(std::move(bo));
      }
      return out;
    }
    out.push_back({e->text, "", sc, vb->is_param, as_mut, {}, false, {}});
    return out;
  }
  if (e->kind == expr_kind::this_expr) {
    out.push_back({"this", "", 0, true, as_mut, {}, false, {}});
    return out;
  }
  if (e->kind == expr_kind::field && e->lhs) {
    if (e->lhs->kind == expr_kind::ident) {
      uint32_t sc = 0;
      var_binding *vb = lookup_var_with_scope(e->lhs->text, sc);
      if (vb) {
        const auto &bt = res_.types[vb->type_id];
        if (bt.kind == sem_type_kind::ref_t) {
          return extract_expr_borrows(e->lhs.get(), as_mut);
        }
        if (bt.kind == sem_type_kind::class_t || bt.kind == sem_type_kind::tuple_t) {
          out.push_back({e->lhs->text, e->text, sc, vb->is_param, as_mut, {}, false, {}});
          return out;
        }
      }
    }
    if (e->lhs->kind == expr_kind::this_expr) {
      out.push_back({"this", e->text, 0, true, as_mut, {}, false, {}});
      return out;
    }
    return extract_expr_borrows(e->lhs.get(), as_mut);
  }
  if (e->kind == expr_kind::index && e->lhs) {
    return extract_expr_borrows(e->lhs.get(), as_mut);
  }
  if (e->kind == expr_kind::call) {
    auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
    if (eit != res_.fn_expr_info[cur_fn_sym_].end()) {
      const auto &ei = eit->second;
      if (ei.builtin == expr_builtin_op::unsafe_view ||
          ei.builtin == expr_builtin_op::unsafe_view_mut) {
        return out; // raw pointer unsafe_view has no tracked local borrow origin
      }
      if (ei.builtin == expr_builtin_op::view_as_op ||
          ei.builtin == expr_builtin_op::view_as_mut_op) {
        if (e->elems.size() >= 2) {
          return extract_expr_borrows(e->elems[1].get(), as_mut);
        }
      }
      if (ei.builtin == expr_builtin_op::view_from_agg ||
          ei.builtin == expr_builtin_op::view_to_ro ||
          ei.builtin == expr_builtin_op::view_slice ||
          ei.builtin == expr_builtin_op::seq_get) {
        if (e->lhs && e->lhs->kind == expr_kind::field) {
          return extract_expr_borrows(e->lhs->lhs.get(), as_mut);
        }
      }
      if (ei.is_method_call && e->lhs && e->lhs->kind == expr_kind::field) {
        bool ret_mut = as_mut;
        const auto &rt = res_.types[ei.type_id];
        if (rt.kind == sem_type_kind::ref_t) ret_mut = rt.is_mut_ref;
        else if (rt.kind == sem_type_kind::view_t) ret_mut = rt.is_mut_view;
        return extract_expr_borrows(e->lhs->lhs.get(), ret_mut);
      }
      // Free function call returning a borrow: conservatively union origins of ref/borrow/ptr args
      for (size_t i = 0; i < e->elems.size(); ++i) {
        auto a_it = res_.fn_expr_info[cur_fn_sym_].find(e->elems[i].get());
        bool arg_has_ref = (a_it != res_.fn_expr_info[cur_fn_sym_].end() &&
                            res_.types[a_it->second.type_id].contains_ref);
        bool arg_by_ptr = false;
        for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
          if (ei.runtime_arg_indices[k] == i && k < ei.runtime_arg_is_mut.size() &&
              ei.runtime_arg_is_mut[k]) {
            arg_by_ptr = true;
          }
        }
        if (arg_has_ref || arg_by_ptr) {
          // A reference or view argument is borrowed as its parameter is.
          bool arg_mut = as_mut;
          auto cp = call_param_tids_.find(e);
          if (cp != call_param_tids_.end() && cp->second.count(i)) {
            const auto &pt = res_.types[cp->second.at(i)];
            if (pt.kind == sem_type_kind::ref_t) arg_mut = pt.is_mut_ref;
            else if (pt.kind == sem_type_kind::view_t) arg_mut = pt.is_mut_view;
          }
          auto sub = extract_expr_borrows(e->elems[i].get(), arg_mut);
          out.insert(out.end(), sub.begin(), sub.end());
        }
      }
    }
    return out;
  }
  if (e->kind == expr_kind::lambda) {
    auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
    if (eit != res_.fn_expr_info[cur_fn_sym_].end()) {
      uint32_t ctid = eit->second.type_id;
      for (const auto &cap : eit->second.lambda_caps) {
        if (!cap.is_ref && !cap.outer_var.empty() && cap.field_idx < res_.types[ctid].fields.size()) {
          // A value captured by copy or move brings what it borrows.
          const auto &ft = res_.types[res_.types[ctid].fields[cap.field_idx].type_id];
          if (ft.contains_ref) {
            expr v;
            v.kind = expr_kind::ident;
            v.loc = e->loc;
            v.text = cap.outer_var;
            const bool vmut = (ft.kind == sem_type_kind::ref_t && ft.is_mut_ref) ||
                              (ft.kind == sem_type_kind::view_t && ft.is_mut_view) || ft.kind == sem_type_kind::class_t;
            auto sub = extract_expr_borrows(&v, vmut);
            out.insert(out.end(), sub.begin(), sub.end());
          }
          continue;
        }
        if (cap.is_ref && !cap.outer_var.empty()) {
          uint32_t sc = 0;
          var_binding *ovb = lookup_var_with_scope(cap.outer_var, sc);
          if (ovb) {
            bool cmut = res_.types[ctid].fields[cap.field_idx].is_mut;
            out.push_back({cap.outer_var, "", sc, ovb->is_param, cmut, {}, false, {}});
          }
        }
      }
    }
    return out;
  }
  if (e->kind == expr_kind::tuple_lit || e->kind == expr_kind::type_ctor) {
    for (size_t i = 0; i < e->elems.size(); ++i) {
      // Where the element is stored: a value of a type without references borrows nothing, and
      // a reference or view is as mutable as its field.
      bool el_mut = as_mut;
      const uint32_t dt = aggregate_elem_type(e, i);
      if (dt != UINT32_MAX) {
        const auto &d = res_.types[dt];
        if (!d.contains_ref && d.kind != sem_type_kind::ref_t) continue;
        if (d.kind == sem_type_kind::ref_t) el_mut = d.is_mut_ref;
        else if (d.kind == sem_type_kind::view_t) el_mut = d.is_mut_view;
        else if (d.kind == sem_type_kind::runtime_iface_t) el_mut = d.runtime_own == TA_OWN_MUT_BORROW;
        else el_mut = true; // an object: what it holds, as it holds it
      }
      auto sub = extract_expr_borrows(e->elems[i].get(), el_mut);
      out.insert(out.end(), sub.begin(), sub.end());
    }
    return out;
  }
  if (e->kind == expr_kind::or_else) {
    auto s1 = extract_expr_borrows(e->lhs.get(), as_mut);
    auto s2 = extract_expr_borrows(e->rhs.get(), as_mut);
    out.insert(out.end(), s1.begin(), s1.end());
    out.insert(out.end(), s2.begin(), s2.end());
    auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
    if (eit != res_.fn_expr_info[cur_fn_sym_].end() && eit->second.or_block_yield_expr) {
      auto s3 = extract_expr_borrows(eit->second.or_block_yield_expr, as_mut);
      out.insert(out.end(), s3.begin(), s3.end());
    }
    return out;
  }
  if (e->kind == expr_kind::ternary) {
    auto s1 = extract_expr_borrows(e->rhs.get(), as_mut);
    auto s2 = extract_expr_borrows(e->else_expr.get(), as_mut);
    out.insert(out.end(), s1.begin(), s1.end());
    out.insert(out.end(), s2.begin(), s2.end());
    return out;
  }
  return out;
}


bool analyzer::check_borrow_conflict(source_loc loc, const std::string &target_var,
                           const std::string &target_field, bool want_mut,
                           const std::string &ignore_var,
                           const std::string &ignore_var2,
                           const std::vector<std::string> *via, bool rebinds) {
  for (size_t si = 0; si < scopes_.size(); ++si) {
    for (const auto &[bname, vb] : scopes_[si]) {
      if (bname == ignore_var || (!ignore_var2.empty() && bname == ignore_var2) || vb.borrows.empty()) continue;
      // Skip checking a variable against its own parameter self-origin
      if (bname == target_var) continue;
      if (via && std::find(via->begin(), via->end(), bname) != via->end()) continue;
      // A holder with a destructor uses its borrows when its scope ends (unless moved out on
      // every path).
      const bool dropped_later = res_.types[vb.type_id].needs_drop && !vb.is_narrow_alias &&
                                 (!vb.is_moved || vb.maybe_moved);
      if (vb.is_moved && !dropped_later) continue;
      if (!vb.is_pinned_borrow && !dropped_later && !is_var_used_later(bname, static_cast<uint32_t>(si))) continue;
      for (const auto &bo : vb.borrows) {
        // A copy of `target_var` (or of a copy of it) reborrows what it holds.
        const bool through = !rebinds && std::find(bo.via.begin(), bo.via.end(), target_var) != bo.via.end();
        if (!through && !borrows_overlap(bo.root_var, bo.field_name, target_var, target_field)) continue;
        std::string holder = vb.is_pinned_borrow ? "for loop iterator" : ("'" + bname + "'");
        if (want_mut) {
          if (fail_flow(flow_check::borrow_conflict, loc,
                        "cannot mutably access '" + target_var + (target_field.empty() ? "" : ("." + target_field)) +
                            "' while borrowed by " + holder)) {
            return true;
          }
          return false;
        }
        if (bo.is_mut) {
          if (fail_flow(flow_check::borrow_conflict, loc,
                        "cannot read '" + target_var + (target_field.empty() ? "" : ("." + target_field)) +
                            "' while mutably borrowed by " + holder)) {
            return true;
          }
          return false;
        }
      }
    }
  }
  return true;
}


bool analyzer::check_new_borrows(source_loc loc, const std::vector<borrow_origin> &bs, const std::string &ignore_var) {
  for (const auto &bo : bs) {
    if (!bo.reborrow_src.empty() &&
        !check_borrow_conflict(loc, bo.reborrow_src, "", bo.is_mut, ignore_var, "", &bo.via)) {
      return false;
    }
    if (bo.inherited) continue;
    if (!check_borrow_conflict(loc, bo.root_var, bo.field_name, bo.is_mut, ignore_var, "", &bo.via)) return false;
  }
  return true;
}


bool analyzer::check_ref_var_use(const expr *e, bool want_mut) {
  if (!e || e->kind != expr_kind::ident) return true;
  var_binding *vb = lookup_var(e->text);
  if (!vb || res_.types[vb->type_id].kind != sem_type_kind::ref_t) return true;
  return check_borrow_conflict(e->loc, e->text, "", want_mut);
}


bool analyzer::check_call_aliasing(source_loc loc, const std::vector<call_borrow_access> &acc) {
  for (size_t i = 0; i < acc.size(); ++i) {
    for (size_t j = i + 1; j < acc.size(); ++j) {
      if (!acc[i].is_mut && !acc[j].is_mut) continue;
      if (borrows_overlap(acc[i].root_var, acc[i].field_name, acc[j].root_var, acc[j].field_name)) {
        return fail_flow(flow_check::borrow_conflict, loc,
                         "conflicting mutable borrow of '" + acc[i].root_var +
                             (acc[i].field_name.empty() ? "" : ("." + acc[i].field_name)) + "' in the same call");
      }
    }
  }
  return true;
}


bool analyzer::check_borrow_store(source_loc loc, const expr *dst, uint32_t dst_decl_tid,
                                  std::vector<borrow_origin> rhs, bool replace) {
  if (rhs.empty() && !replace) return true;
  // A static (module-level or function-local `static`) outlives every local and parameter.
  const expr *lroot = dst;
  while (lroot && (lroot->kind == expr_kind::field || lroot->kind == expr_kind::index) && lroot->lhs) {
    lroot = lroot->lhs.get();
  }
  if (lroot && lroot->kind == expr_kind::ident && !lookup_var(lroot->text)) {
    // Unqualified field of `this` in a method: only parameters outlive the call.
    const bool this_field = !cur_owner_class_.empty() && has_this_field(lroot->text);
    bool ref_capture = false;
    if (this_field) {
      for (const auto &f : res_.types[named_types_.at(cur_owner_class_)].fields) {
        if (f.name == lroot->text) ref_capture = f.is_ref_capture;
      }
    }
    if (ref_capture && !rhs.empty()) {
      // `[&v]` writes the enclosing function's variable, whose lifetime the lambda cannot see.
      const auto &bo = rhs.front();
      const std::string what = (bo.root_var == "this" && !bo.field_name.empty()) ? bo.field_name : bo.root_var;
      return fail_flow(flow_check::borrow_escape, loc,
                       "cannot store a borrow of '" + what + "' into by-reference capture '" + lroot->text + "'");
    }
    for (const auto &bo : rhs) {
      if (this_field && bo.is_param) continue;
      return fail_flow(flow_check::borrow_escape, loc,
                       "borrowed value from '" + bo.root_var + "' does not live long enough for " +
                           (this_field ? "field '" : "static '") + lroot->text + "'");
    }
    return true;
  }

  if (dst->kind == expr_kind::ident && res_.types[dst_decl_tid].kind != sem_type_kind::ref_t) {
    uint32_t dst_scope = 0;
    var_binding *dst_vb = lookup_var_with_scope(dst->text, dst_scope);
    if (!dst_vb) return true;
    for (const auto &bo : rhs) {
      if (bo.root_var == dst->text) continue; // a value cannot outlive itself
      if ((dst_vb->is_param && !bo.is_param) || (!bo.is_param && bo.root_scope > dst_scope)) {
        if (!fail_flow(flow_check::borrow_escape, loc,
                       "borrowed value from '" + bo.root_var + "' does not live long enough for outer variable '" +
                           dst->text + "'")) {
          return false;
        }
        continue;
      }
      if (!check_new_borrows(loc, {bo}, dst->text)) return false;
    }
    if (replace) {
      dst_vb->borrows = std::move(rhs);
    } else {
      for (auto &bo : rhs) {
        if (bo.root_var != dst->text) dst_vb->borrows.push_back(std::move(bo));
      }
    }
    return true;
  }

  // Through `ref mut`, a struct field (`outer.v = ...`), or an array/view element (`arr[0] = ...`)
  auto lhs_origins = extract_expr_borrows(dst, true);
  bool dst_is_param = false;
  uint32_t min_dst_scope = UINT32_MAX;
  std::string dst_desc = "target";
  for (const auto &lo : lhs_origins) {
    if (lo.is_param) {
      dst_is_param = true;
      min_dst_scope = 0;
      dst_desc = lo.root_var;
    } else if (lo.root_scope < min_dst_scope) {
      min_dst_scope = lo.root_scope;
      dst_desc = lo.root_var;
    }
  }
  if (min_dst_scope == UINT32_MAX) return true;
  for (const auto &bo : rhs) {
    if ((dst_is_param && !bo.is_param) || (!bo.is_param && bo.root_scope > min_dst_scope)) {
      if (!fail_flow(flow_check::borrow_escape, loc,
                     "borrowed value from '" + bo.root_var + "' does not live long enough for '" + dst_desc + "'")) {
        return false;
      }
      continue;
    }
    if (!check_new_borrows(loc, {bo}, dst_desc)) return false;
  }
  // Propagate borrows onto the owning outer aggregate if it's a direct local variable
  std::string root_v, root_f;
  if (extract_direct_lvalue_path(dst, root_v, root_f)) {
    if (auto *rvb = lookup_var(root_v)) {
      rvb->borrows.insert(rvb->borrows.end(), rhs.begin(), rhs.end());
    }
  }
  return true;
}


bool analyzer::check_call_borrow_effects(source_loc loc, const std::vector<call_effect_arg> &args,
                                         std::vector<call_borrow_access> &acc) {
  auto &einfo = res_.fn_expr_info[cur_fn_sym_];
  auto arg_tid = [&](const expr *a) -> uint32_t {
    auto it = einfo.find(a);
    return it == einfo.end() ? UINT32_MAX : it->second.type_id;
  };
  auto writes_view = [&](uint32_t pt) {
    const auto &t = res_.types[pt];
    return (t.kind == sem_type_kind::ref_t && t.is_mut_ref) || (t.kind == sem_type_kind::view_t && t.is_mut_view) ||
           (t.kind == sem_type_kind::runtime_iface_t && t.runtime_own == TA_OWN_MUT_BORROW);
  };

  // 1. Arguments that are not plain lvalues but carry borrows (`a.view_mut()`, `r`, ...) take part
  //    in the same-call aliasing check.
  for (const auto &ca : args) {
    if (!ca.arg) continue;
    uint32_t at = arg_tid(ca.arg);
    if (at == UINT32_MAX || !res_.types[at].contains_ref) continue;
    for (const auto &bo : extract_expr_borrows(ca.arg, writes_view(ca.param_tid))) {
      acc.push_back({bo.root_var, bo.field_name, bo.is_mut});
    }
  }
  if (!check_call_aliasing(loc, acc)) return false;

  // 2. Stores the callee can make: into a writable argument whose target holds references, from
  //    whatever the callee can reach through the other arguments.
  for (size_t i = 0; i < args.size(); ++i) {
    const auto &dst = args[i];
    if (!dst.arg || !dst.writable) continue;
    const auto &pt = res_.types[dst.param_tid];
    uint32_t target_tid = dst.param_tid;
    if (pt.kind == sem_type_kind::ref_t || pt.kind == sem_type_kind::view_t) target_tid = pt.elem_type_id;
    if (!res_.types[target_tid].contains_ref) continue;
    std::vector<borrow_origin> src;
    for (size_t j = 0; j < args.size(); ++j) {
      if (j == i || !args[j].arg) continue;
      const expr *a = args[j].arg;
      uint32_t at = arg_tid(a);
      const bool carries = at != UINT32_MAX && res_.types[at].contains_ref;
      const bool param_is_ref = res_.types[args[j].param_tid].kind == sem_type_kind::ref_t;
      if (carries) {
        auto sub = extract_expr_borrows(a, true); // as the argument holds them
        src.insert(src.end(), sub.begin(), sub.end());
      }
      if (args[j].by_ptr || param_is_ref) {
        std::string rv, rf;
        uint32_t sc = 0;
        if (extract_direct_lvalue_path(a, rv, rf)) {
          if (rv == "this") {
            src.push_back({"this", rf, 0, true, false, {}, false, {}});
          } else if (var_binding *vb = lookup_var_with_scope(rv, sc)) {
            src.push_back({rv, rf, sc, vb->is_param, false, {}, false, {}});
          }
        }
      }
    }
    uint32_t dst_decl = arg_tid(dst.arg);
    if (dst.arg->kind == expr_kind::ident) {
      if (var_binding *vb = lookup_var(dst.arg->text)) dst_decl = vb->type_id;
    }
    if (dst_decl == UINT32_MAX) continue;
    if (!check_borrow_store(dst.arg->loc, dst.arg, dst_decl, std::move(src), false)) return false;
  }
  return true;
}


std::vector<borrow_origin> analyzer::borrows_for(const expr *e, uint32_t target_tid, bool as_mut) {
  auto out = extract_expr_borrows(e, as_mut);
  if (res_.types[target_tid].kind != sem_type_kind::ref_t) return out;
  std::string rv, rf;
  if (!extract_direct_lvalue_path(e, rv, rf)) return out;
  if (rv == "this") {
    out.push_back({"this", rf, 0, true, as_mut, {}, false, {}});
    return out;
  }
  uint32_t sc = 0;
  const var_binding *vb = lookup_var_with_scope(rv, sc);
  if (!vb) return out;
  for (const auto &bo : out) {
    if (bo.root_var == rv && bo.field_name == rf) return out;
  }
  out.push_back({rv, rf, sc, vb->is_param, as_mut, {}, false, {}});
  return out;
}


bool analyzer::check_narrowed_mut_arg(const expr *arg, uint32_t param_tid) {
  if (!arg || arg->kind != expr_kind::ident) return true;
  const var_binding *vb = lookup_var(arg->text);
  if (!vb || !vb->is_narrow_alias) return true;
  uint32_t target = param_tid;
  if (res_.types[target].kind == sem_type_kind::ref_t) target = res_.types[target].elem_type_id;
  if (target == vb->type_id) return true;
  return fail_flow(flow_check::borrow_conflict, arg->loc,
                   "cannot pass '" + arg->text + "' (narrowed to " + res_.types[vb->type_id].name + ") as mutable " +
                       res_.types[target].name + ": the callee could change its alternative");
}


bool analyzer::check_lvalue_mutable(const expr *e) {
  if (e->kind == expr_kind::ident) {
    auto *vb = lookup_var(e->text);
    if (!vb) {
      if (!cur_owner_class_.empty()) {
        const auto &ct = res_.types[named_types_.at(cur_owner_class_)];
        for (const auto &f : ct.fields) {
          if (f.name == e->text) {
            if (f.is_ref_capture) {
              if (!f.is_mut) {
                fail(e->loc, "cannot mutate immutable ref-captured variable '" + e->text + "'");
                return false;
              }
              return true;
            }
            if (ct.is_lambda_class && !f.is_mut) {
              fail(e->loc, "cannot mutate immutable captured variable '" + e->text + "'");
              return false;
            }
            auto *tb = lookup_var("this");
            if (!tb || !tb->is_mut) {
              fail(e->loc, "cannot mutate field '" + e->text + "' through immutable 'this'");
              return false;
            }
            return true;
          }
        }
      }
      // Function-local or module-level `static` variable (e.g. `hits`, `foo::hits`, `counter`)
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
          if (cur_fn_is_pure_) {
            fail(e->loc, "pure function cannot mutate static variable '" + sv.source_name + "'");
            return false;
          }
          if (!sv.is_mut) {
            fail(e->loc, "cannot mutate immutable static variable '" + sv.source_name + "'");
            return false;
          }
          return true;
        }
      }
      auto gfit = global_functor_by_name_.find(e->text);
      if (gfit != global_functor_by_name_.end()) {
        if (!res_.global_functors[gfit->second].is_mut) {
          fail(e->loc, "cannot mutate immutable functor '" + e->text + "'");
          return false;
        }
        return true;
      }
      fail(e->loc, "unknown variable: " + e->text);
      return false;
    }
    if (vb->is_moved && !fail_flow(flow_check::moved, e->loc, "use of moved variable '" + e->text + "'")) return false;
    if (res_.types[vb->type_id].kind == sem_type_kind::ref_t) {
      if (!res_.types[vb->type_id].is_mut_ref) {
        fail(e->loc, "cannot mutate through immutable reference '" + e->text + "'");
        return false;
      }
      return true;
    }
    if (!vb->is_mut) {
      fail(e->loc, "cannot assign to immutable variable '" + e->text + "'");
      return false;
    }
    return true;
  }
  if (e->kind == expr_kind::this_expr) {
    auto *vb = lookup_var("this");
    if (!vb || !vb->is_mut) {
      fail(e->loc, "cannot mutate immutable 'this'");
      return false;
    }
    return true;
  }
  if (e->kind == expr_kind::field) {
    expr_info base_i = check_expr(e->lhs.get(), UINT32_MAX);
    if (!ok()) return false;
    const auto &bt = res_.types[base_i.type_id];
    if (bt.kind == sem_type_kind::ref_t) {
      if (!bt.is_mut_ref) {
        fail(e->loc, "cannot mutate field '" + e->text + "' through immutable " + bt.name);
        return false;
      }
      return true;
    }
    if (bt.kind == sem_type_kind::shared_t) {
      fail(e->loc, "cannot mutate field '" + e->text + "' through immutable " + bt.name);
      return false;
    }
    if (bt.kind == sem_type_kind::runtime_iface_t) {
      if (bt.runtime_own == TA_OWN_BORROW) {
        fail(e->loc, "cannot mutate field '" + e->text + "' through immutable " + bt.name +
                     "; use 'runtime mut ...'");
        return false;
      }
      if (bt.runtime_own == TA_OWN_SHARED) {
        fail(e->loc, "cannot mutate field '" + e->text + "' through immutable " + bt.name);
        return false;
      }
      if (bt.runtime_own == TA_OWN_MUT_BORROW) {
        return true;
      }
      // TA_OWN_UNIQUE: requires mutable binding (`u : mut unique runtime I`)
      return check_lvalue_mutable(e->lhs.get());
    }
    return check_lvalue_mutable(e->lhs.get());
  }
  if (e->kind == expr_kind::index) {
    expr_info li = check_expr(e->lhs.get(), UINT32_MAX);
    if (!ok()) return false;
    uint32_t eff_ltid = strip_ref(li.type_id);
    const auto &lt = res_.types[eff_ltid];
    if (lt.kind == sem_type_kind::class_t) {
      bool prev_mlc = in_mut_lvalue_ctx_;
      in_mut_lvalue_ctx_ = true;
      expr_info ii = check_expr(e, UINT32_MAX);
      in_mut_lvalue_ctx_ = prev_mlc;
      if (!ok()) return false;
      const auto &rt = res_.types[ii.type_id];
      if (rt.kind == sem_type_kind::ref_t && rt.is_mut_ref) return true;
      fail(e->loc, "cannot mutate element: operator[] returned non-mutable " + rt.name);
      return false;
    }
    if (lt.kind == sem_type_kind::view_t) {
      if (!lt.is_mut_view) {
        fail(e->loc, "cannot mutate element through immutable " + lt.name);
        return false;
      }
      return true;
    }
    return check_lvalue_mutable(e->lhs.get());
  }
  if (e->kind == expr_kind::call) {
    auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
    expr_info ci = (eit != res_.fn_expr_info[cur_fn_sym_].end()) ? eit->second : check_expr(e, UINT32_MAX);
    if (!ok()) return false;
    const auto &rt = res_.types[ci.type_id];
    if (rt.kind == sem_type_kind::ref_t && rt.is_mut_ref) return true;
    fail(e->loc, "cannot mutate through non-mutable call result of type " + rt.name);
    return false;
  }
  fail(e->loc, "expression is not assignable");
  return false;
}


} // namespace ta_comp
