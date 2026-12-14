// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"
#include "mir/mir.hpp"

#include <functional>

namespace ta_comp {

// A string const argument in a specialization key: its length and FNV-1a hash, so that the key
// (and the symbol made from it) stays short and plain whatever the bytes are.
std::string analyzer::const_str_key(const std::string &s) {
  uint64_t h = 1469598103934665603ULL;
  for (unsigned char ch : s) {
    h ^= ch;
    h *= 1099511628211ULL;
  }
  char buf[24];
  std::snprintf(buf, sizeof buf, "%016llx", static_cast<unsigned long long>(h));
  return std::to_string(s.size()) + "_" + buf;
}

bool analyzer::match_type_pattern(const type_expr *pat, uint32_t actual_tid,
                        std::unordered_map<std::string, uint32_t> &ct_types,
                        std::unordered_map<std::string, ct_const_val> &ct_consts,
                        source_loc loc) {
  if (!pat) return false;
  if (pat->kind == type_expr_kind::infer_type_param) {
    auto it = ct_types.find(pat->name);
    if (it != ct_types.end()) {
      if (it->second != actual_tid) {
        fail(loc, "conflicting inferred types for '" + pat->name + "': " +
                  res_.types[it->second].name + " vs " + res_.types[actual_tid].name);
        return false;
      }
      return true;
    }
    ct_types[pat->name] = actual_tid;
    return true;
  }
  const auto &at = res_.types[actual_tid];
  if (pat->kind == type_expr_kind::view && pat->args.size() == 1) {
    if (at.kind != sem_type_kind::view_t) return false;
    if (pat->is_mut && !at.is_mut_view) return false;
    return match_type_pattern(pat->args[0].get(), at.elem_type_id, ct_types, ct_consts, loc);
  }
  if (pat->kind == type_expr_kind::ref_t && pat->args.size() == 1) {
    if (at.kind == sem_type_kind::ref_t) {
      if (pat->is_mut && !at.is_mut_ref) return false;
      return match_type_pattern(pat->args[0].get(), at.elem_type_id, ct_types, ct_consts, loc);
    }
    return match_type_pattern(pat->args[0].get(), actual_tid, ct_types, ct_consts, loc);
  }
  if (pat->kind == type_expr_kind::array && pat->args.size() == 1 && pat->expr_args.size() == 1) {
    if (at.kind != sem_type_kind::array_t) return false;
    if (!match_type_pattern(pat->args[0].get(), at.elem_type_id, ct_types, ct_consts, loc)) return false;
    const expr *le = pat->expr_args[0].get();
    if (le && le->kind == expr_kind::infer_const_param) {
      uint32_t ctid = resolve_type(le->target_type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
      if (!ok()) return false;
      int64_t val = static_cast<int64_t>(at.array_len);
      auto cit = ct_consts.find(le->text);
      if (cit != ct_consts.end()) {
        if (cit->second.int_val != val) {
          fail(loc, "conflicting inferred constant for '" + le->text + "'");
          return false;
        }
        return true;
      }
      ct_consts[le->text] = {ctid, val, 0.0, val != 0, false, {}};
      return true;
    }
    int64_t exp_len = 0;
    if (!eval_static_int_expr(le, &ct_consts, exp_len)) return false;
    return static_cast<uint64_t>(exp_len) == at.array_len;
  }
  if (pat->kind == type_expr_kind::unique && pat->args.size() == 1) {
    if (at.kind != sem_type_kind::unique_t) return false;
    return match_type_pattern(pat->args[0].get(), at.elem_type_id, ct_types, ct_consts, loc);
  }
  if (pat->kind == type_expr_kind::shared && pat->args.size() == 1) {
    if (at.kind != sem_type_kind::shared_t) return false;
    return match_type_pattern(pat->args[0].get(), at.elem_type_id, ct_types, ct_consts, loc);
  }
  if (pat->kind == type_expr_kind::tuple) {
    if (at.kind != sem_type_kind::tuple_t || at.fields.size() != pat->args.size()) return false;
    for (size_t i = 0; i < pat->args.size(); ++i) {
      if (!match_type_pattern(pat->args[i].get(), at.fields[i].type_id, ct_types, ct_consts, loc)) return false;
    }
    return true;
  }
  if (pat->kind == type_expr_kind::variant) {
    if (at.kind != sem_type_kind::variant_t || at.variant_alts.size() != pat->args.size()) return false;
    for (size_t i = 0; i < pat->args.size(); ++i) {
      if (!match_type_pattern(pat->args[i].get(), at.variant_alts[i], ct_types, ct_consts, loc)) return false;
    }
    return true;
  }
  if (pat->kind == type_expr_kind::applied) {
    if (at.kind != sem_type_kind::class_t || at.tmpl_origin_name != pat->name) return false;
    if (pat->app_args.size() > at.tmpl_origin_is_const.size()) return false;
    for (size_t i = 0; i < pat->app_args.size(); ++i) {
      const auto &aa = pat->app_args[i];
      if (at.tmpl_origin_is_const[i]) {
        if (!aa.is_expr || !aa.expr_val) return false;
        if (aa.expr_val->kind == expr_kind::infer_const_param) {
          uint32_t ctid = resolve_type(aa.expr_val->target_type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
          if (!ok()) return false;
          int64_t val = at.tmpl_origin_consts[i];
          auto cit = ct_consts.find(aa.expr_val->text);
          if (cit != ct_consts.end()) {
            if (cit->second.int_val != val) return false;
          } else {
            ct_consts[aa.expr_val->text] = {ctid, val, 0.0, val != 0, false, {}};
          }
        } else {
          int64_t ev = 0;
          if (!eval_static_int_expr(aa.expr_val.get(), &ct_consts, ev)) return false;
          if (ev != at.tmpl_origin_consts[i]) return false;
        }
      } else {
        if (aa.is_expr || !aa.type) return false;
        if (!match_type_pattern(aa.type.get(), at.tmpl_origin_types[i], ct_types, ct_consts, loc)) return false;
      }
    }
    return true;
  }
  uint32_t exp_tid = resolve_type(pat, "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
  if (!ok()) return false;
  return types_assignable(actual_tid, exp_tid);
}


bool analyzer::register_method_with_ct(const fn_decl &f, const std::string &owner_class,
                             const std::unordered_map<std::string, uint32_t> &ct_types,
                             const std::unordered_map<std::string, ct_const_val> &ct_consts) {
  sem_fn sf;
  sf.owner_class = owner_class;
  sf.source_name = owner_class + "::" + f.name;
  sf.elf_symbol = make_fn_elf_sym(ast_.module_name, "", "", owner_class, f.name);
  if (!ensure_body(f)) return false;
  sf.body = (f.is_deleted || f.is_defaulted) ? nullptr : &f.body;
  sf.ct_types = ct_types;
  sf.ct_consts = ct_consts;
  sf.is_pure = f.is_pure;

  bool has_explicit_this = !f.params.empty() && f.params[0].is_this;
  if (!has_explicit_this) {
    sf.params.push_back({"this", named_types_.at(owner_class), !f.is_pure, false, false, true});
  }

  std::unordered_map<std::string, uint32_t> pmap;
  for (const auto &p : f.params) {
    uint32_t pt = resolve_type(p.type.get(), owner_class, &pmap, 0, nullptr, nullptr,
                               &ct_types, &ct_consts);
    if (!ok()) return false;
    sf.params.push_back({p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()});
    pmap[p.name] = pt;
  }
  sf.ret_type_id = resolve_type(f.ret_type.get(), owner_class, &pmap, 0, nullptr, nullptr,
                                &ct_types, &ct_consts);
  if (!ok()) return false;

  if (f.is_ctor || f.is_copy || f.is_move || f.is_swap) {
    return register_special_class_op(f, sf, owner_class);
  }
  if (!validate_pure_signature(sf, f.loc)) return false;

  if (f.is_dtor) {
    if (sf.params.size() != 1 || !sf.params[0].is_this || !sf.params[0].is_mut) {
      fail(f.loc, "dtor must take only optional 'this : mut self'");
      return false;
    }
    if (sf.ret_type_id != tid_unit_ && sf.ret_type_id != tid_err_) {
      fail(f.loc, "dtor return type must be omitted (void) or 'error'");
      return false;
    }
    auto &ct = res_.types[named_types_.at(owner_class)];
    if (!ct.dtor_symbol.empty() || ct.dtor_defaulted) {
      fail(f.loc, "duplicate dtor for class '" + owner_class + "'");
      return false;
    }
    if (f.is_defaulted) {
      ct.dtor_defaulted = true;
      return true;
    }
    ct.dtor_symbol = sf.elf_symbol;
    ct.dtor_returns_error = (sf.ret_type_id == tid_err_);
  }

  size_t idx = res_.functions.size();
  res_.functions.push_back(std::move(sf));
  methods_[res_.functions[idx].source_name] = idx;
  return true;
}


expr_info analyzer::check_expr_no_move(const expr *e) {
  auto saved_scopes = scopes_;
  expr_info ei = check_expr(e, UINT32_MAX);
  scopes_ = std::move(saved_scopes);
  return ei;
}


std::vector<size_t> analyzer::collect_class_methods(uint32_t tid) const {
  std::vector<size_t> out;
  const auto k = res_.types[tid].kind;
  if (k != sem_type_kind::class_t && k != sem_type_kind::enum_t && k != sem_type_kind::flags_t) return out;
  const std::string &cname = res_.types[tid].name;
  for (size_t i = 0; i < res_.functions.size(); ++i) {
    const auto &sf = res_.functions[i];
    if (sf.owner_class != cname) continue;
    if (sf.is_ctor || sf.is_copy || sf.is_move || sf.is_swap) continue;
    if (sf.source_name == cname + "::__dtor") continue;
    out.push_back(i);
  }
  return out;
}


std::vector<sem_param> analyzer::collect_non_this_params(size_t fn_idx) const {
  std::vector<sem_param> out;
  if (fn_idx >= res_.functions.size()) return out;
  for (const auto &p : res_.functions[fn_idx].params) {
    if (!p.is_this) out.push_back(p);
  }
  return out;
}


bool analyzer::eval_meta_expr(const expr *e, ct_meta_val &out) {
  if (!e) return false;
  auto cached = expr_meta_.find(e);
  if (cached != expr_meta_.end()) {
    out = cached->second;
    return true;
  }
  if (e->kind == expr_kind::ident) {
    auto it = cur_ct_metas_.find(e->text);
    if (it != cur_ct_metas_.end()) {
      out = it->second;
      return true;
    }
    return false;
  }
  if (e->kind == expr_kind::meta_expr && e->lhs) {
    const expr *target = e->lhs.get();
    if (target->kind == expr_kind::ident && target->text == "ta::build") {
      out = {ct_meta_kind::type_meta, build_type_id_, SIZE_MAX, 0, build_root_};
      expr_meta_[e] = out;
      return true;
    }
    if (is_type_expr_arg(target)) {
      uint32_t ttid = resolve_expr_as_type(target);
      if (!ok()) return false;
      out = {ct_meta_kind::type_meta, ttid, SIZE_MAX, 0, nullptr};
      expr_meta_[e] = out;
      return true;
    }
    if (target->kind == expr_kind::ident && !lookup_var(target->text)) {
      auto fit = fn_overloads_.find(target->text);
      if (fit != fn_overloads_.end() && !fit->second.empty()) {
        if (fit->second.size() > 1) {
          fail(e->loc, "meta on overloaded function '" + target->text + "' is ambiguous");
          return false;
        }
        out = {ct_meta_kind::fn_meta, 0, fit->second[0], 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
    }
    // Fallback: reflect the static type of a runtime expression `meta x`
    expr_info ti = check_expr_no_move(target);
    if (!ok()) return false;
    out = {ct_meta_kind::type_meta, ti.type_id, SIZE_MAX, 0, ti.tavl_val};
    expr_meta_[e] = out;
    return true;
  }
  if (e->kind == expr_kind::field) {
    ct_meta_val base{};
    if (!eval_meta_expr(e->lhs.get(), base)) return false;
    if (base.kind == ct_meta_kind::type_meta) {
      if (e->text == "fields") {
        out = {ct_meta_kind::field_list, base.target_tid, SIZE_MAX, 0, base.tavl_root};
        expr_meta_[e] = out;
        return true;
      }
      if (e->text == "methods") {
        out = {ct_meta_kind::method_list, base.target_tid, SIZE_MAX, 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
      if (e->text == "variants" && res_.types[base.target_tid].kind == sem_type_kind::flags_t) {
        // `flags(E)`: the variants of E
        out = {ct_meta_kind::variant_list, res_.types[base.target_tid].elem_type_id, SIZE_MAX, 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
      if (e->text == "variants" && res_.types[base.target_tid].kind == sem_type_kind::enum_t) {
        out = {ct_meta_kind::variant_list, base.target_tid, SIZE_MAX, 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
    } else if (base.kind == ct_meta_kind::fn_meta) {
      if (e->text == "params") {
        out = {ct_meta_kind::param_list, 0, base.fn_idx, 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
      if (e->text == "methods") {
        out = {ct_meta_kind::method_list, UINT32_MAX, base.fn_idx, 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
    } else if (base.kind == ct_meta_kind::method_meta) {
      if (e->text == "params") {
        out = {ct_meta_kind::param_list, 0, base.fn_idx, 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
    }
    return false;
  }
  if (e->kind == expr_kind::index) {
    ct_meta_val base{};
    if (!eval_meta_expr(e->lhs.get(), base)) return false;
    int64_t idx_val = 0;
    if (!eval_static_int_expr(e->rhs.get(), &cur_ct_consts_, idx_val)) {
      fail(e->rhs->loc, "meta sequence index must be a compile-time constant integer");
      return false;
    }
    if (base.kind == ct_meta_kind::field_list) {
      const auto &t = res_.types[base.target_tid];
      if (idx_val < 0 || static_cast<size_t>(idx_val) >= t.fields.size()) {
        fail(e->loc, "meta fields index out of bounds");
        return false;
      }
      out = {ct_meta_kind::field_meta, base.target_tid, SIZE_MAX, static_cast<uint32_t>(idx_val), base.tavl_root};
      expr_meta_[e] = out;
      return true;
    }
    if (base.kind == ct_meta_kind::method_list) {
      if (base.target_tid == UINT32_MAX) {
        if (idx_val != 0) { fail(e->loc, "meta methods index out of bounds"); return false; }
        out = {ct_meta_kind::method_meta, UINT32_MAX, base.fn_idx, 0, nullptr};
        expr_meta_[e] = out;
        return true;
      }
      auto meths = collect_class_methods(base.target_tid);
      if (idx_val < 0 || static_cast<size_t>(idx_val) >= meths.size()) {
        fail(e->loc, "meta methods index out of bounds");
        return false;
      }
      out = {ct_meta_kind::method_meta, base.target_tid, meths[static_cast<size_t>(idx_val)],
             static_cast<uint32_t>(idx_val), nullptr};
      expr_meta_[e] = out;
      return true;
    }
    if (base.kind == ct_meta_kind::param_list) {
      auto ps = collect_non_this_params(base.fn_idx);
      if (idx_val < 0 || static_cast<size_t>(idx_val) >= ps.size()) {
        fail(e->loc, "meta params index out of bounds");
        return false;
      }
      out = {ct_meta_kind::param_meta, 0, base.fn_idx, static_cast<uint32_t>(idx_val), nullptr};
      expr_meta_[e] = out;
      return true;
    }
    if (base.kind == ct_meta_kind::variant_list) {
      const auto &et = res_.types[base.target_tid];
      if (idx_val < 0 || static_cast<size_t>(idx_val) >= et.enum_variants.size()) {
        fail(e->loc, "meta variants index out of bounds");
        return false;
      }
      out = {ct_meta_kind::variant_meta, base.target_tid, SIZE_MAX, static_cast<uint32_t>(idx_val), nullptr};
      expr_meta_[e] = out;
      return true;
    }
  }
  return false;
}


bool analyzer::resolve_meta_type_expr(const expr *e, uint32_t &out_tid) {
  if (!e || e->kind != expr_kind::field) return false;
  ct_meta_val base{};
  if (!eval_meta_expr(e->lhs.get(), base)) return false;
  if (base.kind == ct_meta_kind::field_meta && e->text == "type") {
    out_tid = res_.types[base.target_tid].fields[base.member_idx].type_id;
    return true;
  }
  if (base.kind == ct_meta_kind::param_meta && e->text == "type") {
    auto ps = collect_non_this_params(base.fn_idx);
    out_tid = ps[base.member_idx].type_id;
    return true;
  }
  if ((base.kind == ct_meta_kind::fn_meta || base.kind == ct_meta_kind::method_meta) &&
      e->text == "ret_type") {
    out_tid = res_.functions[base.fn_idx].ret_type_id;
    return true;
  }
  if (base.kind == ct_meta_kind::type_meta && e->text == "underlying_type" &&
      (res_.types[base.target_tid].kind == sem_type_kind::enum_t ||
       res_.types[base.target_tid].kind == sem_type_kind::flags_t)) {
    out_tid = res_.types[base.target_tid].underlying_tid;
    return true;
  }
  return false;
}


bool analyzer::eval_meta_value_prop(const ct_meta_val &mv, const std::string &prop, source_loc loc, expr_info &ei) {
  auto ret_str = [&](const std::string &s) {
    ei.type_id = intern_view_type(tid_u8_, false);
    ei.is_const_str = true;
    ei.const_str = s;
    return true;
  };
  auto ret_usize = [&](uint64_t v) {
    ei.type_id = tid_usize_;
    ei.is_const_int = true;
    ei.const_int = static_cast<int64_t>(v);
    return true;
  };
  auto ret_bool = [&](bool b) {
    ei.type_id = tid_bool_;
    ei.is_const_bool = true;
    ei.const_bool = b;
    return true;
  };

  if (mv.kind == ct_meta_kind::type_meta) {
    const auto &t = res_.types[mv.target_tid];
    if (prop == "name") return ret_str(t.name);
    if (prop == "size") return ret_usize(t.size);
    if (prop == "align") return ret_usize(t.align);
    if (prop == "is_class") return ret_bool(t.kind == sem_type_kind::class_t);
    if (prop == "is_tuple") return ret_bool(t.kind == sem_type_kind::tuple_t);
    if (prop == "is_numeric") return ret_bool(is_numeric_type(t.kind));
    if (prop == "is_int") return ret_bool(is_int_type(t.kind));
    if (prop == "is_float") return ret_bool(is_float_type(t.kind));
    if (prop == "is_bool") return ret_bool(t.kind == sem_type_kind::bool_t);
    if (prop == "is_view") return ret_bool(t.kind == sem_type_kind::view_t);
    if (prop == "is_array") return ret_bool(t.kind == sem_type_kind::array_t);
    if (prop == "is_variant") return ret_bool(t.kind == sem_type_kind::variant_t);
    if (prop == "is_unique") return ret_bool(t.kind == sem_type_kind::unique_t);
    if (prop == "is_shared") return ret_bool(t.kind == sem_type_kind::shared_t);
    if (prop == "is_runtime_iface") return ret_bool(t.kind == sem_type_kind::runtime_iface_t);
    if (prop == "is_enum") return ret_bool(t.kind == sem_type_kind::enum_t);
    if (prop == "is_flags") return ret_bool((t.kind == sem_type_kind::enum_t && t.is_flags_enum) ||
                                            t.kind == sem_type_kind::flags_t);
    if (prop == "is_fn") return ret_bool(false);
    if (prop == "is_copyable") return ret_bool(!t.is_move_only);
    if (prop == "is_movable") return ret_bool(!t.move_deleted);
    if (prop == "is_swappable") return ret_bool(type_is_swappable(mv.target_tid));
    if (prop == "needs_drop") return ret_bool(t.needs_drop);
    if (prop == "drop_has_error") return ret_bool(t.drop_has_error);
    if (prop == "can_default_construct") return ret_bool(t.can_default_construct);
    fail(loc, "unknown meta type property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::fn_meta) {
    const auto &sf = res_.functions[mv.fn_idx];
    if (prop == "name") return ret_str(sf.source_name);
    if (prop == "is_fn") return ret_bool(true);
    if (prop == "is_class" || prop == "is_tuple" || prop == "is_numeric") return ret_bool(false);
    fail(loc, "unknown meta function property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::field_list) {
    if (prop == "len") return ret_usize(res_.types[mv.target_tid].fields.size());
    fail(loc, "unknown meta field list property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::method_list) {
    if (prop == "len") {
      size_t n = (mv.target_tid == UINT32_MAX) ? 1u : collect_class_methods(mv.target_tid).size();
      return ret_usize(n);
    }
    fail(loc, "unknown meta method list property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::param_list) {
    if (prop == "len") return ret_usize(collect_non_this_params(mv.fn_idx).size());
    fail(loc, "unknown meta param list property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::variant_list) {
    if (prop == "len") return ret_usize(res_.types[mv.target_tid].enum_variants.size());
    fail(loc, "unknown meta variant list property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::variant_meta) {
    const auto &et = res_.types[mv.target_tid];
    const auto &v = et.enum_variants[mv.member_idx];
    if (prop == "name") return ret_str(v.name);
    if (prop == "index") return ret_usize(mv.member_idx);
    if (prop == "is_composite") return ret_bool(v.is_composite_mask);
    if (prop == "value") {
      ei.type_id = et.underlying_tid;
      ei.is_const_int = true;
      ei.const_int = v.value;
      return true;
    }
    fail(loc, "unknown meta variant property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::field_meta) {
    const auto &f = res_.types[mv.target_tid].fields[mv.member_idx];
    if (prop == "name") return ret_str(f.name);
    if (prop == "offset") return ret_usize(f.offset);
    if (prop == "index") return ret_usize(mv.member_idx);
    if (prop == "is_mut") return ret_bool(f.is_mut);
    if (prop == "has_default") return ret_bool(f.default_expr != nullptr);
    if (prop == "value" && mv.tavl_root) {
      if ((mv.tavl_root->kind == tavl_kind::object_v ||
           (mv.tavl_root->kind == tavl_kind::tuple_v && mv.tavl_root->is_named_tuple)) &&
          mv.member_idx < mv.tavl_root->fields.size()) {
        ei = make_tavl_expr_info(mv.tavl_root->fields[mv.member_idx].second, f.type_id);
        return true;
      }
      if ((mv.tavl_root->kind == tavl_kind::tuple_v || mv.tavl_root->kind == tavl_kind::array_v) &&
          mv.member_idx < mv.tavl_root->elems.size()) {
        ei = make_tavl_expr_info(mv.tavl_root->elems[mv.member_idx], f.type_id);
        return true;
      }
    }
    fail(loc, "unknown meta field property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::method_meta) {
    const auto &sf = res_.functions[mv.fn_idx];
    if (prop == "name") {
      if (mv.target_tid == UINT32_MAX) return ret_str("operator()");
      auto pos = sf.source_name.rfind("::");
      return ret_str(pos == std::string::npos ? sf.source_name : sf.source_name.substr(pos + 2));
    }
    if (prop == "is_mut") return ret_bool(!sf.params.empty() && sf.params[0].is_this && sf.params[0].is_mut);
    if (prop == "index") return ret_usize(mv.member_idx);
    fail(loc, "unknown meta method property '." + prop + "'");
    return false;
  }
  if (mv.kind == ct_meta_kind::param_meta) {
    auto ps = collect_non_this_params(mv.fn_idx);
    const auto &p = ps[mv.member_idx];
    if (prop == "name") return ret_str(p.name);
    if (prop == "is_mut") return ret_bool(p.is_mut);
    if (prop == "is_move") return ret_bool(p.is_move);
    if (prop == "index") return ret_usize(mv.member_idx);
    fail(loc, "unknown meta param property '." + prop + "'");
    return false;
  }
  return false;
}


bool analyzer::eval_outer_const_arg(const expr *e, const std::unordered_map<std::string, ct_const_val> *ct_consts,
                          ct_eval_val &out) {
  if (!e) return false;
  if (is_type_expr_arg(e)) {
    uint32_t tid = resolve_expr_as_type(e);
    if (!ok()) return false;
    out = {ct_eval_val::kind_t::type_v, tid, false, 0, 0.0, ""};
    return true;
  }
  std::unordered_map<std::string, ct_const_val> saved_consts = cur_ct_consts_;
  if (ct_consts) {
    for (const auto &[k, v] : *ct_consts) cur_ct_consts_[k] = v;
  }
  std::string saved_sym = cur_fn_sym_;
  if (cur_fn_sym_.empty()) cur_fn_sym_ = "__const_arg__";
  expr_info ei = check_expr_no_move(e);
  cur_fn_sym_ = std::move(saved_sym);
  cur_ct_consts_ = std::move(saved_consts);
  if (!ok()) return false;
  if (ei.is_const_bool) { out = {ct_eval_val::kind_t::bool_v, tid_bool_, ei.const_bool, 0, 0.0, ""}; return true; }
  if (ei.is_const_int)  { out = {ct_eval_val::kind_t::int_v, ei.type_id, false, ei.const_int, 0.0, ""}; return true; }
  if (ei.is_const_float){ out = {ct_eval_val::kind_t::float_v, ei.type_id, false, 0, ei.const_float, ""}; return true; }
  if (ei.is_const_str)  { out = {ct_eval_val::kind_t::str_v, ei.type_id, false, 0, 0.0, ei.const_str}; return true; }
  return false;
}


uint32_t analyzer::ct_int_bit_width(sem_type_kind k) {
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


bool analyzer::ct_int_kind_of(uint32_t tid, ct_int::kind &out) const {
  if (tid >= res_.types.size()) return false;
  sem_type_kind k = res_.types[tid].kind;
  if (k == sem_type_kind::ref_t) return ct_int_kind_of(res_.types[tid].elem_type_id, out);
  if (k == sem_type_kind::enum_t || k == sem_type_kind::flags_t) {
    k = res_.types[res_.types[tid].underlying_tid].kind;
  }
  if (!is_int_type(k) && !is_char_type(k)) return false;
  out.bits = ct_int_bit_width(k);
  out.is_unsigned = is_unsigned_int(k) || is_char_type(k);
  return true;
}


int64_t analyzer::wrap_ct_int(uint64_t u, sem_type_kind k) {
  switch (k) {
    case sem_type_kind::i8:  return static_cast<int64_t>(static_cast<int8_t>(u));
    case sem_type_kind::u8:  case sem_type_kind::c8:  return static_cast<int64_t>(static_cast<uint8_t>(u));
    case sem_type_kind::i16: return static_cast<int64_t>(static_cast<int16_t>(u));
    case sem_type_kind::u16: case sem_type_kind::c16: return static_cast<int64_t>(static_cast<uint16_t>(u));
    case sem_type_kind::i32: return static_cast<int64_t>(static_cast<int32_t>(u));
    case sem_type_kind::u32: case sem_type_kind::c32: return static_cast<int64_t>(static_cast<uint32_t>(u));
    default: return static_cast<int64_t>(u);
  }
}


bool analyzer::ct_eval_int_retype(ct_eval_val &v, uint32_t dst, source_loc loc) {
  ct_int::kind sk{}, dk{};
  if (v.type_id == dst || !ct_int_kind_of(v.type_id, sk) || !ct_int_kind_of(dst, dk)) {
    v.type_id = dst;
    return true;
  }
  int64_t nv = 0;
  if (ct_int::convert(v.ival, sk, dk, nv) != ct_int::status::ok ||
      ct_int::to_wide(nv, dk) != ct_int::to_wide(v.ival, sk)) {
    fail(loc, "value does not fit in " + res_.types[dst].name + " in const fn");
    return false;
  }
  v.ival = nv;
  v.type_id = dst;
  return true;
}


bool analyzer::ct_eval_int_op(token_kind op, const ct_eval_val &lhs, ct_eval_val r, source_loc loc,
                              ct_eval_val &out) {
  ct_eval_val l = lhs;
  // Operands of one operation share a type: a value of a literal's default type (i32 / i64 /
  // u64) adopts the other operand's type, otherwise the right operand adopts the left one's.
  if (r.type_id != l.type_id) {
    const bool l_default = l.type_id == tid_i32_ || l.type_id == tid_i64_ || l.type_id == tid_u64_;
    if (l_default) {
      if (!ct_eval_int_retype(l, r.type_id, loc)) return false;
    } else if (!ct_eval_int_retype(r, l.type_id, loc)) {
      return false;
    }
  }
  ct_int::kind k{};
  if (!ct_int_kind_of(l.type_id, k)) {
    fail(loc, "unsupported integer operand type in const fn");
    return false;
  }

  ct_int::cmp c = ct_int::cmp::eq;
  bool is_cmp = true;
  switch (op) {
    case token_kind::eq_eq:   c = ct_int::cmp::eq; break;
    case token_kind::bang_eq: c = ct_int::cmp::ne; break;
    case token_kind::lt:      c = ct_int::cmp::lt; break;
    case token_kind::lt_eq:   c = ct_int::cmp::le; break;
    case token_kind::gt:      c = ct_int::cmp::gt; break;
    case token_kind::gt_eq:   c = ct_int::cmp::ge; break;
    default: is_cmp = false; break;
  }
  if (is_cmp) {
    out = {ct_eval_val::kind_t::bool_v, tid_bool_, ct_int::compare(c, l.ival, r.ival, k), 0, 0.0, ""};
    return true;
  }
  ct_int::op o = ct_int::op::add;
  switch (op) {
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
    default:
      fail(loc, "unsupported integer operator in const fn");
      return false;
  }
  int64_t v = 0;
  ct_int::status st = ct_int::binop(o, l.ival, r.ival, k, v);
  if (st != ct_int::status::ok) {
    fail(loc, std::string(ct_int::message(st)) + " in const fn (" + res_.types[l.type_id].name + ")");
    return false;
  }
  out = {ct_eval_val::kind_t::int_v, l.type_id, false, v, 0.0, ""};
  return true;
}


bool analyzer::eval_ct_expr(const expr *e, ct_env &env, ct_eval_val &out) {
  if (!e) return false;
  if (++env.steps > 100000) {
    fail(e->loc, "const fn evaluation exceeded step limit");
    return false;
  }
  switch (e->kind) {
    case expr_kind::int_lit: {
      // Same default typing as outside const fn: i32, else i64, else u64 (canonical storage).
      uint32_t lt = ct_int::literal_fits(e->int_val, false, {32, false}) ? tid_i32_
                  : ct_int::literal_fits(e->int_val, false, {64, false}) ? tid_i64_ : tid_u64_;
      out = {ct_eval_val::kind_t::int_v, lt, false, static_cast<int64_t>(e->int_val), 0.0, ""};
      return true;
    }
    case expr_kind::float_lit:
      out = {ct_eval_val::kind_t::float_v, tid_f64_, false, 0, e->float_val, ""};
      return true;
    case expr_kind::bool_lit:
      out = {ct_eval_val::kind_t::bool_v, tid_bool_, e->bool_val, 0, 0.0, ""};
      return true;
    case expr_kind::string_lit:
      out = {ct_eval_val::kind_t::str_v, intern_view_type(tid_u8_, false), false, 0, 0.0, e->text, {}};
      return true;
    case expr_kind::char_lit: {
      uint32_t ctid = (e->int_val <= 0x7Fu) ? tid_u8_ : (e->int_val <= 0xFFFFu ? tid_u16_ : tid_u32_);
      if (e->lit_prefix == "u8") ctid = tid_u8_;
      else if (e->lit_prefix == "u16") ctid = tid_u16_;
      else if (e->lit_prefix == "u32") ctid = tid_u32_;
      else if (e->lit_prefix == "c8") ctid = tid_c8_;
      else if (e->lit_prefix == "c16") ctid = tid_c16_;
      else if (e->lit_prefix == "c32") ctid = tid_c32_;
      out = {ct_eval_val::kind_t::int_v, ctid, false, static_cast<int64_t>(e->int_val), 0.0, "", {}};
      return true;
    }
    case expr_kind::tuple_lit: {
      ct_eval_val av{};
      av.kind = ct_eval_val::kind_t::array_v;
      for (const auto &el : e->elems) {
        ct_eval_val ev;
        if (!eval_ct_expr(el.get(), env, ev)) return false;
        av.elems.push_back(std::move(ev));
      }
      if (!av.elems.empty()) {
        av.type_id = intern_array_type(av.elems[0].type_id, av.elems.size());
      }
      out = std::move(av);
      return true;
    }
    case expr_kind::index: {
      ct_eval_val bv, iv;
      if (!eval_ct_expr(e->lhs.get(), env, bv) || !eval_ct_expr(e->rhs.get(), env, iv)) return false;
      if (bv.kind != ct_eval_val::kind_t::array_v || iv.kind != ct_eval_val::kind_t::int_v) {
        fail(e->loc, "const fn indexing requires array and integer index");
        return false;
      }
      if (iv.ival < 0 || static_cast<size_t>(iv.ival) >= bv.elems.size()) {
        fail(e->loc, "const fn array index out of bounds");
        return false;
      }
      out = bv.elems[static_cast<size_t>(iv.ival)];
      return true;
    }
    case expr_kind::type_value: {
      uint32_t tid = resolve_type(e->target_type.get(), "");
      if (!ok()) return false;
      out = {ct_eval_val::kind_t::type_v, tid, false, 0, 0.0, ""};
      return true;
    }
    case expr_kind::ident: {
      if (auto *v = env.find(e->text)) {
        out = *v;
        return true;
      }
      if (module_const_by_name_.count(e->text)) {
        const auto &mc = res_.module_consts[module_const_by_name_.at(e->text)];
        if (mc.is_array) {
          ct_eval_val av{};
          av.kind = ct_eval_val::kind_t::array_v;
          av.type_id = mc.type_id;
          uint32_t etid = res_.types[mc.type_id].elem_type_id;
          for (const auto &ce : mc.array_elems) {
            ct_eval_val ev{};
            ev.type_id = etid;
            if (ce.is_int) { ev.kind = ct_eval_val::kind_t::int_v; ev.ival = ce.ival; }
            else if (ce.is_float) { ev.kind = ct_eval_val::kind_t::float_v; ev.fval = ce.fval; }
            else if (ce.is_bool) { ev.kind = ct_eval_val::kind_t::bool_v; ev.bval = ce.bval; }
            else if (ce.is_str) { ev.kind = ct_eval_val::kind_t::str_v; ev.sval = ce.sval; }
            av.elems.push_back(std::move(ev));
          }
          out = std::move(av);
          return true;
        }
        out = {};
        out.type_id = mc.type_id;
        if (mc.scalar.is_int) { out.kind = ct_eval_val::kind_t::int_v; out.ival = mc.scalar.ival; return true; }
        if (mc.scalar.is_float) { out.kind = ct_eval_val::kind_t::float_v; out.fval = mc.scalar.fval; return true; }
        if (mc.scalar.is_bool) { out.kind = ct_eval_val::kind_t::bool_v; out.bval = mc.scalar.bval; return true; }
        if (mc.scalar.is_str) { out.kind = ct_eval_val::kind_t::str_v; out.sval = mc.scalar.sval; return true; }
      }
      if (e->text == "ta::file") {
        out = {ct_eval_val::kind_t::str_v, intern_view_type(tid_u8_, false), false, 0, 0.0, ctx_.source_name};
        return true;
      }
      if (e->text == "ta::line") {
        out = {ct_eval_val::kind_t::int_v, tid_u32_, false, static_cast<int64_t>(e->loc.line), 0.0, ""};
        return true;
      }
      if (e->text == "ta::module_name") {
        out = {ct_eval_val::kind_t::str_v, intern_view_type(tid_u8_, false), false, 0, 0.0, ast_.module_name};
        return true;
      }
      if (named_types_.count(e->text)) {
        out = {ct_eval_val::kind_t::type_v, named_types_.at(e->text), false, 0, 0.0, ""};
        return true;
      }
      if (using_map_.count(e->text)) {
        uint32_t tid = resolve_type(using_map_.at(e->text), "");
        if (!ok()) return false;
        out = {ct_eval_val::kind_t::type_v, tid, false, 0, 0.0, ""};
        return true;
      }
      fail(e->loc, "unknown identifier '" + e->text + "' in const fn");
      return false;
    }
    case expr_kind::ternary: {
      ct_eval_val cv;
      if (!eval_ct_expr(e->lhs.get(), env, cv) || cv.kind != ct_eval_val::kind_t::bool_v) {
        fail(e->lhs->loc, "ternary condition in const fn must be bool");
        return false;
      }
      return eval_ct_expr(cv.bval ? e->rhs.get() : e->else_expr.get(), env, out);
    }
    case expr_kind::unary: {
      ct_eval_val lv;
      if (!eval_ct_expr(e->lhs.get(), env, lv)) return false;
      if (e->op == token_kind::minus) {
        if (lv.kind == ct_eval_val::kind_t::int_v) {
          ct_eval_val zero = lv;
          zero.ival = 0;
          return ct_eval_int_op(token_kind::minus, zero, lv, e->loc, out);
        }
        if (lv.kind == ct_eval_val::kind_t::float_v) { lv.fval = -lv.fval; out = lv; return true; }
      } else if (e->op == token_kind::bang && lv.kind == ct_eval_val::kind_t::bool_v) {
        lv.bval = !lv.bval; out = lv; return true;
      } else if (e->op == token_kind::tilde && lv.kind == ct_eval_val::kind_t::int_v) {
        ct_eval_val ones = lv;
        ones.ival = -1; // all bits set in every canonical width
        return ct_eval_int_op(token_kind::caret, lv, ones, e->loc, out);
      }
      fail(e->loc, "unsupported unary operator in const fn");
      return false;
    }

    case expr_kind::binary: {
      ct_eval_val lv, rv;
      if (!eval_ct_expr(e->lhs.get(), env, lv)) return false;
      if (e->op == token_kind::amp_amp) {
        if (lv.kind != ct_eval_val::kind_t::bool_v) { fail(e->loc, "&& requires bool in const fn"); return false; }
        if (!lv.bval) { out = {ct_eval_val::kind_t::bool_v, tid_bool_, false, 0, 0.0, ""}; return true; }
        if (!eval_ct_expr(e->rhs.get(), env, rv)) return false;
        out = {ct_eval_val::kind_t::bool_v, tid_bool_, rv.bval, 0, 0.0, ""};
        return true;
      }
      if (e->op == token_kind::pipe_pipe) {
        if (lv.kind != ct_eval_val::kind_t::bool_v) { fail(e->loc, "|| requires bool in const fn"); return false; }
        if (lv.bval) { out = {ct_eval_val::kind_t::bool_v, tid_bool_, true, 0, 0.0, ""}; return true; }
        if (!eval_ct_expr(e->rhs.get(), env, rv)) return false;
        out = {ct_eval_val::kind_t::bool_v, tid_bool_, rv.bval, 0, 0.0, ""};
        return true;
      }
      if (!eval_ct_expr(e->rhs.get(), env, rv)) return false;
      if (lv.kind == ct_eval_val::kind_t::str_v && rv.kind == ct_eval_val::kind_t::str_v) {
        if (e->op == token_kind::eq_eq || e->op == token_kind::bang_eq) {
          bool eq = (lv.sval == rv.sval);
          out = {ct_eval_val::kind_t::bool_v, tid_bool_, e->op == token_kind::eq_eq ? eq : !eq, 0, 0.0, ""};
          return true;
        }
      }
      if (lv.kind == ct_eval_val::kind_t::bool_v && rv.kind == ct_eval_val::kind_t::bool_v) {
        if (e->op == token_kind::eq_eq || e->op == token_kind::bang_eq) {
          bool eq = (lv.bval == rv.bval);
          out = {ct_eval_val::kind_t::bool_v, tid_bool_, e->op == token_kind::eq_eq ? eq : !eq, 0, 0.0, ""};
          return true;
        }
      }
      if (lv.kind == ct_eval_val::kind_t::int_v && rv.kind == ct_eval_val::kind_t::int_v) {
        return ct_eval_int_op(e->op, lv, rv, e->loc, out);
      }
      if (lv.kind == ct_eval_val::kind_t::float_v && rv.kind == ct_eval_val::kind_t::float_v) {
        double a = lv.fval, b = rv.fval;
        switch (e->op) {
          case token_kind::plus:    out = {ct_eval_val::kind_t::float_v, lv.type_id, false, 0, a + b, ""}; return true;
          case token_kind::minus:   out = {ct_eval_val::kind_t::float_v, lv.type_id, false, 0, a - b, ""}; return true;
          case token_kind::star:    out = {ct_eval_val::kind_t::float_v, lv.type_id, false, 0, a * b, ""}; return true;
          case token_kind::slash:   out = {ct_eval_val::kind_t::float_v, lv.type_id, false, 0, a / b, ""}; return true;
          case token_kind::eq_eq:   out = {ct_eval_val::kind_t::bool_v, tid_bool_, a == b, 0, 0.0, ""}; return true;
          case token_kind::bang_eq: out = {ct_eval_val::kind_t::bool_v, tid_bool_, a != b, 0, 0.0, ""}; return true;
          case token_kind::lt:      out = {ct_eval_val::kind_t::bool_v, tid_bool_, a < b, 0, 0.0, ""}; return true;
          case token_kind::lt_eq:   out = {ct_eval_val::kind_t::bool_v, tid_bool_, a <= b, 0, 0.0, ""}; return true;
          case token_kind::gt:      out = {ct_eval_val::kind_t::bool_v, tid_bool_, a > b, 0, 0.0, ""}; return true;
          case token_kind::gt_eq:   out = {ct_eval_val::kind_t::bool_v, tid_bool_, a >= b, 0, 0.0, ""}; return true;
          default: break;
        }
      }
      fail(e->loc, "unsupported binary operands in const fn");
      return false;
    }
    case expr_kind::is_type: {
      ct_eval_val lv;
      if (!eval_ct_expr(e->lhs.get(), env, lv)) return false;
      uint32_t ltid = lv.type_id;
      bool matched = false;
      if (is_iface_constraint_type(e->target_type.get())) {
        matched = type_satisfies_constraint(ltid, e->target_type.get(), nullptr, nullptr);
      } else {
        uint32_t rtid = resolve_type(e->target_type.get(), "");
        if (!ok()) return false;
        matched = (ltid == rtid);
      }
      out = {ct_eval_val::kind_t::bool_v, tid_bool_, matched, 0, 0.0, ""};
      return true;
    }
    case expr_kind::field: {
      // Support `ta::build.*` and `(meta T).*` inside const fn
      expr_info ei = check_expr_no_move(e);
      if (ok()) {
        if (ei.is_const_bool)  { out = {ct_eval_val::kind_t::bool_v, tid_bool_, ei.const_bool, 0, 0.0, ""}; return true; }
        if (ei.is_const_int)   { out = {ct_eval_val::kind_t::int_v, ei.type_id, false, ei.const_int, 0.0, ""}; return true; }
        if (ei.is_const_float) { out = {ct_eval_val::kind_t::float_v, ei.type_id, false, 0, ei.const_float, ""}; return true; }
        if (ei.is_const_str)   { out = {ct_eval_val::kind_t::str_v, ei.type_id, false, 0, 0.0, ei.const_str}; return true; }
      }
      fail(e->loc, "unsupported field access '." + e->text + "' in const fn");
      return false;
    }
    case expr_kind::call: {
      if (!e->lhs || e->lhs->kind != expr_kind::ident) {
        fail(e->loc, "unsupported call target in const fn");
        return false;
      }
      const std::string &cn = e->lhs->text;
      if (cn == "ta::sizeof" || cn == "ta::alignof" || cn == "ta::lenof") {
        if (e->elems.size() != 1) { fail(e->loc, cn + " expects 1 arg"); return false; }
        ct_eval_val av;
        if (!eval_ct_expr(e->elems[0].get(), env, av)) return false;
        if (cn == "ta::lenof") {
          int64_t count = 0;
          if (!field_count(av.type_id, e->loc, count)) return false;
          out = {ct_eval_val::kind_t::int_v, tid_usize_, false, count, 0.0, ""};
          return true;
        }
        uint64_t sz = (cn == "ta::sizeof") ? res_.types[av.type_id].size : res_.types[av.type_id].align;
        out = {ct_eval_val::kind_t::int_v, tid_usize_, false, static_cast<int64_t>(sz), 0.0, ""};
        return true;
      }
      if (cn == "ta::compile_error") {
        if (e->elems.size() == 1) {
          ct_eval_val av;
          if (eval_ct_expr(e->elems[0].get(), env, av) && av.kind == ct_eval_val::kind_t::str_v) {
            fail(e->loc, "compile_error: " + av.sval);
            return false;
          }
        }
        fail(e->loc, "compile_error in const fn");
        return false;
      }
      if (cn == "ta::static_assert") {
        if (e->elems.empty() || e->elems.size() > 2) { fail(e->loc, "ta::static_assert arg count"); return false; }
        ct_eval_val cv;
        if (!eval_ct_expr(e->elems[0].get(), env, cv) || cv.kind != ct_eval_val::kind_t::bool_v) {
          fail(e->loc, "ta::static_assert expects bool");
          return false;
        }
        if (!cv.bval) {
          std::string msg;
          if (e->elems.size() == 2) {
            ct_eval_val mv;
            if (eval_ct_expr(e->elems[1].get(), env, mv) && mv.kind == ct_eval_val::kind_t::str_v) msg = mv.sval;
          }
          fail(e->loc, msg.empty() ? "static_assert failed" : ("static_assert failed: " + msg));
          return false;
        }
        out = {ct_eval_val::kind_t::unit_v, tid_unit_, false, 0, 0.0, ""};
        return true;
      }
      if (named_types_.count(cn)) {
        uint32_t dst = named_types_.at(cn);
        if (e->elems.size() == 1 && (is_numeric_type(res_.types[dst].kind) || dst == tid_bool_)) {
          ct_eval_val av;
          if (!eval_ct_expr(e->elems[0].get(), env, av)) return false;
          if (is_int_type(res_.types[dst].kind)) {
            int64_t iv = (av.kind == ct_eval_val::kind_t::float_v) ? static_cast<int64_t>(av.fval)
                       : (av.kind == ct_eval_val::kind_t::bool_v)  ? (av.bval ? 1 : 0) : av.ival;
            ct_int::kind sk{}, dk{};
            if (av.kind == ct_eval_val::kind_t::int_v && ct_int_kind_of(av.type_id, sk) &&
                ct_int_kind_of(dst, dk)) {
              // Explicit casts truncate / extend like the runtime
              if (ct_int::convert(av.ival, sk, dk, iv) != ct_int::status::ok) {
                fail(e->loc, std::string(ct_int::message(ct_int::status::not_representable)) + " in const fn");
                return false;
              }
            }
            out = {ct_eval_val::kind_t::int_v, dst, false, iv, 0.0, ""};
            return true;
          }
          if (is_float_type(res_.types[dst].kind)) {
            double fv = (av.kind == ct_eval_val::kind_t::int_v) ? static_cast<double>(av.ival) : av.fval;
            out = {ct_eval_val::kind_t::float_v, dst, false, 0, fv, ""};
            return true;
          }
        }
      }
      if (const_fns_.count(cn)) {
        std::vector<ct_eval_val> cargs;
        for (const auto &ae : e->elems) {
          ct_eval_val av;
          if (!eval_ct_expr(ae.get(), env, av)) return false;
          cargs.push_back(std::move(av));
        }
        return eval_const_fn(*const_fns_.at(cn), cargs, e->loc, out, env.depth + 1);
      }
      fail(e->loc, "cannot call non-const function '" + cn + "' inside const fn");
      return false;
    }
    default:
      fail(e->loc, "unsupported expression inside const fn");
      return false;
  }
}


bool analyzer::eval_ct_block(const std::vector<stmt_ptr> &stmts, ct_env &env) {
  env.frames.emplace_back();
  for (const auto &s : stmts) {
    if (!eval_ct_stmt(s.get(), env)) { env.frames.pop_back(); return false; }
    if (env.did_return || env.did_break || env.did_continue) break;
  }
  env.frames.pop_back();
  return true;
}


bool analyzer::eval_ct_stmt(const stmt *s, ct_env &env) {
  if (++env.steps > 100000) {
    fail(s->loc, "const fn evaluation exceeded step limit");
    return false;
  }
  switch (s->kind) {
    case stmt_kind::var_decl: {
      ct_eval_val v;
      if (s->type && s->type->kind != type_expr_kind::type_kw) {
        uint32_t dt = resolve_type(s->type.get(), "");
        if (!ok()) return false;
        if (res_.types[dt].kind == sem_type_kind::array_t &&
            s->expr1 && s->expr1->kind == expr_kind::tuple_lit && s->expr1->elems.empty()) {
          v.kind = ct_eval_val::kind_t::array_v;
          v.type_id = dt;
          uint32_t etid = res_.types[dt].elem_type_id;
          ct_eval_val z{};
          z.type_id = etid;
          if (is_float_type(res_.types[etid].kind)) z.kind = ct_eval_val::kind_t::float_v;
          else if (res_.types[etid].kind == sem_type_kind::bool_t) z.kind = ct_eval_val::kind_t::bool_v;
          else z.kind = ct_eval_val::kind_t::int_v;
          v.elems.assign(res_.types[dt].array_len, z);
          env.frames.back()[s->name] = std::move(v);
          return true;
        }
        if (!eval_ct_expr(s->expr1.get(), env, v)) return false;
        if (v.kind == ct_eval_val::kind_t::int_v && (is_int_type(res_.types[dt].kind) || is_char_type(res_.types[dt].kind))) {
          if (!ct_eval_int_retype(v, dt, s->loc)) return false;
        }
        else if (v.kind == ct_eval_val::kind_t::float_v && is_float_type(res_.types[dt].kind)) v.type_id = dt;
        else if (v.kind == ct_eval_val::kind_t::array_v && res_.types[dt].kind == sem_type_kind::array_t) v.type_id = dt;
      } else {
        if (!eval_ct_expr(s->expr1.get(), env, v)) return false;
      }
      env.frames.back()[s->name] = std::move(v);
      return true;
    }
    case stmt_kind::assign: {
      ct_eval_val *dst = nullptr;
      if (s->expr1->kind == expr_kind::ident) {
        dst = env.find(s->expr1->text);
        if (!dst) { fail(s->loc, "unknown variable in const fn assign"); return false; }
      } else if (s->expr1->kind == expr_kind::index && s->expr1->lhs->kind == expr_kind::ident) {
        auto *arr = env.find(s->expr1->lhs->text);
        if (!arr || arr->kind != ct_eval_val::kind_t::array_v) {
          fail(s->loc, "const fn indexed assign requires array variable");
          return false;
        }
        ct_eval_val iv;
        if (!eval_ct_expr(s->expr1->rhs.get(), env, iv) || iv.kind != ct_eval_val::kind_t::int_v ||
            iv.ival < 0 || static_cast<size_t>(iv.ival) >= arr->elems.size()) {
          fail(s->loc, "const fn array index out of bounds");
          return false;
        }
        dst = &arr->elems[static_cast<size_t>(iv.ival)];
      } else {
        fail(s->loc, "const fn assign requires variable or array element");
        return false;
      }
      ct_eval_val rv;
      if (!eval_ct_expr(s->expr2.get(), env, rv)) return false;
      if (s->assign_op == token_kind::eq) {
        if (dst->kind == ct_eval_val::kind_t::int_v && rv.kind == ct_eval_val::kind_t::int_v &&
            !ct_eval_int_retype(rv, dst->type_id, s->loc)) {
          return false;
        }
        *dst = rv;
        return true;
      }
      if (dst->kind == ct_eval_val::kind_t::int_v && rv.kind == ct_eval_val::kind_t::int_v) {
        token_kind bop = token_kind::eof;
        switch (s->assign_op) {
          case token_kind::plus_eq:    bop = token_kind::plus; break;
          case token_kind::minus_eq:   bop = token_kind::minus; break;
          case token_kind::star_eq:    bop = token_kind::star; break;
          case token_kind::slash_eq:   bop = token_kind::slash; break;
          case token_kind::percent_eq: bop = token_kind::percent; break;
          case token_kind::pipe_eq:    bop = token_kind::pipe; break;
          case token_kind::amp_eq:     bop = token_kind::amp; break;
          case token_kind::caret_eq:   bop = token_kind::caret; break;
          case token_kind::shl_eq:     bop = token_kind::shl; break;
          case token_kind::shr_eq:     bop = token_kind::shr; break;
          default: break;
        }
        if (bop != token_kind::eof) {
          ct_eval_val res;
          if (!ct_eval_int_op(bop, *dst, rv, s->loc, res)) return false;
          *dst = res;
          return true;
        }
      }
      fail(s->loc, "unsupported compound assignment in const fn");
      return false;
    }
    case stmt_kind::if_stmt: {
      ct_eval_val cv;
      if (!eval_ct_expr(s->expr1.get(), env, cv) || cv.kind != ct_eval_val::kind_t::bool_v) {
        fail(s->expr1->loc, "if condition in const fn must be bool");
        return false;
      }
      if (cv.bval) return eval_ct_block(s->body, env);
      if (!s->else_body.empty()) return eval_ct_block(s->else_body, env);
      return true;
    }
    case stmt_kind::while_stmt: {
      while (true) {
        ct_eval_val cv;
        if (!eval_ct_expr(s->expr1.get(), env, cv) || cv.kind != ct_eval_val::kind_t::bool_v) {
          fail(s->expr1->loc, "while condition in const fn must be bool");
          return false;
        }
        if (!cv.bval) break;
        if (!eval_ct_block(s->body, env)) return false;
        if (env.did_return) break;
        if (env.did_break) { env.did_break = false; break; }
        if (env.did_continue) { env.did_continue = false; }
      }
      return true;
    }
    case stmt_kind::for_range: {
      ct_eval_val sv, ev;
      if (!eval_ct_expr(s->expr1.get(), env, sv) || !eval_ct_expr(s->expr2.get(), env, ev) ||
          sv.kind != ct_eval_val::kind_t::int_v || ev.kind != ct_eval_val::kind_t::int_v) {
        fail(s->loc, "for range in const fn requires integers");
        return false;
      }
      for (int64_t i = sv.ival; s->range_inclusive ? (i <= ev.ival) : (i < ev.ival); ++i) {
        env.frames.emplace_back();
        env.frames.back()[s->name] = {ct_eval_val::kind_t::int_v, sv.type_id, false, i, 0.0, ""};
        for (const auto &bs : s->body) {
          if (!eval_ct_stmt(bs.get(), env)) { env.frames.pop_back(); return false; }
          if (env.did_return || env.did_break || env.did_continue) break;
        }
        env.frames.pop_back();
        if (env.did_return) break;
        if (env.did_break) { env.did_break = false; break; }
        if (env.did_continue) { env.did_continue = false; }
      }
      return true;
    }
    case stmt_kind::do_block:
      return eval_ct_block(s->body, env);
    case stmt_kind::return_stmt: {
      if (s->expr1) {
        if (!eval_ct_expr(s->expr1.get(), env, env.ret_val)) return false;
      } else {
        env.ret_val = {ct_eval_val::kind_t::unit_v, tid_unit_, false, 0, 0.0, ""};
      }
      env.did_return = true;
      return true;
    }
    case stmt_kind::break_stmt:
      env.did_break = true;
      return true;
    case stmt_kind::continue_stmt:
      env.did_continue = true;
      return true;
    case stmt_kind::expr_stmt: {
      ct_eval_val dummy;
      return eval_ct_expr(s->expr1.get(), env, dummy);
    }
    default:
      fail(s->loc, "unsupported statement inside const fn");
      return false;
  }
}


bool analyzer::is_value_const_fn(const fn_decl &fn) const {
  if (!fn.is_const_fn || is_template_fn(fn) || !fn.captures.empty()) return false;
  auto value_type = [](const type_expr *t) {
    return t && t->kind != type_expr_kind::any_t && t->kind != type_expr_kind::type_kw &&
           t->kind != type_expr_kind::vatypes_kw && t->kind != type_expr_kind::as_param;
  };
  for (const auto &p : fn.params) {
    if (p.is_type_param || p.is_const || p.is_vaargs || p.is_vatypes || p.is_this || !value_type(p.type.get())) {
      return false;
    }
  }
  return !fn.ret_type || value_type(fn.ret_type.get());
}


bool analyzer::const_fn_instance(const fn_decl &fn, uint32_t &fn_idx) {
  auto it = const_fn_idx_.find(&fn);
  if (it != const_fn_idx_.end()) {
    fn_idx = it->second;
    return true;
  }
  sem_fn sf;
  sf.source_name = fn.ns_prefix.empty() ? fn.name : (fn.ns_prefix + "::" + fn.name);
  // A const fn of an imported source module: its types and calls are read in that module.
  if (auto dit = decl_scope_.find(&fn); dit != decl_scope_.end()) sf.src_scope = dit->second;
  src_scope_guard g_src(*this, sf.src_scope);
  std::string scope_tag = sf.src_scope == UINT32_MAX ? "" : sanitize_sym(src_scopes_[sf.src_scope]);
  sf.elf_symbol = make_fn_elf_sym(ast_.module_name, "", fn.ns_prefix, "", "__constfn_" + scope_tag + fn.name);
  if (!ensure_body(fn)) return false;
  sf.body = &fn.body;
  sf.is_pure = fn.is_pure;
  sf.is_const_fn = true;
  std::unordered_map<std::string, uint32_t> pmap;
  for (const auto &p : fn.params) {
    uint32_t pt = resolve_type(p.type.get(), "", &pmap);
    if (!ok()) return false;
    sf.params.push_back({p.name, pt, p.is_mut, p.is_copy, p.is_move, false, p.default_expr.get()});
    pmap[p.name] = pt;
  }
  sf.ret_type_id = resolve_type(fn.ret_type.get(), "", &pmap);
  if (!ok()) return false;
  fn_idx = static_cast<uint32_t>(res_.functions.size());
  res_.functions.push_back(std::move(sf));
  // Registered before its body is checked: a recursive call finds it. A body that fails its
  // check is not kept (a caller may drop the error and try again).
  const_fn_idx_[&fn] = fn_idx;
  if (check_function_body_nested(fn_idx)) return true;
  const_fn_idx_.erase(&fn);
  return false;
}


bool analyzer::eval_const_fn_mir(const fn_decl &fn, const std::vector<ct_eval_val> &args, source_loc call_loc,
                                 ct_eval_val &out_val) {
  timed t(timing_.const_eval_ms, &timing_.const_depth);
  ++timing_.const_evals;
  uint32_t idx = 0;
  if (!const_fn_instance(fn, idx)) return false;
  const std::vector<sem_param> params = res_.functions[idx].params;
  const uint32_t ret_tid = res_.functions[idx].ret_type_id;
  if (args.size() != params.size()) {
    fail(call_loc, "wrong argument count calling const fn '" + fn.name + "'");
    return false;
  }
  // ct_eval_val -> interpreter value of type `tid`.
  std::function<bool(const ct_eval_val &, uint32_t, mir::ct_value &)> to_mir =
      [&](const ct_eval_val &v, uint32_t tid, mir::ct_value &out) -> bool {
    const sem_type &t = res_.types[tid];
    out = mir::ct_value{};
    out.type_id = tid;
    ct_int::kind ik{};
    if (ct_int_kind_of(tid, ik) && t.kind != sem_type_kind::ref_t) {
      ct_eval_val iv = v;
      if (iv.kind != ct_eval_val::kind_t::int_v) {
        fail(call_loc, "argument of const fn '" + fn.name + "' must be an integer of type " + t.name);
        return false;
      }
      if (!ct_eval_int_retype(iv, tid, call_loc)) return false;
      ct_int::kind sk{};
      ct_int_kind_of(tid, sk);
      out.k = mir::ct_value::kind::int_;
      out.i = static_cast<ct_int::uwide>(ct_int::to_wide(iv.ival, sk));
      return true;
    }
    if (is_float_type(t.kind) && (v.kind == ct_eval_val::kind_t::float_v || v.kind == ct_eval_val::kind_t::int_v)) {
      out.k = mir::ct_value::kind::float_;
      out.f = v.kind == ct_eval_val::kind_t::float_v ? v.fval : static_cast<double>(v.ival);
      if (t.kind == sem_type_kind::f32) out.f = static_cast<double>(static_cast<float>(out.f));
      return true;
    }
    if (t.kind == sem_type_kind::bool_t && v.kind == ct_eval_val::kind_t::bool_v) {
      out.k = mir::ct_value::kind::bool_;
      out.b = v.bval;
      return true;
    }
    if (t.kind == sem_type_kind::array_t && v.kind == ct_eval_val::kind_t::array_v && v.elems.size() == t.array_len) {
      out.k = mir::ct_value::kind::agg;
      out.elems.resize(v.elems.size());
      for (size_t i = 0; i < v.elems.size(); ++i) {
        if (!to_mir(v.elems[i], t.elem_type_id, out.elems[i])) return false;
      }
      return true;
    }
    if (t.kind == sem_type_kind::view_t && v.kind == ct_eval_val::kind_t::str_v) {
      // A string: its bytes as an array of their own, viewed whole (see the interpreter).
      auto arr = std::make_shared<mir::ct_value>();
      arr->k = mir::ct_value::kind::agg;
      arr->type_id = tid;
      for (unsigned char ch : v.sval) {
        mir::ct_value b;
        b.k = mir::ct_value::kind::int_;
        b.type_id = t.elem_type_id;
        b.i = ch;
        arr->elems.push_back(std::move(b));
      }
      mir::ct_value data;
      data.k = mir::ct_value::kind::ptr;
      data.root = std::move(arr);
      mir::ct_value len;
      len.k = mir::ct_value::kind::int_;
      len.type_id = tid_usize_;
      len.i = v.sval.size();
      out.k = mir::ct_value::kind::agg;
      out.elems.push_back(std::move(data));
      out.elems.push_back(std::move(len));
      return true;
    }
    fail(call_loc, "argument of type " + t.name + " is not supported by const fn '" + fn.name + "'");
    return false;
  };
  std::vector<mir::ct_value> margs(args.size());
  for (size_t i = 0; i < args.size(); ++i) {
    if (!to_mir(args[i], params[i].type_id, margs[i])) return false;
  }
  mir::ct_value rv;
  mir::ct_error err;
  auto prepare_body = [&](uint32_t index) {
    auto &callee = res_.functions[index];
    if (!callee.is_extern || !callee.is_pure || checked_fn_syms_.contains(callee.elf_symbol)) return true;
    if (const auto *decl = callee.pure_decl) {
      src_scope_guard scope(*this, callee.src_scope);
      if (!ensure_body(*decl)) return false;
      callee.body = &decl->body;
    }
    // A local unit already has the body of a bound function. A bare TAEX
    // never supplies one. Checking can append instances and invalidate callee.
    if (!callee.body) {
      fail(call_loc, "no body for compile-time call to '" + callee.source_name + "'");
      return false;
    }
    if (check_function_body_nested(index)) return true;
    checked_fn_syms_.erase(res_.functions[index].elf_symbol);
    return false;
  };
  if (!mir::interpret(res_, idx, std::move(margs), rv, err, prepare_body)) {
    if (ok()) {
      fail(err.loc.line > 1 || err.loc.col > 1 ? err.loc : call_loc,
           err.msg + " (evaluated at " + std::to_string(call_loc.line) + ":" + std::to_string(call_loc.col) + ")");
    }
    return false;
  }
  // Interpreter value -> ct_eval_val.
  std::function<bool(const mir::ct_value &, uint32_t, ct_eval_val &)> from_mir =
      [&](const mir::ct_value &v, uint32_t tid, ct_eval_val &out) -> bool {
    const sem_type &t = res_.types[tid];
    ct_int::kind ik{};
    if (v.k == mir::ct_value::kind::int_ && ct_int_kind_of(tid, ik)) {
      const ct_int::wide w = static_cast<ct_int::wide>(v.i); // u128 at or above 2^127 is caught below
      int64_t c = 0;
      ct_int::status st = (ik.is_unsigned && ik.bits == 128 && (v.i >> 127) != 0) ? ct_int::status::not_representable
                                                                                   : ct_int::from_wide(w, ik, c);
      if (st != ct_int::status::ok) {
        fail(call_loc, std::string(ct_int::message(st)) + " (result of const fn '" + fn.name + "')");
        return false;
      }
      out = {ct_eval_val::kind_t::int_v, tid, false, c, 0.0, ""};
      return true;
    }
    if (v.k == mir::ct_value::kind::float_) {
      out = {ct_eval_val::kind_t::float_v, tid, false, 0, v.f, ""};
      return true;
    }
    if (v.k == mir::ct_value::kind::bool_) {
      out = {ct_eval_val::kind_t::bool_v, tid, v.b, 0, 0.0, ""};
      return true;
    }
    if (v.k == mir::ct_value::kind::unit) {
      out = {ct_eval_val::kind_t::unit_v, tid_unit_, false, 0, 0.0, ""};
      return true;
    }
    if (v.k == mir::ct_value::kind::agg && t.kind == sem_type_kind::array_t) {
      out = {ct_eval_val::kind_t::array_v, tid, false, 0, 0.0, ""};
      out.elems.resize(v.elems.size());
      for (size_t i = 0; i < v.elems.size(); ++i) {
        if (!from_mir(v.elems[i], t.elem_type_id, out.elems[i])) return false;
      }
      return true;
    }
    if (v.k == mir::ct_value::kind::agg && t.kind == sem_type_kind::view_t && !t.is_mut_view &&
        res_.types[t.elem_type_id].size == 1 && v.elems.size() == 2) {
      // A byte string: read the elements the view covers.
      const mir::ct_value &data = v.elems[0];
      const mir::ct_value *arr = data.root.get();
      for (uint32_t k : data.path) arr = (arr && k < arr->elems.size()) ? &arr->elems[k] : nullptr;
      std::string s;
      for (ct_int::uwide k = 0; k < v.elems[1].i; ++k) {
        const size_t at = static_cast<size_t>(data.i + k);
        if (!arr || at >= arr->elems.size()) {
          fail(call_loc, "const fn '" + fn.name + "' returns a view of memory it does not own");
          return false;
        }
        s.push_back(static_cast<char>(arr->elems[at].i));
      }
      out = {ct_eval_val::kind_t::str_v, tid, false, 0, 0.0, std::move(s)};
      return true;
    }
    fail(call_loc, "const fn '" + fn.name + "' returns a value of type " + t.name +
                       ", which is not supported at compile time");
    return false;
  };
  return from_mir(rv, ret_tid, out_val);
}


bool analyzer::eval_const_fn(const fn_decl &fn, const std::vector<ct_eval_val> &args,
                   source_loc call_loc, ct_eval_val &out_val, int depth) {
  if (is_value_const_fn(fn)) return eval_const_fn_mir(fn, args, call_loc, out_val);
  timed t(timing_.const_eval_ms, &timing_.const_depth);
  ++timing_.const_evals;
  if (depth > 64) {
    fail(call_loc, "const fn recursion depth exceeded for '" + fn.name + "'");
    return false;
  }
  if (args.size() != fn.params.size()) {
    fail(call_loc, "wrong argument count calling const fn '" + fn.name + "'");
    return false;
  }
  ct_env env;
  env.depth = depth;
  env.frames.emplace_back();
  for (size_t i = 0; i < fn.params.size(); ++i) {
    const auto &p = fn.params[i];
    ct_eval_val av = args[i];
    if (p.is_type_param) {
      if (av.kind != ct_eval_val::kind_t::type_v) {
        fail(call_loc, "parameter '" + p.name + "' of const fn '" + fn.name + "' expects a 'type'");
        return false;
      }
    } else if (p.type && p.type->kind != type_expr_kind::any_t) {
      uint32_t pt = resolve_type(p.type.get(), "");
      if (!ok()) return false;
      if (av.kind == ct_eval_val::kind_t::int_v && is_int_type(res_.types[pt].kind)) {
        if (!ct_eval_int_retype(av, pt, call_loc)) return false;
      } else if (av.kind == ct_eval_val::kind_t::float_v && is_float_type(res_.types[pt].kind)) {
        av.type_id = pt;
      } else if (av.type_id != pt) {
        fail(call_loc, "argument type mismatch for parameter '" + p.name + "' of const fn '" + fn.name + "'");
        return false;
      }
    }
    env.frames.back()[p.name] = std::move(av);
  }
  if (!ensure_body(fn)) return false;
  if (!eval_ct_block(fn.body, env)) return false;
  bool ret_is_type = fn.ret_type && fn.ret_type->kind == type_expr_kind::type_kw;
  if (ret_is_type) {
    if (!env.did_return || env.ret_val.kind != ct_eval_val::kind_t::type_v) {
      fail(call_loc, "const fn '" + fn.name + "' must return a 'type'");
      return false;
    }
    out_val = std::move(env.ret_val);
    return true;
  }
  uint32_t ret_tid = fn.ret_type ? resolve_type(fn.ret_type.get(), "") : tid_unit_;
  if (!ok()) return false;
  if (!env.did_return) {
    if (ret_tid != tid_unit_) {
      fail(call_loc, "const fn '" + fn.name + "' finished without returning a value");
      return false;
    }
    out_val = {ct_eval_val::kind_t::unit_v, tid_unit_, false, 0, 0.0, ""};
    return true;
  }
  if (env.ret_val.kind == ct_eval_val::kind_t::int_v && is_int_type(res_.types[ret_tid].kind)) {
    if (!ct_eval_int_retype(env.ret_val, ret_tid, call_loc)) return false;
  } else if (env.ret_val.kind == ct_eval_val::kind_t::float_v && is_float_type(res_.types[ret_tid].kind)) {
    env.ret_val.type_id = ret_tid;
  } else if (env.ret_val.type_id != ret_tid) {
    fail(call_loc, "const fn '" + fn.name + "' return type mismatch");
    return false;
  }
  out_val = std::move(env.ret_val);
  return true;
}


bool analyzer::is_type_expr_arg(const expr *ae) {
  if (!ae) return false;
  if (ae->kind == expr_kind::type_value) return true;
  if (ae->kind == expr_kind::ident) {
    if (cur_ct_types_.count(ae->text)) return true;
    if (!lookup_var(ae->text) && (named_types_.count(ae->text) || using_map_.count(ae->text))) {
      return true;
    }
    return false;
  }
  if (ae->kind == expr_kind::ternary) {
    return is_type_expr_arg(ae->rhs.get()) || is_type_expr_arg(ae->else_expr.get());
  }
  if (ae->kind == expr_kind::field &&
      (ae->text == "type" || ae->text == "ret_type" || ae->text == "underlying_type")) {
    ct_meta_val mv{};
    std::string saved_err = res_.error;
    bool is_m = eval_meta_expr(ae->lhs.get(), mv);
    res_.error = std::move(saved_err);
    if (is_m && ((mv.kind == ct_meta_kind::field_meta && ae->text == "type") ||
                 (mv.kind == ct_meta_kind::param_meta && ae->text == "type") ||
                 ((mv.kind == ct_meta_kind::fn_meta || mv.kind == ct_meta_kind::method_meta) &&
                  ae->text == "ret_type") ||
                 (mv.kind == ct_meta_kind::type_meta && ae->text == "underlying_type"))) {
      return true;
    }
  }
  if (ae->kind == expr_kind::call && ae->lhs && ae->lhs->kind == expr_kind::ident) {
    const std::string &cn = ae->lhs->text;
    if (cn == "ta::typeof") return true;
    if (cn == "ta::tuple" && ae->elems.size() == 1 && is_type_expr_arg(ae->elems[0].get())) return true;
    if (const_fns_.count(cn) && const_fns_.at(cn)->ret_type &&
        const_fns_.at(cn)->ret_type->kind == type_expr_kind::type_kw) {
      return true;
    }
    if (class_templates_.count(cn)) return true;
    return false;
  }
  if (ae->kind == expr_kind::index) {
    return is_type_expr_arg(ae->lhs.get());
  }
  if (ae->kind == expr_kind::tuple_lit && !ae->elems.empty()) {
    bool all_types = true;
    for (const auto &el : ae->elems) {
      if (!is_type_expr_arg(el.get())) { all_types = false; break; }
    }
    return all_types;
  }
  return false;
}


uint32_t analyzer::resolve_expr_as_type(const expr *ae) {
  if (!ae) return tid_unit_;
  if (ae->kind == expr_kind::ternary) {
    expr_info ci = check_expr_no_move(ae->lhs.get());
    if (!ok()) return tid_unit_;
    if (ci.type_id != tid_bool_ || !ci.is_const_bool) {
      fail(ae->lhs->loc, "ternary type condition must be a compile-time 'bool'");
      return tid_unit_;
    }
    return resolve_expr_as_type(ci.const_bool ? ae->rhs.get() : ae->else_expr.get());
  }
  if (ae->kind == expr_kind::field) {
    uint32_t mtid = 0;
    if (resolve_meta_type_expr(ae, mtid)) return mtid;
  }
  if (ae->kind == expr_kind::type_value && ae->target_type) {
    return resolve_type(ae->target_type.get(), cur_owner_class_);
  }
  if (ae->kind == expr_kind::index) {
    uint32_t base_tid = resolve_expr_as_type(ae->lhs.get());
    if (!ok()) return tid_unit_;
    const auto &bt = res_.types[base_tid];
    if (bt.kind != sem_type_kind::tuple_t) {
      fail(ae->loc, "type indexing '[...]' requires a type tuple, got " + bt.name);
      return tid_unit_;
    }
    int64_t idx_val = 0;
    if (!eval_static_int_expr(ae->rhs.get(), &cur_ct_consts_, idx_val)) {
      fail(ae->rhs->loc, "type tuple index must be a compile-time constant integer");
      return tid_unit_;
    }
    if (idx_val < 0 || static_cast<size_t>(idx_val) >= bt.fields.size()) {
      fail(ae->loc, "type tuple index " + std::to_string(idx_val) + " out of bounds (len " +
                    std::to_string(bt.fields.size()) + ")");
      return tid_unit_;
    }
    return bt.fields[static_cast<size_t>(idx_val)].type_id;
  }
  if (ae->kind == expr_kind::tuple_lit) {
    // Type tuple value: `{f32, i32, bool}` passed as a `type` argument!
    std::vector<uint32_t> elem_tids;
    for (const auto &el : ae->elems) {
      uint32_t et = resolve_expr_as_type(el.get());
      if (!ok()) return tid_unit_;
      elem_tids.push_back(et);
    }
    return intern_tuple_type(elem_tids);
  }
  if (ae->kind == expr_kind::ident) {
    if (cur_ct_types_.count(ae->text)) return cur_ct_types_.at(ae->text);
    if (using_map_.count(ae->text)) return resolve_type(using_map_.at(ae->text), cur_owner_class_);
    if (named_types_.count(ae->text)) return named_types_.at(ae->text);
    fail(ae->loc, "expected type argument, got unknown identifier '" + ae->text + "'");
    return tid_unit_;
  }
  if (ae->kind == expr_kind::call && ae->lhs && ae->lhs->kind == expr_kind::ident) {
    const std::string &tname = ae->lhs->text;
    if (tname == "ta::typeof") {
      if (ae->elems.size() != 1) {
        fail(ae->loc, "ta::typeof(expr) expects 1 argument");
        return tid_unit_;
      }
      expr_info ti = check_expr_no_move(ae->elems[0].get());
      if (!ok()) return tid_unit_;
      return ti.type_id;
    }
    if (tname == "ta::tuple") {
      if (ae->elems.size() != 1) {
        fail(ae->loc, "ta::tuple(T) expects 1 type argument");
        return tid_unit_;
      }
      uint32_t ttid = resolve_expr_as_type(ae->elems[0].get());
      if (!ok()) return tid_unit_;
      if (res_.types[ttid].kind != sem_type_kind::class_t &&
          res_.types[ttid].kind != sem_type_kind::tuple_t) {
        fail(ae->loc, "ta::tuple(T) requires a class or tuple type, got " + res_.types[ttid].name);
        return tid_unit_;
      }
      return tuple_type_for_class_or_tuple(ttid);
    }
    if (const_fns_.count(tname)) {
      const fn_decl *cfn = const_fns_.at(tname);
      std::vector<ct_eval_val> cargs;
      for (const auto &arg_e : ae->elems) {
        ct_eval_val av;
        if (!eval_outer_const_arg(arg_e.get(), &cur_ct_consts_, av)) {
          if (ok()) fail(arg_e->loc, "const fn '" + tname + "' requires compile-time arguments");
          return tid_unit_;
        }
        cargs.push_back(std::move(av));
      }
      ct_eval_val rv;
      if (!eval_const_fn(*cfn, cargs, ae->loc, rv, 0)) return tid_unit_;
      if (rv.kind != ct_eval_val::kind_t::type_v) {
        fail(ae->loc, "const fn '" + tname + "' did not return a 'type'");
        return tid_unit_;
      }
      return rv.type_id;
    }
    // Support passing instantiated template class like `my_box(i32)` as a `type` argument!
    if (class_templates_.count(tname)) {
      type_expr te;
      te.kind = type_expr_kind::applied;
      te.loc = ae->loc;
      te.name = tname;
      const auto *tmpl = class_templates_.at(tname);
      if (ae->elems.size() != tmpl->template_params.size()) {
        fail(ae->loc, "wrong template argument count for '" + tname + "'");
        return tid_unit_;
      }
      std::unordered_map<std::string, uint32_t> sub_types;
      std::unordered_map<std::string, ct_const_val> sub_consts;
      for (size_t i = 0; i < tmpl->template_params.size(); ++i) {
        type_arg ta;
        if (tmpl->template_params[i].is_type_param) {
          uint32_t sub_tid = resolve_expr_as_type(ae->elems[i].get());
          if (!ok()) return tid_unit_;
          ta.is_expr = false;
          ta.type = std::make_unique<type_expr>();
          ta.type->kind = type_expr_kind::named;
          ta.type->loc = ae->elems[i]->loc;
          ta.type->name = res_.types[sub_tid].name;
        } else {
          int64_t val = 0;
          if (!eval_static_int_expr(ae->elems[i].get(), &cur_ct_consts_, val)) {
            fail(ae->elems[i]->loc, "expected compile-time constant in type argument");
            return tid_unit_;
          }
          ta.is_expr = true;
          ta.expr_val = std::make_unique<expr>();
          ta.expr_val->kind = expr_kind::int_lit;
          ta.expr_val->loc = ae->elems[i]->loc;
          ta.expr_val->int_val = static_cast<uint64_t>(val);
        }
        te.app_args.push_back(std::move(ta));
      }
      return instantiate_template_class(&te, &cur_ct_types_, &cur_ct_consts_);
    }
  }
  fail(ae->loc, "expected type expression for 'type' parameter");
  return tid_unit_;
}


bool analyzer::check_spread_argument(const expanded_call_arg &arg, uint32_t param_tid) {
  const auto &target = res_.types[param_tid];
  const auto &source = res_.types[arg.spread_tid];
  const expr *tuple = arg.ast_expr;
  if (target.kind == sem_type_kind::ref_t) {
    if (source.kind == sem_type_kind::ref_t) return true;
    if (!is_addressable_lvalue(tuple)) {
      fail(arg.ast_expr->loc, "cannot borrow a field of a temporary spread tuple");
      return false;
    }
    return !target.is_mut_ref || check_lvalue_mutable(tuple);
  }
  const auto &copied = res_.types[strip_ref(arg.spread_tid)];
  if (copied.is_move_only) {
    fail(arg.ast_expr->loc, "cannot spread move-only field '" + copied.name + "' into a value parameter");
    return false;
  }
  return true;
}

bool analyzer::expand_call_args(const expr *call_e, std::vector<expanded_call_arg> &out, bool &used_spread) {
  out.clear();
  used_spread = false;
  for (size_t i = 0; i < call_e->elems.size(); ++i) {
    const expr *ae = call_e->elems[i].get();
    if (ae->kind == expr_kind::spread) {
      used_spread = true;
      expr_info si = check_expr(ae->lhs.get(), UINT32_MAX);
      if (!ok()) return false;
      const auto &tt = res_.types[si.type_id];
      if (tt.kind != sem_type_kind::tuple_t) {
        fail(ae->loc, "spread '...' requires a tuple expression, got " + tt.name);
        return false;
      }
      record_expr(ae, si);
      for (size_t fi = 0; fi < tt.fields.size(); ++fi) {
        out.push_back({true, static_cast<uint32_t>(i), static_cast<uint32_t>(fi),
                       tt.fields[fi].type_id, ae->lhs.get()});
      }
    } else {
      out.push_back({false, static_cast<uint32_t>(i), 0, 0, ae});
    }
  }
  return true;
}


expr_info analyzer::check_default_arg_expr(const expr *def_e, uint32_t expected_tid) {
  auto saved_scopes = std::move(scopes_);
  scopes_.clear();
  scopes_.emplace_back();
  expr_info di = check_expr(def_e, expected_tid);
  scopes_ = std::move(saved_scopes);
  return di;
}


// Multi-pass template function instantiation supporting arbitrary parameter ordering,
// nested type/const inference (`view(T : type)`, `array(T : type, N : const usize)`),
// default parameter values, tuple spread (`...tup`), and vaargs/vatypes!
bool analyzer::instantiate_and_check_template_call(const fn_decl &tmpl, const std::string &cname,
                                         const expr *call_expr, uint32_t expected_tid,
                                         expr_info &out_ei) {
  timed t(timing_.instance_ms, &timing_.instance_depth);
  ++timing_.instances;
  // The template's own types and defaults are read in the module it comes from; the arguments of
  // the call in the caller's.
  uint32_t tscope = UINT32_MAX;
  if (auto dit = decl_scope_.find(&tmpl); dit != decl_scope_.end()) tscope = dit->second;
  auto in_tmpl = [&](auto &&f) {
    src_scope_guard g(*this, tscope);
    return f();
  };
  if (cur_fn_is_pure_ && !tmpl.is_pure) {
    fail(call_expr->loc, "pure function cannot call non-pure template function '" + cname + "'");
    return false;
  }
  if (tmpl.is_unsafe && unsafe_depth_ == 0) {
    fail(call_expr->loc, "calling unsafe template function '" + cname + "' requires an 'unsafe' block or 'unsafe fn'");
    return false;
  }
  std::vector<expanded_call_arg> eargs;
  bool used_spread = false;
  if (!expand_call_args(call_expr, eargs, used_spread)) return false;

  int va_idx = -1;
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    if (tmpl.params[i].is_vaargs || tmpl.params[i].is_vatypes) va_idx = static_cast<int>(i);
  }
  size_t min_req = tmpl.params.size();
  if (va_idx < 0) {
    while (min_req > 0 &&
           (tmpl.params[min_req - 1].default_expr != nullptr ||
            tmpl.params[min_req - 1].default_type != nullptr)) {
      min_req--;
    }
    if (eargs.size() < min_req || eargs.size() > tmpl.params.size()) {
      fail(call_expr->loc, "wrong argument count calling template '" + cname + "'");
      return false;
    }
  } else {
    if (eargs.size() + 1 < tmpl.params.size()) {
      fail(call_expr->loc, "too few arguments calling variadic template '" + cname + "'");
      return false;
    }
  }

  bool used_default = (va_idx < 0 && eargs.size() < tmpl.params.size());
  size_t va_cnt = (va_idx >= 0) ? (eargs.size() - (tmpl.params.size() - 1)) : 0;
  std::vector<size_t> arg_start(tmpl.params.size(), 0);
  std::vector<size_t> arg_cnt(tmpl.params.size(), 1);
  size_t pos = 0;
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    arg_start[i] = pos;
    arg_cnt[i] = (static_cast<int>(i) == va_idx) ? va_cnt : 1;
    pos += arg_cnt[i];
  }

  std::unordered_map<std::string, uint32_t> ct_types;
  std::unordered_map<std::string, ct_const_val> ct_consts;
  std::unordered_map<std::string, uint32_t> param_types;
  std::vector<bool> arg_checked(tmpl.params.size(), false);
  std::vector<uint32_t> rt_indices;
  std::vector<bool> rt_is_mut;
  std::vector<call_arg_source> call_srcs;
  std::vector<call_arg_source> va_srcs;
  std::string key = (tmpl.ns_prefix.empty() ? tmpl.name : (tmpl.ns_prefix + "::" + tmpl.name)) +
                    "#T" + std::to_string(reinterpret_cast<uintptr_t>(&tmpl)) + "#";

  // Pass 1: Bind all `type`, `vatypes`, and `const` parameters regardless of position
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    const auto &p = tmpl.params[i];
    bool is_exp_def = (arg_start[i] < eargs.size() && !eargs[arg_start[i]].is_spread &&
                       eargs[arg_start[i]].ast_expr &&
                       eargs[arg_start[i]].ast_expr->kind == expr_kind::default_arg_expr);
    bool has_arg = (arg_start[i] < eargs.size()) && !is_exp_def;
    if (is_exp_def) used_default = true;
    if (p.is_vatypes) {
      std::vector<uint32_t> vtids;
      for (size_t k = 0; k < arg_cnt[i]; ++k) {
        uint32_t tid = resolve_expr_as_type(eargs[arg_start[i] + k].ast_expr);
        if (!ok()) return false;
        vtids.push_back(tid);
      }
      uint32_t tt_tid = intern_tuple_type(vtids);
      ct_types[p.name] = tt_tid;
      arg_checked[i] = true;
      key += "VT" + std::to_string(tt_tid) + ",";
    } else if (p.is_type_param) {
      if (!has_arg && !p.default_type) {
        fail(call_expr->loc, "type parameter '" + p.name + "' has no default type");
        return false;
      }
      uint32_t tid = has_arg
                         ? resolve_expr_as_type(eargs[arg_start[i]].ast_expr)
                         : in_tmpl([&] { return resolve_type(p.default_type.get(), "", &param_types, 0, nullptr, nullptr,
                                        &ct_types, &ct_consts); });
      if (!ok()) return false;
      ct_types[p.name] = tid;
      arg_checked[i] = true;
      key += "T" + std::to_string(tid) + ",";
    } else if (p.is_const) {
      if (!has_arg && !p.default_expr) {
        fail(call_expr->loc, "const parameter '" + p.name + "' has no default value");
        return false;
      }
      uint32_t c_exp = UINT32_MAX;
      if (p.type && p.type->kind != type_expr_kind::any_t) {
        c_exp = in_tmpl([&] { return resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts); });
        if (!ok()) return false;
      }
      const expr *ce = has_arg ? eargs[arg_start[i]].ast_expr : p.default_expr.get();
      expr_info ai = has_arg ? check_expr(ce, c_exp) : in_tmpl([&] { return check_default_arg_expr(ce, c_exp); });
      if (!ok()) return false;
      if (c_exp != UINT32_MAX && ai.type_id != c_exp) {
        fail(ce->loc, "const parameter '" + p.name + "' type mismatch");
        return false;
      }
      if (!ai.is_const_int && !ai.is_const_float && !ai.is_const_bool && !ai.is_const_str) {
        fail(ce->loc, "argument for 'const' parameter '" + p.name + "' must be a compile-time constant");
        return false;
      }
      ct_consts[p.name] = {ai.type_id, ai.const_int, ai.const_float, ai.const_bool, ai.is_const_str, ai.const_str};
      arg_checked[i] = true;
      if (ai.is_const_int) key += "C" + std::to_string(ai.type_id) + "_" + std::to_string(ai.const_int) + ",";
      else if (ai.is_const_bool) key += "B" + std::to_string(ai.const_bool ? 1 : 0) + ",";
      else if (ai.is_const_str) key += "S" + const_str_key(ai.const_str) + ",";
      else key += "F" + std::to_string(ai.const_float) + ",";
    }
  }

  // Pass 2: Deduce concrete types for nested infer patterns (`view(T : type)`, `array(T : type, N : const usize)`, ...)
  // and `any` / interface-constrained parameters
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    const auto &p = tmpl.params[i];
    if (arg_checked[i] || p.is_vaargs) continue;
    bool is_exp_def = (arg_start[i] < eargs.size() && !eargs[arg_start[i]].is_spread &&
                       eargs[arg_start[i]].ast_expr &&
                       eargs[arg_start[i]].ast_expr->kind == expr_kind::default_arg_expr);
    bool has_arg = (arg_start[i] < eargs.size()) && !is_exp_def;
    if (is_exp_def) used_default = true;
    if (has_infer_pattern(p.type.get())) {
      if (!has_arg) {
        fail(call_expr->loc, "cannot omit parameter '" + p.name + "' with nested type inference");
        return false;
      }
      const auto &ea = eargs[arg_start[i]];
      uint32_t act_tid = 0;
      if (ea.is_spread) {
        act_tid = ea.spread_tid;
      } else {
        expr_info ai = check_expr(ea.ast_expr, UINT32_MAX);
        if (!ok()) return false;
        act_tid = ai.type_id;
      }
      if (!in_tmpl([&] { return match_type_pattern(p.type.get(), act_tid, ct_types, ct_consts, ea.ast_expr->loc); })) {
        if (ok()) {
          fail(ea.ast_expr->loc, "argument of type '" + res_.types[act_tid].name +
                                 "' does not match pattern for parameter '" + p.name + "'");
        }
        return false;
      }
      uint32_t pt = in_tmpl([&] { return resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts); });
      if (!ok()) return false;
      if (!ea.is_spread && !p.is_this) {
        if (!prepare_arg_coercion(ea.ast_expr, act_tid, pt)) return false;
      }
      param_types[p.name] = pt;
      arg_checked[i] = true;
      continue;
    }
    if (is_iface_constraint_type(p.type.get())) {
      uint32_t hint = UINT32_MAX;
      if (tmpl.ret_type && tmpl.ret_type->kind == type_expr_kind::as_param &&
          tmpl.ret_type->name == p.name) {
        hint = expected_tid;
      }
      uint32_t act_tid = 0;
      const expr *ae_loc = call_expr;
      if (has_arg && eargs[arg_start[i]].is_spread) {
        act_tid = eargs[arg_start[i]].spread_tid;
        ae_loc = eargs[arg_start[i]].ast_expr;
      } else {
        const expr *ae = has_arg ? eargs[arg_start[i]].ast_expr : p.default_expr.get();
        ae_loc = ae;
        expr_info ai = has_arg ? check_expr(ae, hint) : in_tmpl([&] { return check_default_arg_expr(ae, hint); });
        if (!ok()) return false;
        act_tid = ai.type_id;
        if (has_arg && !prepare_assignment_coercion(ae, act_tid, act_tid)) return false;
      }
      if (!type_satisfies_constraint(act_tid, p.type.get(), &ct_types, &ct_consts)) {
        fail(ae_loc->loc,
             "type '" + res_.types[act_tid].name + "' does not satisfy constraint for parameter '" + p.name + "'");
        return false;
      }
      param_types[p.name] = act_tid;
      arg_checked[i] = true;
    }
  }

  // Include inferred ct_types / ct_consts deterministically in specialization key
  {
    std::vector<std::string> tnames;
    for (const auto &[k, _] : ct_types) tnames.push_back(k);
    std::sort(tnames.begin(), tnames.end());
    for (const auto &k : tnames) key += "IT:" + k + "=" + std::to_string(ct_types.at(k)) + ",";
    std::vector<std::string> cnames;
    for (const auto &[k, _] : ct_consts) cnames.push_back(k);
    std::sort(cnames.begin(), cnames.end());
    for (const auto &k : cnames) key += "IC:" + k + "=" + std::to_string(ct_consts.at(k).int_val) + ",";
  }

  // Pass 3: Resolve and check remaining runtime parameters (including `vaargs`!)
  uint32_t va_tuple_tid = 0;
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    const auto &p = tmpl.params[i];
    if (arg_checked[i]) continue;
    if (p.is_vaargs) {
      bool is_constraint = is_iface_constraint_type(p.type.get());
      uint32_t fixed_pt = UINT32_MAX;
      if (!is_constraint) {
        fixed_pt = in_tmpl([&] { return resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts); });
        if (!ok()) return false;
      }
      std::vector<uint32_t> elem_tids;
      for (size_t k = 0; k < arg_cnt[i]; ++k) {
        const auto &ea = eargs[arg_start[i] + k];
        uint32_t act_tid = 0;
        if (ea.is_spread) {
          act_tid = ea.spread_tid;
        } else {
          expr_info ai = check_expr(ea.ast_expr, is_constraint ? UINT32_MAX : fixed_pt);
          if (!ok()) return false;
          act_tid = ai.type_id;
        }
        uint32_t elem_dst = 0;
        if (is_constraint) {
          if (!type_satisfies_constraint(act_tid, p.type.get(), &ct_types, &ct_consts)) {
            fail(ea.ast_expr->loc, "vaargs element '" + res_.types[act_tid].name +
                                   "' does not satisfy constraint for '" + p.name + "'");
            return false;
          }
          elem_dst = act_tid;
        } else {
          if (!types_assignable(act_tid, fixed_pt)) {
            fail(ea.ast_expr->loc, "vaargs element type mismatch for '" + p.name +
                                   "': expected " + res_.types[fixed_pt].name +
                                   ", got " + res_.types[act_tid].name);
            return false;
          }
          elem_dst = fixed_pt;
        }
        elem_tids.push_back(elem_dst);
        if (ea.is_spread) {
          if (!check_spread_argument(ea, elem_dst)) return false;
          va_srcs.push_back({call_arg_source::kind_t::spread_field, ea.elem_idx, ea.spread_field,
                             act_tid, nullptr, false});
        } else {
          va_srcs.push_back({call_arg_source::kind_t::expr_arg, ea.elem_idx, 0,
                             act_tid, nullptr, false});
        }
      }
      va_tuple_tid = intern_tuple_type(elem_tids);
      param_types[p.name] = va_tuple_tid;
      arg_checked[i] = true;
      continue;
    }

    uint32_t pt = in_tmpl([&] { return resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts); });
    if (!ok()) return false;
    bool is_exp_def = (arg_start[i] < eargs.size() && !eargs[arg_start[i]].is_spread &&
                       eargs[arg_start[i]].ast_expr &&
                       eargs[arg_start[i]].ast_expr->kind == expr_kind::default_arg_expr);
    bool has_arg = (arg_start[i] < eargs.size()) && !is_exp_def;
    if (is_exp_def) used_default = true;
    if (!has_arg && !p.default_expr) {
      fail(call_expr->loc, "parameter '" + p.name + "' has no default value");
      return false;
    }
    if (has_arg && eargs[arg_start[i]].is_spread) {
      const auto &ea = eargs[arg_start[i]];
      if (!types_assignable(ea.spread_tid, pt)) {
        fail(ea.ast_expr->loc,
             "spread argument type mismatch for parameter '" + p.name + "' calling '" + cname +
             "': expected " + res_.types[pt].name + ", got " + res_.types[ea.spread_tid].name);
        return false;
      }
    } else {
      const expr *ae = has_arg ? eargs[arg_start[i]].ast_expr : p.default_expr.get();
      expr_info ai = has_arg ? check_expr(ae, pt) : in_tmpl([&] { return check_default_arg_expr(ae, pt); });
      if (!ok()) return false;
      if (!types_assignable(ai.type_id, pt)) {
        fail(ae->loc,
             "argument type mismatch for parameter '" + p.name + "' calling '" + cname +
             "': expected " + res_.types[pt].name + ", got " + res_.types[ai.type_id].name);
        return false;
      }

      if (has_arg && !p.is_this) {
        if (!prepare_arg_coercion(ae, ai.type_id, pt)) return false;
      }
    }
    param_types[p.name] = pt;
    arg_checked[i] = true;
  }

  // Collect runtime parameters and finalize canonical specialization key
  std::vector<sem_param> rt_params;
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    const auto &p = tmpl.params[i];
    if (p.is_type_param || p.is_vatypes || p.is_const) continue;
    uint32_t pt = param_types.at(p.name);
    if (p.is_vaargs) {
      out_ei.va_param_slot = static_cast<uint32_t>(rt_params.size());
      out_ei.va_arg_start = static_cast<uint32_t>(arg_start[i]);
      out_ei.va_arg_count = static_cast<uint32_t>(arg_cnt[i]);
      out_ei.va_tuple_tid = va_tuple_tid;
      rt_indices.push_back(UINT32_MAX); // sentinel: packed from va_arg_start..
      rt_is_mut.push_back(false);
      call_srcs.push_back({call_arg_source::kind_t::va_pack, UINT32_MAX, 0, va_tuple_tid, nullptr, false});
    } else {
      bool by_ptr = p.is_this;
      bool is_exp_def = (arg_start[i] < eargs.size() && !eargs[arg_start[i]].is_spread &&
                         eargs[arg_start[i]].ast_expr &&
                         eargs[arg_start[i]].ast_expr->kind == expr_kind::default_arg_expr);
      bool has_arg = (arg_start[i] < eargs.size()) && !is_exp_def;
      rt_indices.push_back(has_arg ? eargs[arg_start[i]].elem_idx : UINT32_MAX);
      rt_is_mut.push_back(by_ptr);
      if (!has_arg) {
        call_srcs.push_back({call_arg_source::kind_t::default_arg, UINT32_MAX, 0, pt, p.default_expr.get(), by_ptr});
      } else if (eargs[arg_start[i]].is_spread) {
        const auto &ea = eargs[arg_start[i]];
        if (!by_ptr && !check_spread_argument(ea, pt)) return false;
        call_srcs.push_back({call_arg_source::kind_t::spread_field, ea.elem_idx, ea.spread_field,
                             ea.spread_tid, nullptr, by_ptr});
      } else {
        call_srcs.push_back({call_arg_source::kind_t::expr_arg, eargs[arg_start[i]].elem_idx, 0,
                             pt, nullptr, by_ptr});
      }
    }
    rt_params.push_back({p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()});
    key += "P" + std::to_string(pt) + ",";
  }

  uint32_t ret_tid = in_tmpl([&] { return resolve_type(tmpl.ret_type.get(), "", &param_types, 0, nullptr, nullptr,
                                  &ct_types, &ct_consts); });
  if (!ok()) return false;

  size_t mono_idx = 0;
  auto cit = mono_cache_.find(key);
  if (cit != mono_cache_.end()) {
    mono_idx = cit->second;
  } else {
    sem_fn sf;
    std::string full = tmpl.ns_prefix.empty() ? tmpl.name : (tmpl.ns_prefix + "::" + tmpl.name);
    sf.source_name = full + "__s" + std::to_string(mono_cache_.size());
    sf.elf_symbol = "__ta_m_" + sanitize_sym(ast_.module_name) + "__mono_" + sanitize_sym(sf.source_name);
    sf.params = std::move(rt_params);
    sf.ret_type_id = ret_tid;
    sf.is_pure = tmpl.is_pure;
    sf.is_unsafe = tmpl.is_unsafe;
    if (!ensure_body(tmpl)) return false;
    sf.body = &tmpl.body;
    sf.ct_types = std::move(ct_types);
    sf.ct_consts = std::move(ct_consts);
    sf.inst_name = cname;
    sf.inst_caller = cur_fn_sym_;
    if (auto dit = decl_scope_.find(&tmpl); dit != decl_scope_.end()) {
      sf.src_scope = dit->second;
      const std::string &pfx = src_scopes_[sf.src_scope];
      sf.decl_module = pfx.substr(0, pfx.size() - 2);
    }
    sf.inst_loc = call_expr->loc;
    sf.inst_file = loc_file(call_expr->loc);
    if (!validate_pure_signature(sf, call_expr->loc)) return false;
    mono_idx = res_.functions.size();
    res_.functions.push_back(std::move(sf));
    mono_cache_[key] = mono_idx;
  }

  out_ei.type_id = res_.functions[mono_idx].ret_type_id;
  out_ei.resolved_symbol = res_.functions[mono_idx].elf_symbol;
  out_ei.runtime_arg_indices = std::move(rt_indices);
  out_ei.runtime_arg_is_mut = std::move(rt_is_mut);
  if (used_spread || used_default) {
    out_ei.call_args = std::move(call_srcs);
    out_ei.va_pack_elems = std::move(va_srcs);
  }
  return true;
}


bool analyzer::overload_arg_better(const overload_arg_rank &a, const overload_arg_rank &b) const {
  if (a.tier != b.tier) return a.tier > b.tier;
  if (a.sub_tier != b.sub_tier) return a.sub_tier > b.sub_tier;
  if (a.tier == 4 && !a.iface_name.empty() && !b.iface_name.empty() && a.iface_name != b.iface_name) {
    auto it = iface_ancestors_.find(a.iface_name);
    if (it != iface_ancestors_.end() && it->second.count(b.iface_name) > 0) return true;
  }
  return false;
}


bool analyzer::overload_candidate_better(const overload_candidate &a, const overload_candidate &b) const {
  if (a.arg_ranks.size() != b.arg_ranks.size()) return false;
  bool strictly_better = false;
  for (size_t i = 0; i < a.arg_ranks.size(); ++i) {
    if (overload_arg_better(b.arg_ranks[i], a.arg_ranks[i])) return false;
    if (overload_arg_better(a.arg_ranks[i], b.arg_ranks[i])) strictly_better = true;
  }
  if (strictly_better) return true;
  if (!a.is_template && b.is_template) return true;
  return false;
}


int analyzer::concrete_arg_tier(const expr *ae, uint32_t actual_tid, uint32_t param_tid) const {
  if (actual_tid == param_tid) {
    if (ae->kind == expr_kind::int_lit && param_tid == tid_i32_) return 6;
    if (ae->kind == expr_kind::float_lit && param_tid == tid_f64_) return 6;
    return 5;
  }
  return 3; // implicit coercion (e.g. class -> runtime I, T -> variant(T, ...))
}


bool analyzer::probe_concrete_overload(size_t fn_idx, const expr *call_expr, overload_candidate &out_cand) {
  const auto sf = res_.functions[fn_idx];
  std::string saved_err = res_.error;
  auto saved_scopes = scopes_;
  std::vector<expanded_call_arg> eargs;
  bool used_spread = false;
  if (!expand_call_args(call_expr, eargs, used_spread)) {
    res_.error = std::move(saved_err);
    scopes_ = std::move(saved_scopes);
    return false;
  }
  size_t min_req = sf.params.size();
  while (min_req > 0 && sf.params[min_req - 1].default_expr != nullptr) min_req--;
  if (eargs.size() < min_req || eargs.size() > sf.params.size()) {
    res_.error = std::move(saved_err);
    scopes_ = std::move(saved_scopes);
    return false;
  }
  overload_candidate cand;
  cand.is_template = false;
  cand.concrete_idx = fn_idx;
  cand.arg_ranks.resize(eargs.size());
  bool viable = true;
  for (size_t i = 0; i < eargs.size(); ++i) {
    uint32_t pt = sf.params[i].type_id;
    if (eargs[i].is_spread) {
      if (!types_assignable(eargs[i].spread_tid, pt)) { viable = false; break; }
      cand.arg_ranks[i] = {eargs[i].spread_tid == pt ? 5 : 3, ""};
    } else if (eargs[i].ast_expr && eargs[i].ast_expr->kind == expr_kind::default_arg_expr) {
      if (!sf.params[i].default_expr) { viable = false; break; }
      cand.arg_ranks[i] = {5, ""};
    } else {
      const expr *ae = eargs[i].ast_expr;
      expr_info ai = check_expr(ae, pt);
      if (!ok() || !types_assignable(ai.type_id, pt)) { viable = false; break; }
      cand.arg_ranks[i] = {concrete_arg_tier(ae, ai.type_id, pt), ""};
    }
  }
  res_.error = std::move(saved_err);
  scopes_ = std::move(saved_scopes);
  if (!viable) return false;
  out_cand = std::move(cand);
  return true;
}


bool analyzer::probe_template_overload(const fn_decl &tmpl, const expr *call_expr,
                             uint32_t expected_tid, overload_candidate &out_cand) {
  std::string saved_err = res_.error;
  auto saved_scopes = scopes_;
  std::vector<expanded_call_arg> eargs;
  bool used_spread = false;
  if (!expand_call_args(call_expr, eargs, used_spread)) {
    res_.error = std::move(saved_err);
    scopes_ = std::move(saved_scopes);
    return false;
  }
  int va_idx = -1;
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    if (tmpl.params[i].is_vaargs || tmpl.params[i].is_vatypes) va_idx = static_cast<int>(i);
  }
  if (va_idx < 0) {
    size_t min_req = tmpl.params.size();
    while (min_req > 0 &&
           (tmpl.params[min_req - 1].default_expr != nullptr ||
            tmpl.params[min_req - 1].default_type != nullptr)) {
      min_req--;
    }
    if (eargs.size() < min_req || eargs.size() > tmpl.params.size()) {
      res_.error = std::move(saved_err);
      scopes_ = std::move(saved_scopes);
      return false;
    }
  } else {
    if (eargs.size() + 1 < tmpl.params.size()) {
      res_.error = std::move(saved_err);
      scopes_ = std::move(saved_scopes);
      return false;
    }
  }

  size_t va_cnt = (va_idx >= 0) ? (eargs.size() - (tmpl.params.size() - 1)) : 0;
  std::vector<size_t> arg_start(tmpl.params.size(), 0);
  std::vector<size_t> arg_cnt(tmpl.params.size(), 1);
  size_t pos = 0;
  for (size_t i = 0; i < tmpl.params.size(); ++i) {
    arg_start[i] = pos;
    arg_cnt[i] = (static_cast<int>(i) == va_idx) ? va_cnt : 1;
    pos += arg_cnt[i];
  }

  std::unordered_map<std::string, uint32_t> ct_types;
  std::unordered_map<std::string, ct_const_val> ct_consts;
  std::unordered_map<std::string, uint32_t> param_types;
  std::vector<bool> arg_checked(tmpl.params.size(), false);
  overload_candidate cand;
  cand.is_template = true;
  cand.tmpl = &tmpl;
  cand.arg_ranks.resize(eargs.size());

  bool viable = true;
  // Pass 1: type / vatypes / const
  for (size_t i = 0; i < tmpl.params.size() && viable; ++i) {
    const auto &p = tmpl.params[i];
    bool has_arg = (arg_start[i] < eargs.size());
    if (p.is_vatypes) {
      std::vector<uint32_t> vtids;
      for (size_t k = 0; k < arg_cnt[i]; ++k) {
        uint32_t tid = resolve_expr_as_type(eargs[arg_start[i] + k].ast_expr);
        if (!ok()) { viable = false; break; }
        vtids.push_back(tid);
        cand.arg_ranks[arg_start[i] + k] = {0, ""};
      }
      if (!viable) break;
      ct_types[p.name] = intern_tuple_type(vtids);
      arg_checked[i] = true;
    } else if (p.is_type_param) {
      uint32_t tid = has_arg
                         ? resolve_expr_as_type(eargs[arg_start[i]].ast_expr)
                         : resolve_type(p.default_type.get(), "", &param_types, 0, nullptr, nullptr,
                                        &ct_types, &ct_consts);
      if (!ok()) { viable = false; break; }
      ct_types[p.name] = tid;
      arg_checked[i] = true;
      if (has_arg) cand.arg_ranks[arg_start[i]] = {5, ""};
    } else if (p.is_const) {
      uint32_t c_exp = UINT32_MAX;
      if (p.type && p.type->kind != type_expr_kind::any_t) {
        c_exp = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) { viable = false; break; }
      }
      const expr *ce = has_arg ? eargs[arg_start[i]].ast_expr : p.default_expr.get();
      expr_info ai = has_arg ? check_expr(ce, c_exp) : check_default_arg_expr(ce, c_exp);
      if (!ok() || (c_exp != UINT32_MAX && ai.type_id != c_exp) ||
          (!ai.is_const_int && !ai.is_const_float && !ai.is_const_bool && !ai.is_const_str)) {
        viable = false;
        break;
      }
      ct_consts[p.name] = {ai.type_id, ai.const_int, ai.const_float, ai.const_bool, ai.is_const_str, ai.const_str};
      arg_checked[i] = true;
      if (has_arg) cand.arg_ranks[arg_start[i]] = {5, ""};
    }
  }

  // Pass 2: nested infer patterns + interface / number / any constraints
  for (size_t i = 0; i < tmpl.params.size() && viable; ++i) {
    const auto &p = tmpl.params[i];
    if (arg_checked[i] || p.is_vaargs) continue;
    bool is_exp_def = (arg_start[i] < eargs.size() && !eargs[arg_start[i]].is_spread &&
                       eargs[arg_start[i]].ast_expr &&
                       eargs[arg_start[i]].ast_expr->kind == expr_kind::default_arg_expr);
    bool has_arg = (arg_start[i] < eargs.size()) && !is_exp_def;
    if (has_infer_pattern(p.type.get())) {
      if (!has_arg) { viable = false; break; }
      uint32_t act_tid = 0;
      if (eargs[arg_start[i]].is_spread) {
        act_tid = eargs[arg_start[i]].spread_tid;
      } else {
        expr_info ai = check_expr(eargs[arg_start[i]].ast_expr, UINT32_MAX);
        if (!ok()) { viable = false; break; }
        act_tid = ai.type_id;
      }
      if (!match_type_pattern(p.type.get(), act_tid, ct_types, ct_consts, eargs[arg_start[i]].ast_expr->loc)) {
        viable = false;
        break;
      }
      uint32_t pt = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
      if (!ok()) { viable = false; break; }
      param_types[p.name] = pt;
      arg_checked[i] = true;
      cand.arg_ranks[arg_start[i]] = {4, "", 0};
      continue;
    }
    if (is_iface_constraint_type(p.type.get())) {
      uint32_t hint = UINT32_MAX;
      if (tmpl.ret_type && tmpl.ret_type->kind == type_expr_kind::as_param &&
          tmpl.ret_type->name == p.name) {
        hint = expected_tid;
      }
      uint32_t act_tid = 0;
      if (has_arg && eargs[arg_start[i]].is_spread) {
        act_tid = eargs[arg_start[i]].spread_tid;
      } else {
        const expr *ae = has_arg ? eargs[arg_start[i]].ast_expr : p.default_expr.get();
        expr_info ai = has_arg ? check_expr(ae, hint) : check_default_arg_expr(ae, hint);
        if (!ok()) { viable = false; break; }
        act_tid = ai.type_id;
      }
      if (!type_satisfies_constraint(act_tid, p.type.get(), &ct_types, &ct_consts)) {
        viable = false;
        break;
      }
      param_types[p.name] = act_tid;
      arg_checked[i] = true;
      if (has_arg) {
        if (p.type->kind == type_expr_kind::any_t) {
          cand.arg_ranks[arg_start[i]] = {1, "", 0};
        } else if (p.type->kind == type_expr_kind::fn_any_t) {
          cand.arg_ranks[arg_start[i]] = {1, "", 1};
        } else if (p.type->kind == type_expr_kind::named && is_numeric_iface_name(p.type->name)) {
          int sub = (p.type->name == "number") ? 0 : (p.type->name == "integral" ? 1 : 2);
          cand.arg_ranks[arg_start[i]] = {2, "", sub};
        } else {
          std::string iname = resolve_iface_type_name(p.type.get(), &ct_types, &ct_consts);
          if (!ok()) { viable = false; break; }
          cand.arg_ranks[arg_start[i]] = {4, iname, 0};
        }
      }
    }
  }

  // Pass 3: remaining concrete & vaargs params
  for (size_t i = 0; i < tmpl.params.size() && viable; ++i) {
    const auto &p = tmpl.params[i];
    if (arg_checked[i]) continue;
    if (p.is_vaargs) {
      bool is_constraint = is_iface_constraint_type(p.type.get());
      uint32_t fixed_pt = UINT32_MAX;
      if (!is_constraint) {
        fixed_pt = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) { viable = false; break; }
      }
      std::vector<uint32_t> elem_tids;
      for (size_t k = 0; k < arg_cnt[i]; ++k) {
        const auto &ea = eargs[arg_start[i] + k];
        uint32_t atid = 0;
        if (ea.is_spread) {
          atid = ea.spread_tid;
        } else {
          expr_info ai = check_expr(ea.ast_expr, is_constraint ? UINT32_MAX : fixed_pt);
          if (!ok()) { viable = false; break; }
          atid = ai.type_id;
        }
        if (is_constraint) {
          if (!type_satisfies_constraint(atid, p.type.get(), &ct_types, &ct_consts)) {
            viable = false;
            break;
          }
          elem_tids.push_back(atid);
        } else {
          if (!types_assignable(atid, fixed_pt)) { viable = false; break; }
          elem_tids.push_back(fixed_pt);
        }
        cand.arg_ranks[arg_start[i] + k] = {0, ""};
      }
      if (!viable) break;
      param_types[p.name] = intern_tuple_type(elem_tids);
      arg_checked[i] = true;
      continue;
    }
    uint32_t pt = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
    if (!ok()) { viable = false; break; }
    bool has_arg = (arg_cnt[i] == 1);
    if (has_arg && eargs[arg_start[i]].is_spread) {
      if (!types_assignable(eargs[arg_start[i]].spread_tid, pt)) { viable = false; break; }
      cand.arg_ranks[arg_start[i]] = {eargs[arg_start[i]].spread_tid == pt ? 5 : 3, ""};
    } else {
      const expr *ae = has_arg ? eargs[arg_start[i]].ast_expr : p.default_expr.get();
      if (!ae) { viable = false; break; }
      expr_info ai = has_arg ? check_expr(ae, pt) : check_default_arg_expr(ae, pt);
      if (!ok() || !types_assignable(ai.type_id, pt)) { viable = false; break; }
      if (has_arg) {
        cand.arg_ranks[arg_start[i]] = {concrete_arg_tier(ae, ai.type_id, pt), ""};
      }
    }
    param_types[p.name] = pt;
    arg_checked[i] = true;
  }

  res_.error = std::move(saved_err);
  scopes_ = std::move(saved_scopes);
  if (!viable) return false;
  out_cand = std::move(cand);
  return true;
}


expr_info analyzer::check_concrete_fn_call(size_t fn_idx, const std::string &cname, const expr *e) {
  expr_info ei{};
  res_.functions[fn_idx].is_used = true;
  const auto sf = res_.functions[fn_idx];
  if (cur_fn_is_pure_ && !sf.is_pure) {
    fail(e->loc, "pure function cannot call non-pure function '" + cname + "'");
    return ei;
  }
  if (sf.is_unsafe && unsafe_depth_ == 0) {
    fail(e->loc, "calling unsafe function '" + cname + "' requires an 'unsafe' block or 'unsafe fn'");
    return ei;
  }
  std::vector<expanded_call_arg> eargs;
  bool used_spread = false;
  if (!expand_call_args(e, eargs, used_spread)) return ei;
  size_t min_req = sf.params.size();
  while (min_req > 0 && sf.params[min_req - 1].default_expr != nullptr) min_req--;
  if (eargs.size() < min_req || eargs.size() > sf.params.size()) {
    fail(e->loc, "wrong argument count calling '" + cname + "'");
    return ei;
  }
  bool used_default = (eargs.size() < sf.params.size());
  std::vector<call_arg_source> call_srcs;
  std::vector<call_effect_arg> effects;
  for (size_t i = 0; i < sf.params.size(); ++i) {
    uint32_t pt = sf.params[i].type_id;
    bool want_ref_mut = (res_.types[pt].kind == sem_type_kind::ref_t && res_.types[pt].is_mut_ref);
    bool by_ptr = param_passed_by_ptr(sf.params[i], sf);
    bool is_exp_def = (i < eargs.size() && !eargs[i].is_spread &&
                       eargs[i].ast_expr && eargs[i].ast_expr->kind == expr_kind::default_arg_expr);
    if (is_exp_def) used_default = true;
    if (i < eargs.size() && !is_exp_def) {
      const auto &ea = eargs[i];
      if (ea.is_spread) {
        if (!types_assignable(ea.spread_tid, pt)) {
          fail(ea.ast_expr->loc, "argument " + std::to_string(i) + " type mismatch calling '" +
                                 cname + "': expected " + res_.types[pt].name +
                                 ", got " + res_.types[ea.spread_tid].name);
          return ei;
        }
        if (!by_ptr && !check_spread_argument(ea, pt)) return ei;
        call_srcs.push_back({call_arg_source::kind_t::spread_field, ea.elem_idx, ea.spread_field,
                             ea.spread_tid, nullptr, by_ptr});
        ei.runtime_arg_indices.push_back(ea.elem_idx);
        ei.runtime_arg_is_mut.push_back(by_ptr);
      } else {
        bool prev_mlc = in_mut_lvalue_ctx_;
        if (want_ref_mut) in_mut_lvalue_ctx_ = true;
        expr_info ai = check_expr(ea.ast_expr, pt);
        in_mut_lvalue_ctx_ = prev_mlc;
        if (!ok()) return ei;
        if (!types_assignable(ai.type_id, pt)) {
          fail(ea.ast_expr->loc, "argument " + std::to_string(i) + " type mismatch calling '" +
                                 cname + "': expected " + res_.types[pt].name +
                                 ", got " + res_.types[ai.type_id].name);
          return ei;
        }
        if (!by_ptr) {
          if (!prepare_arg_coercion(ea.ast_expr, ai.type_id, pt)) return ei;
        }
        effects.push_back({ea.ast_expr, pt,
                           want_ref_mut ||
                               (res_.types[pt].kind == sem_type_kind::view_t && res_.types[pt].is_mut_view)});
        call_srcs.push_back({call_arg_source::kind_t::expr_arg, ea.elem_idx, 0,
                             ai.type_id, nullptr, by_ptr});
        ei.runtime_arg_indices.push_back(ea.elem_idx);
        ei.runtime_arg_is_mut.push_back(by_ptr);
      }
    } else {
      const expr *def_e = sf.params[i].default_expr;
      if (!def_e) {
        fail(e->loc, "parameter '" + sf.params[i].name + "' of '" + cname + "' has no default value");
        return ei;
      }
      expr_info di = check_default_arg_expr(def_e, pt);
      if (!ok()) return ei;
      if (!types_assignable(di.type_id, pt)) {
        fail(def_e->loc, "default value type mismatch for parameter '" + sf.params[i].name + "'");
        return ei;
      }
      call_srcs.push_back({call_arg_source::kind_t::default_arg, UINT32_MAX, 0, pt, def_e, by_ptr});
      ei.runtime_arg_indices.push_back(UINT32_MAX);
      ei.runtime_arg_is_mut.push_back(by_ptr);
    }
  }
  {
    std::string ra = call_result_alloc(effects, sf.ret_type_id);
    if (!ra.empty() && !bind_alloc_result(e, ra)) return ei;
  }
  if (used_spread || used_default) {
    ei.call_args = std::move(call_srcs);
  }
  ei.type_id = sf.ret_type_id;
  ei.resolved_symbol = sf.elf_symbol;
  return record_expr(e, ei);
}


bool analyzer::resolve_allocator_service(source_loc loc) {
  if (!res_.alloc_fn_sym.empty() && !res_.free_fn_sym.empty()) return true;

  size_t alloc_idx = SIZE_MAX;
  size_t free_idx = SIZE_MAX;

  auto try_pair = [&](const std::string &a_name, const std::string &f_name) -> bool {
    auto ait = fn_overloads_.find(a_name);
    auto fit = fn_overloads_.find(f_name);
    if (ait != fn_overloads_.end() && !ait->second.empty() &&
        fit != fn_overloads_.end() && !fit->second.empty()) {
      alloc_idx = ait->second[0];
      free_idx = fit->second[0];
      return true;
    }
    return false;
  };

  if (!try_pair("alloc::allocate", "alloc::free")) {
    for (const auto &[k, idxs] : fn_overloads_) {
      if (idxs.empty()) continue;
      const std::string suf = "::allocate";
      if (k.size() > suf.size() && k.compare(k.size() - suf.size(), suf.size(), suf) == 0) {
        std::string pfx = k.substr(0, k.size() - suf.size());
        if (try_pair(k, pfx + "::free")) break;
      }
    }
  }
  if (alloc_idx == SIZE_MAX) {
    try_pair("allocate", "free");
  }

  if (alloc_idx == SIZE_MAX || free_idx == SIZE_MAX) {
    fail(loc, "heap allocation (unique/shared) requires an allocator service exporting "
              "allocate(usize, usize) : variant(pointer, error) and free(pointer, usize, usize) : error");
    return false;
  }

  auto &af = res_.functions[alloc_idx];
  auto &ff = res_.functions[free_idx];

  bool alloc_ok = (af.params.size() == 2 &&
                   af.params[0].type_id == tid_usize_ && !af.params[0].is_mut &&
                   af.params[1].type_id == tid_usize_ && !af.params[1].is_mut &&
                   res_.types[af.ret_type_id].kind == sem_type_kind::variant_t &&
                   res_.types[af.ret_type_id].variant_alts.size() == 2 &&
                   find_variant_alt(af.ret_type_id, tid_ptr_) >= 0 &&
                   find_variant_alt(af.ret_type_id, tid_err_) >= 0);
  if (!alloc_ok) {
    fail(loc, "allocator 'allocate' signature must be (usize, usize) : variant(pointer, error)");
    return false;
  }

  bool free_ok = (ff.params.size() == 3 &&
                  ff.params[0].type_id == tid_ptr_ && !ff.params[0].is_mut &&
                  ff.params[1].type_id == tid_usize_ && !ff.params[1].is_mut &&
                  ff.params[2].type_id == tid_usize_ && !ff.params[2].is_mut &&
                  ff.ret_type_id == tid_err_);
  if (!free_ok) {
    fail(loc, "allocator 'free' signature must be (pointer, usize, usize) : error");
    return false;
  }

  af.is_used = true;
  ff.is_used = true;
  res_.alloc_fn_sym = af.elf_symbol;
  res_.free_fn_sym = ff.elf_symbol;
  res_.alloc_ret_tid = af.ret_type_id;
  return true;
}


} // namespace ta_comp
