// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema.hpp"

#include <algorithm>
#include <cstdlib>
#include <set>

namespace ta_comp {

bool is_signed_int(sem_type_kind k) {
  return k == sem_type_kind::i8 || k == sem_type_kind::i16 ||
         k == sem_type_kind::i32 || k == sem_type_kind::i64 ||
         k == sem_type_kind::isize;
}

bool is_unsigned_int(sem_type_kind k) {
  return k == sem_type_kind::u8 || k == sem_type_kind::u16 ||
         k == sem_type_kind::u32 || k == sem_type_kind::u64 ||
         k == sem_type_kind::usize || k == sem_type_kind::error_t;
}

bool is_int_type(sem_type_kind k) {
  return is_signed_int(k) || is_unsigned_int(k);
}

bool is_float_type(sem_type_kind k) {
  return k == sem_type_kind::f32 || k == sem_type_kind::f64;
}

bool is_numeric_type(sem_type_kind k) {
  return is_int_type(k) || is_float_type(k);
}

namespace {

uint32_t round_up(uint32_t v, uint32_t align) {
  return (v + align - 1u) & ~(align - 1u);
}

std::string sanitize_sym(const std::string &s) {
  std::string out;
  out.reserve(s.size());
  for (char c : s) {
    if (c == ':') out.push_back('_');
    else out.push_back(c);
  }
  return out;
}

struct flat_iface {
  std::string name;
  std::vector<sem_field> fields;
  struct method_sig {
    std::string name;
    bool receiver_mut = false;
    std::vector<uint32_t> param_types;
    uint32_t ret_type = 0;
  };
  std::vector<method_sig> methods;
};

struct var_binding {
  uint32_t type_id = 0;
  bool is_mut = false;
  bool is_const_int = false;
  int64_t const_int = 0;
  bool is_const_float = false;
  double const_float = 0.0;
  bool is_const_bool = false;
  bool const_bool = false;
};

class analyzer {
public:
  analyzer(const module_ast &ast, bool include_tests)
      : ast_(ast), include_tests_(include_tests) {}

  sema_result run() {
    res_.module_name = ast_.module_name;
    init_builtin_types();

    // 1. Register using aliases
    for (const auto &u : ast_.usings) {
      if (using_map_.count(u.alias)) {
        fail(u.loc, "duplicate using alias: " + u.alias);
        return std::move(res_);
      }
      using_map_[u.alias] = u.target.get();
    }

    // 2. Pre-register class names (so methods & self references resolve)
    for (const auto &c : ast_.classes) {
      if (named_types_.count(c.name)) {
        fail(c.loc, "duplicate class definition: " + c.name);
        return std::move(res_);
      }
      sem_type st;
      st.kind = sem_type_kind::class_t;
      st.name = c.name;
      st.abi_profile = c.abi_profile;
      uint32_t tid = static_cast<uint32_t>(res_.types.size());
      res_.types.push_back(st);
      named_types_[c.name] = tid;
    }

    // 3. Flatten interfaces (with inheritance & duplicate-signature merging)
    for (const auto &iface : ast_.interfaces) {
      iface_ast_[iface.name] = &iface;
    }
    for (const auto &iface : ast_.interfaces) {
      std::set<std::string> visiting;
      if (!flatten_interface(iface.name, visiting)) return std::move(res_);
    }

    // 4. Populate class fields (explicit or expanded via `from I`) and compute layout
    for (const auto &c : ast_.classes) {
      uint32_t tid = named_types_.at(c.name);
      if (!c.from_iface.empty()) {
        auto it = flat_ifaces_.find(c.from_iface);
        if (it == flat_ifaces_.end()) {
          fail(c.loc, "unknown interface in 'from': " + c.from_iface);
          return std::move(res_);
        }
        res_.types[tid].fields = it->second.fields;
      } else {
        for (const auto &f : c.fields) {
          uint32_t ftid = resolve_type(f.type.get(), c.name);
          if (!ok()) return std::move(res_);
          res_.types[tid].fields.push_back({f.name, ftid, 0, f.is_mut});
        }
      }
      compute_struct_layout(res_.types[tid]);
    }

    // 5. Register all concrete functions, class methods, impl methods, and generic `number` templates
    for (const auto &f : ast_.functions) {
      if (!register_function(f, "")) return std::move(res_);
    }
    for (const auto &c : ast_.classes) {
      for (const auto &m : c.methods) {
        if (!register_function(m, c.name)) return std::move(res_);
      }
    }
    for (const auto &im : ast_.impls) {
      if (!named_types_.count(im.class_name)) {
        fail(im.loc, "impl for unknown class: " + im.class_name);
        return std::move(res_);
      }
      for (const auto &m : im.methods) {
        if (!register_function(m, im.class_name)) return std::move(res_);
      }
    }

    // 6. Apply re-exports inside `export v1 abi(std) { detail::helper }`
    for (const auto &rx : ast_.reexports) {
      auto it = fn_by_name_.find(rx.target_name);
      if (it == fn_by_name_.end()) {
        fail(rx.loc, "unknown symbol in export block: " + rx.target_name);
        return std::move(res_);
      }
      auto &sf = res_.functions[it->second];
      sf.export_block = rx.block_name;
      sf.export_abi = rx.abi_profile;
      sf.export_name = rx.target_name;
    }

    // 7. Verify interface contracts for `class C : I` and `class C from I`
    for (const auto &c : ast_.classes) {
      std::vector<std::string> req_ifaces = c.ifaces;
      if (!c.from_iface.empty()) req_ifaces.push_back(c.from_iface);
      for (const auto &iname : req_ifaces) {
        if (!verify_class_implements(c, iname)) return std::move(res_);
      }
    }

    // 8. Register test blocks (when compiling with include_tests)
    if (include_tests_) {
      for (size_t i = 0; i < ast_.tests.size(); ++i) {
        sem_fn tf;
        tf.source_name = "__ta_test_" + std::to_string(i);
        tf.elf_symbol = tf.source_name;
        tf.export_block = "ta_test";
        tf.export_abi = "std";
        tf.export_name = tf.source_name;
        tf.ret_type_id = tid_u32_;
        tf.body = &ast_.tests[i].body;
        tf.is_test = true;
        tf.test_title = ast_.tests[i].name;
        res_.functions.push_back(std::move(tf));
      }
    }

    // 9. Type-check and constant-fold all function bodies (note: loop index may grow
    //    as generic `number`/`as` templates get monomorphized on demand!)
    for (size_t idx = 0; idx < res_.functions.size(); ++idx) {
      if (!check_function_body(idx)) return std::move(res_);
    }

    return std::move(res_);
  }

private:
  const module_ast &ast_;
  bool include_tests_ = false;
  sema_result res_;

  // Builtin type IDs
  uint32_t tid_unit_ = 0, tid_bool_ = 1, tid_i8_ = 2, tid_u8_ = 3;
  uint32_t tid_i16_ = 4, tid_u16_ = 5, tid_i32_ = 6, tid_u32_ = 7;
  uint32_t tid_i64_ = 8, tid_u64_ = 9, tid_f32_ = 10, tid_f64_ = 11;
  uint32_t tid_usize_ = 12, tid_isize_ = 13, tid_ptr_ = 14, tid_err_ = 15;

  std::unordered_map<std::string, uint32_t> named_types_;
  std::unordered_map<std::string, const type_expr *> using_map_;
  std::unordered_map<std::string, const interface_decl *> iface_ast_;
  std::unordered_map<std::string, flat_iface> flat_ifaces_;

  std::unordered_map<std::string, size_t> fn_by_name_; // full name -> res_.functions index
  std::unordered_map<std::string, const fn_decl *> generic_fns_;
  std::unordered_map<std::string, size_t> mono_cache_; // "name#tid" -> res_.functions index
  std::unordered_map<std::string, size_t> methods_;    // "Class::method" -> res_.functions index

  // Active function checking state
  std::string cur_fn_sym_;
  std::string cur_owner_class_;
  uint32_t cur_ret_type_ = 0;
  bool cur_is_test_ = false;
  int loop_depth_ = 0;
  std::vector<std::unordered_map<std::string, var_binding>> scopes_;

  bool ok() const { return res_.error.empty(); }

  void fail(source_loc loc, const std::string &msg) {
    if (res_.error.empty()) {
      res_.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) + ": " + msg;
    }
  }

  void init_builtin_types() {
    auto add = [&](sem_type_kind k, const char *n, uint32_t sz, uint32_t al) -> uint32_t {
      uint32_t id = static_cast<uint32_t>(res_.types.size());
      sem_type t;
      t.kind = k;
      t.name = n;
      t.size = sz;
      t.align = al;
      res_.types.push_back(t);
      named_types_[n] = id;
      return id;
    };
    tid_unit_  = add(sem_type_kind::unit, "unit", 0, 1);
    tid_bool_  = add(sem_type_kind::bool_t, "bool", 1, 1);
    tid_i8_    = add(sem_type_kind::i8, "i8", 1, 1);
    tid_u8_    = add(sem_type_kind::u8, "u8", 1, 1);
    tid_i16_   = add(sem_type_kind::i16, "i16", 2, 2);
    tid_u16_   = add(sem_type_kind::u16, "u16", 2, 2);
    tid_i32_   = add(sem_type_kind::i32, "i32", 4, 4);
    tid_u32_   = add(sem_type_kind::u32, "u32", 4, 4);
    tid_i64_   = add(sem_type_kind::i64, "i64", 8, 8);
    tid_u64_   = add(sem_type_kind::u64, "u64", 8, 8);
    tid_f32_   = add(sem_type_kind::f32, "f32", 4, 4);
    tid_f64_   = add(sem_type_kind::f64, "f64", 8, 8);
    tid_usize_ = add(sem_type_kind::usize, "usize", 8, 8);
    tid_isize_ = add(sem_type_kind::isize, "isize", 8, 8);
    tid_ptr_   = add(sem_type_kind::pointer, "pointer", 8, 8);
    tid_err_   = add(sem_type_kind::error_t, "error", 4, 4);
  }

  void compute_struct_layout(sem_type &st) {
    uint32_t off = 0;
    uint32_t max_align = 1;
    for (auto &f : st.fields) {
      const auto &ft = res_.types[f.type_id];
      uint32_t al = ft.align ? ft.align : 1u;
      if (al > max_align) max_align = al;
      off = round_up(off, al);
      f.offset = off;
      off += ft.size;
    }
    st.align = max_align;
    st.size = st.fields.empty() ? 0u : round_up(off, max_align);
  }

  uint32_t intern_tuple_type(const std::vector<uint32_t> &elem_tids) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind != sem_type_kind::tuple_t) continue;
      if (res_.types[i].fields.size() != elem_tids.size()) continue;
      bool same = true;
      for (size_t k = 0; k < elem_tids.size(); ++k) {
        if (res_.types[i].fields[k].type_id != elem_tids[k]) {
          same = false;
          break;
        }
      }
      if (same) return i;
    }
    sem_type t;
    t.kind = sem_type_kind::tuple_t;
    t.name = "{";
    for (size_t k = 0; k < elem_tids.size(); ++k) {
      if (k > 0) t.name += ",";
      t.name += res_.types[elem_tids[k]].name;
      t.fields.push_back({std::to_string(k), elem_tids[k], 0, false});
    }
    t.name += "}";
    compute_struct_layout(t);
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t resolve_type(const type_expr *te, const std::string &self_class,
                        const std::unordered_map<std::string, uint32_t> *param_types = nullptr,
                        int depth = 0) {
    if (!te) return tid_unit_;
    if (depth > 32) {
      fail(te->loc, "cyclic type alias");
      return tid_unit_;
    }

    if (te->kind == type_expr_kind::as_param) {
      if (param_types) {
        auto it = param_types->find(te->name);
        if (it != param_types->end()) return it->second;
      }
      fail(te->loc, "unknown parameter in 'as " + te->name + "'");
      return tid_unit_;
    }

    if (te->kind == type_expr_kind::tuple) {
      std::vector<uint32_t> elems;
      for (const auto &a : te->args) {
        elems.push_back(resolve_type(a.get(), self_class, param_types, depth + 1));
        if (!ok()) return tid_unit_;
      }
      return intern_tuple_type(elems);
    }

    if (te->kind == type_expr_kind::view && te->args.size() == 1) {
      // abi(std) view(T) = { ptr : pointer, len : usize }
      return intern_tuple_type({tid_ptr_, tid_usize_});
    }

    if (te->kind == type_expr_kind::unique && te->args.size() == 1) {
      // abi(std) unique T = { ptr : pointer, deleter : pointer }
      return intern_tuple_type({tid_ptr_, tid_ptr_});
    }

    if (te->kind == type_expr_kind::named) {
      if (te->name == "self") {
        if (self_class.empty() || !named_types_.count(self_class)) {
          fail(te->loc, "'self' used outside class/interface context");
          return tid_unit_;
        }
        return named_types_.at(self_class);
      }
      auto uit = using_map_.find(te->name);
      if (uit != using_map_.end()) {
        return resolve_type(uit->second, self_class, param_types, depth + 1);
      }
      auto nit = named_types_.find(te->name);
      if (nit != named_types_.end()) {
        return nit->second;
      }
      fail(te->loc, "unknown type: " + te->name);
      return tid_unit_;
    }

    fail(te->loc, "unsupported type construct in v0");
    return tid_unit_;
  }

  bool flatten_interface(const std::string &name, std::set<std::string> &visiting) {
    if (flat_ifaces_.count(name)) return true;
    auto it = iface_ast_.find(name);
    if (it == iface_ast_.end()) {
      fail({}, "unknown interface: " + name);
      return false;
    }
    if (visiting.count(name)) {
      fail(it->second->loc, "cyclic interface inheritance: " + name);
      return false;
    }
    visiting.insert(name);

    flat_iface fi;
    fi.name = name;
    const interface_decl *ast = it->second;

    auto add_field_checked = [&](const sem_field &nf, source_loc loc) -> bool {
      for (const auto &ef : fi.fields) {
        if (ef.name == nf.name) {
          if (ef.type_id != nf.type_id || ef.is_mut != nf.is_mut) {
            fail(loc, "conflicting inherited field '" + nf.name + "' in interface " + name);
            return false;
          }
          return true; // identical field merged (diamond inheritance)
        }
      }
      fi.fields.push_back(nf);
      return true;
    };

    auto add_method_checked = [&](const flat_iface::method_sig &nm, source_loc loc) -> bool {
      for (const auto &em : fi.methods) {
        if (em.name == nm.name) {
          if (em.receiver_mut != nm.receiver_mut || em.param_types != nm.param_types ||
              em.ret_type != nm.ret_type) {
            fail(loc, "conflicting inherited method '" + nm.name + "' in interface " + name);
            return false;
          }
          return true;
        }
      }
      fi.methods.push_back(nm);
      return true;
    };

    for (const auto &p : ast->parents) {
      if (!flatten_interface(p, visiting)) return false;
      const auto &pf = flat_ifaces_.at(p);
      for (const auto &f : pf.fields) {
        if (!add_field_checked(f, ast->loc)) return false;
      }
      for (const auto &m : pf.methods) {
        if (!add_method_checked(m, ast->loc)) return false;
      }
    }

    for (const auto &f : ast->fields) {
      uint32_t ftid = resolve_type(f.type.get(), "");
      if (!ok()) return false;
      if (!add_field_checked({f.name, ftid, 0, f.is_mut}, f.loc)) return false;
    }

    for (const auto &m : ast->methods) {
      flat_iface::method_sig ms;
      ms.name = m.name;
      for (const auto &p : m.params) {
        if (p.is_this) {
          ms.receiver_mut = p.is_mut;
        } else {
          uint32_t pt = resolve_type(p.type.get(), "");
          if (!ok()) return false;
          ms.param_types.push_back(pt);
        }
      }
      ms.ret_type = resolve_type(m.ret_type.get(), "");
      if (!ok()) return false;
      if (!add_method_checked(ms, m.loc)) return false;
    }

    visiting.erase(name);
    flat_ifaces_[name] = std::move(fi);
    return true;
  }

  bool is_generic_number_fn(const fn_decl &f) const {
    for (const auto &p : f.params) {
      if (p.type && p.type->kind == type_expr_kind::named && p.type->name == "number") {
        return true;
      }
    }
    return false;
  }

  bool register_function(const fn_decl &f, const std::string &owner_class) {
    if (is_generic_number_fn(f)) {
      std::string full = f.ns_prefix.empty() ? f.name : (f.ns_prefix + "::" + f.name);
      generic_fns_[full] = &f;
      return true;
    }

    sem_fn sf;
    sf.owner_class = owner_class;
    sf.source_name = owner_class.empty()
                         ? (f.ns_prefix.empty() ? f.name : (f.ns_prefix + "::" + f.name))
                         : (owner_class + "::" + f.name);
    sf.export_block = f.export_block;
    sf.export_abi = f.export_abi;
    sf.export_name = sf.source_name;
    sf.elf_symbol = sanitize_sym(sf.source_name);
    sf.body = &f.body;

    // Implicit `this : mut self` for methods inside `class` that omit explicit `this`
    bool has_explicit_this = !f.params.empty() && f.params[0].is_this;
    if (!owner_class.empty() && !has_explicit_this) {
      sf.params.push_back({"this", named_types_.at(owner_class), true, true});
    }

    std::unordered_map<std::string, uint32_t> pmap;
    for (const auto &p : f.params) {
      uint32_t pt = resolve_type(p.type.get(), owner_class, &pmap);
      if (!ok()) return false;
      sf.params.push_back({p.name, pt, p.is_mut, p.is_this});
      pmap[p.name] = pt;
    }
    sf.ret_type_id = resolve_type(f.ret_type.get(), owner_class, &pmap);
    if (!ok()) return false;

    size_t idx = res_.functions.size();
    res_.functions.push_back(std::move(sf));
    if (owner_class.empty()) {
      fn_by_name_[res_.functions[idx].source_name] = idx;
    } else {
      methods_[res_.functions[idx].source_name] = idx;
    }
    return true;
  }

  bool verify_class_implements(const class_decl &c, const std::string &iface_name) {
    auto it = flat_ifaces_.find(iface_name);
    if (it == flat_ifaces_.end()) {
      fail(c.loc, "unknown interface: " + iface_name);
      return false;
    }
    const auto &ct = res_.types[named_types_.at(c.name)];
    const auto &fi = it->second;

    for (const auto &req_f : fi.fields) {
      bool found = false;
      for (const auto &cf : ct.fields) {
        if (cf.name == req_f.name && cf.type_id == req_f.type_id) {
          found = true;
          break;
        }
      }
      if (!found) {
        fail(c.loc, "class '" + c.name + "' missing required field '" + req_f.name +
                    "' from interface '" + iface_name + "'");
        return false;
      }
    }

    for (const auto &req_m : fi.methods) {
      std::string key = c.name + "::" + req_m.name;
      auto mit = methods_.find(key);
      if (mit == methods_.end()) {
        fail(c.loc, "class '" + c.name + "' missing required method '" + req_m.name +
                    "' from interface '" + iface_name + "'");
        return false;
      }
      const auto &sm = res_.functions[mit->second];
      std::vector<uint32_t> non_this_params;
      for (const auto &p : sm.params) {
        if (!p.is_this) non_this_params.push_back(p.type_id);
      }
      if (non_this_params != req_m.param_types || sm.ret_type_id != req_m.ret_type) {
        fail(c.loc, "method '" + key + "' signature does not match interface '" + iface_name + "'");
        return false;
      }
    }
    return true;
  }

  size_t instantiate_number_fn(const fn_decl &tmpl, uint32_t concrete_tid, source_loc call_loc) {
    std::string full = tmpl.ns_prefix.empty() ? tmpl.name : (tmpl.ns_prefix + "::" + tmpl.name);
    std::string key = full + "#" + std::to_string(concrete_tid);
    auto cit = mono_cache_.find(key);
    if (cit != mono_cache_.end()) return cit->second;

    if (!is_numeric_type(res_.types[concrete_tid].kind)) {
      fail(call_loc, "type '" + res_.types[concrete_tid].name + "' does not satisfy 'number'");
      return 0;
    }

    sem_fn sf;
    sf.source_name = full + "__" + res_.types[concrete_tid].name;
    sf.elf_symbol = sanitize_sym(sf.source_name);
    sf.body = &tmpl.body;

    std::unordered_map<std::string, uint32_t> pmap;
    for (const auto &p : tmpl.params) {
      uint32_t pt = 0;
      if (p.type && p.type->kind == type_expr_kind::named && p.type->name == "number") {
        pt = concrete_tid;
      } else {
        pt = resolve_type(p.type.get(), "", &pmap);
        if (!ok()) return 0;
      }
      sf.params.push_back({p.name, pt, p.is_mut, p.is_this});
      pmap[p.name] = pt;
    }
    sf.ret_type_id = resolve_type(tmpl.ret_type.get(), "", &pmap);
    if (!ok()) return 0;

    size_t idx = res_.functions.size();
    res_.functions.push_back(std::move(sf));
    mono_cache_[key] = idx;
    return idx;
  }

  // ---- Body type checking & constant folding ----

  var_binding *lookup_var(const std::string &name) {
    for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
      auto fit = it->find(name);
      if (fit != it->end()) return &fit->second;
    }
    return nullptr;
  }

  bool check_function_body(size_t fn_idx) {
    // Copy metadata fields before body checking (res_.functions may reallocate on mono!)
    cur_fn_sym_ = res_.functions[fn_idx].elf_symbol;
    cur_owner_class_ = res_.functions[fn_idx].owner_class;
    cur_ret_type_ = res_.functions[fn_idx].ret_type_id;
    cur_is_test_ = res_.functions[fn_idx].is_test;
    const auto *body = res_.functions[fn_idx].body;
    auto params = res_.functions[fn_idx].params;

    scopes_.clear();
    scopes_.emplace_back();
    for (const auto &p : params) {
      scopes_.back()[p.name] = {p.type_id, p.is_mut, false, 0, false, 0.0, false, false};
    }

    if (body) {
      for (const auto &s : *body) {
        if (!check_stmt(s.get())) return false;
      }
    }
    return true;
  }

  bool check_block(const std::vector<stmt_ptr> &stmts) {
    scopes_.emplace_back();
    for (const auto &s : stmts) {
      if (!check_stmt(s.get())) return false;
    }
    scopes_.pop_back();
    return true;
  }

  bool check_stmt(const stmt *s) {
    switch (s->kind) {
      case stmt_kind::var_decl: {
        uint32_t expected = 0;
        bool has_explicit = (s->type != nullptr);
        if (has_explicit) {
          expected = resolve_type(s->type.get(), cur_owner_class_);
          if (!ok()) return false;
        }
        expr_info ei = check_expr(s->expr1.get(), has_explicit ? expected : UINT32_MAX);
        if (!ok()) return false;
        if (has_explicit && ei.type_id != expected) {
          fail(s->loc, "type mismatch in declaration of '" + s->name + "': expected " +
                       res_.types[expected].name + ", got " + res_.types[ei.type_id].name);
          return false;
        }
        uint32_t vtid = has_explicit ? expected : ei.type_id;
        res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = vtid;
        var_binding vb{};
        vb.type_id = vtid;
        vb.is_mut = s->is_mut;
        if (!s->is_mut) {
          vb.is_const_int = ei.is_const_int;
          vb.const_int = ei.const_int;
          vb.is_const_float = ei.is_const_float;
          vb.const_float = ei.const_float;
          vb.is_const_bool = ei.is_const_bool;
          vb.const_bool = ei.const_bool;
        }
        scopes_.back()[s->name] = vb;
        return true;
      }

      case stmt_kind::tuple_destr: {
        expr_info ei = check_expr(s->expr1.get(), UINT32_MAX);
        if (!ok()) return false;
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
          si.destr_type_ids.push_back(ft);
          if (s->names[i] != "_") {
            scopes_.back()[s->names[i]] = {ft, false, false, 0, false, 0.0, false, false};
          }
        }
        res_.fn_stmt_info[cur_fn_sym_][s] = std::move(si);
        return true;
      }

      case stmt_kind::assign: {
        if (!check_lvalue_mutable(s->expr1.get())) return false;
        expr_info li = check_expr(s->expr1.get(), UINT32_MAX);
        if (!ok()) return false;
        expr_info ri = check_expr(s->expr2.get(), li.type_id);
        if (!ok()) return false;
        if (li.type_id != ri.type_id) {
          fail(s->loc, "type mismatch in assignment: " + res_.types[li.type_id].name +
                       " vs " + res_.types[ri.type_id].name);
          return false;
        }
        return true;
      }

      case stmt_kind::expr_stmt:
        check_expr(s->expr1.get(), UINT32_MAX);
        return ok();

      case stmt_kind::return_stmt: {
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
        expr_info ei = check_expr(s->expr1.get(), cur_ret_type_);
        if (!ok()) return false;
        if (ei.type_id != cur_ret_type_) {
          fail(s->loc, "return type mismatch: expected " + res_.types[cur_ret_type_].name +
                       ", got " + res_.types[ei.type_id].name);
          return false;
        }
        return true;
      }

      case stmt_kind::if_stmt: {
        expr_info ci = check_expr(s->expr1.get(), tid_bool_);
        if (!ok()) return false;
        if (ci.type_id != tid_bool_) {
          fail(s->expr1->loc, "if condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
          return false;
        }
        if (!check_block(s->body)) return false;
        if (!s->else_body.empty() && !check_block(s->else_body)) return false;
        return true;
      }

      case stmt_kind::while_stmt: {
        expr_info ci = check_expr(s->expr1.get(), tid_bool_);
        if (!ok()) return false;
        if (ci.type_id != tid_bool_) {
          fail(s->expr1->loc, "while condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
          return false;
        }
        loop_depth_++;
        bool r = check_block(s->body);
        loop_depth_--;
        return r;
      }

      case stmt_kind::for_range: {
        expr_info si = check_expr(s->expr1.get(), UINT32_MAX);
        if (!ok()) return false;
        if (!is_int_type(res_.types[si.type_id].kind)) {
          fail(s->expr1->loc, "for range start must be integer");
          return false;
        }
        expr_info ei = check_expr(s->expr2.get(), si.type_id);
        if (!ok()) return false;
        if (ei.type_id != si.type_id) {
          fail(s->expr2->loc, "for range bounds must have matching integer types");
          return false;
        }
        res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = si.type_id;
        scopes_.emplace_back();
        scopes_.back()[s->name] = {si.type_id, false, false, 0, false, 0.0, false, false};
        loop_depth_++;
        bool r = true;
        for (const auto &bs : s->body) {
          if (!check_stmt(bs.get())) { r = false; break; }
        }
        loop_depth_--;
        scopes_.pop_back();
        return r;
      }

      case stmt_kind::do_block:
        return check_block(s->body);

      case stmt_kind::break_stmt:
      case stmt_kind::continue_stmt:
        if (loop_depth_ == 0) {
          fail(s->loc, "break/continue outside loop");
          return false;
        }
        return true;
    }
    return true;
  }

  bool check_lvalue_mutable(const expr *e) {
    if (e->kind == expr_kind::ident) {
      auto *vb = lookup_var(e->text);
      if (!vb) {
        fail(e->loc, "unknown variable: " + e->text);
        return false;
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
      return check_lvalue_mutable(e->lhs.get());
    }
    fail(e->loc, "expression is not assignable");
    return false;
  }

  expr_info record_expr(const expr *e, const expr_info &ei) {
    res_.fn_expr_info[cur_fn_sym_][e] = ei;
    return ei;
  }

  expr_info check_expr(const expr *e, uint32_t expected_tid) {
    expr_info ei{};

    switch (e->kind) {
      case expr_kind::int_lit: {
        uint32_t tid = tid_i32_;
        if (expected_tid != UINT32_MAX && is_int_type(res_.types[expected_tid].kind)) {
          tid = expected_tid;
        }
        ei.type_id = tid;
        ei.is_const_int = true;
        ei.const_int = static_cast<int64_t>(e->int_val);
        return record_expr(e, ei);
      }

      case expr_kind::float_lit: {
        uint32_t tid = tid_f64_;
        if (expected_tid != UINT32_MAX && is_float_type(res_.types[expected_tid].kind)) {
          tid = expected_tid;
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

      case expr_kind::this_expr: {
        auto *vb = lookup_var("this");
        if (!vb) {
          fail(e->loc, "'this' used outside method");
          return ei;
        }
        ei.type_id = vb->type_id;
        return record_expr(e, ei);
      }

      case expr_kind::ident: {
        auto *vb = lookup_var(e->text);
        if (vb) {
          ei.type_id = vb->type_id;
          ei.is_const_int = vb->is_const_int;
          ei.const_int = vb->const_int;
          ei.is_const_float = vb->is_const_float;
          ei.const_float = vb->const_float;
          ei.is_const_bool = vb->is_const_bool;
          ei.const_bool = vb->const_bool;
          return record_expr(e, ei);
        }
        // Inside a class method, allow direct unqualified field access
        if (!cur_owner_class_.empty()) {
          const auto &ct = res_.types[named_types_.at(cur_owner_class_)];
          for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
            if (ct.fields[fi].name == e->text) {
              ei.type_id = ct.fields[fi].type_id;
              ei.field_index = fi;
              ei.resolved_symbol = "__implicit_this_field";
              return record_expr(e, ei);
            }
          }
        }
        fail(e->loc, "unknown identifier: " + e->text);
        return ei;
      }

      case expr_kind::tuple_lit: {
        // Explicit class construction via tuple conversion when expected_tid is a class
        if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::class_t) {
          const auto &ct = res_.types[expected_tid];
          if (e->elems.empty()) {
            // Default zero-initialized construction: `v : my_class = {}` or `f({})`
            ei.type_id = expected_tid;
            ei.is_tuple_ctor = true;
            return record_expr(e, ei);
          }
          if (e->elems.size() != ct.fields.size()) {
            fail(e->loc, "tuple constructor arity mismatch for class '" + ct.name + "'");
            return ei;
          }
          for (size_t i = 0; i < e->elems.size(); ++i) {
            expr_info ai = check_expr(e->elems[i].get(), ct.fields[i].type_id);
            if (!ok()) return ei;
            if (ai.type_id != ct.fields[i].type_id) {
              fail(e->elems[i]->loc, "field '" + ct.fields[i].name + "' type mismatch in tuple constructor");
              return ei;
            }
          }
          ei.type_id = expected_tid;
          ei.is_tuple_ctor = true;
          return record_expr(e, ei);
        }

        // Default construction for scalar from `{}` when expected_tid is scalar
        if (e->elems.empty() && expected_tid != UINT32_MAX) {
          ei.type_id = expected_tid;
          ei.is_tuple_ctor = true;
          return record_expr(e, ei);
        }

        std::vector<uint32_t> elem_tids;
        for (size_t i = 0; i < e->elems.size(); ++i) {
          uint32_t sub_exp = UINT32_MAX;
          if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::tuple_t &&
              i < res_.types[expected_tid].fields.size()) {
            sub_exp = res_.types[expected_tid].fields[i].type_id;
          }
          expr_info ai = check_expr(e->elems[i].get(), sub_exp);
          if (!ok()) return ei;
          elem_tids.push_back(ai.type_id);
        }
        ei.type_id = intern_tuple_type(elem_tids);
        return record_expr(e, ei);
      }

      case expr_kind::unary: {
        expr_info li = check_expr(e->lhs.get(), expected_tid);
        if (!ok()) return ei;
        if (e->op == token_kind::minus) {
          if (!is_numeric_type(res_.types[li.type_id].kind)) {
            fail(e->loc, "unary '-' requires numeric operand");
            return ei;
          }
          ei.type_id = li.type_id;
          if (li.is_const_int) { ei.is_const_int = true; ei.const_int = -li.const_int; }
          if (li.is_const_float) { ei.is_const_float = true; ei.const_float = -li.const_float; }
          return record_expr(e, ei);
        }
        if (e->op == token_kind::bang) {
          if (li.type_id != tid_bool_) {
            fail(e->loc, "unary '!' requires explicit 'bool' operand");
            return ei;
          }
          ei.type_id = tid_bool_;
          if (li.is_const_bool) { ei.is_const_bool = true; ei.const_bool = !li.const_bool; }
          return record_expr(e, ei);
        }
        fail(e->loc, "unsupported unary operator");
        return ei;
      }

      case expr_kind::binary: {
        bool is_cmp = (e->op == token_kind::eq_eq || e->op == token_kind::bang_eq ||
                       e->op == token_kind::lt || e->op == token_kind::lt_eq ||
                       e->op == token_kind::gt || e->op == token_kind::gt_eq);
        bool is_logic = (e->op == token_kind::amp_amp || e->op == token_kind::pipe_pipe);

        uint32_t lhs_exp = is_logic ? tid_bool_ : (is_cmp ? UINT32_MAX : expected_tid);
        expr_info li = check_expr(e->lhs.get(), lhs_exp);
        if (!ok()) return ei;

        // If LHS was an untyped literal and RHS has a concrete type, adapt; else pass li.type_id
        expr_info ri = check_expr(e->rhs.get(), is_logic ? tid_bool_ : li.type_id);
        if (!ok()) return ei;

        if (is_logic) {
          if (li.type_id != tid_bool_ || ri.type_id != tid_bool_) {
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

        if (li.type_id != ri.type_id) {
          // Allow untyped literal on LHS to adopt RHS concrete type
          if (e->lhs->kind == expr_kind::int_lit && is_int_type(res_.types[ri.type_id].kind)) {
            li = check_expr(e->lhs.get(), ri.type_id);
          } else if (e->lhs->kind == expr_kind::float_lit && is_float_type(res_.types[ri.type_id].kind)) {
            li = check_expr(e->lhs.get(), ri.type_id);
          } else {
            fail(e->loc, "binary operator requires matching explicit types: " +
                         res_.types[li.type_id].name + " vs " + res_.types[ri.type_id].name);
            return ei;
          }
        }

        if (is_cmp) {
          ei.type_id = tid_bool_;
          if (li.is_const_int && ri.is_const_int) {
            ei.is_const_bool = true;
            switch (e->op) {
              case token_kind::eq_eq:   ei.const_bool = li.const_int == ri.const_int; break;
              case token_kind::bang_eq: ei.const_bool = li.const_int != ri.const_int; break;
              case token_kind::lt:      ei.const_bool = li.const_int < ri.const_int; break;
              case token_kind::lt_eq:   ei.const_bool = li.const_int <= ri.const_int; break;
              case token_kind::gt:      ei.const_bool = li.const_int > ri.const_int; break;
              case token_kind::gt_eq:   ei.const_bool = li.const_int >= ri.const_int; break;
              default: break;
            }
          } else if (li.is_const_bool && ri.is_const_bool) {
            ei.is_const_bool = true;
            ei.const_bool = (e->op == token_kind::eq_eq) ? (li.const_bool == ri.const_bool)
                                                         : (li.const_bool != ri.const_bool);
          }
          return record_expr(e, ei);
        }

        if (!is_numeric_type(res_.types[li.type_id].kind)) {
          fail(e->loc, "arithmetic operator requires numeric operands");
          return ei;
        }
        ei.type_id = li.type_id;
        // Compile-time constant folding
        if (li.is_const_int && ri.is_const_int) {
          bool folded = true;
          int64_t a = li.const_int, b = ri.const_int, v = 0;
          switch (e->op) {
            case token_kind::plus:    v = a + b; break;
            case token_kind::minus:   v = a - b; break;
            case token_kind::star:    v = a * b; break;
            case token_kind::slash:   if (b != 0) v = a / b; else folded = false; break;
            case token_kind::percent: if (b != 0) v = a % b; else folded = false; break;
            case token_kind::amp:     v = a & b; break;
            case token_kind::pipe:    v = a | b; break;
            case token_kind::caret:   v = a ^ b; break;
            case token_kind::shl:     v = a << b; break;
            case token_kind::shr:     v = a >> b; break;
            default: folded = false; break;
          }
          if (folded) {
            ei.is_const_int = true;
            ei.const_int = v;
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

      case expr_kind::field: {
        expr_info li = check_expr(e->lhs.get(), UINT32_MAX);
        if (!ok()) return ei;
        const auto &lt = res_.types[li.type_id];
        if (lt.kind != sem_type_kind::class_t && lt.kind != sem_type_kind::tuple_t) {
          fail(e->loc, "field access on non-composite type " + lt.name);
          return ei;
        }
        for (uint32_t fi = 0; fi < lt.fields.size(); ++fi) {
          if (lt.fields[fi].name == e->text) {
            ei.type_id = lt.fields[fi].type_id;
            ei.field_index = fi;
            return record_expr(e, ei);
          }
        }
        fail(e->loc, "type '" + lt.name + "' has no field '" + e->text + "'");
        return ei;
      }

      case expr_kind::call: {
        // 1. Method call: obj.method(args...)
        if (e->lhs->kind == expr_kind::field) {
          expr_info obj_i = check_expr(e->lhs->lhs.get(), UINT32_MAX);
          if (!ok()) return ei;
          const auto &ot = res_.types[obj_i.type_id];
          if (ot.kind != sem_type_kind::class_t) {
            fail(e->loc, "method call on non-class type " + ot.name);
            return ei;
          }
          std::string mkey = ot.name + "::" + e->lhs->text;
          auto mit = methods_.find(mkey);
          if (mit == methods_.end()) {
            fail(e->loc, "unknown method '" + mkey + "'");
            return ei;
          }
          const auto sm = res_.functions[mit->second];
          if (sm.params.empty() || !sm.params[0].is_this) {
            fail(e->loc, "internal error: method missing receiver");
            return ei;
          }
          if (sm.params[0].is_mut && !check_lvalue_mutable(e->lhs->lhs.get())) {
            return ei;
          }
          if (e->elems.size() != sm.params.size() - 1) {
            fail(e->loc, "wrong argument count calling '" + mkey + "'");
            return ei;
          }
          for (size_t i = 0; i < e->elems.size(); ++i) {
            uint32_t pt = sm.params[i + 1].type_id;
            expr_info ai = check_expr(e->elems[i].get(), pt);
            if (!ok()) return ei;
            if (ai.type_id != pt) {
              fail(e->elems[i]->loc, "argument type mismatch calling '" + mkey + "'");
              return ei;
            }
          }
          ei.type_id = sm.ret_type_id;
          ei.is_method_call = true;
          ei.resolved_symbol = sm.elf_symbol;
          return record_expr(e, ei);
        }

        if (e->lhs->kind != expr_kind::ident) {
          fail(e->loc, "callee must be a function name, method, or scalar type cast");
          return ei;
        }
        const std::string &cname = e->lhs->text;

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

        // 3. Explicit scalar cast: `i64(x)`, `f64(x)`, `u32(x)`, `bool(x)` (including `using` aliases!)
        uint32_t cast_tid = UINT32_MAX;
        auto tit = named_types_.find(cname);
        if (tit != named_types_.end()) {
          cast_tid = tit->second;
        } else if (using_map_.count(cname)) {
          cast_tid = resolve_type(using_map_.at(cname), cur_owner_class_);
          if (!ok()) return ei;
        }
        if (cast_tid != UINT32_MAX &&
            (is_numeric_type(res_.types[cast_tid].kind) ||
             res_.types[cast_tid].kind == sem_type_kind::bool_t)) {
          if (e->elems.size() != 1) {
            fail(e->loc, "explicit cast '" + cname + "(...)' requires 1 argument");
            return ei;
          }
          expr_info ai = check_expr(e->elems[0].get(), UINT32_MAX);
          if (!ok()) return ei;
          if (!is_numeric_type(res_.types[ai.type_id].kind) &&
              res_.types[ai.type_id].kind != sem_type_kind::bool_t) {
            fail(e->loc, "cannot cast non-scalar type to " + cname);
            return ei;
          }
          ei.type_id = cast_tid;
          ei.is_scalar_cast = true;
          if (ai.is_const_int && is_int_type(res_.types[ei.type_id].kind)) {
            ei.is_const_int = true;
            ei.const_int = ai.const_int;
          } else if (ai.is_const_int && is_float_type(res_.types[ei.type_id].kind)) {
            ei.is_const_float = true;
            ei.const_float = static_cast<double>(ai.const_int);
          } else if (ai.is_const_float && is_int_type(res_.types[ei.type_id].kind)) {
            ei.is_const_int = true;
            ei.const_int = static_cast<int64_t>(ai.const_float);
          }
          return record_expr(e, ei);
        }

        // 4. Generic `number` + `as` function call (monomorphized on demand!)
        auto git = generic_fns_.find(cname);
        if (git != generic_fns_.end()) {
          const fn_decl *tmpl = git->second;
          if (e->elems.size() != tmpl->params.size()) {
            fail(e->loc, "wrong argument count calling generic '" + cname + "'");
            return ei;
          }
          // Deduce concrete `number` type from first `number` parameter
          uint32_t concrete_tid = UINT32_MAX;
          for (size_t i = 0; i < tmpl->params.size(); ++i) {
            if (tmpl->params[i].type && tmpl->params[i].type->kind == type_expr_kind::named &&
                tmpl->params[i].type->name == "number") {
              expr_info ai = check_expr(e->elems[i].get(), expected_tid);
              if (!ok()) return ei;
              concrete_tid = ai.type_id;
              break;
            }
          }
          size_t mono_idx = instantiate_number_fn(*tmpl, concrete_tid, e->loc);
          if (!ok()) return ei;
          const auto sm = res_.functions[mono_idx];
          for (size_t i = 0; i < e->elems.size(); ++i) {
            expr_info ai = check_expr(e->elems[i].get(), sm.params[i].type_id);
            if (!ok()) return ei;
            if (ai.type_id != sm.params[i].type_id) {
              fail(e->elems[i]->loc, "argument type mismatch in generic call '" + cname + "'");
              return ei;
            }
          }
          ei.type_id = sm.ret_type_id;
          ei.resolved_symbol = sm.elf_symbol;
          return record_expr(e, ei);
        }

        // 5. Regular concrete function call
        auto fit = fn_by_name_.find(cname);
        if (fit == fn_by_name_.end()) {
          fail(e->loc, "unknown function: " + cname);
          return ei;
        }
        const auto sf = res_.functions[fit->second];
        if (e->elems.size() != sf.params.size()) {
          fail(e->loc, "wrong argument count calling '" + cname + "'");
          return ei;
        }
        for (size_t i = 0; i < e->elems.size(); ++i) {
          uint32_t pt = sf.params[i].type_id;
          expr_info ai = check_expr(e->elems[i].get(), pt);
          if (!ok()) return ei;
          if (ai.type_id != pt) {
            fail(e->elems[i]->loc, "argument " + std::to_string(i) + " type mismatch calling '" +
                                   cname + "': expected " + res_.types[pt].name +
                                   ", got " + res_.types[ai.type_id].name);
            return ei;
          }
        }
        ei.type_id = sf.ret_type_id;
        ei.resolved_symbol = sf.elf_symbol;
        return record_expr(e, ei);
      }

      default:
        fail(e->loc, "unsupported expression in v0");
        return ei;
    }
  }
};

} // namespace

sema_result analyze_module(const module_ast &ast, bool include_tests) {
  analyzer a(ast, include_tests);
  return a.run();
}

} // namespace ta_comp
