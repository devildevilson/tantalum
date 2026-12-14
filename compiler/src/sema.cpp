// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"

#include <chrono>

namespace ta_comp {

bool is_signed_int(sem_type_kind k) {
  return k == sem_type_kind::i8 || k == sem_type_kind::i16 ||
         k == sem_type_kind::i32 || k == sem_type_kind::i64 ||
         k == sem_type_kind::i128 || k == sem_type_kind::isize;
}

bool is_unsigned_int(sem_type_kind k) {
  return k == sem_type_kind::u8 || k == sem_type_kind::u16 ||
         k == sem_type_kind::u32 || k == sem_type_kind::u64 ||
         k == sem_type_kind::u128 || k == sem_type_kind::usize ||
         k == sem_type_kind::error_t;
}

bool is_int_type(sem_type_kind k) {
  return is_signed_int(k) || is_unsigned_int(k);
}

bool is_char_type(sem_type_kind k) {
  return k == sem_type_kind::c8 || k == sem_type_kind::c16 || k == sem_type_kind::c32;
}

bool is_float_type(sem_type_kind k) {
  return k == sem_type_kind::f32 || k == sem_type_kind::f64;
}

bool is_numeric_type(sem_type_kind k) {
  return is_int_type(k) || is_float_type(k);
}


sema_result analyzer::run() {
  auto lap_start = std::chrono::steady_clock::now();
  auto lap = [&](const char *name) {
    const auto now = std::chrono::steady_clock::now();
    res_.phase_ms.emplace_back(name, std::chrono::duration<double, std::milli>(now - lap_start).count());
    lap_start = now;
  };
  res_.module_name = ast_.module_name;
  init_builtin_types();
  init_build_config();

  // 0a. Flatten top-level `const if` declarations against `ta::build`
  cur_fn_sym_ = "__top_level__";
  if (!flatten_top_level(ast_)) return std::move(res_);
  cur_fn_sym_.clear();

  // 0. Imports: each module once, its names reached through every alias; contracts bind blocks
  for (const auto *imp : flat_imports_) {
    const auto *src = find_source_module(imp->primary);
    direct_modules_.insert(src ? source_module_name(*src) : imp->primary);
  }
  if (!plan_bindings()) return std::move(res_);
  for (const auto *imp_p : flat_imports_) {
    const auto &imp = *imp_p;
    res_.module_imports.push_back(imp);
    if (!import_module(imp, (imp.alias.empty() ? imp.primary : imp.alias) + "::")) return std::move(res_);
  }

  lap("sema: imported modules");

  // 0.5. Exported declarations that live only in source: a binary contract names concrete
  // functions and types, never code for its client to compile.
  {
    auto note = [&](const std::string &blk, const std::string &what) {
      if (blk.empty() || blk == "ta_test") return;
      auto &list = res_.source_only_exports[blk];
      if (std::find(list.begin(), list.end(), what) == list.end()) list.push_back(what); // declared and defined
    };
    auto qual = [](const std::string &ns, const std::string &n) { return ns.empty() ? n : ns + "::" + n; };
    for (const auto *f : flat_functions_) {
      if (!f->owner_class.empty()) continue;
      if (f->is_const_fn) note(f->export_block, "const fn " + qual(f->ns_prefix, f->name));
      else if (is_template_fn(*f)) note(f->export_block, "template fn " + qual(f->ns_prefix, f->name));
    }
    for (const auto *c : flat_classes_) {
      const std::string cname = qual(c->ns_prefix, c->name);
      if (!c->template_params.empty()) {
        note(c->export_block, std::string(c->is_union ? "template union " : "template class ") + cname);
        continue;
      }
      for (const auto &m : c->methods) {
        if (m.is_const_fn) note(c->export_block, "const fn " + cname + "." + m.name);
        else if (is_template_fn(m)) note(c->export_block, "template fn " + cname + "." + m.name);
      }
    }
    for (const auto *i : flat_interfaces_) {
      if (!i->template_params.empty()) note(i->export_block, "template interface " + qual(i->ns_prefix, i->name));
    }
  }

  // 1. Register using aliases, const fn declarations & error declarations
  for (const auto *f_p : flat_functions_) {
    if (f_p->is_const_fn) {
      std::string full = f_p->ns_prefix.empty() ? f_p->name : (f_p->ns_prefix + "::" + f_p->name);
      if (const_fns_.count(full)) {
        fail(f_p->loc, "duplicate const fn declaration: " + full);
        return std::move(res_);
      }
      const_fns_[full] = f_p;
      if (!f_p->export_block.empty()) {
        const_fns_[f_p->export_block + "::" + full] = f_p;
      }
    }
  }
  for (const auto *u_p : flat_usings_) {
    const auto &u = *u_p;
    std::string uname = u.ns_prefix.empty() ? u.alias : (u.ns_prefix + "::" + u.alias);
    if (using_map_.count(uname)) {
      fail(u.loc, "duplicate using alias: " + uname);
      return std::move(res_);
    }
    using_map_[uname] = u.target.get();
    if (!u.export_block.empty()) {
      using_map_[u.export_block + "::" + uname] = u.target.get();
    }
  }
  for (size_t i = 0; i < flat_errors_.size(); ++i) {
    const auto &ed = *flat_errors_[i];
    std::string ename = ed.ns_prefix.empty() ? ed.path : (ed.ns_prefix + "::" + ed.path);
    if (error_by_name_.count(ename)) {
      fail(ed.loc, "duplicate error declaration: " + ename);
      return std::move(res_);
    }
    sem_error_def sed;
    sed.source_name = ename;
    sed.path = ename;
    sed.export_block = ed.export_block;
    sed.slot_symbol = "__ta_err_" + sanitize_sym(ast_.module_name) + "_" + std::to_string(i);
    size_t idx = res_.errors.size();
    res_.errors.push_back(std::move(sed));
    error_by_name_[ename] = idx;
    if (!ed.export_block.empty()) {
      error_by_name_[ed.export_block + "::" + ename] = idx;
    }
  }

  // 1.5. Register enums & enum flags
  if (!register_enum_decls()) return std::move(res_);

  // 1.6. Register module-level constants & compile-time lookup tables (`math::pi`, `crc::table`)
  if (!register_module_consts()) return std::move(res_);

  // 2. Pre-register concrete class names & store class templates
  for (const auto *c_p : flat_classes_) {
    const auto &c = *c_p;
    std::string cname = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
    if (!c.template_params.empty()) {
      class_templates_[cname] = &c;
      if (!c.export_block.empty()) {
        class_templates_[c.export_block + "::" + cname] = &c;
      }
      continue;
    }
    if (named_types_.count(cname)) {
      fail(c.loc, "duplicate class definition: " + cname);
      return std::move(res_);
    }
    sem_type st;
    st.kind = c.is_union ? sem_type_kind::union_t : sem_type_kind::class_t;
    st.name = cname;
    st.abi_profile = c.abi_profile;
    st.has_explicit_abi = c.has_explicit_abi;
    st.export_block = c.export_block;
    st.export_name = c.export_block.empty() ? "" : cname;
    uint32_t tid = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(st);
    named_types_[cname] = tid;
    if (!c.export_block.empty()) {
      named_types_[c.export_block + "::" + cname] = tid;
    }
  }

  // 3. Register interface templates & flatten concrete interfaces
  for (const auto *iface_p : flat_interfaces_) {
    const auto &iface = *iface_p;
    std::string iname = iface.ns_prefix.empty() ? iface.name : (iface.ns_prefix + "::" + iface.name);
    if (!iface.template_params.empty()) {
      iface_templates_[iname] = &iface;
      if (!iface.export_block.empty()) {
        iface_templates_[iface.export_block + "::" + iname] = &iface;
      }
      continue;
    }
    iface_ast_[iname] = &iface;
    if (!iface.export_block.empty()) {
      iface_ast_[iface.export_block + "::" + iname] = &iface;
    }
  }
  for (const auto *iface_p : flat_interfaces_) {
    const auto &iface = *iface_p;
    if (!iface.template_params.empty()) continue;
    std::string iname = iface.ns_prefix.empty() ? iface.name : (iface.ns_prefix + "::" + iface.name);
    std::set<std::string> visiting;
    if (!flatten_interface(iname, visiting)) return std::move(res_);
    uint32_t if_idx = register_sem_iface(iname, flat_ifaces_[iname], iface.export_block,
                                         iface.export_block.empty() ? "" : iname);
    if (!iface.export_block.empty()) {
      flat_ifaces_[iface.export_block + "::" + iname] = flat_ifaces_[iname];
      iface_idx_by_name_[iface.export_block + "::" + iname] = if_idx;
    }
  }

  // 3.5. Register template impl blocks BEFORE instantiating any template classes!
  for (const auto *im_p : flat_impls_) {
    const auto &im = *im_p;
    if (!im.template_params.empty()) {
      impl_templates_[im.class_name].push_back(&im);
    }
  }

  // 4. Populate concrete class/union fields (with topological inheritance order for `class Derived : Base`)
  {
    std::unordered_map<std::string, const class_decl *> cls_decl_map;
    for (const auto *c_p : flat_classes_) {
      if (!c_p->template_params.empty()) continue;
      std::string cname = c_p->ns_prefix.empty() ? c_p->name : (c_p->ns_prefix + "::" + c_p->name);
      cls_decl_map[cname] = c_p;
    }
    std::set<std::string> done_cls;
    std::set<std::string> visiting_cls;
    auto populate_cls = [&](auto &&self, const std::string &cname) -> bool {
      if (done_cls.count(cname)) return true;
      auto dit = cls_decl_map.find(cname);
      if (dit == cls_decl_map.end()) return true;
      if (visiting_cls.count(cname)) {
        fail(dit->second->loc, "cyclic class inheritance involving '" + cname + "'");
        return false;
      }
      visiting_cls.insert(cname);
      const auto &c = *dit->second;
      uint32_t tid = named_types_.at(cname);

      // Detect optional single base class among `c.ifaces` (`class Derived : Base, I1, I2`)
      uint32_t base_tid = UINT32_MAX;
      std::string base_name;
      for (const auto &itp : c.ifaces) {
        if (itp->kind == type_expr_kind::named) {
          auto btit = named_types_.find(itp->name);
          if (btit != named_types_.end()) {
            const auto &bt = res_.types[btit->second];
            if (bt.kind == sem_type_kind::union_t) {
              fail(itp->loc, "cannot inherit from union '" + itp->name + "'");
              return false;
            }
            if (bt.kind == sem_type_kind::class_t) {
              if (base_tid != UINT32_MAX) {
                fail(itp->loc, "multiple class inheritance is not supported ('" + cname + "')");
                return false;
              }
              base_tid = btit->second;
              base_name = bt.name;
            }
          }
        }
      }
      if (base_tid != UINT32_MAX) {
        if (!self(self, base_name)) return false;
        res_.types[tid].base_class_tid = base_tid;
        res_.types[tid].base_class_name = base_name;
        res_.types[tid].fields = res_.types[base_tid].fields;
        res_.types[tid].base_field_count = static_cast<uint32_t>(res_.types[base_tid].fields.size());
      }

      if (c.from_iface) {
        std::string iname = resolve_iface_type_name(c.from_iface.get(), nullptr, nullptr);
        if (!ok()) return false;
        auto it = flat_ifaces_.find(iname);
        if (it == flat_ifaces_.end()) {
          fail(c.loc, "unknown interface in 'from': " + iname);
          return false;
        }
        for (const auto &ff : it->second.fields) {
          res_.types[tid].fields.push_back(ff);
        }
      }
      for (const auto &f : c.fields) {
        uint32_t ftid = resolve_type(f.type.get(), cname);
        if (!ok()) return false;
        for (const auto &existing : res_.types[tid].fields) {
          if (existing.name == f.name) {
            fail(f.loc, "duplicate field '" + f.name + "' in '" + cname + "' (conflicts with base or earlier field)");
            return false;
          }
        }
        res_.types[tid].fields.push_back({f.name, ftid, 0, f.is_mut, false, f.default_expr.get()});
      }
      if (c.is_union) {
        compute_union_layout(res_.types[tid]);
      } else {
        compute_struct_layout(res_.types[tid]);
      }
      visiting_cls.erase(cname);
      done_cls.insert(cname);
      return true;
    };
    for (const auto *c_p : flat_classes_) {
      if (!c_p->template_params.empty()) continue;
      std::string cname = c_p->ns_prefix.empty() ? c_p->name : (c_p->ns_prefix + "::" + c_p->name);
      if (!populate_cls(populate_cls, cname)) return std::move(res_);
    }
  }

  // 5. Register all concrete functions, class methods, concrete impl methods, and templates
  for (const auto *f_p : flat_functions_) {
    if (!register_function(*f_p, "")) return std::move(res_);
  }
  for (const auto *c_p : flat_classes_) {
    const auto &c = *c_p;
    if (!c.template_params.empty()) continue;
    std::string cname = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
    for (const auto &m : c.methods) {
      if (!register_function(m, cname)) return std::move(res_);
    }
  }
  for (const auto *im_p : flat_impls_) {
    const auto &im = *im_p;
    if (!im.template_params.empty()) continue;
    auto tit = named_types_.find(im.class_name);
    if (im.class_name.rfind("flags(", 0) == 0 && im.class_name.back() == ')') {
      // `impl flags(E)`: the set type of E's flags
      auto eit = named_types_.find(im.class_name.substr(6, im.class_name.size() - 7));
      if (eit != named_types_.end() && res_.types[eit->second].kind == sem_type_kind::enum_t &&
          res_.types[eit->second].is_flags_enum) {
        uint32_t ftid = intern_flags_type(eit->second, im.loc);
        if (!ok()) return std::move(res_);
        named_types_[res_.types[ftid].name] = ftid;
        tit = named_types_.find(res_.types[ftid].name);
      }
    }
    // A class, an enum or a set of flags: its methods take the value as `this`
    // (`impl perm { fn format(...) }`).
    if (tit == named_types_.end() || (res_.types[tit->second].kind != sem_type_kind::class_t &&
                                      res_.types[tit->second].kind != sem_type_kind::enum_t &&
                                      res_.types[tit->second].kind != sem_type_kind::flags_t)) {
      fail(im.loc, "impl for unknown class or enum: " + im.class_name);
      return std::move(res_);
    }
    std::string canonical_cname = res_.types[tit->second].name;
    for (const auto &m : im.methods) {
      if (!register_function(m, canonical_cname)) return std::move(res_);
    }
  }

  // 5.5. Compute transitive drop/move properties (dtor, unique, shared), check unions, validate shared T / defaulted ops
  recompute_all_drop_props();
  for (const auto &ut : res_.types) {
    if (ut.kind == sem_type_kind::union_t) {
      for (const auto &f : ut.fields) {
        if (res_.types[f.type_id].needs_drop) {
          fail({1, 1}, "union '" + ut.name + "' cannot contain droppable field '" + f.name + "' (use variant(...) instead)");
          return std::move(res_);
        }
      }
    }
  }
  if (!validate_shared_types()) return std::move(res_);
  if (!validate_defaulted_special_ops()) return std::move(res_);

  // 5.6. Pre-register top-level `static` variables AND function-local `static` variables (`fn_name::var`)
  if (!register_all_static_vars()) return std::move(res_);

  // 6. Apply re-exports inside `export v1 abi(std) { detail::helper | my_class }`
  for (const auto *rx_p : flat_reexports_) {
    const auto &rx = *rx_p;
    auto fit = fn_overloads_.find(rx.target_name);
    if (fit != fn_overloads_.end() && !fit->second.empty()) {
      if (fit->second.size() > 1) {
        fail(rx.loc, "cannot re-export overloaded function '" + rx.target_name + "'");
        return std::move(res_);
      }
      auto &sf = res_.functions[fit->second[0]];
      sf.export_block = rx.block_name;
      sf.export_abi = rx.abi_profile;
      sf.export_name = rx.target_name;
      continue;
    }
    auto tit = named_types_.find(rx.target_name);
    if (tit != named_types_.end() && res_.types[tit->second].kind == sem_type_kind::class_t) {
      auto &ct = res_.types[tit->second];
      if (!ct.has_explicit_abi) {
        ct.abi_profile = rx.abi_profile;
      }
      if (ct.abi_profile == "native") {
        fail(rx.loc, "cannot export class '" + ct.name + "' with explicit abi(native)");
        return std::move(res_);
      }
      ct.export_block = rx.block_name;
      ct.export_name = rx.target_name;
      continue;
    }
    auto ifit = iface_idx_by_name_.find(rx.target_name);
    if (ifit != iface_idx_by_name_.end()) {
      res_.ifaces[ifit->second].export_block = rx.block_name;
      res_.ifaces[ifit->second].export_name = rx.target_name;
      continue;
    }
    fail(rx.loc, "unknown symbol in export block: " + rx.target_name);
    return std::move(res_);
  }

  // 7. Verify interface contracts for concrete `class C : I` and `class C from I` (base-first topological order!)
  {
    std::unordered_map<std::string, const class_decl *> cls_by_name;
    for (const auto *c_p : flat_classes_) {
      if (!c_p->template_params.empty()) continue;
      std::string cname = c_p->ns_prefix.empty() ? c_p->name : (c_p->ns_prefix + "::" + c_p->name);
      cls_by_name[cname] = c_p;
    }
    std::set<std::string> verified_cls;
    auto verify_cls_ifaces = [&](auto &self, const std::string &cname) -> bool {
      if (verified_cls.count(cname)) return true;
      auto it = cls_by_name.find(cname);
      if (it == cls_by_name.end()) return true;
      const auto &c = *it->second;
      uint32_t ctid = named_types_.at(cname);
      // Process base class first so derived classes inherit all base interfaces regardless of declaration order
      if (res_.types[ctid].base_class_tid != UINT32_MAX) {
        if (!self(self, res_.types[res_.types[ctid].base_class_tid].name)) return false;
      }
      uint32_t bcur = res_.types[ctid].base_class_tid;
      while (bcur != UINT32_MAX) {
        for (const auto &bi : res_.types[bcur].implemented_ifaces) {
          res_.types[ctid].implemented_ifaces.insert(bi);
        }
        bcur = res_.types[bcur].base_class_tid;
      }
      std::vector<std::string> req_ifaces;
      for (const auto &itp : c.ifaces) {
        if (itp->kind == type_expr_kind::named &&
            named_types_.count(itp->name) &&
            res_.types[named_types_.at(itp->name)].kind == sem_type_kind::class_t) {
          continue;
        }
        std::string iname = resolve_iface_type_name(itp.get(), nullptr, nullptr);
        if (!ok()) return false;
        req_ifaces.push_back(std::move(iname));
      }
      if (c.from_iface) {
        std::string iname = resolve_iface_type_name(c.from_iface.get(), nullptr, nullptr);
        if (!ok()) return false;
        req_ifaces.push_back(std::move(iname));
      }
      for (const auto &iname : req_ifaces) {
        if (!verify_class_implements_by_name(cname, iname, c.loc)) return false;
      }
      verified_cls.insert(cname);
      return true;
    };
    for (const auto *c_p : flat_classes_) {
      if (!c_p->template_params.empty()) continue;
      std::string cname = c_p->ns_prefix.empty() ? c_p->name : (c_p->ns_prefix + "::" + c_p->name);
      if (!verify_cls_ifaces(verify_cls_ifaces, cname)) return std::move(res_);
    }
  }

  // 7.4. Methods of an exported class are part of its export block: `Class.method` in the
  // binary contract, with the receiver first. Special operations stay with the class.
  for (auto &sf : res_.functions) {
    if (sf.owner_class.empty() || !sf.export_block.empty() || sf.is_extern || sf.is_ctor || sf.is_copy ||
        sf.is_move || sf.is_swap || sf.is_fn_thunk || sf.is_const_fn || sf.is_test || sf.params.empty() ||
        !sf.params[0].is_this) {
      continue;
    }
    auto tit = named_types_.find(sf.owner_class);
    if (tit == named_types_.end()) continue;
    const auto &ct = res_.types[tit->second];
    if (ct.kind != sem_type_kind::class_t || ct.export_block.empty() || ct.export_block == "ta_test") continue;
    const std::string mname = sf.source_name.substr(sf.owner_class.size() + 2);
    if (mname == "__dtor" || mname == "operator()" || mname.find("::") != std::string::npos) continue;
    // A method whose signature cannot cross the contract (a class of abi(native), a fn_ptr) is
    // the library's own: a client could not name its types anyway.
    {
      std::set<uint32_t> seen;
      bool crosses = check_type_exportable(sf.ret_type_id, sf.source_name, false, seen);
      for (size_t i = 1; crosses && i < sf.params.size(); ++i) {
        crosses = check_type_exportable(sf.params[i].type_id, sf.source_name, false, seen);
      }
      if (!crosses) {
        res_.error.clear();
        continue;
      }
    }
    sf.export_block = ct.export_block;
    sf.export_abi = ct.abi_profile.empty() || ct.abi_profile == "native" ? "std" : ct.abi_profile;
    sf.export_name = (ct.export_name.empty() ? ct.name : ct.export_name) + "." + mname;
    sf.is_method_export = true;
  }

  // 7.5. Verify export ABI rules (no abi(native) crosses a public export boundary)
  if (!verify_export_abis()) return std::move(res_);

  // A local unit belongs to the consumer. Its calls into its own bound blocks follow
  // the same contract as calls from specialized bodies in the other consumer objects.
  if (ctx_.local_unit) {
    for (auto &sf : res_.functions) {
      if (sf.is_extern || sf.export_block.empty()) continue;
      auto *binding = binding_of(ast_.module_name, sf.export_block);
      if (!binding) continue;
      if (!route_to_contract(sf, *binding, sf.export_name, {1, 1})) return std::move(res_);
      sf.decl_module = ast_.module_name;
      sf.decl_block = sf.export_block;
    }
  }

  // 8. Register test blocks (when compiling with include_tests)
  if (include_tests_) {
    for (size_t i = 0; i < flat_tests_.size(); ++i) {
      sem_fn tf;
      tf.source_name = "__ta_test_" + std::to_string(i);
      tf.elf_symbol = tf.source_name;
      tf.export_block = "ta_test";
      tf.export_abi = "std";
      tf.export_name = tf.source_name;
      tf.ret_type_id = tid_u32_;
      tf.body = &flat_tests_[i]->body;
      tf.is_test = true;
      tf.test_title = flat_tests_[i]->name;
      res_.functions.push_back(std::move(tf));
    }
  }

  // 8.5. Type-check field default expressions on all concrete classes
  for (uint32_t tid = 0; tid < res_.types.size(); ++tid) {
    if (res_.types[tid].kind == sem_type_kind::class_t) {
      if (!check_class_field_defaults(tid)) return std::move(res_);
    }
  }

  lap("sema: declarations");

  // 9. Verify all forward declarations have implementations, then type-check function bodies
  for (size_t idx = 0; idx < res_.functions.size(); ++idx) {
    if (res_.functions[idx].is_forward_decl && !res_.functions[idx].is_extern) {
      fail({1, 1}, "forward-declared function '" + res_.functions[idx].source_name + "' has no implementation");
      return std::move(res_);
    }
  }
  for (size_t idx = 0; idx < res_.functions.size(); ++idx) {
    if (res_.functions[idx].is_extern || res_.functions[idx].is_fn_thunk) continue;
    if (checked_fn_syms_.count(res_.functions[idx].elf_symbol)) continue;
    if (!check_function_body(idx)) return std::move(res_);
  }

  lap("sema: bodies and specializations");
  res_.stats = {{"bodies checked", double(timing_.bodies)},
                {"template calls instantiated or reused", double(timing_.instances)},
                {"ms in template calls (inclusive)", timing_.instance_ms},
                {"compile-time evaluations", double(timing_.const_evals)},
                {"ms in compile-time evaluation (inclusive)", timing_.const_eval_ms},
                {"module scope switches", double(timing_.scope_switches)},
                {"entries aliased by them", double(timing_.scope_entries)},
                {"ms switching module scopes", timing_.scope_ms},
                {"module bodies read from HIR", double(timing_.bodies_read)}};

  // 10. Collect referenced library import requirements (ObjImportReq), and the bound blocks the
  // object needs: each the module being compiled imports, and each its code reaches.
  std::set<std::string> used_aliases;
  for (const auto &sf : res_.functions) {
    if (sf.is_lib_import && sf.is_used) used_aliases.insert(sf.import_alias);
  }
  for (const auto &ed : res_.errors) {
    if (!ed.decl_alias.empty() && (!ed.lazy || ed.used)) used_aliases.insert(ed.decl_alias);
  }
  {
    std::vector<const block_binding *> bound;
    for (const auto &[key, b] : bindings_) {
      if (b.direct || used_aliases.count(b.alias)) bound.push_back(&b);
    }
    std::sort(bound.begin(), bound.end(), [](const auto *x, const auto *y) { return x->order < y->order; });
    for (const auto *b : bound) res_.library_imports.push_back({b->alias, b->module, b->block});
  }
  for (const auto &sf : res_.functions) {
    if (sf.is_lib_import && sf.is_used) {
      sem_import_req req;
      req.alias = sf.import_alias;
      req.block = sf.import_block;
      req.expected_api_hash = sf.import_api_hash;
      req.fn_idx = sf.import_fn_idx;
      req.fn_name = sf.import_fn_name;
      req.local_sym = sf.elf_symbol;
      res_.import_reqs.push_back(std::move(req));
    }
  }

  if (ctx_.selection_report) build_selection_report();
  return std::move(res_);
}


// For each call: the declaration it names, the export block the declaration belongs to, and the
// code that runs, as chosen before any optimization.
void analyzer::build_selection_report() {
  auto hex = [](const std::array<uint8_t, 32> &h, size_t n) {
    static const char digits[] = "0123456789abcdef";
    std::string out;
    for (size_t i = 0; i < n; ++i) {
      out.push_back(digits[h[i] >> 4]);
      out.push_back(digits[h[i] & 15]);
    }
    return out;
  };
  std::vector<const block_binding *> bound;
  for (const auto &[key, b] : bindings_) {
    if (b.input) bound.push_back(&b);
  }
  std::sort(bound.begin(), bound.end(), [](const auto *x, const auto *y) { return x->order < y->order; });
  for (const auto *b : bound) {
    res_.selection_report.push_back("binding " + b->module + "::" + b->block + " alias=" + b->alias + " api=" +
                                    hex(b->api_hash, 32) + (b->input->found_by_search ? " found" : " given") +
                                    (b->direct ? " imported" : ""));
  }

  std::unordered_map<std::string, size_t> by_sym;
  for (size_t i = 0; i < res_.functions.size(); ++i) by_sym.emplace(res_.functions[i].elf_symbol, i);
  auto file_of = [&](const sem_fn &f, source_loc loc) -> std::string {
    const std::vector<std::string> &files =
        f.src_scope < src_scope_files_.size() ? *src_scope_files_[f.src_scope] : ast_.source_files;
    if (loc.file_id < files.size()) return files[loc.file_id];
    return f.src_scope < src_scopes_.size() ? src_scopes_[f.src_scope] : ctx_.source_name;
  };
  auto where = [&](const std::string &file, source_loc loc) {
    return file + ":" + std::to_string(loc.line) + ":" + std::to_string(loc.col);
  };
  // A template instance by its template, and the call that asked for it.
  auto name_of = [&](const sem_fn &f) {
    if (f.inst_name.empty()) return f.source_name;
    std::string tmpl = f.source_name.substr(0, f.source_name.rfind("__s"));
    if (!f.decl_module.empty()) tmpl = f.decl_module + "::" + tmpl;
    return tmpl + "{" + where(f.inst_file, f.inst_loc) + "}";
  };
  for (const auto &caller : res_.functions) {
    auto it = res_.fn_expr_info.find(caller.elf_symbol);
    if (it == res_.fn_expr_info.end() || caller.is_const_fn) continue;
    std::vector<std::pair<source_loc, std::string>> rows;
    for (const auto &[e, ei] : it->second) {
      const bool folded = ei.is_const_int || ei.is_const_float || ei.is_const_bool || ei.is_const_str;
      if (ei.resolved_symbol.empty() && folded && e->kind == expr_kind::call && e->lhs &&
          e->lhs->kind == expr_kind::ident) {
        // A `const fn` call: its value, computed here.
        rows.push_back({e->loc, where(file_of(caller, e->loc), e->loc) + " " + name_of(caller) + " -> " + e->lhs->text +
                                    " const"});
        continue;
      }
      if (ei.resolved_symbol.empty() || ei.is_error_slot) continue;
      auto fit = by_sym.find(ei.resolved_symbol);
      if (fit == by_sym.end()) continue;
      const sem_fn &callee = res_.functions[fit->second];
      const std::string block = callee.decl_module.empty() ? callee.export_block : callee.decl_block;
      std::string decision;
      if (callee.is_const_fn || ei.is_const_int || ei.is_const_float || ei.is_const_bool || ei.is_const_str) {
        decision = "const";
      } else if (callee.is_lib_import) {
        decision = "taex " + (callee.decl_module.empty() ? callee.import_alias : callee.decl_module) + "::" +
                   callee.import_block + " fn=" + callee.import_fn_name + "#" + std::to_string(callee.import_fn_idx) +
                   " alias=" + callee.import_alias + " api=" + hex(callee.import_api_hash, 8);
      } else if (callee.is_extern) {
        decision = "object " + callee.decl_module;
      } else if (!callee.decl_module.empty()) {
        decision = "here " + callee.decl_module;
      } else {
        decision = "local";
      }
      rows.push_back({e->loc, where(file_of(caller, e->loc), e->loc) + " " + name_of(caller) + " -> " +
                                  name_of(callee) + (block.empty() ? "" : " [export " + block + "]") + " " + decision});
    }
    std::sort(rows.begin(), rows.end(), [](const auto &a, const auto &b) {
      return std::tie(a.first.file_id, a.first.line, a.first.col, a.second) <
             std::tie(b.first.file_id, b.first.line, b.first.col, b.second);
    });
    rows.erase(std::unique(rows.begin(), rows.end(), [](const auto &a, const auto &b) { return a.second == b.second; }),
               rows.end());
    for (auto &r : rows) res_.selection_report.push_back(std::move(r.second));
  }
}


bool analyzer::ok() const { return res_.error.empty(); }


std::string analyzer::loc_file(source_loc loc) const {
  const std::vector<std::string> &files =
      cur_src_scope_ < src_scope_files_.size() ? *src_scope_files_[cur_src_scope_] : ast_.source_files;
  if (loc.file_id < files.size()) return files[loc.file_id];
  return cur_src_scope_ < src_scope_files_.size() ? src_scopes_[cur_src_scope_] : ctx_.source_name;
}

void analyzer::fail(source_loc loc, const std::string &msg) {
  if (res_.error.empty()) {
    res_.error_line = loc.line;
    res_.error_col = loc.col;
    res_.error_file = loc_file(loc);
    res_.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) + ": " + msg;
    // In a template instance: the calls that asked for it, up to the code that is not one.
    std::string sym = cur_fn_sym_;
    for (int depth = 0; depth < 16 && !sym.empty(); ++depth) {
      sym = sym.substr(0, sym.find('#')); // an iteration of `const for` checks under `fn#...`
      const sem_fn *inst = nullptr;
      for (const auto &f : res_.functions) {
        if (f.elf_symbol == sym) { inst = &f; break; }
      }
      if (!inst || inst->inst_name.empty()) break;
      res_.error += "\n  note: in '" + inst->inst_name + "' called at " + inst->inst_file + ":" +
                    std::to_string(inst->inst_loc.line) + ":" + std::to_string(inst->inst_loc.col);
      sym = inst->inst_caller;
    }
  }
}


void analyzer::init_builtin_types() {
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
  tid_unit_  = add(sem_type_kind::unit, "void", 0, 1);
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
  tid_i128_  = add(sem_type_kind::i128, "i128", 16, 16);
  tid_u128_  = add(sem_type_kind::u128, "u128", 16, 16);
  tid_c8_    = add(sem_type_kind::c8, "c8", 1, 1);
  tid_c16_   = add(sem_type_kind::c16, "c16", 2, 2);
  tid_c32_   = add(sem_type_kind::c32, "c32", 4, 4);
}


uint32_t analyzer::materialize_tavl_type(const tavl_value &v) {
  switch (v.kind) {
    case tavl_kind::bool_v: return tid_bool_;
    case tavl_kind::int_v: return tid_i64_;
    case tavl_kind::float_v: return tid_f64_;
    case tavl_kind::str_v: return intern_view_type(tid_u8_, false);
    case tavl_kind::object_v: {
      std::vector<uint32_t> ftids;
      std::vector<std::string> fnames;
      for (const auto &[k, fv] : v.fields) {
        ftids.push_back(materialize_tavl_type(fv));
        fnames.push_back(k);
      }
      return intern_named_tuple_type(ftids, fnames);
    }
    case tavl_kind::tuple_v: {
      if (v.is_named_tuple) {
        std::vector<uint32_t> ftids;
        std::vector<std::string> fnames;
        for (const auto &[k, fv] : v.fields) {
          ftids.push_back(materialize_tavl_type(fv));
          fnames.push_back(k);
        }
        return intern_named_tuple_type(ftids, fnames);
      }
      std::vector<uint32_t> etids;
      for (const auto &ev : v.elems) etids.push_back(materialize_tavl_type(ev));
      return intern_tuple_type(etids);
    }
    case tavl_kind::array_v: {
      std::vector<uint32_t> etids;
      for (const auto &ev : v.elems) etids.push_back(materialize_tavl_type(ev));
      if (!etids.empty()) {
        bool homog = true;
        for (size_t i = 1; i < etids.size(); ++i) {
          if (etids[i] != etids[0]) { homog = false; break; }
        }
        if (homog) return intern_array_type(etids[0], etids.size());
      }
      return intern_tuple_type(etids);
    }
  }
  return tid_unit_;
}


expr_info analyzer::make_tavl_expr_info(const tavl_value &v, uint32_t tid) {
  expr_info ei{};
  ei.type_id = tid;
  ei.tavl_val = &v;
  if (v.kind == tavl_kind::bool_v) { ei.is_const_bool = true; ei.const_bool = v.bool_val; }
  else if (v.kind == tavl_kind::int_v) { ei.is_const_int = true; ei.const_int = v.int_val; }
  else if (v.kind == tavl_kind::float_v) { ei.is_const_float = true; ei.const_float = v.float_val; }
  else if (v.kind == tavl_kind::str_v) { ei.is_const_str = true; ei.const_str = v.str_val; }
  return ei;
}


void analyzer::init_build_config() {
  if (ctx_.build_config) {
    build_root_ = ctx_.build_config;
  } else {
    fallback_build_root_ = tavl_value::make_object();
    fallback_build_root_.fields.push_back({"target", tavl_value::make_str(ctx_.target_triplet)});
    build_root_ = &fallback_build_root_;
  }
  build_type_id_ = materialize_tavl_type(*build_root_);
}


bool analyzer::flatten_top_level(const module_ast &m) {
  for (const auto &x : m.imports) flat_imports_.push_back(&x);
  for (const auto &x : m.usings) flat_usings_.push_back(&x);
  for (const auto &x : m.errors) flat_errors_.push_back(&x);
  for (const auto &x : m.consts) flat_consts_.push_back(&x);
  for (const auto &x : m.statics) flat_statics_.push_back(&x);
  for (const auto &x : m.enums) flat_enums_.push_back(&x);
  for (const auto &x : m.interfaces) flat_interfaces_.push_back(&x);
  for (const auto &x : m.classes) flat_classes_.push_back(&x);
  for (const auto &x : m.impls) flat_impls_.push_back(&x);
  for (const auto &x : m.functions) flat_functions_.push_back(&x);
  for (const auto &x : m.tests) flat_tests_.push_back(&x);
  for (const auto &x : m.reexports) flat_reexports_.push_back(&x);
  for (const auto &tic : m.top_if_consts) {
    expr_info ci = check_expr(tic.cond.get(), tid_bool_);
    if (!ok()) return false;
    if (ci.type_id != tid_bool_ || !ci.is_const_bool) {
      fail(tic.cond->loc, "top-level 'const if' condition must be a compile-time 'bool'");
      return false;
    }
    res_.top_if_choices.push_back(ci.const_bool);
    if (ci.const_bool) {
      if (tic.then_mod && !flatten_top_level(*tic.then_mod)) return false;
    } else {
      if (tic.else_mod && !flatten_top_level(*tic.else_mod)) return false;
    }
  }
  return true;
}


bool analyzer::register_single_static(const std::string &qual_name, const std::string &global_sym,
                            const std::string &fn_sym, const std::string &local_name,
                            bool is_mut, const type_expr *type_ast, const expr *init_ast,
                            source_loc loc) {
  if (static_var_by_name_.count(qual_name)) {
    fail(loc, "duplicate static variable '" + qual_name + "'");
    return false;
  }
  uint32_t exp_tid = UINT32_MAX;
  if (type_ast) {
    exp_tid = resolve_type(type_ast, "");
    if (!ok()) return false;
  }
  sem_static_var sv;
  sv.source_name = qual_name;
  sv.global_sym = global_sym;
  sv.is_mut = is_mut;

  if (init_ast && init_ast->kind == expr_kind::tuple_lit && init_ast->elems.empty()) {
    if (exp_tid == UINT32_MAX) {
      fail(loc, "zero-initialized static variable '" + qual_name + "' requires an explicit type");
      return false;
    }
    if (!res_.types[exp_tid].can_default_construct) {
      fail(loc, "type '" + res_.types[exp_tid].name + "' cannot be zero-initialized in static '" + qual_name + "'");
      return false;
    }
    sv.type_id = exp_tid;
    sv.zero_init = true;
  } else if (init_ast && init_ast->kind == expr_kind::null_lit) {
    if (exp_tid == UINT32_MAX) exp_tid = tid_ptr_;
    if (res_.types[exp_tid].kind != sem_type_kind::pointer &&
        res_.types[exp_tid].kind != sem_type_kind::fn_ptr_t) {
      fail(loc, "'null' cannot initialize static '" + qual_name + "' of type " + res_.types[exp_tid].name);
      return false;
    }
    sv.type_id = exp_tid;
    sv.zero_init = true;
  } else {
    scopes_.emplace_back();
    expr_info ii = check_expr(init_ast, exp_tid);
    scopes_.pop_back();
    if (!ok()) return false;
    if (exp_tid != UINT32_MAX && !types_assignable(ii.type_id, exp_tid)) {
      fail(loc, "static '" + qual_name + "' initializer type mismatch: expected " +
                res_.types[exp_tid].name + ", got " + res_.types[ii.type_id].name);
      return false;
    }
    uint32_t final_tid = (exp_tid != UINT32_MAX) ? exp_tid : ii.type_id;
    const auto &ft = res_.types[final_tid];
    const bool empty_variant = ii.type_id == tid_unit_ &&
                               find_variant_alt(final_tid, tid_unit_) >= 0;
    bool valid_const_target =
        empty_variant ||
        (ii.is_const_int && (is_int_type(ft.kind) || is_char_type(ft.kind) ||
                             ft.kind == sem_type_kind::enum_t || ft.kind == sem_type_kind::flags_t ||
                             ft.kind == sem_type_kind::pointer)) ||
        (ii.is_const_float && is_float_type(ft.kind)) ||
        (ii.is_const_bool && ft.kind == sem_type_kind::bool_t) ||
        (ii.is_const_str && ft.kind == sem_type_kind::view_t);
    if (!valid_const_target) {
      fail(loc, "static variable '" + qual_name + "' initializer must be a compile-time constant matching '" + ft.name + "'");
      return false;
    }
    sv.type_id = final_tid;
    sv.zero_init = empty_variant;
    if (ii.is_const_int) { sv.init.is_int = true; sv.init.ival = ii.const_int; }
    else if (ii.is_const_float) { sv.init.is_float = true; sv.init.fval = ii.const_float; }
    else if (ii.is_const_bool) { sv.init.is_bool = true; sv.init.bval = ii.const_bool; }
    else if (ii.is_const_str) { sv.init.is_str = true; sv.init.sval = ii.const_str; }
  }
  if (res_.types[sv.type_id].needs_drop) {
    fail(loc, "static variable '" + qual_name + "' cannot hold a type with a destructor");
    return false;
  }
  size_t idx = res_.static_vars.size();
  res_.static_vars.push_back(std::move(sv));
  static_var_by_name_[qual_name] = idx;
  if (!fn_sym.empty()) {
    fn_local_statics_[fn_sym][local_name] = idx;
  }
  return true;
}


bool analyzer::scan_fn_local_statics(const std::vector<stmt_ptr> &stmts,
                           const std::string &fn_src_name,
                           const std::string &fn_sym) {
  for (const auto &sp : stmts) {
    if (!sp) continue;
    if (sp->kind == stmt_kind::static_decl) {
      std::string qname = fn_src_name + "::" + sp->name;
      std::string gsym = "__ta_stat_" + sanitize_sym(fn_sym) + "__" + sp->name;
      if (!register_single_static(qname, gsym, fn_sym, sp->name, sp->is_mut,
                                  sp->type.get(), sp->expr1.get(), sp->loc)) {
        return false;
      }
    }
    if (!sp->body.empty() && !scan_fn_local_statics(sp->body, fn_src_name, fn_sym)) return false;
    if (!sp->else_body.empty() && !scan_fn_local_statics(sp->else_body, fn_src_name, fn_sym)) return false;
    for (const auto &arm : sp->match_arms) {
      if (!scan_fn_local_statics(arm.body, fn_src_name, fn_sym)) return false;
    }
  }
  return true;
}


bool analyzer::register_all_static_vars() {
  for (const auto *sp : flat_statics_) {
    std::string qname = sp->ns_prefix.empty() ? sp->name : (sp->ns_prefix + "::" + sp->name);
    std::string gsym = "__ta_stat_" + sanitize_sym(ast_.module_name) + "__" + sanitize_sym(qname);
    if (!register_single_static(qname, gsym, "", "", sp->is_mut,
                                sp->type.get(), sp->init.get(), sp->loc)) {
      return false;
    }
    res_.static_vars.back().is_module_level = true;
  }
  for (const auto &sf : res_.functions) {
    if (sf.is_extern || sf.is_fn_thunk || !sf.body) continue;
    if (!scan_fn_local_statics(*sf.body, sf.source_name, sf.elf_symbol)) return false;
  }
  return true;
}


bool analyzer::eval_enum_init_expr(const expr *e,
                         const std::unordered_map<std::string, int64_t> &local_vals,
                         int64_t &out_val) {
  if (!e) return false;
  if (e->kind == expr_kind::int_lit) {
    out_val = static_cast<int64_t>(e->int_val);
    return true;
  }
  if (e->kind == expr_kind::ident) {
    auto it = local_vals.find(e->text);
    if (it != local_vals.end()) {
      out_val = it->second;
      return true;
    }
    return eval_static_int_expr(e, nullptr, out_val);
  }
  if (e->kind == expr_kind::unary) {
    int64_t v = 0;
    if (!eval_enum_init_expr(e->lhs.get(), local_vals, v)) return false;
    if (e->op == token_kind::minus) { out_val = -v; return true; }
    if (e->op == token_kind::tilde) { out_val = ~v; return true; }
    return false;
  }
  if (e->kind == expr_kind::binary) {
    int64_t a = 0, b = 0;
    if (!eval_enum_init_expr(e->lhs.get(), local_vals, a) ||
        !eval_enum_init_expr(e->rhs.get(), local_vals, b)) return false;
    switch (e->op) {
      case token_kind::plus:  out_val = a + b; return true;
      case token_kind::minus: out_val = a - b; return true;
      case token_kind::star:  out_val = a * b; return true;
      case token_kind::pipe:  out_val = a | b; return true;
      case token_kind::amp:   out_val = a & b; return true;
      case token_kind::caret: out_val = a ^ b; return true;
      case token_kind::shl:   out_val = a << b; return true;
      case token_kind::shr:   out_val = a >> b; return true;
      default: return false;
    }
  }
  return eval_static_int_expr(e, nullptr, out_val);
}


bool analyzer::register_enum_decls() {
  for (const auto *ep : flat_enums_) {
    const auto &ed = *ep;
    std::string ename = ed.ns_prefix.empty() ? ed.name : (ed.ns_prefix + "::" + ed.name);
    if (named_types_.count(ename)) {
      fail(ed.loc, "duplicate enum definition: " + ename);
      return false;
    }
    uint32_t utid = ed.is_flags ? tid_u32_ : tid_i32_;
    if (ed.underlying_type) {
      utid = resolve_type(ed.underlying_type.get(), "");
      if (!ok()) return false;
      if (!is_int_type(res_.types[utid].kind)) {
        fail(ed.loc, "enum underlying type must be an integer type, got " + res_.types[utid].name);
        return false;
      }
      if (ed.is_flags && !is_unsigned_int(res_.types[utid].kind)) {
        fail(ed.loc, "enum flags underlying type must be an unsigned integer type, got " + res_.types[utid].name);
        return false;
      }
    }
    uint32_t u_bits = res_.types[utid].size * 8u;

    sem_type st;
    st.kind = sem_type_kind::enum_t;
    st.name = ename;
    st.underlying_tid = utid;
    st.is_flags_enum = ed.is_flags;
    st.size = res_.types[utid].size;
    st.align = res_.types[utid].align;
    st.export_block = ed.export_block;
    st.export_name = ed.export_block.empty() ? "" : ename;
    st.can_default_construct = true;

    std::unordered_map<std::string, int64_t> local_vals;
    std::set<std::string> seen_names;
    int64_t next_seq = 0;
    uint32_t next_bit = 0;
    uint64_t all_mask = 0;

    for (const auto &vd : ed.variants) {
      if (!seen_names.insert(vd.name).second) {
        fail(vd.loc, "duplicate enum variant '" + vd.name + "' in '" + ename + "'");
        return false;
      }
      int64_t val = 0;
      bool is_comp = false;
      if (ed.is_flags) {
        if (vd.value_expr) {
          if (!eval_enum_init_expr(vd.value_expr.get(), local_vals, val)) {
            fail(vd.loc, "enum flags variant '" + vd.name + "' initializer must be a compile-time constant");
            return false;
          }
          uint64_t uv = static_cast<uint64_t>(val);
          bool single_bit = (uv != 0) && ((uv & (uv - 1u)) == 0);
          if (single_bit && (all_mask & uv) == 0) {
            is_comp = false;
            all_mask |= uv;
            uint32_t b = 0;
            while (((uv >> b) & 1u) == 0 && b < 64) b++;
            if (b + 1 > next_bit) next_bit = b + 1;
          } else {
            is_comp = true;
          }
        } else {
          if (next_bit >= u_bits || next_bit >= 64) {
            fail(vd.loc, "too many flags in '" + ename + "' for " + res_.types[utid].name);
            return false;
          }
          uint64_t uv = 1ULL << next_bit++;
          val = static_cast<int64_t>(uv);
          is_comp = false;
          all_mask |= uv;
        }
      } else {
        if (vd.value_expr) {
          if (!eval_enum_init_expr(vd.value_expr.get(), local_vals, val)) {
            fail(vd.loc, "enum variant '" + vd.name + "' initializer must be a compile-time integer constant");
            return false;
          }
        } else {
          val = next_seq;
        }
        next_seq = val + 1;
      }
      local_vals[vd.name] = val;
      st.enum_variants.push_back({vd.name, val, is_comp});
    }
    st.all_flags_mask = all_mask;
    uint32_t tid = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(st));
    named_types_[ename] = tid;
    if (!ed.export_block.empty()) {
      named_types_[ed.export_block + "::" + ename] = tid;
    }
  }
  return true;
}


bool analyzer::register_module_consts() {
  auto ct_val_to_elem = [&](const ct_eval_val &v, uint32_t target_tid, sem_const_elem &out, source_loc loc) -> bool {
    const auto &tt = res_.types[target_tid];
    if (v.kind == ct_eval_val::kind_t::int_v &&
        (is_int_type(tt.kind) || is_char_type(tt.kind) ||
         tt.kind == sem_type_kind::enum_t || tt.kind == sem_type_kind::flags_t)) {
      out.is_int = true;
      out.ival = v.ival;
      return true;
    }
    if (v.kind == ct_eval_val::kind_t::float_v && is_float_type(tt.kind)) {
      out.is_float = true;
      out.fval = v.fval;
      return true;
    }
    if (v.kind == ct_eval_val::kind_t::bool_v && tt.kind == sem_type_kind::bool_t) {
      out.is_bool = true;
      out.bval = v.bval;
      return true;
    }
    if (v.kind == ct_eval_val::kind_t::str_v && tt.kind == sem_type_kind::view_t) {
      out.is_str = true;
      out.sval = v.sval;
      return true;
    }
    fail(loc, "constant value does not match declared type '" + tt.name + "'");
    return false;
  };

  for (const auto *cd_p : flat_consts_) {
    const auto &cd = *cd_p;
    std::string full = cd.ns_prefix.empty() ? cd.name : (cd.ns_prefix + "::" + cd.name);
    if (module_const_by_name_.count(full)) {
      fail(cd.loc, "duplicate module constant '" + full + "'");
      return false;
    }
    uint32_t decl_tid = UINT32_MAX;
    if (cd.type) {
      decl_tid = resolve_type(cd.type.get(), "");
      if (!ok()) return false;
    }

    // First try evaluating via `eval_ct_expr` (handles `const fn` returning `array(T, N)` cleanly!)
    ct_eval_val cv{};
    bool got_ct = false;
    {
      std::string saved_err = res_.error;
      ct_env env;
      env.frames.emplace_back();
      if (eval_ct_expr(cd.init.get(), env, cv) && ok()) {
        got_ct = true;
      } else {
        res_.error = std::move(saved_err);
      }
    }

    sem_module_const mc;
    mc.source_name = full;
    mc.global_sym = "__ta_const_" + sanitize_sym(ast_.module_name) + "_" + sanitize_sym(full);
    mc.export_block = cd.export_block == "ta_test" ? "" : cd.export_block;

    if (got_ct && cv.kind == ct_eval_val::kind_t::array_v) {
      uint32_t atid = (decl_tid != UINT32_MAX) ? decl_tid : cv.type_id;
      if (res_.types[atid].kind != sem_type_kind::array_t ||
          res_.types[atid].array_len != cv.elems.size()) {
        fail(cd.loc, "const array length/type mismatch for '" + full + "'");
        return false;
      }
      mc.type_id = atid;
      mc.is_array = true;
      uint32_t etid = res_.types[atid].elem_type_id;
      for (const auto &ev : cv.elems) {
        sem_const_elem ce{};
        if (!ct_val_to_elem(ev, etid, ce, cd.loc)) return false;
        mc.array_elems.push_back(std::move(ce));
      }
    } else {
      // Fallback: evaluate with full sema `check_expr_no_move` (handles literals, enum variants, char/string lits, arrays)
      std::string saved_sym = cur_fn_sym_;
      cur_fn_sym_ = "__mod_const__" + full;
      expr_info ei = check_expr_no_move(cd.init.get());
      cur_fn_sym_ = std::move(saved_sym);
      if (!ok()) return false;
      uint32_t tid = (decl_tid != UINT32_MAX) ? decl_tid : ei.type_id;
      if (decl_tid != UINT32_MAX && ei.type_id != decl_tid) {
        // Re-check with expected type for int/float/array literals
        cur_fn_sym_ = "__mod_const__" + full;
        ei = check_expr(cd.init.get(), decl_tid);
        cur_fn_sym_.clear();
        if (!ok()) return false;
        if (!types_assignable(ei.type_id, decl_tid)) {
          fail(cd.loc, "type mismatch in const '" + full + "': expected " +
                       res_.types[decl_tid].name + ", got " + res_.types[ei.type_id].name);
          return false;
        }
        tid = decl_tid;
      }
      mc.type_id = tid;
      if (res_.types[tid].kind == sem_type_kind::array_t && cd.init->kind == expr_kind::tuple_lit) {
        mc.is_array = true;
        uint32_t etid = res_.types[tid].elem_type_id;
        uint64_t alen = res_.types[tid].array_len;
        if (cd.init->elems.empty()) {
          sem_const_elem z{};
          if (is_float_type(res_.types[etid].kind)) z.is_float = true;
          else if (res_.types[etid].kind == sem_type_kind::bool_t) z.is_bool = true;
          else z.is_int = true;
          mc.array_elems.assign(alen, z);
        } else {
          for (const auto &el : cd.init->elems) {
            cur_fn_sym_ = "__mod_const__" + full;
            expr_info eei = check_expr(el.get(), etid);
            cur_fn_sym_.clear();
            if (!ok()) return false;
            sem_const_elem ce{};
            if (eei.is_const_int) { ce.is_int = true; ce.ival = eei.const_int; }
            else if (eei.is_const_float) { ce.is_float = true; ce.fval = eei.const_float; }
            else if (eei.is_const_bool) { ce.is_bool = true; ce.bval = eei.const_bool; }
            else if (eei.is_const_str) { ce.is_str = true; ce.sval = eei.const_str; }
            else {
              fail(el->loc, "element of module const array '" + full + "' must be a compile-time constant");
              return false;
            }
            mc.array_elems.push_back(std::move(ce));
          }
        }
      } else if (ei.is_const_int) {
        mc.scalar.is_int = true; mc.scalar.ival = ei.const_int;
      } else if (ei.is_const_float) {
        mc.scalar.is_float = true; mc.scalar.fval = ei.const_float;
      } else if (ei.is_const_bool) {
        mc.scalar.is_bool = true; mc.scalar.bval = ei.const_bool;
      } else if (ei.is_const_str) {
        mc.scalar.is_str = true; mc.scalar.sval = ei.const_str;
      } else {
        fail(cd.loc, "initializer of module constant '" + full + "' must be a compile-time constant");
        return false;
      }
    }

    size_t idx = res_.module_consts.size();
    res_.module_consts.push_back(std::move(mc));
    module_const_by_name_[full] = idx;
    if (!cd.export_block.empty()) {
      module_const_by_name_[cd.export_block + "::" + full] = idx;
    }
  }
  return true;
}


sema_result analyze_module(const module_ast &ast, bool include_tests, const sema_context &ctx) {
  analyzer a(ast, include_tests, ctx);
  return a.run();
}

} // namespace ta_comp
