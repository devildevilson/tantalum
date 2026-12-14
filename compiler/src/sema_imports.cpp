// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"

namespace ta_comp {

analyzer::~analyzer() {
  for (auto &[key, b] : bindings_) {
    if (b.input) ta_export_view_free(&b.view);
  }
}


std::string analyzer::source_module_name(const resolved_source_module &m) {
  return m.ast.module_name.empty() ? m.mod_name : m.ast.module_name;
}


const resolved_source_module *analyzer::find_source_module(const std::string &name) const {
  if (!ctx_.source_modules) return nullptr;
  for (const auto &m : *ctx_.source_modules) {
    if (m.mod_name == name || m.ast.module_name == name) return &m;
  }
  return nullptr;
}


// Every contract presented to the compiler binds its block. Its import requirements carry the
// alias of the first import of the module being compiled that names the block, or else the
// canonical `module::block`. A contract is read when a declaration needs it.
bool analyzer::plan_bindings() {
  if (!ctx_.library_exports) return true;
  uint32_t order = 0;
  for (const auto &e : *ctx_.library_exports) {
    auto [it, fresh] = bindings_.try_emplace({e.lib_name, e.block_name});
    if (!fresh) continue; // the first one presented
    block_binding &b = it->second;
    b.module = e.lib_name;
    b.block = e.block_name;
    b.order = order++;
    const bool has_source = find_source_module(e.lib_name) != nullptr;
    for (const auto *imp : flat_imports_) {
      if (imp->primary != e.lib_name || imp->is_source_mod) continue;
      const std::string blk = imp->block.empty() && !has_source ? std::string("v1") : imp->block;
      if (blk != e.block_name) continue;
      b.alias = imp->alias.empty() ? imp->primary : imp->alias;
      b.direct = true;
      break;
    }
    if (b.alias.empty()) b.alias = e.lib_name + "::" + e.block_name;
    // Parsed now so that a contract the module's declarations need is ready; reported at its use.
    b.input = &e;
    if (ta_parse_export_block(e.bytes.data(), e.bytes.size(), &b.view) != TA_OK) {
      b.input = nullptr;
      b.view = {};
    } else {
      std::memcpy(b.api_hash.data(), b.view.exec_api_hash, TA_HASH_SIZE);
    }
  }
  return true;
}


analyzer::block_binding *analyzer::binding_of(const std::string &module, const std::string &block) {
  auto it = bindings_.find({module, block});
  if (it == bindings_.end()) {
    // A module read from source may be presented under another name than it declares.
    if (const auto *m = find_source_module(module)) {
      for (const std::string &n : {m->mod_name, m->ast.module_name}) {
        if (n != module && (it = bindings_.find({n, block})) != bindings_.end()) break;
      }
    }
  }
  return it == bindings_.end() ? nullptr : &it->second;
}


bool analyzer::import_module(const import_decl &imp, const std::string &alias_prefix) {
  const std::string want_blk = imp.block.empty() ? "v1" : imp.block;
  std::string target;
  std::set<std::string> hidden;
  if (const resolved_source_module *src = find_source_module(imp.primary)) {
    const std::string name = source_module_name(*src);
    auto mit = modules_.find(name);
    if (mit == modules_.end()) {
      if (!load_source_names(*src, name, imp.loc)) {
        // Kept for a later import of it, whose error this is too.
        module_inst &bad = modules_[name];
        bad.loading = false;
        bad.failure = {res_.error, res_.error_file, res_.error_line, res_.error_col};
        return false;
      }
      mit = modules_.find(name);
    } else if (!mit->second.failure.error.empty()) {
      const auto &f = mit->second.failure;
      res_.error = f.error;
      res_.error_file = f.file;
      res_.error_line = f.line;
      res_.error_col = f.col;
      return false;
    } else if (mit->second.loading) {
      return true; // an import cycle: the scope is not complete yet
    }
    target = mit->second.prefix + (imp.block.empty() ? std::string() : imp.block + "::");
    if (imp.block.empty()) hidden = mit->second.own_aliases;
    auto declares_any = [&](const auto &m) {
      for (const auto &[k, v] : m) {
        if (k.size() > target.size() && k.compare(0, target.size(), target) == 0) return true;
      }
      return false;
    };
    if (!imp.block.empty() && !declares_any(named_types_) && !declares_any(fn_overloads_) &&
        !declares_any(generic_overloads_) && !declares_any(error_by_name_) && !declares_any(module_const_by_name_) &&
        !declares_any(const_fns_) && !declares_any(flat_ifaces_) && !declares_any(using_map_) &&
        !declares_any(methods_)) {
      fail(imp.loc, "module '" + name + "' has no export block or namespace '" + imp.block + "'");
      return false;
    }
  } else if (imp.is_source_mod) {
    fail(imp.loc, "unknown source module in 'import mod " + imp.primary + "'");
    return false;
  } else {
    block_binding *b = binding_of(imp.primary, want_blk);
    if (!b || !b->input) {
      if (!b && imp.is_logical_path) {
        fail(imp.loc, "cannot resolve logical import '" + imp.primary +
                      (imp.block.empty() ? "" : ("::" + imp.block)) + "'");
      } else if (!b) {
        fail(imp.loc, "missing .taexp export contract for library import '" + imp.primary + "::" + want_blk + "'");
      } else {
        fail(imp.loc, "invalid .taexp for '" + imp.primary + "::" + want_blk + "'");
      }
      return false;
    }
    if (!ctx_.target_triplet.empty() && ctx_.target_triplet != b->view.header.target_triplet) {
      fail(imp.loc, "target triplet mismatch in '" + imp.primary + "::" + want_blk + "': expected " +
                    ctx_.target_triplet + ", got " + b->view.header.target_triplet);
      return false;
    }
    if (!b->loaded && !load_contract_names(*b, imp.loc)) return false;
    target = b->module + "::" + b->block + "::";
  }
  alias_scope(alias_prefix, target, hidden);
  return true;
}


void analyzer::alias_scope(const std::string &alias_prefix, const std::string &target,
                           const std::set<std::string> &hidden, bool overwrite) {
  auto visible = [&](const std::string &rest) {
    if (hidden.empty()) return true;
    const auto sep = rest.find("::");
    return sep == std::string::npos || !hidden.count(rest.substr(0, sep));
  };
  auto copy = [&](auto &m) {
    std::vector<std::pair<std::string, typename std::remove_reference_t<decltype(m)>::mapped_type>> add;
    for (const auto &[k, v] : m) {
      if (k.size() > target.size() && k.compare(0, target.size(), target) == 0 &&
          visible(k.substr(target.size()))) {
        add.push_back({alias_prefix + k.substr(target.size()), v});
      }
    }
    for (auto &[k, v] : add) {
      if (overwrite) m[k] = std::move(v);
      else m.try_emplace(k, std::move(v));
    }
  };
  // Overload sets reached through one alias from two imports are merged.
  auto merge = [&](auto &m) {
    std::vector<std::pair<std::string, typename std::remove_reference_t<decltype(m)>::mapped_type>> add;
    for (const auto &[k, v] : m) {
      if (k.size() > target.size() && k.compare(0, target.size(), target) == 0 &&
          visible(k.substr(target.size()))) {
        add.push_back({alias_prefix + k.substr(target.size()), v});
      }
    }
    for (auto &[k, v] : add) {
      auto &dst = m[k];
      for (const auto &x : v) {
        if (std::find(dst.begin(), dst.end(), x) == dst.end()) dst.push_back(x);
      }
    }
  };
  copy(named_types_);
  copy(using_map_);
  copy(class_templates_);
  copy(impl_templates_);
  copy(flat_ifaces_);
  copy(iface_idx_by_name_);
  merge(fn_overloads_);
  copy(error_by_name_);
  merge(generic_overloads_);
  copy(static_var_by_name_);
  copy(module_const_by_name_);
  copy(const_fns_);
  copy(methods_);
}


bool analyzer::route_to_contract(sem_fn &sf, block_binding &b, const std::string &taex_name, source_loc loc) {
  if (!b.input) {
    fail(loc, "invalid .taexp for '" + b.module + "::" + b.block + "'");
    return false;
  }
  const auto &view = b.view;
  for (uint32_t i = 0; i < view.header.fn_count; ++i) {
    const auto &wf = view.fns[i];
    if (pool_str(view.strings, wf.name_str) != taex_name) continue;
    // The full comparison is the contract hash; this keeps a mismatched call from being emitted.
    bool same = wf.param_count == sf.params.size();
    for (uint32_t p = 0; same && p < wf.param_count; ++p) {
      const auto &sp = sf.params[p];
      const uint8_t mode = sp.is_copy ? TA_PASS_COPY
                         : sp.is_mut  ? TA_PASS_MUT_VALUE
                         : sp.is_move ? TA_PASS_MOVE
                                      : TA_PASS_VALUE;
      same = wf.params[p].pass_mode == mode;
    }
    if (!same) continue;
    std::string fname = taex_name;
    if (auto dot = fname.find('.'); dot != std::string::npos) fname = fname.substr(0, dot) + "::" + fname.substr(dot + 1);
    sf.is_extern = true;
    sf.is_lib_import = true;
    sf.elf_symbol = "__ta_imp_" + sanitize_sym(b.alias) + "_" + sanitize_sym(fname);
    sf.export_abi = view.header.abi_profile;
    sf.import_alias = b.alias;
    sf.import_block = b.block;
    sf.import_api_hash = b.api_hash;
    sf.import_fn_idx = i;
    sf.import_fn_name = taex_name;
    return true;
  }
  return true; // not in the contract: the module's own code
}


std::string analyzer::qual_in_source_mod(const std::string &base,
                                      const std::string &exp_blk,
                                      const std::string &ns_pfx,
                                      const std::string &name) {
  // `export v1 { ... }` is a scope of the module like a namespace: `demo/counter::v1::def`.
  std::string full = base + "::";
  if (!exp_blk.empty()) full += exp_blk + "::";
  if (!ns_pfx.empty()) full += ns_pfx + "::";
  return full + name;
}


bool analyzer::load_source_names(const resolved_source_module &found, const std::string &name, source_loc loc) {
  const module_ast &mast = found.ast;
  {
    module_inst &inst = modules_[name];
    inst.prefix = name + "::";
    inst.loading = true;
    inst.direct = direct_modules_.count(name) != 0;
  }

  // Flatten top-level `const if` blocks inside the imported source module
  std::vector<const import_decl *> m_imports;
  std::vector<const module_ast::reexport *> m_reexports;
  std::vector<const using_decl *> m_usings;
  std::vector<const error_decl *> m_errors;
  std::vector<const enum_decl *> m_enums;
  std::vector<const const_decl *> m_consts;
  std::vector<const static_decl *> m_statics;
  std::vector<const interface_decl *> m_interfaces;
  std::vector<const class_decl *> m_classes;
  std::vector<const impl_decl *> m_impls;
  std::vector<const fn_decl *> m_functions;
  auto flatten_imp = [&](auto &self, const module_ast &m) -> bool {
    for (const auto &x : m.imports) m_imports.push_back(&x);
    for (const auto &x : m.reexports) m_reexports.push_back(&x);
    for (const auto &x : m.usings) m_usings.push_back(&x);
    for (const auto &x : m.errors) m_errors.push_back(&x);
    for (const auto &x : m.enums) m_enums.push_back(&x);
    for (const auto &x : m.consts) m_consts.push_back(&x);
    for (const auto &x : m.statics) m_statics.push_back(&x);
    for (const auto &x : m.interfaces) m_interfaces.push_back(&x);
    for (const auto &x : m.classes) m_classes.push_back(&x);
    for (const auto &x : m.impls) m_impls.push_back(&x);
    for (const auto &x : m.functions) m_functions.push_back(&x);
    for (const auto &tic : m.top_if_consts) {
      std::string saved_sym = cur_fn_sym_;
      cur_fn_sym_ = "__imp_top_if__";
      expr_info ci = check_expr(tic.cond.get(), tid_bool_);
      cur_fn_sym_ = std::move(saved_sym);
      if (!ok()) return false;
      if (!ci.is_const_bool) {
        fail(tic.loc, "top-level 'const if' condition in imported module '" + mast.module_name + "' must be compile-time bool");
        return false;
      }
      if (ci.const_bool && tic.then_mod) {
        if (!self(self, *tic.then_mod)) return false;
      } else if (!ci.const_bool && tic.else_mod) {
        if (!self(self, *tic.else_mod)) return false;
      }
    }
    return true;
  };
  if (!flatten_imp(flatten_imp, mast)) return false;

  // The module's names carry the prefix `<module>::` here; its bodies checked here see them without.
  const uint32_t scope = static_cast<uint32_t>(src_scopes_.size());
  src_scopes_.push_back(name + "::");
  src_scope_files_.push_back(&mast.source_files);
  src_scope_resolved_.resize(src_scopes_.size(), false);
  src_scope_resolved_.back() = found.names_resolved;
  modules_[name].scope = scope;

  // Its own imports are names in its scope: `io::write` in its body is always its `std/io`, however
  // the module being compiled names that module, if at all. One it cannot resolve leaves the bodies
  // that use it to the module's own compilation.
  for (const auto *oi : m_imports) {
    const std::string oalias = oi->alias.empty() ? oi->primary : oi->alias;
    modules_[name].own_aliases.insert(oalias);
    if (!import_module(*oi, name + "::" + oalias + "::")) {
      res_.error.clear();
      res_.error_file.clear();
      res_.error_line = res_.error_col = 0;
    }
  }
  module_inst &inst = modules_[name];

  // Inside the module a name of its export block is also found without the block, as in its own
  // compilation; a name declared outside the block wins. Repeated as declarations are registered.
  std::set<std::string> blocks;
  for (const auto *x : m_functions) blocks.insert(x->export_block);
  for (const auto *x : m_classes) blocks.insert(x->export_block);
  for (const auto *x : m_interfaces) blocks.insert(x->export_block);
  for (const auto *x : m_errors) blocks.insert(x->export_block);
  for (const auto *x : m_enums) blocks.insert(x->export_block);
  for (const auto *x : m_consts) blocks.insert(x->export_block);
  for (const auto *x : m_usings) blocks.insert(x->export_block);
  blocks.erase("");
  auto expose_blocks = [&]() {
    for (const auto &blk : blocks) alias_scope(inst.prefix, inst.prefix + blk + "::", inst.own_aliases, false);
  };

  // Local lookup tables so types inside the imported module resolve cleanly
  std::unordered_map<std::string, uint32_t> mod_types;
  std::unordered_map<std::string, const type_expr *> mod_usings;
  std::unordered_map<std::string, std::string> mod_class_to_qual;
  std::unordered_map<std::string, std::string> mod_class_block; // a class: its export block

  // 1. Usings
  for (const auto *u_p : m_usings) {
    const auto &u = *u_p;
    std::string local = u.ns_prefix.empty() ? u.alias : (u.ns_prefix + "::" + u.alias);
    mod_usings[local] = u.target.get();
    if (!u.export_block.empty()) {
      mod_usings[u.export_block + "::" + local] = u.target.get();
    }
    std::string qname = qual_in_source_mod(name, u.export_block, u.ns_prefix, u.alias);
    using_map_[qname] = u.target.get();
  }

  // 1b. Errors (use canonical path so linker assigns identical link_id across both .taobj files!)
  for (const auto *ed_p : m_errors) {
    const auto &ed = *ed_p;
    std::string local = ed.ns_prefix.empty() ? ed.path : (ed.ns_prefix + "::" + ed.path);
    std::string qname = qual_in_source_mod(name, ed.export_block, ed.ns_prefix, ed.path);
    if (error_by_name_.count(qname)) continue;
    sem_error_def sed;
    sed.source_name = qname;
    sed.path = local;
    sed.export_block = ed.export_block;
    sed.slot_symbol = "__ta_err_imp_" + sanitize_sym(ast_.module_name) + "_" + std::to_string(res_.errors.size());
    sed.decl_module = mast.module_name;
    sed.lazy = !inst.direct;
    if (block_binding *bb = ed.export_block.empty() ? nullptr : binding_of(name, ed.export_block)) {
      // Of a block bound to its contract: the error of the library the block is bound to.
      sed.decl_alias = bb->alias;
      sed.slot_symbol = "__ta_err_lib_" + sanitize_sym(ast_.module_name) + "_" + std::to_string(res_.errors.size());
      sed.lazy = !bb->direct;
    }
    size_t eidx = res_.errors.size();
    res_.errors.push_back(std::move(sed));
    error_by_name_[qname] = eidx;
  }

  // 1c. Enums & enum flags
  for (const auto *ep : m_enums) {
    const auto &ed = *ep;
    std::string local = ed.ns_prefix.empty() ? ed.name : (ed.ns_prefix + "::" + ed.name);
    std::string qname = qual_in_source_mod(name, ed.export_block, ed.ns_prefix, ed.name);
    uint32_t utid = ed.is_flags ? tid_u32_ : tid_i32_;
    if (ed.underlying_type) {
      utid = resolve_type(ed.underlying_type.get(), "", nullptr, 0, &mod_types, &mod_usings);
      if (!ok()) return false;
    }
    sem_type st;
    st.kind = sem_type_kind::enum_t;
    st.name = qname;
    st.underlying_tid = utid;
    st.is_flags_enum = ed.is_flags;
    st.size = res_.types[utid].size;
    st.align = res_.types[utid].align;
    st.can_default_construct = true;
    std::unordered_map<std::string, int64_t> local_vals;
    int64_t next_seq = 0;
    uint32_t next_bit = 0;
    uint64_t all_mask = 0;
    for (const auto &vd : ed.variants) {
      int64_t val = 0;
      bool is_comp = false;
      if (ed.is_flags) {
        if (vd.value_expr) {
          if (!eval_enum_init_expr(vd.value_expr.get(), local_vals, val)) {
            fail(vd.loc, "enum flags variant '" + vd.name + "' in imported module must be constant");
            return false;
          }
          uint64_t uv = static_cast<uint64_t>(val);
          bool single_bit = (uv != 0) && ((uv & (uv - 1u)) == 0);
          if (single_bit && (all_mask & uv) == 0) {
            all_mask |= uv;
            uint32_t b = 0;
            while (((uv >> b) & 1u) == 0 && b < 64) b++;
            if (b + 1 > next_bit) next_bit = b + 1;
          } else {
            is_comp = true;
          }
        } else {
          uint64_t uv = 1ULL << next_bit++;
          val = static_cast<int64_t>(uv);
          all_mask |= uv;
        }
      } else {
        if (vd.value_expr) {
          if (!eval_enum_init_expr(vd.value_expr.get(), local_vals, val)) {
            fail(vd.loc, "enum variant '" + vd.name + "' in imported module must be constant");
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
    named_types_[qname] = tid;
    mod_types[local] = tid;
    if (!ed.export_block.empty()) mod_types[ed.export_block + "::" + local] = tid;
  }

  // 1d. Module constants: values and arrays of values, checked in the module's own scope
  for (const auto *cd_p : m_consts) {
    const auto &cd = *cd_p;
    std::string qname = qual_in_source_mod(name, cd.export_block, cd.ns_prefix, cd.name);
    if (module_const_by_name_.count(qname)) continue;
    src_scope_guard g_src(*this, scope);
    uint32_t decl_tid = UINT32_MAX;
    if (cd.type) {
      decl_tid = resolve_type(cd.type.get(), "", nullptr, 0, &mod_types, &mod_usings);
      if (!ok()) return false;
    }
    auto elem_of = [](const expr_info &ei, sem_const_elem &out) {
      if (ei.is_const_int) { out.is_int = true; out.ival = ei.const_int; }
      else if (ei.is_const_float) { out.is_float = true; out.fval = ei.const_float; }
      else if (ei.is_const_bool) { out.is_bool = true; out.bval = ei.const_bool; }
      else if (ei.is_const_str) { out.is_str = true; out.sval = ei.const_str; }
      else return false;
      return true;
    };
    std::string saved_sym = cur_fn_sym_;
    cur_fn_sym_ = "__imp_const__" + qname;
    sem_module_const mc;
    mc.source_name = qname;
    mc.global_sym = "__ta_const_imp_" + sanitize_sym(ast_.module_name) + "_" + sanitize_sym(qname);
    bool fits = true;
    if (decl_tid != UINT32_MAX && res_.types[decl_tid].kind == sem_type_kind::array_t &&
        cd.init->kind == expr_kind::tuple_lit && cd.init->elems.size() == res_.types[decl_tid].array_len) {
      mc.type_id = decl_tid;
      mc.is_array = true;
      const uint32_t etid = res_.types[decl_tid].elem_type_id;
      for (const auto &el : cd.init->elems) {
        expr_info eei = check_expr(el.get(), etid);
        sem_const_elem ce{};
        fits = ok() && elem_of(eei, ce);
        if (!fits) break;
        mc.array_elems.push_back(std::move(ce));
      }
    } else {
      expr_info ei = check_expr(cd.init.get(), decl_tid);
      mc.type_id = (decl_tid != UINT32_MAX) ? decl_tid : ei.type_id;
      fits = ok() && elem_of(ei, mc.scalar);
    }
    cur_fn_sym_ = std::move(saved_sym);
    if (!ok() || !fits) {
      // Computed by code (a `const fn` of the module): not a value the importer sees yet.
      res_.error.clear();
      continue;
    }
    size_t mc_idx = res_.module_consts.size();
    res_.module_consts.push_back(std::move(mc));
    module_const_by_name_[qname] = mc_idx;
  }

  // 2. Pre-register classes & unions
  for (const auto *c_p : m_classes) {
    const auto &c = *c_p;
    std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
    std::string qname = qual_in_source_mod(name, c.export_block, c.ns_prefix, c.name);
    sem_type st;
    st.kind = c.is_union ? sem_type_kind::union_t : sem_type_kind::class_t;
    st.name = qname;
    st.abi_profile = c.abi_profile;
    st.has_explicit_abi = c.has_explicit_abi;
    uint32_t tid = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(st));
    named_types_[qname] = tid;
    mod_types[local] = tid;
    mod_class_to_qual[local] = qname;
    mod_class_block[local] = c.export_block;
    if (!c.export_block.empty()) {
      mod_types[c.export_block + "::" + local] = tid;
      mod_class_to_qual[c.export_block + "::" + local] = qname;
    }
  }

  // 3. Flatten interfaces from imported module (non-recursive simple parents supported)
  std::unordered_map<std::string, const interface_decl *> mod_ifaces;
  std::unordered_map<std::string, std::string> mod_iface_to_qual;
  for (const auto *iface_p : m_interfaces) {
    const auto &iface = *iface_p;
    std::string local = iface.ns_prefix.empty() ? iface.name : (iface.ns_prefix + "::" + iface.name);
    std::string qname = qual_in_source_mod(name, iface.export_block, iface.ns_prefix, iface.name);
    mod_ifaces[local] = &iface;
    mod_iface_to_qual[local] = qname;
    if (!iface.export_block.empty()) {
      mod_ifaces[iface.export_block + "::" + local] = &iface;
      mod_iface_to_qual[iface.export_block + "::" + local] = qname;
    }
  }
  std::unordered_map<std::string, flat_iface> mod_flat_ifaces;
  auto flatten_mod_iface = [&](auto &self_rec, const std::string &local_name,
                               std::set<std::string> &vis) -> bool {
    if (mod_flat_ifaces.count(local_name)) return true;
    auto it = mod_ifaces.find(local_name);
    if (it == mod_ifaces.end()) {
      fail(loc, "unknown interface '" + local_name + "' in imported module " + mast.module_name);
      return false;
    }
    if (vis.count(local_name)) {
      fail(loc, "cyclic interface inheritance in imported module " + mast.module_name);
      return false;
    }
    vis.insert(local_name);
    flat_iface fi;
    fi.name = local_name;
    const interface_decl *iast = it->second;
    for (const auto &ptp : iast->parents) {
      std::string p = ptp ? ptp->name : "";
      if (!self_rec(self_rec, p, vis)) return false;
      for (const auto &f : mod_flat_ifaces[p].fields) {
        bool dup = false;
        for (const auto &ef : fi.fields) if (ef.name == f.name) { dup = true; break; }
        if (!dup) fi.fields.push_back(f);
      }
      for (const auto &m : mod_flat_ifaces[p].methods) {
        bool dup = false;
        for (const auto &em : fi.methods) if (em.name == m.name) { dup = true; break; }
        if (!dup) fi.methods.push_back(m);
      }
    }
    for (const auto &f : iast->fields) {
      uint32_t ft = resolve_type(f.type.get(), "", nullptr, 0, &mod_types, &mod_usings);
      if (!ok()) return false;
      fi.fields.push_back({f.name, ft, 0, f.is_mut});
    }
    for (const auto &m : iast->methods) {
      flat_iface::method_sig ms;
      ms.name = m.name;
      ms.is_pure = m.is_pure;
      ms.is_unsafe = m.is_unsafe;
      for (const auto &p : m.params) {
        if (p.is_this) ms.receiver_mut = p.is_mut;
        else {
          uint32_t pt = resolve_type(p.type.get(), "", nullptr, 0, &mod_types, &mod_usings);
          if (!ok()) return false;
          ms.param_types.push_back(pt);
          ms.param_is_mut.push_back(p.is_mut);
          ms.param_is_copy.push_back(p.is_copy);
          ms.param_is_move.push_back(p.is_move);
        }
      }
      ms.ret_type = resolve_type(m.ret_type.get(), "", nullptr, 0, &mod_types, &mod_usings);
      if (!ok()) return false;
      fi.methods.push_back(std::move(ms));
    }
    vis.erase(local_name);
    mod_flat_ifaces[local_name] = std::move(fi);
    return true;
  };

  for (const auto *iface_p : m_interfaces) {
    const auto &iface = *iface_p;
    std::string local = iface.ns_prefix.empty() ? iface.name : (iface.ns_prefix + "::" + iface.name);
    std::set<std::string> vis;
    if (!flatten_mod_iface(flatten_mod_iface, local, vis)) return false;
    std::string qname = qual_in_source_mod(name, iface.export_block, iface.ns_prefix, iface.name);
    flat_ifaces_[qname] = mod_flat_ifaces[local];
    flat_ifaces_[qname].name = qname;
    register_sem_iface(qname, flat_ifaces_[qname], "", "");
  }

  expose_blocks();

  // 4. Populate class & union fields, inheritance, and layouts
  {
    src_scope_guard g_fields(*this, scope); // field types may name the module's own imports
    for (const auto *c_p : m_classes) {
      const auto &c = *c_p;
      if (!c.template_params.empty()) continue;
      std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      uint32_t tid = mod_types.at(local);
      for (const auto &itp : c.ifaces) {
        if (itp && itp->kind == type_expr_kind::named) {
          auto bit = mod_types.find(itp->name);
          if (bit != mod_types.end() && res_.types[bit->second].kind == sem_type_kind::class_t) {
            res_.types[tid].base_class_tid = bit->second;
            res_.types[tid].base_class_name = res_.types[bit->second].name;
            res_.types[tid].fields = res_.types[bit->second].fields;
            res_.types[tid].base_field_count = static_cast<uint32_t>(res_.types[bit->second].fields.size());
          } else {
            auto qit = mod_iface_to_qual.find(itp->name);
            if (qit != mod_iface_to_qual.end()) {
              res_.types[tid].implemented_ifaces.insert(qit->second);
            }
          }
        }
      }
      if (c.from_iface) {
        std::string fname = c.from_iface->name;
        auto it = mod_flat_ifaces.find(fname);
        if (it == mod_flat_ifaces.end()) {
          fail(loc, "unknown interface '" + fname + "' in imported module " + mast.module_name);
          return false;
        }
        for (const auto &ff : it->second.fields) {
          res_.types[tid].fields.push_back(ff);
        }
        auto qit = mod_iface_to_qual.find(fname);
        if (qit != mod_iface_to_qual.end()) {
          res_.types[tid].implemented_ifaces.insert(qit->second);
        }
      }
      for (const auto &f : c.fields) {
        uint32_t ft = resolve_type(f.type.get(), local, nullptr, 0, &mod_types, &mod_usings);
        if (!ok()) return false;
        res_.types[tid].fields.push_back({f.name, ft, 0, f.is_mut, false, f.default_expr.get()});
      }
      type_scope_[tid] = scope;
      if (c.is_union) {
        compute_union_layout(res_.types[tid]);
      } else {
        compute_struct_layout(res_.types[tid]);
      }
    }
  }

  // Its statics: a body of the module compiled here (a template instance) uses the module's one
  // storage, which the module's own code defines.
  for (const auto *sp : m_statics) {
    src_scope_guard g_static(*this, scope);
    const std::string qname = sp->ns_prefix.empty() ? sp->name : sp->ns_prefix + "::" + sp->name;
    const std::string gsym = "__ta_stat_" + sanitize_sym(mast.module_name) + "__" + sanitize_sym(qname);
    if (!register_single_static(inst.prefix + qname, gsym, "", "", sp->is_mut, sp->type.get(), sp->init.get(),
                                sp->loc)) {
      return false;
    }
    res_.static_vars.back().is_module_level = true;
    res_.static_vars.back().is_extern = true;
  }

  // Helper to register external function / method from imported source module
  auto reg_extern_fn = [&](const fn_decl &f, const std::string &local_owner) -> bool {
    if (!f.has_body && !f.is_defaulted) return true; // avoid duplicating forward decl + def as __ov1!
    src_scope_guard g_src(*this, scope); // its signature names the module's own types
    if (is_template_fn(f)) {
      std::string qname = qual_in_source_mod(name, f.export_block, f.ns_prefix, f.name);
      generic_overloads_[qname].push_back(&f);
      decl_scope_[&f] = scope;
      return true;
    }
    if (f.is_const_fn && local_owner.empty()) {
      // Evaluated here, at compile time, from its source.
      const_fns_[qual_in_source_mod(name, f.export_block, f.ns_prefix, f.name)] = &f;
      decl_scope_[&f] = scope;
      return true;
    }
    sem_fn sf;
    sf.is_extern = true;
    sf.is_pure = f.is_pure;
    sf.is_unsafe = f.is_unsafe;
    sf.export_abi = f.export_abi;
    sf.body = nullptr;
    if (f.is_pure && local_owner.empty()) {
      // A runtime call needs only the signature. The interpreter asks for the
      // body when a constant evaluation actually reaches this declaration.
      sf.pure_decl = &f;
      sf.src_scope = scope;
    }
    if (local_owner.empty()) {
      sf.source_name = qual_in_source_mod(name, f.export_block, f.ns_prefix, f.name);
      sf.elf_symbol = make_fn_elf_sym(mast.module_name, f.export_block, f.ns_prefix, "", f.name);
    } else {
      auto qit = mod_class_to_qual.find(local_owner);
      if (qit == mod_class_to_qual.end()) return true;
      sf.owner_class = qit->second;
      sf.source_name = qit->second + "::" + f.name;
      sf.elf_symbol = make_fn_elf_sym(mast.module_name, "", "", local_owner, f.name);
    }

    bool has_explicit_this = !f.params.empty() && f.params[0].is_this;
    if (!local_owner.empty() && !has_explicit_this) {
      sf.params.push_back({"this", mod_types.at(local_owner), true, false, false, true});
    }

    std::unordered_map<std::string, uint32_t> pmap;
    for (const auto &p : f.params) {
      uint32_t pt = resolve_type(p.type.get(), local_owner, &pmap, 0, &mod_types, &mod_usings);
      if (!ok()) return false;
      sf.params.push_back({p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()});
      pmap[p.name] = pt;
    }
    sf.ret_type_id = resolve_type(f.ret_type.get(), local_owner, &pmap, 0, &mod_types, &mod_usings);
    if (!ok()) return false;

    if (!local_owner.empty()) {
      auto &ct = res_.types[mod_types.at(local_owner)];
      if (f.is_dtor) {
        ct.dtor_symbol = sf.elf_symbol;
        ct.dtor_returns_error = (sf.ret_type_id == tid_err_);
      } else if (f.is_copy) {
        ct.copy_symbol = sf.elf_symbol;
      } else if (f.is_move) {
        ct.move_symbol = sf.elf_symbol;
      } else if (f.is_swap) {
        ct.swap_symbol = sf.elf_symbol;
      }
    }

    size_t idx = res_.functions.size();
    sf.decl_module = name;
    if (local_owner.empty()) {
      auto &ovs = fn_overloads_[sf.source_name];
      if (!ovs.empty() && sf.export_block.empty()) {
        sf.elf_symbol += "__ov" + std::to_string(ovs.size());
      }
      sf.decl_block = f.export_block;
      if (block_binding *bb = f.export_block.empty() ? nullptr : binding_of(name, f.export_block)) {
        if (!route_to_contract(sf, *bb, f.ns_prefix.empty() ? f.name : f.ns_prefix + "::" + f.name, f.loc)) return false;
      }
      res_.functions.push_back(std::move(sf));
      ovs.push_back(idx);
    } else {
      // A method of a class of a bound block: `Class.method` of its contract.
      auto bit = mod_class_block.find(local_owner);
      sf.decl_block = bit == mod_class_block.end() ? std::string() : bit->second;
      if (block_binding *bb = sf.decl_block.empty() ? nullptr : binding_of(name, sf.decl_block)) {
        if (!route_to_contract(sf, *bb, local_owner + "." + f.name, f.loc)) return false;
      }
      res_.functions.push_back(std::move(sf));
      methods_[res_.functions[idx].source_name] = idx;
    }
    return true;
  };

  for (const auto *f_p : m_functions) {
    if (!reg_extern_fn(*f_p, "")) return false;
  }
  for (const auto *c_p : m_classes) {
    const auto &c = *c_p;
    std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
    for (const auto &m : c.methods) {
      if (!reg_extern_fn(m, local)) return false;
    }
  }
  for (const auto *im_p : m_impls) {
    const auto &im = *im_p;
    // Map impl class name to its canonical local name in mast
    std::string canon = im.class_name;
    for (const auto *c_p : m_classes) {
      const auto &c = *c_p;
      std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      if (im.class_name == local || (!c.export_block.empty() && im.class_name == c.export_block + "::" + local)) {
        canon = local;
        break;
      }
    }
    for (const auto &m : im.methods) {
      if (!reg_extern_fn(m, canon)) return false;
    }
  }

  // A function a block re-exports is part of its contract too.
  for (const auto *rx_p : m_reexports) {
    block_binding *bb = binding_of(name, rx_p->block_name);
    auto fit = fn_overloads_.find(inst.prefix + rx_p->target_name);
    if (fit == fn_overloads_.end() || fit->second.size() != 1) continue;
    sem_fn &rf = res_.functions[fit->second[0]];
    if (rf.is_lib_import) continue;
    rf.decl_block = rx_p->block_name;
    if (bb && !route_to_contract(rf, *bb, rx_p->target_name, rx_p->loc)) return false;
  }

  expose_blocks();
  modules_[name].loading = false;
  return true;
}




bool analyzer::load_contract_names(block_binding &b, source_loc loc) {
  b.loaded = true;
  const ta_export_view_t &view = b.view;
  const std::string scope = b.module + "::" + b.block;

  // 1a. Pre-allocate imported interfaces from IfaceDef[]
  std::vector<uint32_t> wire_iface_to_local(view.header.iface_count, 0);
  for (uint32_t i = 0; i < view.header.iface_count; ++i) {
    std::string ifname = pool_str(view.strings, view.ifaces[i].name_str);
    std::string qifname = scope + "::" + ifname;
    sem_iface si;
    si.name = qifname;
    uint32_t lidx = static_cast<uint32_t>(res_.ifaces.size());
    res_.ifaces.push_back(std::move(si));
    iface_idx_by_name_[qifname] = lidx;
    wire_iface_to_local[i] = lidx;
  }

  // 1b. Pre-allocate nominal types (CLASS, TUPLE, RUNTIME_IFACE) from TypeDef[] (TypeId = TA_TYPE_USER_BASE + i)
  std::unordered_map<uint32_t, uint32_t> wire_to_local;
  for (uint32_t i = 0; i < view.header.type_count; ++i) {
    const auto &wt = view.types[i];
    uint32_t wtid = TA_TYPE_USER_BASE + i;
    std::string tname = pool_str(view.strings, wt.name_str);
    if (wt.kind == TA_TYPE_KIND_CLASS) {
      sem_type stype;
      stype.kind = sem_type_kind::class_t;
      stype.name = scope + "::" + tname;
      stype.abi_profile = wt.abi_profile_str ? pool_str(view.strings, wt.abi_profile_str)
                                             : std::string(view.header.abi_profile);
      stype.has_explicit_abi = true;
      stype.size = wt.size;
      stype.align = wt.align ? wt.align : 1u;
      uint32_t ltid = static_cast<uint32_t>(res_.types.size());
      res_.types.push_back(std::move(stype));
      named_types_[scope + "::" + tname] = ltid;
      wire_to_local[wtid] = ltid;
    } else if (wt.kind == TA_TYPE_KIND_TUPLE) {
      sem_type stype;
      stype.kind = sem_type_kind::tuple_t;
      stype.name = scope + "::" + tname;
      stype.size = wt.size;
      stype.align = wt.align ? wt.align : 1u;
      uint32_t ltid = static_cast<uint32_t>(res_.types.size());
      res_.types.push_back(std::move(stype));
      wire_to_local[wtid] = ltid;
    } else if (wt.kind == TA_TYPE_KIND_UNION) {
      sem_type stype;
      stype.kind = sem_type_kind::union_t;
      stype.name = scope + "::" + tname;
      stype.size = wt.size;
      stype.align = wt.align ? wt.align : 1u;
      uint32_t ltid = static_cast<uint32_t>(res_.types.size());
      res_.types.push_back(std::move(stype));
      named_types_[scope + "::" + tname] = ltid;
      wire_to_local[wtid] = ltid;
    } else if (wt.kind == TA_TYPE_KIND_RUNTIME_IFACE) {
      uint32_t ltid = intern_runtime_iface_type(wire_iface_to_local[wt.iface_idx], wt.ownership);
      wire_to_local[wtid] = ltid;
    } else if (wt.kind == TA_TYPE_KIND_ENUM) {
      sem_type stype;
      stype.kind = sem_type_kind::enum_t;
      stype.name = scope + "::" + tname;
      stype.underlying_tid = wt.elem_type_id; // built-in ids match init_builtin_types()
      stype.is_flags_enum = (wt.enum_flags & TA_ENUM_FLAG_FLAGS) != 0;
      stype.size = res_.types[wt.elem_type_id].size;
      stype.align = res_.types[wt.elem_type_id].align;
      stype.can_default_construct = true;
      uint64_t mask = 0;
      for (uint32_t k = 0; k < wt.variant_count; ++k) {
        const auto &wv = wt.variants[k];
        stype.enum_variants.push_back({pool_str(view.strings, wv.name_str), static_cast<int64_t>(wv.value),
                                       wv.is_composite != 0});
        if (!wv.is_composite) mask |= wv.value;
      }
      stype.all_flags_mask = stype.is_flags_enum ? mask : 0;
      uint32_t ltid = static_cast<uint32_t>(res_.types.size());
      res_.types.push_back(std::move(stype));
      named_types_[scope + "::" + tname] = ltid;
      wire_to_local[wtid] = ltid;
    }
  }

  auto map_wire_tid = [&](uint32_t wtid, uint32_t &out_tid) -> bool {
    if (wtid <= TA_TYPE_BUILTIN_MAX_DEFINED) {
      out_tid = wtid; // 1:1 with init_builtin_types() (0..15)
      return true;
    }
    auto it = wire_to_local.find(wtid);
    if (it == wire_to_local.end()) return false;
    out_tid = it->second;
    return true;
  };

  // 2a. Resolve structural types (VIEW, UNIQUE, SHARED, VARIANT) in dependency order without duplicates
  bool progress = true;
  while (progress) {
    progress = false;
    for (uint32_t i = 0; i < view.header.type_count; ++i) {
      uint32_t wtid = TA_TYPE_USER_BASE + i;
      if (wire_to_local.count(wtid)) continue;
      const auto &wt = view.types[i];
      if (wt.kind == TA_TYPE_KIND_VIEW) {
        uint32_t etid = 0;
        if (!map_wire_tid(wt.elem_type_id, etid)) continue;
        wire_to_local[wtid] = intern_view_type(etid, wt.is_mut != 0);
        progress = true;
      } else if (wt.kind == TA_TYPE_KIND_FLAGS) {
        uint32_t etid = 0;
        if (!map_wire_tid(wt.elem_type_id, etid)) continue;
        wire_to_local[wtid] = intern_flags_type(etid, loc);
        if (!ok()) return false;
        progress = true;
      } else if (wt.kind == TA_TYPE_KIND_REF) {
        uint32_t etid = 0;
        if (!map_wire_tid(wt.elem_type_id, etid)) continue;
        wire_to_local[wtid] = intern_ref_type(etid, wt.is_mut != 0);
        progress = true;
      } else if (wt.kind == TA_TYPE_KIND_UNIQUE) {
        uint32_t etid = 0;
        if (!map_wire_tid(wt.elem_type_id, etid)) continue;
        wire_to_local[wtid] = intern_unique_type(etid);
        progress = true;
      } else if (wt.kind == TA_TYPE_KIND_SHARED) {
        uint32_t etid = 0;
        if (!map_wire_tid(wt.elem_type_id, etid)) continue;
        uint32_t canon_tid = intern_shared_type(etid, loc);
        if (!ok()) return false;
        wire_to_local[wtid] = canon_tid;
        progress = true;
      } else if (wt.kind == TA_TYPE_KIND_VARIANT) {
        std::vector<uint32_t> alts;
        bool ready = true;
        for (uint32_t k = 0; k < wt.alt_count; ++k) {
          uint32_t atid = 0;
          if (!map_wire_tid(wt.alt_type_ids[k], atid)) { ready = false; break; }
          alts.push_back(atid);
        }
        if (!ready) continue;
        uint32_t canon_tid = intern_variant_type(alts, loc);
        if (!ok()) return false;
        wire_to_local[wtid] = canon_tid;
        progress = true;
      } else if (wt.kind == TA_TYPE_KIND_ARRAY) {
        uint32_t etid = 0;
        if (!map_wire_tid(wt.elem_type_id, etid)) continue;
        wire_to_local[wtid] = intern_array_type(etid, wt.array_len);
        progress = true;
      } else if (wt.kind == TA_TYPE_KIND_FN_PTR) {
        uint32_t rtid = 0;
        if (!map_wire_tid(wt.fn_ret_tid, rtid)) continue;
        std::vector<uint32_t> ptids;
        std::vector<bool> pmuts;
        bool ready = true;
        for (uint32_t k = 0; k < wt.fn_param_cnt; ++k) {
          uint32_t ptid = 0;
          if (!map_wire_tid(wt.fn_params[k].type_id, ptid)) { ready = false; break; }
          ptids.push_back(ptid);
          pmuts.push_back(wt.fn_params[k].pass_mode == TA_PASS_MUT_VALUE);
        }
        if (!ready) continue;
        wire_to_local[wtid] = intern_fn_ptr_type(ptids, pmuts, rtid);
        progress = true;
      }
    }
  }

  // A field default from ConstDef[], rebuilt as the literal expression it was folded from, so
  // that the consumer checks and lowers it like a default written in its own source.
  auto literal = [&](auto &self, uint32_t idx) -> expr_ptr {
    const auto &k = view.consts[idx];
    auto e = std::make_unique<expr>();
    e->loc = loc;
    auto negated = [&](expr_ptr inner) {
      auto u = std::make_unique<expr>();
      u->kind = expr_kind::unary;
      u->loc = loc;
      u->op = token_kind::minus;
      u->lhs = std::move(inner);
      return u;
    };
    auto int_literal = [&](uint64_t bits, bool is_signed) {
      auto l = std::make_unique<expr>();
      l->kind = expr_kind::int_lit;
      l->loc = loc;
      const bool neg = is_signed && static_cast<int64_t>(bits) < 0;
      l->int_val = neg ? (~bits + 1u) : bits;
      return neg ? negated(std::move(l)) : std::move(l);
    };
    auto cast_call = [&](const std::string &callee, expr_ptr arg) {
      e->kind = expr_kind::call;
      e->lhs = std::make_unique<expr>();
      e->lhs->kind = expr_kind::ident;
      e->lhs->loc = loc;
      e->lhs->text = callee;
      e->elems.push_back(std::move(arg));
    };
    switch (k.kind) {
      case TA_CONST_INT:
        if (k.type_id >= TA_TYPE_USER_BASE) {
          const auto &et = res_.types[wire_to_local.at(k.type_id)];
          expr_ptr arg = int_literal(k.bits, is_signed_int(res_.types[et.underlying_tid].kind));
          if (et.kind == sem_type_kind::flags_t) {
            // `flags(module::block::E)(bits)`
            auto named = std::make_unique<type_expr>();
            named->loc = loc;
            named->name = res_.types[et.elem_type_id].name;
            auto fl = std::make_unique<type_expr>();
            fl->kind = type_expr_kind::flags_t;
            fl->loc = loc;
            fl->args.push_back(std::move(named));
            e->kind = expr_kind::call;
            e->lhs = std::make_unique<expr>();
            e->lhs->kind = expr_kind::type_value;
            e->lhs->loc = loc;
            e->lhs->target_type = std::move(fl);
            e->elems.push_back(std::move(arg));
          } else {
            cast_call(et.name, std::move(arg));
          }
        } else if (k.type_id == TA_TYPE_BOOL) {
          e->kind = expr_kind::bool_lit;
          e->bool_val = k.bits != 0;
        } else if (k.type_id == TA_TYPE_POINTER) {
          e->kind = expr_kind::null_lit;
        } else if (k.type_id == TA_TYPE_ERROR) {
          cast_call("error", int_literal(0, false));
        } else {
          return int_literal(k.bits, is_signed_int(res_.types[k.type_id].kind));
        }
        return e;
      case TA_CONST_FLOAT: {
        double d = 0.0;
        std::memcpy(&d, &k.bits, sizeof(d));
        e->kind = expr_kind::float_lit;
        e->float_val = std::signbit(d) ? -d : d;
        return std::signbit(d) ? negated(std::move(e)) : std::move(e);
      }
      case TA_CONST_BYTES:
        e->kind = expr_kind::string_lit;
        e->text.assign(reinterpret_cast<const char *>(k.bytes), k.len);
        return e;
      default:
        e->kind = expr_kind::tuple_lit;
        for (uint32_t j = 0; j < k.elem_count; ++j) {
          e->elems.push_back(self(self, k.elems[j].const_ref - 1u));
          e->elem_names.push_back(k.elems[j].name_str ? pool_str(view.strings, k.elems[j].name_str) : std::string());
        }
        return e;
    }
  };

  // 2b. Populate fields of imported classes, tuples & unions
  for (uint32_t i = 0; i < view.header.type_count; ++i) {
    const auto &wt = view.types[i];
    if (wt.kind != TA_TYPE_KIND_CLASS && wt.kind != TA_TYPE_KIND_TUPLE &&
        wt.kind != TA_TYPE_KIND_UNION) continue;
    uint32_t ltid = wire_to_local.at(TA_TYPE_USER_BASE + i);
    for (uint32_t k = 0; k < wt.field_count; ++k) {
      uint32_t ftid = 0;
      if (!map_wire_tid(wt.fields[k].type_id, ftid)) {
        fail(loc, "unsupported field type in imported .taexp '" + scope + "'");
        return false;
      }
      std::string fname = wt.fields[k].name_str ? pool_str(view.strings, wt.fields[k].name_str)
                                                : std::to_string(k);
      res_.types[ltid].fields.push_back({fname, ftid, wt.fields[k].offset, true});
      if (wt.kind == TA_TYPE_KIND_CLASS && wt.fields[k].default_const) {
        res_.synthetic_exprs.push_back(literal(literal, wt.fields[k].default_const - 1u));
        res_.types[ltid].fields.back().default_expr = res_.synthetic_exprs.back().get();
      }
    }
  }

  // 2b. Populate imported interfaces (fields & methods) and register into flat_ifaces_
  for (uint32_t i = 0; i < view.header.iface_count; ++i) {
    const auto &wi = view.ifaces[i];
    uint32_t lidx = wire_iface_to_local[i];
    auto &si = res_.ifaces[lidx];
    flat_iface fi;
    fi.name = si.name;
    for (uint32_t k = 0; k < wi.field_count; ++k) {
      uint32_t ftid = 0;
      if (!map_wire_tid(wi.fields[k].type_id, ftid)) {
        fail(loc, "unsupported interface field type in imported .taexp");
        return false;
      }
      std::string fname = pool_str(view.strings, wi.fields[k].name_str);
      sem_field sf{fname, ftid, 0, wi.fields[k].is_mut != 0};
      si.fields.push_back(sf);
      fi.fields.push_back(sf);
    }
    for (uint32_t k = 0; k < wi.method_count; ++k) {
      const auto &wm = wi.methods[k];
      uint32_t rtid = 0;
      if (!map_wire_tid(wm.ret_type_id, rtid)) {
        fail(loc, "unsupported interface method return type in imported .taexp");
        return false;
      }
      sem_iface_method sm;
      sm.name = pool_str(view.strings, wm.name_str);
      sm.receiver_mut = (wm.receiver_mode == TA_PASS_MUT_VALUE);
      sm.ret_type = rtid;
      flat_iface::method_sig ms;
      ms.name = sm.name;
      ms.receiver_mut = sm.receiver_mut;
      ms.ret_type = rtid;
      for (uint32_t p = 0; p < wm.param_count; ++p) {
        uint32_t ptid = 0;
        if (!map_wire_tid(wm.params[p].type_id, ptid)) {
            fail(loc, "unsupported interface method param type in imported .taexp");
          return false;
        }
        bool pmut = (wm.params[p].pass_mode == TA_PASS_MUT_VALUE);
        bool pcop = (wm.params[p].pass_mode == TA_PASS_COPY);
        bool pmov = (wm.params[p].pass_mode == TA_PASS_MOVE);
        sm.param_types.push_back(ptid);
        sm.param_is_mut.push_back(pmut);
        sm.param_is_copy.push_back(pcop);
        sm.param_is_move.push_back(pmov);
        ms.param_types.push_back(ptid);
        ms.param_is_mut.push_back(pmut);
        ms.param_is_copy.push_back(pcop);
        ms.param_is_move.push_back(pmov);
      }
      si.methods.push_back(std::move(sm));
      fi.methods.push_back(std::move(ms));
    }
    flat_ifaces_[si.name] = std::move(fi);
    iface_ancestors_[si.name].insert(si.name);
  }

  // 2c. The interfaces each imported class implements
  for (uint32_t i = 0; i < view.header.type_count; ++i) {
    const auto &wt = view.types[i];
    if (wt.kind != TA_TYPE_KIND_CLASS) continue;
    uint32_t ltid = wire_to_local.at(TA_TYPE_USER_BASE + i);
    for (uint32_t k = 0; k < wt.impl_iface_count; ++k) {
      res_.types[ltid].implemented_ifaces.insert(res_.ifaces[wire_iface_to_local[wt.impl_ifaces[k]]].name);
    }
  }

  // 2d. Its public errors: `module::block::path`. The linker gives each the identity of the error
  // the library bound to the alias of the block declares.
  for (uint32_t i = 0; i < view.header.pub_error_count; ++i) {
    const std::string path = pool_str(view.strings, view.pub_error_strs[i]);
    const std::string qname = scope + "::" + path;
    if (error_by_name_.count(qname)) continue;
    sem_error_def sed;
    sed.source_name = qname;
    sed.path = path;
    sed.export_block = b.block;
    sed.slot_symbol = "__ta_err_lib_" + sanitize_sym(ast_.module_name) + "_" + std::to_string(res_.errors.size());
    sed.decl_alias = b.alias;
    sed.lazy = !b.direct;
    error_by_name_[qname] = res_.errors.size();
    res_.errors.push_back(std::move(sed));
  }

  // 2e. Its constants: `module::block::name`, compile-time values like constants of the consumer's own,
  // each with its own copy in the consumer's object.
  for (uint32_t i = 0; i < view.header.value_count; ++i) {
    const auto &wv = view.values[i];
    const std::string name = pool_str(view.strings, wv.name_str);
    const std::string qname = scope + "::" + name;
    if (module_const_by_name_.count(qname)) continue;
    const auto &k = view.consts[wv.const_ref - 1u];
    sem_module_const mc;
    mc.source_name = qname;
    mc.global_sym = "__ta_const_lib_" + sanitize_sym(ast_.module_name) + "_" + sanitize_sym(qname);
    if (!map_wire_tid(k.type_id, mc.type_id)) {
      fail(loc, "unsupported type of constant '" + name + "' in .taexp");
      return false;
    }
    auto scalar = [&](const ta_export_const_info_t &c, uint32_t ltid, sem_const_elem &out) {
      if (c.kind == TA_CONST_INT && res_.types[ltid].kind == sem_type_kind::bool_t) {
        out.is_bool = true;
        out.bval = c.bits != 0;
      } else if (c.kind == TA_CONST_INT) {
        out.is_int = true;
        out.ival = static_cast<int64_t>(c.bits);
      } else if (c.kind == TA_CONST_FLOAT) {
        out.is_float = true;
        std::memcpy(&out.fval, &c.bits, sizeof(out.fval));
      } else if (c.kind == TA_CONST_BYTES) {
        out.is_str = true;
        out.sval.assign(reinterpret_cast<const char *>(c.bytes), c.len);
      } else {
        return false;
      }
      return true;
    };
    bool fits = true;
    if (k.kind == TA_CONST_AGG) {
      const auto &at = res_.types[mc.type_id];
      fits = at.kind == sem_type_kind::array_t && at.array_len == k.elem_count;
      mc.is_array = true;
      for (uint32_t e = 0; fits && e < k.elem_count; ++e) {
        sem_const_elem ce{};
        fits = scalar(view.consts[k.elems[e].const_ref - 1u], at.elem_type_id, ce);
        mc.array_elems.push_back(std::move(ce));
      }
    } else {
      fits = scalar(k, mc.type_id, mc.scalar);
    }
    if (!fits) {
      fail(loc, "constant '" + name + "' in .taexp is neither a value nor an array of values");
      return false;
    }
    module_const_by_name_[qname] = res_.module_consts.size();
    res_.module_consts.push_back(std::move(mc));
  }

  // 3. Register imported library functions (`module::block::fn` -> ObjImportReq on use)
  for (uint32_t i = 0; i < view.header.fn_count; ++i) {
    const auto &wf = view.fns[i];
    std::string fname = pool_str(view.strings, wf.name_str);
    uint32_t rtid = 0;
    if (!map_wire_tid(wf.ret_type_id, rtid)) {
      fail(loc, "unsupported return type for '" + fname + "' in .taexp");
      return false;
    }

    // `Class.method`: a method of an imported class, its receiver first
    const bool is_method = (wf.flags & TA_FN_FLAG_METHOD) != 0;
    std::string owner;
    if (is_method) {
      auto dot = fname.find('.');
      owner = scope + "::" + fname.substr(0, dot);
      uint32_t otid = 0;
      if (dot == std::string::npos || !map_wire_tid(wf.params[0].type_id, otid) || res_.types[otid].name != owner) {
        fail(loc, "invalid method '" + fname + "' in .taexp");
        return false;
      }
      fname = fname.substr(0, dot) + "::" + fname.substr(dot + 1);
    }

    sem_fn sf;
    sf.source_name = scope + "::" + fname;
    sf.owner_class = owner;
    sf.elf_symbol = "__ta_imp_" + sanitize_sym(b.alias) + "_" + sanitize_sym(fname);
    sf.decl_module = b.module;
    sf.decl_block = b.block;
    sf.ret_type_id = rtid;
    sf.is_pure = (wf.flags & TA_FN_FLAG_PURE) != 0;
    sf.is_unsafe = (wf.flags & TA_FN_FLAG_UNSAFE_BOUNDARY) != 0;
    sf.is_extern = true;
    sf.is_lib_import = true;
    sf.export_abi = view.header.abi_profile;
    sf.import_alias = b.alias;
    sf.import_block = b.block;
    std::memcpy(sf.import_api_hash.data(), view.exec_api_hash, TA_HASH_SIZE);
    sf.import_fn_idx = i;
    sf.import_fn_name = pool_str(view.strings, wf.name_str);  // Keep the TAEX spelling Class.method.

    for (uint32_t p = 0; p < wf.param_count; ++p) {
      uint32_t ptid = 0;
      if (!map_wire_tid(wf.params[p].type_id, ptid)) {
        fail(loc, "unsupported parameter type for '" + fname + "' in .taexp");
        return false;
      }
      sf.params.push_back({is_method && p == 0 ? std::string("this") : "p" + std::to_string(p), ptid,
                           wf.params[p].pass_mode == TA_PASS_MUT_VALUE,
                           wf.params[p].pass_mode == TA_PASS_COPY,
                           wf.params[p].pass_mode == TA_PASS_MOVE, is_method && p == 0});
    }

    size_t idx = res_.functions.size();
    res_.functions.push_back(std::move(sf));
    if (is_method) {
      methods_[res_.functions[idx].source_name] = idx;
    } else {
      fn_overloads_[res_.functions[idx].source_name].push_back(idx);
    }
  }

  return true;
}




bool analyzer::is_iface_constraint_type(const type_expr *te) const {
  if (!te) return false;
  if (te->kind == type_expr_kind::any_t ||
      te->kind == type_expr_kind::fn_any_t ||
      te->kind == type_expr_kind::fn_iface_t) return true;
  if (te->kind == type_expr_kind::named) {
    if (is_numeric_iface_name(te->name)) return true;
    if (iface_ast_.count(te->name) || flat_ifaces_.count(te->name)) return true;
    auto uit = using_map_.find(te->name);
    if (uit != using_map_.end() && uit->second) {
      return is_iface_constraint_type(uit->second);
    }
  }
  if (te->kind == type_expr_kind::applied) {
    if (iface_templates_.count(te->name)) return true;
  }
  return false;
}


bool analyzer::has_infer_pattern(const type_expr *te) const {
  if (!te) return false;
  if (te->kind == type_expr_kind::infer_type_param) return true;
  for (const auto &a : te->args) {
    if (has_infer_pattern(a.get())) return true;
  }
  for (const auto &ea : te->expr_args) {
    if (ea && ea->kind == expr_kind::infer_const_param) return true;
  }
  for (const auto &aa : te->app_args) {
    if (!aa.is_expr && has_infer_pattern(aa.type.get())) return true;
    if (aa.is_expr && aa.expr_val && aa.expr_val->kind == expr_kind::infer_const_param) return true;
  }
  if (te->fn_ret_type && has_infer_pattern(te->fn_ret_type.get())) return true;
  return false;
}


bool analyzer::is_template_fn(const fn_decl &f) const {
  for (const auto &p : f.params) {
    if (p.is_type_param || p.is_const || p.is_vaargs || p.is_vatypes) return true;
    if (is_iface_constraint_type(p.type.get())) return true;
    if (has_infer_pattern(p.type.get())) return true;
  }
  return false;
}


bool analyzer::register_special_class_op(const fn_decl &f, sem_fn &sf, const std::string &owner_class) {
  uint32_t ctid = named_types_.at(owner_class);
  auto &ct = res_.types[ctid];
  if (f.is_ctor) {
    if (sf.ret_type_id != tid_unit_ && sf.ret_type_id != tid_err_) {
      fail(f.loc, "ctor return type must be omitted (void) or 'error'");
      return false;
    }
    sf.elf_symbol = make_fn_elf_sym(ast_.module_name, "", "", owner_class,
                                    "__ctor_" + std::to_string(ct.ctors.size()));
    sf.is_ctor = true;
    sf.ctor_class_tid = ctid;
    sem_ctor_info ci;
    ci.elf_symbol = sf.elf_symbol;
    ci.returns_error = (sf.ret_type_id == tid_err_);
    ci.is_deleted = f.is_deleted;
    for (const auto &p : sf.params) {
      if (p.is_this) continue;
      ci.param_names.push_back(p.name);
      ci.param_types.push_back(p.type_id);
      ci.param_is_mut.push_back(p.is_mut);
      ci.param_is_copy.push_back(p.is_copy);
      ci.param_is_move.push_back(p.is_move);
      ci.param_defaults.push_back(p.default_expr);
    }
    if (f.is_defaulted) {
      if (!ci.param_types.empty() || ci.returns_error) {
        fail(f.loc, "'ctor = default' only applies to the zero-argument default constructor");
        return false;
      }
      if (ct.default_ctor_deleted || ct.has_custom_default_ctor || ct.default_ctor_defaulted) {
        fail(f.loc, "duplicate default constructor for class '" + owner_class + "'");
        return false;
      }
      ct.default_ctor_defaulted = true;
      return true;
    }
    if (ci.param_types.empty()) {
      if (ct.default_ctor_deleted || ct.has_custom_default_ctor || ct.default_ctor_defaulted) {
        fail(f.loc, "duplicate default constructor for class '" + owner_class + "'");
        return false;
      }
      if (f.is_deleted) {
        ct.default_ctor_deleted = true;
      } else {
        ct.has_custom_default_ctor = true;
        ct.default_ctor_symbol = sf.elf_symbol;
        ct.default_ctor_returns_error = ci.returns_error;
      }
    }
    if (!ci.param_types.empty() && ci.param_types.size() == ct.fields.size() &&
        std::equal(ci.param_types.begin(), ci.param_types.end(), ct.fields.begin(),
                   [](uint32_t ty, const sem_field &f) { return ty == f.type_id; })) {
      ct.fields_ctor_replaced = true;
    }
    ct.ctors.push_back(std::move(ci));
    if (!f.is_deleted) {
      res_.functions.push_back(std::move(sf));
    }
    return true;
  }
  if (f.is_copy) {
    if (ct.copy_deleted || ct.copy_defaulted || !ct.copy_symbol.empty()) {
      fail(f.loc, "duplicate copy declaration for class '" + owner_class + "'");
      return false;
    }
    if (f.is_deleted) {
      ct.copy_deleted = true;
      return true;
    }
    if (f.is_defaulted) {
      ct.copy_defaulted = true;
      return true;
    }
    if (sf.params.size() != 2 || sf.params[1].type_id != ctid) {
      fail(f.loc, "copy must take 1 parameter of type 'self' (e.g. copy(o))");
      return false;
    }
    if (sf.ret_type_id != tid_unit_) {
      fail(f.loc, "copy must not return a value");
      return false;
    }
    sf.is_copy = true;
    sf.ctor_class_tid = ctid;
    ct.copy_symbol = sf.elf_symbol;
    res_.functions.push_back(std::move(sf));
    return true;
  }
  if (f.is_move) {
    if (ct.move_deleted || ct.move_defaulted || !ct.move_symbol.empty()) {
      fail(f.loc, "duplicate move declaration for class '" + owner_class + "'");
      return false;
    }
    if (f.is_deleted) {
      ct.move_deleted = true;
      return true;
    }
    if (f.is_defaulted) {
      ct.move_defaulted = true;
      return true;
    }
    if (sf.params.size() != 2 || sf.params[1].type_id != ctid) {
      fail(f.loc, "move must take 1 parameter of type 'self' (e.g. move(o))");
      return false;
    }
    if (sf.ret_type_id != tid_unit_) {
      fail(f.loc, "move must not return a value");
      return false;
    }
    sf.params[1].is_mut = true;
    sf.is_move = true;
    sf.ctor_class_tid = ctid;
    ct.move_symbol = sf.elf_symbol;
    res_.functions.push_back(std::move(sf));
    return true;
  }
  if (f.is_swap) {
    if (ct.swap_deleted || ct.swap_defaulted || !ct.swap_symbol.empty()) {
      fail(f.loc, "duplicate swap declaration for class '" + owner_class + "'");
      return false;
    }
    if (f.is_deleted) {
      ct.swap_deleted = true;
      return true;
    }
    if (f.is_defaulted) {
      ct.swap_defaulted = true;
      return true;
    }
    if (sf.params.size() != 2 || sf.params[1].type_id != ctid) {
      fail(f.loc, "swap must take 1 parameter of type 'self' (e.g. swap(o))");
      return false;
    }
    if (sf.ret_type_id != tid_unit_) {
      fail(f.loc, "swap must not return a value");
      return false;
    }
    sf.params[1].is_mut = true;
    sf.is_swap = true;
    ct.swap_symbol = sf.elf_symbol;
    res_.functions.push_back(std::move(sf));
    return true;
  }
  return false;
}


bool analyzer::ensure_body(const fn_decl &f) {
  if (!f.lazy.src) return true;
  // The module's tree belongs to this compilation; only the body is filled in.
  auto &target = const_cast<fn_decl &>(f);
  auto src = std::move(target.lazy.src);
  std::string err;
  if (!src->load(target.lazy.index, target.body, err)) {
    fail(f.loc, "invalid module HIR '" + src->where() + "': " + err);
    return false;
  }
  ++timing_.bodies_read;
  return true;
}


bool analyzer::register_function(const fn_decl &f, const std::string &owner_class) {
  if (f.is_const_fn) {
    return true; // Evaluated at compile time; never emitted as a runtime symbol
  }
  if (owner_class.empty() && is_template_fn(f)) {
    // A declaration of a template only names it: its definition carries the export.
    if (!f.has_body) return true;
    std::string full = f.ns_prefix.empty() ? f.name : (f.ns_prefix + "::" + f.name);
    generic_overloads_[full].push_back(&f);
    if (!f.export_block.empty()) {
      generic_overloads_[f.export_block + "::" + full].push_back(&f);
    }
    return true;
  }

  // Top-level stateful functor: `fn counter [mut n : i32 = 0] () : i32 { ... }`
  if (owner_class.empty() && !f.captures.empty()) {
    std::string sname = f.ns_prefix.empty() ? f.name : (f.ns_prefix + "::" + f.name);
    if (global_functor_by_name_.count(sname) || fn_overloads_.count(sname)) {
      fail(f.loc, "duplicate top-level functor/function name '" + sname + "'");
      return false;
    }
    sem_type st;
    st.kind = sem_type_kind::class_t;
    st.name = "__gfn_cls__" + sanitize_sym(sname);
    st.abi_profile = "native";
    st.is_lambda_class = true;
    bool any_mut = false;
    for (const auto &cap : f.captures) {
      if (cap.kind != capture_kind::init_field) {
        fail(cap.loc, "top-level functor capture must declare a field with initializer, e.g. [mut n : i32 = 0]");
        return false;
      }
      if (f.is_pure && cap.is_mut) {
        fail(cap.loc, "pure functor cannot have mutable capture field '" + cap.name + "'");
        return false;
      }
      if (cap.is_mut) any_mut = true;
      uint32_t ftid = tid_unit_;
      if (cap.type) {
        ftid = resolve_type(cap.type.get(), "");
        if (!ok()) return false;
      } else if (cap.init) {
        std::string saved_sym = cur_fn_sym_;
        cur_fn_sym_ = "__gfn_init__" + st.name;
        expr_info ii = check_expr_no_move(cap.init.get());
        cur_fn_sym_ = std::move(saved_sym);
        if (!ok()) return false;
        ftid = ii.type_id;
      } else {
        fail(cap.loc, "capture field '" + cap.name + "' requires a type or initializer");
        return false;
      }
      st.fields.push_back({cap.name, ftid, 0, cap.is_mut, false, cap.init.get()});
    }
    compute_struct_layout(st);
    uint32_t ctid = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(st));
    const std::string cname = res_.types[ctid].name;
    named_types_[cname] = ctid;

    // Register operator() method on the synthesized functor class
    sem_fn op;
    op.owner_class = cname;
    op.source_name = cname + "::operator()";
    op.elf_symbol = make_fn_elf_sym(ast_.module_name, "", "", cname, "operator_call");
    if (!ensure_body(f)) return false;
    op.body = &f.body;
    op.is_pure = f.is_pure;
    op.params.push_back({"this", ctid, any_mut && !f.is_pure, false, false, true});
    std::unordered_map<std::string, uint32_t> pmap;
    for (const auto &p : f.params) {
      uint32_t pt = resolve_type(p.type.get(), cname, &pmap);
      if (!ok()) return false;
      op.params.push_back({p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()});
      pmap[p.name] = pt;
    }
    op.ret_type_id = resolve_type(f.ret_type.get(), cname, &pmap);
    if (!ok()) return false;
    if (!validate_pure_signature(op, f.loc)) return false;
    size_t midx = res_.functions.size();
    res_.functions.push_back(std::move(op));
    methods_[cname + "::operator()"] = midx;

    sem_global_functor gf;
    gf.source_name = sname;
    gf.global_sym = "__ta_gfn_" + sanitize_sym(ast_.module_name) + "_" + sanitize_sym(sname);
    gf.class_tid = ctid;
    gf.is_mut = any_mut;
    size_t gidx = res_.global_functors.size();
    res_.global_functors.push_back(std::move(gf));
    global_functor_by_name_[sname] = gidx;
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
  sf.elf_symbol = make_fn_elf_sym(ast_.module_name, f.export_block, f.ns_prefix, owner_class, f.name);
  if (!ensure_body(f)) return false;
  sf.body = f.has_body ? &f.body : nullptr;
  sf.is_forward_decl = !f.has_body && !f.is_deleted && !f.is_defaulted;
  sf.is_pure = f.is_pure;
  sf.is_unsafe = f.is_unsafe;

  // Implicit `this` for methods inside `class` that omit explicit `this`:
  // - `pure fn`: always immutable `this : self`
  // - `operator()`: immutable `this : self` if the class has no `mut` fields, else `this : mut self`
  // - other methods: `this : mut self`
  bool has_explicit_this = !f.params.empty() && f.params[0].is_this;
  if (!owner_class.empty() && !has_explicit_this) {
    uint32_t ctid = named_types_.at(owner_class);
    bool impl_mut = !f.is_pure;
    if (impl_mut && f.name == "operator()") {
      bool has_mut_field = false;
      for (const auto &fld : res_.types[ctid].fields) {
        if (fld.is_mut) { has_mut_field = true; break; }
      }
      impl_mut = has_mut_field;
    }
    sf.params.push_back({"this", ctid, impl_mut, false, false, true});
  }

  std::unordered_map<std::string, uint32_t> pmap;
  for (const auto &p : f.params) {
    uint32_t pt = resolve_type(p.type.get(), owner_class, &pmap);
    if (!ok()) return false;
    sf.params.push_back({p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()});
    pmap[p.name] = pt;
  }
  sf.ret_type_id = resolve_type(f.ret_type.get(), owner_class, &pmap);
  if (!ok()) return false;

  if (f.is_ctor || f.is_copy || f.is_move || f.is_swap) {
    if (owner_class.empty()) {
      fail(f.loc, "ctor/copy/move/swap must be declared inside a class or impl block");
      return false;
    }
    if (f.is_deleted || f.is_defaulted) sf.body = nullptr;
    return register_special_class_op(f, sf, owner_class);
  }
  if (!validate_pure_signature(sf, f.loc)) return false;

  if (f.is_dtor) {
    if (owner_class.empty()) {
      fail(f.loc, "dtor must be declared inside a class or impl block");
      return false;
    }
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
  if (f.is_literal_op) {
    if (!owner_class.empty()) {
      fail(f.loc, "user-defined literal operator '" + f.literal_prefix + "' must be declared at module level");
      return false;
    }
    const std::string &lp = f.literal_prefix;
    if (lp == "r" || lp == "c" || lp == "c8" || lp == "c16" || lp == "c32" ||
        lp == "rc" || lp == "rc8" || lp == "rc16" || lp == "rc32" ||
        lp == "u8" || lp == "u16" || lp == "u32") {
      fail(f.loc, "cannot redefine built-in literal prefix '" + lp + "'");
      return false;
    }
    uint32_t u8_view = intern_view_type(tid_u8_, false);
    if (sf.params.size() != 1 || sf.params[0].type_id != u8_view || sf.params[0].is_mut) {
      fail(f.loc, "literal operator 'operator " + lp + "' must take exactly one parameter of type 'view(u8)'");
      return false;
    }
    if (literal_ops_.count(lp)) {
      fail(f.loc, "duplicate literal operator for prefix '" + lp + "'");
      return false;
    }
    literal_ops_[lp] = idx;
  }
  if (owner_class.empty()) {
    auto &ovs = fn_overloads_[sf.source_name];
    for (size_t prev_idx : ovs) {
      auto &prev = res_.functions[prev_idx];
      if (prev.params.size() == sf.params.size()) {
        bool same_sig = true;
        for (size_t pi = 0; pi < sf.params.size(); ++pi) {
          if (prev.params[pi].type_id != sf.params[pi].type_id) {
            same_sig = false;
            break;
          }
        }
        if (same_sig) {
          // Merge forward declaration with definition (in either order)
          if (prev.is_forward_decl || sf.is_forward_decl) {
            if (prev.ret_type_id != sf.ret_type_id || prev.is_pure != sf.is_pure ||
                prev.is_unsafe != sf.is_unsafe) {
              fail(f.loc, "definition of '" + sf.source_name + "' does not match forward declaration signature/purity/safety");
              return false;
            }
            // One function, one export: the block of its declaration or of its definition.
            if (!sf.export_block.empty()) {
              if (!prev.export_block.empty() && prev.export_block != sf.export_block) {
                fail(f.loc, "'" + sf.source_name + "' is declared in export block '" + prev.export_block +
                            "' and again in '" + sf.export_block + "'");
                return false;
              }
              if (prev.export_block.empty()) {
                prev.export_block = sf.export_block;
                prev.export_abi = sf.export_abi;
                prev.export_name = sf.export_name;
                prev.elf_symbol = sf.elf_symbol;
                fn_overloads_[f.export_block + "::" + sf.source_name].push_back(prev_idx);
              }
            }
            for (size_t pi = 0; pi < sf.params.size(); ++pi) {
              if (prev.params[pi].is_mut != sf.params[pi].is_mut ||
                  prev.params[pi].is_copy != sf.params[pi].is_copy ||
                  prev.params[pi].is_move != sf.params[pi].is_move) {
                fail(f.loc, "parameter modifiers for '" + sf.source_name + "' do not match forward declaration");
                return false;
              }
              if (!prev.params[pi].default_expr && sf.params[pi].default_expr) {
                prev.params[pi].default_expr = sf.params[pi].default_expr;
              }
            }
            if (prev.is_forward_decl && !sf.is_forward_decl) {
              prev.body = sf.body;
              prev.is_forward_decl = false;
              for (size_t pi = 0; pi < sf.params.size(); ++pi) {
                prev.params[pi].name = sf.params[pi].name;
              }
            }
            return true;
          }
          fail(f.loc, "duplicate function overload for '" + sf.source_name +
                      "' with identical parameter types");
          return false;
        }
      }
      if (!sf.export_block.empty() && prev.export_block == sf.export_block &&
          prev.export_name == sf.export_name) {
        fail(f.loc, "cannot export multiple overloads named '" + sf.export_name +
                    "' in export block '" + sf.export_block + "'");
        return false;
      }
    }
    if (!ovs.empty() && sf.export_block.empty()) {
      sf.elf_symbol += "__ov" + std::to_string(ovs.size());
    }
    res_.functions.push_back(std::move(sf));
    ovs.push_back(idx);
    if (!f.export_block.empty()) {
      fn_overloads_[f.export_block + "::" + res_.functions[idx].source_name].push_back(idx);
    }
  } else {
    auto mit = methods_.find(sf.source_name);
    if (mit != methods_.end()) {
      auto &prev = res_.functions[mit->second];
      if (prev.is_forward_decl || sf.is_forward_decl) {
        if (prev.params.size() != sf.params.size() || prev.ret_type_id != sf.ret_type_id ||
            prev.is_pure != sf.is_pure || prev.is_unsafe != sf.is_unsafe) {
          fail(f.loc, "method definition '" + sf.source_name + "' does not match forward declaration");
          return false;
        }
        for (size_t pi = 0; pi < sf.params.size(); ++pi) {
          if (prev.params[pi].type_id != sf.params[pi].type_id ||
              prev.params[pi].is_mut != sf.params[pi].is_mut ||
              prev.params[pi].is_copy != sf.params[pi].is_copy ||
              prev.params[pi].is_move != sf.params[pi].is_move) {
            fail(f.loc, "method parameter '" + sf.source_name + "' does not match forward declaration");
            return false;
          }
          if (!prev.params[pi].default_expr && sf.params[pi].default_expr) {
            prev.params[pi].default_expr = sf.params[pi].default_expr;
          }
        }
        if (prev.is_forward_decl && !sf.is_forward_decl) {
          prev.body = sf.body;
          prev.is_forward_decl = false;
          for (size_t pi = 0; pi < sf.params.size(); ++pi) {
            prev.params[pi].name = sf.params[pi].name;
          }
        }
        return true;
      }
      // Reject duplicate concrete method definition on the same class
      if (prev.owner_class == sf.owner_class) {
        fail(f.loc, "duplicate method definition '" + sf.source_name + "'");
        return false;
      }
    }
    res_.functions.push_back(std::move(sf));
    methods_[res_.functions[idx].source_name] = idx;
  }
  return true;
}


} // namespace ta_comp
