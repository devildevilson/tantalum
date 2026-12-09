// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema.hpp"

#include "ta/format_v0.h"
#include "ta_runtime/format.h"

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>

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

std::string make_fn_elf_sym(const std::string &mod_name,
                            const std::string &exp_blk,
                            const std::string &ns_pfx,
                            const std::string &owner_class,
                            const std::string &name) {
  std::string s = "__ta_m_" + sanitize_sym(mod_name);
  if (!owner_class.empty()) {
    s += "__c_" + sanitize_sym(owner_class) + "__" + sanitize_sym(name);
  } else {
    if (!exp_blk.empty()) s += "__e_" + sanitize_sym(exp_blk);
    if (!ns_pfx.empty()) s += "__n_" + sanitize_sym(ns_pfx);
    s += "__" + sanitize_sym(name);
  }
  return s;
}

std::string pool_str(const ta_strpool_view_t &pool, uint32_t idx) {
  ta_str_slice_t sl{};
  if (!ta_strpool_get(&pool, idx, &sl)) return {};
  return std::string(sl.ptr, sl.len);
}

struct flat_iface {
  std::string name;
  std::vector<sem_field> fields;
  struct method_sig {
    std::string name;
    bool receiver_mut = false;
    bool is_pure = false;
    bool is_unsafe = false;
    std::vector<uint32_t> param_types;
    std::vector<bool> param_is_mut;
    std::vector<bool> param_is_copy;
    std::vector<bool> param_is_move;
    uint32_t ret_type = 0;
    const fn_decl *default_body = nullptr;
  };
  std::vector<method_sig> methods;
};

struct borrow_origin {
  std::string root_var;
  std::string field_name;
  uint32_t root_scope = 0;
  bool is_param = false;
  bool is_mut = false;
  bool enforce_exclusivity = true;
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
  bool is_const_str = false;
  std::string const_str;
  const tavl_value *tavl_val = nullptr;
  bool is_moved = false;
  bool is_borrow_param = false;
  bool is_param = false;
  bool is_pinned_borrow = false;
  std::string parent_pin_var;
  std::vector<borrow_origin> borrows;
  bool is_narrow_alias = false;
  std::string narrow_origin_name;
};

static var_binding make_var_binding(uint32_t tid, bool is_mut = false, bool is_borrow_param = false,
                                    bool is_param = false) {
  var_binding vb{};
  vb.type_id = tid;
  vb.is_mut = is_mut;
  vb.is_borrow_param = is_borrow_param;
  vb.is_param = is_param;
  return vb;
}

class analyzer {
public:
  analyzer(const module_ast &ast, bool include_tests, const sema_context &ctx)
      : ast_(ast), include_tests_(include_tests), ctx_(ctx) {}

  sema_result run() {
    res_.module_name = ast_.module_name;
    init_builtin_types();
    init_build_config();

    // 0a. Flatten top-level `if const` declarations against `ta::build`
    cur_fn_sym_ = "__top_level__";
    if (!flatten_top_level(ast_)) return std::move(res_);
    cur_fn_sym_.clear();

    // 0. Process imports (library .taexp contracts & source modules, including logical `<family>/<name>`)
    for (const auto *imp_p : flat_imports_) {
      const auto &imp = *imp_p;
      if (imp.is_logical_path) {
        bool has_lib = false;
        if (!imp.is_source_mod && ctx_.library_exports) {
          std::string want_blk = imp.block.empty() ? "v1" : imp.block;
          for (const auto &e : *ctx_.library_exports) {
            if (e.lib_name == imp.primary && e.block_name == want_blk) {
              has_lib = true;
              break;
            }
          }
        }
        bool has_mod = false;
        if (ctx_.source_modules) {
          for (const auto &m : *ctx_.source_modules) {
            if (m.mod_name == imp.primary || m.ast.module_name == imp.primary) {
              has_mod = true;
              break;
            }
          }
        }
        if (has_lib) {
          if (!load_library_import(imp)) return std::move(res_);
        } else if (has_mod) {
          if (!load_source_module_import(imp)) return std::move(res_);
        } else {
          fail(imp.loc, "cannot resolve logical import '" + imp.primary +
                        (imp.block.empty() ? "" : ("::" + imp.block)) + "'");
          return std::move(res_);
        }
      } else if (imp.is_source_mod) {
        if (!load_source_module_import(imp)) return std::move(res_);
      } else {
        if (!load_library_import(imp)) return std::move(res_);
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
      if (tit == named_types_.end() || res_.types[tit->second].kind != sem_type_kind::class_t) {
        fail(im.loc, "impl for unknown class: " + im.class_name);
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

    // 7.5. Verify export ABI rules (no abi(native) crosses a public export boundary)
    if (!verify_export_abis()) return std::move(res_);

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

    // 10. Collect referenced library import requirements (ObjImportReq)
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

    return std::move(res_);
  }

private:
  const module_ast &ast_;
  bool include_tests_ = false;
  sema_context ctx_;
  sema_result res_;

  // Builtin type IDs
  uint32_t tid_unit_ = 0, tid_bool_ = 1, tid_i8_ = 2, tid_u8_ = 3;
  uint32_t tid_i16_ = 4, tid_u16_ = 5, tid_i32_ = 6, tid_u32_ = 7;
  uint32_t tid_i64_ = 8, tid_u64_ = 9, tid_f32_ = 10, tid_f64_ = 11;
  uint32_t tid_usize_ = 12, tid_isize_ = 13, tid_ptr_ = 14, tid_err_ = 15;
  uint32_t tid_i128_ = 16, tid_u128_ = 17, tid_c8_ = 18, tid_c16_ = 19, tid_c32_ = 20;

  std::unordered_map<std::string, uint32_t> named_types_;
  std::unordered_map<std::string, const type_expr *> using_map_;
  std::unordered_map<std::string, const interface_decl *> iface_ast_;
  std::unordered_map<std::string, const interface_decl *> iface_templates_;
  std::unordered_map<std::string, const class_decl *> class_templates_;
  std::unordered_map<std::string, std::vector<const impl_decl *>> impl_templates_;
  std::unordered_map<std::string, flat_iface> flat_ifaces_;
  std::unordered_map<std::string, uint32_t> iface_idx_by_name_;
  std::unordered_map<uint64_t, uint32_t> witness_cache_;
  std::unordered_map<std::string, std::set<std::string>> iface_ancestors_;

  std::unordered_map<std::string, std::vector<size_t>> fn_overloads_; // full name -> res_.functions indices
  std::unordered_map<std::string, size_t> error_by_name_; // error path -> res_.errors index
  std::unordered_map<std::string, std::vector<const fn_decl *>> generic_overloads_;
  std::unordered_map<std::string, size_t> mono_cache_; // canonical key -> res_.functions index
  std::unordered_map<std::string, size_t> methods_;    // "Class::method" -> res_.functions index

  // Active function checking state
  std::string cur_fn_sym_;
  std::string cur_fn_source_name_;
  std::string cur_owner_class_;
  bool cur_fn_is_pure_ = false;

  // Flattened top-level declarations (after evaluating top-level `if const`)
  std::vector<const import_decl *> flat_imports_;
  std::vector<const using_decl *> flat_usings_;
  std::vector<const error_decl *> flat_errors_;
  std::vector<const const_decl *> flat_consts_;
  std::vector<const static_decl *> flat_statics_;
  std::unordered_map<std::string, size_t> static_var_by_name_;
  std::unordered_map<std::string, std::unordered_map<std::string, size_t>> fn_local_statics_;
  std::vector<const enum_decl *> flat_enums_;
  std::unordered_map<std::string, size_t> module_const_by_name_;
  std::vector<const interface_decl *> flat_interfaces_;
  std::vector<const class_decl *> flat_classes_;
  std::vector<const impl_decl *> flat_impls_;
  std::vector<const fn_decl *> flat_functions_;
  std::vector<const test_decl *> flat_tests_;
  std::vector<const module_ast::reexport *> flat_reexports_;

  // `ta::build` TAVL config & link-time ID dedup cache
  tavl_value fallback_build_root_;
  const tavl_value *build_root_ = nullptr;
  uint32_t build_type_id_ = 0;
  std::unordered_map<std::string, std::string> link_id_cache_;

  // `const fn` declarations & compile-time unified `meta` descriptors
  std::unordered_map<std::string, const fn_decl *> const_fns_;

  enum class ct_meta_kind {
    none,
    type_meta,    // meta T / meta ta::build
    fn_meta,      // meta foo (unified functor view)
    field_list,   // (meta T).fields
    field_meta,   // f in fields
    method_list,  // (meta T).methods / (meta foo).methods
    method_meta,  // m in methods
    param_list,   // m.params / (meta foo).params
    param_meta,   // p in params
    variant_list, // (meta E).variants
    variant_meta  // v in variants
  };

  struct ct_meta_val {
    ct_meta_kind kind = ct_meta_kind::none;
    uint32_t target_tid = 0;
    size_t fn_idx = SIZE_MAX;
    uint32_t member_idx = 0;
    const tavl_value *tavl_root = nullptr;
  };

  struct ct_eval_val {
    enum class kind_t { unit_v, bool_v, int_v, float_v, str_v, type_v, array_v } kind = kind_t::unit_v;
    uint32_t type_id = 0;
    bool bval = false;
    int64_t ival = 0;
    double fval = 0.0;
    std::string sval;
    std::vector<ct_eval_val> elems;
    ct_eval_val() = default;
    ct_eval_val(kind_t k, uint32_t tid, bool b, int64_t iv, double fv, std::string sv,
                std::vector<ct_eval_val> el = {})
        : kind(k), type_id(tid), bval(b), ival(iv), fval(fv), sval(std::move(sv)), elems(std::move(el)) {}
  };

  std::unordered_map<std::string, ct_meta_val> cur_ct_metas_;
  std::unordered_map<const expr *, ct_meta_val> expr_meta_;
  uint32_t cur_ret_type_ = 0;
  bool cur_is_test_ = false;
  bool cur_in_ctor_ = false;
  bool cur_is_copy_or_move_ = false;
  uint32_t cur_ctor_class_tid_ = 0;
  std::vector<bool> cur_ctor_inited_;
  bool direct_ctor_ctx_ = false;
  std::set<uint32_t> checked_default_classes_;
  int loop_depth_ = 0;
  int defer_depth_ = 0;
  int unsafe_depth_ = 0;
  uint32_t const_for_counter_ = 0;
  uint32_t lambda_counter_ = 0;
  std::unordered_map<std::string, uint32_t> fn_functor_types_;
  std::unordered_map<std::string, size_t> global_functor_by_name_;
  std::unordered_map<std::string, size_t> literal_ops_;
  std::set<std::string> checked_fn_syms_;
  std::vector<sem_param> cur_fn_params_;
  std::unordered_map<std::string, uint32_t> cur_ct_types_;
  std::unordered_map<std::string, ct_const_val> cur_ct_consts_;
  bool in_mut_lvalue_ctx_ = false;
  uint32_t for_iter_counter_ = 0;
  struct stmt_frame {
    const std::vector<stmt_ptr> *stmts = nullptr;
    size_t next_idx = 0;
    bool is_loop_body = false;
    uint32_t loop_scope_depth = 0;
    const expr *loop_cond = nullptr;
  };
  std::vector<stmt_frame> remaining_stmts_stack_;
  std::vector<const stmt *> active_defers_;
  struct active_with_alloc {
    uint32_t tid = 0;
    uint32_t ret_tid = 0;
    std::string alloc_sym;
    std::string free_sym;
  };
  std::vector<active_with_alloc> with_alloc_stack_;
  std::vector<std::unordered_map<std::string, var_binding>> scopes_;

  bool ok() const { return res_.error.empty(); }

  void fail(source_loc loc, const std::string &msg) {
    if (res_.error.empty()) {
      res_.error_line = loc.line;
      res_.error_col = loc.col;
      if (loc.file_id < ast_.source_files.size()) {
        res_.error_file = ast_.source_files[loc.file_id];
      } else {
        res_.error_file = ctx_.source_name;
      }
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

  uint32_t materialize_tavl_type(const tavl_value &v) {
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

  expr_info make_tavl_expr_info(const tavl_value &v, uint32_t tid) {
    expr_info ei{};
    ei.type_id = tid;
    ei.tavl_val = &v;
    if (v.kind == tavl_kind::bool_v) { ei.is_const_bool = true; ei.const_bool = v.bool_val; }
    else if (v.kind == tavl_kind::int_v) { ei.is_const_int = true; ei.const_int = v.int_val; }
    else if (v.kind == tavl_kind::float_v) { ei.is_const_float = true; ei.const_float = v.float_val; }
    else if (v.kind == tavl_kind::str_v) { ei.is_const_str = true; ei.const_str = v.str_val; }
    return ei;
  }

  void init_build_config() {
    if (ctx_.build_config) {
      build_root_ = ctx_.build_config;
    } else {
      fallback_build_root_ = tavl_value::make_object();
      fallback_build_root_.fields.push_back({"target", tavl_value::make_str(ctx_.target_triplet)});
      build_root_ = &fallback_build_root_;
    }
    build_type_id_ = materialize_tavl_type(*build_root_);
  }

  bool flatten_top_level(const module_ast &m) {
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
        fail(tic.cond->loc, "top-level 'if const' condition must be a compile-time 'bool'");
        return false;
      }
      if (ci.const_bool) {
        if (tic.then_mod && !flatten_top_level(*tic.then_mod)) return false;
      } else {
        if (tic.else_mod && !flatten_top_level(*tic.else_mod)) return false;
      }
    }
    return true;
  }

  void compute_union_layout(sem_type &st) {
    uint32_t max_sz = 0;
    uint32_t max_al = 1;
    for (auto &f : st.fields) {
      f.offset = 0;
      const auto &ft = res_.types[f.type_id];
      uint32_t al = ft.align ? ft.align : 1u;
      if (al > max_al) max_al = al;
      if (ft.size > max_sz) max_sz = ft.size;
    }
    st.align = max_al;
    st.size = (max_sz == 0) ? 0u : round_up(max_sz, max_al);
    st.can_default_construct = true;
  }

  uint32_t intern_fn_ptr_type(const std::vector<uint32_t> &params,
                              const std::vector<bool> &param_mut,
                              uint32_t ret_tid) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      const auto &t = res_.types[i];
      if (t.kind != sem_type_kind::fn_ptr_t) continue;
      if (t.fn_ptr_ret == ret_tid && t.fn_ptr_params == params && t.fn_ptr_param_mut == param_mut) {
        return i;
      }
    }
    sem_type t;
    t.kind = sem_type_kind::fn_ptr_t;
    t.name = "fn_ptr(";
    for (size_t k = 0; k < params.size(); ++k) {
      if (k > 0) t.name += ",";
      if (k < param_mut.size() && param_mut[k]) t.name += "mut ";
      t.name += res_.types[params[k]].name;
    }
    t.name += "):" + res_.types[ret_tid].name;
    t.size = 8;
    t.align = 8;
    t.fn_ptr_params = params;
    t.fn_ptr_param_mut = param_mut;
    t.fn_ptr_ret = ret_tid;
    t.can_default_construct = true;
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  bool is_derived_from(uint32_t derived_tid, uint32_t base_tid) const {
    uint32_t cur = res_.types[derived_tid].base_class_tid;
    while (cur != UINT32_MAX) {
      if (cur == base_tid) return true;
      cur = res_.types[cur].base_class_tid;
    }
    return false;
  }

  bool lookup_class_method(uint32_t class_tid, const std::string &mname, size_t &out_idx, std::string &out_key) const {
    uint32_t cur = class_tid;
    while (cur != UINT32_MAX && cur < res_.types.size()) {
      std::string k = res_.types[cur].name + "::" + mname;
      auto it = methods_.find(k);
      if (it != methods_.end()) {
        out_idx = it->second;
        out_key = std::move(k);
        return true;
      }
      cur = res_.types[cur].base_class_tid;
    }
    return false;
  }

  bool register_single_static(const std::string &qual_name, const std::string &global_sym,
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
      bool valid_const_target =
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

  bool scan_fn_local_statics(const std::vector<stmt_ptr> &stmts,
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

  bool register_all_static_vars() {
    for (const auto *sp : flat_statics_) {
      std::string qname = sp->ns_prefix.empty() ? sp->name : (sp->ns_prefix + "::" + sp->name);
      std::string gsym = "__ta_stat_" + sanitize_sym(ast_.module_name) + "__" + sanitize_sym(qname);
      if (!register_single_static(qname, gsym, "", "", sp->is_mut,
                                  sp->type.get(), sp->init.get(), sp->loc)) {
        return false;
      }
    }
    for (const auto &sf : res_.functions) {
      if (sf.is_extern || sf.is_fn_thunk || !sf.body) continue;
      if (!scan_fn_local_statics(*sf.body, sf.source_name, sf.elf_symbol)) return false;
    }
    return true;
  }

  void compute_struct_layout(sem_type &st) {
    uint32_t off = 0;
    uint32_t max_align = 1;
    for (auto &f : st.fields) {
      const auto &ft = res_.types[f.type_id];
      uint32_t al = f.is_ref_capture ? 8u : (ft.align ? ft.align : 1u);
      uint32_t sz = f.is_ref_capture ? 8u : ft.size;
      if (al > max_align) max_align = al;
      off = round_up(off, al);
      f.offset = off;
      off += sz;
    }
    st.align = max_align;
    st.size = st.fields.empty() ? 0u : round_up(off, max_align);
  }

  uint32_t intern_tuple_type(const std::vector<uint32_t> &elem_tids) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind != sem_type_kind::tuple_t || res_.types[i].is_named_tuple) continue;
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
    t.is_named_tuple = false;
    t.name = "{";
    for (size_t k = 0; k < elem_tids.size(); ++k) {
      if (k > 0) t.name += ",";
      t.name += res_.types[elem_tids[k]].name;
      t.fields.push_back({std::to_string(k), elem_tids[k], 0, false});
    }
    t.name += "}";
    compute_struct_layout(t);
    for (uint32_t et : elem_tids) {
      if (res_.types[et].needs_drop) t.needs_drop = true;
      if (res_.types[et].drop_has_error) t.drop_has_error = true;
      if (res_.types[et].is_move_only) t.is_move_only = true;
    }
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t intern_named_tuple_type(const std::vector<uint32_t> &elem_tids,
                                   const std::vector<std::string> &field_names) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind != sem_type_kind::tuple_t || !res_.types[i].is_named_tuple) continue;
      if (res_.types[i].fields.size() != elem_tids.size()) continue;
      bool same = true;
      for (size_t k = 0; k < elem_tids.size(); ++k) {
        if (res_.types[i].fields[k].type_id != elem_tids[k] ||
            res_.types[i].fields[k].name != field_names[k]) {
          same = false;
          break;
        }
      }
      if (same) return i;
    }
    sem_type t;
    t.kind = sem_type_kind::tuple_t;
    t.is_named_tuple = true;
    t.name = "{";
    for (size_t k = 0; k < elem_tids.size(); ++k) {
      if (k > 0) t.name += ",";
      t.name += field_names[k] + ":" + res_.types[elem_tids[k]].name;
      t.fields.push_back({field_names[k], elem_tids[k], 0, false});
    }
    t.name += "}";
    compute_struct_layout(t);
    for (uint32_t et : elem_tids) {
      if (res_.types[et].needs_drop) t.needs_drop = true;
      if (res_.types[et].drop_has_error) t.drop_has_error = true;
      if (res_.types[et].is_move_only) t.is_move_only = true;
    }
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t tuple_type_for_class_or_tuple(uint32_t tid) {
    const auto &st = res_.types[tid];
    if (st.kind == sem_type_kind::tuple_t) return tid;
    std::vector<uint32_t> etids;
    std::vector<std::string> fnames;
    etids.reserve(st.fields.size());
    fnames.reserve(st.fields.size());
    for (const auto &f : st.fields) {
      etids.push_back(f.type_id);
      fnames.push_back(f.name);
    }
    return intern_named_tuple_type(etids, fnames);
  }

  uint32_t intern_view_type(uint32_t elem_tid, bool is_mut) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::view_t &&
          res_.types[i].elem_type_id == elem_tid &&
          res_.types[i].is_mut_view == is_mut) {
        return i;
      }
    }
    sem_type t;
    t.kind = sem_type_kind::view_t;
    t.elem_type_id = elem_tid;
    t.is_mut_view = is_mut;
    t.contains_ref = true;
    t.name = std::string(is_mut ? "view(mut " : "view(") + res_.types[elem_tid].name + ")";
    t.size = 16;
    t.align = 8;
    t.fields.push_back({"ptr", tid_ptr_, 0, false});
    t.fields.push_back({"len", tid_usize_, 8, false});
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t intern_ref_type(uint32_t elem_tid, bool is_mut) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::ref_t &&
          res_.types[i].elem_type_id == elem_tid &&
          res_.types[i].is_mut_ref == is_mut) {
        return i;
      }
    }
    sem_type t;
    t.kind = sem_type_kind::ref_t;
    t.elem_type_id = elem_tid;
    t.is_mut_ref = is_mut;
    t.contains_ref = true;
    t.can_default_construct = false;
    t.name = std::string(is_mut ? "ref mut " : "ref ") + res_.types[elem_tid].name;
    t.size = 8;
    t.align = 8;
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t strip_ref(uint32_t tid) const {
    while (tid < res_.types.size() && res_.types[tid].kind == sem_type_kind::ref_t) {
      tid = res_.types[tid].elem_type_id;
    }
    return tid;
  }

  uint32_t intern_array_type(uint32_t elem_tid, uint64_t len) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::array_t &&
          res_.types[i].elem_type_id == elem_tid &&
          res_.types[i].array_len == len) {
        return i;
      }
    }
    sem_type t;
    t.kind = sem_type_kind::array_t;
    t.elem_type_id = elem_tid;
    t.array_len = len;
    t.name = "array(" + res_.types[elem_tid].name + "," + std::to_string(len) + ")";
    uint32_t esz = res_.types[elem_tid].size;
    uint32_t eal = res_.types[elem_tid].align ? res_.types[elem_tid].align : 1u;
    uint32_t stride = round_up(esz, eal);
    t.align = eal;
    t.size = static_cast<uint32_t>(stride * len);
    if (len > 0) {
      t.needs_drop = res_.types[elem_tid].needs_drop;
      t.drop_has_error = res_.types[elem_tid].drop_has_error;
    }
    t.is_move_only = res_.types[elem_tid].is_move_only;
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t intern_unique_type(uint32_t elem_tid) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::unique_t &&
          res_.types[i].elem_type_id == elem_tid) {
        return i;
      }
    }
    sem_type t;
    t.kind = sem_type_kind::unique_t;
    t.elem_type_id = elem_tid;
    t.name = "unique " + res_.types[elem_tid].name;
    t.size = 16;
    t.align = 8;
    t.needs_drop = true;
    t.drop_has_error = res_.types[elem_tid].drop_has_error;
    t.is_move_only = true;
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t intern_shared_type(uint32_t elem_tid, source_loc loc) {
    if (res_.types[elem_tid].drop_has_error) {
      fail(loc, "shared " + res_.types[elem_tid].name +
                " is forbidden because destructor can return 'error'; use 'unique' instead");
      return tid_unit_;
    }
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::shared_t &&
          res_.types[i].elem_type_id == elem_tid) {
        return i;
      }
    }
    const auto &elem = res_.types[elem_tid];
    uint32_t eal = elem.align ? elem.align : 1u;
    uint32_t blk_align = (eal > 8u) ? eal : 8u;
    uint32_t payload_off = round_up(16u, eal);
    uint32_t blk_size = round_up(payload_off + elem.size, blk_align);

    sem_type t;
    t.kind = sem_type_kind::shared_t;
    t.elem_type_id = elem_tid;
    t.name = "shared " + elem.name;
    t.size = 8;
    t.align = 8;
    t.shared_payload_off = payload_off;
    t.shared_block_size = blk_size;
    t.shared_block_align = blk_align;
    t.needs_drop = true;
    t.drop_has_error = false;
    t.is_move_only = true;
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  uint32_t register_sem_iface(const std::string &canon_name, const flat_iface &fi,
                              const std::string &exp_blk, const std::string &exp_name) {
    auto it = iface_idx_by_name_.find(canon_name);
    if (it != iface_idx_by_name_.end()) {
      if (!exp_blk.empty() && res_.ifaces[it->second].export_block.empty()) {
        res_.ifaces[it->second].export_block = exp_blk;
        res_.ifaces[it->second].export_name = exp_name;
      }
      return it->second;
    }
    sem_iface si;
    si.name = canon_name;
    si.export_block = exp_blk;
    si.export_name = exp_name;
    si.fields = fi.fields;
    for (const auto &m : fi.methods) {
      sem_iface_method sm;
      sm.name = m.name;
      sm.receiver_mut = m.receiver_mut;
      sm.is_pure = m.is_pure;
      sm.is_unsafe = m.is_unsafe;
      sm.param_types = m.param_types;
      sm.param_is_mut = m.param_is_mut;
      sm.param_is_copy = m.param_is_copy;
      sm.param_is_move = m.param_is_move;
      if (sm.param_is_mut.size() < sm.param_types.size()) sm.param_is_mut.resize(sm.param_types.size(), false);
      if (sm.param_is_copy.size() < sm.param_types.size()) sm.param_is_copy.resize(sm.param_types.size(), false);
      if (sm.param_is_move.size() < sm.param_types.size()) sm.param_is_move.resize(sm.param_types.size(), false);
      sm.ret_type = m.ret_type;
      si.methods.push_back(std::move(sm));
    }
    uint32_t idx = static_cast<uint32_t>(res_.ifaces.size());
    res_.ifaces.push_back(std::move(si));
    iface_idx_by_name_[canon_name] = idx;
    return idx;
  }

  uint32_t intern_runtime_iface_type(uint32_t iface_idx, uint8_t own) {
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::runtime_iface_t &&
          res_.types[i].runtime_iface_idx == iface_idx &&
          res_.types[i].runtime_own == own) {
        return i;
      }
    }
    sem_type t;
    t.kind = sem_type_kind::runtime_iface_t;
    t.runtime_iface_idx = iface_idx;
    t.runtime_own = own;
    const std::string &iname = res_.ifaces[iface_idx].name;
    if (own == TA_OWN_MUT_BORROW) t.name = "runtime mut " + iname;
    else if (own == TA_OWN_UNIQUE) t.name = "unique runtime " + iname;
    else if (own == TA_OWN_SHARED) t.name = "shared runtime " + iname;
    else t.name = "runtime " + iname;
    t.size = 16u;
    t.align = 8u;
    t.needs_drop = (own == TA_OWN_UNIQUE || own == TA_OWN_SHARED);
    t.drop_has_error = false;
    t.is_move_only = (own == TA_OWN_UNIQUE || own == TA_OWN_SHARED);
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  bool iface_is_prefix(uint32_t parent_idx, uint32_t child_idx) const {
    if (parent_idx == child_idx) return true;
    const auto &p = res_.ifaces[parent_idx];
    const auto &c = res_.ifaces[child_idx];
    if (c.fields.size() < p.fields.size() || c.methods.size() < p.methods.size()) return false;
    for (size_t i = 0; i < p.fields.size(); ++i) {
      if (c.fields[i].name != p.fields[i].name || c.fields[i].type_id != p.fields[i].type_id) return false;
    }
    for (size_t i = 0; i < p.methods.size(); ++i) {
      if (c.methods[i].name != p.methods[i].name ||
          c.methods[i].receiver_mut != p.methods[i].receiver_mut ||
          c.methods[i].param_types != p.methods[i].param_types ||
          c.methods[i].ret_type != p.methods[i].ret_type) return false;
    }
    return true;
  }

  uint32_t intern_fn_iface(const std::vector<uint32_t> &param_tids,
                           const std::vector<bool> &param_is_mut,
                           uint32_t ret_tid,
                           bool receiver_mut,
                           bool is_pure) {
    std::string canon = "__ta_fn";
    if (is_pure) canon += "_pure";
    if (receiver_mut) canon += "_mut";
    canon += "(";
    for (size_t i = 0; i < param_tids.size(); ++i) {
      if (i > 0) canon += ",";
      if (i < param_is_mut.size() && param_is_mut[i]) canon += "mut ";
      canon += res_.types[param_tids[i]].name;
    }
    canon += ")->" + res_.types[ret_tid].name;
    auto it = iface_idx_by_name_.find(canon);
    if (it != iface_idx_by_name_.end()) return it->second;

    flat_iface fi;
    fi.name = canon;
    flat_iface::method_sig ms;
    ms.name = "operator()";
    ms.receiver_mut = receiver_mut;
    ms.is_pure = is_pure;
    ms.param_types = param_tids;
    ms.param_is_mut = param_is_mut;
    ms.param_is_copy.assign(param_tids.size(), false);
    ms.param_is_move.assign(param_tids.size(), false);
    ms.ret_type = ret_tid;
    fi.methods.push_back(ms);
    flat_ifaces_[canon] = fi;
    return register_sem_iface(canon, fi, "", "");
  }

  bool is_canonical_fn_iface(uint32_t iface_idx) const {
    return iface_idx < res_.ifaces.size() &&
           res_.ifaces[iface_idx].name.rfind("__ta_fn", 0) == 0;
  }

  bool class_matches_fn_iface(uint32_t class_tid, uint32_t iface_idx) const {
    if (!is_canonical_fn_iface(iface_idx)) return false;
    const auto &ct = res_.types[class_tid];
    if (ct.kind != sem_type_kind::class_t) return false;
    const auto &ifc = res_.ifaces[iface_idx];
    if (ifc.methods.size() != 1) return false;
    const auto &rm = ifc.methods[0];
    auto mit = methods_.find(ct.name + "::operator()");
    if (mit == methods_.end()) return false;
    const auto &sm = res_.functions[mit->second];
    if (sm.params.empty() || !sm.params[0].is_this) return false;
    // Immutable operator() satisfies both `runtime fn` and `runtime mut fn`;
    // mutable operator() only satisfies `runtime mut fn`.
    if (!rm.receiver_mut && sm.params[0].is_mut) return false;
    if (rm.is_pure && !sm.is_pure) return false;
    if (sm.is_unsafe && !rm.is_unsafe) return false;
    if (sm.ret_type_id != rm.ret_type) return false;
    if (sm.params.size() - 1 != rm.param_types.size()) return false;
    for (size_t i = 0; i < rm.param_types.size(); ++i) {
      if (sm.params[i + 1].type_id != rm.param_types[i]) return false;
      bool rmut = (i < rm.param_is_mut.size()) && rm.param_is_mut[i];
      if (sm.params[i + 1].is_mut != rmut) return false;
    }
    return true;
  }

  uint32_t get_or_create_fn_functor_type(size_t fn_idx) {
    res_.functions[fn_idx].is_used = true;
    const sem_fn sf_copy = res_.functions[fn_idx];
    auto it = fn_functor_types_.find(sf_copy.elf_symbol);
    if (it != fn_functor_types_.end()) return it->second;

    sem_type st;
    st.kind = sem_type_kind::class_t;
    st.name = "__fn_type__" + sf_copy.elf_symbol;
    st.abi_profile = "native";
    st.size = 0;
    st.align = 1;
    st.is_fn_functor = true;
    st.fn_functor_symbol = sf_copy.elf_symbol;
    st.can_default_construct = true;
    uint32_t tid = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(st);
    named_types_[st.name] = tid;
    fn_functor_types_[sf_copy.elf_symbol] = tid;

    // Synthesize forwarding `operator()` method thunk for WitnessTable / runtime fn(...)
    sem_fn thunk;
    thunk.owner_class = st.name;
    thunk.source_name = st.name + "::operator()";
    thunk.elf_symbol = "__ta_fn_thunk__" + sf_copy.elf_symbol;
    thunk.ret_type_id = sf_copy.ret_type_id;
    thunk.is_pure = sf_copy.is_pure;
    thunk.is_unsafe = sf_copy.is_unsafe;
    thunk.is_fn_thunk = true;
    thunk.thunk_target_sym = sf_copy.elf_symbol;
    thunk.params.push_back({"this", tid, false, false, false, true});
    for (const auto &p : sf_copy.params) {
      thunk.params.push_back(p);
    }
    size_t tidx = res_.functions.size();
    res_.functions.push_back(std::move(thunk));
    methods_[st.name + "::operator()"] = tidx;
    return tid;
  }

  bool class_implements_iface_idx(uint32_t class_tid, uint32_t iface_idx) const {
    const auto &ct = res_.types[class_tid];
    if (ct.kind != sem_type_kind::class_t) return false;
    if (ct.implemented_ifaces.count(res_.ifaces[iface_idx].name) > 0) return true;
    return class_matches_fn_iface(class_tid, iface_idx);
  }

  bool can_coerce_to_runtime_iface(uint32_t actual_tid, uint32_t target_tid) const {
    const auto &et = res_.types[target_tid];
    if (et.kind != sem_type_kind::runtime_iface_t) return false;
    const auto &at = res_.types[actual_tid];
    uint32_t ti = et.runtime_iface_idx;
    uint8_t town = et.runtime_own;

    if (town == TA_OWN_BORROW) {
      if (at.kind == sem_type_kind::class_t) return class_implements_iface_idx(actual_tid, ti);
      if (at.kind == sem_type_kind::ref_t) return class_implements_iface_idx(at.elem_type_id, ti);
      if (at.kind == sem_type_kind::unique_t || at.kind == sem_type_kind::shared_t) {
        return class_implements_iface_idx(at.elem_type_id, ti);
      }
      if (at.kind == sem_type_kind::runtime_iface_t) {
        return iface_is_prefix(ti, at.runtime_iface_idx);
      }
      return false;
    }
    if (town == TA_OWN_MUT_BORROW) {
      if (at.kind == sem_type_kind::class_t) return class_implements_iface_idx(actual_tid, ti);
      if (at.kind == sem_type_kind::ref_t && at.is_mut_ref) return class_implements_iface_idx(at.elem_type_id, ti);
      if (at.kind == sem_type_kind::unique_t) return class_implements_iface_idx(at.elem_type_id, ti);
      if (at.kind == sem_type_kind::runtime_iface_t &&
          (at.runtime_own == TA_OWN_MUT_BORROW || at.runtime_own == TA_OWN_UNIQUE)) {
        return iface_is_prefix(ti, at.runtime_iface_idx);
      }
      return false;
    }
    if (town == TA_OWN_UNIQUE) {
      if (at.kind == sem_type_kind::unique_t) {
        return class_implements_iface_idx(at.elem_type_id, ti) && !res_.types[at.elem_type_id].drop_has_error;
      }
      if (at.kind == sem_type_kind::runtime_iface_t && at.runtime_own == TA_OWN_UNIQUE) {
        return iface_is_prefix(ti, at.runtime_iface_idx);
      }
      return false;
    }
    if (town == TA_OWN_SHARED) {
      if (at.kind == sem_type_kind::shared_t) {
        return class_implements_iface_idx(at.elem_type_id, ti);
      }
      if (at.kind == sem_type_kind::runtime_iface_t && at.runtime_own == TA_OWN_SHARED) {
        return iface_is_prefix(ti, at.runtime_iface_idx);
      }
      return false;
    }
    return false;
  }

  uint32_t ensure_witness(uint32_t class_tid, uint32_t iface_idx, source_loc loc) {
    uint64_t key = (static_cast<uint64_t>(class_tid) << 32) | static_cast<uint64_t>(iface_idx);
    auto it = witness_cache_.find(key);
    if (it != witness_cache_.end()) return it->second;

    const auto &ct = res_.types[class_tid];
    const auto &ifc = res_.ifaces[iface_idx];
    sem_witness w;
    w.class_tid = class_tid;
    w.iface_idx = iface_idx;
    w.global_sym = "__ta_wit_" + sanitize_sym(ast_.module_name) + "_" +
                   std::to_string(class_tid) + "_" + std::to_string(iface_idx);

    for (const auto &rf : ifc.fields) {
      bool found = false;
      for (const auto &cf : ct.fields) {
        if (cf.name == rf.name) {
          w.field_offsets.push_back(cf.offset);
          found = true;
          break;
        }
      }
      if (!found) {
        fail(loc, "internal error: class '" + ct.name + "' missing field '" + rf.name + "' for witness");
        return 0;
      }
    }
    for (const auto &rm : ifc.methods) {
      size_t midx = 0;
      std::string mkey;
      if (!lookup_class_method(class_tid, rm.name, midx, mkey)) {
        fail(loc, "internal error: class '" + ct.name + "' missing method '" + rm.name + "' for witness");
        return 0;
      }
      res_.functions[midx].is_used = true;
      w.method_symbols.push_back(res_.functions[midx].elf_symbol);
    }

    uint32_t idx = static_cast<uint32_t>(res_.witnesses.size());
    res_.witnesses.push_back(std::move(w));
    witness_cache_[key] = idx;
    return idx;
  }

  void recompute_all_drop_props() {
    bool changed = true;
    while (changed) {
      changed = false;
      for (auto &t : res_.types) {
        bool nd = t.needs_drop;
        bool de = t.drop_has_error;
        bool mo = t.is_move_only;
        bool cdc = t.can_default_construct;
        bool cr = t.contains_ref;
        switch (t.kind) {
          case sem_type_kind::class_t:
            nd = !t.dtor_symbol.empty();
            de = t.dtor_returns_error;
            cr = t.has_ref_capture;
            if (t.base_class_tid != UINT32_MAX) {
              nd = nd || res_.types[t.base_class_tid].needs_drop;
              de = de || res_.types[t.base_class_tid].drop_has_error;
              cr = cr || res_.types[t.base_class_tid].contains_ref;
              if (res_.types[t.base_class_tid].is_move_only && t.copy_symbol.empty() && !t.copy_defaulted) {
                mo = true;
              }
            }
            if (t.copy_deleted) {
              mo = true;
            } else if (!t.copy_symbol.empty()) {
              mo = false;
            } else {
              mo = t.copy_defaulted ? false : !t.dtor_symbol.empty();
              for (const auto &f : t.fields) {
                if (f.is_ref_capture) continue;
                mo = mo || res_.types[f.type_id].is_move_only;
              }
            }
            for (const auto &f : t.fields) {
              if (f.is_ref_capture) { cr = true; continue; }
              nd = nd || res_.types[f.type_id].needs_drop;
              de = de || res_.types[f.type_id].drop_has_error;
              cr = cr || res_.types[f.type_id].contains_ref;
            }
            if (t.default_ctor_deleted) {
              cdc = false;
            } else if (t.has_custom_default_ctor) {
              cdc = true;
            } else {
              cdc = true;
              for (const auto &f : t.fields) {
                if (!f.default_expr && !res_.types[f.type_id].can_default_construct) {
                  cdc = false;
                  break;
                }
              }
            }
            break;
          case sem_type_kind::tuple_t:
            nd = de = mo = cr = false;
            cdc = true;
            for (const auto &f : t.fields) {
              nd = nd || res_.types[f.type_id].needs_drop;
              de = de || res_.types[f.type_id].drop_has_error;
              mo = mo || res_.types[f.type_id].is_move_only;
              cr = cr || res_.types[f.type_id].contains_ref;
              cdc = cdc && res_.types[f.type_id].can_default_construct;
            }
            break;
          case sem_type_kind::array_t:
            nd = (t.array_len > 0) && res_.types[t.elem_type_id].needs_drop;
            de = (t.array_len > 0) && res_.types[t.elem_type_id].drop_has_error;
            mo = res_.types[t.elem_type_id].is_move_only;
            cr = (t.array_len > 0) && res_.types[t.elem_type_id].contains_ref;
            cdc = (t.array_len == 0) || res_.types[t.elem_type_id].can_default_construct;
            break;
          case sem_type_kind::variant_t:
            nd = de = mo = cr = false;
            cdc = false;
            for (uint32_t atid : t.variant_alts) {
              nd = nd || res_.types[atid].needs_drop;
              de = de || res_.types[atid].drop_has_error;
              mo = mo || res_.types[atid].is_move_only;
              cr = cr || res_.types[atid].contains_ref;
            }
            break;
          case sem_type_kind::ref_t:
            nd = de = mo = false;
            cdc = false;
            cr = true;
            break;
          case sem_type_kind::view_t:
            nd = de = mo = false;
            cdc = true;
            cr = true;
            break;
          case sem_type_kind::unique_t:
            nd = true;
            de = res_.types[t.elem_type_id].drop_has_error;
            mo = true;
            cdc = false;
            cr = res_.types[t.elem_type_id].contains_ref;
            break;
          case sem_type_kind::shared_t:
            nd = true;
            de = false;
            mo = true;
            cdc = false;
            cr = res_.types[t.elem_type_id].contains_ref;
            break;
          case sem_type_kind::runtime_iface_t:
            nd = (t.runtime_own == TA_OWN_UNIQUE || t.runtime_own == TA_OWN_SHARED);
            de = false;
            mo = nd;
            cdc = false;
            cr = (t.runtime_own == TA_OWN_BORROW || t.runtime_own == TA_OWN_MUT_BORROW);
            break;
          default:
            cdc = true;
            break;
        }
        if (nd != t.needs_drop || de != t.drop_has_error || mo != t.is_move_only ||
            cdc != t.can_default_construct || cr != t.contains_ref) {
          t.needs_drop = nd;
          t.drop_has_error = de;
          t.is_move_only = mo;
          t.can_default_construct = cdc;
          t.contains_ref = cr;
          changed = true;
        }
      }
    }
  }

  bool type_is_swappable(uint32_t tid, int depth = 0) const {
    if (depth > 32) return false;
    const auto &t = res_.types[tid];
    switch (t.kind) {
      case sem_type_kind::class_t:
        if (t.swap_deleted) return false;
        if (!t.swap_symbol.empty()) return true;
        if (!t.swap_defaulted && t.move_deleted) return false;
        for (const auto &f : t.fields) {
          if (!type_is_swappable(f.type_id, depth + 1)) return false;
        }
        return true;
      case sem_type_kind::tuple_t:
        for (const auto &f : t.fields) {
          if (!type_is_swappable(f.type_id, depth + 1)) return false;
        }
        return true;
      case sem_type_kind::array_t:
        return t.array_len == 0 || type_is_swappable(t.elem_type_id, depth + 1);
      case sem_type_kind::variant_t:
        for (uint32_t atid : t.variant_alts) {
          if (!type_is_swappable(atid, depth + 1)) return false;
        }
        return true;
      default:
        return true;
    }
  }

  bool validate_defaulted_special_ops() {
    for (uint32_t tid = 0; tid < res_.types.size(); ++tid) {
      const auto &t = res_.types[tid];
      if (t.kind != sem_type_kind::class_t) continue;
      if (t.default_ctor_defaulted) {
        for (const auto &f : t.fields) {
          if (!f.default_expr && !res_.types[f.type_id].can_default_construct) {
            fail({}, "cannot '= default' ctor on class '" + t.name + "': field '" + f.name +
                     "' is not default-constructible");
            return false;
          }
        }
      }
      if (t.copy_defaulted) {
        for (const auto &f : t.fields) {
          if (res_.types[f.type_id].is_move_only) {
            fail({}, "cannot '= default' copy on class '" + t.name + "': field '" + f.name +
                     "' is not copyable");
            return false;
          }
        }
      }
      if (t.move_defaulted) {
        for (const auto &f : t.fields) {
          if (res_.types[f.type_id].move_deleted) {
            fail({}, "cannot '= default' move on class '" + t.name + "': field '" + f.name +
                     "' has deleted move");
            return false;
          }
        }
      }
      if (t.swap_defaulted) {
        for (const auto &f : t.fields) {
          if (!type_is_swappable(f.type_id)) {
            fail({}, "cannot '= default' swap on class '" + t.name + "': field '" + f.name +
                     "' is not swappable");
            return false;
          }
        }
      }
    }
    return true;
  }

  bool validate_shared_types() {
    for (const auto &t : res_.types) {
      if (t.kind == sem_type_kind::shared_t && res_.types[t.elem_type_id].drop_has_error) {
        fail({}, "shared " + res_.types[t.elem_type_id].name +
                 " is forbidden because destructor can return 'error'; use 'unique' instead");
        return false;
      }
    }
    return true;
  }

  bool is_homogeneous_tuple(const sem_type &t, uint32_t &out_elem_tid) const {
    if (t.kind != sem_type_kind::tuple_t || t.fields.empty()) return false;
    uint32_t first = t.fields[0].type_id;
    for (size_t i = 1; i < t.fields.size(); ++i) {
      if (t.fields[i].type_id != first) return false;
    }
    out_elem_tid = first;
    return true;
  }

  uint32_t intern_variant_type(const std::vector<uint32_t> &alts, source_loc loc) {
    if (alts.empty()) {
      fail(loc, "variant(...) requires at least 1 alternative type");
      return tid_unit_;
    }
    for (size_t i = 0; i < alts.size(); ++i) {
      for (size_t j = i + 1; j < alts.size(); ++j) {
        if (alts[i] == alts[j]) {
          fail(loc, "duplicate alternative type '" + res_.types[alts[i]].name + "' in variant(...)");
          return tid_unit_;
        }
      }
    }
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::variant_t && res_.types[i].variant_alts == alts) {
        return i;
      }
    }

    sem_type t;
    t.kind = sem_type_kind::variant_t;
    t.variant_alts = alts;
    t.name = "variant(";
    uint32_t max_psize = 0;
    uint32_t max_palign = 1;
    for (size_t i = 0; i < alts.size(); ++i) {
      if (i > 0) t.name += ",";
      const auto &at = res_.types[alts[i]];
      t.name += at.name;
      if (at.size > max_psize) max_psize = at.size;
      if (at.align > max_palign) max_palign = at.align;
    }
    t.name += ")";

    // Minimal tag width per spec/01-artifact-format-v0.md §1.3
    uint8_t tag_bytes = 0;
    if (alts.size() <= 1) tag_bytes = 0;
    else if (alts.size() <= 255) tag_bytes = 1;
    else if (alts.size() <= 65535) tag_bytes = 2;
    else tag_bytes = 4;

    uint32_t tag_align = tag_bytes ? static_cast<uint32_t>(tag_bytes) : 1u;
    uint32_t total_align = (max_palign > tag_align) ? max_palign : tag_align;
    uint32_t payload_off = round_up(tag_bytes, max_palign);
    uint32_t total_size = round_up(payload_off + max_psize, total_align);
    if (total_size == 0) total_size = 1;

    t.variant_tag_bytes = tag_bytes;
    t.variant_payload_off = payload_off;
    t.variant_payload_size = max_psize;
    t.align = total_align;
    t.size = total_size;
    for (uint32_t atid : alts) {
      if (res_.types[atid].needs_drop) t.needs_drop = true;
      if (res_.types[atid].drop_has_error) t.drop_has_error = true;
      if (res_.types[atid].is_move_only) t.is_move_only = true;
    }

    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  int find_variant_alt(uint32_t variant_tid, uint32_t candidate_tid) const {
    const auto &vt = res_.types[variant_tid];
    if (vt.kind != sem_type_kind::variant_t) return -1;
    for (size_t i = 0; i < vt.variant_alts.size(); ++i) {
      if (vt.variant_alts[i] == candidate_tid) return static_cast<int>(i);
    }
    return -1;
  }

  int find_variant_matching_alt(uint32_t variant_tid, uint32_t candidate_tid) const {
    int exact = find_variant_alt(variant_tid, candidate_tid);
    if (exact >= 0) return exact;
    const auto &vt = res_.types[variant_tid];
    if (vt.kind != sem_type_kind::variant_t) return -1;
    const auto &ct = res_.types[candidate_tid];
    int match = -1;
    for (size_t i = 0; i < vt.variant_alts.size(); ++i) {
      uint32_t atid = vt.variant_alts[i];
      const auto &at = res_.types[atid];
      bool ok_alt = false;
      if (can_coerce_to_runtime_iface(candidate_tid, atid)) {
        ok_alt = true;
      } else if (ct.kind == sem_type_kind::ref_t && at.kind == sem_type_kind::ref_t &&
                 (!at.is_mut_ref || ct.is_mut_ref) &&
                 (ct.elem_type_id == at.elem_type_id || is_derived_from(ct.elem_type_id, at.elem_type_id))) {
        ok_alt = true;
      } else if (at.kind == sem_type_kind::ref_t &&
                 (candidate_tid == at.elem_type_id || is_derived_from(candidate_tid, at.elem_type_id))) {
        ok_alt = true;
      } else if (ct.kind == sem_type_kind::enum_t && ct.is_flags_enum &&
                 at.kind == sem_type_kind::flags_t && at.elem_type_id == candidate_tid) {
        ok_alt = true;
      } else if (ct.kind == sem_type_kind::ref_t && at.kind != sem_type_kind::ref_t &&
                 ct.elem_type_id == atid) {
        ok_alt = true;
      }
      if (ok_alt) {
        if (match >= 0) return -1; // ambiguous
        match = static_cast<int>(i);
      }
    }
    return match;
  }

  uint32_t intern_flags_type(uint32_t enum_tid, source_loc loc) {
    const auto &et = res_.types[enum_tid];
    if (et.kind != sem_type_kind::enum_t || !et.is_flags_enum) {
      fail(loc, "flags(E) requires an 'enum flags' type, got " + et.name);
      return tid_unit_;
    }
    for (uint32_t i = 0; i < res_.types.size(); ++i) {
      if (res_.types[i].kind == sem_type_kind::flags_t && res_.types[i].elem_type_id == enum_tid) {
        return i;
      }
    }
    sem_type t;
    t.kind = sem_type_kind::flags_t;
    t.name = "flags(" + et.name + ")";
    t.elem_type_id = enum_tid;
    t.underlying_tid = et.underlying_tid;
    t.all_flags_mask = et.all_flags_mask;
    t.size = et.size;
    t.align = et.align;
    t.can_default_construct = true;
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
  }

  bool eval_enum_init_expr(const expr *e,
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

  bool register_enum_decls() {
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

  bool type_forbids_pure_param(uint32_t tid) const {
    const auto &t = res_.types[tid];
    if (t.kind == sem_type_kind::pointer) return true;
    if (t.kind == sem_type_kind::view_t && t.is_mut_view) return true;
    if (t.kind == sem_type_kind::ref_t && t.is_mut_ref) return true;
    if (t.kind == sem_type_kind::runtime_iface_t && t.runtime_own == TA_OWN_MUT_BORROW) return true;
    return false;
  }

  bool validate_pure_signature(const sem_fn &sf, source_loc loc) {
    if (!sf.is_pure) return true;
    for (const auto &p : sf.params) {
      if (p.is_mut) {
        fail(loc, "pure function '" + sf.source_name + "' cannot take 'mut' parameter '" + p.name + "'");
        return false;
      }
      if (type_forbids_pure_param(p.type_id)) {
        fail(loc, "pure function '" + sf.source_name + "' cannot take mutable/raw-pointer type '" +
                  res_.types[p.type_id].name + "' for parameter '" + p.name + "'");
        return false;
      }
    }
    return true;
  }

  bool types_assignable(uint32_t actual_tid, uint32_t expected_tid) const {
    if (actual_tid == expected_tid) return true;
    const auto &at = res_.types[actual_tid];
    const auto &et = res_.types[expected_tid];
    // Safe narrowing: view(mut T) -> view(T)
    if (at.kind == sem_type_kind::view_t && et.kind == sem_type_kind::view_t &&
        at.is_mut_view && !et.is_mut_view && at.elem_type_id == et.elem_type_id) {
      return true;
    }
    // Safe narrowing: ref mut T -> ref T, plus safe upcasting ref [mut] Derived -> ref [mut] Base
    if (at.kind == sem_type_kind::ref_t && et.kind == sem_type_kind::ref_t) {
      if (at.elem_type_id == et.elem_type_id && at.is_mut_ref && !et.is_mut_ref) return true;
      if (is_derived_from(at.elem_type_id, et.elem_type_id) &&
          (!et.is_mut_ref || at.is_mut_ref)) {
        return true;
      }
    }
    // Creating ref T / ref mut T from lvalue of type T (or derived class Derived -> ref [mut] Base)
    if (et.kind == sem_type_kind::ref_t &&
        (actual_tid == et.elem_type_id || is_derived_from(actual_tid, et.elem_type_id))) {
      return true;
    }
    // Auto-deref: ref T / ref mut T -> T (or target assignable from T)
    if (at.kind == sem_type_kind::ref_t && et.kind != sem_type_kind::ref_t) {
      return types_assignable(at.elem_type_id, expected_tid);
    }
    // Safe widening: single flag `E` -> bitmask `flags(E)`
    if (at.kind == sem_type_kind::enum_t && at.is_flags_enum &&
        et.kind == sem_type_kind::flags_t && et.elem_type_id == actual_tid) {
      return true;
    }
    // Runtime interface coercion (C / unique C / shared C / runtime J -> runtime I / unique runtime I / shared runtime I)
    if (can_coerce_to_runtime_iface(actual_tid, expected_tid)) {
      return true;
    }
    // Structural compatibility between unnamed tuple `{i32, f64}` and named tuple `{x : i32, y : f64}`
    if (at.kind == sem_type_kind::tuple_t && et.kind == sem_type_kind::tuple_t &&
        at.fields.size() == et.fields.size()) {
      bool same_elems = true;
      for (size_t i = 0; i < at.fields.size(); ++i) {
        if (at.fields[i].type_id != et.fields[i].type_id) {
          same_elems = false;
          break;
        }
      }
      if (same_elems) return true;
    }
    // Variant construction from any exact alternative type (or coercible runtime I / ref alternative!)
    if (et.kind == sem_type_kind::variant_t && find_variant_matching_alt(expected_tid, actual_tid) >= 0) {
      return true;
    }
    return false;
  }

  bool eval_static_int_expr(const expr *e,
                            const std::unordered_map<std::string, ct_const_val> *ct_consts,
                            int64_t &out_val) {
    if (!e) return false;
    if (e->kind == expr_kind::infer_const_param) {
      if (ct_consts && ct_consts->count(e->text)) {
        out_val = ct_consts->at(e->text).int_val;
        return true;
      }
      if (cur_ct_consts_.count(e->text)) {
        out_val = cur_ct_consts_.at(e->text).int_val;
        return true;
      }
      return false;
    }
    if (e->kind == expr_kind::int_lit) {
      out_val = static_cast<int64_t>(e->int_val);
      return true;
    }
    if (e->kind == expr_kind::ident) {
      if (ct_consts) {
        auto it = ct_consts->find(e->text);
        if (it != ct_consts->end()) {
          out_val = it->second.int_val;
          return true;
        }
      }
      auto cit = cur_ct_consts_.find(e->text);
      if (cit != cur_ct_consts_.end()) {
        out_val = cit->second.int_val;
        return true;
      }
      if (auto *vb = lookup_var(e->text)) {
        if (vb->is_const_int) {
          out_val = vb->const_int;
          return true;
        }
      }
      return false;
    }
    if (e->kind == expr_kind::unary && e->op == token_kind::minus) {
      int64_t v = 0;
      if (!eval_static_int_expr(e->lhs.get(), ct_consts, v)) return false;
      out_val = -v;
      return true;
    }
    if (e->kind == expr_kind::binary) {
      int64_t a = 0, b = 0;
      if (!eval_static_int_expr(e->lhs.get(), ct_consts, a) ||
          !eval_static_int_expr(e->rhs.get(), ct_consts, b)) return false;
      switch (e->op) {
        case token_kind::plus:    out_val = a + b; return true;
        case token_kind::minus:   out_val = a - b; return true;
        case token_kind::star:    out_val = a * b; return true;
        case token_kind::slash:   if (b == 0) return false; out_val = a / b; return true;
        case token_kind::percent: if (b == 0) return false; out_val = a % b; return true;
        case token_kind::shl:     out_val = a << b; return true;
        case token_kind::shr:     out_val = a >> b; return true;
        default: return false;
      }
    }
    // Fallback: evaluate compile-time expressions like `const fn`, `ta::sizeof(...)`, `ta::build.*`
    {
      std::string saved_err = res_.error;
      std::string saved_sym = cur_fn_sym_;
      if (cur_fn_sym_.empty()) cur_fn_sym_ = "__static_int__";
      expr_info ei = check_expr_no_move(e);
      cur_fn_sym_ = std::move(saved_sym);
      if (ok() && ei.is_const_int) {
        out_val = ei.const_int;
        return true;
      }
      res_.error = std::move(saved_err);
    }
    return false;
  }

  std::string resolve_iface_type_name(
      const type_expr *te,
      const std::unordered_map<std::string, uint32_t> *ct_types,
      const std::unordered_map<std::string, ct_const_val> *ct_consts,
      bool fn_receiver_mut = false) {
    if (!te) return {};
    if (te->kind == type_expr_kind::named) {
      auto uit = using_map_.find(te->name);
      if (uit != using_map_.end() && uit->second &&
          (uit->second->kind == type_expr_kind::fn_iface_t ||
           uit->second->kind == type_expr_kind::named ||
           uit->second->kind == type_expr_kind::applied)) {
        return resolve_iface_type_name(uit->second, ct_types, ct_consts, fn_receiver_mut);
      }
      return te->name;
    }
    if (te->kind == type_expr_kind::fn_iface_t) {
      std::vector<uint32_t> ptids;
      for (const auto &arg : te->args) {
        uint32_t pt = resolve_type(arg.get(), cur_owner_class_, nullptr, 0, nullptr, nullptr, ct_types, ct_consts);
        if (!ok()) return {};
        ptids.push_back(pt);
      }
      uint32_t rtid = te->fn_ret_type
                          ? resolve_type(te->fn_ret_type.get(), cur_owner_class_, nullptr, 0, nullptr, nullptr, ct_types, ct_consts)
                          : tid_unit_;
      if (!ok()) return {};
      uint32_t idx = intern_fn_iface(ptids, te->fn_param_is_mut, rtid, fn_receiver_mut, te->is_pure);
      return res_.ifaces[idx].name;
    }
    if (te->kind == type_expr_kind::applied) {
      return instantiate_template_iface(te, ct_types, ct_consts);
    }
    fail(te->loc, "expected interface name");
    return {};
  }

  std::string instantiate_template_iface(
      const type_expr *te,
      const std::unordered_map<std::string, uint32_t> *outer_ct_types,
      const std::unordered_map<std::string, ct_const_val> *outer_ct_consts) {
    auto it = iface_templates_.find(te->name);
    if (it == iface_templates_.end()) {
      fail(te->loc, "unknown template interface: " + te->name);
      return {};
    }
    const interface_decl *tmpl = it->second;
    size_t min_req = tmpl->template_params.size();
    while (min_req > 0 &&
           (tmpl->template_params[min_req - 1].default_type != nullptr ||
            tmpl->template_params[min_req - 1].default_expr != nullptr)) {
      min_req--;
    }
    if (te->app_args.size() < min_req || te->app_args.size() > tmpl->template_params.size()) {
      fail(te->loc, "wrong template argument count for interface '" + te->name + "'");
      return {};
    }

    std::unordered_map<std::string, uint32_t> ct_types;
    std::unordered_map<std::string, ct_const_val> ct_consts;
    std::string canon = te->name + "(";
    for (size_t i = 0; i < tmpl->template_params.size(); ++i) {
      if (i > 0) canon += ",";
      const auto &tp = tmpl->template_params[i];
      bool has_arg = (i < te->app_args.size());
      if (tp.is_type_param) {
        uint32_t tid = 0;
        if (has_arg) {
          const auto &arg = te->app_args[i];
          if (arg.is_expr || !arg.type) {
            fail(te->loc, "expected type argument for interface parameter '" + tp.name + "'");
            return {};
          }
          tid = resolve_type(arg.type.get(), "", nullptr, 0, nullptr, nullptr,
                             outer_ct_types, outer_ct_consts);
        } else {
          tid = resolve_type(tp.default_type.get(), "", nullptr, 0, nullptr, nullptr,
                             &ct_types, &ct_consts);
        }
        if (!ok()) return {};
        ct_types[tp.name] = tid;
        canon += res_.types[tid].name;
      } else if (tp.is_const) {
        uint32_t ctid = resolve_type(tp.type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) return {};
        int64_t val = 0;
        bool got = false;
        if (has_arg) {
          const auto &arg = te->app_args[i];
          if (arg.is_expr && arg.expr_val) {
            got = eval_static_int_expr(arg.expr_val.get(), outer_ct_consts, val);
          } else if (!arg.is_expr && arg.type && arg.type->kind == type_expr_kind::named) {
            if (outer_ct_consts && outer_ct_consts->count(arg.type->name)) {
              val = outer_ct_consts->at(arg.type->name).int_val;
              got = true;
            } else if (cur_ct_consts_.count(arg.type->name)) {
              val = cur_ct_consts_.at(arg.type->name).int_val;
              got = true;
            }
          }
        } else if (tp.default_expr) {
          got = eval_static_int_expr(tp.default_expr.get(), &ct_consts, val);
        }
        if (!got) {
          fail(te->loc, "expected compile-time constant for interface parameter '" + tp.name + "'");
          return {};
        }
        ct_consts[tp.name] = {ctid, val, 0.0, val != 0};
        canon += std::to_string(val);
      } else {
        fail(tp.loc, "interface template parameter must be 'type' or 'const'");
        return {};
      }
    }
    canon += ")";

    if (flat_ifaces_.count(canon)) return canon;

    flat_iface fi;
    fi.name = canon;
    std::set<std::string> ancestors;
    ancestors.insert(canon);

    for (const auto &ptp : tmpl->parents) {
      std::string pname = resolve_iface_type_name(ptp.get(), &ct_types, &ct_consts);
      if (!ok()) return {};
      if (!flat_ifaces_.count(pname)) {
        std::set<std::string> vis;
        if (!flatten_interface(pname, vis)) return {};
      }
      ancestors.insert(pname);
      if (iface_ancestors_.count(pname)) {
        ancestors.insert(iface_ancestors_[pname].begin(), iface_ancestors_[pname].end());
      }
      for (const auto &f : flat_ifaces_.at(pname).fields) {
        bool dup = false;
        for (const auto &ef : fi.fields) if (ef.name == f.name) { dup = true; break; }
        if (!dup) fi.fields.push_back(f);
      }
      for (const auto &m : flat_ifaces_.at(pname).methods) {
        bool dup = false;
        for (const auto &em : fi.methods) if (em.name == m.name) { dup = true; break; }
        if (!dup) fi.methods.push_back(m);
      }
    }

    for (const auto &f : tmpl->fields) {
      uint32_t ftid = resolve_type(f.type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
      if (!ok()) return {};
      fi.fields.push_back({f.name, ftid, 0, f.is_mut, false, f.default_expr.get()});
    }
    for (const auto &m : tmpl->methods) {
      flat_iface::method_sig ms;
      ms.name = m.name;
      if (m.has_body) ms.default_body = &m;
      for (const auto &p : m.params) {
        if (p.is_this) {
          ms.receiver_mut = p.is_mut;
        } else {
          uint32_t pt = resolve_type(p.type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
          if (!ok()) return {};
          ms.param_types.push_back(pt);
          ms.param_is_mut.push_back(p.is_mut);
          ms.param_is_copy.push_back(p.is_copy);
          ms.param_is_move.push_back(p.is_move);
        }
      }
      ms.ret_type = resolve_type(m.ret_type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
      ms.is_pure = m.is_pure;
      if (!ok()) return {};
      fi.methods.push_back(std::move(ms));
    }

    flat_ifaces_[canon] = std::move(fi);
    iface_ancestors_[canon] = std::move(ancestors);
    register_sem_iface(canon, flat_ifaces_[canon], "", "");
    return canon;
  }

  uint32_t instantiate_template_class(
      const type_expr *te,
      const std::unordered_map<std::string, uint32_t> *outer_ct_types,
      const std::unordered_map<std::string, ct_const_val> *outer_ct_consts) {
    auto it = class_templates_.find(te->name);
    if (it == class_templates_.end()) {
      fail(te->loc, "unknown template class: " + te->name);
      return tid_unit_;
    }
    const class_decl *tmpl = it->second;
    int va_idx = -1;
    for (size_t i = 0; i < tmpl->template_params.size(); ++i) {
      if (tmpl->template_params[i].is_vatypes) va_idx = static_cast<int>(i);
    }
    if (va_idx < 0) {
      size_t min_req = tmpl->template_params.size();
      while (min_req > 0 &&
             (tmpl->template_params[min_req - 1].default_type != nullptr ||
              tmpl->template_params[min_req - 1].default_expr != nullptr)) {
        min_req--;
      }
      if (te->app_args.size() < min_req || te->app_args.size() > tmpl->template_params.size()) {
        fail(te->loc, "wrong template argument count for class '" + te->name + "'");
        return tid_unit_;
      }
    } else if (te->app_args.size() + 1 < tmpl->template_params.size()) {
      fail(te->loc, "too few template arguments for class '" + te->name + "'");
      return tid_unit_;
    }

    std::unordered_map<std::string, uint32_t> ct_types;
    std::unordered_map<std::string, ct_const_val> ct_consts;
    std::vector<std::pair<bool, std::pair<uint32_t, ct_const_val>>> positional_args;
    std::vector<uint32_t> origin_types;
    std::vector<int64_t> origin_consts;
    std::vector<bool> origin_is_const;
    std::string canon = te->name + "(";
    size_t arg_pos = 0;
    for (size_t i = 0; i < tmpl->template_params.size(); ++i) {
      if (i > 0) canon += ",";
      const auto &tp = tmpl->template_params[i];
      if (tp.is_vatypes) {
        size_t after = tmpl->template_params.size() - 1 - i;
        size_t va_cnt = te->app_args.size() - arg_pos - after;
        std::vector<uint32_t> vatids;
        for (size_t k = 0; k < va_cnt; ++k) {
          const auto &arg = te->app_args[arg_pos++];
          if (arg.is_expr || !arg.type) {
            fail(te->loc, "expected type argument for 'vatypes' parameter '" + tp.name + "'");
            return tid_unit_;
          }
          uint32_t tid = resolve_type(arg.type.get(), "", nullptr, 0, nullptr, nullptr,
                                      outer_ct_types, outer_ct_consts);
          if (!ok()) return tid_unit_;
          vatids.push_back(tid);
        }
        uint32_t tt_tid = intern_tuple_type(vatids);
        ct_types[tp.name] = tt_tid;
        positional_args.push_back({true, {tt_tid, {}}});
        origin_types.push_back(tt_tid);
        origin_consts.push_back(0);
        origin_is_const.push_back(false);
        canon += res_.types[tt_tid].name;
        continue;
      }
      bool has_arg = (arg_pos < te->app_args.size());
      if (tp.is_type_param) {
        uint32_t tid = 0;
        if (has_arg) {
          const auto &arg = te->app_args[arg_pos++];
          if (arg.is_expr || !arg.type) {
            fail(te->loc, "expected type argument for class parameter '" + tp.name + "'");
            return tid_unit_;
          }
          tid = resolve_type(arg.type.get(), "", nullptr, 0, nullptr, nullptr,
                             outer_ct_types, outer_ct_consts);
        } else {
          tid = resolve_type(tp.default_type.get(), "", nullptr, 0, nullptr, nullptr,
                             &ct_types, &ct_consts);
        }
        if (!ok()) return tid_unit_;
        ct_types[tp.name] = tid;
        positional_args.push_back({true, {tid, {}}});
        origin_types.push_back(tid);
        origin_consts.push_back(0);
        origin_is_const.push_back(false);
        canon += res_.types[tid].name;
      } else if (tp.is_const) {
        uint32_t ctid = resolve_type(tp.type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) return tid_unit_;
        int64_t val = 0;
        bool got = false;
        if (has_arg) {
          const auto &arg = te->app_args[arg_pos++];
          if (arg.is_expr && arg.expr_val) {
            got = eval_static_int_expr(arg.expr_val.get(), outer_ct_consts, val);
          } else if (!arg.is_expr && arg.type && arg.type->kind == type_expr_kind::named) {
            if (outer_ct_consts && outer_ct_consts->count(arg.type->name)) {
              val = outer_ct_consts->at(arg.type->name).int_val;
              got = true;
            } else if (cur_ct_consts_.count(arg.type->name)) {
              val = cur_ct_consts_.at(arg.type->name).int_val;
              got = true;
            }
          }
        } else if (tp.default_expr) {
          got = eval_static_int_expr(tp.default_expr.get(), &ct_consts, val);
        }
        if (!got) {
          fail(te->loc, "expected compile-time constant for class parameter '" + tp.name + "'");
          return tid_unit_;
        }
        ct_const_val cv{ctid, val, 0.0, val != 0};
        ct_consts[tp.name] = cv;
        positional_args.push_back({false, {0, cv}});
        origin_types.push_back(UINT32_MAX);
        origin_consts.push_back(val);
        origin_is_const.push_back(true);
        canon += std::to_string(val);
      } else {
        fail(tp.loc, "class template parameter must be 'type', 'vatypes', or 'const'");
        return tid_unit_;
      }
    }
    canon += ")";

    auto existing = named_types_.find(canon);
    if (existing != named_types_.end()) return existing->second;

    sem_type st;
    st.kind = sem_type_kind::class_t;
    st.name = canon;
    st.tmpl_origin_name = te->name;
    st.tmpl_origin_types = std::move(origin_types);
    st.tmpl_origin_consts = std::move(origin_consts);
    st.tmpl_origin_is_const = std::move(origin_is_const);
    st.abi_profile = tmpl->abi_profile;
    st.has_explicit_abi = tmpl->has_explicit_abi;
    uint32_t tid = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(st));
    named_types_[canon] = tid;

    // Populate fields (either from `from I` or explicit fields)
    if (tmpl->from_iface) {
      std::string iname = resolve_iface_type_name(tmpl->from_iface.get(), &ct_types, &ct_consts);
      if (!ok()) return tid_unit_;
      res_.types[tid].fields = flat_ifaces_.at(iname).fields;
    } else {
      for (const auto &f : tmpl->fields) {
        uint32_t ftid = resolve_type(f.type.get(), canon, nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) return tid_unit_;
        res_.types[tid].fields.push_back({f.name, ftid, 0, f.is_mut, false, f.default_expr.get()});
      }
    }
    compute_struct_layout(res_.types[tid]);

    // Register methods from class body
    for (const auto &m : tmpl->methods) {
      if (!register_method_with_ct(m, canon, ct_types, ct_consts)) return tid_unit_;
    }

    // Register methods from all matching `impl C(T : type, ...)` blocks
    auto imit = impl_templates_.find(te->name);
    if (imit != impl_templates_.end()) {
      for (const impl_decl *im : imit->second) {
        if (im->template_params.size() != positional_args.size()) {
          fail(im->loc, "impl template parameter count mismatch for '" + te->name + "'");
          return tid_unit_;
        }
        std::unordered_map<std::string, uint32_t> im_types;
        std::unordered_map<std::string, ct_const_val> im_consts;
        for (size_t i = 0; i < im->template_params.size(); ++i) {
          const auto &ip = im->template_params[i];
          if ((ip.is_type_param || ip.is_vatypes) && positional_args[i].first) {
            im_types[ip.name] = positional_args[i].second.first;
          } else if (ip.is_const && !positional_args[i].first) {
            im_consts[ip.name] = positional_args[i].second.second;
          } else {
            fail(ip.loc, "impl template parameter kind mismatch for '" + te->name + "'");
            return tid_unit_;
          }
        }
        for (const auto &m : im->methods) {
          if (!register_method_with_ct(m, canon, im_types, im_consts)) return tid_unit_;
        }
      }
    }

    // Verify interfaces declared on the template class
    for (const auto &itp : tmpl->ifaces) {
      std::string iname = resolve_iface_type_name(itp.get(), &ct_types, &ct_consts);
      if (!ok()) return tid_unit_;
      if (!verify_class_implements_by_name(canon, iname, tmpl->loc)) return tid_unit_;
    }
    if (tmpl->from_iface) {
      std::string iname = resolve_iface_type_name(tmpl->from_iface.get(), &ct_types, &ct_consts);
      if (!ok()) return tid_unit_;
      if (!verify_class_implements_by_name(canon, iname, tmpl->loc)) return tid_unit_;
    }

    recompute_all_drop_props();
    if (!validate_defaulted_special_ops()) return tid_unit_;
    if (!check_class_field_defaults(tid)) return tid_unit_;
    return tid;
  }

  uint32_t resolve_type(const type_expr *te, const std::string &self_class,
                        const std::unordered_map<std::string, uint32_t> *param_types = nullptr,
                        int depth = 0,
                        const std::unordered_map<std::string, uint32_t> *local_types = nullptr,
                        const std::unordered_map<std::string, const type_expr *> *local_usings = nullptr,
                        const std::unordered_map<std::string, uint32_t> *ct_types = nullptr,
                        const std::unordered_map<std::string, ct_const_val> *ct_consts = nullptr) {
    if (!te) return tid_unit_;
    if (depth > 32) {
      fail(te->loc, "cyclic type alias");
      return tid_unit_;
    }

    const auto *eff_ct_types = ct_types ? ct_types : &cur_ct_types_;
    const auto *eff_ct_consts = ct_consts ? ct_consts : &cur_ct_consts_;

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
        elems.push_back(resolve_type(a.get(), self_class, param_types, depth + 1,
                                     local_types, local_usings, eff_ct_types, eff_ct_consts));
        if (!ok()) return tid_unit_;
      }
      if (!te->field_names.empty()) {
        std::vector<std::string> fnames = te->field_names;
        for (size_t i = 0; i < fnames.size(); ++i) {
          if (fnames[i].empty()) fnames[i] = std::to_string(i);
        }
        return intern_named_tuple_type(elems, fnames);
      }
      return intern_tuple_type(elems);
    }

    if (te->kind == type_expr_kind::fn_ptr_t) {
      std::vector<uint32_t> ptids;
      for (const auto &a : te->args) {
        ptids.push_back(resolve_type(a.get(), self_class, param_types, depth + 1,
                                     local_types, local_usings, eff_ct_types, eff_ct_consts));
        if (!ok()) return tid_unit_;
      }
      uint32_t rtid = te->fn_ret_type
                          ? resolve_type(te->fn_ret_type.get(), self_class, param_types, depth + 1,
                                         local_types, local_usings, eff_ct_types, eff_ct_consts)
                          : tid_unit_;
      if (!ok()) return tid_unit_;
      return intern_fn_ptr_type(ptids, te->fn_param_is_mut, rtid);
    }

    if (te->kind == type_expr_kind::view && te->args.size() == 1) {
      uint32_t elem_tid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      return intern_view_type(elem_tid, te->is_mut);
    }

    if (te->kind == type_expr_kind::array && te->args.size() == 1 && te->expr_args.size() == 1) {
      uint32_t elem_tid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      int64_t len_val = 0;
      if (!eval_static_int_expr(te->expr_args[0].get(), eff_ct_consts, len_val) || len_val < 0) {
        fail(te->loc, "array length must be a non-negative compile-time constant");
        return tid_unit_;
      }
      return intern_array_type(elem_tid, static_cast<uint64_t>(len_val));
    }

    if (te->kind == type_expr_kind::flags_t && te->args.size() == 1) {
      uint32_t etid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                   local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      return intern_flags_type(etid, te->loc);
    }

    if (te->kind == type_expr_kind::ternary_t && te->expr_args.size() == 1 && te->args.size() == 2) {
      std::string saved_sym = cur_fn_sym_;
      if (cur_fn_sym_.empty()) cur_fn_sym_ = "__type_ternary__";
      auto saved_ct_types = cur_ct_types_;
      auto saved_ct_consts = cur_ct_consts_;
      if (eff_ct_types) {
        for (const auto &[k, v] : *eff_ct_types) cur_ct_types_[k] = v;
      }
      if (eff_ct_consts) {
        for (const auto &[k, v] : *eff_ct_consts) cur_ct_consts_[k] = v;
      }
      expr_info ci = check_expr_no_move(te->expr_args[0].get());
      cur_ct_types_ = std::move(saved_ct_types);
      cur_ct_consts_ = std::move(saved_ct_consts);
      cur_fn_sym_ = std::move(saved_sym);
      if (!ok()) return tid_unit_;
      if (ci.type_id != tid_bool_ || !ci.is_const_bool) {
        fail(te->loc, "ternary type condition must be a compile-time 'bool'");
        return tid_unit_;
      }
      return resolve_type(ci.const_bool ? te->args[0].get() : te->args[1].get(),
                          self_class, param_types, depth + 1,
                          local_types, local_usings, eff_ct_types, eff_ct_consts);
    }

    if (te->kind == type_expr_kind::meta_type_t && te->expr_args.size() == 1) {
      uint32_t mtid = 0;
      if (!resolve_meta_type_expr(te->expr_args[0].get(), mtid)) {
        if (ok()) fail(te->loc, "expression does not produce a compile-time type");
        return tid_unit_;
      }
      return mtid;
    }

    if (te->kind == type_expr_kind::typeof_t && te->expr_args.size() == 1) {
      expr_info ei = check_expr_no_move(te->expr_args[0].get());
      if (!ok()) return tid_unit_;
      return ei.type_id;
    }

    if (te->kind == type_expr_kind::index_t && te->args.size() == 1 && te->expr_args.size() == 1) {
      uint32_t base_tid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      const auto &bt = res_.types[base_tid];
      if (bt.kind != sem_type_kind::tuple_t) {
        fail(te->loc, "type indexing '[...]' requires a type tuple, got " + bt.name);
        return tid_unit_;
      }
      int64_t idx_val = 0;
      if (!eval_static_int_expr(te->expr_args[0].get(), eff_ct_consts, idx_val)) {
        fail(te->loc, "type tuple index must be a compile-time constant integer");
        return tid_unit_;
      }
      if (idx_val < 0 || static_cast<size_t>(idx_val) >= bt.fields.size()) {
        fail(te->loc, "type tuple index " + std::to_string(idx_val) + " out of bounds (len " +
                      std::to_string(bt.fields.size()) + ")");
        return tid_unit_;
      }
      return bt.fields[static_cast<size_t>(idx_val)].type_id;
    }

    if (te->kind == type_expr_kind::applied) {
      if (te->name == "ta::tuple") {
        if (te->app_args.size() != 1 || te->app_args[0].is_expr || !te->app_args[0].type) {
          fail(te->loc, "ta::tuple(T) expects 1 type argument");
          return tid_unit_;
        }
        uint32_t ttid = resolve_type(te->app_args[0].type.get(), self_class, param_types, depth + 1,
                                     local_types, local_usings, eff_ct_types, eff_ct_consts);
        if (!ok()) return tid_unit_;
        if (res_.types[ttid].kind != sem_type_kind::class_t &&
            res_.types[ttid].kind != sem_type_kind::tuple_t) {
          fail(te->loc, "ta::tuple(T) requires a class or tuple type, got " + res_.types[ttid].name);
          return tid_unit_;
        }
        return tuple_type_for_class_or_tuple(ttid);
      }
      if (const_fns_.count(te->name)) {
        const fn_decl *cfn = const_fns_.at(te->name);
        std::vector<ct_eval_val> cargs;
        for (size_t i = 0; i < te->app_args.size(); ++i) {
          const auto &a = te->app_args[i];
          bool expect_type = (i < cfn->params.size() && cfn->params[i].is_type_param);
          if (expect_type) {
            if (a.is_expr || !a.type) {
              fail(te->loc, "expected type argument for const fn '" + te->name + "'");
              return tid_unit_;
            }
            uint32_t at = resolve_type(a.type.get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
            if (!ok()) return tid_unit_;
            ct_eval_val v;
            v.kind = ct_eval_val::kind_t::type_v;
            v.type_id = at;
            cargs.push_back(std::move(v));
          } else {
            ct_eval_val v;
            if (a.is_expr && a.expr_val) {
              if (!eval_outer_const_arg(a.expr_val.get(), eff_ct_consts, v)) {
                if (ok()) fail(te->loc, "expected compile-time value argument for const fn '" + te->name + "'");
                return tid_unit_;
              }
            } else if (!a.is_expr && a.type && a.type->kind == type_expr_kind::named) {
              if (eff_ct_consts && eff_ct_consts->count(a.type->name)) {
                const auto &cv = eff_ct_consts->at(a.type->name);
                if (cv.type_id == tid_bool_) {
                  v.kind = ct_eval_val::kind_t::bool_v; v.type_id = tid_bool_; v.bval = cv.bool_val;
                } else {
                  v.kind = ct_eval_val::kind_t::int_v; v.type_id = cv.type_id; v.ival = cv.int_val;
                }
              } else if (auto *vb = lookup_var(a.type->name)) {
                if (vb->is_const_bool) { v.kind = ct_eval_val::kind_t::bool_v; v.type_id = tid_bool_; v.bval = vb->const_bool; }
                else if (vb->is_const_int) { v.kind = ct_eval_val::kind_t::int_v; v.type_id = vb->type_id; v.ival = vb->const_int; }
                else if (vb->is_const_float) { v.kind = ct_eval_val::kind_t::float_v; v.type_id = vb->type_id; v.fval = vb->const_float; }
                else if (vb->is_const_str) { v.kind = ct_eval_val::kind_t::str_v; v.type_id = vb->type_id; v.sval = vb->const_str; }
                else { fail(te->loc, "argument '" + a.type->name + "' to const fn '" + te->name + "' is not a compile-time constant"); return tid_unit_; }
              } else {
                fail(te->loc, "unknown compile-time argument '" + a.type->name + "' to const fn '" + te->name + "'");
                return tid_unit_;
              }
            } else {
              fail(te->loc, "invalid argument to const fn '" + te->name + "'");
              return tid_unit_;
            }
            cargs.push_back(std::move(v));
          }
        }
        ct_eval_val rv;
        if (!eval_const_fn(*cfn, cargs, te->loc, rv, 0)) return tid_unit_;
        if (rv.kind != ct_eval_val::kind_t::type_v) {
          fail(te->loc, "const fn '" + te->name + "' did not return a 'type'");
          return tid_unit_;
        }
        return rv.type_id;
      }
      return instantiate_template_class(te, eff_ct_types, eff_ct_consts);
    }

    if (te->kind == type_expr_kind::variant) {
      std::vector<uint32_t> alts;
      for (const auto &a : te->args) {
        uint32_t atid = resolve_type(a.get(), self_class, param_types, depth + 1,
                                     local_types, local_usings, eff_ct_types, eff_ct_consts);
        if (!ok()) return tid_unit_;
        // If `variant(Ts)` is given a single type-tuple argument (e.g. from `Ts : vatypes`),
        // unpack its elements as the variant's alternatives!
        if (te->args.size() == 1 && res_.types[atid].kind == sem_type_kind::tuple_t) {
          for (const auto &f : res_.types[atid].fields) {
            alts.push_back(f.type_id);
          }
        } else {
          alts.push_back(atid);
        }
      }
      return intern_variant_type(alts, te->loc);
    }

    if (te->kind == type_expr_kind::fn_any_t || te->kind == type_expr_kind::fn_iface_t) {
      fail(te->loc, "callable interface 'fn' cannot be used as a concrete value type; use 'runtime fn(...)' or as a parameter constraint");
      return tid_unit_;
    }

    if (te->kind == type_expr_kind::runtime_iface && te->args.size() == 1) {
      std::string iname = resolve_iface_type_name(te->args[0].get(), eff_ct_types, eff_ct_consts, te->is_mut);
      if (!ok()) return tid_unit_;
      auto it = iface_idx_by_name_.find(iname);
      if (it == iface_idx_by_name_.end()) {
        fail(te->loc, "unknown interface in 'runtime': " + iname);
        return tid_unit_;
      }
      return intern_runtime_iface_type(it->second, te->is_mut ? TA_OWN_MUT_BORROW : TA_OWN_BORROW);
    }

    if (te->kind == type_expr_kind::infer_type_param) {
      if (eff_ct_types && eff_ct_types->count(te->name)) {
        return eff_ct_types->at(te->name);
      }
      fail(te->loc, "unresolved inferred type parameter '" + te->name + "'");
      return tid_unit_;
    }

    if (te->kind == type_expr_kind::ref_t && te->args.size() == 1) {
      uint32_t elem_tid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      if (res_.types[elem_tid].kind == sem_type_kind::ref_t) {
        fail(te->loc, "nested reference type 'ref ref T' is not supported");
        return tid_unit_;
      }
      return intern_ref_type(elem_tid, te->is_mut);
    }

    if (te->kind == type_expr_kind::unique && te->args.size() == 1) {
      uint32_t elem_tid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      if (res_.types[elem_tid].kind == sem_type_kind::runtime_iface_t) {
        bool ok_fn_mut = (res_.types[elem_tid].runtime_own == TA_OWN_MUT_BORROW &&
                          is_canonical_fn_iface(res_.types[elem_tid].runtime_iface_idx));
        if (res_.types[elem_tid].runtime_own != TA_OWN_BORROW && !ok_fn_mut) {
          fail(te->loc, "invalid 'unique' applied to '" + res_.types[elem_tid].name + "'; write 'unique runtime I'");
          return tid_unit_;
        }
        return intern_runtime_iface_type(res_.types[elem_tid].runtime_iface_idx, TA_OWN_UNIQUE);
      }
      return intern_unique_type(elem_tid);
    }

    if (te->kind == type_expr_kind::shared && te->args.size() == 1) {
      uint32_t elem_tid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      if (res_.types[elem_tid].kind == sem_type_kind::runtime_iface_t) {
        if (res_.types[elem_tid].runtime_own != TA_OWN_BORROW) {
          fail(te->loc, "invalid 'shared' applied to '" + res_.types[elem_tid].name + "'; write 'shared runtime I'");
          return tid_unit_;
        }
        return intern_runtime_iface_type(res_.types[elem_tid].runtime_iface_idx, TA_OWN_SHARED);
      }
      return intern_shared_type(elem_tid, te->loc);
    }

    if (te->kind == type_expr_kind::named) {
      if (te->name == "self") {
        if (self_class.empty()) {
          fail(te->loc, "'self' used outside class/interface context");
          return tid_unit_;
        }
        if (local_types && local_types->count(self_class)) {
          return local_types->at(self_class);
        }
        if (named_types_.count(self_class)) {
          return named_types_.at(self_class);
        }
        fail(te->loc, "'self' used outside class/interface context");
        return tid_unit_;
      }
      if (eff_ct_types) {
        auto ctit = eff_ct_types->find(te->name);
        if (ctit != eff_ct_types->end()) {
          return ctit->second;
        }
      }
      if (local_usings) {
        auto luit = local_usings->find(te->name);
        if (luit != local_usings->end()) {
          return resolve_type(luit->second, self_class, param_types, depth + 1,
                              local_types, local_usings, eff_ct_types, eff_ct_consts);
        }
      }
      if (local_types) {
        auto lnit = local_types->find(te->name);
        if (lnit != local_types->end()) {
          return lnit->second;
        }
      }
      auto uit = using_map_.find(te->name);
      if (uit != using_map_.end()) {
        return resolve_type(uit->second, self_class, param_types, depth + 1,
                            nullptr, nullptr, eff_ct_types, eff_ct_consts);
      }
      auto nit = named_types_.find(te->name);
      if (nit != named_types_.end()) {
        return nit->second;
      }
      // Namespace-relative lookup from inside a namespaced class / impl (`geo::vec2` sees `vec2`)
      if (!self_class.empty()) {
        std::string scope = self_class;
        for (size_t pos = scope.rfind("::"); pos != std::string::npos; pos = scope.rfind("::")) {
          scope = scope.substr(0, pos);
          auto sit = named_types_.find(scope + "::" + te->name);
          if (sit != named_types_.end()) return sit->second;
          auto suit = using_map_.find(scope + "::" + te->name);
          if (suit != using_map_.end()) {
            return resolve_type(suit->second, self_class, param_types, depth + 1,
                                nullptr, nullptr, eff_ct_types, eff_ct_consts);
          }
        }
      }
      fail(te->loc, "unknown type: " + te->name);
      return tid_unit_;
    }

    fail(te->loc, "unsupported type construct in v0");
    return tid_unit_;
  }

  // ---- Library (.taexp) & Source Module (`import mod`) Loaders ----

  bool load_library_import(const import_decl &imp) {
    const std::string want_blk = imp.block.empty() ? "v1" : imp.block;
    const imported_export_input *found = nullptr;
    if (ctx_.library_exports) {
      for (const auto &e : *ctx_.library_exports) {
        if (e.lib_name == imp.primary && e.block_name == want_blk) {
          found = &e;
          break;
        }
      }
    }
    if (!found) {
      fail(imp.loc, "missing .taexp export contract for library import '" +
                    imp.primary + "::" + want_blk + "'");
      return false;
    }

    ta_export_view_t view{};
    ta_status_t st = ta_parse_export_block(found->bytes.data(), found->bytes.size(), &view);
    if (st != TA_OK) {
      fail(imp.loc, "invalid .taexp for '" + imp.primary + "::" + imp.block + "': " +
                    ta_status_str(st));
      return false;
    }

    if (!ctx_.target_triplet.empty() && ctx_.target_triplet != view.header.target_triplet) {
      std::string got = view.header.target_triplet;
      ta_export_view_free(&view);
      fail(imp.loc, "target triplet mismatch in '" + imp.primary + "::" + imp.block +
                    "': expected " + ctx_.target_triplet + ", got " + got);
      return false;
    }

    const std::string alias = imp.alias.empty() ? imp.primary : imp.alias;

    // 1a. Pre-allocate imported interfaces from IfaceDef[]
    std::vector<uint32_t> wire_iface_to_local(view.header.iface_count, 0);
    for (uint32_t i = 0; i < view.header.iface_count; ++i) {
      std::string ifname = pool_str(view.strings, view.ifaces[i].name_str);
      std::string qifname = alias + "::" + ifname;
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
        stype.name = alias + "::" + tname;
        stype.abi_profile = wt.abi_profile_str ? pool_str(view.strings, wt.abi_profile_str)
                                               : std::string(view.header.abi_profile);
        stype.has_explicit_abi = true;
        stype.size = wt.size;
        stype.align = wt.align ? wt.align : 1u;
        uint32_t ltid = static_cast<uint32_t>(res_.types.size());
        res_.types.push_back(std::move(stype));
        named_types_[alias + "::" + tname] = ltid;
        wire_to_local[wtid] = ltid;
      } else if (wt.kind == TA_TYPE_KIND_TUPLE) {
        sem_type stype;
        stype.kind = sem_type_kind::tuple_t;
        stype.name = alias + "::" + tname;
        stype.size = wt.size;
        stype.align = wt.align ? wt.align : 1u;
        uint32_t ltid = static_cast<uint32_t>(res_.types.size());
        res_.types.push_back(std::move(stype));
        wire_to_local[wtid] = ltid;
      } else if (wt.kind == TA_TYPE_KIND_UNION) {
        sem_type stype;
        stype.kind = sem_type_kind::union_t;
        stype.name = alias + "::" + tname;
        stype.size = wt.size;
        stype.align = wt.align ? wt.align : 1u;
        uint32_t ltid = static_cast<uint32_t>(res_.types.size());
        res_.types.push_back(std::move(stype));
        named_types_[alias + "::" + tname] = ltid;
        wire_to_local[wtid] = ltid;
      } else if (wt.kind == TA_TYPE_KIND_RUNTIME_IFACE) {
        uint32_t ltid = intern_runtime_iface_type(wire_iface_to_local[wt.iface_idx], wt.ownership);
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
          uint32_t canon_tid = intern_shared_type(etid, imp.loc);
          if (!ok()) { ta_export_view_free(&view); return false; }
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
          uint32_t canon_tid = intern_variant_type(alts, imp.loc);
          if (!ok()) { ta_export_view_free(&view); return false; }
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
            pmuts.push_back(wt.fn_params[k].pass_mode == TA_PASS_MUT_BORROW);
          }
          if (!ready) continue;
          wire_to_local[wtid] = intern_fn_ptr_type(ptids, pmuts, rtid);
          progress = true;
        }
      }
    }

    // 2b. Populate fields of imported classes, tuples & unions
    for (uint32_t i = 0; i < view.header.type_count; ++i) {
      const auto &wt = view.types[i];
      if (wt.kind != TA_TYPE_KIND_CLASS && wt.kind != TA_TYPE_KIND_TUPLE &&
          wt.kind != TA_TYPE_KIND_UNION) continue;
      uint32_t ltid = wire_to_local.at(TA_TYPE_USER_BASE + i);
      for (uint32_t k = 0; k < wt.field_count; ++k) {
        uint32_t ftid = 0;
        if (!map_wire_tid(wt.fields[k].type_id, ftid)) {
          ta_export_view_free(&view);
          fail(imp.loc, "unsupported field type in imported .taexp '" + imp.primary + "::" + imp.block + "'");
          return false;
        }
        std::string fname = wt.fields[k].name_str ? pool_str(view.strings, wt.fields[k].name_str)
                                                  : std::to_string(k);
        res_.types[ltid].fields.push_back({fname, ftid, wt.fields[k].offset, true});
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
          ta_export_view_free(&view);
          fail(imp.loc, "unsupported interface field type in imported .taexp");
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
          ta_export_view_free(&view);
          fail(imp.loc, "unsupported interface method return type in imported .taexp");
          return false;
        }
        sem_iface_method sm;
        sm.name = pool_str(view.strings, wm.name_str);
        sm.receiver_mut = (wm.receiver_mode == TA_PASS_MUT_BORROW);
        sm.ret_type = rtid;
        flat_iface::method_sig ms;
        ms.name = sm.name;
        ms.receiver_mut = sm.receiver_mut;
        ms.ret_type = rtid;
        for (uint32_t p = 0; p < wm.param_count; ++p) {
          uint32_t ptid = 0;
          if (!map_wire_tid(wm.params[p].type_id, ptid)) {
            ta_export_view_free(&view);
            fail(imp.loc, "unsupported interface method param type in imported .taexp");
            return false;
          }
          bool pmut = (wm.params[p].pass_mode == TA_PASS_MUT_BORROW);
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

    // 3. Register imported library functions (`alias::fn_name` -> ObjImportReq on use)
    for (uint32_t i = 0; i < view.header.fn_count; ++i) {
      const auto &wf = view.fns[i];
      std::string fname = pool_str(view.strings, wf.name_str);
      uint32_t rtid = 0;
      if (!map_wire_tid(wf.ret_type_id, rtid)) {
        ta_export_view_free(&view);
        fail(imp.loc, "unsupported return type for '" + fname + "' in .taexp");
        return false;
      }

      sem_fn sf;
      sf.source_name = alias + "::" + fname;
      sf.elf_symbol = "__ta_imp_" + sanitize_sym(alias) + "_" + sanitize_sym(fname);
      sf.ret_type_id = rtid;
      sf.is_pure = (wf.flags & TA_FN_FLAG_PURE) != 0;
      sf.is_unsafe = (wf.flags & TA_FN_FLAG_UNSAFE_BOUNDARY) != 0;
      sf.is_extern = true;
      sf.is_lib_import = true;
      sf.export_abi = view.header.abi_profile;
      sf.import_alias = alias;
      sf.import_block = want_blk;
      std::memcpy(sf.import_api_hash.data(), view.exec_api_hash, TA_HASH_SIZE);
      sf.import_fn_idx = i;
      sf.import_fn_name = fname;

      for (uint32_t p = 0; p < wf.param_count; ++p) {
        uint32_t ptid = 0;
        if (!map_wire_tid(wf.params[p].type_id, ptid)) {
          ta_export_view_free(&view);
          fail(imp.loc, "unsupported parameter type for '" + fname + "' in .taexp");
          return false;
        }
        sf.params.push_back({"p" + std::to_string(p), ptid,
                             wf.params[p].pass_mode == TA_PASS_MUT_BORROW,
                             wf.params[p].pass_mode == TA_PASS_COPY,
                             wf.params[p].pass_mode == TA_PASS_MOVE, false});
      }

      size_t idx = res_.functions.size();
      res_.functions.push_back(std::move(sf));
      fn_overloads_[res_.functions[idx].source_name].push_back(idx);
    }

    ta_export_view_free(&view);
    return true;
  }

  static std::string qual_in_source_mod(const std::string &alias,
                                        const std::string &exp_blk,
                                        const std::string &ns_pfx,
                                        const std::string &name,
                                        const std::string &scope_filter = "") {
    // In code<->code source module imports, `export v1 { ... }` acts purely as a namespace!
    // When `import core/math::v1 as m` or `import core/math::detail as d` selects a scope,
    // strip the selected prefix so `m::add` / `d::helper` resolves directly.
    std::string full;
    if (!exp_blk.empty()) full += exp_blk + "::";
    if (!ns_pfx.empty()) full += ns_pfx + "::";
    full += name;
    if (!scope_filter.empty()) {
      std::string pfx = scope_filter + "::";
      if (full.rfind(pfx, 0) == 0) {
        return alias + "::" + full.substr(pfx.size());
      }
    }
    return alias + "::" + full;
  }

  bool load_source_module_import(const import_decl &imp) {
    const resolved_source_module *found = nullptr;
    if (ctx_.source_modules) {
      for (const auto &m : *ctx_.source_modules) {
        if (m.mod_name == imp.primary || m.ast.module_name == imp.primary) {
          found = &m;
          break;
        }
      }
    }
    if (!found) {
      fail(imp.loc, "unknown source module in 'import mod " + imp.primary + "'");
      return false;
    }

    const module_ast &mast = found->ast;
    const std::string alias = imp.alias.empty() ? imp.primary : imp.alias;

    // Flatten top-level `if const` blocks inside the imported source module
    std::vector<const using_decl *> m_usings;
    std::vector<const error_decl *> m_errors;
    std::vector<const enum_decl *> m_enums;
    std::vector<const const_decl *> m_consts;
    std::vector<const interface_decl *> m_interfaces;
    std::vector<const class_decl *> m_classes;
    std::vector<const impl_decl *> m_impls;
    std::vector<const fn_decl *> m_functions;
    auto flatten_imp = [&](auto &self, const module_ast &m) -> bool {
      for (const auto &x : m.usings) m_usings.push_back(&x);
      for (const auto &x : m.errors) m_errors.push_back(&x);
      for (const auto &x : m.enums) m_enums.push_back(&x);
      for (const auto &x : m.consts) m_consts.push_back(&x);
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
          fail(tic.loc, "top-level 'if const' condition in imported module '" + mast.module_name + "' must be compile-time bool");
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

    // Local lookup tables so types inside the imported module resolve cleanly
    std::unordered_map<std::string, uint32_t> mod_types;
    std::unordered_map<std::string, const type_expr *> mod_usings;
    std::unordered_map<std::string, std::string> mod_class_to_qual;

    // 1. Usings
    for (const auto *u_p : m_usings) {
      const auto &u = *u_p;
      std::string local = u.ns_prefix.empty() ? u.alias : (u.ns_prefix + "::" + u.alias);
      mod_usings[local] = u.target.get();
      if (!u.export_block.empty()) {
        mod_usings[u.export_block + "::" + local] = u.target.get();
      }
      std::string qname = qual_in_source_mod(alias, u.export_block, u.ns_prefix, u.alias, imp.block);
      using_map_[qname] = u.target.get();
    }

    // 1b. Errors (use canonical path so linker assigns identical link_id across both .taobj files!)
    for (const auto *ed_p : m_errors) {
      const auto &ed = *ed_p;
      std::string local = ed.ns_prefix.empty() ? ed.path : (ed.ns_prefix + "::" + ed.path);
      std::string qname = qual_in_source_mod(alias, ed.export_block, ed.ns_prefix, ed.path, imp.block);
      if (error_by_name_.count(qname)) continue;
      sem_error_def sed;
      sed.source_name = qname;
      sed.path = local;
      sed.export_block = ed.export_block;
      sed.slot_symbol = "__ta_err_imp_" + sanitize_sym(ast_.module_name) + "_" + std::to_string(res_.errors.size());
      size_t eidx = res_.errors.size();
      res_.errors.push_back(std::move(sed));
      error_by_name_[qname] = eidx;
    }

    // 1c. Enums & enum flags
    for (const auto *ep : m_enums) {
      const auto &ed = *ep;
      std::string local = ed.ns_prefix.empty() ? ed.name : (ed.ns_prefix + "::" + ed.name);
      std::string qname = qual_in_source_mod(alias, ed.export_block, ed.ns_prefix, ed.name, imp.block);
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

    // 1d. Module constants (scalars)
    for (const auto *cd_p : m_consts) {
      const auto &cd = *cd_p;
      std::string qname = qual_in_source_mod(alias, cd.export_block, cd.ns_prefix, cd.name, imp.block);
      if (module_const_by_name_.count(qname)) continue;
      uint32_t decl_tid = UINT32_MAX;
      if (cd.type) {
        decl_tid = resolve_type(cd.type.get(), "", nullptr, 0, &mod_types, &mod_usings);
        if (!ok()) return false;
      }
      std::string saved_sym = cur_fn_sym_;
      cur_fn_sym_ = "__imp_const__" + qname;
      expr_info ei = check_expr(cd.init.get(), decl_tid);
      cur_fn_sym_ = std::move(saved_sym);
      if (!ok()) {
        res_.error.clear();
        continue;
      }
      uint32_t tid = (decl_tid != UINT32_MAX) ? decl_tid : ei.type_id;
      sem_module_const mc;
      mc.source_name = qname;
      mc.global_sym = "__ta_const_imp_" + sanitize_sym(ast_.module_name) + "_" + sanitize_sym(qname);
      mc.type_id = tid;
      if (ei.is_const_int) { mc.scalar.is_int = true; mc.scalar.ival = ei.const_int; }
      else if (ei.is_const_float) { mc.scalar.is_float = true; mc.scalar.fval = ei.const_float; }
      else if (ei.is_const_bool) { mc.scalar.is_bool = true; mc.scalar.bval = ei.const_bool; }
      else if (ei.is_const_str) { mc.scalar.is_str = true; mc.scalar.sval = ei.const_str; }
      else continue;
      size_t mc_idx = res_.module_consts.size();
      res_.module_consts.push_back(std::move(mc));
      module_const_by_name_[qname] = mc_idx;
    }

    // 2. Pre-register classes & unions
    for (const auto *c_p : m_classes) {
      const auto &c = *c_p;
      std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      std::string qname = qual_in_source_mod(alias, c.export_block, c.ns_prefix, c.name, imp.block);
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
      std::string qname = qual_in_source_mod(alias, iface.export_block, iface.ns_prefix, iface.name, imp.block);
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
        fail(imp.loc, "unknown interface '" + local_name + "' in imported module " + mast.module_name);
        return false;
      }
      if (vis.count(local_name)) {
        fail(imp.loc, "cyclic interface inheritance in imported module " + mast.module_name);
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
      std::string qname = qual_in_source_mod(alias, iface.export_block, iface.ns_prefix, iface.name, imp.block);
      flat_ifaces_[qname] = mod_flat_ifaces[local];
      flat_ifaces_[qname].name = qname;
      register_sem_iface(qname, flat_ifaces_[qname], "", "");
    }

    // 4. Populate class & union fields, inheritance, and layouts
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
          fail(imp.loc, "unknown interface '" + fname + "' in imported module " + mast.module_name);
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
        res_.types[tid].fields.push_back({f.name, ft, 0, f.is_mut});
      }
      if (c.is_union) {
        compute_union_layout(res_.types[tid]);
      } else {
        compute_struct_layout(res_.types[tid]);
      }
    }

    // Helper to register external function / method from imported source module
    auto reg_extern_fn = [&](const fn_decl &f, const std::string &local_owner) -> bool {
      if (!f.has_body && !f.is_defaulted) return true; // avoid duplicating forward decl + def as __ov1!
      if (is_template_fn(f)) {
        std::string qname = qual_in_source_mod(alias, f.export_block, f.ns_prefix, f.name, imp.block);
        generic_overloads_[qname].push_back(&f);
        return true;
      }
      sem_fn sf;
      sf.is_extern = true;
      sf.is_pure = f.is_pure;
      sf.is_unsafe = f.is_unsafe;
      sf.export_abi = f.export_abi;
      sf.body = nullptr;
      if (local_owner.empty()) {
        sf.source_name = qual_in_source_mod(alias, f.export_block, f.ns_prefix, f.name, imp.block);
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
      if (local_owner.empty()) {
        auto &ovs = fn_overloads_[sf.source_name];
        if (!ovs.empty() && sf.export_block.empty()) {
          sf.elf_symbol += "__ov" + std::to_string(ovs.size());
        }
        res_.functions.push_back(std::move(sf));
        ovs.push_back(idx);
      } else {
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

    return true;
  }

  bool check_type_exportable(uint32_t tid, const std::string &ctx_name, std::set<uint32_t> &seen) {
    if (seen.count(tid)) return true;
    seen.insert(tid);
    const auto &t = res_.types[tid];
    if (t.kind == sem_type_kind::class_t && t.abi_profile == "native") {
      fail({}, "cannot export '" + ctx_name + "' using class '" + t.name + "' with abi(native)");
      return false;
    }
    if (t.kind == sem_type_kind::view_t || t.kind == sem_type_kind::array_t ||
        t.kind == sem_type_kind::unique_t || t.kind == sem_type_kind::shared_t) {
      return check_type_exportable(t.elem_type_id, ctx_name, seen);
    }
    if (t.kind == sem_type_kind::variant_t) {
      for (uint32_t atid : t.variant_alts) {
        if (!check_type_exportable(atid, ctx_name, seen)) return false;
      }
      return true;
    }
    if (t.kind == sem_type_kind::runtime_iface_t) {
      const auto &ifc = res_.ifaces[t.runtime_iface_idx];
      for (const auto &f : ifc.fields) {
        if (!check_type_exportable(f.type_id, ctx_name, seen)) return false;
      }
      for (const auto &m : ifc.methods) {
        if (!check_type_exportable(m.ret_type, ctx_name, seen)) return false;
        for (uint32_t pt : m.param_types) {
          if (!check_type_exportable(pt, ctx_name, seen)) return false;
        }
      }
      return true;
    }
    if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
      for (const auto &f : t.fields) {
        if (!check_type_exportable(f.type_id, ctx_name, seen)) return false;
      }
    }
    return true;
  }

  bool verify_export_abis() {
    for (const auto &t : res_.types) {
      if (!t.export_block.empty() && t.kind == sem_type_kind::class_t) {
        if (t.abi_profile == "native") {
          fail({}, "cannot export class '" + t.name + "' with abi(native)");
          return false;
        }
      }
    }
    for (const auto &sf : res_.functions) {
      if (sf.export_block.empty() || sf.is_test) continue;
      if (sf.export_abi == "native") {
        fail({}, "export block '" + sf.export_block + "' cannot use abi(native)");
        return false;
      }
      std::set<uint32_t> seen;
      if (!check_type_exportable(sf.ret_type_id, sf.source_name, seen)) return false;
      for (const auto &p : sf.params) {
        if (!check_type_exportable(p.type_id, sf.source_name, seen)) return false;
      }
    }
    return true;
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

    std::set<std::string> ancestors;
    ancestors.insert(name);
    for (const auto &ptp : ast->parents) {
      std::string p = resolve_iface_type_name(ptp.get(), nullptr, nullptr);
      if (!ok()) return false;
      if (!flat_ifaces_.count(p)) {
        if (!flatten_interface(p, visiting)) return false;
      }
      ancestors.insert(p);
      if (iface_ancestors_.count(p)) {
        ancestors.insert(iface_ancestors_[p].begin(), iface_ancestors_[p].end());
      }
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
      if (!add_field_checked({f.name, ftid, 0, f.is_mut, false, f.default_expr.get()}, f.loc)) return false;
    }

    for (const auto &m : ast->methods) {
      flat_iface::method_sig ms;
      ms.name = m.name;
      if (m.has_body) ms.default_body = &m;
      for (const auto &p : m.params) {
        if (p.is_this) {
          ms.receiver_mut = p.is_mut;
        } else {
          uint32_t pt = resolve_type(p.type.get(), "");
          if (!ok()) return false;
          ms.param_types.push_back(pt);
          ms.param_is_mut.push_back(p.is_mut);
          ms.param_is_copy.push_back(p.is_copy);
          ms.param_is_move.push_back(p.is_move);
        }
      }
      ms.ret_type = resolve_type(m.ret_type.get(), "");
      ms.is_pure = m.is_pure;
      ms.is_unsafe = m.is_unsafe;
      if (!ok()) return false;
      if (!add_method_checked(ms, m.loc)) return false;
    }

    visiting.erase(name);
    flat_ifaces_[name] = std::move(fi);
    iface_ancestors_[name] = std::move(ancestors);
    register_sem_iface(name, flat_ifaces_[name], ast->export_block,
                       ast->export_block.empty() ? "" : name);
    return true;
  }

  static bool is_numeric_iface_name(const std::string &n) {
    return n == "number" || n == "integral" || n == "signed" || n == "unsigned" || n == "float";
  }

  bool register_module_consts() {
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

  bool is_iface_constraint_type(const type_expr *te) const {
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

  bool has_infer_pattern(const type_expr *te) const {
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

  bool match_type_pattern(const type_expr *pat, uint32_t actual_tid,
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
        ct_consts[le->text] = {ctid, val, 0.0, val != 0};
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
              ct_consts[aa.expr_val->text] = {ctid, val, 0.0, val != 0};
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

  bool is_template_fn(const fn_decl &f) const {
    for (const auto &p : f.params) {
      if (p.is_type_param || p.is_const || p.is_vaargs || p.is_vatypes) return true;
      if (is_iface_constraint_type(p.type.get())) return true;
      if (has_infer_pattern(p.type.get())) return true;
    }
    return false;
  }

  bool register_special_class_op(const fn_decl &f, sem_fn &sf, const std::string &owner_class) {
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

  bool register_method_with_ct(const fn_decl &f, const std::string &owner_class,
                               const std::unordered_map<std::string, uint32_t> &ct_types,
                               const std::unordered_map<std::string, ct_const_val> &ct_consts) {
    sem_fn sf;
    sf.owner_class = owner_class;
    sf.source_name = owner_class + "::" + f.name;
    sf.elf_symbol = make_fn_elf_sym(ast_.module_name, "", "", owner_class, f.name);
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

  bool register_function(const fn_decl &f, const std::string &owner_class) {
    if (f.is_const_fn) {
      return true; // Evaluated at compile time; never emitted as a runtime symbol
    }
    if (owner_class.empty() && is_template_fn(f)) {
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

  bool verify_class_implements_by_name(const std::string &cname,
                                       const std::string &iface_name,
                                       source_loc loc) {
    auto it = flat_ifaces_.find(iface_name);
    if (it == flat_ifaces_.end()) {
      fail(loc, "unknown interface: " + iface_name);
      return false;
    }
    uint32_t ctid = named_types_.at(cname);
    auto &ct = res_.types[ctid];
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
        fail(loc, "class '" + cname + "' missing required field '" + req_f.name +
                  "' from interface '" + iface_name + "'");
        return false;
      }
    }

    for (const auto &req_m : fi.methods) {
      size_t midx = 0;
      std::string key = cname + "::" + req_m.name;
      if (!lookup_class_method(ctid, req_m.name, midx, key)) {
        if (req_m.default_body != nullptr) {
          if (!register_function(*req_m.default_body, cname)) return false;
          lookup_class_method(ctid, req_m.name, midx, key);
        } else {
          fail(loc, "class '" + cname + "' missing required method '" + req_m.name +
                    "' from interface '" + iface_name + "'");
          return false;
        }
      }
      const auto &sm = res_.functions[midx];
      std::vector<uint32_t> non_this_params;
      for (const auto &p : sm.params) {
        if (!p.is_this) non_this_params.push_back(p.type_id);
      }
      if (non_this_params != req_m.param_types || sm.ret_type_id != req_m.ret_type ||
          (req_m.is_pure && !sm.is_pure) || (sm.is_unsafe && !req_m.is_unsafe)) {
        fail(loc, "method '" + key + "' signature/purity/safety does not match interface '" + iface_name + "'");
        return false;
      }
    }

    ct.implemented_ifaces.insert(iface_name);
    if (iface_ancestors_.count(iface_name)) {
      ct.implemented_ifaces.insert(iface_ancestors_[iface_name].begin(),
                                   iface_ancestors_[iface_name].end());
    }
    return true;
  }

  bool type_satisfies_constraint(uint32_t tid, const type_expr *constraint,
                                 const std::unordered_map<std::string, uint32_t> *ct_types,
                                 const std::unordered_map<std::string, ct_const_val> *ct_consts) {
    if (!constraint) return false;
    if (constraint->kind == type_expr_kind::any_t) return true;
    if (constraint->kind == type_expr_kind::named) {
      auto uit = using_map_.find(constraint->name);
      if (uit != using_map_.end() && uit->second &&
          (uit->second->kind == type_expr_kind::fn_any_t ||
           uit->second->kind == type_expr_kind::fn_iface_t)) {
        return type_satisfies_constraint(tid, uit->second, ct_types, ct_consts);
      }
    }
    if (constraint->kind == type_expr_kind::fn_any_t) {
      const auto &t = res_.types[tid];
      if (t.kind == sem_type_kind::class_t) {
        auto mit = methods_.find(t.name + "::operator()");
        if (mit == methods_.end()) return false;
        if (constraint->is_pure && !res_.functions[mit->second].is_pure) return false;
        return true;
      }
      if (t.kind == sem_type_kind::runtime_iface_t) {
        const auto &ifc = res_.ifaces[t.runtime_iface_idx];
        for (const auto &m : ifc.methods) {
          if (m.name == "operator()") {
            if (constraint->is_pure && !m.is_pure) return false;
            return true;
          }
        }
      }
      return false;
    }
    if (constraint->kind == type_expr_kind::fn_iface_t) {
      std::vector<uint32_t> req_params;
      for (const auto &a : constraint->args) {
        uint32_t pt = resolve_type(a.get(), cur_owner_class_, nullptr, 0, nullptr, nullptr, ct_types, ct_consts);
        if (!ok()) return false;
        req_params.push_back(pt);
      }
      uint32_t req_ret = constraint->fn_ret_type
                             ? resolve_type(constraint->fn_ret_type.get(), cur_owner_class_, nullptr, 0, nullptr, nullptr, ct_types, ct_consts)
                             : tid_unit_;
      if (!ok()) return false;

      const auto &t = res_.types[tid];
      if (t.kind == sem_type_kind::class_t) {
        auto mit = methods_.find(t.name + "::operator()");
        if (mit == methods_.end()) return false;
        const auto &sm = res_.functions[mit->second];
        if (constraint->is_pure && !sm.is_pure) return false;
        if (sm.ret_type_id != req_ret) return false;
        if (sm.params.size() != req_params.size() + 1) return false;
        for (size_t i = 0; i < req_params.size(); ++i) {
          if (sm.params[i + 1].type_id != req_params[i]) return false;
          bool rmut = (i < constraint->fn_param_is_mut.size()) && constraint->fn_param_is_mut[i];
          if (sm.params[i + 1].is_mut != rmut) return false;
        }
        return true;
      }
      if (t.kind == sem_type_kind::runtime_iface_t) {
        const auto &ifc = res_.ifaces[t.runtime_iface_idx];
        for (const auto &m : ifc.methods) {
          if (m.name != "operator()") continue;
          if (constraint->is_pure && !m.is_pure) return false;
          if (m.ret_type != req_ret || m.param_types != req_params) return false;
          for (size_t i = 0; i < req_params.size(); ++i) {
            bool rmut = (i < constraint->fn_param_is_mut.size()) && constraint->fn_param_is_mut[i];
            bool mmut = (i < m.param_is_mut.size()) && m.param_is_mut[i];
            if (mmut != rmut) return false;
          }
          return true;
        }
      }
      return false;
    }
    if (constraint->kind == type_expr_kind::named && is_numeric_iface_name(constraint->name)) {
      sem_type_kind k = res_.types[tid].kind;
      if (constraint->name == "number")   return is_numeric_type(k);
      if (constraint->name == "integral") return is_int_type(k);
      if (constraint->name == "signed")   return is_signed_int(k);
      if (constraint->name == "unsigned") return is_unsigned_int(k);
      if (constraint->name == "float")    return is_float_type(k);
    }
    if (constraint->kind == type_expr_kind::named &&
        (flat_ifaces_.count(constraint->name) || iface_ast_.count(constraint->name))) {
      return res_.types[tid].implemented_ifaces.count(constraint->name) > 0;
    }
    if (constraint->kind == type_expr_kind::applied && iface_templates_.count(constraint->name)) {
      std::string iname = instantiate_template_iface(constraint, ct_types, ct_consts);
      if (!ok()) return false;
      return res_.types[tid].implemented_ifaces.count(iname) > 0;
    }
    return false;
  }

  expr_info check_expr_no_move(const expr *e) {
    auto saved_scopes = scopes_;
    expr_info ei = check_expr(e, UINT32_MAX);
    scopes_ = std::move(saved_scopes);
    return ei;
  }

  // ---- Unified Compile-Time Reflection (`meta X`) & `const fn` Evaluator ----

  std::vector<size_t> collect_class_methods(uint32_t tid) const {
    std::vector<size_t> out;
    if (res_.types[tid].kind != sem_type_kind::class_t) return out;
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

  std::vector<sem_param> collect_non_this_params(size_t fn_idx) const {
    std::vector<sem_param> out;
    if (fn_idx >= res_.functions.size()) return out;
    for (const auto &p : res_.functions[fn_idx].params) {
      if (!p.is_this) out.push_back(p);
    }
    return out;
  }

  bool eval_meta_expr(const expr *e, ct_meta_val &out) {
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

  bool resolve_meta_type_expr(const expr *e, uint32_t &out_tid) {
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

  bool eval_meta_value_prop(const ct_meta_val &mv, const std::string &prop, source_loc loc, expr_info &ei) {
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

  bool eval_outer_const_arg(const expr *e, const std::unordered_map<std::string, ct_const_val> *ct_consts,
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

  struct ct_env {
    std::vector<std::unordered_map<std::string, ct_eval_val>> frames;
    int steps = 0;
    int depth = 0;
    bool did_return = false;
    bool did_break = false;
    bool did_continue = false;
    ct_eval_val ret_val{};

    ct_eval_val *find(const std::string &name) {
      for (size_t i = frames.size(); i > 0; --i) {
        auto it = frames[i - 1].find(name);
        if (it != frames[i - 1].end()) return &it->second;
      }
      return nullptr;
    }
  };

  static uint32_t ct_int_bit_width(sem_type_kind k) {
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

  static int64_t wrap_ct_int(uint64_t u, sem_type_kind k) {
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

  bool eval_ct_expr(const expr *e, ct_env &env, ct_eval_val &out) {
    if (!e) return false;
    if (++env.steps > 100000) {
      fail(e->loc, "const fn evaluation exceeded step limit");
      return false;
    }
    switch (e->kind) {
      case expr_kind::int_lit:
        out = {ct_eval_val::kind_t::int_v, tid_i32_, false, static_cast<int64_t>(e->int_val), 0.0, ""};
        return true;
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
          if (lv.kind == ct_eval_val::kind_t::int_v) { lv.ival = -lv.ival; out = lv; return true; }
          if (lv.kind == ct_eval_val::kind_t::float_v) { lv.fval = -lv.fval; out = lv; return true; }
        } else if (e->op == token_kind::bang && lv.kind == ct_eval_val::kind_t::bool_v) {
          lv.bval = !lv.bval; out = lv; return true;
        } else if (e->op == token_kind::tilde && lv.kind == ct_eval_val::kind_t::int_v) {
          lv.ival = ~lv.ival; out = lv; return true;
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
          sem_type_kind lk = res_.types[lv.type_id].kind;
          if (lk == sem_type_kind::enum_t || lk == sem_type_kind::flags_t) {
            lk = res_.types[res_.types[lv.type_id].underlying_tid].kind;
          }
          uint32_t bw = ct_int_bit_width(lk);
          bool is_u = is_unsigned_int(lk) || is_char_type(lk);
          int64_t a = lv.ival, b = rv.ival;
          uint64_t ua = static_cast<uint64_t>(a);
          uint64_t ub = static_cast<uint64_t>(b);
          if (bw < 64u) {
            uint64_t mask = (1ULL << bw) - 1ULL;
            if (is_u) { ua &= mask; ub &= mask; }
          }
          switch (e->op) {
            case token_kind::plus:
              out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua + ub, lk), 0.0, ""};
              return true;
            case token_kind::minus:
              out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua - ub, lk), 0.0, ""};
              return true;
            case token_kind::star:
              out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua * ub, lk), 0.0, ""};
              return true;
            case token_kind::slash:
              if (b == 0) { fail(e->loc, "division by zero in const fn"); return false; }
              if (!is_u) {
                int64_t min_v = (bw >= 64u) ? INT64_MIN : -(1LL << (bw - 1u));
                if (a == min_v && b == -1) {
                  fail(e->loc, "signed division overflow in const fn");
                  return false;
                }
                out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(static_cast<uint64_t>(a / b), lk), 0.0, ""};
              } else {
                out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua / ub, lk), 0.0, ""};
              }
              return true;
            case token_kind::percent:
              if (b == 0) { fail(e->loc, "modulo by zero in const fn"); return false; }
              if (!is_u) {
                int64_t min_v = (bw >= 64u) ? INT64_MIN : -(1LL << (bw - 1u));
                if (a == min_v && b == -1) {
                  fail(e->loc, "signed remainder overflow in const fn");
                  return false;
                }
                out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(static_cast<uint64_t>(a % b), lk), 0.0, ""};
              } else {
                out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua % ub, lk), 0.0, ""};
              }
              return true;
            case token_kind::amp:
              out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua & ub, lk), 0.0, ""};
              return true;
            case token_kind::pipe:
              out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua | ub, lk), 0.0, ""};
              return true;
            case token_kind::caret:
              out = {ct_eval_val::kind_t::int_v, lv.type_id, false, wrap_ct_int(ua ^ ub, lk), 0.0, ""};
              return true;
            case token_kind::shl:
              if (b < 0 || static_cast<uint64_t>(b) >= bw) {
                fail(e->loc, "shift count out of range in const fn");
                return false;
              }
              out = {ct_eval_val::kind_t::int_v, lv.type_id, false,
                     wrap_ct_int(static_cast<uint64_t>(b) >= 64u ? 0ULL : (ua << static_cast<uint32_t>(b)), lk), 0.0, ""};
              return true;
            case token_kind::shr:
              if (b < 0 || static_cast<uint64_t>(b) >= bw) {
                fail(e->loc, "shift count out of range in const fn");
                return false;
              }
              if (is_u) {
                out = {ct_eval_val::kind_t::int_v, lv.type_id, false,
                       wrap_ct_int(static_cast<uint64_t>(b) >= 64u ? 0ULL : (ua >> static_cast<uint32_t>(b)), lk), 0.0, ""};
              } else {
                out = {ct_eval_val::kind_t::int_v, lv.type_id, false,
                       wrap_ct_int(static_cast<uint64_t>(a >> static_cast<uint32_t>(b)), lk), 0.0, ""};
              }
              return true;
            case token_kind::eq_eq:   out = {ct_eval_val::kind_t::bool_v, tid_bool_, is_u ? (ua == ub) : (a == b), 0, 0.0, ""}; return true;
            case token_kind::bang_eq: out = {ct_eval_val::kind_t::bool_v, tid_bool_, is_u ? (ua != ub) : (a != b), 0, 0.0, ""}; return true;
            case token_kind::lt:      out = {ct_eval_val::kind_t::bool_v, tid_bool_, is_u ? (ua < ub) : (a < b), 0, 0.0, ""}; return true;
            case token_kind::lt_eq:   out = {ct_eval_val::kind_t::bool_v, tid_bool_, is_u ? (ua <= ub) : (a <= b), 0, 0.0, ""}; return true;
            case token_kind::gt:      out = {ct_eval_val::kind_t::bool_v, tid_bool_, is_u ? (ua > ub) : (a > b), 0, 0.0, ""}; return true;
            case token_kind::gt_eq:   out = {ct_eval_val::kind_t::bool_v, tid_bool_, is_u ? (ua >= ub) : (a >= b), 0, 0.0, ""}; return true;
            default: break;
          }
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
        if (cn == "ta::sizeof" || cn == "ta::alignof") {
          if (e->elems.size() != 1) { fail(e->loc, cn + " expects 1 arg"); return false; }
          ct_eval_val av;
          if (!eval_ct_expr(e->elems[0].get(), env, av)) return false;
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

  bool eval_ct_block(const std::vector<stmt_ptr> &stmts, ct_env &env) {
    env.frames.emplace_back();
    for (const auto &s : stmts) {
      if (!eval_ct_stmt(s.get(), env)) { env.frames.pop_back(); return false; }
      if (env.did_return || env.did_break || env.did_continue) break;
    }
    env.frames.pop_back();
    return true;
  }

  bool eval_ct_stmt(const stmt *s, ct_env &env) {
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
          if (v.kind == ct_eval_val::kind_t::int_v && (is_int_type(res_.types[dt].kind) || is_char_type(res_.types[dt].kind))) v.type_id = dt;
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
        if (s->assign_op == token_kind::eq) { *dst = rv; return true; }
        if (dst->kind == ct_eval_val::kind_t::int_v && rv.kind == ct_eval_val::kind_t::int_v) {
          if (s->assign_op == token_kind::plus_eq) dst->ival += rv.ival;
          else if (s->assign_op == token_kind::minus_eq) dst->ival -= rv.ival;
          else if (s->assign_op == token_kind::star_eq) dst->ival *= rv.ival;
          else if (s->assign_op == token_kind::pipe_eq) dst->ival |= rv.ival;
          else if (s->assign_op == token_kind::amp_eq) dst->ival &= rv.ival;
          else if (s->assign_op == token_kind::caret_eq) dst->ival ^= rv.ival;
          return true;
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

  bool eval_const_fn(const fn_decl &fn, const std::vector<ct_eval_val> &args,
                     source_loc call_loc, ct_eval_val &out_val, int depth) {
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
          av.type_id = pt;
        } else if (av.kind == ct_eval_val::kind_t::float_v && is_float_type(res_.types[pt].kind)) {
          av.type_id = pt;
        } else if (av.type_id != pt) {
          fail(call_loc, "argument type mismatch for parameter '" + p.name + "' of const fn '" + fn.name + "'");
          return false;
        }
      }
      env.frames.back()[p.name] = std::move(av);
    }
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
      env.ret_val.type_id = ret_tid;
    } else if (env.ret_val.kind == ct_eval_val::kind_t::float_v && is_float_type(res_.types[ret_tid].kind)) {
      env.ret_val.type_id = ret_tid;
    } else if (env.ret_val.type_id != ret_tid) {
      fail(call_loc, "const fn '" + fn.name + "' return type mismatch");
      return false;
    }
    out_val = std::move(env.ret_val);
    return true;
  }

  bool is_type_expr_arg(const expr *ae) {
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

  uint32_t resolve_expr_as_type(const expr *ae) {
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

  struct expanded_call_arg {
    bool is_spread = false;
    uint32_t elem_idx = 0;
    uint32_t spread_field = 0;
    uint32_t spread_tid = 0;
    const expr *ast_expr = nullptr;
  };

  bool expand_call_args(const expr *call_e, std::vector<expanded_call_arg> &out, bool &used_spread) {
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

  expr_info check_default_arg_expr(const expr *def_e, uint32_t expected_tid) {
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
  bool instantiate_and_check_template_call(const fn_decl &tmpl, const std::string &cname,
                                           const expr *call_expr, uint32_t expected_tid,
                                           expr_info &out_ei) {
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
                           : resolve_type(p.default_type.get(), "", &param_types, 0, nullptr, nullptr,
                                          &ct_types, &ct_consts);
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
          c_exp = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
          if (!ok()) return false;
        }
        const expr *ce = has_arg ? eargs[arg_start[i]].ast_expr : p.default_expr.get();
        expr_info ai = has_arg ? check_expr(ce, c_exp) : check_default_arg_expr(ce, c_exp);
        if (!ok()) return false;
        if (c_exp != UINT32_MAX && ai.type_id != c_exp) {
          fail(ce->loc, "const parameter '" + p.name + "' type mismatch");
          return false;
        }
        if (!ai.is_const_int && !ai.is_const_float && !ai.is_const_bool) {
          fail(ce->loc, "argument for 'const' parameter '" + p.name + "' must be a compile-time constant");
          return false;
        }
        ct_consts[p.name] = {ai.type_id, ai.const_int, ai.const_float, ai.const_bool};
        arg_checked[i] = true;
        if (ai.is_const_int) key += "C" + std::to_string(ai.type_id) + "_" + std::to_string(ai.const_int) + ",";
        else if (ai.is_const_bool) key += "B" + std::to_string(ai.const_bool ? 1 : 0) + ",";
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
        if (!match_type_pattern(p.type.get(), act_tid, ct_types, ct_consts, ea.ast_expr->loc)) {
          if (ok()) {
            fail(ea.ast_expr->loc, "argument of type '" + res_.types[act_tid].name +
                                   "' does not match pattern for parameter '" + p.name + "'");
          }
          return false;
        }
        uint32_t pt = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) return false;
        if (!ea.is_spread) {
          if (p.is_mut && !p.is_copy && !check_lvalue_mutable(ea.ast_expr)) return false;
          sem_param tmp_p{p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()};
          if (!param_passed_by_ptr(tmp_p, res_.types[pt], false)) {
            if (!prepare_assignment_coercion(ea.ast_expr, act_tid, pt)) return false;
          }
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
          expr_info ai = has_arg ? check_expr(ae, hint) : check_default_arg_expr(ae, hint);
          if (!ok()) return false;
          act_tid = ai.type_id;
          if (has_arg && p.is_mut && !p.is_copy && !check_lvalue_mutable(ae)) return false;
          if (has_arg && p.is_move && !check_value_consumed(ae, ai.type_id)) return false;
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
          fixed_pt = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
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

      uint32_t pt = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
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
        expr_info ai = has_arg ? check_expr(ae, pt) : check_default_arg_expr(ae, pt);
        if (!ok()) return false;
        if (!types_assignable(ai.type_id, pt)) {
          fail(ae->loc,
               "argument type mismatch for parameter '" + p.name + "' calling '" + cname +
               "': expected " + res_.types[pt].name + ", got " + res_.types[ai.type_id].name);
          return false;
        }
        if (has_arg && p.is_mut && !p.is_copy && !check_lvalue_mutable(ae)) return false;
        sem_param tmp_p{p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()};
        if (has_arg && !param_passed_by_ptr(tmp_p, res_.types[pt], false)) {
          if (!prepare_assignment_coercion(ae, ai.type_id, pt)) return false;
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
        sem_param tmp_p{p.name, pt, p.is_mut, p.is_copy, p.is_move, p.is_this, p.default_expr.get()};
        bool by_ptr = param_passed_by_ptr(tmp_p, res_.types[pt], false);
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

    uint32_t ret_tid = resolve_type(tmpl.ret_type.get(), "", &param_types, 0, nullptr, nullptr,
                                    &ct_types, &ct_consts);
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
      sf.body = &tmpl.body;
      sf.ct_types = std::move(ct_types);
      sf.ct_consts = std::move(ct_consts);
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

  struct overload_arg_rank {
    int tier = 0; // 6=default lit exact, 5=exact concrete/type/const, 4=nominal iface, 3=coercion, 2=numeric iface, 1=any/fn, 0=variadic
    std::string iface_name;
    int sub_tier = 0; // within tier 2: signed/unsigned/float(2) > integral(1) > number(0); within tier 1: fn(1) > any(0)
  };

  struct overload_candidate {
    bool is_template = false;
    size_t concrete_idx = 0;
    const fn_decl *tmpl = nullptr;
    std::vector<overload_arg_rank> arg_ranks;
  };

  bool overload_arg_better(const overload_arg_rank &a, const overload_arg_rank &b) const {
    if (a.tier != b.tier) return a.tier > b.tier;
    if (a.sub_tier != b.sub_tier) return a.sub_tier > b.sub_tier;
    if (a.tier == 4 && !a.iface_name.empty() && !b.iface_name.empty() && a.iface_name != b.iface_name) {
      auto it = iface_ancestors_.find(a.iface_name);
      if (it != iface_ancestors_.end() && it->second.count(b.iface_name) > 0) return true;
    }
    return false;
  }

  bool overload_candidate_better(const overload_candidate &a, const overload_candidate &b) const {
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

  int concrete_arg_tier(const expr *ae, uint32_t actual_tid, uint32_t param_tid) const {
    if (actual_tid == param_tid) {
      if (ae->kind == expr_kind::int_lit && param_tid == tid_i32_) return 6;
      if (ae->kind == expr_kind::float_lit && param_tid == tid_f64_) return 6;
      return 5;
    }
    return 3; // implicit coercion (e.g. class -> runtime I, T -> variant(T, ...))
  }

  bool probe_concrete_overload(size_t fn_idx, const expr *call_expr, overload_candidate &out_cand) {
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
        if (sf.params[i].is_mut && !sf.params[i].is_copy && !check_lvalue_mutable(ae)) { viable = false; break; }
        cand.arg_ranks[i] = {concrete_arg_tier(ae, ai.type_id, pt), ""};
      }
    }
    res_.error = std::move(saved_err);
    scopes_ = std::move(saved_scopes);
    if (!viable) return false;
    out_cand = std::move(cand);
    return true;
  }

  bool probe_template_overload(const fn_decl &tmpl, const expr *call_expr,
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
            (!ai.is_const_int && !ai.is_const_float && !ai.is_const_bool)) {
          viable = false;
          break;
        }
        ct_consts[p.name] = {ai.type_id, ai.const_int, ai.const_float, ai.const_bool};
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
        if (!eargs[arg_start[i]].is_spread && p.is_mut && !p.is_copy &&
            !check_lvalue_mutable(eargs[arg_start[i]].ast_expr)) {
          viable = false;
          break;
        }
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
          if (has_arg && p.is_mut && !p.is_copy && !check_lvalue_mutable(ae)) { viable = false; break; }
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
        if (has_arg && p.is_mut && !p.is_copy && !check_lvalue_mutable(ae)) { viable = false; break; }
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

  expr_info check_concrete_fn_call(size_t fn_idx, const std::string &cname, const expr *e) {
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
    std::vector<call_borrow_access> acc;
    for (size_t i = 0; i < sf.params.size(); ++i) {
      uint32_t pt = sf.params[i].type_id;
      bool pmut = sf.params[i].is_mut && !sf.params[i].is_copy;
      bool want_ref_mut = (res_.types[pt].kind == sem_type_kind::ref_t && res_.types[pt].is_mut_ref);
      bool by_ptr = param_passed_by_ptr(sf.params[i], res_.types[pt], sf.is_copy,
                                        sf.export_abi == "C");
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
          if ((pmut || want_ref_mut) && !check_lvalue_mutable(ea.ast_expr)) return ei;
          call_srcs.push_back({call_arg_source::kind_t::spread_field, ea.elem_idx, ea.spread_field,
                               ea.spread_tid, nullptr, by_ptr});
          ei.runtime_arg_indices.push_back(ea.elem_idx);
          ei.runtime_arg_is_mut.push_back(by_ptr);
        } else {
          bool prev_mlc = in_mut_lvalue_ctx_;
          if (pmut || want_ref_mut) in_mut_lvalue_ctx_ = true;
          expr_info ai = check_expr(ea.ast_expr, pt);
          in_mut_lvalue_ctx_ = prev_mlc;
          if (!ok()) return ei;
          if (!types_assignable(ai.type_id, pt)) {
            fail(ea.ast_expr->loc, "argument " + std::to_string(i) + " type mismatch calling '" +
                                   cname + "': expected " + res_.types[pt].name +
                                   ", got " + res_.types[ai.type_id].name);
            return ei;
          }
          if (pmut && !check_lvalue_mutable(ea.ast_expr)) return ei;
          if (!by_ptr) {
            if (!prepare_assignment_coercion(ea.ast_expr, ai.type_id, pt)) return ei;
          }
          bool is_b = pmut || want_ref_mut || by_ptr ||
                      res_.types[pt].kind == sem_type_kind::ref_t ||
                      (res_.types[pt].kind == sem_type_kind::runtime_iface_t &&
                       (res_.types[pt].runtime_own == TA_OWN_BORROW ||
                        res_.types[pt].runtime_own == TA_OWN_MUT_BORROW));
          if (is_b) {
            bool is_m = pmut || want_ref_mut ||
                        (res_.types[pt].kind == sem_type_kind::runtime_iface_t &&
                         res_.types[pt].runtime_own == TA_OWN_MUT_BORROW);
            std::string rvar, rfld;
            if (extract_direct_lvalue_path(ea.ast_expr, rvar, rfld)) {
              if (!check_borrow_conflict(ea.ast_expr->loc, rvar, rfld, is_m)) return ei;
              acc.push_back({rvar, rfld, is_m});
            }
          }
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
    if (!check_call_aliasing(e->loc, acc)) return ei;
    if (used_spread || used_default) {
      ei.call_args = std::move(call_srcs);
    }
    ei.type_id = sf.ret_type_id;
    ei.resolved_symbol = sf.elf_symbol;
    return record_expr(e, ei);
  }

  // ---- Ownership, drop_effect & allocator service helpers ----

  bool resolve_allocator_service(source_loc loc) {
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

  bool is_fn_symbol_pure(const std::string &sym) const {
    if (sym.empty()) return true;
    for (const auto &f : res_.functions) {
      if (f.elf_symbol == sym) return f.is_pure;
    }
    return false;
  }

  bool check_pure_drop_allowed(uint32_t tid, source_loc loc) {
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

  bool check_fn_allows_drop_error(uint32_t tid, source_loc loc) {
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

  void mark_var_moved(const std::string &name) {
    for (size_t si = scopes_.size(); si > 0; --si) {
      auto fit = scopes_[si - 1].find(name);
      if (fit != scopes_[si - 1].end()) {
        fit->second.is_moved = true;
        if (fit->second.is_narrow_alias && !fit->second.narrow_origin_name.empty()) {
          std::string orig = fit->second.narrow_origin_name;
          for (size_t oj = si - 1; oj > 0; --oj) {
            auto ofit = scopes_[oj - 1].find(orig);
            if (ofit != scopes_[oj - 1].end()) {
              ofit->second.is_moved = true;
              break;
            }
          }
        }
        return;
      }
    }
  }

  bool check_value_consumed(const expr *e, uint32_t tid) {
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

  bool prepare_assignment_coercion(const expr *src_e, uint32_t actual_tid, uint32_t expected_tid) {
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

  using moved_snapshot = std::vector<std::unordered_map<std::string, bool>>;

  moved_snapshot capture_moved() const {
    moved_snapshot snap;
    snap.reserve(scopes_.size());
    for (const auto &sc : scopes_) {
      std::unordered_map<std::string, bool> m;
      for (const auto &[k, v] : sc) m[k] = v.is_moved;
      snap.push_back(std::move(m));
    }
    return snap;
  }

  void restore_moved(const moved_snapshot &snap) {
    for (size_t i = 0; i < snap.size() && i < scopes_.size(); ++i) {
      for (const auto &[k, mv] : snap[i]) {
        auto it = scopes_[i].find(k);
        if (it != scopes_[i].end()) it->second.is_moved = mv;
      }
    }
  }

  void merge_moved_or(const moved_snapshot &a, const moved_snapshot &b) {
    for (size_t i = 0; i < scopes_.size(); ++i) {
      for (auto &[k, vb] : scopes_[i]) {
        bool ma = (i < a.size() && a[i].count(k)) ? a[i].at(k) : false;
        bool mb = (i < b.size() && b[i].count(k)) ? b[i].at(k) : false;
        vb.is_moved = ma || mb;
      }
    }
  }

  static bool block_always_exits(const std::vector<stmt_ptr> &stmts) {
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

  // ---- Body type checking & constant folding ----

  var_binding *lookup_var(const std::string &name) {
    for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
      auto fit = it->find(name);
      if (fit != it->end()) return &fit->second;
    }
    return nullptr;
  }

  bool check_class_field_defaults(uint32_t tid) {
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
  int match_custom_ctor(const sem_type &ct, const std::vector<expr_ptr> &elems,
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

  bool check_class_construct(const expr *e, uint32_t class_tid, bool allow_custom_ctor, expr_info &ei) {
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

  void collect_free_idents_expr(const expr *e,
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

  void collect_free_idents_stmts(const std::vector<stmt_ptr> &stmts,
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

  bool has_this_field(const std::string &name) const {
    if (cur_owner_class_.empty()) return false;
    auto it = named_types_.find(cur_owner_class_);
    if (it == named_types_.end()) return false;
    for (const auto &f : res_.types[it->second].fields) {
      if (f.name == name) return true;
    }
    return false;
  }

  bool synthesize_lambda_or_local_fn(const fn_decl &lf,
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
          fail(cloc, "cannot capture moved variable '" + vname + "'");
          return false;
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
          vb->is_moved = true;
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

    // Save enclosing function checking state and type-check the lambda body immediately
    auto saved_fn_sym     = cur_fn_sym_;
    auto saved_fn_sname   = cur_fn_source_name_;
    auto saved_owner      = cur_owner_class_;
    auto saved_pure       = cur_fn_is_pure_;
    auto saved_ret        = cur_ret_type_;
    auto saved_test       = cur_is_test_;
    auto saved_in_ctor    = cur_in_ctor_;
    auto saved_is_cm      = cur_is_copy_or_move_;
    auto saved_ctor_tid   = cur_ctor_class_tid_;
    auto saved_ctor_init  = cur_ctor_inited_;
    auto saved_ct_types   = cur_ct_types_;
    auto saved_ct_consts  = cur_ct_consts_;
    auto saved_fn_params  = cur_fn_params_;
    auto saved_scopes     = scopes_;
    auto saved_loop_depth = loop_depth_;
    auto saved_unsafe     = unsafe_depth_;
    auto saved_defer      = defer_depth_;
    auto saved_rem_stmts  = std::move(remaining_stmts_stack_);
    auto saved_defers     = std::move(active_defers_);
    auto saved_with_alloc = with_alloc_stack_;
    auto saved_ct_metas   = cur_ct_metas_;
    auto saved_expr_meta  = expr_meta_;

    loop_depth_ = 0;
    defer_depth_ = 0;
    remaining_stmts_stack_.clear();
    active_defers_.clear();
    bool body_ok = check_function_body(op_idx);

    cur_fn_sym_         = std::move(saved_fn_sym);
    cur_fn_source_name_ = std::move(saved_fn_sname);
    cur_owner_class_    = std::move(saved_owner);
    cur_fn_is_pure_     = saved_pure;
    cur_ret_type_       = saved_ret;
    cur_is_test_        = saved_test;
    cur_in_ctor_        = saved_in_ctor;
    cur_is_copy_or_move_= saved_is_cm;
    cur_ctor_class_tid_ = saved_ctor_tid;
    cur_ctor_inited_    = std::move(saved_ctor_init);
    cur_ct_types_       = std::move(saved_ct_types);
    cur_ct_consts_      = std::move(saved_ct_consts);
    cur_fn_params_      = std::move(saved_fn_params);
    scopes_             = std::move(saved_scopes);
    loop_depth_         = saved_loop_depth;
    unsafe_depth_       = saved_unsafe;
    defer_depth_        = saved_defer;
    remaining_stmts_stack_ = std::move(saved_rem_stmts);
    active_defers_      = std::move(saved_defers);
    with_alloc_stack_   = std::move(saved_with_alloc);
    cur_ct_metas_       = std::move(saved_ct_metas);
    expr_meta_          = std::move(saved_expr_meta);

    if (!body_ok) return false;
    out_class_tid = ctid;
    out_is_mut = recv_mut;
    return true;
  }

  expr_info check_callable_invoke(const expr *e, const expr *callee_e) {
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
          auto bs = extract_expr_borrows(e->elems[i].get(), arg_mut, true);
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

  bool check_function_body(size_t fn_idx) {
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
    scopes_.emplace_back();
    active_defers_.clear();
    if (body) {
      remaining_stmts_stack_.push_back({body, 0, false, 0, nullptr});
      for (size_t si = 0; si < body->size(); ++si) {
        remaining_stmts_stack_.back().next_idx = si + 1;
        if (!check_stmt((*body)[si].get())) {
          remaining_stmts_stack_.pop_back();
          active_defers_.clear();
          scopes_.pop_back();
          return false;
        }
      }
      remaining_stmts_stack_.pop_back();
    }
    active_defers_.clear();
    scopes_.pop_back();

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

  bool check_stmt_list(const std::vector<stmt_ptr> &stmts, bool is_loop = false,
                       const expr *loop_cond = nullptr) {
    uint32_t sdepth = static_cast<uint32_t>(scopes_.size());
    size_t saved_defers = active_defers_.size();
    remaining_stmts_stack_.push_back({&stmts, 0, is_loop, sdepth, loop_cond});
    for (size_t i = 0; i < stmts.size(); ++i) {
      remaining_stmts_stack_.back().next_idx = i + 1;
      if (!check_stmt(stmts[i].get())) {
        remaining_stmts_stack_.pop_back();
        active_defers_.resize(saved_defers);
        return false;
      }
    }
    remaining_stmts_stack_.pop_back();
    active_defers_.resize(saved_defers);
    return true;
  }

  bool check_block(const std::vector<stmt_ptr> &stmts) {
    scopes_.emplace_back();
    bool ok_b = check_stmt_list(stmts, false, nullptr);
    scopes_.pop_back();
    return ok_b;
  }

  bool check_stmt(const stmt *s) {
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
        expr_info ei = check_expr(s->expr1.get(), has_explicit ? expected : UINT32_MAX);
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
          new_borrows = extract_expr_borrows(s->expr1.get(), as_mut, excl);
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
          uint32_t eff_dst = strip_ref(vb->type_id);
          if (!types_assignable(ft, eff_dst)) {
            fail(s->loc, "type mismatch in destructuring assignment to '" + s->names[i] +
                         "': expected " + res_.types[eff_dst].name +
                         ", got " + res_.types[ft].name);
            return false;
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
          auto rhs_borrows = extract_expr_borrows(s->expr2.get(), as_mut, excl);

          if (s->expr1->kind == expr_kind::ident && res_.types[lhs_tid].kind != sem_type_kind::ref_t) {
            uint32_t dst_scope = 0;
            var_binding *dst_vb = lookup_var_with_scope(s->expr1->text, dst_scope);
            if (dst_vb) {
              for (const auto &bo : rhs_borrows) {
                if ((dst_vb->is_param && !bo.is_param) || (!bo.is_param && bo.root_scope > dst_scope)) {
                  fail(s->loc, "borrowed value from '" + bo.root_var +
                               "' does not live long enough for outer variable '" + s->expr1->text + "'");
                  return false;
                }
                if (bo.enforce_exclusivity &&
                    !check_borrow_conflict(s->loc, bo.root_var, bo.field_name, bo.is_mut, s->expr1->text)) {
                  return false;
                }
              }
              dst_vb->borrows = std::move(rhs_borrows);
            }
          } else {
            // Assigning through `ref mut`, struct field (`outer.v = ...`), or array/view element (`arr[0] = ...`)
            auto lhs_origins = extract_expr_borrows(s->expr1.get(), true, false);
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
            if (min_dst_scope != UINT32_MAX) {
              for (const auto &bo : rhs_borrows) {
                if ((dst_is_param && !bo.is_param) || (!bo.is_param && bo.root_scope > min_dst_scope)) {
                  fail(s->loc, "borrowed value from '" + bo.root_var +
                               "' does not live long enough for '" + dst_desc + "'");
                  return false;
                }
                if (bo.enforce_exclusivity &&
                    !check_borrow_conflict(s->loc, bo.root_var, bo.field_name, bo.is_mut, dst_desc)) {
                  return false;
                }
              }
              // Propagate borrows onto the owning outer aggregate if it's a direct local variable
              std::string root_v, root_f;
              if (extract_direct_lvalue_path(s->expr1.get(), root_v, root_f)) {
                if (auto *rvb = lookup_var(root_v)) {
                  rvb->borrows.insert(rvb->borrows.end(), rhs_borrows.begin(), rhs_borrows.end());
                }
              }
            }
          }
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
        expr_info ei = check_expr(s->expr1.get(), cur_ret_type_);
        in_mut_lvalue_ctx_ = prev_mlc;
        if (!ok()) return false;
        if (res_.types[ei.type_id].has_ref_capture) {
          fail(s->loc, "lambda with reference capture '[&...]' cannot escape enclosing function via return");
          return false;
        }
        if (!types_assignable(ei.type_id, cur_ret_type_)) {
          fail(s->loc, "return type mismatch: expected " + res_.types[cur_ret_type_].name +
                       ", got " + res_.types[ei.type_id].name);
          return false;
        }
        if (!prepare_assignment_coercion(s->expr1.get(), ei.type_id, cur_ret_type_)) return false;
        if (res_.types[cur_ret_type_].contains_ref) {
          auto ret_borrows = extract_expr_borrows(s->expr1.get(), false, true);
          for (const auto &bo : ret_borrows) {
            if (!bo.is_param) {
              fail(s->loc, "cannot return reference/borrow to local variable '" + bo.root_var + "'");
              return false;
            }
          }
        }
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
        expr_info si = check_expr(s->expr1.get(), UINT32_MAX);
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
        expr_info ci = check_expr(s->expr1.get(), tid_bool_);
        if (!ok()) return false;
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
        scopes_.emplace_back();
        if (!iter_borrows.empty()) {
          std::string pin_name = "__for_iter_" + std::to_string(for_iter_counter_++);
          var_binding pvb = make_var_binding(tid_unit_, false);
          pvb.is_pinned_borrow = true;
          pvb.borrows = std::move(iter_borrows);
          scopes_.back()[pin_name] = std::move(pvb);
        }
        scopes_.back()[s->name] = make_var_binding(elem_tid, s->is_mut);
        loop_depth_++;
        bool r = check_stmt_list(s->body, true, nullptr);
        loop_depth_--;
        scopes_.pop_back();
        return r;
      }

      case stmt_kind::for_c: {
        scopes_.emplace_back();
        if (s->init_stmt && !check_stmt(s->init_stmt.get())) {
          scopes_.pop_back();
          return false;
        }
        if (s->expr1) {
          expr_info ci = check_expr(s->expr1.get(), tid_bool_);
          if (!ok()) { scopes_.pop_back(); return false; }
          if (strip_ref(ci.type_id) != tid_bool_) {
            fail(s->expr1->loc, "for condition must be explicit 'bool', got " + res_.types[ci.type_id].name);
            scopes_.pop_back();
            return false;
          }
        }
        if (s->step_stmt && !check_stmt(s->step_stmt.get())) {
          scopes_.pop_back();
          return false;
        }
        loop_depth_++;
        bool r = check_stmt_list(s->body, true, nullptr);
        loop_depth_--;
        scopes_.pop_back();
        return r;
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
        defer_depth_++;
        bool r = check_block(s->body);
        defer_depth_--;
        if (r) active_defers_.push_back(s);
        return r;
      }

      case stmt_kind::unsafe_block: {
        if (cur_fn_is_pure_) {
          fail(s->loc, "'unsafe' block is not allowed inside a 'pure fn'");
          return false;
        }
        unsafe_depth_++;
        bool r = check_block(s->body);
        unsafe_depth_--;
        return r;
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
        with_alloc_stack_.push_back({ai.type_id, af.ret_type_id, af.elf_symbol, ff.elf_symbol});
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

  var_binding *lookup_var_with_scope(const std::string &name, uint32_t &out_scope) {
    for (size_t i = scopes_.size(); i > 0; --i) {
      auto it = scopes_[i - 1].find(name);
      if (it != scopes_[i - 1].end()) {
        out_scope = static_cast<uint32_t>(i - 1);
        return &it->second;
      }
    }
    return nullptr;
  }

  static std::string op_method_name(token_kind op, bool is_unary) {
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

  bool is_addressable_lvalue(const expr *e) {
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

  static bool expr_uses_var(const expr *e, const std::string &vname) {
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

  static bool stmt_uses_var(const stmt *s, const std::string &vname) {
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

  bool is_var_used_later(const std::string &vname, uint32_t decl_scope) const {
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

  static bool borrows_overlap(const std::string &v1, const std::string &f1,
                              const std::string &v2, const std::string &f2) {
    if (v1 != v2) return false;
    if (f1.empty() || f2.empty()) return true;
    return f1 == f2;
  }

  bool extract_direct_lvalue_path(const expr *e, std::string &out_root, std::string &out_field) {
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

  std::vector<borrow_origin> extract_expr_borrows(const expr *e, bool as_mut, bool enforce_excl) {
    std::vector<borrow_origin> out;
    if (!e) return out;
    if (e->kind == expr_kind::ident) {
      uint32_t sc = 0;
      var_binding *vb = lookup_var_with_scope(e->text, sc);
      if (!vb) return out;
      if (res_.types[vb->type_id].contains_ref) {
        for (auto bo : vb->borrows) {
          if (!as_mut) bo.is_mut = false;
          if (!enforce_excl) bo.enforce_exclusivity = false;
          out.push_back(std::move(bo));
        }
        return out;
      }
      out.push_back({e->text, "", sc, vb->is_param, as_mut, enforce_excl});
      return out;
    }
    if (e->kind == expr_kind::this_expr) {
      out.push_back({"this", "", 0, true, as_mut, enforce_excl});
      return out;
    }
    if (e->kind == expr_kind::field && e->lhs) {
      if (e->lhs->kind == expr_kind::ident) {
        uint32_t sc = 0;
        var_binding *vb = lookup_var_with_scope(e->lhs->text, sc);
        if (vb) {
          const auto &bt = res_.types[vb->type_id];
          if (bt.kind == sem_type_kind::ref_t) {
            return extract_expr_borrows(e->lhs.get(), as_mut, enforce_excl);
          }
          if (bt.kind == sem_type_kind::class_t || bt.kind == sem_type_kind::tuple_t) {
            out.push_back({e->lhs->text, e->text, sc, vb->is_param, as_mut, enforce_excl});
            return out;
          }
        }
      }
      if (e->lhs->kind == expr_kind::this_expr) {
        out.push_back({"this", e->text, 0, true, as_mut, enforce_excl});
        return out;
      }
      return extract_expr_borrows(e->lhs.get(), as_mut, enforce_excl);
    }
    if (e->kind == expr_kind::index && e->lhs) {
      return extract_expr_borrows(e->lhs.get(), as_mut, enforce_excl);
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
            return extract_expr_borrows(e->elems[1].get(), as_mut, enforce_excl);
          }
        }
        if (ei.builtin == expr_builtin_op::view_from_agg ||
            ei.builtin == expr_builtin_op::view_to_ro ||
            ei.builtin == expr_builtin_op::view_slice ||
            ei.builtin == expr_builtin_op::seq_get) {
          if (e->lhs && e->lhs->kind == expr_kind::field) {
            return extract_expr_borrows(e->lhs->lhs.get(), as_mut, enforce_excl);
          }
        }
        if (ei.is_method_call && e->lhs && e->lhs->kind == expr_kind::field) {
          bool ret_mut = as_mut;
          const auto &rt = res_.types[ei.type_id];
          if (rt.kind == sem_type_kind::ref_t) ret_mut = rt.is_mut_ref;
          else if (rt.kind == sem_type_kind::view_t) ret_mut = rt.is_mut_view;
          return extract_expr_borrows(e->lhs->lhs.get(), ret_mut, enforce_excl);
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
            auto sub = extract_expr_borrows(e->elems[i].get(), as_mut, enforce_excl);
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
          if (cap.is_ref && !cap.outer_var.empty()) {
            uint32_t sc = 0;
            var_binding *ovb = lookup_var_with_scope(cap.outer_var, sc);
            if (ovb) {
              bool cmut = res_.types[ctid].fields[cap.field_idx].is_mut;
              out.push_back({cap.outer_var, "", sc, ovb->is_param, cmut, true});
            }
          }
        }
      }
      return out;
    }
    if (e->kind == expr_kind::tuple_lit || e->kind == expr_kind::type_ctor) {
      for (const auto &el : e->elems) {
        auto sub = extract_expr_borrows(el.get(), as_mut, enforce_excl);
        out.insert(out.end(), sub.begin(), sub.end());
      }
      return out;
    }
    if (e->kind == expr_kind::or_else) {
      auto s1 = extract_expr_borrows(e->lhs.get(), as_mut, enforce_excl);
      auto s2 = extract_expr_borrows(e->rhs.get(), as_mut, enforce_excl);
      out.insert(out.end(), s1.begin(), s1.end());
      out.insert(out.end(), s2.begin(), s2.end());
      auto eit = res_.fn_expr_info[cur_fn_sym_].find(e);
      if (eit != res_.fn_expr_info[cur_fn_sym_].end() && eit->second.or_block_yield_expr) {
        auto s3 = extract_expr_borrows(eit->second.or_block_yield_expr, as_mut, enforce_excl);
        out.insert(out.end(), s3.begin(), s3.end());
      }
      return out;
    }
    if (e->kind == expr_kind::ternary) {
      auto s1 = extract_expr_borrows(e->rhs.get(), as_mut, enforce_excl);
      auto s2 = extract_expr_borrows(e->else_expr.get(), as_mut, enforce_excl);
      out.insert(out.end(), s1.begin(), s1.end());
      out.insert(out.end(), s2.begin(), s2.end());
      return out;
    }
    return out;
  }

  bool check_borrow_conflict(source_loc loc, const std::string &target_var,
                             const std::string &target_field, bool want_mut,
                             const std::string &ignore_var = "",
                             const std::string &ignore_var2 = "") {
    for (size_t si = 0; si < scopes_.size(); ++si) {
      for (const auto &[bname, vb] : scopes_[si]) {
        if (bname == ignore_var || (!ignore_var2.empty() && bname == ignore_var2) ||
            vb.borrows.empty() || vb.is_moved) continue;
        // Skip checking a variable against its own parameter self-origin
        if (bname == target_var) continue;
        if (!vb.is_pinned_borrow && !is_var_used_later(bname, static_cast<uint32_t>(si))) continue;
        for (const auto &bo : vb.borrows) {
          if (!bo.enforce_exclusivity) continue;
          if (!borrows_overlap(bo.root_var, bo.field_name, target_var, target_field)) continue;
          std::string holder = vb.is_pinned_borrow ? "for loop iterator" : ("'" + bname + "'");
          if (want_mut) {
            fail(loc, "cannot mutably access '" + target_var +
                      (target_field.empty() ? "" : ("." + target_field)) +
                      "' while borrowed by " + holder);
            return false;
          }
          if (bo.is_mut) {
            fail(loc, "cannot read '" + target_var +
                      (target_field.empty() ? "" : ("." + target_field)) +
                      "' while mutably borrowed by " + holder);
            return false;
          }
        }
      }
    }
    return true;
  }

  struct call_borrow_access {
    std::string root_var;
    std::string field_name;
    bool is_mut = false;
  };

  bool check_call_aliasing(source_loc loc, const std::vector<call_borrow_access> &acc) {
    for (size_t i = 0; i < acc.size(); ++i) {
      for (size_t j = i + 1; j < acc.size(); ++j) {
        if (!acc[i].is_mut && !acc[j].is_mut) continue;
        if (borrows_overlap(acc[i].root_var, acc[i].field_name, acc[j].root_var, acc[j].field_name)) {
          fail(loc, "conflicting mutable borrow of '" + acc[i].root_var +
                    (acc[i].field_name.empty() ? "" : ("." + acc[i].field_name)) +
                    "' in the same call");
          return false;
        }
      }
    }
    return true;
  }

  bool check_lvalue_mutable(const expr *e) {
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
      if (vb->is_moved) {
        fail(e->loc, "use of moved variable '" + e->text + "'");
        return false;
      }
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

  expr_info record_expr(const expr *e, const expr_info &ei) {
    res_.fn_expr_info[cur_fn_sym_][e] = ei;
    return ei;
  }

  expr_info check_expr(const expr *e, uint32_t expected_tid) {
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
        ei.type_id = tid;
        ei.is_const_int = true;
        ei.const_int = static_cast<int64_t>(e->int_val);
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
          if (vb->is_moved) {
            fail(e->loc, "use of moved variable '" + e->text + "'");
            return ei;
          }
          // Reading a variable while it is mutably borrowed is forbidden (except when inside field/mut-lvalue check)
          if (!in_mut_lvalue_ctx_ && res_.types[vb->type_id].kind != sem_type_kind::ref_t &&
              res_.types[vb->type_id].kind != sem_type_kind::class_t &&
              res_.types[vb->type_id].kind != sem_type_kind::tuple_t) {
            if (!check_borrow_conflict(e->loc, e->text, "", false)) return ei;
          }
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
              ei.is_ref_capture_field = ct.fields[fi].is_ref_capture;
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
        // Function-as-value: either raw `fn_ptr(P...) : R` address-of OR zero-sized functor `__fn_type__<sym>`
        {
          auto fit = fn_overloads_.find(e->text);
          if (fit != fn_overloads_.end() && !fit->second.empty()) {
            if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::fn_ptr_t) {
              const auto &fpt = res_.types[expected_tid];
              size_t chosen = SIZE_MAX;
              for (size_t fidx : fit->second) {
                const auto &sf = res_.functions[fidx];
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
                fail(e->loc, "function '" + e->text + "' signature does not match " + fpt.name);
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
        if (vb->is_moved) {
          fail(e->loc, "use of moved variable '" + vname + "'");
          return ei;
        }
        if (vname == "this" || vb->is_borrow_param) {
          fail(e->loc, "cannot move out of borrowed parameter '" + vname + "'");
          return ei;
        }
        if (!check_borrow_conflict(e->loc, vname, "", true)) return ei;
        uint32_t vtid = vb->type_id;
        if (res_.types[vtid].move_deleted) {
          fail(e->loc, "move operation of type '" + res_.types[vtid].name + "' is deleted");
          return ei;
        }
        mark_var_moved(vname);
        ei.type_id = vtid;
        ei.resolved_symbol = vname;
        return record_expr(e, ei);
      }

      case expr_kind::type_ctor: {
        uint32_t target_tid = resolve_type(e->target_type.get(), cur_owner_class_);
        if (!ok()) return ei;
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
        if (res_.types[target_tid].kind != sem_type_kind::class_t) {
          fail(e->loc, "explicit T{...} construction requires a class type, got " +
                       res_.types[target_tid].name);
          return ei;
        }
        bool saved_dc = direct_ctor_ctx_;
        direct_ctor_ctx_ = false;
        bool ok_c = check_class_construct(e, target_tid, true, ei);
        direct_ctor_ctx_ = saved_dc;
        if (!ok_c) return ei;
        return record_expr(e, ei);
      }

      case expr_kind::tuple_lit: {
        bool allow_custom = direct_ctor_ctx_;
        direct_ctor_ctx_ = false;

        // Fixed array construction when expected_tid is array(T, N) (supports `...tup` spread!)
        if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::array_t) {
          const auto &at = res_.types[expected_tid];
          if (e->elems.empty()) {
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
          if (!check_class_construct(e, target_cls, allow_custom, ei)) return ei;
          return record_expr(e, ei);
        }

        // Default construction for scalar from `{}` when expected_tid is scalar/variant(unit)
        if (e->elems.empty() && expected_tid != UINT32_MAX) {
          if (res_.types[expected_tid].kind == sem_type_kind::ref_t) {
            fail(e->loc, "cannot default-construct non-null reference type '" + res_.types[expected_tid].name + "'");
            return ei;
          }
          if (res_.types[expected_tid].kind == sem_type_kind::variant_t &&
              find_variant_alt(expected_tid, tid_unit_) >= 0) {
            ei.type_id = tid_unit_;
            ei.is_tuple_ctor = true;
            return record_expr(e, ei);
          }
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
          if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::tuple_t &&
              out_idx < res_.types[expected_tid].fields.size()) {
            sub_exp = res_.types[expected_tid].fields[out_idx].type_id;
          }
          expr_info ai = check_expr(e->elems[i].get(), sub_exp);
          if (!ok()) return ei;
          uint32_t dst_tid = (sub_exp != UINT32_MAX) ? sub_exp : ai.type_id;
          if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, dst_tid)) return ei;
          elem_tids.push_back(dst_tid);
          out_idx++;
        }
        ei.type_id = has_named ? intern_named_tuple_type(elem_tids, e->elem_names)
                               : intern_tuple_type(elem_tids);
        return record_expr(e, ei);
      }

      case expr_kind::unary: {
        expr_info li = check_expr(e->lhs.get(), expected_tid);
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
          if (li.is_const_int) { ei.is_const_int = true; ei.const_int = -li.const_int; }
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
            if (li.is_const_int) { ei.is_const_int = true; ei.const_int = ~li.const_int; }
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
        moved_snapshot before_t = capture_moved();
        expr_info ti = check_expr(e->rhs.get(), expected_tid);
        if (!ok()) return ei;
        moved_snapshot after_then = capture_moved();
        restore_moved(before_t);
        expr_info fi = check_expr(e->else_expr.get(), expected_tid != UINT32_MAX ? expected_tid : ti.type_id);
        if (!ok()) return ei;
        if (ti.type_id != fi.type_id) {
          if (e->rhs->kind == expr_kind::int_lit && is_int_type(res_.types[fi.type_id].kind)) {
            restore_moved(before_t);
            ti = check_expr(e->rhs.get(), fi.type_id);
            after_then = capture_moved();
          } else if (e->rhs->kind == expr_kind::float_lit && is_float_type(res_.types[fi.type_id].kind)) {
            restore_moved(before_t);
            ti = check_expr(e->rhs.get(), fi.type_id);
            after_then = capture_moved();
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
        moved_snapshot after_else = capture_moved();
        merge_moved_or(after_then, after_else);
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
            ei.or_block_exits = true;
            scopes_.pop_back();
            return record_expr(e, ei);
          }
          if (is_bare_err) {
            for (const auto &bs : e->or_body) {
              if (!check_stmt(bs.get())) { scopes_.pop_back(); return ei; }
            }
            ei.or_block_exits = false;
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
          ei.or_block_exits = false;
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
            bool by_ptr = param_passed_by_ptr(sm.params[1], res_.types[pt], false);
            if (sm.params[1].is_mut && !sm.params[1].is_copy && !check_lvalue_mutable(e->rhs.get())) return ei;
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
                     (types_assignable(eff_ltid, eff_rtid) || types_assignable(eff_rtid, eff_ltid))) {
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

        if (!is_numeric_type(res_.types[eff_ltid].kind)) {
          fail(e->loc, "arithmetic operator requires numeric operands");
          return ei;
        }
        ei.type_id = eff_ltid;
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
          bool by_ptr = param_passed_by_ptr(sm.params[1], res_.types[kt], false);
          if (sm.params[1].is_mut && !sm.params[1].is_copy && !check_lvalue_mutable(e->rhs.get())) return ei;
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
        // Compile-time `.len` on a type-tuple expression (`Ts.len`, `ta::tuple(T).len`)!
        if (e->text == "len" && is_type_expr_arg(e->lhs.get())) {
          uint32_t ctid = resolve_expr_as_type(e->lhs.get());
          if (!ok()) return ei;
          if (res_.types[ctid].kind == sem_type_kind::tuple_t) {
            ei.type_id = tid_usize_;
            ei.is_const_int = true;
            ei.const_int = static_cast<int64_t>(res_.types[ctid].fields.size());
            ei.is_const_field = true;
            return record_expr(e, ei);
          }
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
        // Borrow-checker: reading field `a.x` directly while `a` or `a.x` is mutably borrowed is forbidden!
        if (!in_mut_lvalue_ctx_) {
          std::string froot, ffld;
          if (extract_direct_lvalue_path(e, froot, ffld)) {
            if (!check_borrow_conflict(e->loc, froot, ffld, false)) return ei;
          }
        }
        uint32_t eff_ltid = strip_ref(li.type_id);
        const auto &lt = res_.types[eff_ltid];
        // Compile-time `.len` on array(T, N) or ANY tuple (homogeneous, vaargs, args, ...)
        if (e->text == "len") {
          if (lt.kind == sem_type_kind::array_t) {
            ei.type_id = tid_usize_;
            ei.is_const_int = true;
            ei.const_int = static_cast<int64_t>(lt.array_len);
            ei.is_const_field = true;
            return record_expr(e, ei);
          }
          if (lt.kind == sem_type_kind::tuple_t) {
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
                if (oi.type_id != fmv.target_tid) {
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
                if (oi.type_id != fmv.target_tid) {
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
              bool pmut = (i < m.param_is_mut.size()) && m.param_is_mut[i];
              bool pcop = (i < m.param_is_copy.size()) && m.param_is_copy[i];
              bool pmov = (i < m.param_is_move.size()) && m.param_is_move[i];
              expr_info ai = check_expr(e->elems[i].get(), pt);
              if (!ok()) return ei;
              if (!types_assignable(ai.type_id, pt)) {
                fail(e->elems[i]->loc, "argument type mismatch calling '" + ifc.name + "::" + mname + "'");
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
            ei.runtime_iface_idx = ot.runtime_iface_idx;
            ei.field_index = found_mi;
            return record_expr(e, ei);
          }

          // 1c. Smart pointer built-in methods & auto-deref method calls on `unique T` / `shared T`
          if (ot.kind == sem_type_kind::unique_t || ot.kind == sem_type_kind::shared_t) {
            uint32_t elem_tid = ot.elem_type_id;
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
              if (sm.params[i + 1].is_mut && !sm.params[i + 1].is_copy && !check_lvalue_mutable(e->elems[i].get())) return ei;
              bool by_ptr = param_passed_by_ptr(sm.params[i + 1], res_.types[pt], sm.is_copy);
              if (!by_ptr) {
                if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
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
          if (ot.kind != sem_type_kind::class_t) {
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
          if (sm.params[0].is_mut && !check_lvalue_mutable(e->lhs->lhs.get())) {
            return ei;
          }
          // Borrow-checker: calling method on receiver checks conflict + same-call aliasing!
          std::vector<call_borrow_access> macc;
          {
            std::string rvar, rfld;
            if (extract_direct_lvalue_path(e->lhs->lhs.get(), rvar, rfld)) {
              if (!check_borrow_conflict(e->loc, rvar, rfld, sm.params[0].is_mut)) return ei;
              macc.push_back({rvar, rfld, sm.params[0].is_mut});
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
            bool pmut = sm.params[i + 1].is_mut && !sm.params[i + 1].is_copy;
            bool want_rm = (res_.types[pt].kind == sem_type_kind::ref_t && res_.types[pt].is_mut_ref);
            bool by_ptr = param_passed_by_ptr(sm.params[i + 1], res_.types[pt], sm.is_copy);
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
                if ((pmut || want_rm) && !check_lvalue_mutable(ea.ast_expr)) return ei;
                call_srcs.push_back({call_arg_source::kind_t::spread_field, ea.elem_idx, ea.spread_field,
                                     ea.spread_tid, nullptr, by_ptr});
                ei.runtime_arg_indices.push_back(ea.elem_idx);
                ei.runtime_arg_is_mut.push_back(by_ptr);
              } else {
                bool prev_mlc = in_mut_lvalue_ctx_;
                if (pmut || want_rm) in_mut_lvalue_ctx_ = true;
                expr_info ai = check_expr(ea.ast_expr, pt);
                in_mut_lvalue_ctx_ = prev_mlc;
                if (!ok()) return ei;
                if (!types_assignable(ai.type_id, pt)) {
                  fail(ea.ast_expr->loc, "argument type mismatch calling '" + mkey + "'");
                  return ei;
                }
                if (pmut && !check_lvalue_mutable(ea.ast_expr)) return ei;
                if (!by_ptr) {
                  if (!prepare_assignment_coercion(ea.ast_expr, ai.type_id, pt)) return ei;
                }
                if (pmut || want_rm || by_ptr || res_.types[pt].kind == sem_type_kind::ref_t) {
                  std::string avar, afld;
                  if (extract_direct_lvalue_path(ea.ast_expr, avar, afld)) {
                    if (!check_borrow_conflict(ea.ast_expr->loc, avar, afld, pmut || want_rm)) return ei;
                    macc.push_back({avar, afld, pmut || want_rm});
                  }
                }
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
          if (!check_call_aliasing(e->loc, macc)) return ei;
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

        // 2b. Built-in `ta::sizeof(T_or_expr)` and `ta::alignof(T_or_expr)`
        if (cname == "ta::sizeof" || cname == "ta::alignof") {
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
          {
            std::vector<call_borrow_access> sacc;
            std::string r0, f0, r1, f1;
            if (extract_direct_lvalue_path(e->elems[0].get(), r0, f0)) {
              if (!check_borrow_conflict(e->elems[0]->loc, r0, f0, true)) return ei;
              sacc.push_back({r0, f0, true});
            }
            if (extract_direct_lvalue_path(e->elems[1].get(), r1, f1)) {
              if (!check_borrow_conflict(e->elems[1]->loc, r1, f1, true)) return ei;
              sacc.push_back({r1, f1, true});
            }
            if (!check_call_aliasing(e->loc, sacc)) return ei;
          }
          ei.type_id = tid_unit_;
          ei.builtin = expr_builtin_op::swap_op;
          ei.target_elem_tid = eff_a;
          return record_expr(e, ei);
        }

        // 2c3b. Runtime error registry inspection: `ta::error_str(e)` & `ta::error_owner(e)`
        if (cname == "ta::error_str" || cname == "ta::error_owner") {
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
          if (!types_assignable(init_i.type_id, elem_tid)) {
            fail(e->elems[1]->loc, cname + " initializer type mismatch: expected " +
                                   res_.types[elem_tid].name + ", got " +
                                   res_.types[init_i.type_id].name);
            return ei;
          }
          if (!prepare_assignment_coercion(e->elems[1].get(), init_i.type_id, elem_tid)) return ei;
          uint32_t owner_tid = (cname == "unique") ? intern_unique_type(elem_tid)
                                                   : intern_shared_type(elem_tid, e->loc);
          if (!ok()) return ei;
          if (!with_alloc_stack_.empty()) {
            const auto &wa = with_alloc_stack_.back();
            ei.uses_with_alloc = true;
            ei.with_alloc_tid = wa.tid;
            ei.with_alloc_ret_tid = wa.ret_tid;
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
          expr_info ai = check_expr(e->elems[0].get(), UINT32_MAX);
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
            ei.is_const_int = true;
            ei.const_int = ai.const_int;
            // CT == RT: integer narrowing casts truncate / wrap exactly like the runtime `trunc`
            sem_type_kind dk = res_.types[ei.type_id].kind;
            if (dk == sem_type_kind::enum_t || dk == sem_type_kind::flags_t) {
              dk = res_.types[res_.types[ei.type_id].underlying_tid].kind;
            }
            if (dk == sem_type_kind::c8) dk = sem_type_kind::u8;
            else if (dk == sem_type_kind::c16) dk = sem_type_kind::u16;
            else if (dk == sem_type_kind::c32) dk = sem_type_kind::u32;
            if (is_int_type(dk)) {
              ei.const_int = wrap_ct_int(static_cast<uint64_t>(ai.const_int), dk);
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
};

} // namespace

sema_result analyze_module(const module_ast &ast, bool include_tests, const sema_context &ctx) {
  analyzer a(ast, include_tests, ctx);
  return a.run();
}

} // namespace ta_comp
