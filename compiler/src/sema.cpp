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
    std::vector<uint32_t> param_types;
    std::vector<bool> param_is_mut;
    std::vector<bool> param_is_move;
    uint32_t ret_type = 0;
    const fn_decl *default_body = nullptr;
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
  bool is_moved = false;
  bool is_borrow_param = false;
  bool is_narrow_alias = false;
  std::string narrow_origin_name;
};

static var_binding make_var_binding(uint32_t tid, bool is_mut = false, bool is_borrow_param = false) {
  var_binding vb{};
  vb.type_id = tid;
  vb.is_mut = is_mut;
  vb.is_borrow_param = is_borrow_param;
  return vb;
}

class analyzer {
public:
  analyzer(const module_ast &ast, bool include_tests, const sema_context &ctx)
      : ast_(ast), include_tests_(include_tests), ctx_(ctx) {}

  sema_result run() {
    res_.module_name = ast_.module_name;
    init_builtin_types();

    // 0. Process imports (library .taexp contracts & source modules)
    for (const auto &imp : ast_.imports) {
      if (imp.is_source_mod) {
        if (!load_source_module_import(imp)) return std::move(res_);
      } else {
        if (!load_library_import(imp)) return std::move(res_);
      }
    }

    // 1. Register using aliases & error declarations
    for (const auto &u : ast_.usings) {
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
    for (size_t i = 0; i < ast_.errors.size(); ++i) {
      const auto &ed = ast_.errors[i];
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

    // 2. Pre-register concrete class names & store class templates
    for (const auto &c : ast_.classes) {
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
      st.kind = sem_type_kind::class_t;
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
    for (const auto &iface : ast_.interfaces) {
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
    for (const auto &iface : ast_.interfaces) {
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
    for (const auto &im : ast_.impls) {
      if (!im.template_params.empty()) {
        impl_templates_[im.class_name].push_back(&im);
      }
    }

    // 4. Populate concrete class fields (explicit or expanded via `from I`) and compute layout
    for (const auto &c : ast_.classes) {
      if (!c.template_params.empty()) continue;
      std::string cname = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      uint32_t tid = named_types_.at(cname);
      if (c.from_iface) {
        std::string iname = resolve_iface_type_name(c.from_iface.get(), nullptr, nullptr);
        if (!ok()) return std::move(res_);
        auto it = flat_ifaces_.find(iname);
        if (it == flat_ifaces_.end()) {
          fail(c.loc, "unknown interface in 'from': " + iname);
          return std::move(res_);
        }
        res_.types[tid].fields = it->second.fields;
      } else {
        for (const auto &f : c.fields) {
          uint32_t ftid = resolve_type(f.type.get(), cname);
          if (!ok()) return std::move(res_);
          res_.types[tid].fields.push_back({f.name, ftid, 0, f.is_mut, f.default_expr.get()});
        }
      }
      compute_struct_layout(res_.types[tid]);
    }

    // 5. Register all concrete functions, class methods, concrete impl methods, and templates
    for (const auto &f : ast_.functions) {
      if (!register_function(f, "")) return std::move(res_);
    }
    for (const auto &c : ast_.classes) {
      if (!c.template_params.empty()) continue;
      std::string cname = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      for (const auto &m : c.methods) {
        if (!register_function(m, cname)) return std::move(res_);
      }
    }
    for (const auto &im : ast_.impls) {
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

    // 5.5. Compute transitive drop/move properties (dtor, unique, shared) and validate shared T
    recompute_all_drop_props();
    if (!validate_shared_types()) return std::move(res_);

    // 6. Apply re-exports inside `export v1 abi(std) { detail::helper | my_class }`
    for (const auto &rx : ast_.reexports) {
      auto fit = fn_by_name_.find(rx.target_name);
      if (fit != fn_by_name_.end()) {
        auto &sf = res_.functions[fit->second];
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

    // 7. Verify interface contracts for concrete `class C : I` and `class C from I`
    for (const auto &c : ast_.classes) {
      if (!c.template_params.empty()) continue;
      std::string cname = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      std::vector<std::string> req_ifaces;
      for (const auto &itp : c.ifaces) {
        std::string iname = resolve_iface_type_name(itp.get(), nullptr, nullptr);
        if (!ok()) return std::move(res_);
        req_ifaces.push_back(std::move(iname));
      }
      if (c.from_iface) {
        std::string iname = resolve_iface_type_name(c.from_iface.get(), nullptr, nullptr);
        if (!ok()) return std::move(res_);
        req_ifaces.push_back(std::move(iname));
      }
      for (const auto &iname : req_ifaces) {
        if (!verify_class_implements_by_name(cname, iname, c.loc)) return std::move(res_);
      }
    }

    // 7.5. Verify export ABI rules (no abi(native) crosses a public export boundary)
    if (!verify_export_abis()) return std::move(res_);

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

    // 8.5. Type-check field default expressions on all concrete classes
    for (uint32_t tid = 0; tid < res_.types.size(); ++tid) {
      if (res_.types[tid].kind == sem_type_kind::class_t) {
        if (!check_class_field_defaults(tid)) return std::move(res_);
      }
    }

    // 9. Type-check and constant-fold all non-extern function bodies (note: loop index may grow
    //    as generic `number`/`as` templates get monomorphized on demand!)
    for (size_t idx = 0; idx < res_.functions.size(); ++idx) {
      if (res_.functions[idx].is_extern) continue;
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

  std::unordered_map<std::string, size_t> fn_by_name_; // full name -> res_.functions index
  std::unordered_map<std::string, size_t> error_by_name_; // error path -> res_.errors index
  std::unordered_map<std::string, const fn_decl *> generic_fns_;
  std::unordered_map<std::string, size_t> mono_cache_; // canonical key -> res_.functions index
  std::unordered_map<std::string, size_t> methods_;    // "Class::method" -> res_.functions index

  // Active function checking state
  std::string cur_fn_sym_;
  std::string cur_owner_class_;
  uint32_t cur_ret_type_ = 0;
  bool cur_is_test_ = false;
  bool cur_in_ctor_ = false;
  bool cur_is_copy_or_move_ = false;
  uint32_t cur_ctor_class_tid_ = 0;
  std::vector<bool> cur_ctor_inited_;
  bool direct_ctor_ctx_ = false;
  std::set<uint32_t> checked_default_classes_;
  int loop_depth_ = 0;
  uint32_t const_for_counter_ = 0;
  std::vector<sem_param> cur_fn_params_;
  std::unordered_map<std::string, uint32_t> cur_ct_types_;
  std::unordered_map<std::string, ct_const_val> cur_ct_consts_;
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
    for (uint32_t et : elem_tids) {
      if (res_.types[et].needs_drop) t.needs_drop = true;
      if (res_.types[et].drop_has_error) t.drop_has_error = true;
      if (res_.types[et].is_move_only) t.is_move_only = true;
    }
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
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
    t.name = std::string(is_mut ? "view(mut " : "view(") + res_.types[elem_tid].name + ")";
    t.size = 16;
    t.align = 8;
    t.fields.push_back({"ptr", tid_ptr_, 0, false});
    t.fields.push_back({"len", tid_usize_, 8, false});
    uint32_t id = static_cast<uint32_t>(res_.types.size());
    res_.types.push_back(std::move(t));
    return id;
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
      sm.param_types = m.param_types;
      sm.param_is_mut = m.param_is_mut;
      sm.param_is_move = m.param_is_move;
      if (sm.param_is_mut.size() < sm.param_types.size()) sm.param_is_mut.resize(sm.param_types.size(), false);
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
    t.size = (own == TA_OWN_UNIQUE) ? 24u : 16u;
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

  bool class_implements_iface_idx(uint32_t class_tid, uint32_t iface_idx) const {
    const auto &ct = res_.types[class_tid];
    if (ct.kind != sem_type_kind::class_t) return false;
    return ct.implemented_ifaces.count(res_.ifaces[iface_idx].name) > 0;
  }

  bool can_coerce_to_runtime_iface(uint32_t actual_tid, uint32_t target_tid) const {
    const auto &et = res_.types[target_tid];
    if (et.kind != sem_type_kind::runtime_iface_t) return false;
    const auto &at = res_.types[actual_tid];
    uint32_t ti = et.runtime_iface_idx;
    uint8_t town = et.runtime_own;

    if (town == TA_OWN_BORROW) {
      if (at.kind == sem_type_kind::class_t) return class_implements_iface_idx(actual_tid, ti);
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
      std::string mkey = ct.name + "::" + rm.name;
      auto mit = methods_.find(mkey);
      if (mit == methods_.end()) {
        fail(loc, "internal error: class '" + ct.name + "' missing method '" + rm.name + "' for witness");
        return 0;
      }
      res_.functions[mit->second].is_used = true;
      w.method_symbols.push_back(res_.functions[mit->second].elf_symbol);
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
        switch (t.kind) {
          case sem_type_kind::class_t:
            nd = !t.dtor_symbol.empty();
            de = t.dtor_returns_error;
            if (t.copy_deleted) {
              mo = true;
            } else if (!t.copy_symbol.empty()) {
              mo = false;
            } else {
              mo = !t.dtor_symbol.empty();
              for (const auto &f : t.fields) {
                mo = mo || res_.types[f.type_id].is_move_only;
              }
            }
            for (const auto &f : t.fields) {
              nd = nd || res_.types[f.type_id].needs_drop;
              de = de || res_.types[f.type_id].drop_has_error;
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
            nd = de = mo = false;
            cdc = true;
            for (const auto &f : t.fields) {
              nd = nd || res_.types[f.type_id].needs_drop;
              de = de || res_.types[f.type_id].drop_has_error;
              mo = mo || res_.types[f.type_id].is_move_only;
              cdc = cdc && res_.types[f.type_id].can_default_construct;
            }
            break;
          case sem_type_kind::array_t:
            nd = (t.array_len > 0) && res_.types[t.elem_type_id].needs_drop;
            de = (t.array_len > 0) && res_.types[t.elem_type_id].drop_has_error;
            mo = res_.types[t.elem_type_id].is_move_only;
            cdc = (t.array_len == 0) || res_.types[t.elem_type_id].can_default_construct;
            break;
          case sem_type_kind::variant_t:
            nd = de = mo = false;
            cdc = false;
            for (uint32_t atid : t.variant_alts) {
              nd = nd || res_.types[atid].needs_drop;
              de = de || res_.types[atid].drop_has_error;
              mo = mo || res_.types[atid].is_move_only;
            }
            break;
          case sem_type_kind::unique_t:
            nd = true;
            de = res_.types[t.elem_type_id].drop_has_error;
            mo = true;
            cdc = false;
            break;
          case sem_type_kind::shared_t:
            nd = true;
            de = false;
            mo = true;
            cdc = false;
            break;
          case sem_type_kind::runtime_iface_t:
            nd = (t.runtime_own == TA_OWN_UNIQUE || t.runtime_own == TA_OWN_SHARED);
            de = false;
            mo = nd;
            cdc = false;
            break;
          default:
            cdc = true;
            break;
        }
        if (nd != t.needs_drop || de != t.drop_has_error || mo != t.is_move_only || cdc != t.can_default_construct) {
          t.needs_drop = nd;
          t.drop_has_error = de;
          t.is_move_only = mo;
          t.can_default_construct = cdc;
          changed = true;
        }
      }
    }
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
    int match = -1;
    for (size_t i = 0; i < vt.variant_alts.size(); ++i) {
      if (can_coerce_to_runtime_iface(candidate_tid, vt.variant_alts[i])) {
        if (match >= 0) return -1; // ambiguous
        match = static_cast<int>(i);
      }
    }
    return match;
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
    // Runtime interface coercion (C / unique C / shared C / runtime J -> runtime I / unique runtime I / shared runtime I)
    if (can_coerce_to_runtime_iface(actual_tid, expected_tid)) {
      return true;
    }
    // Variant construction from any exact alternative type (or coercible runtime I alternative!)
    if (et.kind == sem_type_kind::variant_t && find_variant_matching_alt(expected_tid, actual_tid) >= 0) {
      return true;
    }
    return false;
  }

  bool eval_static_int_expr(const expr *e,
                            const std::unordered_map<std::string, ct_const_val> *ct_consts,
                            int64_t &out_val) {
    if (!e) return false;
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
    return false;
  }

  std::string resolve_iface_type_name(
      const type_expr *te,
      const std::unordered_map<std::string, uint32_t> *ct_types,
      const std::unordered_map<std::string, ct_const_val> *ct_consts) {
    if (!te) return {};
    if (te->kind == type_expr_kind::named) {
      return te->name;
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
    if (te->app_args.size() != tmpl->template_params.size()) {
      fail(te->loc, "wrong template argument count for interface '" + te->name + "'");
      return {};
    }

    std::unordered_map<std::string, uint32_t> ct_types;
    std::unordered_map<std::string, ct_const_val> ct_consts;
    std::string canon = te->name + "(";
    for (size_t i = 0; i < tmpl->template_params.size(); ++i) {
      if (i > 0) canon += ",";
      const auto &tp = tmpl->template_params[i];
      const auto &arg = te->app_args[i];
      if (tp.is_type_param) {
        if (arg.is_expr || !arg.type) {
          fail(te->loc, "expected type argument for interface parameter '" + tp.name + "'");
          return {};
        }
        uint32_t tid = resolve_type(arg.type.get(), "", nullptr, 0, nullptr, nullptr,
                                    outer_ct_types, outer_ct_consts);
        if (!ok()) return {};
        ct_types[tp.name] = tid;
        canon += res_.types[tid].name;
      } else if (tp.is_const) {
        uint32_t ctid = resolve_type(tp.type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) return {};
        int64_t val = 0;
        bool got = false;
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
      fi.fields.push_back({f.name, ftid, 0, f.is_mut, f.default_expr.get()});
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
          ms.param_is_move.push_back(p.is_move);
        }
      }
      ms.ret_type = resolve_type(m.ret_type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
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
    if (va_idx < 0 && te->app_args.size() != tmpl->template_params.size()) {
      fail(te->loc, "wrong template argument count for class '" + te->name + "'");
      return tid_unit_;
    }
    if (va_idx >= 0 && te->app_args.size() + 1 < tmpl->template_params.size()) {
      fail(te->loc, "too few template arguments for class '" + te->name + "'");
      return tid_unit_;
    }

    std::unordered_map<std::string, uint32_t> ct_types;
    std::unordered_map<std::string, ct_const_val> ct_consts;
    std::vector<std::pair<bool, std::pair<uint32_t, ct_const_val>>> positional_args;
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
        canon += res_.types[tt_tid].name;
        continue;
      }
      const auto &arg = te->app_args[arg_pos++];
      if (tp.is_type_param) {
        if (arg.is_expr || !arg.type) {
          fail(te->loc, "expected type argument for class parameter '" + tp.name + "'");
          return tid_unit_;
        }
        uint32_t tid = resolve_type(arg.type.get(), "", nullptr, 0, nullptr, nullptr,
                                    outer_ct_types, outer_ct_consts);
        if (!ok()) return tid_unit_;
        ct_types[tp.name] = tid;
        positional_args.push_back({true, {tid, {}}});
        canon += res_.types[tid].name;
      } else if (tp.is_const) {
        uint32_t ctid = resolve_type(tp.type.get(), "", nullptr, 0, nullptr, nullptr, &ct_types, &ct_consts);
        if (!ok()) return tid_unit_;
        int64_t val = 0;
        bool got = false;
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
        if (!got) {
          fail(te->loc, "expected compile-time constant for class parameter '" + tp.name + "'");
          return tid_unit_;
        }
        ct_const_val cv{ctid, val, 0.0, val != 0};
        ct_consts[tp.name] = cv;
        positional_args.push_back({false, {0, cv}});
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
        res_.types[tid].fields.push_back({f.name, ftid, 0, f.is_mut, f.default_expr.get()});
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
      return intern_tuple_type(elems);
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

    if (te->kind == type_expr_kind::applied) {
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

    if (te->kind == type_expr_kind::runtime_iface && te->args.size() == 1) {
      std::string iname = resolve_iface_type_name(te->args[0].get(), eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      auto it = iface_idx_by_name_.find(iname);
      if (it == iface_idx_by_name_.end()) {
        fail(te->loc, "unknown interface in 'runtime': " + iname);
        return tid_unit_;
      }
      return intern_runtime_iface_type(it->second, te->is_mut ? TA_OWN_MUT_BORROW : TA_OWN_BORROW);
    }

    if (te->kind == type_expr_kind::unique && te->args.size() == 1) {
      uint32_t elem_tid = resolve_type(te->args[0].get(), self_class, param_types, depth + 1,
                                       local_types, local_usings, eff_ct_types, eff_ct_consts);
      if (!ok()) return tid_unit_;
      if (res_.types[elem_tid].kind == sem_type_kind::runtime_iface_t) {
        if (res_.types[elem_tid].runtime_own != TA_OWN_BORROW) {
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
      fail(te->loc, "unknown type: " + te->name);
      return tid_unit_;
    }

    fail(te->loc, "unsupported type construct in v0");
    return tid_unit_;
  }

  // ---- Library (.taexp) & Source Module (`import mod`) Loaders ----

  bool load_library_import(const import_decl &imp) {
    const imported_export_input *found = nullptr;
    if (ctx_.library_exports) {
      for (const auto &e : *ctx_.library_exports) {
        if (e.lib_name == imp.primary && e.block_name == imp.block) {
          found = &e;
          break;
        }
      }
    }
    if (!found) {
      fail(imp.loc, "missing .taexp export contract for library import '" +
                    imp.primary + "::" + imp.block + "'");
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
        }
      }
    }

    // 2b. Populate fields of imported classes & tuples
    for (uint32_t i = 0; i < view.header.type_count; ++i) {
      const auto &wt = view.types[i];
      if (wt.kind != TA_TYPE_KIND_CLASS && wt.kind != TA_TYPE_KIND_TUPLE) continue;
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
          bool pmov = (wm.params[p].pass_mode == TA_PASS_MOVE);
          sm.param_types.push_back(ptid);
          sm.param_is_mut.push_back(pmut);
          sm.param_is_move.push_back(pmov);
          ms.param_types.push_back(ptid);
          ms.param_is_mut.push_back(pmut);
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
      sf.is_extern = true;
      sf.is_lib_import = true;
      sf.import_alias = alias;
      sf.import_block = imp.block;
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
                             wf.params[p].pass_mode == TA_PASS_MOVE, false});
      }

      size_t idx = res_.functions.size();
      res_.functions.push_back(std::move(sf));
      fn_by_name_[res_.functions[idx].source_name] = idx;
    }

    ta_export_view_free(&view);
    return true;
  }

  static std::string qual_in_source_mod(const std::string &alias,
                                        const std::string &exp_blk,
                                        const std::string &ns_pfx,
                                        const std::string &name) {
    // In code<->code source module imports, `export v1 { ... }` acts purely as a namespace!
    std::string q = alias;
    if (!exp_blk.empty()) q += "::" + exp_blk;
    if (!ns_pfx.empty()) q += "::" + ns_pfx;
    q += "::" + name;
    return q;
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

    // Local lookup tables so types inside the imported module resolve cleanly
    std::unordered_map<std::string, uint32_t> mod_types;
    std::unordered_map<std::string, const type_expr *> mod_usings;
    std::unordered_map<std::string, std::string> mod_class_to_qual;

    // 1. Usings
    for (const auto &u : mast.usings) {
      std::string local = u.ns_prefix.empty() ? u.alias : (u.ns_prefix + "::" + u.alias);
      mod_usings[local] = u.target.get();
      if (!u.export_block.empty()) {
        mod_usings[u.export_block + "::" + local] = u.target.get();
      }
      std::string qname = qual_in_source_mod(alias, u.export_block, u.ns_prefix, u.alias);
      using_map_[qname] = u.target.get();
    }

    // 2. Pre-register classes
    for (const auto &c : mast.classes) {
      std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      std::string qname = qual_in_source_mod(alias, c.export_block, c.ns_prefix, c.name);
      sem_type st;
      st.kind = sem_type_kind::class_t;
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
    for (const auto &iface : mast.interfaces) {
      std::string local = iface.ns_prefix.empty() ? iface.name : (iface.ns_prefix + "::" + iface.name);
      mod_ifaces[local] = &iface;
      if (!iface.export_block.empty()) {
        mod_ifaces[iface.export_block + "::" + local] = &iface;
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
        for (const auto &p : m.params) {
          if (p.is_this) ms.receiver_mut = p.is_mut;
          else {
            uint32_t pt = resolve_type(p.type.get(), "", nullptr, 0, &mod_types, &mod_usings);
            if (!ok()) return false;
            ms.param_types.push_back(pt);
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

    for (const auto &iface : mast.interfaces) {
      std::string local = iface.ns_prefix.empty() ? iface.name : (iface.ns_prefix + "::" + iface.name);
      std::set<std::string> vis;
      if (!flatten_mod_iface(flatten_mod_iface, local, vis)) return false;
      std::string qname = qual_in_source_mod(alias, iface.export_block, iface.ns_prefix, iface.name);
      flat_ifaces_[qname] = mod_flat_ifaces[local];
      flat_ifaces_[qname].name = qname;
      register_sem_iface(qname, flat_ifaces_[qname], "", "");
    }

    // 4. Populate class fields & layouts
    for (const auto &c : mast.classes) {
      if (!c.template_params.empty()) continue;
      std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      uint32_t tid = mod_types.at(local);
      if (c.from_iface) {
        std::string fname = c.from_iface->name;
        auto it = mod_flat_ifaces.find(fname);
        if (it == mod_flat_ifaces.end()) {
          fail(imp.loc, "unknown interface '" + fname + "' in imported module " + mast.module_name);
          return false;
        }
        res_.types[tid].fields = it->second.fields;
      } else {
        for (const auto &f : c.fields) {
          uint32_t ft = resolve_type(f.type.get(), local, nullptr, 0, &mod_types, &mod_usings);
          if (!ok()) return false;
          res_.types[tid].fields.push_back({f.name, ft, 0, f.is_mut});
        }
      }
      compute_struct_layout(res_.types[tid]);
    }

    // Helper to register external function / method from imported source module
    auto reg_extern_fn = [&](const fn_decl &f, const std::string &local_owner) -> bool {
      if (is_template_fn(f)) {
        std::string qname = qual_in_source_mod(alias, f.export_block, f.ns_prefix, f.name);
        generic_fns_[qname] = &f;
        return true;
      }
      sem_fn sf;
      sf.is_extern = true;
      sf.body = nullptr;
      if (local_owner.empty()) {
        sf.source_name = qual_in_source_mod(alias, f.export_block, f.ns_prefix, f.name);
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
        sf.params.push_back({"this", mod_types.at(local_owner), true, false, true});
      }

      std::unordered_map<std::string, uint32_t> pmap;
      for (const auto &p : f.params) {
        uint32_t pt = resolve_type(p.type.get(), local_owner, &pmap, 0, &mod_types, &mod_usings);
        if (!ok()) return false;
        sf.params.push_back({p.name, pt, p.is_mut, p.is_move, p.is_this});
        pmap[p.name] = pt;
      }
      sf.ret_type_id = resolve_type(f.ret_type.get(), local_owner, &pmap, 0, &mod_types, &mod_usings);
      if (!ok()) return false;

      if (f.is_dtor && !local_owner.empty()) {
        auto &ct = res_.types[mod_types.at(local_owner)];
        ct.dtor_symbol = sf.elf_symbol;
        ct.dtor_returns_error = (sf.ret_type_id == tid_err_);
      }

      size_t idx = res_.functions.size();
      res_.functions.push_back(std::move(sf));
      if (local_owner.empty()) {
        fn_by_name_[res_.functions[idx].source_name] = idx;
      } else {
        methods_[res_.functions[idx].source_name] = idx;
      }
      return true;
    };

    for (const auto &f : mast.functions) {
      if (!reg_extern_fn(f, "")) return false;
    }
    for (const auto &c : mast.classes) {
      std::string local = c.ns_prefix.empty() ? c.name : (c.ns_prefix + "::" + c.name);
      for (const auto &m : c.methods) {
        if (!reg_extern_fn(m, local)) return false;
      }
    }
    for (const auto &im : mast.impls) {
      // Map impl class name to its canonical local name in mast
      std::string canon = im.class_name;
      for (const auto &c : mast.classes) {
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
      if (!add_field_checked({f.name, ftid, 0, f.is_mut, f.default_expr.get()}, f.loc)) return false;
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
          ms.param_is_move.push_back(p.is_move);
        }
      }
      ms.ret_type = resolve_type(m.ret_type.get(), "");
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

  bool is_iface_constraint_type(const type_expr *te) const {
    if (!te) return false;
    if (te->kind == type_expr_kind::any_t) return true;
    if (te->kind == type_expr_kind::named) {
      if (te->name == "number") return true;
      if (iface_ast_.count(te->name) || flat_ifaces_.count(te->name)) return true;
    }
    if (te->kind == type_expr_kind::applied) {
      if (iface_templates_.count(te->name)) return true;
    }
    return false;
  }

  bool is_template_fn(const fn_decl &f) const {
    for (const auto &p : f.params) {
      if (p.is_type_param || p.is_const || p.is_vaargs || p.is_vatypes) return true;
      if (is_iface_constraint_type(p.type.get())) return true;
    }
    return false;
  }

  bool register_special_class_op(const fn_decl &f, sem_fn &sf, const std::string &owner_class) {
    uint32_t ctid = named_types_.at(owner_class);
    auto &ct = res_.types[ctid];
    if (f.is_ctor) {
      if (sf.ret_type_id != tid_unit_ && sf.ret_type_id != tid_err_) {
        fail(f.loc, "ctor return type must be omitted (unit) or 'error'");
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
        ci.param_is_move.push_back(p.is_move);
      }
      if (ci.param_types.empty()) {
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
      if (f.is_deleted) {
        ct.copy_deleted = true;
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
      if (f.is_deleted) {
        ct.move_deleted = true;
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
    return false;
  }

  bool register_method_with_ct(const fn_decl &f, const std::string &owner_class,
                               const std::unordered_map<std::string, uint32_t> &ct_types,
                               const std::unordered_map<std::string, ct_const_val> &ct_consts) {
    sem_fn sf;
    sf.owner_class = owner_class;
    sf.source_name = owner_class + "::" + f.name;
    sf.elf_symbol = make_fn_elf_sym(ast_.module_name, "", "", owner_class, f.name);
    sf.body = f.is_deleted ? nullptr : &f.body;
    sf.ct_types = ct_types;
    sf.ct_consts = ct_consts;

    bool has_explicit_this = !f.params.empty() && f.params[0].is_this;
    if (!has_explicit_this) {
      sf.params.push_back({"this", named_types_.at(owner_class), true, false, true});
    }

    std::unordered_map<std::string, uint32_t> pmap;
    for (const auto &p : f.params) {
      uint32_t pt = resolve_type(p.type.get(), owner_class, &pmap, 0, nullptr, nullptr,
                                 &ct_types, &ct_consts);
      if (!ok()) return false;
      sf.params.push_back({p.name, pt, p.is_mut, p.is_move, p.is_this});
      pmap[p.name] = pt;
    }
    sf.ret_type_id = resolve_type(f.ret_type.get(), owner_class, &pmap, 0, nullptr, nullptr,
                                  &ct_types, &ct_consts);
    if (!ok()) return false;

    if (f.is_ctor || f.is_copy || f.is_move) {
      return register_special_class_op(f, sf, owner_class);
    }

    if (f.is_dtor) {
      if (sf.params.size() != 1 || !sf.params[0].is_this || !sf.params[0].is_mut) {
        fail(f.loc, "dtor must take only optional 'this : mut self'");
        return false;
      }
      if (sf.ret_type_id != tid_unit_ && sf.ret_type_id != tid_err_) {
        fail(f.loc, "dtor return type must be omitted (unit) or 'error'");
        return false;
      }
      auto &ct = res_.types[named_types_.at(owner_class)];
      if (!ct.dtor_symbol.empty()) {
        fail(f.loc, "duplicate dtor for class '" + owner_class + "'");
        return false;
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
    if (owner_class.empty() && is_template_fn(f)) {
      std::string full = f.ns_prefix.empty() ? f.name : (f.ns_prefix + "::" + f.name);
      generic_fns_[full] = &f;
      if (!f.export_block.empty()) {
        generic_fns_[f.export_block + "::" + full] = &f;
      }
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
    sf.body = &f.body;

    // Implicit `this : mut self` for methods inside `class` that omit explicit `this`
    bool has_explicit_this = !f.params.empty() && f.params[0].is_this;
    if (!owner_class.empty() && !has_explicit_this) {
      sf.params.push_back({"this", named_types_.at(owner_class), true, false, true});
    }

    std::unordered_map<std::string, uint32_t> pmap;
    for (const auto &p : f.params) {
      uint32_t pt = resolve_type(p.type.get(), owner_class, &pmap);
      if (!ok()) return false;
      sf.params.push_back({p.name, pt, p.is_mut, p.is_move, p.is_this});
      pmap[p.name] = pt;
    }
    sf.ret_type_id = resolve_type(f.ret_type.get(), owner_class, &pmap);
    if (!ok()) return false;

    if (f.is_ctor || f.is_copy || f.is_move) {
      if (owner_class.empty()) {
        fail(f.loc, "ctor/copy/move must be declared inside a class or impl block");
        return false;
      }
      if (f.is_deleted) sf.body = nullptr;
      return register_special_class_op(f, sf, owner_class);
    }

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
        fail(f.loc, "dtor return type must be omitted (unit) or 'error'");
        return false;
      }
      auto &ct = res_.types[named_types_.at(owner_class)];
      if (!ct.dtor_symbol.empty()) {
        fail(f.loc, "duplicate dtor for class '" + owner_class + "'");
        return false;
      }
      ct.dtor_symbol = sf.elf_symbol;
      ct.dtor_returns_error = (sf.ret_type_id == tid_err_);
    }

    size_t idx = res_.functions.size();
    res_.functions.push_back(std::move(sf));
    if (owner_class.empty()) {
      fn_by_name_[res_.functions[idx].source_name] = idx;
      if (!f.export_block.empty()) {
        fn_by_name_[f.export_block + "::" + res_.functions[idx].source_name] = idx;
      }
    } else {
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
      std::string key = cname + "::" + req_m.name;
      auto mit = methods_.find(key);
      if (mit == methods_.end()) {
        if (req_m.default_body != nullptr) {
          if (!register_function(*req_m.default_body, cname)) return false;
          mit = methods_.find(key);
        } else {
          fail(loc, "class '" + cname + "' missing required method '" + req_m.name +
                    "' from interface '" + iface_name + "'");
          return false;
        }
      }
      const auto &sm = res_.functions[mit->second];
      std::vector<uint32_t> non_this_params;
      for (const auto &p : sm.params) {
        if (!p.is_this) non_this_params.push_back(p.type_id);
      }
      if (non_this_params != req_m.param_types || sm.ret_type_id != req_m.ret_type) {
        fail(loc, "method '" + key + "' signature does not match interface '" + iface_name + "'");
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
    if (constraint->kind == type_expr_kind::named && constraint->name == "number") {
      return is_numeric_type(res_.types[tid].kind);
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

  uint32_t resolve_expr_as_type(const expr *ae) {
    if (!ae) return tid_unit_;
    if (ae->kind == expr_kind::type_value && ae->target_type) {
      return resolve_type(ae->target_type.get(), cur_owner_class_);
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
      // Support passing instantiated template class like `my_box(i32)` as a `type` argument!
      const std::string &tname = ae->lhs->text;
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

  // Multi-pass template function instantiation supporting arbitrary parameter ordering + vaargs/vatypes!
  bool instantiate_and_check_template_call(const fn_decl &tmpl, const std::string &cname,
                                           const expr *call_expr, uint32_t expected_tid,
                                           expr_info &out_ei) {
    int va_idx = -1;
    for (size_t i = 0; i < tmpl.params.size(); ++i) {
      if (tmpl.params[i].is_vaargs || tmpl.params[i].is_vatypes) va_idx = static_cast<int>(i);
    }
    if (va_idx < 0) {
      if (call_expr->elems.size() != tmpl.params.size()) {
        fail(call_expr->loc, "wrong argument count calling template '" + cname + "'");
        return false;
      }
    } else {
      if (call_expr->elems.size() + 1 < tmpl.params.size()) {
        fail(call_expr->loc, "too few arguments calling variadic template '" + cname + "'");
        return false;
      }
    }

    size_t va_cnt = (va_idx >= 0) ? (call_expr->elems.size() - (tmpl.params.size() - 1)) : 0;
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
    std::string key = (tmpl.ns_prefix.empty() ? tmpl.name : (tmpl.ns_prefix + "::" + tmpl.name)) + "#";

    // Pass 1: Bind all `type`, `vatypes`, and `const` parameters regardless of position
    for (size_t i = 0; i < tmpl.params.size(); ++i) {
      const auto &p = tmpl.params[i];
      if (p.is_vatypes) {
        std::vector<uint32_t> vtids;
        for (size_t k = 0; k < arg_cnt[i]; ++k) {
          uint32_t tid = resolve_expr_as_type(call_expr->elems[arg_start[i] + k].get());
          if (!ok()) return false;
          vtids.push_back(tid);
        }
        uint32_t tt_tid = intern_tuple_type(vtids);
        ct_types[p.name] = tt_tid;
        arg_checked[i] = true;
        key += "VT" + std::to_string(tt_tid) + ",";
      } else if (p.is_type_param) {
        uint32_t tid = resolve_expr_as_type(call_expr->elems[arg_start[i]].get());
        if (!ok()) return false;
        ct_types[p.name] = tid;
        arg_checked[i] = true;
        key += "T" + std::to_string(tid) + ",";
      } else if (p.is_const) {
        uint32_t c_exp = UINT32_MAX;
        if (p.type && p.type->kind != type_expr_kind::any_t) {
          c_exp = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
          if (!ok()) return false;
        }
        const expr *ce = call_expr->elems[arg_start[i]].get();
        expr_info ai = check_expr(ce, c_exp);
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

    // Pass 2: Deduce concrete types for non-variadic `any` and interface-constrained parameters
    for (size_t i = 0; i < tmpl.params.size(); ++i) {
      const auto &p = tmpl.params[i];
      if (arg_checked[i] || p.is_vaargs) continue;
      if (is_iface_constraint_type(p.type.get())) {
        uint32_t hint = UINT32_MAX;
        if (tmpl.ret_type && tmpl.ret_type->kind == type_expr_kind::as_param &&
            tmpl.ret_type->name == p.name) {
          hint = expected_tid;
        }
        const expr *ae = call_expr->elems[arg_start[i]].get();
        expr_info ai = check_expr(ae, hint);
        if (!ok()) return false;
        if (!type_satisfies_constraint(ai.type_id, p.type.get(), &ct_types, &ct_consts)) {
          fail(ae->loc,
               "type '" + res_.types[ai.type_id].name + "' does not satisfy constraint for parameter '" + p.name + "'");
          return false;
        }
        if (p.is_mut && !check_lvalue_mutable(ae)) return false;
        if (p.is_move && !check_value_consumed(ae, ai.type_id)) return false;
        param_types[p.name] = ai.type_id;
        arg_checked[i] = true;
      }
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
          const expr *ae = call_expr->elems[arg_start[i] + k].get();
          expr_info ai = check_expr(ae, is_constraint ? UINT32_MAX : fixed_pt);
          if (!ok()) return false;
          if (is_constraint) {
            if (!type_satisfies_constraint(ai.type_id, p.type.get(), &ct_types, &ct_consts)) {
              fail(ae->loc, "vaargs element '" + res_.types[ai.type_id].name +
                            "' does not satisfy constraint for '" + p.name + "'");
              return false;
            }
            elem_tids.push_back(ai.type_id);
          } else {
            if (!types_assignable(ai.type_id, fixed_pt)) {
              fail(ae->loc, "vaargs element type mismatch for '" + p.name +
                            "': expected " + res_.types[fixed_pt].name +
                            ", got " + res_.types[ai.type_id].name);
              return false;
            }
            elem_tids.push_back(fixed_pt);
          }
        }
        va_tuple_tid = intern_tuple_type(elem_tids);
        param_types[p.name] = va_tuple_tid;
        arg_checked[i] = true;
        continue;
      }

      uint32_t pt = resolve_type(p.type.get(), "", &param_types, 0, nullptr, nullptr, &ct_types, &ct_consts);
      if (!ok()) return false;
      const expr *ae = call_expr->elems[arg_start[i]].get();
      expr_info ai = check_expr(ae, pt);
      if (!ok()) return false;
      if (!types_assignable(ai.type_id, pt)) {
        fail(ae->loc,
             "argument type mismatch for parameter '" + p.name + "' calling '" + cname +
             "': expected " + res_.types[pt].name + ", got " + res_.types[ai.type_id].name);
        return false;
      }
      if (p.is_mut && !check_lvalue_mutable(ae)) return false;
      if (p.is_move && !check_value_consumed(ae, ai.type_id)) return false;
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
      } else {
        bool by_ptr = p.is_mut || (!p.is_move && res_.types[pt].is_move_only);
        rt_indices.push_back(static_cast<uint32_t>(arg_start[i]));
        rt_is_mut.push_back(by_ptr);
      }
      rt_params.push_back({p.name, pt, p.is_mut, p.is_move, p.is_this});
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
      sf.body = &tmpl.body;
      sf.ct_types = std::move(ct_types);
      sf.ct_consts = std::move(ct_consts);
      mono_idx = res_.functions.size();
      res_.functions.push_back(std::move(sf));
      mono_cache_[key] = mono_idx;
    }

    out_ei.type_id = res_.functions[mono_idx].ret_type_id;
    out_ei.resolved_symbol = res_.functions[mono_idx].elf_symbol;
    out_ei.runtime_arg_indices = std::move(rt_indices);
    out_ei.runtime_arg_is_mut = std::move(rt_is_mut);
    return true;
  }

  // ---- Ownership, drop_effect & allocator service helpers ----

  bool resolve_allocator_service(source_loc loc) {
    if (!res_.alloc_fn_sym.empty() && !res_.free_fn_sym.empty()) return true;

    size_t alloc_idx = SIZE_MAX;
    size_t free_idx = SIZE_MAX;

    auto try_pair = [&](const std::string &a_name, const std::string &f_name) -> bool {
      auto ait = fn_by_name_.find(a_name);
      auto fit = fn_by_name_.find(f_name);
      if (ait != fn_by_name_.end() && fit != fn_by_name_.end()) {
        alloc_idx = ait->second;
        free_idx = fit->second;
        return true;
      }
      return false;
    };

    if (!try_pair("alloc::allocate", "alloc::free")) {
      for (const auto &[k, idx] : fn_by_name_) {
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

  bool check_fn_allows_drop_error(uint32_t tid, source_loc loc) {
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
    if (tt.kind == sem_type_kind::runtime_iface_t) {
      uint32_t ti = tt.runtime_iface_idx;
      uint8_t town = tt.runtime_own;
      if (town == TA_OWN_BORROW) {
        if (at.kind == sem_type_kind::class_t) {
          ensure_witness(actual_tid, ti, src_e ? src_e->loc : source_loc{});
        } else if (at.kind == sem_type_kind::unique_t || at.kind == sem_type_kind::shared_t) {
          ensure_witness(at.elem_type_id, ti, src_e ? src_e->loc : source_loc{});
        }
        return ok(); // borrow: does NOT consume src_e!
      }
      if (town == TA_OWN_MUT_BORROW) {
        bool already_mut_borrow = (at.kind == sem_type_kind::runtime_iface_t &&
                                   at.runtime_own == TA_OWN_MUT_BORROW);
        if (!already_mut_borrow && src_e && !check_lvalue_mutable(src_e)) return false;
        if (at.kind == sem_type_kind::class_t) {
          ensure_witness(actual_tid, ti, src_e ? src_e->loc : source_loc{});
        } else if (at.kind == sem_type_kind::unique_t) {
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
        for (size_t i = 0; i < e->elems.size(); ++i) {
          uint32_t pt = ci.param_types[i];
          bool pmut = ci.param_is_mut[i];
          bool pmov = ci.param_is_move[i];
          if (pmut && !check_lvalue_mutable(e->elems[i].get())) return false;
          if (pmov || (!pmut && !res_.types[pt].is_move_only)) {
            if (!prepare_assignment_coercion(e->elems[i].get(), arg_infos[i].type_id, pt)) return false;
          }
          bool by_ptr = pmut || (!pmov && res_.types[pt].is_move_only);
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

  bool check_function_body(size_t fn_idx) {
    // Copy metadata fields before body checking (res_.functions may reallocate on mono!)
    cur_fn_sym_ = res_.functions[fn_idx].elf_symbol;
    cur_owner_class_ = res_.functions[fn_idx].owner_class;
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
      bool is_borrow = p.is_this || p.is_mut || (!p.is_move && res_.types[p.type_id].is_move_only);
      if (p.is_move && !check_fn_allows_drop_error(p.type_id, {})) return false;
      scopes_.back()[p.name] = make_var_binding(p.type_id, p.is_mut, is_borrow);
    }

    if (body) {
      for (const auto &s : *body) {
        if (!check_stmt(s.get())) return false;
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
        bool prev_dc = direct_ctor_ctx_;
        direct_ctor_ctx_ = has_explicit;
        expr_info ei = check_expr(s->expr1.get(), has_explicit ? expected : UINT32_MAX);
        direct_ctor_ctx_ = prev_dc;
        if (!ok()) return false;

        // Direct single-value custom constructor: `abc : MyClass = 5` (or `r : variant(MyClass, error) = 5`)
        if (has_explicit && !types_assignable(ei.type_id, expected) &&
            s->expr1->kind != expr_kind::tuple_lit && s->expr1->kind != expr_kind::type_ctor) {
          uint32_t target_cls = UINT32_MAX;
          if (res_.types[expected].kind == sem_type_kind::class_t) {
            target_cls = expected;
          } else if (res_.types[expected].kind == sem_type_kind::variant_t) {
            for (uint32_t atid : res_.types[expected].variant_alts) {
              if (res_.types[atid].kind == sem_type_kind::class_t) {
                target_cls = atid;
                break;
              }
            }
          }
          if (target_cls != UINT32_MAX && !res_.types[target_cls].ctors.empty()) {
            const auto &ct = res_.types[target_cls];
            int matched_ci = -1;
            expr_info matched_ai{};
            for (size_t ci_idx = 0; ci_idx < ct.ctors.size(); ++ci_idx) {
              const auto &ci = ct.ctors[ci_idx];
              if (ci.param_types.size() != 1) continue;
              std::string saved_err = res_.error;
              expr_info probe = check_expr(s->expr1.get(), ci.param_types[0]);
              if (ok() && types_assignable(probe.type_id, ci.param_types[0])) {
                matched_ci = static_cast<int>(ci_idx);
                matched_ai = probe;
                break;
              }
              res_.error = saved_err;
            }
            if (matched_ci >= 0) {
              const auto &ci = ct.ctors[static_cast<size_t>(matched_ci)];
              if (ci.is_deleted) {
                fail(s->loc, "matching constructor of class '" + ct.name + "' is deleted");
                return false;
              }
              if (ci.returns_error && res_.types[expected].kind != sem_type_kind::variant_t) {
                fail(s->loc, "constructor of '" + ct.name + "' can return error; target type must be variant(" +
                             ct.name + ", error)");
                return false;
              }
              if (ci.param_is_mut[0] && !check_lvalue_mutable(s->expr1.get())) return false;
              if (ci.param_is_move[0] || (!ci.param_is_mut[0] && !res_.types[ci.param_types[0]].is_move_only)) {
                if (!prepare_assignment_coercion(s->expr1.get(), matched_ai.type_id, ci.param_types[0])) return false;
              }
              if (!check_fn_allows_drop_error(expected, s->loc)) return false;
              auto &si = res_.fn_stmt_info[cur_fn_sym_][s];
              si.var_type_id = expected;
              si.var_direct_ctor = true;
              si.var_ctor_returns_error = ci.returns_error;
              si.var_ctor_class_tid = target_cls;
              si.var_ctor_sym = ci.elf_symbol;
              scopes_.back()[s->name] = make_var_binding(expected, s->is_mut);
              return true;
            }
          }
        }

        if (has_explicit && !types_assignable(ei.type_id, expected)) {
          fail(s->loc, "type mismatch in declaration of '" + s->name + "': expected " +
                       res_.types[expected].name + ", got " + res_.types[ei.type_id].name);
          return false;
        }
        uint32_t vtid = has_explicit ? expected : ei.type_id;
        if (!prepare_assignment_coercion(s->expr1.get(), ei.type_id, vtid)) return false;
        if (!check_fn_allows_drop_error(vtid, s->loc)) return false;
        res_.fn_stmt_info[cur_fn_sym_][s].var_type_id = vtid;
        var_binding vb = make_var_binding(vtid, s->is_mut);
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
          if (s->names[i] != "_") {
            scopes_.back()[s->names[i]] = make_var_binding(ft, false);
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
          if (!check_lvalue_mutable(s->expr1.get())) return false;
          expr_info li = check_expr(s->expr1.get(), UINT32_MAX);
          if (!ok()) return false;
          lhs_tid = li.type_id;
        }
        expr_info ri = check_expr(s->expr2.get(), lhs_tid);
        if (!ok()) return false;
        if (!types_assignable(ri.type_id, lhs_tid)) {
          fail(s->loc, "type mismatch in assignment: " + res_.types[lhs_tid].name +
                       " vs " + res_.types[ri.type_id].name);
          return false;
        }
        if (!prepare_assignment_coercion(s->expr2.get(), ri.type_id, lhs_tid)) return false;
        if (reinit_vb) reinit_vb->is_moved = false;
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
        if (ci.type_id != tid_bool_) {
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
          var_binding nvb = make_var_binding(alt_tid, orig_mut, orig_borrow);
          nvb.is_narrow_alias = true;
          nvb.narrow_origin_name = vname;
          scopes_.back()[vname] = nvb;
          bool ok_then = true;
          for (const auto &bs : s->body) {
            if (!check_stmt(bs.get())) { ok_then = false; break; }
          }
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
              var_binding evb = make_var_binding(other_tid, orig_mut, orig_borrow);
              evb.is_narrow_alias = true;
              evb.narrow_origin_name = vname;
              scopes_.back()[vname] = evb;
              bool ok_else = true;
              for (const auto &bs : s->else_body) {
                if (!check_stmt(bs.get())) { ok_else = false; break; }
              }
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
        if (vt.kind != sem_type_kind::variant_t) {
          fail(s->expr1->loc, "'match' subject must be a variant(...), got " + vt.name);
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
            var_binding avb = make_var_binding(arm_tid, orig_mut, orig_borrow);
            avb.is_narrow_alias = true;
            avb.narrow_origin_name = minfo.match_var;
            scopes_.back()[minfo.match_var] = avb;
          }
          bool ok_arm = true;
          for (const auto &bs : arm.body) {
            if (!check_stmt(bs.get())) { ok_arm = false; break; }
          }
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
        scopes_.back()[s->name] = make_var_binding(si.type_id, false);
        loop_depth_++;
        bool r = true;
        for (const auto &bs : s->body) {
          if (!check_stmt(bs.get())) { r = false; break; }
        }
        loop_depth_--;
        scopes_.pop_back();
        return r;
      }

      case stmt_kind::for_each: {
        // Compile-time unrolled `for const x in tup { ... }` (supports type-tuples & value-tuples!)
        if (s->is_const_for) {
          stmt_info finfo;
          std::string parent_sym = cur_fn_sym_;
          uint32_t fc_id = const_for_counter_++;

          // Case A: iterating a compile-time type-tuple (`Ts : vatypes` or `T : type` bound to `{T0, T1}`)
          bool is_type_tuple = false;
          uint32_t src_tid = 0;
          if (s->expr1->kind == expr_kind::ident && cur_ct_types_.count(s->expr1->text)) {
            src_tid = cur_ct_types_.at(s->expr1->text);
            if (res_.types[src_tid].kind != sem_type_kind::tuple_t) {
              fail(s->expr1->loc, "'for const' over type parameter requires a type tuple");
              return false;
            }
            is_type_tuple = true;
          } else {
            expr_info si = check_expr(s->expr1.get(), UINT32_MAX);
            if (!ok()) return false;
            src_tid = si.type_id;
            if (res_.types[src_tid].kind != sem_type_kind::tuple_t) {
              fail(s->expr1->loc, "'for const' requires a tuple (e.g. vaargs, args, or {a, b, ...})");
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
              scopes_.back()[s->name] = make_var_binding(fields[k].type_id, false);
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
        const auto &st = res_.types[si.type_id];
        uint32_t elem_tid = UINT32_MAX;
        if (st.kind == sem_type_kind::view_t || st.kind == sem_type_kind::array_t) {
          elem_tid = st.elem_type_id;
        } else if (!is_homogeneous_tuple(st, elem_tid)) {
          fail(s->expr1->loc, "'for x in ...' requires view(T), array(T, N), or homogeneous tuple");
          return false;
        }
        auto &info = res_.fn_stmt_info[cur_fn_sym_][s];
        info.iter_src_tid = si.type_id;
        info.iter_elem_tid = elem_tid;
        scopes_.emplace_back();
        scopes_.back()[s->name] = make_var_binding(elem_tid, false);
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

      case stmt_kind::with_stmt: {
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
        if (!cur_owner_class_.empty()) {
          const auto &ct = res_.types[named_types_.at(cur_owner_class_)];
          for (const auto &f : ct.fields) {
            if (f.name == e->text) {
              auto *tb = lookup_var("this");
              if (!tb || !tb->is_mut) {
                fail(e->loc, "cannot mutate field '" + e->text + "' through immutable 'this'");
                return false;
              }
              return true;
            }
          }
        }
        fail(e->loc, "unknown variable: " + e->text);
        return false;
      }
      if (vb->is_moved) {
        fail(e->loc, "use of moved variable '" + e->text + "'");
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
      expr_info base_i = check_expr(e->lhs.get(), UINT32_MAX);
      if (!ok()) return false;
      const auto &bt = res_.types[base_i.type_id];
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
      const auto &lt = res_.types[li.type_id];
      if (lt.kind == sem_type_kind::view_t) {
        if (!lt.is_mut_view) {
          fail(e->loc, "cannot mutate element through immutable " + lt.name);
          return false;
        }
        return true;
      }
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

      case expr_kind::string_lit:
        ei.type_id = intern_view_type(tid_u8_, false);
        return record_expr(e, ei);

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

      case expr_kind::ident: {
        auto *vb = lookup_var(e->text);
        if (vb) {
          if (vb->is_moved) {
            fail(e->loc, "use of moved variable '" + e->text + "'");
            return ei;
          }
          ei.type_id = vb->type_id;
          ei.is_const_int = vb->is_const_int;
          ei.const_int = vb->const_int;
          ei.is_const_float = vb->is_const_float;
          ei.const_float = vb->const_float;
          ei.is_const_bool = vb->is_const_bool;
          ei.const_bool = vb->const_bool;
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
              return record_expr(e, ei);
            }
          }
        }
        fail(e->loc, "unknown identifier: " + e->text);
        return ei;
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

        // Fixed array construction when expected_tid is array(T, N)
        if (expected_tid != UINT32_MAX && res_.types[expected_tid].kind == sem_type_kind::array_t) {
          const auto &at = res_.types[expected_tid];
          if (e->elems.empty()) {
            ei.type_id = expected_tid;
            ei.is_array_lit = true;
            return record_expr(e, ei);
          }
          if (e->elems.size() != at.array_len) {
            fail(e->loc, "array initializer length mismatch: expected " +
                         std::to_string(at.array_len) + ", got " + std::to_string(e->elems.size()));
            return ei;
          }
          for (size_t i = 0; i < e->elems.size(); ++i) {
            expr_info ai = check_expr(e->elems[i].get(), at.elem_type_id);
            if (!ok()) return ei;
            if (!types_assignable(ai.type_id, at.elem_type_id)) {
              fail(e->elems[i]->loc, "array element type mismatch");
              return ei;
            }
            if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, at.elem_type_id)) return ei;
          }
          ei.type_id = expected_tid;
          ei.is_array_lit = true;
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
          uint32_t dst_tid = (sub_exp != UINT32_MAX) ? sub_exp : ai.type_id;
          if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, dst_tid)) return ei;
          elem_tids.push_back(dst_tid);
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

      case expr_kind::is_type: {
        // `lhs is TargetType`:
        //   - runtime tag test if `lhs` has type `variant(...)`
        //   - compile-time bool if `lhs` is a `type` parameter, type name, or non-variant value!
        uint32_t lhs_tid = UINT32_MAX;
        bool lhs_is_type_param = false;
        if (e->lhs->kind == expr_kind::ident &&
            (cur_ct_types_.count(e->lhs->text) ||
             (!lookup_var(e->lhs->text) && (named_types_.count(e->lhs->text) || using_map_.count(e->lhs->text))))) {
          lhs_tid = resolve_expr_as_type(e->lhs.get());
          lhs_is_type_param = true;
        } else if (e->lhs->kind == expr_kind::type_value) {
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
        expr_info ri = check_expr(e->rhs.get(), tid_usize_);
        if (!ok()) return ei;
        if (ri.type_id != tid_usize_) {
          fail(e->rhs->loc, "index expression must be 'usize', got " + res_.types[ri.type_id].name);
          return ei;
        }
        const auto &lt = res_.types[li.type_id];
        uint32_t elem_tid = UINT32_MAX;
        if (lt.kind == sem_type_kind::view_t || lt.kind == sem_type_kind::array_t) {
          elem_tid = lt.elem_type_id;
        } else if (!is_homogeneous_tuple(lt, elem_tid)) {
          fail(e->loc, "cannot index into non-view / heterogeneous type " + lt.name);
          return ei;
        }
        ei.type_id = elem_tid;
        ei.target_elem_tid = elem_tid;
        return record_expr(e, ei);
      }

      case expr_kind::field: {
        // Compile-time `.len` on a type-tuple parameter (`Ts.len`)!
        if (e->text == "len" && e->lhs->kind == expr_kind::ident && cur_ct_types_.count(e->lhs->text)) {
          uint32_t ctid = cur_ct_types_.at(e->lhs->text);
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
        const auto &lt = res_.types[li.type_id];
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
        if (lt.kind != sem_type_kind::class_t && lt.kind != sem_type_kind::tuple_t &&
            lt.kind != sem_type_kind::view_t) {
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
        // 1. Method / built-in property call: obj.method(args...)
        if (e->lhs->kind == expr_kind::field) {
          expr_info obj_i = check_expr(e->lhs->lhs.get(), UINT32_MAX);
          if (!ok()) return ei;
          const auto &ot = res_.types[obj_i.type_id];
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

          // 1b. Built-in `v.slice(start, end)` on view(T) / view(mut T)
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
              bool pmov = (i < m.param_is_move.size()) && m.param_is_move[i];
              expr_info ai = check_expr(e->elems[i].get(), pt);
              if (!ok()) return ei;
              if (!types_assignable(ai.type_id, pt)) {
                fail(e->elems[i]->loc, "argument type mismatch calling '" + ifc.name + "::" + mname + "'");
                return ei;
              }
              if (pmut && !check_lvalue_mutable(e->elems[i].get())) return ei;
              if (pmov || (!pmut && !res_.types[pt].is_move_only)) {
                if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
              }
              bool by_ptr = pmut || (!pmov && res_.types[pt].is_move_only);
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
            std::string mkey = et.name + "::" + mname;
            auto mit = methods_.find(mkey);
            if (mit == methods_.end()) {
              fail(e->loc, "unknown method '" + mkey + "'");
              return ei;
            }
            res_.functions[mit->second].is_used = true;
            const auto sm = res_.functions[mit->second];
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
              if (sm.params[i + 1].is_mut && !check_lvalue_mutable(e->elems[i].get())) return ei;
              if (sm.params[i + 1].is_move || (!sm.params[i + 1].is_mut && !res_.types[pt].is_move_only)) {
                if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
              }
              bool by_ptr = sm.params[i + 1].is_mut ||
                            (!sm.params[i + 1].is_move && res_.types[pt].is_move_only);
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

          if (ot.kind != sem_type_kind::class_t) {
            fail(e->loc, "method call on non-class type " + ot.name);
            return ei;
          }
          std::string mkey = ot.name + "::" + mname;
          auto mit = methods_.find(mkey);
          if (mit == methods_.end()) {
            fail(e->loc, "unknown method '" + mkey + "'");
            return ei;
          }
          res_.functions[mit->second].is_used = true;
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
            if (!types_assignable(ai.type_id, pt)) {
              fail(e->elems[i]->loc, "argument type mismatch calling '" + mkey + "'");
              return ei;
            }
            if (sm.params[i + 1].is_mut && !check_lvalue_mutable(e->elems[i].get())) return ei;
            if (sm.params[i + 1].is_move || (!sm.params[i + 1].is_mut && !res_.types[pt].is_move_only)) {
              if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
            }
            bool by_ptr = sm.params[i + 1].is_mut ||
                          (!sm.params[i + 1].is_move && res_.types[pt].is_move_only);
            ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
            ei.runtime_arg_is_mut.push_back(by_ptr);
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

        // 2b. Built-in `sizeof(T)` and `alignof(T)`
        if (cname == "sizeof" || cname == "alignof") {
          if (e->elems.size() != 1) {
            fail(e->loc, cname + "(T) expects 1 type argument");
            return ei;
          }
          uint32_t ttid = resolve_expr_as_type(e->elems[0].get());
          if (!ok()) return ei;
          ei.type_id = tid_usize_;
          ei.is_const_int = true;
          ei.const_int = (cname == "sizeof") ? static_cast<int64_t>(res_.types[ttid].size)
                                             : static_cast<int64_t>(res_.types[ttid].align);
          ei.builtin = (cname == "sizeof") ? expr_builtin_op::sizeof_op : expr_builtin_op::alignof_op;
          return record_expr(e, ei);
        }

        // 2c. Explicit unsafe raw-pointer constructors: `unsafe_view(T, ptr, len)` / `unsafe_view_mut(T, ptr, len)`
        if (cname == "unsafe_view" || cname == "unsafe_view_mut") {
          if (e->elems.size() != 3) {
            fail(e->loc, cname + "(T, ptr, len) expects 3 arguments");
            return ei;
          }
          uint32_t elem_tid = resolve_expr_as_type(e->elems[0].get());
          if (!ok()) return ei;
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
          bool is_mut = (cname == "unsafe_view_mut");
          ei.type_id = intern_view_type(elem_tid, is_mut);
          ei.builtin = is_mut ? expr_builtin_op::unsafe_view_mut : expr_builtin_op::unsafe_view;
          ei.target_elem_tid = elem_tid;
          return record_expr(e, ei);
        }

        // 2d. Heap ownership constructors: `unique(T, init)` / `shared(T, init)`
        if (cname == "unique" || cname == "shared") {
          if (e->elems.size() != 2) {
            fail(e->loc, cname + "(T, init) expects 2 arguments");
            return ei;
          }
          uint32_t elem_tid = resolve_expr_as_type(e->elems[0].get());
          if (!ok()) return ei;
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
             res_.types[cast_tid].kind == sem_type_kind::bool_t ||
             res_.types[cast_tid].kind == sem_type_kind::pointer)) {
          if (e->elems.size() != 1) {
            fail(e->loc, "explicit cast '" + cname + "(...)' requires 1 argument");
            return ei;
          }
          expr_info ai = check_expr(e->elems[0].get(), UINT32_MAX);
          if (!ok()) return ei;
          bool ok_src = is_numeric_type(res_.types[ai.type_id].kind) ||
                        res_.types[ai.type_id].kind == sem_type_kind::bool_t ||
                        res_.types[ai.type_id].kind == sem_type_kind::pointer;
          if (!ok_src) {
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

        // 4. Template function call (`any`, `type`, `const`, interfaces, `as` in any order!)
        auto git = generic_fns_.find(cname);
        if (git != generic_fns_.end()) {
          if (!instantiate_and_check_template_call(*git->second, cname, e, expected_tid, ei)) {
            return ei;
          }
          return record_expr(e, ei);
        }

        // 5. Regular concrete function call
        auto fit = fn_by_name_.find(cname);
        if (fit == fn_by_name_.end()) {
          fail(e->loc, "unknown function: " + cname);
          return ei;
        }
        res_.functions[fit->second].is_used = true;
        const auto sf = res_.functions[fit->second];
        if (e->elems.size() != sf.params.size()) {
          fail(e->loc, "wrong argument count calling '" + cname + "'");
          return ei;
        }
        for (size_t i = 0; i < e->elems.size(); ++i) {
          uint32_t pt = sf.params[i].type_id;
          expr_info ai = check_expr(e->elems[i].get(), pt);
          if (!ok()) return ei;
          if (!types_assignable(ai.type_id, pt)) {
            fail(e->elems[i]->loc, "argument " + std::to_string(i) + " type mismatch calling '" +
                                   cname + "': expected " + res_.types[pt].name +
                                   ", got " + res_.types[ai.type_id].name);
            return ei;
          }
          if (sf.params[i].is_mut && !check_lvalue_mutable(e->elems[i].get())) return ei;
          if (sf.params[i].is_move || (!sf.params[i].is_mut && !res_.types[pt].is_move_only)) {
            if (!prepare_assignment_coercion(e->elems[i].get(), ai.type_id, pt)) return ei;
          }
          bool by_ptr = sf.params[i].is_mut ||
                        (!sf.params[i].is_move && res_.types[pt].is_move_only);
          ei.runtime_arg_indices.push_back(static_cast<uint32_t>(i));
          ei.runtime_arg_is_mut.push_back(by_ptr);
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

sema_result analyze_module(const module_ast &ast, bool include_tests, const sema_context &ctx) {
  analyzer a(ast, include_tests, ctx);
  return a.run();
}

} // namespace ta_comp
