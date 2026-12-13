// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// The binary contracts (.taexp) of a module's export blocks, built from its declarations: by the
// module's own compilation, and by an importer that checks a contract presented for a block of a
// module it reads from source.

#include "export_contract.hpp"
#include "sema_internal.hpp"

#include <deque>

namespace ta_comp {

bool build_export_contracts(const sema_result &sema_, const std::string &target_triplet,
                            std::vector<emitted_export_block> &out_exps, std::string &out_err) {
  struct block_group {
    std::string abi = "std";
    std::vector<const sem_fn *> fns;
    std::set<uint32_t> user_tids;
    std::set<uint32_t> user_ifaces;
  };
  std::map<std::string, block_group> blocks;

  auto collect_iface_rec = [&](auto &self_type, auto &self_iface, uint32_t iidx, block_group &bg) -> void {
    if (bg.user_ifaces.count(iidx)) return;
    bg.user_ifaces.insert(iidx);
    const auto &ifc = sema_.ifaces[iidx];
    for (const auto &f : ifc.fields) {
      self_type(self_type, self_iface, f.type_id, bg);
    }
    for (const auto &m : ifc.methods) {
      self_type(self_type, self_iface, m.ret_type, bg);
      for (uint32_t pt : m.param_types) {
        self_type(self_type, self_iface, pt, bg);
      }
    }
  };

  auto collect_type_rec = [&](auto &self_type, auto &self_iface, uint32_t tid, block_group &bg) -> void {
    if (tid <= TA_TYPE_BUILTIN_MAX_DEFINED) return;
    const auto &t = sema_.types[tid];
    if (bg.user_tids.count(tid)) return;
    bg.user_tids.insert(tid);
    if (t.kind == sem_type_kind::view_t || t.kind == sem_type_kind::ref_t || t.kind == sem_type_kind::flags_t ||
        t.kind == sem_type_kind::array_t ||
        t.kind == sem_type_kind::unique_t || t.kind == sem_type_kind::shared_t) {
      self_type(self_type, self_iface, t.elem_type_id, bg);
    } else if (t.kind == sem_type_kind::runtime_iface_t) {
      self_iface(self_type, self_iface, t.runtime_iface_idx, bg);
    } else if (t.kind == sem_type_kind::variant_t) {
      for (uint32_t atid : t.variant_alts) {
        self_type(self_type, self_iface, atid, bg);
      }
    } else if (t.kind == sem_type_kind::fn_ptr_t) {
      self_type(self_type, self_iface, t.fn_ptr_ret, bg);
      for (uint32_t ptid : t.fn_ptr_params) {
        self_type(self_type, self_iface, ptid, bg);
      }
    } else if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t ||
               t.kind == sem_type_kind::union_t) {
      for (const auto &f : t.fields) {
        self_type(self_type, self_iface, f.type_id, bg);
      }
    }
  };

  // A block may consist solely of public errors. An imported v1 is another contract.
  auto public_error = [](const sem_error_def &e) {
    return !e.export_block.empty() && e.decl_module.empty() && e.decl_alias.empty();
  };
  for (const auto &e : sema_.errors) {
    if (public_error(e)) blocks.try_emplace(e.export_block);
  }

  for (uint32_t iidx = 0; iidx < sema_.ifaces.size(); ++iidx) {
    const auto &ifc = sema_.ifaces[iidx];
    if (!ifc.export_block.empty() && ifc.export_block != "ta_test") {
      auto &bg = blocks[ifc.export_block];
      collect_iface_rec(collect_type_rec, collect_iface_rec, iidx, bg);
    }
  }

  for (uint32_t tid = 0; tid < sema_.types.size(); ++tid) {
    const auto &t = sema_.types[tid];
    if (!t.export_block.empty() && t.export_block != "ta_test") {
      auto &bg = blocks[t.export_block];
      if (!t.abi_profile.empty() && t.abi_profile != "native") bg.abi = t.abi_profile;
      collect_type_rec(collect_type_rec, collect_iface_rec, tid, bg);
    }
  }

  for (const auto &mc : sema_.module_consts) {
    if (mc.export_block.empty()) continue;
    collect_type_rec(collect_type_rec, collect_iface_rec, mc.type_id, blocks[mc.export_block]);
  }

  for (const auto &sf : sema_.functions) {
    if (sf.export_block.empty() || sf.is_test || sf.export_block == "ta_test") continue;
    auto &bg = blocks[sf.export_block];
    if (!sf.export_abi.empty()) bg.abi = sf.export_abi;
    bg.fns.push_back(&sf);
    collect_type_rec(collect_type_rec, collect_iface_rec, sf.ret_type_id, bg);
    for (const auto &p : sf.params) {
      collect_type_rec(collect_type_rec, collect_iface_rec, p.type_id, bg);
    }
  }

  for (const auto &[blk_name, bg] : blocks) {
    // Sort user interfaces canonically by export name -> wire iface_idx = 0..K-1
    std::vector<std::pair<std::string, uint32_t>> named_ifaces;
    for (uint32_t iidx : bg.user_ifaces) {
      const auto &ifc = sema_.ifaces[iidx];
      std::string ename = ifc.export_name.empty() ? ifc.name : ifc.export_name;
      named_ifaces.push_back({ename, iidx});
    }
    std::sort(named_ifaces.begin(), named_ifaces.end(),
              [](const auto &a, const auto &b) { return a.first < b.first; });
    std::unordered_map<uint32_t, uint32_t> local_iface_to_wire;
    for (size_t i = 0; i < named_ifaces.size(); ++i) {
      local_iface_to_wire[named_ifaces[i].second] = static_cast<uint32_t>(i);
    }

    // Sort user types canonically by export name -> TypeId = TA_TYPE_USER_BASE + i
    std::vector<std::pair<std::string, uint32_t>> named_types;
    for (uint32_t tid : bg.user_tids) {
      const auto &t = sema_.types[tid];
      std::string ename = t.export_name.empty() ? t.name : t.export_name;
      named_types.push_back({ename, tid});
    }
    std::sort(named_types.begin(), named_types.end(),
              [](const auto &a, const auto &b) { return a.first < b.first; });

    std::unordered_map<uint32_t, uint32_t> local_to_wire;
    for (size_t i = 0; i < named_types.size(); ++i) {
      local_to_wire[named_types[i].second] = TA_TYPE_USER_BASE + static_cast<uint32_t>(i);
    }

    auto map_tid = [&](uint32_t ltid) -> uint32_t {
      if (ltid <= TA_TYPE_BUILTIN_MAX_DEFINED) return ltid;
      return local_to_wire.at(ltid);
    };

    // Field defaults as ConstDef entries (1-based). A default is recorded when it folds to a
    // constant: bool, integer, enum value, float, null, no-error, byte string, or a class,
    // tuple or array initializer of such values. Other defaults run code and cannot cross a
    // binary contract.
    std::vector<ta_const_spec_t> const_specs;
    std::deque<std::vector<ta_const_elem_spec_t>> const_elem_storage;
    std::deque<std::string> const_text_storage;
    std::string const_err;
    auto encode_const = [&](auto &self, const expr *e, uint32_t ltid,
                            const std::unordered_map<const expr *, expr_info> &infos) -> uint32_t {
      const auto &t = sema_.types[ltid];
      ta_const_spec_t cs{};
      cs.type_id = map_tid(ltid);
      const bool agg_type = t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t ||
                            t.kind == sem_type_kind::array_t;
      if (agg_type && (e->kind == expr_kind::tuple_lit || e->kind == expr_kind::type_ctor)) {
        auto &elems = const_elem_storage.emplace_back();
        for (size_t j = 0; j < e->elems.size(); ++j) {
          const std::string name = j < e->elem_names.size() ? e->elem_names[j] : std::string();
          uint32_t etid = UINT32_MAX;
          if (t.kind == sem_type_kind::array_t) {
            etid = t.elem_type_id;
          } else if (!name.empty()) {
            for (const auto &f : t.fields) {
              if (f.name == name) etid = f.type_id;
            }
          } else if (j < t.fields.size()) {
            etid = t.fields[j].type_id;
          }
          if (etid == UINT32_MAX || e->elems[j]->kind == expr_kind::spread) {
            const_err = "an initializer element of " + t.name;
            return 0;
          }
          uint32_t ref = self(self, e->elems[j].get(), etid, infos);
          if (!ref) return 0;
          if (!name.empty()) const_text_storage.push_back(name);
          elems.push_back({name.empty() ? nullptr : const_text_storage.back().c_str(), ref});
        }
        cs.kind = TA_CONST_AGG;
        cs.elems = elems.empty() ? nullptr : elems.data();
        cs.elem_count = static_cast<uint32_t>(elems.size());
      } else {
        auto it = infos.find(e);
        if (it == infos.end()) {
          const_err = "a value of " + t.name;
          return 0;
        }
        const auto &ei = it->second;
        const sem_type_kind k = t.kind == sem_type_kind::flags_t ? sema_.types[t.underlying_tid].kind : t.kind;
        const bool wide = k == sem_type_kind::i128 || k == sem_type_kind::u128;
        if (k == sem_type_kind::bool_t && ei.is_const_bool) {
          cs.kind = TA_CONST_INT;
          cs.bits = ei.const_bool ? 1u : 0u;
        } else if (!wide && (is_int_type(k) || k == sem_type_kind::enum_t || k == sem_type_kind::error_t) &&
                   ei.is_const_int && (k != sem_type_kind::error_t || ei.const_int == 0)) {
          cs.kind = TA_CONST_INT;
          cs.bits = static_cast<uint64_t>(ei.const_int);
        } else if (k == sem_type_kind::pointer && e->kind == expr_kind::null_lit) {
          cs.kind = TA_CONST_INT;
          cs.bits = 0;
        } else if (is_float_type(k) && ei.is_const_float && std::isfinite(ei.const_float)) {
          cs.kind = TA_CONST_FLOAT;
          std::memcpy(&cs.bits, &ei.const_float, sizeof(cs.bits));
        } else if (k == sem_type_kind::view_t && !t.is_mut_view && sema_.types[t.elem_type_id].kind == sem_type_kind::u8 &&
                   ei.is_const_str) {
          const_text_storage.push_back(ei.const_str);
          cs.kind = TA_CONST_BYTES;
          cs.bytes = reinterpret_cast<const uint8_t *>(const_text_storage.back().data());
          cs.len = static_cast<uint32_t>(const_text_storage.back().size());
        } else {
          const_err = "a value of " + t.name;
          return 0;
        }
      }
      const_specs.push_back(cs);
      return static_cast<uint32_t>(const_specs.size());
    };

    std::vector<std::vector<ta_type_field_spec_t>> field_storage(named_types.size());
    std::vector<std::vector<uint32_t>> alt_storage(named_types.size());
    std::vector<std::vector<ta_fn_param_spec_t>> fnptr_param_storage(named_types.size());
    std::vector<std::vector<ta_enum_variant_spec_t>> variant_storage(named_types.size());
    std::vector<std::vector<uint32_t>> impl_storage(named_types.size());
    std::vector<ta_type_spec_t> type_specs(named_types.size());
    for (size_t i = 0; i < named_types.size(); ++i) {
      const auto &t = sema_.types[named_types[i].second];
      ta_type_spec_t ts{};
      ts.name = named_types[i].first.c_str();
      if (t.kind == sem_type_kind::enum_t) {
        auto &vs = variant_storage[i];
        vs.reserve(t.enum_variants.size());
        for (const auto &v : t.enum_variants) {
          vs.push_back({v.name.c_str(), static_cast<uint64_t>(v.value), static_cast<uint8_t>(v.is_composite_mask ? 1 : 0)});
        }
        ts.kind = TA_TYPE_KIND_ENUM;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.elem_type_id = map_tid(t.underlying_tid);
        ts.enum_flags = t.is_flags_enum ? TA_ENUM_FLAG_FLAGS : 0;
        ts.variants = vs.empty() ? nullptr : vs.data();
        ts.variant_count = static_cast<uint32_t>(vs.size());
      } else if (t.kind == sem_type_kind::flags_t) {
        ts.kind = TA_TYPE_KIND_FLAGS;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.elem_type_id = map_tid(t.elem_type_id);
      } else if (t.kind == sem_type_kind::view_t) {
        ts.kind = TA_TYPE_KIND_VIEW;
        ts.size = 16;
        ts.align = 8;
        ts.elem_type_id = map_tid(t.elem_type_id);
        ts.is_mut = t.is_mut_view ? 1 : 0;
      } else if (t.kind == sem_type_kind::ref_t) {
        ts.kind = TA_TYPE_KIND_REF;
        ts.size = 8;
        ts.align = 8;
        ts.elem_type_id = map_tid(t.elem_type_id);
        ts.is_mut = t.is_mut_ref ? 1 : 0;
      } else if (t.kind == sem_type_kind::array_t) {
        ts.kind = TA_TYPE_KIND_ARRAY;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.elem_type_id = map_tid(t.elem_type_id);
        ts.array_len = t.array_len;
      } else if (t.kind == sem_type_kind::fn_ptr_t) {
        auto &fps = fnptr_param_storage[i];
        fps.reserve(t.fn_ptr_params.size());
        for (size_t pi = 0; pi < t.fn_ptr_params.size(); ++pi) {
          bool pm = (pi < t.fn_ptr_param_mut.size() && t.fn_ptr_param_mut[pi]);
          fps.push_back({map_tid(t.fn_ptr_params[pi]),
                         static_cast<uint8_t>(pm ? TA_PASS_MUT_VALUE : TA_PASS_VALUE)});
        }
        ts.kind = TA_TYPE_KIND_FN_PTR;
        ts.size = 8;
        ts.align = 8;
        ts.fn_ret_tid = map_tid(t.fn_ptr_ret);
        ts.fn_params = fps.empty() ? nullptr : fps.data();
        ts.fn_param_cnt = static_cast<uint32_t>(fps.size());
      } else if (t.kind == sem_type_kind::unique_t) {
        ts.kind = TA_TYPE_KIND_UNIQUE;
        ts.size = 16;
        ts.align = 8;
        ts.elem_type_id = map_tid(t.elem_type_id);
      } else if (t.kind == sem_type_kind::shared_t) {
        ts.kind = TA_TYPE_KIND_SHARED;
        ts.size = 8;
        ts.align = 8;
        ts.elem_type_id = map_tid(t.elem_type_id);
      } else if (t.kind == sem_type_kind::runtime_iface_t) {
        ts.kind = TA_TYPE_KIND_RUNTIME_IFACE;
        ts.size = 16;
        ts.align = 8;
        ts.iface_idx = local_iface_to_wire.at(t.runtime_iface_idx);
        ts.ownership = t.runtime_own;
      } else if (t.kind == sem_type_kind::variant_t) {
        auto &as = alt_storage[i];
        as.reserve(t.variant_alts.size());
        for (uint32_t atid : t.variant_alts) as.push_back(map_tid(atid));
        ts.kind = TA_TYPE_KIND_VARIANT;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.tag_bytes = t.variant_tag_bytes;
        ts.payload_off = t.variant_payload_off;
        ts.alt_type_ids = as.empty() ? nullptr : as.data();
        ts.alt_count = static_cast<uint32_t>(as.size());
      } else if (t.kind == sem_type_kind::union_t) {
        auto &fs = field_storage[i];
        fs.reserve(t.fields.size());
        for (const auto &f : t.fields) {
          fs.push_back({f.name.c_str(), map_tid(f.type_id), 0, 0});
        }
        ts.kind = TA_TYPE_KIND_UNION;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.fields = fs.empty() ? nullptr : fs.data();
        ts.field_count = static_cast<uint32_t>(fs.size());
      } else {
        auto &fs = field_storage[i];
        fs.reserve(t.fields.size());
        const auto infos = sema_.fn_expr_info.find("__field_defaults__" + t.name);
        for (const auto &f : t.fields) {
          uint32_t dflt = 0;
          if (t.kind == sem_type_kind::class_t && f.default_expr) {
            if (infos != sema_.fn_expr_info.end()) dflt = encode_const(encode_const, f.default_expr, f.type_id, infos->second);
            if (!dflt) {
              out_err = std::to_string(f.default_expr->loc.line) + ":" + std::to_string(f.default_expr->loc.col) +
                        ": default of field '" + f.name + "' of exported class '" + named_types[i].first +
                        "' is not a constant that a binary contract can carry" +
                        (const_err.empty() ? std::string() : " (" + const_err + ")");
              return false;
            }
          }
          fs.push_back({t.kind == sem_type_kind::class_t ? f.name.c_str() : "",
                        map_tid(f.type_id), f.offset, dflt});
        }
        ts.kind = (t.kind == sem_type_kind::class_t) ? TA_TYPE_KIND_CLASS : TA_TYPE_KIND_TUPLE;
        if (t.kind == sem_type_kind::class_t) {
          // The interfaces of the block it implements, by wire index.
          auto &is = impl_storage[i];
          for (uint32_t iidx = 0; iidx < sema_.ifaces.size(); ++iidx) {
            auto wit = local_iface_to_wire.find(iidx);
            if (wit != local_iface_to_wire.end() && t.implemented_ifaces.count(sema_.ifaces[iidx].name)) {
              is.push_back(wit->second);
            }
          }
          std::sort(is.begin(), is.end());
          ts.impl_ifaces = is.empty() ? nullptr : is.data();
          ts.impl_iface_count = static_cast<uint32_t>(is.size());
        }
        ts.abi_profile = (t.kind == sem_type_kind::class_t && !t.abi_profile.empty())
                             ? t.abi_profile.c_str()
                             : nullptr;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.fields = fs.empty() ? nullptr : fs.data();
        ts.field_count = static_cast<uint32_t>(fs.size());
      }
      type_specs[i] = ts;
    }

    std::vector<std::vector<ta_iface_field_spec_t>> if_field_storage(named_ifaces.size());
    std::vector<std::vector<ta_iface_method_spec_t>> if_method_storage(named_ifaces.size());
    std::vector<std::vector<std::vector<ta_fn_param_spec_t>>> if_mparam_storage(named_ifaces.size());
    std::vector<ta_iface_spec_t> iface_specs(named_ifaces.size());
    for (size_t i = 0; i < named_ifaces.size(); ++i) {
      const auto &ifc = sema_.ifaces[named_ifaces[i].second];
      auto &ifs = if_field_storage[i];
      ifs.reserve(ifc.fields.size());
      for (const auto &f : ifc.fields) {
        ifs.push_back({f.name.c_str(), map_tid(f.type_id), static_cast<uint8_t>(f.is_mut ? 1 : 0)});
      }
      auto &ims = if_method_storage[i];
      auto &imps = if_mparam_storage[i];
      ims.reserve(ifc.methods.size());
      imps.resize(ifc.methods.size());
      for (size_t m = 0; m < ifc.methods.size(); ++m) {
        const auto &meth = ifc.methods[m];
        auto &ps = imps[m];
        ps.reserve(meth.param_types.size());
        for (size_t p = 0; p < meth.param_types.size(); ++p) {
          bool pmut = (p < meth.param_is_mut.size()) && meth.param_is_mut[p];
          bool pcop = (p < meth.param_is_copy.size()) && meth.param_is_copy[p];
          bool pmov = (p < meth.param_is_move.size()) && meth.param_is_move[p];
          uint8_t pm = pcop ? TA_PASS_COPY
                            : (pmut ? TA_PASS_MUT_VALUE
                                    : (pmov ? TA_PASS_MOVE : TA_PASS_VALUE));
          ps.push_back({map_tid(meth.param_types[p]), pm});
        }
        ta_iface_method_spec_t ms{};
        ms.name = meth.name.c_str();
        ms.receiver_mode = meth.receiver_mut ? TA_PASS_MUT_VALUE : TA_PASS_VALUE;
        ms.ret_type_id = map_tid(meth.ret_type);
        ms.params = ps.empty() ? nullptr : ps.data();
        ms.param_count = static_cast<uint32_t>(ps.size());
        ims.push_back(ms);
      }
      ta_iface_spec_t is{};
      is.name = named_ifaces[i].first.c_str();
      is.fields = ifs.empty() ? nullptr : ifs.data();
      is.field_count = static_cast<uint32_t>(ifs.size());
      is.methods = ims.empty() ? nullptr : ims.data();
      is.method_count = static_cast<uint32_t>(ims.size());
      iface_specs[i] = is;
    }

    std::vector<std::vector<ta_fn_param_spec_t>> param_storage(bg.fns.size());
    std::vector<ta_fn_spec_t> fn_specs(bg.fns.size());
    for (size_t i = 0; i < bg.fns.size(); ++i) {
      const sem_fn *sf = bg.fns[i];
      auto &ps = param_storage[i];
      ps.reserve(sf->params.size());
      for (const auto &p : sf->params) {
        uint8_t pm = p.is_copy ? TA_PASS_COPY
                               : (p.is_mut ? TA_PASS_MUT_VALUE
                                           : (p.is_move ? TA_PASS_MOVE : TA_PASS_VALUE));
        ps.push_back({map_tid(p.type_id), pm});
      }
      ta_fn_spec_t fs{};
      fs.name = sf->export_name.c_str();
      fs.calling_conv = nullptr;
      fs.flags = (sf->is_pure ? TA_FN_FLAG_PURE : 0) |
                 (sf->is_unsafe ? TA_FN_FLAG_UNSAFE_BOUNDARY : 0) |
                 (sf->is_method_export ? TA_FN_FLAG_METHOD : 0);
      fs.ret_type_id = map_tid(sf->ret_type_id);
      fs.params = ps.empty() ? nullptr : ps.data();
      fs.param_count = static_cast<uint32_t>(ps.size());
      fn_specs[i] = fs;
    }

    std::vector<const char *> pub_errs;
    for (const auto &ed : sema_.errors) {
      if (public_error(ed) && ed.export_block == blk_name) pub_errs.push_back(ed.path.c_str());
    }

    // Exported module constants: their values join the ConstDef table, named by ValueDef.
    std::vector<ta_value_spec_t> value_specs;
    for (const auto &mc : sema_.module_consts) {
      if (mc.export_block != blk_name) continue;
      auto encode_elem = [&](const sem_const_elem &ce, uint32_t ltid) -> uint32_t {
        const auto &t = sema_.types[ltid];
        const sem_type_kind k = t.kind == sem_type_kind::flags_t ? sema_.types[t.underlying_tid].kind : t.kind;
        ta_const_spec_t cs{};
        cs.type_id = map_tid(ltid);
        if (ce.is_bool) {
          cs.kind = TA_CONST_INT;
          cs.bits = ce.bval ? 1u : 0u;
        } else if (ce.is_int && k != sem_type_kind::i128 && k != sem_type_kind::u128) {
          cs.kind = TA_CONST_INT;
          cs.bits = static_cast<uint64_t>(ce.ival);
        } else if (ce.is_float && std::isfinite(ce.fval)) {
          cs.kind = TA_CONST_FLOAT;
          std::memcpy(&cs.bits, &ce.fval, sizeof(cs.bits));
        } else if (ce.is_str && k == sem_type_kind::view_t && !t.is_mut_view &&
                   sema_.types[t.elem_type_id].kind == sem_type_kind::u8) {
          const_text_storage.push_back(ce.sval);
          cs.kind = TA_CONST_BYTES;
          cs.bytes = reinterpret_cast<const uint8_t *>(const_text_storage.back().data());
          cs.len = static_cast<uint32_t>(const_text_storage.back().size());
        } else {
          return 0;
        }
        const_specs.push_back(cs);
        return static_cast<uint32_t>(const_specs.size());
      };
      uint32_t ref = 0;
      if (mc.is_array) {
        const uint32_t etid = sema_.types[mc.type_id].elem_type_id;
        auto &elems = const_elem_storage.emplace_back();
        bool all = true;
        for (const auto &ce : mc.array_elems) {
          const uint32_t r = encode_elem(ce, etid);
          if (!r) { all = false; break; }
          elems.push_back({nullptr, r});
        }
        if (all) {
          ta_const_spec_t cs{};
          cs.kind = TA_CONST_AGG;
          cs.type_id = map_tid(mc.type_id);
          cs.elems = elems.empty() ? nullptr : elems.data();
          cs.elem_count = static_cast<uint32_t>(elems.size());
          const_specs.push_back(cs);
          ref = static_cast<uint32_t>(const_specs.size());
        }
      } else {
        ref = encode_elem(mc.scalar, mc.type_id);
      }
      if (!ref) {
        out_err = "constant '" + mc.source_name + "' of export '" + blk_name + "' (" + sema_.types[mc.type_id].name +
                  ") cannot cross a binary contract";
        return false;
      }
      value_specs.push_back({mc.source_name.c_str(), ref});
    }

    ta_export_build_input_t ein{};
    ein.target_triplet = target_triplet.c_str();
    ein.abi_profile = bg.abi.c_str();
    ein.target_cc = TA_CC_SYSV_AMD64;
    ein.types = type_specs.empty() ? nullptr : type_specs.data();
    ein.type_count = static_cast<uint32_t>(type_specs.size());
    ein.fns = fn_specs.empty() ? nullptr : fn_specs.data();
    ein.fn_count = static_cast<uint32_t>(fn_specs.size());
    ein.pub_errors = pub_errs.empty() ? nullptr : pub_errs.data();
    ein.pub_error_count = static_cast<uint32_t>(pub_errs.size());
    ein.ifaces = iface_specs.empty() ? nullptr : iface_specs.data();
    ein.iface_count = static_cast<uint32_t>(iface_specs.size());
    ein.consts = const_specs.empty() ? nullptr : const_specs.data();
    ein.const_count = static_cast<uint32_t>(const_specs.size());
    ein.values = value_specs.empty() ? nullptr : value_specs.data();
    ein.value_count = static_cast<uint32_t>(value_specs.size());

    ta_buf_t ebuf{};
    uint8_t api_hash[TA_HASH_SIZE]{};
    ta_status_t st = ta_build_export_block(&ein, &ebuf, api_hash);
    if (st != TA_OK) {
      out_err = "failed to build .taexp for export '" + blk_name + "': " + ta_status_str(st);
      return false;
    }

    // Self-verify canonical TAEX
    ta_export_view_t vchk{};
    st = ta_parse_export_block(ebuf.data, ebuf.len, &vchk);
    ta_export_view_free(&vchk);
    if (st != TA_OK) {
      ta_buf_free(&ebuf);
      out_err = "emitted .taexp for '" + blk_name + "' failed self-verification: " + ta_status_str(st);
      return false;
    }

    emitted_export_block eb;
    eb.block_name = blk_name;
    eb.abi_profile = bg.abi;
    eb.taexp_bytes.assign(ebuf.data, ebuf.data + ebuf.len);
    std::memcpy(eb.api_hash.data(), api_hash, TA_HASH_SIZE);
    ta_buf_free(&ebuf);
    out_exps.push_back(std::move(eb));
  }
  return true;
}

} // namespace ta_comp
