// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "sema_internal.hpp"

namespace ta_comp {

void analyzer::compute_union_layout(sem_type &st) {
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


uint32_t analyzer::intern_fn_ptr_type(const std::vector<uint32_t> &params,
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


bool analyzer::is_derived_from(uint32_t derived_tid, uint32_t base_tid) const {
  uint32_t cur = res_.types[derived_tid].base_class_tid;
  while (cur != UINT32_MAX) {
    if (cur == base_tid) return true;
    cur = res_.types[cur].base_class_tid;
  }
  return false;
}


bool analyzer::lookup_class_method(uint32_t class_tid, const std::string &mname, size_t &out_idx, std::string &out_key) const {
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


void analyzer::compute_struct_layout(sem_type &st) {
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


bool analyzer::field_count(uint32_t tid, source_loc loc, int64_t &count) {
  const auto &t = res_.types[strip_ref(tid)];
  if (t.kind != sem_type_kind::tuple_t && t.kind != sem_type_kind::class_t) {
    fail(loc, "ta::lenof expects a class or tuple, got " + t.name);
    return false;
  }
  count = static_cast<int64_t>(t.fields.size());
  return true;
}


uint32_t analyzer::intern_tuple_type(const std::vector<uint32_t> &elem_tids) {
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
    if (!res_.types[et].can_default_construct) t.can_default_construct = false;
    if (res_.types[et].needs_drop) t.needs_drop = true;
    if (res_.types[et].drop_has_error) t.drop_has_error = true;
    if (res_.types[et].is_move_only) t.is_move_only = true;
    if (res_.types[et].move_deleted) t.move_deleted = true;
    if (res_.types[et].contains_ref) t.contains_ref = true;
  }
  uint32_t id = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(t));
  return id;
}


uint32_t analyzer::intern_named_tuple_type(const std::vector<uint32_t> &elem_tids,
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
    if (!res_.types[et].can_default_construct) t.can_default_construct = false;
    if (res_.types[et].needs_drop) t.needs_drop = true;
    if (res_.types[et].drop_has_error) t.drop_has_error = true;
    if (res_.types[et].is_move_only) t.is_move_only = true;
    if (res_.types[et].move_deleted) t.move_deleted = true;
    if (res_.types[et].contains_ref) t.contains_ref = true;
  }
  uint32_t id = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(t));
  return id;
}


uint32_t analyzer::tuple_type_for_class_or_tuple(uint32_t tid) {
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


uint32_t analyzer::intern_view_type(uint32_t elem_tid, bool is_mut) {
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


uint32_t analyzer::intern_ref_type(uint32_t elem_tid, bool is_mut) {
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


uint32_t analyzer::strip_ref(uint32_t tid) const {
  while (tid < res_.types.size() && res_.types[tid].kind == sem_type_kind::ref_t) {
    tid = res_.types[tid].elem_type_id;
  }
  return tid;
}


uint32_t analyzer::intern_array_type(uint32_t elem_tid, uint64_t len) {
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
    t.can_default_construct = res_.types[elem_tid].can_default_construct;
    t.needs_drop = res_.types[elem_tid].needs_drop;
    t.drop_has_error = res_.types[elem_tid].drop_has_error;
  }
  t.is_move_only = res_.types[elem_tid].is_move_only;
  t.contains_ref = len > 0 && res_.types[elem_tid].contains_ref;
  uint32_t id = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(t));
  return id;
}


uint32_t analyzer::intern_unique_type(uint32_t elem_tid) {
  for (uint32_t i = 0; i < res_.types.size(); ++i) {
    if (res_.types[i].kind == sem_type_kind::unique_t &&
        res_.types[i].elem_type_id == elem_tid) {
      return i;
    }
  }
  sem_type t;
  t.kind = sem_type_kind::unique_t;
  t.can_default_construct = false;
  t.elem_type_id = elem_tid;
  t.name = "unique " + res_.types[elem_tid].name;
  t.size = 16;
  t.align = 8;
  t.needs_drop = true;
  t.drop_has_error = res_.types[elem_tid].drop_has_error;
  t.is_move_only = true;
  t.contains_ref = res_.types[elem_tid].contains_ref;
  uint32_t id = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(t));
  return id;
}


uint32_t analyzer::intern_shared_type(uint32_t elem_tid, source_loc loc) {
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
  t.can_default_construct = false;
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
  t.contains_ref = res_.types[elem_tid].contains_ref;
  uint32_t id = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(t));
  return id;
}


uint32_t analyzer::register_sem_iface(const std::string &canon_name, const flat_iface &fi,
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


uint32_t analyzer::intern_runtime_iface_type(uint32_t iface_idx, uint8_t own) {
  for (uint32_t i = 0; i < res_.types.size(); ++i) {
    if (res_.types[i].kind == sem_type_kind::runtime_iface_t &&
        res_.types[i].runtime_iface_idx == iface_idx &&
        res_.types[i].runtime_own == own) {
      return i;
    }
  }
  sem_type t;
  t.kind = sem_type_kind::runtime_iface_t;
  t.can_default_construct = false;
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
  t.contains_ref = (own == TA_OWN_BORROW || own == TA_OWN_MUT_BORROW);
  uint32_t id = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(t));
  return id;
}


bool analyzer::iface_is_prefix(uint32_t parent_idx, uint32_t child_idx) const {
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


uint32_t analyzer::intern_fn_iface(const std::vector<uint32_t> &param_tids,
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


bool analyzer::is_canonical_fn_iface(uint32_t iface_idx) const {
  return iface_idx < res_.ifaces.size() &&
         res_.ifaces[iface_idx].name.rfind("__ta_fn", 0) == 0;
}


bool analyzer::class_matches_fn_iface(uint32_t class_tid, uint32_t iface_idx) const {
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


uint32_t analyzer::get_or_create_fn_functor_type(size_t fn_idx) {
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


bool analyzer::class_implements_iface_idx(uint32_t class_tid, uint32_t iface_idx) const {
  const auto &ct = res_.types[class_tid];
  if (ct.kind != sem_type_kind::class_t) return false;
  if (ct.implemented_ifaces.count(res_.ifaces[iface_idx].name) > 0) return true;
  return class_matches_fn_iface(class_tid, iface_idx);
}


bool analyzer::can_coerce_to_runtime_iface(uint32_t actual_tid, uint32_t target_tid) const {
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


uint32_t analyzer::ensure_witness(uint32_t class_tid, uint32_t iface_idx, source_loc loc) {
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
    const auto &params = res_.functions[midx].params;
    if (!rm.receiver_mut && !params.empty() && params[0].is_this && params[0].is_mut) {
      fail(loc, "mutating method '" + mkey + "' does not match interface '" + ifc.name + "'");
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


void analyzer::recompute_all_drop_props() {
  bool changed = true;
  while (changed) {
    changed = false;
    for (auto &t : res_.types) {
      bool nd = t.needs_drop;
      bool de = t.drop_has_error;
      bool mo = t.is_move_only;
      bool md = t.move_deleted;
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
          nd = de = mo = cr = md = false;
          cdc = true;
          for (const auto &f : t.fields) {
            md = md || res_.types[f.type_id].move_deleted;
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
            cdc = cdc || atid == tid_unit_;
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
          md != t.move_deleted || cdc != t.can_default_construct || cr != t.contains_ref) {
        t.move_deleted = md;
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


bool analyzer::type_is_swappable(uint32_t tid, int depth) const {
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


bool analyzer::validate_defaulted_special_ops() {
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


bool analyzer::validate_shared_types() {
  for (const auto &t : res_.types) {
    if (t.kind == sem_type_kind::shared_t && res_.types[t.elem_type_id].drop_has_error) {
      fail({}, "shared " + res_.types[t.elem_type_id].name +
               " is forbidden because destructor can return 'error'; use 'unique' instead");
      return false;
    }
  }
  return true;
}


bool analyzer::is_homogeneous_tuple(const sem_type &t, uint32_t &out_elem_tid) const {
  if (t.kind != sem_type_kind::tuple_t || t.fields.empty()) return false;
  uint32_t first = t.fields[0].type_id;
  for (size_t i = 1; i < t.fields.size(); ++i) {
    if (t.fields[i].type_id != first) return false;
  }
  out_elem_tid = first;
  return true;
}


uint32_t analyzer::intern_variant_type(const std::vector<uint32_t> &alts, source_loc loc) {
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
  t.can_default_construct = std::find(alts.begin(), alts.end(), tid_unit_) != alts.end();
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
    if (res_.types[atid].contains_ref) t.contains_ref = true;
  }

  uint32_t id = static_cast<uint32_t>(res_.types.size());
  res_.types.push_back(std::move(t));
  return id;
}


int analyzer::find_variant_alt(uint32_t variant_tid, uint32_t candidate_tid) const {
  const auto &vt = res_.types[variant_tid];
  if (vt.kind != sem_type_kind::variant_t) return -1;
  for (size_t i = 0; i < vt.variant_alts.size(); ++i) {
    if (vt.variant_alts[i] == candidate_tid) return static_cast<int>(i);
  }
  return -1;
}


int analyzer::find_variant_matching_alt(uint32_t variant_tid, uint32_t candidate_tid) const {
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


uint32_t analyzer::intern_flags_type(uint32_t enum_tid, source_loc loc) {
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


bool analyzer::type_forbids_pure_param(uint32_t tid) const {
  const auto &t = res_.types[tid];
  if (t.kind == sem_type_kind::pointer) return true;
  if (t.kind == sem_type_kind::view_t && t.is_mut_view) return true;
  if (t.kind == sem_type_kind::ref_t && t.is_mut_ref) return true;
  if (t.kind == sem_type_kind::runtime_iface_t && t.runtime_own == TA_OWN_MUT_BORROW) return true;
  return false;
}


bool analyzer::validate_pure_signature(const sem_fn &sf, source_loc loc) {
  if (!sf.is_pure) return true;
  for (const auto &p : sf.params) {
    if (p.is_this && p.is_mut) {
      fail(loc, "pure method '" + sf.source_name + "' cannot have a mutable receiver");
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


bool analyzer::types_assignable(uint32_t actual_tid, uint32_t expected_tid) const {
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
  if (et.kind == sem_type_kind::variant_t) {
    return find_variant_matching_alt(expected_tid, actual_tid) >= 0;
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
  return false;
}


bool analyzer::eval_static_int_expr(const expr *e,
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
      return false;
    }
    // A module constant, the module's own or an imported one (`lim::max_len`).
    if (auto mit = module_const_by_name_.find(e->text); mit != module_const_by_name_.end()) {
      const auto &mc = res_.module_consts[mit->second];
      if (!mc.is_array && mc.scalar.is_int) {
        out_val = mc.scalar.ival;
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


std::string analyzer::resolve_iface_type_name(
    const type_expr *te,
    const std::unordered_map<std::string, uint32_t> *ct_types,
    const std::unordered_map<std::string, ct_const_val> *ct_consts,
    bool fn_receiver_mut) {
  if (!te) return {};
  if (te->kind == type_expr_kind::named) {
    auto uit = using_map_.find(te->name);
    if (uit != using_map_.end() && uit->second &&
        (uit->second->kind == type_expr_kind::fn_iface_t ||
         uit->second->kind == type_expr_kind::named ||
         uit->second->kind == type_expr_kind::applied)) {
      return resolve_iface_type_name(uit->second, ct_types, ct_consts, fn_receiver_mut);
    }
    // Reached through an alias of a module: the interface itself, by its name in that module.
    auto fit = flat_ifaces_.find(te->name);
    if (fit != flat_ifaces_.end() && !fit->second.name.empty()) return fit->second.name;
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


std::string analyzer::instantiate_template_iface(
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
      ct_consts[tp.name] = {ctid, val, 0.0, val != 0, false, {}};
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


uint32_t analyzer::instantiate_template_class(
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
      ct_const_val cv{ctid, val, 0.0, val != 0, false, {}};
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


uint32_t analyzer::resolve_type(const type_expr *te, const std::string &self_class,
                      const std::unordered_map<std::string, uint32_t> *param_types,
                      int depth,
                      const std::unordered_map<std::string, uint32_t> *local_types,
                      const std::unordered_map<std::string, const type_expr *> *local_usings,
                      const std::unordered_map<std::string, uint32_t> *ct_types,
                      const std::unordered_map<std::string, ct_const_val> *ct_consts) {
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
            fail(te->loc, "expected type argument const for fn '" + te->name + "'");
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
              if (ok()) fail(te->loc, "expected compile-time value argument const for fn '" + te->name + "'");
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


bool analyzer::check_type_exportable(uint32_t tid, const std::string &ctx_name, bool is_c_abi,
                                     std::set<uint32_t> &seen) {
  if (seen.count(tid)) return true;
  seen.insert(tid);
  const auto &t = res_.types[tid];
  if (t.kind == sem_type_kind::fn_ptr_t && !is_c_abi) {
    fail({}, "cannot export '" + ctx_name + "' with fn_ptr outside abi(C)");
    return false;
  }
  if (t.kind == sem_type_kind::class_t && t.abi_profile == "native") {
    fail({}, "cannot export '" + ctx_name + "' using class '" + t.name + "' with abi(native)");
    return false;
  }
  if (t.kind == sem_type_kind::view_t || t.kind == sem_type_kind::array_t ||
      t.kind == sem_type_kind::unique_t || t.kind == sem_type_kind::shared_t || t.kind == sem_type_kind::ref_t) {
    return check_type_exportable(t.elem_type_id, ctx_name, is_c_abi, seen);
  }
  if (t.kind == sem_type_kind::variant_t) {
    for (uint32_t atid : t.variant_alts) {
      if (!check_type_exportable(atid, ctx_name, is_c_abi, seen)) return false;
    }
    return true;
  }
  if (t.kind == sem_type_kind::runtime_iface_t) {
    const auto &ifc = res_.ifaces[t.runtime_iface_idx];
    for (const auto &f : ifc.fields) {
      if (!check_type_exportable(f.type_id, ctx_name, is_c_abi, seen)) return false;
    }
    for (const auto &m : ifc.methods) {
      if (!check_type_exportable(m.ret_type, ctx_name, is_c_abi, seen)) return false;
      for (uint32_t pt : m.param_types) {
        if (!check_type_exportable(pt, ctx_name, is_c_abi, seen)) return false;
      }
    }
    return true;
  }
  if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t || t.kind == sem_type_kind::union_t) {
    for (const auto &f : t.fields) {
      if (!check_type_exportable(f.type_id, ctx_name, is_c_abi, seen)) return false;
    }
  }
  return true;
}


bool analyzer::verify_export_abis() {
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
    const bool is_c_abi = sf.export_abi == "C";
    if (!check_type_exportable(sf.ret_type_id, sf.source_name, is_c_abi, seen)) return false;
    for (const auto &p : sf.params) {
      if (!check_type_exportable(p.type_id, sf.source_name, is_c_abi, seen)) return false;
    }
  }
  return true;
}


bool analyzer::flatten_interface(const std::string &name, std::set<std::string> &visiting) {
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


bool analyzer::is_numeric_iface_name(const std::string &n) {
  return n == "number" || n == "integral" || n == "signed" || n == "unsigned" || n == "float";
}


bool analyzer::verify_class_implements_by_name(const std::string &cname,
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
    if ((!req_m.receiver_mut && !sm.params.empty() && sm.params[0].is_this && sm.params[0].is_mut) ||
        non_this_params != req_m.param_types || sm.ret_type_id != req_m.ret_type ||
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


bool analyzer::type_satisfies_constraint(uint32_t tid, const type_expr *constraint,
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


} // namespace ta_comp
