// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "mir_borrow.hpp"
#include "mir_dataflow.hpp"

#include <algorithm>
#include <deque>
#include <map>
#include <set>
#include <sstream>
#include <tuple>

namespace ta_comp::mir {

namespace {

// A value that may hold references (and so any kind of loan).
bool holds_refs(const sema_result &sema, uint32_t tid) {
  if (tid >= sema.types.size()) return false;
  const auto &t = sema.types[tid];
  switch (t.kind) {
    case sem_type_kind::ref_t:
    case sem_type_kind::view_t:
    case sem_type_kind::runtime_iface_t:
      return true;
    default:
      return t.contains_ref;
  }
}

// ... or an owner, which may hold the lease of the allocator it came from.
bool may_hold_loans(const sema_result &sema, uint32_t tid) {
  return holds_refs(sema, tid) || (tid < sema.types.size() && sema.types[tid].needs_drop);
}

// What memory of type `tid` can keep a reference to: each (pointee type, is mutable) of the refs
// and views it holds, through its fields, elements, alternatives and what it owns. `any` is set
// when it holds something whose pointee is not known (an interface object, a raw pointer).
struct held_refs {
  std::vector<std::pair<uint32_t, bool>> to;
  bool any = false;
};

void collect_held(const sema_result &sema, uint32_t tid, held_refs &out, std::set<uint32_t> &seen) {
  if (tid >= sema.types.size() || !seen.insert(tid).second) return;
  const auto &t = sema.types[tid];
  switch (t.kind) {
    case sem_type_kind::ref_t: out.to.push_back({t.elem_type_id, t.is_mut_ref}); return;
    case sem_type_kind::view_t: out.to.push_back({t.elem_type_id, t.is_mut_view}); return;
    case sem_type_kind::runtime_iface_t:
    case sem_type_kind::pointer:
    case sem_type_kind::fn_ptr_t: out.any = true; return;
    case sem_type_kind::array_t:
    case sem_type_kind::unique_t:
    case sem_type_kind::shared_t: collect_held(sema, t.elem_type_id, out, seen); return;
    case sem_type_kind::variant_t:
      for (uint32_t a : t.variant_alts) collect_held(sema, a, out, seen);
      return;
    case sem_type_kind::class_t:
    case sem_type_kind::union_t:
    case sem_type_kind::tuple_t:
      if (t.has_ref_capture) out.any = true;
      for (const auto &f : t.fields) collect_held(sema, f.type_id, out, seen);
      return;
    default: return;
  }
}

// Whether a reference to memory of type `inner` can be made from one to `outer`: the same type,
// or a field, element or alternative inside it.
bool derivable(const sema_result &sema, uint32_t outer, uint32_t inner, std::set<uint32_t> &seen) {
  if (outer == inner) return true;
  if (outer >= sema.types.size() || !seen.insert(outer).second) return false;
  const auto &t = sema.types[outer];
  switch (t.kind) {
    case sem_type_kind::array_t:
    case sem_type_kind::unique_t:
    case sem_type_kind::shared_t: return derivable(sema, t.elem_type_id, inner, seen);
    case sem_type_kind::variant_t:
      for (uint32_t a : t.variant_alts) {
        if (derivable(sema, a, inner, seen)) return true;
      }
      return false;
    case sem_type_kind::class_t:
    case sem_type_kind::union_t:
    case sem_type_kind::tuple_t:
      for (const auto &f : t.fields) {
        if (derivable(sema, f.type_id, inner, seen)) return true;
      }
      return false;
    default: return false;
  }
}

// Whether memory of type `holder` can keep a reference to `pointee` taken for writing (`mut`) or
// for reading. A pointee that holds references itself may pass them on: that counts as yes.
bool can_keep(const sema_result &sema, uint32_t holder, uint32_t pointee, bool mut) {
  if (holds_refs(sema, pointee)) return true;
  held_refs h;
  std::set<uint32_t> seen;
  collect_held(sema, holder, h, seen);
  if (h.any) return true;
  for (const auto &[to, to_mut] : h.to) {
    if (to_mut && !mut) continue;
    std::set<uint32_t> s2;
    if (derivable(sema, pointee, to, s2)) return true;
  }
  return false;
}

bool is_borrow_type(const sema_result &sema, uint32_t tid) {
  if (tid >= sema.types.size()) return false;
  auto k = sema.types[tid].kind;
  return k == sem_type_kind::ref_t || k == sem_type_kind::view_t || k == sem_type_kind::runtime_iface_t;
}

// A projection as the analysis sees it: `ptr` when it leaves the memory of what it projects
// (a deref, the data of a view, an element of a view).
struct pelem {
  proj_kind kind = proj_kind::field;
  uint32_t a = 0;
  uint64_t c = 0;
  bool ptr = false;
};

using ppath = std::vector<pelem>;

bool has_ptr_from(const ppath &pr, size_t from) {
  for (size_t i = from; i < pr.size(); ++i) {
    if (pr[i].ptr) return true;
  }
  return false;
}

// Whether the common prefix of two paths may denote the same memory.
bool same_prefix(const ppath &a, const ppath &b, size_t n) {
  for (size_t i = 0; i < n; ++i) {
    const auto &x = a[i];
    const auto &y = b[i];
    if (x.kind == proj_kind::index || y.kind == proj_kind::index) continue;
    if (x.kind != y.kind) continue;
    switch (x.kind) {
      case proj_kind::field:
        if (x.a != y.a) return false;
        break;
      case proj_kind::const_index:
        if (x.c != y.c) return false;
        break;
      case proj_kind::dyn_field:
        if (x.a != y.a || x.c != y.c) return false;
        break;
      default:
        break; // deref / view_data: the same pointer; union fields and alternatives share bytes
    }
  }
  return true;
}

struct pending_access {
  place p;
  access_kind a;
  bool after;
  source_loc loc;
  uint32_t point;
};

struct value {
  std::vector<uint32_t> origins;
  std::vector<uint32_t> down; // through a shared reborrow: mutable loans arrive shared
  std::vector<uint32_t> allocators;
  std::vector<uint32_t> loans;

  void add(const value &o) {
    origins.insert(origins.end(), o.origins.begin(), o.origins.end());
    down.insert(down.end(), o.down.begin(), o.down.end());
    allocators.insert(allocators.end(), o.allocators.begin(), o.allocators.end());
    loans.insert(loans.end(), o.loans.begin(), o.loans.end());
  }
  bool empty() const { return origins.empty() && down.empty() && allocators.empty() && loans.empty(); }
};

// Places of a body, normalized.
class place_info {
public:
  place_info(const sema_result &sema, const body &b) : sema_(sema), b_(b) {}

  ppath norm(const place &p) const {
    ppath out;
    uint32_t ty = UINT32_MAX;
    if (p.base == base_kind::local && p.index < b_.locals.size()) {
      ty = b_.locals[p.index].type_id;
    } else {
      place base;
      base.base = p.base;
      base.index = p.index;
      ty = place_type(b_, sema_, base);
    }
    for (const auto &e : p.proj) {
      bool view = ty < sema_.types.size() && sema_.types[ty].kind == sem_type_kind::view_t;
      if (e.kind != proj_kind::upcast) {
        pelem x;
        x.kind = e.kind;
        x.a = e.a;
        x.c = e.c;
        // The payload of `unique` / `shared` belongs to the owner: replacing or dropping it ends it.
        const bool owner = ty < sema_.types.size() && (sema_.types[ty].kind == sem_type_kind::unique_t ||
                                                       sema_.types[ty].kind == sem_type_kind::shared_t);
        x.ptr = (e.kind == proj_kind::deref && !owner) || e.kind == proj_kind::view_data ||
                ((e.kind == proj_kind::index || e.kind == proj_kind::const_index) && view) ||
                (e.kind == proj_kind::field && ref_capture(ty, e.a));
        out.push_back(x);
      }
      ty = e.type_id;
    }
    return out;
  }

  std::string key(const place &p) const {
    std::string k = std::to_string(static_cast<int>(p.base)) + ":" + std::to_string(p.index);
    for (const auto &e : norm(p)) {
      k += "/" + std::to_string(static_cast<int>(e.kind)) + "," + std::to_string(e.a) + "," + std::to_string(e.c);
    }
    return k;
  }

  bool through_ptr(const place &p) const { return has_ptr_from(norm(p), 0); }

  // A field of a lambda that holds the address of a captured place.
  bool ref_capture(uint32_t ty, uint32_t field) const {
    if (ty >= sema_.types.size()) return false;
    const auto &t = sema_.types[ty];
    return t.kind == sem_type_kind::class_t && field < t.fields.size() && t.fields[field].is_ref_capture;
  }

  bool through_capture(const place &p) const {
    uint32_t ty = p.base == base_kind::local && p.index < b_.locals.size() ? b_.locals[p.index].type_id : UINT32_MAX;
    for (const auto &e : p.proj) {
      if (e.kind == proj_kind::field && ref_capture(ty, e.a)) return true;
      ty = e.type_id;
    }
    return false;
  }

  bool conflicts(access_kind a, const place &ap, const loan &l) const {
    if (ap.base != l.p.base || ap.index != l.p.index) return false;
    if (l.kind == loan_kind::caller) return false;
    if (l.exempt_index != UINT32_MAX) {
      for (const auto &e : ap.proj) {
        if (e.kind == proj_kind::index && e.a == l.exempt_index) return false;
      }
    }
    auto pa = norm(ap);
    auto pl = norm(l.p);
    if (l.kind == loan_kind::tag || l.kind == loan_kind::lease) {
      // The alternative changes only with a write of the whole variant (or of what holds it); an
      // allocator must not be replaced, moved or end while its owners live.
      bool hit = l.kind == loan_kind::tag
                     ? (a == access_kind::write || a == access_kind::move || a == access_kind::borrow_mut ||
                        a == access_kind::drop)
                     : (a == access_kind::write || a == access_kind::move || a == access_kind::storage_dead ||
                        a == access_kind::drop);
      if (!hit) return false;
      return pa.size() <= pl.size() && same_prefix(pa, pl, pa.size()) && !has_ptr_from(pl, pa.size());
    }
    return overlap_paths(pa, pl, l.kind, a);
  }

  // Whether two loans may borrow the same memory.
  bool loans_overlap(const loan &x, const loan &y) const {
    if (x.p.base != y.p.base || x.p.index != y.p.index) return false;
    auto px = norm(x.p);
    auto py = norm(y.p);
    return same_prefix(px, py, std::min(px.size(), py.size()));
  }

private:
  const sema_result &sema_;
  const body &b_;

  static bool overlap_paths(const ppath &pa, const ppath &pl, loan_kind lk, access_kind a) {
    size_t n = std::min(pa.size(), pl.size());
    if (!same_prefix(pa, pl, n)) return false;
    // The loan is of memory behind a pointer the access reaches only up to: the pointer itself is
    // accessed, not the memory.
    if (pl.size() > pa.size() && has_ptr_from(pl, pa.size())) return false;
    // The access goes through a pointer the loan borrows: only a mutable loan of the pointer
    // conflicts with using it.
    if (pa.size() > pl.size() && has_ptr_from(pa, pl.size()) && lk != loan_kind::mut) return false;
    switch (lk) {
      case loan_kind::mut:
        return true;
      default:
        return a == access_kind::write || a == access_kind::move || a == access_kind::borrow_mut ||
               a == access_kind::storage_dead || a == access_kind::drop;
    }
  }
};

class fact_builder {
public:
  fact_builder(const sema_result &sema, const body &b, borrow_facts &f) : sema_(sema), b_(b), f_(f), pi_(sema, b) {}

  void run() {
    // Points and the control-flow graph.
    uint32_t n = 0;
    for (const auto &bb : b_.blocks) {
      f_.block_start.push_back(n);
      n += static_cast<uint32_t>(bb.stmts.size()) + 1;
    }
    f_.n_points = n;
    for (block_id bb = 0; bb < b_.blocks.size(); ++bb) {
      uint32_t p0 = f_.block_start[bb];
      uint32_t ns = static_cast<uint32_t>(b_.blocks[bb].stmts.size());
      for (uint32_t i = 0; i < ns; ++i) f_.cfg_edge.push_back({p0 + i, p0 + i + 1});
      const auto &t = b_.blocks[bb].term;
      for (block_id s : successors(t)) {
        if (s < b_.blocks.size() && edge_taken(t, s)) f_.cfg_edge.push_back({p0 + ns, f_.block_start[s]});
      }
    }
    // Origins: locals whose values may carry loans, then one per `discriminant` read.
    origin_of_.assign(b_.locals.size(), -1);
    for (local_id l = 0; l < b_.locals.size(); ++l) {
      if (!may_hold_loans(sema_, b_.locals[l].type_id)) continue;
      origin_of_[l] = static_cast<int32_t>(f_.n_origins++);
      f_.origin_names.push_back(local_name(l));
      f_.origin_local.push_back(l);
      const auto &d = b_.locals[l];
      f_.origin_named.push_back(!d.name.empty() && (d.kind == local_kind::user || d.kind == local_kind::arg));
    }
    f_.n_local_origins = f_.n_origins;
    for (block_id bb = 0; bb < b_.blocks.size(); ++bb) {
      for (const auto &s : b_.blocks[bb].stmts) {
        if (s.kind == statement_kind::pin && s.flag && s.dst.base == base_kind::local) {
          pin_site ps;
          ps.key = pi_.key(s.dst);
          ps.origin = f_.n_origins++;
          f_.origin_names.push_back(local_name(s.dst.index));
          f_.origin_local.push_back(s.dst.index);
          f_.origin_named.push_back(false);
          pin_of_stmt_[&s] = static_cast<uint32_t>(pins_.size());
          pins_.push_back(std::move(ps));
          continue;
        }
        if (s.kind != statement_kind::assign || s.rv.kind != rvalue_kind::discriminant) continue;
        if (s.rv.p.base != base_kind::local) continue;
        tag_site t;
        t.p = s.rv.p;
        t.key = pi_.key(s.rv.p);
        t.origin = f_.n_origins++;
        f_.origin_names.push_back(local_name(s.rv.p.index));
        f_.origin_local.push_back(s.rv.p.index);
        f_.origin_named.push_back(false);
        tag_of_stmt_[&s] = static_cast<uint32_t>(tags_.size());
        tags_.push_back(std::move(t));
      }
    }
    // A reference parameter points into the caller's memory: stores through it leave the body.
    for (local_id l = 1; l <= b_.arg_count && l < b_.locals.size(); ++l) {
      int32_t o = origin(l);
      const auto &ty = sema_.types[b_.locals[l].type_id];
      if (o < 0 || (ty.kind != sem_type_kind::ref_t && ty.kind != sem_type_kind::view_t)) continue;
      place pp = place::local(l);
      projection_elem pe;
      pe.kind = proj_kind::deref;
      pe.type_id = ty.elem_type_id;
      pp.proj.push_back(pe);
      f_.loan_issued_at.push_back({static_cast<uint32_t>(o), new_loan(pp, loan_kind::caller, 0, b_.locals[l].loc), 0});
    }
    for (block_id bb = 0; bb < b_.blocks.size(); ++bb) {
      uint32_t p = f_.block_start[bb];
      const auto &stmts = b_.blocks[bb].stmts;
      for (size_t i = 0; i < stmts.size(); ++i) on_statement(stmts, i, p++);
      on_terminator(b_.blocks[bb].term, p);
    }
    // Overwriting a pointer ends the loans taken through it.
    for (const auto &[o, pt] : f_.var_defined_at) {
      if (o >= f_.n_local_origins) continue;
      local_id l = f_.origin_local[o];
      for (uint32_t li = 0; li < f_.loans.size(); ++li) {
        const auto &lp = f_.loans[li].p;
        if (f_.loans[li].kind == loan_kind::caller) continue;
        if (lp.base == base_kind::local && lp.index == l && pi_.through_ptr(lp)) f_.loan_killed_at.push_back({li, pt});
      }
    }
    // Invalidations: every access against every loan of the same base.
    for (const auto &a : accesses_) {
      for (uint32_t li = 0; li < f_.loans.size(); ++li) {
        if (f_.loans[li].point == a.point) continue;
        if (pi_.conflicts(a.a, a.p, f_.loans[li])) {
          invalidation inv;
          inv.point = a.point;
          inv.loan = li;
          inv.access = a.a;
          inv.after = a.after;
          inv.loc = a.loc;
          f_.loan_invalidated_at.push_back(inv);
        }
      }
    }
  }

private:
  struct tag_site {
    place p;
    std::string key;
    uint32_t origin = 0;
  };
  struct pin_site {
    std::string key;
    uint32_t origin = 0;
  };
  std::vector<pin_site> pins_;
  std::map<const mir::statement *, uint32_t> pin_of_stmt_;

  const sema_result &sema_;
  const body &b_;
  borrow_facts &f_;
  place_info pi_;
  std::vector<int32_t> origin_of_;
  std::vector<tag_site> tags_;
  std::map<const mir::statement *, uint32_t> tag_of_stmt_;
  std::vector<pending_access> accesses_;

  std::string local_name(local_id l) const {
    const auto &d = b_.locals[l];
    return d.name.empty() ? "_" + std::to_string(l) : d.name;
  }

  int32_t origin(local_id l) const { return l < origin_of_.size() ? origin_of_[l] : -1; }

  void used(local_id l, uint32_t pt) {
    int32_t o = origin(l);
    if (o >= 0) f_.var_used_at.push_back({static_cast<uint32_t>(o), pt});
  }

  void defined(local_id l, uint32_t pt) {
    int32_t o = origin(l);
    if (o >= 0) f_.var_defined_at.push_back({static_cast<uint32_t>(o), pt});
    for (const auto &t : tags_) {
      if (t.p.index == l) f_.var_defined_at.push_back({t.origin, pt});
    }
  }

  // The value at `p` is read or written: its local (and the narrowing of a variant it reaches
  // through a downcast) is used.
  void place_used(const place &p, uint32_t pt, bool tags = true) {
    if (p.base != base_kind::local) return;
    used(p.index, pt);
    for (const auto &e : p.proj) {
      if (e.kind == proj_kind::index && e.a < b_.locals.size()) used(e.a, pt);
    }
    if (!tags || tags_.empty()) return;
    place pre;
    pre.base = p.base;
    pre.index = p.index;
    for (const auto &e : p.proj) {
      if (e.kind == proj_kind::downcast) {
        std::string key = pi_.key(pre);
        for (const auto &t : tags_) {
          if (t.key == key) f_.var_used_at.push_back({t.origin, pt});
        }
      }
      pre.proj.push_back(e);
    }
  }

  void access(const place &p, access_kind a, bool after, source_loc loc, uint32_t pt) {
    if (p.base != base_kind::local) return;
    accesses_.push_back({p, a, after, loc, pt});
  }

  bool local_memory(const place &p) const {
    if (p.base != base_kind::local) return false;
    if (b_.locals[p.index].is_ref_param) return false;
    return !pi_.through_ptr(p);
  }

  uint32_t new_loan(const place &p, loan_kind k, uint32_t pt, source_loc loc) {
    loan l;
    l.p = p;
    l.kind = k;
    l.local = local_memory(p);
    l.point = pt;
    l.loc = loc;
    uint32_t id = static_cast<uint32_t>(f_.loans.size());
    l.twin = id;
    f_.loans.push_back(l);
    if (k == loan_kind::mut) {
      loan t = l;
      t.kind = loan_kind::shared;
      t.twin = id + 1;
      f_.loans.push_back(std::move(t));
      f_.loans[id].twin = id + 1;
      if (allocator_type(place_type(b_, sema_, p))) {
        f_.loans[id].lease = new_loan(p, loan_kind::lease, pt, loc);
      }
    }
    return id;
  }

  // A borrow of `p` as part of a value: the loan, and the loans of the pointer it goes through.
  void borrow_into(value &v, const place &p, loan_kind k, uint32_t pt, source_loc loc) {
    access(p, k == loan_kind::shared ? access_kind::borrow_shared : access_kind::borrow_mut, false, loc, pt);
    if (p.base != base_kind::local) return;
    v.loans.push_back(new_loan(p, k, pt, loc));
    // Through the borrow the loans the place holds (or the pointer it goes through) are reached.
    int32_t o = origin(p.index);
    if (o >= 0) (k == loan_kind::shared ? v.down : v.origins).push_back(static_cast<uint32_t>(o));
  }

  // A `ref mut T` or `view(mut T)` a local holds: a copy of it reborrows what it points at, so
  // the local is suspended while the copy lives.
  bool mut_pointer_type(uint32_t tid) const {
    if (tid >= sema_.types.size()) return false;
    const auto &t = sema_.types[tid];
    return (t.kind == sem_type_kind::ref_t && t.is_mut_ref) || (t.kind == sem_type_kind::view_t && t.is_mut_view);
  }
  bool reborrows(const operand &o) const {
    return o.kind == operand_kind::copy && o.p.base == base_kind::local &&
           mut_pointer_type(place_type(b_, sema_, o.p));
  }
  void reborrow_into(value &v, const operand &o, bool as_mut, uint32_t pt, source_loc loc) {
    place_used(o.p, pt);
    access(o.p, access_kind::read, false, loc, pt);
    const uint32_t tid = place_type(b_, sema_, o.p);
    const auto &t = sema_.types[tid];
    place q = o.p;
    projection_elem e;
    e.kind = t.kind == sem_type_kind::ref_t ? proj_kind::deref : proj_kind::view_data;
    e.type_id = t.elem_type_id;
    q.proj.push_back(e);
    const size_t first = f_.loans.size();
    borrow_into(v, q, as_mut ? loan_kind::mut : loan_kind::shared, pt, loc);
    for (size_t l = first; l < f_.loans.size(); ++l) f_.loans[l].reborrow = true;
  }

  void read_into(value &v, const operand &o, uint32_t pt, source_loc loc) {
    if (o.kind == operand_kind::constant) return;
    place_used(o.p, pt);
    access(o.p, o.kind == operand_kind::move ? access_kind::move : access_kind::read, false, loc, pt);
    if (o.p.base == base_kind::local) {
      int32_t org = origin(o.p.index);
      if (org >= 0) v.origins.push_back(static_cast<uint32_t>(org));
    }
  }

  void escape(const value &v, uint32_t pt, source_loc loc, const std::string &into) {
    for (uint32_t o : v.origins) f_.escape.push_back({o, pt, loc, into});
    for (uint32_t o : v.down) f_.escape.push_back({o, pt, loc, into});
    for (uint32_t l : v.loans) f_.escape_loan.push_back({l, pt, loc, into});
  }

  std::string describe_target(const place &dst) const {
    switch (dst.base) {
      case base_kind::static_var: return "static '" + sema_.static_vars[dst.index].source_name + "'";
      case base_kind::local: return "the memory of the caller";
      default: return "memory outside the function";
    }
  }

  void store_through(uint32_t ptr, const value &v, uint32_t pt) {
    for (uint32_t o : v.origins) f_.store_through.push_back({ptr, o, pt});
    for (uint32_t o : v.down) f_.store_through.push_back({ptr, o, pt});
    for (uint32_t l : v.loans) f_.store_loan_through.push_back({ptr, l, pt});
  }

  // The value `v` is written at `dst`.
  void sink(const place &dst, const value &v, uint32_t pt, source_loc loc) {
    if (v.empty()) return;
    if (!may_hold_loans(sema_, place_type(b_, sema_, dst))) return;
    if (dst.base != base_kind::local) {
      escape(v, pt, loc, describe_target(dst));
      return;
    }
    if (pi_.through_capture(dst)) {
      for (uint32_t o : v.origins) f_.capture_store.push_back({o, pt, loc, {}});
      for (uint32_t o : v.down) f_.capture_store.push_back({o, pt, loc, {}});
      for (uint32_t l : v.loans) f_.capture_store_loan.push_back({l, pt, loc, {}});
      return;
    }
    if (pi_.through_ptr(dst)) {
      // Memory a pointer without loans points at is not tracked (raw memory).
      int32_t p = origin(dst.index);
      if (p >= 0) store_through(static_cast<uint32_t>(p), v, pt);
      return;
    }
    if (b_.locals[dst.index].is_ref_param) {
      escape(v, pt, loc, describe_target(dst)); // the caller's memory
      return;
    }
    int32_t o = origin(dst.index);
    if (o < 0) return;
    const auto uo = static_cast<uint32_t>(o);
    for (uint32_t from : v.origins) {
      if (from != uo || !dst.is_plain_local()) f_.subset_base.push_back({from, uo, pt});
    }
    for (uint32_t from : v.down) f_.subset_shared.push_back({from, uo, pt});
    for (uint32_t from : v.allocators) f_.subset_lease.push_back({from, uo, pt});
    for (uint32_t l : v.loans) f_.loan_issued_at.push_back({uo, l, pt});
  }

  void write_dst(const place &dst, uint32_t pt, source_loc loc) {
    if (dst.base != base_kind::local) return;
    if (dst.is_plain_local()) {
      defined(dst.index, pt);
    } else {
      // A partial write keeps the rest of the value; a write through a pointer reads it.
      place_used(dst, pt);
    }
    access(dst, access_kind::write, true, loc, pt);
  }

  // The type an operand of `rv` is stored as, where it is stored whole (UINT32_MAX otherwise).
  uint32_t operand_dest_type(const rvalue &rv, const place &dst, size_t i) const {
    if (rv.kind == rvalue_kind::use) return place_type(b_, sema_, dst);
    if (rv.kind != rvalue_kind::aggregate || rv.type_id >= sema_.types.size()) return UINT32_MAX;
    const auto &t = sema_.types[rv.type_id];
    if ((t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) && i < t.fields.size()) {
      return t.fields[i].type_id;
    }
    if (t.kind == sem_type_kind::array_t) return t.elem_type_id;
    return UINT32_MAX;
  }

  // A class with `allocate` and `free` methods.
  bool allocator_type(uint32_t tid) {
    if (tid >= sema_.types.size() || sema_.types[tid].kind != sem_type_kind::class_t) return false;
    if (allocators_.empty()) {
      std::map<std::string, int> seen;
      for (const auto &fn : sema_.functions) {
        const auto &n = fn.source_name;
        for (const char *m : {"::allocate", "::free"}) {
          const std::string suf = m;
          if (n.size() > suf.size() && n.compare(n.size() - suf.size(), suf.size(), suf) == 0) {
            seen[n.substr(0, n.size() - suf.size())] |= suf == "::free" ? 2 : 1;
          }
        }
      }
      allocators_.insert("");
      for (const auto &[c, bits] : seen) {
        if (bits == 3) allocators_.insert(c);
      }
    }
    return allocators_.count(sema_.types[tid].name) != 0;
  }
  std::set<std::string> allocators_;

  bool is_mut_root(const place &p) const {
    return p.base == base_kind::local && (b_.locals[p.index].is_mut || pi_.through_ptr(p));
  }

  void on_statement(const std::vector<mir::statement> &stmts, size_t idx, uint32_t pt) {
    const auto &s = stmts[idx];
    switch (s.kind) {
      case statement_kind::assign: {
        const auto &rv = s.rv;
        value v;
        const auto *ct = rv.type_id < sema_.types.size() ? &sema_.types[rv.type_id] : nullptr;
        const bool downgrade =
            rv.kind == rvalue_kind::intrinsic && rv.aux == static_cast<uint32_t>(intrinsic_id::view_ro);
        for (size_t i = 0; i < rv.ops.size(); ++i) {
          const auto &o = rv.ops[i];
          bool implicit = false;
          if (o.kind != operand_kind::constant && ct) {
            // A reference capture holds the address of the place; `runtime I` borrows a class.
            if (rv.kind == rvalue_kind::aggregate && ct->kind == sem_type_kind::class_t && i < ct->fields.size() &&
                ct->fields[i].is_ref_capture) {
              implicit = true;
            }
            if (rv.kind == rvalue_kind::make_runtime && rv.ops.size() == 1 &&
                sema_.types[operand_type(b_, sema_, o)].kind == sem_type_kind::class_t) {
              implicit = true;
            }
          }
          if (implicit) {
            place_used(o.p, pt);
            borrow_into(v, o.p, is_mut_root(o.p) ? loan_kind::mut : loan_kind::shared, pt, s.loc);
          } else if (downgrade && reborrows(o)) {
            reborrow_into(v, o, false, pt, s.loc);
          } else if (downgrade) {
            value w;
            read_into(w, o, pt, s.loc);
            v.down.insert(v.down.end(), w.origins.begin(), w.origins.end());
          } else if (reborrows(o) && operand_dest_type(rv, s.dst, i) != UINT32_MAX) {
            reborrow_into(v, o, mut_pointer_type(operand_dest_type(rv, s.dst, i)), pt, s.loc);
          } else {
            read_into(v, o, pt, s.loc);
          }
        }
        switch (rv.kind) {
          case rvalue_kind::ref:
            place_used(rv.p, pt);
            borrow_into(v, rv.p, rv.bk == borrow_kind::mut ? loan_kind::mut : loan_kind::shared, pt, s.loc);
            break;
          case rvalue_kind::make_view:
            place_used(rv.p, pt);
            borrow_into(v, rv.p, rv.bk == borrow_kind::mut ? loan_kind::mut : loan_kind::shared, pt, s.loc);
            break;
          case rvalue_kind::len:
            place_used(rv.p, pt);
            access(rv.p, access_kind::read, false, s.loc, pt);
            break;
          case rvalue_kind::discriminant: {
            place_used(rv.p, pt);
            access(rv.p, access_kind::read, false, s.loc, pt);
            auto it = tag_of_stmt_.find(&s);
            if (it != tag_of_stmt_.end()) {
              const auto &t = tags_[it->second];
              for (const auto &o : tags_) {
                if (o.key == t.key) f_.var_defined_at.push_back({o.origin, pt});
              }
              uint32_t l = new_loan(rv.p, loan_kind::tag, pt, s.loc);
              f_.loan_issued_at.push_back({t.origin, l, pt});
            }
            break;
          }
          default:
            break;
        }
        write_dst(s.dst, pt, s.loc);
        sink(s.dst, v, pt, s.loc);
        break;
      }
      case statement_kind::storage_live:
        if (s.local < b_.locals.size()) defined(s.local, pt);
        break;
      case statement_kind::storage_dead:
        if (s.local < b_.locals.size()) {
          defined(s.local, pt);
          access(place::local(s.local), access_kind::storage_dead, true, s.loc, pt);
          // The locals of one scope end together: the run of storage_dead around this one.
          borrow_facts::storage_end se;
          se.local = s.local;
          se.point = pt;
          se.loc = s.loc;
          size_t lo = idx, hi = idx;
          while (lo > 0 && stmts[lo - 1].kind == statement_kind::storage_dead) --lo;
          while (hi + 1 < stmts.size() && stmts[hi + 1].kind == statement_kind::storage_dead) ++hi;
          for (size_t k = lo; k <= hi; ++k) se.run.push_back(stmts[k].local);
          f_.storage_dead_at.push_back(std::move(se));
        }
        break;
      case statement_kind::fake_read:
        place_used(s.dst, pt);
        break;
      case statement_kind::pin: {
        if (s.dst.base != base_kind::local) break;
        const std::string key = pi_.key(s.dst);
        if (s.flag) {
          auto it = pin_of_stmt_.find(&s);
          if (it == pin_of_stmt_.end()) break;
          for (const auto &p : pins_) {
            if (p.key == key) f_.var_defined_at.push_back({p.origin, pt});
          }
          uint32_t l = new_loan(s.dst, loan_kind::shared, pt, s.loc);
          f_.loans[l].exempt_index = s.local;
          f_.loan_issued_at.push_back({pins_[it->second].origin, l, pt});
        } else {
          for (const auto &p : pins_) {
            if (p.key == key) f_.var_used_at.push_back({p.origin, pt});
          }
        }
        break;
      }
      default:
        break;
    }
  }

  void on_terminator(const mir::terminator &t, uint32_t pt) {
    switch (t.kind) {
      case terminator_kind::switch_int: {
        value v;
        read_into(v, t.discr, pt, t.loc);
        break;
      }
      case terminator_kind::call: {
        value callee;
        read_into(callee, t.callee, pt, t.loc);
        const sem_fn *fn = t.ck == callee_kind::direct && t.fn < sema_.functions.size() ? &sema_.functions[t.fn] : nullptr;
        // `copy` / `move` / `swap` exchange values: each side gets what the other holds, not its
        // address.
        const bool swap_intrinsic =
            t.ck == callee_kind::intrinsic && t.fn == static_cast<uint32_t>(intrinsic_id::swap);
        const bool special = swap_intrinsic || (fn && (fn->is_copy || fn->is_move || fn->is_swap));
        const size_t n = t.args.size();
        std::vector<value> per(n), addr(n);
        std::vector<bool> by_ptr_arg(n, false), mut_arg(n, false);
        borrow_facts::call call;
        call.point = pt;
        call.loc = t.loc;
        struct target {
          size_t arg;
          bool by_ptr;
          uint32_t holder; // the type of the memory the callee may write
        };
        std::vector<uint32_t> arg_type(n, UINT32_MAX);
        std::vector<target> targets;
        for (size_t i = 0; i < n; ++i) {
          const auto &a = t.args[i];
          bool by_ptr = false, is_mut = false;
          uint32_t pty = UINT32_MAX;
          if (fn && i < fn->params.size()) {
            const auto &p = fn->params[i];
            by_ptr = param_passed_by_ptr(p, *fn);
            is_mut = p.is_mut;
            pty = p.type_id;
          } else if (t.ck == callee_kind::virtual_ && t.iface < sema_.ifaces.size() &&
                     t.method < sema_.ifaces[t.iface].methods.size()) {
            const auto &m = sema_.ifaces[t.iface].methods[t.method];
            if (i < m.param_types.size()) pty = m.param_types[i];
          } else if (t.ck == callee_kind::fn_ptr) {
            const auto &fp = sema_.types[operand_type(b_, sema_, t.callee)];
            if (i < fp.fn_ptr_params.size()) pty = fp.fn_ptr_params[i];
          } else if (swap_intrinsic) {
            by_ptr = true;
            is_mut = true;
          } else if (t.ck == callee_kind::intrinsic && t.type_args.size() == 2 && t.type_args[1] != 0 && i + 1 == n) {
            by_ptr = true; // the allocator
            is_mut = true;
          }
          std::vector<uint32_t> call_origins, call_loans;
          if (a.kind == operand_kind::constant) {
            call.origins.push_back({});
            call.loans.push_back({});
            continue;
          }
          if (by_ptr && a.kind != operand_kind::move) {
            by_ptr_arg[i] = true;
            mut_arg[i] = is_mut;
            place_used(a.p, pt);
            borrow_into(addr[i], a.p, is_mut ? loan_kind::mut : loan_kind::shared, pt, t.loc);
            if (swap_intrinsic) access(a.p, access_kind::write, false, t.loc, pt);
            // The callee reads what the value holds.
            if (a.p.base == base_kind::local) {
              int32_t o = origin(a.p.index);
              if (o >= 0) per[i].origins.push_back(static_cast<uint32_t>(o));
            }
            call_loans = addr[i].loans;
            arg_type[i] = place_type(b_, sema_, a.p);
            if (is_mut && holds_refs(sema_, arg_type[i])) targets.push_back({i, true, arg_type[i]});
          } else {
            if (reborrows(a) && pty != UINT32_MAX) {
              reborrow_into(per[i], a, mut_pointer_type(pty), pt, t.loc);
              call_loans = per[i].loans;
            } else {
              read_into(per[i], a, pt, t.loc);
            }
            if (is_borrow_type(sema_, operand_type(b_, sema_, a))) call_origins = per[i].origins;
            if (pty != UINT32_MAX) {
              const auto &ptt = sema_.types[pty];
              bool mut_ptr = (ptt.kind == sem_type_kind::ref_t && ptt.is_mut_ref) ||
                             (ptt.kind == sem_type_kind::view_t && ptt.is_mut_view);
              if (mut_ptr && holds_refs(sema_, ptt.elem_type_id)) targets.push_back({i, false, ptt.elem_type_id});
            }
          }
          call.origins.push_back(std::move(call_origins));
          call.loans.push_back(std::move(call_loans));
        }
        f_.call_args.push_back(std::move(call));
        // An argument the callee may write and that can hold borrows receives the others, those
        // its type can keep: a writer of bytes does not keep a reference to a point it is given.
        for (const auto &tg : targets) {
          value others;
          for (size_t j = 0; j < n; ++j) {
            if (j == tg.arg) continue;
            uint32_t aty = by_ptr_arg[j] ? arg_type[j] : operand_type(b_, sema_, t.args[j]);
            bool keeps = true;
            if (by_ptr_arg[j] && !special) {
              keeps = can_keep(sema_, tg.holder, aty, mut_arg[j]);
            } else if (aty < sema_.types.size() && (sema_.types[aty].kind == sem_type_kind::ref_t ||
                                                    sema_.types[aty].kind == sem_type_kind::view_t)) {
              const auto &at = sema_.types[aty];
              keeps = can_keep(sema_, tg.holder, at.elem_type_id,
                               at.kind == sem_type_kind::ref_t ? at.is_mut_ref : at.is_mut_view);
            }
            if (!keeps) continue;
            others.add(per[j]);
            if (!special) others.add(addr[j]);
          }
          const place &ap = t.args[tg.arg].p;
          if (tg.by_ptr) {
            sink(ap, others, pt, t.loc);
          } else if (ap.base == base_kind::local) {
            int32_t p = origin(ap.index);
            if (p >= 0) store_through(static_cast<uint32_t>(p), others, pt);
          }
        }
        write_dst(t.dest, pt, t.loc);
        // The result borrows the arguments.
        uint32_t dty = place_type(b_, sema_, t.dest);
        if (!holds_refs(sema_, dty) && may_hold_loans(sema_, dty)) {
          // An owner: it borrows only the allocator it is allocated by (the allocation intrinsic's
          // or a class with `allocate` and `free` given for writing), and what the owners given
          // to it by value hold.
          value all;
          for (size_t i = 0; i < n; ++i) {
            if (t.args[i].kind == operand_kind::constant) continue;
            const uint32_t aty = place_type(b_, sema_, t.args[i].p);
            if (!by_ptr_arg[i]) {
              const auto &arg_type = sema_.types[aty];
              if (arg_type.kind == sem_type_kind::ref_t && arg_type.is_mut_ref &&
                  allocator_type(arg_type.elem_type_id) && t.args[i].p.base == base_kind::local) {
                int32_t o = origin(t.args[i].p.index);
                if (o >= 0) all.allocators.push_back(static_cast<uint32_t>(o));
              } else if (!holds_refs(sema_, aty)) {
                all.add(per[i]);
              }
              continue;
            }
            const bool allocator = (t.ck == callee_kind::intrinsic && !swap_intrinsic) || allocator_type(aty);
            const place &ap = t.args[i].p;
            if (!allocator || !mut_arg[i] || ap.base != base_kind::local) continue;
            all.loans.push_back(new_loan(ap, loan_kind::lease, pt, t.loc));
          }
          sink(t.dest, all, pt, t.loc);
        } else if (may_hold_loans(sema_, dty)) {
          value all = callee;
          for (size_t i = 0; i < n; ++i) {
            all.add(per[i]);
            if (!by_ptr_arg[i]) continue;
            // The address of an argument passed by pointer, borrowed as the result's type says.
            const auto &dt = sema_.types[dty];
            loan_kind k = mut_arg[i] ? loan_kind::mut : loan_kind::shared;
            if (dt.kind == sem_type_kind::ref_t) k = dt.is_mut_ref && mut_arg[i] ? loan_kind::mut : loan_kind::shared;
            if (dt.kind == sem_type_kind::view_t) k = dt.is_mut_view && mut_arg[i] ? loan_kind::mut : loan_kind::shared;
            if (t.ck == callee_kind::intrinsic && !swap_intrinsic) k = loan_kind::lease; // the allocator
            const place &ap = t.args[i].p;
            if (ap.base != base_kind::local) continue;
            all.loans.push_back(new_loan(ap, k, pt, t.loc));
            if (pi_.through_ptr(ap)) {
              int32_t o = origin(ap.index);
              if (o >= 0) (k == loan_kind::shared ? all.down : all.origins).push_back(static_cast<uint32_t>(o));
            }
          }
          sink(t.dest, all, pt, t.loc);
        }
        break;
      }
      case terminator_kind::drop:
        place_used(t.drop_place, pt, false);
        access(t.drop_place, access_kind::drop, true, t.loc, pt);
        if (t.type_args.size() == 1 && t.type_args[0] == 1) {
          place_used(t.dest, pt);
          write_dst(t.dest, pt, t.loc);
        }
        break;
      case terminator_kind::return_: {
        used(return_local, pt);
        int32_t o = origin(return_local);
        if (o >= 0) f_.escape.push_back({static_cast<uint32_t>(o), pt, t.loc, "the result"});
        break;
      }
      default:
        break;
    }
  }
};

// ---------------------------------------------------------------------------
// Solver

const char *access_verb(access_kind a) {
  switch (a) {
    case access_kind::read: return "read";
    case access_kind::write: return "write";
    case access_kind::move: return "move";
    case access_kind::borrow_shared: return "borrow";
    case access_kind::borrow_mut: return "mutably borrow";
    case access_kind::storage_dead: return "end the storage of";
    case access_kind::drop: return "drop";
  }
  return "access";
}

const char *kind_name(loan_kind k) {
  switch (k) {
    case loan_kind::shared: return "shared";
    case loan_kind::mut: return "mut";
    case loan_kind::tag: return "tag";
    case loan_kind::caller: return "caller";
    case loan_kind::lease: return "lease";
  }
  return "?";
}

class solver {
public:
  solver(const sema_result &sema, const body &b, const borrow_facts &f)
      : sema_(sema), b_(b), f_(f), pi_(sema, b), no_(f.n_origins), nl_(static_cast<uint32_t>(f.loans.size())), np_(f.n_points) {}

  std::vector<flow_finding> run() {
    if (nl_ == 0 || np_ == 0) return {};
    index_facts();
    liveness();
    pass(false);
    pass(true);
    return std::move(out_);
  }

private:
  const sema_result &sema_;
  const body &b_;
  const borrow_facts &f_;
  place_info pi_;
  uint32_t no_, nl_, np_;
  bool lexical_ = false;
  std::vector<std::vector<uint32_t>> succ_;
  std::vector<bitset> live_in_, live_out_;
  std::vector<bitset> use_, def_;
  std::vector<std::vector<const borrow_facts::issue *>> issue_;
  std::vector<std::vector<const borrow_facts::subset *>> subset_, subset_shared_, subset_lease_;
  std::vector<std::vector<const borrow_facts::store *>> store_;
  std::vector<std::vector<const borrow_facts::store_loan *>> store_loan_;
  std::vector<std::vector<const borrow_facts::origin_at *>> escape_;
  std::vector<std::vector<const borrow_facts::loan_at *>> escape_loan_;
  std::vector<std::vector<uint32_t>> kill_;
  std::vector<std::vector<const invalidation *>> inval_;
  std::vector<std::vector<const borrow_facts::call *>> call_;
  std::vector<std::vector<const borrow_facts::storage_end *>> storage_end_;
  std::vector<std::vector<const borrow_facts::origin_at *>> capture_;
  std::vector<std::vector<const borrow_facts::loan_at *>> capture_loan_;
  std::vector<int32_t> origin_of_local_;
  std::vector<flow_finding> out_;
  std::set<std::tuple<uint32_t, uint32_t, uint32_t>> seen_; // point, loan, kind

  size_t bit(uint32_t o, uint32_t l) const { return static_cast<size_t>(o) * nl_ + l; }

  void index_facts() {
    succ_.assign(np_, {});
    for (const auto &[a, c] : f_.cfg_edge) succ_[a].push_back(c);
    use_.assign(np_, bitset(no_));
    def_.assign(np_, bitset(no_));
    for (const auto &[o, p] : f_.var_used_at) use_[p].set(o);
    for (const auto &[o, p] : f_.var_defined_at) def_[p].set(o);
    issue_.assign(np_, {});
    subset_.assign(np_, {});
    subset_shared_.assign(np_, {});
    subset_lease_.assign(np_, {});
    store_.assign(np_, {});
    store_loan_.assign(np_, {});
    escape_.assign(np_, {});
    escape_loan_.assign(np_, {});
    kill_.assign(np_, {});
    inval_.assign(np_, {});
    call_.assign(np_, {});
    storage_end_.assign(np_, {});
    for (const auto &x : f_.loan_issued_at) issue_[x.point].push_back(&x);
    for (const auto &x : f_.subset_base) subset_[x.point].push_back(&x);
    for (const auto &x : f_.subset_shared) subset_shared_[x.point].push_back(&x);
    for (const auto &x : f_.subset_lease) subset_lease_[x.point].push_back(&x);
    for (const auto &x : f_.store_through) store_[x.point].push_back(&x);
    for (const auto &x : f_.store_loan_through) store_loan_[x.point].push_back(&x);
    for (const auto &x : f_.escape) escape_[x.point].push_back(&x);
    for (const auto &x : f_.escape_loan) escape_loan_[x.point].push_back(&x);
    for (const auto &[l, p] : f_.loan_killed_at) kill_[p].push_back(l);
    for (const auto &x : f_.loan_invalidated_at) inval_[x.point].push_back(&x);
    for (const auto &x : f_.call_args) call_[x.point].push_back(&x);
    for (const auto &x : f_.storage_dead_at) storage_end_[x.point].push_back(&x);
    capture_.assign(np_, {});
    capture_loan_.assign(np_, {});
    for (const auto &x : f_.capture_store) capture_[x.point].push_back(&x);
    for (const auto &x : f_.capture_store_loan) capture_loan_[x.point].push_back(&x);
    origin_of_local_.assign(b_.locals.size(), -1);
    for (uint32_t o = 0; o < f_.n_local_origins; ++o) origin_of_local_[f_.origin_local[o]] = static_cast<int32_t>(o);
  }

  void liveness() {
    live_in_.assign(np_, bitset(no_));
    live_out_.assign(np_, bitset(no_));
    std::vector<std::vector<uint32_t>> pred(np_);
    for (const auto &[a, c] : f_.cfg_edge) pred[c].push_back(a);
    std::deque<uint32_t> work;
    std::vector<bool> queued(np_, true);
    for (uint32_t p = np_; p > 0; --p) work.push_back(p - 1);
    while (!work.empty()) {
      uint32_t p = work.front();
      work.pop_front();
      queued[p] = false;
      bitset out(no_);
      for (uint32_t q : succ_[p]) out.join(live_in_[q]);
      live_out_[p] = out;
      bitset in = use_[p];
      for (uint32_t o = 0; o < no_; ++o) {
        if (out.test(o) && !def_[p].test(o)) in.set(o);
      }
      if (!(in == live_in_[p])) {
        live_in_[p] = std::move(in);
        for (uint32_t q : pred[p]) {
          if (!queued[q]) {
            queued[q] = true;
            work.push_back(q);
          }
        }
      }
    }
  }

  // Forward propagation to a fixed point, then one reporting sweep.
  void pass(bool lexical) {
    lexical_ = lexical;
    std::vector<bitset> in(np_, bitset(static_cast<size_t>(no_) * nl_));
    std::vector<bool> reached(np_, false);
    reached[0] = true;
    std::deque<uint32_t> work{0};
    std::vector<bool> queued(np_, false);
    queued[0] = true;
    while (!work.empty()) {
      uint32_t p = work.front();
      work.pop_front();
      queued[p] = false;
      bitset out = transfer(p, in[p], false);
      for (uint32_t q : succ_[p]) {
        bool changed = in[q].join(out);
        if (!reached[q]) {
          reached[q] = true;
          changed = true;
        }
        if (changed && !queued[q]) {
          queued[q] = true;
          work.push_back(q);
        }
      }
    }
    for (uint32_t p = 0; p < np_; ++p) {
      if (reached[p]) transfer(p, in[p], true);
    }
  }

  std::string loan_name(uint32_t l) const {
    const auto &p = f_.loans[l].p;
    if (p.base == base_kind::local && p.index < b_.locals.size() && !b_.locals[p.index].name.empty()) {
      return b_.locals[p.index].name;
    }
    return "_" + std::to_string(p.index);
  }

  bool internal_loan(uint32_t l) const {
    const auto &p = f_.loans[l].p;
    if (p.base != base_kind::local || p.index >= b_.locals.size()) return true;
    const auto &d = b_.locals[p.index];
    return d.name.empty() || (d.kind != local_kind::user && d.kind != local_kind::arg);
  }

  static std::string at(source_loc loc) { return std::to_string(loc.line) + ":" + std::to_string(loc.col); }

  // `internal`: a conflict on a compiler temporary is a defect of the lowering; a borrow of a
  // temporary that outlives it is an error of the program.
  void report(flow_check k, uint32_t p, uint32_t l, source_loc loc, std::string msg, bool escape = false) {
    if (!seen_.insert({p, l, static_cast<uint32_t>(k)}).second) return;
    flow_finding f;
    f.kind = k;
    f.loc = loc;
    f.internal = !escape && internal_loan(l);
    f.msg = std::move(msg);
    out_.push_back(std::move(f));
  }

  std::string what_borrowed(uint32_t l) const {
    return internal_loan(l) ? "a borrow of a temporary" : "a borrow of local '" + loan_name(l) + "'";
  }

  void check_escape_loan(uint32_t l, uint32_t p, source_loc loc, const std::string &into) {
    const auto &ln = f_.loans[l];
    if (!ln.local || ln.kind == loan_kind::tag || ln.kind == loan_kind::caller) return;
    std::string msg;
    if (into == "the result") {
      msg = "cannot return " + what_borrowed(l) + " (taken at " + at(ln.loc) + ")";
    } else {
      msg = what_borrowed(l) + " (taken at " + at(ln.loc) + ") outlives it";
      if (!into.empty()) msg += ": it is stored in " + into;
    }
    report(flow_check::borrow_escape, p, l, loc.line > 1 || loc.col > 1 ? loc : ln.loc, std::move(msg), true);
  }

  void check_escape(const bitset &st, uint32_t o, uint32_t p, source_loc loc, const std::string &into) {
    for (uint32_t l = 0; l < nl_; ++l) {
      if (st.test(bit(o, l))) check_escape_loan(l, p, loc, into);
    }
  }

  // A named variable that holds the loan at `p` (for diagnostics), or "".
  std::string holder(const bitset &st, uint32_t l, const bitset &live) const {
    for (uint32_t o = 0; o < f_.n_local_origins; ++o) {
      if (f_.origin_named[o] && live.test(o) && st.test(bit(o, l))) return f_.origin_names[o];
    }
    return "";
  }

  bool held_by_result(const bitset &st, uint32_t l) const {
    const int32_t o = origin_of_local_[return_local];
    return o >= 0 && st.test(bit(static_cast<uint32_t>(o), l));
  }


  bool live_loan(const bitset &st, uint32_t l, const bitset &live) const {
    for (uint32_t o = 0; o < no_; ++o) {
      if (live.test(o) && st.test(bit(o, l))) return true;
    }
    return false;
  }

  void report_nll(uint32_t p, const bitset &st) {
    for (const invalidation *inv : inval_[p]) {
      if (!live_loan(st, inv->loan, inv->after ? live_out_[p] : live_in_[p])) continue;
      const auto &ln = f_.loans[inv->loan];
      const bitset &live = inv->after ? live_out_[p] : live_in_[p];
      const std::string by = holder(st, inv->loan, live);
      if (inv->access == access_kind::storage_dead || inv->access == access_kind::drop) {
        if (ln.kind == loan_kind::lease) {
          report(flow_check::borrow_escape, p, inv->loan, inv->loc,
                 "'" + loan_name(inv->loan) + "' does not live long enough: " +
                     (by.empty() ? std::string("an owner") : "'" + by + "'") + " allocated by it (at " + at(ln.loc) +
                     ") would outlive the allocator");
        } else if (held_by_result(st, inv->loan)) {
          report(flow_check::borrow_escape, p, inv->loan, inv->loc,
                 "cannot return " + what_borrowed(inv->loan) + " (taken at " + at(ln.loc) + ")", true);
        } else if (internal_loan(inv->loan)) {
          // A temporary lives to the end of its full expression.
          report(flow_check::borrow_escape, p, inv->loan, inv->loc,
                 "a temporary does not live long enough: it is borrowed at " + at(ln.loc) +
                     (by.empty() ? std::string(" and the borrow is used after the end of its statement")
                                 : " by '" + by + "', used after the end of its statement"), true);
        } else {
          report(flow_check::borrow_escape, p, inv->loan, inv->loc,
                 "'" + loan_name(inv->loan) + "' does not live long enough: it is borrowed at " + at(ln.loc) +
                     (by.empty() ? std::string(" and the borrow is used later") : " by '" + by + "', used later"));
        }
      } else if (ln.kind == loan_kind::tag) {
        report(flow_check::borrow_conflict, p, inv->loan, inv->loc,
               std::string("cannot ") + access_verb(inv->access) + " '" + loan_name(inv->loan) +
                   "' while it is narrowed (its alternative is read at " + at(ln.loc) + ")");
      } else if (ln.kind == loan_kind::lease) {
        report(flow_check::borrow_conflict, p, inv->loan, inv->loc,
               std::string("cannot ") + access_verb(inv->access) + " allocator '" + loan_name(inv->loan) + "' while " +
                   (by.empty() ? std::string("an owner") : "'" + by + "'") + " allocated by it is alive (allocated at " +
                   at(ln.loc) + ")");
      } else {
        report(flow_check::borrow_conflict, p, inv->loan, inv->loc,
               std::string("cannot ") + access_verb(inv->access) + " '" + loan_name(inv->loan) + "' while " +
                   (ln.kind == loan_kind::shared ? "borrowed" : "mutably borrowed") +
                   (by.empty() ? std::string() : " by '" + by + "'") + " (borrowed at " + at(ln.loc) + ")");
      }
    }
    for (const auto *e : escape_[p]) check_escape(st, e->origin, p, e->loc, e->into);
    for (const auto *e : escape_loan_[p]) check_escape_loan(e->loan, p, e->loc, e->into);
    auto capture = [&](uint32_t l, source_loc loc) {
      const auto &ln = f_.loans[l];
      if (ln.kind == loan_kind::tag || ln.kind == loan_kind::caller || ln.kind == loan_kind::lease) return;
      report(flow_check::borrow_escape, p, l, loc,
             "cannot store a borrow of '" + loan_name(l) + "' into a by-reference capture");
    };
    for (const auto *e : capture_[p]) {
      for (uint32_t l = 0; l < nl_; ++l) {
        if (st.test(bit(e->origin, l))) capture(l, e->loc);
      }
    }
    for (const auto *e : capture_loan_[p]) capture(e->loan, e->loc);
    // One call must not get a mutable borrow of memory together with another borrow of it.
    auto counts = [&](uint32_t l) {
      auto k = f_.loans[l].kind;
      return k != loan_kind::tag && k != loan_kind::caller && k != loan_kind::lease;
    };
    auto excl = [&](uint32_t l) { return f_.loans[l].kind == loan_kind::mut; };
    for (const auto *c : call_[p]) {
      const size_t n = c->loans.size();
      std::vector<std::vector<uint32_t>> held(n);
      for (size_t i = 0; i < n; ++i) {
        held[i] = c->loans[i];
        for (uint32_t o : c->origins[i]) {
          for (uint32_t l = 0; l < nl_; ++l) {
            if (st.test(bit(o, l))) held[i].push_back(l);
          }
        }
      }
      for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
          for (uint32_t x : held[i]) {
            for (uint32_t y : held[j]) {
              if (!counts(x) || !counts(y) || (!excl(x) && !excl(y))) continue;
              if (!pi_.loans_overlap(f_.loans[x], f_.loans[y])) continue;
              uint32_t m = excl(x) ? x : y;
              report(flow_check::borrow_conflict, p, m, c->loc,
                     "conflicting mutable borrow of '" + loan_name(m) + "' with another borrow of it in the same call (at " +
                         at(f_.loans[m].loc) + ")");
            }
          }
        }
      }
    }
  }

  // A named variable still in storage must not hold a borrow of a local whose storage ends.
  void report_lexical(uint32_t p, const bitset &st) {
    for (const auto *se : storage_end_[p]) {
      for (uint32_t o = 0; o < f_.n_local_origins; ++o) {
        if (!f_.origin_named[o]) continue;
        local_id holder = f_.origin_local[o];
        if (std::find(se->run.begin(), se->run.end(), holder) != se->run.end()) continue;
        for (uint32_t l = 0; l < nl_; ++l) {
          if (!st.test(bit(o, l))) continue;
          const auto &ln = f_.loans[l];
          if (ln.kind == loan_kind::tag || ln.kind == loan_kind::caller) continue;
          if (ln.p.base != base_kind::local || ln.p.index != se->local || pi_.through_ptr(ln.p)) continue;
          report(flow_check::borrow_escape, p, l, se->loc,
                 "'" + loan_name(l) + "' does not live long enough: '" + f_.origin_names[o] +
                     "' holds a borrow of it (taken at " + at(ln.loc) + ")");
        }
      }
    }
  }

  bitset transfer(uint32_t p, const bitset &st, bool rep) {
    if (rep) {
      if (lexical_) {
        report_lexical(p, st);
      } else {
        report_nll(p, st);
      }
    }

    // Loans flowing at this point, by destination origin.
    std::vector<std::pair<uint32_t, uint32_t>> add; // origin, loan
    for (const auto *x : issue_[p]) add.push_back({x->origin, x->loan});
    for (const auto *x : subset_[p]) {
      for (uint32_t l = 0; l < nl_; ++l) {
        if (st.test(bit(x->from, l))) add.push_back({x->to, l});
      }
    }
    for (const auto *x : subset_shared_[p]) {
      for (uint32_t l = 0; l < nl_; ++l) {
        if (st.test(bit(x->from, l))) add.push_back({x->to, f_.loans[l].twin});
      }
    }
    for (const auto *x : subset_lease_[p]) {
      for (uint32_t l = 0; l < nl_; ++l) {
        uint32_t lease = f_.loans[l].lease;
        if (lease != UINT32_MAX && st.test(bit(x->from, l))) add.push_back({x->to, lease});
      }
    }
    // A write through a pointer goes into the locals its mutable loans borrow; into the caller's
    // memory it leaves the body.
    auto through = [&](uint32_t ptr, const std::vector<uint32_t> &moved) {
      for (uint32_t l = 0; l < nl_; ++l) {
        if (!st.test(bit(ptr, l))) continue;
        const auto &ln = f_.loans[l];
        if ((ln.kind != loan_kind::mut && ln.kind != loan_kind::caller) || ln.reborrow) continue;
        if (ln.local && ln.p.base == base_kind::local) {
          int32_t target = origin_of_local_[ln.p.index];
          if (target >= 0) {
            for (uint32_t m : moved) add.push_back({static_cast<uint32_t>(target), m});
          }
        } else if (!ln.local && rep && !lexical_) {
          for (uint32_t m : moved) check_escape_loan(m, p, source_loc{}, "the memory of the caller");
        }
      }
    };
    for (const auto *x : store_[p]) {
      std::vector<uint32_t> moved;
      for (uint32_t l = 0; l < nl_; ++l) {
        if (st.test(bit(x->from, l))) moved.push_back(l);
      }
      through(x->ptr, moved);
    }
    for (const auto *x : store_loan_[p]) through(x->ptr, {x->loan});

    bitset nx = st;
    for (uint32_t l : kill_[p]) {
      for (uint32_t o = 0; o < no_; ++o) nx.reset(bit(o, l));
    }
    for (uint32_t o = 0; o < no_; ++o) {
      if (!def_[p].test(o)) continue;
      for (uint32_t l = 0; l < nl_; ++l) nx.reset(bit(o, l));
    }
    for (const auto &[o, l] : add) nx.set(bit(o, l));
    // NLL: an origin keeps its loans only while it is live. Lexical: a named variable keeps them
    // until it is overwritten or its storage ends.
    for (uint32_t o = 0; o < no_; ++o) {
      if (live_out_[p].test(o)) continue;
      if (lexical_ && o < f_.n_local_origins && f_.origin_named[o]) continue;
      for (uint32_t l = 0; l < nl_; ++l) nx.reset(bit(o, l));
    }
    return nx;
  }
};

} // namespace

borrow_facts build_borrow_facts(const sema_result &sema, const body &b) {
  borrow_facts f;
  fact_builder fb(sema, b, f);
  fb.run();
  return f;
}

std::string print_borrow_facts(const borrow_facts &f) {
  std::ostringstream os;
  for (uint32_t l = 0; l < f.loans.size(); ++l) {
    const auto &ln = f.loans[l];
    os << "loan L" << l << " " << kind_name(ln.kind) << (ln.local ? " local" : "") << " _" << ln.p.index << " at P"
       << ln.point << "\n";
  }
  auto o = [&](uint32_t x) { return f.origin_names[x] + "#" + std::to_string(x); };
  for (const auto &x : f.loan_issued_at) os << "loan_issued_at(" << o(x.origin) << ", L" << x.loan << ", P" << x.point << ")\n";
  for (const auto &x : f.subset_base) os << "subset_base(" << o(x.from) << ", " << o(x.to) << ", P" << x.point << ")\n";
  for (const auto &x : f.subset_shared) os << "subset_shared(" << o(x.from) << ", " << o(x.to) << ", P" << x.point << ")\n";
  for (const auto &x : f.store_through) os << "store_through(" << o(x.ptr) << ", " << o(x.from) << ", P" << x.point << ")\n";
  for (const auto &x : f.store_loan_through) os << "store_loan_through(" << o(x.ptr) << ", L" << x.loan << ", P" << x.point << ")\n";
  for (const auto &x : f.escape) os << "escape(" << o(x.origin) << ", P" << x.point << ")\n";
  for (const auto &x : f.escape_loan) os << "escape_loan(L" << x.loan << ", P" << x.point << ")\n";
  for (const auto &[l, p] : f.loan_killed_at) os << "loan_killed_at(L" << l << ", P" << p << ")\n";
  for (const auto &x : f.loan_invalidated_at) {
    os << "loan_invalidated_at(P" << x.point << ", L" << x.loan << ", " << access_verb(x.access) << (x.after ? ", after" : "")
       << ")\n";
  }
  for (const auto &[ov, p] : f.var_used_at) os << "var_used_at(" << o(ov) << ", P" << p << ")\n";
  for (const auto &[ov, p] : f.var_defined_at) os << "var_defined_at(" << o(ov) << ", P" << p << ")\n";
  return os.str();
}

std::vector<flow_finding> solve_borrows(const sema_result &sema, const body &b, const borrow_facts &f) {
  solver s(sema, b, f);
  return s.run();
}

std::vector<flow_finding> check_borrows(const sema_result &sema, const body &b) {
  return solve_borrows(sema, b, build_borrow_facts(sema, b));
}

} // namespace ta_comp::mir
