// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// Flow analyses over MIR bodies.
//
// Initialization and moves. A move path is a local followed by projections up to the first
// `index` (elements reached by a run-time index are not tracked apart from their array). The
// state is a set of paths that may be moved and a set of locals that may be uninitialized; a
// use is an error when the path, one of its ancestors or one of its descendants may be moved.
// `drop` terminators are not uses: the lowering guards them by drop flags.
//
// Return on every path: a reachable `trap(missing_return)`.

#include "mir.hpp"
#include "mir_dataflow.hpp"

#include <map>
#include <set>
#include <tuple>

namespace ta_comp::mir {

std::vector<block_id> successors(const terminator &t) {
  std::vector<block_id> out;
  switch (t.kind) {
    case terminator_kind::goto_:
    case terminator_kind::call:
    case terminator_kind::drop:
      out.push_back(t.target);
      break;
    case terminator_kind::switch_int:
      for (const auto &c : t.cases) out.push_back(c.target);
      out.push_back(t.otherwise);
      break;
    default:
      break;
  }
  return out;
}

// Whether control can go from `t` to `succ`: a `switch_int` over a constant takes one edge.
bool edge_taken(const terminator &t, block_id succ) {
  if (t.kind != terminator_kind::switch_int || t.discr.kind != operand_kind::constant) return true;
  const auto &c = t.discr.c;
  int64_t v = 0;
  if (c.kind == const_kind::bool_) {
    v = c.b ? 1 : 0;
  } else if (c.kind == const_kind::int_) {
    v = c.i;
  } else {
    return true;
  }
  for (const auto &sc : t.cases) {
    if (sc.value == v) return sc.target == succ;
  }
  return t.otherwise == succ;
}

namespace {

using path_key = std::tuple<uint32_t, int32_t, uint8_t, uint32_t, uint64_t>; // local / parent, kind, a, c

struct move_paths {
  struct path {
    local_id local = 0;
    int32_t parent = -1;
    bool through_ptr = false; // the last projection is a deref / view_data
  };
  std::vector<path> paths;
  std::vector<std::vector<uint32_t>> descendants; // strict descendants of each path
  // Strict descendants in the same memory: not behind a deref. Moving `*p` leaves `p` usable.
  std::vector<std::vector<uint32_t>> inline_desc;
  std::map<path_key, uint32_t> index;
  std::vector<uint32_t> root; // local -> its path

  explicit move_paths(const body &b) {
    for (local_id l = 0; l < b.locals.size(); ++l) root.push_back(add(l, -1, 0, 0, 0));
  }

  uint32_t add(local_id l, int32_t parent, uint8_t k, uint32_t a, uint64_t c) {
    path_key key{parent < 0 ? l : 0, parent, k, a, c};
    auto it = index.find(key);
    if (it != index.end()) return it->second;
    uint32_t id = static_cast<uint32_t>(paths.size());
    bool ptr = parent >= 0 && (k == static_cast<uint8_t>(proj_kind::deref) || k == static_cast<uint8_t>(proj_kind::view_data));
    paths.push_back({l, parent, ptr});
    index.emplace(key, id);
    return id;
  }

  // The path of `p` (projections up to the first index); creates missing paths when `grow`.
  // `full` is false when an index cut the place short.
  int32_t of(const place &p, bool grow, bool &full) {
    full = true;
    if (p.base != base_kind::local || p.index >= root.size()) return -1;
    int32_t cur = static_cast<int32_t>(root[p.index]);
    for (const auto &e : p.proj) {
      if (e.kind == proj_kind::index) {
        full = false;
        break;
      }
      uint32_t a = e.kind == proj_kind::upcast ? e.type_id : e.a;
      uint64_t c = (e.kind == proj_kind::const_index || e.kind == proj_kind::dyn_field) ? e.c : 0;
      if (e.kind == proj_kind::view_data) a = e.type_id;
      path_key key{0, cur, static_cast<uint8_t>(e.kind), a, c};
      auto it = index.find(key);
      if (it != index.end()) {
        cur = static_cast<int32_t>(it->second);
      } else if (grow) {
        cur = static_cast<int32_t>(add(p.index, cur, static_cast<uint8_t>(e.kind), a, c));
      } else {
        return -1;
      }
    }
    return cur;
  }

  int32_t find(const place &p, bool &full) const { return const_cast<move_paths *>(this)->of(p, false, full); }

  void finish() {
    descendants.assign(paths.size(), {});
    inline_desc.assign(paths.size(), {});
    for (uint32_t i = 0; i < paths.size(); ++i) {
      bool behind_ptr = false;
      uint32_t c = i;
      for (int32_t a = paths[i].parent; a >= 0; a = paths[static_cast<uint32_t>(a)].parent) {
        behind_ptr = behind_ptr || paths[c].through_ptr;
        descendants[static_cast<uint32_t>(a)].push_back(i);
        if (!behind_ptr) inline_desc[static_cast<uint32_t>(a)].push_back(i);
        c = static_cast<uint32_t>(a);
      }
    }
  }
};

void each_place_of_rvalue(const rvalue &rv, std::vector<const place *> &out) {
  for (const auto &o : rv.ops) {
    if (o.kind != operand_kind::constant) out.push_back(&o.p);
  }
  switch (rv.kind) {
    case rvalue_kind::ref:
    case rvalue_kind::make_view:
    case rvalue_kind::len:
    case rvalue_kind::discriminant:
      out.push_back(&rv.p);
      break;
    default:
      break;
  }
}

struct init_analysis {
  const sema_result &sema;
  const body &b;
  move_paths &mp;
  size_t np = 0; // moved bits: [0, np); uninit bits: [np, np + locals)

  // Reporting (second pass only).
  std::vector<flow_finding> *out = nullptr;
  std::set<std::tuple<uint32_t, uint32_t, uint32_t, bool>> seen; // line, col, local, uninit

  init_analysis(const sema_result &s, const body &bb, move_paths &m) : sema(s), b(bb), mp(m), np(m.paths.size()) {}

  size_t bits() const { return np + b.locals.size(); }

  void entry(bitset &st) const {
    for (local_id l = 0; l < b.locals.size(); ++l) {
      if (b.locals[l].kind != local_kind::arg) st.set(np + l);
    }
  }

  bool edge_feasible(const terminator &t, block_id succ) const { return edge_taken(t, succ); }

  bool tracked_uninit(local_id l) const {
    const auto &d = b.locals[l];
    if (l == return_local) return false;
    return sema.types[d.type_id].kind != sem_type_kind::unit;
  }

  void report(source_loc loc, local_id l, bool uninit) {
    if (!out) return;
    if (!seen.insert({loc.line, loc.col, l, uninit}).second) return;
    const auto &d = b.locals[l];
    flow_finding f;
    f.kind = flow_check::moved;
    f.loc = loc;
    bool named = (d.kind == local_kind::user || d.kind == local_kind::arg) && !d.name.empty();
    f.internal = uninit || !named;
    std::string who = named ? "'" + d.name + "'" : "_" + std::to_string(l);
    f.msg = uninit ? "use of uninitialized " + who
                   : (named ? "use of moved variable " + who : "use of moved temporary " + who);
    out->push_back(std::move(f));
  }

  bool path_moved(const bitset &st, uint32_t q) const {
    for (int32_t a = static_cast<int32_t>(q); a >= 0; a = mp.paths[static_cast<uint32_t>(a)].parent) {
      if (st.test(static_cast<uint32_t>(a))) return true;
    }
    for (uint32_t d : mp.inline_desc[q]) {
      if (st.test(d)) return true;
    }
    return false;
  }

  void use_path(bitset &st, uint32_t q, source_loc loc, bool check_uninit) {
    local_id l = mp.paths[q].local;
    if (check_uninit && st.test(np + l) && tracked_uninit(l)) {
      report(loc, l, true);
      st.reset(np + l); // one report per path
    }
    if (path_moved(st, q)) report(loc, l, false);
  }

  // Reads done to reach the place: pointers before a deref, index locals.
  void reach(bitset &st, const place &p, source_loc loc, bool check_uninit) {
    if (p.base != base_kind::local) {
      for (const auto &e : p.proj) {
        if (e.kind == proj_kind::index && e.a < b.locals.size()) use_path(st, mp.root[e.a], loc, check_uninit);
      }
      return;
    }
    for (size_t k = 0; k < p.proj.size(); ++k) {
      const auto &e = p.proj[k];
      if (e.kind == proj_kind::index) {
        if (e.a < b.locals.size()) use_path(st, mp.root[e.a], loc, check_uninit);
        continue;
      }
      if (e.kind == proj_kind::deref || e.kind == proj_kind::view_data) {
        place pre;
        pre.index = p.index;
        pre.proj.assign(p.proj.begin(), p.proj.begin() + static_cast<std::ptrdiff_t>(k));
        bool full = true;
        int32_t q = mp.find(pre, full);
        if (q >= 0) use_path(st, static_cast<uint32_t>(q), loc, check_uninit);
      }
    }
  }

  void read(bitset &st, const place &p, source_loc loc, bool check_uninit = true) {
    reach(st, p, loc, check_uninit);
    bool full = true;
    int32_t q = mp.find(p, full);
    if (q >= 0) use_path(st, static_cast<uint32_t>(q), loc, check_uninit);
  }

  void move(bitset &st, const place &p, source_loc loc, bool check_uninit = true) {
    read(st, p, loc, check_uninit);
    bool full = true;
    int32_t q = mp.find(p, full);
    if (q >= 0 && full) st.set(static_cast<uint32_t>(q));
  }

  void write(bitset &st, const place &p, source_loc loc) {
    reach(st, p, loc, true);
    if (p.base != base_kind::local) return;
    bool full = true;
    int32_t q = mp.find(p, full);
    if (q < 0) return;
    st.reset(np + p.index);
    if (!full) {
      if (path_moved(st, static_cast<uint32_t>(q))) report(loc, p.index, false);
      return;
    }
    st.reset(static_cast<uint32_t>(q));
    for (uint32_t d : mp.descendants[static_cast<uint32_t>(q)]) st.reset(d);
  }

  void operand_use(bitset &st, const operand &o, source_loc loc, bool check_uninit = true) {
    if (o.kind == operand_kind::copy) read(st, o.p, loc, check_uninit);
    if (o.kind == operand_kind::move) move(st, o.p, loc, check_uninit);
  }

  void statement(bitset &st, const mir::statement &s) {
    switch (s.kind) {
      case statement_kind::assign: {
        const auto &rv = s.rv;
        for (const auto &o : rv.ops) operand_use(st, o, s.loc);
        switch (rv.kind) {
          case rvalue_kind::ref:
          case rvalue_kind::make_view:
          case rvalue_kind::len:
          case rvalue_kind::discriminant:
            read(st, rv.p, s.loc);
            break;
          default:
            break;
        }
        write(st, s.dst, s.loc);
        break;
      }
      case statement_kind::storage_live:
      case statement_kind::storage_dead:
        if (s.local < b.locals.size()) {
          st.set(np + s.local);
          uint32_t r = mp.root[s.local];
          st.reset(r);
          for (uint32_t d : mp.descendants[r]) st.reset(d);
        }
        break;
      default:
        break;
    }
  }

  void terminator(bitset &st, const mir::terminator &t) {
    switch (t.kind) {
      case terminator_kind::switch_int:
        operand_use(st, t.discr, t.loc);
        break;
      case terminator_kind::call:
        operand_use(st, t.callee, t.loc);
        // An argument may be the address of memory the callee initializes (`this` of a
        // constructor, the destination of `copy` / `move`): no uninitialized check.
        for (const auto &a : t.args) operand_use(st, a, t.loc, false);
        for (const auto &a : t.args) {
          if (a.kind == operand_kind::copy && a.p.is_plain_local()) st.reset(np + a.p.index);
        }
        write(st, t.dest, t.loc);
        break;
      case terminator_kind::drop:
        if (t.type_args.size() == 1 && t.type_args[0] == 1) {
          read(st, t.dest, t.loc);
          write(st, t.dest, t.loc);
        }
        break;
      default:
        break;
    }
  }
};

// solve_forward wants const callbacks; the analysis mutates only its reporting state.
struct init_adapter {
  init_analysis &a;
  size_t bits() const { return a.bits(); }
  void entry(bitset &st) const { a.entry(st); }
  void statement(bitset &st, const mir::statement &s) const { a.statement(st, s); }
  void terminator(bitset &st, const mir::terminator &t) const { a.terminator(st, t); }
  bool edge_feasible(const mir::terminator &t, block_id succ) const { return a.edge_feasible(t, succ); }
};

void collect_paths(const body &b, move_paths &mp) {
  bool full = true;
  auto add_place = [&](const place &p) { mp.of(p, true, full); };
  auto add_operand = [&](const operand &o) {
    if (o.kind != operand_kind::constant) add_place(o.p);
  };
  for (const auto &bb : b.blocks) {
    for (const auto &s : bb.stmts) {
      if (s.kind != statement_kind::assign) continue;
      add_place(s.dst);
      std::vector<const place *> ps;
      each_place_of_rvalue(s.rv, ps);
      for (const place *p : ps) add_place(*p);
    }
    const auto &t = bb.term;
    add_operand(t.discr);
    add_operand(t.callee);
    for (const auto &a : t.args) add_operand(a);
    if (t.kind == terminator_kind::call || t.kind == terminator_kind::drop) add_place(t.dest);
    if (t.kind == terminator_kind::drop) add_place(t.drop_place);
  }
  // Prefixes of places with projections exist as paths, so a use through a pointer finds it.
  mp.finish();
}

} // namespace

std::vector<flow_finding> check_flow(const sema_result &sema, const body &b) {
  std::vector<flow_finding> out;
  move_paths mp(b);
  collect_paths(b, mp);
  init_analysis a(sema, b, mp);
  init_adapter ad{a};
  std::vector<bool> reached;
  std::vector<bitset> in = solve_forward(b, ad, reached);

  a.out = &out;
  for (block_id bb = 0; bb < b.blocks.size(); ++bb) {
    if (!reached[bb]) continue;
    bitset st = in[bb];
    for (const auto &s : b.blocks[bb].stmts) a.statement(st, s);
    a.terminator(st, b.blocks[bb].term);
    const auto &t = b.blocks[bb].term;
    if (t.kind == terminator_kind::trap && t.trap == trap_kind::missing_return) {
      flow_finding f;
      f.kind = flow_check::return_path;
      f.loc = t.loc;
      const auto &fn = sema.functions[b.fn_index];
      f.msg = "function '" + fn.source_name + "' does not return a value on every path";
      out.push_back(std::move(f));
    }
  }
  return out;
}

} // namespace ta_comp::mir
