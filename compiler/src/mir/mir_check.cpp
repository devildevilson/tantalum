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

#include <algorithm>
#include <map>
#include <optional>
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
  block_id at_bb = 0;  // the point being checked: a statement index, or the terminator
  size_t at_idx = 0;
  std::vector<std::vector<block_id>> preds;
  std::set<std::pair<block_id, block_id>> back_edges;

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

  void report(source_loc loc, local_id l, bool uninit, int32_t q = -1) {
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
    if (!uninit && q >= 0) f.msg += move_site(static_cast<uint32_t>(q));
    out->push_back(std::move(f));
  }

  // Diagnostics: where the value used at the current point was moved. The search goes back
  // from the point to the nearest moves of the path (or of a part or a whole of it), stopping at
  // writes of the whole; a move reached only across a loop's back edge happened in an earlier
  // iteration.
  bool related(uint32_t m, uint32_t q) const {
    for (int32_t a = static_cast<int32_t>(q); a >= 0; a = mp.paths[static_cast<uint32_t>(a)].parent) {
      if (static_cast<uint32_t>(a) == m) return true;
    }
    const auto &ds = mp.descendants[q];
    return std::find(ds.begin(), ds.end(), m) != ds.end();
  }

  bool covers(const place &p, uint32_t q) const {
    bool full = true;
    int32_t w = mp.find(p, full);
    if (w < 0 || !full) return false;
    for (int32_t a = static_cast<int32_t>(q); a >= 0; a = mp.paths[static_cast<uint32_t>(a)].parent) {
      if (a == w) return true;
    }
    return false;
  }

  bool moves(const operand &o, uint32_t q) const {
    if (o.kind != operand_kind::move) return false;
    bool full = true;
    int32_t m = mp.find(o.p, full);
    return m >= 0 && related(static_cast<uint32_t>(m), q);
  }

  // At statement / terminator `i` of `bb`: 1 a move of `q`, -1 a write of all of it, 0 neither.
  int effect(block_id bb, size_t i, uint32_t q) const {
    const auto &blk = b.blocks[bb];
    if (i < blk.stmts.size()) {
      const auto &s = blk.stmts[i];
      if (s.kind == statement_kind::assign) {
        for (const auto &o : s.rv.ops) {
          if (moves(o, q)) return 1;
        }
        if (covers(s.dst, q)) return -1;
      } else if ((s.kind == statement_kind::storage_live || s.kind == statement_kind::storage_dead) &&
                 s.local == mp.paths[q].local) {
        return -1;
      }
      return 0;
    }
    const auto &t = blk.term;
    if (moves(t.discr, q) || moves(t.callee, q)) return 1;
    for (const auto &a : t.args) {
      if (moves(a, q)) return 1;
    }
    if (t.kind == terminator_kind::call && covers(t.dest, q)) return -1;
    return 0;
  }

  source_loc loc_of(block_id bb, size_t i) const {
    const auto &blk = b.blocks[bb];
    return i < blk.stmts.size() ? blk.stmts[i].loc : blk.term.loc;
  }

  std::string move_site(uint32_t q) const {
    std::optional<source_loc> same, earlier;
    std::set<std::pair<block_id, bool>> seen_bb;
    // (block, wrapped, scan from index - 1)
    std::vector<std::tuple<block_id, bool, size_t>> work{{at_bb, false, at_idx}};
    for (size_t w = 0; w < work.size(); ++w) {
      auto [bb, wrapped, from] = work[w];
      bool stop = false;
      for (size_t i = from; i > 0 && !stop; --i) {
        int e = effect(bb, i - 1, q);
        if (e == 0) continue;
        stop = true;
        if (e > 0) {
          auto &slot = wrapped ? earlier : same;
          if (!slot) slot = loc_of(bb, i - 1);
        }
      }
      if (stop) continue;
      for (block_id pb : preds[bb]) {
        bool wr = wrapped || back_edges.count({pb, bb});
        if (!seen_bb.insert({pb, wr}).second) continue;
        work.emplace_back(pb, wr, b.blocks[pb].stmts.size() + 1);
      }
    }
    auto at = [](source_loc l) { return std::to_string(l.line) + ":" + std::to_string(l.col); };
    if (same) return " (moved at " + at(*same) + ")";
    if (earlier) return " (moved at " + at(*earlier) + ", in an earlier iteration of the loop)";
    // Moved earlier in the same statement or call.
    if (effect(at_bb, at_idx, q) > 0) return " (moved at " + at(loc_of(at_bb, at_idx)) + ")";
    return "";
  }

  void compute_edges() {
    preds.assign(b.blocks.size(), {});
    for (block_id bb = 0; bb < b.blocks.size(); ++bb) {
      for (block_id s : successors(b.blocks[bb].term)) {
        if (s < b.blocks.size() && edge_taken(b.blocks[bb].term, s)) preds[s].push_back(bb);
      }
    }
    // Back edges: to a block on the depth-first stack.
    std::vector<uint8_t> state(b.blocks.size(), 0); // 0 new, 1 on stack, 2 done
    std::vector<std::pair<block_id, size_t>> stack;
    if (b.blocks.empty()) return;
    stack.push_back({0, 0});
    state[0] = 1;
    while (!stack.empty()) {
      auto &[bb, k] = stack.back();
      const auto &t = b.blocks[bb].term;
      std::vector<block_id> succ = successors(t);
      if (k >= succ.size()) {
        state[bb] = 2;
        stack.pop_back();
        continue;
      }
      block_id s = succ[k++];
      if (s >= b.blocks.size() || !edge_taken(t, s)) continue;
      if (state[s] == 1) {
        back_edges.insert({bb, s});
      } else if (state[s] == 0) {
        state[s] = 1;
        stack.push_back({s, 0});
      }
    }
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
    if (path_moved(st, q)) report(loc, l, false, static_cast<int32_t>(q));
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
      if (path_moved(st, static_cast<uint32_t>(q))) report(loc, p.index, false, q);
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
  a.compute_edges();
  for (block_id bb = 0; bb < b.blocks.size(); ++bb) {
    if (!reached[bb]) continue;
    bitset st = in[bb];
    a.at_bb = bb;
    const auto &stmts = b.blocks[bb].stmts;
    for (size_t i = 0; i < stmts.size(); ++i) {
      a.at_idx = i;
      a.statement(st, stmts[i]);
    }
    a.at_idx = stmts.size();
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

namespace {

bool reads_local(const operand &o, local_id l) {
  if (o.kind == operand_kind::constant) return false;
  if (o.p.base == base_kind::local && o.p.index == l) return true;
  for (const auto &e : o.p.proj) {
    if (e.kind == proj_kind::index && e.a == l) return true;
  }
  return false;
}

bool same_place(const place &x, const place &y) {
  if (x.base != y.base || x.index != y.index || x.proj.size() != y.proj.size()) return false;
  for (size_t i = 0; i < x.proj.size(); ++i) {
    const auto &e = x.proj[i];
    const auto &f = y.proj[i];
    if (e.kind != f.kind || e.a != f.a || e.c != f.c || e.type_id != f.type_id) return false;
  }
  return true;
}

// `f = const b`, the form the lowering writes drop flags in.
bool flag_write(const statement &s, local_id &f, bool &value) {
  if (s.kind == statement_kind::set_drop_flag) {
    f = s.local;
    value = s.flag;
    return true;
  }
  if (s.kind != statement_kind::assign || !s.dst.is_plain_local() || s.rv.kind != rvalue_kind::use ||
      s.rv.ops.size() != 1 || s.rv.ops[0].kind != operand_kind::constant || s.rv.ops[0].c.kind != const_kind::bool_) {
    return false;
  }
  f = s.dst.index;
  value = s.rv.ops[0].c.b;
  return true;
}

} // namespace

void elaborate_drops(const sema_result &sema, body &b) {
  auto is_flag = [&](local_id l) { return l < b.locals.size() && b.locals[l].kind == local_kind::drop_flag; };
  // A guarded drop: `switch copy f [0 -> skip, otherwise -> run]`, `run: f = false; drop p -> skip`.
  struct guarded {
    block_id at, run;
    local_id flag;
  };
  std::vector<guarded> gs;
  for (block_id bb = 0; bb < b.blocks.size(); ++bb) {
    const auto &t = b.blocks[bb].term;
    if (t.kind != terminator_kind::switch_int || t.cases.size() != 1 || t.cases[0].value != 0) continue;
    if (t.discr.kind != operand_kind::copy || !t.discr.p.is_plain_local() || !is_flag(t.discr.p.index)) continue;
    const block_id run = t.otherwise;
    if (run >= b.blocks.size() || run == bb) continue;
    const auto &rb = b.blocks[run];
    local_id f = 0;
    bool v = true;
    if (rb.stmts.size() != 1 || !flag_write(rb.stmts[0], f, v) || f != t.discr.p.index || v) continue;
    if (rb.term.kind != terminator_kind::drop || rb.term.target != t.cases[0].target) continue;
    gs.push_back({bb, run, f});
  }
  if (gs.empty()) return;

  move_paths mp(b);
  collect_paths(b, mp);
  init_analysis a(sema, b, mp);
  init_adapter ad{a};
  std::vector<bool> reached;
  std::vector<bitset> in = solve_forward(b, ad, reached);
  auto state_before = [&](block_id bb, size_t idx) {
    bitset st = in[bb];
    const auto &stmts = b.blocks[bb].stmts;
    for (size_t i = 0; i < idx && i < stmts.size(); ++i) a.statement(st, stmts[i]);
    return st;
  };
  // The place a flag guards, and whether every place the flag guards is initialized wherever
  // the flag is cleared outside its guarded drops: a flag cleared without a move of its owner
  // (consumed in some other way) keeps all its drops guarded.
  std::map<local_id, place> guards;
  std::set<local_id> unsafe;
  for (const auto &g : gs) {
    const place &p = b.blocks[g.run].term.drop_place;
    auto it = guards.find(g.flag);
    if (it == guards.end()) {
      guards.emplace(g.flag, p);
    } else if (!same_place(it->second, p)) {
      unsafe.insert(g.flag);
    }
  }
  auto moved_or_uninit = [&](const bitset &st, const place &p) {
    if (p.base != base_kind::local) return true;
    bool full = true;
    int32_t q = mp.find(p, full);
    if (q < 0 || !full) return true;
    if (st.test(a.np + p.index) && a.tracked_uninit(p.index)) return true;
    return a.path_moved(st, static_cast<uint32_t>(q));
  };
  std::set<block_id> runs;
  for (const auto &g : gs) runs.insert(g.run);
  for (block_id bb = 0; bb < b.blocks.size(); ++bb) {
    if (!reached[bb] || runs.count(bb)) continue;
    const auto &stmts = b.blocks[bb].stmts;
    for (size_t i = 0; i < stmts.size(); ++i) {
      local_id f = 0;
      bool v = true;
      if (!flag_write(stmts[i], f, v) || v) continue;
      auto it = guards.find(f);
      if (it == guards.end()) continue;
      // After the clearing write the owner must be (maybe) moved out.
      if (!moved_or_uninit(state_before(bb, i + 1), it->second)) unsafe.insert(f);
    }
  }
  // Guarded drops where the owner is initialized on every path run unconditionally.
  for (const auto &g : gs) {
    if (!reached[g.at] || unsafe.count(g.flag)) continue;
    const bitset st = state_before(g.at, b.blocks[g.at].stmts.size());
    if (moved_or_uninit(st, b.blocks[g.run].term.drop_place)) continue;
    auto &t = b.blocks[g.at].term;
    t.kind = terminator_kind::goto_;
    t.target = g.run;
    t.discr = operand{};
    t.cases.clear();
    t.otherwise = no_block;
  }
  // Flags nothing reads any more lose their writes.
  std::vector<bool> read(b.locals.size(), false);
  auto note = [&](const operand &o) {
    for (local_id l = 0; l < b.locals.size(); ++l) {
      if (is_flag(l) && reads_local(o, l)) read[l] = true;
    }
  };
  for (const auto &blk : b.blocks) {
    for (const auto &s : blk.stmts) {
      if (s.kind == statement_kind::assign) {
        for (const auto &o : s.rv.ops) note(o);
      }
    }
    note(blk.term.discr);
    note(blk.term.callee);
    for (const auto &o : blk.term.args) note(o);
  }
  for (auto &blk : b.blocks) {
    auto &stmts = blk.stmts;
    stmts.erase(std::remove_if(stmts.begin(), stmts.end(),
                               [&](const statement &s) {
                                 local_id f = 0;
                                 bool v = false;
                                 return flag_write(s, f, v) && is_flag(f) && !read[f];
                               }),
                stmts.end());
  }
}

} // namespace ta_comp::mir
