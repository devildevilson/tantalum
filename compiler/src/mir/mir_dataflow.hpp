// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0
//
// Data-flow over MIR bodies: bit sets and a forward solver.

#pragma once

#include "mir.hpp"

#include <cstdint>
#include <deque>
#include <vector>

namespace ta_comp::mir {

class bitset {
public:
  bitset() = default;
  explicit bitset(size_t n) : n_(n), w_((n + 63) / 64, 0) {}

  size_t size() const { return n_; }
  bool test(size_t i) const { return (w_[i / 64] >> (i % 64)) & 1u; }
  void set(size_t i) { w_[i / 64] |= uint64_t(1) << (i % 64); }
  void reset(size_t i) { w_[i / 64] &= ~(uint64_t(1) << (i % 64)); }
  bool any() const {
    for (uint64_t x : w_) {
      if (x) return true;
    }
    return false;
  }
  // this |= o; true when this changed
  bool join(const bitset &o) {
    bool changed = false;
    for (size_t i = 0; i < w_.size(); ++i) {
      uint64_t nw = w_[i] | o.w_[i];
      if (nw != w_[i]) {
        w_[i] = nw;
        changed = true;
      }
    }
    return changed;
  }
  bool operator==(const bitset &o) const { return n_ == o.n_ && w_ == o.w_; }

private:
  size_t n_ = 0;
  std::vector<uint64_t> w_;
};

// Successors of a block, in a fixed order.
std::vector<block_id> successors(const terminator &t);
// Whether control can go from `t` to `succ`: a `switch_int` over a constant takes one edge.
bool edge_taken(const terminator &t, block_id succ);

// Forward "may" analysis (join = union). `A` provides:
//   size_t bits() const;
//   void entry(bitset &state) const;                      // state at the start of bb0
//   void statement(bitset &state, const statement &s) const;
//   void terminator(bitset &state, const mir::terminator &t) const;  // effect before leaving the block
//   bool edge_feasible(const mir::terminator &t, block_id succ) const; // false: the edge is never taken
// Returns the state at the start of each block (blocks never reached keep an empty state and
// `reached` false).
template <class A>
std::vector<bitset> solve_forward(const body &b, const A &a, std::vector<bool> &reached) {
  const size_t n = b.blocks.size();
  std::vector<bitset> in(n, bitset(a.bits()));
  reached.assign(n, false);
  if (n == 0) return in;
  a.entry(in[0]);
  reached[0] = true;
  std::deque<block_id> work{0};
  std::vector<bool> queued(n, false);
  queued[0] = true;
  while (!work.empty()) {
    block_id bb = work.front();
    work.pop_front();
    queued[bb] = false;
    bitset st = in[bb];
    for (const auto &s : b.blocks[bb].stmts) a.statement(st, s);
    const auto &t = b.blocks[bb].term;
    a.terminator(st, t);
    for (block_id succ : successors(t)) {
      if (succ >= n || !a.edge_feasible(t, succ)) continue;
      bool changed = in[succ].join(st);
      if (!reached[succ]) {
        reached[succ] = true;
        changed = true;
      }
      if (changed && !queued[succ]) {
        queued[succ] = true;
        work.push_back(succ);
      }
    }
  }
  return in;
}

} // namespace ta_comp::mir
