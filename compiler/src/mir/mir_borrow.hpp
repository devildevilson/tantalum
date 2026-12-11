// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// Borrow analysis: facts in the terms of Polonius, built from a MIR body, and a solver over them.
//
// Points are statements and terminators: point(bb, i) = block_start[bb] + i, the terminator at
// i = stmts.size(). An origin is a local (the loans its value may carry) or the narrowing of a
// variant read by one `discriminant` (the fake borrow of its tag). Facts:
//
//   loan_issued_at(origin, loan, point)    the value written at the point carries a new loan
//   subset_base(o1, o2, point)              loans of o1 flow into o2 at the point
//   subset_shared(o1, o2, point)            the same through a shared reborrow: a mutable loan
//                                           arrives as its shared twin
//   store_through(ptr, o, point)            loans of o are written through the pointer origin
//                                           `ptr`: into the locals its mutable loans borrow; out
//                                           of the body when they borrow the caller's memory
//   store_loan_through(ptr, loan, point)    the same for a loan issued at the point
//   escape(o, point) / escape_loan(loan, p) the loans leave the body (return, static, caller memory)
//   loan_killed_at(loan, point)             the pointer the loan goes through is overwritten
//   loan_invalidated_at(point, loan)        an access at the point conflicts with the loan
//   call_args(point, args)                  the loans of the arguments of one call, which must
//                                           not alias mutably
//   var_used_at / var_defined_at            liveness of origins
//   storage_dead_at(local, point, run)      the storage of a local ends; `run`: the locals whose
//                                           storage ends with it (the same scope)
//   capture_store(o, point)                 loans of o are stored into a by-reference capture
//
// The NLL solver: an origin keeps its loans while it is live; a loan is live where a live
// origin holds it; an invalidated live loan, or a local loan reaching an escape, is an error.
// A second, lexical pass keeps the loans of named locals until their storage ends: a borrow
// stored into a variable of an enclosing scope must not outlive the borrowed variable even when
// the variable is not used again.

#pragma once

#include "mir.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace ta_comp::mir {

enum class loan_kind : uint8_t {
  shared,
  mut,
  tag,    // the alternative of a narrowed variant
  caller, // the memory a reference parameter points at: never in conflict, it routes stores
  lease,  // an owner allocated by an allocator: it must not be replaced, moved or end before it
};

enum class access_kind : uint8_t { read, write, move, borrow_shared, borrow_mut, storage_dead, drop };

struct loan {
  place p;
  loan_kind kind = loan_kind::shared;
  bool local = false; // the borrowed memory belongs to the body (it ends with it)
  uint32_t point = 0;
  uint32_t twin = 0;  // the shared loan a shared reborrow turns it into (itself unless `mut`)
  uint32_t lease = UINT32_MAX; // allocator lease that can survive a call through this loan
  uint32_t exempt_index = UINT32_MAX; // a `for` pin: accesses through this index local are the loop's own
  bool reborrow = false; // of what a reference or view points at: stores go where its own loans lead
  source_loc loc;
};

struct invalidation {
  uint32_t point = 0;
  uint32_t loan = 0;
  access_kind access = access_kind::read;
  bool after = false; // the access is the write at the end of the point: loans live after it count
  source_loc loc;
};

struct borrow_facts {
  std::vector<uint32_t> block_start;
  uint32_t n_points = 0;
  uint32_t n_origins = 0;
  uint32_t n_local_origins = 0;          // origins [0, n) are locals, the rest tag origins
  std::vector<std::string> origin_names; // for diagnostics
  std::vector<local_id> origin_local;    // the local of an origin (the variant for a tag origin)
  std::vector<bool> origin_named;        // a user variable or parameter
  std::vector<loan> loans;
  std::vector<std::pair<uint32_t, uint32_t>> cfg_edge; // point -> point

  struct issue { uint32_t origin, loan, point; };
  struct subset { uint32_t from, to, point; };
  struct store { uint32_t ptr, from, point; };
  struct store_loan { uint32_t ptr, loan, point; };
  // `into`: where the value goes, for diagnostics ("" when it is the value of a call or capture).
  struct origin_at { uint32_t origin, point; source_loc loc; std::string into; };
  struct loan_at { uint32_t loan, point; source_loc loc; std::string into; };
  struct call {
    uint32_t point = 0;
    source_loc loc;
    std::vector<std::vector<uint32_t>> origins, loans; // per argument
  };
  struct storage_end {
    local_id local = 0;
    uint32_t point = 0;
    std::vector<local_id> run;
    source_loc loc;
  };
  std::vector<issue> loan_issued_at;
  std::vector<subset> subset_base;
  std::vector<subset> subset_shared;
  std::vector<subset> subset_lease;
  std::vector<store> store_through;
  std::vector<store_loan> store_loan_through;
  std::vector<origin_at> escape;
  std::vector<loan_at> escape_loan;
  std::vector<std::pair<uint32_t, uint32_t>> loan_killed_at; // loan, point
  std::vector<invalidation> loan_invalidated_at;
  std::vector<call> call_args;
  std::vector<storage_end> storage_dead_at;
  // A store into a by-reference capture: a lambda does not see the lifetimes of what it
  // captured, so no borrow may be stored there.
  std::vector<origin_at> capture_store;
  std::vector<loan_at> capture_store_loan;
  std::vector<std::pair<uint32_t, uint32_t>> var_used_at;    // origin, point
  std::vector<std::pair<uint32_t, uint32_t>> var_defined_at; // origin, point
};

borrow_facts build_borrow_facts(const sema_result &sema, const body &b);
std::string print_borrow_facts(const borrow_facts &f);

// NLL over the facts, then the lexical pass.
std::vector<flow_finding> solve_borrows(const sema_result &sema, const body &b, const borrow_facts &f);

} // namespace ta_comp::mir
