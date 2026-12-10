// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// MIR: control-flow graph of basic blocks over places, built per function instantiation after
// semantic analysis. Everything is index based (types, functions, statics refer to tables of
// `sema_result`; blocks and locals to the body itself), so a body can be serialized as is.

#pragma once

#include "../sema.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace ta_comp::mir {

using local_id = uint32_t;
using block_id = uint32_t;
constexpr block_id no_block = UINT32_MAX;
constexpr local_id return_local = 0;

// ---------------------------------------------------------------------------
// Locals

enum class local_kind : uint8_t {
  return_slot, // _0
  arg,         // _1 .. _arg_count
  user,        // named variable
  temp,        // compiler temporary
  drop_flag,   // bool: owner is alive (introduced by drop elaboration)
  drop_error,  // error: first non-zero error of a fallible destructor in this body
};

struct local_decl {
  uint32_t type_id = 0;
  bool is_mut = false;
  local_kind kind = local_kind::temp;
  std::string name;
  source_loc loc;
  bool is_ref_param = false; // parameter passed by pointer: the local is `ref [mut] T`
};

// ---------------------------------------------------------------------------
// Places

enum class base_kind : uint8_t { local, static_var, module_const, global_functor };

enum class proj_kind : uint8_t {
  deref,       // through ref T / view data pointer / unique / shared payload
  field,       // a = field index; a lambda's reference capture is the captured place itself
  index,       // a = local holding the index
  const_index, // c = constant index
  downcast,    // a = variant alternative
  dyn_field,   // a = interface index, c = field index (offset taken from the witness)
};

struct projection_elem {
  proj_kind kind = proj_kind::deref;
  uint32_t a = 0;
  uint64_t c = 0;
  uint32_t type_id = 0; // type of the place after this projection
};

struct place {
  base_kind base = base_kind::local;
  uint32_t index = 0; // local id, or index into the static / const / functor table
  std::vector<projection_elem> proj;

  static place local(local_id l) {
    place p;
    p.index = l;
    return p;
  }
  bool is_plain_local() const { return base == base_kind::local && proj.empty(); }
};

// ---------------------------------------------------------------------------
// Operands and constants

enum class const_kind : uint8_t { int_, wide, float_, bool_, unit, null, str, fn_ref, zero };

struct const_value {
  const_kind kind = const_kind::unit;
  uint32_t type_id = 0;
  int64_t i = 0;     // int_: canonical ct_int representation; wide: low 64 bits
  uint64_t hi = 0;   // wide: high 64 bits
  double f = 0.0;
  bool b = false;
  std::string s;     // str: UTF-8 bytes
  uint32_t elem_tid = 0;
  uint32_t fn = 0;   // fn_ref: index into sema_result::functions
};

enum class operand_kind : uint8_t { copy, move, constant };

struct operand {
  operand_kind kind = operand_kind::constant;
  place p;
  const_value c;

  static operand copy_of(place pl) {
    operand o;
    o.kind = operand_kind::copy;
    o.p = std::move(pl);
    return o;
  }
  static operand move_of(place pl) {
    operand o;
    o.kind = operand_kind::move;
    o.p = std::move(pl);
    return o;
  }
  static operand constant_of(const_value cv) {
    operand o;
    o.kind = operand_kind::constant;
    o.c = std::move(cv);
    return o;
  }
};

// ---------------------------------------------------------------------------
// Rvalues

enum class binop : uint8_t {
  add, sub, mul, div, rem, band, bor, bxor, shl, shr, // arithmetic: wraps at the type width
  eq, ne, lt, le, gt, ge,                             // comparisons by the operand type
  div_ok,   // bool: `l / r` and `l % r` are defined (r != 0, and not MIN / -1 for signed)
  shift_ok, // bool: `r` as unsigned is below the bit width of `l`
};

enum class unop : uint8_t { neg, lnot, bitnot };

enum class cast_kind : uint8_t {
  int_to_int,     // truncate / sign- or zero-extend by the source signedness
  int_to_float,
  float_to_int,
  float_to_float,
  bool_to_int,
  int_to_bool,    // x != 0
  enum_to_int,
  int_to_enum,
  ptr_to_int,
  int_to_ptr,
};

enum class borrow_kind : uint8_t { shared, mut };

enum class aggregate_kind : uint8_t { tuple, class_, array, variant, lambda };

// Built-in operations: `rvalue intrinsic` (aux = id) without control flow, and
// `call(intrinsic)` (fn = id) for those that allocate or may run user code.
enum class intrinsic_id : uint32_t {
  // call: args = the initial value (none for `unit`), then, under `with allocator = a`, the
  // place of `a` (its address is passed); type_args = {T, 1 under `with` else 0}.
  // Result: variant(unique T / shared T, error).
  make_unique,
  make_shared,
  // rvalue: ops = a `shared T` / `shared runtime I` value. `shared_clone` adds a strong
  // reference and gives the same value; `strong_count` reads the count (u64).
  shared_clone,
  strong_count,
};

const char *intrinsic_name(intrinsic_id id);

// The `allocate` / `free` methods of the allocator class `class_tid` (`with allocator = a`).
bool allocator_fns(const sema_result &sema, uint32_t class_tid, uint32_t &alloc_fn, uint32_t &free_fn);

enum class rvalue_kind : uint8_t {
  use,
  binary,
  unary,
  cast,
  ref,          // borrow_kind, place
  make_view,    // borrow_kind, place
  len,          // place
  discriminant, // place
  aggregate,    // aggregate_kind, operands; aux = variant alternative
  make_runtime, // operands[0] = data; aux = class tid, aux2 = interface index
  error_slot,   // aux = error index
  link_id,      // aux = link-id request index
  size_of,      // aux = type id
  align_of,     // aux = type id
  intrinsic,    // aux = intrinsic id, operands
};

struct rvalue {
  rvalue_kind kind = rvalue_kind::use;
  uint32_t type_id = 0; // type of the produced value
  binop bop = binop::add;
  unop uop = unop::neg;
  cast_kind ck = cast_kind::int_to_int;
  borrow_kind bk = borrow_kind::shared;
  aggregate_kind ak = aggregate_kind::tuple;
  std::vector<operand> ops;
  place p;
  uint32_t aux = 0;
  uint32_t aux2 = 0;
};

// ---------------------------------------------------------------------------
// Statements and terminators

enum class statement_kind : uint8_t { assign, storage_live, storage_dead, set_drop_flag, nop };

struct statement {
  statement_kind kind = statement_kind::nop;
  source_loc loc;
  place dst;          // assign
  rvalue rv;          // assign
  local_id local = 0; // storage_live / storage_dead / set_drop_flag
  bool flag = false;  // set_drop_flag
};

enum class trap_kind : uint8_t {
  arith_div,      // division / remainder by zero or MIN / -1
  arith_shift,    // shift count out of range
  bounds,         // index out of range
  missing_return, // fell off the end of a value-returning function
  bad_enum,       // enum value outside the declared set in an exhaustive match
  assert_failed,
};

enum class terminator_kind : uint8_t { none, goto_, switch_int, call, drop, return_, trap, unreachable };

enum class callee_kind : uint8_t { direct, fn_ptr, virtual_, intrinsic };

struct switch_case {
  int64_t value = 0; // canonical ct_int value of the discriminant
  block_id target = no_block;
};

struct terminator {
  terminator_kind kind = terminator_kind::none;
  source_loc loc;
  block_id target = no_block;   // goto / call / drop continuation
  // switch_int
  operand discr;
  std::vector<switch_case> cases;
  block_id otherwise = no_block;
  // call
  callee_kind ck = callee_kind::direct;
  uint32_t fn = 0;              // direct: function index; intrinsic: intrinsic id
  uint32_t iface = 0;           // virtual: interface index
  uint32_t method = 0;          // virtual: method index
  operand callee;               // fn_ptr: pointer; virtual: receiver
  std::vector<operand> args;
  std::vector<uint32_t> type_args; // intrinsic arguments (see intrinsic_id)
  place dest;                   // call result
  // drop
  place drop_place;
  // trap
  trap_kind trap = trap_kind::assert_failed;
};

struct basic_block {
  std::vector<statement> stmts;
  terminator term;
};

struct body {
  uint32_t fn_index = 0;
  std::vector<local_decl> locals;
  std::vector<basic_block> blocks;
  uint32_t arg_count = 0;
};

// A function the lowering does not support yet (it keeps the AST code generator).
struct skipped_fn {
  uint32_t fn_index = 0;
  std::string reason;
  source_loc loc;
};

struct module {
  std::vector<body> bodies;
  std::vector<skipped_fn> skipped;
};

// ---------------------------------------------------------------------------
// Entry points

// Lowers one function. On an unsupported construct returns false with `reason`/`loc` set and
// leaves `out` unspecified.
bool lower_function(const sema_result &sema, uint32_t fn_index, body &out, std::string &reason,
                    source_loc &loc);
// Lowers every function with a body.
module lower_module(const sema_result &sema);

// Structural validation: terminators, block targets, local indices, operand and place types.
bool validate(const sema_result &sema, const body &b, std::string &err);

// Removes blocks unreachable from bb0 and renumbers the rest.
void remove_unreachable_blocks(body &b);

// Stable textual form.
std::string print_body(const sema_result &sema, const body &b);
std::string print_module(const sema_result &sema, const module &m);

// Type of a place / operand / rvalue (UINT32_MAX when it cannot be determined).
uint32_t place_type(const body &b, const sema_result &sema, const place &p);
uint32_t operand_type(const body &b, const sema_result &sema, const operand &o);

} // namespace ta_comp::mir
