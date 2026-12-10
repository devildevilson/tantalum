// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// Lowering AST + semantic side tables -> MIR. This is the only consumer of `expr_info` /
// `stmt_info` on the MIR path: after it, a body depends on nothing but `sema_result` tables.
//
// Supported so far: scalar values (integers, characters, bool, floats), local variables,
// arithmetic with explicit checks, comparisons, short-circuit logic, scalar casts, `if`,
// `while`, `for` over integer ranges, C-style `for`, `break` / `continue`, `return`, `do` /
// `unsafe` blocks and direct calls of free functions taking and returning scalars. Anything else
// stops lowering of that function with a reason (it keeps the AST code generator).

#include "mir.hpp"

#include <optional>
#include <unordered_map>

namespace ta_comp::mir {

namespace {

struct unsupported {
  std::string reason;
  source_loc loc;
};

using fn_index_map = std::unordered_map<std::string, uint32_t>;

const char *expr_kind_name(expr_kind k) {
  static const char *const names[] = {
      "integer literal", "float literal", "bool literal", "null", "string literal", "char literal", "name",
      "this", "tuple literal", "unary operator", "move", "binary operator", "in", "ternary", "or",
      "is", "type value", "type construction", "meta", "lambda", "call", "field access", "index",
      "spread", "default argument", "inferred const parameter"};
  auto i = static_cast<size_t>(k);
  return i < sizeof(names) / sizeof(names[0]) ? names[i] : "expression";
}

const char *stmt_kind_name(stmt_kind k) {
  static const char *const names[] = {
      "declaration", "local function", "tuple destructuring", "destructuring assignment", "assignment",
      "expression statement", "return", "if", "match", "while", "range for", "for each", "C-style for",
      "defer", "unsafe block", "static", "do block", "with", "break", "continue"};
  auto i = static_cast<size_t>(k);
  return i < sizeof(names) / sizeof(names[0]) ? names[i] : "statement";
}

class builder {
public:
  builder(const sema_result &sema, const fn_index_map &fns, uint32_t fn_index, body &b)
      : sema_(sema), fns_(fns), fn_(sema.functions[fn_index]), b_(b) {
    b_ = body{};
    b_.fn_index = fn_index;
  }

  void run() {
    auto eit = sema_.fn_expr_info.find(fn_.elf_symbol);
    auto sit = sema_.fn_stmt_info.find(fn_.elf_symbol);
    einfo_ = eit != sema_.fn_expr_info.end() ? &eit->second : nullptr;
    sinfo_ = sit != sema_.fn_stmt_info.end() ? &sit->second : nullptr;
    tid_bool_ = find_kind(sem_type_kind::bool_t);
    tid_unit_ = find_kind(sem_type_kind::unit);

    source_loc fn_loc = fn_.body && !fn_.body->empty() ? fn_.body->front()->loc : source_loc{};
    if (fn_.is_ctor || fn_.is_copy || fn_.is_move || fn_.is_swap) throw unsupported{"special member", fn_loc};
    const auto &rt = sema_.types[fn_.ret_type_id];
    if (!is_scalar(fn_.ret_type_id) && rt.kind != sem_type_kind::unit && rt.kind != sem_type_kind::error_t) {
      throw unsupported{"result type " + rt.name, fn_loc};
    }

    new_local(fn_.ret_type_id, local_kind::return_slot, "", true, fn_loc);
    scopes_.emplace_back();
    for (const auto &p : fn_.params) {
      const auto &pt = sema_.types[p.type_id];
      if (p.is_this) throw unsupported{"method receiver", fn_loc};
      if (param_passed_by_ptr(p, pt, fn_.is_copy, fn_.export_abi == "C")) {
        throw unsupported{"parameter '" + p.name + "' passed by pointer", fn_loc};
      }
      if (!is_scalar(p.type_id)) throw unsupported{"parameter type " + pt.name, fn_loc};
      local_id l = new_local(p.type_id, local_kind::arg, p.name, p.is_mut, fn_loc);
      scopes_.back().names.emplace_back(p.name, l);
    }
    b_.arg_count = static_cast<uint32_t>(fn_.params.size());

    cur_ = new_block();
    if (fn_.body) {
      for (const auto &s : *fn_.body) lower_stmt(s.get());
    }
    if (!terminated()) {
      source_loc end_loc = fn_.body && !fn_.body->empty() ? fn_.body->back()->loc : fn_loc;
      exit_scopes(0, end_loc);
      if (falls_off_ok()) {
        return_success(end_loc);
      } else {
        terminator t;
        t.kind = terminator_kind::trap;
        t.trap = trap_kind::missing_return;
        t.loc = end_loc;
        terminate(std::move(t));
      }
    }
  }

private:
  const sema_result &sema_;
  const fn_index_map &fns_;
  const sem_fn &fn_;
  body &b_;
  const std::unordered_map<const expr *, expr_info> *einfo_ = nullptr;
  const std::unordered_map<const stmt *, stmt_info> *sinfo_ = nullptr;
  uint32_t tid_bool_ = UINT32_MAX;
  uint32_t tid_unit_ = UINT32_MAX;
  block_id cur_ = no_block;

  struct scope {
    std::vector<std::pair<std::string, local_id>> names;
    std::vector<local_id> storage; // user locals with storage_live in this scope
  };
  std::vector<scope> scopes_;

  struct loop_frame {
    block_id cont = no_block;
    block_id brk = no_block;
    size_t scope_depth = 0;
  };
  std::vector<loop_frame> loops_;

  // Falling off the end is a normal exit: unit result, `: error` (success) or a test body
  // (its result is the destructor error, zero without destructors).
  bool falls_off_ok() const {
    sem_type_kind k = sema_.types[fn_.ret_type_id].kind;
    return fn_.is_test || k == sem_type_kind::unit || k == sem_type_kind::error_t;
  }

  void return_success(source_loc loc) {
    if (sema_.types[fn_.ret_type_id].kind != sem_type_kind::unit) {
      assign(place::local(return_local), use_rv(int_const(fn_.ret_type_id, 0)), loc);
    }
    terminate_kind(terminator_kind::return_, loc);
  }

  // -------------------------------------------------------------------------
  // Types

  uint32_t find_kind(sem_type_kind k) const {
    for (uint32_t i = 0; i < sema_.types.size(); ++i) {
      if (sema_.types[i].kind == k) return i;
    }
    return UINT32_MAX;
  }

  bool is_scalar(uint32_t tid) const {
    sem_type_kind k = sema_.types[tid].kind;
    return is_int_type(k) || is_char_type(k) || is_float_type(k) || k == sem_type_kind::bool_t;
  }

  void require_scalar(uint32_t tid, source_loc loc) const {
    if (!is_scalar(tid)) throw unsupported{"value of type " + sema_.types[tid].name, loc};
  }

  const expr_info &info(const expr *e) const {
    if (einfo_) {
      auto it = einfo_->find(e);
      if (it != einfo_->end()) return it->second;
    }
    throw unsupported{"expression without semantic info", e->loc};
  }

  const stmt_info *sinfo(const stmt *s) const {
    if (!sinfo_) return nullptr;
    auto it = sinfo_->find(s);
    return it == sinfo_->end() ? nullptr : &it->second;
  }

  // -------------------------------------------------------------------------
  // Construction helpers

  local_id new_local(uint32_t tid, local_kind kind, const std::string &name, bool is_mut, source_loc loc) {
    local_decl ld;
    ld.type_id = tid;
    ld.kind = kind;
    ld.name = name;
    ld.is_mut = is_mut;
    ld.loc = loc;
    b_.locals.push_back(std::move(ld));
    return static_cast<local_id>(b_.locals.size() - 1);
  }

  local_id new_temp(uint32_t tid, source_loc loc) { return new_local(tid, local_kind::temp, "", true, loc); }

  block_id new_block() {
    b_.blocks.emplace_back();
    return static_cast<block_id>(b_.blocks.size() - 1);
  }

  bool terminated() const { return b_.blocks[cur_].term.kind != terminator_kind::none; }

  // Code after `return` / `break` / `continue` goes into a fresh (unreachable) block.
  void ensure_open() {
    if (terminated()) cur_ = new_block();
  }

  void push(statement st) { b_.blocks[cur_].stmts.push_back(std::move(st)); }

  void assign(place dst, rvalue rv, source_loc loc) {
    statement st;
    st.kind = statement_kind::assign;
    st.loc = loc;
    st.dst = std::move(dst);
    st.rv = std::move(rv);
    push(std::move(st));
  }

  void storage(statement_kind k, local_id l, source_loc loc) {
    statement st;
    st.kind = k;
    st.local = l;
    st.loc = loc;
    push(std::move(st));
  }

  void terminate(terminator t) { b_.blocks[cur_].term = std::move(t); }

  void terminate_kind(terminator_kind k, source_loc loc) {
    terminator t;
    t.kind = k;
    t.loc = loc;
    terminate(std::move(t));
  }

  void goto_block(block_id target, source_loc loc) {
    terminator t;
    t.kind = terminator_kind::goto_;
    t.target = target;
    t.loc = loc;
    terminate(std::move(t));
  }

  // switch_int on a bool: 0 -> if_false, otherwise -> if_true
  void branch(operand cond, block_id if_true, block_id if_false, source_loc loc) {
    terminator t;
    t.kind = terminator_kind::switch_int;
    t.discr = std::move(cond);
    t.cases.push_back({0, if_false});
    t.otherwise = if_true;
    t.loc = loc;
    terminate(std::move(t));
  }

  // Continue in a fresh block when `cond` holds, trap otherwise.
  void check(operand cond, trap_kind kind, source_loc loc) {
    block_id ok = new_block();
    block_id bad = new_block();
    branch(std::move(cond), ok, bad, loc);
    cur_ = bad;
    terminator t;
    t.kind = terminator_kind::trap;
    t.trap = kind;
    t.loc = loc;
    terminate(std::move(t));
    cur_ = ok;
  }

  static rvalue use_rv(operand o) {
    rvalue rv;
    rv.kind = rvalue_kind::use;
    rv.type_id = o.kind == operand_kind::constant ? o.c.type_id : 0;
    rv.ops.push_back(std::move(o));
    return rv;
  }

  rvalue use_of(operand o) const {
    rvalue rv = use_rv(std::move(o));
    rv.type_id = operand_type(b_, sema_, rv.ops[0]);
    return rv;
  }

  static operand int_const(uint32_t tid, int64_t v) {
    const_value c;
    c.kind = const_kind::int_;
    c.type_id = tid;
    c.i = v;
    return operand::constant_of(std::move(c));
  }

  rvalue binary_rv(binop op, operand a, operand b, uint32_t result_tid) const {
    rvalue rv;
    rv.kind = rvalue_kind::binary;
    rv.bop = op;
    rv.type_id = result_tid;
    rv.ops.push_back(std::move(a));
    rv.ops.push_back(std::move(b));
    return rv;
  }

  // -------------------------------------------------------------------------
  // Scopes

  local_id lookup(const std::string &name, source_loc loc) const {
    for (size_t si = scopes_.size(); si > 0; --si) {
      const auto &names = scopes_[si - 1].names;
      for (size_t i = names.size(); i > 0; --i) {
        if (names[i - 1].first == name) return names[i - 1].second;
      }
    }
    throw unsupported{"non-local name '" + name + "'", loc};
  }

  // storage_dead for user locals of scopes deeper than `depth` (scopes stay on the stack: the
  // caller jumps out of them)
  void exit_scopes(size_t depth, source_loc loc) {
    for (size_t si = scopes_.size(); si > depth; --si) {
      const auto &st = scopes_[si - 1].storage;
      for (size_t i = st.size(); i > 0; --i) storage(statement_kind::storage_dead, st[i - 1], loc);
    }
  }

  void lower_block(const std::vector<stmt_ptr> &stmts) {
    scopes_.emplace_back();
    for (const auto &s : stmts) lower_stmt(s.get());
    if (!terminated()) {
      source_loc loc = stmts.empty() ? source_loc{} : stmts.back()->loc;
      exit_scopes(scopes_.size() - 1, loc);
    }
    scopes_.pop_back();
  }

  // -------------------------------------------------------------------------
  // Expressions

  std::optional<operand> constant_of(const expr_info &ei) const {
    const_value c;
    c.type_id = ei.type_id;
    if (ei.is_const_bool) {
      c.kind = const_kind::bool_;
      c.b = ei.const_bool;
    } else if (ei.is_const_int) {
      c.kind = const_kind::int_;
      c.i = ei.const_int;
    } else if (ei.is_const_float) {
      c.kind = const_kind::float_;
      c.f = ei.const_float;
    } else {
      return std::nullopt;
    }
    return operand::constant_of(std::move(c));
  }

  // Constant or plain local read: evaluating it later gives the same value.
  bool is_simple(const expr *e) const {
    const auto &ei = info(e);
    if (ei.is_const_bool || ei.is_const_int || ei.is_const_float) return true;
    return e->kind == expr_kind::ident;
  }

  // An operand for `e`. Non-trivial expressions are computed into a temporary first.
  operand lower_operand(const expr *e) {
    const auto &ei = info(e);
    require_scalar(ei.type_id, e->loc);
    if (auto c = constant_of(ei)) return *c;
    if (e->kind == expr_kind::ident) return operand::copy_of(place::local(lookup(e->text, e->loc)));
    return materialize(e);
  }

  // Always a temporary: the value is fixed at this point of evaluation.
  operand materialize(const expr *e) {
    const auto &ei = info(e);
    require_scalar(ei.type_id, e->loc);
    if (auto c = constant_of(ei)) return *c;
    local_id t = new_temp(ei.type_id, e->loc);
    lower_into(e, place::local(t));
    return operand::copy_of(place::local(t));
  }

  // Writes the value of `e` into `dst`, a temporary or a not yet visible local.
  void lower_into(const expr *e, const place &dst) {
    const auto &ei = info(e);
    require_scalar(ei.type_id, e->loc);
    if (auto c = constant_of(ei)) {
      assign(dst, use_of(*c), e->loc);
      return;
    }
    switch (e->kind) {
      case expr_kind::ident:
        assign(dst, use_of(operand::copy_of(place::local(lookup(e->text, e->loc)))), e->loc);
        return;
      case expr_kind::binary:
        lower_binary(e, ei, dst);
        return;
      case expr_kind::unary:
        lower_unary(e, ei, dst);
        return;
      case expr_kind::call:
        lower_call(e, ei, dst);
        return;
      default:
        throw unsupported{expr_kind_name(e->kind), e->loc};
    }
  }

  static std::optional<binop> map_binop(token_kind op) {
    switch (op) {
      case token_kind::plus: return binop::add;
      case token_kind::minus: return binop::sub;
      case token_kind::star: return binop::mul;
      case token_kind::slash: return binop::div;
      case token_kind::percent: return binop::rem;
      case token_kind::amp: return binop::band;
      case token_kind::pipe: return binop::bor;
      case token_kind::caret: return binop::bxor;
      case token_kind::shl: return binop::shl;
      case token_kind::shr: return binop::shr;
      case token_kind::eq_eq: return binop::eq;
      case token_kind::bang_eq: return binop::ne;
      case token_kind::lt: return binop::lt;
      case token_kind::lt_eq: return binop::le;
      case token_kind::gt: return binop::gt;
      case token_kind::gt_eq: return binop::ge;
      default: return std::nullopt;
    }
  }

  static std::optional<binop> map_compound(token_kind op) {
    switch (op) {
      case token_kind::plus_eq: return binop::add;
      case token_kind::minus_eq: return binop::sub;
      case token_kind::star_eq: return binop::mul;
      case token_kind::slash_eq: return binop::div;
      case token_kind::percent_eq: return binop::rem;
      case token_kind::amp_eq: return binop::band;
      case token_kind::pipe_eq: return binop::bor;
      case token_kind::caret_eq: return binop::bxor;
      case token_kind::shl_eq: return binop::shl;
      case token_kind::shr_eq: return binop::shr;
      default: return std::nullopt;
    }
  }

  // Arithmetic `a op b` of type `tid` with the run-time checks of the language.
  rvalue checked_arith(binop op, operand a, operand b, uint32_t tid, source_loc loc) {
    sem_type_kind k = sema_.types[tid].kind;
    if (is_int_type(k) && (op == binop::div || op == binop::rem)) {
      local_id ok = new_temp(tid_bool_, loc);
      assign(place::local(ok), binary_rv(binop::div_ok, a, b, tid_bool_), loc);
      check(operand::copy_of(place::local(ok)), trap_kind::arith_div, loc);
    } else if (is_int_type(k) && (op == binop::shl || op == binop::shr)) {
      local_id ok = new_temp(tid_bool_, loc);
      assign(place::local(ok), binary_rv(binop::shift_ok, a, b, tid_bool_), loc);
      check(operand::copy_of(place::local(ok)), trap_kind::arith_shift, loc);
    }
    return binary_rv(op, std::move(a), std::move(b), tid);
  }

  void lower_binary(const expr *e, const expr_info &ei, const place &dst) {
    if (ei.is_op_overload) throw unsupported{"overloaded operator", e->loc};
    if (e->op == token_kind::amp_amp || e->op == token_kind::pipe_pipe) {
      lower_into(e->lhs.get(), dst);
      block_id rhs_bb = new_block();
      block_id join = new_block();
      if (e->op == token_kind::amp_amp) {
        branch(operand::copy_of(dst), rhs_bb, join, e->loc);
      } else {
        branch(operand::copy_of(dst), join, rhs_bb, e->loc);
      }
      cur_ = rhs_bb;
      lower_into(e->rhs.get(), dst);
      goto_block(join, e->loc);
      cur_ = join;
      return;
    }
    auto op = map_binop(e->op);
    if (!op) throw unsupported{"binary operator", e->loc};
    // Left to right: the left operand is fixed before the right one is evaluated.
    operand a = is_simple(e->rhs.get()) ? lower_operand(e->lhs.get()) : materialize(e->lhs.get());
    operand b = lower_operand(e->rhs.get());
    uint32_t lt = info(e->lhs.get()).type_id;
    if (info(e->rhs.get()).type_id != lt) throw unsupported{"mixed operand types", e->loc};
    rvalue rv = (*op >= binop::eq) ? binary_rv(*op, std::move(a), std::move(b), tid_bool_)
                                   : checked_arith(*op, std::move(a), std::move(b), lt, e->loc);
    if (rv.type_id != ei.type_id) throw unsupported{"binary result type", e->loc};
    assign(dst, std::move(rv), e->loc);
  }

  void lower_unary(const expr *e, const expr_info &ei, const place &dst) {
    if (ei.is_op_overload) throw unsupported{"overloaded operator", e->loc};
    rvalue rv;
    rv.kind = rvalue_kind::unary;
    rv.type_id = ei.type_id;
    switch (e->op) {
      case token_kind::minus: rv.uop = unop::neg; break;
      case token_kind::bang: rv.uop = unop::lnot; break;
      case token_kind::tilde: rv.uop = unop::bitnot; break;
      default: throw unsupported{"unary operator", e->loc};
    }
    rv.ops.push_back(lower_operand(e->lhs.get()));
    if (operand_type(b_, sema_, rv.ops[0]) != ei.type_id) throw unsupported{"unary operand type", e->loc};
    assign(dst, std::move(rv), e->loc);
  }

  // Integer-like kind used by casts: characters behave as unsigned integers of their width.
  static sem_type_kind cast_kind_of(sem_type_kind k) {
    if (k == sem_type_kind::c8) return sem_type_kind::u8;
    if (k == sem_type_kind::c16) return sem_type_kind::u16;
    if (k == sem_type_kind::c32) return sem_type_kind::u32;
    return k;
  }

  void lower_cast(const expr *e, const expr_info &ei, const place &dst) {
    if (e->elems.size() != 1) throw unsupported{"cast arity", e->loc};
    operand src = lower_operand(e->elems[0].get());
    uint32_t stid = operand_type(b_, sema_, src);
    if (stid == ei.type_id) {
      assign(dst, use_of(std::move(src)), e->loc);
      return;
    }
    sem_type_kind sk = cast_kind_of(sema_.types[stid].kind);
    sem_type_kind dk = cast_kind_of(sema_.types[ei.type_id].kind);
    rvalue rv;
    rv.kind = rvalue_kind::cast;
    rv.type_id = ei.type_id;
    if (dk == sem_type_kind::bool_t && is_int_type(sk)) rv.ck = cast_kind::int_to_bool;
    else if (is_int_type(sk) && is_int_type(dk)) rv.ck = cast_kind::int_to_int;
    else if (sk == sem_type_kind::bool_t && is_int_type(dk)) rv.ck = cast_kind::bool_to_int;
    else if (is_int_type(sk) && is_float_type(dk)) rv.ck = cast_kind::int_to_float;
    else if (is_float_type(sk) && is_int_type(dk)) rv.ck = cast_kind::float_to_int;
    else if (is_float_type(sk) && is_float_type(dk)) rv.ck = cast_kind::float_to_float;
    else throw unsupported{"cast " + sema_.types[stid].name + " -> " + sema_.types[ei.type_id].name, e->loc};
    rv.ops.push_back(std::move(src));
    assign(dst, std::move(rv), e->loc);
  }

  void lower_call(const expr *e, const expr_info &ei, const place &dst) {
    if (ei.is_scalar_cast) {
      lower_cast(e, ei, dst);
      return;
    }
    const bool plain = e->lhs && e->lhs->kind == expr_kind::ident && ei.builtin == expr_builtin_op::none &&
                       !ei.is_method_call && !ei.is_op_overload && !ei.is_functor_call && !ei.is_direct_fn_call &&
                       !ei.is_fn_ptr_call && !ei.is_runtime_method && !ei.is_ctor_call && !ei.is_tuple_ctor &&
                       !ei.is_assert && !ei.is_lambda_ctor && !ei.is_literal_op_call && !ei.is_all_fields_ctor &&
                       !ei.is_array_lit && !ei.is_global_functor && ei.call_args.empty() &&
                       ei.va_param_slot == UINT32_MAX;
    if (!plain) throw unsupported{"call form", e->loc};
    auto fit = fns_.find(ei.resolved_symbol);
    if (fit == fns_.end()) throw unsupported{"call of unknown symbol", e->loc};
    const sem_fn &callee = sema_.functions[fit->second];
    if (callee.params.size() != e->elems.size()) throw unsupported{"call arity", e->loc};
    if (callee.ret_type_id != ei.type_id) throw unsupported{"call result type", e->loc};
    for (const auto &p : callee.params) {
      const auto &pt = sema_.types[p.type_id];
      if (p.is_this || param_passed_by_ptr(p, pt, callee.is_copy, callee.export_abi == "C") || !is_scalar(p.type_id)) {
        throw unsupported{"call of '" + callee.source_name + "' with non-scalar parameters", e->loc};
      }
    }
    terminator t;
    t.kind = terminator_kind::call;
    t.ck = callee_kind::direct;
    t.fn = fit->second;
    t.loc = e->loc;
    for (size_t i = 0; i < e->elems.size(); ++i) {
      bool rest_simple = true;
      for (size_t j = i + 1; j < e->elems.size(); ++j) rest_simple = rest_simple && is_simple(e->elems[j].get());
      operand a = rest_simple ? lower_operand(e->elems[i].get()) : materialize(e->elems[i].get());
      if (operand_type(b_, sema_, a) != callee.params[i].type_id) throw unsupported{"argument type", e->loc};
      t.args.push_back(std::move(a));
    }
    t.dest = dst;
    block_id next = new_block();
    t.target = next;
    terminate(std::move(t));
    cur_ = next;
  }

  // -------------------------------------------------------------------------
  // Statements

  void lower_stmt(const stmt *s) {
    ensure_open();
    switch (s->kind) {
      case stmt_kind::var_decl: lower_var_decl(s); return;
      case stmt_kind::assign: lower_assign(s); return;
      case stmt_kind::expr_stmt: lower_expr_stmt(s); return;
      case stmt_kind::return_stmt: lower_return(s); return;
      case stmt_kind::if_stmt: lower_if(s); return;
      case stmt_kind::while_stmt: lower_while(s); return;
      case stmt_kind::for_range: lower_for_range(s); return;
      case stmt_kind::for_c: lower_for_c(s); return;
      case stmt_kind::break_stmt:
      case stmt_kind::continue_stmt: lower_break_continue(s); return;
      case stmt_kind::do_block:
      case stmt_kind::unsafe_block: lower_block(s->body); return;
      default:
        throw unsupported{stmt_kind_name(s->kind), s->loc};
    }
  }

  void lower_var_decl(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (si && si->is_ct_only) return;
    if (!si || !s->expr1) throw unsupported{"declaration form", s->loc};
    if (si->var_tuple_to_class) throw unsupported{"tuple-to-class declaration", s->loc};
    uint32_t tid = si->var_type_id;
    require_scalar(tid, s->loc);
    if (info(s->expr1.get()).type_id != tid) throw unsupported{"initializer type", s->loc};
    local_id l = new_local(tid, local_kind::user, s->name, s->is_mut, s->loc);
    storage(statement_kind::storage_live, l, s->loc);
    scopes_.back().storage.push_back(l);
    lower_into(s->expr1.get(), place::local(l));
    scopes_.back().names.emplace_back(s->name, l); // visible only after its initializer
  }

  void lower_assign(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (si && (si->is_op_assign || si->is_ctor_first_init)) throw unsupported{"assignment form", s->loc};
    if (s->expr1->kind != expr_kind::ident) throw unsupported{"assignment target", s->loc};
    const auto &li = info(s->expr1.get());
    if (li.resolved_symbol == "__implicit_this_field" || li.is_static_var) throw unsupported{"assignment target", s->loc};
    local_id l = lookup(s->expr1->text, s->loc);
    uint32_t tid = b_.locals[l].type_id;
    require_scalar(tid, s->loc);
    if (s->assign_op == token_kind::eq) {
      operand v = lower_operand(s->expr2.get());
      if (operand_type(b_, sema_, v) != tid) throw unsupported{"assigned value type", s->loc};
      assign(place::local(l), use_of(std::move(v)), s->loc);
      return;
    }
    auto op = map_compound(s->assign_op);
    if (!op) throw unsupported{"compound assignment", s->loc};
    operand v = lower_operand(s->expr2.get());
    if (operand_type(b_, sema_, v) != tid) throw unsupported{"compound assignment operand type", s->loc};
    rvalue rv = checked_arith(*op, operand::copy_of(place::local(l)), std::move(v), tid, s->loc);
    assign(place::local(l), std::move(rv), s->loc);
  }

  void lower_expr_stmt(const stmt *s) {
    const auto &ei = info(s->expr1.get());
    if (ei.type_id == tid_unit_ && s->expr1->kind == expr_kind::call) {
      local_id t = new_temp(tid_unit_, s->loc);
      // Unit-returning call: only calls can have a unit type here.
      const expr *e = s->expr1.get();
      if (ei.is_scalar_cast) throw unsupported{"unit cast", s->loc};
      lower_call(e, ei, place::local(t));
      return;
    }
    materialize(s->expr1.get());
  }

  void lower_return(const stmt *s) {
    if (!s->expr1) {
      if (!falls_off_ok()) throw unsupported{"return without value", s->loc};
      exit_scopes(0, s->loc);
      return_success(s->loc);
      return;
    }
    if (info(s->expr1.get()).type_id != fn_.ret_type_id) throw unsupported{"returned value type", s->loc};
    lower_into(s->expr1.get(), place::local(return_local));
    exit_scopes(0, s->loc);
    terminate_kind(terminator_kind::return_, s->loc);
  }

  void lower_if(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (si && s->is_const_if && si->const_if_taken != 0) {
      if (si->const_if_taken == 1) lower_block(s->body);
      else lower_block(s->else_body);
      return;
    }
    if (si && !si->narrow_var.empty()) throw unsupported{"variant narrowing", s->loc};
    operand c = lower_operand(s->expr1.get());
    block_id then_bb = new_block();
    block_id else_bb = s->else_body.empty() ? no_block : new_block();
    block_id join = new_block();
    branch(std::move(c), then_bb, else_bb == no_block ? join : else_bb, s->loc);
    cur_ = then_bb;
    lower_block(s->body);
    if (!terminated()) goto_block(join, s->loc);
    if (else_bb != no_block) {
      cur_ = else_bb;
      lower_block(s->else_body);
      if (!terminated()) goto_block(join, s->loc);
    }
    cur_ = join;
  }

  void loop_body(const std::vector<stmt_ptr> &stmts, block_id cont, block_id brk, block_id after_body,
                 source_loc loc) {
    loops_.push_back({cont, brk, scopes_.size()});
    lower_block(stmts);
    loops_.pop_back();
    if (!terminated()) goto_block(after_body, loc);
  }

  void lower_while(const stmt *s) {
    block_id cond_bb = new_block();
    goto_block(cond_bb, s->loc);
    cur_ = cond_bb;
    operand c = lower_operand(s->expr1.get());
    block_id body_bb = new_block();
    block_id exit_bb = new_block();
    branch(std::move(c), body_bb, exit_bb, s->loc);
    cur_ = body_bb;
    loop_body(s->body, cond_bb, exit_bb, cond_bb, s->loc);
    cur_ = exit_bb;
  }

  void lower_for_range(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (!si) throw unsupported{"range loop without semantic info", s->loc};
    uint32_t tid = si->var_type_id;
    require_scalar(tid, s->loc);
    local_id idx = new_temp(tid, s->loc);
    lower_into(s->expr1.get(), place::local(idx));
    local_id end = new_temp(tid, s->loc);
    lower_into(s->expr2.get(), place::local(end));

    block_id body_bb = new_block();
    block_id step_bb = new_block();
    block_id exit_bb = new_block();
    block_id cond_bb = no_block;
    local_id c = new_temp(tid_bool_, s->loc);
    if (s->range_inclusive) {
      assign(place::local(c), binary_rv(binop::le, operand::copy_of(place::local(idx)),
                                        operand::copy_of(place::local(end)), tid_bool_), s->loc);
      branch(operand::copy_of(place::local(c)), body_bb, exit_bb, s->loc);
    } else {
      cond_bb = new_block();
      goto_block(cond_bb, s->loc);
      cur_ = cond_bb;
      assign(place::local(c), binary_rv(binop::lt, operand::copy_of(place::local(idx)),
                                        operand::copy_of(place::local(end)), tid_bool_), s->loc);
      branch(operand::copy_of(place::local(c)), body_bb, exit_bb, s->loc);
    }

    // Body: a fresh binding of the loop variable each iteration.
    cur_ = body_bb;
    scopes_.emplace_back();
    local_id var = new_local(tid, local_kind::user, s->name, s->is_mut, s->loc);
    storage(statement_kind::storage_live, var, s->loc);
    scopes_.back().storage.push_back(var);
    scopes_.back().names.emplace_back(s->name, var);
    assign(place::local(var), use_of(operand::copy_of(place::local(idx))), s->loc);
    loops_.push_back({step_bb, exit_bb, scopes_.size() - 1});
    lower_block(s->body);
    loops_.pop_back();
    if (!terminated()) {
      exit_scopes(scopes_.size() - 1, s->loc);
      goto_block(step_bb, s->loc);
    }
    scopes_.pop_back();

    cur_ = step_bb;
    if (s->range_inclusive) {
      local_id at_end = new_temp(tid_bool_, s->loc);
      assign(place::local(at_end), binary_rv(binop::eq, operand::copy_of(place::local(idx)),
                                             operand::copy_of(place::local(end)), tid_bool_), s->loc);
      block_id inc_bb = new_block();
      branch(operand::copy_of(place::local(at_end)), exit_bb, inc_bb, s->loc);
      cur_ = inc_bb;
      assign(place::local(idx), binary_rv(binop::add, operand::copy_of(place::local(idx)), int_const(tid, 1), tid),
             s->loc);
      goto_block(body_bb, s->loc);
    } else {
      assign(place::local(idx), binary_rv(binop::add, operand::copy_of(place::local(idx)), int_const(tid, 1), tid),
             s->loc);
      goto_block(cond_bb, s->loc);
    }
    cur_ = exit_bb;
  }

  void lower_for_c(const stmt *s) {
    scopes_.emplace_back();
    if (s->init_stmt) lower_stmt(s->init_stmt.get());
    block_id cond_bb = new_block();
    block_id body_bb = new_block();
    block_id step_bb = new_block();
    block_id exit_bb = new_block();
    goto_block(cond_bb, s->loc);
    cur_ = cond_bb;
    if (s->expr1) {
      operand c = lower_operand(s->expr1.get());
      branch(std::move(c), body_bb, exit_bb, s->loc);
    } else {
      goto_block(body_bb, s->loc);
    }
    cur_ = body_bb;
    loop_body(s->body, step_bb, exit_bb, step_bb, s->loc);
    cur_ = step_bb;
    if (s->step_stmt) lower_stmt(s->step_stmt.get());
    if (!terminated()) goto_block(cond_bb, s->loc);
    cur_ = exit_bb;
    exit_scopes(scopes_.size() - 1, s->loc);
    scopes_.pop_back();
  }

  void lower_break_continue(const stmt *s) {
    if (loops_.empty()) throw unsupported{"break/continue outside loop", s->loc};
    const auto &lf = loops_.back();
    exit_scopes(lf.scope_depth, s->loc);
    goto_block(s->kind == stmt_kind::break_stmt ? lf.brk : lf.cont, s->loc);
  }
};

fn_index_map build_fn_index(const sema_result &sema) {
  fn_index_map m;
  for (uint32_t i = 0; i < sema.functions.size(); ++i) m.emplace(sema.functions[i].elf_symbol, i);
  return m;
}

bool lower_one(const sema_result &sema, const fn_index_map &fns, uint32_t fn_index, body &out, std::string &reason,
               source_loc &loc) {
  try {
    builder bld(sema, fns, fn_index, out);
    bld.run();
  } catch (const unsupported &u) {
    reason = u.reason;
    loc = u.loc;
    return false;
  }
  remove_unreachable_blocks(out);
  return true;
}

bool has_mir_body(const sem_fn &f) {
  return f.body && !f.is_extern && !f.is_fn_thunk && !f.is_lib_import && !f.is_forward_decl;
}

} // namespace

bool lower_function(const sema_result &sema, uint32_t fn_index, body &out, std::string &reason, source_loc &loc) {
  fn_index_map fns = build_fn_index(sema);
  return lower_one(sema, fns, fn_index, out, reason, loc);
}

module lower_module(const sema_result &sema) {
  module m;
  fn_index_map fns = build_fn_index(sema);
  for (uint32_t i = 0; i < sema.functions.size(); ++i) {
    if (!has_mir_body(sema.functions[i])) continue;
    body b;
    std::string reason;
    source_loc loc{};
    if (lower_one(sema, fns, i, b, reason, loc)) {
      m.bodies.push_back(std::move(b));
    } else {
      m.skipped.push_back({i, reason, loc});
    }
  }
  return m;
}

} // namespace ta_comp::mir
