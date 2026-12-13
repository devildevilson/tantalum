// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// Lowering AST + semantic side tables -> MIR. This is the only consumer of `expr_info` /
// `stmt_info` in code generation: after it, a body depends on nothing but `sema_result` tables.
//
// A construct the lowering does not support stops lowering of its function with a reason; the
// compilation then fails with that reason.

#include "mir.hpp"

#include "ta/format_v0.h"

#include <algorithm>
#include <optional>
#include <unordered_map>

namespace ta_comp::mir {

namespace {

struct unsupported {
  std::string reason;
  source_loc loc;
};

// Symbol -> index tables of the module, built once for all bodies.
struct module_ctx {
  std::unordered_map<std::string, uint32_t> fns;     // elf_symbol -> sema_result::functions
  std::unordered_map<std::string, uint32_t> statics; // global_sym -> sema_result::static_vars
  std::unordered_map<std::string, uint32_t> consts;  // global_sym -> sema_result::module_consts
  std::unordered_map<std::string, uint32_t> errors;  // slot_symbol -> sema_result::errors
};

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
  builder(const sema_result &sema, const module_ctx &mod, uint32_t fn_index, body &b)
      : sema_(sema), mod_(mod), fn_(sema.functions[fn_index]), b_(b) {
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
    tid_usize_ = find_kind(sem_type_kind::usize);
    tid_u32_ = find_kind(sem_type_kind::u32);

    source_loc fn_loc = fn_.body && !fn_.body->empty() ? fn_.body->front()->loc : source_loc{};
    const auto &rt = sema_.types[fn_.ret_type_id];
    if (!is_value(fn_.ret_type_id) && rt.kind != sem_type_kind::unit && rt.kind != sem_type_kind::error_t) {
      throw unsupported{"result type " + rt.name, fn_loc};
    }

    new_local(fn_.ret_type_id, local_kind::return_slot, "", true, fn_loc);
    scopes_.emplace_back();
    for (const auto &p : fn_.params) {
      const auto &pt = sema_.types[p.type_id];
      if (!is_value(p.type_id)) throw unsupported{"parameter type " + pt.name, fn_loc};
      std::string name = p.is_this ? std::string("this") : p.name;
      local_id l = new_local(p.type_id, local_kind::arg, name, p.is_mut, fn_loc);
      b_.locals[l].is_ref_param = param_passed_by_ptr(p, fn_);
      scopes_.back().names.push_back({name, place::local(l), std::nullopt});
    }
    b_.arg_count = static_cast<uint32_t>(fn_.params.size());

    cur_ = new_block();
    if (may_drop_error()) {
      uint32_t et = find_kind(sem_type_kind::error_t);
      derr_ = new_local(et, local_kind::drop_error, "", true, fn_loc);
      assign(place::local(*derr_), use_rv(int_const(et, 0)), fn_loc);
    }
    // A parameter passed by value is owned by this body (one passed by pointer by the caller).
    for (size_t i = 0; i < fn_.params.size(); ++i) {
      const local_id l = static_cast<local_id>(i + 1);
      if (b_.locals[l].is_ref_param) continue;
      scopes_.back().names[i].flag = own(place::local(l), fn_loc);
    }
    if (fallible_ctor()) {
      for (size_t fi = 0; fi < sema_.types[fn_.ctor_class_tid].fields.size(); ++fi) {
        local_id f = new_local(tid_bool_, local_kind::drop_flag, "", true, fn_loc);
        assign(place::local(f), use_of(bool_const(false)), fn_loc);
        ctor_flags_.push_back(f);
      }
    }
    if (fn_.is_ctor) {
      // Fields with a declared default are set top to bottom before the body runs.
      require_value(fn_.ctor_class_tid, fn_loc);
      for (size_t fi = 0; fi < fn_.ctor_field_auto_default.size(); ++fi) {
        if (!fn_.ctor_field_auto_default[fi]) continue;
        place p = lookup("this", fn_loc);
        push_field(p, static_cast<uint32_t>(fi), sema_.types[fn_.ctor_class_tid].fields[fi].type_id, fn_loc);
        operand v = field_default(fn_.ctor_class_tid, fi, fn_loc);
        assign(std::move(p), use_of(std::move(v)), fn_loc);
        if (!ctor_flags_.empty()) assign(place::local(ctor_flags_[fi]), use_of(bool_const(true)), fn_loc);
      }
    }
    if (fn_.body) {
      for (const auto &s : *fn_.body) lower_stmt(s.get());
    }
    if (!terminated()) {
      source_loc end_loc = fn_.body && !fn_.body->empty() ? fn_.body->back()->loc : fn_loc;
      if (falls_off_ok()) {
        finish_return(false, end_loc);
      } else {
        exit_storage(0, end_loc);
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
  const module_ctx &mod_;
  const sem_fn &fn_;
  body &b_;
  const std::unordered_map<const expr *, expr_info> *einfo_ = nullptr;
  const std::unordered_map<const stmt *, stmt_info> *sinfo_ = nullptr;
  uint32_t tid_bool_ = UINT32_MAX;
  uint32_t tid_unit_ = UINT32_MAX;
  uint32_t tid_usize_ = UINT32_MAX;
  uint32_t tid_u32_ = UINT32_MAX; // the type of a variant discriminant
  block_id cur_ = no_block;
  mutable std::unordered_map<uint32_t, bool> value_cache_;

  std::optional<local_id> derr_;  // drop_error: the first error of a fallible destructor
  std::vector<local_id> ctor_flags_; // `ctor : error`: which fields are initialized

  // A name: its place (a narrowed variant is a projection) and the drop flag of its owner.
  struct binding {
    std::string name;
    place p;
    std::optional<local_id> flag;
  };

  // Run when a scope is left, last registered first.
  struct cleanup {
    enum class kind_t { drop, defer, errdefer } kind = kind_t::drop;
    place p; // drop
    uint32_t tid = 0;
    std::optional<local_id> flag;
    const stmt *body = nullptr;  // defer / errdefer
    size_t names_visible = 0;    // names of the scope declared before the defer
    // the semantic tables the body was checked with (an unrolled `const for` has its own)
    const std::unordered_map<const expr *, expr_info> *einfo = nullptr;
    const std::unordered_map<const stmt *, stmt_info> *sinfo = nullptr;
    size_t full = 0; // a temporary of this full expression (0: not a temporary)
  };

  // A full expression being lowered: the temporaries with a destructor it makes are owned by
  // the scope at `depth` until its end.
  struct full_expr {
    size_t id = 0;
    size_t depth = 0;
    std::vector<local_id> held; // temporaries borrowed in it: their storage ends with it
  };
  std::vector<full_expr> full_;
  size_t next_full_ = 0;

  struct scope {
    std::vector<binding> names;
    std::vector<local_id> storage; // user locals with storage_live in this scope
    std::vector<cleanup> cleanups;
  };
  std::vector<scope> scopes_;

  struct loop_frame {
    block_id cont = no_block;
    block_id brk = no_block;
    size_t scope_depth = 0;
  };
  std::vector<loop_frame> loops_;
  std::vector<place> with_allocs_; // `with allocator = a`: the place of `a`, fixed on entry

  // Falling off the end is a normal exit: unit result, `: error` (success) or a test body
  // (its result is the destructor error, zero without destructors).
  bool falls_off_ok() const {
    sem_type_kind k = sema_.types[fn_.ret_type_id].kind;
    return fn_.is_test || k == sem_type_kind::unit || k == sem_type_kind::error_t;
  }

  // Whether a destructor run by this body can fail (conservatively: a type it names can).
  bool may_drop_error() const {
    auto has = [&](uint32_t t) { return t < sema_.types.size() && sema_.types[t].drop_has_error; };
    // The tables of unrolled `const for` iterations count too.
    if (sinfo_) {
      for (const auto &kv : *sinfo_) {
        for (const auto &it : kv.second.const_for_iters) {
          if (has(it.elem_tid)) return true;
          auto eit = sema_.fn_expr_info.find(it.sub_key);
          if (eit != sema_.fn_expr_info.end()) {
            for (const auto &ekv : eit->second) {
              if (has(ekv.second.type_id)) return true;
            }
          }
          auto sit = sema_.fn_stmt_info.find(it.sub_key);
          if (sit != sema_.fn_stmt_info.end()) {
            for (const auto &skv : sit->second) {
              if (has(skv.second.var_type_id)) return true;
            }
          }
        }
      }
    }
    for (const auto &p : fn_.params) {
      if (has(p.type_id)) return true;
    }
    if (einfo_) {
      for (const auto &kv : *einfo_) {
        if (has(kv.second.type_id)) return true;
      }
    }
    if (sinfo_) {
      for (const auto &kv : *sinfo_) {
        if (has(kv.second.var_type_id)) return true;
        for (uint32_t t : kv.second.destr_type_ids) {
          if (has(t)) return true;
        }
      }
    }
    if (fn_.is_ctor) {
      for (const auto &f : sema_.types[fn_.ctor_class_tid].fields) {
        if (has(f.type_id)) return true;
      }
    }
    return false;
  }

  bool fallible_ctor() const { return fn_.is_ctor && sema_.types[fn_.ret_type_id].kind == sem_type_kind::error_t; }

  // A bool temporary holding `rv`.
  operand bool_temp(rvalue rv, source_loc loc) {
    local_id t = new_temp(tid_bool_, loc);
    assign(place::local(t), std::move(rv), loc);
    return operand::copy_of(place::local(t));
  }

  // A temporary of the rvalue's own type holding it.
  operand temp_of(rvalue rv, source_loc loc) {
    local_id t = new_temp(rv.type_id, loc);
    assign(place::local(t), std::move(rv), loc);
    return operand::copy_of(place::local(t));
  }

  // The exit of the function (`return`, falling off the end, `or return`), as the AST code
  // generator builds it: whether the result is an error is decided first; the scopes unwind
  // (`errdefer` runs when it is, or when a destructor failed); a failed `ctor : error` drops the
  // fields it initialized; a destructor error replaces a successful result.
  void finish_return(bool has_value, source_loc loc) {
    const auto &rt = sema_.types[fn_.ret_type_id];
    const place ret = place::local(return_local);
    std::optional<operand> cond;
    bool any_errdefer = false;
    for (const auto &sc : scopes_) {
      for (const auto &c : sc.cleanups) any_errdefer = any_errdefer || c.kind == cleanup::kind_t::errdefer;
    }
    if (!any_errdefer) {
      // nothing consults the condition
    } else if (has_value && rt.kind == sem_type_kind::error_t) {
      cond = bool_temp(binary_rv(binop::ne, operand::copy_of(ret), int_const(fn_.ret_type_id, 0), tid_bool_), loc);
    } else if (has_value && rt.kind == sem_type_kind::variant_t) {
      if (auto a = alt_index(rt, find_kind(sem_type_kind::error_t))) cond = holds(ret, *a, loc);
    }
    unwind(0, cond, true, loc);
    if (!has_value && rt.kind != sem_type_kind::unit && !fn_.is_test) {
      assign(ret, use_rv(int_const(fn_.ret_type_id, 0)), loc);
    }
    if (has_value && fallible_ctor()) {
      operand failed = bool_temp(binary_rv(binop::ne, operand::copy_of(ret), int_const(fn_.ret_type_id, 0), tid_bool_), loc);
      block_id rb = new_block();
      block_id ok = new_block();
      branch(std::move(failed), rb, ok, loc);
      cur_ = rb;
      const auto &ct = sema_.types[fn_.ctor_class_tid];
      for (size_t i = ct.fields.size(); i > 0; --i) {
        const size_t fi = i - 1;
        if (!needs_drop(ct.fields[fi].type_id)) continue;
        place f = lookup("this", loc);
        push_field(f, static_cast<uint32_t>(fi), ct.fields[fi].type_id, loc);
        drop_flagged(f, ctor_flags_[fi], loc);
      }
      goto_block(ok, loc);
      cur_ = ok;
    }
    merge_drop_error(loc);
  }

  void merge_drop_error(source_loc loc) {
    const auto &rt = sema_.types[fn_.ret_type_id];
    const place ret = place::local(return_local);
    if (fn_.is_test) {
      assign(ret, derr_ ? use_of(operand::copy_of(place::local(*derr_))) : use_rv(int_const(fn_.ret_type_id, 0)), loc);
      terminate_kind(terminator_kind::return_, loc);
      return;
    }
    if (!derr_ || rt.kind == sem_type_kind::unit) {
      terminate_kind(terminator_kind::return_, loc);
      return;
    }
    const operand derr = operand::copy_of(place::local(*derr_));
    if (rt.kind == sem_type_kind::error_t) {
      operand ok = bool_temp(binary_rv(binop::eq, operand::copy_of(ret), int_const(fn_.ret_type_id, 0), tid_bool_), loc);
      block_id take = new_block();
      block_id done = new_block();
      branch(std::move(ok), take, done, loc);
      cur_ = take;
      assign(ret, use_of(derr), loc);
      goto_block(done, loc);
      cur_ = done;
      terminate_kind(terminator_kind::return_, loc);
      return;
    }
    std::optional<uint32_t> err_alt;
    if (rt.kind == sem_type_kind::variant_t) err_alt = alt_index(rt, b_.locals[*derr_].type_id);
    if (!err_alt) {
      terminate_kind(terminator_kind::return_, loc);
      return;
    }
    operand has = bool_temp(binary_rv(binop::ne, derr, int_const(b_.locals[*derr_].type_id, 0), tid_bool_), loc);
    operand is_err = holds(ret, *err_alt, loc);
    operand ok_res = bool_temp(binary_rv(binop::eq, is_err, bool_const(false), tid_bool_), loc);
    operand replace = bool_temp(binary_rv(binop::band, has, ok_res, tid_bool_), loc);
    block_id ovr = new_block();
    block_id keep = new_block();
    branch(std::move(replace), ovr, keep, loc);
    cur_ = ovr;
    if (needs_drop(fn_.ret_type_id)) emit_drop(ret, loc);
    assign(ret, variant_rv(fn_.ret_type_id, *err_alt, derr), loc);
    terminate_kind(terminator_kind::return_, loc);
    cur_ = keep;
    terminate_kind(terminator_kind::return_, loc);
  }

  operand bool_const(bool v) const {
    const_value c;
    c.kind = const_kind::bool_;
    c.type_id = tid_bool_;
    c.b = v;
    return operand::constant_of(std::move(c));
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

  // A type whose values the lowering handles: scalars and aggregates of them, references,
  // variants, owners (`unique`, `shared`, `runtime` handles are moved and dropped whole),
  // classes with destructors and user `copy` / `move` / `swap`, lambdas and function values.
  bool is_value(uint32_t tid) const {
    auto it = value_cache_.find(tid);
    if (it != value_cache_.end()) return it->second;
    value_cache_[tid] = false; // recursion guard
    const auto &t = sema_.types[tid];
    bool r = false;
    if (is_scalar(tid)) {
      r = true;
    } else {
      switch (t.kind) {
        case sem_type_kind::tuple_t:
          r = true;
          for (const auto &f : t.fields) r = r && is_value(f.type_id);
          break;
        case sem_type_kind::class_t:
          r = true;
          for (const auto &f : t.fields) r = r && is_value(f.type_id);
          break;
        case sem_type_kind::unique_t:
        case sem_type_kind::shared_t:
        case sem_type_kind::runtime_iface_t:
          r = true;
          break;
        case sem_type_kind::array_t:
        case sem_type_kind::view_t:
          r = is_value(t.elem_type_id);
          break;
        case sem_type_kind::ref_t:
          r = true; // a pointer; what is read through it is checked where it is read
          break;
        case sem_type_kind::unit:
        case sem_type_kind::enum_t:
        case sem_type_kind::flags_t:
        case sem_type_kind::pointer:
        case sem_type_kind::fn_ptr_t:
          r = true;
          break;
        case sem_type_kind::variant_t:
          r = true;
          for (uint32_t a : t.variant_alts) r = r && is_value(a);
          break;
        case sem_type_kind::union_t:
          // Plain bytes: fields are read and written in place, never dropped.
          r = !t.needs_drop;
          for (const auto &f : t.fields) r = r && is_value(f.type_id) && !sema_.types[f.type_id].needs_drop;
          break;
        default:
          break;
      }
    }
    value_cache_[tid] = r;
    return r;
  }

  bool needs_drop(uint32_t tid) const { return sema_.types[tid].needs_drop; }

  // Whether reading (`move_`: moving) a value of `tid` runs a user `copy` (`move`): the class's
  // own, or one of a field.
  bool has_custom(uint32_t tid, bool move_, int depth = 0) const {
    if (depth > 32) return false;
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t && !(move_ ? t.move_symbol : t.copy_symbol).empty()) return true;
    if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
      for (const auto &f : t.fields) {
        if (has_custom(f.type_id, move_, depth + 1)) return true;
      }
    }
    if (t.kind == sem_type_kind::array_t) {
      return t.array_len != 0 && has_custom(t.elem_type_id, move_, depth + 1);
    }
    if (t.kind == sem_type_kind::variant_t) {
      for (uint32_t alt : t.variant_alts) {
        if (has_custom(alt, move_, depth + 1)) return true;
      }
    }
    return false;
  }

  bool has_custom_swap(uint32_t tid, int depth = 0) const {
    if (depth > 32) return false;
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t && !t.swap_symbol.empty()) return true;
    if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
      for (const auto &f : t.fields) {
        if (has_custom_swap(f.type_id, depth + 1)) return true;
      }
    }
    if (t.kind == sem_type_kind::array_t) return t.array_len > 0 && has_custom_swap(t.elem_type_id, depth + 1);
    return false;
  }

  uint32_t strip_ref(uint32_t tid) const {
    while (sema_.types[tid].kind == sem_type_kind::ref_t) tid = sema_.types[tid].elem_type_id;
    return tid;
  }

  void require_value(uint32_t tid, source_loc loc) const {
    if (!is_value(tid)) throw unsupported{"value of type " + sema_.types[tid].name, loc};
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

  const binding &lookup_binding(const std::string &name, source_loc loc) const {
    for (size_t si = scopes_.size(); si > 0; --si) {
      const auto &names = scopes_[si - 1].names;
      for (size_t i = names.size(); i > 0; --i) {
        if (names[i - 1].name == name) return names[i - 1];
      }
    }
    throw unsupported{"non-local name '" + name + "'", loc};
  }

  place lookup(const std::string &name, source_loc loc) const { return lookup_binding(name, loc).p; }

  bool has_binding(const std::string &name) const {
    for (const auto &sc : scopes_) {
      for (const auto &b : sc.names) {
        if (b.name == name) return true;
      }
    }
    return false;
  }

  // storage_dead only, no cleanup: the exits taken without unwinding (a failed `assert` in a
  // test, the trap after a missing `return`).
  void exit_storage(size_t depth, source_loc loc) {
    for (size_t si = scopes_.size(); si > depth; --si) {
      const auto &st = scopes_[si - 1].storage;
      for (size_t i = st.size(); i > 0; --i) storage(statement_kind::storage_dead, st[i - 1], loc);
    }
  }

  // Leaves the scopes deeper than `depth` (they stay on the stack: the caller jumps out of
  // them): their cleanup runs last registered first, then their storage ends. A `defer` body
  // sees only the names declared before it. `errdefer` runs only on the way out of the
  // function, when `err_cond` holds or a destructor has failed.
  void unwind(size_t depth, const std::optional<operand> &err_cond, bool fn_exit, source_loc loc) {
    std::vector<scope> saved(scopes_.begin() + static_cast<std::ptrdiff_t>(depth), scopes_.end());
    for (size_t idx = saved.size(); idx > 0; --idx) {
      scopes_.resize(depth + idx);
      const auto &frame = saved[idx - 1];
      for (size_t i = frame.cleanups.size(); i > 0; --i) {
        const cleanup &c = frame.cleanups[i - 1];
        if (c.kind == cleanup::kind_t::drop) {
          drop_flagged(c.p, c.flag, loc);
          continue;
        }
        if (c.kind == cleanup::kind_t::defer) {
          scopes_.back().names.resize(c.names_visible);
          lower_defer_body(c);
          continue;
        }
        std::optional<operand> cond = fn_exit ? err_cond : std::nullopt;
        if (fn_exit && derr_) {
          operand d = bool_temp(binary_rv(binop::ne, operand::copy_of(place::local(*derr_)),
                                          int_const(b_.locals[*derr_].type_id, 0), tid_bool_), loc);
          cond = cond ? bool_temp(binary_rv(binop::bor, *cond, d, tid_bool_), loc) : d;
        }
        if (!cond) continue;
        block_id run = new_block();
        block_id skip = new_block();
        branch(*cond, run, skip, loc);
        cur_ = run;
        scopes_.back().names.resize(c.names_visible);
        lower_defer_body(c);
        if (!terminated()) goto_block(skip, loc);
        cur_ = skip;
      }
      for (size_t i = frame.storage.size(); i > 0; --i) storage(statement_kind::storage_dead, frame.storage[i - 1], loc);
    }
    scopes_.resize(depth);
    for (auto &f : saved) scopes_.push_back(std::move(f));
  }

  void lower_defer_body(const cleanup &c) {
    const auto *se = einfo_;
    const auto *ss = sinfo_;
    einfo_ = c.einfo;
    sinfo_ = c.sinfo;
    lower_block(c.body->body);
    einfo_ = se;
    sinfo_ = ss;
  }

  // A block in its own scope; `bind` names a place in it (a narrowed variant).
  void lower_block(const std::vector<stmt_ptr> &stmts, std::optional<binding> bind = std::nullopt) {
    std::optional<place> narrowed;
    if (bind && std::any_of(bind->p.proj.begin(), bind->p.proj.end(),
                            [](const projection_elem &e) { return e.kind == proj_kind::downcast; })) {
      narrowed = bind->p;
    }
    scopes_.emplace_back();
    if (bind) scopes_.back().names.push_back(std::move(*bind));
    for (const auto &s : stmts) lower_stmt(s.get());
    if (!terminated()) {
      source_loc loc = stmts.empty() ? source_loc{} : stmts.back()->loc;
      if (narrowed) {
        // The narrowing lasts to the end of the block.
        statement st;
        st.kind = statement_kind::fake_read;
        st.dst = *narrowed;
        st.loc = loc;
        push(std::move(st));
      }
      unwind(scopes_.size() - 1, std::nullopt, false, loc);
    }
    scopes_.pop_back();
  }

  // -------------------------------------------------------------------------
  // Drops

  // Drops the value at `p`, then continues in `next` (a new block when not given).
  void emit_drop(place p, source_loc loc, block_id next = no_block) {
    terminator t;
    t.kind = terminator_kind::drop;
    t.drop_place = std::move(p);
    t.loc = loc;
    if (next == no_block) next = new_block();
    t.target = next;
    terminate(std::move(t));
    cur_ = next;
  }

  // Drops the value at `p` if its owner is alive (`flag`), clearing the flag first.
  void drop_flagged(const place &p, std::optional<local_id> flag, source_loc loc) {
    if (!needs_drop(place_type(b_, sema_, p))) return;
    if (!flag) {
      emit_drop(p, loc);
      return;
    }
    block_id run = new_block();
    block_id skip = new_block();
    branch(operand::copy_of(place::local(*flag)), run, skip, loc);
    cur_ = run;
    assign(place::local(*flag), use_of(bool_const(false)), loc);
    emit_drop(p, loc, skip);
  }

  // The value just written at `p` is owned by the current scope: it is dropped when the scope
  // is left, unless moved out first. Returns the drop flag.
  std::optional<local_id> own(const place &p, source_loc loc) {
    uint32_t tid = place_type(b_, sema_, p);
    if (!needs_drop(tid)) return std::nullopt;
    local_id f = new_local(tid_bool_, local_kind::drop_flag, "", true, loc);
    assign(place::local(f), use_of(bool_const(true)), loc);
    cleanup c;
    c.kind = cleanup::kind_t::drop;
    c.p = p;
    c.tid = tid;
    c.flag = f;
    scopes_.back().cleanups.push_back(std::move(c));
    return f;
  }

  void begin_full() { full_.push_back({++next_full_, scopes_.size(), {}}); }

  // The end of a full expression: its temporaries are dropped (on the paths that leave it early,
  // `unwind` drops them).
  void end_full(source_loc loc) {
    const full_expr f = full_.back();
    full_.pop_back();
    auto &cl = scopes_[f.depth - 1].cleanups;
    std::vector<cleanup> mine;
    for (size_t i = 0; i < cl.size();) {
      if (cl[i].full == f.id) {
        mine.push_back(std::move(cl[i]));
        cl.erase(cl.begin() + static_cast<std::ptrdiff_t>(i));
      } else {
        ++i;
      }
    }
    if (terminated()) return;
    for (size_t i = mine.size(); i > 0; --i) drop_flagged(mine[i - 1].p, mine[i - 1].flag, loc);
    // A borrow of a temporary that is still used after this point outlives it.
    for (size_t i = f.held.size(); i > 0; --i) storage(statement_kind::storage_dead, f.held[i - 1], loc);
  }

  // A temporary holding `e`. One with a destructor lives to the end of the full expression.
  place hold_temp(const expr *e, uint32_t tid) {
    local_id t = new_temp(tid, e->loc);
    lower_into(e, place::local(t));
    // (A zero-sized one, the functor of a named function, holds nothing to outlive.)
    if (!full_.empty() && sema_.types[tid].size != 0) full_.back().held.push_back(t);
    if (!needs_drop(tid)) return place::local(t);
    if (full_.empty()) throw unsupported{"temporary with a destructor outside a statement", e->loc};
    // The flag is clear from the entry: a path that skips the temporary leaves it clear.
    local_id f = new_local(tid_bool_, local_kind::drop_flag, "", true, e->loc);
    statement init;
    init.kind = statement_kind::assign;
    init.dst = place::local(f);
    init.rv = use_of(bool_const(false));
    init.loc = e->loc;
    b_.blocks[0].stmts.insert(b_.blocks[0].stmts.begin(), std::move(init));
    assign(place::local(f), use_of(bool_const(true)), e->loc);
    cleanup c;
    c.kind = cleanup::kind_t::drop;
    c.p = place::local(t);
    c.tid = tid;
    c.flag = f;
    c.full = full_.back().id;
    scopes_[full_.back().depth - 1].cleanups.push_back(std::move(c));
    return place::local(t);
  }

  // A condition evaluated as a full expression of its own (each time it runs).
  operand full_condition(const expr *e) {
    begin_full();
    const size_t before = scopes_[full_.back().depth - 1].cleanups.size();
    operand c = coerce(e, tid_bool_);
    if (scopes_[full_.back().depth - 1].cleanups.size() != before) c = bool_temp(use_of(std::move(c)), e->loc);
    end_full(e->loc);
    return c;
  }

  void drop_temps(const std::vector<place> &temps, source_loc loc) {
    for (size_t i = temps.size(); i > 0; --i) emit_drop(temps[i - 1], loc);
  }

  // -------------------------------------------------------------------------
  // Evaluation order

  // Whether evaluating `e` may change memory: only calls can (through `mut` parameters).
  // An operand evaluated before such an expression is fixed in a temporary first, so it keeps
  // the value it had at its own point of evaluation.
  bool has_call(const expr *e) const {
    if (!e) return false;
    if (e->kind == expr_kind::or_else) return true; // its fallback may run any statement
    if (e->kind == expr_kind::move_expr) return has_custom(info(e).type_id, true);
    if (e->kind == expr_kind::call) {
      const auto &ei = info(e);
      if (!ei.is_scalar_cast && ei.builtin != expr_builtin_op::view_from_agg) return true;
    }
    if (has_call(e->lhs.get()) || has_call(e->rhs.get()) || has_call(e->else_expr.get())) return true;
    for (const auto &x : e->elems) {
      if (has_call(x.get())) return true;
    }
    return false;
  }

  bool any_call(const std::vector<const expr *> &es, size_t from) const {
    for (size_t i = from; i < es.size(); ++i) {
      if (has_call(es[i])) return true;
    }
    return false;
  }

  // -------------------------------------------------------------------------
  // Places

  // The place `e` denotes, or nullopt when `e` is not a place expression.
  std::optional<place> lower_place(const expr *e) {
    switch (e->kind) {
      case expr_kind::this_expr:
        return lookup("this", e->loc);
      case expr_kind::ident: {
        const auto &ei = info(e);
        if (ei.is_error_slot) return std::nullopt; // a value read from its slot
        if (ei.is_static_var || ei.is_module_const) {
          const auto &table = ei.is_static_var ? mod_.statics : mod_.consts;
          auto it = table.find(ei.resolved_symbol);
          if (it == table.end()) throw unsupported{"unknown global '" + e->text + "'", e->loc};
          place p;
          p.base = ei.is_static_var ? base_kind::static_var : base_kind::module_const;
          p.index = it->second;
          if (place_type(b_, sema_, p) != ei.type_id) throw unsupported{"global with a converted type", e->loc};
          require_value(ei.type_id, e->loc);
          return p;
        }
        if (ei.is_global_functor) {
          for (uint32_t i = 0; i < sema_.global_functors.size(); ++i) {
            if (sema_.global_functors[i].global_sym != ei.resolved_symbol) continue;
            place p;
            p.base = base_kind::global_functor;
            p.index = i;
            if (place_type(b_, sema_, p) != ei.type_id) break;
            require_value(ei.type_id, e->loc);
            return p;
          }
          throw unsupported{"global functor '" + e->text + "'", e->loc};
        }
        if (sema_.types[ei.type_id].is_fn_functor) return std::nullopt; // a function as a value
        if (!has_binding(e->text) && constant_of(ei)) return std::nullopt; // a folded constant (`ta::file`)
        if (ei.is_fn_args_tuple) return std::nullopt; // `args`: built from the parameters
        if (ei.resolved_symbol == "__implicit_this_field") {
          place p = lookup("this", e->loc); // a reference capture is the captured variable itself
          push_field(p, ei.field_index, ei.type_id, e->loc);
          return p;
        }
        place p = lookup(e->text, e->loc);
        if (place_type(b_, sema_, p) != ei.type_id) throw unsupported{"name with a converted type", e->loc};
        return p;
      }
      case expr_kind::field: {
        const auto &ei = info(e);
        if (ei.is_union_field) {
          place p = target_place(e->lhs.get());
          const auto &ut = sema_.types[place_type(b_, sema_, p)];
          if (ut.kind != sem_type_kind::union_t || ei.field_index >= ut.fields.size() ||
              ut.fields[ei.field_index].type_id != ei.type_id) {
            throw unsupported{"union field", e->loc};
          }
          projection_elem pe;
          pe.kind = proj_kind::union_field;
          pe.a = ei.field_index;
          pe.type_id = ei.type_id;
          p.proj.push_back(pe);
          return p;
        }
        if (ei.is_runtime_field) {
          // Through `runtime I`: the field's offset comes from the witness.
          auto p = lower_place(e->lhs.get());
          if (p) deref_all(*p);
          if (!p) {
            if (needs_drop(info(e->lhs.get()).type_id)) throw unsupported{"field of a temporary owner", e->loc};
            local_id t = new_temp(info(e->lhs.get()).type_id, e->loc);
            lower_into(e->lhs.get(), place::local(t));
            p = place::local(t);
          }
          const auto &rt = sema_.types[place_type(b_, sema_, *p)];
          if (rt.kind != sem_type_kind::runtime_iface_t) throw unsupported{"field of " + rt.name, e->loc};
          if (sema_.types[ei.type_id].kind == sem_type_kind::ref_t) throw unsupported{"reference field", e->loc};
          projection_elem pe;
          pe.kind = proj_kind::dyn_field;
          pe.a = rt.runtime_iface_idx;
          pe.c = ei.field_index;
          pe.type_id = ei.type_id;
          p->proj.push_back(pe);
          return p;
        }
        place p = ei.is_smart_deref ? smart_payload(e->lhs.get(), ei.target_elem_tid) : target_place(e->lhs.get());
        sem_type_kind bk = sema_.types[place_type(b_, sema_, p)].kind;
        if (bk != sem_type_kind::class_t && bk != sem_type_kind::tuple_t && bk != sem_type_kind::view_t) {
          throw unsupported{"field of " + sema_.types[place_type(b_, sema_, p)].name, e->loc};
        }
        push_field(p, ei.field_index, ei.type_id, e->loc);
        return p;
      }
      case expr_kind::index: {
        const auto &ei = info(e);
        if (ei.is_op_overload) return std::nullopt; // a call; a reference it gives is a place through a temporary
        if (ei.is_tuple_const_index) {
          place p = target_place(e->lhs.get());
          push_field(p, ei.field_index, ei.type_id, e->loc);
          return p;
        }
        place p = target_place(e->lhs.get());
        uint32_t btid = place_type(b_, sema_, p);
        const auto &bt = sema_.types[btid];
        if (bt.kind != sem_type_kind::array_t && bt.kind != sem_type_kind::view_t) {
          throw unsupported{"indexing " + bt.name, e->loc};
        }
        if (strip_ref(info(e->rhs.get()).type_id) != tid_usize_) throw unsupported{"index type", e->loc};
        require_value(ei.type_id, e->loc);
        // The index is fixed now: a later change of its variable does not move the place.
        local_id idx = new_temp(tid_usize_, e->loc);
        coerce_into(e->rhs.get(), tid_usize_, place::local(idx));
        operand len;
        if (bt.kind == sem_type_kind::array_t) {
          len = int_const(tid_usize_, static_cast<int64_t>(bt.array_len));
        } else {
          place lp = p;
          push_field(lp, 1, tid_usize_, e->loc);
          len = operand::copy_of(std::move(lp));
        }
        local_id ok = new_temp(tid_bool_, e->loc);
        assign(place::local(ok), binary_rv(binop::lt, operand::copy_of(place::local(idx)), std::move(len), tid_bool_),
               e->loc);
        check(operand::copy_of(place::local(ok)), trap_kind::bounds, e->loc);
        projection_elem pe;
        pe.kind = proj_kind::index;
        pe.a = idx;
        pe.type_id = ei.type_id;
        p.proj.push_back(pe);
        return p;
      }
      default:
        return std::nullopt;
    }
  }

  // The payload of the `unique` / `shared` owner `e` (a temporary owner lives to the end of the
  // full expression).
  place smart_payload(const expr *e, uint32_t elem_tid) {
    auto p = lower_place(e);
    if (!p) {
      require_value(info(e).type_id, e->loc);
      p = hold_temp(e, info(e).type_id);
    }
    deref_all(*p);
    const auto &t = sema_.types[place_type(b_, sema_, *p)];
    if ((t.kind != sem_type_kind::unique_t && t.kind != sem_type_kind::shared_t) || t.elem_type_id != elem_tid) {
      throw unsupported{"payload of " + t.name, e->loc};
    }
    projection_elem pe;
    pe.kind = proj_kind::deref;
    pe.type_id = elem_tid;
    p->proj.push_back(pe);
    return *p;
  }

  // Follows references: the place of what `p` refers to.
  void deref_all(place &p) const {
    for (;;) {
      uint32_t t = place_type(b_, sema_, p);
      if (sema_.types[t].kind != sem_type_kind::ref_t) return;
      projection_elem pe;
      pe.kind = proj_kind::deref;
      pe.type_id = sema_.types[t].elem_type_id;
      p.proj.push_back(pe);
    }
  }

  // A place of `e` seen through references (`r.x`, `r[i]`, a receiver or an argument).
  place target_place(const expr *e) {
    auto lp = lower_place(e);
    place p = lp ? std::move(*lp) : place_or_temp(e);
    deref_all(p);
    return p;
  }

  // A field of `ref T` is the slot holding the pointer, as a local of that type is; readers
  // go through it with `deref_all`.
  void push_field(place &p, uint32_t index, uint32_t tid, source_loc loc) const {
    (void)loc;
    projection_elem pe;
    pe.kind = proj_kind::field;
    pe.a = index;
    pe.type_id = tid;
    p.proj.push_back(pe);
  }

  // A place holding the value of `e`: its own place, or a temporary with its value.
  place place_or_temp(const expr *e) {
    if (auto p = lower_place(e)) return *p;
    const auto &ei = info(e);
    require_value(ei.type_id, e->loc);
    return hold_temp(e, ei.type_id);
  }

  // A place of `e` whose value the caller takes over (moves out or owns): a temporary is not
  // dropped at the end of the full expression.
  place place_or_owned_temp(const expr *e) {
    if (auto p = lower_place(e)) return *p;
    const auto &ei = info(e);
    require_value(ei.type_id, e->loc);
    local_id t = new_temp(ei.type_id, e->loc);
    lower_into(e, place::local(t));
    return place::local(t);
  }

  // -------------------------------------------------------------------------
  // Expressions

  // A folded value, when it is of the expression's own type (sema also keeps the folded value
  // of a constant initializer on a name converted to a wider type, such as a variant).
  std::optional<operand> constant_of(const expr_info &ei) const {
    const_value c;
    c.type_id = ei.type_id;
    const sem_type_kind k = sema_.types[ei.type_id].kind;
    if (ei.is_const_bool && k == sem_type_kind::bool_t) {
      c.kind = const_kind::bool_;
      c.b = ei.const_bool;
    } else if (ei.is_const_int &&
               (is_int_type(k) || is_char_type(k) || k == sem_type_kind::enum_t || k == sem_type_kind::flags_t)) {
      c.kind = const_kind::int_;
      c.i = ei.const_int;
    } else if (ei.is_const_float && is_float_type(k)) {
      c.kind = const_kind::float_;
      c.f = ei.const_float;
    } else if (ei.is_const_str && k == sem_type_kind::view_t) {
      // Encoded for the element type (UTF-16 / UTF-32 units for c16 / c32).
      c.kind = const_kind::str;
      c.s = ei.const_str;
      c.elem_tid = sema_.types[ei.type_id].elem_type_id;
    } else if (ei.is_fn_addr_of) {
      // The address of a free function as a raw `fn_ptr`.
      auto it = mod_.fns.find(ei.resolved_symbol);
      if (it == mod_.fns.end() || k != sem_type_kind::fn_ptr_t) return std::nullopt;
      c.kind = const_kind::fn_ref;
      c.fn = it->second;
    } else if (ei.tavl_val != nullptr) {
      throw unsupported{"reflection constant", source_loc{}};
    } else {
      return std::nullopt;
    }
    return operand::constant_of(std::move(c));
  }

  // The value at `p` read as a copy: a user `copy` is a call (field by field when only fields
  // have one), anything else a bitwise copy.
  operand read(place p, source_loc loc) {
    uint32_t tid = place_type(b_, sema_, p);
    if (!has_custom(tid, false)) return operand::copy_of(std::move(p));
    local_id t = new_temp(tid, loc);
    transfer(place::local(t), p, tid, false, loc);
    return operand::move_of(place::local(t));
  }

  // The value at `p` moved out (the owner's flag is cleared by the caller).
  operand take(place p, source_loc loc) {
    uint32_t tid = place_type(b_, sema_, p);
    if (!has_custom(tid, true)) return operand::move_of(std::move(p));
    local_id t = new_temp(tid, loc);
    transfer(place::local(t), p, tid, true, loc);
    return operand::move_of(place::local(t));
  }

  // Copies (`move_`: moves) `src` into the uninitialized `dst` (a user `copy` / `move` runs as
  // `has_custom` decides).
  void transfer(const place &dst, const place &src, uint32_t tid, bool move_, source_loc loc) {
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::variant_t) {
      operand tag = temp_of(discriminant_of(src), loc);
      block_id done = new_block();
      block_id invalid = new_block();
      std::vector<switch_case> cases;
      for (uint32_t i = 0; i < t.variant_alts.size(); ++i) cases.push_back({i, new_block()});
      switch_to(std::move(tag), cases, invalid, loc);
      for (const auto &arm : cases) {
        cur_ = arm.target;
        const auto alt = static_cast<uint32_t>(arm.value);
        std::optional<operand> payload;
        if (t.variant_alts[alt] != tid_unit_) {
          place from = downcast(src, alt);
          payload = move_ ? take(std::move(from), loc) : read(std::move(from), loc);
        }
        assign(dst, variant_rv(tid, alt, std::move(payload)), loc);
        goto_block(done, loc);
      }
      cur_ = invalid;
      terminate_kind(terminator_kind::unreachable, loc);
      cur_ = done;
      return;
    }
    if (t.kind == sem_type_kind::array_t) {
      assign(dst, use_of(zero_of(tid)), loc);
      for_each_array_index(t.array_len, loc, [&](const projection_elem &index) {
        place from = src;
        place to = dst;
        from.proj.push_back(index);
        to.proj.push_back(index);
        from.proj.back().type_id = to.proj.back().type_id = t.elem_type_id;
        transfer(to, from, t.elem_type_id, move_, loc);
      });
      return;
    }
    const std::string &sym = move_ ? t.move_symbol : t.copy_symbol;
    if (t.kind == sem_type_kind::class_t && !sym.empty()) {
      auto fit = mod_.fns.find(sym);
      if (fit == mod_.fns.end()) throw unsupported{"special member of " + t.name, loc};
      const sem_fn &f = sema_.functions[fit->second];
      if (f.params.size() != 2) throw unsupported{"special member of " + t.name, loc};
      for (const auto &pp : f.params) {
        if (pp.type_id != tid || !param_passed_by_ptr(pp, f)) {
          throw unsupported{"special member of " + t.name, loc};
        }
      }
      local_id u = new_temp(tid_unit_, loc);
      // A user `move` consumes its source (passed by address): a move operand says so.
      emit_call(fit->second, {operand::copy_of(dst), move_ ? operand::move_of(src) : operand::copy_of(src)},
                place::local(u), loc);
      return;
    }
    for (const auto &f : t.fields) {
      if (f.is_ref_capture) throw unsupported{"field-wise copy of a lambda with a reference capture", loc};
    }
    for (size_t fi = 0; fi < t.fields.size(); ++fi) {
      uint32_t ft = t.fields[fi].type_id;
      place df = dst;
      place sf = src;
      push_field(df, static_cast<uint32_t>(fi), ft, loc);
      push_field(sf, static_cast<uint32_t>(fi), ft, loc);
      if (has_custom(ft, move_)) {
        transfer(df, sf, ft, move_, loc);
      } else {
        assign(df, use_of(move_ ? operand::move_of(sf) : operand::copy_of(sf)), loc);
      }
    }
  }

  // An operand for `e`: a constant, a place read at the point of use, or a temporary.
  operand lower_operand(const expr *e) {
    const auto &ei = info(e);
    require_value(ei.type_id, e->loc);
    if (auto c = constant_of(ei)) return *c;
    if (auto p = lower_place(e)) return read(std::move(*p), e->loc);
    local_id t = new_temp(ei.type_id, e->loc);
    lower_into(e, place::local(t));
    return operand::copy_of(place::local(t));
  }

  // Always a constant or a temporary: the value is fixed at this point of evaluation.
  operand materialize(const expr *e) {
    const auto &ei = info(e);
    require_value(ei.type_id, e->loc);
    if (auto c = constant_of(ei)) return *c;
    local_id t = new_temp(ei.type_id, e->loc);
    lower_into(e, place::local(t));
    return operand::copy_of(place::local(t));
  }

  // Operands of `es` in order; one followed by a call is fixed in a temporary.
  std::vector<operand> lower_operands(const std::vector<const expr *> &es) {
    std::vector<operand> ops;
    for (size_t i = 0; i < es.size(); ++i) {
      ops.push_back(any_call(es, i + 1) ? materialize(es[i]) : lower_operand(es[i]));
    }
    return ops;
  }

  // The value of `e` converted to `want`:
  // taking a reference to a place, reading through references, a tuple into a tuple of the
  // same field types. `fixed` asks for a constant or a temporary (see `materialize`).
  operand coerce(const expr *e, uint32_t want, bool fixed = false) {
    uint32_t have = info(e).type_id;
    if (have == want) return fixed ? materialize(e) : lower_operand(e);
    const auto &wt = sema_.types[want];
    const auto &ht = sema_.types[have];
    if (wt.kind == sem_type_kind::ref_t) {
      local_id t = new_temp(want, e->loc);
      assign(place::local(t), ref_to(e, want), e->loc);
      return operand::copy_of(place::local(t));
    }
    if (wt.kind == sem_type_kind::variant_t) {
      local_id t = new_temp(want, e->loc);
      assign(place::local(t), wrap_variant(e, want), e->loc);
      return operand::copy_of(place::local(t));
    }
    if (ht.kind == sem_type_kind::ref_t) {
      place p = target_place(e);
      if (place_type(b_, sema_, p) != want) throw unsupported{"conversion " + ht.name + " -> " + wt.name, e->loc};
      require_value(want, e->loc);
      if (!fixed && !has_custom(want, false)) return operand::copy_of(std::move(p));
      local_id t = new_temp(want, e->loc);
      assign(place::local(t), use_of(read(std::move(p), e->loc)), e->loc);
      return operand::copy_of(place::local(t));
    }
    if (wt.kind == sem_type_kind::runtime_iface_t) {
      local_id t = new_temp(want, e->loc);
      assign(place::local(t), make_runtime_rv(e, want), e->loc);
      return operand::copy_of(place::local(t));
    }
    if (ht.kind == sem_type_kind::tuple_t && wt.kind == sem_type_kind::tuple_t && ht.fields.size() == wt.fields.size()) {
      place p = place_or_owned_temp(e); // its fields move into the result
      std::vector<operand> ops;
      for (size_t i = 0; i < ht.fields.size(); ++i) {
        if (ht.fields[i].type_id != wt.fields[i].type_id || has_custom(ht.fields[i].type_id, false)) {
          throw unsupported{"tuple field conversion", e->loc};
        }
        place f = p;
        push_field(f, static_cast<uint32_t>(i), ht.fields[i].type_id, e->loc);
        ops.push_back(operand::copy_of(std::move(f)));
      }
      return aggregate_temp(aggregate_kind::tuple, want, std::move(ops), e->loc);
    }
    if (wt.kind == sem_type_kind::flags_t && wt.elem_type_id == have) {
      // A single flag widens to the mask: the same bits.
      rvalue rv;
      rv.kind = rvalue_kind::cast;
      rv.ck = cast_kind::int_to_int;
      rv.type_id = want;
      rv.ops.push_back(materialize(e));
      local_id t = new_temp(want, e->loc);
      assign(place::local(t), std::move(rv), e->loc);
      return operand::copy_of(place::local(t));
    }
    if (ht.kind == sem_type_kind::view_t && wt.kind == sem_type_kind::view_t && ht.elem_type_id == wt.elem_type_id &&
        ht.is_mut_view && !wt.is_mut_view) {
      local_id t = new_temp(want, e->loc);
      assign(place::local(t), intrinsic_rv(intrinsic_id::view_ro, want, {materialize(e)}), e->loc);
      return operand::copy_of(place::local(t));
    }
    throw unsupported{"conversion " + ht.name + " -> " + wt.name, e->loc};
  }

  // -------------------------------------------------------------------------
  // Variants

  rvalue variant_rv(uint32_t vtid, uint32_t alt, std::optional<operand> payload) const {
    rvalue rv;
    rv.kind = rvalue_kind::aggregate;
    rv.ak = aggregate_kind::variant;
    rv.type_id = vtid;
    rv.aux = alt;
    if (payload) rv.ops.push_back(std::move(*payload));
    return rv;
  }

  static std::optional<uint32_t> alt_index(const sem_type &vt, uint32_t tid) {
    for (uint32_t i = 0; i < vt.variant_alts.size(); ++i) {
      if (vt.variant_alts[i] == tid) return i;
    }
    return std::nullopt;
  }

  // `e` as an alternative of the variant `want`:
  // the alternative of `e`'s own type; a reference alternative (`ref mut T` -> `ref T`, a place
  // `T` -> `ref T`); the alternative `e` refers to.
  rvalue wrap_variant(const expr *e, uint32_t want) {
    const auto &vt = sema_.types[want];
    uint32_t have = info(e).type_id;
    const auto &ht = sema_.types[have];
    if (auto a = alt_index(vt, have)) {
      if (ht.kind == sem_type_kind::unit) {
        lower_effect(e);
        return variant_rv(want, *a, std::nullopt);
      }
      return variant_rv(want, *a, lower_operand(e));
    }
    for (uint32_t i = 0; i < vt.variant_alts.size(); ++i) {
      const auto &alt = sema_.types[vt.variant_alts[i]];
      if (alt.kind != sem_type_kind::ref_t) continue;
      if (ht.kind == sem_type_kind::ref_t && ht.elem_type_id == alt.elem_type_id && ht.is_mut_ref == alt.is_mut_ref) {
        return variant_rv(want, i, lower_operand(e));
      }
      // `ref mut T` -> `ref T`, a reference to a derived class, a place of `T` or of a derived
      // class: the same address.
      const bool from_ref = ht.kind == sem_type_kind::ref_t && (!alt.is_mut_ref || ht.is_mut_ref) &&
                            (ht.elem_type_id == alt.elem_type_id || derives_from(ht.elem_type_id, alt.elem_type_id));
      const bool from_place = ht.kind != sem_type_kind::ref_t && (have == alt.elem_type_id || derives_from(have, alt.elem_type_id));
      if (from_ref || from_place) {
        local_id t = new_temp(vt.variant_alts[i], e->loc);
        assign(place::local(t), ref_to(e, vt.variant_alts[i]), e->loc);
        return variant_rv(want, i, operand::copy_of(place::local(t)));
      }
    }
    for (uint32_t i = 0; i < vt.variant_alts.size(); ++i) {
      const auto &alt = sema_.types[vt.variant_alts[i]];
      if (alt.kind == sem_type_kind::flags_t && alt.elem_type_id == have) return variant_rv(want, i, coerce(e, vt.variant_alts[i]));
    }
    if (ht.kind == sem_type_kind::ref_t) {
      if (auto a = alt_index(vt, strip_ref(have))) return variant_rv(want, *a, coerce(e, strip_ref(have)));
    }
    for (uint32_t i = 0; i < vt.variant_alts.size(); ++i) {
      if (sema_.types[vt.variant_alts[i]].kind != sem_type_kind::runtime_iface_t) continue;
      local_id t = new_temp(vt.variant_alts[i], e->loc);
      assign(place::local(t), make_runtime_rv(e, vt.variant_alts[i]), e->loc);
      return variant_rv(want, i, operand::copy_of(place::local(t)));
    }
    throw unsupported{"conversion " + ht.name + " -> " + vt.name, e->loc};
  }

  bool has_witness(uint32_t class_tid, uint32_t iface) const {
    for (const auto &w : sema_.witnesses) {
      if (w.class_tid == class_tid && w.iface_idx == iface) return true;
    }
    return false;
  }

  // `e` as the `runtime I` value `want`, as `emit_coerce_to_runtime` builds it. A class
  // borrowed as `runtime I` is passed by address (the operand is its place); other sources
  // are values. aux = the class whose witness is used (UINT32_MAX: the source's own witness),
  // aux2 = the interface.
  rvalue make_runtime_rv(const expr *e, uint32_t want) {
    const auto &wt = sema_.types[want];
    const uint32_t have = info(e).type_id;
    const auto &ht = sema_.types[have];
    const bool borrow = wt.runtime_own == TA_OWN_BORROW || wt.runtime_own == TA_OWN_MUT_BORROW;
    rvalue rv;
    rv.kind = rvalue_kind::make_runtime;
    rv.type_id = want;
    rv.aux2 = wt.runtime_iface_idx;
    rv.aux = UINT32_MAX;
    if (have == want) throw unsupported{"runtime conversion to itself", e->loc};
    if (ht.kind == sem_type_kind::class_t && borrow) {
      auto p = lower_place(e);
      if (!p) p = hold_temp(e, have);
      rv.aux = have;
      rv.ops.push_back(operand::copy_of(std::move(*p)));
    } else {
      const bool from_ref = ht.kind == sem_type_kind::ref_t && borrow;
      const bool from_owner = (ht.kind == sem_type_kind::unique_t && (borrow || wt.runtime_own == TA_OWN_UNIQUE)) ||
                              (ht.kind == sem_type_kind::shared_t && (borrow || wt.runtime_own == TA_OWN_SHARED));
      const bool from_runtime = ht.kind == sem_type_kind::runtime_iface_t &&
                                (borrow || ht.runtime_own == wt.runtime_own);
      if (!from_ref && !from_owner && !from_runtime) throw unsupported{"conversion " + ht.name + " -> " + wt.name, e->loc};
      if (!from_runtime) rv.aux = ht.elem_type_id;
      // `e` is evaluated once: a place, a temporary owner kept to the end of the full expression,
      // or a value.
      auto p = lower_place(e);
      if (!p && needs_drop(have) && borrow) p = hold_temp(e, have);
      rv.ops.push_back(p ? read(std::move(*p), e->loc) : lower_operand(e));
    }
    if (rv.aux != UINT32_MAX && !has_witness(rv.aux, rv.aux2)) throw unsupported{"runtime conversion without a witness", e->loc};
    return rv;
  }

  rvalue discriminant_of(place p) const {
    rvalue rv;
    rv.kind = rvalue_kind::discriminant;
    rv.type_id = tid_u32_;
    rv.p = std::move(p);
    return rv;
  }

  // The payload place of alternative `alt` of the variant at `p`.
  place downcast(place p, uint32_t alt) const {
    uint32_t vtid = place_type(b_, sema_, p);
    projection_elem pe;
    pe.kind = proj_kind::downcast;
    pe.a = alt;
    pe.type_id = sema_.types[vtid].variant_alts[alt];
    p.proj.push_back(pe);
    return p;
  }

  bool derives_from(uint32_t derived, uint32_t base) const {
    if (derived >= sema_.types.size() || sema_.types[derived].kind != sem_type_kind::class_t) return false;
    for (uint32_t c = sema_.types[derived].base_class_tid; c != UINT32_MAX; c = sema_.types[c].base_class_tid) {
      if (c == base) return true;
    }
    return false;
  }

  // `p` seen as `want`: itself, or its base-class prefix. False when neither.
  bool as_type(place &p, uint32_t want) const {
    const uint32_t have = place_type(b_, sema_, p);
    if (have == want) return true;
    if (!derives_from(have, want)) return false;
    projection_elem pe;
    pe.kind = proj_kind::upcast;
    pe.type_id = want;
    p.proj.push_back(pe);
    return true;
  }

  // A bool temporary: whether the variant at `p` holds alternative `alt`.
  operand holds(const place &p, uint32_t alt, source_loc loc) {
    local_id d = new_temp(tid_u32_, loc);
    assign(place::local(d), discriminant_of(p), loc);
    local_id c = new_temp(tid_bool_, loc);
    assign(place::local(c), binary_rv(binop::eq, operand::copy_of(place::local(d)), int_const(tid_u32_, alt), tid_bool_),
           loc);
    return operand::copy_of(place::local(c));
  }

  void lower_is(const expr *e, const expr_info &ei, const place &dst) {
    if (!ei.is_runtime_variant_is) {
      const_value c;
      c.kind = const_kind::bool_;
      c.type_id = tid_bool_;
      c.b = ei.const_bool;
      assign(dst, use_of(operand::constant_of(std::move(c))), e->loc);
      return;
    }
    uint32_t vtid = info(e->lhs.get()).type_id;
    if (sema_.types[vtid].kind != sem_type_kind::variant_t) throw unsupported{"is on " + sema_.types[vtid].name, e->loc};
    place p = place_or_temp(e->lhs.get());
    local_id d = new_temp(tid_u32_, e->loc);
    assign(place::local(d), discriminant_of(std::move(p)), e->loc);
    assign(dst, binary_rv(binop::eq, operand::copy_of(place::local(d)), int_const(tid_u32_, ei.variant_alt_index), tid_bool_),
           e->loc);
  }

  rvalue error_slot_rv(const std::string &sym, uint32_t tid, source_loc loc) const {
    auto it = mod_.errors.find(sym);
    if (it == mod_.errors.end()) throw unsupported{"unknown error", loc};
    rvalue rv;
    rv.kind = rvalue_kind::error_slot;
    rv.type_id = tid;
    rv.aux = it->second;
    return rv;
  }

  // `src or ...`: the success payload, or on failure (`err` bound to the error) a return, a
  // block yielding the value or leaving, or a fallback value.
  void lower_or(const expr *e, const expr_info &ei, const place &dst) {
    const uint32_t src_tid = ei.or_src_tid;
    if (info(e->lhs.get()).type_id != src_tid) throw unsupported{"or source conversion", e->loc};
    require_value(src_tid, e->loc);
    const bool unit_res = sema_.types[ei.type_id].kind == sem_type_kind::unit;
    const bool bare = ei.or_src_is_bare_err;
    std::optional<place> vp;
    operand bare_v;
    operand failed;
    if (bare) {
      bare_v = materialize(e->lhs.get());
      local_id c = new_temp(tid_bool_, e->loc);
      assign(place::local(c), binary_rv(binop::ne, bare_v, int_const(src_tid, 0), tid_bool_), e->loc);
      failed = operand::copy_of(place::local(c));
    } else {
      // The source is consumed: its payload is moved out on success.
      if (lower_place(e->lhs.get()) && needs_drop(src_tid)) throw unsupported{"or on a place with a destructor", e->loc};
      vp = place_or_owned_temp(e->lhs.get());
      failed = holds(*vp, ei.or_err_alt, e->loc);
    }
    block_id ok_bb = new_block();
    block_id err_bb = new_block();
    block_id done = new_block();
    branch(std::move(failed), err_bb, ok_bb, e->loc);

    cur_ = ok_bb;
    if (!bare && unit_res && needs_drop(sema_.types[src_tid].variant_alts[ei.or_ok_alt])) {
      emit_drop(downcast(*vp, ei.or_ok_alt), e->loc); // `f() or {}` as a statement: the payload is discarded
    }
    if (!bare && !unit_res) {
      place pay = downcast(*vp, ei.or_ok_alt);
      if (place_type(b_, sema_, pay) != ei.type_id) {
        deref_all(pay); // `variant(ref T, ...) or ...` reads through the reference
        if (place_type(b_, sema_, pay) != ei.type_id) throw unsupported{"or result conversion", e->loc};
        assign(dst, use_of(read(std::move(pay), e->loc)), e->loc);
      } else {
        operand v = needs_drop(ei.type_id) ? operand::move_of(std::move(pay)) : operand::copy_of(std::move(pay));
        assign(dst, use_of(std::move(v)), e->loc);
      }
    }
    goto_block(done, e->loc);

    cur_ = err_bb;
    scopes_.emplace_back();
    const uint32_t err_tid = bare ? src_tid : sema_.types[src_tid].variant_alts[ei.or_err_alt];
    std::optional<local_id> err_l;
    if (!ei.or_src_is_void_opt) {
      err_l = new_local(err_tid, local_kind::user, "err", false, e->loc);
      storage(statement_kind::storage_live, *err_l, e->loc);
      scopes_.back().storage.push_back(*err_l);
      operand ev = bare ? bare_v : operand::copy_of(downcast(*vp, ei.or_err_alt));
      assign(place::local(*err_l), use_of(std::move(ev)), e->loc);
      scopes_.back().names.push_back({"err", place::local(*err_l), std::nullopt});
    }
    if (e->or_is_return) {
      const uint32_t rt = fn_.ret_type_id;
      if (e->rhs) {
        coerce_into(e->rhs.get(), rt, place::local(return_local));
      } else if (err_l) {
        if (rt == err_tid) {
          assign(place::local(return_local), use_of(operand::copy_of(place::local(*err_l))), e->loc);
        } else if (auto a = alt_index(sema_.types[rt], err_tid); a && sema_.types[rt].kind == sem_type_kind::variant_t) {
          assign(place::local(return_local), variant_rv(rt, *a, operand::copy_of(place::local(*err_l))), e->loc);
        } else {
          throw unsupported{"or return conversion", e->loc};
        }
      } else if (sema_.types[rt].kind != sem_type_kind::unit) {
        throw unsupported{"or return without a value", e->loc};
      }
      if (!terminated()) finish_return(e->rhs || err_l, e->loc);
    } else if (e->or_is_block) {
      const size_t n = e->or_body.size();
      const size_t limit = ei.or_block_yield_expr ? n - 1 : n;
      for (size_t k = 0; k < limit && !terminated(); ++k) lower_stmt(e->or_body[k].get());
      if (!terminated()) {
        if (ei.or_block_yield_expr && !unit_res) coerce_into(ei.or_block_yield_expr, ei.type_id, dst);
        unwind(scopes_.size() - 1, std::nullopt, false, e->loc);
        goto_block(done, e->loc);
      }
    } else {
      if (unit_res) lower_effect(e->rhs.get());
      else coerce_into(e->rhs.get(), ei.type_id, dst);
      if (!terminated()) {
        unwind(scopes_.size() - 1, std::nullopt, false, e->loc);
        goto_block(done, e->loc);
      }
    }
    scopes_.pop_back();
    cur_ = done;
  }

  // `ref [mut] T` to the place of `e` (a `T`, or a reference to one: a reborrow).
  rvalue ref_to(const expr *e, uint32_t want) {
    const auto &wt = sema_.types[want];
    place p;
    if (sema_.types[info(e).type_id].kind == sem_type_kind::ref_t) {
      p = target_place(e);
    } else if (auto pl = lower_place(e)) {
      p = std::move(*pl);
      deref_all(p);
    } else {
      // A temporary argument: it lives to the end of the full expression.
      p = hold_temp(e, info(e).type_id);
    }
    if (!as_type(p, wt.elem_type_id)) throw unsupported{"reference conversion", e->loc};
    rvalue rv;
    rv.kind = rvalue_kind::ref;
    rv.bk = wt.is_mut_ref ? borrow_kind::mut : borrow_kind::shared;
    rv.type_id = want;
    rv.p = std::move(p);
    return rv;
  }

  // `coerce` for a list evaluated left to right (one followed by a call is fixed first).
  std::vector<operand> coerce_all(const std::vector<const expr *> &es, const std::vector<uint32_t> &want) {
    std::vector<operand> ops;
    for (size_t i = 0; i < es.size(); ++i) ops.push_back(coerce(es[i], want[i], any_call(es, i + 1)));
    return ops;
  }

  // Writes `e` converted to `want` into `dst` (a temporary or a not yet visible local).
  void coerce_into(const expr *e, uint32_t want, const place &dst) {
    if (info(e).type_id == want) {
      lower_into(e, dst);
      return;
    }
    if (sema_.types[want].kind == sem_type_kind::ref_t) {
      assign(dst, ref_to(e, want), e->loc);
      return;
    }
    if (sema_.types[want].kind == sem_type_kind::variant_t) {
      assign(dst, wrap_variant(e, want), e->loc);
      return;
    }
    if (sema_.types[want].kind == sem_type_kind::runtime_iface_t) {
      assign(dst, make_runtime_rv(e, want), e->loc);
      return;
    }
    assign(dst, use_of(coerce(e, want)), e->loc);
  }

  // Writes the value of `e` into `dst`, a temporary or a not yet visible local.
  void lower_into(const expr *e, const place &dst) {
    const auto &ei = info(e);
    require_value(ei.type_id, e->loc);
    if (auto c = constant_of(ei)) {
      assign(dst, use_of(*c), e->loc);
      return;
    }
    if (auto p = lower_place(e)) {
      assign(dst, use_of(read(std::move(*p), e->loc)), e->loc);
      return;
    }
    if (e->kind == expr_kind::call || e->kind == expr_kind::tuple_lit || e->kind == expr_kind::type_ctor) {
      if (ei.is_ctor_call) {
        lower_ctor_call(e, ei, dst);
        return;
      }
      if (ei.is_all_fields_ctor) {
        lower_all_fields(e, ei, dst);
        return;
      }
    }
    switch (e->kind) {
      case expr_kind::binary:
        lower_binary(e, ei, dst);
        return;
      case expr_kind::unary:
        lower_unary(e, ei, dst);
        return;
      case expr_kind::in_op: {
        // `flag in mask`: every bit of the flag is set in the mask.
        const uint32_t ft = strip_ref(info(e->rhs.get()).type_id);
        if (sema_.types[ft].kind != sem_type_kind::flags_t || ei.type_id != tid_bool_) throw unsupported{"in operator", e->loc};
        auto ops = coerce_all({e->lhs.get(), e->rhs.get()}, {ft, ft});
        operand l = ops[0];
        if (l.kind != operand_kind::constant && !l.p.is_plain_local()) {
          local_id t = new_temp(ft, e->loc);
          assign(place::local(t), use_of(std::move(l)), e->loc);
          l = operand::copy_of(place::local(t));
        }
        operand masked = temp_of(binary_rv(binop::band, std::move(ops[1]), l, ft), e->loc);
        assign(dst, binary_rv(binop::eq, std::move(masked), l, tid_bool_), e->loc);
        return;
      }
      case expr_kind::index:
        if (!ei.is_op_overload) throw unsupported{"index form", e->loc};
        lower_op_overload(e, ei, {e->lhs.get(), e->rhs.get()}, dst);
        return;
      case expr_kind::call:
        lower_call(e, ei, dst);
        return;
      case expr_kind::type_ctor:
      case expr_kind::tuple_lit:
        if (sema_.types[ei.type_id].kind == sem_type_kind::unit && e->elems.empty()) {
          assign(dst, use_of(default_operand(ei.type_id, e->loc)), e->loc);
          return;
        }
        if (sema_.types[ei.type_id].kind == sem_type_kind::union_t && e->elems.empty()) {
          assign(dst, use_of(zero_of(ei.type_id)), e->loc);
          return;
        }
        if (e->kind == expr_kind::type_ctor && sema_.types[ei.type_id].kind != sem_type_kind::union_t &&
            sema_.types[ei.type_id].kind != sem_type_kind::tuple_t) {
          throw unsupported{expr_kind_name(e->kind), e->loc};
        }
        if (sema_.types[ei.type_id].kind == sem_type_kind::union_t && !e->elems.empty()) {
          // Zeroed, then the one field given written from the start.
          const auto &ut = sema_.types[ei.type_id];
          uint32_t fi = UINT32_MAX;
          for (uint32_t i = 0; i < ut.fields.size(); ++i) {
            if (ut.fields[i].type_id == ei.target_elem_tid) {
              fi = i;
              break;
            }
          }
          if (fi == UINT32_MAX || e->elems.size() != 1) throw unsupported{"union literal", e->loc};
          operand v = coerce(e->elems[0].get(), ei.target_elem_tid, true);
          assign(dst, use_of(zero_of(ei.type_id)), e->loc);
          place f = dst;
          projection_elem pe;
          pe.kind = proj_kind::union_field;
          pe.a = fi;
          pe.type_id = ei.target_elem_tid;
          f.proj.push_back(pe);
          assign(f, use_of(std::move(v)), e->loc);
          return;
        }
        if (e->elems.empty()) {
          assign(dst, use_of(default_operand(ei.type_id, e->loc)), e->loc);
          return;
        }
        lower_tuple(e, ei, dst);
        return;
      case expr_kind::ternary:
        lower_ternary(e, ei, dst);
        return;
      case expr_kind::is_type:
        lower_is(e, ei, dst);
        return;
      case expr_kind::lambda:
        lower_lambda(e, ei, dst);
        return;
      case expr_kind::move_expr: {
        const binding &b = lookup_binding(ei.resolved_symbol, e->loc);
        if (place_type(b_, sema_, b.p) != ei.type_id) throw unsupported{"move of a converted name", e->loc};
        place src = b.p;
        if (b.flag) assign(place::local(*b.flag), use_of(bool_const(false)), e->loc);
        assign(dst, use_of(take(std::move(src), e->loc)), e->loc);
        return;
      }
      case expr_kind::string_lit:
        if (ei.is_literal_op_call) {
          // A user literal operator applied to the text.
          auto fit = mod_.fns.find(ei.resolved_symbol);
          if (fit == mod_.fns.end()) throw unsupported{"literal operator", e->loc};
          const sem_fn &f = sema_.functions[fit->second];
          if (f.params.size() != 1 || sema_.types[f.params[0].type_id].kind != sem_type_kind::view_t ||
              param_passed_by_ptr(f.params[0], f)) {
            throw unsupported{"literal operator signature", e->loc};
          }
          emit_call(fit->second, {str_const(ei.const_str, f.params[0].type_id)}, dst, e->loc);
          return;
        }
        if (sema_.types[ei.type_id].kind != sem_type_kind::view_t) throw unsupported{"string literal of " + sema_.types[ei.type_id].name, e->loc};
        assign(dst, use_rv(str_const(e->text, ei.type_id)), e->loc);
        return;
      case expr_kind::null_lit: {
        if (sema_.types[ei.type_id].kind != sem_type_kind::pointer && sema_.types[ei.type_id].kind != sem_type_kind::fn_ptr_t) {
          throw unsupported{"null of " + sema_.types[ei.type_id].name, e->loc};
        }
        const_value c;
        c.kind = const_kind::null;
        c.type_id = ei.type_id;
        assign(dst, use_of(operand::constant_of(std::move(c))), e->loc);
        return;
      }
      case expr_kind::or_else:
        lower_or(e, ei, dst);
        return;
      case expr_kind::ident:
        if (ei.is_fn_args_tuple) {
          // The tuple of the parameters (without `this`), read bitwise.
          std::vector<operand> ops;
          for (size_t i = 0; i < fn_.params.size(); ++i) {
            if (fn_.params[i].is_this) continue;
            ops.push_back(operand::copy_of(place::local(static_cast<local_id>(i + 1))));
          }
          rvalue rv;
          rv.kind = rvalue_kind::aggregate;
          rv.ak = aggregate_kind::tuple;
          rv.type_id = ei.type_id;
          rv.ops = std::move(ops);
          assign(dst, std::move(rv), e->loc);
          return;
        }
        if (sema_.types[ei.type_id].is_fn_functor) {
          assign(dst, use_of(zero_of(ei.type_id)), e->loc); // a function as a value: zero-sized
          return;
        }
        if (ei.is_error_slot) {
          assign(dst, error_slot_rv(ei.resolved_symbol, ei.type_id, e->loc), e->loc);
          return;
        }
        throw unsupported{"name form", e->loc};
      default:
        throw unsupported{expr_kind_name(e->kind), e->loc};
    }
  }

  void lower_ternary(const expr *e, const expr_info &ei, const place &dst) {
    if (ei.ternary_const_taken != 0) {
      const expr *taken = ei.ternary_const_taken == 1 ? e->rhs.get() : e->else_expr.get();
      coerce_into(taken, ei.type_id, dst);
      return;
    }
    operand c = coerce(e->lhs.get(), tid_bool_);
    block_id then_bb = new_block();
    block_id else_bb = new_block();
    block_id join = new_block();
    branch(std::move(c), then_bb, else_bb, e->loc);
    cur_ = then_bb;
    coerce_into(e->rhs.get(), ei.type_id, dst);
    goto_block(join, e->loc);
    cur_ = else_bb;
    coerce_into(e->else_expr.get(), ei.type_id, dst);
    goto_block(join, e->loc);
    cur_ = join;
  }

  // -------------------------------------------------------------------------
  // Construction

  operand zero_of(uint32_t tid) const {
    const_value c;
    c.kind = const_kind::zero;
    c.type_id = tid;
    return operand::constant_of(std::move(c));
  }

  template <typename Body>
  void for_each_array_index(uint64_t length, source_loc loc, Body body) {
    local_id i = new_temp(tid_usize_, loc);
    place index = place::local(i);
    assign(index, use_of(int_const(tid_usize_, 0)), loc);
    block_id cond = new_block();
    block_id next = new_block();
    block_id done = new_block();
    goto_block(cond, loc);
    cur_ = cond;
    operand in_bounds = temp_of(binary_rv(binop::lt, operand::copy_of(index),
                                         int_const(tid_usize_, length), tid_bool_), loc);
    branch(std::move(in_bounds), next, done, loc);
    cur_ = next;
    projection_elem proj;
    proj.kind = proj_kind::index;
    proj.a = i;
    body(proj);
    assign(index, binary_rv(binop::add, operand::copy_of(index),
                            int_const(tid_usize_, 1), tid_usize_), loc);
    goto_block(cond, loc);
    cur_ = done;
  }

  bool requires_element_default(uint32_t tid) const {
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::variant_t) {
      auto tag = alt_index(t, tid_unit_);
      return tag && *tag != 0;
    }
    if (t.kind == sem_type_kind::array_t) {
      return t.array_len != 0 && requires_element_default(t.elem_type_id);
    }
    if (t.kind == sem_type_kind::tuple_t || t.kind == sem_type_kind::class_t) {
      if (t.has_custom_default_ctor) return true;
      for (const auto &f : t.fields) {
        if (f.default_expr || requires_element_default(f.type_id)) return true;
      }
    }
    return false;
  }

  // The default value of `tid`: class field defaults,
  // tuples field by field, and variants with their void alternative selected.
  operand default_operand(uint32_t tid, source_loc loc) {
    require_value(tid, loc);
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::unit) {
      const_value c;
      c.kind = const_kind::unit;
      c.type_id = tid;
      return operand::constant_of(std::move(c));
    }
    if (t.kind == sem_type_kind::class_t) {
      if (t.has_custom_default_ctor) {
        auto fit = mod_.fns.find(t.default_ctor_symbol);
        if (fit == mod_.fns.end() || t.default_ctor_returns_error) {
          throw unsupported{"implicit default constructor of " + t.name, loc};
        }
        place obj = place::local(new_temp(tid, loc));
        emit_call(fit->second, {operand::copy_of(obj)}, place::local(new_temp(tid_unit_, loc)), loc);
        return operand::move_of(obj);
      }
      if (t.fields.empty()) return zero_of(tid);
      std::vector<operand> ops;
      for (size_t fi = 0; fi < t.fields.size(); ++fi) ops.push_back(field_default(tid, fi, loc));
      return aggregate_temp(aggregate_kind::class_, tid, std::move(ops), loc);
    }
    if (t.kind == sem_type_kind::tuple_t) {
      if (t.fields.empty()) return zero_of(tid);
      std::vector<operand> ops;
      for (const auto &f : t.fields) ops.push_back(default_operand(f.type_id, loc));
      return aggregate_temp(aggregate_kind::tuple, tid, std::move(ops), loc);
    }
    if (t.kind == sem_type_kind::variant_t) {
      auto unit = alt_index(t, tid_unit_);
      if (!unit) throw unsupported{"default construction of " + t.name, loc};
      local_id tmp = new_temp(tid, loc);
      assign(place::local(tmp), variant_rv(tid, *unit, std::nullopt), loc);
      return operand::copy_of(place::local(tmp));
    }
    if (t.kind == sem_type_kind::array_t && requires_element_default(tid)) {
      place arr = place::local(new_temp(tid, loc));
      assign(arr, use_of(zero_of(tid)), loc);
      for_each_array_index(t.array_len, loc, [&](projection_elem index) {
        index.type_id = t.elem_type_id;
        place elem = arr;
        elem.proj.push_back(index);
        assign(elem, use_of(default_operand(t.elem_type_id, loc)), loc);
      });
      return operand::move_of(arr);
    }
    return zero_of(tid);
  }

  operand aggregate_temp(aggregate_kind ak, uint32_t tid, std::vector<operand> ops, source_loc loc) {
    rvalue rv;
    rv.kind = rvalue_kind::aggregate;
    rv.ak = ak;
    rv.type_id = tid;
    rv.ops = std::move(ops);
    local_id t = new_temp(tid, loc);
    assign(place::local(t), std::move(rv), loc);
    return operand::copy_of(place::local(t));
  }

  // A field's declared default (`x : i32 = 4`), evaluated in the class's own context.
  operand field_default(uint32_t class_tid, size_t fi, source_loc loc) {
    const auto &ct = sema_.types[class_tid];
    const auto &f = ct.fields[fi];
    if (!f.default_expr) return default_operand(f.type_id, loc);
    auto it = sema_.fn_expr_info.find("__field_defaults__" + ct.name);
    if (it == sema_.fn_expr_info.end()) throw unsupported{"field default of " + ct.name, loc};
    const auto *saved_info = einfo_;
    auto saved_scopes = std::move(scopes_);
    scopes_.clear(); // a default refers to no local of this function
    einfo_ = &it->second;
    struct restore {
      builder &b;
      const std::unordered_map<const expr *, expr_info> *info;
      std::vector<scope> &saved;
      ~restore() {
        b.einfo_ = info;
        b.scopes_ = std::move(saved);
      }
    } guard{*this, saved_info, saved_scopes};
    return coerce(f.default_expr, f.type_id, true);
  }

  // `C{...}` / `{...}` filling every field: given arguments by field, declared defaults for the
  // rest, evaluated in field order.
  void lower_all_fields(const expr *e, const expr_info &ei, const place &dst) {
    uint32_t ctid = ei.ctor_class_tid;
    if (ctid != ei.type_id) throw unsupported{"construction result conversion", e->loc};
    require_value(ctid, e->loc);
    const auto &ct = sema_.types[ctid];
    if (ct.fields.empty()) {
      assign(dst, use_of(zero_of(ctid)), e->loc);
      return;
    }
    std::vector<operand> ops;
    for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
      if (fi < ei.field_arg_indices.size() && ei.field_arg_indices[fi] != UINT32_MAX) {
        uint32_t ai = ei.field_arg_indices[fi];
        if (ai >= e->elems.size()) throw unsupported{"construction arguments", e->loc};
        const expr *x = e->elems[ai].get();
        if (x->kind == expr_kind::spread) throw unsupported{"spread", x->loc};
        ops.push_back(coerce(x, ct.fields[fi].type_id, true));
      } else {
        ops.push_back(field_default(ctid, fi, e->loc));
      }
    }
    rvalue rv;
    rv.kind = rvalue_kind::aggregate;
    rv.ak = aggregate_kind::class_;
    rv.type_id = ctid;
    rv.ops = std::move(ops);
    assign(dst, std::move(rv), e->loc);
  }

  // Evaluate constructor arguments once in source order, then arrange them in parameter order.
  uint32_t ctor_args(const expr *e, const expr_info &ei, std::vector<operand> &args, std::vector<place> &temps) {
    auto fit = mod_.fns.find(ei.resolved_symbol);
    if (fit == mod_.fns.end()) throw unsupported{"constructor of unknown symbol", e->loc};
    const sem_fn &callee = sema_.functions[fit->second];
    if (callee.params.empty() || callee.params[0].type_id != ei.ctor_class_tid ||
        callee.params.size() != ei.runtime_arg_indices.size() + 1) throw unsupported{"constructor signature", e->loc};
    std::vector<const expr *> es;
    for (const auto &arg : e->elems) es.push_back(arg.get());
    lower_call_args(callee, es, 1, args, temps, e->loc, &ei.runtime_arg_indices);
    return fit->second;
  }

  // For placement, use the checked buffer directly and return only the constructor's status.
  void lower_ctor_call(const expr *e, const expr_info &ei, const place &dst, const place *placement = nullptr) {
    const uint32_t ctid = ei.ctor_class_tid;
    if (!ei.ctor_returns_error && ctid != ei.type_id) throw unsupported{"construction result conversion", e->loc};
    require_value(ei.type_id, e->loc);
    const place obj = placement ? *placement : ei.ctor_returns_error ? place::local(new_temp(ctid, e->loc)) : dst;
    std::vector<operand> args;
    std::vector<place> temps;
    uint32_t ctor = ctor_args(e, ei, args, temps);
    const sem_fn &callee = sema_.functions[ctor];
    args.insert(args.begin(), operand::copy_of(obj));
    if (placement && ei.ctor_returns_error) {
      emit_call(ctor, std::move(args), dst, e->loc);
      drop_temps(temps, e->loc);
      return;
    }
    if (!ei.ctor_returns_error) {
      local_id unit = new_temp(tid_unit_, e->loc);
      emit_call(ctor, std::move(args), place::local(unit), e->loc);
      drop_temps(temps, e->loc);
      return;
    }
    const auto &vt = sema_.types[ei.type_id];
    auto obj_alt = alt_index(vt, ctid);
    auto err_alt = alt_index(vt, callee.ret_type_id);
    if (vt.kind != sem_type_kind::variant_t || !obj_alt || !err_alt) throw unsupported{"constructor result", e->loc};
    local_id err = new_temp(callee.ret_type_id, e->loc);
    emit_call(ctor, std::move(args), place::local(err), e->loc);
    drop_temps(temps, e->loc);
    operand ok = bool_temp(binary_rv(binop::eq, operand::copy_of(place::local(err)), int_const(callee.ret_type_id, 0), tid_bool_),
                           e->loc);
    block_id ok_bb = new_block();
    block_id err_bb = new_block();
    block_id done = new_block();
    branch(std::move(ok), ok_bb, err_bb, e->loc);
    cur_ = ok_bb;
    assign(dst, variant_rv(ei.type_id, *obj_alt, operand::move_of(obj)), e->loc);
    goto_block(done, e->loc);
    cur_ = err_bb;
    assign(dst, variant_rv(ei.type_id, *err_alt, operand::copy_of(place::local(err))), e->loc);
    goto_block(done, e->loc);
    cur_ = done;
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
    if (sema_.types[tid].kind == sem_type_kind::flags_t && (op == binop::band || op == binop::bor || op == binop::bxor)) {
      return binary_rv(op, std::move(a), std::move(b), tid);
    }
    if (!is_scalar(tid)) throw unsupported{"arithmetic on " + sema_.types[tid].name, loc};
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

  // `a op b`, `op a`, `a[k]` calling the user operator `ei.resolved_symbol`: the receiver is
  // passed by address (a temporary of its own type is dropped after the call), then the
  // operand as the parameter takes it.
  void lower_op_overload(const expr *e, const expr_info &ei, std::vector<const expr *> es, const place &dst) {
    auto fit = mod_.fns.find(ei.resolved_symbol);
    if (fit == mod_.fns.end()) throw unsupported{"operator function", e->loc};
    const sem_fn &f = sema_.functions[fit->second];
    if (f.params.size() != es.size() || f.params.empty() || !f.params[0].is_this || f.ret_type_id != ei.type_id) {
      throw unsupported{"operator signature", e->loc};
    }
    require_value(f.ret_type_id, e->loc);
    std::vector<operand> args;
    std::vector<place> temps;
    lower_call_args(f, es, 0, args, temps, e->loc);
    emit_call(fit->second, std::move(args), dst, e->loc);
    drop_temps(temps, e->loc);
  }

  void lower_binary(const expr *e, const expr_info &ei, const place &dst) {
    if (ei.is_op_overload) {
      lower_op_overload(e, ei, {e->lhs.get(), e->rhs.get()}, dst);
      return;
    }
    if (ei.builtin == expr_builtin_op::str_eq || ei.builtin == expr_builtin_op::str_ne) {
      // Both sides are evaluated, then compared element by element.
      const uint32_t lt = strip_ref(info(e->lhs.get()).type_id);
      const uint32_t rt = strip_ref(info(e->rhs.get()).type_id);
      if (sema_.types[lt].kind != sem_type_kind::view_t || sema_.types[rt].kind != sem_type_kind::view_t) {
        throw unsupported{"string comparison operands", e->loc};
      }
      auto ops = coerce_all({e->lhs.get(), e->rhs.get()}, {lt, rt});
      const uint32_t et = ei.target_elem_tid < sema_.types.size() ? ei.target_elem_tid : UINT32_MAX;
      rvalue eq = intrinsic_rv(intrinsic_id::str_eq, tid_bool_, std::move(ops), et);
      if (ei.builtin == expr_builtin_op::str_eq) {
        assign(dst, std::move(eq), e->loc);
      } else {
        rvalue nr;
        nr.kind = rvalue_kind::unary;
        nr.uop = unop::lnot;
        nr.type_id = tid_bool_;
        nr.ops.push_back(bool_temp(std::move(eq), e->loc));
        assign(dst, std::move(nr), e->loc);
      }
      return;
    }
    if (ei.builtin != expr_builtin_op::none) throw unsupported{"built-in operation", e->loc};
    if (e->op == token_kind::amp_amp || e->op == token_kind::pipe_pipe) {
      coerce_into(e->lhs.get(), tid_bool_, dst);
      block_id rhs_bb = new_block();
      block_id join = new_block();
      if (e->op == token_kind::amp_amp) {
        branch(operand::copy_of(dst), rhs_bb, join, e->loc);
      } else {
        branch(operand::copy_of(dst), join, rhs_bb, e->loc);
      }
      cur_ = rhs_bb;
      coerce_into(e->rhs.get(), tid_bool_, dst);
      goto_block(join, e->loc);
      cur_ = join;
      return;
    }
    auto op = map_binop(e->op);
    if (!op) throw unsupported{"binary operator", e->loc};
    uint32_t lt = strip_ref(info(e->lhs.get()).type_id);
    {
      // Flags: a single flag and a mask meet as the mask type.
      const uint32_t rt0 = strip_ref(info(e->rhs.get()).type_id);
      uint32_t ft = UINT32_MAX;
      for (uint32_t t : {ei.type_id, lt, rt0}) {
        if (sema_.types[t].kind == sem_type_kind::flags_t) {
          ft = t;
          break;
        }
      }
      if (ft != UINT32_MAX) {
        const uint32_t et = sema_.types[ft].elem_type_id;
        auto fits = [&](uint32_t t) { return t == ft || t == et; };
        const bool bitwise = *op == binop::band || *op == binop::bor || *op == binop::bxor;
        const bool cmp = *op == binop::eq || *op == binop::ne;
        if (!fits(lt) || !fits(rt0) || !(bitwise || cmp)) throw unsupported{"flags operator", e->loc};
        auto ops = coerce_all({e->lhs.get(), e->rhs.get()}, {ft, ft});
        rvalue rv = binary_rv(*op, std::move(ops[0]), std::move(ops[1]), cmp ? tid_bool_ : ft);
        if (rv.type_id != ei.type_id) throw unsupported{"flags result type", e->loc};
        assign(dst, std::move(rv), e->loc);
        return;
      }
    }
    // Enums and raw pointers are compared only for equality.
    const sem_type_kind lk = sema_.types[lt].kind;
    const bool eq_only = (lk == sem_type_kind::enum_t || lk == sem_type_kind::pointer || lk == sem_type_kind::fn_ptr_t) &&
                         (*op == binop::eq || *op == binop::ne);
    if (strip_ref(info(e->rhs.get()).type_id) != lt || !(is_scalar(lt) || eq_only)) {
      throw unsupported{"operand types", e->loc};
    }
    auto ops = coerce_all({e->lhs.get(), e->rhs.get()}, {lt, lt});
    rvalue rv = (*op >= binop::eq) ? binary_rv(*op, std::move(ops[0]), std::move(ops[1]), tid_bool_)
                                   : checked_arith(*op, std::move(ops[0]), std::move(ops[1]), lt, e->loc);
    if (rv.type_id != ei.type_id) throw unsupported{"binary result type", e->loc};
    assign(dst, std::move(rv), e->loc);
  }

  void lower_unary(const expr *e, const expr_info &ei, const place &dst) {
    if (ei.is_op_overload) {
      lower_op_overload(e, ei, {e->lhs.get()}, dst);
      return;
    }
    if (sema_.types[ei.type_id].kind == sem_type_kind::flags_t && e->op == token_kind::tilde) {
      // The complement within the declared flags.
      rvalue nr;
      nr.kind = rvalue_kind::unary;
      nr.uop = unop::bitnot;
      nr.type_id = ei.type_id;
      nr.ops.push_back(coerce(e->lhs.get(), ei.type_id));
      operand inv = temp_of(std::move(nr), e->loc);
      const auto mask = static_cast<int64_t>(sema_.types[ei.type_id].all_flags_mask);
      assign(dst, binary_rv(binop::band, std::move(inv), int_const(ei.type_id, mask), ei.type_id), e->loc);
      return;
    }
    if (!is_scalar(ei.type_id)) throw unsupported{"unary operand type", e->loc};
    rvalue rv;
    rv.kind = rvalue_kind::unary;
    rv.type_id = ei.type_id;
    switch (e->op) {
      case token_kind::minus: rv.uop = unop::neg; break;
      case token_kind::bang: rv.uop = unop::lnot; break;
      case token_kind::tilde: rv.uop = unop::bitnot; break;
      default: throw unsupported{"unary operator", e->loc};
    }
    if (strip_ref(info(e->lhs.get()).type_id) != ei.type_id) throw unsupported{"unary operand type", e->loc};
    rv.ops.push_back(coerce(e->lhs.get(), ei.type_id));
    assign(dst, std::move(rv), e->loc);
  }

  // `{a, b, ...}` building a tuple, an array or a class with every field given in order.
  void lower_tuple(const expr *e, const expr_info &ei, const place &dst) {
    const auto &tt = sema_.types[ei.type_id];
    const bool is_array = tt.kind == sem_type_kind::array_t;
    const bool is_class = tt.kind == sem_type_kind::class_t;
    const size_t n = is_array ? tt.array_len : tt.fields.size();
    if (!is_class && std::any_of(e->elems.begin(), e->elems.end(), [](const auto &x) { return x->kind == expr_kind::spread; })) {
      lower_tuple_spread(e, ei, dst);
      return;
    }
    if ((tt.kind != sem_type_kind::tuple_t && !is_array && !is_class) || n != e->elems.size()) {
      throw unsupported{"literal of " + tt.name, e->loc};
    }
    std::vector<const expr *> es;
    std::vector<uint32_t> wants(n);
    for (size_t i = 0; i < n; ++i) {
      const expr *x = e->elems[i].get();
      if (x->kind == expr_kind::spread) throw unsupported{"spread", x->loc};
      es.push_back(x);
      size_t arg = ei.field_arg_indices.empty() ? i : ei.field_arg_indices[i];
      wants[arg] = is_array ? tt.elem_type_id : tt.fields[i].type_id;
    }
    rvalue rv;
    rv.kind = rvalue_kind::aggregate;
    rv.ak = is_array ? aggregate_kind::array : is_class ? aggregate_kind::class_ : aggregate_kind::tuple;
    rv.type_id = ei.type_id;
    // Preserve source evaluation order, then place the values in declaration order.
    auto args = coerce_all(es, wants);
    if (ei.field_arg_indices.empty()) {
      rv.ops = std::move(args);
    } else {
      for (uint32_t arg : ei.field_arg_indices) rv.ops.push_back(std::move(args[arg]));
    }
    assign(dst, std::move(rv), e->loc);
  }

  // `{a, ...t, b}`: the fields of each spread tuple in place, every element fixed in order.
  // A spread temporary with a destructor lives to the end of the full expression.
  void lower_tuple_spread(const expr *e, const expr_info &ei, const place &dst) {
    const auto &tt = sema_.types[ei.type_id];
    const bool is_array = tt.kind == sem_type_kind::array_t;
    if (!is_array && tt.kind != sem_type_kind::tuple_t) throw unsupported{"literal of " + tt.name, e->loc};
    const size_t n = is_array ? tt.array_len : tt.fields.size();
    auto want_at = [&](size_t i) { return is_array ? tt.elem_type_id : tt.fields[i].type_id; };
    std::vector<operand> ops;
    for (const auto &x : e->elems) {
      if (x->kind != expr_kind::spread) {
        if (ops.size() >= n) throw unsupported{"literal arity", e->loc};
        ops.push_back(coerce(x.get(), want_at(ops.size()), true));
        continue;
      }
      const expr *te = x->lhs.get();
      const uint32_t st = info(te).type_id;
      const auto &stt = sema_.types[st];
      if (stt.kind != sem_type_kind::tuple_t) throw unsupported{"spread of " + stt.name, x->loc};
      auto p = lower_place(te);
      if (!p) {
        require_value(st, x->loc);
        p = hold_temp(te, st);
      }
      if (place_type(b_, sema_, *p) != st) throw unsupported{"spread source", x->loc};
      for (uint32_t j = 0; j < stt.fields.size(); ++j) {
        if (ops.size() >= n) throw unsupported{"literal arity", e->loc};
        ops.push_back(spread_field_value(*p, j, want_at(ops.size()), x->loc));
      }
    }
    if (ops.size() != n) throw unsupported{"literal arity", e->loc};
    rvalue rv;
    rv.kind = rvalue_kind::aggregate;
    rv.ak = is_array ? aggregate_kind::array : aggregate_kind::tuple;
    rv.type_id = ei.type_id;
    rv.ops = std::move(ops);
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
    operand src = coerce(e->elems[0].get(), strip_ref(info(e->elems[0].get()).type_id));
    uint32_t stid = operand_type(b_, sema_, src);
    if (stid == ei.type_id) {
      assign(dst, use_of(std::move(src)), e->loc);
      return;
    }
    // An enum converts as its underlying integer.
    auto as_int = [&](uint32_t t) {
      const auto &ty = sema_.types[t];
      const bool en = ty.kind == sem_type_kind::enum_t || ty.kind == sem_type_kind::flags_t;
      return cast_kind_of(en ? sema_.types[ty.underlying_tid].kind : ty.kind);
    };
    auto enum_like = [&](uint32_t t) {
      return sema_.types[t].kind == sem_type_kind::enum_t || sema_.types[t].kind == sem_type_kind::flags_t;
    };
    const bool s_enum = enum_like(stid);
    const bool d_enum = enum_like(ei.type_id);
    sem_type_kind sk = as_int(stid);
    sem_type_kind dk = as_int(ei.type_id);
    rvalue rv;
    rv.kind = rvalue_kind::cast;
    rv.type_id = ei.type_id;
    if (sk == sem_type_kind::pointer && is_int_type(dk)) rv.ck = cast_kind::ptr_to_int;
    else if (is_int_type(sk) && dk == sem_type_kind::pointer) rv.ck = cast_kind::int_to_ptr;
    else if (dk == sem_type_kind::bool_t && (is_int_type(sk) || sk == sem_type_kind::pointer)) rv.ck = cast_kind::int_to_bool;
    else if (is_int_type(sk) && is_int_type(dk)) {
      rv.ck = s_enum && !d_enum ? cast_kind::enum_to_int : d_enum && !s_enum ? cast_kind::int_to_enum : cast_kind::int_to_int;
    }
    else if (sk == sem_type_kind::bool_t && is_int_type(dk)) rv.ck = cast_kind::bool_to_int;
    else if (is_int_type(sk) && is_float_type(dk)) rv.ck = cast_kind::int_to_float;
    else if (is_float_type(sk) && is_int_type(dk)) rv.ck = cast_kind::float_to_int;
    else if (is_float_type(sk) && is_float_type(dk)) rv.ck = cast_kind::float_to_float;
    else throw unsupported{"cast " + sema_.types[stid].name + " -> " + sema_.types[ei.type_id].name, e->loc};
    rv.ops.push_back(std::move(src));
    assign(dst, std::move(rv), e->loc);
  }

  void lower_view_from_agg(const expr *e, const expr_info &ei, const place &dst) {
    const expr *src = e->lhs && e->lhs->kind == expr_kind::field ? e->lhs->lhs.get() : nullptr;
    if (!src) throw unsupported{"view form", e->loc};
    const auto &vt = sema_.types[ei.type_id];
    place p = target_place(src);
    const auto &st = sema_.types[place_type(b_, sema_, p)];
    // An array, or a tuple whose fields all have the element type.
    bool same = st.kind == sem_type_kind::array_t && vt.elem_type_id == st.elem_type_id;
    if (st.kind == sem_type_kind::tuple_t && !st.fields.empty()) {
      same = true;
      for (const auto &f : st.fields) same = same && f.type_id == vt.elem_type_id;
    }
    if (!same || vt.kind != sem_type_kind::view_t) throw unsupported{"view of " + st.name, e->loc};
    rvalue rv;
    rv.kind = rvalue_kind::make_view;
    rv.bk = vt.is_mut_view ? borrow_kind::mut : borrow_kind::shared;
    rv.type_id = ei.type_id;
    rv.p = std::move(p);
    assign(dst, std::move(rv), e->loc);
  }

  rvalue intrinsic_rv(intrinsic_id id, uint32_t tid, std::vector<operand> ops, uint32_t aux2 = 0) const {
    rvalue rv;
    rv.kind = rvalue_kind::intrinsic;
    rv.type_id = tid;
    rv.aux = static_cast<uint32_t>(id);
    rv.aux2 = aux2;
    rv.ops = std::move(ops);
    return rv;
  }

  operand str_const(const std::string &text, uint32_t tid) const {
    const_value c;
    c.kind = const_kind::str;
    c.type_id = tid;
    c.s = text;
    c.elem_tid = UINT32_MAX; // the bytes as they are
    return operand::constant_of(std::move(c));
  }

  // A value of `e` of exactly its own type, fixed in a temporary or a constant.
  operand fixed_value(const expr *e, uint32_t want) {
    if (info(e).type_id != want) throw unsupported{"operand type", e->loc};
    return materialize(e);
  }

  // The sequence `src` of `v.get(i)` / `v.slice(a, b)` / `for`: a view value in a temporary, or
  // an array place (a temporary array without a destructor).
  place sequence_place(const expr *src, uint32_t st, source_loc loc) {
    if (sema_.types[st].kind == sem_type_kind::view_t) {
      local_id v = new_temp(st, loc);
      coerce_into(src, st, place::local(v));
      return place::local(v);
    }
    auto p = lower_place(src);
    if (p) {
      deref_all(*p);
    } else {
      if (needs_drop(st)) throw unsupported{"temporary array with a destructor", loc};
      local_id t = new_temp(st, loc);
      lower_into(src, place::local(t));
      p = place::local(t);
    }
    if (place_type(b_, sema_, *p) != st) throw unsupported{"sequence type", loc};
    return *p;
  }

  operand sequence_len(const place &seq, source_loc loc) {
    const auto &t = sema_.types[place_type(b_, sema_, seq)];
    if (t.kind == sem_type_kind::array_t) return int_const(tid_usize_, static_cast<int64_t>(t.array_len));
    place lp = seq;
    push_field(lp, 1, tid_usize_, loc);
    return operand::copy_of(std::move(lp));
  }

  // `v.get(i)` / `v.get_mut(i)`: a reference to the element when `i` is in range, else void.
  void lower_seq_get(const expr *e, const expr_info &ei, const place &dst) {
    const expr *src = e->lhs && e->lhs->kind == expr_kind::field ? e->lhs->lhs.get() : nullptr;
    if (!src || e->elems.size() != 1) throw unsupported{"get form", e->loc};
    const uint32_t st = strip_ref(info(src).type_id);
    const auto &stt = sema_.types[st];
    const auto &vt = sema_.types[ei.type_id];
    if ((stt.kind != sem_type_kind::view_t && stt.kind != sem_type_kind::array_t) || vt.kind != sem_type_kind::variant_t ||
        vt.variant_alts.size() != 2 || sema_.types[vt.variant_alts[0]].kind != sem_type_kind::ref_t ||
        sema_.types[vt.variant_alts[0]].elem_type_id != stt.elem_type_id) {
      throw unsupported{"get of " + stt.name, e->loc};
    }
    if (strip_ref(info(e->elems[0].get()).type_id) != tid_usize_) throw unsupported{"index type", e->loc};
    // The index is evaluated before the sequence.
    local_id idx = new_temp(tid_usize_, e->loc);
    coerce_into(e->elems[0].get(), tid_usize_, place::local(idx));
    place seq = sequence_place(src, st, e->loc);
    operand c = bool_temp(binary_rv(binop::lt, operand::copy_of(place::local(idx)), sequence_len(seq, e->loc), tid_bool_), e->loc);
    block_id hit = new_block();
    block_id miss = new_block();
    block_id join = new_block();
    branch(std::move(c), hit, miss, e->loc);
    cur_ = hit;
    place elem = seq;
    projection_elem pe;
    pe.kind = proj_kind::index;
    pe.a = idx;
    pe.type_id = stt.elem_type_id;
    elem.proj.push_back(pe);
    const uint32_t rt = vt.variant_alts[0];
    rvalue r;
    r.kind = rvalue_kind::ref;
    r.bk = sema_.types[rt].is_mut_ref ? borrow_kind::mut : borrow_kind::shared;
    r.type_id = rt;
    r.p = std::move(elem);
    local_id ref = new_temp(rt, e->loc);
    assign(place::local(ref), std::move(r), e->loc);
    assign(dst, variant_rv(ei.type_id, 0, operand::copy_of(place::local(ref))), e->loc);
    goto_block(join, e->loc);
    cur_ = miss;
    assign(dst, variant_rv(ei.type_id, 1, std::nullopt), e->loc);
    goto_block(join, e->loc);
    cur_ = join;
  }

  // `v.slice(a, b)`: the view of [a, b), trapping unless a <= b <= len.
  void lower_view_slice(const expr *e, const expr_info &ei, const place &dst) {
    const expr *src = e->lhs && e->lhs->kind == expr_kind::field ? e->lhs->lhs.get() : nullptr;
    if (!src || e->elems.size() != 2 || info(src).type_id != ei.type_id || sema_.types[ei.type_id].kind != sem_type_kind::view_t) {
      throw unsupported{"slice form", e->loc};
    }
    operand v = fixed_value(src, ei.type_id);
    operand a = fixed_value(e->elems[0].get(), tid_usize_);
    operand b = fixed_value(e->elems[1].get(), tid_usize_);
    operand len;
    if (v.kind == operand_kind::constant) throw unsupported{"slice of a constant", e->loc};
    place lp = v.p;
    push_field(lp, 1, tid_usize_, e->loc);
    operand c1 = bool_temp(binary_rv(binop::le, a, b, tid_bool_), e->loc);
    operand c2 = bool_temp(binary_rv(binop::le, b, operand::copy_of(std::move(lp)), tid_bool_), e->loc);
    check(bool_temp(binary_rv(binop::band, std::move(c1), std::move(c2), tid_bool_), e->loc), trap_kind::slice, e->loc);
    assign(dst, intrinsic_rv(intrinsic_id::view_sub, ei.type_id, {std::move(v), std::move(a), std::move(b)}), e->loc);
  }

  // `ta::enum_name(x)`: the name of the value, empty for a value outside the declared set.
  void lower_enum_name(const expr *e, const expr_info &ei, const place &dst) {
    if (e->elems.empty() || info(e->elems[0].get()).type_id != ei.enum_tid) throw unsupported{"enum_name form", e->loc};
    operand v = materialize(e->elems[0].get());
    const auto &et = sema_.types[ei.enum_tid];
    block_id join = new_block();
    block_id def = new_block();
    terminator t;
    t.kind = terminator_kind::switch_int;
    t.loc = e->loc;
    t.discr = v;
    t.otherwise = def;
    std::set<int64_t> seen;
    std::vector<std::pair<block_id, const std::string *>> arms;
    for (const auto &var : et.enum_variants) {
      if (var.is_composite_mask || !seen.insert(var.value).second) continue;
      block_id bb = new_block();
      t.cases.push_back({var.value, bb});
      arms.push_back({bb, &var.name});
    }
    terminate(std::move(t));
    for (const auto &[bb, name] : arms) {
      cur_ = bb;
      assign(dst, use_rv(str_const(*name, ei.type_id)), e->loc);
      goto_block(join, e->loc);
    }
    cur_ = def;
    assign(dst, use_rv(str_const("", ei.type_id)), e->loc);
    goto_block(join, e->loc);
    cur_ = join;
  }

  // `ta::enum_from_name<E>(s)`: the value named `s`, else the error.
  void lower_enum_from_name(const expr *e, const expr_info &ei, const place &dst) {
    const auto &vt = sema_.types[ei.type_id];
    auto err_it = mod_.errors.find(ei.resolved_symbol);
    if (e->elems.size() < 2 || vt.kind != sem_type_kind::variant_t || vt.variant_alts.size() != 2 || err_it == mod_.errors.end()) {
      throw unsupported{"enum_from_name form", e->loc};
    }
    auto ea = alt_index(vt, ei.enum_tid);
    if (!ea || *ea != 0) throw unsupported{"enum_from_name result", e->loc};
    const uint32_t st = info(e->elems[1].get()).type_id;
    if (sema_.types[st].kind != sem_type_kind::view_t) throw unsupported{"enum_from_name argument", e->loc};
    operand sv = materialize(e->elems[1].get());
    block_id join = new_block();
    for (const auto &var : sema_.types[ei.enum_tid].enum_variants) {
      if (var.is_composite_mask) continue;
      operand eq = bool_temp(intrinsic_rv(intrinsic_id::str_eq, tid_bool_, {sv, str_const(var.name, st)}, UINT32_MAX), e->loc);
      block_id hit = new_block();
      block_id next = new_block();
      branch(std::move(eq), hit, next, e->loc);
      cur_ = hit;
      assign(dst, variant_rv(ei.type_id, 0, int_const(ei.enum_tid, var.value)), e->loc);
      goto_block(join, e->loc);
      cur_ = next;
    }
    const uint32_t err_t = vt.variant_alts[1];
    local_id err = new_temp(err_t, e->loc);
    rvalue er;
    er.kind = rvalue_kind::error_slot;
    er.type_id = err_t;
    er.aux = err_it->second;
    assign(place::local(err), std::move(er), e->loc);
    assign(dst, variant_rv(ei.type_id, 1, operand::copy_of(place::local(err))), e->loc);
    goto_block(join, e->loc);
    cur_ = join;
  }

  // `ta::construct(T, buf, init)` / `ta::destroy(T, buf)`: the byte view is checked (large
  // enough, aligned, non-null for a non-empty T), then T is written at / dropped from its
  // start. With a fallible constructor (`init` is variant(T, error)) or destructor the
  // result is the error code, 0 on success.
  void lower_placement(const expr *e, const expr_info &ei, const place &dst) {
    const bool construct = ei.builtin == expr_builtin_op::construct_op;
    const uint32_t tt = ei.target_elem_tid;
    const auto &t = sema_.types[tt];
    if (e->elems.size() < (construct ? 3u : 2u)) throw unsupported{"placement form", e->loc};
    const uint32_t bt = info(e->elems[1].get()).type_id;
    if (sema_.types[bt].kind != sem_type_kind::view_t) throw unsupported{"placement buffer", e->loc};
    require_value(tt, e->loc);
    local_id buf = new_temp(bt, e->loc);
    lower_into(e->elems[1].get(), place::local(buf));
    check(bool_temp(intrinsic_rv(intrinsic_id::place_ok, tid_bool_, {operand::copy_of(place::local(buf))}, tt), e->loc),
          trap_kind::bad_view, e->loc);
    place at = place::local(buf);
    projection_elem pe;
    pe.kind = proj_kind::view_data;
    pe.type_id = tt;
    at.proj.push_back(pe);
    const bool stores = t.kind != sem_type_kind::unit && t.size > 0;
    if (construct && info(e->elems[2].get()).is_ctor_call &&
        info(e->elems[2].get()).ctor_class_tid == tt) {
      lower_ctor_call(e->elems[2].get(), info(e->elems[2].get()), dst, &at);
      return;
    }
    if (construct && ei.ctor_returns_error) {
      const uint32_t vt = info(e->elems[2].get()).type_id;
      const auto &vtt = sema_.types[vt];
      if (vtt.kind != sem_type_kind::variant_t || vtt.variant_alts.size() != 2 || vtt.variant_alts[0] != tt ||
          vtt.variant_alts[1] != ei.type_id) {
        throw unsupported{"fallible construct result", e->loc};
      }
      local_id v = new_temp(vt, e->loc);
      lower_into(e->elems[2].get(), place::local(v));
      block_id ok = new_block();
      block_id bad = new_block();
      block_id join = new_block();
      branch(holds(place::local(v), 0, e->loc), ok, bad, e->loc);
      cur_ = ok;
      if (stores) assign(at, use_of(operand::move_of(downcast(place::local(v), 0))), e->loc);
      assign(dst, use_rv(int_const(ei.type_id, 0)), e->loc);
      goto_block(join, e->loc);
      cur_ = bad;
      assign(dst, use_of(operand::copy_of(downcast(place::local(v), 1))), e->loc);
      goto_block(join, e->loc);
      cur_ = join;
      return;
    }
    if (construct) {
      // An empty T is not even evaluated.
      if (stores) {
        operand v = coerce(e->elems[2].get(), tt, true);
        assign(at, use_of(std::move(v)), e->loc);
      }
      return;
    }
    if (ei.ctor_returns_error) {
      if (sema_.types[ei.type_id].kind != sem_type_kind::error_t) throw unsupported{"fallible destroy result", e->loc};
      assign(dst, use_rv(int_const(ei.type_id, 0)), e->loc);
      if (needs_drop(tt)) {
        terminator d;
        d.kind = terminator_kind::drop;
        d.drop_place = at;
        d.type_args = {1};
        d.dest = dst;
        d.loc = e->loc;
        d.target = new_block();
        block_id next = d.target;
        terminate(std::move(d));
        cur_ = next;
      }
      return;
    }
    if (needs_drop(tt)) {
      if (t.drop_has_error) throw unsupported{"destroy ignoring a destructor error", e->loc};
      emit_drop(at, e->loc);
    }
  }

  // The class or tuple place of a meta operation's operand (`e` itself, seen through
  // references), or a temporary for a value without a destructor.
  place aggregate_place(const expr *e) {
    auto p = lower_place(e);
    if (p) {
      deref_all(*p);
      return *p;
    }
    const uint32_t t = info(e).type_id;
    require_value(t, e->loc);
    if (needs_drop(t)) return hold_temp(e, t);
    local_id tmp = new_temp(t, e->loc);
    lower_into(e, place::local(tmp));
    return place::local(tmp);
  }

  // Built-in calls without a user function (views, strings, enums, reflection). False when
  // `ei` is none of them.
  bool lower_builtin_call(const expr *e, const expr_info &ei, const place &dst) {
    switch (ei.builtin) {
      case expr_builtin_op::seq_get: lower_seq_get(e, ei, dst); return true;
      case expr_builtin_op::view_slice: lower_view_slice(e, ei, dst); return true;
      case expr_builtin_op::enum_name_op: lower_enum_name(e, ei, dst); return true;
      case expr_builtin_op::enum_from_name_op: lower_enum_from_name(e, ei, dst); return true;
      case expr_builtin_op::view_to_ro: {
        const expr *src = e->lhs && e->lhs->kind == expr_kind::field ? e->lhs->lhs.get() : nullptr;
        if (!src) throw unsupported{"view form", e->loc};
        assign(dst, intrinsic_rv(intrinsic_id::view_ro, ei.type_id, {fixed_value(src, info(src).type_id)}), e->loc);
        return true;
      }
      case expr_builtin_op::unsafe_view:
      case expr_builtin_op::unsafe_view_mut: {
        if (e->elems.size() < 3) throw unsupported{"unsafe_view form", e->loc};
        const uint32_t pt = info(e->elems[1].get()).type_id;
        if (sema_.types[pt].kind != sem_type_kind::pointer) throw unsupported{"unsafe_view pointer", e->loc};
        operand ptr = fixed_value(e->elems[1].get(), pt);
        operand len = fixed_value(e->elems[2].get(), tid_usize_);
        check(bool_temp(intrinsic_rv(intrinsic_id::raw_view_ok, tid_bool_, {ptr, len}, ei.target_elem_tid), e->loc),
              trap_kind::bad_view, e->loc);
        assign(dst, intrinsic_rv(intrinsic_id::raw_view, ei.type_id, {std::move(ptr), std::move(len)}), e->loc);
        return true;
      }
      case expr_builtin_op::view_as_op:
      case expr_builtin_op::view_as_mut_op: {
        if (e->elems.size() < 2) throw unsupported{"view_as form", e->loc};
        const uint32_t bt = info(e->elems[1].get()).type_id;
        if (sema_.types[bt].kind != sem_type_kind::view_t) throw unsupported{"view_as buffer", e->loc};
        operand buf = fixed_value(e->elems[1].get(), bt);
        check(bool_temp(intrinsic_rv(intrinsic_id::view_as_ok, tid_bool_, {buf}, ei.target_elem_tid), e->loc),
              trap_kind::bad_view, e->loc);
        assign(dst, intrinsic_rv(intrinsic_id::view_as, ei.type_id, {std::move(buf)}), e->loc);
        return true;
      }
      case expr_builtin_op::error_str_op:
      case expr_builtin_op::error_module_op:
      case expr_builtin_op::error_owner_op: {
        if (e->elems.empty()) throw unsupported{"error_str form", e->loc};
        const auto hook = ei.builtin == expr_builtin_op::error_owner_op ? intrinsic_id::error_owner
                        : ei.builtin == expr_builtin_op::error_module_op ? intrinsic_id::error_module
                                                                         : intrinsic_id::error_str;
        operand ev = fixed_value(e->elems[0].get(), info(e->elems[0].get()).type_id);
        assign(dst, intrinsic_rv(hook, ei.type_id, {std::move(ev)}),
               e->loc);
        return true;
      }
      case expr_builtin_op::construct_op:
      case expr_builtin_op::destroy_op:
        lower_placement(e, ei, dst);
        return true;
      case expr_builtin_op::syscall_op: {
        terminator t;
        t.kind = terminator_kind::call;
        t.ck = callee_kind::intrinsic;
        t.fn = static_cast<uint32_t>(intrinsic_id::syscall);
        for (const auto &a : e->elems) t.args.push_back(fixed_value(a.get(), info(a.get()).type_id));
        t.dest = dst;
        t.loc = e->loc;
        block_id next = new_block();
        t.target = next;
        terminate(std::move(t));
        cur_ = next;
        return true;
      }
      case expr_builtin_op::link_id_slot: {
        rvalue rv;
        rv.kind = rvalue_kind::link_id;
        rv.type_id = ei.type_id;
        bool found = false;
        for (uint32_t i = 0; i < sema_.link_id_reqs.size(); ++i) {
          if (sema_.link_id_reqs[i].slot_symbol == ei.resolved_symbol) {
            rv.aux = i;
            found = true;
            break;
          }
        }
        if (!found || sema_.types[ei.type_id].kind != sem_type_kind::u64) throw unsupported{"link id", e->loc};
        assign(dst, std::move(rv), e->loc);
        return true;
      }
      case expr_builtin_op::meta_field_get: {
        if (e->elems.empty()) throw unsupported{"meta field form", e->loc};
        place f = aggregate_place(e->elems[0].get());
        const auto &ct = sema_.types[place_type(b_, sema_, f)];
        if (ei.field_index >= ct.fields.size() || ct.fields[ei.field_index].type_id != ei.type_id) {
          throw unsupported{"meta field type", e->loc};
        }
        require_value(ei.type_id, e->loc);
        push_field(f, ei.field_index, ei.type_id, e->loc);
        assign(dst, use_of(read(std::move(f), e->loc)), e->loc);
        return true;
      }
      case expr_builtin_op::meta_field_set: {
        if (e->elems.size() < 2) throw unsupported{"meta field form", e->loc};
        auto p = lower_place(e->elems[0].get());
        if (!p) throw unsupported{"meta field set on a temporary", e->loc};
        deref_all(*p);
        const uint32_t ft = ei.target_elem_tid;
        const auto &ct = sema_.types[place_type(b_, sema_, *p)];
        if (ei.field_index >= ct.fields.size() || ct.fields[ei.field_index].type_id != ft) throw unsupported{"meta field type", e->loc};
        require_value(ft, e->loc);
        push_field(*p, ei.field_index, ft, e->loc);
        if (needs_drop(ft)) {
          local_id v = new_temp(ft, e->loc);
          coerce_into(e->elems[1].get(), ft, place::local(v));
          emit_drop(*p, e->loc);
          assign(*p, use_of(operand::move_of(place::local(v))), e->loc);
        } else {
          assign(*p, use_of(coerce(e->elems[1].get(), ft)), e->loc);
        }
        return true;
      }
      case expr_builtin_op::class_to_tuple: {
        if (e->elems.empty()) throw unsupported{"class_to_tuple form", e->loc};
        if (ei.target_elem_tid == ei.type_id) {
          if (info(e->elems[0].get()).type_id != ei.type_id) throw unsupported{"class_to_tuple form", e->loc};
          lower_into(e->elems[0].get(), dst);
          return true;
        }
        place src = aggregate_place(e->elems[0].get());
        const uint32_t ct_id = place_type(b_, sema_, src);
        const auto &ct = sema_.types[ct_id];
        const auto &tt = sema_.types[ei.type_id];
        if (ct_id != ei.target_elem_tid || tt.fields.size() != ct.fields.size()) throw unsupported{"class_to_tuple types", e->loc};
        std::vector<operand> ops;
        for (size_t i = 0; i < ct.fields.size(); ++i) {
          if (tt.fields[i].type_id != ct.fields[i].type_id) throw unsupported{"class_to_tuple types", e->loc};
          place f = src;
          push_field(f, static_cast<uint32_t>(i), ct.fields[i].type_id, e->loc);
          ops.push_back(read(std::move(f), e->loc));
        }
        rvalue rv;
        rv.kind = rvalue_kind::aggregate;
        rv.ak = aggregate_kind::tuple;
        rv.type_id = ei.type_id;
        rv.ops = std::move(ops);
        assign(dst, std::move(rv), e->loc);
        return true;
      }
      default:
        return false;
    }
  }

  // `fp(args)` through a raw `fn_ptr`: the pointer is read first, then the arguments.
  void lower_fn_ptr_call(const expr *e, const expr_info &ei, const place &dst) {
    const auto &fpt = sema_.types[ei.target_elem_tid];
    if (fpt.kind != sem_type_kind::fn_ptr_t || !e->lhs || e->elems.size() != fpt.fn_ptr_params.size() ||
        ei.type_id != fpt.fn_ptr_ret) {
      throw unsupported{"fn_ptr call form", e->loc};
    }
    require_value(fpt.fn_ptr_ret, e->loc);
    terminator t;
    t.kind = terminator_kind::call;
    t.ck = callee_kind::fn_ptr;
    t.loc = e->loc;
    t.callee = coerce(e->lhs.get(), ei.target_elem_tid, true);
    for (size_t i = 0; i < fpt.fn_ptr_params.size(); ++i) {
      const uint32_t pt = fpt.fn_ptr_params[i];
      require_value(pt, e->loc);
      t.args.push_back(coerce(e->elems[i].get(), pt, true));
    }
    t.dest = dst;
    block_id next = new_block();
    t.target = next;
    terminate(std::move(t));
    cur_ = next;
  }

  void lower_call(const expr *e, const expr_info &ei, const place &dst) {
    if (ei.is_scalar_cast) {
      lower_cast(e, ei, dst);
      return;
    }
    if (lower_builtin_call(e, ei, dst)) return;
    if (ei.builtin == expr_builtin_op::view_from_agg) {
      lower_view_from_agg(e, ei, dst);
      return;
    }
    if (ei.is_assert) {
      lower_assert(e);
      return;
    }
    if (ei.builtin == expr_builtin_op::swap_op) {
      if (e->elems.size() != 2) throw unsupported{"swap form", e->loc};
      auto a = lower_place(e->elems[0].get());
      auto b = lower_place(e->elems[1].get());
      if (!a || !b) throw unsupported{"swap of a temporary", e->loc};
      deref_all(*a);
      deref_all(*b);
      const uint32_t tid = ei.target_elem_tid;
      if (place_type(b_, sema_, *a) != tid || place_type(b_, sema_, *b) != tid) throw unsupported{"swap types", e->loc};
      require_value(tid, e->loc);
      swap_places(*a, *b, tid, e->loc);
      return;
    }
    if (ei.resolved_symbol.empty() && !ei.is_runtime_method && !ei.is_fn_ptr_call && !ei.is_op_overload &&
        ei.builtin == expr_builtin_op::none) {
      // A compile-time check (`ta::static_assert`): nothing runs.
      if (ei.type_id != tid_unit_) throw unsupported{"compile-time call with a value", e->loc};
      return;
    }
    if (ei.builtin == expr_builtin_op::make_unique || ei.builtin == expr_builtin_op::make_shared) {
      lower_make_smart(e, ei, dst);
      return;
    }
    if (ei.builtin == expr_builtin_op::smart_get) {
      // A bitwise read of the payload.
      if (has_custom(ei.target_elem_tid, false) || ei.type_id != ei.target_elem_tid) throw unsupported{"get of this type", e->loc};
      require_value(ei.type_id, e->loc);
      assign(dst, use_of(operand::copy_of(smart_payload(e->lhs->lhs.get(), ei.target_elem_tid))), e->loc);
      return;
    }
    if (ei.builtin == expr_builtin_op::smart_borrow) {
      rvalue rv;
      rv.kind = rvalue_kind::ref;
      rv.type_id = ei.type_id;
      rv.bk = sema_.types[ei.type_id].is_mut_ref ? borrow_kind::mut : borrow_kind::shared;
      rv.p = smart_payload(e->lhs->lhs.get(), ei.target_elem_tid);
      assign(dst, std::move(rv), e->loc);
      return;
    }
    if (ei.builtin == expr_builtin_op::shared_clone || ei.builtin == expr_builtin_op::shared_strong_count) {
      auto src = lower_place(e->lhs->lhs.get());
      if (!src) throw unsupported{"shared operation on a temporary", e->loc};
      deref_all(*src);
      const uint32_t st = place_type(b_, sema_, *src);
      const bool clone = ei.builtin == expr_builtin_op::shared_clone;
      if (clone && st != ei.type_id) throw unsupported{"clone result type", e->loc};
      rvalue rv;
      rv.kind = rvalue_kind::intrinsic;
      rv.type_id = ei.type_id;
      rv.aux = static_cast<uint32_t>(clone ? intrinsic_id::shared_clone : intrinsic_id::strong_count);
      rv.ops.push_back(operand::copy_of(std::move(*src)));
      assign(dst, std::move(rv), e->loc);
      return;
    }
    if (ei.is_runtime_method) {
      lower_virtual_call(e, ei, dst);
      return;
    }
    if (ei.is_fn_ptr_call) {
      lower_fn_ptr_call(e, ei, dst);
      return;
    }
    const bool is_method = ei.is_method_call;
    const bool plain_form = ei.builtin == expr_builtin_op::none && !ei.is_op_overload && !ei.is_fn_ptr_call &&
                            !ei.is_ctor_call && !ei.is_tuple_ctor && !ei.is_assert && !ei.is_lambda_ctor &&
                            !ei.is_literal_op_call && !ei.is_all_fields_ctor && !ei.is_array_lit &&
                            !ei.is_global_functor && !(ei.is_smart_deref && !is_method);
    if (!plain_form) throw unsupported{"call form", e->loc};
    // A method's receiver is `e->lhs->lhs`, a functor's `e->lhs` itself. A call through a
    // function value names the function: the callee expression is not evaluated.
    const bool shape_ok = ei.is_functor_call ? e->lhs != nullptr
                          : is_method       ? (e->lhs && e->lhs->kind == expr_kind::field)
                          : ei.is_direct_fn_call ? (e->lhs && name_path(e->lhs.get()))
                                                 : (e->lhs && e->lhs->kind == expr_kind::ident);
    if (!shape_ok) {
      throw unsupported{"call form", e->loc};
    }
    auto fit = mod_.fns.find(ei.resolved_symbol);
    if (fit == mod_.fns.end()) throw unsupported{"call of unknown symbol", e->loc};
    const sem_fn &callee = sema_.functions[fit->second];
    const size_t p_offset = is_method ? 1u : 0u;
    const bool general = !ei.call_args.empty() || ei.va_param_slot != UINT32_MAX;
    if (!general && callee.params.size() != ei.runtime_arg_indices.size() + p_offset) throw unsupported{"call arity", e->loc};
    if (callee.ret_type_id != ei.type_id) throw unsupported{"call result type", e->loc};
    if (is_method && !callee.params[0].is_this) throw unsupported{"method without receiver", e->loc};

    // Arguments in evaluation order: receiver first, then the explicit arguments.
    std::vector<const expr *> es;
    if (is_method) es.push_back(ei.is_functor_call ? e->lhs.get() : e->lhs->lhs.get());
    if (!general) {
      for (uint32_t ai : ei.runtime_arg_indices) {
        if (ai >= e->elems.size()) throw unsupported{"call arguments", e->loc};
        es.push_back(e->elems[ai].get());
      }
    }

    std::vector<operand> args;
    std::vector<place> temps;
    if (general) {
      if (is_method && ei.is_smart_deref) throw unsupported{"call form", e->loc};
      if (is_method) lower_call_args(callee, es, 0, args, temps, e->loc);
      lower_general_args(e, ei, callee, p_offset, args, temps);
      if (args.size() != callee.params.size()) throw unsupported{"call arity", e->loc};
      emit_call(fit->second, std::move(args), dst, e->loc);
      drop_temps(temps, e->loc);
      return;
    }
    if (is_method && ei.is_smart_deref) {
      // The receiver is the owner's payload.
      const auto &tp = callee.params[0];
      if (!param_passed_by_ptr(tp, callee)) {
        throw unsupported{"receiver passed by value", e->loc};
      }
      place recv = smart_payload(es[0], ei.is_functor_call ? ei.target_elem_tid : tp.type_id);
      if (place_type(b_, sema_, recv) != tp.type_id) throw unsupported{"receiver type", e->loc};
      args.push_back(operand::copy_of(std::move(recv)));
      es.erase(es.begin());
      lower_call_args(callee, es, 1, args, temps, e->loc);
    } else {
      lower_call_args(callee, es, 0, args, temps, e->loc);
    }
    emit_call(fit->second, std::move(args), dst, e->loc);
    drop_temps(temps, e->loc);
  }

  // A lambda value: its captures in field order, each computed at its point of evaluation, as
  // `emit_lambda_value` does.
  void lower_lambda(const expr *e, const expr_info &ei, const place &dst) {
    lower_captures(ei.type_id, ei.lambda_caps, e->loc, dst);
  }

  void lower_captures(uint32_t tid, const std::vector<lambda_cap_init> &caps, source_loc loc, const place &dst) {
    const auto &lt = sema_.types[tid];
    if (lt.kind != sem_type_kind::class_t) throw unsupported{"lambda type", loc};
    std::vector<std::optional<operand>> fields(lt.fields.size());
    bool later_call = false;
    for (const auto &cap : caps) later_call = later_call || (cap.init_expr && has_call(cap.init_expr));
    for (const auto &cap : caps) {
      if (cap.field_idx >= fields.size() || cap.tid != lt.fields[cap.field_idx].type_id) throw unsupported{"lambda capture", loc};
      operand v;
      if (cap.is_ref) {
        // The field takes the address of the outer place: the operand is that place.
        if (!lt.fields[cap.field_idx].is_ref_capture) throw unsupported{"reference capture field", loc};
        place src = outer_place(cap.outer_var, loc);
        if (place_type(b_, sema_, src) != cap.tid) throw unsupported{"reference capture of a converted name", loc};
        fields[cap.field_idx] = operand::copy_of(std::move(src));
        continue;
      } else if (cap.is_move) {
        const binding &b = lookup_binding(cap.outer_var, loc);
        if (place_type(b_, sema_, b.p) != cap.tid) throw unsupported{"moved capture of a converted name", loc};
        place src = b.p;
        if (b.flag) assign(place::local(*b.flag), use_of(bool_const(false)), loc);
        v = take(std::move(src), loc);
      } else if (cap.use_default) {
        v = default_operand(cap.tid, loc);
      } else if (cap.init_expr) {
        v = coerce(cap.init_expr, cap.tid, later_call);
      } else {
        place src = outer_place(cap.outer_var, loc);
        if (place_type(b_, sema_, src) != cap.tid) throw unsupported{"capture of a converted name", loc};
        v = read(std::move(src), loc);
      }
      if (later_call && v.kind != operand_kind::constant) {
        local_id t = new_temp(cap.tid, loc);
        assign(place::local(t), use_of(std::move(v)), loc);
        v = operand::move_of(place::local(t));
      }
      fields[cap.field_idx] = std::move(v);
    }
    std::vector<operand> ops;
    for (auto &f : fields) {
      if (!f) throw unsupported{"lambda field without a capture", loc};
      ops.push_back(std::move(*f));
    }
    rvalue rv;
    rv.kind = rvalue_kind::aggregate;
    rv.ak = aggregate_kind::lambda;
    rv.type_id = tid;
    rv.ops = std::move(ops);
    assign(dst, std::move(rv), loc);
  }

  // `a`, `this`, `a.b.c`: evaluating it has no effect.
  static bool name_path(const expr *e) {
    while (e && e->kind == expr_kind::field) e = e->lhs.get();
    return e && (e->kind == expr_kind::ident || e->kind == expr_kind::this_expr);
  }

  // A captured name: a local, or a field of `this` in a method (as `emit_outer_var_ptr`).
  place outer_place(const std::string &name, source_loc loc) {
    for (size_t si = scopes_.size(); si > 0; --si) {
      for (const auto &n : scopes_[si - 1].names) {
        if (n.name == name) return lookup(name, loc);
      }
    }
    if (!fn_.owner_class.empty()) {
      place t = lookup("this", loc);
      const auto &ct = sema_.types[place_type(b_, sema_, t)];
      for (uint32_t fi = 0; fi < ct.fields.size(); ++fi) {
        if (ct.fields[fi].name != name) continue;
        push_field(t, fi, ct.fields[fi].type_id, loc);
        return t;
      }
    }
    throw unsupported{"non-local name '" + name + "'", loc};
  }

  // A method of `runtime I` (or a `runtime fn` callable) through the witness. The receiver is
  // read first, then the arguments.
  void lower_virtual_call(const expr *e, const expr_info &ei, const place &dst) {
    if (!ei.call_args.empty() || ei.va_param_slot != UINT32_MAX) throw unsupported{"call form", e->loc};
    const expr *recv_e = ei.is_functor_call ? e->lhs.get() : (e->lhs ? e->lhs->lhs.get() : nullptr);
    if (!recv_e) throw unsupported{"call form", e->loc};
    if (ei.runtime_iface_idx >= sema_.ifaces.size()) throw unsupported{"interface", e->loc};
    const auto &meth = sema_.ifaces[ei.runtime_iface_idx].methods.at(ei.field_index);
    if (meth.ret_type != ei.type_id || meth.param_types.size() != ei.runtime_arg_indices.size()) {
      throw unsupported{"interface call signature", e->loc};
    }
    const uint32_t rtid = info(recv_e).type_id;
    if (sema_.types[rtid].kind != sem_type_kind::runtime_iface_t) throw unsupported{"receiver of " + sema_.types[rtid].name, e->loc};
    // The receiver is evaluated once: a place, or a temporary (one with a destructor lives to the
    // end of the full expression).
    auto rp = lower_place(recv_e);
    if (!rp && needs_drop(rtid)) rp = hold_temp(recv_e, rtid);
    bool later_call = false;
    for (uint32_t ai : ei.runtime_arg_indices) later_call = later_call || has_call(e->elems.at(ai).get());
    terminator t;
    t.kind = terminator_kind::call;
    t.ck = callee_kind::virtual_;
    t.iface = ei.runtime_iface_idx;
    t.method = ei.field_index;
    if (rp) {
      t.callee = read(std::move(*rp), e->loc);
      if (later_call) t.callee = temp_of(use_of(std::move(t.callee)), e->loc);
    } else {
      t.callee = later_call ? materialize(recv_e) : lower_operand(recv_e);
    }
    for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
      const expr *a = e->elems.at(ei.runtime_arg_indices[k]).get();
      const uint32_t pt = meth.param_types[k];
      require_value(pt, a->loc);
      bool fixed = false;
      for (size_t j = k + 1; j < ei.runtime_arg_indices.size(); ++j) {
        fixed = fixed || has_call(e->elems.at(ei.runtime_arg_indices[j]).get());
      }
      t.args.push_back(coerce(a, pt, fixed));
    }
    t.dest = dst;
    t.loc = e->loc;
    block_id next = new_block();
    t.target = next;
    terminate(std::move(t));
    cur_ = next;
  }

  // `unique(T, init)` / `shared(T, init)`: the initial value moves into the intrinsic; under
  // `with allocator = a` the allocator's place goes last.
  void lower_make_smart(const expr *e, const expr_info &ei, const place &dst) {
    const uint32_t et = ei.target_elem_tid;
    if (e->elems.size() != 2) throw unsupported{"allocation form", e->loc};
    require_value(et, e->loc);
    require_value(ei.type_id, e->loc);
    terminator t;
    t.kind = terminator_kind::call;
    t.ck = callee_kind::intrinsic;
    t.fn = static_cast<uint32_t>(ei.builtin == expr_builtin_op::make_unique ? intrinsic_id::make_unique
                                                                            : intrinsic_id::make_shared);
    t.type_args = {et, ei.uses_with_alloc ? 1u : 0u};
    std::vector<place> temps;
    const expr *init = e->elems[1].get();
    const auto &ii = info(init);
    if (ii.is_ctor_call && ii.ctor_class_tid == et) {
      t.type_args.push_back(ctor_args(init, ii, t.args, temps));
    } else if (sema_.types[et].kind != sem_type_kind::unit) {
      local_id v = new_temp(et, e->loc);
      coerce_into(e->elems[1].get(), et, place::local(v));
      t.args.push_back(operand::move_of(place::local(v)));
    }
    if (ei.uses_with_alloc) {
      if (with_allocs_.empty()) throw unsupported{"allocator outside 'with'", e->loc};
      const place &a = with_allocs_.back();
      const uint32_t at = place_type(b_, sema_, a);
      uint32_t af = 0, ff = 0;
      if (at != ei.with_alloc_tid || !allocator_fns(sema_, at, af, ff) ||
          sema_.functions[af].elf_symbol != ei.with_alloc_fn_sym || sema_.functions[ff].elf_symbol != ei.with_free_fn_sym) {
        throw unsupported{"allocator methods", e->loc};
      }
      t.args.push_back(operand::copy_of(a));
    }
    t.dest = dst;
    t.loc = e->loc;
    block_id next = new_block();
    t.target = next;
    terminate(std::move(t));
    cur_ = next;
    drop_temps(temps, e->loc);
  }

  // Field `j` of the spread tuple at `tup` as `want`, in a temporary: read (with user `copy`);
  // a reference field is read through bitwise when `want` is not a reference; then wrapped
  // into a variant.
  operand spread_field_value(place tup, uint32_t j, uint32_t want, source_loc loc) {
    const auto &tt = sema_.types[place_type(b_, sema_, tup)];
    if (tt.kind != sem_type_kind::tuple_t || j >= tt.fields.size()) throw unsupported{"spread field", loc};
    place f = std::move(tup);
    push_field(f, j, tt.fields[j].type_id, loc);
    uint32_t ft = place_type(b_, sema_, f);
    const auto &wt = sema_.types[want];
    if (wt.kind == sem_type_kind::ref_t && ft != want) {
      deref_all(f);
      if (!as_type(f, wt.elem_type_id)) throw unsupported{"spread reference conversion", loc};
      rvalue rv;
      rv.kind = rvalue_kind::ref;
      rv.bk = wt.is_mut_ref ? borrow_kind::mut : borrow_kind::shared;
      rv.type_id = want;
      rv.p = std::move(f);
      return temp_of(std::move(rv), loc);
    }
    operand v;
    if (sema_.types[ft].kind == sem_type_kind::ref_t && sema_.types[want].kind != sem_type_kind::ref_t) {
      deref_all(f);
      ft = place_type(b_, sema_, f);
      v = read(std::move(f), loc);
    } else {
      v = read(std::move(f), loc);
    }
    require_value(want, loc);
    local_id t = new_temp(want, loc);
    if (ft == want) {
      assign(place::local(t), use_of(std::move(v)), loc);
    } else if (auto a = alt_index(sema_.types[want], ft); a && sema_.types[want].kind == sem_type_kind::variant_t) {
      assign(place::local(t), variant_rv(want, *a, std::move(v)), loc);
    } else {
      throw unsupported{"spread conversion", loc};
    }
    return operand::copy_of(place::local(t));
  }

  // Arguments built from `call_args` (`...spread`, default values, named arguments) or with a
  // `vaargs` pack, evaluated in parameter order. A spread
  // tuple is evaluated once, at its first use; one that is a temporary with a destructor is
  // dropped after the call. A default value is the callee's expression, checked in its tables.
  void lower_general_args(const expr *e, const expr_info &ei, const sem_fn &callee, size_t p_offset,
                          std::vector<operand> &out, std::vector<place> &temps) {
    std::unordered_map<uint32_t, place> spreads;
    auto spread_place = [&](uint32_t elem_idx) -> place {
      auto it = spreads.find(elem_idx);
      if (it != spreads.end()) return it->second;
      const expr *se = e->elems.at(elem_idx).get();
      if (se->kind != expr_kind::spread || !se->lhs) throw unsupported{"spread form", e->loc};
      const expr *te = se->lhs.get();
      auto p = lower_place(te);
      if (!p) {
        const uint32_t tt = info(te).type_id;
        require_value(tt, te->loc);
        local_id t = new_temp(tt, te->loc);
        lower_into(te, place::local(t));
        p = place::local(t);
        if (needs_drop(tt)) temps.push_back(*p);
      }
      spreads.emplace(elem_idx, *p);
      return *p;
    };
    auto spread_value = [&](const call_arg_source &ca, uint32_t want) -> operand {
      return spread_field_value(spread_place(ca.elem_idx), ca.spread_field, want, e->loc);
    };
    auto pack = [&](const std::vector<call_arg_source> *elems, uint32_t start, uint32_t count) -> operand {
      const auto &vt = sema_.types[ei.va_tuple_tid];
      std::vector<operand> ops;
      const size_t n = elems ? elems->size() : count;
      if (vt.fields.size() != n) throw unsupported{"vaargs pack", e->loc};
      for (size_t j = 0; j < n; ++j) {
        const uint32_t ft = vt.fields[j].type_id;
        if (elems && (*elems)[j].kind == call_arg_source::kind_t::spread_field) {
          ops.push_back(spread_value((*elems)[j], ft));
        } else {
          const uint32_t ai = elems ? (*elems)[j].elem_idx : start + static_cast<uint32_t>(j);
          ops.push_back(coerce(e->elems.at(ai).get(), ft, true));
        }
      }
      return aggregate_temp(aggregate_kind::tuple, ei.va_tuple_tid, std::move(ops), e->loc);
    };
    auto by_value = [&](const expr *a, uint32_t pt, bool by_ptr, bool is_expr_arg) -> operand {
      if (!by_ptr) return coerce(a, pt, true);
      std::optional<place> p = is_expr_arg ? lower_place(a) : std::nullopt;
      if (p) deref_all(*p);
      if (!p || place_type(b_, sema_, *p) != pt) {
        local_id t = new_temp(pt, a->loc);
        coerce_into(a, pt, place::local(t));
        p = place::local(t);
        if (needs_drop(pt)) temps.push_back(*p);
      }
      return operand::copy_of(std::move(*p));
    };

    if (!ei.call_args.empty()) {
      for (size_t k = 0; k < ei.call_args.size(); ++k) {
        const auto &ca = ei.call_args[k];
        if (p_offset + k >= callee.params.size()) throw unsupported{"call arity", e->loc};
        const auto &prm = callee.params[p_offset + k];
        const uint32_t pt = prm.type_id;
        require_value(pt, e->loc);
        const bool by_ptr = param_passed_by_ptr(prm, callee);
        if (by_ptr != ca.by_ptr && ca.kind != call_arg_source::kind_t::va_pack) throw unsupported{"argument passing", e->loc};
        switch (ca.kind) {
          case call_arg_source::kind_t::va_pack:
            if (ei.va_tuple_tid != pt) throw unsupported{"vaargs pack type", e->loc};
            out.push_back(pack(&ei.va_pack_elems, 0, 0));
            break;
          case call_arg_source::kind_t::spread_field: {
            if (!by_ptr) {
              out.push_back(spread_value(ca, pt));
              break;
            }
            place f = spread_place(ca.elem_idx);
            const auto &tt = sema_.types[place_type(b_, sema_, f)];
            if (tt.kind == sem_type_kind::tuple_t && ca.spread_field < tt.fields.size() && tt.fields[ca.spread_field].type_id == pt) {
              push_field(f, ca.spread_field, pt, e->loc);
              out.push_back(operand::copy_of(std::move(f)));
            } else {
              operand v = spread_value(ca, pt);
              out.push_back(operand::copy_of(v.p));
              if (needs_drop(pt)) temps.push_back(v.p);
            }
            break;
          }
          case call_arg_source::kind_t::default_arg: {
            auto ceit = sema_.fn_expr_info.find(ei.resolved_symbol);
            if (!ca.def_expr || ceit == sema_.fn_expr_info.end() || !ceit->second.count(ca.def_expr)) {
              throw unsupported{"default argument", e->loc};
            }
            const auto *saved = einfo_;
            einfo_ = &ceit->second;
            operand v = by_value(ca.def_expr, pt, by_ptr, false);
            einfo_ = saved;
            out.push_back(std::move(v));
            break;
          }
          case call_arg_source::kind_t::expr_arg:
            out.push_back(by_value(e->elems.at(ca.elem_idx).get(), pt, by_ptr, true));
            break;
        }
      }
      // A spread of an empty tuple is still evaluated once.
      for (uint32_t idx = 0; idx < e->elems.size(); ++idx) {
        if (e->elems[idx]->kind == expr_kind::spread && !spreads.count(idx)) spread_place(idx);
      }
      return;
    }
    for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
      const uint32_t ai = ei.runtime_arg_indices[k];
      if (p_offset + k >= callee.params.size()) throw unsupported{"call arity", e->loc};
      const auto &prm = callee.params[p_offset + k];
      const uint32_t pt = prm.type_id;
      require_value(pt, e->loc);
      if (ai == UINT32_MAX && k == ei.va_param_slot) {
        if (ei.va_tuple_tid != pt) throw unsupported{"vaargs pack type", e->loc};
        out.push_back(pack(nullptr, ei.va_arg_start, ei.va_arg_count));
        continue;
      }
      const bool by_ptr = param_passed_by_ptr(prm, callee);
      out.push_back(by_value(e->elems.at(ai).get(), pt, by_ptr, true));
    }
  }

  // Operands for `es`, the arguments of parameters `first_param...` of `callee`. A temporary
  // made for an argument passed by address belongs to the caller: it goes to `temps`, to be
  // dropped right after the call.
  void lower_call_args(const sem_fn &callee, const std::vector<const expr *> &es, size_t first_param,
                       std::vector<operand> &out, std::vector<place> &temps, source_loc loc,
                       const std::vector<uint32_t> *order = nullptr) {
    std::vector<uint32_t> param;
    if (order) {
      param.resize(es.size());
      for (uint32_t i = 0; i < order->size(); ++i) param[order->at(i)] = i;
    }
    for (size_t i = 0; i < es.size(); ++i) {
      const auto &p = callee.params[first_param + (order ? param[i] : i)];
      const auto &pt = sema_.types[p.type_id];
      if (!is_value(p.type_id)) throw unsupported{"call of '" + callee.source_name + "' with parameter type " + pt.name, loc};
      if (p.is_this && first_param + i == 0) {
        // The receiver's own place (a derived class's base prefix), or a temporary of its
        // own type dropped after the call.
        std::optional<place> a;
        if (sema_.types[info(es[i]).type_id].kind == sem_type_kind::ref_t) {
          a = target_place(es[i]);
        } else {
          a = lower_place(es[i]);
        }
        if (a) deref_all(*a);
        if (!a) {
          const uint32_t rt = info(es[i]).type_id;
          require_value(rt, es[i]->loc);
          local_id t = new_temp(rt, es[i]->loc);
          lower_into(es[i], place::local(t));
          a = place::local(t);
          if (needs_drop(rt)) temps.push_back(*a);
          else if (!full_.empty() && sema_.types[rt].size != 0) full_.back().held.push_back(t);
        }
        if (!as_type(*a, p.type_id)) throw unsupported{"receiver of type " + sema_.types[place_type(b_, sema_, *a)].name, loc};
        out.push_back(operand::copy_of(std::move(*a)));
        continue;
      }
      if (param_passed_by_ptr(p, callee)) {
        // Passed by address: the argument's own place (seen through references), or a
        // temporary holding its value.
        std::optional<place> a = lower_place(es[i]);
        if (a) deref_all(*a);
        if (a && p.is_mut && !a->proj.empty() && a->proj.back().kind == proj_kind::downcast) {
          // A narrowed variant passed as a mutable variant is the variant itself (sema rejects
          // it: the callee could change the alternative; the borrow analysis sees the same).
          place whole = *a;
          whole.proj.pop_back();
          if (place_type(b_, sema_, whole) == p.type_id) a = std::move(whole);
        }
        if (!a || place_type(b_, sema_, *a) != p.type_id) {
          local_id t = new_temp(p.type_id, es[i]->loc);
          coerce_into(es[i], p.type_id, place::local(t));
          a = place::local(t);
          if (needs_drop(p.type_id)) temps.push_back(*a);
        }
        out.push_back(operand::copy_of(std::move(*a)));
      } else {
        out.push_back(coerce(es[i], p.type_id, any_call(es, i + 1)));
      }
    }
    if (order) {
      auto evaluated = std::move(out);
      out.clear();
      for (uint32_t arg : *order) out.push_back(std::move(evaluated.at(arg)));
    }
  }

  // Exchanges the values at `a` and `b` as `emit_swap_in_place` does: a user `swap`, member by
  // member when only members have one, otherwise bitwise.
  void swap_places(const place &a, const place &b, uint32_t tid, source_loc loc) {
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t && !t.swap_symbol.empty()) {
      auto fit = mod_.fns.find(t.swap_symbol);
      if (fit == mod_.fns.end()) throw unsupported{"swap of " + t.name, loc};
      const sem_fn &f = sema_.functions[fit->second];
      if (f.params.size() != 2) throw unsupported{"swap of " + t.name, loc};
      for (const auto &pp : f.params) {
        if (pp.type_id != tid || !param_passed_by_ptr(pp, f)) {
          throw unsupported{"swap of " + t.name, loc};
        }
      }
      local_id u = new_temp(tid_unit_, loc);
      emit_call(fit->second, {operand::copy_of(a), operand::copy_of(b)}, place::local(u), loc);
      return;
    }
    if ((t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) && has_custom_swap(tid)) {
      for (const auto &f : t.fields) {
        if (f.is_ref_capture) throw unsupported{"field-wise swap of a lambda with a reference capture", loc};
      }
      for (size_t fi = 0; fi < t.fields.size(); ++fi) {
        place fa = a;
        place fb = b;
        push_field(fa, static_cast<uint32_t>(fi), t.fields[fi].type_id, loc);
        push_field(fb, static_cast<uint32_t>(fi), t.fields[fi].type_id, loc);
        swap_places(fa, fb, t.fields[fi].type_id, loc);
      }
      return;
    }
    if (t.kind == sem_type_kind::array_t && has_custom_swap(tid)) {
      for (uint64_t i = 0; i < t.array_len; ++i) {
        place ea = a;
        place eb = b;
        projection_elem pe;
        pe.kind = proj_kind::const_index;
        pe.c = i;
        pe.type_id = t.elem_type_id;
        ea.proj.push_back(pe);
        eb.proj.push_back(pe);
        swap_places(ea, eb, t.elem_type_id, loc);
      }
      return;
    }
    // Both places are borrowed mutably for the exchange (`swap(x, x)` is a borrow conflict).
    terminator st;
    st.kind = terminator_kind::call;
    st.ck = callee_kind::intrinsic;
    st.fn = static_cast<uint32_t>(intrinsic_id::swap);
    st.type_args = {tid};
    st.args = {operand::copy_of(a), operand::copy_of(b)};
    st.dest = place::local(new_temp(tid_unit_, loc));
    st.loc = loc;
    block_id next = new_block();
    st.target = next;
    terminate(std::move(st));
    cur_ = next;
  }

  void emit_call(uint32_t fn_index, std::vector<operand> args, const place &dst, source_loc loc) {
    terminator t;
    t.kind = terminator_kind::call;
    t.ck = callee_kind::direct;
    t.fn = fn_index;
    t.loc = loc;
    t.args = std::move(args);
    t.dest = dst;
    block_id next = new_block();
    t.target = next;
    terminate(std::move(t));
    cur_ = next;
  }

  // `assert(cond)`: a failed assertion ends a test with result 1, and traps elsewhere.
  void lower_assert(const expr *e) {
    if (e->elems.empty()) throw unsupported{"assert form", e->loc};
    operand c = coerce(e->elems[0].get(), tid_bool_);
    block_id ok = new_block();
    block_id fail = new_block();
    branch(std::move(c), ok, fail, e->loc);
    cur_ = fail;
    if (fn_.is_test) {
      exit_storage(0, e->loc);
      assign(place::local(return_local), use_rv(int_const(fn_.ret_type_id, 1)), e->loc);
      terminate_kind(terminator_kind::return_, e->loc);
    } else {
      terminator t;
      t.kind = terminator_kind::trap;
      t.trap = trap_kind::assert_failed;
      t.loc = e->loc;
      terminate(std::move(t));
    }
    cur_ = ok;
  }

  // -------------------------------------------------------------------------
  // Statements

  // A statement that is one full expression: its temporaries live to its end.
  template <typename F>
  void as_full(const stmt *s, F &&lower) {
    begin_full();
    lower();
    end_full(s->loc);
  }

  void lower_stmt(const stmt *s) {
    ensure_open();
    switch (s->kind) {
      case stmt_kind::var_decl: as_full(s, [&] { lower_var_decl(s); }); return;
      case stmt_kind::assign: as_full(s, [&] { lower_assign(s); }); return;
      case stmt_kind::expr_stmt: as_full(s, [&] { lower_expr_stmt(s); }); return;
      case stmt_kind::return_stmt: as_full(s, [&] { lower_return(s); }); return;
      case stmt_kind::if_stmt: lower_if(s); return;
      case stmt_kind::match_stmt: as_full(s, [&] { lower_match(s); }); return;
      case stmt_kind::while_stmt: lower_while(s); return;
      case stmt_kind::for_range: lower_for_range(s); return;
      case stmt_kind::for_c: lower_for_c(s); return;
      case stmt_kind::for_each: as_full(s, [&] { lower_for_each(s); }); return; // a temporary source lasts the loop
      case stmt_kind::break_stmt:
      case stmt_kind::continue_stmt: lower_break_continue(s); return;
      case stmt_kind::do_block:
      case stmt_kind::unsafe_block: lower_block(s->body); return;
      case stmt_kind::with_stmt: {
        // The allocator is the place of `a` (seen through references), as the AST code
        // generator takes its address once.
        auto a = lower_place(s->expr1.get());
        if (!a) throw unsupported{"allocator that is not a place", s->loc};
        deref_all(*a);
        with_allocs_.push_back(*a);
        lower_block(s->body);
        with_allocs_.pop_back();
        return;
      }
      case stmt_kind::static_decl: return; // a global, initialized before the program runs
      case stmt_kind::tuple_destr: lower_tuple_destr(s); return;
      case stmt_kind::local_fn: {
        // A local function is a functor value in a local, its captures built here.
        const stmt_info *si = sinfo(s);
        if (!si) throw unsupported{"local function", s->loc};
        require_value(si->var_type_id, s->loc);
        local_id l = new_local(si->var_type_id, local_kind::user, s->name, true, s->loc);
        storage(statement_kind::storage_live, l, s->loc);
        scopes_.back().storage.push_back(l);
        lower_captures(si->var_type_id, si->local_fn_caps, s->loc, place::local(l));
        std::optional<local_id> flag = own(place::local(l), s->loc);
        scopes_.back().names.push_back({s->name, place::local(l), flag});
        return;
      }
      case stmt_kind::destructure_assign: lower_destructure_assign(s); return;
      case stmt_kind::defer_stmt: {
        cleanup c;
        c.kind = s->is_errdefer ? cleanup::kind_t::errdefer : cleanup::kind_t::defer;
        c.body = s;
        c.names_visible = scopes_.back().names.size();
        c.einfo = einfo_;
        c.sinfo = sinfo_;
        scopes_.back().cleanups.push_back(std::move(c));
        return;
      }
      default:
        throw unsupported{stmt_kind_name(s->kind), s->loc};
    }
  }

  void lower_var_decl(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (si && si->is_ct_only) return;
    if (!si || !s->expr1) throw unsupported{"declaration form", s->loc};
    uint32_t tid = si->var_type_id;
    require_value(tid, s->loc);
    local_id l = new_local(tid, local_kind::user, s->name, s->is_mut, s->loc);
    storage(statement_kind::storage_live, l, s->loc);
    scopes_.back().storage.push_back(l);
    if (si->var_tuple_to_class) {
      lower_tuple_to_class(s, *si, place::local(l));
    } else {
      coerce_into(s->expr1.get(), tid, place::local(l));
    }
    std::optional<local_id> flag = own(place::local(l), s->loc);
    scopes_.back().names.push_back({s->name, place::local(l), flag}); // visible only after its initializer
  }

  // `c : C = t` from a (named) tuple: each class field from its tuple field (read with user
  // `copy` from a place, taken bitwise from a temporary) or its default.
  void lower_tuple_to_class(const stmt *s, const stmt_info &si, const place &dst) {
    const uint32_t tid = si.var_type_id;
    const auto &ct = sema_.types[tid];
    const uint32_t st = info(s->expr1.get()).type_id;
    const auto &stt = sema_.types[st];
    if (ct.kind != sem_type_kind::class_t || stt.kind != sem_type_kind::tuple_t || si.var_tuple_field_map.size() != ct.fields.size()) {
      throw unsupported{"tuple-to-class declaration", s->loc};
    }
    auto p = lower_place(s->expr1.get());
    const bool from_place = p.has_value();
    if (!p) {
      require_value(st, s->loc);
      local_id t = new_temp(st, s->loc);
      lower_into(s->expr1.get(), place::local(t));
      p = place::local(t);
    }
    if (place_type(b_, sema_, *p) != st) throw unsupported{"tuple-to-class source", s->loc};
    std::vector<operand> ops;
    for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
      const uint32_t ti = si.var_tuple_field_map[fi];
      if (ti == UINT32_MAX) {
        ops.push_back(field_default(tid, fi, s->loc));
        continue;
      }
      if (ti >= stt.fields.size() || stt.fields[ti].type_id != ct.fields[fi].type_id) throw unsupported{"tuple-to-class field", s->loc};
      place f = *p;
      push_field(f, ti, ct.fields[fi].type_id, s->loc);
      ops.push_back(from_place ? read(std::move(f), s->loc) : operand::copy_of(std::move(f)));
    }
    rvalue rv;
    rv.kind = rvalue_kind::aggregate;
    rv.ak = aggregate_kind::class_;
    rv.type_id = tid;
    rv.ops = std::move(ops);
    assign(dst, std::move(rv), s->loc);
  }

  // `{a, _, c} := e`: the tuple in a temporary, its fields moved into new locals; `_` drops.
  void lower_tuple_destr(const stmt *s) {
    const stmt_info *si = sinfo(s);
    const uint32_t tt = info(s->expr1.get()).type_id;
    const auto &t = sema_.types[tt];
    if (!si || t.kind != sem_type_kind::tuple_t || si->destr_type_ids.size() != s->names.size() ||
        t.fields.size() < s->names.size()) {
      throw unsupported{"tuple destructuring", s->loc};
    }
    require_value(tt, s->loc);
    local_id tmp = new_temp(tt, s->loc);
    lower_into(s->expr1.get(), place::local(tmp));
    for (size_t i = 0; i < s->names.size(); ++i) {
      const uint32_t ft = t.fields[i].type_id;
      if (si->destr_type_ids[i] != ft) throw unsupported{"tuple destructuring conversion", s->loc};
      place f = place::local(tmp);
      push_field(f, static_cast<uint32_t>(i), ft, s->loc);
      if (s->names[i] == "_") {
        if (needs_drop(ft)) emit_drop(f, s->loc);
        continue;
      }
      local_id l = new_local(ft, local_kind::user, s->names[i], s->is_mut, s->loc);
      storage(statement_kind::storage_live, l, s->loc);
      scopes_.back().storage.push_back(l);
      assign(place::local(l), use_of(operand::move_of(f)), s->loc);
      std::optional<local_id> flag = own(place::local(l), s->loc);
      scopes_.back().names.push_back({s->names[i], place::local(l), flag});
    }
  }

  // `{a, b} = e`: the whole tuple is evaluated first, then each target replaced in order.
  void lower_destructure_assign(const stmt *s) {
    const stmt_info *si = sinfo(s);
    const uint32_t tt = info(s->expr1.get()).type_id;
    const auto &t = sema_.types[tt];
    if (!si || t.kind != sem_type_kind::tuple_t || si->destr_type_ids.size() != s->names.size() ||
        t.fields.size() < s->names.size()) {
      throw unsupported{"destructuring assignment", s->loc};
    }
    require_value(tt, s->loc);
    local_id tmp = new_temp(tt, s->loc);
    lower_into(s->expr1.get(), place::local(tmp));
    for (size_t i = 0; i < s->names.size(); ++i) {
      const uint32_t ft = t.fields[i].type_id;
      place f = place::local(tmp);
      push_field(f, static_cast<uint32_t>(i), ft, s->loc);
      if (s->names[i] == "_") {
        if (needs_drop(ft)) emit_drop(f, s->loc);
        continue;
      }
      const binding &b = lookup_binding(s->names[i], s->loc);
      place target = b.p;
      std::optional<local_id> flag = b.flag;
      if (sema_.types[place_type(b_, sema_, target)].kind == sem_type_kind::ref_t) {
        deref_all(target);
        flag.reset();
      }
      const uint32_t tgt = place_type(b_, sema_, target);
      rvalue v;
      if (tgt == ft) {
        v = use_of(operand::move_of(f));
      } else if (auto a = alt_index(sema_.types[tgt], ft); a && sema_.types[tgt].kind == sem_type_kind::variant_t) {
        v = variant_rv(tgt, *a, operand::move_of(f));
      } else {
        throw unsupported{"destructuring assignment conversion", s->loc};
      }
      if (flag) {
        drop_flagged(target, flag, s->loc);
      } else if (needs_drop(tgt)) {
        emit_drop(target, s->loc);
      }
      assign(target, std::move(v), s->loc);
      if (flag) assign(place::local(*flag), use_of(bool_const(true)), s->loc);
    }
  }

  void lower_assign(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (si && si->is_op_assign) {
      // `a op= b` calling the user operator with `a` as the receiver.
      auto fit = mod_.fns.find(si->op_assign_sym);
      if (fit == mod_.fns.end()) throw unsupported{"operator function", s->loc};
      const sem_fn &f = sema_.functions[fit->second];
      if (f.params.size() != 2 || !f.params[0].is_this) throw unsupported{"operator signature", s->loc};
      if (param_passed_by_ptr(f.params[1], f) !=
          si->op_assign_rhs_by_ptr) {
        throw unsupported{"operator argument passing", s->loc};
      }
      require_value(f.ret_type_id, s->loc);
      std::vector<operand> args;
      std::vector<place> temps;
      lower_call_args(f, {s->expr1.get(), s->expr2.get()}, 0, args, temps, s->loc);
      local_id r = new_temp(f.ret_type_id, s->loc);
      emit_call(fit->second, std::move(args), place::local(r), s->loc);
      drop_temps(temps, s->loc);
      return;
    }
    // The first initialization of a field in a constructor that cannot fail is a plain store
    // (a fallible one also tracks which fields to roll back).
    if (si && si->is_ctor_first_init && !fn_.is_ctor && !fn_.is_copy && !fn_.is_move) {
      throw unsupported{"field initialization", s->loc};
    }
    // The target is evaluated first (its index checks included), then the value.
    // Assigning to a reference writes through it (also to one a call returned).
    std::optional<place> dst;
    if (sema_.types[info(s->expr1.get()).type_id].kind == sem_type_kind::ref_t) {
      dst = target_place(s->expr1.get());
    } else {
      dst = lower_place(s->expr1.get());
    }
    if (!dst) throw unsupported{"assignment target", s->loc};
    deref_all(*dst);
    uint32_t tid = place_type(b_, sema_, *dst);
    require_value(tid, s->loc);
    const bool first_init = si && si->is_ctor_first_init;
    if (s->assign_op == token_kind::eq && needs_drop(tid) && !first_init) {
      // The new value is complete before the old one is dropped. A local that owns its value
      // drops it only if it is alive and owns the new one afterwards.
      local_id v = new_temp(tid, s->loc);
      coerce_into(s->expr2.get(), tid, place::local(v));
      std::optional<local_id> flag;
      const expr *t = s->expr1.get();
      if (t->kind == expr_kind::ident && info(t).resolved_symbol != "__implicit_this_field" && !info(t).is_static_var &&
          sema_.types[info(t).type_id].kind != sem_type_kind::ref_t) {
        flag = lookup_binding(t->text, s->loc).flag;
      }
      if (flag) {
        drop_flagged(*dst, flag, s->loc);
      } else {
        emit_drop(*dst, s->loc);
      }
      assign(*dst, use_of(operand::move_of(place::local(v))), s->loc);
      if (flag) assign(place::local(*flag), use_of(bool_const(true)), s->loc);
      return;
    }
    // The value is read in the same rvalue that writes the target: nothing runs in between.
    if (s->assign_op == token_kind::eq) {
      operand v = coerce(s->expr2.get(), tid);
      assign(*dst, use_of(std::move(v)), s->loc);
      if (first_init && !ctor_flags_.empty() && si->ctor_init_field_idx < ctor_flags_.size()) {
        assign(place::local(ctor_flags_[si->ctor_init_field_idx]), use_of(bool_const(true)), s->loc);
      }
      return;
    }
    auto op = map_compound(s->assign_op);
    if (!op) throw unsupported{"compound assignment", s->loc};
    operand v = coerce(s->expr2.get(), tid);
    rvalue rv = checked_arith(*op, operand::copy_of(*dst), std::move(v), tid, s->loc);
    assign(*dst, std::move(rv), s->loc);
  }

  void lower_expr_stmt(const stmt *s) { lower_effect(s->expr1.get()); }

  // `e` evaluated only for its effects.
  void lower_effect(const expr *e) {
    const auto &ei = info(e);
    if (e->kind == expr_kind::call && ei.is_assert) {
      lower_assert(e);
      return;
    }
    if (e->kind == expr_kind::tuple_lit && e->elems.empty()) return;
    const bool bare_place = e->kind == expr_kind::ident || e->kind == expr_kind::field || e->kind == expr_kind::index ||
                            e->kind == expr_kind::this_expr;
    if (bare_place && needs_drop(ei.type_id)) return; // not even evaluated
    if (ei.type_id == tid_unit_ && e->kind == expr_kind::call && !ei.is_scalar_cast) {
      local_id t = new_temp(tid_unit_, e->loc);
      lower_call(e, ei, place::local(t));
      return;
    }
    if (lower_place(e)) return; // a bare place: only its checks run
    require_value(ei.type_id, e->loc);
    if (constant_of(ei)) return;
    local_id t = new_temp(ei.type_id, e->loc);
    lower_into(e, place::local(t));
    if (needs_drop(ei.type_id)) emit_drop(place::local(t), e->loc); // a discarded value
  }

  void lower_return(const stmt *s) {
    if (!s->expr1) {
      if (!falls_off_ok()) throw unsupported{"return without value", s->loc};
      finish_return(false, s->loc);
      return;
    }
    coerce_into(s->expr1.get(), fn_.ret_type_id, place::local(return_local));
    finish_return(true, s->loc);
  }

  void lower_if(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (si && s->is_const_if && si->const_if_taken != 0) {
      if (si->const_if_taken == 1) lower_block(s->body);
      else lower_block(s->else_body);
      return;
    }
    operand c = full_condition(s->expr1.get());
    // `if v is T`: in the branches `v` names the payload of the alternative it holds there.
    std::optional<binding> then_bind;
    std::optional<binding> else_bind;
    if (si && !si->narrow_var.empty()) {
      const binding var = lookup_binding(si->narrow_var, s->loc);
      if (place_type(b_, sema_, var.p) != si->narrow_src_tid) throw unsupported{"narrowing a converted name", s->loc};
      if (sema_.types[si->narrow_then_tid].kind != sem_type_kind::unit) {
        then_bind = binding{var.name, downcast(var.p, si->narrow_then_alt), var.flag};
      }
      if (si->has_else_narrow && sema_.types[si->narrow_else_tid].kind != sem_type_kind::unit) {
        else_bind = binding{var.name, downcast(var.p, si->narrow_else_alt), var.flag};
      }
    }
    block_id then_bb = new_block();
    block_id else_bb = s->else_body.empty() ? no_block : new_block();
    block_id join = new_block();
    branch(std::move(c), then_bb, else_bb == no_block ? join : else_bb, s->loc);
    cur_ = then_bb;
    lower_block(s->body, then_bind);
    if (!terminated()) goto_block(join, s->loc);
    if (else_bb != no_block) {
      cur_ = else_bb;
      lower_block(s->else_body, else_bind);
      if (!terminated()) goto_block(join, s->loc);
    }
    cur_ = join;
  }

  void switch_to(operand discr, std::vector<switch_case> cases, block_id otherwise, source_loc loc) {
    terminator t;
    t.kind = terminator_kind::switch_int;
    t.discr = std::move(discr);
    t.cases = std::move(cases);
    t.otherwise = otherwise;
    t.loc = loc;
    terminate(std::move(t));
  }

  void lower_match(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (!si || si->match_arms.size() != s->match_arms.size()) throw unsupported{"match form", s->loc};
    const auto &arms = si->match_arms;
    block_id end = new_block();
    if (si->is_error_match) {
      // Errors are compared one by one with the slots of the named errors.
      operand ev = materialize(s->expr1.get());
      if (sema_.types[operand_type(b_, sema_, ev)].kind != sem_type_kind::error_t) throw unsupported{"error match", s->loc};
      int else_idx = -1;
      for (size_t i = 0; i < arms.size(); ++i) {
        if (arms[i].is_else) {
          else_idx = static_cast<int>(i);
          continue;
        }
        uint32_t et = operand_type(b_, sema_, ev);
        local_id slot = new_temp(et, s->loc);
        assign(place::local(slot), error_slot_rv(arms[i].error_sym, et, s->loc), s->loc);
        local_id c = new_temp(tid_bool_, s->loc);
        assign(place::local(c), binary_rv(binop::eq, ev, operand::copy_of(place::local(slot)), tid_bool_), s->loc);
        block_id hit = new_block();
        block_id next = new_block();
        branch(operand::copy_of(place::local(c)), hit, next, s->loc);
        cur_ = hit;
        lower_block(s->match_arms[i].body);
        if (!terminated()) goto_block(end, s->loc);
        cur_ = next;
      }
      if (else_idx >= 0) lower_block(s->match_arms[static_cast<size_t>(else_idx)].body);
      if (!terminated()) goto_block(end, s->loc);
      cur_ = end;
      return;
    }

    operand discr;
    std::optional<place> vp;
    std::optional<local_id> vflag;
    bool owns_temp = false;
    if (si->is_enum_match || si->is_int_match) {
      discr = coerce(s->expr1.get(), si->match_src_tid);
    } else {
      if (sema_.types[si->match_src_tid].kind != sem_type_kind::variant_t) throw unsupported{"match form", s->loc};
      if (!si->match_var.empty()) {
        const binding &b = lookup_binding(si->match_var, s->loc);
        vp = b.p;
        vflag = b.flag;
        if (place_type(b_, sema_, *vp) != si->match_src_tid) throw unsupported{"match on a converted name", s->loc};
      } else {
        if (info(s->expr1.get()).type_id != si->match_src_tid) throw unsupported{"match source conversion", s->loc};
        const bool drops = needs_drop(si->match_src_tid);
        if (drops && lower_place(s->expr1.get())) throw unsupported{"match on a place with a destructor", s->loc};
        vp = place_or_owned_temp(s->expr1.get());
        if (drops) {
          // The matched temporary lives to the end of the match.
          owns_temp = true;
          scopes_.emplace_back();
          own(*vp, s->loc);
        }
      }
      local_id d = new_temp(tid_u32_, s->loc);
      assign(place::local(d), discriminant_of(*vp), s->loc);
      discr = operand::copy_of(place::local(d));
    }

    std::vector<block_id> arm_bbs;
    std::vector<switch_case> cases;
    block_id otherwise = no_block;
    for (size_t i = 0; i < arms.size(); ++i) {
      arm_bbs.push_back(new_block());
      if (arms[i].is_else) {
        otherwise = arm_bbs.back();
      } else {
        cases.push_back({vp ? static_cast<int64_t>(arms[i].alt_index) : arms[i].enum_val, arm_bbs.back()});
      }
    }
    // Without `else` an integer match falls through; an enum or variant match is exhaustive.
    block_id unreach = no_block;
    if (otherwise == no_block) {
      if (si->is_int_match) {
        otherwise = end;
      } else {
        unreach = new_block();
        otherwise = unreach;
      }
    }
    switch_to(std::move(discr), std::move(cases), otherwise, s->loc);
    for (size_t i = 0; i < arms.size(); ++i) {
      cur_ = arm_bbs[i];
      std::optional<binding> bind;
      if (vp && !arms[i].is_else && !si->match_var.empty() && sema_.types[arms[i].arm_tid].kind != sem_type_kind::unit) {
        bind = binding{si->match_var, downcast(*vp, arms[i].alt_index), vflag};
        if (place_type(b_, sema_, bind->p) != arms[i].arm_tid) throw unsupported{"match arm type", s->loc};
      }
      lower_block(s->match_arms[i].body, bind);
      if (!terminated()) goto_block(end, s->loc);
    }
    if (unreach != no_block) {
      cur_ = unreach;
      terminate_kind(terminator_kind::unreachable, s->loc);
    }
    cur_ = end;
    if (owns_temp) {
      unwind(scopes_.size() - 1, std::nullopt, false, s->loc);
      scopes_.pop_back();
    }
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
    operand c = full_condition(s->expr1.get());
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
    if (s->is_const_for) {
      lower_for_const(s, *si); // `i` is a constant in each unrolled iteration
      return;
    }
    uint32_t tid = si->var_type_id;
    if (!is_scalar(tid)) throw unsupported{"range of " + sema_.types[tid].name, s->loc};
    local_id idx = new_temp(tid, s->loc);
    coerce_into(s->expr1.get(), tid, place::local(idx));
    local_id end = new_temp(tid, s->loc);
    coerce_into(s->expr2.get(), tid, place::local(end));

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
    scopes_.back().names.push_back({s->name, place::local(var), std::nullopt});
    assign(place::local(var), use_of(operand::copy_of(place::local(idx))), s->loc);
    loops_.push_back({step_bb, exit_bb, scopes_.size() - 1});
    lower_block(s->body);
    loops_.pop_back();
    if (!terminated()) {
      unwind(scopes_.size() - 1, std::nullopt, false, s->loc);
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

  void lower_for_each(const stmt *s) {
    const stmt_info *si = sinfo(s);
    if (!si) throw unsupported{"for each without semantic info", s->loc};
    if (s->is_const_for) {
      lower_for_const(s, *si);
    } else if (si->is_iter_for) {
      lower_for_iter(s, *si);
    } else {
      lower_for_index(s, *si);
    }
  }

  // `for x := array / view`: an index over the elements.
  // `x` is a bitwise copy of the element (not owned), or the element itself with `mut`.
  void lower_for_index(const stmt *s, const stmt_info &si) {
    const uint32_t et = si.iter_elem_tid;
    require_value(et, s->loc);
    const uint32_t st = strip_ref(si.iter_src_tid);
    const auto &stt = sema_.types[st];
    place src;
    operand len;
    if (stt.kind == sem_type_kind::view_t) {
      // The view is read once.
      local_id v = new_temp(st, s->loc);
      coerce_into(s->expr1.get(), st, place::local(v));
      src = place::local(v);
      place lp = src;
      push_field(lp, 1, tid_usize_, s->loc);
      len = operand::copy_of(std::move(lp));
    } else if (stt.kind == sem_type_kind::array_t) {
      auto p = lower_place(s->expr1.get());
      if (p) {
        deref_all(*p);
      } else {
        p = hold_temp(s->expr1.get(), st);
      }
      if (place_type(b_, sema_, *p) != st) throw unsupported{"for source conversion", s->loc};
      src = *p;
      len = int_const(tid_usize_, static_cast<int64_t>(stt.array_len));
    } else {
      throw unsupported{"for over " + stt.name, s->loc};
    }
    if (stt.elem_type_id != et) throw unsupported{"for element type", s->loc};

    local_id idx = new_temp(tid_usize_, s->loc);
    assign(place::local(idx), use_rv(int_const(tid_usize_, 0)), s->loc);
    block_id cond_bb = new_block();
    block_id body_bb = new_block();
    block_id step_bb = new_block();
    block_id exit_bb = new_block();
    // The container is borrowed for the whole loop (its elements are read by index).
    const bool pinned = stt.kind == sem_type_kind::array_t;
    if (pinned) push_pin(src, idx, true, s->loc);
    goto_block(cond_bb, s->loc);
    cur_ = cond_bb;
    operand c = bool_temp(binary_rv(binop::lt, operand::copy_of(place::local(idx)), len, tid_bool_), s->loc);
    branch(std::move(c), body_bb, exit_bb, s->loc);

    cur_ = body_bb;
    scopes_.emplace_back();
    place elem = src;
    projection_elem pe;
    pe.kind = proj_kind::index;
    pe.a = idx;
    pe.type_id = et;
    elem.proj.push_back(pe);
    if (s->is_mut) {
      scopes_.back().names.push_back({s->name, elem, std::nullopt});
    } else {
      local_id var = new_local(et, local_kind::user, s->name, false, s->loc);
      storage(statement_kind::storage_live, var, s->loc);
      scopes_.back().storage.push_back(var);
      assign(place::local(var), use_of(operand::copy_of(elem)), s->loc);
      scopes_.back().names.push_back({s->name, place::local(var), std::nullopt});
    }
    loops_.push_back({step_bb, exit_bb, scopes_.size() - 1});
    lower_block(s->body);
    loops_.pop_back();
    if (!terminated()) {
      unwind(scopes_.size() - 1, std::nullopt, false, s->loc);
      goto_block(step_bb, s->loc);
    }
    scopes_.pop_back();

    cur_ = step_bb;
    if (pinned) push_pin(src, idx, false, s->loc);
    assign(place::local(idx), binary_rv(binop::add, operand::copy_of(place::local(idx)), int_const(tid_usize_, 1), tid_usize_),
           s->loc);
    goto_block(cond_bb, s->loc);
    cur_ = exit_bb;
  }

  void push_pin(const place &p, local_id idx, bool start, source_loc loc) {
    statement st;
    st.kind = statement_kind::pin;
    st.dst = p;
    st.local = idx;
    st.flag = start;
    st.loc = loc;
    push(std::move(st));
  }

  // `for x := c` by the iterator protocol: `it := c.iter()`, then `c.next(it)` until it gives
  // something other than an element. The source temporary and the iterator are owned by the
  // loop's scope, each element by its iteration.
  void lower_for_iter(const stmt *s, const stmt_info &si) {
    auto init_it = mod_.fns.find(si.iter_init_sym);
    auto next_it = mod_.fns.find(si.iter_next_sym);
    if (init_it == mod_.fns.end() || next_it == mod_.fns.end()) throw unsupported{"iterator functions", s->loc};
    const sem_fn &init_fn = sema_.functions[init_it->second];
    const sem_fn &next_fn = sema_.functions[next_it->second];
    for (const sem_fn *f : {&init_fn, &next_fn}) {
      if (f->params.empty() || !param_passed_by_ptr(f->params[0], *f)) {
        throw unsupported{"iterator passing", s->loc};
      }
    }
    if (init_fn.params.size() != 1 || next_fn.params.size() != 1 || init_fn.ret_type_id != si.iter_state_tid ||
        next_fn.params[0].type_id != si.iter_state_tid || next_fn.ret_type_id != si.iter_res_tid) {
      throw unsupported{"iterator signature", s->loc};
    }
    require_value(si.iter_state_tid, s->loc);
    require_value(si.iter_res_tid, s->loc);
    scopes_.emplace_back(); // the loop: source temporary and iterator
    const size_t iter_depth = scopes_.size() - 1;
    auto src = lower_place(s->expr1.get());
    if (src) {
      deref_all(*src);
    } else {
      const uint32_t st = info(s->expr1.get()).type_id;
      require_value(st, s->loc);
      local_id t = new_temp(st, s->loc);
      lower_into(s->expr1.get(), place::local(t));
      src = place::local(t);
      own(*src, s->loc);
    }
    if (place_type(b_, sema_, *src) != init_fn.params[0].type_id) throw unsupported{"iterator source type", s->loc};
    local_id it = new_temp(si.iter_state_tid, s->loc);
    emit_call(init_it->second, {operand::copy_of(*src)}, place::local(it), s->loc);
    own(place::local(it), s->loc);

    block_id hdr_bb = new_block();
    block_id body_bb = new_block();
    block_id exit_bb = new_block();
    goto_block(hdr_bb, s->loc);
    cur_ = hdr_bb;
    local_id res = new_temp(si.iter_res_tid, s->loc);
    emit_call(next_it->second, {operand::copy_of(place::local(it))}, place::local(res), s->loc);
    branch(holds(place::local(res), si.iter_elem_alt, s->loc), body_bb, exit_bb, s->loc);

    cur_ = body_bb;
    scopes_.emplace_back();
    local_id var = new_local(si.iter_elem_tid, local_kind::user, s->name, s->is_mut, s->loc);
    storage(statement_kind::storage_live, var, s->loc);
    scopes_.back().storage.push_back(var);
    assign(place::local(var), use_of(operand::move_of(downcast(place::local(res), si.iter_elem_alt))), s->loc);
    std::optional<local_id> flag = own(place::local(var), s->loc);
    scopes_.back().names.push_back({s->name, place::local(var), flag});
    loops_.push_back({hdr_bb, exit_bb, scopes_.size() - 1});
    lower_block(s->body);
    loops_.pop_back();
    if (!terminated()) {
      unwind(scopes_.size() - 1, std::nullopt, false, s->loc);
      goto_block(hdr_bb, s->loc);
    }
    scopes_.pop_back();

    cur_ = exit_bb;
    unwind(iter_depth, std::nullopt, false, s->loc);
    scopes_.pop_back();
  }

  // `const for x := tuple` is unrolled: each iteration has its own semantic tables.
  void lower_for_const(const stmt *s, const stmt_info &si) {
    std::optional<place> tup;
    if (!si.is_const_for_type_tuple) {
      const uint32_t tt = si.iter_src_tid;
      if (s->is_mut) {
        tup = lower_place(s->expr1.get());
        if (!tup) throw unsupported{"const for mut over a temporary", s->loc};
        deref_all(*tup);
      } else {
        // The tuple is read once (with user `copy`); its elements are bitwise copies.
        require_value(tt, s->loc);
        tup = hold_temp(s->expr1.get(), tt);
      }
      if (place_type(b_, sema_, *tup) != tt || sema_.types[tt].kind != sem_type_kind::tuple_t) {
        throw unsupported{"const for source", s->loc};
      }
    }
    const auto *saved_e = einfo_;
    const auto *saved_s = sinfo_;
    for (const auto &it : si.const_for_iters) {
      if (terminated()) break;
      auto eit = sema_.fn_expr_info.find(it.sub_key);
      auto sit = sema_.fn_stmt_info.find(it.sub_key);
      einfo_ = eit != sema_.fn_expr_info.end() ? &eit->second : nullptr;
      sinfo_ = sit != sema_.fn_stmt_info.end() ? &sit->second : nullptr;
      scopes_.emplace_back();
      if (!it.is_type_iter) {
        if (!tup) throw unsupported{"const for element", s->loc};
        place f = *tup;
        push_field(f, it.field_idx, it.elem_tid, s->loc);
        if (s->is_mut) {
          scopes_.back().names.push_back({s->name, f, std::nullopt});
        } else {
          local_id var = new_local(it.elem_tid, local_kind::user, s->name, false, s->loc);
          storage(statement_kind::storage_live, var, s->loc);
          scopes_.back().storage.push_back(var);
          assign(place::local(var), use_of(operand::copy_of(f)), s->loc);
          scopes_.back().names.push_back({s->name, place::local(var), std::nullopt});
        }
      }
      for (const auto &bs : s->body) {
        if (terminated()) break;
        lower_stmt(bs.get());
      }
      if (!terminated()) unwind(scopes_.size() - 1, std::nullopt, false, s->loc);
      scopes_.pop_back();
    }
    einfo_ = saved_e;
    sinfo_ = saved_s;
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
      operand c = full_condition(s->expr1.get());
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
    unwind(scopes_.size() - 1, std::nullopt, false, s->loc);
    scopes_.pop_back();
  }

  void lower_break_continue(const stmt *s) {
    if (loops_.empty()) throw unsupported{"break/continue outside loop", s->loc};
    const auto &lf = loops_.back();
    unwind(lf.scope_depth, std::nullopt, false, s->loc);
    goto_block(s->kind == stmt_kind::break_stmt ? lf.brk : lf.cont, s->loc);
  }
};

module_ctx build_module_ctx(const sema_result &sema) {
  module_ctx m;
  for (uint32_t i = 0; i < sema.functions.size(); ++i) m.fns.emplace(sema.functions[i].elf_symbol, i);
  for (uint32_t i = 0; i < sema.static_vars.size(); ++i) m.statics.emplace(sema.static_vars[i].global_sym, i);
  for (uint32_t i = 0; i < sema.module_consts.size(); ++i) m.consts.emplace(sema.module_consts[i].global_sym, i);
  for (uint32_t i = 0; i < sema.errors.size(); ++i) m.errors.emplace(sema.errors[i].slot_symbol, i);
  return m;
}

bool lower_one(const sema_result &sema, const module_ctx &mod, uint32_t fn_index, body &out, std::string &reason,
               source_loc &loc) {
  try {
    builder bld(sema, mod, fn_index, out);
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
  return f.body && !f.is_extern && !f.is_fn_thunk && !f.is_lib_import && !f.is_forward_decl && !f.is_const_fn;
}

} // namespace

bool lower_function(const sema_result &sema, uint32_t fn_index, body &out, std::string &reason, source_loc &loc) {
  module_ctx mod = build_module_ctx(sema);
  return lower_one(sema, mod, fn_index, out, reason, loc);
}

module lower_module(const sema_result &sema) {
  module m;
  module_ctx mod = build_module_ctx(sema);
  for (uint32_t i = 0; i < sema.functions.size(); ++i) {
    if (!has_mir_body(sema.functions[i])) continue;
    body b;
    std::string reason;
    source_loc loc{};
    if (lower_one(sema, mod, i, b, reason, loc)) {
      m.bodies.push_back(std::move(b));
    } else {
      m.skipped.push_back({i, reason, loc});
    }
  }
  return m;
}

} // namespace ta_comp::mir
