// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// MIR utilities: place / operand typing, structural validation, unreachable-block removal and
// the textual form used by `ta compile --emit-mir` and golden tests.

#include "mir.hpp"

#include "ta/format_v0.h"

#include <charconv>
#include <sstream>
#include <string_view>

namespace ta_comp::mir {

namespace {

std::string fn_label(const sema_result &sema, uint32_t fn_index) {
  const auto &f = sema.functions[fn_index];
  if (f.is_test) return "test \"" + f.test_title + "\"";
  return f.source_name;
}

const char *binop_name(binop op) {
  switch (op) {
    case binop::add: return "add";
    case binop::sub: return "sub";
    case binop::mul: return "mul";
    case binop::div: return "div";
    case binop::rem: return "rem";
    case binop::band: return "and";
    case binop::bor: return "or";
    case binop::bxor: return "xor";
    case binop::shl: return "shl";
    case binop::shr: return "shr";
    case binop::eq: return "eq";
    case binop::ne: return "ne";
    case binop::lt: return "lt";
    case binop::le: return "le";
    case binop::gt: return "gt";
    case binop::ge: return "ge";
    case binop::div_ok: return "div_ok";
    case binop::shift_ok: return "shift_ok";
  }
  return "?";
}

const char *unop_name(unop op) {
  switch (op) {
    case unop::neg: return "neg";
    case unop::lnot: return "not";
    case unop::bitnot: return "bitnot";
  }
  return "?";
}

const char *cast_name(cast_kind k) {
  switch (k) {
    case cast_kind::int_to_int: return "int_to_int";
    case cast_kind::int_to_float: return "int_to_float";
    case cast_kind::float_to_int: return "float_to_int";
    case cast_kind::float_to_float: return "float_to_float";
    case cast_kind::bool_to_int: return "bool_to_int";
    case cast_kind::int_to_bool: return "int_to_bool";
    case cast_kind::enum_to_int: return "enum_to_int";
    case cast_kind::int_to_enum: return "int_to_enum";
    case cast_kind::ptr_to_int: return "ptr_to_int";
    case cast_kind::int_to_ptr: return "int_to_ptr";
  }
  return "?";
}

const char *trap_name(trap_kind k) {
  switch (k) {
    case trap_kind::arith_div: return "arith_div";
    case trap_kind::arith_shift: return "arith_shift";
    case trap_kind::bounds: return "bounds";
    case trap_kind::missing_return: return "missing_return";
    case trap_kind::bad_enum: return "bad_enum";
    case trap_kind::assert_failed: return "assert_failed";
    case trap_kind::slice: return "slice";
    case trap_kind::bad_view: return "bad_view";
  }
  return "?";
}

bool is_comparison(binop op) {
  return op == binop::eq || op == binop::ne || op == binop::lt || op == binop::le || op == binop::gt ||
         op == binop::ge || op == binop::div_ok || op == binop::shift_ok;
}

uint32_t find_kind(const sema_result &sema, sem_type_kind k) {
  for (uint32_t i = 0; i < sema.types.size(); ++i) {
    if (sema.types[i].kind == k) return i;
  }
  return UINT32_MAX;
}

bool is_switchable(sem_type_kind k) {
  return is_int_type(k) || is_char_type(k) || k == sem_type_kind::bool_t || k == sem_type_kind::enum_t ||
         k == sem_type_kind::error_t || k == sem_type_kind::flags_t;
}

} // namespace

uint32_t place_type(const body &b, const sema_result &sema, const place &p) {
  uint32_t t = UINT32_MAX;
  switch (p.base) {
    case base_kind::local:
      if (p.index < b.locals.size()) t = b.locals[p.index].type_id;
      break;
    case base_kind::static_var:
      if (p.index < sema.static_vars.size()) t = sema.static_vars[p.index].type_id;
      break;
    case base_kind::module_const:
      if (p.index < sema.module_consts.size()) t = sema.module_consts[p.index].type_id;
      break;
    case base_kind::global_functor:
      if (p.index < sema.global_functors.size()) t = sema.global_functors[p.index].class_tid;
      break;
  }
  if (!p.proj.empty()) t = p.proj.back().type_id;
  return t;
}

uint32_t operand_type(const body &b, const sema_result &sema, const operand &o) {
  if (o.kind == operand_kind::constant) return o.c.type_id;
  return place_type(b, sema, o.p);
}

// ---------------------------------------------------------------------------
// Validation

namespace {

class validator {
public:
  validator(const sema_result &sema, const body &b) : sema_(sema), b_(b) {}

  bool run(std::string &err) {
    if (b_.locals.empty()) return fail(err, "body has no return slot");
    if (b_.blocks.empty()) return fail(err, "body has no blocks");
    if (b_.arg_count + 1 > b_.locals.size()) return fail(err, "arg_count exceeds locals");
    tid_bool_ = find_kind(sema_, sem_type_kind::bool_t);
    for (size_t bi = 0; bi < b_.blocks.size(); ++bi) {
      cur_ = bi;
      const auto &bb = b_.blocks[bi];
      for (const auto &st : bb.stmts) {
        if (!check_statement(st, err)) return false;
      }
      if (!check_terminator(bb.term, err)) return false;
    }
    return true;
  }

private:
  const sema_result &sema_;
  const body &b_;
  size_t cur_ = 0;
  uint32_t tid_bool_ = UINT32_MAX;

  bool fail(std::string &err, const std::string &msg) {
    err = "bb" + std::to_string(cur_) + ": " + msg;
    return false;
  }

  std::string tname(uint32_t t) const {
    return t < sema_.types.size() ? sema_.types[t].name : "<invalid type>";
  }

  bool check_place(const place &p, std::string &err) {
    if (p.base == base_kind::local && p.index >= b_.locals.size()) {
      return fail(err, "place refers to unknown local _" + std::to_string(p.index));
    }
    uint32_t cur = place_type(b_, sema_, place{p.base, p.index, {}});
    for (const auto &pe : p.proj) {
      if (pe.type_id >= sema_.types.size()) return fail(err, "projection with invalid type");
      if (pe.kind == proj_kind::deref) {
        const auto &rt = sema_.types[cur];
        const bool through = rt.kind == sem_type_kind::ref_t || rt.kind == sem_type_kind::unique_t ||
                             rt.kind == sem_type_kind::shared_t;
        if (!through || rt.elem_type_id != pe.type_id) return fail(err, "deref of " + tname(cur) + " to " + tname(pe.type_id));
      }
      if (pe.kind == proj_kind::dyn_field) {
        const auto &rt = sema_.types[cur];
        if (rt.kind != sem_type_kind::runtime_iface_t || rt.runtime_iface_idx != pe.a || pe.a >= sema_.ifaces.size() ||
            pe.c >= sema_.ifaces[pe.a].fields.size() || sema_.ifaces[pe.a].fields[pe.c].type_id != pe.type_id) {
          return fail(err, "dyn_field of " + tname(cur));
        }
      }
      if (pe.kind == proj_kind::view_data && sema_.types[cur].kind != sem_type_kind::view_t) {
        return fail(err, "view_data of " + tname(cur));
      }
      if (pe.kind == proj_kind::union_field) {
        const auto &ut = sema_.types[cur];
        if (ut.kind != sem_type_kind::union_t || pe.a >= ut.fields.size() || ut.fields[pe.a].type_id != pe.type_id) {
          return fail(err, "union_field of " + tname(cur));
        }
      }
      if (pe.kind == proj_kind::upcast) {
        uint32_t c = cur < sema_.types.size() && sema_.types[cur].kind == sem_type_kind::class_t ? sema_.types[cur].base_class_tid
                                                                                                 : UINT32_MAX;
        while (c != UINT32_MAX && c != pe.type_id) c = sema_.types[c].base_class_tid;
        if (c == UINT32_MAX) return fail(err, "upcast of " + tname(cur) + " to " + tname(pe.type_id));
      }
      if (pe.kind == proj_kind::downcast) {
        const auto &vt = sema_.types[cur];
        if (vt.kind != sem_type_kind::variant_t || pe.a >= vt.variant_alts.size() || vt.variant_alts[pe.a] != pe.type_id) {
          return fail(err, "downcast of " + tname(cur) + " to " + tname(pe.type_id));
        }
      }
      cur = pe.type_id;
      if (pe.kind == proj_kind::index && pe.a >= b_.locals.size()) {
        return fail(err, "index projection refers to unknown local");
      }
    }
    if (place_type(b_, sema_, p) == UINT32_MAX) return fail(err, "place has no type");
    return true;
  }

  bool check_operand(const operand &o, std::string &err) {
    if (o.kind == operand_kind::constant) {
      if (o.c.type_id >= sema_.types.size()) return fail(err, "constant with invalid type");
      return true;
    }
    return check_place(o.p, err);
  }

  bool check_rvalue(const rvalue &rv, uint32_t dst_t, std::string &err) {
    for (const auto &o : rv.ops) {
      if (!check_operand(o, err)) return false;
    }
    if (rv.type_id != dst_t) {
      return fail(err, "rvalue of type " + tname(rv.type_id) + " assigned to place of type " + tname(dst_t));
    }
    switch (rv.kind) {
      case rvalue_kind::use: {
        if (rv.ops.size() != 1) return fail(err, "use needs one operand");
        uint32_t ot = operand_type(b_, sema_, rv.ops[0]);
        if (ot != rv.type_id) return fail(err, "use of " + tname(ot) + " as " + tname(rv.type_id));
        return true;
      }
      case rvalue_kind::binary: {
        if (rv.ops.size() != 2) return fail(err, "binary needs two operands");
        uint32_t lt = operand_type(b_, sema_, rv.ops[0]);
        uint32_t rt = operand_type(b_, sema_, rv.ops[1]);
        if (lt != rt) {
          return fail(err, std::string(binop_name(rv.bop)) + " operands differ: " + tname(lt) + " vs " + tname(rt));
        }
        uint32_t want = is_comparison(rv.bop) ? tid_bool_ : lt;
        if (rv.type_id != want) return fail(err, std::string(binop_name(rv.bop)) + " has wrong result type");
        return true;
      }
      case rvalue_kind::unary: {
        if (rv.ops.size() != 1) return fail(err, "unary needs one operand");
        uint32_t ot = operand_type(b_, sema_, rv.ops[0]);
        if (ot != rv.type_id) return fail(err, std::string(unop_name(rv.uop)) + " has wrong result type");
        return true;
      }
      case rvalue_kind::cast:
        if (rv.ops.size() != 1) return fail(err, "cast needs one operand");
        return true;
      case rvalue_kind::make_runtime: {
        const auto &rt = sema_.types[rv.type_id];
        if (rt.kind != sem_type_kind::runtime_iface_t || rt.runtime_iface_idx != rv.aux2) return fail(err, "make_runtime type");
        if (rv.ops.size() != 1) return fail(err, "make_runtime needs one operand");
        const uint32_t ot = operand_type(b_, sema_, rv.ops[0]);
        const auto &st = sema_.types[ot];
        const bool borrow = rt.runtime_own == TA_OWN_BORROW || rt.runtime_own == TA_OWN_MUT_BORROW;
        if (st.kind == sem_type_kind::class_t) {
          if (!borrow || rv.ops[0].kind == operand_kind::constant || rv.aux != ot) {
            return fail(err, "make_runtime of a class needs its place");
          }
        } else if (st.kind == sem_type_kind::runtime_iface_t) {
          if (rv.aux != UINT32_MAX || !(borrow || st.runtime_own == rt.runtime_own)) return fail(err, "make_runtime of " + tname(ot));
        } else if (st.kind == sem_type_kind::ref_t || st.kind == sem_type_kind::unique_t || st.kind == sem_type_kind::shared_t) {
          if (rv.aux != st.elem_type_id) return fail(err, "make_runtime witness class");
          if (!borrow && !((st.kind == sem_type_kind::unique_t && rt.runtime_own == TA_OWN_UNIQUE) ||
                           (st.kind == sem_type_kind::shared_t && rt.runtime_own == TA_OWN_SHARED))) {
            return fail(err, "make_runtime of " + tname(ot) + " as " + tname(rv.type_id));
          }
        } else {
          return fail(err, "make_runtime of " + tname(ot));
        }
        return true;
      }
      case rvalue_kind::intrinsic: {
        const auto id = static_cast<intrinsic_id>(rv.aux);
        if (id == intrinsic_id::make_unique || id == intrinsic_id::make_shared || id == intrinsic_id::swap ||
            id == intrinsic_id::syscall) {
          return fail(err, "intrinsic " + std::to_string(rv.aux) + " is not an rvalue");
        }
        if (id != intrinsic_id::shared_clone && id != intrinsic_id::strong_count) return check_view_intrinsic(id, rv, err);
        if (rv.ops.size() != 1) return fail(err, std::string(intrinsic_name(id)) + " needs one operand");
        const uint32_t ot = operand_type(b_, sema_, rv.ops[0]);
        const auto &st = sema_.types[ot];
        if (st.kind != sem_type_kind::shared_t &&
            !(st.kind == sem_type_kind::runtime_iface_t && st.runtime_own == TA_OWN_SHARED)) {
          return fail(err, std::string(intrinsic_name(id)) + " of " + tname(ot));
        }
        if (id == intrinsic_id::shared_clone && rv.type_id != ot) return fail(err, "shared_clone has wrong result type");
        if (id == intrinsic_id::strong_count && sema_.types[rv.type_id].kind != sem_type_kind::u64) {
          return fail(err, "strong_count has wrong result type");
        }
        return true;
      }
      case rvalue_kind::aggregate: {
        const auto &t = sema_.types[rv.type_id];
        if (t.kind == sem_type_kind::tuple_t || t.kind == sem_type_kind::class_t) {
          if (rv.ops.size() != t.fields.size()) return fail(err, "aggregate " + t.name + ": field count");
          if ((rv.ak == aggregate_kind::lambda) != (t.kind == sem_type_kind::class_t && t.is_lambda_class)) {
            return fail(err, "aggregate " + t.name + ": lambda kind");
          }
          for (size_t i = 0; i < rv.ops.size(); ++i) {
            if (t.kind == sem_type_kind::class_t && t.fields[i].is_ref_capture && rv.ops[i].kind == operand_kind::constant) {
              return fail(err, "aggregate " + t.name + ": reference capture " + std::to_string(i) + " needs a place");
            }
          }
          for (size_t i = 0; i < rv.ops.size(); ++i) {
            if (operand_type(b_, sema_, rv.ops[i]) != t.fields[i].type_id) {
              return fail(err, "aggregate " + t.name + ": field " + std::to_string(i) + " type");
            }
          }
        } else if (t.kind == sem_type_kind::variant_t) {
          if (rv.ak != aggregate_kind::variant || rv.aux >= t.variant_alts.size()) {
            return fail(err, "aggregate " + t.name + ": alternative");
          }
          uint32_t at = t.variant_alts[rv.aux];
          const bool unit = sema_.types[at].kind == sem_type_kind::unit;
          if (rv.ops.size() != (unit ? 0u : 1u) || (!unit && operand_type(b_, sema_, rv.ops[0]) != at)) {
            return fail(err, "aggregate " + t.name + ": payload of " + tname(at));
          }
        } else if (t.kind == sem_type_kind::array_t) {
          if (rv.ops.size() != t.array_len) return fail(err, "aggregate " + t.name + ": element count");
          for (const auto &o : rv.ops) {
            if (operand_type(b_, sema_, o) != t.elem_type_id) return fail(err, "aggregate " + t.name + ": element type");
          }
        }
        return true;
      }
      case rvalue_kind::ref: {
        if (!check_place(rv.p, err)) return false;
        const auto &rt = sema_.types[rv.type_id];
        if (rt.kind != sem_type_kind::ref_t || rt.elem_type_id != place_type(b_, sema_, rv.p)) {
          return fail(err, "ref of " + tname(place_type(b_, sema_, rv.p)) + " as " + tname(rv.type_id));
        }
        if (rv.bk == borrow_kind::mut && !rt.is_mut_ref) return fail(err, "mutable borrow typed as shared");
        return true;
      }
      case rvalue_kind::discriminant: {
        if (!check_place(rv.p, err)) return false;
        uint32_t vt = place_type(b_, sema_, rv.p);
        if (sema_.types[vt].kind != sem_type_kind::variant_t) return fail(err, "discriminant of " + tname(vt));
        if (sema_.types[rv.type_id].kind != sem_type_kind::u32) return fail(err, "discriminant typed as " + tname(rv.type_id));
        return true;
      }
      case rvalue_kind::error_slot:
        if (rv.aux >= sema_.errors.size()) return fail(err, "unknown error slot");
        if (sema_.types[rv.type_id].kind != sem_type_kind::error_t) return fail(err, "error slot typed as " + tname(rv.type_id));
        return true;
      case rvalue_kind::make_view:
      case rvalue_kind::len:
        return check_place(rv.p, err);
      default:
        return true;
    }
  }

  bool is_kind(uint32_t tid, sem_type_kind k) const { return tid < sema_.types.size() && sema_.types[tid].kind == k; }

  // The view and error intrinsics: operand count and kinds, result type.
  bool check_view_intrinsic(intrinsic_id id, const rvalue &rv, std::string &err) {
    const std::string n = intrinsic_name(id);
    std::vector<uint32_t> ot;
    for (const auto &o : rv.ops) ot.push_back(operand_type(b_, sema_, o));
    auto arity = [&](size_t k) { return rv.ops.size() == k || fail(err, n + " needs " + std::to_string(k) + " operands"); };
    const bool bool_res = is_kind(rv.type_id, sem_type_kind::bool_t);
    const bool view_res = is_kind(rv.type_id, sem_type_kind::view_t);
    switch (id) {
      case intrinsic_id::view_ro:
        if (!arity(1)) return false;
        if (!is_kind(ot[0], sem_type_kind::view_t) || !view_res ||
            sema_.types[ot[0]].elem_type_id != sema_.types[rv.type_id].elem_type_id) {
          return fail(err, "view_ro of " + tname(ot[0]) + " as " + tname(rv.type_id));
        }
        return true;
      case intrinsic_id::str_eq:
        if (!arity(2)) return false;
        if (!is_kind(ot[0], sem_type_kind::view_t) || !is_kind(ot[1], sem_type_kind::view_t) || !bool_res) {
          return fail(err, "str_eq operands");
        }
        return true;
      case intrinsic_id::view_sub:
        if (!arity(3)) return false;
        if (!is_kind(ot[0], sem_type_kind::view_t) || rv.type_id != ot[0] || !is_kind(ot[1], sem_type_kind::usize) ||
            !is_kind(ot[2], sem_type_kind::usize)) {
          return fail(err, "view_sub operands");
        }
        return true;
      case intrinsic_id::raw_view:
      case intrinsic_id::raw_view_ok:
        if (!arity(2)) return false;
        if (!is_kind(ot[0], sem_type_kind::pointer) || !is_kind(ot[1], sem_type_kind::usize) ||
            !(id == intrinsic_id::raw_view ? view_res : bool_res)) {
          return fail(err, n + " operands");
        }
        return true;
      case intrinsic_id::place_ok:
        if (!arity(1)) return false;
        if (!is_kind(ot[0], sem_type_kind::view_t) || !bool_res || rv.aux2 >= sema_.types.size()) return fail(err, n + " operands");
        return true;
      case intrinsic_id::view_as:
      case intrinsic_id::view_as_ok:
        if (!arity(1)) return false;
        if (!is_kind(ot[0], sem_type_kind::view_t) || !(id == intrinsic_id::view_as ? view_res : bool_res)) {
          return fail(err, n + " operands");
        }
        return true;
      case intrinsic_id::error_str:
      case intrinsic_id::error_module:
      case intrinsic_id::error_owner:
        if (!arity(1)) return false;
        if (!view_res) return fail(err, n + " result type");
        return true;
      default:
        return fail(err, "intrinsic " + n + " is not an rvalue");
    }
  }

  bool check_statement(const statement &st, std::string &err) {
    switch (st.kind) {
      case statement_kind::assign: {
        if (!check_place(st.dst, err)) return false;
        return check_rvalue(st.rv, place_type(b_, sema_, st.dst), err);
      }
      case statement_kind::storage_live:
      case statement_kind::storage_dead:
      case statement_kind::set_drop_flag:
        if (st.local >= b_.locals.size()) return fail(err, "storage statement on unknown local");
        if (st.local <= b_.arg_count && st.kind != statement_kind::set_drop_flag) {
          return fail(err, "storage statement on return slot or argument");
        }
        return true;
      case statement_kind::nop:
        return true;
      case statement_kind::fake_read:
        return check_place(st.dst, err);
      case statement_kind::pin:
        if (st.flag && st.local >= b_.locals.size()) return fail(err, "pin: index local");
        return check_place(st.dst, err);
    }
    return true;
  }

  bool check_target(block_id t, std::string &err) {
    if (t >= b_.blocks.size()) return fail(err, "jump to unknown block");
    return true;
  }

  bool check_terminator(const terminator &t, std::string &err) {
    switch (t.kind) {
      case terminator_kind::none:
        return fail(err, "block has no terminator");
      case terminator_kind::goto_:
        return check_target(t.target, err);
      case terminator_kind::switch_int: {
        if (!check_operand(t.discr, err)) return false;
        uint32_t dt = operand_type(b_, sema_, t.discr);
        if (dt >= sema_.types.size() || !is_switchable(sema_.types[dt].kind)) {
          return fail(err, "switch_int on non-integer type " + tname(dt));
        }
        for (size_t i = 0; i < t.cases.size(); ++i) {
          if (!check_target(t.cases[i].target, err)) return false;
          for (size_t j = i + 1; j < t.cases.size(); ++j) {
            if (t.cases[i].value == t.cases[j].value) return fail(err, "switch_int with duplicate value");
          }
        }
        return check_target(t.otherwise, err);
      }
      case terminator_kind::call: {
        for (const auto &a : t.args) {
          if (!check_operand(a, err)) return false;
        }
        if (!check_place(t.dest, err)) return false;
        if (t.ck == callee_kind::virtual_) {
          if (!check_operand(t.callee, err)) return false;
          const auto &rt = sema_.types[operand_type(b_, sema_, t.callee)];
          if (rt.kind != sem_type_kind::runtime_iface_t || rt.runtime_iface_idx != t.iface || t.iface >= sema_.ifaces.size() ||
              t.method >= sema_.ifaces[t.iface].methods.size()) {
            return fail(err, "virtual call receiver");
          }
          const auto &m = sema_.ifaces[t.iface].methods[t.method];
          if (m.param_types.size() != t.args.size()) return fail(err, "virtual call of " + m.name + ": argument count");
          for (size_t i = 0; i < t.args.size(); ++i) {
            if (operand_type(b_, sema_, t.args[i]) != m.param_types[i]) {
              return fail(err, "virtual call of " + m.name + ": argument " + std::to_string(i) + " type");
            }
          }
          if (place_type(b_, sema_, t.dest) != m.ret_type) return fail(err, "virtual call of " + m.name + ": destination type");
        }
        if (t.ck == callee_kind::fn_ptr) {
          if (!check_operand(t.callee, err)) return false;
          const uint32_t ft = operand_type(b_, sema_, t.callee);
          if (ft >= sema_.types.size() || sema_.types[ft].kind != sem_type_kind::fn_ptr_t) return fail(err, "fn_ptr call of " + tname(ft));
          const auto &fpt = sema_.types[ft];
          if (fpt.fn_ptr_params.size() != t.args.size()) {
            return fail(err, "fn_ptr call: argument count");
          }
          for (size_t i = 0; i < t.args.size(); ++i) {
            if (operand_type(b_, sema_, t.args[i]) != fpt.fn_ptr_params[i]) {
              return fail(err, "fn_ptr call: argument " + std::to_string(i) + " type");
            }
          }
          if (place_type(b_, sema_, t.dest) != fpt.fn_ptr_ret) return fail(err, "fn_ptr call: destination type");
        }
        if (t.ck == callee_kind::intrinsic) {
          const auto id = static_cast<intrinsic_id>(t.fn);
          if (id == intrinsic_id::swap) {
            if (t.type_args.size() != 1 || t.type_args[0] >= sema_.types.size() || t.args.size() != 2) {
              return fail(err, "swap: arguments");
            }
            for (const auto &a : t.args) {
              if (a.kind != operand_kind::copy || place_type(b_, sema_, a.p) != t.type_args[0]) {
                return fail(err, "swap: an argument is not a place of " + tname(t.type_args[0]));
              }
            }
            if (sema_.types[place_type(b_, sema_, t.dest)].kind != sem_type_kind::unit) return fail(err, "swap: destination");
            return true;
          }
          if (id == intrinsic_id::syscall) {
            if (t.args.empty() || t.args.size() > 7) return fail(err, "syscall: argument count");
            for (const auto &a : t.args) {
              const auto k = sema_.types[operand_type(b_, sema_, a)].kind;
              if (!(is_int_type(k) && k != sem_type_kind::i128 && k != sem_type_kind::u128) && k != sem_type_kind::pointer) {
                return fail(err, "syscall: argument type");
              }
            }
            if (sema_.types[place_type(b_, sema_, t.dest)].kind != sem_type_kind::i64) return fail(err, "syscall: destination");
            return true;
          }
          if (id != intrinsic_id::make_unique && id != intrinsic_id::make_shared) {
            return fail(err, "intrinsic " + std::to_string(t.fn) + " is not a call");
          }
          if ((t.type_args.size() != 2 && t.type_args.size() != 3) || t.type_args[0] >= sema_.types.size()) {
            return fail(err, std::string(intrinsic_name(id)) + ": type arguments");
          }
          const uint32_t et = t.type_args[0];
          const bool unit = sema_.types[et].kind == sem_type_kind::unit;
          const bool with = t.type_args[1] != 0;
          if (t.type_args.size() == 3) {
            if (t.type_args[2] >= sema_.functions.size()) return fail(err, "unknown heap constructor");
            const auto &ctor = sema_.functions[t.type_args[2]];
            if (!ctor.is_ctor || ctor.ctor_class_tid != et || ctor.params.empty() ||
                t.args.size() != ctor.params.size() - 1 + (with ? 1u : 0u)) return fail(err, "heap constructor signature");
            for (size_t i = 1; i < ctor.params.size(); ++i) {
              const auto &arg = t.args[i - 1];
              if (operand_type(b_, sema_, arg) != ctor.params[i].type_id ||
                  (param_passed_by_ptr(ctor.params[i], ctor) && arg.kind == operand_kind::constant))
                return fail(err, "heap constructor argument");
            }
          } else {
            if (t.args.size() != (unit ? 0u : 1u) + (with ? 1u : 0u)) return fail(err, std::string(intrinsic_name(id)) + ": arguments");
            if (!unit && operand_type(b_, sema_, t.args[0]) != et) return fail(err, std::string(intrinsic_name(id)) + ": initial value type");
          }
          if (with) {
            uint32_t af = 0, ff = 0;
            if (t.args.back().kind == operand_kind::constant ||
                !allocator_fns(sema_, operand_type(b_, sema_, t.args.back()), af, ff)) {
              return fail(err, std::string(intrinsic_name(id)) + ": allocator");
            }
          }
          const auto &vt = sema_.types[place_type(b_, sema_, t.dest)];
          const sem_type_kind ok = id == intrinsic_id::make_unique ? sem_type_kind::unique_t : sem_type_kind::shared_t;
          if (vt.kind != sem_type_kind::variant_t || vt.variant_alts.size() != 2 || sema_.types[vt.variant_alts[0]].kind != ok ||
              sema_.types[vt.variant_alts[0]].elem_type_id != et || sema_.types[vt.variant_alts[1]].kind != sem_type_kind::error_t) {
            return fail(err, std::string(intrinsic_name(id)) + ": destination type");
          }
        }
        if (t.ck == callee_kind::direct) {
          if (t.fn >= sema_.functions.size()) return fail(err, "call of unknown function");
          const auto &f = sema_.functions[t.fn];
          if (f.params.size() != t.args.size()) return fail(err, "call of " + f.source_name + ": argument count");
          for (size_t i = 0; i < t.args.size(); ++i) {
            uint32_t at = operand_type(b_, sema_, t.args[i]);
            uint32_t pt = f.params[i].type_id;
            bool by_ptr = param_passed_by_ptr(f.params[i], f);
            if (by_ptr && t.args[i].kind == operand_kind::constant) {
              return fail(err, "call of " + f.source_name + ": argument " + std::to_string(i) +
                               " is passed by pointer and must be a place");
            }
            if (at != pt) {
              return fail(err, "call of " + f.source_name + ": argument " + std::to_string(i) + " is " + tname(at) +
                               ", parameter is " + tname(pt));
            }
          }
          if (place_type(b_, sema_, t.dest) != f.ret_type_id) {
            return fail(err, "call of " + f.source_name + ": destination type differs from result type");
          }
        }
        return check_target(t.target, err);
      }
      case terminator_kind::drop:
        if (!check_place(t.drop_place, err)) return false;
        if (!t.type_args.empty()) {
          if (t.type_args.size() != 1 || !check_place(t.dest, err)) return fail(err, "drop error destination");
          if (sema_.types[place_type(b_, sema_, t.dest)].kind != sem_type_kind::error_t) return fail(err, "drop error destination type");
        }
        return check_target(t.target, err);
      case terminator_kind::return_:
      case terminator_kind::trap:
      case terminator_kind::unreachable:
        return true;
    }
    return true;
  }
};

} // namespace

const char *intrinsic_name(intrinsic_id id) {
  switch (id) {
    case intrinsic_id::make_unique: return "make_unique";
    case intrinsic_id::make_shared: return "make_shared";
    case intrinsic_id::shared_clone: return "shared_clone";
    case intrinsic_id::strong_count: return "strong_count";
    case intrinsic_id::view_ro: return "view_ro";
    case intrinsic_id::str_eq: return "str_eq";
    case intrinsic_id::view_sub: return "view_sub";
    case intrinsic_id::raw_view: return "raw_view";
    case intrinsic_id::raw_view_ok: return "raw_view_ok";
    case intrinsic_id::view_as: return "view_as";
    case intrinsic_id::view_as_ok: return "view_as_ok";
    case intrinsic_id::place_ok: return "place_ok";
    case intrinsic_id::error_str: return "error_str";
    case intrinsic_id::error_module: return "error_module";
    case intrinsic_id::error_owner: return "error_owner";
    case intrinsic_id::swap: return "swap";
    case intrinsic_id::syscall: return "syscall";
  }
  return "?";
}

bool allocator_fns(const sema_result &sema, uint32_t class_tid, uint32_t &alloc_fn, uint32_t &free_fn) {
  if (class_tid >= sema.types.size()) return false;
  const std::string &cname = sema.types[class_tid].name;
  bool have_alloc = false;
  bool have_free = false;
  for (uint32_t i = 0; i < sema.functions.size(); ++i) {
    const auto &f = sema.functions[i];
    if (f.params.empty() || f.params[0].type_id != class_tid || !f.params[0].is_this) continue;
    if (f.source_name == cname + "::allocate") {
      alloc_fn = i;
      have_alloc = true;
    } else if (f.source_name == cname + "::free") {
      free_fn = i;
      have_free = true;
    }
  }
  return have_alloc && have_free;
}

bool validate(const sema_result &sema, const body &b, std::string &err) {
  validator v(sema, b);
  return v.run(err);
}

// ---------------------------------------------------------------------------
// Simplification

namespace {

template <typename F>
void for_each_target(terminator &t, F &&f) {
  switch (t.kind) {
    case terminator_kind::goto_:
    case terminator_kind::call:
    case terminator_kind::drop:
      f(t.target);
      break;
    case terminator_kind::switch_int:
      for (auto &c : t.cases) f(c.target);
      f(t.otherwise);
      break;
    default:
      break;
  }
}

} // namespace

void remove_unreachable_blocks(body &b) {
  std::vector<bool> reach(b.blocks.size(), false);
  std::vector<block_id> work{0};
  reach[0] = true;
  while (!work.empty()) {
    block_id cur = work.back();
    work.pop_back();
    for_each_target(b.blocks[cur].term, [&](block_id t) {
      if (t < reach.size() && !reach[t]) {
        reach[t] = true;
        work.push_back(t);
      }
    });
  }
  std::vector<block_id> remap(b.blocks.size(), no_block);
  std::vector<basic_block> kept;
  for (size_t i = 0; i < b.blocks.size(); ++i) {
    if (!reach[i]) continue;
    remap[i] = static_cast<block_id>(kept.size());
    kept.push_back(std::move(b.blocks[i]));
  }
  for (auto &bb : kept) {
    for_each_target(bb.term, [&](block_id &t) { t = remap[t]; });
  }
  b.blocks = std::move(kept);
}

// ---------------------------------------------------------------------------
// Printing

namespace {

class printer {
public:
  printer(const sema_result &sema, const body &b) : sema_(sema), b_(b) {}

  std::string run() {
    os_ << "fn " << fn_label(sema_, b_.fn_index) << "(";
    for (uint32_t i = 1; i <= b_.arg_count; ++i) {
      if (i > 1) os_ << ", ";
      os_ << "_" << i << " : " << tname(b_.locals[i].type_id);
      if (b_.locals[i].is_ref_param) os_ << " [by pointer]";
    }
    os_ << ") : " << tname(b_.locals[0].type_id) << " {\n";
    for (size_t i = b_.arg_count + 1; i < b_.locals.size(); ++i) {
      const auto &ld = b_.locals[i];
      os_ << "  let " << (ld.is_mut ? "mut " : "") << "_" << i << " : " << tname(ld.type_id);
      if (!ld.name.empty()) os_ << "  // " << ld.name;
      else if (ld.kind == local_kind::drop_flag) os_ << "  // drop flag";
      else if (ld.kind == local_kind::drop_error) os_ << "  // drop error";
      os_ << "\n";
    }
    for (size_t bi = 0; bi < b_.blocks.size(); ++bi) {
      os_ << "\n  bb" << bi << ": {\n";
      for (const auto &st : b_.blocks[bi].stmts) {
        os_ << "    ";
        statement_str(st);
        os_ << "\n";
      }
      os_ << "    ";
      terminator_str(b_.blocks[bi].term);
      os_ << "\n  }\n";
    }
    os_ << "}\n";
    return os_.str();
  }

private:
  const sema_result &sema_;
  const body &b_;
  std::ostringstream os_;

  std::string tname(uint32_t t) const {
    return t < sema_.types.size() ? sema_.types[t].name : "<?>";
  }

  void place_str(const place &p) {
    std::string s;
    switch (p.base) {
      case base_kind::local: s = "_" + std::to_string(p.index); break;
      case base_kind::static_var: s = "static " + sema_.static_vars[p.index].source_name; break;
      case base_kind::module_const: s = "const " + sema_.module_consts[p.index].source_name; break;
      case base_kind::global_functor: s = "functor " + sema_.global_functors[p.index].source_name; break;
    }
    for (const auto &pe : p.proj) {
      switch (pe.kind) {
        case proj_kind::deref: s = "(*" + s + ")"; break;
        case proj_kind::field: s += "." + std::to_string(pe.a); break;
        case proj_kind::index: s += "[_" + std::to_string(pe.a) + "]"; break;
        case proj_kind::const_index: s += "[" + std::to_string(pe.c) + "]"; break;
        case proj_kind::downcast: s = "(" + s + " as " + tname(pe.type_id) + ")"; break;
        case proj_kind::upcast: s = "(" + s + " : " + tname(pe.type_id) + ")"; break;
        case proj_kind::union_field: s += ".u" + std::to_string(pe.a); break;
        case proj_kind::view_data: s = "(*" + s + ".data as " + tname(pe.type_id) + ")"; break;
        case proj_kind::dyn_field: s += ".dyn" + std::to_string(pe.c); break;
      }
    }
    os_ << s;
  }

  void const_str(const const_value &c) {
    switch (c.kind) {
      case const_kind::int_: os_ << c.i; break;
      case const_kind::wide: os_ << "wide(" << c.hi << ", " << static_cast<uint64_t>(c.i) << ")"; break;
      case const_kind::float_: {
        char buf[64];
        auto r = std::to_chars(buf, buf + sizeof(buf), c.f);
        os_ << std::string_view(buf, static_cast<size_t>(r.ptr - buf));
        break;
      }
      case const_kind::bool_: os_ << (c.b ? "true" : "false"); break;
      case const_kind::unit: os_ << "()"; break;
      case const_kind::null: os_ << "null"; break;
      case const_kind::str: os_ << "str(" << c.s.size() << " bytes)"; break;
      case const_kind::fn_ref: os_ << "fn " << sema_.functions[c.fn].source_name; break;
      case const_kind::zero: os_ << "zero"; break;
    }
    os_ << " : " << tname(c.type_id);
  }

  void operand_str(const operand &o) {
    switch (o.kind) {
      case operand_kind::copy: os_ << "copy "; place_str(o.p); break;
      case operand_kind::move: os_ << "move "; place_str(o.p); break;
      case operand_kind::constant: os_ << "const "; const_str(o.c); break;
    }
  }

  void operands_str(const std::vector<operand> &ops) {
    for (size_t i = 0; i < ops.size(); ++i) {
      if (i) os_ << ", ";
      operand_str(ops[i]);
    }
  }

  void rvalue_str(const rvalue &rv) {
    switch (rv.kind) {
      case rvalue_kind::use: operand_str(rv.ops[0]); break;
      case rvalue_kind::binary: os_ << binop_name(rv.bop) << "("; operands_str(rv.ops); os_ << ")"; break;
      case rvalue_kind::unary: os_ << unop_name(rv.uop) << "("; operands_str(rv.ops); os_ << ")"; break;
      case rvalue_kind::cast:
        os_ << "cast." << cast_name(rv.ck) << "(";
        operands_str(rv.ops);
        os_ << ") as " << tname(rv.type_id);
        break;
      case rvalue_kind::ref: os_ << (rv.bk == borrow_kind::mut ? "ref mut " : "ref "); place_str(rv.p); break;
      case rvalue_kind::make_view:
        os_ << (rv.bk == borrow_kind::mut ? "view_mut(" : "view(");
        place_str(rv.p);
        os_ << ")";
        break;
      case rvalue_kind::len: os_ << "len("; place_str(rv.p); os_ << ")"; break;
      case rvalue_kind::discriminant: os_ << "discriminant("; place_str(rv.p); os_ << ")"; break;
      case rvalue_kind::aggregate:
        os_ << "aggregate " << tname(rv.type_id);
        if (rv.ak == aggregate_kind::variant && rv.aux < sema_.types[rv.type_id].variant_alts.size()) {
          os_ << " as " << tname(sema_.types[rv.type_id].variant_alts[rv.aux]);
        }
        os_ << " {";
        for (size_t i = 0; i < rv.ops.size(); ++i) {
          if (i) os_ << ", ";
          const auto &at = sema_.types[rv.type_id];
          if (at.kind == sem_type_kind::class_t && i < at.fields.size() && at.fields[i].is_ref_capture &&
              rv.ops[i].kind != operand_kind::constant) {
            os_ << "ref "; // a reference capture holds the address of the place
            place_str(rv.ops[i].p);
            continue;
          }
          operand_str(rv.ops[i]);
        }
        os_ << "}";
        break;
      case rvalue_kind::make_runtime:
        os_ << "make_runtime " << tname(rv.type_id) << "(";
        if (rv.ops.size() == 1 && rv.ops[0].kind != operand_kind::constant &&
            sema_.types[operand_type(b_, sema_, rv.ops[0])].kind == sem_type_kind::class_t) {
          os_ << "ref "; // a class is borrowed by address
          place_str(rv.ops[0].p);
        } else {
          operands_str(rv.ops);
        }
        os_ << ")";
        break;
      case rvalue_kind::error_slot: os_ << "error_slot " << sema_.errors[rv.aux].source_name; break;
      case rvalue_kind::link_id: os_ << "link_id #" << rv.aux; break;
      case rvalue_kind::size_of: os_ << "size_of " << tname(rv.aux); break;
      case rvalue_kind::align_of: os_ << "align_of " << tname(rv.aux); break;
      case rvalue_kind::intrinsic: {
        const auto id = static_cast<intrinsic_id>(rv.aux);
        os_ << intrinsic_name(id);
        // The type the check or comparison is about.
        const bool typed = id == intrinsic_id::place_ok || id == intrinsic_id::raw_view_ok || id == intrinsic_id::view_as_ok ||
                           (id == intrinsic_id::str_eq && rv.aux2 != UINT32_MAX);
        if (typed) os_ << "<" << tname(rv.aux2) << ">";
        os_ << "(";
        operands_str(rv.ops);
        os_ << ")";
        break;
      }
    }
  }

  void statement_str(const statement &st) {
    switch (st.kind) {
      case statement_kind::assign:
        place_str(st.dst);
        os_ << " = ";
        rvalue_str(st.rv);
        break;
      case statement_kind::storage_live: os_ << "storage_live(_" << st.local << ")"; break;
      case statement_kind::storage_dead: os_ << "storage_dead(_" << st.local << ")"; break;
      case statement_kind::set_drop_flag: os_ << "_" << st.local << " = " << (st.flag ? "true" : "false"); break;
      case statement_kind::nop: os_ << "nop"; break;
      case statement_kind::fake_read: os_ << "fake_read("; place_str(st.dst); os_ << ")"; break;
      case statement_kind::pin:
        os_ << "pin(";
        place_str(st.dst);
        if (st.flag) os_ << ", _" << st.local;
        os_ << ")";
        break;
    }
  }

  void terminator_str(const terminator &t) {
    switch (t.kind) {
      case terminator_kind::none: os_ << "<no terminator>"; break;
      case terminator_kind::goto_: os_ << "goto bb" << t.target; break;
      case terminator_kind::switch_int:
        os_ << "switch_int(";
        operand_str(t.discr);
        os_ << ") [";
        for (size_t i = 0; i < t.cases.size(); ++i) {
          if (i) os_ << ", ";
          os_ << t.cases[i].value << " -> bb" << t.cases[i].target;
        }
        os_ << "] otherwise bb" << t.otherwise;
        break;
      case terminator_kind::call:
        place_str(t.dest);
        os_ << " = call ";
        switch (t.ck) {
          case callee_kind::direct: os_ << sema_.functions[t.fn].source_name; break;
          case callee_kind::fn_ptr: os_ << "fn_ptr "; operand_str(t.callee); break;
          case callee_kind::virtual_:
            os_ << "virtual " << sema_.ifaces[t.iface].name << "::" << sema_.ifaces[t.iface].methods[t.method].name;
            break;
          case callee_kind::intrinsic:
            os_ << intrinsic_name(static_cast<intrinsic_id>(t.fn));
            if (!t.type_args.empty()) os_ << "<" << tname(t.type_args[0]) << ">";
            break;
        }
        os_ << "(";
        if (t.ck == callee_kind::virtual_) {
          operand_str(t.callee); // the receiver
          if (!t.args.empty()) os_ << ", ";
        }
        for (size_t i = 0; i < t.args.size(); ++i) {
          if (i) os_ << ", ";
          // An argument for a parameter passed by pointer is borrowed for the call.
          if (t.ck == callee_kind::direct && i < sema_.functions[t.fn].params.size() &&
              t.args[i].kind != operand_kind::constant) {
            const auto &f = sema_.functions[t.fn];
            const auto &p = f.params[i];
            if (param_passed_by_ptr(p, f)) {
              os_ << (p.is_mut ? "ref mut " : "ref ");
              place_str(t.args[i].p);
              continue;
            }
          }
          if (t.ck == callee_kind::intrinsic && static_cast<intrinsic_id>(t.fn) == intrinsic_id::swap &&
              t.args[i].kind != operand_kind::constant) {
            os_ << "ref mut "; // by address
            place_str(t.args[i].p);
            continue;
          }
          if (t.ck == callee_kind::intrinsic && t.type_args.size() >= 2 && t.type_args[1] != 0 && i + 1 == t.args.size()) {
            os_ << "ref mut "; // the allocator, by address
            place_str(t.args[i].p);
            continue;
          }
          operand_str(t.args[i]);
        }
        os_ << ") -> bb" << t.target;
        break;
      case terminator_kind::drop:
        if (!t.type_args.empty()) {
          place_str(t.dest);
          os_ << " = ";
        }
        os_ << "drop(";
        place_str(t.drop_place);
        os_ << ") -> bb" << t.target;
        break;
      case terminator_kind::return_: os_ << "return"; break;
      case terminator_kind::trap: os_ << "trap(" << trap_name(t.trap) << ")"; break;
      case terminator_kind::unreachable: os_ << "unreachable"; break;
    }
  }
};

} // namespace

std::string print_body(const sema_result &sema, const body &b) {
  printer p(sema, b);
  return p.run();
}

std::string print_module(const sema_result &sema, const module &m) {
  std::string out;
  for (const auto &b : m.bodies) {
    out += print_body(sema, b);
    out += "\n";
  }
  for (const auto &s : m.skipped) {
    out += "// fn " + fn_label(sema, s.fn_index) + ": not lowered (" + s.reason + " at " +
           std::to_string(s.loc.line) + ":" + std::to_string(s.loc.col) + ")\n";
  }
  return out;
}

} // namespace ta_comp::mir
