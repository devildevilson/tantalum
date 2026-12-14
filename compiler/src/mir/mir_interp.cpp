// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

// Compile-time evaluation of `const fn` bodies over MIR.
//
// Values mirror the run-time representation: an integer is its bit pattern at the type width
// (sign-extended to 128 bits for signed types, zero-extended for unsigned), so wrapping,
// shifts, casts and comparisons give what the generated code gives. A float is a double,
// rounded to single precision after every operation on `f32`. Aggregates (tuples, classes,
// arrays, variants) hold their elements; a reference is a path into a local's value. A view
// is `{data, len}` like at run time: `data` points at the aggregate holding the elements and
// carries the index of the first one in `i`; a string literal is an array of its own.
//
// The same MIR the backend compiles runs here, checks and traps included: a trap is a compile
// error at its position. Calls go to other `const fn` instances and to `pure fn`s, lowered on
// first use.

#include "mir.hpp"

#include <cmath>
#include <map>
#include <memory>

namespace ta_comp::mir {

namespace {

using ct_int::uwide;
using ct_int::wide;

constexpr uint64_t k_step_limit = 10000000;
constexpr int k_depth_limit = 64;

struct frame {
  const body *b = nullptr;
  std::vector<std::shared_ptr<ct_value>> locals;
};

// A place resolved to a local's value and the element path inside it.
struct slot {
  std::shared_ptr<ct_value> root;
  std::vector<uint32_t> path;
};

struct interp {
  const sema_result &sema;
  const std::function<bool(uint32_t)> &prepare_body;
  std::map<uint32_t, body> bodies;
  uint64_t steps = 0;
  bool failed = false;
  ct_error err;
  bool last_div_by_zero = true; // why the last `div_ok` failed

  interp(const sema_result &s, const std::function<bool(uint32_t)> &prepare) : sema(s), prepare_body(prepare) {}

  bool fail(source_loc loc, std::string msg) {
    if (!failed) {
      failed = true;
      err.loc = loc;
      err.msg = std::move(msg);
    }
    return false;
  }

  const std::string &fn_name(uint32_t fn) const { return sema.functions[fn].source_name; }

  bool unsupported(source_loc loc, const std::string &what, uint32_t fn) {
    return fail(loc, "'" + what + "' is not supported in const fn '" + fn_name(fn) + "'");
  }

  // ------------------------------------------------------------------------
  // Types

  sem_type_kind value_kind(uint32_t tid) const {
    sem_type_kind k = sema.types[tid].kind;
    if (k == sem_type_kind::enum_t || k == sem_type_kind::flags_t) k = sema.types[sema.types[tid].underlying_tid].kind;
    return k;
  }

  static uint32_t int_bits(sem_type_kind k) {
    switch (k) {
      case sem_type_kind::i8: case sem_type_kind::u8: case sem_type_kind::c8: return 8;
      case sem_type_kind::i16: case sem_type_kind::u16: case sem_type_kind::c16: return 16;
      case sem_type_kind::i32: case sem_type_kind::u32: case sem_type_kind::c32: return 32;
      case sem_type_kind::i128: case sem_type_kind::u128: return 128;
      default: return 64;
    }
  }

  bool is_int(uint32_t tid) const {
    sem_type_kind k = value_kind(tid);
    return is_int_type(k) || is_char_type(k);
  }

  // The bit pattern of `u` at the width of `tid`, extended by its signedness.
  uwide wrap(uwide u, uint32_t tid) const {
    sem_type_kind k = value_kind(tid);
    const uint32_t bits = int_bits(k);
    if (bits >= 128) return u;
    const uwide mask = (static_cast<uwide>(1) << bits) - 1;
    u &= mask;
    if (is_signed_int(k) && ((u >> (bits - 1)) & 1)) u |= ~mask;
    return u;
  }

  ct_value make_int(uwide u, uint32_t tid) const {
    ct_value v;
    v.k = ct_value::kind::int_;
    v.type_id = tid;
    v.i = wrap(u, tid);
    return v;
  }

  ct_value make_bool(bool b) const {
    ct_value v;
    v.k = ct_value::kind::bool_;
    v.b = b;
    for (uint32_t t = 0; t < sema.types.size(); ++t) {
      if (sema.types[t].kind == sem_type_kind::bool_t) {
        v.type_id = t;
        break;
      }
    }
    return v;
  }

  ct_value make_float(double f, uint32_t tid) const {
    ct_value v;
    v.k = ct_value::kind::float_;
    v.type_id = tid;
    v.f = value_kind(tid) == sem_type_kind::f32 ? static_cast<double>(static_cast<float>(f)) : f;
    return v;
  }

  // The zero value of `tid`, structured so that fields and elements can be written one by one.
  ct_value zero(uint32_t tid) const {
    ct_value v;
    v.type_id = tid;
    const auto &t = sema.types[tid];
    sem_type_kind k = value_kind(tid);
    if (is_int_type(k) || is_char_type(k)) {
      v.k = ct_value::kind::int_;
    } else if (k == sem_type_kind::bool_t) {
      v.k = ct_value::kind::bool_;
    } else if (is_float_type(k)) {
      v.k = ct_value::kind::float_;
    } else if (k == sem_type_kind::unit) {
      v.k = ct_value::kind::unit;
    } else if (k == sem_type_kind::tuple_t || k == sem_type_kind::class_t) {
      v.k = ct_value::kind::agg;
      for (const auto &f : t.fields) v.elems.push_back(zero(f.type_id));
    } else if (k == sem_type_kind::array_t) {
      v.k = ct_value::kind::agg;
      v.elems.assign(static_cast<size_t>(t.array_len), zero(t.elem_type_id));
    } else if (k == sem_type_kind::variant_t) {
      v.k = ct_value::kind::agg;
      if (!t.variant_alts.empty()) v.elems.push_back(zero(t.variant_alts[0]));
    } else if (k == sem_type_kind::ref_t) {
      v.k = ct_value::kind::ptr;
    } else if (k == sem_type_kind::view_t) {
      ct_value data;
      data.k = ct_value::kind::ptr;
      v.k = ct_value::kind::agg;
      v.elems.push_back(std::move(data));
      v.elems.push_back(make_int(0, usize_tid()));
    }
    return v;
  }

  uint32_t usize_tid() const {
    for (uint32_t t = 0; t < sema.types.size(); ++t) {
      if (sema.types[t].kind == sem_type_kind::usize) return t;
    }
    return 0;
  }

  bool is_view(const ct_value &v) const {
    return v.k == ct_value::kind::agg && v.type_id < sema.types.size() &&
           sema.types[v.type_id].kind == sem_type_kind::view_t && v.elems.size() == 2;
  }

  // A view of `tid` over the elements [start, start + len) of the aggregate at `root`/`path`.
  ct_value make_view_value(uint32_t tid, std::shared_ptr<ct_value> root, std::vector<uint32_t> path, uwide start,
                           uwide len) const {
    ct_value data;
    data.k = ct_value::kind::ptr;
    data.root = std::move(root);
    data.path = std::move(path);
    data.i = start;
    ct_value v;
    v.k = ct_value::kind::agg;
    v.type_id = tid;
    v.elems.push_back(std::move(data));
    v.elems.push_back(make_int(len, usize_tid()));
    return v;
  }

  // Element `k` of view `v`.
  slot view_elem(const ct_value &v, uwide k) const {
    slot s{v.elems[0].root, v.elems[0].path};
    s.path.push_back(static_cast<uint32_t>(v.elems[0].i + k));
    return s;
  }

  // ------------------------------------------------------------------------
  // Places

  ct_value *at(const slot &s) const {
    if (!s.root) return nullptr;
    ct_value *v = s.root.get();
    for (uint32_t i : s.path) {
      if (i >= v->elems.size()) return nullptr;
      v = &v->elems[i];
    }
    return v;
  }

  bool resolve(frame &fr, uint32_t fn, const place &p, source_loc loc, slot &out) {
    if (p.base != base_kind::local) return unsupported(loc, "static data", fn);
    if (p.index >= fr.locals.size()) return fail(loc, "internal error: bad local in const fn");
    out.root = fr.locals[p.index];
    out.path.clear();
    for (const auto &e : p.proj) {
      ct_value *v = at(out);
      if (!v) return fail(loc, "internal error: bad place in const fn '" + fn_name(fn) + "'");
      switch (e.kind) {
        case proj_kind::field:
        case proj_kind::const_index: {
          const uint64_t i = e.kind == proj_kind::field ? e.a : e.c;
          if (v->k != ct_value::kind::agg || i >= v->elems.size()) {
            return fail(loc, "internal error: bad projection in const fn '" + fn_name(fn) + "'");
          }
          out.path.push_back(static_cast<uint32_t>(i));
          break;
        }
        case proj_kind::index: {
          if (e.a >= fr.locals.size()) return fail(loc, "internal error: bad index local in const fn");
          const ct_value &iv = *fr.locals[e.a];
          if (is_view(*v) && iv.k == ct_value::kind::int_) {
            if (iv.i >= v->elems[1].i || !v->elems[0].root) return fail(loc, "index out of range in const fn '" + fn_name(fn) + "'");
            out = view_elem(*v, iv.i);
            break;
          }
          if (v->k != ct_value::kind::agg || iv.k != ct_value::kind::int_ || iv.i >= v->elems.size()) {
            return fail(loc, "index out of range in const fn '" + fn_name(fn) + "'");
          }
          out.path.push_back(static_cast<uint32_t>(iv.i));
          break;
        }
        case proj_kind::deref: {
          if (v->k != ct_value::kind::ptr || !v->root) {
            return unsupported(loc, "dereference of " + sema.types[v->type_id].name, fn);
          }
          slot next{v->root, v->path};
          out = std::move(next);
          break;
        }
        case proj_kind::downcast: {
          // The alternative is the one the value holds (the lowering checks it first); a write
          // through it makes it the held one.
          const auto &vt = sema.types[v->type_id];
          if (v->k != ct_value::kind::agg || vt.kind != sem_type_kind::variant_t || e.a >= vt.variant_alts.size()) {
            return fail(loc, "internal error: bad downcast in const fn '" + fn_name(fn) + "'");
          }
          if (v->alt != e.a || v->elems.empty()) {
            v->alt = e.a;
            v->elems.assign(1, zero(vt.variant_alts[e.a]));
          }
          out.path.push_back(0);
          break;
        }
        default:
          return unsupported(loc, "this kind of place", fn);
      }
    }
    return true;
  }

  bool read_place(frame &fr, uint32_t fn, const place &p, source_loc loc, ct_value &out) {
    slot s;
    if (!resolve(fr, fn, p, loc, s)) return false;
    ct_value *v = at(s);
    if (!v) return fail(loc, "internal error: bad place in const fn '" + fn_name(fn) + "'");
    out = *v;
    return true;
  }

  bool write_place(frame &fr, uint32_t fn, const place &p, source_loc loc, ct_value v) {
    slot s;
    if (!resolve(fr, fn, p, loc, s)) return false;
    ct_value *d = at(s);
    if (!d) return fail(loc, "internal error: bad place in const fn '" + fn_name(fn) + "'");
    *d = std::move(v);
    return true;
  }

  bool constant(const const_value &c, uint32_t fn, source_loc loc, ct_value &out) {
    switch (c.kind) {
      case const_kind::int_: {
        ct_int::kind k{int_bits(value_kind(c.type_id)), !is_signed_int(value_kind(c.type_id))};
        out = make_int(static_cast<uwide>(ct_int::to_wide(c.i, k)), c.type_id);
        return true;
      }
      case const_kind::wide:
        out = make_int((static_cast<uwide>(c.hi) << 64) | static_cast<uint64_t>(c.i), c.type_id);
        return true;
      case const_kind::float_: out = make_float(c.f, c.type_id); return true;
      case const_kind::bool_: out = make_bool(c.b); out.type_id = c.type_id; return true;
      case const_kind::unit: out = zero(c.type_id); return true;
      case const_kind::zero: out = zero(c.type_id); return true;
      case const_kind::str: {
        // The bytes as an array of their own, viewed whole.
        const auto &vt = sema.types[c.type_id];
        if (vt.kind != sem_type_kind::view_t) return unsupported(loc, "string literal", fn);
        auto arr = std::make_shared<ct_value>();
        arr->k = ct_value::kind::agg;
        arr->type_id = c.type_id;
        for (unsigned char ch : c.s) arr->elems.push_back(make_int(ch, vt.elem_type_id));
        out = make_view_value(c.type_id, std::move(arr), {}, 0, c.s.size());
        return true;
      }
      default: return unsupported(loc, "this constant", fn);
    }
  }

  bool operand_value(frame &fr, uint32_t fn, const operand &o, source_loc loc, ct_value &out) {
    if (o.kind == operand_kind::constant) return constant(o.c, fn, loc, out);
    return read_place(fr, fn, o.p, loc, out);
  }

  // ------------------------------------------------------------------------
  // Rvalues

  bool binary(const frame &fr, uint32_t fn, const rvalue &rv, const ct_value &l, const ct_value &r, source_loc loc,
              ct_value &out) {
    const uint32_t otid = operand_type(*fr.b, sema, rv.ops[0]);
    const sem_type_kind k = value_kind(otid);
    if (k == sem_type_kind::bool_t) {
      bool v = false;
      switch (rv.bop) {
        case binop::eq: v = l.b == r.b; break;
        case binop::ne: v = l.b != r.b; break;
        case binop::band: v = l.b && r.b; break;
        case binop::bor: v = l.b || r.b; break;
        case binop::bxor: v = l.b != r.b; break;
        default: return unsupported(loc, "operator on bool", fn);
      }
      out = make_bool(v);
      return true;
    }
    if (is_float_type(k)) {
      const double a = l.f, b = r.f;
      switch (rv.bop) {
        case binop::add: out = make_float(a + b, rv.type_id); return true;
        case binop::sub: out = make_float(a - b, rv.type_id); return true;
        case binop::mul: out = make_float(a * b, rv.type_id); return true;
        case binop::div: out = make_float(a / b, rv.type_id); return true;
        case binop::rem: out = make_float(std::fmod(a, b), rv.type_id); return true;
        case binop::eq: out = make_bool(a == b); return true;
        case binop::ne: out = make_bool(a < b || a > b); return true;
        case binop::lt: out = make_bool(a < b); return true;
        case binop::le: out = make_bool(a <= b); return true;
        case binop::gt: out = make_bool(a > b); return true;
        case binop::ge: out = make_bool(a >= b); return true;
        default: return unsupported(loc, "operator on floats", fn);
      }
    }
    if (!is_int(otid)) return unsupported(loc, "operator on " + sema.types[otid].name, fn);
    const bool sgn = is_signed_int(k);
    const uint32_t bits = int_bits(k);
    const uwide a = l.i, b = r.i;
    const wide sa = static_cast<wide>(a), sb = static_cast<wide>(b);
    auto cmp = [&](bool s_res, bool u_res) {
      out = make_bool(sgn ? s_res : u_res);
      return true;
    };
    switch (rv.bop) {
      case binop::add: out = make_int(a + b, rv.type_id); return true;
      case binop::sub: out = make_int(a - b, rv.type_id); return true;
      case binop::mul: out = make_int(a * b, rv.type_id); return true;
      case binop::band: out = make_int(a & b, rv.type_id); return true;
      case binop::bor: out = make_int(a | b, rv.type_id); return true;
      case binop::bxor: out = make_int(a ^ b, rv.type_id); return true;
      case binop::div:
      case binop::rem: {
        const wide min = bits >= 128 ? static_cast<wide>(static_cast<uwide>(1) << 127)
                                     : -(static_cast<wide>(1) << (bits - 1));
        if (b == 0 || (sgn && sa == min && sb == -1)) return fail(loc, "internal error: unchecked division in const fn");
        if (sgn) {
          out = make_int(static_cast<uwide>(rv.bop == binop::div ? sa / sb : sa % sb), rv.type_id);
        } else {
          out = make_int(rv.bop == binop::div ? a / b : a % b, rv.type_id);
        }
        return true;
      }
      case binop::shl:
      case binop::shr: {
        if (b >= bits) return fail(loc, "internal error: unchecked shift in const fn");
        const unsigned n = static_cast<unsigned>(b);
        if (rv.bop == binop::shl) {
          out = make_int(a << n, rv.type_id);
        } else {
          out = make_int(sgn ? static_cast<uwide>(sa >> n) : (a >> n), rv.type_id);
        }
        return true;
      }
      case binop::eq: out = make_bool(a == b); return true;
      case binop::ne: out = make_bool(a != b); return true;
      case binop::lt: return cmp(sa < sb, a < b);
      case binop::le: return cmp(sa <= sb, a <= b);
      case binop::gt: return cmp(sa > sb, a > b);
      case binop::ge: return cmp(sa >= sb, a >= b);
      case binop::div_ok: {
        const wide min = bits >= 128 ? static_cast<wide>(static_cast<uwide>(1) << 127)
                                     : -(static_cast<wide>(1) << (bits - 1));
        const bool zero_div = b == 0;
        const bool ovf = sgn && sa == min && sb == -1;
        if (zero_div || ovf) last_div_by_zero = zero_div;
        out = make_bool(!zero_div && !ovf);
        return true;
      }
      case binop::shift_ok: {
        // The count as unsigned at its own width (a negative signed count is huge).
        const uint32_t rtid = operand_type(*fr.b, sema, rv.ops[1]);
        uwide cnt = b;
        const uint32_t rbits = int_bits(value_kind(rtid));
        if (rbits < 128) cnt &= (static_cast<uwide>(1) << rbits) - 1;
        out = make_bool(cnt < bits);
        return true;
      }
    }
    return unsupported(loc, "binary operator", fn);
  }

  bool cast(const frame &fr, uint32_t fn, const rvalue &rv, const ct_value &v, source_loc loc, ct_value &out) {
    const uint32_t stid = operand_type(*fr.b, sema, rv.ops[0]);
    const uint32_t dtid = rv.type_id;
    switch (rv.ck) {
      case cast_kind::int_to_int:
      case cast_kind::enum_to_int:
      case cast_kind::int_to_enum:
        out = make_int(v.i, dtid); // `v.i` is extended by the source signedness
        return true;
      case cast_kind::bool_to_int: out = make_int(v.b ? 1 : 0, dtid); return true;
      case cast_kind::int_to_bool: out = make_bool(v.i != 0); return true;
      case cast_kind::int_to_float: {
        const double d = is_signed_int(value_kind(stid)) ? static_cast<double>(static_cast<wide>(v.i))
                                                         : static_cast<double>(v.i);
        out = make_float(d, dtid);
        return true;
      }
      case cast_kind::float_to_int: {
        const double t = std::trunc(v.f);
        const sem_type_kind dk = value_kind(dtid);
        const uint32_t bits = int_bits(dk);
        const bool sgn = is_signed_int(dk);
        const double lo = sgn ? -std::ldexp(1.0, static_cast<int>(bits) - 1) : 0.0;
        const double hi = std::ldexp(1.0, static_cast<int>(sgn ? bits - 1 : bits));
        if (std::isnan(t) || t < lo || t >= hi) {
          return fail(loc, "float to integer conversion out of range in const fn '" + fn_name(fn) + "'");
        }
        out = make_int(sgn ? static_cast<uwide>(static_cast<wide>(t)) : static_cast<uwide>(t), dtid);
        return true;
      }
      case cast_kind::float_to_float: out = make_float(v.f, dtid); return true;
      default: return unsupported(loc, "pointer conversion", fn);
    }
  }

  bool rvalue_value(frame &fr, uint32_t fn, const rvalue &rv, source_loc loc, ct_value &out) {
    std::vector<ct_value> ops(rv.ops.size());
    for (size_t i = 0; i < rv.ops.size(); ++i) {
      if (!operand_value(fr, fn, rv.ops[i], loc, ops[i])) return false;
    }
    switch (rv.kind) {
      case rvalue_kind::use:
        out = std::move(ops[0]);
        return true;
      case rvalue_kind::binary: return binary(fr, fn, rv, ops[0], ops[1], loc, out);
      case rvalue_kind::unary: {
        const ct_value &v = ops[0];
        switch (rv.uop) {
          case unop::neg:
            if (v.k == ct_value::kind::float_) {
              out = make_float(-v.f, rv.type_id);
            } else {
              out = make_int(static_cast<uwide>(0) - v.i, rv.type_id);
            }
            return true;
          case unop::lnot: out = make_bool(!v.b); return true;
          case unop::bitnot: out = make_int(~v.i, rv.type_id); return true;
        }
        return unsupported(loc, "unary operator", fn);
      }
      case rvalue_kind::cast: return cast(fr, fn, rv, ops[0], loc, out);
      case rvalue_kind::aggregate: {
        out = ct_value{};
        out.k = ct_value::kind::agg;
        out.type_id = rv.type_id;
        if (rv.ak == aggregate_kind::lambda) return unsupported(loc, "lambda", fn);
        if (rv.ak == aggregate_kind::variant) out.alt = rv.aux;
        out.elems = std::move(ops);
        return true;
      }
      case rvalue_kind::len: {
        const uint32_t pt = place_type(*fr.b, sema, rv.p);
        if (pt != UINT32_MAX && sema.types[pt].kind == sem_type_kind::view_t) {
          ct_value v;
          if (!read_place(fr, fn, rv.p, loc, v)) return false;
          out = make_int(v.elems[1].i, rv.type_id);
          return true;
        }
        if (pt == UINT32_MAX || sema.types[pt].kind != sem_type_kind::array_t) return unsupported(loc, "length of a view", fn);
        out = make_int(static_cast<uwide>(sema.types[pt].array_len), rv.type_id);
        return true;
      }
      case rvalue_kind::discriminant: {
        ct_value v;
        if (!read_place(fr, fn, rv.p, loc, v)) return false;
        out = make_int(v.alt, rv.type_id);
        return true;
      }
      case rvalue_kind::ref: {
        slot s;
        if (!resolve(fr, fn, rv.p, loc, s)) return false;
        out = ct_value{};
        out.k = ct_value::kind::ptr;
        out.type_id = rv.type_id;
        out.root = std::move(s.root);
        out.path = std::move(s.path);
        return true;
      }
      case rvalue_kind::size_of: out = make_int(sema.types[rv.aux].size, rv.type_id); return true;
      case rvalue_kind::align_of: out = make_int(sema.types[rv.aux].align, rv.type_id); return true;
      case rvalue_kind::make_view: {
        slot s;
        if (!resolve(fr, fn, rv.p, loc, s)) return false;
        const ct_value *a = at(s);
        if (!a || a->k != ct_value::kind::agg) return unsupported(loc, "view", fn);
        out = make_view_value(rv.type_id, s.root, s.path, 0, a->elems.size());
        return true;
      }
      case rvalue_kind::make_runtime: return unsupported(loc, "runtime interface value", fn);
      case rvalue_kind::error_slot: return unsupported(loc, "error value", fn);
      case rvalue_kind::link_id: return unsupported(loc, "link id", fn);
      case rvalue_kind::intrinsic: {
        const auto id = static_cast<intrinsic_id>(rv.aux);
        if (id == intrinsic_id::view_ro && is_view(ops[0])) {
          out = std::move(ops[0]);
          out.type_id = rv.type_id;
          return true;
        }
        if (id == intrinsic_id::view_sub && is_view(ops[0])) {
          out = std::move(ops[0]); // start <= end <= len is checked before
          out.elems[0].i += ops[1].i;
          out.elems[1] = make_int(ops[2].i - ops[1].i, usize_tid());
          return true;
        }
        if (id == intrinsic_id::str_eq && is_view(ops[0]) && is_view(ops[1])) {
          bool eq = ops[0].elems[1].i == ops[1].elems[1].i;
          for (uwide k = 0; eq && k < ops[0].elems[1].i; ++k) {
            const ct_value *x = at(view_elem(ops[0], k));
            const ct_value *y = at(view_elem(ops[1], k));
            if (!x || !y) return fail(loc, "internal error: bad view in const fn '" + fn_name(fn) + "'");
            eq = x->i == y->i;
          }
          out = make_bool(eq);
          return true;
        }
        return unsupported(loc, intrinsic_name(id), fn);
      }
    }
    return unsupported(loc, "rvalue", fn);
  }

  // ------------------------------------------------------------------------
  // Bodies

  const body *body_of(uint32_t fn, source_loc loc) {
    auto it = bodies.find(fn);
    if (it != bodies.end()) return &it->second;
    if (prepare_body && !prepare_body(fn)) return nullptr;
    body b;
    std::string reason;
    source_loc rl;
    if (!lower_function(sema, fn, b, reason, rl)) return unsupported(rl, reason, fn), nullptr;
    std::string verr;
    if (!validate(sema, b, verr)) return fail(loc, "internal error: invalid MIR const for fn '" + fn_name(fn) + "': " + verr), nullptr;
    // A const fn body has the checks of any other body.
    auto findings = check_flow(sema, b);
    for (auto &f : check_borrows(sema, b)) findings.push_back(std::move(f));
    for (const auto &f : findings) {
      if (!f.internal) return fail(f.loc, f.msg), nullptr;
    }
    elaborate_drops(sema, b);
    return &bodies.emplace(fn, std::move(b)).first->second;
  }

  std::string trap_message(trap_kind k, uint32_t fn) const {
    const std::string in = " in const fn '" + fn_name(fn) + "'";
    switch (k) {
      case trap_kind::arith_div:
        return last_div_by_zero ? "division by zero" + in : "signed division overflow (MIN / -1)" + in;
      case trap_kind::arith_shift: return "shift count out of range for the operand type" + in;
      case trap_kind::bounds: return "index out of range" + in;
      case trap_kind::missing_return: return "const fn '" + fn_name(fn) + "' finished without returning a value";
      case trap_kind::bad_enum: return "enum value outside its declared set" + in;
      case trap_kind::assert_failed: return "assertion failed" + in;
      case trap_kind::slice: return "slice out of range" + in;
      case trap_kind::bad_view: return "view over memory that does not fit" + in;
    }
    return "trap" + in;
  }

  bool call(uint32_t fn, std::vector<ct_value> args, int depth, source_loc loc, ct_value &out) {
    if (depth > k_depth_limit) return fail(loc, "const fn recursion depth exceeded for '" + fn_name(fn) + "'");
    // A `pure fn` has no effects outside its arguments and result, so it runs here as it would
    // at run time: one parser serves both a compile-time format string and a run-time one.
    if (!sema.functions[fn].is_const_fn && !sema.functions[fn].is_pure) {
      return fail(loc, "cannot call non-const, non-pure function '" + fn_name(fn) + "' inside const fn");
    }
    const body *b = body_of(fn, loc);
    if (!b) return false;
    frame fr;
    fr.b = b;
    fr.locals.resize(b->locals.size());
    for (local_id l = 0; l < b->locals.size(); ++l) fr.locals[l] = std::make_shared<ct_value>(zero(b->locals[l].type_id));
    if (args.size() != b->arg_count) return fail(loc, "internal error: argument count of const fn '" + fn_name(fn) + "'");
    for (size_t i = 0; i < args.size(); ++i) *fr.locals[i + 1] = std::move(args[i]);

    block_id bb = 0;
    while (true) {
      if (bb >= b->blocks.size()) return fail(loc, "internal error: bad block in const fn '" + fn_name(fn) + "'");
      const auto &blk = b->blocks[bb];
      for (const auto &s : blk.stmts) {
        if (++steps > k_step_limit) return fail(s.loc, "const fn evaluation exceeded step limit");
        switch (s.kind) {
          case statement_kind::assign: {
            ct_value v;
            if (!rvalue_value(fr, fn, s.rv, s.loc, v)) return false;
            if (!write_place(fr, fn, s.dst, s.loc, std::move(v))) return false;
            break;
          }
          case statement_kind::storage_live:
            if (s.local < fr.locals.size()) fr.locals[s.local] = std::make_shared<ct_value>(zero(b->locals[s.local].type_id));
            break;
          case statement_kind::set_drop_flag:
            if (s.local < fr.locals.size()) *fr.locals[s.local] = make_bool(s.flag);
            break;
          default:
            break;
        }
      }
      const auto &t = blk.term;
      if (++steps > k_step_limit) return fail(t.loc, "const fn evaluation exceeded step limit");
      switch (t.kind) {
        case terminator_kind::goto_: bb = t.target; break;
        case terminator_kind::switch_int: {
          ct_value d;
          if (!operand_value(fr, fn, t.discr, t.loc, d)) return false;
          const int64_t v = d.k == ct_value::kind::bool_ ? (d.b ? 1 : 0) : static_cast<int64_t>(static_cast<uint64_t>(d.i));
          bb = t.otherwise;
          for (const auto &c : t.cases) {
            if (c.value == v) {
              bb = c.target;
              break;
            }
          }
          break;
        }
        case terminator_kind::call: {
          if (t.ck != callee_kind::direct) return unsupported(t.loc, "indirect call", fn);
          std::vector<ct_value> cargs(t.args.size());
          for (size_t i = 0; i < t.args.size(); ++i) {
            if (!operand_value(fr, fn, t.args[i], t.loc, cargs[i])) return false;
          }
          ct_value r;
          if (!call(t.fn, std::move(cargs), depth + 1, t.loc, r)) return false;
          if (!write_place(fr, fn, t.dest, t.loc, std::move(r))) return false;
          bb = t.target;
          break;
        }
        case terminator_kind::drop: {
          const uint32_t dt = place_type(*b, sema, t.drop_place);
          if (dt != UINT32_MAX && sema.types[dt].needs_drop) return unsupported(t.loc, "destructor", fn);
          bb = t.target;
          break;
        }
        case terminator_kind::return_:
          out = *fr.locals[return_local];
          return true;
        case terminator_kind::trap: return fail(t.loc, trap_message(t.trap, fn));
        default: return fail(t.loc, "internal error: unreachable code reached in const fn '" + fn_name(fn) + "'");
      }
    }
  }
};

} // namespace

bool interpret(const sema_result &sema, uint32_t fn_index, std::vector<ct_value> args, ct_value &out, ct_error &err,
               const std::function<bool(uint32_t)> &prepare_body) {
  interp in(sema, prepare_body);
  const body *b = in.body_of(fn_index, {});
  if (b) {
    // A parameter passed by pointer receives the address of its own copy of the argument.
    for (size_t i = 0; i < args.size() && i + 1 < b->locals.size(); ++i) {
      if (!b->locals[i + 1].is_ref_param) continue;
      ct_value p;
      p.k = ct_value::kind::ptr;
      p.type_id = b->locals[i + 1].type_id;
      p.root = std::make_shared<ct_value>(std::move(args[i]));
      args[i] = std::move(p);
    }
    if (in.call(fn_index, std::move(args), 0, {}, out)) return true;
  }
  err = in.err;
  return false;
}

} // namespace ta_comp::mir
