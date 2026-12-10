// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0
//
// Compile-time integer arithmetic with exactly the runtime semantics (CT == RT).
//
// Constants are stored in the analyzer as a canonical int64_t for their type:
//   - signed types: the value, sign-extended;
//   - unsigned types narrower than 64 bits: the value, zero-extended;
//   - u64 / usize: the 64-bit pattern (values >= 2^63 read as negative int64_t);
//   - i128 / u128: only values that fit int64_t (u128: 0..INT64_MAX). Wider results are
//     `not_representable` and are left to code generation, which computes them identically.
// Every operation wraps to the type's width (`+ - * << ~` and unary `-`), and the operations
// that trap at run time (division by zero, MIN / -1, shift count >= width) report a status so
// the caller can reject the expression instead of folding a value that never exists.

#ifndef TA_COMPILER_CT_INT_HPP
#define TA_COMPILER_CT_INT_HPP

#include <cstdint>

namespace ta_comp::ct_int {

struct kind {
  uint32_t bits = 64;
  bool is_unsigned = false;
};

enum class status {
  ok,
  div_by_zero,
  div_overflow,       // signed MIN / -1 and MIN % -1
  shift_out_of_range, // count < 0 or count >= width
  not_representable,  // a 128-bit result outside the canonical int64 range
};

__extension__ using wide = __int128;
__extension__ using uwide = unsigned __int128;

// Mathematical value of a canonical constant.
inline wide to_wide(int64_t v, kind k) {
  if (k.is_unsigned && k.bits == 64) return static_cast<wide>(static_cast<uint64_t>(v));
  return static_cast<wide>(v);
}

// Wraps a mathematical value to the type's width and stores it canonically.
inline status from_wide(wide v, kind k, int64_t &out) {
  uwide u = static_cast<uwide>(v);
  if (k.bits < 128) {
    const uwide mask = (static_cast<uwide>(1) << k.bits) - 1;
    u &= mask;
    if (!k.is_unsigned && ((u >> (k.bits - 1)) & 1)) u |= ~mask; // sign-extend
  }
  const wide w = static_cast<wide>(u);
  if (k.bits == 128) {
    if (k.is_unsigned ? (u > static_cast<uwide>(INT64_MAX)) : (w < INT64_MIN || w > INT64_MAX)) {
      return status::not_representable;
    }
    out = static_cast<int64_t>(w);
    return status::ok;
  }
  if (k.is_unsigned && k.bits == 64) {
    out = static_cast<int64_t>(static_cast<uint64_t>(u));
    return status::ok;
  }
  out = static_cast<int64_t>(w);
  return status::ok;
}

inline wide min_of(kind k) {
  if (k.is_unsigned) return 0;
  return -(static_cast<wide>(1) << (k.bits - 1)); // bits <= 64 for every stored signed value
}

// Does an integer literal of magnitude `mag` (optionally negated) fit type k?
inline bool literal_fits(uint64_t mag, bool negated, kind k) {
  const uwide m = mag;
  if (k.is_unsigned) {
    if (negated) return m == 0;
    return k.bits >= 64 || m <= ((static_cast<uwide>(1) << k.bits) - 1);
  }
  const uwide lim = static_cast<uwide>(1) << (k.bits - 1); // |MIN|; MAX = lim - 1
  return negated ? m <= lim : m < lim;
}

enum class op { add, sub, mul, div, rem, band, bor, bxor, shl, shr };

inline status binop(op o, int64_t a, int64_t b, kind k, int64_t &out) {
  const wide wa = to_wide(a, k), wb = to_wide(b, k);
  const uwide ua = static_cast<uwide>(wa), ub = static_cast<uwide>(wb);
  switch (o) {
    case op::add:  return from_wide(static_cast<wide>(ua + ub), k, out);
    case op::sub:  return from_wide(static_cast<wide>(ua - ub), k, out);
    case op::mul:  return from_wide(static_cast<wide>(ua * ub), k, out);
    case op::band: return from_wide(static_cast<wide>(ua & ub), k, out);
    case op::bor:  return from_wide(static_cast<wide>(ua | ub), k, out);
    case op::bxor: return from_wide(static_cast<wide>(ua ^ ub), k, out);
    case op::div:
    case op::rem: {
      if (wb == 0) return status::div_by_zero;
      if (!k.is_unsigned && k.bits <= 64 && wa == min_of(k) && wb == -1) return status::div_overflow;
      // Operands are at most 64-bit magnitudes, so __int128 division cannot overflow here.
      if (k.is_unsigned) return from_wide(static_cast<wide>(o == op::div ? ua / ub : ua % ub), k, out);
      return from_wide(o == op::div ? wa / wb : wa % wb, k, out);
    }
    case op::shl:
    case op::shr: {
      if (wb < 0 || wb >= static_cast<wide>(k.bits)) return status::shift_out_of_range;
      const unsigned n = static_cast<unsigned>(wb);
      if (o == op::shl) return from_wide(static_cast<wide>(ua << n), k, out);
      if (k.is_unsigned) return from_wide(static_cast<wide>(ua >> n), k, out);
      return from_wide(wa >> n, k, out); // arithmetic shift of the sign-extended value
    }
  }
  return status::ok;
}

inline status negate(int64_t a, kind k, int64_t &out) {
  return from_wide(static_cast<wide>(static_cast<uwide>(0) - static_cast<uwide>(to_wide(a, k))), k, out);
}

inline status bit_not(int64_t a, kind k, int64_t &out) {
  return from_wide(static_cast<wide>(~static_cast<uwide>(to_wide(a, k))), k, out);
}

// Converts a canonical constant of type `from` to type `to` like the runtime trunc/sext/zext.
inline status convert(int64_t a, kind from, kind to, int64_t &out) {
  return from_wide(to_wide(a, from), to, out);
}

enum class cmp { eq, ne, lt, le, gt, ge };

inline bool compare(cmp c, int64_t a, int64_t b, kind k) {
  const wide wa = to_wide(a, k), wb = to_wide(b, k);
  switch (c) {
    case cmp::eq: return wa == wb;
    case cmp::ne: return wa != wb;
    case cmp::lt: return wa < wb;
    case cmp::le: return wa <= wb;
    case cmp::gt: return wa > wb;
    case cmp::ge: return wa >= wb;
  }
  return false;
}

inline const char *message(status s) {
  switch (s) {
    case status::div_by_zero:        return "division by zero in constant expression";
    case status::div_overflow:       return "signed division overflow (MIN / -1) in constant expression";
    case status::shift_out_of_range: return "shift count out of range for the operand type in constant expression";
    case status::not_representable:  return "constant out of the supported compile-time range";
    case status::ok:                 break;
  }
  return "";
}

} // namespace ta_comp::ct_int

#endif // TA_COMPILER_CT_INT_HPP
