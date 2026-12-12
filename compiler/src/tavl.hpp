// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_TAVL_HPP
#define TA_COMPILER_TAVL_HPP

#include <cstdint>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace ta_comp {

enum class tavl_kind {
  bool_v,
  int_v,
  float_v,
  str_v,
  tuple_v,
  object_v,
  array_v
};

struct tavl_position {
  uint32_t line = 0;
  uint32_t column = 0;
};

struct tavl_value {
  tavl_kind kind = tavl_kind::object_v;
  bool bool_val = false;
  int64_t int_val = 0;
  double float_val = 0.0;
  std::string str_val;
  bool is_named_tuple = false;
  std::vector<std::pair<std::string, tavl_value>> fields; // for object_v and named tuple_v
  std::vector<tavl_value> elems;                          // for positional tuple_v and array_v
  tavl_position position;
  tavl_position key_position;

  static tavl_value make_bool(bool b) {
    tavl_value v;
    v.kind = tavl_kind::bool_v;
    v.bool_val = b;
    return v;
  }
  static tavl_value make_int(int64_t i) {
    tavl_value v;
    v.kind = tavl_kind::int_v;
    v.int_val = i;
    return v;
  }
  static tavl_value make_float(double d) {
    tavl_value v;
    v.kind = tavl_kind::float_v;
    v.float_val = d;
    return v;
  }
  static tavl_value make_str(std::string s) {
    tavl_value v;
    v.kind = tavl_kind::str_v;
    v.str_val = std::move(s);
    return v;
  }
  static tavl_value make_object() {
    tavl_value v;
    v.kind = tavl_kind::object_v;
    return v;
  }
};

// Parse a TAVL document (top-level sequence of `key = value` pairs) into an object.
// Rejects duplicate keys within the same document/block.
bool parse_tavl_document(const std::string &src, tavl_value &out_obj, std::string &out_err);

enum class tavl_path_kind { none, scalar, array };
using tavl_path_policy = tavl_path_kind (*)(std::span<const std::string_view> fields);

// Keep top-level assignments in source order, including repeated section markers.
bool parse_tavl_assignments(const std::string &src, tavl_value &out, std::string &error,
                            tavl_position &position, tavl_path_policy paths);

// Merge `src` object into `dst` object:
//   - Any key in `reserved_keys` -> error.
//   - Same key, both `object_v` -> deep recursive merge.
//   - Same key, different type/shape -> error.
//   - Same key, compatible scalar/tuple/array -> last wins (override).
bool merge_tavl_objects(tavl_value &dst, const tavl_value &src,
                        const std::set<std::string> &reserved_keys,
                        std::string &out_err);

} // namespace ta_comp

#endif // TA_COMPILER_TAVL_HPP
