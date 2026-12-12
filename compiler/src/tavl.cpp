// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "tavl.hpp"

#include <cerrno>
#include <cctype>
#include <cstdlib>
#include <set>

namespace ta_comp {

namespace {

class tavl_parser {
public:
  explicit tavl_parser(const std::string &src, tavl_path_policy paths = nullptr)
      : src_(src), paths_(paths) {}

  tavl_position position() const { return {line_, column_}; }

  bool parse_doc(tavl_value &out_obj, std::string &out_err, bool allow_repeated = false) {
    out_obj = tavl_value::make_object();
    out_obj.position = position();
    std::set<std::string> seen;
    skip_sep_all();
    while (!eof()) {
      const auto key_position = position();
      std::string key;
      if (!parse_key(key)) { out_err = err_; return false; }
      skip_inline_ws();
      if (eof() || peek() != '=') {
        err_ = "tavl: expected '=' after key '" + key + "' at line " + std::to_string(line_);
        out_err = err_;
        return false;
      }
      get(); // '='
      skip_inline_ws();
      tavl_value val;
      if (!parse_field_value(key, val)) { out_err = err_; return false; }
      if (!allow_repeated && !seen.insert(key).second) {
        out_err = "tavl: duplicate key '" + key + "' at line " + std::to_string(line_);
        return false;
      }
      val.key_position = key_position;
      out_obj.fields.push_back({std::move(key), std::move(val)});
      skip_sep_all();
    }
    return true;
  }

private:
  const std::string &src_;
  size_t pos_ = 0;
  uint32_t line_ = 1;
  uint32_t column_ = 1;
  std::string err_;
  tavl_path_policy paths_;
  std::vector<std::string_view> fields_;

  bool eof() const { return pos_ >= src_.size(); }
  char peek(size_t off = 0) const { return (pos_ + off < src_.size()) ? src_[pos_ + off] : '\0'; }
  char get() {
    char c = src_[pos_++];
    if (c == '\n') {
      ++line_;
      column_ = 1;
    } else if ((static_cast<unsigned char>(c) & 0xc0) != 0x80) {
      ++column_;
    }
    return c;
  }

  void skip_comment() {
    if (peek() == '/' && peek(1) == '/') {
      while (!eof() && peek() != '\n') get();
    } else if (peek() == '#') {
      while (!eof() && peek() != '\n') get();
    }
  }

  void skip_inline_ws() {
    while (!eof()) {
      char c = peek();
      if (c == ' ' || c == '\t' || c == '\r') {
        get();
      } else if ((c == '/' && peek(1) == '/') || c == '#') {
        skip_comment();
      } else {
        break;
      }
    }
  }

  void skip_sep_all() {
    while (!eof()) {
      char c = peek();
      if (c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == ',') {
        get();
      } else if ((c == '/' && peek(1) == '/') || c == '#') {
        skip_comment();
      } else {
        break;
      }
    }
  }

  static bool is_ident_start(char c) {
    return std::isalpha(static_cast<unsigned char>(c)) || c == '_';
  }
  static bool is_ident_cont(char c) {
    return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
  }

  bool parse_key(std::string &out) {
    if (eof() || !is_ident_start(peek())) {
      err_ = "tavl: expected identifier key at line " + std::to_string(line_);
      return false;
    }
    size_t start = pos_;
    while (!eof() && is_ident_cont(peek())) get();
    out = src_.substr(start, pos_ - start);
    return true;
  }

  bool parse_string(char quote, std::string &out) {
    get(); // opening quote
    out.clear();
    while (!eof()) {
      char c = get();
      if (c == quote) return true;
      if (c == '\\') {
        if (eof()) { err_ = "tavl: unterminated string escape"; return false; }
        char e = get();
        if (quote == '\'') {
          if (e == '\'' || e == '\\') out.push_back(e);
          else { out.push_back('\\'); out.push_back(e); }
        } else {
          switch (e) {
            case 'n': out.push_back('\n'); break;
            case 't': out.push_back('\t'); break;
            case 'r': out.push_back('\r'); break;
            case '\\': out.push_back('\\'); break;
            case '"': out.push_back('"'); break;
            case '0': out.push_back('\0'); break;
            default: out.push_back(e); break;
          }
        }
      } else {
        out.push_back(c);
      }
    }
    err_ = "tavl: unterminated string literal at line " + std::to_string(line_);
    return false;
  }

  bool parse_object(tavl_value &out) {
    get(); // '{'
    out = tavl_value::make_object();
    std::set<std::string> seen;
    skip_sep_all();
    while (!eof() && peek() != '}') {
      const auto key_position = position();
      std::string key;
      if (!parse_key(key)) return false;
      skip_inline_ws();
      if (eof() || peek() != '=') {
        err_ = "tavl: expected '=' after field '" + key + "' in object at line " + std::to_string(line_);
        return false;
      }
      get(); // '='
      skip_inline_ws();
      tavl_value v;
      if (!parse_field_value(key, v)) return false;
      if (!seen.insert(key).second) {
        err_ = "tavl: duplicate key '" + key + "' in object at line " + std::to_string(line_);
        return false;
      }
      v.key_position = key_position;
      out.fields.push_back({std::move(key), std::move(v)});
      skip_sep_all();
    }
    if (eof() || peek() != '}') {
      err_ = "tavl: expected '}' closing object at line " + std::to_string(line_);
      return false;
    }
    get(); // '}'
    return true;
  }

  bool lookahead_is_named_pair() const {
    size_t i = pos_;
    if (i >= src_.size() || !is_ident_start(src_[i])) return false;
    while (i < src_.size() && is_ident_cont(src_[i])) i++;
    while (i < src_.size() && (src_[i] == ' ' || src_[i] == '\t')) i++;
    return i < src_.size() && src_[i] == '=';
  }

  bool parse_tuple(tavl_value &out) {
    get(); // '('
    out = tavl_value{};
    out.kind = tavl_kind::tuple_v;
    skip_sep_all();
    if (!eof() && peek() == ')') {
      get();
      return true;
    }
    bool named = lookahead_is_named_pair();
    out.is_named_tuple = named;
    std::set<std::string> seen;
    while (!eof() && peek() != ')') {
      if (named) {
        std::string key;
        if (!parse_key(key)) return false;
        skip_inline_ws();
        if (eof() || peek() != '=') {
          err_ = "tavl: expected '=' in named tuple at line " + std::to_string(line_);
          return false;
        }
        get();
        skip_inline_ws();
        tavl_value v;
        if (!parse_value(v)) return false;
        if (!seen.insert(key).second) {
          err_ = "tavl: duplicate key '" + key + "' in tuple at line " + std::to_string(line_);
          return false;
        }
        out.fields.push_back({std::move(key), std::move(v)});
      } else {
        if (lookahead_is_named_pair()) {
          err_ = "tavl: cannot mix positional and named elements in tuple at line " + std::to_string(line_);
          return false;
        }
        tavl_value v;
        if (!parse_value(v)) return false;
        out.elems.push_back(std::move(v));
      }
      skip_sep_all();
    }
    if (eof() || peek() != ')') {
      err_ = "tavl: expected ')' closing tuple at line " + std::to_string(line_);
      return false;
    }
    get(); // ')'
    return true;
  }

  bool parse_array(tavl_value &out, bool paths) {
    get(); // '['
    out = tavl_value{};
    out.kind = tavl_kind::array_v;
    skip_sep_all();
    while (!eof() && peek() != ']') {
      const bool bare_path = paths && path_char(peek());
      tavl_value v;
      if (!parse_value(v, paths ? tavl_path_kind::scalar : tavl_path_kind::none)) return false;
      out.elems.push_back(std::move(v));
      if (bare_path) {
        skip_inline_ws();
        while (peek() == '\n') {
          get();
          skip_inline_ws();
        }
        if (peek() != ',' && peek() != ']') {
          err_ = "tavl: expected ',' or ']' in path array";
          return false;
        }
      }
      skip_sep_all();
    }
    if (eof() || peek() != ']') {
      err_ = "tavl: expected ']' closing array at line " + std::to_string(line_);
      return false;
    }
    get(); // ']'
    return true;
  }

  bool parse_number(tavl_value &out) {
    size_t start = pos_;
    if (peek() == '-' || peek() == '+') get();
    if (peek() == '0' && (peek(1) == 'x' || peek(1) == 'X' ||
                          peek(1) == 'o' || peek(1) == 'O' ||
                          peek(1) == 'b' || peek(1) == 'B')) {
      int base = (peek(1) == 'x' || peek(1) == 'X') ? 16 :
                 (peek(1) == 'o' || peek(1) == 'O') ? 8 : 2;
      bool neg = (src_[start] == '-');
      get(); get(); // 0x / 0o / 0b
      size_t dstart = pos_;
      while (!eof() && (std::isxdigit(static_cast<unsigned char>(peek())) || peek() == '_')) get();
      std::string digits;
      for (size_t i = dstart; i < pos_; ++i) {
        if (src_[i] != '_') digits.push_back(src_[i]);
      }
      if (digits.empty()) {
        err_ = "tavl: invalid radix integer at line " + std::to_string(line_);
        return false;
      }
      char *endp = nullptr;
      errno = 0;
      unsigned long long uv = std::strtoull(digits.c_str(), &endp, base);
      if (errno == ERANGE || !endp || *endp != '\0') {
        err_ = "tavl: invalid integer literal at line " + std::to_string(line_);
        return false;
      }
      const auto bits = static_cast<uint64_t>(uv);
      int64_t iv = static_cast<int64_t>(neg ? uint64_t{0} - bits : bits);
      out = tavl_value::make_int(iv);
      return true;
    }

    bool is_float = false;
    while (!eof() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '_')) get();
    if (peek() == '.') {
      is_float = true;
      get();
      while (!eof() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '_')) get();
    }
    if (peek() == 'e' || peek() == 'E') {
      is_float = true;
      get();
      if (peek() == '+' || peek() == '-') get();
      while (!eof() && std::isdigit(static_cast<unsigned char>(peek()))) get();
    }
    std::string raw;
    for (size_t i = start; i < pos_; ++i) {
      if (src_[i] != '_') raw.push_back(src_[i]);
    }
    char *endp = nullptr;
    if (is_float) {
      double dv = std::strtod(raw.c_str(), &endp);
      if (!endp || *endp != '\0') {
        err_ = "tavl: invalid float literal '" + raw + "' at line " + std::to_string(line_);
        return false;
      }
      out = tavl_value::make_float(dv);
    } else {
      errno = 0;
      long long iv = std::strtoll(raw.c_str(), &endp, 10);
      if (errno == ERANGE || !endp || *endp != '\0') {
        err_ = "tavl: invalid integer literal '" + raw + "' at line " + std::to_string(line_);
        return false;
      }
      out = tavl_value::make_int(static_cast<int64_t>(iv));
    }
    return true;
  }

  bool parse_field_value(std::string_view key, tavl_value &out) {
    if (!paths_) return parse_value(out);
    fields_.push_back(key);
    const bool ok = parse_value(out, paths_(fields_));
    fields_.pop_back();
    return ok;
  }

  static bool path_char(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '.' || c == '_' || c == '-';
  }

  bool parse_path(tavl_value &out) {
    std::string path;
    while (true) {
      while (path_char(peek())) path += get();
      size_t space = 0;
      while (peek(space) == ' ' || peek(space) == '\t') ++space;
      if (peek(space) != '/' || peek(space + 1) == '/') break;
      for (size_t i = 0; i < space; ++i) get();
      path += get();
      while (peek() == ' ' || peek() == '\t') get();
      if (!path_char(peek())) {
        err_ = "tavl: expected path segment after '/'";
        return false;
      }
    }
    out = tavl_value::make_str(std::move(path));
    return true;
  }

  bool parse_value(tavl_value &out, tavl_path_kind paths = tavl_path_kind::none) {
    const auto start = position();
    if (!parse_value_impl(out, paths)) return false;
    out.position = start;
    return true;
  }

  bool parse_value_impl(tavl_value &out, tavl_path_kind paths) {
    if (eof()) {
      err_ = "tavl: unexpected end of input expecting value at line " + std::to_string(line_);
      return false;
    }
    char c = peek();
    if (c == '{') return parse_object(out);
    if (c == '(') return parse_tuple(out);
    if (c == '[') return parse_array(out, paths == tavl_path_kind::array);
    if (c == '"' || c == '\'') {
      std::string s;
      if (!parse_string(c, s)) return false;
      out = tavl_value::make_str(std::move(s));
      return true;
    }
    if (paths == tavl_path_kind::scalar && path_char(c)) return parse_path(out);
    if (std::isdigit(static_cast<unsigned char>(c)) ||
        ((c == '-' || c == '+') && (std::isdigit(static_cast<unsigned char>(peek(1))) || peek(1) == '.')) ||
        (c == '.' && std::isdigit(static_cast<unsigned char>(peek(1))))) {
      return parse_number(out);
    }
    if (is_ident_start(c)) {
      size_t start = pos_;
      while (!eof() && (is_ident_cont(peek()) || peek() == '.' || peek() == '-')) get();
      std::string word = src_.substr(start, pos_ - start);
      if (word == "true" || word == "TRUE") { out = tavl_value::make_bool(true); return true; }
      if (word == "false" || word == "FALSE") { out = tavl_value::make_bool(false); return true; }
      // Bare identifier value (e.g. palette = [red, green, blue] or mode = release) -> string
      out = tavl_value::make_str(std::move(word));
      return true;
    }
    err_ = std::string("tavl: unexpected character '") + c + "' at line " + std::to_string(line_);
    return false;
  }
};

bool tavl_types_compatible(const tavl_value &a, const tavl_value &b) {
  if (a.kind != b.kind) return false;
  if (a.kind == tavl_kind::tuple_v) {
    if (a.is_named_tuple != b.is_named_tuple) return false;
    if (a.is_named_tuple) {
      if (a.fields.size() != b.fields.size()) return false;
      for (size_t i = 0; i < a.fields.size(); ++i) {
        if (a.fields[i].first != b.fields[i].first ||
            !tavl_types_compatible(a.fields[i].second, b.fields[i].second)) {
          return false;
        }
      }
    } else {
      if (a.elems.size() != b.elems.size()) return false;
      for (size_t i = 0; i < a.elems.size(); ++i) {
        if (!tavl_types_compatible(a.elems[i], b.elems[i])) return false;
      }
    }
  } else if (a.kind == tavl_kind::array_v) {
    // Compatible if same element kind (or either empty)
    if (!a.elems.empty() && !b.elems.empty()) {
      return tavl_types_compatible(a.elems[0], b.elems[0]);
    }
  }
  return true;
}

} // namespace

bool parse_tavl_document(const std::string &src, tavl_value &out_obj, std::string &out_err) {
  tavl_parser p(src);
  return p.parse_doc(out_obj, out_err);
}

bool parse_tavl_assignments(const std::string &src, tavl_value &out, std::string &error,
                            tavl_position &position, tavl_path_policy paths) {
  tavl_parser p(src, paths);
  const bool ok = p.parse_doc(out, error, true);
  position = p.position();
  return ok;
}

bool merge_tavl_objects(tavl_value &dst, const tavl_value &src,
                        const std::set<std::string> &reserved_keys,
                        std::string &out_err) {
  if (dst.kind != tavl_kind::object_v || src.kind != tavl_kind::object_v) {
    out_err = "tavl: merge requires object values";
    return false;
  }
  for (const auto &[k, v] : src.fields) {
    if (reserved_keys.count(k)) {
      out_err = "cannot override compiler-reserved ta::build field '" + k + "'";
      return false;
    }
    bool found = false;
    for (auto &[dk, dv] : dst.fields) {
      if (dk == k) {
        found = true;
        if (dv.kind == tavl_kind::object_v && v.kind == tavl_kind::object_v) {
          if (!merge_tavl_objects(dv, v, {}, out_err)) return false;
        } else if (!tavl_types_compatible(dv, v)) {
          out_err = "conflicting types for ta::build field '" + k + "'";
          return false;
        } else {
          dv = v; // last wins
        }
        break;
      }
    }
    if (!found) {
      dst.fields.push_back({k, v});
    }
  }
  return true;
}

} // namespace ta_comp
