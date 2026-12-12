// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "lexer.hpp"

#include <cctype>
#include <cerrno>
#include <cmath>
#include <cstdlib>
#include <unordered_map>

namespace ta_comp {

namespace {

bool triggers_asi(token_kind k) {
  switch (k) {
    case token_kind::ident:
    case token_kind::int_lit:
    case token_kind::float_lit:
    case token_kind::string_lit:
    case token_kind::char_lit:
    case token_kind::kw_true:
    case token_kind::kw_false:
    case token_kind::kw_null:
    case token_kind::kw_return:
    case token_kind::kw_break:
    case token_kind::kw_continue:
    case token_kind::kw_self:
    case token_kind::kw_this:
    case token_kind::kw_any:
    case token_kind::kw_type:
    case token_kind::kw_vatypes:
    case token_kind::kw_default:
    case token_kind::kw_delete:
    case token_kind::rparen:
    case token_kind::rbrace:
    case token_kind::rbracket:
      return true;
    default:
      return false;
  }
}

const std::unordered_map<std::string, token_kind> &keyword_map() {
  static const std::unordered_map<std::string, token_kind> kw = {
    {"module", token_kind::kw_module},
    {"import", token_kind::kw_import},
    {"mod", token_kind::kw_mod},
    {"using", token_kind::kw_using},
    {"namespace", token_kind::kw_namespace},
    {"export", token_kind::kw_export},
    {"abi", token_kind::kw_abi},
    {"as", token_kind::kw_as},
    {"fn", token_kind::kw_fn},
    {"ctor", token_kind::kw_ctor},
    {"dtor", token_kind::kw_dtor},
    {"copy", token_kind::kw_copy},
    {"swap", token_kind::kw_swap},
    {"default", token_kind::kw_default},
    {"delete", token_kind::kw_delete},
    {"class", token_kind::kw_class},
    {"union", token_kind::kw_union},
    {"interface", token_kind::kw_interface},
    {"from", token_kind::kw_from},
    {"impl", token_kind::kw_impl},
    {"mut", token_kind::kw_mut},
    {"ref", token_kind::kw_ref},
    {"move", token_kind::kw_move},
    {"const", token_kind::kw_const},
    {"static", token_kind::kw_static},
    {"unsafe", token_kind::kw_unsafe},
    {"fn_ptr", token_kind::kw_fn_ptr},
    {"any", token_kind::kw_any},
    {"type", token_kind::kw_type},
    {"meta", token_kind::kw_meta},
    {"enum", token_kind::kw_enum},
    {"pure", token_kind::kw_pure},
    {"vaargs", token_kind::kw_vaargs},
    {"vatypes", token_kind::kw_vatypes},
    {"match", token_kind::kw_match},
    {"is", token_kind::kw_is},
    {"array", token_kind::kw_array},
    {"error", token_kind::kw_error},
    {"variant", token_kind::kw_variant},
    {"view", token_kind::kw_view},
    {"unique", token_kind::kw_unique},
    {"shared", token_kind::kw_shared},
    {"runtime", token_kind::kw_runtime},
    {"if", token_kind::kw_if},
    {"else", token_kind::kw_else},
    {"or", token_kind::kw_or},
    {"while", token_kind::kw_while},
    {"for", token_kind::kw_for},
    {"do", token_kind::kw_do},
    {"with", token_kind::kw_with},
    {"return", token_kind::kw_return},
    {"break", token_kind::kw_break},
    {"continue", token_kind::kw_continue},
    {"defer", token_kind::kw_defer},
    {"errdefer", token_kind::kw_errdefer},
    {"true", token_kind::kw_true},
    {"false", token_kind::kw_false},
    {"null", token_kind::kw_null},
    {"self", token_kind::kw_self},
    {"this", token_kind::kw_this},
    {"test", token_kind::kw_test}
  };
  return kw;
}

bool is_ident_start(char c) {
  return std::isalpha(static_cast<unsigned char>(c)) || c == '_';
}

bool is_ident_cont(char c) {
  return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
}

} // namespace

const char *token_kind_name(token_kind k) {
  switch (k) {
    case token_kind::eof: return "EOF";
    case token_kind::semi: return "';'";
    case token_kind::ident: return "identifier";
    case token_kind::int_lit: return "integer";
    case token_kind::float_lit: return "float";
    case token_kind::string_lit: return "string";
    case token_kind::char_lit: return "char";
    case token_kind::kw_module: return "'module'";
    case token_kind::kw_import: return "'import'";
    case token_kind::kw_mod: return "'mod'";
    case token_kind::kw_using: return "'using'";
    case token_kind::kw_namespace: return "'namespace'";
    case token_kind::kw_export: return "'export'";
    case token_kind::kw_abi: return "'abi'";
    case token_kind::kw_as: return "'as'";
    case token_kind::kw_fn: return "'fn'";
    case token_kind::kw_ctor: return "'ctor'";
    case token_kind::kw_dtor: return "'dtor'";
    case token_kind::kw_copy: return "'copy'";
    case token_kind::kw_swap: return "'swap'";
    case token_kind::kw_default: return "'default'";
    case token_kind::kw_delete: return "'delete'";
    case token_kind::kw_class: return "'class'";
    case token_kind::kw_union: return "'union'";
    case token_kind::kw_interface: return "'interface'";
    case token_kind::kw_from: return "'from'";
    case token_kind::kw_impl: return "'impl'";
    case token_kind::kw_mut: return "'mut'";
    case token_kind::kw_ref: return "'ref'";
    case token_kind::kw_move: return "'move'";
    case token_kind::kw_const: return "'const'";
    case token_kind::kw_static: return "'static'";
    case token_kind::kw_unsafe: return "'unsafe'";
    case token_kind::kw_fn_ptr: return "'fn_ptr'";
    case token_kind::kw_any: return "'any'";
    case token_kind::kw_type: return "'type'";
    case token_kind::kw_meta: return "'meta'";
    case token_kind::kw_enum: return "'enum'";
    case token_kind::kw_pure: return "'pure'";
    case token_kind::kw_vaargs: return "'vaargs'";
    case token_kind::kw_vatypes: return "'vatypes'";
    case token_kind::kw_match: return "'match'";
    case token_kind::kw_is: return "'is'";
    case token_kind::kw_array: return "'array'";
    case token_kind::kw_error: return "'error'";
    case token_kind::kw_variant: return "'variant'";
    case token_kind::kw_view: return "'view'";
    case token_kind::kw_unique: return "'unique'";
    case token_kind::kw_shared: return "'shared'";
    case token_kind::kw_runtime: return "'runtime'";
    case token_kind::kw_if: return "'if'";
    case token_kind::kw_else: return "'else'";
    case token_kind::kw_or: return "'or'";
    case token_kind::kw_while: return "'while'";
    case token_kind::kw_for: return "'for'";
    case token_kind::kw_do: return "'do'";
    case token_kind::kw_with: return "'with'";
    case token_kind::kw_return: return "'return'";
    case token_kind::kw_break: return "'break'";
    case token_kind::kw_continue: return "'continue'";
    case token_kind::kw_defer: return "'defer'";
    case token_kind::kw_errdefer: return "'errdefer'";
    case token_kind::kw_true: return "'true'";
    case token_kind::kw_false: return "'false'";
    case token_kind::kw_null: return "'null'";
    case token_kind::kw_self: return "'self'";
    case token_kind::kw_this: return "'this'";
    case token_kind::kw_test: return "'test'";
    case token_kind::lparen: return "'('";
    case token_kind::rparen: return "')'";
    case token_kind::lbrace: return "'{'";
    case token_kind::rbrace: return "'}'";
    case token_kind::lbracket: return "'['";
    case token_kind::rbracket: return "']'";
    case token_kind::comma: return "','";
    case token_kind::colon: return "':'";
    case token_kind::colon_colon: return "'::'";
    case token_kind::colon_eq: return "':='";
    case token_kind::dot: return "'.'";
    case token_kind::dot_dot: return "'..'";
    case token_kind::dot_dot_eq: return "'..='";
    case token_kind::dot_dot_dot: return "'...'";
    case token_kind::eq: return "'='";
    case token_kind::eq_eq: return "'=='";
    case token_kind::bang: return "'!'";
    case token_kind::bang_eq: return "'!='";
    case token_kind::tilde: return "'~'";
    case token_kind::question: return "'?'";
    case token_kind::lt: return "'<'";
    case token_kind::lt_eq: return "'<='";
    case token_kind::gt: return "'>'";
    case token_kind::gt_eq: return "'>='";
    case token_kind::plus: return "'+'";
    case token_kind::plus_eq: return "'+='";
    case token_kind::minus: return "'-'";
    case token_kind::minus_eq: return "'-='";
    case token_kind::star: return "'*'";
    case token_kind::star_eq: return "'*='";
    case token_kind::slash: return "'/'";
    case token_kind::slash_eq: return "'/='";
    case token_kind::percent: return "'%'";
    case token_kind::percent_eq: return "'%='";
    case token_kind::amp: return "'&'";
    case token_kind::amp_eq: return "'&='";
    case token_kind::amp_amp: return "'&&'";
    case token_kind::pipe: return "'|'";
    case token_kind::pipe_eq: return "'|='";
    case token_kind::pipe_pipe: return "'||'";
    case token_kind::caret: return "'^'";
    case token_kind::caret_eq: return "'^='";
    case token_kind::shl: return "'<<'";
    case token_kind::shl_eq: return "'<<='";
    case token_kind::shr: return "'>>'";
    case token_kind::shr_eq: return "'>>='";
  }
  return "token";
}

static bool validate_utf8_source(const std::string &src, std::string &err_out) {
  size_t i = 0;
  uint32_t line = 1, col = 1;
  while (i < src.size()) {
    uint8_t b0 = static_cast<uint8_t>(src[i]);
    if (b0 < 0x80u) {
      if (b0 == '\n') { line++; col = 1; } else { col++; }
      i++;
      continue;
    }
    uint32_t cp = 0;
    size_t need = 0;
    uint32_t min_cp = 0;
    if ((b0 & 0xE0u) == 0xC0u) { cp = b0 & 0x1Fu; need = 2; min_cp = 0x80u; }
    else if ((b0 & 0xF0u) == 0xE0u) { cp = b0 & 0x0Fu; need = 3; min_cp = 0x800u; }
    else if ((b0 & 0xF8u) == 0xF0u) { cp = b0 & 0x07u; need = 4; min_cp = 0x10000u; }
    else {
      err_out = std::to_string(line) + ":" + std::to_string(col) + ": invalid UTF-8 lead byte in source file";
      return false;
    }
    if (i + need > src.size()) {
      err_out = std::to_string(line) + ":" + std::to_string(col) + ": truncated UTF-8 sequence in source file";
      return false;
    }
    for (size_t k = 1; k < need; ++k) {
      uint8_t bk = static_cast<uint8_t>(src[i + k]);
      if ((bk & 0xC0u) != 0x80u) {
        err_out = std::to_string(line) + ":" + std::to_string(col) + ": invalid UTF-8 continuation byte";
        return false;
      }
      cp = (cp << 6) | (bk & 0x3Fu);
    }
    if (cp < min_cp || cp > 0x10FFFFu || (cp >= 0xD800u && cp <= 0xDFFFu)) {
      err_out = std::to_string(line) + ":" + std::to_string(col) + ": invalid Unicode scalar value in UTF-8 source";
      return false;
    }
    i += need;
    col++;
  }
  return true;
}

static void append_utf8_cp(std::string &out, uint32_t cp) {
  if (cp <= 0x7Fu) {
    out.push_back(static_cast<char>(cp));
  } else if (cp <= 0x7FFu) {
    out.push_back(static_cast<char>(0xC0u | (cp >> 6)));
    out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
  } else if (cp <= 0xFFFFu) {
    out.push_back(static_cast<char>(0xE0u | (cp >> 12)));
    out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
    out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
  } else {
    out.push_back(static_cast<char>(0xF0u | (cp >> 18)));
    out.push_back(static_cast<char>(0x80u | ((cp >> 12) & 0x3Fu)));
    out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
    out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
  }
}

static bool is_raw_str_prefix(const std::string &pfx) {
  return pfx == "r" || pfx == "rc" || pfx == "rc8" || pfx == "rc16" || pfx == "rc32";
}

lex_result lex_source(const std::string &src, uint32_t file_id) {
  lex_result res;
  if (!validate_utf8_source(src, res.error)) {
    return res;
  }
  size_t i = 0;
  uint32_t line = 1;
  uint32_t col = 1;
  int paren_depth = 0;

  auto peek = [&](size_t off = 0) -> char {
    return (i + off < src.size()) ? src[i + off] : '\0';
  };
  auto advance = [&]() -> char {
    char c = src[i++];
    if (c == '\n') {
      line++;
      col = 1;
    } else {
      col++;
    }
    return c;
  };
  auto emit_virtual_semi = [&](source_loc loc) {
    if (paren_depth == 0 && !res.tokens.empty() && triggers_asi(res.tokens.back().kind)) {
      token t;
      t.kind = token_kind::semi;
      t.text = ";";
      t.loc = loc;
      t.is_virtual_semi = true;
      res.tokens.push_back(std::move(t));
    }
  };

  while (i < src.size()) {
    char c = peek();
    source_loc loc{line, col, file_id};

    if (c == ' ' || c == '\t' || c == '\r') {
      advance();
      continue;
    }
    if (c == '\n') {
      emit_virtual_semi(loc);
      advance();
      continue;
    }

    // Line comment
    if (c == '/' && peek(1) == '/') {
      while (i < src.size() && peek() != '\n') advance();
      continue;
    }

    // Block comment
    if (c == '/' && peek(1) == '*') {
      advance();
      advance();
      bool closed = false;
      while (i < src.size()) {
        if (peek() == '*' && peek(1) == '/') {
          advance();
          advance();
          closed = true;
          break;
        }
        advance();
      }
      if (!closed) {
        res.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) +
                    ": unterminated block comment";
        return res;
      }
      continue;
    }

    auto lex_quoted_lit = [&](char quote, const std::string &prefix, source_loc lloc) -> bool {
      bool is_char = (quote == '\'');
      bool is_raw = !is_char && is_raw_str_prefix(prefix);
      advance(); // opening quote
      std::string val;
      bool closed = false;
      auto read_hex_digits = [&](int n, uint32_t &out_v) -> bool {
        out_v = 0;
        for (int k = 0; k < n; ++k) {
          if (i >= src.size() || !std::isxdigit(static_cast<unsigned char>(peek()))) return false;
          char h = advance();
          uint32_t d = (h >= '0' && h <= '9') ? static_cast<uint32_t>(h - '0')
                       : (h >= 'a' && h <= 'f') ? static_cast<uint32_t>(h - 'a' + 10)
                                                : static_cast<uint32_t>(h - 'A' + 10);
          out_v = (out_v << 4) | d;
        }
        return true;
      };
      while (i < src.size()) {
        char sc = advance();
        if (sc == quote) {
          closed = true;
          break;
        }
        if (sc == '\\') {
          if (i >= src.size()) break;
          if (is_raw) {
            char nxt = peek();
            if (nxt == quote || nxt == '\\') {
              val.push_back(advance());
            } else {
              val.push_back('\\');
            }
            continue;
          }
          char esc = advance();
          switch (esc) {
            case 'n': val.push_back('\n'); break;
            case 'r': val.push_back('\r'); break;
            case 't': val.push_back('\t'); break;
            case 'a': val.push_back('\a'); break;
            case 'b': val.push_back('\b'); break;
            case 'f': val.push_back('\f'); break;
            case 'v': val.push_back('\v'); break;
            case '"': val.push_back('"'); break;
            case '\'': val.push_back('\''); break;
            case '\\': val.push_back('\\'); break;
            case '0': val.push_back('\0'); break;
            case 'x': {
              uint32_t hv = 0;
              if (!read_hex_digits(2, hv)) {
                res.error = std::to_string(lloc.line) + ":" + std::to_string(lloc.col) +
                            ": invalid \\xHH hex escape";
                return false;
              }
              val.push_back(static_cast<char>(hv));
              break;
            }
            case 'u':
            case 'U': {
              uint32_t cp = 0;
              int nd = (esc == 'u') ? 4 : 8;
              if (!read_hex_digits(nd, cp) || cp > 0x10FFFFu || (cp >= 0xD800u && cp <= 0xDFFFu)) {
                res.error = std::to_string(lloc.line) + ":" + std::to_string(lloc.col) +
                            ": invalid Unicode escape";
                return false;
              }
              append_utf8_cp(val, cp);
              break;
            }
            default:
              res.error = std::to_string(lloc.line) + ":" + std::to_string(lloc.col) +
                          ": unknown string/char escape '\\" + std::string(1, esc) + "'";
              return false;
          }
        } else {
          val.push_back(sc);
        }
      }
      if (!closed) {
        res.error = std::to_string(lloc.line) + ":" + std::to_string(lloc.col) +
                    (is_char ? ": unterminated char literal" : ": unterminated string literal");
        return false;
      }
      token t;
      t.kind = is_char ? token_kind::char_lit : token_kind::string_lit;
      t.text = std::move(val);
      t.loc = lloc;
      t.lit_prefix = prefix;
      if (is_char) {
        // Decode strictly 1 Unicode scalar value (or 1 raw byte for \xHH)
        if (t.text.empty()) {
          res.error = std::to_string(lloc.line) + ":" + std::to_string(lloc.col) +
                      ": empty char literal";
          return false;
        }
        uint8_t b0 = static_cast<uint8_t>(t.text[0]);
        uint32_t cp = 0;
        size_t clen = 1;
        if (b0 < 0x80u) {
          cp = b0;
          clen = 1;
        } else if ((b0 & 0xE0u) == 0xC0u && t.text.size() >= 2) {
          cp = ((b0 & 0x1Fu) << 6) | (static_cast<uint8_t>(t.text[1]) & 0x3Fu);
          clen = 2;
        } else if ((b0 & 0xF0u) == 0xE0u && t.text.size() >= 3) {
          cp = ((b0 & 0x0Fu) << 12) | ((static_cast<uint8_t>(t.text[1]) & 0x3Fu) << 6) |
               (static_cast<uint8_t>(t.text[2]) & 0x3Fu);
          clen = 3;
        } else if ((b0 & 0xF8u) == 0xF0u && t.text.size() >= 4) {
          cp = ((b0 & 0x07u) << 18) | ((static_cast<uint8_t>(t.text[1]) & 0x3Fu) << 12) |
               ((static_cast<uint8_t>(t.text[2]) & 0x3Fu) << 6) |
               (static_cast<uint8_t>(t.text[3]) & 0x3Fu);
          clen = 4;
        } else if (t.text.size() == 1) {
          cp = b0; // raw \x80..\xFF byte
          clen = 1;
        } else {
          res.error = std::to_string(lloc.line) + ":" + std::to_string(lloc.col) +
                      ": invalid UTF-8 in char literal";
          return false;
        }
        if (clen != t.text.size()) {
          res.error = std::to_string(lloc.line) + ":" + std::to_string(lloc.col) +
                      ": char literal must contain exactly one character";
          return false;
        }
        t.int_val = cp;
      }
      res.tokens.push_back(std::move(t));
      return true;
    };

    // String or char literal
    if (c == '"' || c == '\'') {
      if (!lex_quoted_lit(c, "", loc)) return res;
      continue;
    }

    // Number literal (int or float, supports 0x hex and _ separators)
    if (std::isdigit(static_cast<unsigned char>(c))) {
      std::string raw;
      bool is_hex = (c == '0' && (peek(1) == 'x' || peek(1) == 'X'));
      bool is_float = false;
      if (is_hex) {
        raw.push_back(advance());
        raw.push_back(advance());
        while (i < src.size() && (std::isxdigit(static_cast<unsigned char>(peek())) || peek() == '_')) {
          char d = advance();
          if (d != '_') raw.push_back(d);
        }
      } else {
        while (i < src.size() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '_')) {
          char d = advance();
          if (d != '_') raw.push_back(d);
        }
        if (peek() == '.' && std::isdigit(static_cast<unsigned char>(peek(1)))) {
          is_float = true;
          raw.push_back(advance());
          while (i < src.size() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '_')) {
            char d = advance();
            if (d != '_') raw.push_back(d);
          }
        }
        // An exponent: `1e10`, `2.5E-3`.
        const size_t sign = (peek(1) == '+' || peek(1) == '-') ? 1u : 0u;
        if ((peek() == 'e' || peek() == 'E') && std::isdigit(static_cast<unsigned char>(peek(1 + sign)))) {
          is_float = true;
          raw.push_back(advance());
          if (sign) raw.push_back(advance());
          while (i < src.size() && (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '_')) {
            char d = advance();
            if (d != '_') raw.push_back(d);
          }
        }
      }
      token t;
      t.loc = loc;
      t.text = raw;
      if (is_float) {
        t.kind = token_kind::float_lit;
        t.float_val = std::strtod(raw.c_str(), nullptr);
        if (std::isinf(t.float_val)) {
          res.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) +
                      ": float literal " + raw + " exceeds f64";
          return res;
        }
      } else {
        t.kind = token_kind::int_lit;
        errno = 0;
        t.int_val = std::strtoull(raw.c_str(), nullptr, is_hex ? 16 : 10);
        if (errno == ERANGE) {
          res.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) +
                      ": integer literal " + raw + " exceeds 64 bits";
          return res;
        }
      }
      res.tokens.push_back(std::move(t));
      continue;
    }

    // Identifier / keyword (or prefixed string/char literal like `c8"..."`, `r"..."`, `c32'😀'`)
    if (is_ident_start(c)) {
      std::string id;
      while (i < src.size() && is_ident_cont(peek())) {
        id.push_back(advance());
      }
      if (peek() == '"' || peek() == '\'') {
        if (!lex_quoted_lit(peek(), id, loc)) return res;
        continue;
      }
      const auto &km = keyword_map();
      auto it = km.find(id);
      token_kind kind = (it != km.end()) ? it->second : token_kind::ident;
      res.tokens.push_back({kind, std::move(id), 0, 0.0, loc, false, ""});
      continue;
    }

    // Multi-char and single-char punctuation
    auto push_tok = [&](token_kind k, const char *txt, int n) {
      for (int k_i = 0; k_i < n; ++k_i) advance();
      res.tokens.push_back({k, txt, 0, 0.0, loc, false, ""});
    };

    char n1 = peek(1);
    char n2 = peek(2);

    if (c == '.' && n1 == '.' && n2 == '.') { push_tok(token_kind::dot_dot_dot, "...", 3); continue; }
    if (c == '.' && n1 == '.' && n2 == '=') { push_tok(token_kind::dot_dot_eq, "..=", 3); continue; }
    if (c == '.' && n1 == '.') { push_tok(token_kind::dot_dot, "..", 2); continue; }
    if (c == ':' && n1 == ':') { push_tok(token_kind::colon_colon, "::", 2); continue; }
    if (c == ':' && n1 == '=') { push_tok(token_kind::colon_eq, ":=", 2); continue; }
    if (c == '=' && n1 == '=') { push_tok(token_kind::eq_eq, "==", 2); continue; }
    if (c == '!' && n1 == '=') { push_tok(token_kind::bang_eq, "!=", 2); continue; }
    if (c == '<' && n1 == '<' && n2 == '=') { push_tok(token_kind::shl_eq, "<<=", 3); continue; }
    if (c == '>' && n1 == '>' && n2 == '=') { push_tok(token_kind::shr_eq, ">>=", 3); continue; }
    if (c == '<' && n1 == '=') { push_tok(token_kind::lt_eq, "<=", 2); continue; }
    if (c == '<' && n1 == '<') { push_tok(token_kind::shl, "<<", 2); continue; }
    if (c == '>' && n1 == '=') { push_tok(token_kind::gt_eq, ">=", 2); continue; }
    if (c == '>' && n1 == '>') { push_tok(token_kind::shr, ">>", 2); continue; }
    if (c == '+' && n1 == '=') { push_tok(token_kind::plus_eq, "+=", 2); continue; }
    if (c == '-' && n1 == '=') { push_tok(token_kind::minus_eq, "-=", 2); continue; }
    if (c == '*' && n1 == '=') { push_tok(token_kind::star_eq, "*=", 2); continue; }
    if (c == '/' && n1 == '=') { push_tok(token_kind::slash_eq, "/=", 2); continue; }
    if (c == '%' && n1 == '=') { push_tok(token_kind::percent_eq, "%=", 2); continue; }
    if (c == '&' && n1 == '=') { push_tok(token_kind::amp_eq, "&=", 2); continue; }
    if (c == '|' && n1 == '=') { push_tok(token_kind::pipe_eq, "|=", 2); continue; }
    if (c == '^' && n1 == '=') { push_tok(token_kind::caret_eq, "^=", 2); continue; }
    if (c == '&' && n1 == '&') { push_tok(token_kind::amp_amp, "&&", 2); continue; }
    if (c == '|' && n1 == '|') { push_tok(token_kind::pipe_pipe, "||", 2); continue; }

    switch (c) {
      case ';': push_tok(token_kind::semi, ";", 1); break;
      case '(': paren_depth++; push_tok(token_kind::lparen, "(", 1); break;
      case ')': if (paren_depth > 0) paren_depth--; push_tok(token_kind::rparen, ")", 1); break;
      case '{': push_tok(token_kind::lbrace, "{", 1); break;
      case '}': push_tok(token_kind::rbrace, "}", 1); break;
      case '[': push_tok(token_kind::lbracket, "[", 1); break;
      case ']': push_tok(token_kind::rbracket, "]", 1); break;
      case ',': push_tok(token_kind::comma, ",", 1); break;
      case ':': push_tok(token_kind::colon, ":", 1); break;
      case '.': push_tok(token_kind::dot, ".", 1); break;
      case '=': push_tok(token_kind::eq, "=", 1); break;
      case '!': push_tok(token_kind::bang, "!", 1); break;
      case '~': push_tok(token_kind::tilde, "~", 1); break;
      case '?': push_tok(token_kind::question, "?", 1); break;
      case '<': push_tok(token_kind::lt, "<", 1); break;
      case '>': push_tok(token_kind::gt, ">", 1); break;
      case '+': push_tok(token_kind::plus, "+", 1); break;
      case '-': push_tok(token_kind::minus, "-", 1); break;
      case '*': push_tok(token_kind::star, "*", 1); break;
      case '/': push_tok(token_kind::slash, "/", 1); break;
      case '%': push_tok(token_kind::percent, "%", 1); break;
      case '&': push_tok(token_kind::amp, "&", 1); break;
      case '|': push_tok(token_kind::pipe, "|", 1); break;
      case '^': push_tok(token_kind::caret, "^", 1); break;
      default:
        res.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) +
                    ": unexpected character '" + std::string(1, c) + "'";
        return res;
    }
  }

  emit_virtual_semi({line, col, file_id});
  res.tokens.push_back({token_kind::eof, "", 0, 0.0, {line, col, file_id}, false, ""});
  return res;
}

} // namespace ta_comp
