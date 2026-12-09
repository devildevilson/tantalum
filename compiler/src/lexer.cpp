// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "lexer.hpp"

#include <cctype>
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
    case token_kind::kw_true:
    case token_kind::kw_false:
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
    {"interface", token_kind::kw_interface},
    {"from", token_kind::kw_from},
    {"impl", token_kind::kw_impl},
    {"mut", token_kind::kw_mut},
    {"move", token_kind::kw_move},
    {"const", token_kind::kw_const},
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
    {"while", token_kind::kw_while},
    {"for", token_kind::kw_for},
    {"do", token_kind::kw_do},
    {"with", token_kind::kw_with},
    {"return", token_kind::kw_return},
    {"break", token_kind::kw_break},
    {"continue", token_kind::kw_continue},
    {"true", token_kind::kw_true},
    {"false", token_kind::kw_false},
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
    case token_kind::kw_interface: return "'interface'";
    case token_kind::kw_from: return "'from'";
    case token_kind::kw_impl: return "'impl'";
    case token_kind::kw_mut: return "'mut'";
    case token_kind::kw_move: return "'move'";
    case token_kind::kw_const: return "'const'";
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
    case token_kind::kw_while: return "'while'";
    case token_kind::kw_for: return "'for'";
    case token_kind::kw_do: return "'do'";
    case token_kind::kw_with: return "'with'";
    case token_kind::kw_return: return "'return'";
    case token_kind::kw_break: return "'break'";
    case token_kind::kw_continue: return "'continue'";
    case token_kind::kw_true: return "'true'";
    case token_kind::kw_false: return "'false'";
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
    case token_kind::percent: return "'%'";
    case token_kind::amp: return "'&'";
    case token_kind::amp_eq: return "'&='";
    case token_kind::amp_amp: return "'&&'";
    case token_kind::pipe: return "'|'";
    case token_kind::pipe_eq: return "'|='";
    case token_kind::pipe_pipe: return "'||'";
    case token_kind::caret: return "'^'";
    case token_kind::caret_eq: return "'^='";
    case token_kind::shl: return "'<<'";
    case token_kind::shr: return "'>>'";
  }
  return "token";
}

lex_result lex_source(const std::string &src) {
  lex_result res;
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
    source_loc loc{line, col};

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

    // String literal
    if (c == '"') {
      advance();
      std::string val;
      bool closed = false;
      while (i < src.size()) {
        char sc = advance();
        if (sc == '"') {
          closed = true;
          break;
        }
        if (sc == '\\') {
          if (i >= src.size()) break;
          char esc = advance();
          switch (esc) {
            case 'n': val.push_back('\n'); break;
            case 'r': val.push_back('\r'); break;
            case 't': val.push_back('\t'); break;
            case '"': val.push_back('"'); break;
            case '\\': val.push_back('\\'); break;
            case '0': val.push_back('\0'); break;
            default:
              res.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) +
                          ": unknown string escape";
              return res;
          }
        } else {
          val.push_back(sc);
        }
      }
      if (!closed) {
        res.error = std::to_string(loc.line) + ":" + std::to_string(loc.col) +
                    ": unterminated string literal";
        return res;
      }
      res.tokens.push_back({token_kind::string_lit, std::move(val), 0, 0.0, loc, false});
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
      }
      token t;
      t.loc = loc;
      t.text = raw;
      if (is_float) {
        t.kind = token_kind::float_lit;
        t.float_val = std::strtod(raw.c_str(), nullptr);
      } else {
        t.kind = token_kind::int_lit;
        t.int_val = std::strtoull(raw.c_str(), nullptr, is_hex ? 16 : 10);
      }
      res.tokens.push_back(std::move(t));
      continue;
    }

    // Identifier / keyword
    if (is_ident_start(c)) {
      std::string id;
      while (i < src.size() && is_ident_cont(peek())) {
        id.push_back(advance());
      }
      const auto &km = keyword_map();
      auto it = km.find(id);
      token_kind kind = (it != km.end()) ? it->second : token_kind::ident;
      res.tokens.push_back({kind, std::move(id), 0, 0.0, loc, false});
      continue;
    }

    // Multi-char and single-char punctuation
    auto push_tok = [&](token_kind k, const char *txt, int n) {
      for (int k_i = 0; k_i < n; ++k_i) advance();
      res.tokens.push_back({k, txt, 0, 0.0, loc, false});
    };

    char n1 = peek(1);
    char n2 = peek(2);

    if (c == '.' && n1 == '.' && n2 == '=') { push_tok(token_kind::dot_dot_eq, "..=", 3); continue; }
    if (c == '.' && n1 == '.') { push_tok(token_kind::dot_dot, "..", 2); continue; }
    if (c == ':' && n1 == ':') { push_tok(token_kind::colon_colon, "::", 2); continue; }
    if (c == ':' && n1 == '=') { push_tok(token_kind::colon_eq, ":=", 2); continue; }
    if (c == '=' && n1 == '=') { push_tok(token_kind::eq_eq, "==", 2); continue; }
    if (c == '!' && n1 == '=') { push_tok(token_kind::bang_eq, "!=", 2); continue; }
    if (c == '<' && n1 == '=') { push_tok(token_kind::lt_eq, "<=", 2); continue; }
    if (c == '<' && n1 == '<') { push_tok(token_kind::shl, "<<", 2); continue; }
    if (c == '>' && n1 == '=') { push_tok(token_kind::gt_eq, ">=", 2); continue; }
    if (c == '>' && n1 == '>') { push_tok(token_kind::shr, ">>", 2); continue; }
    if (c == '+' && n1 == '=') { push_tok(token_kind::plus_eq, "+=", 2); continue; }
    if (c == '-' && n1 == '=') { push_tok(token_kind::minus_eq, "-=", 2); continue; }
    if (c == '*' && n1 == '=') { push_tok(token_kind::star_eq, "*=", 2); continue; }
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

  emit_virtual_semi({line, col});
  res.tokens.push_back({token_kind::eof, "", 0, 0.0, {line, col}, false});
  return res;
}

} // namespace ta_comp
