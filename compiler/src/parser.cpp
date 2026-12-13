// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "parser.hpp"

#include <algorithm>

namespace ta_comp {

namespace {

class parser {
public:
  explicit parser(const std::vector<token> &toks) : toks_(toks) {}

  parse_result parse_module() {
    parse_result res;
    skip_semis();

    if (check(token_kind::kw_module)) {
      advance();
      auto name = expect_ident("expected module name");
      while (ok() && match(token_kind::slash)) {
        name += "/" + expect_ident("expected module path segment after '/'");
      }
      if (!ok()) return fail_res();
      res.mod.module_name = name;
      skip_semis();
    }

    while (!check(token_kind::eof) && ok()) {
      parse_top_level(res.mod, "", "", "");
      skip_semis();
    }

    if (res.mod.module_name.empty()) {
      res.mod.module_name = "main";
    }
    res.error = err_;
    return res;
  }

private:
  const std::vector<token> &toks_;
  size_t pos_ = 0;
  std::string err_;
  bool allow_brace_ctor_ = true;

  bool ok() const { return err_.empty(); }

  parse_result fail_res() {
    parse_result r;
    r.error = err_;
    return r;
  }

  const token &cur() const {
    return (pos_ < toks_.size()) ? toks_[pos_] : toks_.back();
  }

  const token &peek(size_t off) const {
    return (pos_ + off < toks_.size()) ? toks_[pos_ + off] : toks_.back();
  }

  bool check(token_kind k) const { return cur().kind == k; }

  const token &advance() {
    const token &t = cur();
    if (pos_ + 1 < toks_.size()) pos_++;
    return t;
  }

  bool match(token_kind k) {
    if (check(k)) {
      advance();
      return true;
    }
    return false;
  }

  void skip_semis() {
    while (check(token_kind::semi)) advance();
  }

  void set_error(source_loc loc, const std::string &msg) {
    if (err_.empty()) {
      err_ = std::to_string(loc.line) + ":" + std::to_string(loc.col) + ": " + msg;
    }
  }

  bool expect(token_kind k, const char *msg) {
    if (check(k)) {
      advance();
      return true;
    }
    set_error(cur().loc, std::string(msg) + " (got " + token_kind_name(cur().kind) + ")");
    return false;
  }

  std::string expect_ident(const char *msg) {
    if (check(token_kind::ident)) {
      std::string s = cur().text;
      advance();
      return s;
    }
    set_error(cur().loc, std::string(msg) + " (got " + token_kind_name(cur().kind) + ")");
    return {};
  }

  std::string parse_qualified_name() {
    std::string name = expect_ident("expected identifier");
    while (ok() && match(token_kind::colon_colon)) {
      name += "::";
      name += expect_ident("expected identifier after '::'");
    }
    return name;
  }

  // ---- Top-level declarations ----

  void parse_top_level(module_ast &mod, const std::string &ns_pfx,
                       const std::string &exp_blk, const std::string &exp_abi) {
    skip_semis();
    if (check(token_kind::eof) || check(token_kind::rbrace)) return;

    if (check(token_kind::kw_import)) {
      parse_import(mod);
    } else if (check(token_kind::kw_using)) {
      parse_using(mod, ns_pfx, exp_blk);
    } else if (check(token_kind::kw_error)) {
      parse_error_decl(mod, ns_pfx, exp_blk);
    } else if (check(token_kind::kw_enum)) {
      parse_enum(mod, ns_pfx, exp_blk);
    } else if (check(token_kind::kw_namespace)) {
      parse_namespace(mod, ns_pfx, exp_blk, exp_abi);
    } else if (check(token_kind::kw_export)) {
      parse_export(mod, ns_pfx);
    } else if (check(token_kind::kw_interface)) {
      parse_interface(mod, ns_pfx, exp_blk);
    } else if (check(token_kind::kw_class)) {
      parse_class(mod, ns_pfx, exp_blk, exp_abi);
    } else if (check(token_kind::kw_union)) {
      parse_union(mod, ns_pfx, exp_blk, exp_abi);
    } else if (check(token_kind::kw_static)) {
      parse_static_decl(mod, ns_pfx, exp_blk);
    } else if (check(token_kind::kw_impl)) {
      parse_impl(mod, ns_pfx, exp_blk);
    } else if (check(token_kind::kw_const) && peek(1).kind == token_kind::kw_fn) {
      advance(); // 'const'
      fn_decl f = parse_fn("", ns_pfx, exp_blk, exp_abi, false);
      f.is_const_fn = true;
      if (ok()) mod.functions.push_back(std::move(f));
    } else if (check(token_kind::kw_pure) && peek(1).kind == token_kind::kw_fn) {
      advance(); // 'pure'
      fn_decl f = parse_fn("", ns_pfx, exp_blk, exp_abi, false);
      f.is_pure = true;
      if (ok()) mod.functions.push_back(std::move(f));
    } else if (check(token_kind::kw_unsafe) && peek(1).kind == token_kind::kw_fn) {
      advance(); // 'unsafe'
      fn_decl f = parse_fn("", ns_pfx, exp_blk, exp_abi, false);
      f.is_unsafe = true;
      if (ok()) mod.functions.push_back(std::move(f));
    } else if (check(token_kind::kw_const) && peek(1).kind == token_kind::kw_if) {
      parse_top_if_const(mod, ns_pfx, exp_blk, exp_abi);
    } else if (check(token_kind::kw_fn)) {
      fn_decl f = parse_fn("", ns_pfx, exp_blk, exp_abi, false);
      if (ok()) mod.functions.push_back(std::move(f));
    } else if (check(token_kind::kw_test)) {
      parse_test(mod);
    } else if (check(token_kind::ident) && peek(1).kind == token_kind::colon &&
               peek(2).kind == token_kind::kw_const) {
      parse_const_decl(mod, ns_pfx, exp_blk);
    } else if (!exp_blk.empty() && check(token_kind::ident)) {
      // Re-export symbol inside `export v1 abi(std) { detail::helper }`
      source_loc loc = cur().loc;
      std::string target = parse_qualified_name();
      if (ok()) {
        mod.reexports.push_back({loc, exp_blk, exp_abi, std::move(target)});
      }
    } else {
      set_error(cur().loc, std::string("unexpected token at top level: ") +
                           token_kind_name(cur().kind));
    }
  }

  void parse_top_if_const(module_ast &mod, const std::string &ns_pfx,
                          const std::string &exp_blk, const std::string &exp_abi) {
    module_ast::top_if_const tic;
    tic.loc = cur().loc;
    advance(); // 'const'
    advance(); // 'if'
    bool prev_bc = allow_brace_ctor_;
    allow_brace_ctor_ = false;
    tic.cond = parse_expr();
    allow_brace_ctor_ = prev_bc;
    if (!expect(token_kind::lbrace, "expected '{' opening top-level const if")) return;
    tic.then_mod = std::make_unique<module_ast>();
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      parse_top_level(*tic.then_mod, ns_pfx, exp_blk, exp_abi);
      skip_semis();
    }
    if (!expect(token_kind::rbrace, "expected '}' closing top-level const if")) return;

    size_t saved = pos_;
    skip_semis();
    if (match(token_kind::kw_else)) {
      tic.else_mod = std::make_unique<module_ast>();
      if (check(token_kind::kw_const) && peek(1).kind == token_kind::kw_if) {
        parse_top_if_const(*tic.else_mod, ns_pfx, exp_blk, exp_abi);
      } else {
        if (!expect(token_kind::lbrace, "expected '{' opening top-level else")) return;
        skip_semis();
        while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
          parse_top_level(*tic.else_mod, ns_pfx, exp_blk, exp_abi);
          skip_semis();
        }
        if (!expect(token_kind::rbrace, "expected '}' closing top-level else")) return;
      }
    } else {
      pos_ = saved;
    }
    if (ok()) mod.top_if_consts.push_back(std::move(tic));
  }

  void parse_import(module_ast &mod) {
    import_decl d;
    d.loc = cur().loc;
    advance(); // 'import'
    if (match(token_kind::kw_mod)) {
      d.is_source_mod = true;
      d.primary = expect_ident("expected module name after 'import mod'");
      while (ok() && match(token_kind::slash)) {
        d.primary += "/" + expect_ident("expected path segment after '/'");
        d.is_logical_path = true;
      }
      if (match(token_kind::colon_colon)) {
        d.block = parse_qualified_name();
      }
    } else {
      d.primary = expect_ident("expected library or module name after 'import'");
      while (ok() && match(token_kind::slash)) {
        d.primary += "/" + expect_ident("expected path segment after '/'");
        d.is_logical_path = true;
      }
      if (match(token_kind::colon_colon)) {
        d.block = parse_qualified_name();
      } else if (!d.is_logical_path) {
        d.is_source_mod = true;
      }
    }
    if (match(token_kind::kw_as)) {
      d.alias = expect_ident("expected alias after 'as'");
    } else {
      auto sl = d.primary.rfind('/');
      d.alias = (sl == std::string::npos) ? d.primary : d.primary.substr(sl + 1);
    }
    if (ok()) mod.imports.push_back(std::move(d));
  }

  void parse_using(module_ast &mod, const std::string &ns_pfx, const std::string &exp_blk) {
    using_decl d;
    d.loc = cur().loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    advance(); // 'using'
    d.alias = expect_ident("expected alias name after 'using'");
    if (!expect(token_kind::eq, "expected '=' in using declaration")) return;
    d.target = parse_type();
    if (ok()) mod.usings.push_back(std::move(d));
  }

  void parse_enum(module_ast &mod, const std::string &ns_pfx, const std::string &exp_blk) {
    enum_decl d;
    d.loc = cur().loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    advance(); // 'enum'
    if (check(token_kind::ident) && cur().text == "flags" && peek(1).kind == token_kind::ident) {
      d.is_flags = true;
      advance(); // contextual 'flags'
    }
    d.name = expect_ident("expected enum name");
    if (match(token_kind::colon)) {
      d.underlying_type = parse_type();
    }
    if (!expect(token_kind::lbrace, "expected '{' opening enum")) return;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      enum_variant_decl v;
      v.loc = cur().loc;
      v.name = expect_ident("expected enum variant name");
      if (match(token_kind::eq)) {
        v.value_expr = parse_expr();
      }
      if (ok()) d.variants.push_back(std::move(v));
      match(token_kind::comma);
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing enum");
    if (ok()) mod.enums.push_back(std::move(d));
  }

  void parse_const_decl(module_ast &mod, const std::string &ns_pfx, const std::string &exp_blk) {
    const_decl d;
    d.loc = cur().loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    d.name = expect_ident("expected constant name");
    if (!expect(token_kind::colon, "expected ':' in constant declaration")) return;
    if (!expect(token_kind::kw_const, "expected 'const' in constant declaration")) return;
    if (!check(token_kind::eq)) {
      d.type = parse_type();
    }
    if (!expect(token_kind::eq, "expected '=' in constant declaration")) return;
    d.init = parse_expr();
    if (ok()) mod.consts.push_back(std::move(d));
  }

  void parse_error_decl(module_ast &mod, const std::string &ns_pfx, const std::string &exp_blk) {
    source_loc loc = cur().loc;
    advance(); // 'error'
    std::string base = parse_qualified_name();
    if (ok() && match(token_kind::lbrace)) {
      skip_semis();
      while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
        error_decl d;
        d.loc = cur().loc;
        d.ns_prefix = ns_pfx;
        d.export_block = exp_blk;
        std::string ename = expect_ident("expected error name inside group");
        d.path = base + "::" + ename;
        if (ok()) mod.errors.push_back(std::move(d));
        if (!match(token_kind::comma)) skip_semis();
      }
      expect(token_kind::rbrace, "expected '}' closing error group");
      return;
    }
    error_decl d;
    d.loc = loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    d.path = std::move(base);
    if (ok()) mod.errors.push_back(std::move(d));
  }

  void parse_namespace(module_ast &mod, const std::string &ns_pfx,
                       const std::string &exp_blk, const std::string &exp_abi) {
    advance(); // 'namespace'
    std::string name = expect_ident("expected namespace name");
    if (!expect(token_kind::lbrace, "expected '{' after namespace name")) return;
    std::string child_pfx = ns_pfx.empty() ? name : (ns_pfx + "::" + name);
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      parse_top_level(mod, child_pfx, exp_blk, exp_abi);
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing namespace");
  }

  void parse_export(module_ast &mod, const std::string &ns_pfx) {
    advance(); // 'export'
    std::string blk = expect_ident("expected export block name");
    mod.export_blocks.push_back(ns_pfx.empty() ? blk : ns_pfx + "::" + blk);
    std::string abi = "std";
    if (match(token_kind::kw_abi)) {
      if (!expect(token_kind::lparen, "expected '(' after 'abi'")) return;
      abi = expect_ident("expected abi profile name");
      if (!expect(token_kind::rparen, "expected ')' after abi profile")) return;
    }
    if (!expect(token_kind::lbrace, "expected '{' opening export block")) return;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      parse_top_level(mod, ns_pfx, blk, abi);
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing export block");
  }

  std::vector<param_decl> parse_param_list(bool allow_this) {
    std::vector<param_decl> params;
    int variadic_count = 0;
    bool seen_default = false;
    if (!expect(token_kind::lparen, "expected '('")) return params;
    if (!check(token_kind::rparen)) {
      do {
        param_decl p;
        p.loc = cur().loc;
        if (allow_this && match(token_kind::kw_this)) {
          p.name = "this";
          p.is_this = true;
        } else {
          p.name = expect_ident("expected parameter name");
        }
        if (!expect(token_kind::colon, "expected ':' after parameter name")) return params;
        if (match(token_kind::kw_const)) p.is_const = true;
        if (match(token_kind::kw_copy)) p.is_copy = true;
        if (check(token_kind::kw_mut) && peek(1).kind != token_kind::kw_ref) {
          advance();
          p.is_mut = true;
        }
        if (match(token_kind::kw_copy)) p.is_copy = true;
        if (match(token_kind::kw_move)) p.is_move = true;
        if (match(token_kind::kw_vaargs)) p.is_vaargs = true;
        p.type = parse_type();
        if (p.type && p.type->kind == type_expr_kind::type_kw) {
          p.is_type_param = true;
        }
        if (p.type && p.type->kind == type_expr_kind::vatypes_kw) {
          p.is_vatypes = true;
        }
        if (p.is_vaargs || p.is_vatypes) {
          variadic_count++;
          if (variadic_count > 1) {
            set_error(p.loc, "at most one variadic parameter (vaargs/vatypes) is allowed per signature; use tuples for multiple lists");
            return params;
          }
        }
        if (match(token_kind::eq)) {
          if (p.is_vaargs || p.is_vatypes || p.is_this) {
            set_error(p.loc, "default value is not allowed on 'this' or variadic parameter");
            return params;
          }
          if (p.is_type_param) {
            p.default_type = parse_type();
          } else {
            p.default_expr = parse_expr();
          }
          seen_default = true;
        } else if (seen_default && !p.is_vaargs && !p.is_vatypes) {
          set_error(p.loc, "non-default parameter '" + p.name + "' cannot follow a parameter with a default value");
          return params;
        }
        if (ok()) params.push_back(std::move(p));
      } while (ok() && match(token_kind::comma));
    }
    expect(token_kind::rparen, "expected ')' after parameter list");
    return params;
  }

  void parse_interface(module_ast &mod, const std::string &ns_pfx, const std::string &exp_blk) {
    interface_decl d;
    d.loc = cur().loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    advance(); // 'interface'
    d.name = expect_ident("expected interface name");
    if (check(token_kind::lparen)) {
      d.template_params = parse_param_list(false);
    }
    if (match(token_kind::colon)) {
      do {
        d.parents.push_back(parse_type());
      } while (ok() && match(token_kind::comma));
    }
    if (!expect(token_kind::lbrace, "expected '{' opening interface")) return;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      if (check(token_kind::kw_pure) && peek(1).kind == token_kind::kw_fn) {
        advance();
        fn_decl m = parse_fn(d.name, "", "", "", false);
        m.is_pure = true;
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_unsafe) &&
                 (peek(1).kind == token_kind::kw_fn ||
                  (peek(1).kind == token_kind::kw_mut && peek(2).kind == token_kind::kw_fn))) {
        advance();
        fn_decl m = parse_fn(d.name, "", "", "", false);
        m.is_unsafe = true;
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_fn) || (check(token_kind::kw_mut) && peek(1).kind == token_kind::kw_fn)) {
        fn_decl m = parse_fn(d.name, "", "", "", false);
        if (ok()) d.methods.push_back(std::move(m));
      } else {
        field_decl f = parse_field_decl();
        if (ok()) d.fields.push_back(std::move(f));
      }
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing interface");
    if (ok()) mod.interfaces.push_back(std::move(d));
  }

  void parse_class(module_ast &mod, const std::string &ns_pfx,
                   const std::string &exp_blk, const std::string &exp_abi) {
    class_decl d;
    d.loc = cur().loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    d.export_abi = exp_abi;
    d.abi_profile = exp_blk.empty() ? "native" : (exp_abi.empty() ? "std" : exp_abi);
    advance(); // 'class'
    d.name = expect_ident("expected class name");
    if (check(token_kind::lparen)) {
      d.template_params = parse_param_list(false);
    }
    if (match(token_kind::kw_abi)) {
      if (!expect(token_kind::lparen, "expected '(' after 'abi'")) return;
      d.abi_profile = expect_ident("expected abi profile name");
      d.has_explicit_abi = true;
      if (!expect(token_kind::rparen, "expected ')' after abi profile")) return;
    }
    if (match(token_kind::kw_from)) {
      d.from_iface = parse_type();
      if (!check(token_kind::lbrace) && !check(token_kind::colon)) {
        if (ok()) mod.classes.push_back(std::move(d));
        return;
      }
    }
    if (match(token_kind::colon)) {
      do {
        d.ifaces.push_back(parse_type());
      } while (ok() && match(token_kind::comma));
    }
    if (!expect(token_kind::lbrace, "expected '{' opening class")) return;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      if (check(token_kind::kw_impl) && peek(1).kind == token_kind::lbrace) {
        parse_impl(mod, ns_pfx, exp_blk, d.name);
      } else if (check(token_kind::kw_pure) && peek(1).kind == token_kind::kw_fn) {
        advance();
        fn_decl m = parse_fn(d.name, "", "", "", false);
        m.is_pure = true;
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_unsafe) &&
                 (peek(1).kind == token_kind::kw_fn ||
                  (peek(1).kind == token_kind::kw_mut && peek(2).kind == token_kind::kw_fn))) {
        advance();
        fn_decl m = parse_fn(d.name, "", "", "", false);
        m.is_unsafe = true;
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_fn) || (check(token_kind::kw_mut) && peek(1).kind == token_kind::kw_fn)) {
        fn_decl m = parse_fn(d.name, "", "", "", false);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_ctor)) {
        fn_decl m = parse_ctor(d.name);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_dtor)) {
        fn_decl m = parse_dtor(d.name);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_copy)) {
        fn_decl m = parse_copy_or_move(d.name, true);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_move)) {
        fn_decl m = parse_copy_or_move(d.name, false);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_swap)) {
        fn_decl m = parse_swap(d.name);
        if (ok()) d.methods.push_back(std::move(m));
      } else {
        field_decl f = parse_field_decl();
        if (ok()) d.fields.push_back(std::move(f));
      }
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing class");
    if (ok()) mod.classes.push_back(std::move(d));
  }

  void parse_union(module_ast &mod, const std::string &ns_pfx,
                   const std::string &exp_blk, const std::string &exp_abi) {
    class_decl d;
    d.loc = cur().loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    d.export_abi = exp_abi;
    d.is_union = true;
    advance(); // 'union'
    d.name = expect_ident("expected union name");
    if (match(token_kind::kw_abi)) {
      if (!expect(token_kind::lparen, "expected '(' after 'abi'")) return;
      d.abi_profile = expect_ident("expected abi profile name");
      d.has_explicit_abi = true;
      if (!expect(token_kind::rparen, "expected ')' after abi profile")) return;
    } else if (!exp_blk.empty()) {
      d.abi_profile = exp_abi.empty() ? "std" : exp_abi;
    } else {
      d.abi_profile = "native";
    }
    if (!expect(token_kind::lbrace, "expected '{' opening union")) return;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      field_decl f = parse_field_decl();
      if (ok()) d.fields.push_back(std::move(f));
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing union");
    if (ok()) mod.classes.push_back(std::move(d));
  }

  void parse_static_decl(module_ast &mod, const std::string &ns_pfx, const std::string &exp_blk) {
    static_decl d;
    d.loc = cur().loc;
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    advance(); // 'static'
    d.name = expect_ident("expected static variable name");
    if (match(token_kind::colon_eq)) {
      d.is_mut = false;
      d.init = parse_expr();
    } else {
      if (!expect(token_kind::colon, "expected ':' or ':=' in static variable declaration")) return;
      if (match(token_kind::kw_mut)) d.is_mut = true;
      if (!check(token_kind::eq)) {
        d.type = parse_type();
      }
      if (!expect(token_kind::eq, "expected '=' in static variable declaration")) return;
      d.init = parse_expr();
    }
    if (ok()) mod.statics.push_back(std::move(d));
  }

  void parse_impl(module_ast &mod, const std::string &ns_pfx, const std::string &exp_blk,
                  const std::string &enclosing_class = {}) {
    impl_decl d;
    d.loc = cur().loc;
    advance(); // 'impl'
    d.ns_prefix = ns_pfx;
    d.export_block = exp_blk;
    d.current_scope = check(token_kind::lbrace);
    if (!enclosing_class.empty()) d.class_name = enclosing_class;
    else if (!d.current_scope) d.class_name = parse_qualified_name();
    if (!d.class_name.empty() && !ns_pfx.empty() && d.class_name.find("::") == std::string::npos) {
      d.class_name = ns_pfx + "::" + d.class_name;
    }
    if (d.class_name == "flags" && check(token_kind::lparen)) {
      // `impl flags(E) { ... }`: methods of a set of E's flags
      advance();
      std::string e_name = parse_qualified_name();
      if (!ns_pfx.empty() && e_name.find("::") == std::string::npos) e_name = ns_pfx + "::" + e_name;
      if (!expect(token_kind::rparen, "expected ')' closing flags(E)")) return;
      d.class_name = "flags(" + e_name + ")";
    } else if (check(token_kind::lparen)) {
      d.template_params = parse_param_list(false);
    }
    if (!expect(token_kind::lbrace, "expected '{' opening impl block")) return;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      if (check(token_kind::kw_const) && peek(1).kind == token_kind::kw_fn) {
        advance();
        fn_decl m = parse_fn(d.class_name, "", "", "", false);
        m.is_const_fn = true;
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_pure) && peek(1).kind == token_kind::kw_fn) {
        advance();
        fn_decl m = parse_fn(d.class_name, "", "", "", false);
        m.is_pure = true;
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_unsafe) &&
                 (peek(1).kind == token_kind::kw_fn ||
                  (peek(1).kind == token_kind::kw_mut && peek(2).kind == token_kind::kw_fn))) {
        advance();
        fn_decl m = parse_fn(d.class_name, "", "", "", false);
        m.is_unsafe = true;
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_fn) || (check(token_kind::kw_mut) && peek(1).kind == token_kind::kw_fn)) {
        fn_decl m = parse_fn(d.class_name, "", "", "", false);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_ctor)) {
        fn_decl m = parse_ctor(d.class_name);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_dtor)) {
        fn_decl m = parse_dtor(d.class_name);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_copy)) {
        fn_decl m = parse_copy_or_move(d.class_name, true);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_move)) {
        fn_decl m = parse_copy_or_move(d.class_name, false);
        if (ok()) d.methods.push_back(std::move(m));
      } else if (check(token_kind::kw_swap)) {
        fn_decl m = parse_swap(d.class_name);
        if (ok()) d.methods.push_back(std::move(m));
      } else {
        set_error(cur().loc, "expected 'fn', 'ctor', 'dtor', 'copy', 'move', or 'swap' inside impl block");
        return;
      }
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing impl block");
    if (ok()) mod.impls.push_back(std::move(d));
  }

  field_decl parse_field_decl() {
    field_decl f;
    f.loc = cur().loc;
    f.name = expect_ident("expected field name");
    if (!expect(token_kind::colon, "expected ':' in field declaration")) return f;
    if (check(token_kind::kw_mut) && peek(1).kind != token_kind::kw_ref) {
      advance();
      f.is_mut = true;
    }
    f.type = parse_type();
    if (match(token_kind::eq)) {
      f.default_expr = parse_expr();
    }
    return f;
  }

  std::vector<capture_decl> parse_capture_list() {
    std::vector<capture_decl> caps;
    if (!expect(token_kind::lbracket, "expected '[' opening capture list")) return caps;
    if (!check(token_kind::rbracket)) {
      do {
        capture_decl c;
        c.loc = cur().loc;
        if (match(token_kind::eq)) {
          c.kind = capture_kind::default_val;
        } else if (match(token_kind::amp)) {
          if (check(token_kind::ident)) {
            c.kind = capture_kind::by_ref;
            c.name = advance().text;
          } else {
            c.kind = capture_kind::default_ref;
          }
        } else if (match(token_kind::kw_move)) {
          c.kind = capture_kind::by_move;
          c.name = expect_ident("expected variable name after 'move' in capture list");
        } else {
          if (match(token_kind::kw_mut)) {
            c.is_mut = true;
          }
          c.name = expect_ident("expected capture name");
          if (match(token_kind::colon_eq)) {
            c.kind = capture_kind::init_field;
            c.init = parse_expr();
          } else if (match(token_kind::colon)) {
            c.kind = capture_kind::init_field;
            if (match(token_kind::kw_mut)) c.is_mut = true;
            if (!check(token_kind::eq) && !check(token_kind::comma) && !check(token_kind::rbracket)) {
              c.type = parse_type();
            }
            if (match(token_kind::eq)) {
              c.init = parse_expr();
            }
          } else {
            c.kind = capture_kind::by_val;
          }
        }
        if (ok()) caps.push_back(std::move(c));
      } while (ok() && match(token_kind::comma));
    }
    expect(token_kind::rbracket, "expected ']' closing capture list");
    return caps;
  }

  fn_decl parse_fn(const std::string &owner_class, const std::string &ns_pfx,
                   const std::string &exp_blk, const std::string &exp_abi,
                   bool require_body) {
    fn_decl f;
    f.loc = cur().loc;
    f.owner_class = owner_class;
    f.ns_prefix = ns_pfx;
    f.export_block = exp_blk;
    f.export_abi = exp_abi;
    const bool mut_receiver = !owner_class.empty() && match(token_kind::kw_mut);
    advance(); // 'fn'
    if (check(token_kind::ident) && cur().text == "operator") {
      advance(); // 'operator'
      if (check(token_kind::lparen) && peek(1).kind == token_kind::rparen) {
        advance(); advance();
        f.name = "operator()";
      } else if (check(token_kind::lbracket) && peek(1).kind == token_kind::rbracket) {
        advance(); advance();
        f.name = "operator[]";
      } else if (check(token_kind::plus)) { advance(); f.name = "operator+"; }
      else if (check(token_kind::minus)) { advance(); f.name = "operator-"; }
      else if (check(token_kind::star)) { advance(); f.name = "operator*"; }
      else if (check(token_kind::slash)) { advance(); f.name = "operator/"; }
      else if (check(token_kind::percent)) { advance(); f.name = "operator%"; }
      else if (check(token_kind::eq_eq)) { advance(); f.name = "operator=="; }
      else if (check(token_kind::bang_eq)) { advance(); f.name = "operator!="; }
      else if (check(token_kind::lt)) { advance(); f.name = "operator<"; }
      else if (check(token_kind::lt_eq)) { advance(); f.name = "operator<="; }
      else if (check(token_kind::gt)) { advance(); f.name = "operator>"; }
      else if (check(token_kind::gt_eq)) { advance(); f.name = "operator>="; }
      else if (check(token_kind::plus_eq)) { advance(); f.name = "operator+="; }
      else if (check(token_kind::minus_eq)) { advance(); f.name = "operator-="; }
      else if (check(token_kind::star_eq)) { advance(); f.name = "operator*="; }
      else if (check(token_kind::slash_eq)) { advance(); f.name = "operator/="; }
      else if (check(token_kind::percent_eq)) { advance(); f.name = "operator%="; }
      else if (check(token_kind::pipe_eq)) { advance(); f.name = "operator|="; }
      else if (check(token_kind::amp_eq)) { advance(); f.name = "operator&="; }
      else if (check(token_kind::caret_eq)) { advance(); f.name = "operator^="; }
      else if (check(token_kind::shl_eq)) { advance(); f.name = "operator<<="; }
      else if (check(token_kind::shr_eq)) { advance(); f.name = "operator>>="; }
      else if (check(token_kind::pipe)) { advance(); f.name = "operator|"; }
      else if (check(token_kind::amp)) { advance(); f.name = "operator&"; }
      else if (check(token_kind::caret)) { advance(); f.name = "operator^"; }
      else if (check(token_kind::shl)) { advance(); f.name = "operator<<"; }
      else if (check(token_kind::shr)) { advance(); f.name = "operator>>"; }
      else if (check(token_kind::tilde)) { advance(); f.name = "operator~"; }
      else if (check(token_kind::ident)) {
        std::string pfx = advance().text;
        f.is_literal_op = true;
        f.literal_prefix = pfx;
        f.name = "__lit_op_" + pfx;
      } else {
        set_error(cur().loc, "expected operator symbol or literal prefix after 'operator'");
        return f;
      }
    } else {
      f.name = expect_ident("expected function name");
    }
    if (check(token_kind::lbracket)) {
      f.captures = parse_capture_list();
      if (!ok()) return f;
    }
    f.params = parse_param_list(true);
    if (!ok()) return f;
    if (!owner_class.empty()) {
      if (f.params.empty() || !f.params[0].is_this) {
        param_decl receiver;
        receiver.loc = f.loc;
        receiver.name = "this";
        receiver.is_this = true;
        receiver.is_mut = mut_receiver;
        receiver.type = std::make_unique<type_expr>();
        receiver.type->loc = f.loc;
        receiver.type->name = "self";
        f.params.insert(f.params.begin(), std::move(receiver));
      } else if (mut_receiver) {
        set_error(f.loc, "'mut fn' already declares the receiver; omit the explicit 'this'");
        return f;
      }
    }
    // Disambiguate unary `operator-` vs binary `operator-` and const vs mut `operator[]`.
    if (f.name == "operator-" && f.params.size() == 1 && f.params[0].is_this) {
      f.name = "operator_neg";
    } else if (f.name == "operator[]" && !f.params.empty() && f.params[0].is_this && f.params[0].is_mut) {
      f.name = "operator[]_mut";
    }

    if (match(token_kind::colon)) {
      f.ret_type = parse_type();
    }

    if (check(token_kind::lbrace)) {
      f.has_body = true;
      f.body = parse_block();
    } else {
      f.has_body = false;
      if (require_body) {
        set_error(cur().loc, "expected '{' opening function body");
      }
    }
    return f;
  }

  fn_decl parse_dtor(const std::string &owner_class) {
    fn_decl f;
    f.loc = cur().loc;
    f.owner_class = owner_class;
    f.name = "__dtor";
    f.is_dtor = true;
    advance(); // 'dtor'
    if (check(token_kind::lparen)) {
      f.params = parse_param_list(true);
      if (!ok()) return f;
    }
    if (match(token_kind::colon)) {
      f.ret_type = parse_type();
    }
    if (match(token_kind::eq)) {
      if (match(token_kind::kw_default)) {
        f.is_defaulted = true;
        f.has_body = false;
        return f;
      }
      set_error(cur().loc, "expected 'default' after '=' in dtor");
      return f;
    }
    f.has_body = check(token_kind::lbrace);
    if (f.has_body) f.body = parse_block();
    return f;
  }

  fn_decl parse_ctor(const std::string &owner_class) {
    fn_decl f;
    f.loc = cur().loc;
    f.owner_class = owner_class;
    f.name = "__ctor";
    f.is_ctor = true;
    advance(); // 'ctor'
    if (check(token_kind::lparen)) {
      f.params = parse_param_list(true);
      if (!ok()) return f;
    }
    if (match(token_kind::colon)) {
      f.ret_type = parse_type();
    }
    if (match(token_kind::eq)) {
      if (match(token_kind::kw_delete)) {
        f.is_deleted = true;
        f.has_body = false;
        return f;
      }
      if (match(token_kind::kw_default)) {
        f.is_defaulted = true;
        f.has_body = false;
        return f;
      }
      set_error(cur().loc, "expected 'delete' or 'default' after '=' in ctor");
      return f;
    }
    f.has_body = check(token_kind::lbrace);
    if (f.has_body) f.body = parse_block();
    return f;
  }

  fn_decl parse_copy_or_move(const std::string &owner_class, bool is_copy) {
    fn_decl f;
    f.loc = cur().loc;
    f.owner_class = owner_class;
    f.name = is_copy ? "__copy" : "__move";
    f.is_copy = is_copy;
    f.is_move = !is_copy;
    advance(); // 'copy' or 'move'
    if (match(token_kind::eq)) {
      if (match(token_kind::kw_delete)) {
        f.is_deleted = true;
        f.has_body = false;
        return f;
      }
      if (match(token_kind::kw_default)) {
        f.is_defaulted = true;
        f.has_body = false;
        return f;
      }
      set_error(cur().loc, "expected 'delete' or 'default' after '=' in copy/move");
      return f;
    }
    if (!expect(token_kind::lparen, "expected '(' after 'copy'/'move'")) return f;
    if (!check(token_kind::rparen)) {
      // Allow shorthand `copy(o)` or explicit `copy(o : self)` / `move(o : mut self)`
      param_decl p;
      p.loc = cur().loc;
      p.name = expect_ident("expected parameter name in copy/move");
      if (match(token_kind::colon)) {
        if (match(token_kind::kw_mut)) p.is_mut = true;
        p.type = parse_type();
      } else {
        p.is_mut = !is_copy;
        auto st = std::make_unique<type_expr>();
        st->kind = type_expr_kind::named;
        st->loc = p.loc;
        st->name = "self";
        p.type = std::move(st);
      }
      f.params.push_back(std::move(p));
    }
    if (!expect(token_kind::rparen, "expected ')' after copy/move parameter")) return f;
    if (match(token_kind::eq)) {
      if (match(token_kind::kw_delete)) {
        f.is_deleted = true;
        f.has_body = false;
        return f;
      }
      if (match(token_kind::kw_default)) {
        f.is_defaulted = true;
        f.has_body = false;
        return f;
      }
      set_error(cur().loc, "expected 'delete' or 'default' after '=' in copy/move");
      return f;
    }
    f.has_body = check(token_kind::lbrace);
    if (f.has_body) f.body = parse_block();
    return f;
  }

  fn_decl parse_swap(const std::string &owner_class) {
    fn_decl f;
    f.loc = cur().loc;
    f.owner_class = owner_class;
    f.name = "__swap";
    f.is_swap = true;
    advance(); // 'swap'
    if (match(token_kind::eq)) {
      if (match(token_kind::kw_delete)) {
        f.is_deleted = true;
        f.has_body = false;
        return f;
      }
      if (match(token_kind::kw_default)) {
        f.is_defaulted = true;
        f.has_body = false;
        return f;
      }
      set_error(cur().loc, "expected 'delete' or 'default' after '=' in swap");
      return f;
    }
    if (!expect(token_kind::lparen, "expected '(' after 'swap'")) return f;
    if (!check(token_kind::rparen)) {
      param_decl p;
      p.loc = cur().loc;
      p.name = expect_ident("expected parameter name in swap");
      if (match(token_kind::colon)) {
        if (match(token_kind::kw_mut)) p.is_mut = true;
        p.type = parse_type();
      } else {
        p.is_mut = true;
        auto st = std::make_unique<type_expr>();
        st->kind = type_expr_kind::named;
        st->loc = p.loc;
        st->name = "self";
        p.type = std::move(st);
      }
      f.params.push_back(std::move(p));
    }
    if (!expect(token_kind::rparen, "expected ')' after swap parameter")) return f;
    if (match(token_kind::eq)) {
      if (match(token_kind::kw_delete)) {
        f.is_deleted = true;
        f.has_body = false;
        return f;
      }
      if (match(token_kind::kw_default)) {
        f.is_defaulted = true;
        f.has_body = false;
        return f;
      }
      set_error(cur().loc, "expected 'delete' or 'default' after '=' in swap");
      return f;
    }
    f.has_body = check(token_kind::lbrace);
    if (f.has_body) f.body = parse_block();
    return f;
  }

  void parse_test(module_ast &mod) {
    test_decl t;
    t.loc = cur().loc;
    advance(); // 'test'
    if (!check(token_kind::string_lit)) {
      set_error(cur().loc, "expected test name string literal after 'test'");
      return;
    }
    t.name = cur().text;
    advance();
    t.body = parse_block();
    if (ok()) mod.tests.push_back(std::move(t));
  }

  // ---- Types ----

  bool lookahead_has_ternary_question() const {
    int depth = 0;
    for (size_t k = 0; pos_ + k < toks_.size(); ++k) {
      token_kind tk = toks_[pos_ + k].kind;
      if (tk == token_kind::lparen || tk == token_kind::lbracket || tk == token_kind::lbrace) {
        depth++;
      } else if (tk == token_kind::rparen || tk == token_kind::rbracket || tk == token_kind::rbrace) {
        if (depth == 0) return false;
        depth--;
      } else if (depth == 0) {
        if (tk == token_kind::question) return true;
        if (tk == token_kind::semi || tk == token_kind::eof || tk == token_kind::comma ||
            tk == token_kind::eq || tk == token_kind::colon_eq) {
          return false;
        }
      }
    }
    return false;
  }

  type_ptr parse_type() {
    if (lookahead_has_ternary_question()) {
      auto t = std::make_unique<type_expr>();
      t->kind = type_expr_kind::ternary_t;
      t->loc = cur().loc;
      bool prev_bc = allow_brace_ctor_;
      allow_brace_ctor_ = false;
      t->expr_args.push_back(parse_binary(1));
      allow_brace_ctor_ = prev_bc;
      if (!expect(token_kind::question, "expected '?' in ternary type")) return t;
      t->args.push_back(parse_type());
      if (!expect(token_kind::colon, "expected ':' in ternary type")) return t;
      t->args.push_back(parse_type());
      return t;
    }
    type_ptr t = parse_type_primary();
    while (ok() && match(token_kind::lbracket)) {
      auto idx = std::make_unique<type_expr>();
      idx->kind = type_expr_kind::index_t;
      idx->loc = t->loc;
      idx->args.push_back(std::move(t));
      idx->expr_args.push_back(parse_expr());
      expect(token_kind::rbracket, "expected ']' after type index");
      t = std::move(idx);
    }
    return t;
  }

  type_ptr parse_type_primary() {
    auto t = std::make_unique<type_expr>();
    t->loc = cur().loc;

    if (match(token_kind::kw_fn_ptr)) {
      t->kind = type_expr_kind::fn_ptr_t;
      t->name = "fn_ptr";
      if (!expect(token_kind::lparen, "expected '(' after 'fn_ptr'")) return t;
      if (!check(token_kind::rparen)) {
        do {
          bool pmut = false;
          if (check(token_kind::ident) && peek(1).kind == token_kind::colon) {
            advance(); // optional param name
            advance(); // ':'
          }
          if (match(token_kind::kw_mut)) pmut = true;
          t->args.push_back(parse_type());
          t->fn_param_is_mut.push_back(pmut);
        } while (ok() && match(token_kind::comma));
      }
      expect(token_kind::rparen, "expected ')' closing fn_ptr(...) type");
      if (match(token_kind::colon)) {
        t->fn_ret_type = parse_type();
      }
      return t;
    }

    if (check(token_kind::kw_fn) ||
        (check(token_kind::kw_pure) && peek(1).kind == token_kind::kw_fn)) {
      bool is_pure_fn = false;
      if (match(token_kind::kw_pure)) is_pure_fn = true;
      advance(); // 'fn'
      if (!check(token_kind::lparen)) {
        t->kind = type_expr_kind::fn_any_t;
        t->name = "fn";
        t->is_pure = is_pure_fn;
        return t;
      }
      t->kind = type_expr_kind::fn_iface_t;
      t->name = "fn";
      t->is_pure = is_pure_fn;
      advance(); // '('
      if (!check(token_kind::rparen)) {
        do {
          bool pmut = false;
          if (check(token_kind::ident) && peek(1).kind == token_kind::colon) {
            advance(); // optional param name
            advance(); // ':'
          }
          if (match(token_kind::kw_mut)) pmut = true;
          t->args.push_back(parse_type());
          t->fn_param_is_mut.push_back(pmut);
        } while (ok() && match(token_kind::comma));
      }
      expect(token_kind::rparen, "expected ')' closing fn(...) type");
      if (match(token_kind::colon)) {
        t->fn_ret_type = parse_type();
      }
      return t;
    }
    if (match(token_kind::kw_any)) {
      t->kind = type_expr_kind::any_t;
      t->name = "any";
      return t;
    }
    if (match(token_kind::kw_type)) {
      t->kind = type_expr_kind::type_kw;
      t->name = "type";
      return t;
    }
    if (match(token_kind::kw_vatypes)) {
      t->kind = type_expr_kind::vatypes_kw;
      t->name = "vatypes";
      return t;
    }
    if (match(token_kind::kw_as)) {
      t->kind = type_expr_kind::as_param;
      t->name = expect_ident("expected parameter name after 'as'");
      return t;
    }
    if (match(token_kind::kw_self)) {
      t->kind = type_expr_kind::named;
      t->name = "self";
      return t;
    }
    if (match(token_kind::kw_error)) {
      t->kind = type_expr_kind::named;
      t->name = "error";
      return t;
    }
    if (match(token_kind::kw_view)) {
      t->kind = type_expr_kind::view;
      if (!expect(token_kind::lparen, "expected '(' after 'view'")) return t;
      if (match(token_kind::kw_mut)) t->is_mut = true;
      t->args.push_back(parse_type());
      expect(token_kind::rparen, "expected ')' after view element type");
      return t;
    }
    if (match(token_kind::kw_array)) {
      t->kind = type_expr_kind::array;
      if (!expect(token_kind::lparen, "expected '(' after 'array'")) return t;
      t->args.push_back(parse_type());
      if (!expect(token_kind::comma, "expected ',' in array(T, N)")) return t;
      if (check(token_kind::ident) && peek(1).kind == token_kind::colon &&
          peek(2).kind == token_kind::kw_const) {
        auto ic = std::make_unique<expr>();
        ic->kind = expr_kind::infer_const_param;
        ic->loc = cur().loc;
        ic->text = advance().text;
        advance(); // ':'
        advance(); // 'const'
        ic->target_type = parse_type();
        t->expr_args.push_back(std::move(ic));
      } else {
        t->expr_args.push_back(parse_expr());
      }
      expect(token_kind::rparen, "expected ')' after array length");
      return t;
    }
    if (match(token_kind::kw_variant)) {
      t->kind = type_expr_kind::variant;
      if (!expect(token_kind::lparen, "expected '(' after 'variant'")) return t;
      do {
        t->args.push_back(parse_type());
      } while (ok() && match(token_kind::comma));
      expect(token_kind::rparen, "expected ')' after variant types");
      return t;
    }
    if (match(token_kind::kw_ref)) {
      t->kind = type_expr_kind::ref_t;
      if (match(token_kind::kw_mut)) t->is_mut = true;
      t->args.push_back(parse_type());
      return t;
    }
    if (check(token_kind::kw_mut) && peek(1).kind == token_kind::kw_ref) {
      advance(); // 'mut'
      advance(); // 'ref'
      t->kind = type_expr_kind::ref_t;
      t->is_mut = true;
      t->args.push_back(parse_type());
      return t;
    }
    if (match(token_kind::kw_unique)) {
      t->kind = type_expr_kind::unique;
      t->args.push_back(parse_type());
      return t;
    }
    if (match(token_kind::kw_shared)) {
      t->kind = type_expr_kind::shared;
      t->args.push_back(parse_type());
      return t;
    }
    if (match(token_kind::kw_runtime)) {
      t->kind = type_expr_kind::runtime_iface;
      if (match(token_kind::kw_mut)) t->is_mut = true;
      t->args.push_back(parse_type());
      return t;
    }
    if (match(token_kind::lbrace)) {
      t->kind = type_expr_kind::tuple;
      if (!check(token_kind::rbrace)) {
        bool any_named = false;
        do {
          std::string fname;
          if (check(token_kind::ident) && peek(1).kind == token_kind::colon &&
              peek(2).kind != token_kind::kw_type) {
            fname = advance().text;
            advance(); // ':'
            any_named = true;
          }
          t->args.push_back(parse_type());
          t->field_names.push_back(std::move(fname));
        } while (ok() && match(token_kind::comma));
        if (!any_named) t->field_names.clear();
      }
      expect(token_kind::rbrace, "expected '}' closing tuple type");
      return t;
    }
    if (check(token_kind::lparen) && peek(1).kind == token_kind::kw_meta) {
      t->kind = type_expr_kind::meta_type_t;
      bool prev_bc = allow_brace_ctor_;
      allow_brace_ctor_ = false;
      t->expr_args.push_back(parse_expr());
      allow_brace_ctor_ = prev_bc;
      return t;
    }
    if (match(token_kind::lparen)) {
      type_ptr inner = parse_type();
      expect(token_kind::rparen, "expected ')' closing parenthesized type");
      return inner;
    }
    if (check(token_kind::ident) && cur().text == "flags" && peek(1).kind == token_kind::lparen) {
      t->kind = type_expr_kind::flags_t;
      advance(); // 'flags'
      advance(); // '('
      t->args.push_back(parse_type());
      expect(token_kind::rparen, "expected ')' after flags enum type");
      return t;
    }
    if (check(token_kind::kw_meta)) {
      t->kind = type_expr_kind::meta_type_t;
      bool prev_bc = allow_brace_ctor_;
      allow_brace_ctor_ = false;
      t->expr_args.push_back(parse_expr());
      allow_brace_ctor_ = prev_bc;
      return t;
    }
    if (check(token_kind::ident)) {
      // Nested inferred type parameter pattern: `T : type` inside `view(T : type)`, `array(T : type, ...)`, etc.
      if (peek(1).kind == token_kind::colon && peek(2).kind == token_kind::kw_type) {
        t->kind = type_expr_kind::infer_type_param;
        t->name = advance().text;
        advance(); // ':'
        advance(); // 'type'
        return t;
      }
      t->kind = type_expr_kind::named;
      t->name = parse_qualified_name();
      if (check(token_kind::dot)) {
        // Compile-time type member path such as `f.type`, `p.type`, `m.ret_type`
        t->kind = type_expr_kind::meta_type_t;
        auto base = std::make_unique<expr>();
        base->kind = expr_kind::ident;
        base->loc = t->loc;
        base->text = t->name;
        expr_ptr cur_e = std::move(base);
        while (ok() && match(token_kind::dot)) {
          auto fe = std::make_unique<expr>();
          fe->kind = expr_kind::field;
          fe->loc = cur().loc;
          fe->lhs = std::move(cur_e);
          if (check(token_kind::ident)) {
            fe->text = advance().text;
          } else if (check(token_kind::kw_type)) {
            fe->text = "type";
            advance();
          } else {
            set_error(cur().loc, "expected member name after '.' in type expression");
            return t;
          }
          cur_e = std::move(fe);
        }
        t->expr_args.push_back(std::move(cur_e));
        return t;
      }
      if (t->name == "ta::typeof" && match(token_kind::lparen)) {
        t->kind = type_expr_kind::typeof_t;
        bool prev_bc = allow_brace_ctor_;
        allow_brace_ctor_ = true;
        t->expr_args.push_back(parse_expr());
        allow_brace_ctor_ = prev_bc;
        expect(token_kind::rparen, "expected ')' after ta::typeof expression");
        return t;
      }
      if (match(token_kind::lparen)) {
        t->kind = type_expr_kind::applied;
        if (!check(token_kind::rparen)) {
          do {
            type_arg arg;
            bool looks_expr = check(token_kind::int_lit) || check(token_kind::float_lit) ||
                              check(token_kind::string_lit) ||
                              check(token_kind::kw_true) || check(token_kind::kw_false) ||
                              check(token_kind::minus) || check(token_kind::bang) ||
                              check(token_kind::lparen);
            if (!looks_expr && check(token_kind::ident)) {
              // Check if ident is followed by a binary operator (e.g. N + 1)
              size_t k = 1;
              while (peek(k).kind == token_kind::colon_colon &&
                     peek(k + 1).kind == token_kind::ident) {
                k += 2;
              }
              if (binary_prec(peek(k).kind) > 0) looks_expr = true;
            }
            if (check(token_kind::ident) && peek(1).kind == token_kind::colon &&
                peek(2).kind == token_kind::kw_const) {
              auto ic = std::make_unique<expr>();
              ic->kind = expr_kind::infer_const_param;
              ic->loc = cur().loc;
              ic->text = advance().text;
              advance(); // ':'
              advance(); // 'const'
              ic->target_type = parse_type();
              arg.is_expr = true;
              arg.expr_val = std::move(ic);
            } else if (looks_expr) {
              arg.is_expr = true;
              arg.expr_val = parse_expr();
            } else {
              arg.is_expr = false;
              arg.type = parse_type();
            }
            if (ok()) t->app_args.push_back(std::move(arg));
          } while (ok() && match(token_kind::comma));
        }
        expect(token_kind::rparen, "expected ')' after template type arguments");
      }
      return t;
    }

    set_error(cur().loc, std::string("expected type (got ") + token_kind_name(cur().kind) + ")");
    return t;
  }

  // ---- Statements ----

  std::vector<stmt_ptr> parse_block() {
    std::vector<stmt_ptr> stmts;
    if (!expect(token_kind::lbrace, "expected '{'")) return stmts;
    auto *scope = &stmts;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      auto s = parse_stmt(true);
      if (s) {
        auto *rest = s->with_remainder ? &s->body : scope;
        s->with_remainder = false;
        scope->push_back(std::move(s));
        scope = rest;
      }
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}'");
    return stmts;
  }

  stmt_ptr parse_stmt(bool in_block = false) {
    source_loc loc = cur().loc;

    if (check(token_kind::kw_if)) return parse_if();
    if (check(token_kind::kw_match)) return parse_match();
    if (check(token_kind::kw_while)) return parse_while();
    if (check(token_kind::kw_for)) return parse_for();
    if (check(token_kind::kw_const) && peek(1).kind == token_kind::kw_if) return parse_if(true);
    if (check(token_kind::kw_const) && peek(1).kind == token_kind::kw_for) return parse_for(true);

    if (match(token_kind::kw_do)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::do_block;
      s->loc = loc;
      s->body = parse_block();
      return s;
    }

    if (match(token_kind::kw_unsafe)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::unsafe_block;
      s->loc = loc;
      s->body = parse_block();
      return s;
    }

    if (match(token_kind::kw_static)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::static_decl;
      s->loc = loc;
      s->name = expect_ident("expected static variable name");
      if (match(token_kind::colon_eq)) {
        s->is_mut = false;
        s->expr1 = parse_expr();
      } else {
        if (!expect(token_kind::colon, "expected ':' or ':=' in static variable declaration")) return s;
        if (match(token_kind::kw_mut)) s->is_mut = true;
        if (!check(token_kind::eq)) s->type = parse_type();
        if (!expect(token_kind::eq, "expected '=' in static variable declaration")) return s;
        s->expr1 = parse_expr();
      }
      return s;
    }

    if (match(token_kind::kw_with)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::with_stmt;
      s->loc = loc;
      s->name = expect_ident("expected service name after 'with' (e.g. 'allocator')");
      if (!expect(token_kind::eq, "expected '=' after service name in 'with'")) return s;
      bool prev_bc = allow_brace_ctor_;
      allow_brace_ctor_ = false;
      s->expr1 = parse_expr();
      allow_brace_ctor_ = prev_bc;
      if (in_block && (check(token_kind::semi) || check(token_kind::rbrace))) {
        s->with_remainder = true;
      } else {
        s->body = parse_block();
      }
      return s;
    }

    if (match(token_kind::kw_return)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::return_stmt;
      s->loc = loc;
      if (!check(token_kind::semi) && !check(token_kind::rbrace) && !check(token_kind::eof)) {
        s->expr1 = parse_expr();
      }
      return s;
    }

    if (match(token_kind::kw_break)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::break_stmt;
      s->loc = loc;
      return s;
    }

    if (match(token_kind::kw_continue)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::continue_stmt;
      s->loc = loc;
      return s;
    }

    if (check(token_kind::kw_defer) || check(token_kind::kw_errdefer)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::defer_stmt;
      s->loc = loc;
      s->is_errdefer = (cur().kind == token_kind::kw_errdefer);
      advance();
      if (check(token_kind::lbrace)) {
        s->body = parse_block();
      } else {
        auto inner = parse_stmt();
        if (inner) s->body.push_back(std::move(inner));
      }
      return s;
    }

    // Local named function / stateful functor:
    //   fn counter [mut n : i32 = 0] () : i32 { ... }
    //   pure fn helper(x : i32) : i32 { ... }
    if ((check(token_kind::kw_fn) && peek(1).kind == token_kind::ident) ||
        (check(token_kind::kw_pure) && peek(1).kind == token_kind::kw_fn && peek(2).kind == token_kind::ident)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::local_fn;
      s->loc = loc;
      bool is_p = match(token_kind::kw_pure);
      fn_decl fd = parse_fn("", "", "", "", true);
      fd.is_pure = is_p;
      s->name = fd.name;
      s->local_fn_decl = std::make_shared<fn_decl>(std::move(fd));
      return s;
    }

    // Tuple destructuring:
    //   {a, b} := expr
    //   {a : mut, b} := expr
    //   {a, b} = expr
    if (check(token_kind::lbrace)) {
      auto s = std::make_unique<stmt>();
      s->loc = loc;
      advance(); // '{'
      bool any_mut_annot = false;
      if (!check(token_kind::rbrace)) {
        do {
          s->names.push_back(expect_ident("expected variable name in tuple destructuring"));
          bool bm = false;
          if (match(token_kind::colon)) {
            expect(token_kind::kw_mut, "expected 'mut' after ':' in tuple destructuring");
            bm = true;
            any_mut_annot = true;
          }
          s->names_mut.push_back(bm);
        } while (ok() && match(token_kind::comma));
      }
      if (!expect(token_kind::rbrace, "expected '}' in tuple destructuring")) return s;
      if (match(token_kind::colon_eq)) {
        s->kind = stmt_kind::tuple_destr;
      } else if (match(token_kind::eq)) {
        if (any_mut_annot) {
          set_error(loc, "cannot use ': mut' in destructuring assignment '{a, b} = expr'");
          return s;
        }
        s->kind = stmt_kind::destructure_assign;
      } else {
        set_error(cur().loc, "expected ':=' or '=' in tuple destructuring");
        return s;
      }
      s->expr1 = parse_expr();
      return s;
    }

    // Variable declarations:
    //   a := expr
    //   a : mut = expr
    //   a : T = expr
    //   a : mut T = expr
    if (check(token_kind::ident) &&
        (peek(1).kind == token_kind::colon_eq || peek(1).kind == token_kind::colon)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::var_decl;
      s->loc = loc;
      s->name = advance().text;

      if (match(token_kind::colon_eq)) {
        s->is_mut = false;
        s->expr1 = parse_expr();
        return s;
      }

      advance(); // ':'
      if (check(token_kind::kw_mut) && peek(1).kind == token_kind::kw_ref) {
        source_loc rloc = cur().loc;
        advance(); // 'mut'
        advance(); // 'ref'
        auto rt = std::make_unique<type_expr>();
        rt->kind = type_expr_kind::ref_t;
        rt->loc = rloc;
        rt->is_mut = true;
        if (!check(token_kind::eq)) rt->args.push_back(parse_type());
        s->type = std::move(rt);
      } else if (match(token_kind::kw_ref)) {
        auto rt = std::make_unique<type_expr>();
        rt->kind = type_expr_kind::ref_t;
        rt->loc = loc;
        if (match(token_kind::kw_mut)) rt->is_mut = true;
        if (!check(token_kind::eq)) rt->args.push_back(parse_type());
        s->type = std::move(rt);
      } else {
        if (match(token_kind::kw_mut)) {
          s->is_mut = true;
        }
        if (!check(token_kind::eq)) {
          s->type = parse_type();
        }
      }
      if (!expect(token_kind::eq, "expected '=' in variable declaration")) return s;
      s->expr1 = parse_expr();
      return s;
    }

    // Expression or assignment statement
    expr_ptr lhs = parse_expr();
    if (!ok()) return nullptr;

    if (check(token_kind::eq) || check(token_kind::plus_eq) ||
        check(token_kind::minus_eq) || check(token_kind::star_eq) ||
        check(token_kind::slash_eq) || check(token_kind::percent_eq) ||
        check(token_kind::pipe_eq) || check(token_kind::amp_eq) ||
        check(token_kind::caret_eq) || check(token_kind::shl_eq) ||
        check(token_kind::shr_eq)) {
      auto s = std::make_unique<stmt>();
      s->kind = stmt_kind::assign;
      s->loc = cur().loc;
      s->assign_op = advance().kind;
      s->expr1 = std::move(lhs);
      s->expr2 = parse_expr();
      return s;
    }

    auto s = std::make_unique<stmt>();
    s->kind = stmt_kind::expr_stmt;
    s->loc = loc;
    s->expr1 = std::move(lhs);
    return s;
  }

  stmt_ptr parse_if(bool is_const = false) {
    auto s = std::make_unique<stmt>();
    s->kind = stmt_kind::if_stmt;
    s->loc = cur().loc;
    s->is_const_if = is_const;
    if (is_const) advance(); // 'const'
    advance(); // 'if'
    bool prev_bc = allow_brace_ctor_;
    allow_brace_ctor_ = false;
    s->expr1 = parse_expr();
    allow_brace_ctor_ = prev_bc;
    s->body = parse_block();

    // Allow optional newline before 'else'
    size_t saved = pos_;
    skip_semis();
    if (match(token_kind::kw_else)) {
      if (check(token_kind::kw_if)) {
        s->else_body.push_back(parse_if());
      } else if (check(token_kind::kw_const) && peek(1).kind == token_kind::kw_if) {
        s->else_body.push_back(parse_if(true));
      } else {
        s->else_body = parse_block();
      }
    } else {
      pos_ = saved;
    }
    return s;
  }

  stmt_ptr parse_match() {
    auto s = std::make_unique<stmt>();
    s->kind = stmt_kind::match_stmt;
    s->loc = cur().loc;
    advance(); // 'match'
    bool prev_bc = allow_brace_ctor_;
    allow_brace_ctor_ = false;
    s->expr1 = parse_expr();
    allow_brace_ctor_ = prev_bc;
    if (!expect(token_kind::lbrace, "expected '{' opening match")) return s;
    skip_semis();
    while (ok() && !check(token_kind::rbrace) && !check(token_kind::eof)) {
      match_arm arm;
      arm.loc = cur().loc;
      if (match(token_kind::kw_else)) {
        arm.is_else = true;
      } else if (check(token_kind::int_lit) || check(token_kind::char_lit) ||
                 check(token_kind::kw_true) || check(token_kind::kw_false) ||
                 (check(token_kind::minus) && peek(1).kind == token_kind::int_lit)) {
        arm.is_value_arm = true;
        bool pbc = allow_brace_ctor_;
        allow_brace_ctor_ = false;
        arm.value_expr = parse_expr();
        allow_brace_ctor_ = pbc;
      } else {
        arm.type = parse_type();
      }
      arm.body = parse_block();
      if (ok()) s->match_arms.push_back(std::move(arm));
      skip_semis();
    }
    expect(token_kind::rbrace, "expected '}' closing match");
    return s;
  }

  stmt_ptr parse_while() {
    auto s = std::make_unique<stmt>();
    s->kind = stmt_kind::while_stmt;
    s->loc = cur().loc;
    advance(); // 'while'
    bool prev_bc = allow_brace_ctor_;
    allow_brace_ctor_ = false;
    s->expr1 = parse_expr();
    allow_brace_ctor_ = prev_bc;
    s->body = parse_block();
    return s;
  }

  bool is_c_style_for_header() const {
    int depth = 0;
    for (size_t k = 0; pos_ + k < toks_.size(); ++k) {
      const token &t = toks_[pos_ + k];
      if (t.kind == token_kind::eof) return false;
      if (depth == 0) {
        if (t.kind == token_kind::semi && !t.is_virtual_semi) return true;
        if (t.kind == token_kind::lbrace) return false;
        if (t.kind == token_kind::semi && t.is_virtual_semi) return false;
      }
      if (t.kind == token_kind::lparen || t.kind == token_kind::lbracket || t.kind == token_kind::lbrace) depth++;
      else if (t.kind == token_kind::rparen || t.kind == token_kind::rbracket || t.kind == token_kind::rbrace) depth--;
    }
    return false;
  }

  stmt_ptr parse_for(bool is_const = false) {
    auto s = std::make_unique<stmt>();
    s->loc = cur().loc;
    s->is_const_for = is_const;
    if (is_const) advance(); // 'const'
    advance(); // 'for'
    if (!is_const && is_c_style_for_header()) {
      s->kind = stmt_kind::for_c;
      bool prev_bc = allow_brace_ctor_;
      allow_brace_ctor_ = false;
      if (!check(token_kind::semi)) {
        s->init_stmt = parse_stmt();
      }
      if (!expect(token_kind::semi, "expected ';' after for-loop initializer")) {
        allow_brace_ctor_ = prev_bc;
        return s;
      }
      if (!check(token_kind::semi)) {
        s->expr1 = parse_expr();
      }
      if (!expect(token_kind::semi, "expected ';' after for-loop condition")) {
        allow_brace_ctor_ = prev_bc;
        return s;
      }
      if (!check(token_kind::lbrace)) {
        s->step_stmt = parse_stmt();
      }
      allow_brace_ctor_ = prev_bc;
      s->body = parse_block();
      return s;
    }
    s->name = expect_ident("expected loop variable name after 'for'");
    if (match(token_kind::colon_eq)) {
      s->is_mut = false;
    } else if (match(token_kind::colon)) {
      if (!expect(token_kind::kw_mut, "expected 'mut' after ':' in for loop")) return s;
      s->is_mut = true;
      if (!expect(token_kind::eq, "expected '=' after 'mut' in for loop")) return s;
    } else {
      set_error(cur().loc, "expected ':=' or ': mut =' in for loop");
      return s;
    }
    bool prev_bc = allow_brace_ctor_;
    allow_brace_ctor_ = false;
    s->expr1 = parse_expr();
    if (match(token_kind::dot_dot)) {
      s->kind = stmt_kind::for_range;
      s->range_inclusive = false;
      s->expr2 = parse_expr();
    } else if (match(token_kind::dot_dot_eq)) {
      s->kind = stmt_kind::for_range;
      s->range_inclusive = true;
      s->expr2 = parse_expr();
    } else {
      s->kind = stmt_kind::for_each;
    }
    allow_brace_ctor_ = prev_bc;
    s->body = parse_block();
    return s;
  }

  // ---- Expressions (precedence climbing) ----

  static int binary_prec(token_kind k) {
    switch (k) {
      case token_kind::pipe_pipe: return 1;
      case token_kind::amp_amp: return 2;
      case token_kind::pipe: return 3;
      case token_kind::caret: return 4;
      case token_kind::amp: return 5;
      case token_kind::eq_eq:
      case token_kind::bang_eq: return 6;
      case token_kind::lt:
      case token_kind::lt_eq:
      case token_kind::gt:
      case token_kind::gt_eq:
      case token_kind::kw_is: return 7;
      case token_kind::shl:
      case token_kind::shr: return 8;
      case token_kind::plus:
      case token_kind::minus: return 9;
      case token_kind::star:
      case token_kind::slash:
      case token_kind::percent: return 10;
      default: return 0;
    }
  }

  expr_ptr parse_expr() {
    expr_ptr cond = parse_binary(1);
    if (ok() && match(token_kind::question)) {
      auto t = std::make_unique<expr>();
      t->kind = expr_kind::ternary;
      t->loc = cond->loc;
      t->lhs = std::move(cond);
      t->rhs = parse_expr();
      if (!expect(token_kind::colon, "expected ':' in ternary expression")) return t;
      t->else_expr = parse_expr();
      cond = std::move(t);
    }
    while (ok() && match(token_kind::kw_or)) {
      auto o = std::make_unique<expr>();
      o->kind = expr_kind::or_else;
      o->loc = cond->loc;
      o->lhs = std::move(cond);
      if (match(token_kind::kw_return)) {
        o->or_is_return = true;
        if (!check(token_kind::semi) && !check(token_kind::rbrace) &&
            !check(token_kind::rparen) && !check(token_kind::comma) &&
            !check(token_kind::eof)) {
          o->rhs = parse_expr();
        }
      } else if (check(token_kind::lbrace)) {
        o->or_is_block = true;
        o->or_body = parse_block();
      } else {
        o->rhs = parse_expr();
      }
      cond = std::move(o);
    }
    return cond;
  }

  expr_ptr parse_binary(int min_prec) {
    expr_ptr left = parse_unary();
    while (ok()) {
      bool is_in_kw = (check(token_kind::ident) && cur().text == "in");
      int prec = is_in_kw ? 7 : binary_prec(cur().kind);
      if (prec < min_prec) break;
      token op_tok = advance();
      if (is_in_kw) {
        expr_ptr right = parse_binary(prec + 1);
        auto b = std::make_unique<expr>();
        b->kind = expr_kind::in_op;
        b->loc = op_tok.loc;
        b->lhs = std::move(left);
        b->rhs = std::move(right);
        left = std::move(b);
        continue;
      }
      if (op_tok.kind == token_kind::kw_is) {
        auto b = std::make_unique<expr>();
        b->kind = expr_kind::is_type;
        b->loc = op_tok.loc;
        b->lhs = std::move(left);
        b->target_type = parse_type();
        left = std::move(b);
        continue;
      }
      expr_ptr right = parse_binary(prec + 1);
      auto b = std::make_unique<expr>();
      b->kind = expr_kind::binary;
      b->loc = op_tok.loc;
      b->op = op_tok.kind;
      b->lhs = std::move(left);
      b->rhs = std::move(right);
      left = std::move(b);
    }
    return left;
  }

  expr_ptr parse_unary() {
    if (match(token_kind::kw_move)) {
      auto m = std::make_unique<expr>();
      m->kind = expr_kind::move_expr;
      m->loc = cur().loc;
      m->lhs = parse_unary();
      return m;
    }
    if (check(token_kind::minus) || check(token_kind::bang) || check(token_kind::tilde)) {
      token op_tok = advance();
      auto u = std::make_unique<expr>();
      u->kind = expr_kind::unary;
      u->loc = op_tok.loc;
      u->op = op_tok.kind;
      u->lhs = parse_unary();
      return u;
    }
    return parse_postfix();
  }

  expr_ptr parse_postfix() {
    expr_ptr e = parse_primary();
    while (ok()) {
      if (match(token_kind::lparen)) {
        auto c = std::make_unique<expr>();
        c->kind = expr_kind::call;
        c->loc = e->loc;
        c->lhs = std::move(e);
        bool prev_bc = allow_brace_ctor_;
        allow_brace_ctor_ = true;
        if (!check(token_kind::rparen)) {
          do {
            if (match(token_kind::dot_dot_dot)) {
              auto sp = std::make_unique<expr>();
              sp->kind = expr_kind::spread;
              sp->loc = cur().loc;
              sp->lhs = parse_expr();
              c->elems.push_back(std::move(sp));
            } else if (check(token_kind::kw_default)) {
              auto da = std::make_unique<expr>();
              da->kind = expr_kind::default_arg_expr;
              da->loc = cur().loc;
              advance();
              c->elems.push_back(std::move(da));
            } else {
              c->elems.push_back(parse_expr());
            }
          } while (ok() && match(token_kind::comma));
        }
        allow_brace_ctor_ = prev_bc;
        expect(token_kind::rparen, "expected ')' after arguments");
        e = std::move(c);
      } else if (match(token_kind::dot)) {
        auto f = std::make_unique<expr>();
        f->kind = expr_kind::field;
        f->loc = cur().loc;
        f->lhs = std::move(e);
        if (check(token_kind::ident)) {
          f->text = advance().text;
        } else if (check(token_kind::kw_view)) {
          f->text = "view";
          advance();
        } else if (check(token_kind::kw_type)) {
          f->text = "type";
          advance();
        } else if (check(token_kind::int_lit)) {
          f->text = advance().text; // tuple index like .0, .1
        } else {
          set_error(cur().loc, "expected field name or tuple index after '.'");
          return f;
        }
        e = std::move(f);
      } else if (match(token_kind::lbracket)) {
        auto idx = std::make_unique<expr>();
        idx->kind = expr_kind::index;
        idx->loc = cur().loc;
        idx->lhs = std::move(e);
        idx->rhs = parse_expr();
        expect(token_kind::rbracket, "expected ']' after index");
        e = std::move(idx);
      } else {
        break;
      }
    }
    return e;
  }

  void parse_brace_elems(std::vector<expr_ptr> &elems, std::vector<std::string> &names) {
    if (!expect(token_kind::lbrace, "expected '{'")) return;
    bool prev_bc = allow_brace_ctor_;
    allow_brace_ctor_ = true;
    if (!check(token_kind::rbrace)) {
      do {
        if (match(token_kind::dot_dot_dot)) {
          auto sp = std::make_unique<expr>();
          sp->kind = expr_kind::spread;
          sp->loc = cur().loc;
          sp->lhs = parse_expr();
          names.push_back("");
          elems.push_back(std::move(sp));
        } else if (check(token_kind::ident) && peek(1).kind == token_kind::colon_eq) {
          std::string fn = advance().text;
          advance(); // ':='
          names.push_back(std::move(fn));
          elems.push_back(parse_expr());
        } else {
          names.push_back("");
          elems.push_back(parse_expr());
        }
      } while (ok() && match(token_kind::comma));
    }
    allow_brace_ctor_ = prev_bc;
    expect(token_kind::rbrace, "expected '}' closing initializer");
  }

  expr_ptr parse_primary() {
    source_loc loc = cur().loc;

    if (check(token_kind::ident) && cur().text == "void" &&
        peek(1).kind == token_kind::lparen && peek(2).kind == token_kind::rparen) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::type_ctor;
      e->loc = loc;
      e->target_type = std::make_unique<type_expr>();
      e->target_type->name = "void";
      e->target_type->loc = loc;
      advance();
      advance();
      advance();
      return e;
    }
    if (check(token_kind::int_lit)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::int_lit;
      e->loc = loc;
      e->int_val = cur().int_val;
      e->text = cur().text;
      advance();
      return e;
    }
    if (check(token_kind::float_lit)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::float_lit;
      e->loc = loc;
      e->float_val = cur().float_val;
      e->text = cur().text;
      advance();
      return e;
    }
    if (match(token_kind::kw_true)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::bool_lit;
      e->loc = loc;
      e->bool_val = true;
      return e;
    }
    if (match(token_kind::kw_false)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::bool_lit;
      e->loc = loc;
      e->bool_val = false;
      return e;
    }
    if (match(token_kind::kw_null)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::null_lit;
      e->loc = loc;
      return e;
    }
    if (check(token_kind::string_lit)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::string_lit;
      e->loc = loc;
      e->text = cur().text;
      e->lit_prefix = cur().lit_prefix;
      advance();
      return e;
    }
    if (check(token_kind::char_lit)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::char_lit;
      e->loc = loc;
      e->int_val = cur().int_val;
      e->text = cur().text;
      e->lit_prefix = cur().lit_prefix;
      advance();
      return e;
    }
    if (match(token_kind::kw_this)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::this_expr;
      e->loc = loc;
      return e;
    }
    if (match(token_kind::kw_meta)) {
      auto m = std::make_unique<expr>();
      m->kind = expr_kind::meta_expr;
      m->loc = loc;
      if (match(token_kind::lparen)) {
        bool prev_bc = allow_brace_ctor_;
        allow_brace_ctor_ = false;
        m->lhs = parse_expr();
        allow_brace_ctor_ = prev_bc;
        expect(token_kind::rparen, "expected ')' after meta(...)");
      } else {
        m->lhs = parse_primary();
        if (ok() && m->lhs && m->lhs->kind == expr_kind::ident && match(token_kind::lparen)) {
          auto c = std::make_unique<expr>();
          c->kind = expr_kind::call;
          c->loc = m->lhs->loc;
          c->lhs = std::move(m->lhs);
          if (!check(token_kind::rparen)) {
            do {
              c->elems.push_back(parse_expr());
            } while (ok() && match(token_kind::comma));
          }
          expect(token_kind::rparen, "expected ')' after meta type arguments");
          m->lhs = std::move(c);
        }
      }
      return m;
    }
    if (check(token_kind::kw_swap) && peek(1).kind == token_kind::lparen) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::ident;
      e->loc = loc;
      e->text = "swap";
      advance();
      return e;
    }
    if (check(token_kind::kw_unique) || check(token_kind::kw_shared)) {
      if (peek(1).kind == token_kind::lparen) {
        auto e = std::make_unique<expr>();
        e->kind = expr_kind::ident;
        e->loc = loc;
        e->text = check(token_kind::kw_unique) ? "unique" : "shared";
        advance();
        return e;
      }
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::type_value;
      e->loc = loc;
      e->target_type = parse_type();
      return e;
    }
    if (check(token_kind::ident) && cur().text == "flags" && peek(1).kind == token_kind::lparen) {
      type_ptr ft = parse_type();
      if (allow_brace_ctor_ && check(token_kind::lbrace)) {
        auto tc = std::make_unique<expr>();
        tc->kind = expr_kind::type_ctor;
        tc->loc = loc;
        tc->target_type = std::move(ft);
        parse_brace_elems(tc->elems, tc->elem_names);
        return tc;
      }
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::type_value;
      e->loc = loc;
      e->target_type = std::move(ft);
      return e;
    }
    // Lambda expression:
    //   fn [captures](params) : R { body }
    //   fn (params) : R { body }
    //   pure fn [captures](params) : R { body }
    if (check(token_kind::kw_fn) ||
        (check(token_kind::kw_pure) && peek(1).kind == token_kind::kw_fn)) {
      bool is_p = match(token_kind::kw_pure);
      advance(); // 'fn'
      auto lf = std::make_shared<fn_decl>();
      lf->loc = loc;
      lf->name = "__lambda";
      lf->is_pure = is_p;
      if (check(token_kind::lbracket)) {
        lf->captures = parse_capture_list();
      }
      lf->params = parse_param_list(true);
      if (match(token_kind::colon)) {
        lf->ret_type = parse_type();
      }
      lf->has_body = true;
      lf->body = parse_block();
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::lambda;
      e->loc = loc;
      e->lambda_fn = std::move(lf);
      return e;
    }
    if (check(token_kind::kw_view) || check(token_kind::kw_array) ||
        check(token_kind::kw_variant) || check(token_kind::kw_runtime) ||
        check(token_kind::kw_ref) || check(token_kind::kw_fn_ptr) ||
        (check(token_kind::kw_mut) && peek(1).kind == token_kind::kw_ref)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::type_value;
      e->loc = loc;
      e->target_type = parse_type();
      return e;
    }
    if (check(token_kind::ident) || check(token_kind::kw_error)) {
      auto e = std::make_unique<expr>();
      e->kind = expr_kind::ident;
      e->loc = loc;
      if (check(token_kind::kw_error)) {
        e->text = "error";
        advance();
      } else {
        e->text = parse_qualified_name();
        if (allow_brace_ctor_ && check(token_kind::lbrace)) {
          auto tc = std::make_unique<expr>();
          tc->kind = expr_kind::type_ctor;
          tc->loc = loc;
          auto tt = std::make_unique<type_expr>();
          tt->kind = type_expr_kind::named;
          tt->loc = loc;
          tt->name = e->text;
          tc->target_type = std::move(tt);
          parse_brace_elems(tc->elems, tc->elem_names);
          return tc;
        }
      }
      return e;
    }
    if (match(token_kind::lparen)) {
      bool prev_bc = allow_brace_ctor_;
      allow_brace_ctor_ = true;
      expr_ptr inner = parse_expr();
      allow_brace_ctor_ = prev_bc;
      expect(token_kind::rparen, "expected ')'");
      return inner;
    }
    if (check(token_kind::lbrace)) {
      auto e = std::make_unique<expr>();
      if (peek(1).kind == token_kind::ident && peek(2).kind == token_kind::colon) {
        e->loc = loc;
        e->kind = expr_kind::type_value;
        e->target_type = parse_type();
        return e;
      }
      e->kind = expr_kind::tuple_lit;
      e->loc = loc;
      parse_brace_elems(e->elems, e->elem_names);
      return e;
    }

    set_error(loc, std::string("expected expression (got ") + token_kind_name(cur().kind) + ")");
    return std::make_unique<expr>();
  }
};

} // namespace

parse_result parse_tokens(const std::vector<token> &tokens) {
  parser p(tokens);
  return p.parse_module();
}

namespace {

bool same_expr(const expr *a, const expr *b);

bool same_type(const type_expr *a, const type_expr *b) {
  if (!a || !b) return a == b;
  if (a->kind != b->kind || a->name != b->name || a->is_mut != b->is_mut || a->is_pure != b->is_pure ||
      a->args.size() != b->args.size() || a->fn_param_is_mut != b->fn_param_is_mut ||
      a->expr_args.size() != b->expr_args.size() || a->app_args.size() != b->app_args.size() ||
      a->field_names != b->field_names || !same_type(a->fn_ret_type.get(), b->fn_ret_type.get())) {
    return false;
  }
  for (size_t i = 0; i < a->args.size(); ++i) {
    if (!same_type(a->args[i].get(), b->args[i].get())) return false;
  }
  for (size_t i = 0; i < a->expr_args.size(); ++i) {
    if (!same_expr(a->expr_args[i].get(), b->expr_args[i].get())) return false;
  }
  for (size_t i = 0; i < a->app_args.size(); ++i) {
    const auto &x = a->app_args[i], &y = b->app_args[i];
    if (x.is_expr != y.is_expr || !same_type(x.type.get(), y.type.get()) ||
        !same_expr(x.expr_val.get(), y.expr_val.get())) {
      return false;
    }
  }
  return true;
}

// Expressions in types: array lengths and template arguments, compared as written.
bool same_expr(const expr *a, const expr *b) {
  if (!a || !b) return a == b;
  if (a->kind != b->kind || a->int_val != b->int_val || a->float_val != b->float_val ||
      a->bool_val != b->bool_val || a->text != b->text || a->lit_prefix != b->lit_prefix || a->op != b->op ||
      a->elems.size() != b->elems.size() || a->lambda_fn || b->lambda_fn || !a->or_body.empty() ||
      !b->or_body.empty() || !same_expr(a->lhs.get(), b->lhs.get()) || !same_expr(a->rhs.get(), b->rhs.get()) ||
      !same_expr(a->else_expr.get(), b->else_expr.get()) ||
      !same_type(a->target_type.get(), b->target_type.get())) {
    return false;
  }
  for (size_t i = 0; i < a->elems.size(); ++i) {
    if (!same_expr(a->elems[i].get(), b->elems[i].get())) return false;
  }
  return true;
}

bool same_signature(const fn_decl &a, const fn_decl &b) {
  if (a.name != b.name || a.is_const_fn != b.is_const_fn || a.is_pure != b.is_pure ||
      a.is_unsafe != b.is_unsafe || a.params.size() != b.params.size() ||
      !same_type(a.ret_type.get(), b.ret_type.get())) {
    return false;
  }
  for (size_t i = 0; i < a.params.size(); ++i) {
    const auto &p = a.params[i], &q = b.params[i];
    if ((a.is_ctor && p.name != q.name) || p.is_this != q.is_this || p.is_mut != q.is_mut ||
        p.is_copy != q.is_copy || p.is_move != q.is_move ||
        !same_type(p.type.get(), q.type.get())) {
      return false;
    }
  }
  return true;
}

} // namespace

std::string bind_implementations(module_ast &m) {
  auto qualified = [](const std::string &ns, const std::string &name) {
    return ns.empty() ? name : ns + "::" + name;
  };
  auto is_export = [&](const std::string &name) {
    return std::find(m.export_blocks.begin(), m.export_blocks.end(), name) != m.export_blocks.end();
  };
  auto error = [](source_loc loc, const std::string &text) {
    return std::to_string(loc.line) + ":" + std::to_string(loc.col) + ": " + text;
  };
  auto pending = [](const fn_decl &fn) { return !fn.has_body && !fn.is_deleted && !fn.is_defaulted; };
  for (const auto &c : m.classes) {
    if (is_export(qualified(c.ns_prefix, c.name))) {
      return error(c.loc, "class '" + c.name + "' conflicts with an export block");
    }
  }
  // For extension methods (enums, flags, imported types and 'class from'), a signature
  // in an impl block supplies the declaration when no class body is available.
  std::vector<impl_decl> extensions;
  for (auto &im : m.impls) {
    auto cls = std::find_if(m.classes.begin(), m.classes.end(), [&](const class_decl &c) {
      return qualified(c.ns_prefix, c.name) == im.class_name;
    });
    if (im.current_scope || is_export(im.class_name) || (cls != m.classes.end() && !cls->from_iface)) continue;
    impl_decl ext;
    ext.loc = im.loc;
    ext.class_name = im.class_name;
    for (auto &fn : im.methods) if (pending(fn)) ext.methods.push_back(std::move(fn));
    std::erase_if(im.methods, pending);
    if (!ext.methods.empty()) extensions.push_back(std::move(ext));
  }
  for (auto &im : m.impls) {
    const bool exported = !im.current_scope && is_export(im.class_name);
    for (auto &def : im.methods) {
      if (!def.has_body) return error(def.loc, "expected a definition in impl");
      fn_decl *decl = nullptr;
      auto find_decl = [&](auto &functions) {
        for (auto &fn : functions) {
          if (pending(fn) && same_signature(fn, def)) { decl = &fn; return; }
        }
      };
      if (!im.class_name.empty() && !exported) {
        for (auto &c : m.classes) {
          if (qualified(c.ns_prefix, c.name) != im.class_name) continue;
          if (!im.current_scope && im.template_params.size() != c.template_params.size())
            return error(im.loc, "impl template parameters do not match class '" + c.name + "'");
          find_decl(c.methods);
        }
        for (auto &ext : extensions) {
          if (ext.class_name == im.class_name && !decl) find_decl(ext.methods);
        }
      }
      const bool special = def.is_ctor || def.is_dtor || def.is_move || def.is_copy || def.is_swap;
      if (!decl && !special && im.template_params.empty() && !(im.current_scope && !im.class_name.empty())) {
        // Named impls are parsed as methods until all possible class targets are known.
        if (!def.params.empty() && def.params.front().is_this) {
          if (def.params.front().is_mut) return error(def.loc, "mut method has no declaration in impl target");
          def.params.erase(def.params.begin());
        }
        for (auto &fn : m.functions) {
          if (!pending(fn) || !same_signature(fn, def)) continue;
          if (exported ? (!fn.export_block.empty() && qualified(fn.ns_prefix, fn.export_block) == im.class_name)
                       : (fn.ns_prefix == (im.current_scope ? im.ns_prefix : im.class_name) &&
                          fn.export_block == im.export_block)) {
            decl = &fn;
            break;
          }
        }
      }
      if (!decl) return error(def.loc, "implementation of '" + def.name + "' has no matching declaration in impl '" +
                                       im.class_name + "'");
      for (size_t i = 0; i < decl->params.size(); ++i) {
        if (!def.params[i].default_expr) def.params[i].default_expr = std::move(decl->params[i].default_expr);
      }
      def.owner_class = decl->owner_class;
      def.ns_prefix = decl->ns_prefix;
      def.export_block = decl->export_block;
      def.export_abi = decl->export_abi;
      *decl = std::move(def);
    }
  }
  m.impls = std::move(extensions);
  for (const auto &im : m.impls) {
    for (const auto &fn : im.methods) {
      if (pending(fn)) return error(fn.loc, "method '" + fn.name + "' has no implementation");
    }
  }
  for (const auto &c : m.classes) {
    for (const auto &fn : c.methods) {
      if (pending(fn)) return error(fn.loc, "method '" + c.name + "::" + fn.name + "' has no implementation");
    }
  }
  for (const auto &fn : m.functions) {
    if (!pending(fn)) continue;
    for (const auto &other : m.functions) {
      if (!other.has_body || fn.name != other.name || fn.ns_prefix != other.ns_prefix) continue;
      if (!other.export_block.empty() && !fn.export_block.empty() && fn.export_block != other.export_block) {
        return error(fn.loc, "'" + fn.name + "' is declared in export block '" + fn.export_block +
                             "' and again in '" + other.export_block + "'");
      }
      if (same_signature(fn, other))
        return error(other.loc, "definition of '" + fn.name + "' outside impl: use an impl block for a forward declaration");
      return error(other.loc, "definition of '" + fn.name + "' does not match forward declaration");
    }
    return error(fn.loc, "forward-declared function '" + fn.name + "' has no implementation");
  }
  return {};
}

} // namespace ta_comp
