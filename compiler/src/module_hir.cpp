// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "module_hir.hpp"

#include "ta_runtime/crypto.h"

#include <algorithm>
#include <cstring>
#include <limits>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>

namespace ta_comp {

namespace {

constexpr uint8_t k_magic[8] = {'T', 'A', 'M', 'O', 'D', '\0', '\r', '\n'};
constexpr uint32_t k_representation_a = 'A';
constexpr uint32_t k_revision = 2;
constexpr size_t k_digest_at = 16;
constexpr size_t k_payload_at = k_digest_at + TA_HASH_SIZE;
constexpr uint32_t k_max_depth = 1000;

// A module with its chosen top-level `const if` branches merged, in the order the analysis
// registers declarations.
struct flat_module {
  std::vector<const import_decl *> imports;
  std::vector<const using_decl *> usings;
  std::vector<const error_decl *> errors;
  std::vector<const const_decl *> consts;
  std::vector<const static_decl *> statics;
  std::vector<const enum_decl *> enums;
  std::vector<const interface_decl *> interfaces;
  std::vector<const class_decl *> classes;
  std::vector<const std::string *> export_blocks;
  std::vector<const impl_decl *> impls;
  std::vector<const fn_decl *> functions;
  std::vector<const test_decl *> tests;
  std::vector<const module_ast::reexport *> reexports;
};

template <class T>
void add_all(std::vector<const T *> &dst, const std::vector<T> &src) {
  for (const auto &x : src) dst.push_back(&x);
}

bool flatten(const module_ast &m, const std::vector<bool> &choices, size_t &next, flat_module &out) {
  add_all(out.imports, m.imports);
  add_all(out.usings, m.usings);
  add_all(out.errors, m.errors);
  add_all(out.consts, m.consts);
  add_all(out.statics, m.statics);
  add_all(out.enums, m.enums);
  add_all(out.interfaces, m.interfaces);
  add_all(out.classes, m.classes);
  add_all(out.export_blocks, m.export_blocks);
  add_all(out.impls, m.impls);
  add_all(out.functions, m.functions);
  add_all(out.tests, m.tests);
  add_all(out.reexports, m.reexports);
  for (const auto &tic : m.top_if_consts) {
    if (next >= choices.size()) return false;
    const auto *branch = choices[next++] ? tic.then_mod.get() : tic.else_mod.get();
    if (branch && !flatten(*branch, choices, next, out)) return false;
  }
  return true;
}


// Names in the module's bodies and declarations, resolved when it is prepared. A free name whose
// first segment the module declares (a declaration, a namespace, an export block or one of its own
// imports) is a name of the module: a client reads it with the module's prefix and finds the
// module's declaration without searching. A type name found relative to the namespace of its
// class is written as that path. A path whose first segment is neither declared nor known to the
// language would name something of the importer: it gets the prefix too, so it is never found
// there. Every other name (locals, parameters, template parameters, fields, builtins) is kept, and
// so are the bases of classes and interfaces: the module's table of its own interfaces knows them.
class name_binder {
public:
  std::unordered_map<const void *, std::string> rewritten;
  std::unordered_set<const void *> qualified;

  explicit name_binder(const flat_module &fm) : fm_(fm) {
    auto qual = [](const std::string &ns, const std::string &n) { return ns.empty() ? n : ns + "::" + n; };
    auto add = [&](const std::string &ns, const std::string &blk, const std::string &n) {
      const std::string q = qual(ns, n);
      decls_.insert(q);
      if (!blk.empty()) decls_.insert(blk + "::" + q);
    };
    for (const auto *x : fm.functions) if (x->owner_class.empty()) add(x->ns_prefix, x->export_block, x->name);
    for (const auto *x : fm.classes) {
      add(x->ns_prefix, x->export_block, x->name);
      auto &members = members_[qual(x->ns_prefix, x->name)];
      for (const auto &f : x->fields) members.insert(f.name);
      for (const auto &m : x->methods) members.insert(m.name);
    }
    for (const auto *x : fm.interfaces) {
      add(x->ns_prefix, x->export_block, x->name);
      auto &members = members_[qual(x->ns_prefix, x->name)];
      for (const auto &f : x->fields) members.insert(f.name);
      for (const auto &m : x->methods) members.insert(m.name);
    }
    for (const auto *x : fm.enums) add(x->ns_prefix, x->export_block, x->name);
    for (const auto *x : fm.usings) add(x->ns_prefix, x->export_block, x->alias);
    for (const auto *x : fm.consts) add(x->ns_prefix, x->export_block, x->name);
    for (const auto *x : fm.statics) add(x->ns_prefix, "", x->name);
    for (const auto *x : fm.errors) add(x->ns_prefix, x->export_block, x->path);
    for (const auto *x : fm.export_blocks) decls_.insert(*x);
    for (const auto &d : decls_) roots_.insert(d.substr(0, d.find("::")));
    for (const auto *x : fm.imports) roots_.insert(x->alias.empty() ? x->primary : x->alias);
  }

  void run() {
    for (const auto *x : fm_.usings) {
      owner_ns_ = x->ns_prefix;
      type(x->target.get());
    }
    owner_ns_.clear();
    for (const auto *x : fm_.consts) {
      type(x->type.get());
      expr_node(x->init.get());
    }
    for (const auto *x : fm_.statics) {
      type(x->type.get());
      expr_node(x->init.get());
    }
    for (const auto *x : fm_.enums) {
      type(x->underlying_type.get());
      scopes_.emplace_back(); // a variant's value names the variants before it
      for (const auto &v : x->variants) bind(v.name);
      for (const auto &v : x->variants) expr_node(v.value_expr.get());
      scopes_.pop_back();
    }
    for (const auto *x : fm_.interfaces) {
      member_scope(x->ns_prefix, x->name, x->template_params, {});
      for (const auto &f : x->fields) field(f);
      for (const auto &m : x->methods) fn(m);
      leave_members();
    }
    for (const auto *x : fm_.classes) {
      std::vector<const type_expr *> bases;
      if (x->from_iface) bases.push_back(x->from_iface.get());
      for (const auto &t : x->ifaces) bases.push_back(t.get());
      member_scope(x->ns_prefix, x->name, x->template_params, bases);
      for (const auto &f : x->fields) field(f);
      for (const auto &m : x->methods) fn(m);
      leave_members();
    }
    for (const auto *x : fm_.impls) {
      const auto sep = x->class_name.rfind("::");
      member_scope(sep == std::string::npos ? std::string() : x->class_name.substr(0, sep),
                   sep == std::string::npos ? x->class_name : x->class_name.substr(sep + 2), x->template_params, {});
      for (const auto &m : x->methods) fn(m);
      leave_members();
    }
    for (const auto *x : fm_.functions) fn(*x);
    for (const auto *x : fm_.tests) block(x->body);
  }

private:
  const flat_module &fm_;
  std::set<std::string> decls_, roots_;
  std::map<std::string, std::set<std::string>> members_;
  std::vector<std::set<std::string>> scopes_;
  std::string owner_ns_;

  static bool builtin(const std::string &first) {
    static const std::set<std::string> names = {
        "ta", "self", "this", "assert", "swap", "shared", "unique", "bool", "c8", "c16", "c32", "error", "f32",
        "f64", "i8", "i16", "i32", "i64", "i128", "isize", "pointer", "u8", "u16", "u32", "u64", "u128", "usize",
        "void"};
    return names.contains(first);
  }
  bool bound(const std::string &n) const {
    for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
      if (it->contains(n)) return true;
    }
    return false;
  }
  void bind(const std::string &n) {
    if (!n.empty() && !scopes_.empty()) scopes_.back().insert(n);
  }

  void classify(const void *node, const std::string &text, bool type_name) {
    if (text.empty()) return;
    const auto sep = text.find("::");
    const std::string first = text.substr(0, sep);
    if (bound(first) || builtin(first)) return;
    if (roots_.contains(first)) {
      qualified.insert(node);
      return;
    }
    if (type_name) {
      // As the analysis does inside a namespaced class: `vec3` in `geo::vec2` is `geo::vec3`.
      for (std::string scope = owner_ns_; !scope.empty();) {
        const std::string candidate = scope + "::" + text;
        if (decls_.contains(candidate)) {
          rewritten[node] = candidate;
          qualified.insert(node);
          return;
        }
        const auto pos = scope.rfind("::");
        scope = pos == std::string::npos ? std::string() : scope.substr(0, pos);
      }
    }
    qualified.insert(node);
  }

  // Members of a class or interface are names in its methods: fields (`x` for `this.x`), methods,
  // template parameters, and those of the module's classes and interfaces it builds on.
  void member_scope(const std::string &ns, const std::string &name, const std::vector<param_decl> &tparams,
                    const std::vector<const type_expr *> &bases) {
    const std::string q = ns.empty() ? name : ns + "::" + name;
    owner_ns_ = q;
    scopes_.emplace_back();
    for (const auto &p : tparams) bind(p.name);
    std::vector<std::string> todo = {q};
    for (const auto *b : bases) if (b) todo.push_back(b->name);
    std::set<std::string> seen;
    while (!todo.empty()) {
      const std::string c = todo.back();
      todo.pop_back();
      if (!seen.insert(c).second) continue;
      if (auto it = members_.find(c); it != members_.end()) {
        for (const auto &m : it->second) bind(m);
      }
      for (const auto *x : fm_.classes) {
        if ((x->ns_prefix.empty() ? x->name : x->ns_prefix + "::" + x->name) != c) continue;
        if (x->from_iface) todo.push_back(x->from_iface->name);
        for (const auto &t : x->ifaces) todo.push_back(t->name);
      }
    }
  }
  void leave_members() {
    scopes_.pop_back();
    owner_ns_.clear();
  }

  // Parameters whose type introduces a name: `T : type` inside `view(T : type)`, `N : const usize`.
  void infer_names(const type_expr *t) {
    if (!t) return;
    if (t->kind == type_expr_kind::infer_type_param) bind(t->name);
    for (const auto &a : t->args) infer_names(a.get());
    for (const auto &a : t->app_args) {
      infer_names(a.type.get());
      if (a.expr_val && a.expr_val->kind == expr_kind::infer_const_param) bind(a.expr_val->text);
    }
    for (const auto &e : t->expr_args) {
      if (e && e->kind == expr_kind::infer_const_param) bind(e->text);
    }
    infer_names(t->fn_ret_type.get());
  }

  void fn(const fn_decl &f) {
    scopes_.emplace_back();
    for (const auto &p : f.params) {
      bind(p.name);
      infer_names(p.type.get());
    }
    for (const auto &c : f.captures) {
      expr_node(c.init.get());
      type(c.type.get());
      bind(c.name);
    }
    for (const auto &p : f.params) {
      type(p.type.get());
      type(p.default_type.get());
      expr_node(p.default_expr.get());
    }
    type(f.ret_type.get());
    block(f.body);
    scopes_.pop_back();
  }
  void field(const field_decl &f) {
    type(f.type.get());
    expr_node(f.default_expr.get());
  }

  void block(const std::vector<stmt_ptr> &v) {
    scopes_.emplace_back();
    for (const auto &s : v) stmt_node(s.get());
    scopes_.pop_back();
  }

  void stmt_node(const stmt *s) {
    if (!s) return;
    switch (s->kind) {
      case stmt_kind::var_decl:
      case stmt_kind::static_decl:
        type(s->type.get());
        expr_node(s->expr1.get());
        bind(s->name);
        return;
      case stmt_kind::local_fn:
        bind(s->name);
        if (s->local_fn_decl) fn(*s->local_fn_decl);
        return;
      case stmt_kind::tuple_destr:
        type(s->type.get());
        expr_node(s->expr1.get());
        for (const auto &n : s->names) bind(n);
        return;
      case stmt_kind::for_range:
      case stmt_kind::for_each:
        expr_node(s->expr1.get());
        expr_node(s->expr2.get());
        scopes_.emplace_back();
        bind(s->name);
        for (const auto &n : s->names) bind(n);
        type(s->type.get());
        block(s->body);
        scopes_.pop_back();
        return;
      case stmt_kind::for_c:
        scopes_.emplace_back();
        stmt_node(s->init_stmt.get());
        expr_node(s->expr1.get());
        stmt_node(s->step_stmt.get());
        block(s->body);
        scopes_.pop_back();
        return;
      case stmt_kind::with_stmt:
        expr_node(s->expr1.get());
        expr_node(s->expr2.get());
        scopes_.emplace_back();
        bind(s->name);
        block(s->body);
        block(s->else_body);
        scopes_.pop_back();
        return;
      default:
        break;
    }
    type(s->type.get());
    expr_node(s->expr1.get());
    expr_node(s->expr2.get());
    stmt_node(s->init_stmt.get());
    stmt_node(s->step_stmt.get());
    block(s->body);
    block(s->else_body);
    for (const auto &a : s->match_arms) {
      type(a.type.get());
      expr_node(a.value_expr.get());
      block(a.body);
    }
    if (s->local_fn_decl) fn(*s->local_fn_decl);
  }

  void expr_node(const expr *e) {
    if (!e) return;
    switch (e->kind) {
      case expr_kind::ident: classify(e, e->text, false); break;
      case expr_kind::field: expr_node(e->lhs.get()); return; // its text is a member
      case expr_kind::infer_const_param: bind(e->text); return;
      case expr_kind::lambda:
        if (e->lambda_fn) fn(*e->lambda_fn);
        return;
      default: break;
    }
    expr_node(e->lhs.get());
    expr_node(e->rhs.get());
    expr_node(e->else_expr.get());
    if (!e->or_body.empty()) {
      scopes_.emplace_back();
      bind("err");
      block(e->or_body);
      scopes_.pop_back();
    }
    type(e->target_type.get());
    for (const auto &x : e->elems) expr_node(x.get());
    if (e->lambda_fn) fn(*e->lambda_fn);
  }

  void type(const type_expr *t) {
    if (!t) return;
    switch (t->kind) {
      case type_expr_kind::named:
      case type_expr_kind::applied:
        classify(t, t->name, true);
        break;
      case type_expr_kind::meta_type_t: classify(t, t->name, false); break;
      case type_expr_kind::infer_type_param: bind(t->name); return;
      default: break; // `as a` names a parameter
    }
    for (const auto &a : t->args) type(a.get());
    type(t->fn_ret_type.get());
    for (const auto &x : t->expr_args) expr_node(x.get());
    for (const auto &a : t->app_args) {
      type(a.type.get());
      expr_node(a.expr_val.get());
    }
  }
};

class writer {
public:
  const name_binder *names = nullptr;

  // The text of a name as resolved, and whether it is a name of the module.
  void name(const void *node, const std::string &text) {
    const std::string *resolved = &text;
    if (names) {
      if (auto it = names->rewritten.find(node); it != names->rewritten.end()) resolved = &it->second;
    }
    str(*resolved);
    flag(names && names->qualified.contains(node));
  }
  std::vector<uint8_t> payload;

  void u8(uint8_t v) { out_->push_back(v); }
  // Numbers are LEB128: most are small.
  void u64(uint64_t v) {
    do {
      uint8_t b = v & 0x7f;
      v >>= 7;
      out_->push_back(v ? (b | 0x80) : b);
    } while (v);
  }
  void u32(uint32_t v) { u64(v); }
  void fixed32(uint32_t v) {
    for (int i = 0; i < 4; ++i) out_->push_back(static_cast<uint8_t>(v >> (8 * i)));
  }
  void f64(double v) {
    uint64_t bits = 0;
    std::memcpy(&bits, &v, sizeof bits);
    u64(bits);
  }
  void flag(bool v) { u8(v ? 1 : 0); }
  void raw_str(const std::string &s) {
    u32(static_cast<uint32_t>(s.size()));
    out_->insert(out_->end(), s.begin(), s.end());
  }
  void str(const std::string &s) {
    auto [it, fresh] = str_idx_.try_emplace(s, static_cast<uint32_t>(strings_.size()));
    if (fresh) strings_.push_back(s);
    u32(it->second);
  }
  void loc(source_loc l) {
    u32(l.line);
    u32(l.col);
    u32(l.file_id);
  }
  template <class E>
  void kind(E e) { u32(static_cast<uint32_t>(e)); }

  void tavl(const tavl_value &v) {
    kind(v.kind);
    switch (v.kind) {
      case tavl_kind::bool_v: flag(v.bool_val); break;
      case tavl_kind::int_v: u64(static_cast<uint64_t>(v.int_val)); break;
      case tavl_kind::float_v: f64(v.float_val); break;
      case tavl_kind::str_v: raw_str(v.str_val); break;
      default: break;
    }
    flag(v.is_named_tuple);
    u32(static_cast<uint32_t>(v.fields.size()));
    for (const auto &[k, f] : v.fields) {
      raw_str(k);
      tavl(f);
    }
    u32(static_cast<uint32_t>(v.elems.size()));
    for (const auto &e : v.elems) tavl(e);
  }

  void type(const type_expr *t) {
    flag(t != nullptr);
    if (!t) return;
    kind(t->kind);
    loc(t->loc);
    name(t, t->name);
    flag(t->is_mut);
    flag(t->is_pure);
    u32(static_cast<uint32_t>(t->args.size()));
    for (const auto &a : t->args) type(a.get());
    u32(static_cast<uint32_t>(t->fn_param_is_mut.size()));
    for (bool m : t->fn_param_is_mut) flag(m);
    type(t->fn_ret_type.get());
    exprs(t->expr_args);
    u32(static_cast<uint32_t>(t->app_args.size()));
    for (const auto &a : t->app_args) {
      flag(a.is_expr);
      type(a.type.get());
      expr_node(a.expr_val.get());
    }
    strs(t->field_names);
  }

  void expr_node(const expr *e) {
    flag(e != nullptr);
    if (!e) return;
    kind(e->kind);
    loc(e->loc);
    u64(e->int_val);
    f64(e->float_val);
    flag(e->bool_val);
    name(e, e->text);
    str(e->lit_prefix);
    kind(e->op);
    expr_node(e->lhs.get());
    expr_node(e->rhs.get());
    expr_node(e->else_expr.get());
    flag(e->or_is_return);
    flag(e->or_is_block);
    stmts(e->or_body);
    type(e->target_type.get());
    exprs(e->elems);
    strs(e->elem_names);
    fn_ptr(e->lambda_fn);
  }

  void stmt_node(const stmt *s) {
    flag(s != nullptr);
    if (!s) return;
    kind(s->kind);
    loc(s->loc);
    str(s->name);
    strs(s->names);
    u32(static_cast<uint32_t>(s->names_mut.size()));
    for (bool m : s->names_mut) flag(m);
    flag(s->is_mut);
    flag(s->is_const_if);
    flag(s->is_const_for);
    flag(s->with_remainder);
    flag(s->is_errdefer);
    type(s->type.get());
    expr_node(s->expr1.get());
    expr_node(s->expr2.get());
    stmt_node(s->init_stmt.get());
    stmt_node(s->step_stmt.get());
    kind(s->assign_op);
    flag(s->range_inclusive);
    stmts(s->body);
    stmts(s->else_body);
    u32(static_cast<uint32_t>(s->match_arms.size()));
    for (const auto &a : s->match_arms) {
      loc(a.loc);
      flag(a.is_else);
      flag(a.is_value_arm);
      type(a.type.get());
      expr_node(a.value_expr.get());
      stmts(a.body);
    }
    fn_ptr(s->local_fn_decl);
  }

  void exprs(const std::vector<expr_ptr> &v) {
    u32(static_cast<uint32_t>(v.size()));
    for (const auto &e : v) expr_node(e.get());
  }
  void stmts(const std::vector<stmt_ptr> &v) {
    u32(static_cast<uint32_t>(v.size()));
    for (const auto &s : v) stmt_node(s.get());
  }
  void strs(const std::vector<std::string> &v) {
    u32(static_cast<uint32_t>(v.size()));
    for (const auto &s : v) str(s);
  }

  // A body goes to the table; the reference is its index there. Bodies nested in it (lambdas,
  // local functions) are finished first, so they come before it.
  void body(const std::vector<stmt_ptr> &v) {
    std::vector<uint8_t> buf;
    std::vector<uint8_t> *saved = out_;
    out_ = &buf;
    stmts(v);
    out_ = saved;
    bodies_.push_back(std::move(buf));
    u32(static_cast<uint32_t>(bodies_.size() - 1));
  }

  void param(const param_decl &p) {
    loc(p.loc);
    str(p.name);
    flag(p.is_mut);
    flag(p.is_copy);
    flag(p.is_move);
    flag(p.is_const);
    flag(p.is_type_param);
    flag(p.is_vaargs);
    flag(p.is_vatypes);
    flag(p.is_this);
    type(p.type.get());
    expr_node(p.default_expr.get());
    type(p.default_type.get());
  }
  void params(const std::vector<param_decl> &v) {
    u32(static_cast<uint32_t>(v.size()));
    for (const auto &p : v) param(p);
  }
  void field(const field_decl &f) {
    loc(f.loc);
    str(f.name);
    flag(f.is_mut);
    type(f.type.get());
    expr_node(f.default_expr.get());
  }
  void fields(const std::vector<field_decl> &v) {
    u32(static_cast<uint32_t>(v.size()));
    for (const auto &f : v) field(f);
  }
  void types(const std::vector<type_ptr> &v) {
    u32(static_cast<uint32_t>(v.size()));
    for (const auto &t : v) type(t.get());
  }

  void fn(const fn_decl &f) {
    loc(f.loc);
    str(f.name);
    str(f.owner_class);
    str(f.export_block);
    str(f.export_abi);
    str(f.ns_prefix);
    u32(static_cast<uint32_t>(f.captures.size()));
    for (const auto &c : f.captures) {
      loc(c.loc);
      kind(c.kind);
      str(c.name);
      flag(c.is_mut);
      type(c.type.get());
      expr_node(c.init.get());
    }
    params(f.params);
    type(f.ret_type.get());
    body(f.body);
    flag(f.has_body);
    flag(f.is_dtor);
    flag(f.is_ctor);
    flag(f.is_copy);
    flag(f.is_move);
    flag(f.is_swap);
    flag(f.is_const_fn);
    flag(f.is_pure);
    flag(f.is_unsafe);
    flag(f.is_literal_op);
    str(f.literal_prefix);
    flag(f.is_deleted);
    flag(f.is_defaulted);
  }
  void fn_ptr(const std::shared_ptr<fn_decl> &f) {
    flag(f != nullptr);
    if (f) fn(*f);
  }
  void fns(const std::vector<fn_decl> &v) {
    u32(static_cast<uint32_t>(v.size()));
    for (const auto &f : v) fn(f);
  }

  void module(const module_ast &m, const flat_module &fm) {
    strs(m.source_files);
    u32(static_cast<uint32_t>(fm.imports.size()));
    for (const auto *x : fm.imports) {
      loc(x->loc);
      flag(x->is_source_mod);
      flag(x->is_logical_path);
      str(x->primary);
      str(x->block);
      str(x->alias);
    }
    u32(static_cast<uint32_t>(fm.usings.size()));
    for (const auto *x : fm.usings) {
      loc(x->loc);
      str(x->alias);
      str(x->ns_prefix);
      str(x->export_block);
      type(x->target.get());
    }
    u32(static_cast<uint32_t>(fm.errors.size()));
    for (const auto *x : fm.errors) {
      loc(x->loc);
      str(x->path);
      str(x->ns_prefix);
      str(x->export_block);
    }
    u32(static_cast<uint32_t>(fm.consts.size()));
    for (const auto *x : fm.consts) {
      loc(x->loc);
      str(x->name);
      str(x->ns_prefix);
      str(x->export_block);
      type(x->type.get());
      expr_node(x->init.get());
    }
    u32(static_cast<uint32_t>(fm.statics.size()));
    for (const auto *x : fm.statics) {
      loc(x->loc);
      str(x->name);
      str(x->ns_prefix);
      str(x->export_block);
      flag(x->is_mut);
      type(x->type.get());
      expr_node(x->init.get());
    }
    u32(static_cast<uint32_t>(fm.enums.size()));
    for (const auto *x : fm.enums) {
      loc(x->loc);
      str(x->name);
      str(x->ns_prefix);
      str(x->export_block);
      flag(x->is_flags);
      type(x->underlying_type.get());
      u32(static_cast<uint32_t>(x->variants.size()));
      for (const auto &v : x->variants) {
        loc(v.loc);
        str(v.name);
        expr_node(v.value_expr.get());
      }
    }
    u32(static_cast<uint32_t>(fm.interfaces.size()));
    for (const auto *x : fm.interfaces) {
      loc(x->loc);
      str(x->name);
      str(x->ns_prefix);
      str(x->export_block);
      params(x->template_params);
      types(x->parents);
      fields(x->fields);
      fns(x->methods);
    }
    u32(static_cast<uint32_t>(fm.classes.size()));
    for (const auto *x : fm.classes) {
      loc(x->loc);
      str(x->name);
      str(x->ns_prefix);
      str(x->export_block);
      str(x->export_abi);
      str(x->abi_profile);
      flag(x->has_explicit_abi);
      flag(x->is_union);
      params(x->template_params);
      type(x->from_iface.get());
      types(x->ifaces);
      fields(x->fields);
      fns(x->methods);
    }
    u32(static_cast<uint32_t>(fm.export_blocks.size()));
    for (const auto *x : fm.export_blocks) str(*x);
    u32(static_cast<uint32_t>(fm.impls.size()));
    for (const auto *x : fm.impls) {
      str(x->ns_prefix);
      str(x->export_block);
      flag(x->current_scope);
      loc(x->loc);
      str(x->class_name);
      params(x->template_params);
      fns(x->methods);
    }
    u32(static_cast<uint32_t>(fm.functions.size()));
    for (const auto *x : fm.functions) fn(*x);
    u32(static_cast<uint32_t>(fm.tests.size()));
    for (const auto *x : fm.tests) {
      loc(x->loc);
      str(x->name);
      body(x->body);
    }
    u32(static_cast<uint32_t>(fm.reexports.size()));
    for (const auto *x : fm.reexports) {
      loc(x->loc);
      str(x->block_name);
      str(x->abi_profile);
      str(x->target_name);
    }
  }

  // The file: magic, representation, revision, digest of the rest, then the configuration, the
  // string table, the body table and the module.
  std::vector<uint8_t> finish(const module_hir_config &config, std::vector<uint8_t> module_bytes) {
    std::vector<uint8_t> file(k_magic, k_magic + sizeof k_magic);
    out_ = &file;
    fixed32(k_representation_a);
    fixed32(k_revision);
    file.resize(k_payload_at);
    raw_str(config.compiler_id);
    raw_str(config.target_triplet);
    raw_str(config.edition);
    tavl(config.build_config);
    u32(static_cast<uint32_t>(strings_.size()));
    for (const auto &s : strings_) raw_str(s);
    u32(module_name_);
    u32(static_cast<uint32_t>(bodies_.size()));
    for (const auto &b : bodies_) file.insert(file.end(), b.begin(), b.end());
    file.insert(file.end(), module_bytes.begin(), module_bytes.end());
    ta_sha256(file.data() + k_payload_at, file.size() - k_payload_at, file.data() + k_digest_at);
    return file;
  }

  std::vector<uint8_t> *out_ = &payload;
  uint32_t module_name_ = 0;

  // The module's name, in the string table before the bodies: a reader qualifies names with it.
  void module_name(const std::string &n) {
    auto [it, fresh] = str_idx_.try_emplace(n, static_cast<uint32_t>(strings_.size()));
    if (fresh) strings_.push_back(n);
    module_name_ = it->second;
  }

private:
  std::unordered_map<std::string, uint32_t> str_idx_;
  std::vector<std::string> strings_;
  std::vector<std::vector<uint8_t>> bodies_;
};

struct bad_hir {
  std::string what;
};

class reader {
public:
  reader(const uint8_t *data, size_t size) : p_(data), end_(data + size) {}

  [[noreturn]] void fail(const std::string &what) { throw bad_hir{what}; }

  void need(size_t n) {
    if (static_cast<size_t>(end_ - p_) < n) fail("the file ends inside a record");
  }
  uint8_t u8() {
    need(1);
    return *p_++;
  }
  uint64_t u64() {
    uint64_t v = 0;
    for (unsigned shift = 0;; shift += 7) {
      const uint8_t b = u8();
      if (shift == 63 && b > 1) fail("a number is out of range");
      v |= static_cast<uint64_t>(b & 0x7f) << shift;
      if (!(b & 0x80)) return v;
      if (shift == 63) fail("a number is out of range");
    }
  }
  uint32_t u32() {
    const uint64_t v = u64();
    if (v > std::numeric_limits<uint32_t>::max()) fail("a number is out of range");
    return static_cast<uint32_t>(v);
  }
  uint32_t fixed32() {
    need(4);
    uint32_t v = 0;
    for (int i = 0; i < 4; ++i) v |= static_cast<uint32_t>(p_[i]) << (8 * i);
    p_ += 4;
    return v;
  }
  double f64() {
    uint64_t bits = u64();
    double v = 0;
    std::memcpy(&v, &bits, sizeof v);
    return v;
  }
  bool flag() {
    uint8_t v = u8();
    if (v > 1) fail("invalid flag value");
    return v == 1;
  }
  // A count of records of at least `min_size` bytes each: never more than the rest can hold.
  uint32_t count(size_t min_size = 1) {
    uint32_t n = u32();
    if (static_cast<uint64_t>(n) * min_size > static_cast<uint64_t>(end_ - p_)) fail("a count exceeds the file");
    return n;
  }
  std::string raw_str() {
    uint32_t n = count();
    std::string s(reinterpret_cast<const char *>(p_), n);
    p_ += n;
    return s;
  }
  std::string str() {
    uint32_t i = u32();
    if (i >= strings_.size()) fail("a string reference is out of range");
    return strings_[i];
  }
  // A name of the module gets the module's prefix when it is read for a client.
  std::string name() {
    std::string text = str();
    if (flag() && !prefix_.empty()) text = prefix_ + text;
    return text;
  }
  std::string prefix_; // set once the module's name is read, when its names are qualified
  bool qualify_ = false;

  source_loc loc() {
    source_loc l;
    l.line = u32();
    l.col = u32();
    l.file_id = u32();
    if (files_ != 0 && l.file_id >= files_) fail("a position names an unknown file");
    return l;
  }
  template <class E>
  E kind(E last) {
    uint32_t v = u32();
    if (v > static_cast<uint32_t>(last)) fail("an unknown node kind");
    return static_cast<E>(v);
  }

  struct depth_guard {
    reader &r;
    explicit depth_guard(reader &rr) : r(rr) {
      if (++r.depth_ > k_max_depth) r.fail("nodes are nested too deeply");
    }
    ~depth_guard() { --r.depth_; }
  };

  tavl_value tavl() {
    depth_guard g(*this);
    tavl_value v;
    v.kind = kind(tavl_kind::array_v);
    switch (v.kind) {
      case tavl_kind::bool_v: v.bool_val = flag(); break;
      case tavl_kind::int_v: v.int_val = static_cast<int64_t>(u64()); break;
      case tavl_kind::float_v: v.float_val = f64(); break;
      case tavl_kind::str_v: v.str_val = raw_str(); break;
      default: break;
    }
    v.is_named_tuple = flag();
    for (uint32_t n = count(); n > 0; --n) {
      std::string k = raw_str();
      v.fields.emplace_back(std::move(k), tavl());
    }
    for (uint32_t n = count(); n > 0; --n) v.elems.push_back(tavl());
    return v;
  }

  type_ptr type() {
    if (!flag()) return nullptr;
    depth_guard g(*this);
    auto t = std::make_unique<type_expr>();
    t->kind = kind(type_expr_kind::infer_type_param);
    t->loc = loc();
    t->name = name();
    t->is_mut = flag();
    t->is_pure = flag();
    for (uint32_t n = count(); n > 0; --n) t->args.push_back(type());
    for (uint32_t n = count(); n > 0; --n) t->fn_param_is_mut.push_back(flag());
    t->fn_ret_type = type();
    t->expr_args = exprs();
    for (uint32_t n = count(); n > 0; --n) {
      type_arg a;
      a.is_expr = flag();
      a.type = type();
      a.expr_val = expr_node();
      t->app_args.push_back(std::move(a));
    }
    t->field_names = strs();
    return t;
  }

  expr_ptr expr_node() {
    if (!flag()) return nullptr;
    depth_guard g(*this);
    auto e = std::make_unique<expr>();
    e->kind = kind(expr_kind::infer_const_param);
    e->loc = loc();
    e->int_val = u64();
    e->float_val = f64();
    e->bool_val = flag();
    e->text = name();
    e->lit_prefix = str();
    e->op = kind(token_kind::shr_eq);
    e->lhs = expr_node();
    e->rhs = expr_node();
    e->else_expr = expr_node();
    e->or_is_return = flag();
    e->or_is_block = flag();
    e->or_body = stmts();
    e->target_type = type();
    e->elems = exprs();
    e->elem_names = strs();
    e->lambda_fn = fn_ptr();
    return e;
  }

  stmt_ptr stmt_node() {
    if (!flag()) return nullptr;
    depth_guard g(*this);
    auto s = std::make_unique<stmt>();
    s->kind = kind(stmt_kind::continue_stmt);
    s->loc = loc();
    s->name = str();
    s->names = strs();
    for (uint32_t n = count(); n > 0; --n) s->names_mut.push_back(flag());
    s->is_mut = flag();
    s->is_const_if = flag();
    s->is_const_for = flag();
    s->with_remainder = flag();
    s->is_errdefer = flag();
    s->type = type();
    s->expr1 = expr_node();
    s->expr2 = expr_node();
    s->init_stmt = stmt_node();
    s->step_stmt = stmt_node();
    s->assign_op = kind(token_kind::shr_eq);
    s->range_inclusive = flag();
    s->body = stmts();
    s->else_body = stmts();
    for (uint32_t n = count(); n > 0; --n) {
      match_arm a;
      a.loc = loc();
      a.is_else = flag();
      a.is_value_arm = flag();
      a.type = type();
      a.value_expr = expr_node();
      a.body = stmts();
      s->match_arms.push_back(std::move(a));
    }
    s->local_fn_decl = fn_ptr();
    return s;
  }

  std::vector<expr_ptr> exprs() {
    std::vector<expr_ptr> v;
    for (uint32_t n = count(); n > 0; --n) v.push_back(expr_node());
    return v;
  }
  std::vector<stmt_ptr> stmts() {
    std::vector<stmt_ptr> v;
    for (uint32_t n = count(); n > 0; --n) v.push_back(stmt_node());
    return v;
  }
  std::vector<std::string> strs() {
    std::vector<std::string> v;
    for (uint32_t n = count(); n > 0; --n) v.push_back(str());
    return v;
  }

  // Each body of the table belongs to exactly one declaration; one nested in a body comes before it.
  std::vector<stmt_ptr> body() {
    uint32_t i = u32();
    if (i >= body_limit_ || i >= bodies_.size()) fail("a body reference is out of range");
    if (taken_[i]) fail("a body is referenced twice");
    taken_[i] = true;
    return std::move(bodies_[i]);
  }

  param_decl param() {
    param_decl p;
    p.loc = loc();
    p.name = str();
    p.is_mut = flag();
    p.is_copy = flag();
    p.is_move = flag();
    p.is_const = flag();
    p.is_type_param = flag();
    p.is_vaargs = flag();
    p.is_vatypes = flag();
    p.is_this = flag();
    p.type = type();
    p.default_expr = expr_node();
    p.default_type = type();
    return p;
  }
  std::vector<param_decl> params() {
    std::vector<param_decl> v;
    for (uint32_t n = count(); n > 0; --n) v.push_back(param());
    return v;
  }
  std::vector<field_decl> fields() {
    std::vector<field_decl> v;
    for (uint32_t n = count(); n > 0; --n) {
      field_decl f;
      f.loc = loc();
      f.name = str();
      f.is_mut = flag();
      f.type = type();
      f.default_expr = expr_node();
      v.push_back(std::move(f));
    }
    return v;
  }
  std::vector<type_ptr> types() {
    std::vector<type_ptr> v;
    for (uint32_t n = count(); n > 0; --n) v.push_back(type());
    return v;
  }

  fn_decl fn() {
    depth_guard g(*this);
    fn_decl f;
    f.loc = loc();
    f.name = str();
    f.owner_class = str();
    f.export_block = str();
    f.export_abi = str();
    f.ns_prefix = str();
    for (uint32_t n = count(); n > 0; --n) {
      capture_decl c;
      c.loc = loc();
      c.kind = kind(capture_kind::default_ref);
      c.name = str();
      c.is_mut = flag();
      c.type = type();
      c.init = expr_node();
      f.captures.push_back(std::move(c));
    }
    f.params = params();
    f.ret_type = type();
    f.body = body();
    f.has_body = flag();
    f.is_dtor = flag();
    f.is_ctor = flag();
    f.is_copy = flag();
    f.is_move = flag();
    f.is_swap = flag();
    f.is_const_fn = flag();
    f.is_pure = flag();
    f.is_unsafe = flag();
    f.is_literal_op = flag();
    f.literal_prefix = str();
    f.is_deleted = flag();
    f.is_defaulted = flag();
    return f;
  }
  std::shared_ptr<fn_decl> fn_ptr() {
    if (!flag()) return nullptr;
    return std::make_shared<fn_decl>(fn());
  }
  std::vector<fn_decl> fns() {
    std::vector<fn_decl> v;
    for (uint32_t n = count(); n > 0; --n) v.push_back(fn());
    return v;
  }

  void read(module_ast &m, module_hir_config &config) {
    need(k_payload_at);
    if (std::memcmp(p_, k_magic, sizeof k_magic) != 0) fail("not a .tamod file");
    p_ += sizeof k_magic;
    if (fixed32() != k_representation_a) fail("a representation of the module this compiler does not read");
    if (const uint32_t rev = fixed32(); rev != k_revision) {
      fail("unsupported revision " + std::to_string(rev) + " of the module representation (this compiler reads " +
           std::to_string(k_revision) + ")");
    }
    uint8_t digest[TA_HASH_SIZE];
    ta_sha256(p_ + TA_HASH_SIZE, static_cast<size_t>(end_ - p_) - TA_HASH_SIZE, digest);
    if (std::memcmp(digest, p_, TA_HASH_SIZE) != 0) fail("the file is damaged or incomplete (digest mismatch)");
    p_ += TA_HASH_SIZE;

    config.compiler_id = raw_str();
    config.target_triplet = raw_str();
    config.edition = raw_str();
    config.build_config = tavl();
    for (uint32_t n = count(); n > 0; --n) strings_.push_back(raw_str());
    m.module_name = str();
    if (qualify_) prefix_ = m.module_name + "::";

    const uint32_t nbodies = count();
    bodies_.resize(nbodies);
    taken_.assign(nbodies, false);
    for (uint32_t i = 0; i < nbodies; ++i) {
      body_limit_ = i;
      bodies_[i] = stmts();
    }
    body_limit_ = nbodies;

    m.source_files = strs();
    files_ = static_cast<uint32_t>(m.source_files.size());
    for (uint32_t n = count(); n > 0; --n) {
      import_decl x;
      x.loc = loc();
      x.is_source_mod = flag();
      x.is_logical_path = flag();
      x.primary = str();
      x.block = str();
      x.alias = str();
      m.imports.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      using_decl x;
      x.loc = loc();
      x.alias = str();
      x.ns_prefix = str();
      x.export_block = str();
      x.target = type();
      m.usings.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      error_decl x;
      x.loc = loc();
      x.path = str();
      x.ns_prefix = str();
      x.export_block = str();
      m.errors.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      const_decl x;
      x.loc = loc();
      x.name = str();
      x.ns_prefix = str();
      x.export_block = str();
      x.type = type();
      x.init = expr_node();
      m.consts.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      static_decl x;
      x.loc = loc();
      x.name = str();
      x.ns_prefix = str();
      x.export_block = str();
      x.is_mut = flag();
      x.type = type();
      x.init = expr_node();
      m.statics.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      enum_decl x;
      x.loc = loc();
      x.name = str();
      x.ns_prefix = str();
      x.export_block = str();
      x.is_flags = flag();
      x.underlying_type = type();
      for (uint32_t k = count(); k > 0; --k) {
        enum_variant_decl v;
        v.loc = loc();
        v.name = str();
        v.value_expr = expr_node();
        x.variants.push_back(std::move(v));
      }
      m.enums.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      interface_decl x;
      x.loc = loc();
      x.name = str();
      x.ns_prefix = str();
      x.export_block = str();
      x.template_params = params();
      x.parents = types();
      x.fields = fields();
      x.methods = fns();
      m.interfaces.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      class_decl x;
      x.loc = loc();
      x.name = str();
      x.ns_prefix = str();
      x.export_block = str();
      x.export_abi = str();
      x.abi_profile = str();
      x.has_explicit_abi = flag();
      x.is_union = flag();
      x.template_params = params();
      x.from_iface = type();
      x.ifaces = types();
      x.fields = fields();
      x.methods = fns();
      m.classes.push_back(std::move(x));
    }
    m.export_blocks = strs();
    for (uint32_t n = count(); n > 0; --n) {
      impl_decl x;
      x.ns_prefix = str();
      x.export_block = str();
      x.current_scope = flag();
      x.loc = loc();
      x.class_name = str();
      x.template_params = params();
      x.methods = fns();
      m.impls.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) m.functions.push_back(fn());
    for (uint32_t n = count(); n > 0; --n) {
      test_decl x;
      x.loc = loc();
      x.name = str();
      x.body = body();
      m.tests.push_back(std::move(x));
    }
    for (uint32_t n = count(); n > 0; --n) {
      module_ast::reexport x;
      x.loc = loc();
      x.block_name = str();
      x.abi_profile = str();
      x.target_name = str();
      m.reexports.push_back(std::move(x));
    }
    if (p_ != end_) fail("unexpected data after the module");
    for (uint32_t i = 0; i < nbodies; ++i) {
      if (!taken_[i]) fail("a body belongs to no declaration");
    }
  }

private:
  const uint8_t *p_;
  const uint8_t *end_;
  uint32_t depth_ = 0;
  uint32_t files_ = 0;
  uint32_t body_limit_ = 0;
  std::vector<std::string> strings_;
  std::vector<std::vector<stmt_ptr>> bodies_;
  std::vector<bool> taken_;
};

// The first place two configurations differ, as a path of keys.
std::string tavl_difference(const tavl_value &a, const tavl_value &b, const std::string &path) {
  const std::string here = path.empty() ? "ta::build" : path;
  if (a.kind != b.kind || a.is_named_tuple != b.is_named_tuple) return here;
  switch (a.kind) {
    case tavl_kind::bool_v: if (a.bool_val != b.bool_val) return here; break;
    case tavl_kind::int_v: if (a.int_val != b.int_val) return here; break;
    case tavl_kind::float_v:
      if (std::memcmp(&a.float_val, &b.float_val, sizeof a.float_val) != 0) return here;
      break;
    case tavl_kind::str_v: if (a.str_val != b.str_val) return here; break;
    default: break;
  }
  for (const auto &[k, v] : a.fields) {
    auto it = std::find_if(b.fields.begin(), b.fields.end(), [&](const auto &f) { return f.first == k; });
    if (it == b.fields.end()) return here + "." + k;
    if (auto d = tavl_difference(v, it->second, here + "." + k); !d.empty()) return d;
  }
  for (const auto &[k, v] : b.fields) {
    auto it = std::find_if(a.fields.begin(), a.fields.end(), [&](const auto &f) { return f.first == k; });
    if (it == a.fields.end()) return here + "." + k;
  }
  if (a.elems.size() != b.elems.size()) return here;
  for (size_t i = 0; i < a.elems.size(); ++i) {
    if (auto d = tavl_difference(a.elems[i], b.elems[i], here + "[" + std::to_string(i) + "]"); !d.empty()) return d;
  }
  return {};
}

} // namespace

std::vector<uint8_t> write_module_hir(const module_ast &m, const std::vector<bool> &top_if_choices,
                                      const module_hir_config &config) {
  flat_module fm;
  size_t next = 0;
  if (!flatten(m, top_if_choices, next, fm)) return {};
  name_binder names(fm);
  names.run();
  writer w;
  w.names = &names;
  w.module_name(m.module_name);
  w.module(m, fm);
  return w.finish(config, std::move(w.payload));
}

bool read_module_hir(const uint8_t *data, size_t size, module_ast &out, module_hir_config &config,
                     std::string &error, bool qualify_names) {
  try {
    reader r(data, size);
    r.qualify_ = qualify_names;
    module_ast m;
    r.read(m, config);
    out = std::move(m);
    return true;
  } catch (const bad_hir &e) {
    error = e.what;
    return false;
  }
}

std::string module_hir_config_mismatch(const module_hir_config &have, const module_hir_config &want) {
  if (have.compiler_id != want.compiler_id) {
    return "prepared by compiler " + have.compiler_id + ", this one is " + want.compiler_id;
  }
  if (have.target_triplet != want.target_triplet) {
    return "prepared for target " + have.target_triplet + ", not " + want.target_triplet;
  }
  if (have.edition != want.edition) return "prepared for language edition " + have.edition + ", not " + want.edition;
  if (auto d = tavl_difference(have.build_config, want.build_config, {}); !d.empty()) {
    return "prepared with another value of " + d;
  }
  return {};
}

} // namespace ta_comp
