// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0
//
// Compiler correctness regressions:
//   - a value-returning function must return on every path (no implicit zero / null `ref`);
//   - CT == RT integer arithmetic: folding and `const fn` wrap to the type's width exactly like
//     run time, operations that trap at run time are compile errors in constant expressions,
//     and literals must fit their type;
//   - a `move` inside a loop must not leave an outer variable moved when control returns to the
//     loop head (end of body, `continue`, loop condition, C-style step), and a variable used by
//     a pending `defer` cannot be moved;
//   - borrows cannot outlive their owner through call side effects, `swap`, destructuring,
//     by-reference lambda captures, statics, types first built inside a body, or owners
//     allocated by a local arena; one call cannot get a mutable and a shared view of the same
//     object; a narrowed variant cannot be retyped through a `ref mut` alias or a `mut` call;
//   - `&&` / `||` evaluate the right operand only when the left one does not decide the result;
//   - a failed `assert` outside a test body stops the program (it is not undefined behaviour);
//   - `==` / `!=` of a variant and one of its alternatives is rejected (only `flags(E)` and `E` mix);
//   - compile-time strings in `const fn`s and `const view(u8)` parameters, `const for` over a
//     range, `pure fn`s run at compile time, methods of enums and flag sets, a `pure fn` that
//     returns a class through memory, and what a callee writing an argument may keep of others;
//     an error inside a template instance names the calls that asked for it.
//
// Usage: test_compiler_regressions <path/to/ta> <fixtures/regressions>

#include "ta_compiler/compiler.hpp"

#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <string>

namespace fs = std::filesystem;

namespace {

int g_failures = 0;

void expect_compile_fail(const std::string &src, const std::string &substr, int line) {
  ta_comp::compile_options opts;
  auto r = ta_comp::compile_source(src, opts);
  if (r.ok()) {
    std::cerr << __FILE__ << ":" << line << " expected compile failure containing '" << substr
              << "', but compilation succeeded\n";
    ++g_failures;
    return;
  }
  if (r.error.find(substr) == std::string::npos) {
    std::cerr << __FILE__ << ":" << line << " expected error containing '" << substr << "', got: " << r.error
              << "\n";
    ++g_failures;
  }
}

// Runs the fixture's `test` blocks with `ta test` at -O0 and -O2.
void expect_fixture_tests_pass(const std::string &ta, const fs::path &fixture, int line) {
  for (const char *opt : {"-O0", "-O2"}) {
    const std::string cmd = "\"" + ta + "\" test \"" + fixture.string() + "\" " + opt + " >/dev/null 2>&1";
    if (std::system(cmd.c_str()) != 0) {
      std::cerr << __FILE__ << ":" << line << " tests of " << fixture.filename().string() << " failed at "
                << opt << "\n";
      ++g_failures;
    }
  }
}

void test_missing_return(const std::string &ta, const fs::path &fixtures) {
  const std::string msg = "does not return a value on every path";
  expect_compile_fail("module m\nfn f(c : i32) : i32 {\n  if c > 0 { return 1 }\n}\n", msg, __LINE__);
  expect_compile_fail("module m\nfn f(c : i32, r : ref i32) : ref i32 {\n  if c > 0 { return r }\n}\n", msg,
                      __LINE__);
  expect_compile_fail("module m\nfn f(c : i32) : view(u8) {\n  if c > 0 { return {} }\n}\n", msg, __LINE__);
  expect_compile_fail("module m\nfn f(c : i32) : i32 {\n  while c > 0 { return 1 }\n}\n", msg, __LINE__);
  expect_compile_fail("module m\nfn f(c : i32) : i32 {\n  while true { if c > 0 { break }\n    return 1 }\n}\n",
                      msg, __LINE__);
  expect_compile_fail("module m\nfn f(c : bool) : i32 {\n  match c {\n    true { return 1 }\n  }\n}\n", msg,
                      __LINE__);
  expect_compile_fail("module m\nfn f(c : i32) : i32 {\n  match c {\n    1 { return 1 }\n    2 { return 2 }\n  }\n}\n",
                      msg, __LINE__);
  expect_compile_fail("module m\nfn f(n : i32) : i32 {\n  for i := 0..n { return i }\n}\n", msg, __LINE__);
  expect_compile_fail("module m\nfn f() : i32 {\n  const if ta::sizeof(i32) == 8 { return 8 }\n}\n", msg, __LINE__);
  expect_compile_fail("module m\nclass c { v : i32 = 3 }\nfn f(x : i32) : c {\n  if x > 0 { return {} }\n}\n", msg,
                      __LINE__);
  expect_fixture_tests_pass(ta, fixtures / "returns_all_paths.ta", __LINE__);
}

void test_ignored_errors(const std::string &ta, const fs::path &fixtures) {
  const std::string head = "module m\nerror e { bad }\nfn f() : variant(i32, error) { return e::bad }\n"
                           "fn g() : error { return e::bad }\n";
  const std::string msg = "is ignored: handle the error with 'or'";
  expect_compile_fail(head + "fn h() { f() }\n", "variant(i32,error) " + msg, __LINE__);
  expect_compile_fail(head + "fn h() : error { g() }\n", "type error " + msg, __LINE__);
  expect_compile_fail(head + "fn h() { do { g() } }\n", msg, __LINE__);
  expect_compile_fail(head + "fn h() { g() or { f() } }\n", msg, __LINE__);
  expect_compile_fail(head + "fn k() : variant(i32, bool, error) { return 1 }\nfn h() { k() }\n", "or 'match'",
                      __LINE__);
  expect_fixture_tests_pass(ta, fixtures / "errors_handled.ta", __LINE__);
}

void test_const_arithmetic(const std::string &ta, const fs::path &fixtures) {
  auto fn_body = [](const std::string &body) { return "module m\nfn f() : i64 {\n  " + body + "\n}\n"; };
  expect_compile_fail(fn_body("return i64(-9223372036854775807 - 1) / i64(-1)"), "signed division overflow",
                      __LINE__);
  expect_compile_fail(fn_body("return i64(i32(-2147483647 - 1) % i32(-1))"), "signed division overflow", __LINE__);
  expect_compile_fail(fn_body("return i64(7) / i64(0)"), "division by zero", __LINE__);
  expect_compile_fail(fn_body("return i64(i32(1) << i32(40))"), "shift count out of range", __LINE__);
  expect_compile_fail(fn_body("return i64(i32(1) >> i32(-1))"), "shift count out of range", __LINE__);
  expect_compile_fail(fn_body("x : u8 = 256\n  return i64(x)"), "does not fit in u8", __LINE__);
  expect_compile_fail(fn_body("x : i32 = 3000000000\n  return i64(x)"), "does not fit in i32", __LINE__);
  expect_compile_fail(fn_body("x : i8 = 128\n  return i64(x)"), "does not fit in i8", __LINE__);
  expect_compile_fail(fn_body("x : u32 = -1\n  return i64(x)"), "does not fit in u32", __LINE__);
  expect_compile_fail(fn_body("return i64(u8(300))"), "does not fit in u8", __LINE__);
  expect_compile_fail(fn_body("return 99999999999999999999999"), "exceeds 64 bits", __LINE__);
  expect_compile_fail("module m\nconst fn g() : i32 { return i32(1) << i32(32) }\nk : const i32 = g()\n",
                      "shift count out of range", __LINE__);
  expect_compile_fail("module m\nconst fn g() : u8 { x : u8 = 300\n  return x }\nk : const u8 = g()\n",
                      "does not fit in u8", __LINE__);
  // A 128-bit value outside the int64 range cannot be a const fn result yet: an explicit error,
  // never a silently truncated value.
  expect_compile_fail("module m\nconst fn g() : i128 { return i128(u64(18446744073709551615)) }\nk : const i128 = g()\n",
                      "out of the supported compile-time range", __LINE__);
  expect_fixture_tests_pass(ta, fixtures / "ct_eq_rt.ta", __LINE__);
}

void test_loop_moves(const std::string &ta, const fs::path &fixtures) {
  const std::string prelude =
      "module m\n"
      "static heap : mut array(u8, 256) = {}\n"
      "error oom\n"
      "fn allocate(size : usize, align : usize) : variant(pointer, error) {\n"
      "  v := heap.view_mut()\n"
      "  return pointer(usize(v.ptr))\n"
      "}\n"
      "fn free(ptr : pointer, size : usize, align : usize) : error { return error(0) }\n"
      "class res { v : i32 = 0 }\n"
      "fn take(u : move unique res) {}\n"
      "fn takes(s : move shared res) {}\n"
      "fn eat(u : move unique res) : bool { return false }\n"
      "fn peek(u : ref unique res) : i32 { return u.v }\n";
  auto fn_src = [&](const std::string &body) {
    return prelude + "fn f() : error {\n  u : mut unique res = unique(res, {v := 1}) or return oom\n" + body +
           "\n  return error(0)\n}\n";
  };
  const std::string loop_msg = "in an earlier iteration of the loop";
  expect_compile_fail(fn_src("  for i := 0..3 { take(move u) }"), loop_msg, __LINE__);
  expect_compile_fail(fn_src("  n : mut i32 = 0\n  while n < 3 { n += 1\n    take(move u) }"), loop_msg, __LINE__);
  expect_compile_fail(fn_src("  for i := 0..3 {\n    if i == 1 { take(move u) }\n  }"), loop_msg, __LINE__);
  expect_compile_fail(fn_src("  for i := 0..3 {\n    take(move u)\n    if i == 1 { continue }\n"
                             "    u = unique(res, {v := 2}) or return oom\n  }"),
                      loop_msg, __LINE__);
  expect_compile_fail(fn_src("  for i := 0..2 { t := {move u, 1} }"), loop_msg, __LINE__);
  expect_compile_fail(fn_src("  w : mut unique res = unique(res, {v := 6}) or return oom\n"
                             "  for i := 0..2 { w = move u }"),
                      loop_msg, __LINE__);
  expect_compile_fail(fn_src("  for i := 0..2 {\n    l := fn [move u] () : i32 { return 1 }\n  }"), loop_msg,
                      __LINE__);
  expect_compile_fail(fn_src("  for i := 0..2 {\n    for j := 0..2 { take(move u)\n      break }\n  }"), loop_msg,
                      __LINE__);
  expect_compile_fail(prelude + "fn f() : error {\n  s := shared(res, {v := 5}) or return oom\n"
                                "  for i := 0..3 { takes(move s) }\n  return error(0)\n}\n",
                      loop_msg, __LINE__);
  expect_compile_fail(fn_src("  while eat(move u) { }"), loop_msg, __LINE__);
  expect_compile_fail(fn_src("  for i : mut i32 = 0; i < 3; take(move u) { }"), loop_msg,
                      __LINE__);
  expect_compile_fail(fn_src("  seen : mut i32 = 0\n  defer seen = peek(u)\n  take(move u)"), "use of moved variable 'u' (moved at 18:13)",
                      __LINE__);
  expect_fixture_tests_pass(ta, fixtures / "loop_moves.ta", __LINE__);
}

void test_borrow_escapes(const std::string &ta, const fs::path &fixtures) {
  const std::string prelude =
      "module m\n"
      "class vholder { v : view(i32) }\n"
      "class vbox {\n  v : view(i32)\n  mut fn set(w : view(i32)) { this.v = w }\n}\n"
      "class buf {\n  a : mut array(i32, 4) = {42, 42, 42, 42}\n  dtor { this.a[0] = 0 }\n}\n"
      "fn setv(h : ref mut vholder, v : view(i32)) { h.v = v }\n"
      "fn setr(r : ref mut view(i32), v : view(i32)) { r = v }\n"
      "fn setvv(o : view(mut view(i32)), v : view(i32)) { o[0] = v }\n"
      "fn reset(v : ref mut variant(i64, view(i32)), w : view(i32)) { v = w }\n"
      "fn cp(d : view(mut i32), s : view(i32)) { d[0] = s[0] }\n"
      "interface gi { fn get() : i32 }\n"
      "class bi : gi {\n  a : mut array(i32, 4) = {42, 42, 42, 42}\n"
      "  fn get() : i32 { return this.a[0] }\n}\n"
      "static sv : mut view(i32) = {}\n";
  const std::string escape = "does not live long enough";
  auto fn_src = [&](const std::string &body) { return prelude + "fn f() : i32 {\n" + body + "\n  return 0\n}\n"; };
  const std::string outer_c = "  c : array(i32, 4) = {1, 1, 1, 1}\n";
  // (a) store through a call / method / `ref mut` / view of views
  expect_compile_fail(fn_src("  h : mut vholder = {}\n  do {\n    b : buf = {}\n    setv(h, b.a.view())\n  }"), escape,
                      __LINE__);
  expect_compile_fail(fn_src(outer_c + "  h : mut vbox = {c.view()}\n  do {\n    b : buf = {}\n    h.set(b.a.view())\n  }"),
                      escape, __LINE__);
  expect_compile_fail(fn_src(outer_c + "  v : mut view(i32) = c.view()\n  do {\n    b : buf = {}\n    setr(v, b.a.view())\n  }"),
                      escape, __LINE__);
  expect_compile_fail(fn_src(outer_c + "  o : mut array(view(i32), 1) = {c.view()}\n  do {\n    b : buf = {}\n"
                                       "    setvv(o.view_mut(), b.a.view())\n  }"),
                      escape, __LINE__);
  // (b) swap / destructuring
  expect_compile_fail(fn_src(outer_c + "  v : mut view(i32) = c.view()\n  do {\n    b : buf = {}\n"
                                       "    w : mut view(i32) = b.a.view()\n    swap(v, w)\n  }"),
                      escape, __LINE__);
  expect_compile_fail(fn_src(outer_c + "  v : mut view(i32) = c.view()\n  n : mut i32 = 0\n  do {\n    b : buf = {}\n"
                                       "    {v, n} = {b.a.view(), 1}\n  }"),
                      escape, __LINE__);
  // (c) by-reference capture
  expect_compile_fail(fn_src(outer_c + "  v : mut view(i32) = c.view()\n  do {\n    b : buf = {}\n"
                                       "    st := fn [&v, &b] () { v = b.a.view() }\n    st()\n  }"),
                      "into a by-reference capture", __LINE__);
  // (d) static
  expect_compile_fail(fn_src("  b : buf = {}\n  sv = b.a.view()"), "stored in static 'sv'", __LINE__);
  // (e) types first built inside a body
  expect_compile_fail(fn_src("  o : bi = {}\n  r : mut runtime gi = o\n  do {\n    b : bi = {}\n    r = b\n  }"), escape,
                      __LINE__);
  expect_compile_fail(fn_src("  r : mut variant(ref i32, void) = {}\n  do {\n    b : buf = {}\n"
                             "    r = b.a.get(usize(0))\n  }"),
                      escape, __LINE__);
  // (g) same-call aliasing
  expect_compile_fail(fn_src("  a : mut array(i32, 2) = {1, 1}\n  cp(a.view_mut(), a.view())"),
                      "conflicting mutable borrow", __LINE__);
  // `ref` to a local returned
  expect_compile_fail(prelude + "fn g(p : view(i32)) : ref view(i32) {\n  v : view(i32) = p\n  return v\n}\n",
                      "cannot return a borrow of local 'v'", __LINE__);
  // narrowing
  expect_compile_fail(fn_src("  arr : array(i32, 2) = {1, 2}\n  v : mut variant(i64, view(i32)) = i64(5)\n"
                             "  if v is i64 {\n    reset(v, arr.view())\n  }"),
                      "while it is narrowed", __LINE__);
  expect_compile_fail(fn_src("  arr : array(i32, 2) = {1, 2}\n  v : mut variant(i64, view(i32)) = i64(5)\n"
                             "  r : ref mut variant(i64, view(i32)) = v\n"
                             "  if v is i64 {\n    r = arr.view()\n    return i32(v)\n  }"),
                      "while mutably borrowed by 'r'", __LINE__);
  expect_compile_fail(fn_src("  v : mut variant(i64, f64) = i64(5)\n  r : ref mut variant(i64, f64) = v\n"
                             "  match v {\n    i64 { r = f64(1.0) }\n    else { }\n  }"),
                      "while mutably borrowed by 'r'", __LINE__);

  // (f) owners allocated by a local arena
  const std::string arena =
      "module m\n"
      "class res { v : i32 = 0 }\n"
      "class arena {\n"
      "  buf : array(u8, 64) = {}\n"
      "  mut fn allocate(size : usize, align : usize) : variant(pointer, error) {\n"
      "    v := this.buf.view_mut()\n    return pointer(usize(v.ptr))\n  }\n"
      "  mut fn free(ptr : pointer, size : usize, align : usize) : error { return error(0) }\n"
      "}\n"
      "error oom\n"
      "fn make_in(a : ref mut arena) : variant(unique res, error) {\n"
      "  with allocator = a {\n    return unique(res, {v := 1})\n  }\n}\n"
      "fn take(u : move variant(unique res, error)) {}\n";
  auto arena_fn = [&](const std::string &ret, const std::string &body) {
    return arena + "fn g() : " + ret + " {\n" + body + "\n}\n";
  };
  const std::string outlive = "cannot outlive the allocator";
  expect_compile_fail(arena_fn("variant(unique res, error)", "  ar : mut arena = {}\n  return make_in(ar)"),
                      "would outlive the allocator", __LINE__);
  expect_compile_fail(arena_fn("variant(unique res, error)",
                               "  ar : mut arena = {}\n  with allocator = ar {\n    u := unique(res, {v := 2})\n"
                               "    return move u\n  }"),
                      "would outlive the allocator", __LINE__);
  expect_compile_fail(arena_fn("error", "  outer : mut variant(unique res, error) = oom\n  do {\n"
                                        "    ar : mut arena = {}\n    outer = make_in(ar)\n  }\n  return error(0)"),
                      outlive, __LINE__);
  expect_compile_fail(arena_fn("error", "  ar : mut arena = {}\n  u := make_in(ar)\n  take(move u)\n  return error(0)"),
                      outlive, __LINE__);
  expect_compile_fail(arena_fn("error", "  ar : mut arena = {}\n  u := make_in(ar)\n"
                                        "  l := fn [move u] () : i32 { return 1 }\n  return error(0)"),
                      "must not outlive it", __LINE__);
  expect_compile_fail(arena_fn("error", "  ar : mut arena = {}\n  u := make_in(ar)\n  ar = {}\n  return error(0)"),
                      "cannot write allocator 'ar' while 'u'", __LINE__);
  expect_compile_fail(arena_fn("error", "  ar : mut arena = {}\n  u := make_in(ar)\n  a2 := move ar\n  return error(0)"),
                      "cannot move allocator 'ar' while 'u'", __LINE__);
  expect_fixture_tests_pass(ta, fixtures / "borrow_effects.ta", __LINE__);
}

void test_short_circuit(const std::string &ta, const fs::path &fixtures) {
  expect_fixture_tests_pass(ta, fixtures / "short_circuit.ta", __LINE__);
}

void test_variant_equality(const std::string &ta, const fs::path &fixtures) {
  (void)ta;
  (void)fixtures;
  // `==` between a variant and one of its alternatives is not defined: narrow first.
  expect_compile_fail("module m\nerror busy\nfn f(v : variant(i32, error)) : bool {\n  return v == busy\n}\n",
                      "binary operator requires matching explicit types", __LINE__);
  expect_compile_fail("module m\nfn f(v : variant(i32, error)) : bool {\n  return 3 != v\n}\n",
                      "binary operator requires matching explicit types", __LINE__);
}

void test_value_and_borrow_rules() {
  expect_compile_fail("module m\nfn f() { v : variant(i32, f32) = {} }\n",
                      "variant without a void alternative", __LINE__);
  expect_compile_fail("module m\nclass a { x : i32 }\nclass b { y : i32 }\n"
                      "fn f() { v : variant(a, b) = {} }\n",
                      "variant without a void alternative", __LINE__);
  expect_compile_fail("module m\ninterface score { fn get() : i32 }\n"
                      "class counter : score { mut fn get() : i32 { return 1 } }\n",
                      "does not match interface", __LINE__);
  expect_compile_fail("module m\nclass item {\n  dtor {}\n  fn handoff() { consume(this) }\n}\n"
                      "fn consume(x : item) {}\n",
                      "cannot transfer ownership of borrowed receiver", __LINE__);

  const std::string prefix = "module m\nclass item { n : i32 }\n";
  expect_compile_fail(prefix +
                      "fn f(u : unique item) : ref item { return u.borrow() }\n",
                      "cannot return a borrow of local 'u'", __LINE__);
  expect_compile_fail(prefix +
                      "fn pass(u : unique item) : unique item { return move u }\n"
                      "fn f(u : unique item) : i32 { return pass(move u).borrow().n }\n",
                      "cannot borrow the payload of a temporary owner", __LINE__);
  expect_compile_fail(prefix +
                      "fn f(u : ref shared item) { _ := u.borrow_mut() }\n",
                      ".borrow_mut() requires a unique owner", __LINE__);
  expect_compile_fail(prefix +
                      "fn f(u : ref shared item) { v : variant(ref mut item, void) = u.borrow() }\n",
                      "type mismatch", __LINE__);
  expect_compile_fail(prefix +
                      "fn consume(u : unique item) {}\n"
                      "fn f(u : unique item) : i32 {\n"
                      "  r := u.borrow()\n  consume(move u)\n  return r.n\n}\n",
                      "while borrowed", __LINE__);
  expect_compile_fail(prefix +
                      "fn f(u : mut unique item) : i32 {\n"
                      "  r := u.borrow()\n  w := u.borrow_mut()\n  w.n = 4\n  return r.n\n}\n",
                      "while borrowed", __LINE__);
  expect_compile_fail("module m\nclass node { next : variant(ref node, void) = void() }\n"
                      "fn f() : node {\n"
                      "  x : mut node = {}\n  x.next = x\n  return move x\n}\n",
                      "cannot return a borrow of local 'x'", __LINE__);
}

void test_assert_outside_test(const std::string &ta, const fs::path &fixtures) {
  expect_fixture_tests_pass(ta, fixtures / "assert_outside_test_ok.ta", __LINE__);
  // The failing assertion must stop the run: `ta test` cannot report success.
  for (const char *opt : {"-O0", "-O2"}) {
    const std::string cmd = "ulimit -c 0; \"" + ta + "\" test \"" + (fixtures / "assert_outside_test_fail.ta").string() +
                            "\" " + opt + " >/dev/null 2>&1";
    if (std::system(cmd.c_str()) == 0) {
      std::cerr << __FILE__ << ":" << __LINE__ << " a failed assert outside a test did not stop the program at "
                << opt << "\n";
      ++g_failures;
    }
  }
}

void test_tuple_construction(const std::string &ta, const fs::path &fixtures) {
  expect_fixture_tests_pass(ta, fixtures / "tuple_construction.ta", __LINE__);
  const std::string head = "module m\nusing pair = {a:i32, b:bool}\nfn f() { p := pair";
  expect_compile_fail(head + "{a:=1, c:=true} }", "unknown tuple field", __LINE__);
  expect_compile_fail(head + "{a:=1, a:=2} }", "duplicate field name", __LINE__);
  expect_compile_fail(head + "{a:=1} }", "arity mismatch", __LINE__);
  expect_compile_fail(head + "{b:=1, a:=true} }", "type mismatch", __LINE__);
  expect_compile_fail("module m\nusing P = {i32,i32}\nfn f() : usize { return P.len }",
                      "use ta::lenof", __LINE__);
  expect_compile_fail("module m\nclass C { value:i32; ctor(v:i32) {value=v} }\nfn f() { x:=C{value:=7} }",
                      "field constructor was replaced", __LINE__);
  expect_compile_fail("module m\nclass C { value:i32; ctor(v:i32) {value=v} }\nfn f() { t:={value:=7}; x:C=t }",
                      "bypass the constructor", __LINE__);
  expect_compile_fail("module m\nfn f() { n := ta::lenof(i32) }", "expects a class or tuple", __LINE__);
  const std::string cls = "module m\nclass C { ctor {} }\n";
  for (const char *t : {"unique C", "shared C", "{unique C,i32}", "{x:shared C}", "array(unique C,1)"}) {
    expect_compile_fail(cls + "fn f() { x : " + t + " = {} }", "has no default constructor", __LINE__);
  }
  expect_compile_fail(cls + "pure fn f() { x : {C,i32} = {} }", "non-pure default ctor", __LINE__);
  expect_compile_fail("module m\nclass C { ctor : error {} }\nfn f() { x : {C,i32} = {} }",
                      "requires explicit error handling", __LINE__);
}

void test_compile_time_strings(const std::string &ta, const fs::path &fixtures) {
  expect_fixture_tests_pass(ta, fixtures / "ct_strings_methods.ta", __LINE__);
  const std::string tmpl = "module m\nfn f(xs : vaargs any) : i64 {\n  r : mut i64 = 0\n";
  expect_compile_fail("module m\nfn f(n : usize) : i64 {\n  r : mut i64 = 0\n"
                      "  const for i := 0..n { r += 1 }\n  return r\n}\n",
                      "range bounds must be compile-time integers", __LINE__);
  expect_compile_fail(tmpl + "  const for mut i := 0..2 { r += 1 }\n  return r\n}\n"
                             "fn g() : i64 { return f(1) }\n",
                      "mut", __LINE__);
  expect_compile_fail(tmpl + "  const for i := 0..5000 { r += 1 }\n  return r\n}\n"
                             "fn g() : i64 { return f(1) }\n",
                      "4096", __LINE__);
  // What the callee's argument type can refer to still flows into it.
  expect_compile_fail("module m\nclass keep { v : view(u8) }\n"
                      "fn put(k : ref mut keep, s : view(u8)) { k.v = s }\n"
                      "fn f(k : ref mut keep) {\n  a : array(u8, 2) = {1, 2}\n  put(k, a.view())\n}\n",
                      "outlives it", __LINE__);
  expect_compile_fail("module m\nconst fn bad() : i32 { return plain() }\nfn plain() : i32 { return 1 }\n"
                      "k : const i32 = bad()\n",
                      "non-const", __LINE__);
  // A compile error inside an instance points back at the call in the caller.
  expect_compile_fail("module m\nfn need(F : const view(u8)) : i32 {\n"
                      "  const if F.len == 0 { ta::compile_error(\"empty\") }\n  return 1\n}\n"
                      "fn g() : i32 { return need(\"\") }\n",
                      "note: in 'need' called at", __LINE__);
}

// A temporary may be changed by the call it is passed to, but a borrow of it ends with its
// statement.
void test_temporary_mut_args(const std::string &ta, const fs::path &fixtures) {
  expect_fixture_tests_pass(ta, fixtures / "temp_mut_args.ta", __LINE__);
  const std::string head = "module m\ninterface sink { mut fn put(x : i32) : i32 }\n"
                           "class acc : sink {\n  n : i32 = 0\n  mut fn put(x : i32) : i32 { n += x; return n }\n"
                           "  mut fn slot() : ref mut i32 { return n }\n}\n"
                           "fn make() : acc { return {n := 5} }\n"
                           "fn pick(a : ref mut acc) : ref mut i32 { return a.n }\n"
                           "fn keep(s : runtime mut sink) : runtime mut sink { return s }\n";
  for (const char *body : {"  r := pick(make())\n  r += 1\n", "  r := make().slot()\n  r += 1\n",
                           "  k := keep(make())\n  k.put(1)\n"}) {
    expect_compile_fail(head + "fn f() {\n" + body + "}\n", "a temporary does not live long enough", __LINE__);
  }
  // A float literal with an exponent must fit an f64.
  expect_compile_fail("module m\nfn f() : f64 { return 1e400 }\n", "float literal 1e400 exceeds f64", __LINE__);
  // A binding is not a call argument: it still needs a place.
  expect_compile_fail(head + "fn f() {\n  r : ref mut acc = make()\n  r.put(1)\n}\n",
                      "temporary", __LINE__);
}

// A function declared in an export block and defined below it is the same export as one defined
// in the block: same contract, same object, in either order.
void test_export_declarations() {
  expect_compile_fail("module m\nclass v1 {}\nexport v1 {}", "conflicts with an export block", __LINE__);
  expect_compile_fail("module m\nimpl { fn f() {} }", "no matching declaration", __LINE__);
  expect_compile_fail("module m\nclass C {}\nimpl C { fn f() {} }", "no matching declaration", __LINE__);
  expect_compile_fail("module m\nclass C { fn f() }", "has no implementation", __LINE__);
  expect_compile_fail("module m\nexport v1 { fn f() }\nfn f() {}", "outside impl", __LINE__);
  expect_compile_fail("module m\nexport v1 { fn f() }\nimpl v2 { fn f() {} }", "no matching declaration", __LINE__);
  expect_compile_fail("module m\nfn f()\nimpl { fn f() {} fn f() {} }", "no matching declaration", __LINE__);
  expect_compile_fail("module m\nnamespace n { fn f() }\nimpl n { pure fn f() {} }", "no matching declaration", __LINE__);
  const std::string inline_src = "module m\nexport c abi(C) {\n"
                                 "  fn add(a : i32, b : i32) : i32 { return a + b }\n"
                                 "  fn scale(a : i32, k : i32 = 3) : i32 { return a * k }\n}\n";
  const std::string decl = "export c abi(C) {\n  fn add(a : i32, b : i32) : i32\n"
                           "  fn scale(a : i32, k : i32 = 3) : i32\n}\n";
  const std::string defs = "impl c {\nfn add(a : i32, b : i32) : i32 { return a + b }\n"
                           "fn scale(a : i32, k : i32) : i32 { return a * k }\n}\n";
  ta_comp::compile_options opts;
  const auto expected = ta_comp::compile_source(inline_src, opts);
  for (const std::string &src : {"module m\n" + decl + defs, "module m\n" + defs + decl}) {
    const auto got = ta_comp::compile_source(src, opts);
    if (!got.ok() || got.taobj_bytes != expected.taobj_bytes || got.exports.size() != 1 ||
        expected.exports.size() != 1 || got.exports[0].taexp_bytes != expected.exports[0].taexp_bytes) {
      std::cerr << __FILE__ << ":" << __LINE__ << " out-of-line export differs from inline one: " << got.error << "\n";
      ++g_failures;
    }
  }
  expect_compile_fail("module m\nexport v1 {\n  fn f() : i32\n}\nexport v2 {\n  fn f() : i32 { return 1 }\n}\n",
                      "'f' is declared in export block 'v1' and again in 'v2'", __LINE__);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_compiler_regressions <path/to/ta> <fixtures/regressions>\n";
    return 2;
  }
  const std::string ta = argv[1];
  const fs::path fixtures = argv[2];

  test_missing_return(ta, fixtures);
  test_ignored_errors(ta, fixtures);
  test_const_arithmetic(ta, fixtures);
  test_loop_moves(ta, fixtures);
  test_borrow_escapes(ta, fixtures);
  test_short_circuit(ta, fixtures);
  test_assert_outside_test(ta, fixtures);
  test_variant_equality(ta, fixtures);
  test_value_and_borrow_rules();
  test_tuple_construction(ta, fixtures);
  test_compile_time_strings(ta, fixtures);
  test_temporary_mut_args(ta, fixtures);
  test_export_declarations();

  if (g_failures == 0) {
    std::cout << "COMPILER REGRESSION TESTS PASSED\n";
    return 0;
  }
  std::cerr << g_failures << " compiler regression check(s) FAILED\n";
  return 1;
}
