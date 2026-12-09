// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_compiler/compiler.hpp"

#include <cstdlib>
#include <iostream>
#include <string>

namespace {

int g_failures = 0;

#define CHECK_TRUE(cond)                                                               \
  do {                                                                                 \
    if (!(cond)) {                                                                     \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_TRUE failed: " #cond "\n";   \
      ++g_failures;                                                                    \
    }                                                                                  \
  } while (0)

#define CHECK_EQ(a, b)                                                                 \
  do {                                                                                 \
    auto _va = (a);                                                                    \
    auto _vb = (b);                                                                    \
    if (_va != _vb) {                                                                  \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_EQ failed: " #a " (" << _va  \
                << ") != " #b " (" << _vb << ")\n";                                    \
      ++g_failures;                                                                    \
    }                                                                                  \
  } while (0)

void expect_compile_fail(const std::string &src, const std::string &substr, int line) {
  ta_comp::compile_options opts;
  auto r = ta_comp::compile_source(src, opts);
  if (r.ok()) {
    std::cerr << __FILE__ << ":" << line << " expected compile failure containing '" << substr
              << "', but compilation succeeded!\n";
    ++g_failures;
    return;
  }
  if (!substr.empty() && r.error.find(substr) == std::string::npos) {
    std::cerr << __FILE__ << ":" << line << " expected error containing '" << substr
              << "', got: " << r.error << "\n";
    ++g_failures;
  }
}

void test_negative_stage7b_rules() {
  // 1. Dangling ref return (local variable) rejected
  expect_compile_fail(
      "module s7b_n1\n"
      "fn bad() : ref i32 {\n"
      "  x := 10\n"
      "  return x\n"
      "}\n",
      "cannot return reference/borrow to local variable", __LINE__);

  // 2. Dangling variant(ref T, void) return of local rejected
  expect_compile_fail(
      "module s7b_n2\n"
      "fn bad() : variant(ref i32, void) {\n"
      "  x := 10\n"
      "  return x\n"
      "}\n",
      "cannot return reference/borrow to local variable", __LINE__);

  // 3. Dangling view(T) / view(mut T) return of local array rejected
  expect_compile_fail(
      "module s7b_n3a\n"
      "fn bad() : view(i32) {\n"
      "  arr : array(i32, 4) = {}\n"
      "  return arr.view()\n"
      "}\n",
      "cannot return reference/borrow to local variable", __LINE__);

  expect_compile_fail(
      "module s7b_n3b\n"
      "fn bad() : view(mut i32) {\n"
      "  arr : mut array(i32, 4) = {}\n"
      "  return arr.view_mut()\n"
      "}\n",
      "cannot return reference/borrow to local variable", __LINE__);

  // 4. Inner-scope borrow escaping into outer-scope variable rejected
  expect_compile_fail(
      "module s7b_n4\n"
      "fn bad() : i32 {\n"
      "  a0 : array(i32, 2) = {1, 2}\n"
      "  v : mut view(i32) = a0.view()\n"
      "  do {\n"
      "    inner : array(i32, 2) = {3, 4}\n"
      "    v = inner.view()\n"
      "  }\n"
      "  return v[0]\n"
      "}\n",
      "does not live long enough", __LINE__);

  // 5. Mutating variable while immutably borrowed (still used later) rejected
  expect_compile_fail(
      "module s7b_n5\n"
      "fn bad() : i32 {\n"
      "  x : mut i32 = 1\n"
      "  r : ref i32 = x\n"
      "  x = 2\n"
      "  return r\n"
      "}\n",
      "cannot mutably access 'x' while borrowed by 'r'", __LINE__);

  // 6. Reading variable while mutably borrowed (still used later) rejected
  expect_compile_fail(
      "module s7b_n6\n"
      "fn bad() : i32 {\n"
      "  x : mut i32 = 1\n"
      "  r : ref mut i32 = x\n"
      "  y := x\n"
      "  r = 2\n"
      "  return y\n"
      "}\n",
      "cannot read 'x' while mutably borrowed by 'r'", __LINE__);

  // 7. Double mutable borrow of same variable rejected
  expect_compile_fail(
      "module s7b_n7\n"
      "fn bad() : i32 {\n"
      "  x : mut i32 = 1\n"
      "  r1 : ref mut i32 = x\n"
      "  r2 : ref mut i32 = x\n"
      "  r1 = 2\n"
      "  r2 = 3\n"
      "  return x\n"
      "}\n",
      "cannot mutably access 'x' while borrowed by 'r1'", __LINE__);

  // 8. Mutating container while holding ref returned from method rejected
  expect_compile_fail(
      "module s7b_n8\n"
      "class box {\n"
      "  v : i32 = 0\n"
      "  fn at_mut(this : mut self) : ref mut i32 { return this.v }\n"
      "  fn reset(this : mut self) { this.v = 0 }\n"
      "}\n"
      "fn bad() : i32 {\n"
      "  b : mut box = {5}\n"
      "  r := b.at_mut()\n"
      "  b.reset()\n"
      "  r = 9\n"
      "  return b.v\n"
      "}\n",
      "cannot mutably access 'b' while borrowed by 'r'", __LINE__);

  // 9. Iterator invalidation (`for x := c { c.push(...) }`) rejected at compile time
  expect_compile_fail(
      "module s7b_n9\n"
      "class bag_it {\n"
      "  b : ref bag\n"
      "  i : usize = 0\n"
      "  fn next(this : mut self) : variant(ref i32, void) {\n"
      "    if this.i >= this.b.n { return {} }\n"
      "    k := this.i\n"
      "    this.i += usize(1)\n"
      "    return this.b.a[k]\n"
      "  }\n"
      "}\n"
      "class bag {\n"
      "  a : array(i32, 4) = {}\n"
      "  n : usize = 0\n"
      "  fn push(this : mut self, x : i32) { this.a[this.n] = x; this.n += usize(1) }\n"
      "  fn iter(this : self) : bag_it { return bag_it{this, usize(0)} }\n"
      "}\n"
      "fn bad() {\n"
      "  b : mut bag = {}\n"
      "  b.push(1)\n"
      "  for x := b {\n"
      "    b.push(x)\n"
      "  }\n"
      "}\n",
      "cannot mutably access 'b' while borrowed by", __LINE__);

  // 10. Same-call conflicting mutable borrows (`swap(x, x)` and `swap(p.x, p.x)`) rejected
  expect_compile_fail(
      "module s7b_n10a\n"
      "fn bad() {\n"
      "  x : mut i32 = 1\n"
      "  swap(x, x)\n"
      "}\n",
      "conflicting mutable borrow", __LINE__);

  expect_compile_fail(
      "module s7b_n10b\n"
      "class pair { x : i32 = 1; y : i32 = 2 }\n"
      "fn bad() {\n"
      "  p : mut pair = {}\n"
      "  swap(p.x, p.x)\n"
      "}\n",
      "conflicting mutable borrow", __LINE__);

  // 11. Mutating through immutable `ref T` rejected
  expect_compile_fail(
      "module s7b_n11\n"
      "fn bad(r : ref i32) {\n"
      "  r = 5\n"
      "}\n",
      "cannot mutate through immutable reference", __LINE__);

  // 12. Taking `ref` to temporary/rvalue literal rejected
  expect_compile_fail(
      "module s7b_n12\n"
      "fn bad() {\n"
      "  r : ref i32 = 42\n"
      "}\n",
      "cannot take reference to temporary/rvalue", __LINE__);

  // 13. Default-constructing non-null `ref T` from `{}` rejected
  expect_compile_fail(
      "module s7b_n13\n"
      "fn bad() {\n"
      "  r : ref i32 = {}\n"
      "}\n",
      "cannot default-construct non-null reference", __LINE__);

  // 14. `pure fn` taking `ref mut T` rejected
  expect_compile_fail(
      "module s7b_n14\n"
      "pure fn bad(r : ref mut i32) : i32 { return r }\n",
      "cannot take mutable/raw-pointer type", __LINE__);

  // 15. `pure fn` calling impure operator or impure literal operator rejected
  expect_compile_fail(
      "module s7b_n15a\n"
      "class num {\n"
      "  v : i32 = 0\n"
      "  fn operator+(this : self, o : self) : num { return num{this.v + o.v} }\n"
      "}\n"
      "pure fn bad(a : num, b : num) : num { return a + b }\n",
      "pure function cannot call non-pure operator", __LINE__);

  expect_compile_fail(
      "module s7b_n15b\n"
      "fn operator tag(s : view(u8)) : i32 { return i32(s.len) }\n"
      "pure fn bad() : i32 { return tag\"abc\" }\n",
      "pure function cannot invoke non-pure literal operator", __LINE__);

  // 16. Redefining built-in literal prefix `c8` rejected
  expect_compile_fail(
      "module s7b_n16\n"
      "fn operator c8(s : view(u8)) : i32 { return i32(s.len) }\n",
      "cannot redefine built-in literal prefix", __LINE__);

  // 17. Copying non-copyable type through `ref T` rejected
  expect_compile_fail(
      "module s7b_n17\n"
      "class no_copy {\n"
      "  v : i32 = 1\n"
      "  copy = delete\n"
      "}\n"
      "fn bad(r : ref no_copy) : no_copy {\n"
      "  return r\n"
      "}\n",
      "cannot copy non-copyable type", __LINE__);
}

} // namespace

int main(int argc, char **argv) {
  if (argc != 3) {
    std::cerr << "usage: test_stage7b <ta-bin> <stage7b_demo.ta>\n";
    return 2;
  }
  const std::string ta_bin = argv[1];
  const std::string demo_ta = argv[2];

  test_negative_stage7b_rules();

  std::string cmd = ta_bin + " test " + demo_ta;
  int rc = std::system(cmd.c_str());
  CHECK_EQ(rc, 0);

  if (g_failures != 0) {
    std::cerr << "Stage 7B conformance FAILED with " << g_failures << " error(s)\n";
    return 1;
  }
  std::cout << "Stage 7B conformance PASSED\n";
  return 0;
}
