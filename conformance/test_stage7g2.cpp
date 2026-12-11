// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_compiler/compiler.hpp"

#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <string>

namespace fs = std::filesystem;

namespace {

int g_failures = 0;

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

void test_negative_stage7g2_rules() {
  // 1. `unit` is completely removed (must use `void`)
  expect_compile_fail(
      "module s7g2_n1\n"
      "fn f() : unit {}\n",
      "unknown type: unit", __LINE__);

  // 2. Mutating immutable static variable rejected
  expect_compile_fail(
      "module s7g2_n2\n"
      "static x : i32 = 5\n"
      "fn bad() : void { x = 6 }\n",
      "immutable static variable", __LINE__);

  // 3. Reading/mutating mutable static variable inside pure fn rejected
  expect_compile_fail(
      "module s7g2_n3\n"
      "static x : mut i32 = 5\n"
      "pure fn bad() : i32 { return x }\n",
      "pure function cannot read mutable static", __LINE__);

  // 4. Non-constant static initializer rejected (runtime fn call or local param)
  expect_compile_fail(
      "module s7g2_n4a\n"
      "fn g() : i32 { return 1 }\n"
      "static s : i32 = g()\n",
      "compile-time constant", __LINE__);
  expect_compile_fail(
      "module s7g2_n4b\n"
      "fn f(a : i32) : i32 {\n"
      "  static s : i32 = a\n"
      "  return s\n"
      "}\n",
      "unknown identifier", __LINE__);

  // 5. Cyclic class inheritance rejected
  expect_compile_fail(
      "module s7g2_n5\n"
      "class a : b { x : i32 }\n"
      "class b : a { y : i32 }\n",
      "cyclic class inheritance", __LINE__);

  // 6. Multiple class inheritance rejected
  expect_compile_fail(
      "module s7g2_n6\n"
      "class a { x : i32 }\n"
      "class b { y : i32 }\n"
      "class c : a, b { z : i32 }\n",
      "multiple class inheritance", __LINE__);

  // 7. Inheriting from union rejected
  expect_compile_fail(
      "module s7g2_n7\n"
      "union u { a : i32; b : f32 }\n"
      "class c : u { z : i32 }\n",
      "cannot inherit from union", __LINE__);

  // 8. Accessing union field outside unsafe rejected
  expect_compile_fail(
      "module s7g2_n8\n"
      "union u { a : i32; b : f32 }\n"
      "fn bad() : i32 {\n"
      "  x := u{a := 1}\n"
      "  return x.a\n"
      "}\n",
      "requires an 'unsafe'", __LINE__);

  // 9. Calling unsafe fn outside unsafe rejected
  expect_compile_fail(
      "module s7g2_n9\n"
      "unsafe fn danger() : i32 { return 1 }\n"
      "fn bad() : i32 { return danger() }\n",
      "requires an 'unsafe'", __LINE__);

  // 10. Calling raw fn_ptr outside unsafe rejected
  expect_compile_fail(
      "module s7g2_n10\n"
      "export callbacks abi(C) { fn id(x : i32) : i32 { return x } }\n"
      "fn bad() : i32 {\n"
      "  p : fn_ptr(i32) : i32 = id\n"
      "  return p(5)\n"
      "}\n",
      "requires an 'unsafe'", __LINE__);

  // 11. `unsafe` block inside `pure fn` rejected
  expect_compile_fail(
      "module s7g2_n11\n"
      "pure fn bad() : i32 {\n"
      "  unsafe { return 1 }\n"
      "}\n",
      "not allowed inside a 'pure fn'", __LINE__);

  // 12. Union containing droppable class rejected
  expect_compile_fail(
      "module s7g2_n12\n"
      "class res { x : i32; dtor {} }\n"
      "union bad_u { r : res; a : i32 }\n",
      "cannot contain droppable field", __LINE__);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage7g2 <ta-bin> <fixtures-dir>\n";
    return 2;
  }
  const std::string ta_bin = argv[1];
  const fs::path fixtures = argv[2];

  test_negative_stage7g2_rules();

  const fs::path demo = fixtures / "core" / "inheritance_static_unsafe.ta";
  for (const char *opt : {"-O0", "-O2"}) {
    std::string cmd = "\"" + ta_bin + "\" test " + opt + " \"" + demo.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  if (g_failures > 0) {
    std::cerr << "Stage 7G-2 conformance tests failed: " << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "Stage 7G-2 conformance tests PASSED!\n";
  return 0;
}
