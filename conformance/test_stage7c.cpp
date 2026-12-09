// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_compiler/compiler.hpp"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>

namespace fs = std::filesystem;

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

void write_text_file(const fs::path &p, const std::string &txt) {
  fs::create_directories(p.parent_path());
  std::ofstream f(p, std::ios::binary | std::ios::trunc);
  f << txt;
}

void expect_compile_fail(const std::string &src, const std::string &substr, int line,
                         ta_comp::compile_options opts = {}) {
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

void test_negative_stage7c_rules() {
  // 1. Non-default parameter after default parameter rejected
  expect_compile_fail(
      "module s7c_n1\n"
      "fn bad(a : i32 = 1, b : i32) : i32 { return a + b }\n",
      "non-default parameter", __LINE__);

  // 2. Default parameter type mismatch rejected
  expect_compile_fail(
      "module s7c_n2\n"
      "fn bad(a : i32 = true) : i32 { return a }\n",
      "default value type mismatch", __LINE__);

  // 3. Default parameter cannot capture caller's local variable
  expect_compile_fail(
      "module s7c_n3\n"
      "fn helper(x : i32 = secret) : i32 { return x }\n"
      "fn caller() : i32 {\n"
      "  secret := 42\n"
      "  return helper()\n"
      "}\n",
      "unknown identifier", __LINE__);

  // 4. Spread of non-tuple rejected
  expect_compile_fail(
      "module s7c_n4\n"
      "fn f(a : i32, b : i32) : i32 { return a + b }\n"
      "fn bad() : i32 {\n"
      "  x := 10\n"
      "  return f(...x)\n"
      "}\n",
      "tuple", __LINE__);

  // 5. Conflicting nested template inference rejected
  expect_compile_fail(
      "module s7c_n5\n"
      "fn copy_slice(dst : view(mut T : type), src : view(T)) {}\n"
      "fn bad() {\n"
      "  a : mut array(i32, 2) = {1, 2}\n"
      "  b : array(f64, 2) = {1.0, 2.0}\n"
      "  copy_slice(a.view_mut(), b.view())\n"
      "}\n",
      "argument type mismatch", __LINE__);

  // 6. Spread outside call / tuple literal rejected
  expect_compile_fail(
      "module s7c_n6\n"
      "fn bad() : i32 {\n"
      "  p := {1, 2}\n"
      "  x := ...p\n"
      "  return 0\n"
      "}\n",
      "...", __LINE__);

  // 7. Multi-file module name mismatch rejected
  {
    ta_comp::compile_options opts;
    opts.source_name = "a.ta";
    opts.extra_sources.push_back({"b.ta", "module other_mod\nfn g() : i32 { return 2 }\n"});
    expect_compile_fail(
        "module main_mod\nfn f() : i32 { return 1 }\n",
        "module name mismatch", __LINE__, opts);
  }

  // 8. Unresolved logical import rejected
  expect_compile_fail(
      "module s7c_n8\n"
      "import nonexistent/pkg::v1 as np\n"
      "fn bad() : i32 { return 0 }\n",
      "cannot resolve logical import", __LINE__);
}

void test_llvm_opt_pipeline() {
  const std::string src =
      "module opt_check\n"
      "pure fn square(x : i32) : i32 { return x * x }\n"
      "pure fn cube_plus_one(x : i32) : i32 { return square(x) * x + 1 }\n"
      "export v1 {\n"
      "  fn folded_answer() : i32 {\n"
      "    return cube_plus_one(3)\n"
      "  }\n"
      "}\n";

  ta_comp::compile_options o0;
  o0.opt_level = "O0";
  o0.emit_llvm_ir = true;
  auto r0 = ta_comp::compile_source(src, o0);
  CHECK_TRUE(r0.ok());
  // At -O0, call to cube_plus_one is preserved
  CHECK_TRUE(r0.llvm_ir.find("call i32 @__ta_m_opt_check__cube_plus_one") != std::string::npos);

  ta_comp::compile_options o2;
  o2.opt_level = "O2";
  o2.emit_llvm_ir = true;
  auto r2 = ta_comp::compile_source(src, o2);
  CHECK_TRUE(r2.ok());
  // At -O2, cube_plus_one(3) = 3*3*3 + 1 = 28 is inlined and constant-folded!
  CHECK_TRUE(r2.llvm_ir.find("ret i32 28") != std::string::npos);
}

void test_logical_imports_and_multifile(const std::string &ta_bin) {
  fs::path tmp = fs::temp_directory_path() / "ta_stage7c_test";
  std::error_code ec;
  fs::remove_all(tmp, ec);
  fs::create_directories(tmp);

  fs::path sys_root = tmp / "sys_root";
  fs::path pkg_dir  = tmp / "pkg_dir";

  // 1. Multi-file source module directory: pkg_dir/acme/util/{part1.ta, part2.ta}
  write_text_file(
      pkg_dir / "acme" / "util" / "part1.ta",
      "module acme/util\n"
      "export v1 {\n"
      "  fn double_plus(x : i32) : i32 {\n"
      "    return detail::helper(x) * 2\n"
      "  }\n"
      "}\n");
  write_text_file(
      pkg_dir / "acme" / "util" / "part2.ta",
      "module acme/util\n"
      "namespace detail {\n"
      "  fn helper(x : i32) : i32 {\n"
      "    return x + 5\n"
      "  }\n"
      "}\n");

  // 2. Shadowing test: same logical path `core/prio` exists in BOTH sys_root (returns 100) and pkg_dir (returns 999).
  //    sys_root MUST win!
  write_text_file(
      sys_root / "core" / "prio.ta",
      "module core/prio\n"
      "fn origin() : i32 { return 100 }\n");
  write_text_file(
      pkg_dir / "core" / "prio.ta",
      "module core/prio\n"
      "fn origin() : i32 { return 999 }\n");

  // 3. Compiled binary library with .taexp under sys_root/core/math/v1.taexp!
  fs::path math_src = tmp / "math_lib.ta";
  write_text_file(
      math_src,
      "module core/math\n"
      "export v1 {\n"
      "  fn mul_add(a : i32, b : i32, c : i32) : i32 {\n"
      "    return a * b + c\n"
      "  }\n"
      "}\n");
  fs::path math_obj = tmp / "math_lib.taobj";
  fs::path math_exp = sys_root / "core" / "math" / "v1.taexp";
  fs::create_directories(math_exp.parent_path());
  {
    std::string cmd = "\"" + ta_bin + "\" compile -O2 \"" + math_src.string() +
                      "\" -o \"" + math_obj.string() +
                      "\" --emit-exp \"" + math_exp.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  // 4. Multi-file app (app_a.ta + app_b.ta) using:
  //    - `import core/math::v1 as m`  (binary .taexp in sys_root, linked via --link-obj)
  //    - `import acme/util::v1 as u`  (multi-file source dir in pkg_dir, scoped to export v1)
  //    - `import acme/util::detail as d` (multi-file source dir in pkg_dir, scoped to namespace detail)
  //    - `import core/prio`           (default alias `prio`, must resolve to sys_root = 100!)
  fs::path app_a = tmp / "app_a.ta";
  fs::path app_b = tmp / "app_b.ta";
  write_text_file(
      app_a,
      "module demo/app\n"
      "import core/math::v1 as m\n"
      "import acme/util::v1 as u\n"
      "import acme/util::detail as d\n"
      "import core/prio\n"
      "test \"logical imports, sys_root priority, and multi-file module\" {\n"
      "  assert(m::mul_add(3, 4, 5) == 17)\n"
      "  assert(u::double_plus(10) == 30)\n"
      "  assert(d::helper(7) == 12)\n"
      "  assert(prio::origin() == 100)\n"
      "  assert(from_part_b(20) == 42)\n"
      "}\n");
  write_text_file(
      app_b,
      "module demo/app\n"
      "fn from_part_b(x : i32) : i32 {\n"
      "  return x * 2 + 2\n"
      "}\n");

  // Compile source modules into .taobj so static linking resolves all module symbols cleanly
  fs::path util_obj = tmp / "util.taobj";
  {
    std::string cmd = "\"" + ta_bin + "\" compile -O2 \"" +
                      (pkg_dir / "acme" / "util" / "part1.ta").string() + "\" \"" +
                      (pkg_dir / "acme" / "util" / "part2.ta").string() +
                      "\" -o \"" + util_obj.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }
  fs::path prio_obj = tmp / "prio.taobj";
  {
    std::string cmd = "\"" + ta_bin + "\" compile -O2 \"" +
                      (sys_root / "core" / "prio.ta").string() +
                      "\" -o \"" + prio_obj.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  // Run `ta test -O2 --sys-root ... --pkg-dir ... --link-obj ... app_a.ta app_b.ta`
  {
    std::string cmd = "\"" + ta_bin + "\" test -O2"
                      " --sys-root \"" + sys_root.string() + "\""
                      " --pkg-dir \"" + pkg_dir.string() + "\""
                      " --link-obj \"" + math_obj.string() + "\""
                      " --link-obj \"" + util_obj.string() + "\""
                      " --link-obj \"" + prio_obj.string() + "\""
                      " --provider-exp \"math=" + math_exp.string() + ":core/math:v1\""
                      " --bind \"demo/app:m=math\""
                      " \"" + app_a.string() + "\" \"" + app_b.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  // Also test `ta compile -O2 app_a.ta app_b.ta -o app.taobj`
  fs::path app_obj = tmp / "app.taobj";
  {
    std::string cmd = "\"" + ta_bin + "\" compile -O2"
                      " --sys-root \"" + sys_root.string() + "\""
                      " --pkg-dir \"" + pkg_dir.string() + "\""
                      " \"" + app_a.string() + "\" \"" + app_b.string() + "\""
                      " -o \"" + app_obj.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
    CHECK_TRUE(fs::exists(app_obj));
  }

  fs::remove_all(tmp, ec);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage7c <ta-bin> <fixtures-dir>\n";
    return 2;
  }
  const std::string ta_bin = argv[1];
  const fs::path fixtures = argv[2];

  test_negative_stage7c_rules();
  test_llvm_opt_pipeline();
  test_logical_imports_and_multifile(ta_bin);

  // Run stage7c_demo.ta at -O0, -O2, and -O3
  const fs::path demo7c = fixtures / "templates" / "inference_spread_defaults.ta";
  for (const char *opt : {"-O0", "-O2", "-O3"}) {
    std::string cmd = "\"" + ta_bin + "\" test " + opt + " \"" + demo7c.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  // Verify Stage 7B borrow-checker / iterator / operator demo also passes under -O2!
  const fs::path demo7b = fixtures / "core" / "refs_operators_iterators.ta";
  {
    std::string cmd = "\"" + ta_bin + "\" test -O2 \"" + demo7b.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  if (g_failures > 0) {
    std::cerr << "Stage 7C conformance tests failed: " << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "Stage 7C conformance tests PASSED!\n";
  return 0;
}
