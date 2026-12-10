// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0
//
// MIR lowering:
//   - golden printouts: every `<name>.ta` in the golden directory is compiled with tests and
//     `--emit-mir`, and the printout must equal `<name>.mir` (set TA_UPDATE_GOLDEN=1 to rewrite);
//   - corpus: every `.ta` under the fixture root is compiled with `--emit-mir`, with and
//     without tests; every lowered body must pass the MIR validator (an invalid body is a
//     compile error), and the corpus must lower at least one body;
//   - execution: every function outside the tests of `<golden>/exec/*.ta` must lower to MIR, and
//     the tests must pass with `--backend=ast` and `--backend=auto` at -O0 and -O2;
//   - backend selection: `mir` rejects a function outside the subset, an unknown name is an error;
//   - shadow mode: the corpus is compiled with the MIR flow analyses next to the sema checks and
//     no divergence is allowed; every `<golden>/shadow/*.ta` lists the functions both must reject
//     (`// expect: <check> in <fn>`), and only those, and the known gaps of sema: functions only
//     the analysis rejects (`// sema misses: <check> in <fn>`).
//
// Usage: test_mir <path/to/ta> <fixtures/mir> <fixtures>

#include "ta_compiler/compiler.hpp"

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace {

int g_failures = 0;

std::string read_file(const fs::path &p) {
  std::ifstream in(p, std::ios::binary);
  std::ostringstream ss;
  ss << in.rdbuf();
  return ss.str();
}

std::vector<fs::path> ta_files(const fs::path &dir, bool recursive) {
  std::vector<fs::path> out;
  auto add = [&](const fs::directory_entry &e) {
    if (e.is_regular_file() && e.path().extension() == ".ta") out.push_back(e.path());
  };
  if (recursive) {
    for (const auto &e : fs::recursive_directory_iterator(dir)) add(e);
  } else {
    for (const auto &e : fs::directory_iterator(dir)) add(e);
  }
  std::sort(out.begin(), out.end());
  return out;
}

size_t count_bodies(const std::string &mir) {
  size_t n = 0;
  std::istringstream in(mir);
  for (std::string line; std::getline(in, line);) {
    if (line.rfind("fn ", 0) == 0) ++n;
  }
  return n;
}

// First differing line of two texts, for a readable failure.
std::string first_diff(const std::string &want, const std::string &got) {
  std::istringstream a(want), b(got);
  std::string la, lb;
  for (size_t line = 1;; ++line) {
    bool ha = static_cast<bool>(std::getline(a, la));
    bool hb = static_cast<bool>(std::getline(b, lb));
    if (!ha && !hb) return "texts differ only in line endings";
    if (!ha || !hb || la != lb) {
      return "line " + std::to_string(line) + ":\n  want: " + (ha ? la : "<end>") + "\n  got:  " + (hb ? lb : "<end>");
    }
  }
}

void test_golden(const fs::path &dir) {
  const bool update = std::getenv("TA_UPDATE_GOLDEN") != nullptr;
  size_t n = 0;
  for (const auto &src : ta_files(dir, false)) {
    ++n;
    ta_comp::compile_options opts;
    opts.include_tests = true;
    opts.emit_mir = true;
    opts.source_name = src.filename().string();
    auto r = ta_comp::compile_source(read_file(src), opts);
    if (!r.ok()) {
      std::cerr << src.filename().string() << ": compile failed: " << r.error << "\n";
      ++g_failures;
      continue;
    }
    fs::path golden = src;
    golden.replace_extension(".mir");
    if (update) {
      std::ofstream(golden, std::ios::binary) << r.mir_text;
      continue;
    }
    if (!fs::exists(golden)) {
      std::cerr << golden.filename().string() << ": missing golden file (run with TA_UPDATE_GOLDEN=1)\n";
      ++g_failures;
      continue;
    }
    std::string want = read_file(golden);
    if (want != r.mir_text) {
      std::cerr << src.filename().string() << ": MIR differs from " << golden.filename().string() << ", "
                << first_diff(want, r.mir_text) << "\n";
      ++g_failures;
    }
  }
  if (n == 0) {
    std::cerr << "no golden sources in " << dir.string() << "\n";
    ++g_failures;
  }
}

void test_corpus(const fs::path &root) {
  size_t files = 0, compiled = 0, bodies = 0;
  for (const auto &src : ta_files(root, true)) {
    ++files;
    const std::string text = read_file(src);
    for (bool tests : {false, true}) {
      ta_comp::compile_options opts;
      opts.include_tests = tests;
      opts.emit_mir = true;
      opts.mir_shadow = true;
      opts.source_name = src.filename().string();
      auto r = ta_comp::compile_source(text, opts);
      if (r.error.find("invalid MIR") != std::string::npos) {
        std::cerr << src.string() << (tests ? " (with tests)" : "") << ": " << r.error << "\n";
        ++g_failures;
        continue;
      }
      std::istringstream rep(r.shadow_report);
      const bool own_test = src.parent_path().filename() == "shadow"; // checked by test_shadow
      for (std::string line; std::getline(rep, line);) {
        if (!own_test && line.rfind("mir-shadow:", 0) == 0) {
          std::cerr << line << "\n";
          ++g_failures;
        }
      }
      if (!r.ok()) continue; // needs imports or is a negative fixture: not a MIR concern
      ++compiled;
      if (tests) bodies += count_bodies(r.mir_text);
    }
  }
  std::cout << "MIR corpus: " << files << " files, " << compiled << " compilations, " << bodies
            << " bodies lowered with tests\n";
  if (bodies == 0) {
    std::cerr << "MIR corpus lowered no bodies\n";
    ++g_failures;
  }
}

void test_exec(const std::string &ta, const fs::path &dir) {
  size_t n = 0;
  for (const auto &src : ta_files(dir, false)) {
    ++n;
    ta_comp::compile_options opts;
    opts.emit_mir = true;
    opts.source_name = src.filename().string();
    auto r = ta_comp::compile_source(read_file(src), opts);
    if (!r.ok()) {
      std::cerr << src.filename().string() << ": compile failed: " << r.error << "\n";
      ++g_failures;
      continue;
    }
    if (r.mir_text.find("not lowered") != std::string::npos) {
      std::cerr << src.filename().string() << ": a function is not lowered to MIR:\n" << r.mir_text << "\n";
      ++g_failures;
    }
    for (const char *backend : {"ast", "auto"}) {
      for (const char *opt : {"-O0", "-O2"}) {
        const std::string cmd = "\"" + ta + "\" test \"" + src.string() + "\" " + opt + " --backend=" + backend +
                                " >/dev/null 2>&1";
        if (std::system(cmd.c_str()) != 0) {
          std::cerr << src.filename().string() << ": tests failed with --backend=" << backend << " " << opt << "\n";
          ++g_failures;
        }
      }
    }
  }
  if (n == 0) {
    std::cerr << "no executable sources in " << dir.string() << "\n";
    ++g_failures;
  }
}

void test_shadow(const fs::path &dir) {
  size_t n = 0, expected = 0;
  for (const auto &src : ta_files(dir, false)) {
    ++n;
    const std::string text = read_file(src);
    const std::string name = src.filename().string();
    std::vector<std::string> want, gaps; // "<check> in <fn>"
    std::istringstream in(text);
    for (std::string line; std::getline(in, line);) {
      const std::string tag = "// expect: ";
      const std::string gap = "// sema misses: ";
      if (line.rfind(tag, 0) == 0) want.push_back(line.substr(tag.size()));
      if (line.rfind(gap, 0) == 0) gaps.push_back(line.substr(gap.size()));
    }
    expected += want.size() + gaps.size();
    ta_comp::compile_options opts;
    opts.mir_shadow = true;
    opts.source_name = name;
    auto r = ta_comp::compile_source(text, opts);
    if (want.empty() && gaps.empty()) {
      std::cerr << name << ": no expectations\n";
      ++g_failures;
    }
    if (r.ok() != want.empty()) {
      std::cerr << name << ": sema " << (r.ok() ? "accepted the source" : "rejected the source: " + r.error) << "\n";
      ++g_failures;
    }
    std::vector<std::string> got, got_gaps;
    std::istringstream rep(r.shadow_report);
    for (std::string line; std::getline(rep, line);) {
      const std::string ok = "mir-shadow-ok: " + name + ": ";
      const std::string div = "mir-shadow: " + name + ": ";
      if (line.rfind(ok, 0) == 0) {
        std::string rest = line.substr(ok.size());
        got.push_back(rest.substr(0, rest.find(": "))); // a function name may hold "::"
        continue;
      }
      if (line.rfind(div, 0) == 0) {
        // "<check> mir-only in <fn>: ..." is a gap of sema
        std::string rest = line.substr(div.size());
        rest = rest.substr(0, rest.find(": "));
        auto at = rest.find(" mir-only in ");
        if (at != std::string::npos) {
          std::string g = rest.substr(0, at) + " in " + rest.substr(at + 13);
          if (std::find(gaps.begin(), gaps.end(), g) != gaps.end()) {
            got_gaps.push_back(g);
            continue;
          }
        }
      }
      std::cerr << line << "\n";
      ++g_failures;
    }
    for (const auto &g : gaps) {
      if (std::find(got_gaps.begin(), got_gaps.end(), g) == got_gaps.end()) {
        std::cerr << name << ": expected only MIR to report " << g << " (a known gap of sema)\n" << r.shadow_report;
        ++g_failures;
      }
    }
    for (const auto &w : want) {
      if (std::find(got.begin(), got.end(), w) == got.end()) {
        std::cerr << name << ": expected both sema and MIR to report " << w << "\n" << r.shadow_report;
        ++g_failures;
      }
    }
    for (const auto &g : got) {
      if (std::find(want.begin(), want.end(), g) == want.end()) {
        std::cerr << name << ": unexpected " << g << "\n";
        ++g_failures;
      }
    }
  }
  std::cout << "MIR shadow: " << n << " files, " << expected << " expected rejections\n";
  if (n == 0) {
    std::cerr << "no shadow sources in " << dir.string() << "\n";
    ++g_failures;
  }
}

void expect_error(const std::string &src, const std::string &backend, const std::string &substr, int line) {
  ta_comp::compile_options opts;
  opts.backend = backend;
  auto r = ta_comp::compile_source(src, opts);
  if (r.ok() || r.error.find(substr) == std::string::npos) {
    std::cerr << __FILE__ << ":" << line << " expected error containing '" << substr << "', got: "
              << (r.ok() ? "success" : r.error) << "\n";
    ++g_failures;
  }
}

void test_backend_selection() {
  const std::string subset = "fn f(a : i32) : i32 {\n  return a * 2;\n}\n";
  for (const char *backend : {"ast", "mir", "auto"}) {
    ta_comp::compile_options opts;
    opts.backend = backend;
    auto r = ta_comp::compile_source(subset, opts);
    if (!r.ok()) {
      std::cerr << __FILE__ << ":" << __LINE__ << " backend " << backend << " failed: " << r.error << "\n";
      ++g_failures;
    }
  }
  expect_error("class res {\n  v : i32\n  dtor(this : mut self) {\n  }\n}\n"
               "fn make() : res {\n  return res{1};\n}\n"
               "fn peek() : i32 {\n  return make().v;\n}\n",
               "mir", "function 'peek' is not supported: temporary with a destructor used as a place", __LINE__);
  expect_error(subset, "llvm", "unknown backend 'llvm'", __LINE__);
}

} // namespace

int main(int argc, char **argv) {
  if (argc != 4) {
    std::cerr << "usage: test_mir <path/to/ta> <fixtures/mir> <fixtures>\n";
    return 2;
  }
  test_golden(argv[2]);
  test_corpus(argv[3]);
  test_exec(argv[1], fs::path(argv[2]) / "exec");
  test_shadow(fs::path(argv[2]) / "shadow");
  test_backend_selection();
  if (g_failures != 0) {
    std::cerr << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "OK\n";
  return 0;
}
