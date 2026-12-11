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
//     the tests must pass at -O0 and -O2;
//   - flow analyses: no finding of the corpus may be on a compiler temporary alone (a defect of
//     the lowering); every `<golden>/reject/*.ta` lists the functions the analyses must reject
//     (`// expect: <check> in <fn>`), and only those.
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
      opts.flow_report = true;
      opts.source_name = src.filename().string();
      auto r = ta_comp::compile_source(text, opts);
      if (r.error.find("invalid MIR") != std::string::npos) {
        std::cerr << src.string() << (tests ? " (with tests)" : "") << ": " << r.error << "\n";
        ++g_failures;
        continue;
      }
      for (const auto &line : r.flow_report) {
        if (line.rfind("internal ", 0) == 0) {
          std::cerr << src.string() << (tests ? " (with tests)" : "") << ": " << line << "\n";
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
    for (const char *opt : {"-O0", "-O2"}) {
      const std::string cmd = "\"" + ta + "\" test \"" + src.string() + "\" " + opt + " >/dev/null 2>&1";
      if (std::system(cmd.c_str()) != 0) {
        std::cerr << src.filename().string() << ": tests failed at " << opt << "\n";
        ++g_failures;
      }
    }
  }
  if (n == 0) {
    std::cerr << "no executable sources in " << dir.string() << "\n";
    ++g_failures;
  }
}

void test_reject(const fs::path &dir) {
  size_t n = 0, expected = 0;
  for (const auto &src : ta_files(dir, false)) {
    ++n;
    const std::string text = read_file(src);
    const std::string name = src.filename().string();
    std::vector<std::string> want; // "<check> in <fn>"
    std::istringstream in(text);
    for (std::string line; std::getline(in, line);) {
      const std::string tag = "// expect: ";
      if (line.rfind(tag, 0) == 0) want.push_back(line.substr(tag.size()));
    }
    expected += want.size();
    if (want.empty()) {
      std::cerr << name << ": no expectations\n";
      ++g_failures;
    }
    ta_comp::compile_options opts;
    opts.flow_report = true;
    opts.source_name = name;
    auto r = ta_comp::compile_source(text, opts);
    if (r.ok()) {
      std::cerr << name << ": accepted\n";
      ++g_failures;
    }
    std::vector<std::string> got;
    for (const auto &line : r.flow_report) {
      if (line.rfind("internal ", 0) == 0) {
        std::cerr << name << ": " << line << "\n";
        ++g_failures;
        continue;
      }
      std::string g = line.substr(0, line.find(": ")); // a function name may hold "::"
      if (std::find(got.begin(), got.end(), g) == got.end()) got.push_back(g);
    }
    if (got.empty() && !r.ok()) std::cerr << name << ": " << r.error << "\n";
    for (const auto &w : want) {
      if (std::find(got.begin(), got.end(), w) == got.end()) {
        std::cerr << name << ": expected " << w << "\n";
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
  std::cout << "MIR rejections: " << n << " files, " << expected << " expected\n";
  if (n == 0) {
    std::cerr << "no rejection sources in " << dir.string() << "\n";
    ++g_failures;
  }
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
  test_reject(fs::path(argv[2]) / "reject");
  if (g_failures != 0) {
    std::cerr << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "OK\n";
  return 0;
}
