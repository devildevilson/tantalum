// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0
//
// A module's HIR (.tamod, representation A) between independent compilations:
//   - in memory: a client compiled against the HIR alone gives the same object, selection report
//     and diagnostics as against the module's source;
//   - corpus: every fixture that compiles gives the same object again when compiled from its own
//     HIR, with its tests;
//   - clients: every fixture or example that imports modules gives the same object when those modules (and
//     theirs) come from their HIR, whose names are bound to the module's own declarations;
//   - checks before use: damaged, cut and foreign files, another revision, configuration,
//     compiler or target are refused with a reason, and no damaged body table is accepted.
//
// Usage: test_tamod_hir <fixtures> <stdlib> <examples>

#include "ta_compiler/compiler.hpp"

#include "module_hir.hpp"
#include "ta_runtime/crypto.h"

#include <algorithm>
#include <cctype>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace {

int g_failures = 0;

void check(bool ok, const std::string &what) {
  if (!ok) {
    ++g_failures;
    std::cerr << "FAIL: " << what << "\n";
  }
}

std::string read_file(const fs::path &p) {
  std::ifstream in(p, std::ios::binary);
  std::ostringstream ss;
  ss << in.rdbuf();
  return ss.str();
}

bool has(const std::string &text, const std::string &part) { return text.find(part) != std::string::npos; }

ta_comp::compile_options base_options(const std::string &name) {
  ta_comp::compile_options o;
  o.source_name = name;
  return o;
}

// The digest covers everything after it; a test that changes the rest restores it.
void reseal(std::vector<uint8_t> &hir) {
  constexpr size_t digest_at = 16;
  if (hir.size() >= digest_at + TA_HASH_SIZE) {
    ta_sha256(hir.data() + digest_at + TA_HASH_SIZE, hir.size() - digest_at - TA_HASH_SIZE, hir.data() + digest_at);
  }
}

void in_memory(const fs::path &tamod) {
  const std::string counter = read_file(tamod / "counter.ta");
  const std::string client = read_file(tamod / "main.ta");

  auto provider = base_options("counter.ta");
  provider.emit_module_hir = true;
  auto prepared = ta_comp::compile_source(counter, provider);
  check(prepared.ok() && !prepared.module_hir.empty(), "the provider prepares its HIR: " + prepared.error);

  auto from_source = base_options("main.ta");
  from_source.emit_exe_entry = true;
  from_source.selection_report = true;
  auto from_hir = from_source;
  from_source.source_modules.push_back({"demo/counter", counter, "counter.ta", {}});
  from_hir.source_modules.push_back({"demo/counter", {}, "counter.tamod", prepared.module_hir});

  auto a = ta_comp::compile_source(client, from_source);
  auto b = ta_comp::compile_source(client, from_hir);
  check(a.ok() && b.ok(), "the client compiles against source and HIR: " + a.error + b.error);
  check(a.taobj_bytes == b.taobj_bytes, "the client object is the same from source and from HIR");
  check(a.selection_report == b.selection_report, "the selection report is the same from source and from HIR");
  check(std::any_of(b.selection_report.begin(), b.selection_report.end(),
                    [](const std::string &l) { return has(l, "counter.ta:") && has(l, "-> demo/counter::abc object"); }),
        "the report places the template body at its position in counter.ta");

  // The module compiled from its HIR is the module compiled from its source.
  auto whole = ta_comp::compile_module_hir(prepared.module_hir, base_options("counter.tamod"));
  check(whole.ok() && whole.taobj_bytes == prepared.taobj_bytes, "the module from its HIR is the same object");
  check(whole.exports.size() == 1, "the module from its HIR keeps its export block");

  // As code of a link unit it has no export block, and only what is asked for.
  auto unit_options = base_options("counter.tamod");
  unit_options.local_unit = true;
  unit_options.keep_symbols = {"__ta_m_demo/counter__abc"};
  auto unit = ta_comp::compile_module_hir(prepared.module_hir, unit_options);
  check(unit.ok() && unit.exports.empty(), "a link unit's code has no export block: " + unit.error);
  check(unit.taobj_bytes.size() < whole.taobj_bytes.size(), "a link unit's code holds only what is asked for");

  // An error inside a specialization names the module's file and line, from either input.
  const std::string bad = "module demo/bad\n\nnamespace t {\n  fn twice(T : type, x : T) : T {\n    return x * 2\n  }\n}\n";
  const std::string user = "import demo/bad::t as t\n\nfn f() : bool { return t::twice(bool, true) }\n";
  auto bad_provider = base_options("bad.ta");
  bad_provider.emit_module_hir = true;
  auto bad_prepared = ta_comp::compile_source(bad, bad_provider);
  check(bad_prepared.ok(), "a template module prepares its HIR: " + bad_prepared.error);
  auto src_user = base_options("user.ta");
  auto hir_user = src_user;
  src_user.source_modules.push_back({"demo/bad", bad, "bad.ta", {}});
  hir_user.source_modules.push_back({"demo/bad", {}, "bad.tamod", bad_prepared.module_hir});
  auto e1 = ta_comp::compile_source(user, src_user);
  auto e2 = ta_comp::compile_source(user, hir_user);
  check(!e1.ok() && e1.error == e2.error && e1.error_file == e2.error_file && e1.error_line == e2.error_line &&
            e1.error_col == e2.error_col,
        "an error in a specialization is the same from source and HIR: '" + e1.error_file + ":" + e1.error + "' vs '" +
            e2.error_file + ":" + e2.error + "'");
  check(e2.error_file == "bad.ta" && e2.error_line == 5, "the error is placed in bad.ta:5, got " + e2.error_file + ":" +
                                                             std::to_string(e2.error_line));

  // A name in the module's body means what it meant to the module: a declaration of the client
  // with the same name is not seen there, and one the module lacks is not taken from the client.
  const std::string lib = "module demo/names\n\nfn own() : i32 { return 1 }\n\nnamespace t {\n"
                          "  fn call(T : type) : i32 { return own() }\n  fn leak(T : type) : i32 { return helper() }\n}\n";
  auto lib_provider = base_options("names.ta");
  lib_provider.emit_module_hir = true;
  auto lib_prepared = ta_comp::compile_source(lib, lib_provider);
  check(lib_prepared.ok(), "a module of names prepares its HIR: " + lib_prepared.error);
  auto names_user = base_options("user.ta");
  names_user.source_modules.push_back({"demo/names", {}, "names.tamod", lib_prepared.module_hir});
  auto own = ta_comp::compile_source(
      "import demo/names::t as t\n\nfn own() : i32 { return 100 }\n\nfn f() : i32 { return t::call(i32) }\n", names_user);
  check(own.ok() && has(std::string(own.taobj_bytes.begin(), own.taobj_bytes.end()), "__ta_m_demo/names__own"),
        "the module's own function is called from its body: " + own.error);
  auto leak = ta_comp::compile_source(
      "import demo/names::t as t\n\nfn helper() : i32 { return 41 }\n\nfn f() : i32 { return t::leak(i32) }\n",
      names_user);
  check(!leak.ok() && has(leak.error, "unknown function: demo/names::helper") && leak.error_file == "names.ta" &&
            leak.error_line == 7,
        "a client's function is not seen from the module's body: " + leak.error_file + ":" + leak.error);
}

void corpus(const fs::path &fixtures, const fs::path &stdlib) {
  std::vector<fs::path> files;
  for (const auto &e : fs::recursive_directory_iterator(fixtures)) {
    if (e.is_regular_file() && e.path().extension() == ".ta") files.push_back(e.path());
  }
  std::sort(files.begin(), files.end());
  size_t same = 0;
  for (const auto &f : files) {
    auto o = base_options(f.filename().string());
    o.include_tests = true;
    o.search_paths = {stdlib.string(), f.parent_path().string()};
    o.emit_module_hir = true;
    auto src = ta_comp::compile_source(read_file(f), o);
    if (!src.ok()) continue; // a fixture of a rejection, or one needing other inputs
    o.emit_module_hir = false;
    auto hir = ta_comp::compile_module_hir(src.module_hir, o);
    check(hir.ok(), f.string() + " from its HIR: " + hir.error_file + ":" + hir.error);
    if (!hir.ok()) continue;
    check(hir.taobj_bytes == src.taobj_bytes, f.string() + ": the object from its HIR differs");
    check(hir.tests.size() == src.tests.size(), f.string() + ": the tests from its HIR differ");
    if (hir.taobj_bytes == src.taobj_bytes) ++same;
  }
  std::cout << "corpus: " << same << " of " << files.size() << " fixtures give the same object from their HIR\n";
  check(same >= 40, "too few fixtures compile: " + std::to_string(same));
}

// The modules each fixture or example imports, from them and the standard library, are prepared as
// HIR; a client compiled against the HIR of all it imports gives the object it gets from sources.
void clients(const fs::path &fixtures, const fs::path &stdlib, const fs::path &examples) {
  struct prepared_module {
    fs::path file;
    std::string text;
    std::vector<uint8_t> hir;
  };
  // The path after a keyword that starts a line: `module a/b`, `import a/b::v1 as x`.
  auto paths_after = [](const std::string &text, const std::string &keyword) {
    std::vector<std::string> names;
    std::istringstream lines(text);
    std::string line;
    while (std::getline(lines, line)) {
      const size_t at = line.find_first_not_of(" \t");
      if (at == std::string::npos || line.compare(at, keyword.size() + 1, keyword + " ") != 0) continue;
      size_t b = line.find_first_not_of(' ', at + keyword.size());
      size_t e = b;
      while (e < line.size() && (std::isalnum(static_cast<unsigned char>(line[e])) || line[e] == '_' || line[e] == '/')) ++e;
      if (b != std::string::npos && e > b) names.push_back(line.substr(b, e - b));
    }
    return names;
  };
  auto imports_of = [&](const std::string &text) { return paths_after(text, "import"); };
  std::vector<fs::path> files;
  for (const auto *root : {&fixtures, &stdlib, &examples}) {
    for (const auto &e : fs::recursive_directory_iterator(*root)) {
      if (e.is_regular_file() && e.path().extension() == ".ta") files.push_back(e.path());
    }
  }
  std::sort(files.begin(), files.end());
  std::map<std::string, prepared_module> modules;
  for (const auto &f : files) {
    const std::string text = read_file(f);
    const auto declared = paths_after(text, "module");
    const std::string name = declared.empty() ? std::string() : declared.front();
    if (name.empty() || modules.contains(name)) continue;
    auto o = base_options(f.filename().string());
    o.search_paths = {stdlib.string(), f.parent_path().string()};
    o.emit_module_hir = true;
    auto r = ta_comp::compile_source(text, o);
    if (r.ok()) modules[name] = {f, text, r.module_hir};
  }

  size_t compared = 0;
  for (const auto &f : files) {
    const std::string text = read_file(f);
    std::vector<std::string> todo = imports_of(text);
    std::set<std::string> used;
    while (!todo.empty()) {
      const std::string n = todo.back();
      todo.pop_back();
      auto it = modules.find(n);
      if (it == modules.end() || !used.insert(n).second) continue;
      for (const auto &d : imports_of(it->second.text)) todo.push_back(d);
    }
    if (used.empty()) continue;
    auto from_source = base_options(f.filename().string());
    from_source.include_tests = true;
    from_source.search_paths = {stdlib.string(), f.parent_path().string()};
    auto from_hir = from_source;
    for (const auto &n : used) {
      const auto &pm = modules.at(n);
      from_source.source_modules.push_back({n, pm.text, pm.file.filename().string(), {}});
      from_hir.source_modules.push_back({n, {}, pm.file.stem().string() + ".tamod", pm.hir});
    }
    auto a = ta_comp::compile_source(text, from_source);
    if (!a.ok()) continue; // a fixture of a rejection, or one needing other inputs
    auto b = ta_comp::compile_source(text, from_hir);
    check(b.ok(), f.string() + " against HIR: " + b.error_file + ":" + b.error);
    if (!b.ok()) continue;
    check(a.taobj_bytes == b.taobj_bytes, f.string() + ": the object against HIR differs");
    ++compared;
  }
  std::cout << "clients: " << compared << " clients give the same object against the HIR of their imports\n";
  check(compared >= 10, "too few clients compile: " + std::to_string(compared));
}

// Only the branches a top-level `const if` took are in the HIR: the other one names a library
// that does not exist.
void chosen_branches(const fs::path &fixtures) {
  const fs::path meta = fixtures / "meta";
  auto o = base_options("reflection_tavl.ta");
  o.include_tests = true;
  o.define_files = {(meta / "reflection_base.tavl").string()};
  o.defines = {"debug=true", "threads=8", "net={tls=false}", "sha='abc123'"};
  o.emit_module_hir = true;
  auto src = ta_comp::compile_source(read_file(meta / "reflection_tavl.ta"), o);
  check(src.ok(), "reflection_tavl.ta compiles: " + src.error);
  o.emit_module_hir = false;
  auto hir = ta_comp::compile_module_hir(src.module_hir, o);
  check(hir.ok() && hir.taobj_bytes == src.taobj_bytes, "reflection_tavl.ta from its HIR: " + hir.error);
  ta_comp::module_ast m;
  ta_comp::module_hir_config c;
  std::string err;
  check(ta_comp::read_module_hir(src.module_hir.data(), src.module_hir.size(), m, c, err) && m.top_if_consts.empty() &&
            std::none_of(m.imports.begin(), m.imports.end(),
                         [](const auto &i) { return i.primary == "nonexistent_platform_lib"; }),
        "the HIR holds only the chosen branches: " + err);
  o.defines.back() = "sha='other'";
  auto other = ta_comp::compile_module_hir(src.module_hir, o);
  check(!other.ok() && has(other.error, "prepared with another value of ta::build.sha"),
        "the HIR under another configuration: " + other.error);
}

void refusals(const fs::path &tamod) {
  auto provider = base_options("counter.ta");
  provider.emit_module_hir = true;
  const auto hir = ta_comp::compile_source(read_file(tamod / "counter.ta"), provider).module_hir;

  auto refused = [&](std::vector<uint8_t> bytes, const ta_comp::compile_options &o, const std::string &reason) {
    auto r = ta_comp::compile_module_hir(bytes, o);
    check(!r.ok() && has(r.error, reason), "expected refusal /" + reason + "/, got: " + r.error);
  };
  const auto plain = base_options("counter.tamod");
  {
    auto cut = hir;
    cut.resize(cut.size() - 1);
    refused(cut, plain, "damaged or incomplete");
    cut.resize(20);
    refused(cut, plain, "the file ends inside a record");
  }
  {
    auto other = hir;
    other[0] = 'X';
    refused(other, plain, "not a .tamod file");
    other = hir;
    other[12] = 3;
    refused(other, plain, "unsupported revision 3 of the module representation (this compiler reads 2)");
    other = hir;
    other[8] = 'B';
    refused(other, plain, "a representation of the module this compiler does not read");
    other = hir;
    other.back() ^= 1;
    refused(other, plain, "damaged or incomplete");
  }
  {
    auto o = plain;
    o.defines = {"debug = true"};
    refused(hir, o, "prepared with another value of ta::build.debug");
    o = plain;
    o.compiler_id = "ta-other-v0";
    refused(hir, o, "prepared by compiler ta-llvm23-v0, this one is ta-other-v0");
    o = plain;
    o.target_triplet = "linux-aarch64-v1";
    refused(hir, o, "prepared for target linux-x86_64-v1, not linux-aarch64-v1");
    // The same for an imported module.
    auto client = base_options("main.ta");
    client.emit_exe_entry = true;
    client.defines = {"debug = true"};
    client.source_modules.push_back({"demo/counter", {}, "counter.tamod", hir});
    auto r = ta_comp::compile_source(read_file(tamod / "main.ta"), client);
    check(!r.ok() && has(r.error, "module HIR 'counter.tamod' cannot be used here: prepared with another value of "
                                  "ta::build.debug"),
          "an imported module's HIR under another configuration: " + r.error);
  }

  // Every changed byte of the tables is read without harm: refused with a reason, or a valid tree.
  // Some change must hit a reference to a body.
  std::map<std::string, size_t> reasons;
  for (size_t i = 48; i < hir.size(); ++i) {
    for (uint8_t mask : {uint8_t{0x01}, uint8_t{0x5a}, uint8_t{0xff}}) {
      auto bytes = hir;
      bytes[i] ^= mask;
      reseal(bytes);
      ta_comp::module_ast m;
      ta_comp::module_hir_config c;
      std::string err;
      if (!ta_comp::read_module_hir(bytes.data(), bytes.size(), m, c, err)) ++reasons[err];
    }
  }
  check(!reasons.empty(), "no changed byte was refused");
  bool body = false;
  for (const auto &[why, n] : reasons) {
    if (has(why, "body")) body = true;
    check(!why.empty(), "a refusal without a reason");
  }
  check(body, "no changed byte was refused as a wrong body reference");
}

} // namespace

int main(int argc, char **argv) {
  if (argc != 4) {
    std::cerr << "usage: test_tamod_hir <fixtures> <stdlib> <examples>\n";
    return 2;
  }
  const fs::path fixtures = argv[1];
  in_memory(fixtures / "tamod");
  corpus(fixtures, argv[2]);
  clients(fixtures, argv[2], argv[3]);
  chosen_branches(fixtures);
  refusals(fixtures / "tamod");
  if (g_failures) {
    std::cerr << g_failures << " .tamod check(s) FAILED\n";
    return 1;
  }
  std::cout << ".tamod HIR checks passed\n";
  return 0;
}
