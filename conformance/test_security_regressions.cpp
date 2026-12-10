/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Security and memory-safety regressions:
 *   - heap-use-after-free in sema (stale `sem_type &` across type interning): fixtures compile
 *     cleanly; meaningful under AddressSanitizer (the packer UAF is exercised by every `ta link`);
 *   - pkg-pack: secret keys by name (any case/backup) and by content, hidden files,
 *     key/ whitelist, package identifiers per spec/00;
 *   - keygen refuses to overwrite keys and to write both keys to one file;
 *   - verify: expiry checked against current time, PUBLISHER role by default,
 *     failure when a signature is requested but absent; link --require-signed needs --root;
 *   - signed .talib: payload_hash binds section indices, so permuting section headers or
 *     redirecting .symtab->sh_link to an unhashed string table breaks the signature;
 *   - export contracts: a .taexp given to --provider-exp/--export-exp must be the contract the
 *     object itself declares (.ta.contract.*), not just any file with matching function names;
 *   - export binding: an export resolves only to a unique global symbol, never to a sealed
 *     (local) internal of another .talib with the same name;
 *   - RELRO: slot sections of a compiled .tadyn (.ta.error_slots, .ta.rt_hooks) occupy whole
 *     pages of their own, so the loader seals them read-only (it refuses them otherwise);
 *   - trust chain: revoking a delegator disables every grant it issued, whatever order the
 *     documents are added in.
 */

#include <chrono>
#include <cstring>
#include <cstdlib>
#include <ctime>
#include <elf.h>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <vector>

#include "ta_runtime/crypto.h"
#include "ta_runtime/error_registry.h"
#include "ta_runtime/loader.h"
#include "ta_runtime/trust.h"

namespace fs = std::filesystem;

namespace {

int g_failures = 0;

#define CHECK_TRUE(cond)                                                                   \
    do {                                                                                   \
        if (!(cond)) {                                                                     \
            std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_TRUE failed: " #cond "\n"; \
            ++g_failures;                                                                  \
            return;                                                                        \
        }                                                                                  \
    } while (0)

std::string q(const std::string &s) { return "\"" + s + "\""; }

/* Runs a shell command with output suppressed; returns true on exit status 0. */
bool run_ok(const std::string &cmd) {
    return std::system((cmd + " >/dev/null 2>&1").c_str()) == 0;
}

bool write_bytes(const fs::path &p, const std::string &data) {
    fs::create_directories(p.parent_path());
    std::ofstream ofs(p, std::ios::binary | std::ios::trunc);
    ofs.write(data.data(), static_cast<std::streamsize>(data.size()));
    return static_cast<bool>(ofs);
}

void test_sema_uaf_fixtures(const std::string &ta, const fs::path &fixtures, const fs::path &tmp) {
    const char *names[] = {"ctor", "for", "functor", "ifis", "lambda", "match", "or", "spread"};
    for (const char *n : names) {
        fs::path src = fixtures / ("sema_uaf_" + std::string(n) + ".ta");
        fs::path out = tmp / ("sema_uaf_" + std::string(n) + ".taobj");
        CHECK_TRUE(run_ok(q(ta) + " compile " + q(src.string()) + " -o " + q(out.string())));
    }
}

void test_keygen(const std::string &ta, const fs::path &tmp) {
    fs::path d = tmp / "keygen";
    fs::create_directories(d);
    std::string pub = (d / "a.takey").string(), sec = (d / "a.tasec").string();

    CHECK_TRUE(run_ok(q(ta) + " keygen --pub " + q(pub) + " --sec " + q(sec)));
    std::vector<char> before(fs::file_size(sec));
    { std::ifstream(sec, std::ios::binary).read(before.data(), static_cast<std::streamsize>(before.size())); }

    // Existing keys are never replaced silently.
    CHECK_TRUE(!run_ok(q(ta) + " keygen --pub " + q(pub) + " --sec " + q(sec)));
    std::vector<char> after(fs::file_size(sec));
    { std::ifstream(sec, std::ios::binary).read(after.data(), static_cast<std::streamsize>(after.size())); }
    CHECK_TRUE(before == after);

    // An existing secret alone also blocks generation (no orphan public key is written).
    std::string pub2 = (d / "b.takey").string();
    CHECK_TRUE(!run_ok(q(ta) + " keygen --pub " + q(pub2) + " --sec " + q(sec)));
    CHECK_TRUE(!fs::exists(pub2));

    // Explicit --force replaces.
    CHECK_TRUE(run_ok(q(ta) + " keygen --pub " + q(pub) + " --sec " + q(sec) + " --force"));

    // Both outputs to one path is rejected, even with --force.
    std::string same = (d / "same.key").string();
    CHECK_TRUE(!run_ok(q(ta) + " keygen --pub " + q(same) + " --sec " + q(same) + " --force"));
    CHECK_TRUE(!fs::exists(same));
}

void test_pkg_pack_filters(const std::string &ta, const fs::path &tmp) {
    fs::path d = tmp / "pkg";
    fs::create_directories(d);
    std::string pub = (d / "p.takey").string(), sec = (d / "p.tasec").string();
    CHECK_TRUE(run_ok(q(ta) + " keygen --pub " + q(pub) + " --sec " + q(sec)));

    auto pack = [&](const fs::path &stage, const std::string &family, const std::string &name,
                    const std::string &version) {
        return run_ok(q(ta) + " pkg-pack --family " + q(family) + " --name " + q(name) +
                      " --version " + q(version) + " --dir " + q(stage.string()) +
                      " --out " + q((d / "out.tapkg").string()));
    };
    auto fresh_stage = [&](const std::string &tag) {
        fs::path st = d / ("stage_" + tag);
        fs::remove_all(st);
        write_bytes(st / "src" / "a.ta", "module a\n");
        fs::create_directories(st / "key");
        fs::copy_file(pub, st / "key" / "publisher.takey");
        return st;
    };

    // Baseline is accepted.
    CHECK_TRUE(pack(fresh_stage("ok"), "acme", "lib", "0.1.0"));

    // Secret keys: case variants, backups, and renamed by content.
    {
        fs::path st = fresh_stage("upper");
        fs::copy_file(sec, st / "key" / "publisher.TASEC");
        CHECK_TRUE(!pack(st, "acme", "lib", "0.1.0"));
    }
    {
        fs::path st = fresh_stage("backup");
        fs::create_directories(st / "doc");
        fs::copy_file(sec, st / "doc" / "publisher.tasec~");
        CHECK_TRUE(!pack(st, "acme", "lib", "0.1.0"));
    }
    {
        fs::path st = fresh_stage("content");
        fs::create_directories(st / "lib");
        fs::copy_file(sec, st / "lib" / "blob.bin");
        CHECK_TRUE(!pack(st, "acme", "lib", "0.1.0"));
    }
    // key/ holds only .takey / .tatrust.
    {
        fs::path st = fresh_stage("keydir");
        write_bytes(st / "key" / "notes.txt", "x");
        CHECK_TRUE(!pack(st, "acme", "lib", "0.1.0"));
    }
    // Hidden files and directories.
    {
        fs::path st = fresh_stage("dotenv");
        write_bytes(st / "lib" / ".env", "TOKEN=1");
        CHECK_TRUE(!pack(st, "acme", "lib", "0.1.0"));
    }
    {
        fs::path st = fresh_stage("dotgit");
        write_bytes(st / "src" / ".git" / "config", "[core]");
        CHECK_TRUE(!pack(st, "acme", "lib", "0.1.0"));
    }
    // Identifiers per spec/00: [a-z0-9][a-z0-9._-]* without "--"; version not 64-hex.
    {
        fs::path st = fresh_stage("ids");
        CHECK_TRUE(!pack(st, "fam/../..", "lib", "0.1.0"));
        CHECK_TRUE(!pack(st, "Acme", "lib", "0.1.0"));
        CHECK_TRUE(!pack(st, "acme", "a--b", "0.1.0"));
        CHECK_TRUE(!pack(st, "acme", "n a", "0.1.0"));
        CHECK_TRUE(!pack(st, "acme", "lib", std::string(64, 'a')));
        CHECK_TRUE(pack(st, "acme", "lib", "1.2.0-rc.1+build"));
    }
}

void test_verify_defaults(const std::string &ta, const std::string &sample_so, const fs::path &tmp) {
    fs::path d = tmp / "verify";
    fs::create_directories(d);
    std::string root_pub = (d / "root.takey").string(), root_sec = (d / "root.tasec").string();
    std::string pub_pub = (d / "pub.takey").string(), pub_sec = (d / "pub.tasec").string();
    CHECK_TRUE(run_ok(q(ta) + " keygen --pub " + q(root_pub) + " --sec " + q(root_sec)));
    CHECK_TRUE(run_ok(q(ta) + " keygen --pub " + q(pub_pub) + " --sec " + q(pub_sec)));

    auto pack_signed = [&](const std::string &out, const std::string &role) {
        return run_ok(q(ta) + " pack --in " + q(sample_so) + " --out " + q(out) +
                      " --id org.tantalum.sample --version 0.1.0 --embed-export"
                      " --fn sample_inc_and_get --init sample_init --fini sample_fini"
                      " --sec " + q(pub_sec) + " --role " + role);
    };
    std::string signed_pub = (d / "pub.tadyn").string();
    std::string signed_builder = (d / "builder.tadyn").string();
    std::string unsigned_dyn = (d / "unsigned.tadyn").string();
    CHECK_TRUE(pack_signed(signed_pub, "publisher"));
    CHECK_TRUE(pack_signed(signed_builder, "builder"));
    CHECK_TRUE(run_ok(q(ta) + " pack --in " + q(sample_so) + " --out " + q(unsigned_dyn) +
                      " --id org.tantalum.sample --version 0.1.0 --embed-export"
                      " --fn sample_inc_and_get --init sample_init --fini sample_fini"));

    std::string grant = q(pub_pub) + ":prefix:org.tantalum.:publisher,builder";
    std::string trust_ok = (d / "ok.tatrust").string();
    std::string trust_expired = (d / "expired.tatrust").string();
    CHECK_TRUE(run_ok(q(ta) + " trust-grant --issuer-sec " + q(root_sec) + " --grant " + grant +
                      " --out " + q(trust_ok)));
    // A document must be valid when issued (issued <= expires), so make one that expires in 1 s
    // and wait for it to lapse.
    const auto expires_at = static_cast<unsigned long long>(std::time(nullptr)) + 1ull;
    CHECK_TRUE(run_ok(q(ta) + " trust-grant --issuer-sec " + q(root_sec) + " --grant " + grant +
                      " --expires " + std::to_string(expires_at) + " --out " + q(trust_expired)));
    std::this_thread::sleep_for(std::chrono::seconds(2));

    const std::string roots = " --root " + q(root_pub);

    CHECK_TRUE(run_ok(q(ta) + " verify " + q(signed_pub) + roots + " --trust " + q(trust_ok)));
    // Expired grants are rejected without --now; an explicit --now 0 still opts out.
    CHECK_TRUE(!run_ok(q(ta) + " verify " + q(signed_pub) + roots + " --trust " + q(trust_expired)));
    CHECK_TRUE(run_ok(q(ta) + " verify " + q(signed_pub) + roots + " --trust " + q(trust_expired) +
                      " --now 0"));
    // A builder attestation is not a publisher signature unless asked for explicitly.
    CHECK_TRUE(!run_ok(q(ta) + " verify " + q(signed_builder) + " --key " + q(pub_pub)));
    CHECK_TRUE(run_ok(q(ta) + " verify " + q(signed_builder) + " --key " + q(pub_pub) + " --role builder"));
    // Requested signature that is absent fails; without a key it is an integrity-only check.
    CHECK_TRUE(!run_ok(q(ta) + " verify " + q(unsigned_dyn) + " --key " + q(pub_pub)));
    CHECK_TRUE(run_ok(q(ta) + " verify " + q(unsigned_dyn)));

    // link --require-signed without --root is an error rather than a silent no-op.
    CHECK_TRUE(!run_ok(q(ta) + " link --in " + q(signed_pub) + " --out " + q((d / "x.tadyn").string()) +
                       " --id org.tantalum.x --require-signed"));
}

std::string read_all(const fs::path &p) {
    std::ifstream ifs(p, std::ios::binary);
    return {std::istreambuf_iterator<char>(ifs), std::istreambuf_iterator<char>()};
}

Elf64_Shdr shdr_at(const std::string &b, size_t i) {
    Elf64_Ehdr eh;
    std::memcpy(&eh, b.data(), sizeof(eh));
    Elf64_Shdr sh;
    std::memcpy(&sh, b.data() + eh.e_shoff + i * sizeof(Elf64_Shdr), sizeof(sh));
    return sh;
}

void put_shdr(std::string &b, size_t i, const Elf64_Shdr &sh) {
    Elf64_Ehdr eh;
    std::memcpy(&eh, b.data(), sizeof(eh));
    std::memcpy(b.data() + eh.e_shoff + i * sizeof(Elf64_Shdr), &sh, sizeof(sh));
}

std::string section_name(const std::string &b, const Elf64_Shdr &sh) {
    Elf64_Ehdr eh;
    std::memcpy(&eh, b.data(), sizeof(eh));
    Elf64_Shdr names = shdr_at(b, eh.e_shstrndx);
    return std::string(b.data() + names.sh_offset + sh.sh_name);
}

/* Section header permutation: swapping two headers leaves every section's name and bytes intact
 * but changes what the raw indices in .symtab/.rela point at. */
std::string swap_section_headers(std::string b, size_t i, size_t j) {
    Elf64_Shdr a = shdr_at(b, i), c = shdr_at(b, j);
    put_shdr(b, i, c);
    put_shdr(b, j, a);
    return b;
}

/* String table substitution: .symtab->sh_link is redirected to a new STRTAB named ".shstrtab"
 * holding the same names with leaf_a/leaf_b swapped; the real .strtab moves to a new last index. */
std::string substitute_symbol_names(std::string b) {
    Elf64_Ehdr eh;
    std::memcpy(&eh, b.data(), sizeof(eh));
    std::vector<Elf64_Shdr> hdrs;
    for (size_t i = 0; i < eh.e_shnum; ++i) hdrs.push_back(shdr_at(b, i));
    size_t symtab = 0;
    for (size_t i = 0; i < hdrs.size(); ++i)
        if (hdrs[i].sh_type == SHT_SYMTAB) symtab = i;
    if (symtab == 0) return {};
    const size_t strtab = hdrs[symtab].sh_link;
    std::string names = b.substr(hdrs[strtab].sh_offset, hdrs[strtab].sh_size);
    const size_t ia = names.find("leaf_a"), ib = names.find("leaf_b");
    if (ia == std::string::npos || ib == std::string::npos) return {};
    names[ia + 5] = 'b';
    names[ib + 5] = 'a';
    const Elf64_Shdr shstr = hdrs[eh.e_shstrndx];
    const std::string shnames = b.substr(shstr.sh_offset, shstr.sh_size);
    const size_t shstr_name = shnames.find(std::string(".shstrtab") + '\0');
    if (shstr_name == std::string::npos) return {};

    while (b.size() % 8) b.push_back('\0');
    Elf64_Shdr fake = hdrs[strtab];
    fake.sh_name = static_cast<Elf64_Word>(shstr_name);
    fake.sh_offset = b.size();
    b += names;
    hdrs.push_back(hdrs[strtab]);
    hdrs[strtab] = fake;
    while (b.size() % 8) b.push_back('\0');
    eh.e_shoff = b.size();
    eh.e_shnum = static_cast<Elf64_Half>(hdrs.size());
    for (const Elf64_Shdr &h : hdrs) b.append(reinterpret_cast<const char *>(&h), sizeof(h));
    std::memcpy(b.data(), &eh, sizeof(eh));
    return b;
}

void test_signed_talib_layout(const std::string &ta, const fs::path &tmp) {
    const fs::path dir = tmp / "talib_layout";
    fs::create_directories(dir);
    const std::string pub = (dir / "p.takey").string(), sec = (dir / "p.tasec").string();
    const fs::path src = dir / "leaf.ta", obj = dir / "leaf.taobj", lib = dir / "leaf.talib";
    CHECK_TRUE(run_ok(q(ta) + " keygen --pub " + q(pub) + " --sec " + q(sec)));
    CHECK_TRUE(write_bytes(src, "module org_leaf\n"
                                "export v1 abi(std) {\n"
                                "  fn leaf_a() : i32 { return 1 }\n"
                                "  fn leaf_b() : i32 { return 2 }\n"
                                "}\n"));
    CHECK_TRUE(run_ok(q(ta) + " compile " + q(src.string()) + " -o " + q(obj.string())));
    CHECK_TRUE(run_ok(q(ta) + " lib-pack --in " + q(obj.string()) + " --out " + q(lib.string()) +
                      " --id org.leaf --sec " + q(sec)));
    const std::string verify = " --key " + q(pub);
    CHECK_TRUE(run_ok(q(ta) + " verify " + q(lib.string()) + verify));

    const std::string orig = read_all(lib);
    Elf64_Ehdr eh;
    std::memcpy(&eh, orig.data(), sizeof(eh));
    int permutations = 0;
    for (size_t i = 1; i + 1 < eh.e_shnum; ++i) {
        const std::string ni = section_name(orig, shdr_at(orig, i));
        if (ni == ".ta.sig" || i == eh.e_shstrndx) continue;
        for (size_t j = i + 1; j < eh.e_shnum; ++j) {
            const std::string nj = section_name(orig, shdr_at(orig, j));
            if (nj == ".ta.sig" || j == eh.e_shstrndx) continue;
            const fs::path bad = dir / ("perm_" + std::to_string(i) + "_" + std::to_string(j) + ".talib");
            CHECK_TRUE(write_bytes(bad, swap_section_headers(orig, i, j)));
            CHECK_TRUE(!run_ok(q(ta) + " verify " + q(bad.string()) + verify));
            ++permutations;
        }
    }
    CHECK_TRUE(permutations > 0);

    const std::string substituted = substitute_symbol_names(orig);
    CHECK_TRUE(!substituted.empty());
    const fs::path bad = dir / "strtab_substituted.talib";
    CHECK_TRUE(write_bytes(bad, substituted));
    CHECK_TRUE(!run_ok(q(ta) + " verify " + q(bad.string()) + verify));
    CHECK_TRUE(!run_ok(q(ta) + " link --in " + q(bad.string()) + " --out " + q((dir / "x.tadyn").string()) +
                       " --id org.app"));
}

void test_export_contracts(const std::string &ta, const fs::path &fixtures, const fs::path &tmp) {
    const fs::path interop = fixtures.parent_path() / "interop";
    const fs::path dir = tmp / "contracts";
    fs::create_directories(dir / "inc");
    const std::string std_obj = (dir / "std.taobj").string(), bad_obj = (dir / "bad.taobj").string();
    const std::string std_lib = (dir / "std.talib").string(), bad_lib = (dir / "bad.talib").string();
    const std::string std_exp = (dir / "inc" / "service.v1.taexp").string();
    const std::string bad_exp = (dir / "bad.v1.taexp").string();
    CHECK_TRUE(run_ok(q(ta) + " compile " + q((interop / "service_std.ta").string()) + " -o " + q(std_obj) +
                      " --emit-exp v1=" + q(std_exp)));
    CHECK_TRUE(run_ok(q(ta) + " compile " + q((interop / "service_bad.ta").string()) + " -o " + q(bad_obj) +
                      " --emit-exp v1=" + q(bad_exp)));
    CHECK_TRUE(run_ok(q(ta) + " lib-pack --in " + q(std_obj) + " --out " + q(std_lib) + " --id service_std"));
    CHECK_TRUE(run_ok(q(ta) + " lib-pack --in " + q(bad_obj) + " --out " + q(bad_lib) + " --id service_bad"));

    const fs::path client = dir / "tclient.ta";
    CHECK_TRUE(write_bytes(client, "module tclient\n"
                                   "import service::v1 as svc\n"
                                   "test \"t\" {\n"
                                   "  assert(svc::transform(i64(5000000000)) == i64(10000000001))\n"
                                   "}\n"));
    const std::string test_cmd = q(ta) + " test " + q(client.string()) + " -I " + q((dir / "inc").string());
    // Provider whose code implements transform(i32) cannot pose as the transform(i64) contract.
    CHECK_TRUE(!run_ok(test_cmd + " --link " + q(bad_lib) + " --provider-exp p=" + q(std_exp) +
                       ":service_bad:v1 --bind tclient:svc=p"));
    CHECK_TRUE(run_ok(test_cmd + " --link " + q(std_lib) + " --provider-exp p=" + q(std_exp) +
                      ":service_std:v1 --bind tclient:svc=p"));

    // A .tadyn cannot claim another module's api_hash over this code.
    CHECK_TRUE(!run_ok(q(ta) + " link --in " + q(std_lib) + " --export-exp " + q(bad_exp) + " --out " +
                       q((dir / "lie.tadyn").string()) + " --id org.lie"));
    CHECK_TRUE(run_ok(q(ta) + " link --in " + q(std_lib) + " --export-exp " + q(std_exp) + " --out " +
                      q((dir / "ok.tadyn").string()) + " --id org.ok"));

    // obj-pack refuses a contract naming functions the object does not export.
    CHECK_TRUE(!run_ok(q(ta) + " obj-pack --in " + q(std_obj) + " --out " + q((dir / "x.taobj").string()) +
                       " --module x --contract v1=" + q(std_exp)));
}

void test_export_symbol_binding(const std::string &ta, const std::string &lib_o, const std::string &app_o,
                                const std::string &app_hidden_o, const fs::path &tmp) {
    const fs::path dir = tmp / "shadow";
    fs::create_directories(dir);
    auto p = [&](const char *n) { return (dir / n).string(); };
    CHECK_TRUE(run_ok(q(ta) + " obj-pack --in " + q(lib_o) + " --out " + q(p("x.taobj")) +
                      " --module x --export v1:std:xget:xget"));
    CHECK_TRUE(run_ok(q(ta) + " lib-pack --in " + q(p("x.taobj")) + " --out " + q(p("x.talib")) + " --id org.x"));
    CHECK_TRUE(run_ok(q(ta) + " obj-pack --in " + q(app_o) + " --out " + q(p("app.taobj")) +
                      " --module app --export v1:std:foo:foo"));
    CHECK_TRUE(run_ok(q(ta) + " obj-pack --in " + q(app_hidden_o) + " --out " + q(p("app_h.taobj")) +
                      " --module app --export v1:std:foo:foo"));

    // Hidden export: the only global definition is gone, the sealed `foo` of x must not stand in.
    CHECK_TRUE(!run_ok(q(ta) + " link --in " + q(p("x.talib")) + " --in " + q(p("app_h.taobj")) +
                       " --export-from app --out " + q(p("hidden.tadyn")) + " --id org.app"));

    CHECK_TRUE(run_ok(q(ta) + " link --in " + q(p("x.talib")) + " --in " + q(p("app.taobj")) +
                      " --export-from app --out " + q(p("app.tadyn")) + " --id org.app"));
    CHECK_TRUE(ta_crypto_init() == TA_OK);
    ta_lib_handle_t *h = nullptr;
    uint32_t init_err = 0;
    CHECK_TRUE(ta_lib_open(p("app.tadyn").c_str(), nullptr, &h, &init_err) == TA_OK && h != nullptr);
    void *fn = ta_lib_get_fn_by_name(h, "v1", "foo");
    long r = fn ? reinterpret_cast<long (*)(long)>(fn)(5) : -1;
    uint32_t fini_err = 0;
    ta_lib_close(h, &fini_err);
    CHECK_TRUE(r == 6);
}

void test_relro_layout(const std::string &ta, const fs::path &tmp) {
    const fs::path dir = tmp / "relro";
    fs::create_directories(dir);
    const fs::path src = dir / "errdemo.ta", obj = dir / "errdemo.taobj", dyn = dir / "errdemo.tadyn";
    CHECK_TRUE(write_bytes(src, "module errdemo\n"
                                "export v1 abi(std) {\n"
                                "  error io { eof, denied }\n"
                                "  fn check() : i32 {\n"
                                "    if ta::error_str(io::eof) != \"io::eof\" { return -1 }\n"
                                "    return 42\n"
                                "  }\n"
                                "}\n"));
    CHECK_TRUE(run_ok(q(ta) + " compile " + q(src.string()) + " -o " + q(obj.string())));
    CHECK_TRUE(run_ok(q(ta) + " link --in " + q(obj.string()) + " --out " + q(dyn.string()) + " --id org.errdemo"));

    const std::string b = read_all(dyn);
    Elf64_Ehdr eh;
    std::memcpy(&eh, b.data(), sizeof(eh));
    int slot_sections = 0;
    for (size_t i = 1; i < eh.e_shnum; ++i) {
        const Elf64_Shdr sh = shdr_at(b, i);
        const std::string n = section_name(b, sh);
        if (n != ".ta.error_slots" && n != ".ta.rt_hooks" && n != ".ta.import_slots") continue;
        ++slot_sections;
        CHECK_TRUE(sh.sh_size != 0 && sh.sh_addr % 4096 == 0 && sh.sh_size % 4096 == 0);
    }
    CHECK_TRUE(slot_sections == 2);

    CHECK_TRUE(ta_crypto_init() == TA_OK);
    ta_error_registry_t *reg = ta_error_registry_create();
    ta_lib_read_opts_t opts{};
    opts.error_registry = reg;
    ta_lib_handle_t *h = nullptr;
    uint32_t init_err = 0;
    const ta_status_t st = ta_lib_open(dyn.string().c_str(), &opts, &h, &init_err);
    void *fn = (st == TA_OK && h) ? ta_lib_get_fn_by_name(h, "v1", "check") : nullptr;
    const int r = fn ? reinterpret_cast<int (*)()>(fn)() : -100;
    if (h) {
        uint32_t fini_err = 0;
        ta_lib_close(h, &fini_err);
    }
    ta_error_registry_destroy(reg);
    CHECK_TRUE(st == TA_OK);
    CHECK_TRUE(r == 42);
}

struct trust_key {
    uint8_t pk[TA_PUBKEY_SIZE]{};
    uint8_t sk[TA_SECKEY_SIZE]{};
    uint8_t kid[TA_HASH_SIZE]{};
};

std::vector<uint8_t> build_trust_doc(const trust_key &issuer, uint64_t seq, const ta_trust_grant_spec_t *grant,
                                     const ta_trust_revoke_spec_t *revoke) {
    ta_trust_build_input_t in{};
    in.seq_no = seq;
    std::memcpy(in.issuer_pk, issuer.pk, TA_PUBKEY_SIZE);
    std::memcpy(in.issuer_sk, issuer.sk, TA_SECKEY_SIZE);
    in.grants = grant;
    in.grant_count = grant ? 1 : 0;
    in.revokes = revoke;
    in.revoke_count = revoke ? 1 : 0;
    ta_buf_t b{};
    if (ta_build_trust_doc(&in, &b) != TA_OK) return {};
    std::vector<uint8_t> out(b.data, b.data + b.len);
    ta_buf_free(&b);
    return out;
}

void test_trust_chain_order() {
    CHECK_TRUE(ta_crypto_init() == TA_OK);
    trust_key root, deleg, pub;
    for (trust_key *k : {&root, &deleg, &pub}) {
        CHECK_TRUE(ta_ed25519_keypair(k->pk, k->sk) == TA_OK);
        ta_ed25519_key_id(k->pk, k->kid);
    }
    ta_trust_grant_spec_t g_deleg{};
    std::memcpy(g_deleg.subject_pubkey, deleg.pk, TA_PUBKEY_SIZE);
    g_deleg.allowed_roles = TA_TRUST_ROLE_DELEGATOR | TA_TRUST_ROLE_PUBLISHER;
    g_deleg.scope_kind = TA_TRUST_SCOPE_PREFIX;
    g_deleg.scope = "org.";
    ta_trust_grant_spec_t g_pub{};
    std::memcpy(g_pub.subject_pubkey, pub.pk, TA_PUBKEY_SIZE);
    g_pub.allowed_roles = TA_TRUST_ROLE_PUBLISHER;
    g_pub.scope_kind = TA_TRUST_SCOPE_PREFIX;
    g_pub.scope = "org.x.";
    ta_trust_revoke_spec_t r_deleg{};
    r_deleg.target_kind = TA_TRUST_REVOKE_KEY_ID;
    std::memcpy(r_deleg.target_hash, deleg.kid, TA_HASH_SIZE);

    const std::vector<uint8_t> root_grants = build_trust_doc(root, 1, &g_deleg, nullptr);
    const std::vector<uint8_t> deleg_grants = build_trust_doc(deleg, 1, &g_pub, nullptr);
    const std::vector<uint8_t> root_revokes = build_trust_doc(root, 2, nullptr, &r_deleg);
    CHECK_TRUE(!root_grants.empty() && !deleg_grants.empty() && !root_revokes.empty());

    uint8_t payload[TA_HASH_SIZE]{};
    ta_sha256(reinterpret_cast<const uint8_t *>("payload"), 7, payload);
    ta_sig_entry_t se{};
    se.alg = TA_SIG_ALG_ED25519;
    se.role = TA_SIG_ROLE_PUBLISHER;
    std::memcpy(se.key_id, pub.kid, TA_HASH_SIZE);
    CHECK_TRUE(ta_ed25519_sign_artifact(payload, pub.pk, pub.sk, TA_SIG_ROLE_PUBLISHER, se.signature) == TA_OK);
    ta_buf_t sig_buf{};
    CHECK_TRUE(ta_build_sig_section(payload, &se, 1, &sig_buf) == TA_OK);
    ta_sig_view_t sview{};
    const bool sig_ok = ta_parse_sig_section(sig_buf.data, sig_buf.len, &sview) == TA_OK;
    ta_buf_free(&sig_buf);
    CHECK_TRUE(sig_ok);

    // Every order of the three documents: P's signature is valid without the revocation and
    // rejected with it, and the set itself loads (a revoked delegation does not poison it).
    const std::vector<const std::vector<uint8_t> *> all = {&root_grants, &deleg_grants, &root_revokes};
    const int orders[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
    bool all_ok = true;
    for (const auto &ord : orders) {
        for (bool with_revoke : {false, true}) {
            ta_trust_store_t *store = ta_trust_store_create();
            ta_trust_store_add_root(store, root.pk);
            std::vector<const uint8_t *> ptrs;
            std::vector<size_t> lens;
            for (int i : ord) {
                if (!with_revoke && i == 2) continue;
                ptrs.push_back(all[static_cast<size_t>(i)]->data());
                lens.push_back(all[static_cast<size_t>(i)]->size());
            }
            const ta_status_t load = ta_trust_store_add_docs(store, ptrs.data(), lens.data(), ptrs.size(), 0, nullptr);
            const ta_status_t v = ta_trust_store_verify_sig(store, "org.x.lib", payload, &sview,
                                                            TA_SIG_ROLE_PUBLISHER, 0);
            ta_trust_store_destroy(store);
            if (load != TA_OK || (with_revoke ? v == TA_OK : v != TA_OK)) {
                std::cerr << "trust order {" << ord[0] << "," << ord[1] << "," << ord[2] << "} revoke="
                          << with_revoke << ": load=" << ta_status_str(load) << " verify=" << ta_status_str(v)
                          << "\n";
                all_ok = false;
            }
        }
    }
    ta_sig_view_free(&sview);
    CHECK_TRUE(all_ok);
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 7) {
        std::cerr << "usage: test_security_regressions <path/to/ta> <path/to/sample_lib.so> <fixtures/regressions>"
                     " <shadow_lib.o> <shadow_app.o> <shadow_app_hidden.o>\n";
        return 2;
    }
    const std::string ta = argv[1];
    const std::string sample_so = argv[2];
    const fs::path fixtures = argv[3];
    const fs::path tmp = fs::temp_directory_path() / "tantalum_security_regressions";
    fs::remove_all(tmp);
    fs::create_directories(tmp);

    test_sema_uaf_fixtures(ta, fixtures, tmp);
    test_keygen(ta, tmp);
    test_pkg_pack_filters(ta, tmp);
    test_verify_defaults(ta, sample_so, tmp);
    test_signed_talib_layout(ta, tmp);
    test_export_contracts(ta, fixtures, tmp);
    test_export_symbol_binding(ta, argv[4], argv[5], argv[6], tmp);
    test_relro_layout(ta, tmp);
    test_trust_chain_order();

    fs::remove_all(tmp);
    if (g_failures == 0) {
        std::cout << "SECURITY REGRESSION TESTS PASSED\n";
        return 0;
    }
    std::cerr << g_failures << " security regression check(s) FAILED\n";
    return 1;
}
