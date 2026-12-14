/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "ta/format_v0.h"
#include "ta_elf_symbols.hpp"
#include "ta_linker.hpp"
#include "ta_startup.hpp"
#include "ta_packer.hpp"
#include "ta_runtime/crypto.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/format.h"
#include "ta_runtime/obj.h"
#include "ta_runtime/pkg.h"
#include "ta_runtime/trust.h"
#include "ta_runtime/loader.h"
#ifdef TA_HAS_COMPILER
#include "ta_build.hpp"
#include "ta_compiler/compiler.hpp"
#endif

#include <elf.h>
#include <fcntl.h>
#include <sodium.h>
#include <unistd.h>

#include <algorithm>
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <sys/wait.h>
#include <vector>

namespace {

std::string hex_str(const uint8_t *data, size_t len) {
    std::vector<char> tmp(len * 2 + 1, '\0');
    ta_hex_encode(data, len, tmp.data());
    return std::string(tmp.data(), len * 2);
}

const char *sig_role_name(uint8_t role) {
    switch (role) {
        case TA_SIG_ROLE_PUBLISHER:           return "publisher";
        case TA_SIG_ROLE_BUILDER_ATTESTATION: return "builder-attestation";
        default:                              return "unknown";
    }
}

std::string_view pool_sv(const ta_strpool_view_t &pool, uint32_t idx) {
    ta_str_slice_t s{};
    if (!ta_strpool_get(&pool, idx, &s)) {
        return "<invalid>";
    }
    return {s.ptr, s.len};
}

bool read_file_bytes(const std::string &path, std::vector<uint8_t> &out) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) return false;
    auto sz = ifs.tellg();
    if (sz < 0) return false;
    out.resize(static_cast<size_t>(sz));
    ifs.seekg(0, std::ios::beg);
    if (sz > 0 && !ifs.read(reinterpret_cast<char *>(out.data()), sz)) return false;
    return true;
}

bool write_file_bytes(const std::string &path, const uint8_t *data, size_t len) {
    std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
    if (!ofs) return false;
    if (len > 0) {
        ofs.write(reinterpret_cast<const char *>(data), static_cast<std::streamsize>(len));
    }
    return static_cast<bool>(ofs);
}

bool write_secret_file_0600(const std::string &path, const uint8_t *data, size_t len,
                            bool overwrite = false) {
    // Without `overwrite`, refuse to replace an existing file (O_EXCL): a secret key is not recoverable.
    int flags = O_WRONLY | O_CREAT | O_NOFOLLOW | (overwrite ? O_TRUNC : O_EXCL);
    int fd = ::open(path.c_str(), flags, 0600);
    if (fd < 0) return false;
    if (::fchmod(fd, 0600) != 0) {
        ::close(fd);
        return false;
    }
    size_t written = 0;
    while (written < len) {
        ssize_t n = ::write(fd, data + written, len - written);
        if (n < 0) {
            if (errno == EINTR) continue;
            ::close(fd);
            return false;
        }
        written += static_cast<size_t>(n);
    }
    return ::close(fd) == 0;
}

bool parse_u32_strict(const std::string &s, uint32_t &out) {
    if (s.empty()) return false;
    uint32_t v = 0;
    auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
    if (ec != std::errc{} || ptr != s.data() + s.size()) return false;
    out = v;
    return true;
}

bool parse_u64_strict(const std::string &s, uint64_t &out) {
    if (s.empty()) return false;
    uint64_t v = 0;
    auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
    if (ec != std::errc{} || ptr != s.data() + s.size()) return false;
    out = v;
    return true;
}

bool is_elf_magic(const std::vector<uint8_t> &bytes) {
    return bytes.size() >= 4 &&
           bytes[0] == 0x7Fu && bytes[1] == 'E' && bytes[2] == 'L' && bytes[3] == 'F';
}

bool is_elf_rel(const std::vector<uint8_t> &bytes) {
    if (!is_elf_magic(bytes) || bytes.size() < sizeof(Elf64_Ehdr)) return false;
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, bytes.data(), sizeof(ehdr));
    return ehdr.e_type == ET_REL;
}

bool is_taex_magic(const std::vector<uint8_t> &bytes) {
    return bytes.size() >= 4 && std::memcmp(bytes.data(), TA_MAGIC_EXPORT, 4) == 0;
}

bool is_trust_magic(const std::vector<uint8_t> &bytes) {
    return bytes.size() >= 4 && std::memcmp(bytes.data(), TA_MAGIC_TRUST, 4) == 0;
}

bool is_zstd_magic(const std::vector<uint8_t> &bytes) {
    return bytes.size() >= 4 &&
           bytes[0] == 0x28u && bytes[1] == 0xB5u && bytes[2] == 0x2Fu && bytes[3] == 0xFDu;
}

const char *pkg_role_name(uint8_t r) {
    switch (r) {
        case TA_PKG_ROLE_CFG: return "cfg";
        case TA_PKG_ROLE_SRC: return "src";
        case TA_PKG_ROLE_EXP: return "exp";
        case TA_PKG_ROLE_DOC: return "doc";
        case TA_PKG_ROLE_LIB: return "lib";
        case TA_PKG_ROLE_BIN: return "bin";
        case TA_PKG_ROLE_DBG: return "dbg";
        case TA_PKG_ROLE_KEY: return "key";
        default:              return "unknown";
    }
}

std::vector<std::string> split_char(const std::string &s, char delim) {
    std::vector<std::string> parts;
    std::stringstream ss(s);
    std::string item;
    while (std::getline(ss, item, delim)) {
        parts.push_back(item);
    }
    return parts;
}

void print_usage() {
    std::cout
        << "Tantalum (ta) CLI v0.0.1-dev (GPL-3.0-or-later)\n"
        << "Usage:\n"
        << "  ta keygen  --pub <out.takey> --sec <out.tasec> [--force]   (never overwrites without --force)\n"
        << "  ta pack    --in <in.so> --out <out.tadyn> --id <library_id> [options]\n"
        << "             [--version <tag>] [--target <triplet>] [--export-name <v1>]\n"
        << "             [--abi <profile>] [--cc <conv>] [--cpu-features <csv>]\n"
        << "             [--embed-export] [--external-export <out.taexp>]\n"
        << "             [--fn <sym>]... [--pub-error <path>]...\n"
        << "             [--init <sym>] [--fini <sym>]\n"
        << "             [--import <alias>:<block>:<api_hash_hex>:<fn_idx>:<fn_name>:<slot_idx>]...\n"
        << "             [--error-slot <own|imp|int>:<owner_idx>:<path>:<slot_idx>]...\n"
        << "             [--sec <key.tasec>] [--role publisher|builder]\n"
        << "  ta sign        --in <in.tadyn> --out <out.tadyn> --sec <key.tasec> [--role publisher|builder]\n"
        << "  ta trust-grant --issuer-sec <issuer.tasec> --out <out.tatrust> [options]\n"
        << "                 [--grant <pub.takey>:<exact|prefix>:<scope>:<roles_csv>]...\n"
        << "                 [--revoke-key <64-hex>]... [--revoke-payload <64-hex>]...\n"
        << "                 [--seq <n>] [--expires <unix>]\n"
        << "  ta pkg-pack    --family <fam> --name <name> --version <tag> --dir <staging> --out <out.tapkg>\n"
        << "                 [--sec <key.tasec>] [--role publisher|builder]\n"
        << "  ta obj-pack    --in <in.o> --out <out.taobj> --module <name> [options]\n"
        << "                 [--export <blk>:<abi>:<fn>:<sym>]... [--contract <blk>=<file.taexp>]...\n"
        << "  ta lib-pack    --in <a.taobj>... --out <out.talib> --id <library_id> [--sec <key.tasec>]\n"
        << "  ta link        --in <a.taobj|b.talib>... --out <out.tadyn> --id <library_id> [options]\n"
        << "                 [--provider-dyn <prov>=<file.tadyn>[:<block>]]... [--dyn-policy <prov>=exact|publisher]...\n"
        << "                 [--provider-exp <prov>=<file.taexp>:<obj_id>:<block>]...\n"
        << "                 [--bind <scope>:<alias>=<prov>]... [--export-exp <file.taexp>]\n"
        << "  ta link --exe  --in <entry.taobj> --out <executable> [--in-lib <lib.talib>]...\n"
        << "                 [--id <entry_scope>] [--provider-exp <prov>=<file.taexp>:<obj_id>:<block>]...\n"
        << "                 [--provider-dyn <prov>=<file.tadyn>[:<block>] --root <pub.takey>]...\n"
        << "                 [--trust <doc.tatrust>]... [--boot-archive <libta_boot.a>]\n"
        << "                 [--dyn-policy <prov>=exact|publisher]... [--bind <scope>:<alias>=<prov>]...\n"
        << "  ta build       [--file <manifest>] [-p <profile>] [--out <dir>] [-j<jobs>] [target]\n"
        << "                 [--triplet <triplet>] [--set <name=value>]...\n"
        << "                 Long options: --profile <name>, --jobs <count>\n"
        << "  ta compile     [--exe [--entry <function>]] <in.ta> -o <out.taobj> [--emit-exp <blk>=<out.taexp>]...\n"
        << "                 [--import-exp <lib>::<blk>=<file.taexp>]... [--import-mod <mod>=<file.ta|file.tamod>]...\n"
        << "                 [-I <dir>]... [--dep <lib_id>]... [--emit-llvm] [--emit-mir] [--target <triplet>]\n"
        << "                 [--emit-import-map <file>] [--emit-selection <file>] [--emit-mod <out.tamod> [--mod-repr A|B]] [--time-phases]  (default B)\n"
        << "  ta compile     <in.tamod> -o <out.taobj> [--for <client.taobj>]... [--import-exp <lib>::<blk>=<file.taexp>]...\n"
        << "  ta test        <in.ta> [-I <dir>]... [--import-mod <mod>=<file.ta|file.tamod>]...\n"
        << "  ta run         <local.tadyn> <export-block> <function> <i32>  (child process, abi(C) i32 -> i32)\n"
        << "  ta inspect     <taexe | file.taexp | file.taobj | file.talib | file.tadyn | file.tatrust | file.tapkg>\n"
        << "  ta verify      <file.taexp | file.taobj | file.talib | file.tadyn | file.tatrust | file.tapkg>\n"
        << "                 [--key <pub.takey> | --pubkey <64-hex>]\n"
        << "                 [--root <root.takey>]... [--trust <doc.tatrust>]... [--now <unix>]\n"
        << "                 [--role publisher|builder]\n"
        << "                 defaults: --now = current time (0 disables expiry), --role publisher;\n"
        << "                 with --key/--root an unsigned or unverified file fails\n"
        << "  ta --version | --help\n";
}

bool parse_context_arg(std::string_view text, int32_t &value) {
    const auto end = text.data() + text.size();
    const auto [ptr, ec] = std::from_chars(text.data(), end, value);
    return ec == std::errc{} && ptr == end;
}

int cmd_context_worker(int argc, char **argv) {
    int32_t arg = 0;
    int32_t result_fd = -1;
    if (argc != 7 || !parse_context_arg(argv[5], arg) ||
        !parse_context_arg(argv[6], result_fd) || result_fd < 0) return 2;
    if (fcntl(result_fd, F_SETFD, FD_CLOEXEC) != 0) return 2;

    std::unique_ptr<ta_error_registry_t, decltype(&ta_error_registry_destroy)>
        errors(ta_error_registry_create(), ta_error_registry_destroy);
    if (!errors) {
        std::cerr << "error: cannot allocate the context error registry\n";
        return 2;
    }
    auto close_image = [](ta_lib_handle_t *handle) { ta_lib_close(handle, nullptr); };
    ta_lib_read_opts_t opts{};
    opts.error_registry = errors.get();
    ta_lib_handle_t *prepared = nullptr;
    ta_status_t st = ta_lib_prepare_file(argv[2], &opts, &prepared);
    if (st != TA_OK) {
        std::cerr << "error: cannot prepare context: " << ta_status_str(st) << '\n';
        return 2;
    }
    std::unique_ptr<ta_lib_handle_t, decltype(close_image)> handle(prepared, close_image);
    const auto *contract = ta_lib_get_export_contract(handle.get(), argv[3]);
    const bool compatible_block = contract &&
        std::string_view(contract->header.abi_profile) == TA_ABI_PROFILE_C &&
        std::string_view(contract->header.target_cc) == TA_CC_SYSV_AMD64;
    const ta_export_fn_info_t *entry = nullptr;
    uint32_t entry_idx = 0;
    if (compatible_block) {
        for (; entry_idx < contract->header.fn_count; ++entry_idx) {
            if (pool_sv(contract->strings, contract->fns[entry_idx].name_str) == argv[4]) {
                entry = &contract->fns[entry_idx];
                break;
            }
        }
    }
    if (!entry || (entry->flags & TA_FN_FLAG_UNSAFE_BOUNDARY) ||
        (entry->calling_conv_str != 0 &&
         pool_sv(contract->strings, entry->calling_conv_str) != TA_CC_SYSV_AMD64) ||
        entry->ret_type_id != TA_TYPE_I32 || entry->param_count != 1 ||
        entry->params[0].type_id != TA_TYPE_I32 || entry->params[0].pass_mode != TA_PASS_VALUE ||
        !ta_lib_get_binding_fn(handle.get(), argv[3], entry_idx)) {
        std::cerr << "error: context entry must be an embedded safe abi(C) function of type (i32) -> i32\n";
        std::cerr << "       use ta compile --emit-exp and ta link --export-exp to embed the typed contract\n";
        return 2;
    }

    uint32_t init_error = 0;
    st = ta_lib_activate(handle.get(), &init_error);
    if (st != TA_OK) {
        std::cerr << "error: cannot activate context: " << ta_status_str(st) << " (" << init_error << ")\n";
        return 2;
    }
    using entry_fn_t = int32_t (*)(int32_t);
    auto fn = reinterpret_cast<entry_fn_t>(ta_lib_get_fn(handle.get(), argv[3], entry_idx));
    const int32_t value = fn(arg);
    uint32_t fini_error = 0;
    st = ta_lib_close(handle.release(), &fini_error);
    if (st != TA_OK || fini_error != 0) {
        std::cerr << "error: cannot close context (" << ta_status_str(st) << ", " << fini_error << ")\n";
        return 2;
    }
    ssize_t written;
    do {
        written = write(result_fd, &value, sizeof(value));
    } while (written < 0 && errno == EINTR);
    return written == static_cast<ssize_t>(sizeof(value)) ? 0 : 2;
}

int cmd_run(int argc, char **argv) {
    int32_t arg = 0;
    if (argc != 6 || !parse_context_arg(argv[5], arg)) {
        std::cerr << "usage: ta run <local.tadyn> <export-block> <function> <i32>\n";
        return 2;
    }
    int result_pipe[2];
    if (pipe2(result_pipe, O_CLOEXEC | O_NONBLOCK) != 0) {
        std::perror("error: context result pipe");
        return 2;
    }
    auto fd_arg = std::to_string(result_pipe[1]);
    char worker[] = "--context-worker";
    char *const child_args[] = {argv[0], worker, argv[2], argv[3], argv[4], argv[5], fd_arg.data(), nullptr};
    const pid_t pid = fork();
    if (pid == 0) {
        close(result_pipe[0]);
        if (fcntl(result_pipe[1], F_SETFD, 0) == 0) execv("/proc/self/exe", child_args);
        _exit(127);
    }
    if (pid < 0) {
        std::perror("error: start context worker");
        close(result_pipe[0]);
        close(result_pipe[1]);
        return 2;
    }
    close(result_pipe[1]);
    int status = 0;
    pid_t waited;
    do {
        waited = waitpid(pid, &status, 0);
    } while (waited < 0 && errno == EINTR);

    int32_t value = 0;
    ssize_t received;
    do {
        received = read(result_pipe[0], &value, sizeof(value));
    } while (received < 0 && errno == EINTR);
    close(result_pipe[0]);
    if (waited == pid && WIFSIGNALED(status)) {
        std::cerr << "context terminated by signal " << WTERMSIG(status) << '\n';
        return 1;
    }
    if (waited != pid || !WIFEXITED(status) || WEXITSTATUS(status) != 0 ||
        received != static_cast<ssize_t>(sizeof(value))) {
        std::cerr << "error: context worker did not return a result\n";
        return 2;
    }
    std::cout << value << '\n';
    return 0;
}

int cmd_keygen(int argc, char **argv) {
    namespace fs = std::filesystem;
    std::string pub_path, sec_path;
    bool force = false;
    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--pub" && i + 1 < argc) pub_path = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--force") force = true;
        else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }
    if (pub_path.empty() || sec_path.empty()) {
        std::cerr << "error: keygen requires --pub <out.takey> and --sec <out.tasec>\n";
        return 1;
    }
    {
        std::error_code ec1, ec2;
        fs::path pub_c = fs::weakly_canonical(pub_path, ec1);
        fs::path sec_c = fs::weakly_canonical(sec_path, ec2);
        if (ec1 || ec2 || pub_c == sec_c) {
            std::cerr << "error: --pub and --sec must name different files\n";
            return 1;
        }
    }
    if (!force) {
        for (const std::string *p : {&pub_path, &sec_path}) {
            std::error_code ec;
            if (fs::symlink_status(*p, ec).type() != fs::file_type::not_found) {
                std::cerr << "error: refusing to overwrite existing " << *p << " (use --force)\n";
                return 1;
            }
        }
    }

    uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
    if (ta_ed25519_keypair(pk, sk) != TA_OK) {
        std::cerr << "error: keypair generation failed\n";
        return 1;
    }

    uint8_t pub_wire[TA_WIRE_PUBKEY_FILE_SIZE]{};
    uint8_t sec_wire[TA_WIRE_SECKEY_FILE_SIZE]{};
    ta_encode_pubkey_file(pk, pub_wire);
    ta_encode_seckey_file(pk, sk, sec_wire);

    // Secret first (atomic O_EXCL unless --force), then public; never leave a lone public key.
    bool sec_ok = write_secret_file_0600(sec_path, sec_wire, sizeof(sec_wire), force);
    bool pub_ok = sec_ok && write_file_bytes(pub_path, pub_wire, sizeof(pub_wire));
    sodium_memzero(sk, sizeof(sk));
    sodium_memzero(sec_wire, sizeof(sec_wire));
    if (!sec_ok || !pub_ok) {
        if (sec_ok) ::unlink(sec_path.c_str());
        std::cerr << "error: failed to write key files\n";
        return 1;
    }

    uint8_t key_id[TA_HASH_SIZE]{};
    ta_ed25519_key_id(pk, key_id);
    std::cout << "OK keygen key_id=" << hex_str(key_id, TA_HASH_SIZE)
              << " pubkey=" << hex_str(pk, TA_PUBKEY_SIZE) << "\n";
    return 0;
}

int sign_tadyn_bytes(const std::vector<uint8_t> &in_bytes,
                     const uint8_t pk[TA_PUBKEY_SIZE],
                     const uint8_t sk[TA_SECKEY_SIZE],
                     uint8_t role,
                     std::vector<uint8_t> &out_bytes,
                     uint8_t out_payload_hash[TA_HASH_SIZE]) {
    ta_elf_verify_result_t vres{};
    ta_status_t st = ta_verify_tadyn_bytes(in_bytes.data(), in_bytes.size(), nullptr, &vres);
    if (st != TA_OK) {
        std::cerr << "error: cannot sign invalid .tadyn: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::memcpy(out_payload_hash, vres.payload_hash, TA_HASH_SIZE);

    std::vector<ta_sig_entry_t> entries;
    if (vres.has_sig) {
        entries.assign(vres.sig.entries, vres.sig.entries + vres.sig.header.sig_count);
    }

    ta_sig_entry_t entry{};
    entry.alg = TA_SIG_ALG_ED25519;
    entry.role = role;
    ta_ed25519_key_id(pk, entry.key_id);
    entry.timestamp_unix = static_cast<uint64_t>(std::time(nullptr));
    st = ta_ed25519_sign_artifact(vres.payload_hash, pk, sk, role, entry.signature);
    ta_elf_verify_result_free(&vres);
    if (st != TA_OK) {
        std::cerr << "error: signing failed: " << ta_status_str(st) << "\n";
        return 1;
    }
    entries.push_back(entry);

    ta_buf_t sig_buf{};
    st = ta_build_sig_section(out_payload_hash, entries.data(),
                              static_cast<uint16_t>(entries.size()), &sig_buf);
    if (st != TA_OK) {
        std::cerr << "error: build .ta.sig failed: " << ta_status_str(st) << "\n";
        return 1;
    }

    ta_tools::ElfAddedSection s;
    s.name = TA_SEC_SIG;
    s.sh_type = 1; /* SHT_PROGBITS */
    s.sh_flags = 0; /* non-alloc */
    s.data.assign(sig_buf.data, sig_buf.data + sig_buf.len);
    ta_buf_free(&sig_buf);

    std::string err;
    if (!ta_tools::elf_upsert_sections(in_bytes, {s}, out_bytes, err)) {
        std::cerr << "error: failed to embed .ta.sig: " << err << "\n";
        return 1;
    }
    return 0;
}

int cmd_sign(int argc, char **argv) {
    std::string in_path, out_path, sec_path;
    uint8_t role = TA_SIG_ROLE_PUBLISHER;
    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--in" && i + 1 < argc) in_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--role" && i + 1 < argc) {
            std::string_view r = argv[++i];
            if (r == "publisher") role = TA_SIG_ROLE_PUBLISHER;
            else if (r == "builder") role = TA_SIG_ROLE_BUILDER_ATTESTATION;
            else { std::cerr << "error: invalid --role\n"; return 1; }
        } else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }
    if (in_path.empty() || out_path.empty() || sec_path.empty()) {
        std::cerr << "error: sign requires --in, --out, and --sec\n";
        return 1;
    }

    std::vector<uint8_t> in_bytes, sec_bytes;
    if (!read_file_bytes(in_path, in_bytes) || !read_file_bytes(sec_path, sec_bytes)) {
        std::cerr << "error: failed to read input or key file\n";
        return 1;
    }

    uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
    ta_status_t st = ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), pk, sk);
    if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
    if (st != TA_OK) {
        sodium_memzero(sk, sizeof(sk));
        std::cerr << "error: invalid .tasec file: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::vector<uint8_t> out_bytes;
    uint8_t phash[TA_HASH_SIZE]{};
    int sres = sign_tadyn_bytes(in_bytes, pk, sk, role, out_bytes, phash);
    sodium_memzero(sk, sizeof(sk));
    if (sres != 0) {
        return 1;
    }
    if (!write_file_bytes(out_path, out_bytes.data(), out_bytes.size())) {
        std::cerr << "error: failed to write output .tadyn\n";
        return 1;
    }

    std::cout << "OK sign payload_hash=" << hex_str(phash, TA_HASH_SIZE) << "\n";
    return 0;
}

struct ParsedImportArg {
    std::string alias;
    std::string block;
    uint8_t     api_hash[TA_HASH_SIZE]{};
    uint32_t    fn_idx = 0;
    std::string fn_name;
    uint32_t    slot_idx = 0;
};

struct ParsedErrorSlotArg {
    uint8_t     kind = 0;
    uint32_t    owner_idx = 0;
    std::string path;
    uint32_t    slot_idx = 0;
};

int cmd_pack(int argc, char **argv) {
    std::string in_path, out_path, lib_id, ext_exp_path, sec_path;
    std::string version_tag = "0.1.0";
    std::string target_triplet = TA_TRIPLET_LINUX_X86_64_V1;
    std::string export_name = "v1";
    std::string abi_profile = TA_ABI_PROFILE_STD;
    std::string target_cc = TA_CC_SYSV_AMD64;
    std::string cpu_features;
    std::string init_sym, fini_sym;
    uint8_t role = TA_SIG_ROLE_PUBLISHER;
    bool embed_export = false;
    std::vector<std::string> fn_names;
    std::vector<std::string> pub_errors;
    std::vector<ParsedImportArg> import_args;
    std::vector<ParsedErrorSlotArg> err_slot_args;

    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--in" && i + 1 < argc) in_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--id" && i + 1 < argc) lib_id = argv[++i];
        else if (arg == "--version" && i + 1 < argc) version_tag = argv[++i];
        else if (arg == "--target" && i + 1 < argc) target_triplet = argv[++i];
        else if (arg == "--export-name" && i + 1 < argc) export_name = argv[++i];
        else if (arg == "--abi" && i + 1 < argc) abi_profile = argv[++i];
        else if (arg == "--cc" && i + 1 < argc) target_cc = argv[++i];
        else if (arg == "--cpu-features" && i + 1 < argc) cpu_features = argv[++i];
        else if (arg == "--embed-export") embed_export = true;
        else if (arg == "--external-export" && i + 1 < argc) ext_exp_path = argv[++i];
        else if (arg == "--fn" && i + 1 < argc) fn_names.emplace_back(argv[++i]);
        else if (arg == "--pub-error" && i + 1 < argc) pub_errors.emplace_back(argv[++i]);
        else if (arg == "--init" && i + 1 < argc) init_sym = argv[++i];
        else if (arg == "--fini" && i + 1 < argc) fini_sym = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--role" && i + 1 < argc) {
            std::string_view r = argv[++i];
            if (r == "publisher") role = TA_SIG_ROLE_PUBLISHER;
            else if (r == "builder") role = TA_SIG_ROLE_BUILDER_ATTESTATION;
            else { std::cerr << "error: invalid --role\n"; return 1; }
        }
        else if (arg == "--import" && i + 1 < argc) {
            auto parts = split_char(argv[++i], ':');
            if (parts.size() != 6) {
                std::cerr << "error: --import format is alias:block:api_hash_hex:fn_idx:fn_name:slot_idx\n";
                return 1;
            }
            ParsedImportArg ia;
            ia.alias = parts[0];
            ia.block = parts[1];
            if (!ta_hex_decode(parts[2].c_str(), ia.api_hash, TA_HASH_SIZE)) {
                std::cerr << "error: invalid 64-hex api_hash in --import\n";
                return 1;
            }
            if (!parse_u32_strict(parts[3], ia.fn_idx) || !parse_u32_strict(parts[5], ia.slot_idx)) {
                std::cerr << "error: invalid fn_idx or slot_idx in --import\n";
                return 1;
            }
            ia.fn_name = parts[4];
            import_args.push_back(ia);
        }
        else if (arg == "--error-slot" && i + 1 < argc) {
            /* Format: own|imp|int:owner_idx:path:slot_idx (path may contain "::", so split carefully) */
            std::string spec = argv[++i];
            auto p1 = spec.find(':');
            auto p2 = (p1 != std::string::npos) ? spec.find(':', p1 + 1) : std::string::npos;
            auto p3 = spec.rfind(':');
            if (p1 == std::string::npos || p2 == std::string::npos || p3 <= p2) {
                std::cerr << "error: --error-slot format is own|imp|int:owner_idx:path:slot_idx\n";
                return 1;
            }
            ParsedErrorSlotArg ea;
            std::string kstr = spec.substr(0, p1);
            if (kstr == "own") ea.kind = TA_ERR_OWN_EXPORT;
            else if (kstr == "imp") ea.kind = TA_ERR_IMPORTED_API;
            else if (kstr == "int") ea.kind = TA_ERR_INTERNAL_FILE;
            else { std::cerr << "error: invalid error-slot kind\n"; return 1; }
            if (!parse_u32_strict(spec.substr(p1 + 1, p2 - p1 - 1), ea.owner_idx) ||
                !parse_u32_strict(spec.substr(p3 + 1), ea.slot_idx)) {
                std::cerr << "error: invalid owner_idx or slot_idx in --error-slot\n";
                return 1;
            }
            ea.path = spec.substr(p2 + 1, p3 - p2 - 1);
            err_slot_args.push_back(ea);
        }
        else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }

    if (in_path.empty() || out_path.empty() || lib_id.empty()) {
        std::cerr << "error: pack requires --in, --out, and --id\n";
        return 1;
    }

    std::vector<uint8_t> in_elf;
    if (!read_file_bytes(in_path, in_elf)) {
        std::cerr << "error: cannot read input ELF: " << in_path << "\n";
        return 1;
    }

    /* Sort function names canonically so fn_idx matches TAEX order */
    std::sort(fn_names.begin(), fn_names.end());

    std::vector<ta_fn_spec_t> fn_specs;
    std::vector<ta_fn_binding_t> fn_binds;
    for (uint32_t i = 0; i < fn_names.size(); ++i) {
        uint64_t rva = 0;
        if (!ta_tools::elf_find_symbol_rva(in_elf, fn_names[i], rva, /*globals_only=*/true)) {
            std::cerr << "error: exported symbol is not a unique global symbol of default visibility in ELF: "
                      << fn_names[i] << "\n";
            return 1;
        }
        ta_fn_spec_t fs{};
        fs.name = fn_names[i].c_str();
        fs.calling_conv = nullptr; /* inherit ExportHeader.target_cc */
        fs.flags = 0;
        fs.ret_type_id = TA_TYPE_UNIT;
        fn_specs.push_back(fs);

        ta_fn_binding_t fb{};
        fb.export_idx = 0;
        fb.fn_idx = i;
        fb.code_rva = rva;
        fb.unified_rva = 0;
        fn_binds.push_back(fb);
    }

    std::vector<const char *> err_ptrs;
    for (const auto &pe : pub_errors) err_ptrs.push_back(pe.c_str());

    ta_export_build_input_t ein{};
    ein.target_triplet = target_triplet.c_str();
    ein.abi_profile = abi_profile.c_str();
    ein.target_cc = target_cc.c_str();
    ein.fns = fn_specs.empty() ? nullptr : fn_specs.data();
    ein.fn_count = static_cast<uint32_t>(fn_specs.size());
    ein.pub_errors = err_ptrs.empty() ? nullptr : err_ptrs.data();
    ein.pub_error_count = static_cast<uint32_t>(err_ptrs.size());

    ta_buf_t taex_buf{};
    uint8_t api_hash[TA_HASH_SIZE]{};
    ta_status_t st = ta_build_export_block(&ein, &taex_buf, api_hash);
    if (st != TA_OK) {
        std::cerr << "error: failed to build TAEX: " << ta_status_str(st) << "\n";
        return 1;
    }

    if (!ext_exp_path.empty()) {
        if (!write_file_bytes(ext_exp_path, taex_buf.data, taex_buf.len)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: failed to write .taexp: " << ext_exp_path << "\n";
            return 1;
        }
    }

    /* Group imports by alias */
    struct ImpGroup {
        std::string alias;
        std::string block;
        uint8_t     api_hash[TA_HASH_SIZE]{};
        std::vector<ta_import_sym_spec_t> syms;
    };
    std::map<std::string, ImpGroup> imp_groups;
    uint32_t max_imp_slot = 0;
    for (const auto &ia : import_args) {
        auto &g = imp_groups[ia.alias];
        if (g.alias.empty()) {
            g.alias = ia.alias;
            g.block = ia.block;
            std::memcpy(g.api_hash, ia.api_hash, TA_HASH_SIZE);
        }
        ta_import_sym_spec_t ss{};
        ss.fn_idx = ia.fn_idx;
        ss.fn_name = ia.fn_name.c_str();
        ss.slot_idx = ia.slot_idx;
        g.syms.push_back(ss);
        if (ia.slot_idx + 1 > max_imp_slot) max_imp_slot = ia.slot_idx + 1;
    }

    std::vector<ta_import_lib_spec_t> imp_lib_specs;
    for (auto &[k, g] : imp_groups) {
        ta_import_lib_spec_t ls{};
        ls.alias = g.alias.c_str();
        ls.block = g.block.c_str();
        std::memcpy(ls.expected_api_hash, g.api_hash, TA_HASH_SIZE);
        ls.policy_kind = TA_POLICY_ANY_COMPATIBLE;
        ls.syms = g.syms.data();
        ls.sym_count = static_cast<uint32_t>(g.syms.size());
        imp_lib_specs.push_back(ls);
    }

    uint32_t max_err_slot = 0;
    std::vector<ta_error_key_spec_t> err_key_specs;
    for (const auto &ea : err_slot_args) {
        ta_error_key_spec_t ks{};
        ks.kind = ea.kind;
        ks.owner_idx = ea.owner_idx;
        ks.path = ea.path.c_str();
        ks.slot_idx = ea.slot_idx;
        err_key_specs.push_back(ks);
        if (ea.slot_idx + 1 > max_err_slot) max_err_slot = ea.slot_idx + 1;
    }

    uint16_t man_flags = 0;
    uint64_t init_rva = 0, fini_rva = 0;
    if (!init_sym.empty()) {
        if (!ta_tools::elf_find_symbol_rva(in_elf, init_sym, init_rva)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: init symbol not found: " << init_sym << "\n";
            return 1;
        }
        man_flags |= TA_MANIFEST_FLAG_HAS_INIT;
    }
    if (!fini_sym.empty()) {
        if (!ta_tools::elf_find_symbol_rva(in_elf, fini_sym, fini_rva)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: fini symbol not found: " << fini_sym << "\n";
            return 1;
        }
        man_flags |= TA_MANIFEST_FLAG_HAS_FINI;
    }

    std::string exp_sec_name = std::string(TA_SEC_EXPORT_PFX) + export_name;
    ta_manifest_export_spec_t mexp{};
    mexp.name = export_name.c_str();
    mexp.section_name = embed_export ? exp_sec_name.c_str() : nullptr;
    mexp.abi_profile = abi_profile.c_str();
    mexp.is_embedded = embed_export ? 1 : 0;
    mexp.has_compile_layer = 0;
    std::memcpy(mexp.exec_api_hash, api_hash, TA_HASH_SIZE);

    ta_manifest_build_input_t min{};
    min.flags = man_flags;
    min.target_triplet = target_triplet.c_str();
    min.cpu_features = cpu_features.empty() ? nullptr : cpu_features.c_str();
    min.library_id = lib_id.c_str();
    min.version_tag = version_tag.c_str();
    min.init_rva = init_rva;
    min.fini_rva = fini_rva;
    min.exports = &mexp;
    min.export_count = 1;
    min.import_lib_count = static_cast<uint32_t>(imp_lib_specs.size());
    min.import_slot_count = max_imp_slot;
    min.error_slot_count = max_err_slot;

    ta_buf_t man_buf{}, bind_buf{}, imp_buf{}, err_buf{};
    st = ta_build_manifest(&min, &man_buf);
    if (st == TA_OK) {
        st = ta_build_bindings(fn_binds.empty() ? nullptr : fn_binds.data(),
                               static_cast<uint32_t>(fn_binds.size()),
                               nullptr, 0, &bind_buf);
    }
    if (st == TA_OK && !imp_lib_specs.empty()) {
        st = ta_build_imports(imp_lib_specs.data(),
                              static_cast<uint32_t>(imp_lib_specs.size()), &imp_buf);
    }
    if (st == TA_OK && !err_key_specs.empty()) {
        st = ta_build_errors(err_key_specs.data(),
                             static_cast<uint32_t>(err_key_specs.size()), &err_buf);
    }
    if (st != TA_OK) {
        ta_buf_free(&taex_buf);
        ta_buf_free(&man_buf);
        ta_buf_free(&bind_buf);
        ta_buf_free(&imp_buf);
        ta_buf_free(&err_buf);
        std::cerr << "error: failed to build .ta.* sections: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::vector<ta_tools::ElfAddedSection> added;
    added.push_back({TA_SEC_MANIFEST, 1, 0, {man_buf.data, man_buf.data + man_buf.len}});
    added.push_back({TA_SEC_BINDINGS, 1, 0, {bind_buf.data, bind_buf.data + bind_buf.len}});
    if (embed_export) {
        added.push_back({exp_sec_name, 1, 0, {taex_buf.data, taex_buf.data + taex_buf.len}});
    }
    if (imp_buf.len > 0) {
        added.push_back({TA_SEC_IMPORTS, 1, 0, {imp_buf.data, imp_buf.data + imp_buf.len}});
    }
    if (err_buf.len > 0) {
        added.push_back({TA_SEC_ERRORS, 1, 0, {err_buf.data, err_buf.data + err_buf.len}});
    }

    ta_buf_free(&taex_buf);
    ta_buf_free(&man_buf);
    ta_buf_free(&bind_buf);
    ta_buf_free(&imp_buf);
    ta_buf_free(&err_buf);

    std::vector<uint8_t> packed;
    std::string elf_err;
    if (!ta_tools::elf_upsert_sections(in_elf, added, packed, elf_err)) {
        std::cerr << "error: pack failed: " << elf_err << "\n";
        return 1;
    }

    uint8_t payload_hash[TA_HASH_SIZE]{};
    if (!sec_path.empty()) {
        std::vector<uint8_t> sec_bytes;
        if (!read_file_bytes(sec_path, sec_bytes)) {
            std::cerr << "error: cannot read secret key: " << sec_path << "\n";
            return 1;
        }
        uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
        st = ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), pk, sk);
        if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
        if (st != TA_OK) {
            sodium_memzero(sk, sizeof(sk));
            std::cerr << "error: invalid .tasec file: " << ta_status_str(st) << "\n";
            return 1;
        }
        std::vector<uint8_t> signed_bytes;
        int sres = sign_tadyn_bytes(packed, pk, sk, role, signed_bytes, payload_hash);
        sodium_memzero(sk, sizeof(sk));
        if (sres != 0) {
            return 1;
        }
        packed = std::move(signed_bytes);
    } else {
        ta_elf_verify_result_t vres{};
        st = ta_verify_tadyn_bytes(packed.data(), packed.size(), nullptr, &vres);
        if (st != TA_OK) {
            std::cerr << "error: packed artifact failed self-verification: " << ta_status_str(st) << "\n";
            return 1;
        }
        std::memcpy(payload_hash, vres.payload_hash, TA_HASH_SIZE);
        ta_elf_verify_result_free(&vres);
    }

    if (!write_file_bytes(out_path, packed.data(), packed.size())) {
        std::cerr << "error: cannot write output .tadyn: " << out_path << "\n";
        return 1;
    }

    std::cout << "OK pack api_hash=" << hex_str(api_hash, TA_HASH_SIZE)
              << " payload_hash=" << hex_str(payload_hash, TA_HASH_SIZE)
              << (sec_path.empty() ? " unsigned\n" : " signed\n");
    return 0;
}

int cmd_inspect_taexp(const std::vector<uint8_t> &bytes) {
    ta_export_view_t view{};
    ta_status_t st = ta_parse_export_block(bytes.data(), bytes.size(), &view);
    if (st != TA_OK) {
        std::cerr << "error: invalid TAEX export block: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::cout << "Artifact:     TAEX export block (v" << view.header.format_version << ")\n";
    std::cout << "Target:       " << view.header.target_triplet << " (" << view.header.target_cc << ")\n";
    std::cout << "ABI profile:  abi(" << view.header.abi_profile << ")\n";
    std::cout << "API SHA-256:  " << hex_str(view.exec_api_hash, TA_HASH_SIZE) << "\n";
    std::cout << "Counts:       deps=" << view.header.dep_api_count
              << " types=" << view.header.type_count
              << " ifaces=" << view.header.iface_count
              << " fns=" << view.header.fn_count
              << " pub_errors=" << view.header.pub_error_count
              << " consts=" << view.header.const_count
              << " values=" << view.header.value_count << "\n";

    // A ConstDef as source-like text: 42, -1.5, "out", {x := 1, 2}
    auto const_text = [&](auto &self, uint32_t idx) -> std::string {
        const ta_export_const_info_t &k = view.consts[idx];
        if (k.kind == TA_CONST_INT) {
            const bool sgn = k.type_id == TA_TYPE_I8 || k.type_id == TA_TYPE_I16 || k.type_id == TA_TYPE_I32 ||
                             k.type_id == TA_TYPE_I64 || k.type_id == TA_TYPE_ISIZE;
            return sgn ? std::to_string(static_cast<int64_t>(k.bits)) : std::to_string(k.bits);
        }
        if (k.kind == TA_CONST_FLOAT) {
            double d = 0.0;
            std::memcpy(&d, &k.bits, sizeof(d));
            std::ostringstream os;
            os << d;
            return os.str();
        }
        if (k.kind == TA_CONST_BYTES) {
            std::string out = "\"";
            for (uint32_t b = 0; b < k.len; ++b) {
                unsigned char ch = k.bytes[b];
                if (ch == '"' || ch == '\\') { out += '\\'; out += static_cast<char>(ch); }
                else if (ch >= 0x20 && ch < 0x7f) out += static_cast<char>(ch);
                else { char hx[8]; std::snprintf(hx, sizeof hx, "\\x%02x", ch); out += hx; }
            }
            return out + "\"";
        }
        std::string out = "{";
        for (uint32_t e = 0; e < k.elem_count; ++e) {
            if (e) out += ", ";
            if (k.elems[e].name_str) out += std::string(pool_sv(view.strings, k.elems[e].name_str)) + " := ";
            out += self(self, k.elems[e].const_ref - 1u);
        }
        return out + "}";
    };
    for (uint32_t i = 0; i < view.header.type_count; ++i) {
        const ta_export_type_info_t &t = view.types[i];
        if (t.kind == TA_TYPE_KIND_ENUM) {
            std::cout << "Enum " << pool_sv(view.strings, t.name_str)
                      << ((t.enum_flags & TA_ENUM_FLAG_FLAGS) ? " (flags)" : "")
                      << " : tid=" << t.elem_type_id << "\n";
            for (uint32_t k = 0; k < t.variant_count; ++k) {
                std::cout << "  " << pool_sv(view.strings, t.variants[k].name_str) << " = "
                          << static_cast<int64_t>(t.variants[k].value)
                          << (t.variants[k].is_composite ? " (composite)" : "") << "\n";
            }
        } else if (t.kind == TA_TYPE_KIND_CLASS) {
            std::cout << "Class " << pool_sv(view.strings, t.name_str) << " (size=" << t.size << ")";
            for (uint32_t k = 0; k < t.impl_iface_count; ++k) {
                std::cout << (k ? ", " : " : ") << pool_sv(view.strings, view.ifaces[t.impl_ifaces[k]].name_str);
            }
            std::cout << "\n";
            for (uint32_t k = 0; k < t.field_count; ++k) {
                const auto &f = t.fields[k];
                std::cout << "  " << pool_sv(view.strings, f.name_str) << " : tid=" << f.type_id << " @" << f.offset;
                if (f.default_const) std::cout << " = " << const_text(const_text, f.default_const - 1u);
                std::cout << "\n";
            }
        }
    }

    if (view.header.fn_count > 0) {
        std::cout << "Functions:\n";
        for (uint32_t i = 0; i < view.header.fn_count; ++i) {
            std::cout << "  [" << i << "] " << pool_sv(view.strings, view.fns[i].name_str)
                      << " (params=" << view.fns[i].param_count
                      << ", ret_tid=" << view.fns[i].ret_type_id << ")"
                      << ((view.fns[i].flags & TA_FN_FLAG_METHOD) ? " method" : "") << "\n";
        }
    }
    if (view.header.pub_error_count > 0) {
        std::cout << "Public errors:\n";
        for (uint32_t i = 0; i < view.header.pub_error_count; ++i) {
            std::cout << "  [" << i << "] " << pool_sv(view.strings, view.pub_error_strs[i]) << "\n";
        }
    }
    if (view.header.value_count > 0) {
        std::cout << "Constants:\n";
        for (uint32_t i = 0; i < view.header.value_count; ++i) {
            const auto &v = view.values[i];
            std::cout << "  " << pool_sv(view.strings, v.name_str) << " : tid=" << view.consts[v.const_ref - 1u].type_id
                      << " = " << const_text(const_text, v.const_ref - 1u) << "\n";
        }
    }

    ta_export_view_free(&view);
    return 0;
}

int inspect_imports(const std::vector<uint8_t> &bytes, uint32_t expected) {
    const auto data = ta_tools::elf_section_data(bytes, TA_SEC_IMPORTS);
    ta_imports_view_t imports{};
    const auto st = ta_parse_imports(data.data(), data.size(), &imports);
    if (st != TA_OK || (expected && imports.header.lib_count != expected)) {
        std::cerr << "error: invalid .ta.imports or inconsistent import count\n";
        ta_imports_view_free(&imports);
        return 1;
    }
    std::cout << "Imports (" << imports.header.lib_count << "):\n";
    for (uint32_t i = 0; i < imports.header.lib_count; ++i) {
        const auto &lib = imports.libs[i];
        std::cout << "  - " << pool_sv(imports.strings, lib.alias_str) << "::"
                  << pool_sv(imports.strings, lib.block_str)
                  << " api=" << hex_str(lib.expected_api_hash, TA_HASH_SIZE);
        if (lib.policy_kind == TA_POLICY_PUBLISHER_ONLY) {
            std::cout << " publisher";
            if (lib.required_lib_id) std::cout << " id=" << pool_sv(imports.strings, lib.required_lib_id);
        } else if (lib.policy_kind == TA_POLICY_EXACT_PAYLOAD_HASH) {
            for (uint32_t j = 0; j < lib.exact_hash_cnt; ++j) {
                const auto off = (size_t(lib.exact_hash_off) + j) * TA_HASH_SIZE;
                std::cout << " exact=" << hex_str(imports.exact_hashes + off, TA_HASH_SIZE);
            }
        } else {
            std::cout << " any-compatible";
        }
        std::cout << '\n';
        for (uint32_t j = 0; j < lib.sym_cnt; ++j) {
            const auto &sym = imports.syms[lib.sym_off + j];
            std::cout << "    [" << sym.fn_idx << "] " << pool_sv(imports.strings, sym.fn_name_str)
                      << " slot=" << sym.slot_idx << '\n';
        }
    }
    ta_imports_view_free(&imports);
    return 0;
}

int cmd_inspect_tadyn(const std::vector<uint8_t> &bytes) {
    ta_elf_verify_result_t res{};
    ta_status_t st = ta_verify_tadyn_bytes(bytes.data(), bytes.size(), nullptr, &res);
    if (st != TA_OK) {
        std::cerr << "error: invalid .tadyn (TAELF) artifact: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::cout << "Artifact:     TAELF .tadyn (manifest v" << res.manifest.header.format_version << ")\n";
    std::cout << "Library ID:   " << pool_sv(res.manifest.strings, res.manifest.header.library_id_str) << "\n";
    std::cout << "Version tag:  " << pool_sv(res.manifest.strings, res.manifest.header.version_tag_str) << "\n";
    std::cout << "Target:       " << res.manifest.header.target_triplet << "\n";
    if (res.manifest.header.cpu_features_str != 0) {
        std::cout << "CPU features: " << pool_sv(res.manifest.strings, res.manifest.header.cpu_features_str) << "\n";
    }
    std::cout << "Payload hash: " << hex_str(res.payload_hash, TA_HASH_SIZE) << "\n";
    std::cout << "ELF layout:   PT_LOAD=" << res.pt_load_count
              << " .ta.* sections=" << res.ta_section_count
              << " import_slots=" << res.manifest.header.import_slot_count
              << " error_slots=" << res.manifest.header.error_slot_count << "\n";

    std::cout << "Exports (" << res.manifest.header.export_count << "):\n";
    for (uint32_t i = 0; i < res.manifest.header.export_count; ++i) {
        const auto &e = res.manifest.exports[i];
        std::cout << "  - " << pool_sv(res.manifest.strings, e.name_str)
                  << " abi(" << e.abi_profile << ")"
                  << (e.is_embedded ? " [embedded]" : " [external]")
                  << " api=" << hex_str(e.exec_api_hash, TA_HASH_SIZE) << "\n";
    }

    if (res.manifest.header.import_lib_count && inspect_imports(bytes, res.manifest.header.import_lib_count)) {
        ta_elf_verify_result_free(&res);
        return 1;
    }

    if (res.has_sig) {
        std::cout << "Signatures (" << res.sig.header.sig_count << "):\n";
        for (uint16_t i = 0; i < res.sig.header.sig_count; ++i) {
            const auto &s = res.sig.entries[i];
            std::cout << "  - role=" << sig_role_name(s.role)
                      << " key_id=" << hex_str(s.key_id, TA_HASH_SIZE)
                      << " ts=" << s.timestamp_unix << "\n";
        }
    } else {
        std::cout << "Signatures:   none (unsigned)\n";
    }

    ta_elf_verify_result_free(&res);
    return 0;
}

int cmd_inspect_obj(const std::vector<uint8_t> &bytes) {
    ta_obj_verify_result_t res{};
    ta_status_t st = ta_verify_obj_bytes(bytes.data(), bytes.size(), nullptr, &res);
    if (st != TA_OK) {
        std::cerr << "error: invalid .taobj/.talib artifact: " << ta_status_str(st) << "\n";
        return 1;
    }
    const char *kname = (res.meta.header.kind == TA_OBJ_KIND_TALIB) ? ".talib (static library)" : ".taobj (object)";
    std::cout << "Artifact:     TAELF " << kname << "\n";
    std::cout << "ID / Module:  " << pool_sv(res.meta.strings, res.meta.header.module_or_lib_str) << "\n";
    std::cout << "Target:       " << res.meta.header.target_triplet << "\n";
    std::cout << "Compiler ID:  " << res.meta.header.compiler_id << "\n";
    std::cout << "Payload hash: " << hex_str(res.payload_hash, TA_HASH_SIZE) << "\n";
    std::cout << "Counts:       exports=" << res.meta.header.export_frag_count
              << " imports=" << res.meta.header.import_req_count
              << " link_ids=" << res.meta.header.link_id_req_count
              << " deps=" << res.meta.header.dep_lib_count << "\n";
    if (res.meta.header.import_req_count) std::cout << "Imports:\n";
    for (uint32_t i = 0; i < res.meta.header.import_req_count; ++i) {
        const auto &r = res.meta.import_reqs[i];
        std::cout << "  " << pool_sv(res.meta.strings, r.alias_str) << "::" << pool_sv(res.meta.strings, r.block_str)
                  << " " << pool_sv(res.meta.strings, r.fn_name_str) << " fn=" << r.fn_idx
                  << " api=" << hex_str(r.expected_api_hash, TA_HASH_SIZE) << "\n";
    }
    ta_obj_verify_result_free(&res);
    return 0;
}

int cmd_inspect_trust(const std::vector<uint8_t> &bytes) {
    ta_trust_doc_view_t doc{};
    ta_status_t st = ta_parse_trust_doc(bytes.data(), bytes.size(), &doc);
    if (st != TA_OK) {
        std::cerr << "error: invalid .tatrust document: " << ta_status_str(st) << "\n";
        return 1;
    }
    std::cout << "Artifact:     .tatrust document (v" << doc.header.format_version << ")\n";
    std::cout << "Issuer key:   " << hex_str(doc.header.issuer_key_id, TA_HASH_SIZE) << "\n";
    std::cout << "Seq / Dates:  seq=" << doc.header.seq_no
              << " issued=" << doc.header.issued_unix
              << " expires=" << doc.header.expires_unix << "\n";
    std::cout << "Grants (" << doc.header.grant_count << "):\n";
    for (uint32_t i = 0; i < doc.header.grant_count; ++i) {
        const auto &g = doc.grants[i];
        uint8_t kid[TA_HASH_SIZE]{};
        ta_ed25519_key_id(g.subject_pubkey, kid);
        std::cout << "  - key_id=" << hex_str(kid, TA_HASH_SIZE)
                  << " scope=" << (g.scope_kind == TA_TRUST_SCOPE_EXACT ? "exact:" : "prefix:")
                  << pool_sv(doc.strings, g.scope_str)
                  << " roles=0x" << std::hex << static_cast<unsigned>(g.allowed_roles) << std::dec << "\n";
    }
    std::cout << "Revocations (" << doc.header.revoke_count << "):\n";
    for (uint32_t i = 0; i < doc.header.revoke_count; ++i) {
        const auto &r = doc.revokes[i];
        std::cout << "  - " << (r.target_kind == TA_TRUST_REVOKE_KEY_ID ? "key_id=" : "payload=")
                  << hex_str(r.target_hash, TA_HASH_SIZE) << "\n";
    }
    ta_trust_doc_view_free(&doc);
    return 0;
}

int cmd_inspect_pkg(const std::vector<uint8_t> &bytes) {
    ta_pkg_verify_result_t res{};
    ta_status_t st = ta_pkg_verify_bytes(bytes.data(), bytes.size(), nullptr, &res);
    if (st != TA_OK) {
        std::cerr << "error: invalid .tapkg package: " << ta_status_str(st) << "\n";
        return 1;
    }
    std::cout << "Artifact:     .tapkg development package (v" << res.manifest.header.format_version << ")\n";
    std::cout << "Package ref:  " << pool_sv(res.manifest.strings, res.manifest.header.family_str)
              << "/" << pool_sv(res.manifest.strings, res.manifest.header.name_str)
              << ":" << pool_sv(res.manifest.strings, res.manifest.header.version_tag_str) << "\n";
    std::cout << "Revision:     " << hex_str(res.revision_hash, TA_HASH_SIZE) << "\n";
    std::cout << "Files (" << res.manifest.header.file_count << "):\n";
    for (uint32_t i = 0; i < res.manifest.header.file_count; ++i) {
        const auto &fe = res.manifest.files[i];
        std::cout << "  - [" << pkg_role_name(fe.role) << "] "
                  << pool_sv(res.manifest.strings, fe.path_str)
                  << " (" << fe.size << " bytes)\n";
    }
    if (res.has_sig) {
        std::cout << "Signatures (" << res.sig.header.sig_count << "):\n";
        for (uint16_t i = 0; i < res.sig.header.sig_count; ++i) {
            std::cout << "  - role=" << sig_role_name(res.sig.entries[i].role)
                      << " key_id=" << hex_str(res.sig.entries[i].key_id, TA_HASH_SIZE) << "\n";
        }
    } else {
        std::cout << "Signatures:   none (unsigned)\n";
    }
    ta_pkg_verify_result_free(&res);
    return 0;
}

int cmd_trust_grant(int argc, char **argv) {
    std::string issuer_sec_path, out_path;
    uint64_t seq_no = 1;
    uint64_t expires_unix = 0;
    struct GrantArg {
        uint8_t pk[TA_PUBKEY_SIZE]{};
        uint8_t roles = 0;
        uint8_t scope_kind = TA_TRUST_SCOPE_PREFIX;
        std::string scope;
    };
    struct RevokeArg {
        uint8_t kind = 0;
        uint8_t hash[TA_HASH_SIZE]{};
    };
    std::vector<GrantArg> grants;
    std::vector<RevokeArg> revokes;

    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--issuer-sec" && i + 1 < argc) issuer_sec_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--seq" && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], seq_no)) {
                std::cerr << "error: invalid --seq number\n";
                return 1;
            }
        }
        else if (arg == "--expires" && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], expires_unix)) {
                std::cerr << "error: invalid --expires timestamp\n";
                return 1;
            }
        }
        else if (arg == "--grant" && i + 1 < argc) {
            /* Format: pub.takey:exact|prefix:scope:roles_csv */
            std::string spec = argv[++i];
            auto p1 = spec.find(':');
            auto p2 = (p1 != std::string::npos) ? spec.find(':', p1 + 1) : std::string::npos;
            auto p3 = spec.rfind(':');
            if (p1 == std::string::npos || p2 == std::string::npos || p3 <= p2) {
                std::cerr << "error: --grant format is <pub.takey>:<exact|prefix>:<scope>:<roles_csv>\n";
                return 1;
            }
            std::string pub_path = spec.substr(0, p1);
            std::string kind_s = spec.substr(p1 + 1, p2 - p1 - 1);
            std::string scope_s = spec.substr(p2 + 1, p3 - p2 - 1);
            std::string roles_s = spec.substr(p3 + 1);

            std::vector<uint8_t> kbytes;
            if (!read_file_bytes(pub_path, kbytes)) {
                std::cerr << "error: cannot read subject .takey: " << pub_path << "\n";
                return 1;
            }
            GrantArg ga;
            if (ta_decode_pubkey_file(kbytes.data(), kbytes.size(), ga.pk) != TA_OK) {
                std::cerr << "error: invalid subject .takey: " << pub_path << "\n";
                return 1;
            }
            if (kind_s == "exact") ga.scope_kind = TA_TRUST_SCOPE_EXACT;
            else if (kind_s == "prefix") ga.scope_kind = TA_TRUST_SCOPE_PREFIX;
            else { std::cerr << "error: grant scope kind must be exact or prefix\n"; return 1; }
            ga.scope = scope_s;
            for (const auto &r : split_char(roles_s, ',')) {
                if (r == "publisher") ga.roles |= TA_TRUST_ROLE_PUBLISHER;
                else if (r == "builder") ga.roles |= TA_TRUST_ROLE_BUILDER_ATTESTATION;
                else if (r == "delegator") ga.roles |= TA_TRUST_ROLE_DELEGATOR;
                else { std::cerr << "error: unknown role in --grant: " << r << "\n"; return 1; }
            }
            grants.push_back(ga);
        }
        else if ((arg == "--revoke-key" || arg == "--revoke-payload") && i + 1 < argc) {
            RevokeArg ra;
            ra.kind = (arg == "--revoke-key") ? TA_TRUST_REVOKE_KEY_ID : TA_TRUST_REVOKE_PAYLOAD_HASH;
            if (!ta_hex_decode(argv[++i], ra.hash, TA_HASH_SIZE)) {
                std::cerr << "error: revocation hash must be 64 hex chars\n";
                return 1;
            }
            revokes.push_back(ra);
        }
        else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }

    if (issuer_sec_path.empty() || out_path.empty()) {
        std::cerr << "error: trust-grant requires --issuer-sec and --out\n";
        return 1;
    }

    std::vector<uint8_t> sec_bytes;
    if (!read_file_bytes(issuer_sec_path, sec_bytes)) {
        std::cerr << "error: cannot read issuer .tasec\n";
        return 1;
    }
    ta_trust_build_input_t in{};
    if (ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), in.issuer_pk, in.issuer_sk) != TA_OK) {
        if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
        sodium_memzero(in.issuer_sk, sizeof(in.issuer_sk));
        std::cerr << "error: invalid issuer .tasec\n";
        return 1;
    }
    if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
    in.seq_no = seq_no;
    in.issued_unix = static_cast<uint64_t>(std::time(nullptr));
    in.expires_unix = expires_unix;

    std::vector<ta_trust_grant_spec_t> gspecs;
    for (const auto &g : grants) {
        ta_trust_grant_spec_t s{};
        std::memcpy(s.subject_pubkey, g.pk, TA_PUBKEY_SIZE);
        s.allowed_roles = g.roles;
        s.scope_kind = g.scope_kind;
        s.scope = g.scope.c_str();
        gspecs.push_back(s);
    }
    std::vector<ta_trust_revoke_spec_t> rspecs;
    for (const auto &r : revokes) {
        ta_trust_revoke_spec_t s{};
        s.target_kind = r.kind;
        std::memcpy(s.target_hash, r.hash, TA_HASH_SIZE);
        rspecs.push_back(s);
    }
    in.grants = gspecs.empty() ? nullptr : gspecs.data();
    in.grant_count = static_cast<uint32_t>(gspecs.size());
    in.revokes = rspecs.empty() ? nullptr : rspecs.data();
    in.revoke_count = static_cast<uint32_t>(rspecs.size());

    ta_buf_t doc_buf{};
    ta_status_t st = ta_build_trust_doc(&in, &doc_buf);
    sodium_memzero(in.issuer_sk, sizeof(in.issuer_sk));
    if (st != TA_OK) {
        std::cerr << "error: failed to build .tatrust: " << ta_status_str(st) << "\n";
        return 1;
    }
    bool ok = write_file_bytes(out_path, doc_buf.data, doc_buf.len);
    ta_buf_free(&doc_buf);
    if (!ok) {
        std::cerr << "error: failed to write .tatrust\n";
        return 1;
    }
    std::cout << "OK trust-grant grants=" << gspecs.size() << " revokes=" << rspecs.size() << "\n";
    return 0;
}

int cmd_pkg_pack(int argc, char **argv) {
    namespace fs = std::filesystem;
    std::string family, name, version_tag, dir_path, out_path, sec_path;
    uint8_t role = TA_SIG_ROLE_PUBLISHER;

    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--family" && i + 1 < argc) family = argv[++i];
        else if (arg == "--name" && i + 1 < argc) name = argv[++i];
        else if (arg == "--version" && i + 1 < argc) version_tag = argv[++i];
        else if (arg == "--dir" && i + 1 < argc) dir_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--role" && i + 1 < argc) {
            std::string_view r = argv[++i];
            if (r == "publisher") role = TA_SIG_ROLE_PUBLISHER;
            else if (r == "builder") role = TA_SIG_ROLE_BUILDER_ATTESTATION;
            else { std::cerr << "error: invalid --role\n"; return 1; }
        } else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }
    if (family.empty() || name.empty() || version_tag.empty() || dir_path.empty() || out_path.empty()) {
        std::cerr << "error: pkg-pack requires --family, --name, --version, --dir, --out\n";
        return 1;
    }

    struct LoadedFile {
        std::string rel_path;
        std::vector<uint8_t> data;
    };
    std::vector<LoadedFile> loaded;
    fs::path root(dir_path);
    if (!fs::exists(root) || !fs::is_directory(root)) {
        std::cerr << "error: staging directory does not exist: " << dir_path << "\n";
        return 1;
    }
    for (const auto &ent : fs::recursive_directory_iterator(root, fs::directory_options::none)) {
        auto sstat = ent.symlink_status();
        if (fs::is_symlink(sstat)) {
            std::cerr << "error: symlink forbidden in .tapkg: " << ent.path() << "\n";
            return 1;
        }
        if (fs::is_directory(sstat)) continue;
        if (!fs::is_regular_file(sstat)) {
            std::cerr << "error: non-regular file forbidden in .tapkg: " << ent.path() << "\n";
            return 1;
        }
        std::string rel = fs::relative(ent.path(), root).generic_string();
        // Hidden files and directories (.env, .git/, editor state) are never package content.
        bool hidden = false;
        for (const auto &seg : fs::path(rel)) {
            const std::string sg = seg.string();
            if (!sg.empty() && sg[0] == '.') { hidden = true; break; }
        }
        if (hidden) {
            std::cerr << "error: hidden file forbidden in .tapkg: " << rel << "\n";
            return 1;
        }
        if (ta_pkg_classify_path(rel.c_str()) == 0) {
            std::cerr << "error: file not allowed in .tapkg (outside cfg/ src/ exp/ doc/ lib/ bin/ dbg/ key/,"
                         " a secret key, or a non-.takey/.tatrust file in key/): " << rel << "\n";
            return 1;
        }
        std::vector<uint8_t> data;
        if (!read_file_bytes(ent.path().string(), data)) {
            std::cerr << "error: failed to read file: " << ent.path() << "\n";
            return 1;
        }
        {
            // Catch a renamed secret key by content, not only by name.
            uint8_t probe_pk[TA_PUBKEY_SIZE]{}, probe_sk[TA_SECKEY_SIZE]{};
            bool is_secret = ta_decode_seckey_file(data.data(), data.size(), probe_pk, probe_sk) == TA_OK;
            sodium_memzero(probe_sk, sizeof(probe_sk));
            if (is_secret) {
                sodium_memzero(data.data(), data.size());
                std::cerr << "error: secret key content forbidden in .tapkg: " << rel << "\n";
                return 1;
            }
        }
        loaded.push_back({std::move(rel), std::move(data)});
    }

    std::vector<ta_pkg_input_file_t> fspecs;
    for (const auto &lf : loaded) {
        fspecs.push_back({lf.rel_path.c_str(), lf.data.empty() ? nullptr : lf.data.data(), lf.data.size()});
    }

    ta_pkg_build_input_t in{};
    in.family = family.c_str();
    in.name = name.c_str();
    in.version_tag = version_tag.c_str();
    in.files = fspecs.empty() ? nullptr : fspecs.data();
    in.file_count = static_cast<uint32_t>(fspecs.size());

    if (!sec_path.empty()) {
        std::vector<uint8_t> sec_bytes;
        if (!read_file_bytes(sec_path, sec_bytes) ||
            ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), in.signer_pk, in.signer_sk) != TA_OK) {
            if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
            sodium_memzero(in.signer_sk, sizeof(in.signer_sk));
            std::cerr << "error: invalid .tasec file\n";
            return 1;
        }
        if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
        in.sign = true;
        in.signer_role = role;
        in.timestamp_unix = static_cast<uint64_t>(std::time(nullptr));
    }

    ta_buf_t pkg_buf{};
    uint8_t rev_hash[TA_HASH_SIZE]{};
    ta_status_t st = ta_pkg_build(&in, &pkg_buf, rev_hash);
    sodium_memzero(in.signer_sk, sizeof(in.signer_sk));
    if (st != TA_OK) {
        std::cerr << "error: pkg-pack failed: " << ta_status_str(st) << "\n";
        return 1;
    }
    bool ok = write_file_bytes(out_path, pkg_buf.data, pkg_buf.len);
    ta_buf_free(&pkg_buf);
    if (!ok) {
        std::cerr << "error: failed to write .tapkg\n";
        return 1;
    }
    std::cout << "OK pkg-pack ref=" << family << "/" << name << ":" << version_tag
              << " revision=" << hex_str(rev_hash, TA_HASH_SIZE)
              << (in.sign ? " signed\n" : " unsigned\n");
    return 0;
}

#ifdef TA_HAS_COMPILER
int cmd_compile(int argc, char **argv) {
    std::vector<std::string> in_paths;
    std::string out_path;
    std::string import_map;
    std::string selection_path;
    std::string module_hir_path;
    bool time_phases = false;
    ta_comp::compile_options opts;
    std::vector<std::pair<std::string, std::string>> emit_exps; // (block_name, out_path)
    auto is_tamod = [](std::string_view path) { return path.ends_with(".tamod"); };

    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if ((arg == "-o" || arg == "--out") && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--exe") opts.emit_exe_entry = true;
        else if (arg == "--entry" && i + 1 < argc) opts.exe_entry = argv[++i];
        else if (arg == "--emit-llvm") opts.emit_llvm_ir = true;
        else if (arg == "--emit-mir") opts.emit_mir = true;
        else if (arg == "-O0" || arg == "-O1" || arg == "-O2" || arg == "-O3" ||
                 arg == "-Os" || arg == "-Oz") {
            opts.opt_level = std::string(arg.substr(1));
        }
        else if (arg == "--target" && i + 1 < argc) opts.target_triplet = argv[++i];
        else if (arg == "--tests") opts.include_tests = true;
        else if (arg == "--sys-root" && i + 1 < argc) opts.sys_roots.emplace_back(argv[++i]);
        else if ((arg == "-I" || arg == "--pkg-dir") && i + 1 < argc) opts.search_paths.emplace_back(argv[++i]);
        else if (arg == "--dep" && i + 1 < argc) opts.dep_libs.emplace_back(argv[++i]);
        else if (arg == "--define" && i + 1 < argc) opts.defines.emplace_back(argv[++i]);
        else if (arg == "--define-file" && i + 1 < argc) opts.define_files.emplace_back(argv[++i]);
        else if (arg == "--emit-import-map" && i + 1 < argc) import_map = argv[++i];
        else if (arg == "--emit-selection" && i + 1 < argc) {
            selection_path = argv[++i];
            opts.selection_report = true;
        }
        else if (arg == "--time-phases") time_phases = true;
        else if (arg == "--emit-mod" && i + 1 < argc) {
            module_hir_path = argv[++i];
            opts.emit_module_hir = true;
        }
        else if (arg == "--mod-repr" && i + 1 < argc) {
            const std::string repr = argv[++i];
            if (repr != "A" && repr != "B") {
                std::cerr << "error: --mod-repr is A (a tree with resolved names) or B (tables and bodies read when needed)\n";
                return 1;
            }
            opts.module_hir_repr = repr[0];
        }
        else if (arg == "--for" && i + 1 < argc) {
            // The module is code of the link unit of this client: keep what the client leaves undefined.
            const std::string client = argv[++i];
            std::vector<uint8_t> raw;
            std::vector<std::string> defined;
            if (!read_file_bytes(client, raw) ||
                !ta_tools::elf_global_symbols(raw, defined, opts.keep_symbols)) {
                std::cerr << "error: cannot read the symbols of --for object: " << client << "\n";
                return 1;
            }
            opts.local_unit = true;
        }
        else if (arg == "--emit-exp" && i + 1 < argc) {
            std::string spec = argv[++i];
            auto eq = spec.find('=');
            if (eq == std::string::npos) {
                emit_exps.push_back({"v1", spec});
            } else {
                emit_exps.push_back({spec.substr(0, eq), spec.substr(eq + 1)});
            }
        }
        else if (arg == "--import-exp" && i + 1 < argc) {
            // Format: <lib>[::<block>]=<path.taexp> (supports `<family>/<name>::<block>=...`)
            std::string spec = argv[++i];
            auto eq = spec.find('=');
            if (eq == std::string::npos) {
                std::cerr << "error: --import-exp format is <lib>[::<block>]=<path.taexp>\n";
                return 1;
            }
            std::string lhs = spec.substr(0, eq);
            std::string fpath = spec.substr(eq + 1);
            auto cc = lhs.rfind("::");
            std::string lib = (cc == std::string::npos) ? lhs : lhs.substr(0, cc);
            std::string blk = (cc == std::string::npos) ? "v1" : lhs.substr(cc + 2);
            std::vector<uint8_t> raw;
            if (!read_file_bytes(fpath, raw)) {
                std::cerr << "error: cannot read --import-exp file: " << fpath << "\n";
                return 1;
            }
            opts.library_exports.push_back({std::move(lib), std::move(blk), std::move(raw)});
        }
        else if (arg == "--import-mod" && i + 1 < argc) {
            // Format: <mod>=<file.ta|file.tamod>
            std::string spec = argv[++i];
            auto eq = spec.find('=');
            if (eq == std::string::npos) {
                std::cerr << "error: --import-mod format is <mod>=<file.ta|file.tamod>\n";
                return 1;
            }
            std::string mname = spec.substr(0, eq);
            std::string fpath = spec.substr(eq + 1);
            std::vector<uint8_t> raw;
            if (!read_file_bytes(fpath, raw)) {
                std::cerr << "error: cannot read --import-mod file: " << fpath << "\n";
                return 1;
            }
            if (is_tamod(fpath)) {
                opts.source_modules.push_back({std::move(mname), {}, fpath, std::move(raw)});
                continue;
            }
            std::string msrc(reinterpret_cast<const char *>(raw.data()), raw.size());
            opts.source_modules.push_back({std::move(mname), std::move(msrc), fpath, {}});
        }
        else if (!arg.starts_with("-")) in_paths.emplace_back(arg);
        else {
            std::cerr << "error: unexpected argument in compile: " << arg << "\n";
            return 1;
        }
    }
    if (in_paths.empty() || out_path.empty()) {
        std::cerr << "error: compile requires <in.ta>... and -o <out.taobj>\n";
        return 1;
    }

    const std::string &in_path = in_paths[0];
    std::vector<uint8_t> src_bytes;
    if (!read_file_bytes(in_path, src_bytes)) {
        std::cerr << "error: cannot read source file: " << in_path << "\n";
        return 1;
    }
    std::string src(reinterpret_cast<const char *>(src_bytes.data()), src_bytes.size());
    for (size_t k = 1; k < in_paths.size(); ++k) {
        std::vector<uint8_t> eb;
        if (!read_file_bytes(in_paths[k], eb)) {
            std::cerr << "error: cannot read source file: " << in_paths[k] << "\n";
            return 1;
        }
        opts.extra_sources.emplace_back(
            in_paths[k], std::string(reinterpret_cast<const char *>(eb.data()), eb.size()));
    }

    opts.source_name = in_path;
    if (is_tamod(in_path) && in_paths.size() > 1) {
        std::cerr << "error: a module from its HIR (.tamod) is compiled alone\n";
        return 1;
    }
    auto res = is_tamod(in_path) ? ta_comp::compile_module_hir(src_bytes, opts) : ta_comp::compile_source(src, opts);
    if (!res.ok()) {
        std::cerr << (res.error_file.empty() ? in_path : res.error_file) << ":" << res.error << "\n";
        return 1;
    }
    if (time_phases) {
        double total = 0;
        for (const auto &[phase, ms] : res.phase_times) {
            std::fprintf(stderr, "%9.2f ms  %s\n", ms, phase.c_str());
            total += ms;
        }
        std::fprintf(stderr, "%9.2f ms  total\n", total);
        for (const auto &[what, v] : res.analysis_stats) std::fprintf(stderr, "%12.2f  %s\n", v, what.c_str());
    }
    if (!module_hir_path.empty() &&
        !write_file_bytes(module_hir_path, res.module_hir.data(), res.module_hir.size())) {
        std::cerr << "error: cannot write .tamod: " << module_hir_path << "\n";
        return 1;
    }
    if (opts.emit_mir) {
        std::cout << res.mir_text;
    }
    if (opts.emit_llvm_ir) {
        std::cout << res.llvm_ir << "\n";
    }
    if (!write_file_bytes(out_path, res.taobj_bytes.data(), res.taobj_bytes.size())) {
        std::cerr << "error: cannot write .taobj: " << out_path << "\n";
        return 1;
    }
    if (!selection_path.empty()) {
        std::ofstream report(selection_path);
        for (const auto &line : res.selection_report) report << line << '\n';
        report.close();
        if (!report) {
            std::cerr << "error: cannot write selection report: " << selection_path << '\n';
            return 1;
        }
    }
    if (!import_map.empty()) {
        std::ofstream map(import_map);
        for (const auto &entry : res.imports) {
            map << entry.alias << '\t' << entry.module << '\t' << entry.block << '\n';
        }
        map.close();
        if (!map) {
            std::cerr << "error: cannot write import map: " << import_map << '\n';
            return 1;
        }
    }
    for (const auto &[blk, epath] : emit_exps) {
        // A binary contract lists what the client calls, and nothing else: a client never compiles
        // code of the library, so templates and `const fn` cannot cross it.
        if (auto so = res.source_only_exports.find(blk); so != res.source_only_exports.end()) {
            std::cerr << "error: export block '" << blk << "' of " << res.module_name
                      << " cannot be a binary contract: it exports";
            for (size_t k = 0; k < so->second.size(); ++k) std::cerr << (k ? ", " : " ") << so->second[k];
            std::cerr << "\n  a binary contract carries no code for its client to compile; move them into a"
                         " namespace of the module, where importers still find them\n";
            return 1;
        }
        bool found = false;
        for (const auto &eb : res.exports) {
            if (eb.block_name == blk) {
                if (!write_file_bytes(epath, eb.taexp_bytes.data(), eb.taexp_bytes.size())) {
                    std::cerr << "error: cannot write .taexp: " << epath << "\n";
                    return 1;
                }
                std::cout << "OK emit-exp block=" << blk
                          << " api_hash=" << hex_str(eb.api_hash.data(), TA_HASH_SIZE) << "\n";
                found = true;
                break;
            }
        }
        if (!found) {
            std::cerr << "error: export block '" << blk << "' not found in " << in_path << "\n";
            return 1;
        }
    }
    std::cout << "OK compile module=" << res.module_name
              << " bytes=" << res.taobj_bytes.size() << "\n";
    return 0;
}

int cmd_test(int argc, char **argv) {
    namespace fs = std::filesystem;
    if (argc < 3) {
        std::cerr << "error: test requires <in.ta>\n";
        return 1;
    }
    std::vector<std::string> in_paths;
    std::vector<std::string> link_inputs;
    std::vector<std::string> link_extra_args;
    ta_comp::compile_options opts;
    opts.include_tests = true;
    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--sys-root" && i + 1 < argc) opts.sys_roots.emplace_back(argv[++i]);
        else if ((arg == "-I" || arg == "--pkg-dir") && i + 1 < argc) opts.search_paths.emplace_back(argv[++i]);
        else if ((arg == "--link" || arg == "--link-obj") && i + 1 < argc) link_inputs.emplace_back(argv[++i]);
        else if ((arg == "--provider-exp" || arg == "--bind") && i + 1 < argc) {
            link_extra_args.emplace_back(arg);
            link_extra_args.emplace_back(argv[++i]);
        }
        else if (arg == "-O0" || arg == "-O1" || arg == "-O2" || arg == "-O3" ||
                 arg == "-Os" || arg == "-Oz") {
            opts.opt_level = std::string(arg.substr(1));
        }
        else if (arg == "--target" && i + 1 < argc) opts.target_triplet = argv[++i];
        else if (arg == "--define" && i + 1 < argc) opts.defines.emplace_back(argv[++i]);
        else if (arg == "--define-file" && i + 1 < argc) opts.define_files.emplace_back(argv[++i]);
        else if (arg == "--import-mod" && i + 1 < argc) {
            std::string spec = argv[++i];
            auto eq = spec.find('=');
            if (eq == std::string::npos) {
                std::cerr << "error: --import-mod format is <mod>=<file.ta|file.tamod>\n";
                return 1;
            }
            std::vector<uint8_t> raw;
            if (!read_file_bytes(spec.substr(eq + 1), raw)) {
                std::cerr << "error: cannot read --import-mod file\n";
                return 1;
            }
            if (spec.ends_with(".tamod")) {
                opts.source_modules.push_back({spec.substr(0, eq), {}, spec.substr(eq + 1), std::move(raw)});
            } else {
                opts.source_modules.push_back({spec.substr(0, eq),
                                               std::string(reinterpret_cast<const char *>(raw.data()), raw.size()),
                                               spec.substr(eq + 1), {}});
            }
        }
        else if (!arg.starts_with("-")) in_paths.emplace_back(arg);
        else {
            std::cerr << "error: unexpected argument in test: " << arg << "\n";
            return 1;
        }
    }
    if (in_paths.empty()) {
        std::cerr << "error: test requires <in.ta>...\n";
        return 1;
    }
    const std::string &in_path = in_paths[0];
    std::vector<uint8_t> src_bytes;
    if (!read_file_bytes(in_path, src_bytes)) {
        std::cerr << "error: cannot read source file: " << in_path << "\n";
        return 1;
    }
    std::string src(reinterpret_cast<const char *>(src_bytes.data()), src_bytes.size());
    for (size_t k = 1; k < in_paths.size(); ++k) {
        std::vector<uint8_t> eb;
        if (!read_file_bytes(in_paths[k], eb)) {
            std::cerr << "error: cannot read source file: " << in_paths[k] << "\n";
            return 1;
        }
        opts.extra_sources.emplace_back(
            in_paths[k], std::string(reinterpret_cast<const char *>(eb.data()), eb.size()));
    }

    opts.source_name = in_path;
    auto res = ta_comp::compile_source(src, opts);
    if (!res.ok()) {
        std::cerr << (res.error_file.empty() ? in_path : res.error_file) << ":" << res.error << "\n";
        return 1;
    }
    if (res.tests.empty()) {
        std::cout << "0 tests found in " << in_path << "\n";
        return 0;
    }

    fs::path tmpl_path = fs::temp_directory_path() / "ta_test_XXXXXX";
    std::string tmpl_s = tmpl_path.string();
    std::vector<char> tmpl_buf(tmpl_s.begin(), tmpl_s.end());
    tmpl_buf.push_back('\0');
    char *mkres = ::mkdtemp(tmpl_buf.data());
    if (!mkres) {
        std::cerr << "error: mkdtemp failed for ta test\n";
        return 1;
    }
    fs::path tmp(mkres);
    std::string obj_path = (tmp / "tests.taobj").string();
    std::string dyn_path = (tmp / "tests.tadyn").string();
    if (!write_file_bytes(obj_path, res.taobj_bytes.data(), res.taobj_bytes.size())) {
        fs::remove_all(tmp);
        std::cerr << "error: failed to write temp .taobj\n";
        return 1;
    }

    // Link tests.taobj (+ any --link inputs) -> tests.tadyn using our own ta link!
    std::vector<std::string> largs = {
        "ta", "link", "--in", obj_path
    };
    for (const auto &li : link_inputs) {
        largs.push_back("--in");
        largs.push_back(li);
    }
    for (const auto &ea : link_extra_args) {
        largs.push_back(ea);
    }
    largs.push_back("--out");
    largs.push_back(dyn_path);
    largs.push_back("--id");
    largs.push_back("ta.test." + res.module_name);
    largs.push_back("--export-name");
    largs.push_back("ta_test");
    std::vector<char *> largv;
    for (auto &a : largs) largv.push_back(a.data());
    if (ta_tools::cmd_link(static_cast<int>(largv.size()), largv.data()) != 0) {
        fs::remove_all(tmp);
        return 1;
    }

    // Load tests.tadyn via trusted loader ta_lib_open (NO dlopen!) with live error registry
    ta_error_registry_t *ereg = ta_error_registry_create();
    ta_lib_read_opts_t lopts{};
    lopts.error_registry = ereg;
    ta_lib_handle_t *h = nullptr;
    uint32_t init_err = 0;
    ta_status_t st = ta_lib_open(dyn_path.c_str(), &lopts, &h, &init_err);
    if (st != TA_OK) {
        ta_error_registry_destroy(ereg);
        fs::remove_all(tmp);
        std::cerr << "error: failed to load test .tadyn: " << ta_status_str(st) << "\n";
        return 1;
    }

    using test_fn_t = uint32_t (*)();
    size_t passed = 0, failed = 0;
    for (const auto &t : res.tests) {
        auto fn = reinterpret_cast<test_fn_t>(ta_lib_get_fn_by_name(h, "ta_test", t.symbol_name.c_str()));
        if (!fn) {
            std::cerr << "[FAIL] " << t.title << " (symbol missing)\n";
            failed++;
            continue;
        }
        uint32_t rc = fn();
        if (rc == 0) {
            std::cout << "[PASS] " << t.title << "\n";
            passed++;
        } else {
            std::cerr << "[FAIL] " << t.title << " (assertion failed, code=" << rc << ")\n";
            failed++;
        }
    }

    uint32_t fini_err = 0;
    ta_lib_close(h, &fini_err);
    ta_error_registry_destroy(ereg);
    fs::remove_all(tmp);

    std::cout << "test result: " << passed << " passed, " << failed << " failed\n";
    return failed == 0 ? 0 : 1;
}
#endif

} // namespace

int main(int argc, char **argv) {
    if (ta_crypto_init() != TA_OK) {
        std::cerr << "error: failed to initialize crypto backend\n";
        return 2;
    }

    if (argc < 2) {
        print_usage();
        return 1;
    }

    std::string_view cmd = argv[1];
    if (cmd == "--help" || cmd == "-h") {
        print_usage();
        return 0;
    }
    if (cmd == "--version") {
        std::cout << "ta 0.0.1-dev (linux-x86_64-v1)\n";
        return 0;
    }
    if (cmd == "keygen")      return cmd_keygen(argc, argv);
    if (cmd == "pack")        return cmd_pack(argc, argv);
    if (cmd == "sign")        return cmd_sign(argc, argv);
    if (cmd == "trust-grant") return cmd_trust_grant(argc, argv);
    if (cmd == "pkg-pack")    return cmd_pkg_pack(argc, argv);
    if (cmd == "obj-pack")    return ta_tools::cmd_obj_pack(argc, argv);
    if (cmd == "lib-pack")    return ta_tools::cmd_lib_pack(argc, argv);
    if (cmd == "link")        return ta_tools::cmd_link(argc, argv);
    if (cmd == "run")         return cmd_run(argc, argv);
    if (cmd == "--context-worker") return cmd_context_worker(argc, argv);
#ifdef TA_HAS_COMPILER
    if (cmd == "build")       return ta_tools::cmd_build(argc, argv);
    if (cmd == "compile")     return cmd_compile(argc, argv);
    if (cmd == "test")        return cmd_test(argc, argv);
#endif

    if ((cmd == "inspect" || cmd == "verify") && argc >= 3) {
        std::string path = argv[2];
        std::vector<uint8_t> bytes;
        if (!read_file_bytes(path, bytes)) {
            std::cerr << "error: cannot read file: " << path << "\n";
            return 1;
        }

        if (cmd == "inspect") {
            if (is_taex_magic(bytes))  return cmd_inspect_taexp(bytes);
            if (is_elf_rel(bytes))     return cmd_inspect_obj(bytes);
            if (is_elf_magic(bytes) && bytes.size() >= sizeof(Elf64_Ehdr)) {
                Elf64_Ehdr header{};
                std::memcpy(&header, bytes.data(), sizeof(header));
                if (header.e_type == ET_EXEC) {
                    if (!ta_tools::inspect_startup(bytes)) {
                        std::cerr << "error: missing or invalid executable startup plan\n";
                        return 1;
                    }
                    return inspect_imports(bytes, 0);
                }
                return cmd_inspect_tadyn(bytes);
            }
            if (is_trust_magic(bytes)) return cmd_inspect_trust(bytes);
            if (is_zstd_magic(bytes))  return cmd_inspect_pkg(bytes);
            std::cerr << "error: unrecognized file format (expected .taexp, .taobj, .talib, .tadyn, .tatrust or .tapkg)\n";
            return 1;
        }

        uint8_t pubkey[TA_PUBKEY_SIZE]{};
        bool has_pubkey = false;
        // Strict defaults: expiry is checked against the current time and only the PUBLISHER
        // role authorizes artifacts. `--now 0` (expiry off) and `--role builder` must be explicit.
        uint8_t req_role = 0;
        bool role_explicit = false;
        uint64_t now_unix = static_cast<uint64_t>(std::time(nullptr));
        std::vector<std::string> root_paths;
        std::vector<std::string> trust_paths;

        for (int i = 3; i < argc; ++i) {
            std::string_view arg = argv[i];
            if (arg == "--pubkey" && i + 1 < argc) {
                if (!ta_hex_decode(argv[++i], pubkey, TA_PUBKEY_SIZE)) {
                    std::cerr << "error: --pubkey must be 64 hex characters (32 bytes Ed25519)\n";
                    return 1;
                }
                has_pubkey = true;
            } else if (arg == "--key" && i + 1 < argc) {
                std::vector<uint8_t> kbytes;
                if (!read_file_bytes(argv[++i], kbytes)) {
                    std::cerr << "error: cannot read .takey file\n";
                    return 1;
                }
                ta_status_t kst = ta_decode_pubkey_file(kbytes.data(), kbytes.size(), pubkey);
                if (kst != TA_OK) {
                    std::cerr << "error: invalid .takey file: " << ta_status_str(kst) << "\n";
                    return 1;
                }
                has_pubkey = true;
            } else if (arg == "--root" && i + 1 < argc) {
                root_paths.emplace_back(argv[++i]);
            } else if (arg == "--trust" && i + 1 < argc) {
                trust_paths.emplace_back(argv[++i]);
            } else if (arg == "--now" && i + 1 < argc) {
                if (!parse_u64_strict(argv[++i], now_unix)) {
                    std::cerr << "error: invalid --now timestamp\n";
                    return 1;
                }
            } else if (arg == "--role" && i + 1 < argc) {
                std::string_view r = argv[++i];
                if (r == "publisher") req_role = TA_SIG_ROLE_PUBLISHER;
                else if (r == "builder") req_role = TA_SIG_ROLE_BUILDER_ATTESTATION;
                else {
                    std::cerr << "error: unknown --role (expected publisher or builder)\n";
                    return 1;
                }
                role_explicit = true;
            } else {
                std::cerr << "error: unexpected argument: " << arg << "\n";
                return 1;
            }
        }

        if (!trust_paths.empty() && root_paths.empty()) {
            std::cerr << "error: --trust requires at least one --root .takey\n";
            return 1;
        }
        if (!role_explicit) req_role = TA_SIG_ROLE_PUBLISHER;
        if (now_unix == 0) {
            std::cerr << "warning: --now 0 disables expiry checks of trust grants\n";
        }
        const bool sig_requested = has_pubkey || !root_paths.empty();
        auto sig_tag = [&](bool verified, bool present) -> const char * {
            if (verified) return "verified";
            return present ? "present-unchecked (pass --key or --root to verify)"
                           : "unsigned (integrity only)";
        };
        ta_trust_store_t *store = nullptr;
        if (!root_paths.empty()) {
            store = ta_trust_store_create();
            for (const auto &rp : root_paths) {
                std::vector<uint8_t> kb;
                uint8_t rpk[TA_PUBKEY_SIZE]{};
                if (!read_file_bytes(rp, kb) || ta_decode_pubkey_file(kb.data(), kb.size(), rpk) != TA_OK) {
                    std::cerr << "FAIL: invalid --root .takey: " << rp << "\n";
                    ta_trust_store_destroy(store);
                    return 1;
                }
                ta_trust_store_add_root(store, rpk);
            }
            std::vector<std::vector<uint8_t>> tdocs(trust_paths.size());
            std::vector<const uint8_t *> tptrs;
            std::vector<size_t> tlens;
            for (size_t ti = 0; ti < trust_paths.size(); ++ti) {
                if (!read_file_bytes(trust_paths[ti], tdocs[ti])) {
                    std::cerr << "FAIL: cannot read --trust file: " << trust_paths[ti] << "\n";
                    ta_trust_store_destroy(store);
                    return 1;
                }
                tptrs.push_back(tdocs[ti].data());
                tlens.push_back(tdocs[ti].size());
            }
            std::vector<ta_status_t> tsts(trust_paths.size(), TA_OK);
            ta_status_t tst = ta_trust_store_add_docs(store, tptrs.data(), tlens.data(), tptrs.size(),
                                                      now_unix, tsts.data());
            for (size_t ti = 0; ti < trust_paths.size(); ++ti) {
                if (tsts[ti] == TA_ERR_TRUST_REVOKED || tsts[ti] == TA_ERR_TRUST_EXPIRED) {
                    std::cerr << "warning: --trust " << trust_paths[ti] << " grants nothing: "
                              << ta_status_str(tsts[ti]) << "\n";
                } else if (tsts[ti] != TA_OK) {
                    std::cerr << "FAIL: --trust rejected (" << trust_paths[ti] << "): "
                              << ta_status_str(tsts[ti]) << "\n";
                }
            }
            if (tst != TA_OK) {
                ta_trust_store_destroy(store);
                return 1;
            }
        }

        if (is_taex_magic(bytes)) {
            ta_trust_store_destroy(store);
            if (has_pubkey) {
                std::cerr << "error: --key/--pubkey applies to .tadyn/.tapkg, not raw .taexp blocks\n";
                return 1;
            }
            ta_export_view_t view{};
            ta_status_t st = ta_parse_export_block(bytes.data(), bytes.size(), &view);
            if (st != TA_OK) {
                std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                return 1;
            }
            std::cout << "OK taexp api_hash=" << hex_str(view.exec_api_hash, TA_HASH_SIZE) << "\n";
            ta_export_view_free(&view);
            return 0;
        }

        if (is_trust_magic(bytes)) {
            if (!store) {
                ta_trust_doc_view_t doc{};
                ta_status_t st = ta_parse_trust_doc(bytes.data(), bytes.size(), &doc);
                if (st != TA_OK) {
                    std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                    return 1;
                }
                std::cout << "OK tatrust (syntax-only) seq=" << doc.header.seq_no << "\n";
                ta_trust_doc_view_free(&doc);
                return 0;
            }
            ta_status_t st = ta_trust_store_add_doc(store, bytes.data(), bytes.size(), now_unix);
            ta_trust_store_destroy(store);
            if (st != TA_OK) {
                std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                return 1;
            }
            std::cout << "OK tatrust verified\n";
            return 0;
        }

        if (is_elf_rel(bytes)) {
            ta_elf_verify_opts_t opts{};
            opts.required_pubkey = has_pubkey ? pubkey : nullptr;
            opts.required_role = req_role;
            opts.trust_store = store;
            opts.now_unix = now_unix;

            ta_obj_verify_result_t res{};
            ta_status_t st = ta_verify_obj_bytes(bytes.data(), bytes.size(), &opts, &res);
            ta_trust_store_destroy(store);
            if (st != TA_OK) {
                std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                return 1;
            }
            if (sig_requested && !res.sig_verified) {
                std::cerr << "FAIL: signature required (--key/--root) but not verified\n";
                ta_obj_verify_result_free(&res);
                return 1;
            }
            const char *tag = (res.meta.header.kind == TA_OBJ_KIND_TALIB) ? "talib" : "taobj";
            std::cout << "OK " << tag << " payload_hash=" << hex_str(res.payload_hash, TA_HASH_SIZE)
                      << " sig=" << (sig_tag(res.sig_verified, res.has_sig))
                      << "\n";
            ta_obj_verify_result_free(&res);
            return 0;
        }

        if (is_elf_magic(bytes)) {
            ta_elf_verify_opts_t opts{};
            opts.required_pubkey = has_pubkey ? pubkey : nullptr;
            opts.required_role = req_role;
            opts.trust_store = store;
            opts.now_unix = now_unix;

            ta_elf_verify_result_t res{};
            ta_status_t st = ta_verify_tadyn_bytes(bytes.data(), bytes.size(), &opts, &res);
            ta_trust_store_destroy(store);
            if (st != TA_OK) {
                std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                return 1;
            }
            if (sig_requested && !res.sig_verified) {
                std::cerr << "FAIL: signature required (--key/--root) but not verified\n";
                ta_elf_verify_result_free(&res);
                return 1;
            }
            std::cout << "OK tadyn payload_hash=" << hex_str(res.payload_hash, TA_HASH_SIZE)
                      << " sig=" << (sig_tag(res.sig_verified, res.has_sig))
                      << "\n";
            ta_elf_verify_result_free(&res);
            return 0;
        }

        if (is_zstd_magic(bytes)) {
            ta_pkg_verify_opts_t opts{};
            opts.required_pubkey = has_pubkey ? pubkey : nullptr;
            opts.required_role = req_role;
            opts.trust_store = store;
            opts.now_unix = now_unix;

            ta_pkg_verify_result_t res{};
            ta_status_t st = ta_pkg_verify_bytes(bytes.data(), bytes.size(), &opts, &res);
            ta_trust_store_destroy(store);
            if (st != TA_OK) {
                std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                return 1;
            }
            if (sig_requested && !res.sig_verified) {
                std::cerr << "FAIL: signature required (--key/--root) but not verified\n";
                ta_pkg_verify_result_free(&res);
                return 1;
            }
            std::cout << "OK tapkg revision=" << hex_str(res.revision_hash, TA_HASH_SIZE)
                      << " sig=" << (sig_tag(res.sig_verified, res.has_sig))
                      << "\n";
            ta_pkg_verify_result_free(&res);
            return 0;
        }

        ta_trust_store_destroy(store);
        std::cerr << "FAIL: unrecognized file format\n";
        return 1;
    }

    print_usage();
    return 1;
}
