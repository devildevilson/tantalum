// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later

#include "ta_process.hpp"

#include <algorithm>
#include <cerrno>
#include <cstdlib>
#include <fcntl.h>
#include <iostream>
#include <spawn.h>
#include <string_view>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

namespace ta_tools {

std::filesystem::path make_scratch_dir(const char *tag, const std::filesystem::path &parent) {
    const auto path = parent / ("ta_" + std::string(tag) + "_XXXXXX");
    std::string buffer = path.string();
    char *result = ::mkdtemp(buffer.data());
    if (!result) {
        std::cerr << "error: cannot create temporary directory in " << parent << '\n';
        return {};
    }
    return result;
}

ScratchDir::~ScratchDir() {
    if (path.empty()) return;
    std::error_code ignored;
    std::filesystem::remove_all(path, ignored);
}

pid_t spawn_exec(const std::vector<std::string> &args, const std::filesystem::path &cwd,
                 const std::filesystem::path &errors,
                 const std::vector<std::pair<std::string, std::string>> &environment) {
    if (args.empty()) return -1;
    std::vector<char *> argv;
    argv.reserve(args.size() + 1);
    for (const auto &arg : args) argv.push_back(const_cast<char *>(arg.c_str()));
    argv.push_back(nullptr);

    std::vector<std::string> env_strings;
    std::vector<char *> envp;
    if (!environment.empty()) {
        for (char **current = environ; *current; ++current) {
            const std::string_view entry(*current);
            const auto key = entry.substr(0, entry.find('='));
            if (std::none_of(environment.begin(), environment.end(),
                             [key](const auto &override) { return key == override.first; })) {
                env_strings.emplace_back(entry);
            }
        }
        for (const auto &[key, value] : environment) env_strings.push_back(key + '=' + value);
        for (auto &entry : env_strings) envp.push_back(entry.data());
        envp.push_back(nullptr);
    }

    posix_spawn_file_actions_t actions;
    int result = ::posix_spawn_file_actions_init(&actions);
    if (result != 0) {
        errno = result;
        return -1;
    }
    if (!cwd.empty()) result = ::posix_spawn_file_actions_addchdir_np(&actions, cwd.c_str());
    if (result == 0 && !errors.empty()) {
        result = ::posix_spawn_file_actions_addopen(&actions, STDERR_FILENO, errors.c_str(),
                                                    O_WRONLY | O_CREAT | O_TRUNC, 0600);
    }
    pid_t pid = 0;
    if (result == 0) {
        result = ::posix_spawnp(&pid, argv[0], &actions, nullptr, argv.data(),
                                envp.empty() ? environ : envp.data());
    }
    ::posix_spawn_file_actions_destroy(&actions);
    if (result != 0) {
        errno = result;
        return -1;
    }
    return pid;
}

int run_exec(const std::vector<std::string> &args) {
    const pid_t pid = spawn_exec(args);
    if (pid < 0) return -1;
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return -1;
    }
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

} // namespace ta_tools
