// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later

#ifndef TA_TOOLS_PROCESS_HPP
#define TA_TOOLS_PROCESS_HPP

#include <filesystem>
#include <string>
#include <sys/types.h>
#include <utility>
#include <vector>

namespace ta_tools {

std::filesystem::path make_scratch_dir(
    const char *tag, const std::filesystem::path &parent = std::filesystem::temp_directory_path());
int run_exec(const std::vector<std::string> &args);
pid_t spawn_exec(const std::vector<std::string> &args, const std::filesystem::path &cwd = {},
                 const std::filesystem::path &errors = {},
                 const std::vector<std::pair<std::string, std::string>> &environment = {});

class ScratchDir {
public:
    ScratchDir(const char *tag, const std::filesystem::path &parent) : path(make_scratch_dir(tag, parent)) {}
    ~ScratchDir();
    ScratchDir(const ScratchDir &) = delete;
    ScratchDir &operator=(const ScratchDir &) = delete;

    const std::filesystem::path path;
};

} // namespace ta_tools

#endif
