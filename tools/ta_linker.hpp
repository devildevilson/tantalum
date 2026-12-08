/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#ifndef TA_TOOLS_LINKER_HPP
#define TA_TOOLS_LINKER_HPP

namespace ta_tools {

int cmd_obj_pack(int argc, char **argv);
int cmd_lib_pack(int argc, char **argv);
int cmd_link(int argc, char **argv);

} // namespace ta_tools

#endif /* TA_TOOLS_LINKER_HPP */
