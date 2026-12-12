# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0
execute_process(COMMAND "${AR}" -M INPUT_FILE boot.mri COMMAND_ERROR_IS_FATAL ANY)
