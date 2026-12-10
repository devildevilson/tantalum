/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Regression fixture: the application's exported `foo`, once with default visibility (must
 * resolve to this code) and once hidden (no global definition left: link must fail).
 */

#ifdef SHADOW_HIDDEN
#define SHADOW_VIS __attribute__((visibility("hidden")))
#else
#define SHADOW_VIS
#endif

SHADOW_VIS long foo(long v);
SHADOW_VIS long foo(long v) { return v + 1; }
