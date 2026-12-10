/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Regression fixture: a library whose internal `foo` shares its name with an export of the
 * application. After lib-pack seals it, `foo` is STB_LOCAL and must never be bound as the
 * application's export.
 */

long foo(long v);
long xget(long v);

long foo(long v) { (void)v; return 666; }
long xget(long v) { return foo(v) + 1; }
