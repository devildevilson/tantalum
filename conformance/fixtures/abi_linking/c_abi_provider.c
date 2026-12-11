// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include <stdint.h>

typedef struct {
  int32_t a;
  int32_t b;
} pair_i32_t;

typedef struct {
  float x;
  float y;
} pair_f32_t;

typedef struct {
  int64_t i;
  double d;
} mixed_16_t;

typedef struct {
  int64_t a;
  int64_t b;
  int64_t c;
} big_24_t;

pair_i32_t __ta_m_c_abi_prov__e_v1__prov_swap_pair(pair_i32_t p) {
  pair_i32_t out;
  out.a = p.b + 10;
  out.b = p.a + 20;
  return out;
}

pair_f32_t __ta_m_c_abi_prov__e_v1__prov_scale_pair_f(pair_f32_t p, float k) {
  pair_f32_t out;
  out.x = p.x * k + 1.0f;
  out.y = p.y * k + 2.0f;
  return out;
}

mixed_16_t __ta_m_c_abi_prov__e_v1__prov_bump_mixed(mixed_16_t m) {
  mixed_16_t out;
  out.i = m.i * 3;
  out.d = m.d + 4.5;
  return out;
}

big_24_t __ta_m_c_abi_prov__e_v1__prov_rotate_big(big_24_t v) {
  big_24_t out;
  out.a = v.c + 1;
  out.b = v.a + 2;
  out.c = v.b + 3;
  return out;
}

int32_t __ta_m_c_abi_prov__e_v1__prov_trap_if_zero(int32_t value) {
  if (value == 0) __builtin_trap();
  return value;
}
