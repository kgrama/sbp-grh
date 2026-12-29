/*
 * test_ai_cylinders.c — Self-checking test suite for sdk/ml/sbp_ai_cylinders.h
 * Verifies all 8 P07B_AICylinders.v theorems in pure 32-bit C (zero float/double).
 *
 * Build & run:
 *   gcc -O2 -Wall -Wextra -Werror -o /tmp/test_ai_cylinders sdk/ml/test_ai_cylinders.c
 *   /tmp/test_ai_cylinders
 */
#include <assert.h>
#include <stdio.h>
#include "sbp_ai_cylinders.h"

int main(void) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    int32_t beta = 0;

    /* 0. Reading-domain switch round-trips */
    assert(sbp_ai_geo_to_off(&f, sbp_ai_off_to_geo(&f, 0x8123)) == 0x8123);
    assert(sbp_ai_off_to_geo(&f, sbp_ai_geo_to_off(&f, 0xC123)) == 0xC123);

    /* 0b. Signed geometric mul/div (fixes sign-less bug #1) */
    uint32_t p_pos = f.one + 100u;
    uint32_t p_neg = f.mask - p_pos;
    assert(sbp_ai_geo_mul(&f, p_pos, f.one + 50u, &beta) == f.one + 150u);
    assert(sbp_ai_geo_mul(&f, p_neg, p_pos, &beta) == f.mask - (f.one + 200u));
    assert(sbp_ai_geo_mul(&f, p_neg, p_neg, &beta) == f.one + 200u);
    assert(sbp_ai_geo_mul(&f, 0u, p_pos, &beta) == 0u);
    assert(sbp_ai_geo_div(&f, p_pos, 0u, &beta) == f.mask); /* div by 0 -> NaN */

    /* 1. DenseMAC zero term */
    assert(sbp_ai_dense_mac(&f, f.msb + 42u, f.one, f.one, &beta) == f.msb + 42u);
    assert(sbp_ai_dense_mac(&f, f.msb + 10u, f.one + 5u, f.one + 7u, &beta) == f.msb + 22u);

    /* 2. SoftmaxNorm: shift preserves diff & no ONE-vs-MSB mirror mixing */
    assert(sbp_ai_softmax_shift(&f, f.msb + 50u, f.msb + 50u) == f.msb);
    uint32_t sum_off = sbp_ai_softmax_accum(&f, f.msb, f.one + 123u, &beta);
    assert(sum_off == f.msb + 123u); /* NO spurious +Q offset! */
    assert(sbp_ai_softmax_norm(&f, f.one + 123u, f.one + 123u, &beta) == f.one);

    /* 3. RMSNorm: exact halving sqrt & negative guard */
    uint32_t sq = sbp_ai_geo_mul(&f, f.one + 200u, f.one + 200u, &beta);
    assert(sbp_ai_geo_sqrt(&f, sq) == f.one + 200u);
    assert(sbp_ai_geo_sqrt(&f, f.msb - 1u) == f.mask); /* negative -> NaN */
    assert(sbp_ai_rmsnorm_scale(&f, f.one + 33u, f.one, f.one, &beta) == f.one + 33u);

    /* 4. GatedAct: mirror-safe 1 - z involution & ReLU idempotence */
    uint32_t u1 = 1000u, z = f.msb + 300u;
    assert(sbp_ai_gate_comp(&f, u1, sbp_ai_gate_comp(&f, u1, z)) == z);
    assert(sbp_ai_gate_comp(&f, u1, f.msb) == f.msb + u1);
    assert(sbp_ai_gate_comp(&f, u1, f.msb + u1) == f.msb);
    assert(sbp_ai_relu(&f, f.msb - 10u) == f.msb);
    assert(sbp_ai_relu(&f, f.msb + 10u) == f.msb + 10u);

    /* 5. GRUCell: pure Two-Readings blend (z_geo == ONE -> exact h_tilde) */
    uint32_t h = f.msb + 100u, ht = f.msb + 500u;
    assert(sbp_ai_gru_blend(&f, h, ht, f.one, &beta) == ht);
    assert(sbp_ai_gru_blend(&f, h, h, f.one, &beta) == h);

    /* 6 & 7. PolarAttn (RoPE) & PolarSSM: exact zero-drift rotation */
    sbp_ai_polar_t p = { 0xC123u, 0x1234u };
    sbp_ai_polar_t pr = sbp_ai_rope_turn(p, 0x4000u);
    assert(pr.rho == p.rho && pr.theta == 0x5234u);
    sbp_ai_polar_t p4 = sbp_ai_rope_turn(
        sbp_ai_rope_turn(sbp_ai_rope_turn(pr, 0x4000u), 0x4000u), 0x4000u);
    assert(p4.rho == p.rho && p4.theta == p.theta);
    sbp_ai_polar_t ps = sbp_ai_ssm_unit_step(p, 0x0500u);
    assert(ps.rho == p.rho);
    assert(sbp_ai_attn_conj(sbp_ai_attn_conj(p)).theta == p.theta);

    /* 8. Optimizer: zero step exact & antisymmetric step */
    uint32_t w = f.msb + 250u, g = f.msb + 40u;
    assert(sbp_ai_opt_update(&f, w, f.msb, f.msb, &beta) == w);
    int32_t d1 = (int32_t)sbp_ai_opt_update(&f, w, f.msb, g, &beta) - (int32_t)w;
    int32_t d2 = (int32_t)sbp_ai_opt_update(&f, w, f.msb, sbp_ai_lin_neg(&f, g), &beta) - (int32_t)w;
    assert(d1 == -40 && d2 == 41); /* 1-LSB virtual sign mirror (msb vs msb-1) */

    printf("test_ai_cylinders: ALL 8 P07B AI CYLINDER CHECKS PASSED (beta=%d)\n", beta);
    return 0;
}
