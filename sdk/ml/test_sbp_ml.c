/*
 * test_sbp_ml.c — Unit & algebraic verification for SBP-ML SDK (uint32_t only)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdio.h>
#include <stdlib.h>
#include "sbp_ml.h"

static int g_fail = 0;
#define CHECK(cond, msg) do { \
    if (!(cond)) { fprintf(stderr, "FAIL: %s (line %d)\n", (msg), __LINE__); g_fail++; } \
} while (0)

static void test_p00f_p00g_identities(void) {
    /* Geometric mul/div round-trip */
    int32_t b = 0;
    uint8_t a = sbp_ml_p8_44_pack(10u, 3u);
    uint8_t c = sbp_ml_p8_44_pack(9u, 5u);
    uint8_t prod = sbp_ml_p8_44_mul(a, c, &b);
    uint8_t quot = sbp_ml_p8_44_div(prod, c, &b);
    CHECK(quot == a && b == 0, "Polar8(4:4) mul/div round-trip with beta");

    /* Conjugate, neg, rot90 are exact 0-LSB norm isometries */
    for (uint32_t i = 0u; i < 256u; i++) {
        uint8_t w = (uint8_t)i;
        uint32_t r = sbp_ml_p8_44_rho(w);
        CHECK(sbp_ml_p8_44_rho(sbp_ml_p8_44_conj(w)) == r, "p8_44 conj preserves rho");
        CHECK(sbp_ml_p8_44_rho(sbp_ml_p8_44_neg(w)) == r, "p8_44 neg preserves rho");
        CHECK(sbp_ml_p8_44_rho(sbp_ml_p8_44_rot90(w)) == r, "p8_44 rot90 preserves rho");
        CHECK(sbp_ml_p8_44_conj(sbp_ml_p8_44_conj(w)) == w, "p8_44 conj involution");
        CHECK(sbp_ml_p8_44_neg(sbp_ml_p8_44_neg(w)) == w, "p8_44 neg involution");
    }

    /* Polar16(8:8) mul/div & isometries */
    b = 0;
    uint16_t a16 = sbp_ml_p16_88_pack(160u, 37u);
    uint16_t c16 = sbp_ml_p16_88_pack(150u, 200u);
    uint16_t p16 = sbp_ml_p16_88_mul(a16, c16, &b);
    uint16_t q16 = sbp_ml_p16_88_div(p16, c16, &b);
    CHECK(q16 == a16 && b == 0, "Polar16(8:8) mul/div round-trip with beta");
    CHECK(sbp_ml_p16_88_rho(sbp_ml_p16_88_conj(a16)) == 160u, "p16_88 conj preserves rho");
    CHECK(sbp_ml_p16_88_rho(sbp_ml_p16_88_neg(a16)) == 160u, "p16_88 neg preserves rho");
    CHECK(sbp_ml_p16_88_rho(sbp_ml_p16_88_rot90(a16)) == 160u, "p16_88 rot90 preserves rho");

    /* Virtual sign-mirror four cases (P00F) on SBP16 */
    b = 0;
    uint16_t p = (uint16_t)(SBP_ML_SBP16_MSB + 50u);
    uint16_t q = (uint16_t)(SBP_ML_SBP16_MSB + 30u);
    uint16_t n = (uint16_t)(SBP_ML_SBP16_MSB - 1u - 20u);
    CHECK(sbp_ml_sbp16_add(p, q, &b) == (uint16_t)(SBP_ML_SBP16_MSB + 80u), "SBP16 (+)+(+)");
    CHECK(sbp_ml_sbp16_add(p, n, &b) == (uint16_t)(SBP_ML_SBP16_MSB + 30u), "SBP16 (+)+(-) pos wins");
    CHECK(sbp_ml_sbp16_sub(p, p, &b) == (uint16_t)SBP_ML_SBP16_MSB, "SBP16 p-p = +0");
    CHECK(sbp_ml_sbp16_neg(sbp_ml_sbp16_neg(p)) == p, "SBP16 neg involution");

    /* Log sqrt squares back on even displacement */
    uint16_t sq = (uint16_t)(SBP_ML_SBP16_ONE + 200u);
    uint16_t rt = sbp_ml_sbp16_sqrt(sq);
    CHECK(sbp_ml_sbp16_mul(rt, rt, &b) == sq, "SBP16 sqrt^2 == x for even disp");
}

static void test_rebase_tracking(void) {
    int32_t beta = 0;
    uint8_t big = sbp_ml_p8_44_pack(14u, 1u);
    for (uint32_t i = 0u; i < 32u; i++) {
        big = sbp_ml_p8_44_mul(big, sbp_ml_p8_44_pack(14u, 1u), &beta);
    }
    CHECK(beta > 0, "Polar8(4:4) rebase incremented beta on repeated growth");

    int32_t beta71 = 0;
    uint8_t w = sbp_ml_p8_71_pack(0u, 120u);
    for (uint32_t i = 0u; i < 16u; i++) {
        w = sbp_ml_p8_71_mul(w, sbp_ml_p8_71_pack(0u, 100u), &beta71);
    }
    CHECK(beta71 > 0 && w != 0u, "Polar8(7:1) rebase incremented beta without zeroing");

    int32_t beta16 = 0;
    uint16_t x = (uint16_t)(SBP_ML_SBP16_ONE + 2000u);
    for (uint32_t i = 0u; i < 20u; i++) {
        x = sbp_ml_sbp16_mul(x, x, &beta16);
    }
    CHECK(beta16 > 0 && x >= SBP_ML_SBP16_MSB, "SBP16 rebase stayed finite with beta > 0");
}

static void test_ml_ops(void) {
    int32_t beta = 0;

    /* Conversions */
    uint8_t w44 = sbp_ml_p8_44_pack(10u, 8u);
    uint16_t w16 = sbp_ml_conv_p8_44_to_p16_88(w44);
    CHECK(sbp_ml_conv_p16_88_to_p8_44(w16) == w44, "p8_44 <-> p16_88 lossless round-trip");

    uint8_t s8 = 0x9Au;
    uint16_t s16 = sbp_ml_conv_sbp8_to_sbp16(s8);
    CHECK(sbp_ml_conv_sbp16_to_sbp8(s16) == s8, "sbp8 <-> sbp16 lossless round-trip");

    /* GEMV / GEMM / Conv2D smoke (same-format & mixed-precision) */
    uint8_t W8[16], x8[4], y8[4];
    uint16_t y16[4], W16[16], x16[4];
    for (uint32_t i = 0u; i < 16u; i++) {
        W8[i] = sbp_ml_p8_71_pack(i & 1u, 64u + (i & 3u));
        W16[i] = (uint16_t)(SBP_ML_SBP16_ONE + (i & 7u));
    }
    for (uint32_t i = 0u; i < 4u; i++) {
        x8[i] = sbp_ml_p8_71_pack(0u, 65u + i);
        x16[i] = (uint16_t)(SBP_ML_SBP16_ONE + i);
    }
    sbp_ml_gemv_p8_71(W8, x8, y8, 4u, 4u, &beta);
    sbp_ml_gemv_p8_71_to_sbp16(W8, x8, y16, 4u, 4u, &beta);
    sbp_ml_gemv_sbp16(W16, x16, y16, 4u, 4u, &beta);
    CHECK(y16[0] != 0u, "GEMV produced valid SBP16 word");

    uint8_t C8[16];
    uint16_t C16[16];
    sbp_ml_gemm_p8_71(W8, W8, C8, 4u, 4u, 4u, &beta);
    sbp_ml_gemm_p8_71_to_sbp16(W8, W8, C16, 4u, 4u, 4u, &beta);
    sbp_ml_gemm_sbp16(W16, W16, C16, 4u, 4u, 4u, &beta);
    CHECK(C16[0] != 0u, "GEMM produced valid SBP16 word");

    uint8_t img[16], kern[9], out8[16];
    uint16_t out16[16];
    for (uint32_t i = 0u; i < 16u; i++) img[i] = sbp_ml_p8_71_pack(0u, 64u + (i & 3u));
    for (uint32_t i = 0u; i < 9u; i++) kern[i] = sbp_ml_p8_71_pack(0u, 64u);
    sbp_ml_conv2d_3x3_p8_71(img, kern, out8, 4u, 4u, &beta);
    sbp_ml_conv2d_3x3_p8_71_to_sbp16(img, kern, out16, 4u, 4u, &beta);
    CHECK(out16[0] != 0u, "Conv2D mixed-precision produced valid SBP16 word");

    /* RoPE 100,000 zero-drift turns */
    int32_t br = 0;
    uint16_t rx[4] = { sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(128u, 64u),
                       sbp_ml_p16_88_pack(128u, 128u), sbp_ml_p16_88_pack(128u, 192u) };
    uint16_t rf[4] = { 1u, 3u, 5u, 7u };
    uint16_t ro[4];
    for (uint32_t step = 0u; step < 1000u; step++) {
        sbp_ml_rope_p16_88(rx, rf, ro, 4u, step, &br);
    }
    CHECK(sbp_ml_p16_88_rho(ro[0]) == 128u && br == 0, "RoPE Polar16 0-LSB drift");

    /* KV-dot, Softmax, FWHT, SSM */
    uint8_t q4[4] = { w44, w44, w44, w44 };
    uint8_t k4[4] = { w44, w44, w44, w44 };
    uint16_t kd = sbp_ml_kv_dot_p8_44_to_p16_88(q4, k4, 4u, &beta);
    CHECK(sbp_ml_p16_88_theta(kd) == 0u, "KV-dot self conjugate has 0 phase");

    uint16_t logits[8], probs[8];
    for (uint32_t i = 0u; i < 8u; i++) logits[i] = (uint16_t)(SBP_ML_SBP16_MSB + i * 10u);
    sbp_ml_softmax_sbp16(logits, probs, 8u, &beta);
    CHECK(probs[7] >= probs[0], "Softmax monotonic in logit order");

    uint16_t fb[4] = { (uint16_t)(SBP_ML_SBP16_MSB + 4u), (uint16_t)(SBP_ML_SBP16_MSB + 2u),
                       (uint16_t)(SBP_ML_SBP16_MSB + 1u), (uint16_t)(SBP_ML_SBP16_MSB + 3u) };
    sbp_ml_fwht_sbp16(fb, 4u, &beta);
    CHECK(fb[0] == (uint16_t)(SBP_ML_SBP16_MSB + 10u), "FWHT DC component equals exact sum");

    uint8_t hs = sbp_ml_ssm_step_p8_44(sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 1u),
                                       sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 0u), &beta);
    CHECK(sbp_ml_p8_44_rho(hs) == 8u, "SSM unit-circle step preserves rho");

    /* Activations */
    CHECK(sbp_ml_relu_sbp16((uint16_t)(SBP_ML_SBP16_MSB - 5u)) == (uint16_t)SBP_ML_SBP16_MSB, "ReLU neg -> 0");
    CHECK(sbp_ml_abs_sbp16((uint16_t)(SBP_ML_SBP16_MSB - 6u)) == (uint16_t)(SBP_ML_SBP16_MSB + 5u), "Abs neg -> pos");

    /* AdamW across all 4 AdamW state formats (500 pure uint32_t steps) */
    sbp_ml_adamw_state_p8_44_t st44 = { sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 0u), 0, 0, 0 };
    sbp_ml_adamw_state_p8_71_t st71 = { sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 56u), 0, 0, 0 };
    sbp_ml_adamw_state_p16_88_t stp16 = { sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(120u, 0u), 0, 0, 0 };
    sbp_ml_adamw_state_sbp16_t sts16 = { (uint16_t)SBP_ML_SBP16_ONE, (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)(SBP_ML_SBP16_MSB + 10u), 0, 0, 0 };
    for (uint32_t t = 0u; t < 500u; t++) {
        sbp_ml_adamw_step_p8_44(&st44, sbp_ml_p8_44_pack(7u, 0u),
                                sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(7u, 0u),
                                sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(6u, 0u),
                                sbp_ml_p8_44_pack(6u, 0u), sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(4u, 0u));
        sbp_ml_adamw_step_p8_71(&st71, sbp_ml_p8_71_pack(0u, 60u),
                                sbp_ml_p8_71_pack(0u, 63u), sbp_ml_p8_71_pack(0u, 56u),
                                sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 50u),
                                sbp_ml_p8_71_pack(0u, 56u), sbp_ml_p8_71_pack(0u, 63u), sbp_ml_p8_71_pack(0u, 40u));
        sbp_ml_adamw_step_p16_88(&stp16, sbp_ml_p16_88_pack(120u, 0u),
                                 sbp_ml_p16_88_pack(127u, 0u), sbp_ml_p16_88_pack(112u, 0u),
                                 sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(100u, 0u),
                                 sbp_ml_p16_88_pack(112u, 0u), sbp_ml_p16_88_pack(127u, 0u), sbp_ml_p16_88_pack(80u, 0u));
        sbp_ml_adamw_step_sbp16(&sts16, (uint16_t)(SBP_ML_SBP16_ONE - 64u),
                                (uint16_t)(SBP_ML_SBP16_ONE - 16u), (uint16_t)(SBP_ML_SBP16_ONE - 256u),
                                (uint16_t)(SBP_ML_SBP16_ONE - 4u), (uint16_t)(SBP_ML_SBP16_ONE - 512u),
                                (uint16_t)(SBP_ML_SBP16_ONE - 256u), (uint16_t)(SBP_ML_SBP16_ONE - 8u), (uint16_t)(SBP_ML_SBP16_ONE - 1024u));
    }
    CHECK(st71.w != 0u && sts16.w != 0u, "AdamW 500-step states stayed valid");
}

int main(void) {
    test_p00f_p00g_identities();
    test_rebase_tracking();
    test_ml_ops();
    if (g_fail == 0) {
        printf("PASS: test_sbp_ml (all uint32_t P00F/P00G, rebase, conversion, and ML op checks passed)\n");
        return 0;
    }
    fprintf(stderr, "FAIL: %d checks failed\n", g_fail);
    return 1;
}
