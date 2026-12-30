/*
 * test_extracted_base.c — Verification suite for sdk/ml/sbp_extracted_base.h
 *                         (1:1 parity with engine/P09Z_ExtractedBaseMatmul.v)
 */
#include <assert.h>
#include <stdio.h>
#include "sbp_extracted_base.h"

int main(void) {
    /* 1. Complex base ring laws (matches P09Z vm_compute tests) */
    sbp_cbase_t bw = { 3, 4 }, bx = { 2, -1 }, bz = { 1, 5 };
    sbp_cbase_t p1 = sbp_cb_mul(bw, bx);
    sbp_cbase_t p2 = sbp_cb_mul(bx, bw);
    assert(p1.re == 10 && p1.im == 5 && p1.re == p2.re && p1.im == p2.im);
    sbp_cbase_t a1 = sbp_cb_mul(p1, bz), a2 = sbp_cb_mul(bw, sbp_cb_mul(bx, bz));
    assert(a1.re == a2.re && a1.im == a2.im);
    sbp_cbase_t u = sbp_cb_mul(bw, sbp_cb_one());
    assert(u.re == bw.re && u.im == bw.im);
    assert(sbp_cb_norm_sq(p1) == sbp_cb_norm_sq(bw) * sbp_cb_norm_sq(bx));
    printf("PASS [1/4] Complex base ring laws & norm multiplicativity exact\n");

    /* 2. SBP8 sign-mirror factored dot (matches P09Z test_sbp8_sign_mirror_dense_dot) */
    uint8_t w8[2] = { 0xC3u, 0x3Cu }; /* +3, -3 around ONE=0xC0 / mirror 0xFF */
    uint8_t x8[2] = { 0xC2u, 0xC1u }; /* +2, +1 around ONE=0xC0 */
    assert(sbp_ai_dot_sbp8_n(w8, x8, 2) == 1);
    sbp_cbase_t f8 = sbp_factored_dot_sbp8(bw, bx, w8, x8, 2);
    assert(f8.re == 10 && f8.im == 5);
    printf("PASS [2/4] SBP8 factored sign-mirror dot matches P09Z (dense=1, cbase={10,5})\n");

    /* 3. SBP4 factored dot parity (even + odd tail, AVX2-safe) */
    uint8_t w4[1] = { (uint8_t)(0xDu | (0x2u << 4)) }; /* +1, -1 around ONE=0xC / mirror 0xF */
    uint8_t x4[1] = { (uint8_t)(0xEu | (0xDu << 4)) }; /* +2, +1 around ONE=0xC */
    assert(sbp_ai_dot_sbp4_n(w4, x4, 2) == 1);
    sbp_cbase_t f4 = sbp_factored_dot_sbp4(bw, bx, w4, x4, 2);
    assert(f4.re == 10 && f4.im == 5);
    printf("PASS [3/4] SBP4 factored sign-mirror dot matches P09Z (dense=1, cbase={10,5})\n");

    /* 4. Tensor row-variability classifier (uniform vs high-variability vs 1D) */
    uint8_t W_uni[8] = { 0xC4, 0xC4, 0xC4, 0xC4, 0xC5, 0xC5, 0xC5, 0xC5 };
    uint8_t W_var[8] = { 0x82, 0x82, 0x82, 0x82, 0xF0, 0xF0, 0xF0, 0xF0 };
    sbp_cbase_t rb[2];
    sbp_tensor_policy_t pu = sbp_classify_tensor_sbp8(W_uni, 2, 4, 0, rb);
    sbp_tensor_policy_t pv = sbp_classify_tensor_sbp8(W_var, 2, 4, 0, rb);
    sbp_tensor_policy_t p1d = sbp_classify_tensor_sbp8(W_uni, 1, 8, 1, rb);
    assert(pu.per_row == 0 && pv.per_row == 1 && p1d.per_row == 1);
    printf("PASS [4/4] Variability classifier: uniform=tensor, variable=per-row, 1D=per-row\n");
    return 0;
}
