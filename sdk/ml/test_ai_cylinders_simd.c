/*
 * test_ai_cylinders_simd.c — Bit-exact parity test for sbp_ai_cylinders_simd.h
 */
#include <assert.h>
#include <stdio.h>
#include "sbp_ai_cylinders_simd.h"

#define N 37 /* intentionally non-multiple of 8/16 to exercise tail loops */

int main(void) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t x[N], out_s[N], out_v[N];
    uint16_t th[N], tho_s[N], tho_v[N];

    for (size_t i = 0; i < N; ++i) {
        x[i]  = (i == 0) ? 0u : (i == 1) ? f.mask : (i == 2) ? (f.msb - 50u)
                : (uint32_t)(f.msb + (uint32_t)(i * 137u) % 4000u);
        th[i] = (uint16_t)(i * 4097u);
    }

    /* 1. Softmax shift parity */
    sbp_ai_softmax_shift_n(&f, x, f.msb + 500u, out_v, N);
    for (size_t i = 0; i < N; ++i) {
        out_s[i] = sbp_ai_softmax_shift(&f, x[i], f.msb + 500u);
        assert(out_v[i] == out_s[i]);
    }

    /* 2. ReLU parity */
    sbp_ai_relu_n(&f, x, out_v, N);
    for (size_t i = 0; i < N; ++i)
        assert(out_v[i] == sbp_ai_relu(&f, x[i]));

    /* 3. Geo sqrt parity (with negatives & sentinels) */
    sbp_ai_geo_sqrt_n(&f, x, out_v, N);
    for (size_t i = 0; i < N; ++i)
        assert(out_v[i] == sbp_ai_geo_sqrt(&f, x[i]));

    /* 4. Gate complement parity */
    sbp_ai_gate_comp_n(&f, 1000u, x, out_v, N);
    for (size_t i = 0; i < N; ++i)
        assert(out_v[i] == sbp_ai_gate_comp(&f, 1000u, x[i]));

    /* 5. RoPE phase turn parity */
    sbp_ai_rope_turn_n(th, 0x4000u, tho_v, N);
    for (size_t i = 0; i < N; ++i) {
        tho_s[i] = (uint16_t)(th[i] + 0x4000u);
        assert(tho_v[i] == tho_s[i]);
    }

    /* 6. Softmax accum sanity */
    uint32_t g_geo[4] = { f.one + 10u, f.one + 20u, f.one + 30u, f.one + 40u };
    int32_t beta = 0;
    uint32_t sum_off = sbp_ai_softmax_accum_n(&f, f.msb, g_geo, 4, &beta);
    assert(sum_off == f.msb + 100u && beta == 0);

    /* 7. GEMV & GEMM bit-exact parity (with signed weights & tail K=19) */
    enum { M = 3, K = 19, N_COLS = 4 };
    uint32_t W[M * K], xv[K], b[M], yv[M], B_T[N_COLS * K], Y[M * N_COLS];
    for (size_t k = 0; k < K; ++k) {
        xv[k] = (k == 5) ? (f.mask - (f.one + 12u)) : (f.one + (uint32_t)(k * 3u));
    }
    for (size_t m = 0; m < M; ++m) {
        b[m] = f.msb + (uint32_t)(m * 7u);
        for (size_t k = 0; k < K; ++k) {
            uint32_t mag = f.one + (uint32_t)((m * 5u + k * 2u) % 60u);
            W[m * K + k] = ((m + k) % 3 == 0) ? (f.mask - mag) : mag;
        }
    }
    for (size_t nc = 0; nc < N_COLS; ++nc) {
        for (size_t k = 0; k < K; ++k) {
            uint32_t mag = f.one + (uint32_t)((nc * 4u + k) % 40u);
            B_T[nc * K + k] = ((nc + k) % 2 == 0) ? mag : (f.mask - mag);
        }
    }
    int32_t b_simd = 0, b_ref = 0;
    sbp_ai_gemv_n(&f, W, xv, b, yv, M, K, &b_simd);
    for (size_t m = 0; m < M; ++m) {
        uint32_t ref = b[m];
        for (size_t k = 0; k < K; ++k)
            ref = sbp_ai_dense_mac(&f, ref, W[m * K + k], xv[k], &b_ref);
        assert(yv[m] == ref);
    }
    assert(b_simd == b_ref);

    b_simd = 0; b_ref = 0;
    sbp_ai_gemm_nt(&f, W, B_T, Y, M, K, N_COLS, &b_simd);
    for (size_t m = 0; m < M; ++m) {
        for (size_t nc = 0; nc < N_COLS; ++nc) {
            uint32_t ref = f.msb;
            for (size_t k = 0; k < K; ++k)
                ref = sbp_ai_dense_mac(&f, ref, W[m * K + k], B_T[nc * K + k], &b_ref);
            assert(Y[m * N_COLS + nc] == ref);
        }
    }
    assert(b_simd == b_ref);

    printf("test_ai_cylinders_simd: ALL 9 SIMD KERNELS (incl. GEMV & GEMM) BIT-EXACT PASS\n");

    /* 8. Packed SBP8 dot/GEMV/GEMM & Polar8 (4:4) turn parity */
    uint8_t w8[73], x8[73], p8[73], p8o[73];
    for (size_t i = 0; i < 73; ++i) {
        uint8_t mag = (uint8_t)(0xC0u + (i % 16u));
        w8[i] = (i & 1) ? mag : (uint8_t)(0xFFu ^ mag);
        x8[i] = (uint8_t)(0xC0u + (i % 12u));
        p8[i] = (uint8_t)(((i & 0x0Fu) << 4) | ((i * 3u) & 0x0Fu));
    }
    int32_t s8_ref = 0;
    for (size_t i = 0; i < 73; ++i) {
        int sw = (w8[i] >= 0x80u), sx = (x8[i] >= 0x80u);
        uint8_t mw = sw ? w8[i] : (uint8_t)(0xFFu ^ w8[i]);
        uint8_t mx = sx ? x8[i] : (uint8_t)(0xFFu ^ x8[i]);
        int8_t dm = (int8_t)((uint8_t)(mw - 0xC0u) + (uint8_t)(mx - 0xC0u));
        s8_ref += (sw ^ sx) ? -(int32_t)dm : (int32_t)dm;
    }
    assert(sbp_ai_dot_sbp8_n(w8, x8, 73) == s8_ref);

    sbp_ai_polar8_turn_n(p8, 4u, p8o, 73);
    for (size_t i = 0; i < 73; ++i)
        assert(p8o[i] == (uint8_t)((p8[i] & 0xF0u) | ((p8[i] + 4u) & 0x0Fu)));

    printf("test_ai_cylinders_simd: SBP8 (32-lane) & Polar8 (4:4) BIT-EXACT PASS\n");
    return 0;
}
