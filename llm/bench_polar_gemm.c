/*
 * bench_polar_gemm.c — GEMV, Tiled GEMM, and Isometries via SBP-ML SDK (uint32_t only)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>
#include "../sdk/ml/sbp_ml.h"

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(void) {
    printf("=== SBP-ML GEMV, Tiled GEMM & Polar Isometries (pure uint32_t, no uint64_t/float) ===\n\n");

    /* 1. GEMV 256 x 256 */
    {
        const uint32_t M = 256u, K = 256u;
        static uint8_t W8[256 * 256], x8[256], y8[256];
        static uint16_t W16[256 * 256], x16[256], y16[256], ym16[256];
        for (uint32_t j = 0u; j < K; j++) {
            x8[j] = sbp_ml_p8_71_pack(j & 1u, 64u + (j & 7u));
            x16[j] = (uint16_t)(SBP_ML_SBP16_ONE + (j & 31u));
        }
        for (uint32_t i = 0u; i < M * K; i++) {
            W8[i] = sbp_ml_p8_71_pack(i & 1u, 64u + (i & 7u));
            W16[i] = (uint16_t)(SBP_ML_SBP16_ONE + (i & 31u));
        }
        int32_t b8 = 0, bm = 0, b16 = 0;
        double macs = (double)M * K;
        double t0 = now_ns(); sbp_ml_gemv_p8_71(W8, x8, y8, M, K, &b8); double t8 = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemv_p8_71_to_sbp16(W8, x8, ym16, M, K, &bm); double tm = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemv_sbp16(W16, x16, y16, M, K, &b16); double t16 = (now_ns() - t0) / 1e6;
        printf("[1. GEMV (256 x 256 = %.0f MACs)]\n", macs);
        printf("  Polar8(7:1)     : %.3f ms (%.3f GMAC/s) | beta=%d\n", t8, (macs / 1e9) / (t8 / 1e3), b8);
        printf("  Mixed P8->SBP16 : %.3f ms (%.3f GMAC/s) | beta=%d\n", tm, (macs / 1e9) / (tm / 1e3), bm);
        printf("  SBP16           : %.3f ms (%.3f GMAC/s) | beta=%d\n\n", t16, (macs / 1e9) / (t16 / 1e3), b16);
    }

    /* 2. Tiled GEMM 64 x 64 x 64 */
    {
        const uint32_t N = 64u;
        static uint8_t A8[64 * 64], B8[64 * 64], C8[64 * 64];
        static uint16_t A16[64 * 64], B16[64 * 64], C16[64 * 64], Cm16[64 * 64];
        for (uint32_t i = 0u; i < N * N; i++) {
            A8[i] = sbp_ml_p8_71_pack(i & 1u, 64u + (i & 3u));
            B8[i] = sbp_ml_p8_71_pack((i >> 1) & 1u, 64u + (i & 3u));
            A16[i] = (uint16_t)(SBP_ML_SBP16_ONE + (i & 7u));
            B16[i] = (uint16_t)(SBP_ML_SBP16_ONE + (i & 7u));
        }
        int32_t b8 = 0, bm = 0, b16 = 0;
        double macs = (double)N * N * N;
        double t0 = now_ns(); sbp_ml_gemm_p8_71(A8, B8, C8, N, N, N, &b8); double t8 = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemm_p8_71_to_sbp16(A8, B8, Cm16, N, N, N, &bm); double tm = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemm_sbp16(A16, B16, C16, N, N, N, &b16); double t16 = (now_ns() - t0) / 1e6;
        printf("[2. Tiled GEMM (64x64x64 = %.0f MACs)]\n", macs);
        printf("  Polar8(7:1)     : %.3f ms | beta=%d\n", t8, b8);
        printf("  Mixed P8->SBP16 : %.3f ms | beta=%d\n", tm, bm);
        printf("  SBP16           : %.3f ms | beta=%d\n\n", t16, b16);
    }

    /* 3. Polar Cylinder Bit-Flip Isometries (Polar8 4:4 & Polar16 8:8) */
    {
        uint32_t dc = 0u, dn = 0u, dr = 0u;
        for (uint32_t i = 0u; i < 256u; i++) {
            uint8_t w = (uint8_t)i;
            uint32_t r = sbp_ml_p8_44_rho(w);
            dc += (sbp_ml_p8_44_rho(sbp_ml_p8_44_conj(w)) != r);
            dn += (sbp_ml_p8_44_rho(sbp_ml_p8_44_neg(w)) != r);
            dr += (sbp_ml_p8_44_rho(sbp_ml_p8_44_rot90(w)) != r);
        }
        printf("[3. Polar8(4:4) Isometries (256 words)]\n");
        printf("  Norm drift (conj/neg/rot90): %u / %u / %u LSB\n", dc, dn, dr);
    }
    return 0;
}
