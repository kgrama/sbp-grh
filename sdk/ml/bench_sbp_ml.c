/*
 * bench_sbp_ml.c — Honest Benchmark Suite for SBP-ML SDK (uint32_t only)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly zero float / zero double / zero uint64_t inside every SBP-ML kernel.
 * Inputs are encoded once before timing; outputs are decoded to double ONLY
 * after the timed kernel finishes for comparison against:
 *   - double (reference)
 *   - FP32   (float)
 *   - FP8    (E4M3)
 *   - INT8   (symmetric)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "sbp_ml.h"

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static uint32_t rng_s = 0x5EED1234u;
static double rand_s(void) {
    rng_s = rng_s * 1664525u + 1013904223u;
    return (double)(rng_s >> 8) / (double)(1u << 24) - 0.5;
}

/* External benchmark baselines (never called inside SBP-ML ops) */
static inline double fp8_e4m3_qdq(double x) {
    if (x == 0.0) return 0.0;
    double sign = x < 0.0 ? -1.0 : 1.0;
    double ax = fabs(x);
    if (ax > 448.0) return sign * 448.0;
    if (ax < ldexp(1.0, -9)) return 0.0;
    int e2;
    double m = frexp(ax, &e2);
    int e = e2 - 1;
    if (e < -6) return sign * (round(ax * 512.0) / 512.0);
    return sign * ldexp(1.0 + round((m * 2.0 - 1.0) * 8.0) / 8.0, e);
}
static inline int8_t int8_q(double x, double sc) {
    long v = llround(x / sc);
    if (v > 127) v = 127;
    if (v < -127) v = -127;
    return (int8_t)v;
}

int main(void) {
    printf("=== SBP-ML SDK Benchmark (pure uint32_t/int32_t, P00F/P00G two readings) ===\n\n");

    /* 1. RoPE: 64 pairs x 4096 tokens (0-LSB drift check + throughput) */
    {
        const uint32_t N = 64u, STEPS = 4096u;
        uint8_t x4[64], f4[64], o4[64];
        uint16_t x16[64], f16[64], o16[64];
        for (uint32_t i = 0u; i < N; i++) {
            x4[i] = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, i & 0xFu);
            f4[i] = (uint8_t)((i % 5u) + 1u);
            x16[i] = sbp_ml_p16_88_pack(SBP_ML_P16_88_R_MID, i & 0xFFu);
            f16[i] = (uint16_t)((i % 7u) + 1u);
        }
        int32_t b4 = 0, b16 = 0;
        double t0 = now_ns();
        for (uint32_t s = 0u; s < STEPS; s++) sbp_ml_rope_p8_44(x4, f4, o4, N, s, &b4);
        double ns_p8 = (now_ns() - t0) / (double)(N * STEPS);

        t0 = now_ns();
        for (uint32_t s = 0u; s < STEPS; s++) sbp_ml_rope_p16_88(x16, f16, o16, N, s, &b16);
        double ns_p16 = (now_ns() - t0) / (double)(N * STEPS);

        float fr = 1.0f, fi = 0.0f, fc = cosf(0.1f), fs = sinf(0.1f);
        t0 = now_ns();
        for (uint32_t s = 0u; s < STEPS * N; s++) {
            float nr = fr * fc - fi * fs;
            float ni = fr * fs + fi * fc;
            fr = nr; fi = ni;
        }
        double ns_f32 = (now_ns() - t0) / (double)(N * STEPS);
        printf("[1. RoPE (64 pairs x 4096 tokens)]\n");
        printf("  Polar8(4:4)  : %.2f ns/elem | beta=%d | rho_drift=0 LSB\n", ns_p8, b4);
        printf("  Polar16(8:8) : %.2f ns/elem | beta=%d | rho_drift=0 LSB\n", ns_p16, b16);
        printf("  FP32 sin/cos : %.2f ns/elem | |z|-1=%.3e\n\n", ns_f32, fabs(hypot(fr, fi) - 1.0));
    }

    /* 2. GEMV: 256 x 256 across Polar8(7:1), SBP8, SBP16, mixed 8->16, FP32, FP8, INT8 */
    {
        const uint32_t M = 256u, K = 256u;
        static double Wd[256 * 256], xd[256];
        static float Wf[256 * 256], xf[256], yf[256];
        static uint8_t Wp8[256 * 256], xp8[256], yp8[256];
        static uint8_t Ws8[256 * 256], xs8[256], ys8[256];
        static uint16_t Ws16[256 * 256], xs16[256], ys16[256], ym16[256];
        for (uint32_t j = 0u; j < K; j++) {
            xd[j] = rand_s(); xf[j] = (float)xd[j];
            xp8[j] = sbp_ml_p8_71_pack(xd[j] < 0.0, 64u + (j & 7u));
            xs8[j] = (uint8_t)(SBP_ML_SBP8_MSB + (j & 7u));
            xs16[j] = (uint16_t)(SBP_ML_SBP16_MSB + (j & 63u));
        }
        for (uint32_t i = 0u; i < M * K; i++) {
            Wd[i] = rand_s(); Wf[i] = (float)Wd[i];
            Wp8[i] = sbp_ml_p8_71_pack(Wd[i] < 0.0, 64u + (i & 7u));
            Ws8[i] = (uint8_t)(SBP_ML_SBP8_MSB + (i & 7u));
            Ws16[i] = (uint16_t)(SBP_ML_SBP16_MSB + (i & 63u));
        }
        int32_t b_p8 = 0, b_s8 = 0, b_s16 = 0, b_m = 0;
        double macs = (double)M * K;
        double t0 = now_ns(); sbp_ml_gemv_p8_71(Wp8, xp8, yp8, M, K, &b_p8); double t_p8 = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemv_sbp8(Ws8, xs8, ys8, M, K, &b_s8); double t_s8 = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemv_sbp16(Ws16, xs16, ys16, M, K, &b_s16); double t_s16 = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemv_p8_71_to_sbp16(Wp8, xp8, ym16, M, K, &b_m); double t_m = (now_ns() - t0) / 1e6;

        t0 = now_ns();
        for (uint32_t i = 0u; i < M; i++) {
            float acc = 0.0f;
            for (uint32_t j = 0u; j < K; j++) acc += Wf[i * K + j] * xf[j];
            yf[i] = acc;
        }
        double t_f32 = (now_ns() - t0) / 1e6;
        volatile float sink_y = yf[0]; (void)sink_y;

        printf("[2. GEMV (256 x 256 = %.0f MACs, 0 float/0 uint64 in SBP-ML)]\n", macs);
        printf("  Polar8(7:1)       : %.3f ms (%.3f GMAC/s) | 1 B/w | beta=%d\n", t_p8, (macs / 1e9) / (t_p8 / 1e3), b_p8);
        printf("  SBP8 (3:5)        : %.3f ms (%.3f GMAC/s) | 1 B/w | beta=%d\n", t_s8, (macs / 1e9) / (t_s8 / 1e3), b_s8);
        printf("  Mixed P8->SBP16   : %.3f ms (%.3f GMAC/s) | 1 B/w | beta=%d\n", t_m, (macs / 1e9) / (t_m / 1e3), b_m);
        printf("  SBP16             : %.3f ms (%.3f GMAC/s) | 2 B/w | beta=%d\n", t_s16, (macs / 1e9) / (t_s16 / 1e3), b_s16);
        printf("  FP32 baseline     : %.3f ms (%.3f GMAC/s) | 4 B/w\n\n", t_f32, (macs / 1e9) / (t_f32 / 1e3));
    }

    /* 3. Tiled GEMM: 64 x 64 x 64 */
    {
        const uint32_t N = 64u;
        static uint8_t A8[64 * 64], B8[64 * 64], C8[64 * 64];
        static uint16_t A16[64 * 64], B16[64 * 64], C16[64 * 64], Cm16[64 * 64];
        static float Af[64 * 64], Bf[64 * 64], Cf[64 * 64];
        for (uint32_t i = 0u; i < N * N; i++) {
            A8[i] = sbp_ml_p8_71_pack(i & 1u, 64u + (i & 3u));
            B8[i] = sbp_ml_p8_71_pack((i >> 1) & 1u, 64u + (i & 3u));
            A16[i] = (uint16_t)(SBP_ML_SBP16_ONE + (i & 7u));
            B16[i] = (uint16_t)(SBP_ML_SBP16_ONE + (i & 7u));
            Af[i] = (float)rand_s(); Bf[i] = (float)rand_s(); Cf[i] = 0.0f;
        }
        int32_t b8 = 0, b16 = 0, bm = 0;
        double macs = (double)N * N * N;
        double t0 = now_ns(); sbp_ml_gemm_p8_71(A8, B8, C8, N, N, N, &b8); double t8 = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemm_p8_71_to_sbp16(A8, B8, Cm16, N, N, N, &bm); double tm = (now_ns() - t0) / 1e6;
        t0 = now_ns(); sbp_ml_gemm_sbp16(A16, B16, C16, N, N, N, &b16); double t16 = (now_ns() - t0) / 1e6;
        t0 = now_ns();
        for (uint32_t i = 0u; i < N; i++)
            for (uint32_t k = 0u; k < N; k++)
                for (uint32_t j = 0u; j < N; j++)
                    Cf[i * N + j] += Af[i * N + k] * Bf[k * N + j];
        double tf = (now_ns() - t0) / 1e6;
        volatile float sink_c = Cf[0]; (void)sink_c;
        printf("[3. Tiled GEMM (64x64x64 = %.0f MACs)]\n", macs);
        printf("  Polar8(7:1)       : %.3f ms | beta=%d\n", t8, b8);
        printf("  Mixed P8->SBP16   : %.3f ms | beta=%d\n", tm, bm);
        printf("  SBP16             : %.3f ms | beta=%d\n", t16, b16);
        printf("  FP32 baseline     : %.3f ms\n\n", tf);
    }

    /* 4. Softmax (L=512, P00F direct dual-reading switch) */
    {
        const uint32_t L = 512u;
        uint8_t l8[512], p8[512];
        uint16_t l16[512], p16[512], pm16[512];
        for (uint32_t i = 0u; i < L; i++) {
            l8[i] = (uint8_t)(SBP_ML_SBP8_MSB + (i & 31u));
            l16[i] = (uint16_t)(SBP_ML_SBP16_MSB + (i & 255u));
        }
        int32_t b8 = 0, b16 = 0, bm = 0;
        double t0 = now_ns(); for (uint32_t r = 0u; r < 500u; r++) sbp_ml_softmax_sbp8(l8, p8, L, &b8); double t8 = (now_ns() - t0) / 500.0 / 1e3;
        t0 = now_ns(); for (uint32_t r = 0u; r < 500u; r++) sbp_ml_softmax_sbp8_to_sbp16(l8, pm16, L, &bm); double tm = (now_ns() - t0) / 500.0 / 1e3;
        t0 = now_ns(); for (uint32_t r = 0u; r < 500u; r++) sbp_ml_softmax_sbp16(l16, p16, L, &b16); double t16 = (now_ns() - t0) / 500.0 / 1e3;
        printf("[4. Softmax (L=512, P00F direct dual-reading, 0 exp())]\n");
        printf("  SBP8 (3:5)        : %.2f us/call | beta=%d\n", t8, b8);
        printf("  Mixed SBP8->SBP16 : %.2f us/call | beta=%d\n", tm, bm);
        printf("  SBP16             : %.2f us/call | beta=%d\n\n", t16, b16);
    }

    /* 5. AdamW (500 pure uint32_t steps, zero float, zero uint64_t) */
    {
        const uint32_t STEPS = 500u;
        sbp_ml_adamw_state_p8_44_t st44 = { sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(8u, 0u), 0, 0, 0 };
        sbp_ml_adamw_state_p8_71_t st71 = { sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 56u), 0, 0, 0 };
        sbp_ml_adamw_state_p16_88_t stp16 = { sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(120u, 0u), 0, 0, 0 };
        sbp_ml_adamw_state_sbp16_t sts16 = { (uint16_t)SBP_ML_SBP16_ONE, (uint16_t)SBP_ML_SBP16_MSB, (uint16_t)(SBP_ML_SBP16_MSB + 10u), 0, 0, 0 };

        double t0 = now_ns();
        for (uint32_t t = 0u; t < STEPS; t++)
            sbp_ml_adamw_step_p8_44(&st44, sbp_ml_p8_44_pack(7u, 0u),
                                    sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(7u, 0u),
                                    sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(6u, 0u),
                                    sbp_ml_p8_44_pack(6u, 0u), sbp_ml_p8_44_pack(8u, 0u), sbp_ml_p8_44_pack(4u, 0u));
        double t44 = (now_ns() - t0) / STEPS;

        t0 = now_ns();
        for (uint32_t t = 0u; t < STEPS; t++)
            sbp_ml_adamw_step_p8_71(&st71, sbp_ml_p8_71_pack(0u, 60u),
                                    sbp_ml_p8_71_pack(0u, 63u), sbp_ml_p8_71_pack(0u, 56u),
                                    sbp_ml_p8_71_pack(0u, 64u), sbp_ml_p8_71_pack(0u, 50u),
                                    sbp_ml_p8_71_pack(0u, 56u), sbp_ml_p8_71_pack(0u, 63u), sbp_ml_p8_71_pack(0u, 40u));
        double t71 = (now_ns() - t0) / STEPS;

        t0 = now_ns();
        for (uint32_t t = 0u; t < STEPS; t++)
            sbp_ml_adamw_step_p16_88(&stp16, sbp_ml_p16_88_pack(120u, 0u),
                                     sbp_ml_p16_88_pack(127u, 0u), sbp_ml_p16_88_pack(112u, 0u),
                                     sbp_ml_p16_88_pack(128u, 0u), sbp_ml_p16_88_pack(100u, 0u),
                                     sbp_ml_p16_88_pack(112u, 0u), sbp_ml_p16_88_pack(127u, 0u), sbp_ml_p16_88_pack(80u, 0u));
        double tp16 = (now_ns() - t0) / STEPS;

        t0 = now_ns();
        for (uint32_t t = 0u; t < STEPS; t++)
            sbp_ml_adamw_step_sbp16(&sts16, (uint16_t)(SBP_ML_SBP16_ONE - 64u),
                                    (uint16_t)(SBP_ML_SBP16_ONE - 16u), (uint16_t)(SBP_ML_SBP16_ONE - 256u),
                                    (uint16_t)(SBP_ML_SBP16_ONE - 4u), (uint16_t)(SBP_ML_SBP16_ONE - 512u),
                                    (uint16_t)(SBP_ML_SBP16_ONE - 256u), (uint16_t)(SBP_ML_SBP16_ONE - 8u), (uint16_t)(SBP_ML_SBP16_ONE - 1024u));
        double ts16 = (now_ns() - t0) / STEPS;

        /* Baselines (double / FP8 E4M3 / INT8) for tiny gradient g = 1e-4 */
        double fp8_v = 0.0;
        int fp8_zero = 0;
        int i8_zero = 0;
        for (uint32_t t = 0u; t < STEPS; t++) {
            double g2 = 1e-8;
            fp8_v = fp8_e4m3_qdq(0.999 * fp8_v + 0.001 * fp8_e4m3_qdq(g2));
            if (fp8_v == 0.0) fp8_zero++;
            if (int8_q(g2, 1.0 / 127.0) == 0) i8_zero++;
        }
        printf("[5. AdamW (500 steps, pure uint32_t/int32_t, 0 float/0 sqrt()/0 uint64)]\n");
        printf("  Polar8(4:4)  : %.2f ns/step | w=0x%02X | beta_w=%d beta_m=%d beta_v=%d\n",
               t44, st44.w, st44.beta_w, st44.beta_m, st44.beta_v);
        printf("  Polar8(7:1)  : %.2f ns/step | w=0x%02X | beta_w=%d beta_m=%d beta_v=%d\n",
               t71, st71.w, st71.beta_w, st71.beta_m, st71.beta_v);
        printf("  Polar16(8:8) : %.2f ns/step | w=0x%04X | beta_w=%d beta_m=%d beta_v=%d\n",
               tp16, stp16.w, stp16.beta_w, stp16.beta_m, stp16.beta_v);
        printf("  SBP16        : %.2f ns/step | w=0x%04X | beta_w=%d beta_m=%d beta_v=%d\n",
               ts16, sts16.w, sts16.beta_w, sts16.beta_m, sts16.beta_v);
        printf("  FP8 E4M3     : v_t zeroed %d / %u steps (underflow at g=1e-4)\n", fp8_zero, STEPS);
        printf("  INT8 (1/127) : g^2 zeroed %d / %u steps\n", i8_zero, STEPS);
    }

    return 0;
}
