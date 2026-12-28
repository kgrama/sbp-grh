/*
 * bench_sbp_llm.c — LLM Kernels via SBP-ML SDK (uint32_t only, zero float/uint64_t)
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
    const uint32_t N = 256u, ITERS = 2000u;
    uint16_t rx[256], rf[256], ro[256], a[256], b[256], fw[256];
    for (uint32_t i = 0u; i < N; i++) {
        rx[i] = sbp_ml_p16_88_pack(SBP_ML_P16_88_R_MID, i & 0xFFu);
        rf[i] = (uint16_t)((i % 7u) + 1u);
        a[i]  = (uint16_t)(SBP_ML_SBP16_MSB + ((i * 13u) & 0xFFu));
        b[i]  = (uint16_t)(SBP_ML_SBP16_MSB - 1u - ((i * 7u) & 0x7Fu));
        fw[i] = a[i];
    }

    int32_t br = 0, bf = 0, ba = 0;
    volatile uint32_t sink = 0u;

    double t0 = now_ns();
    for (uint32_t it = 0u; it < ITERS; it++) {
        sbp_ml_rope_p16_88(rx, rf, ro, N, it, &br);
        sink ^= ro[it & 255u];
    }
    double rope_ns = (now_ns() - t0) / (double)(ITERS * N);

    t0 = now_ns();
    for (uint32_t it = 0u; it < ITERS; it++) {
        sbp_ml_fwht_sbp16(fw, N, &bf);
        sink ^= fw[0];
    }
    double fwht_us = (now_ns() - t0) / (double)ITERS / 1e3;

    t0 = now_ns();
    for (uint32_t it = 0u; it < ITERS; it++) {
        for (uint32_t i = 0u; i < N; i++) {
            sink ^= sbp_ml_relu_sbp16(b[i]) ^ sbp_ml_abs_sbp16(b[i]);
        }
    }
    double relu_ns = (now_ns() - t0) / (double)(ITERS * N);

    t0 = now_ns();
    for (uint32_t it = 0u; it < ITERS; it++) {
        for (uint32_t i = 0u; i < N; i++) {
            sink ^= sbp_ml_swiglu_sbp16(a[i], b[i], &ba) ^ sbp_ml_silu_sbp16(a[i], &ba);
        }
    }
    double gate_ns = (now_ns() - t0) / (double)(ITERS * N);

    printf("=== SBP-ML LLM Kernels (SBP16 / Polar16, pure uint32_t) ===\n");
    printf("  RoPE Polar16(8:8) : %.2f ns/elem | beta=%d\n", rope_ns, br);
    printf("  FWHT SBP16 (256)  : %.2f us/call | beta=%d\n", fwht_us, bf);
    printf("  ReLU+Abs SBP16    : %.2f ns/elem\n", relu_ns);
    printf("  SwiGLU+SiLU SBP16 : %.2f ns/elem | beta=%d\n", gate_ns, ba);
    printf("  (sink=%u)\n", sink);
    return 0;
}
