/*
 * bench_sbp_softmax.c — Softmax via SBP-ML SDK (P00F direct dual-reading, uint32_t only)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdint.h>
#include <stdio.h>
#include <time.h>
#include "../sdk/ml/sbp_ml.h"

#define L_MAX 512u

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(void) {
    uint8_t  l8[L_MAX], p8[L_MAX];
    uint16_t l16[L_MAX], p16[L_MAX], pm16[L_MAX];
    for (uint32_t i = 0u; i < L_MAX; i++) {
        l8[i]  = (uint8_t)(SBP_ML_SBP8_MSB + (i & 31u));
        l16[i] = (uint16_t)(SBP_ML_SBP16_MSB + (i & 255u));
    }

    int32_t b8 = 0, bm = 0, b16 = 0;
    const uint32_t ITERS = 500u;
    double t0 = now_ns();
    for (uint32_t r = 0u; r < ITERS; r++) sbp_ml_softmax_sbp8(l8, p8, L_MAX, &b8);
    double t8 = (now_ns() - t0) / (double)ITERS / 1e3;

    t0 = now_ns();
    for (uint32_t r = 0u; r < ITERS; r++) sbp_ml_softmax_sbp8_to_sbp16(l8, pm16, L_MAX, &bm);
    double tm = (now_ns() - t0) / (double)ITERS / 1e3;

    t0 = now_ns();
    for (uint32_t r = 0u; r < ITERS; r++) sbp_ml_softmax_sbp16(l16, p16, L_MAX, &b16);
    double t16 = (now_ns() - t0) / (double)ITERS / 1e3;

    printf("=== SBP-ML Softmax (L=%u, pure uint32_t, 0 exp(), 0 float) ===\n", L_MAX);
    printf("  SBP8 (3:5)        : %.2f us/call | p[0]=0x%02X p[end]=0x%02X | beta=%d\n", t8, p8[0], p8[L_MAX - 1u], b8);
    printf("  Mixed SBP8->SBP16 : %.2f us/call | p[0]=0x%04X p[end]=0x%04X | beta=%d\n", tm, pm16[0], pm16[L_MAX - 1u], bm);
    printf("  SBP16             : %.2f us/call | p[0]=0x%04X p[end]=0x%04X | beta=%d\n", t16, p16[0], p16[L_MAX - 1u], b16);
    return 0;
}
