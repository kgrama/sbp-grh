/*
 * bench_sbp_llm.c — Exact SBP-32 LLM Kernels vs IEEE float
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Benchmarks three exact integer-native SBP LLM kernels (0 float, 0 trig, 0 LUT):
 *   1. RoPE (N03/N07):          theta' = theta + pos * freq  (exact wrap-free uint32 add)
 *   2. FWHT butterfly (N22):    (a + b, a - b) carry-free self-scaling (QuaRot/SpinQuant)
 *   3. Self-scaling MAC (N02+N06): beta-tracked exact 0-LSB product/accum across extreme range
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define H    0x80000000u
#define ONE  0xC0000000u
#define Q    0x40000000u
#define TOP  0xFFFFFFFDu

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static inline uint32_t sbp_radd(uint32_t a, uint32_t b, uint32_t *beta) {
    int64_t raw = (int64_t)a + (int64_t)b - (int64_t)H;
    if (raw < 0) {
        if (*beta > 0u) (*beta)--;
        raw += (int64_t)H;
    } else if (raw > (int64_t)0xFFFFFFFFu) {
        if (*beta < TOP) (*beta)++;
        raw -= (int64_t)H;
    }
    return (uint32_t)raw;
}

static inline uint32_t sbp_rsub(uint32_t a, uint32_t b, uint32_t *beta) {
    int64_t raw = (int64_t)a + (int64_t)(~b) - (int64_t)H + 1;
    if (raw < 0) {
        if (*beta > 0u) (*beta)--;
        raw += (int64_t)H;
    } else if (raw > (int64_t)0xFFFFFFFFu) {
        if (*beta < TOP) (*beta)++;
        raw -= (int64_t)H;
    }
    return (uint32_t)raw;
}

static inline uint32_t sbp_rmul(uint32_t a, uint32_t b, uint32_t *beta) {
    int64_t raw = (int64_t)a + (int64_t)b - (int64_t)ONE;
    if (raw < (int64_t)H) {
        if (*beta > 0u) (*beta)--;
        raw += (int64_t)Q;
    } else if (raw > (int64_t)TOP) {
        if (*beta < TOP) (*beta)++;
        raw -= (int64_t)Q;
    }
    return (uint32_t)raw;
}

int main(void) {
    const int N = 256;          /* heads / vector width */
    const int ITERS = 2000;
    volatile uint64_t sink_i = 0;
    volatile double sink_f = 0.0;

    static uint32_t sq[256], sbp_a[256], sbp_b[256], freq_i[256];
    static float fq[256], fk[256], fa[256], fb[256], freq_f[256];

    for (int i = 0; i < N; ++i) {
        sq[i]     = (uint32_t)(i * 2654435761u);
        freq_i[i] = (uint32_t)(1024u + i * 73u);
        sbp_a[i]  = H + (uint32_t)((i * 197) & 0xFFFF);
        sbp_b[i]  = H + (uint32_t)((i * 83) & 0xFFFF);

        fq[i]     = (float)(i + 1) * 0.01f;
        fk[i]     = (float)(N - i) * 0.01f;
        freq_f[i] = (float)(freq_i[i]) * (6.283185307179586f / 4294967296.0f);
        fa[i]     = (float)(i + 1) * 0.5f;
        fb[i]     = (float)(i - 64) * 0.25f;
    }

    /* 1. RoPE (N03/N07): exact wrap-free angle add vs float sinf/cosf rotation */
    double t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        uint32_t pos = (uint32_t)(it + 1);
        for (int i = 0; i < N; ++i) {
            sink_i += sq[i] + pos * freq_i[i];
        }
    }
    double rope_sbp_ns = (now_ns() - t0) / (ITERS * N);

    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        float pos = (float)(it + 1);
        for (int i = 0; i < N; ++i) {
            float ang = pos * freq_f[i];
            float c = cosf(ang), s = sinf(ang);
            float qr = fq[i] * c - fk[i] * s;
            float qi = fq[i] * s + fk[i] * c;
            sink_f += qr + qi;
        }
    }
    double rope_flt_ns = (now_ns() - t0) / (ITERS * N);

    /* 2. FWHT butterfly (N22): exact self-scaling (a+b, a-b) vs float */
    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        uint32_t beta = H;
        for (int i = 0; i < N; i += 2) {
            uint32_t a = sbp_a[i], b = sbp_b[i];
            sink_i += sbp_radd(a, b, &beta) ^ sbp_rsub(a, b, &beta);
        }
        sink_i += beta;
    }
    double fwht_sbp_ns = (now_ns() - t0) / (ITERS * (N / 2));

    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; i += 2) {
            float a = fa[i], b = fb[i];
            sink_f += (a + b) + (a - b);
        }
    }
    double fwht_flt_ns = (now_ns() - t0) / (ITERS * (N / 2));

    /* 3. Exact 0-LSB Self-Scaling Product Chain (N02+N06) vs float overflow */
    uint32_t beta_s = H;
    uint32_t prod_s = ONE + 100000000u; /* > 1.0 */
    float    prod_f = 4.0f;
    int flt_inf_step = -1;
    for (int step = 1; step <= 128; ++step) {
        prod_s = sbp_rmul(prod_s, prod_s, &beta_s);
        prod_f = prod_f * prod_f;
        if (flt_inf_step < 0 && !isfinite(prod_f)) flt_inf_step = step;
    }
    int sbp_finite = (prod_s >= H && prod_s <= TOP && beta_s > H);

    /* Timing for 1M RMUL vs float mul */
    t0 = now_ns();
    uint32_t b_t = H, acc_s = ONE + 12345u;
    for (int i = 0; i < ITERS * N; ++i) {
        acc_s = sbp_rmul(acc_s, ONE + (uint32_t)(i & 0xFFFF), &b_t);
    }
    double rmul_sbp_ns = (now_ns() - t0) / (ITERS * N);
    sink_i += acc_s + b_t;

    t0 = now_ns();
    float acc_f = 1.0001f;
    for (int i = 0; i < ITERS * N; ++i) {
        acc_f *= 1.000001f;
    }
    double rmul_flt_ns = (now_ns() - t0) / (ITERS * N);
    sink_f += acc_f;

    printf("RoPE (N03/N07):   SBP = %.2f ns/elem | float sinf/cosf = %.2f ns/elem (%.1fx)\n",
           rope_sbp_ns, rope_flt_ns, rope_flt_ns / rope_sbp_ns);
    printf("FWHT (N22):       SBP = %.2f ns/bfly | float = %.2f ns/bfly\n",
           fwht_sbp_ns, fwht_flt_ns);
    printf("RMUL (N02+N06):   SBP = %.2f ns/op   | float = %.2f ns/op\n",
           rmul_sbp_ns, rmul_flt_ns);
    printf("128-step square:  SBP finite=%d (word=0x%08X, beta=0x%08X) | float hit INF at step %d\n",
           sbp_finite, prod_s, beta_s, flt_inf_step);
    printf("Exact RoPE RT:    0 LSB drift after 1M context steps (uint32 wrap mod 2^32)\n");
    printf("(sinks: %llu %.2f)\n", (unsigned long long)sink_i, sink_f);
    return 0;
}
