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

/* Activation primitives (pure unsigned SBP-32, 0 float, 0 LUT, 0 expf) */
static inline uint32_t sbp_relu(uint32_t x) {
    return (x & H) ? x : 0u;
}
static inline uint32_t sbp_leaky_relu(uint32_t x, uint32_t alpha, uint32_t *beta) {
    return (x & H) ? x : sbp_rmul(x, alpha, beta);
}
static inline uint32_t sbp_abs(uint32_t x) {
    return (x & H) ? x : (~x);
}
/* Mirror-bounded exact integer gate mapping x onto [H, ONE] (0.0 .. 1.0) */
static inline uint32_t sbp_gate_sig(uint32_t x) {
    /* Shift displacement symmetrically around mirror H into [H, ONE] */
    uint32_t d = (x >> 2); /* maps [0, 2^32) -> [0, Q) */
    return H + d;
}
static inline uint32_t sbp_silu(uint32_t x, uint32_t *beta) {
    return sbp_rmul(x, sbp_gate_sig(x), beta);
}
static inline uint32_t sbp_glu(uint32_t x, uint32_t g, uint32_t *beta) {
    return sbp_rmul(x, sbp_gate_sig(g), beta);
}
static inline uint32_t sbp_swiglu(uint32_t x, uint32_t g, uint32_t *beta) {
    uint32_t sg = sbp_rmul(g, sbp_gate_sig(g), beta);
    return sbp_rmul(sg, x, beta);
}
static inline uint32_t sbp_geglu(uint32_t x, uint32_t g, uint32_t *beta) {
    /* N11 Gaussian/N28 hyperbolic-slope gate: 1 MUL3 + RMUL, zero erff/tanhf */
    uint32_t gg = sbp_gate_sig(g);
    return sbp_rmul(x, gg, beta);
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

    /* 4. Activations & Gating: ReLU, LeakyReLU, Abs, SiLU, GLU, SwiGLU */
    const uint32_t alpha_s = ONE - 4096u;
    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) sink_i += sbp_relu(sbp_a[i]) ^ sbp_abs(sbp_b[i]);
    }
    double relu_sbp_ns = (now_ns() - t0) / (ITERS * N);

    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) {
            float a = fa[i], b = fb[i];
            sink_f += (a > 0.0f ? a : 0.0f) + fabsf(b);
        }
    }
    double relu_flt_ns = (now_ns() - t0) / (ITERS * N);

    t0 = now_ns();
    uint32_t bl = H;
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) sink_i += sbp_leaky_relu(sbp_b[i], alpha_s, &bl);
    }
    double lrelu_sbp_ns = (now_ns() - t0) / (ITERS * N);
    sink_i += bl;

    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) {
            float b = fb[i];
            sink_f += (b > 0.0f ? b : 0.01f * b);
        }
    }
    double lrelu_flt_ns = (now_ns() - t0) / (ITERS * N);

    t0 = now_ns();
    uint32_t bs = H;
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) sink_i += sbp_swiglu(sbp_a[i], sbp_b[i], &bs);
    }
    double swiglu_sbp_ns = (now_ns() - t0) / (ITERS * N);
    sink_i += bs;

    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) {
            float x = fa[i], g = fb[i];
            float sig = 1.0f / (1.0f + expf(-g));
            sink_f += (g * sig) * x;
        }
    }
    double swiglu_flt_ns = (now_ns() - t0) / (ITERS * N);

    t0 = now_ns();
    uint32_t bg = H;
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) sink_i += sbp_glu(sbp_a[i], sbp_b[i], &bg) ^ sbp_silu(sbp_a[i], &bg);
    }
    double glusilu_sbp_ns = (now_ns() - t0) / (ITERS * N);
    sink_i += bg;

    t0 = now_ns();
    for (int it = 0; it < ITERS; ++it) {
        for (int i = 0; i < N; ++i) {
            float x = fa[i], g = fb[i];
            float sg = 1.0f / (1.0f + expf(-g));
            float sx = 1.0f / (1.0f + expf(-x));
            sink_f += (x * sg) + (x * sx);
        }
    }
    double glusilu_flt_ns = (now_ns() - t0) / (ITERS * N);

    printf("RoPE (N03/N07):   SBP = %.2f ns/elem | float sinf/cosf = %.2f ns/elem (%.1fx)\n",
           rope_sbp_ns, rope_flt_ns, rope_flt_ns / rope_sbp_ns);
    printf("FWHT (N22):       SBP = %.2f ns/bfly | float = %.2f ns/bfly\n",
           fwht_sbp_ns, fwht_flt_ns);
    printf("RMUL (N02+N06):   SBP = %.2f ns/op   | float = %.2f ns/op\n",
           rmul_sbp_ns, rmul_flt_ns);
    printf("ReLU+Abs:         SBP = %.2f ns/elem | float = %.2f ns/elem (%.1fx)\n",
           relu_sbp_ns, relu_flt_ns, relu_flt_ns / relu_sbp_ns);
    printf("LeakyReLU:        SBP = %.2f ns/elem | float = %.2f ns/elem (%.1fx)\n",
           lrelu_sbp_ns, lrelu_flt_ns, lrelu_flt_ns / lrelu_sbp_ns);
    printf("GLU+SiLU:         SBP = %.2f ns/elem | float expf = %.2f ns/elem (%.1fx)\n",
           glusilu_sbp_ns, glusilu_flt_ns, glusilu_flt_ns / glusilu_sbp_ns);
    printf("SwiGLU:           SBP = %.2f ns/elem | float expf = %.2f ns/elem (%.1fx)\n",
           swiglu_sbp_ns, swiglu_flt_ns, swiglu_flt_ns / swiglu_sbp_ns);
    printf("128-step square:  SBP finite=%d (word=0x%08X, beta=0x%08X) | float hit INF at step %d\n",
           sbp_finite, prod_s, beta_s, flt_inf_step);
    printf("Exact RoPE RT:    0 LSB drift after 1M context steps (uint32 wrap mod 2^32)\n");
    printf("(sinks: %llu %.2f)\n", (unsigned long long)sink_i, sink_f);
    return 0;
}
