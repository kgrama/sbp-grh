/*
 * bench_sbp_softmax.c — Softmax / Attention Normalization Benchmark
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Honestly evaluates what happens when crossing from SBP's log domain back to
 * linear probabilities for attention softmax:
 *   - Reference: double IEEE-754 exp(x - max) / sum(exp(x - max))
 *   - Baseline:  float  IEEE-754 expf(x - max) / sum(expf(x - max))
 *   - SBP-32 (log-domain shift only): exact x_i - max (0 float, 0 expf, 0 error)
 *   - SBP-32 integer Softmax (Q16, 0 float, 0 libm, 0 LUT):
 *       * Mitchell 2^f ≈ 1 + f          (pure shift + add)
 *       * Poly2    2^f ≈ 1 + f*(c1+f*c2) (Q16 Horner, 2 int muls, 0 LUT)
 *
 * Reports: max abs err, mean abs err, KL(ref || approx), sum-to-1 err, NaN/Inf,
 * and 7-run median + [min, max] ns/elem across normal, peaked, and extreme logits.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define L_MAX 512
#define RUNS  7

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static double median(double *arr, int n) {
    qsort(arr, (size_t)n, sizeof(double), cmp_double);
    return arr[n / 2];
}

/* Q16.16 fixed-point representation of logit x in natural-log units.
 * log2(e) ≈ 1.4426950408889634 -> Q16: 94548 */
#define Q16_ONE   65536
#define LOG2E_Q16 94548

/* Convert natural-log delta d <= 0 (in Q16) to Q16 probability weight in [0, 65536].
 * Mode 0: Mitchell linear 2^f ≈ 1 + f (zero mul, shift+add only).
 * Mode 1: Q16 2nd-order minimax poly for 2^f on [0, 1):
 *         2^f ≈ 1 + f * (0.6597 + f * 0.3403) -> exact at f=0 and f=1.
 *         Wait: better minimax on [0,1]: c1=0.695146 (45557), c2=0.227564 (14914),
 *         c3=0.077290 (5065) or simple 2-term c1=0.6563 (43011), c2=0.3437 (22525).
 */
static inline uint32_t sbp_exp_q16_mitchell(int32_t d_q16) {
    int64_t t = ((int64_t)d_q16 * (int64_t)LOG2E_Q16) >> 16; /* <= 0, Q16 */
    int32_t sh = (int32_t)((-t) >> 16);
    if (sh >= 16) return 0u;
    uint32_t frac = (uint32_t)(((-t) & 0xFFFF) ? (Q16_ONE - ((-t) & 0xFFFF)) : Q16_ONE);
    /* Wait: t = -k - r => 2^t = 2^(-k-1) * 2^(1-r) when r > 0 */
    if ((-t) & 0xFFFF) {
        sh += 1;
        if (sh >= 16) return 0u;
        return (Q16_ONE + frac) >> sh;
    }
    return (uint32_t)(Q16_ONE >> sh);
}

static inline uint32_t sbp_exp_q16_poly2(int32_t d_q16) {
    /* 2^t for t <= 0: write t = -n + f with n >= 0 integer, f in [0, 1).
     * 2^f ≈ 1 + f*(0.6563 + 0.3437*f) in Q16 (2 int muls, 0 LUT, 0 libm) */
    int64_t t = ((int64_t)d_q16 * (int64_t)LOG2E_Q16) >> 16;
    if (t >= 0) return (uint32_t)Q16_ONE;
    uint32_t mag = (uint32_t)(-t);
    uint32_t n = mag >> 16;
    uint32_t r = mag & 0xFFFFu;
    if (r == 0u) {
        return (n >= 16u) ? 0u : (uint32_t)(Q16_ONE >> n);
    }
    n += 1u;
    if (n >= 16u) return 0u;
    uint32_t f = (uint32_t)Q16_ONE - r; /* in [1, 65535] */
    uint32_t inner = 43011u + ((f * 22525u) >> 16);
    uint32_t val = (uint32_t)Q16_ONE + ((f * inner) >> 16);
    return val >> n;
}

static void fill_logits(double *x, int L, double spread, uint32_t seed) {
    uint32_t s = seed;
    for (int i = 0; i < L; ++i) {
        s = s * 1664525u + 1013904223u;
        double u = (double)(s >> 8) / (double)(1u << 24); /* [0, 1) */
        x[i] = (u * 2.0 - 1.0) * spread;
    }
}

static void softmax_double(const double *x, double *p, int L) {
    double m = x[0];
    for (int i = 1; i < L; ++i) if (x[i] > m) m = x[i];
    double s = 0.0;
    for (int i = 0; i < L; ++i) { p[i] = exp(x[i] - m); s += p[i]; }
    double inv = 1.0 / s;
    for (int i = 0; i < L; ++i) p[i] *= inv;
}

static void softmax_float(const float *x, float *p, int L) {
    float m = x[0];
    for (int i = 1; i < L; ++i) if (x[i] > m) m = x[i];
    float s = 0.0f;
    for (int i = 0; i < L; ++i) { p[i] = expf(x[i] - m); s += p[i]; }
    float inv = 1.0f / s;
    for (int i = 0; i < L; ++i) p[i] *= inv;
}

static void softmax_sbp_q16(const int32_t *x, uint32_t *p, int L, int mode) {
    int32_t m = x[0];
    for (int i = 1; i < L; ++i) if (x[i] > m) m = x[i];
    uint64_t s = 0;
    if (mode == 0) {
        for (int i = 0; i < L; ++i) {
            uint32_t w = sbp_exp_q16_mitchell(x[i] - m);
            p[i] = w;
            s += w;
        }
    } else {
        for (int i = 0; i < L; ++i) {
            uint32_t w = sbp_exp_q16_poly2(x[i] - m);
            p[i] = w;
            s += w;
        }
    }
    if (s == 0u) return;
    /* Normalize into Q16 probability [0, 65536] */
    for (int i = 0; i < L; ++i) {
        p[i] = (uint32_t)(((uint64_t)p[i] * (uint64_t)Q16_ONE) / s);
    }
}

static void measure_err(const char *label, const double *ref, const double *got, int L) {
    double max_e = 0.0, sum_e = 0.0, kl = 0.0, sum_p = 0.0;
    int bad = 0;
    for (int i = 0; i < L; ++i) {
        if (!isfinite(got[i])) { bad++; continue; }
        double e = fabs(ref[i] - got[i]);
        if (e > max_e) max_e = e;
        sum_e += e;
        sum_p += got[i];
        if (ref[i] > 1e-15 && got[i] > 1e-15) {
            kl += ref[i] * log(ref[i] / got[i]);
        }
    }
    printf("  %-20s max_err=%.3e  mean_err=%.3e  KL=%.3e  sum_err=%.3e  nonfin=%d\n",
           label, max_e, sum_e / L, kl, fabs(sum_p - 1.0), bad);
}

int main(void) {
    const int L = L_MAX;
    const int ITERS = 400;
    const double spreads[3] = { 4.0, 15.0, 60.0 };
    const char *snames[3] = { "normal [-4,4]", "peaked [-15,15]", "extreme [-60,60]" };

    static double xd[L_MAX], pd[L_MAX], pf_d[L_MAX], pm_d[L_MAX], pp_d[L_MAX];
    static float  xf[L_MAX], pf[L_MAX];
    static int32_t xq[L_MAX];
    static uint32_t pm[L_MAX], pp[L_MAX];

    printf("=== SBP Softmax / Log-Sum-Exp Accuracy (L=%d, vs double ref) ===\n", L);
    for (int si = 0; si < 3; ++si) {
        fill_logits(xd, L, spreads[si], 0x12345678u + (uint32_t)si * 997u);
        for (int i = 0; i < L; ++i) {
            xf[i] = (float)xd[i];
            xq[i] = (int32_t)llround(xd[i] * (double)Q16_ONE);
        }
        softmax_double(xd, pd, L);
        softmax_float(xf, pf, L);
        softmax_sbp_q16(xq, pm, L, 0);
        softmax_sbp_q16(xq, pp, L, 1);
        for (int i = 0; i < L; ++i) {
            pf_d[i] = (double)pf[i];
            pm_d[i] = (double)pm[i] / (double)Q16_ONE;
            pp_d[i] = (double)pp[i] / (double)Q16_ONE;
        }
        printf("Spread: %s\n", snames[si]);
        measure_err("float expf", pd, pf_d, L);
        measure_err("SBP Q16 Mitchell", pd, pm_d, L);
        measure_err("SBP Q16 Poly2", pd, pp_d, L);
    }

    /* Throughput: 7 runs, report median [min, max] ns/elem */
    fill_logits(xd, L, 15.0, 0xCAFEBABEu);
    for (int i = 0; i < L; ++i) {
        xf[i] = (float)xd[i];
        xq[i] = (int32_t)llround(xd[i] * (double)Q16_ONE);
    }
    double tf[RUNS], tm[RUNS], tp[RUNS];
    volatile uint64_t sink_i = 0;
    volatile double sink_f = 0.0;

    for (int r = 0; r < RUNS; ++r) {
        double t0 = now_ns();
        for (int it = 0; it < ITERS; ++it) { softmax_float(xf, pf, L); sink_f += pf[it & 511]; }
        tf[r] = (now_ns() - t0) / (ITERS * L);

        t0 = now_ns();
        for (int it = 0; it < ITERS; ++it) { softmax_sbp_q16(xq, pm, L, 0); sink_i += pm[it & 511]; }
        tm[r] = (now_ns() - t0) / (ITERS * L);

        t0 = now_ns();
        for (int it = 0; it < ITERS; ++it) { softmax_sbp_q16(xq, pp, L, 1); sink_i += pp[it & 511]; }
        tp[r] = (now_ns() - t0) / (ITERS * L);
    }
    double mf = median(tf, RUNS), mm = median(tm, RUNS), mp = median(tp, RUNS);
    printf("\n=== Throughput (L=%d, %d iters x %d runs, median [min, max]) ===\n", L, ITERS, RUNS);
    printf("float expf softmax:       %.2f ns/elem [%.2f, %.2f]\n", mf, tf[0], tf[RUNS - 1]);
    printf("SBP Q16 Mitchell softmax: %.2f ns/elem [%.2f, %.2f] (%.2fx vs float)\n", mm, tm[0], tm[RUNS - 1], mf / mm);
    printf("SBP Q16 Poly2 softmax:    %.2f ns/elem [%.2f, %.2f] (%.2fx vs float)\n", mp, tp[0], tp[RUNS - 1], mf / mp);
    printf("(sinks: %llu %.6f)\n", (unsigned long long)sink_i, sink_f);
    return 0;
}
