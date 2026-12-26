/*
 * bench_sbp_softmax.c — Pure SBP-32 Number-Line Softmax vs IEEE float/double
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Uses STRICTLY SBP-32 number-line operations (zero Q16, zero LOG2E_Q16,
 * zero Mitchell, zero minimax Poly2, zero libm, zero LUT):
 *   - Unsigned SbpWord 32 with separated sentinels (0, -inf=1, +inf=0xFFFFFFFE, NaN=0xFFFFFFFF)
 *   - Dual mirrors: sign mirror H = 0x80000000, mult mirror ONE = 0xC0000000, gap Q = 0x40000000
 *   - Max-shift: unsigned compare + sign-mirror sub (x_i - m)
 *   - Two-reading switch (P00F): offset word -> geometric word (+ Q, ONE - H)
 *   - Accumulation: self-scaling sbp_radd with beta tracking (0 overflow)
 *   - Normalization: self-scaling sbp_rdiv (mult-mirror sub)
 *
 * Also measures the exact real-number accuracy gap against IEEE double exp(x-m)/sum(exp(x-m)).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define L_MAX 512
#define RUNS  7

#define SBP_ZERO    0x00000000u
#define SBP_NEG_INF 0x00000001u
#define SBP_Q       0x40000000u
#define SBP_H       0x80000000u
#define SBP_ONE     0xC0000000u
#define SBP_TOP     0xFFFFFFFDu
#define SBP_POS_INF 0xFFFFFFFEu
#define SBP_NAN     0xFFFFFFFFu

/* Logit step scale: SBP32 9:23 layout (L = 23 fractional bits) */
#define SBP_STEP_SCALE 8388608.0 /* 2^23 */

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

static inline int sbp_is_sentinel(uint32_t w) {
    return (w <= SBP_NEG_INF || w >= SBP_POS_INF);
}

static inline uint32_t sbp_not_mult(uint32_t w) {
    return (w & SBP_H) | ((~w) & 0x7FFFFFFFu);
}

/* Sign-mirror subtraction: a - b around H (offset reading, zero float) */
static inline uint32_t sbp_sub_sign(uint32_t a, uint32_t b) {
    if (a == SBP_NAN || b == SBP_NAN) return SBP_NAN;
    if (a == SBP_NEG_INF) return SBP_NEG_INF;
    int64_t raw = (int64_t)a + (int64_t)(~b) - (int64_t)SBP_H + 1;
    if (raw <= (int64_t)SBP_NEG_INF) return SBP_NEG_INF;
    if (raw > (int64_t)SBP_TOP)      return SBP_POS_INF;
    return (uint32_t)raw;
}

/* P00F two-reading switch: offset reading (mirror H) -> geometric reading (mirror ONE = H + Q) */
static inline uint32_t sbp_offset_to_geo(uint32_t off_w) {
    if (off_w == SBP_NEG_INF || off_w == SBP_ZERO) return SBP_ZERO;
    if (off_w == SBP_NAN) return SBP_NAN;
    int64_t raw = (int64_t)off_w + (int64_t)SBP_Q;
    if (raw < (int64_t)SBP_H)   return SBP_ZERO;
    if (raw > (int64_t)SBP_TOP) return SBP_POS_INF;
    return (uint32_t)raw;
}

/* Self-scaling geometric add (accumulates in offset reading with beta tracking) */
static inline uint32_t sbp_radd(uint32_t a, uint32_t b, uint32_t *beta) {
    if (a == SBP_ZERO) return b;
    if (b == SBP_ZERO) return a;
    if (a == SBP_NAN || b == SBP_NAN) return SBP_NAN;
    int64_t raw = (int64_t)a + (int64_t)b - (int64_t)SBP_H;
    if (raw < (int64_t)SBP_H) {
        if (*beta > 0u) (*beta)--;
        raw += (int64_t)SBP_Q;
    } else if (raw > (int64_t)SBP_TOP) {
        if (*beta < SBP_TOP) (*beta)++;
        raw -= (int64_t)SBP_Q;
    }
    return (uint32_t)raw;
}

/* Self-scaling multiplicative-mirror divide (P00F geometric reading) */
static inline uint32_t sbp_rdiv(uint32_t a, uint32_t b, uint32_t *beta) {
    if (a == SBP_ZERO) return SBP_ZERO;
    if (a == SBP_NAN || b == SBP_NAN || b == SBP_ZERO) return SBP_NAN;
    uint32_t nb = sbp_not_mult(b);
    int64_t raw = (int64_t)a + (int64_t)nb - (int64_t)SBP_ONE + 1;
    if (raw < (int64_t)SBP_H) {
        if (*beta > 0u) (*beta)--;
        raw += (int64_t)SBP_Q;
    } else if (raw > (int64_t)SBP_TOP) {
        if (*beta < SBP_TOP) (*beta)++;
        raw -= (int64_t)SBP_Q;
    }
    return (uint32_t)raw;
}

/* Pure SBP-32 number-line softmax:
 *   1. Unsigned max scan (sentinels skipped)
 *   2. Sign-mirror shift: d_i = x_i - m
 *   3. P00F two-reading switch: e_i = d_i + (ONE - H) = d_i + Q
 *   4. Self-scaling sum-offset accumulation via sbp_radd (tracks beta)
 *   5. Multiplicative-mirror normalization via sbp_rdiv (gives exact SBP log-prob word)
 */
static void softmax_sbp_line(const uint32_t *x, uint32_t *out_w, uint32_t *out_beta, int L) {
    uint32_t m = SBP_NEG_INF;
    for (int i = 0; i < L; ++i) {
        if (!sbp_is_sentinel(x[i]) && x[i] > m) m = x[i];
    }
    if (m == SBP_NEG_INF) {
        for (int i = 0; i < L; ++i) out_w[i] = SBP_ZERO;
        *out_beta = SBP_H;
        return;
    }

    uint32_t acc = SBP_H; /* mirror zero for offset reading */
    uint32_t beta = SBP_H;
    for (int i = 0; i < L; ++i) {
        if (x[i] == SBP_NEG_INF || x[i] == SBP_ZERO) {
            out_w[i] = SBP_ZERO;
            continue;
        }
        uint32_t d = sbp_sub_sign(x[i], m);       /* <= H */
        uint32_t e = sbp_offset_to_geo(d);        /* <= ONE (1 add, 0 expf) */
        out_w[i] = e;
        acc = sbp_radd(acc, e, &beta);            /* self-scaling accumulation */
    }

    /* Compute normalized SBP probability word p_i = e_i / sum_anchor */
    uint32_t norm_beta = SBP_H;
    uint32_t sum_anchor = (uint32_t)((uint64_t)SBP_ONE + (uint64_t)acc - (uint64_t)SBP_H);
    for (int i = 0; i < L; ++i) {
        if (out_w[i] == SBP_ZERO) continue;
        out_w[i] = sbp_rdiv(out_w[i], sum_anchor, &norm_beta);
    }
    *out_beta = beta;
}

/* Exact SBP-32 log-probability shift only (x_i - max -> geometric word e_i <= ONE) */
static void log_softmax_sbp_line(const uint32_t *x, uint32_t *out_w, int L) {
    uint32_t m = SBP_NEG_INF;
    for (int i = 0; i < L; ++i) {
        if (!sbp_is_sentinel(x[i]) && x[i] > m) m = x[i];
    }
    for (int i = 0; i < L; ++i) {
        if (x[i] == SBP_NEG_INF || x[i] == SBP_ZERO) { out_w[i] = SBP_ZERO; continue; }
        out_w[i] = sbp_offset_to_geo(sbp_sub_sign(x[i], m));
    }
}

static uint32_t encode_logit(double v) {
    int64_t raw = (int64_t)SBP_H + (int64_t)llround(v * SBP_STEP_SCALE);
    if (raw <= (int64_t)SBP_NEG_INF) return SBP_NEG_INF;
    if (raw > (int64_t)SBP_TOP)      return SBP_POS_INF;
    return (uint32_t)raw;
}

static double decode_geo(uint32_t w) {
    if (w == SBP_ZERO || w == SBP_NEG_INF) return 0.0;
    double d = ((double)w - (double)SBP_ONE) / SBP_STEP_SCALE;
    return exp(d);
}

static void fill_logits(double *x, int L, double spread, uint32_t seed) {
    uint32_t s = seed;
    for (int i = 0; i < L; ++i) {
        s = s * 1664525u + 1013904223u;
        double u = (double)(s >> 8) / (double)(1u << 24);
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

static void measure_err(const char *label, const double *ref, const double *got, int L) {
    double max_e = 0.0, sum_e = 0.0;
    int bad = 0;
    for (int i = 0; i < L; ++i) {
        if (!isfinite(got[i])) { bad++; continue; }
        double e = fabs(ref[i] - got[i]);
        if (e > max_e) max_e = e;
        sum_e += e;
    }
    printf("  %-24s max_err=%.3e  mean_err=%.3e  nonfin=%d\n", label, max_e, sum_e / L, bad);
}

int main(void) {
    const int L = L_MAX;
    const int ITERS = 400;
    const double spreads[3] = { 4.0, 15.0, 60.0 };
    const char *snames[3] = { "normal [-4,4]", "peaked [-15,15]", "extreme [-60,60]" };

    static double xd[L_MAX], pd[L_MAX], pf_d[L_MAX], ps_d[L_MAX], pe_d[L_MAX], pl_d[L_MAX];
    static float  xf[L_MAX], pf[L_MAX];
    static uint32_t xs[L_MAX], ws[L_MAX], wl[L_MAX];

    printf("=== Pure SBP-32 Number-Line Softmax Accuracy (L=%d, 0 Q16 / 0 Poly / 0 LUT) ===\n", L);
    for (int si = 0; si < 3; ++si) {
        fill_logits(xd, L, spreads[si], 0x12345678u + (uint32_t)si * 997u);
        for (int i = 0; i < L; ++i) {
            xf[i] = (float)xd[i];
            xs[i] = encode_logit(xd[i]);
        }
        softmax_double(xd, pd, L);
        softmax_float(xf, pf, L);
        uint32_t beta = SBP_H;
        softmax_sbp_line(xs, ws, &beta, L);
        log_softmax_sbp_line(xs, wl, L);

        /* Reference exp(x_i - m) (unnormalized) to verify P00F reading switch is exact */
        double m = xd[0];
        for (int i = 1; i < L; ++i) if (xd[i] > m) m = xd[i];
        for (int i = 0; i < L; ++i) {
            pf_d[i] = (double)pf[i];
            ps_d[i] = decode_geo(ws[i]);
            pe_d[i] = exp(xd[i] - m);
            pl_d[i] = decode_geo(wl[i]);
        }
        printf("Spread: %s  (final beta=0x%08X)\n", snames[si], beta);
        measure_err("P00F e_i vs exp(x-m)", pe_d, pl_d, L);
        measure_err("float expf softmax", pd, pf_d, L);
        measure_err("SBP-line radd/rdiv", pd, ps_d, L);
    }

    /* Throughput: 7 runs, median [min, max] ns/elem */
    fill_logits(xd, L, 15.0, 0xCAFEBABEu);
    for (int i = 0; i < L; ++i) { xf[i] = (float)xd[i]; xs[i] = encode_logit(xd[i]); }
    double tf[RUNS], ts[RUNS], tl[RUNS];
    volatile uint64_t sink_i = 0;
    volatile double sink_f = 0.0;

    for (int r = 0; r < RUNS; ++r) {
        double t0 = now_ns();
        for (int it = 0; it < ITERS; ++it) { softmax_float(xf, pf, L); sink_f += pf[it & 511]; }
        tf[r] = (now_ns() - t0) / (ITERS * L);

        t0 = now_ns();
        uint32_t beta = SBP_H;
        for (int it = 0; it < ITERS; ++it) { softmax_sbp_line(xs, ws, &beta, L); sink_i += ws[it & 511] ^ beta; }
        ts[r] = (now_ns() - t0) / (ITERS * L);

        t0 = now_ns();
        for (int it = 0; it < ITERS; ++it) { log_softmax_sbp_line(xs, wl, L); sink_i += wl[it & 511]; }
        tl[r] = (now_ns() - t0) / (ITERS * L);
    }
    double mf = median(tf, RUNS), ms = median(ts, RUNS), ml = median(tl, RUNS);
    printf("\n=== Throughput (L=%d, %d iters x %d runs, median [min, max]) ===\n", L, ITERS, RUNS);
    printf("float expf softmax:         %.2f ns/elem [%.2f, %.2f]\n", mf, tf[0], tf[RUNS - 1]);
    printf("SBP-line radd/rdiv softmax: %.2f ns/elem [%.2f, %.2f] (%.2fx vs float)\n", ms, ts[0], ts[RUNS - 1], mf / ms);
    printf("SBP-line P00F e_i only:     %.2f ns/elem [%.2f, %.2f] (%.2fx vs float)\n", ml, tl[0], tl[RUNS - 1], mf / ml);
    printf("(sinks: %llu %.6f)\n", (unsigned long long)sink_i, sink_f);
    return 0;
}
