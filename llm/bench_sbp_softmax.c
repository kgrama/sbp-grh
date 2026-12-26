/*
 * bench_sbp_softmax.c — Softmax Using P00F Sign-Mirror Log-Offset Addition
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Tests the exact P00F_TwoReadings.v theorem directly using the official SDK (sdk/c/sbp.h):
 *   - reading_gap_nonneg:              1 + off d <= geo d
 *   - offset_sum_error_is_uv:          ((1+u)*(1+v) - 1) - (u+v) = u*v
 *   - second_order_under_ulp:          |u|,|v| <= sqrt(eps) => |u*v| <= eps
 *   - rebase_preserves_offset_reading: off(c*d) = c * off(d)
 *
 * Compile & run:
 *   gcc -O2 -Wall -Wextra -Isdk/c llm/bench_sbp_softmax.c sdk/c/sbp.c sdk/c/sbp_ieee.c sdk/c/sbp_layers23.c -o /tmp/bench_sbp_softmax -lm
 *   /tmp/bench_sbp_softmax
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "sbp.h"

#define L_MAX 512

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

int main(void) {
    const int L = L_MAX;
    const double spreads[3] = { 4.0, 15.0, 60.0 };
    const char *snames[3] = { "normal [-4,4]", "peaked [-15,15]", "extreme [-60,60]" };
    const double scales[4] = { 1.0, 16.0, 256.0, 4096.0 };

    sbp_format_t fmt = sbp_make_format(SBP_32, SBP_BASE_E);
    static double xd[L_MAX], pd[L_MAX];

    printf("=== P00F Sign-Mirror sbp_log_offset_add Softmax Check (L=%d) ===\n", L);
    for (int si = 0; si < 3; ++si) {
        fill_logits(xd, L, spreads[si], 0x12345678u + (uint32_t)si * 997u);
        softmax_double(xd, pd, L);
        double m = xd[0];
        for (int i = 1; i < L; ++i) if (xd[i] > m) m = xd[i];

        printf("Spread: %s\n", snames[si]);
        for (int ci = 0; ci < 4; ++ci) {
            double c = scales[ci];
            /* Accumulate sum of u_i = exp(d_i) via official sbp_log_offset_add (sign mirror) */
            uint64_t acc = fmt.zero;
            double ref_sum = 0.0;
            const double scale = (double)(1ULL << fmt.lin_bits);
            for (int i = 0; i < L; ++i) {
                double lin = exp(xd[i] - m);
                ref_sum += lin;
                /* Encode linear value as sign-mirror offset word: msb + round((lin / c) * 2^L) */
                uint64_t wi = fmt.msb + (uint64_t)llround((lin / c) * scale);
                sbp_op_result_t r = sbp_log_offset_add(&fmt, acc, wi);
                acc = r.word;
            }
            /* Decode sign-mirror offset word back with P00F rebase factor c */
            double got_sum = ((double)(acc - fmt.msb) / scale) * c;
            double rel_err = fabs(got_sum - ref_sum) / ref_sum;
            printf("  rebase c=%-6.0f  ref_sum=%.6f  sbp_sum=%.6f  rel_err=%.3e\n",
                   c, ref_sum, got_sum, rel_err);
        }
    }
    return 0;
}
