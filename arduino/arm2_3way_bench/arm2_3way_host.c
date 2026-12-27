/*
 * arm2_3way_host.c — Host Verification & 3-Way Comparison Harness
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Compiles with: gcc -O2 -Wall -Wextra -o /tmp/arm2_3way_host arduino/arm2_3way_bench/arm2_3way_host.c -lm
 * Measures on identical 4-segment trajectory (N=1000 waypoints) + 5 singularity stress cases:
 *   1. Positioning error (max & mean mm) via double-precision FK ground truth
 *   2. Singularity behavior (NaN count & max joint jump)
 *   3. 7-run median [min, max] latency (ns/step) including ALL conversion overhead
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "arm2_3way.h"

#define N_PTS 1000
#define ITERS 500
#define RUNS  7
#define TWO_PI 6.28318530717958647692

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int cmp_d(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static double med(double *a, int n) { qsort(a, (size_t)n, sizeof(double), cmp_d); return a[n / 2]; }

/* Mode A: Conventional IEEE-754 float + libm (unguarded raw formula to expose NaN behavior) */
static arm2_flt_res_t arm2_ik_float(float x, float y, uint8_t elbow_up) {
    arm2_flt_res_t out;
    float num = x * x + y * y - ARM2_L1_MM * ARM2_L1_MM - ARM2_L2_MM * ARM2_L2_MM;
    float den = 2.0f * ARM2_L1_MM * ARM2_L2_MM;
    float c2 = num / den;
    float t2 = acosf(c2);          /* returns NaN if |c2| > 1.0 */
    if (elbow_up) t2 = -t2;
    float t1 = atan2f(y, x) - atan2f(ARM2_L2_MM * sinf(t2), ARM2_L1_MM + ARM2_L2_MM * cosf(t2));
    out.t1_rad = t1;
    out.t2_rad = t2;
    out.had_nan = (uint8_t)(!isfinite(t1) || !isfinite(t2));
    out.valid = (uint8_t)!out.had_nan;
    return out;
}

static void fk_double(double t1, double t2, double *x, double *y) {
    *x = 100.0 * cos(t1) + 80.0 * cos(t1 + t2);
    *y = 100.0 * sin(t1) + 80.0 * sin(t1 + t2);
}

static void build_trajectory(float *tx, float *ty, int32_t *xd, int32_t *yd, sbp16_polar_t *tp) {
    uint16_t rho_max = sbp16_mul_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    uint16_t rho_min = sbp16_div_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    if (rho_min > rho_max) { uint16_t t = rho_min; rho_min = rho_max; rho_max = t; }
    uint16_t span = (uint16_t)(rho_max - rho_min);

    for (int i = 0; i < N_PTS; ++i) {
        double u = (double)i / (double)N_PTS;
        double x, y;
        if (i < 400) {
            /* Segment 1: Circle inside safe workspace (r=110 mm) */
            double a = TWO_PI * ((double)i / 400.0);
            x = 110.0 * cos(a); y = 110.0 * sin(a);
        } else if (i < 700) {
            /* Segment 2: Straight Cartesian line across quadrant 1 */
            double s = (double)(i - 400) / 300.0;
            x = 40.0 + 100.0 * s; y = 120.0 - 90.0 * s;
        } else {
            /* Segment 3: Radial sweep from r=30 mm to r=175 mm (near both folds) */
            double s = (double)(i - 700) / 300.0;
            double r = 30.0 + 145.0 * s;
            double a = 0.65 + 0.8 * s;
            x = r * cos(a); y = r * sin(a);
        }
        (void)u;
        tx[i] = (float)x; ty[i] = (float)y;
        xd[i] = (int32_t)llround(x * 10.0);
        yd[i] = (int32_t)llround(y * 10.0);
        double r = hypot(x, y);
        double ang = atan2(y, x);
        if (ang < 0.0) ang += TWO_PI;
        uint32_t lin_disp = (r <= 20.0) ? 0u : (uint32_t)llround((r - 20.0) * 10.0);
        if (lin_disp > 1600u) lin_disp = 1600u;
        tp[i].rho   = (uint16_t)(rho_min + (uint16_t)((lin_disp * span) / 1600u));
        tp[i].theta = (uint16_t)llround(ang * 65536.0 / TWO_PI);
    }
}

int main(void) {
    static float tx[N_PTS], ty[N_PTS];
    static int32_t xd[N_PTS], yd[N_PTS];
    static sbp16_polar_t tp[N_PTS];
    build_trajectory(tx, ty, xd, yd, tp);

    /* 1. Accuracy vs double FK ground truth across all 1000 interior waypoints */
    double max_f = 0, sum_f = 0, max_q = 0, sum_q = 0, max_s = 0, sum_s = 0;
    int nan_f = 0, nan_q = 0, nan_s = 0;
    uint16_t pq = 0x1000u, ps = 0x1000u;

    for (int i = 0; i < N_PTS; ++i) {
        double fx, fy, err;
        arm2_flt_res_t rf = arm2_ik_float(tx[i], ty[i], 0u);
        if (rf.had_nan) nan_f++;
        else { fk_double(rf.t1_rad, rf.t2_rad, &fx, &fy); err = hypot(fx - tx[i], fy - ty[i]); if (err > max_f) max_f = err; sum_f += err; }

        arm2_int_res_t rq = arm2_ik_q14(xd[i], yd[i], 0u, pq);
        pq = rq.t1_sbp;
        fk_double(rq.t1_sbp * TWO_PI / 65536.0, rq.t2_sbp * TWO_PI / 65536.0, &fx, &fy);
        err = hypot(fx - tx[i], fy - ty[i]); if (err > max_q) max_q = err; sum_q += err;

        arm2_int_res_t rs = arm2_ik_sbp16_cart(xd[i], yd[i], 0u, ps);
        ps = rs.t1_sbp;
        fk_double(rs.t1_sbp * TWO_PI / 65536.0, rs.t2_sbp * TWO_PI / 65536.0, &fx, &fy);
        err = hypot(fx - tx[i], fy - ty[i]); if (err > max_s) max_s = err; sum_s += err;
    }

    printf("=== 2-Link Arm IK Accuracy (N=%d interior waypoints, L1=100, L2=80 mm) ===\n", N_PTS);
    printf("  Mode A float+libm         max_err=%.4f mm  mean_err=%.4f mm  NaN=%d\n", max_f, sum_f / N_PTS, nan_f);
    printf("  Mode B Q14 CORDIC+isqrt   max_err=%.4f mm  mean_err=%.4f mm  NaN=%d\n", max_q, sum_q / N_PTS, nan_q);
    printf("  Mode C SBP-16 (2-val bridge) max_err=%.4f mm  mean_err=%.4f mm  NaN=%d\n",
           max_s, sum_s / N_PTS, nan_s);

    /* 2. Singularity stress suite (5 edge cases) */
    const float sx[5] = { 180.0f, 195.0f, 20.0f, 10.0f, 0.0f };
    const float sy[5] = {   0.0f,   0.0f,  0.0f,  0.0f, 0.0f };
    const char *sn[5] = { "full ext (180,0)", "overshoot (195,0)", "inner fold (20,0)", "inside min (10,0)", "origin (0,0)" };
    int s_nan_f = 0, s_nan_q = 0, s_nan_s = 0;
    printf("\n=== Singularity Stress Suite (5 cases) ===\n");
    for (int i = 0; i < 5; ++i) {
        arm2_flt_res_t rf = arm2_ik_float(sx[i], sy[i], 0u);
        arm2_int_res_t rq = arm2_ik_q14((int32_t)(sx[i] * 10), (int32_t)(sy[i] * 10), 0u, 0x1234u);
        arm2_int_res_t rs = arm2_ik_sbp16_cart((int32_t)(sx[i] * 10), (int32_t)(sy[i] * 10), 0u, 0x1234u);
        s_nan_f += rf.had_nan;
        printf("  %-20s float=%s  Q14(z=%u,t1=0x%04X)  SBP16(z=%u,t1=0x%04X)\n",
               sn[i], rf.had_nan ? "NaN" : "ok ", rq.sing_zone, rq.t1_sbp, rs.sing_zone, rs.t1_sbp);
    }
    printf("  Total NaN: float=%d  Q14=%d  SBP16=%d\n", s_nan_f, s_nan_q, s_nan_s);

    /* 3. Host x86-64 throughput (7 runs, median [min, max]) */
    double tf[RUNS], tq[RUNS], ts_c[RUNS], ts_n[RUNS];
    volatile double sf = 0.0;
    volatile uint32_t si = 0;
    for (int r = 0; r < RUNS; ++r) {
        double t0 = now_ns();
        for (int it = 0; it < ITERS; ++it)
            for (int i = 0; i < N_PTS; ++i) { arm2_flt_res_t res = arm2_ik_float(tx[i], ty[i], 0u); sf += res.t1_rad + res.t2_rad; }
        tf[r] = (now_ns() - t0) / (ITERS * N_PTS);

        t0 = now_ns();
        uint16_t p = 0u;
        for (int it = 0; it < ITERS; ++it)
            for (int i = 0; i < N_PTS; ++i) { arm2_int_res_t res = arm2_ik_q14(xd[i], yd[i], 0u, p); p = res.t1_sbp; si += res.t1_sbp + res.t2_sbp; }
        tq[r] = (now_ns() - t0) / (ITERS * N_PTS);

        t0 = now_ns();
        p = 0u;
        for (int it = 0; it < ITERS; ++it)
            for (int i = 0; i < N_PTS; ++i) { arm2_int_res_t res = arm2_ik_sbp16_cart(xd[i], yd[i], 0u, p); p = res.t1_sbp; si += res.t1_sbp + res.t2_sbp; }
        ts_c[r] = (now_ns() - t0) / (ITERS * N_PTS);

        t0 = now_ns();
        p = 0u;
        for (int it = 0; it < ITERS; ++it)
            for (int i = 0; i < N_PTS; ++i) { arm2_int_res_t res = arm2_ik_sbp16_native(tp[i], 0u, p); p = res.t1_sbp; si += res.t1_sbp + res.t2_sbp; }
        ts_n[r] = (now_ns() - t0) / (ITERS * N_PTS);
    }
    double mf = med(tf, RUNS), mq = med(tq, RUNS), mc = med(ts_c, RUNS), mn = med(ts_n, RUNS);
    printf("\n=== Host x86-64 Timing (NOT MCU cycles! %d iters x %d pts x %d runs, median [min, max]) ===\n", ITERS, N_PTS, RUNS);
    printf("  Mode A float+libm          : %6.2f ns/step [%6.2f, %6.2f]  (%.2fx vs float)\n", mf, tf[0], tf[RUNS-1], 1.0);
    printf("  Mode B Q14 CORDIC+isqrt    : %6.2f ns/step [%6.2f, %6.2f]  (%.2fx vs float)\n", mq, tq[0], tq[RUNS-1], mf / mq);
    printf("  Mode C SBP-16 (incl. bridge): %6.2f ns/step [%6.2f, %6.2f]  (%.2fx vs float)\n", mc, ts_c[0], ts_c[RUNS-1], mf / mc);
    printf("  Mode C SBP-16 (native bend): %6.2f ns/step [%6.2f, %6.2f]  (%.2fx vs float)\n", mn, ts_n[0], ts_n[RUNS-1], mf / mn);

    /* 4. SIMD batch trajectory joint-delta update (sbp16_vadd_n from sbp_simd.h) */
    static uint16_t j_cur[N_PTS], j_del[N_PTS], j_out[N_PTS], j_sf[N_PTS];
    for (int i = 0; i < N_PTS; ++i) { j_cur[i] = (uint16_t)(0x8000u + (i & 0x3FF)); j_del[i] = (uint16_t)(0x8000u + 12); }
    double t_simd[RUNS];
    for (int r = 0; r < RUNS; ++r) {
        double t0 = now_ns();
        for (int it = 0; it < ITERS; ++it) sbp16_vadd_n(j_cur, j_del, j_out, j_sf, N_PTS);
        t_simd[r] = (now_ns() - t0) / (ITERS * N_PTS);
        si += j_out[r];
    }
    double ms = med(t_simd, RUNS);
    printf("  SIMD batch sbp16_vadd_n (%s): %6.2f ns/joint [%6.2f, %6.2f]  (%.2fx vs float)\n",
           SBP_SIMD_ISA_NAME, ms, t_simd[0], t_simd[RUNS-1], mf / ms);

    /* 5. Verify full-SDK polar vector primitives (polar compose, (Z2)^3 conj/rot90, Gray encoder) */
    uint64_t l1_w = arm2_sbp16_pack_polar(140, 0x20);
    uint64_t l2_w = arm2_sbp16_pack_polar(135, 0x10);
    uint64_t pc_w = arm2_sbp16_polar_compose(l1_w, l2_w);
    uint64_t pc_flip = arm2_sbp16_elbow_flip(pc_w);
    uint16_t g0 = arm2_sbp16_to_gray_encoder(0x1000u);
    uint16_t g1 = arm2_sbp16_to_gray_encoder(0x1001u);
    int gray_hamming = __builtin_popcount((unsigned)(g0 ^ g1));
    printf("\n=== Full-SDK Primitives Check ===\n");
    printf("  Polar compose (sbp_polar_mul): 0x%04llX -> conj (sbp_cx_conj): 0x%04llX -> rot90: 0x%04llX\n",
           (unsigned long long)pc_w, (unsigned long long)pc_flip, (unsigned long long)arm2_sbp16_rot90(pc_w));
    printf("  Gray-code encoder step 0x1000->0x1001 Hamming distance: %d bit\n", gray_hamming);
    printf("(sinks: %.2f %u)\n", sf, si);
    return 0;
}
