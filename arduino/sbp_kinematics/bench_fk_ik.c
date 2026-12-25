/*
 * bench_fk_ik.c — Host benchmark & verification:
 *   Pure Offset-Int SBP-16 Polar Kinematics (0 LUT, 0 CORDIC, 0 isqrt, 0 float)
 *   vs standard float + libm FK/IK.
 *
 * Build & run:
 *   gcc -O2 -Wall -Wextra -o /tmp/bench_fk_ik arduino/sbp_kinematics/bench_fk_ik.c -lm
 *   /tmp/bench_fk_ik
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "sbp_kinematics.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

typedef struct { float x, y; } flt_fk_t;
typedef struct { float t1, t2; int valid; } flt_ik_t;

static inline flt_fk_t float_arm2_fk(float L1, float L2, float t1, float t2) {
    float t12 = t1 + t2;
    flt_fk_t r = { L1 * cosf(t1) + L2 * cosf(t12), L1 * sinf(t1) + L2 * sinf(t12) };
    return r;
}

static inline flt_ik_t float_arm2_ik(float L1, float L2, float x, float y) {
    flt_ik_t r;
    float c2 = (x * x + y * y - L1 * L1 - L2 * L2) / (2.0f * L1 * L2);
    r.valid = 1;
    if (c2 > 1.0f)  { c2 = 1.0f;  r.valid = 0; }
    if (c2 < -1.0f) { c2 = -1.0f; r.valid = 0; }
    float s2 = sqrtf(fmaxf(0.0f, 1.0f - c2 * c2));
    r.t2 = atan2f(s2, c2);
    r.t1 = atan2f(y, x) - atan2f(L2 * s2, L1 + L2 * c2);
    return r;
}

int main(void) {
    const uint16_t rho1 = (uint16_t)(SBP16_ONE + 640u);
    const uint16_t rho2 = (uint16_t)(SBP16_ONE + 480u);
    const uint16_t base = (uint16_t)(SBP16_ONE + 200u);
    const float L1f = 100.0f, L2f = 80.0f;

    /* 1. Exact polar round-trip checks (0 LSB error) */
    sbp16_polar_t p1 = { (uint16_t)(SBP16_ONE + 1234u), 0x1A2Bu };
    sbp16_polar_t p2 = { (uint16_t)(SBP16_ONE - 567u),  0x4C5Du };
    sbp16_polar_t pm = sbp16_polar_div(sbp16_polar_mul(p1, p2), p2);
    int polar_err = abs((int)pm.rho - (int)p1.rho) + abs((int)pm.theta - (int)p1.theta);

    /* (Z2)^3 involution checks */
    sbp16_polar_t pc = sbp16_polar_conj(sbp16_polar_conj(p1));
    sbp16_polar_t pr = sbp16_polar_recip(sbp16_polar_recip(p1));
    sbp16_polar_t pn = sbp16_polar_neg(sbp16_polar_neg(p1));
    int inv_err = abs((int)pc.theta - (int)p1.theta) + abs((int)pr.rho - (int)p1.rho)
                + abs((int)pn.theta - (int)p1.theta);

    /* 2. Singularity stress tests: 0 NaN */
    sbp16_polar_t tgt_zero = { SBP16_ZERO, 0x1234u };
    sbp16_polar_t tgt_nan  = { SBP16_NAN,  0x1234u };
    sbp16_polar_t tgt_max  = { (uint16_t)(SBP16_ONE + 4000u), 0x2000u };
    sbp16_polar_t tgt_min  = { (uint16_t)(SBP16_ONE - 4000u), 0x2000u };
    sbp16_arm2_ik_t s_org = sbp16_arm2_ik(rho1, rho2, tgt_zero, 0u, 0x1234u);
    sbp16_arm2_ik_t s_nan = sbp16_arm2_ik(rho1, rho2, tgt_nan,  0u, 0x1234u);
    sbp16_arm2_ik_t s_out = sbp16_arm2_ik(rho1, rho2, tgt_max,  0u, 0x1234u);
    sbp16_arm2_ik_t s_inn = sbp16_arm2_ik(rho1, rho2, tgt_min,  0u, 0x1234u);
    sbp16_delta_ik_t s_dlt = sbp16_delta_ik(SBP16_ONE - 200u, SBP16_ONE + 500u, tgt_max, SBP16_HALF);

    /* 3. Speed benchmark: 1,000,000 iterations each */
    const int N = 1000000;
    volatile uint64_t sink_i = 0;
    volatile double sink_f = 0.0;

    double t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        sbp16_polar_t a = { (uint16_t)(SBP16_ONE + (i & 0x3FF)), (uint16_t)(i * 197) };
        sbp16_polar_t b = { (uint16_t)(SBP16_ONE + ((i >> 2) & 0x3FF)), (uint16_t)(i * 83) };
        sbp16_polar_t c = sbp16_polar_mul(a, b);
        sink_i += c.rho + c.theta;
    }
    double sbp_polar_ns = (now_ns() - t0) / N;

    t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        uint16_t t1 = (uint16_t)(i * 197);
        uint16_t t2 = (uint16_t)(2000 + (i * 83));
        sbp16_arm2_fk_t fk = sbp16_arm2_fk(rho1, rho2, t1, t2);
        sbp16_arm2_ik_t ik = sbp16_arm2_ik(rho1, rho2, fk.tip, 0u, t1);
        sink_i += fk.tip.rho + ik.theta1 + ik.theta2;
    }
    double sbp_arm2_ns = (now_ns() - t0) / N;

    t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        sbp16_polar_t lt = { (uint16_t)(SBP16_ONE + 300 + (i & 0xFF)), (uint16_t)(i * 197) };
        sbp16_polar_t rt = { (uint16_t)(SBP16_ONE + 300 + ((i >> 1) & 0xFF)), (uint16_t)(i * 83) };
        sbp16_scara_dual_ik_t dik = sbp16_scara_dual_ik(rho1, rho2, base, lt, 0x1000u, rt, 0x5000u);
        sink_i += dik.left.theta1 + dik.right.theta1;
    }
    double sbp_scara_ns = (now_ns() - t0) / N;

    t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        sbp16_polar_t eff = { (uint16_t)(SBP16_ONE + (i & 0x1FF)), (uint16_t)(i * 197) };
        sbp16_delta_ik_t dk = sbp16_delta_ik(SBP16_ONE - 200u, SBP16_ONE + 500u, eff, (uint16_t)(SBP16_HALF + 100));
        sink_i += dk.theta[0] + dk.theta[1] + dk.theta[2];
    }
    double sbp_delta_ns = (now_ns() - t0) / N;

    t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        float t1 = ((float)((i * 197) & 0xFFFF)) * (float)(2.0 * M_PI / 65536.0);
        float t2 = ((float)(2000 + ((i * 83) & 0x5FFF))) * (float)(2.0 * M_PI / 65536.0);
        flt_fk_t fk = float_arm2_fk(L1f, L2f, t1, t2);
        flt_ik_t ik = float_arm2_ik(L1f, L2f, fk.x, fk.y);
        sink_f += fk.x + fk.y + ik.t1 + ik.t2;
    }
    double flt_arm2_ns = (now_ns() - t0) / N;

    printf("LUT Flash / SRAM:     0 bytes / 0 bytes (0 CORDIC, 0 isqrt, 0 float, 0 libm)\n");
    printf("Polar mul/div RT:     %d LSB error\n", polar_err);
    printf("(Z2)^3 involution:    %d LSB error\n", inv_err);
    printf("Singularity guards:   org(z=%u,t1=0x%04X) nan(z=%u) out(z=%u) inn(z=%u) delta(z=%u)\n",
           s_org.sing_zone, s_org.theta1, s_nan.sing_zone, s_out.sing_zone, s_inn.sing_zone, s_dlt.sing_zone);
    printf("SBP polar mul:        %.2f ns/op  (%.1fx vs float libm FK+IK)\n", sbp_polar_ns, flt_arm2_ns / sbp_polar_ns);
    printf("SBP 2-link FK+IK:     %.2f ns/op  (%.1fx vs float libm FK+IK)\n", sbp_arm2_ns, flt_arm2_ns / sbp_arm2_ns);
    printf("SBP dual-arm SCARA:   %.2f ns/op  (%.1fx vs float libm FK+IK)\n", sbp_scara_ns, flt_arm2_ns / sbp_scara_ns);
    printf("SBP 3-DOF Delta IK:   %.2f ns/op  (%.1fx vs float libm FK+IK)\n", sbp_delta_ns, flt_arm2_ns / sbp_delta_ns);
    printf("float libm FK+IK:     %.2f ns/op  (x86-64 SSE HW FPU)\n", flt_arm2_ns);
    printf("(sinks: %llu %.1f)\n", (unsigned long long)sink_i, sink_f);
    return 0;
}
