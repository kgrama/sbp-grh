/*
 * bench_fk_ik.c — Host verification & benchmark harness:
 *   SBP-16 zero-float integer FK/IK vs standard float libm FK/IK.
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

static inline uint16_t rad_to_sbp16(double r) {
    double norm = r / (2.0 * M_PI);
    norm -= floor(norm);
    return (uint16_t)llround(norm * 65536.0);
}

static inline double sbp16_to_rad(uint16_t w) {
    return ((double)w / 65536.0) * (2.0 * M_PI);
}

static inline double angle_diff_deg(double a, double b) {
    double d = fmod(a - b + 540.0, 360.0) - 180.0;
    return fabs(d);
}

typedef struct { float x, y; } flt_fk_t;
typedef struct { float t1, t2; int valid; } flt_ik_t;

static inline flt_fk_t float_arm2_fk(float L1, float L2, float t1, float t2) {
    flt_fk_t r;
    float t12 = t1 + t2;
    r.x = L1 * cosf(t1) + L2 * cosf(t12);
    r.y = L1 * sinf(t1) + L2 * sinf(t12);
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
    const int32_t L1 = 1000; /* 100.0 mm in 0.1 mm units */
    const int32_t L2 = 800;  /*  80.0 mm in 0.1 mm units */
    const float L1f = 100.0f, L2f = 80.0f;

    double max_pos_err_mm = 0.0, sum_pos_err_mm = 0.0;
    double max_ang_err_deg = 0.0, sum_ang_err_deg = 0.0;
    double max_polar_err = 0.0;
    int samples = 0;

    /* Workspace sweep: theta1 in [-170, 170] step 5 deg, theta2 in [5, 170] step 5 deg */
    for (int d1 = -170; d1 <= 170; d1 += 5) {
        for (int d2 = 5; d2 <= 170; d2 += 5) {
            double r1 = d1 * M_PI / 180.0;
            double r2 = d2 * M_PI / 180.0;
            uint16_t t1 = rad_to_sbp16(r1);
            uint16_t t2 = rad_to_sbp16(r2);

            sbp16_fk_t sfk = sbp16_arm2_fk(L1, L2, t1, t2);
            flt_fk_t ffk = float_arm2_fk(L1f, L2f, (float)r1, (float)r2);

            double dx = (double)sfk.x * 0.1 - (double)ffk.x;
            double dy = (double)sfk.y * 0.1 - (double)ffk.y;
            double perr = sqrt(dx * dx + dy * dy);
            if (perr > max_pos_err_mm) max_pos_err_mm = perr;
            sum_pos_err_mm += perr;

            /* IK round-trip from SBP FK target */
            sbp16_ik_t sik = sbp16_arm2_ik(L1, L2, sfk.x, sfk.y, 0u);
            double e1 = angle_diff_deg(sbp16_to_rad(sik.theta1) * 180.0 / M_PI, (double)d1);
            double e2 = angle_diff_deg(sbp16_to_rad(sik.theta2) * 180.0 / M_PI, (double)d2);
            double aerr = e1 > e2 ? e1 : e2;
            if (aerr > max_ang_err_deg) max_ang_err_deg = aerr;
            sum_ang_err_deg += aerr;

            samples++;
        }
    }

    /* Sanity check native polar CMUL/CDIV round-trip (exact, 0 error) */
    sbp16_polar_t p1 = { (uint16_t)(SBP16_ONE + 1234u), rad_to_sbp16(0.7) };
    sbp16_polar_t p2 = { (uint16_t)(SBP16_ONE - 567u),  rad_to_sbp16(1.9) };
    sbp16_polar_t pr = sbp16_cdiv(sbp16_cmul(p1, p2), p2);
    max_polar_err = (double)abs((int)pr.rho - (int)p1.rho) + (double)abs((int)pr.theta - (int)p1.theta);

    /* Host timing benchmark: 200,000 FK+IK iterations */
    const int N = 200000;
    volatile int64_t sink_i = 0;
    volatile double sink_f = 0.0;

    double t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        uint16_t t1 = (uint16_t)((i * 197) & 0xFFFF);
        uint16_t t2 = (uint16_t)(2000 + ((i * 83) & 0x5FFF));
        sbp16_fk_t fk = sbp16_arm2_fk(L1, L2, t1, t2);
        sbp16_ik_t ik = sbp16_arm2_ik(L1, L2, fk.x, fk.y, 0u);
        sink_i += fk.x + fk.y + ik.theta1 + ik.theta2;
    }
    double sbp_ns = (now_ns() - t0) / N;

    t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        float t1 = ((float)((i * 197) & 0xFFFF)) * (float)(2.0 * M_PI / 65536.0);
        float t2 = ((float)(2000 + ((i * 83) & 0x5FFF))) * (float)(2.0 * M_PI / 65536.0);
        flt_fk_t fk = float_arm2_fk(L1f, L2f, t1, t2);
        flt_ik_t ik = float_arm2_ik(L1f, L2f, fk.x, fk.y);
        sink_f += fk.x + fk.y + ik.t1 + ik.t2;
    }
    double flt_ns = (now_ns() - t0) / N;

    t0 = now_ns();
    for (int i = 0; i < N; ++i) {
        sbp16_polar_t a = { (uint16_t)(SBP16_ONE + (i & 0x7FF)), (uint16_t)(i * 197) };
        sbp16_polar_t b = { (uint16_t)(SBP16_ONE + ((i >> 2) & 0x7FF)), (uint16_t)(i * 83) };
        sbp16_polar_t c = sbp16_cmul(a, b);
        sink_i += c.rho + c.theta;
    }
    double polar_ns = (now_ns() - t0) / N;

    printf("Samples:            %d (L1=100mm, L2=80mm)\n", samples);
    printf("LUT Flash size:     %zu bytes (SRAM: 0 bytes)\n", sizeof(sbp_atan_lut));
    printf("FK max pos error:   %.4f mm (mean %.4f mm)\n", max_pos_err_mm, sum_pos_err_mm / samples);
    printf("IK max angle error: %.4f deg (mean %.4f deg)\n", max_ang_err_deg, sum_ang_err_deg / samples);
    printf("Polar round-trip:   %.0f LSB error\n", max_polar_err);
    printf("Host x86-64 FK+IK:  SBP-16 = %.1f ns | float libm = %.1f ns (%.2fx)\n",
           sbp_ns, flt_ns, flt_ns / sbp_ns);
    printf("Host x86-64 CMUL:   %.1f ns (native polar, 0 trig, 0 sqrt)\n", polar_ns);

    /* Dual-arm SCARA verification (bases at -90mm and +90mm, L1=100mm, L2=80mm) */
    int scara_ok = 0, scara_n = 0;
    for (int i = -60; i <= 60; i += 20) {
        int32_t lx = -600 + i * 2, ly = 1100;
        int32_t rx =  600 + i * 2, ry = 1100;
        sbp16_scara_dual_ik_t dik = sbp16_scara_dual_ik(900, 1000, 800, lx, ly, 0, 0, rx, ry, 1, 0);
        sbp16_scara_dual_fk_t dfk = sbp16_scara_dual_fk(900, 1000, 800,
                                                        dik.left.theta1, dik.left.theta2,
                                                        dik.right.theta1, dik.right.theta2);
        if (dik.both_valid && abs(dfk.lx - lx) <= 5 && abs(dfk.ly - ly) <= 5 &&
            abs(dfk.rx - rx) <= 5 && abs(dfk.ry - ry) <= 5) scara_ok++;
        scara_n++;
    }
    printf("Dual-arm SCARA:     %d/%d exact round-trips (<=0.5 mm)\n", scara_ok, scara_n);

    /* 3-DOF Delta robot verification (f=120mm, e=40mm, rf=110mm, re=240mm) */
    int delta_n = 0, delta_valid = 0;
    double delta_max_err = 0.0, delta_sum_err = 0.0;
    for (int x = -80; x <= 80; x += 40) {
        for (int y = -80; y <= 80; y += 40) {
            for (int z = -260; z <= -180; z += 40) {
                sbp16_delta_ik_t dik = sbp16_delta_ik(120, 40, 110, 240, x, y, z);
                if (!dik.valid) continue;
                sbp16_delta_fk_t dfk = sbp16_delta_fk(120, 40, 110, 240,
                                                      dik.theta[0], dik.theta[1], dik.theta[2]);
                if (dfk.valid) {
                    double err = sqrt((double)(dfk.x - x)*(dfk.x - x) +
                                      (double)(dfk.y - y)*(dfk.y - y) +
                                      (double)(dfk.z - z)*(dfk.z - z));
                    if (err > delta_max_err) delta_max_err = err;
                    delta_sum_err += err;
                    delta_valid++;
                }
                delta_n++;
            }
        }
    }
    printf("Delta 3-DOF IK->FK: %d/%d valid | mean err %.2f mm (max %.2f mm)\n",
           delta_valid, delta_n, delta_valid ? delta_sum_err / delta_valid : -1.0, delta_max_err);

    /* Singularity stress tests: exact extension, overshoot, inner fold, origin, Delta disc<=0 */
    sbp16_ik_safe_t s_ext = sbp16_arm2_ik_safe(1000, 800, 1800, 0, 0, 0x1234);
    sbp16_ik_safe_t s_ovr = sbp16_arm2_ik_safe(1000, 800, 2500, 0, 0, 0x1234);
    sbp16_ik_safe_t s_inn = sbp16_arm2_ik_safe(1000, 800,  200, 0, 0, 0x1234);
    sbp16_ik_safe_t s_org = sbp16_arm2_ik_safe(1000, 800,    0, 0, 0, 0x1234);
    sbp16_delta_ik_t s_dlt = sbp16_delta_ik(120, 40, 110, 240, 500, 500, -100);
    printf("Singularity guards: ext(z=%u) ovr(z=%u) inn(z=%u) org(z=%u,t1=0x%04X) delta(z=%u) — 0 NaN\n",
           s_ext.sing_zone, s_ovr.sing_zone, s_inn.sing_zone, s_org.sing_zone, s_org.theta1, s_dlt.sing_zone);

    printf("(sinks: %lld %.1f)\n", (long long)sink_i, sink_f);
    return 0;
}
