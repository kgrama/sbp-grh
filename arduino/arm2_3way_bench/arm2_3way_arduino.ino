/*
 * arm2_3way_arduino.ino — Real-Hardware 3-Way 2-Link Arm IK Benchmark
 * Targets:
 *   - Arduino Uno / Nano (ATmega328P @ 16 MHz, NO FPU, 2 KB SRAM, 32 KB Flash)
 *   - Raspberry Pi Pico  (RP2040 @ 133 MHz, dual Cortex-M0+, NO FPU)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Flash & open Serial Monitor at 115200 baud. Prints live joint angles (prevents
 * dead-code elimination), us/step, sustainable loop Hz, and NaN counts for all 3 modes.
 */
#include <math.h>
#include <stdint.h>
#include "arm2_3way.h"

#define BENCH_STEPS 200

static arm2_flt_res_t arm2_ik_float_mcu(float x, float y, uint8_t elbow_up) {
    arm2_flt_res_t out;
    float num = x * x + y * y - ARM2_L1_MM * ARM2_L1_MM - ARM2_L2_MM * ARM2_L2_MM;
    float den = 2.0f * ARM2_L1_MM * ARM2_L2_MM;
    float t2 = acosf(num / den);
    if (elbow_up) t2 = -t2;
    float t1 = atan2f(y, x) - atan2f(ARM2_L2_MM * sinf(t2), ARM2_L1_MM + ARM2_L2_MM * cosf(t2));
    out.t1_rad = t1; out.t2_rad = t2;
    out.had_nan = (uint8_t)(!isfinite(t1) || !isfinite(t2));
    out.valid = (uint8_t)!out.had_nan;
    return out;
}

static float sbp_to_deg(uint16_t w) { return (float)((int16_t)w) * (360.0f / 65536.0f); }

void setup() {
    Serial.begin(115200);
    while (!Serial && millis() < 2000) {}
    Serial.println(F("=== 2-Link Arm 3-Way IK Benchmark (Float vs Q14 vs SBP-16) ==="));
}

void loop() {
    /* Shared circular trajectory (r=110 mm, interior workspace) */
    uint32_t t0, tf, tq, tc, tn;
    volatile uint32_t sink_i = 0;
    volatile float sink_f = 0.0f;
    uint16_t prev = 0x1000u;
    uint8_t nan_f = 0;
    arm2_flt_res_t last_f = {0};
    arm2_int_res_t last_q = {0}, last_c = {0}, last_n = {0};

    /* Precompute waypoints into small stack arrays? Keep on-the-fly with fixed table stride to fit ATmega328P 2KB SRAM */
    const uint16_t rho_max = sbp16_mul_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    const uint16_t rho_min = sbp16_div_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    const uint16_t rho_mid = (uint16_t)((rho_min + rho_max) >> 1);

    t0 = micros();
    for (int i = 0; i < BENCH_STEPS; ++i) {
        float a = (6.2831853f * i) / BENCH_STEPS;
        last_f = arm2_ik_float_mcu(110.0f * cosf(a), 110.0f * sinf(a), 0u);
        nan_f += last_f.had_nan;
        sink_f += last_f.t1_rad + last_f.t2_rad;
    }
    tf = micros() - t0;

    t0 = micros();
    for (int i = 0; i < BENCH_STEPS; ++i) {
        int32_t x = (int32_t)(1100L - (i * 4L));
        int32_t y = (int32_t)(400L + (i * 2L));
        last_q = arm2_ik_q14(x, y, 0u, prev);
        prev = last_q.t1_sbp;
        sink_i += last_q.t1_sbp + last_q.t2_sbp;
    }
    tq = micros() - t0;

    t0 = micros();
    for (int i = 0; i < BENCH_STEPS; ++i) {
        int32_t x = (int32_t)(1100L - (i * 4L));
        int32_t y = (int32_t)(400L + (i * 2L));
        last_c = arm2_ik_sbp16_cart(x, y, 0u, prev);
        prev = last_c.t1_sbp;
        sink_i += last_c.t1_sbp + last_c.t2_sbp;
    }
    tc = micros() - t0;

    t0 = micros();
    for (int i = 0; i < BENCH_STEPS; ++i) {
        sbp16_polar_t tgt = { rho_mid, (uint16_t)(i * 327u) };
        last_n = arm2_ik_sbp16_native(tgt, 0u, prev);
        prev = last_n.t1_sbp;
        sink_i += last_n.t1_sbp + last_n.t2_sbp;
    }
    tn = micros() - t0;

    Serial.print(F("Mode A float+libm  us/step=")); Serial.print((float)tf / BENCH_STEPS, 1);
    Serial.print(F(" Hz=")); Serial.print(tf ? (1000000.0f * BENCH_STEPS / tf) : 0.0f, 0);
    Serial.print(F(" NaN=")); Serial.print(nan_f);
    Serial.print(F(" t1=")); Serial.println(last_f.t1_rad * 57.29578f, 1);

    Serial.print(F("Mode B Q14 CORDIC  us/step=")); Serial.print((float)tq / BENCH_STEPS, 1);
    Serial.print(F(" Hz=")); Serial.print(tq ? (1000000.0f * BENCH_STEPS / tq) : 0.0f, 0);
    Serial.print(F(" t1=")); Serial.println(sbp_to_deg(last_q.t1_sbp), 1);

    Serial.print(F("Mode C SBP16 cart  us/step=")); Serial.print((float)tc / BENCH_STEPS, 1);
    Serial.print(F(" Hz=")); Serial.print(tc ? (1000000.0f * BENCH_STEPS / tc) : 0.0f, 0);
    Serial.print(F(" t1=")); Serial.println(sbp_to_deg(last_c.t1_sbp), 1);

    Serial.print(F("Mode C SBP16 polar us/step=")); Serial.print((float)tn / BENCH_STEPS, 1);
    Serial.print(F(" Hz=")); Serial.print(tn ? (1000000.0f * BENCH_STEPS / tn) : 0.0f, 0);
    Serial.print(F(" t1=")); Serial.println(sbp_to_deg(last_n.t1_sbp), 1);

    Serial.print(F("sinks: ")); Serial.print((unsigned long)sink_i);
    Serial.print(F(" ")); Serial.println(sink_f, 2);
    delay(3000);
}
