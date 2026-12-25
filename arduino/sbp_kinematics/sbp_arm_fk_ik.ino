/*
 * sbp_arm_fk_ik.ino — Pure Offset-Int SBP-16 Kinematics (Arduino / ESP)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * ZERO LUT, ZERO CORDIC, ZERO isqrt, ZERO float, ZERO libm.
 */
#include "sbp_kinematics.h"

static const uint16_t RHO_L1 = (uint16_t)(SBP16_ONE + 640u);
static const uint16_t RHO_L2 = (uint16_t)(SBP16_ONE + 480u);

static inline uint16_t deg_to_sbp16(int32_t deg) {
    int32_t w = deg % 360;
    if (w < 0) w += 360;
    return (uint16_t)(((int64_t)w * 65536LL + 180) / 360);
}

void setup() {
    Serial.begin(115200);
    delay(200);
    Serial.println(F("=== SBP-16 Pure Offset-Int Kinematics (0 LUT / 0 CORDIC / 0 float) ==="));
}

void loop() {
    uint32_t t0 = micros();
    uint32_t chk = 0;
    for (int32_t d = 0; d < 360; d += 5) {
        uint16_t th = deg_to_sbp16(d);
        sbp16_arm2_fk_t fk = sbp16_arm2_fk(RHO_L1, RHO_L2, th, deg_to_sbp16(45));
        sbp16_arm2_ik_t ik = sbp16_arm2_ik(RHO_L1, RHO_L2, fk.tip, 0u, th);
        chk += fk.tip.rho + fk.tip.theta + ik.theta1 + ik.theta2;
    }
    uint32_t dt_us = micros() - t0;

    Serial.print(F("72 pure SBP FK+IK steps in "));
    Serial.print(dt_us);
    Serial.print(F(" us (chk="));
    Serial.print(chk);
    Serial.println(F(")"));

    uint16_t t1 = 0x1555u; /* 30 deg */
    uint16_t t2 = 0x2000u; /* 45 deg */
    sbp16_arm2_fk_t fk = sbp16_arm2_fk(RHO_L1, RHO_L2, t1, t2);
    sbp16_arm2_ik_t ik = sbp16_arm2_ik(RHO_L1, RHO_L2, fk.tip, 0u, t1);

    Serial.print(F("FK rho: "));
    Serial.println(fk.tip.rho);
    Serial.print(F("FK theta: "));
    Serial.println(fk.tip.theta);
    Serial.print(F("IK theta1: "));
    Serial.println(ik.theta1);
    Serial.print(F("IK theta2: "));
    Serial.println(ik.theta2);
    delay(2000);
}
