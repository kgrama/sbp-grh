/*
 * sbp_arm_fk_ik.ino — Ready-to-flash Arduino Uno / Nano / ESP8266 / ESP32 sketch
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Demonstrates 2-link planar arm Forward & Inverse Kinematics using
 * unsigned 16-bit SBP angle words with:
 *   - 0 float variables
 *   - 0 libm calls (no sinf, cosf, atan2f, acosf, sqrtf)
 *   - 28 bytes Flash LUT (PROGMEM), 0 bytes static SRAM
 *
 * Drop sbp_kinematics.h into the same sketch folder and flash!
 */
#include "sbp_kinematics.h"

/* Arm link lengths in 0.1 mm units (e.g., L1 = 100.0 mm, L2 = 80.0 mm) */
static const int32_t LINK_L1 = 1000;
static const int32_t LINK_L2 = 800;

/* Convert integer degrees (0..359) to SBP-16 angle word */
static inline uint16_t deg_to_sbp16(int32_t deg) {
    int32_t wrapped = deg % 360;
    if (wrapped < 0) wrapped += 360;
    return (uint16_t)(((int64_t)wrapped * 65536LL + 180) / 360);
}

/* Convert SBP-16 angle word to signed tenths of a degree (-1800..+1799) */
static inline int32_t sbp16_to_decideg(uint16_t w) {
    int32_t s = (int32_t)(int16_t)w;
    return (int32_t)(((int64_t)s * 3600LL) / 65536LL);
}

void setup() {
    Serial.begin(115200);
    delay(200);
    Serial.println(F("=== SBP-16 Zero-Float Kinematics (Arduino / ESP) ==="));
    Serial.print(F("LUT Flash size: "));
    Serial.print(sizeof(sbp_atan_lut));
    Serial.println(F(" bytes (PROGMEM), Static SRAM: 0 bytes"));
}

void loop() {
    /* Sweep shoulder theta1 from 0..180 deg in 15 deg steps, elbow fixed at 45 deg */
    uint16_t t2_in = deg_to_sbp16(45);

    uint32_t t0 = micros();
    int32_t checksum = 0;
    for (int32_t deg = 0; deg <= 180; deg += 15) {
        uint16_t t1_in = deg_to_sbp16(deg);
        sbp16_fk_t fk = sbp16_arm2_fk(LINK_L1, LINK_L2, t1_in, t2_in);
        sbp16_ik_t ik = sbp16_arm2_ik(LINK_L1, LINK_L2, fk.x, fk.y, 0u);
        checksum += fk.x + fk.y + ik.theta1 + ik.theta2;
    }
    uint32_t dt_us = micros() - t0;

    Serial.print(F("13 FK+IK pairs in "));
    Serial.print(dt_us);
    Serial.print(F(" us  (chk="));
    Serial.print(checksum);
    Serial.println(F(")"));

    /* Print one readable round-trip example: (30 deg, 45 deg) */
    uint16_t t1 = deg_to_sbp16(30);
    uint16_t t2 = deg_to_sbp16(45);
    sbp16_fk_t fk = sbp16_arm2_fk(LINK_L1, LINK_L2, t1, t2);
    sbp16_ik_t ik = sbp16_arm2_ik(LINK_L1, LINK_L2, fk.x, fk.y, 0u);

    Serial.print(F("  FK(30.0, 45.0) -> ("));
    Serial.print(fk.x / 10); Serial.print('.'); Serial.print(abs(fk.x % 10));
    Serial.print(F(", "));
    Serial.print(fk.y / 10); Serial.print('.'); Serial.print(abs(fk.y % 10));
    Serial.print(F(") mm  |  IK -> ("));
    Serial.print(sbp16_to_decideg(ik.theta1) / 10); Serial.print('.');
    Serial.print(abs(sbp16_to_decideg(ik.theta1) % 10));
    Serial.print(F(", "));
    Serial.print(sbp16_to_decideg(ik.theta2) / 10); Serial.print('.');
    Serial.print(abs(sbp16_to_decideg(ik.theta2) % 10));
    Serial.println(F(") deg"));

    delay(2000);
}
