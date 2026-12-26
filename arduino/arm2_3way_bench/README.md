# 2-Link Robotic Arm — 3-Way Real-Time IK Benchmark

Side-by-side implementation of the **exact same 2-link planar arm** (`L1 = 100 mm`, `L2 = 80 mm`) and **identical trajectory** across:
- **Mode A (`float` + `libm`)**: conventional IEEE-754 `acosf` / `atan2f` / `sinf` / `cosf`
- **Mode B (`Q14` fixed-point)**: 14-iteration shift-add CORDIC + `isqrt64` (28 B Flash LUT, 0 float)
- **Mode C (`SBP-16`)**: pure offset-int polar IK (`sbp_kinematics.h`, 0 LUT, 0 CORDIC, 0 `isqrt`, 0 float) — timed **both** with explicit Cartesian↔polar conversion overhead included and in native polar coordinates.

## Files
- `arm2_3way.h` — Shared C99/C++11 header containing Mode B, Mode C (with & without bridge), and trajectory constants.
- `arm2_3way_host.c` — Host verification & 7-run median latency / positioning-error / singularity harness.
- `arm2_3way_arduino.ino` — Ready-to-flash sketch for **Arduino Uno/Nano (`ATmega328P`, no FPU)** and **Raspberry Pi Pico (`RP2040`, no FPU)** via Arduino-Pico core.

## Honest Scope Note
- Host metrics (`arm2_3way_host.c`) are **x86-64 desktop results**, **not** ATmega328P or RP2040 cycle counts.
- `sbp16_arm2_ik` is a **monotonic offset-int polar law** (0 LUT, 0 NaN), **not** the Euclidean law of cosines — `arm2_3way_host.c` prints its exact true `mm` positioning error against `double` ground truth rather than hiding it.

## Build & Run on Host
```bash
gcc -O2 -Wall -Wextra -o /tmp/arm2_3way_host arduino/arm2_3way_bench/arm2_3way_host.c -lm
/tmp/arm2_3way_host
```

## Flash on Physical Hardware (No FPU)
1. **Arduino Nano (`ATmega328P`, 16 MHz):**
   Copy `arm2_3way_arduino.ino` and `arm2_3way.h` into a folder named `arm2_3way_arduino/`, open in Arduino IDE (or `arduino-cli compile --fqbn arduino:avr:nano`), flash, and open Serial Monitor at `115200` baud.
2. **Raspberry Pi Pico (`RP2040`, 133 MHz, dual Cortex-M0+):**
   Select **Board → Raspberry Pi RP2040 → Raspberry Pi Pico** (Earle Philhower `arduino-pico` core), flash, and open Serial Monitor at `115200` baud.
3. **Energy measurement:** Put an **INA219** (I2C) in series with the board's `5V`/`VSYS` rail, trigger one GPIO pin HIGH around each `BENCH_STEPS` loop, integrate `V × I × Δt / BENCH_STEPS` to get **real `mJ/step`**.
