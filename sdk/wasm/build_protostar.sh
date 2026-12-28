#!/usr/bin/env bash
# Build freestanding 39x39 axisymmetric (r,z) compressible MHD protostar WASM module
# compiled directly against the real unmodified sdk/c/sbp.c & sdk/c/sbp_ieee.c.
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -msimd128 -Wall -Wextra -Werror -nostdlib \
  -I../c -Iwasm_libc \
  -Wl,--no-entry -Wl,--initial-memory=8388608 -Wl,--export-memory \
  protostar_mhd.c ../c/sbp.c ../c/sbp_ieee.c wasm_math_rt.c \
  -o protostar_mhd.wasm
ls -lh protostar_mhd.wasm
