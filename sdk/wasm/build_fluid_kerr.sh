#!/usr/bin/env bash
# Build freestanding Fluid Flow (MAC Navier-Stokes) & Kerr-Schild 9-Body N-body WASM module
# compiled directly against unmodified sdk/c/sbp.c & sdk/c/sbp_ieee.c with SIMD128.
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -msimd128 -Wall -Wextra -Werror -nostdlib \
  -I../c -Iwasm_libc \
  -Wl,--no-entry -Wl,--initial-memory=4194304 -Wl,--export-memory \
  fluid_kerr.c ../c/sbp.c ../c/sbp_ieee.c wasm_math_rt.c \
  -o fluid_kerr.wasm
ls -lh fluid_kerr.wasm
