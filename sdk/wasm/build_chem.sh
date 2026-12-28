#!/usr/bin/env bash
# Build freestanding 5-simulation Chemistry & Quantum Suite WASM module
# compiled directly against the real unmodified sdk/c/sbp.c & sdk/c/sbp_ieee.c.
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -msimd128 -Wall -Wextra -Werror -nostdlib \
  -I../c -Iwasm_libc \
  -Wl,--no-entry -Wl,--initial-memory=4194304 -Wl,--export-memory \
  chem_suite.c ../c/sbp.c ../c/sbp_ieee.c wasm_math_rt.c \
  -o chem_suite.wasm
ls -lh chem_suite.wasm
