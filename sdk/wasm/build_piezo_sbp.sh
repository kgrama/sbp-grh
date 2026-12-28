#!/usr/bin/env bash
# Build pure-integer Piezo Actuator Control WASM module (ZERO float/double, ZERO sbp_ieee.c!)
# Linked strictly against unmodified sdk/c/sbp.c with -msimd128.
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -msimd128 -Wall -Wextra -Werror -nostdlib \
  -I../c -Iwasm_libc \
  -Wl,--no-entry -Wl,--initial-memory=1048576 -Wl,--export-memory \
  piezo_sbp.c ../c/sbp.c wasm_math_rt.c \
  -o piezo_sbp.wasm
ls -lh piezo_sbp.wasm