#!/usr/bin/env bash
# Build pure-integer Cryptography WASM module (SHA-256 PDE + Falcon ring, ZERO float/double!)
# Linked strictly against unmodified sdk/c/sbp.c with -msimd128.
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -msimd128 -Wall -Wextra -Werror -nostdlib \
  -I../c -Iwasm_libc \
  -Wl,--no-entry -Wl,--initial-memory=1048576 -Wl,--export-memory \
  crypto_sbp.c ../c/sbp.c wasm_math_rt.c \
  -o crypto_sbp.wasm
ls -lh crypto_sbp.wasm