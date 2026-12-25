#!/usr/bin/env bash
# Build freestanding, zero-import, zero-IEEE-float SBP 4/8/16/32-bit WebAssembly module.
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -Wall -Wextra -Werror -nostdlib \
  -Wl,--no-entry -Wl,--initial-memory=131072 -Wl,--export-memory \
  sbp_wasm.c sbp_wasm_layer1.c sbp_wasm_lines.c -o sbp.wasm
ls -lh sbp.wasm
