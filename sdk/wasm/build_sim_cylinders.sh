#!/usr/bin/env bash
# Build freestanding zero-float P00E Number-Line Sim Cylinders WASM module
# matching Coq/Rocq-extracted hardware_specs/sim_cylinders.ml verbatim.
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -msimd128 -Wall -Wextra -Werror -nostdlib \
  -Wl,--no-entry -Wl,--initial-memory=131072 -Wl,--export-memory \
  sim_cylinders_wasm.c \
  -o sim_cylinders.wasm
ls -lh sim_cylinders.wasm
