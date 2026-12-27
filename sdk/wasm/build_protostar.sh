#!/usr/bin/env bash
# Build freestanding 2D axisymmetric compressible MHD protostar WASM module (SBP32 / Polar16 / IEEE32).
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -Wall -Wextra -Werror -nostdlib \
  -Wl,--no-entry -Wl,--initial-memory=262144 -Wl,--export-memory \
  protostar_mhd.c -o protostar_mhd.wasm
ls -lh protostar_mhd.wasm
