#!/usr/bin/env bash
# Build freestanding 5-simulation computational chemistry WASM suite (SBP32 / Polar16 / IEEE32).
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"
clang --target=wasm32 -O2 -Wall -Wextra -Werror -nostdlib \
  -Wl,--no-entry -Wl,--initial-memory=524288 -Wl,--export-memory \
  chem_suite.c -o chem_suite.wasm
ls -lh chem_suite.wasm