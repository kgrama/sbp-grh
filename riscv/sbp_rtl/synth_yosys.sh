#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
BUILD_DIR="${REPO_ROOT}/_build/sbp_synth"
TOP="sbp_ibex_ucode_top"

SRCS="${SCRIPT_DIR}/sbp_mirror_adder_lowered.v \
${SCRIPT_DIR}/sbp_rebasing_mirror_adder_lowered.v \
${SCRIPT_DIR}/sbp_alu_decoder_lowered.v \
${SCRIPT_DIR}/sbp_ibex_ucode_top.v"

mkdir -p "${BUILD_DIR}"

echo "=== Synthesizing ${TOP} for Artix-7 (xc7) ==="
yosys -l "${BUILD_DIR}/artix7.log" -q -p "
  read_verilog ${SRCS};
  synth_xilinx -family xc7 -top ${TOP};
  stat -top ${TOP};
  write_json ${BUILD_DIR}/${TOP}_artix7.json
"
grep -A 40 "Printing statistics" "${BUILD_DIR}/artix7.log" | tee "${BUILD_DIR}/artix7_stat.txt"

echo ""
echo "=== Synthesizing ${TOP} for Lattice ECP5 ==="
yosys -l "${BUILD_DIR}/ecp5.log" -q -p "
  read_verilog ${SRCS};
  synth_ecp5 -top ${TOP};
  stat -top ${TOP};
  write_json ${BUILD_DIR}/${TOP}_ecp5.json
"
grep -A 40 "Printing statistics" "${BUILD_DIR}/ecp5.log" | tee "${BUILD_DIR}/ecp5_stat.txt"

echo ""
echo "Done. Reports saved under ${BUILD_DIR}"
