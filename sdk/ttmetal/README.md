# SBP16 & Polar16 on Tenstorrent TT-Metalium

Header-only **32×32 tile (`1,024` elements, `2 KB`/tile)** scientific compute kernels for Tenstorrent **Wormhole / Blackhole Tensix** cores — grounded directly on `P00F_TwoReadings.v`, `P00J_PolarMirrorCylinder.v`, and `sbp_systolic_pe.v`.

## Why It Fits Tensix
- **2 KB/tile in L1 SRAM** (`uint16_t[1024]`) — half the bandwidth and SRAM footprint of FP32 tiles, with no FP16 subnormal cliff.
- **Zero FPU / zero LUTs / zero `exp`/`log`/`sin`/`cos`/`sqrt`** — every op is integer add, sub, NOT, XNOR, and shift.
- **Exact 2D neighbor PDE stencils** (`sbp16_tile_stencil5`) with no Fejér projection or damping relaxers.
- **Wrap-free `Polar16 (8:8)`** (`rho[15:8] × theta[7:0]`) for FFT/spectral, wave, and phase-locked compute (`+0x40 = 90°` exact).

## Files
- `sbp16_polar16_sfpu.hpp` — tile ops (`sbp16_tile_add`, `mul`, `div`, `geo_sqrt`, `stencil5`, `polar16_tile_turn`, `mul`, `conj`, `rot90`) plus the `#ifdef __TT_METAL__` TRISC compute-kernel wrapper (`cb_wait_front` / `cb_push_back`).
- `test_ttmetal_sbp16.cpp` — standalone host C++17 verification suite.

## Host Verification
```bash
g++ -std=c++17 -O2 -Wall -Wextra -Werror -o /tmp/test_ttmetal_sbp16 sdk/ttmetal/test_ttmetal_sbp16.cpp
/tmp/test_ttmetal_sbp16
```
