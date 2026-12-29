# SBP — Sign By Position

**SBP (Sign By Position)** is a unified, **float-free, whole-number arithmetic system** spanning **formal proofs, chip RTL, embedded robotics, cryptography, AI/ML, physics simulations, and finance** — all built on the same mirror-relative integer word and formally verified in **Coq / Rocq 9.1.1** (`engine/`).

This repository holds the full stack plus the static GitHub Pages documentation and interactive WebAssembly lab suite:

- **Formal Proofs (`engine/`)** — **500** Rocq 9.1.1 modules covering number lines, Two Readings, Polar mirror cylinders, geometry, algebra, matrix multiplication, physics/biology/AI cylinders, universal solver witnesses, and analytic/spectral theory.
- **Hardware & RTL (`riscv/`, `arduino/`)** — Coq→Verilog lowered single-adder core (`0` multipliers, `0` shifters, `0` DSP/BRAM), `4×4` polar/PDE systolic array with constant-step `±Q` rebase, and zero-FPU microcontroller kinematics (`ATtiny85` to `Pi 5` / `ESP32`).
- **Multi-Language SDKs & SIMD (`sdk/`)** — Zero-dependency C11, C++17, Rust, Go, Java, and JS across Core, Two Readings, Science Cylinders, AI Cylinders (`P07B`), AVX2 / WASM SIMD128 batch kernels, freestanding `wasm32`, and WebGPU.
- **Interactive Labs** — Physics, chemistry, biology, fluids & gravity (`sim-domains.html`), robots, drones, Piezo, PLL & FOC (`sbp-arduino.html`), SHA-256 via PDE & Falcon ring (`sbp-crypto.html`), Hardware Core (`sbp-microcode.html`), Systolic Array (`sbp-systolic.html`), AI & Models (`index.html#llm`), and Finance (`sbp-finances.html`).
- **Statement Cards, Papers & Monographs (`cards/`, `papers/`)** — **8** explainers, **72** statement cards, workbooks, flowcharts, LaTeX sources, and compiled PDFs mechanically audited with `coqtop` (`About` and `Print Assumptions`).

## Repository Layout

- `engine/` — **500 pure-math `.v` modules** (`engine/_CoqProject`, `engine/README.md`): 1D number lines (`N01`–`N33`), core cylinders & Two Readings (`P00*`, including `P00F_TwoReadings.v`, `P00J_PolarMirrorCylinder.v`, `P00X_TensorGeometryCylinder.v`, `P00Y_AlphaFoldCylinder.v`, `P00Z_SimCylinders.v`), master cylinders and polyhedra (`P01`–`P07`, including `P07B_AICylinders.v` for 8 verified AI operator cylinders), analytic/spectral core (`P85*`, `P87*`), conjecture pinpoints (`P108`–`P119`), universal solver witnesses (`P120`–`P120g`, audited by `engine/audit_assumptions.sh`), and explicit card closures (`P201`–`P204`). Zero `Admitted`, zero custom `Axiom`, zero `Parameter`, zero `Conjecture`.
- `cards/` — **8 top-level SBP Explainer cards**, **72 numbered statement cards** (validated by `build_cards.py`), and the standalone NS-ERH monograph (`cards/special-ns-erh.json`).
- `papers/` and `papers/cards/` — Generated per-card workbooks (`*-workbook.html`), dependency flowcharts (`*-flowchart.html`), LaTeX sources (`*.tex`), compiled PDFs (`*.pdf`), and companion papers/monographs.
- `index.html` — Static GitHub Pages entry point built from `map_template.html` by `build_index.py`, listing all 8 explainers, 72 cards, cited Coq declarations with `Print Assumptions` status, and all 500 engine modules. All internal links are relative (`.nojekyll` is present for static hosting).
- `sdk/` and `sdk.html` — Multi-language **SBP 4–64-bit Number System SDK** (zero-dependency C11, C++17, Rust, Go 1.22+, Java 21+, and JavaScript ES module), including:
  - **Two Readings (`sdk/*/two_readings.*`)** with halve-and-square error reduction and AVX2 / WASM SIMD128 / scalar batch kernels (`sdk/c/sbp_two_readings.h`).
  - **Science & Simulation Cylinders (`sdk/science/`)** across all 6 languages (`P00Z_SimCylinders.v` + `sim_cylinders.wasm`).
  - **AI & ML Cylinders (`sdk/ml/`)** — verified `P07B_AICylinders.v` pure 32-bit C header (`sbp_ai_cylinders.h`), batch SIMD kernels (`sbp_ai_cylinders_simd.h`: AVX2 8/32-lane, WASM SIMD128 4/16-lane, scalar fallback for `dot`, `GEMV`, `GEMM`, `SBP8`, `Polar8`, `Softmax`, `RMSNorm`, `ReLU`, `RoPE`), plus `sbp_cnn_rnn.h` and `sbp_ml.h`.
  - **Freestanding WebAssembly (`sdk/wasm/`)** compiled with `-msimd128 -nostdlib` (`protostar_mhd.wasm`, `fusion_fieldlines.wasm`, `chem_suite.wasm`, `md_sbp.wasm`, `fluid_kerr.wasm`, `piezo_sbp.wasm`, `crypto_sbp.wasm`, `sim_cylinders.wasm`).
- **Interactive Pages:**
  - `sim-domains.html` — **10 physics, chemistry, biology, fluid & gravity labs** (Baby Star Collapse `100×100`, Fusion Donut W7-X/Tokamak, Chain Reaction Kinetics, Gray-Scott Pattern Dish, 2D Quantum Wave, Bouncing Atoms `3,000` zero-float MD, Acid & Enzymes, AlphaFold Protein Fold, Fluid Flow Tunnel `144×96`, Kerr Black Hole 9-Body).
  - `sbp-arduino.html` — **Robots & Chips** (7 interactive labs: 2-Joint Arm, Dual-Arm SCARA, 3-Arm Delta, Quadcopter Mixer, plus zero-float `piezo_sbp.wasm` **Piezo Actuator**, **PLL Clock Sync**, and **BLDC FOC Drone Motor**).
  - `sbp-crypto.html` — **Cryptography** (zero-float `crypto_sbp.wasm`, `5.7 KB`: exact FIPS 180-4 **SHA-256** 64-round avalanche vs. linear heat PDE, and toy-scale `n=32, q=12289` **Falcon** cyclotomic ring signature verifier).
  - `sbp-microcode.html` — **Hardware Core** (single shared mirror adder `sbp_mirror_adder_lowered.v` / `sbp_rebasing_mirror_adder_lowered.v`, 0 multipliers, 0 shifters, 0 DSP/BRAM).
  - `sbp-systolic.html` — **Systolic Array** (`4×4` polar/PDE grid with constant-step `±Q` rebase and 32-bit `LIN` physics tile).
  - `sbp-finances.html` — **Financial math** examples and comparisons.
- `archive/` — Historical Lean 4 `grh-lean` skeleton map (`archive/index-lean-map.html`, plus legacy `build.py` / `template.html`; text from [grh-lean](https://github.com/lsernau/grh-lean) is Apache 2.0, Copyright 2026 Anthropic, PBC).

## Key Verified Benchmarks (`gcc -O2 -march=native`, single-threaded)

| Kernel | Size | Measured Time | Reference |
| :--- | :--- | ---: | :--- |
| **SBP8 AVX2 GEMV** (`uint8_t`, 32-lane) | `128×512` | **`6.75 µs`** | `6.97×` vs. plain `f16` loop (`47.05 µs`) |
| **SBP8 AVX2 GEMM** (`uint8_t`, 32-lane) | `128×512 × 128×512` | **`0.78 ms`** | `7.76×` vs. plain `f16` loop (`6.05 ms`) |
| **SBP16 AVX2 GEMV** (`uint32_t`, 8-lane) | `128×512` | **`20.32 µs`** | `2.32×` vs. plain `f16` (`47.05 µs`) / `2.09×` vs. `f32` (`42.43 µs`) |
| **SBP16 AVX2 GEMM** (`uint32_t`, 8-lane) | `128×512 × 128×512` | **`2.63 ms`** | `2.30×` vs. plain `f16` (`6.05 ms`) / `2.08×` vs. `f32` (`5.46 ms`) |
| **Polar8 (`4:4`) Phase Turn** (32-lane) | `65,536` elements | **`1.11 µs`** | `59.15 GE/s`, exact wrap-free `S¹` |

## Screenshots

Captured from the built `index.html` served locally (headless Firefox, 1600×1000).

**Fractal View (default tab).** The core — P00 foundations (31 modules), N number lines (50), P01–P10 cylinders & polyhedra (20) — is drawn as a seed of three rings. Each module above the core is a copy of the seed with the core modules it reuses lit, orbited by copies of the modules it builds on. The right half shows the selected module's core reuse, cards and Coq source.

![Fractal View at the engine level: the core seed and the 16 top modules](docs/screenshots/01-main-dashboard.png)

![Fractal View opened on P108w_PrimeBlowupFilterErh, with its cards in the right half](docs/screenshots/02-fractal-view.png)

**Statements.** Explainers and statement cards, filterable by Coq status, cluster and module.

![Statements tab](docs/screenshots/03-statements.png)

**Monographs & Papers.** Flagship and suite monographs, classical hand-solved papers, with PDF, workbook, flowchart and Coq links.

![Monographs & Papers tab](docs/screenshots/04-monographs-papers.png)

Deep link to any module in the Fractal View: `index.html#fractal/<Module>`.

## Hosting & Rebuilding

To host on GitHub Pages, enable GitHub Pages from the repository root (`/`).

To rebuild the Coq engine, audit assumptions, regenerate cards/PDFs, and rebuild `index.html`:

```bash
cd engine && make -j12 && make audit
cd .. && python3 build_cards.py && python3 build_index.py
```

Pass `--no-pdf` to `build_cards.py` to skip the Docker `texlive/texlive` (`--user 1000:1000`) PDF build and emit HTML/TeX only.

## License

The files written for this repository are under `LICENSE.md`: the PolyForm Noncommercial License 1.0.0 with its patent license and patent defense sections removed, and modified to state explicitly that AI/ML model training is a commercial use (not permitted without a separate written license). No patent license is granted. Text taken from other repositories keeps the license of its source, as stated above.
