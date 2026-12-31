# SBP — Universal Arithmetic, Geometric & Algebraic Core

**SBP (Sign By Position)** is a **universal arithmetic, geometric, and algebraic core** built on an **arbitrary-bitwidth number line** (parameterized by width `W` in Rocq 9.1.1; instantiated at concrete widths `SBP4/8/16/32/64` and `Polar4/8/16` in shipped SDK/WASM targets) that seamlessly operates as **log, complex, and polar** numbers.

Because the math is formally proved and extracted in **Coq / Rocq 9.1.1** (`engine/_CoqProject`: **533 compiled modules**, zero `Admitted` and zero custom axioms *in `engine/`*; plus 6 OCaml extraction drivers = 539 `.v` files including `engine/polar/`), one core lowers to **Verilog RTL** (`0` multipliers, `0` shifters, and `0` architectural carry flags in `sbp_mirror_adder_lowered.v` / `sbp_rebasing_mirror_adder_lowered.v`; FPGA uses standard `CARRY4`/`CCU2C` fabric cells), **AVX2 (8-lane)**, **WASM SIMD128 (4-lane)**, **scalar**, and **7 bit-exact SDK languages**.

## Choose Your Path

| Goal | Start Here | What You'll See |
| :--- | :--- | :--- |
| **Core IP & Silicon Buyers** | [`sbp-finances.html`](sbp-finances.html) · `index.html#riscv` | Consolidation economics, 3 RISC-V tiers, `sbp_mirror_adder_lowered.v` (`0 DSP / 0 BRAM`) |
| **Engineers & Developers** | [`sdk.html`](sdk.html) · [`sdk/ml/sbp_ai_kernel.h`](sdk/ml/sbp_ai_kernel.h) | 3-line Quickstart, 7-language bit-exact SDK, 21 AI kernel headers, zero-FPU robotics |
| **Just Curious (Interactive)** | [`try.html`](try.html) · [`sim-domains.html`](sim-domains.html) | Live 6 × 4 sandbox, 11 science/physics/bio labs, SHA-256 & Falcon-512 labs |
| **Experimental AI Demos** | [`sbp-ai-demo.html`](sbp-ai-demo.html) | **8 live WASM SIMD128 demos + Demo 9 benchmark viewer = 9 total** (12 KB freestanding binary) |
| **Math → Extracted Code** | `index.html#engine/fractal/P00F_TwoReadings` | [`engine/P00F_TwoReadings.v`](engine/P00F_TwoReadings.v), [`engine/P09B_AICylinders.v`](engine/P09B_AICylinders.v), [`engine/P09J_SuperblockScale.v`](engine/P09J_SuperblockScale.v)–[`engine/P09P_SBP8Polar8SNR.v`](engine/P09P_SBP8Polar8SNR.v) |

> **Why is `grh` in the URL?** This repository began as a formalization exploring the Generalized Riemann Hypothesis (`grh-lean-map`, originally planned in Lean and built in **Coq / Rocq 9.1.1**). The balanced, arbitrary-bitwidth integer arithmetic developed for those proofs (SBP) grew into a standalone universal core and SDK; the GRH/Langlands work remains cleanly separated in the **Research** track.

## Measured 1-Thread CPU Benchmarks

Single-threaded on **AMD Ryzen 5 PRO 5675U** (`OMP_NUM_THREADS=1`, `-O3 -march=native -mavx2`, 30 warmup / 200 runs median for GEMM; zero unpack on packed `Polar4/8/16` & `SBP4/8/16` formats) against system **`llama.cpp / ggml 0.9.7`** (`libggml-cpu.so.0.9.7`) and **`PyTorch 2.9.1+cu128`**. `vLLM` is not installed locally. Timings match `index.html#llm`.

| Op (1-thread CPU) | SBP (`sdk/ml/` AVX2) | `llama.cpp / ggml 0.9.7` | `PyTorch 2.9.1` |
| :--- | ---: | ---: | ---: |
| **RoPE 4,096** | **`Polar8` 0.07 µs · `Polar16` 0.14 µs** (0 drift) | — | `f32` 10.69 µs |
| **RMSNorm-scale 4,096\*** | **`SBP16` 0.43 µs** (scale step only\*) | `F32` 3.53 µs (full norm) | `f32` 12.59 µs (full norm) |
| **SiLU 4,096** | **`SBP16` 0.92 µs** | `F32` 1.46 µs | `f32` 4.44 µs |
| **SwiGLU 4,096** | **`SBP16` 1.23 µs** | — | `f32` 6.36 µs |
| **Softmax 4,096** | **`SBP16` 1.64 µs** | `F32` 4.17 µs | `f32` 4.36 µs |
| **GEMV 128×512** | `SBP4` **2.80 µs** · `SBP8` 3.10 µs · `SBP16` 5.37 µs | `Q8_0` 2.87 µs · `F16` 3.00 µs · `Q4_0` 3.60 µs · `BF16` 4.93 µs | `f32` 5.43 µs · `f16` 9.99 µs · `bf16` 11.73 µs |
| **GEMM 128×512×128 (Polar packed)** | **`Polar4` 1.80 µs · `Polar8` 2.46 µs · `Polar16` 3.57 µs** (`O(MK+NK)`) | `F16` 172.01 µs · `Q8_0` 196.95 µs | `f32` 176.40 µs |
| **GEMM 128×512×128 (SBP `P00F.vadd`)** | `SBP8` **200.48 µs** · `SBP4` SoA 227.08 µs · `SBP4` pkt 265.44 µs · `SBP16` 419.65 µs | `Q4_0` 245.50 µs · `BF16` 268.44 µs | `f16` 4,359.88 µs · `bf16` 4,532.15 µs |
| **4-bit `SBP4` / `Q4_0`** | 4.50 bpe (18 B/32) · 5.7 GOPS WASM SIMD128 | 4.50 bpe (18 B/32, FP16 scale) | — |

*\*Benchmark caveats: `RMSNorm-scale` measures the scale step only and is not directly comparable to full `RMSNorm`. `Polar4/8/16` packed GEMM uses exact `O(MK+NK)` log-domain row/col-sum collapse (no per-pair carry/exp step). On the full per-pair carry `P00F.vadd` GEMM path, `SBP8` (`200.48 µs`) and `SBP4` SoA (`227.08 µs`) beat `ggml Q4_0` (`245.50 µs`) and `BF16` (`268.44 µs`), while `ggml F16` (`172.01 µs`), `PyTorch f32` (`176.40 µs`), and `ggml Q8_0` (`196.95 µs`) lead slightly.*

## One Core, Many Domains

- **Hardware & RTL (`riscv/`, `arduino/`):** Coq→Verilog lowered mirror adder (`sbp_mirror_adder_lowered.v`, `sbp_rebasing_mirror_adder_lowered.v` — 0 dedicated multipliers, 0 shifters, 0 DSP/BRAM; helper RTL modules such as `sbp_reading_domains.v` and `sbp_systolic_pe.v` use shifts), `4×4` systolic array (`sbp-systolic.html`), zero-FPU robotics (`sbp-arduino.html`).
- **AI & ML SDK (`sdk/ml/`):** `sbp_ai_kernel.h` (`gemm`/`gemv`, `softmax`, `rmsnorm_scale`, `relu`, `gate_comp`, `gru_blend`, `rope`, `opt_update`, `sigmoid`, `tanh`, `silu`, `swiglu`, `gelu`, `leaky_relu`), `sbp_ai_cylinders_simd.h`, `sbp_extracted_base.h` (`P09Z_ExtractedBaseMatmul.v`), `sbp4_block.h`, `sbp4_tiled.h`, `sbp8_train_tile.h`, `sbp_radix_kv.h`, `sbp_fractal_tok.h` + `sbp_ftok_cnn.h`, `bench_qwen25_sbp.c` (default **`SBP4` `4.50 bpe` / `265.0 MB` + input fractal CNN `0.891 µs` + output fractal `lm_head` `14.09 ms` / `4.6 MB` sig**; optional `--sbp8`), plus Rust/Go/Java/JS ports.
- **AI Demos (`sbp-ai-demo.html`, `assets/wasm/sbp_ai_demo.wasm`):** **8 live WASM SIMD128 looped demos + Demo 9 benchmark viewer (9 total)** using finite `SBP8`+`Polar8` training (`[2, 253]`) and `SBP4`+`Polar4` inference (4.50 bpe).
- **Science & Crypto:** **11** interactive physics/chem/bio/fluid/gravity/condensate WASM labs (`sim-domains.html`: mix of pure-integer zero-float modules and hybrid SBP + `sdk/c/sbp.c` labs); zero-float **Falcon-512 & FIPS 202** stack verified bit-for-bit across Coq (`P09AA`–`P09AE`), extracted OCaml (`zarith`), C99 (`sdk/crypto/falcon512_sbp.h`), Python 3 (`sdk/crypto/falcon512_sbp.py`), and JS (`sdk/crypto/falcon512_sbp.mjs`).
- **Formal Proofs (`engine/`):** **533 compiled Rocq 9.1.1 modules** in `engine/_CoqProject` (zero `Admitted` / zero custom axioms *in `engine/`*; separate from unfinished drafts in `tmp/`), including `P00F_TwoReadings.v`, `P09A_CommonSBPKernel.v`–`P09Z_ExtractedBaseMatmul.v`, `P09AA`–`P09AE`, `N35_TQOrbitLine.v`, `P205_LanglandsSpecialCases.v`, and `P206_BlochSpinSurface.v`.

### Experimental Research (Not Production LLM Ready)

- **50.05M-Param `S4` Hybrid (`diff0 → cnn0 → rnn0 → c0(KV0)`, TinyShakespeare `1.0M` train / `111.5K` val, 1 CPU thread, 0 float, 0 GPU):**
  - `Polar8 (7:1)` 8-bit: **`50.05%`** top-1 · **`1.904 nats`** (`2.747 BPC`, ppl `6.7`) · `47.73 MB` · **`41.7 ms` single-pass integer count/update training** (`24.1 M tok/s`, non-backprop integer accumulation — not full dense SGD backprop)
  - `P09L` 4.50-bpe 4-bit: **`49.90%`** top-1 (`-0.15 pt`) · **`1.917 nats`** (`2.765 BPC`, ppl `6.8`) · **`26.85 MB`** (`1.78×` smaller)
  - Formal proofs: `P09Q_FractalCNNTokenizer.v`, `P09R_FractalCNNTraining.v`, `P09S_Looped7LayerModel.v`, `P09T_S4RepoPipelineFix.v`, `P09U_SGDToAdamWHandoff.v`, `P09V_SBPInferTrainUnified.v` (0 `Admitted`, 0 custom axioms in `engine/`); C headers: `sdk/ml/sbp_ftok_cnn.h`, `sdk/ml/bench_s4_native_wide.c`.
  - Audited Llama-3-8B architecture template bring-up (`bench_s4_native_wide.c`, `V=2048`, `D=128`, 0 `int16_t` shadow, 0 float/exp/log in train/gate, audit `0 CRITICAL / 0 HIGH / 5 MEDIUM`): `P71-8bit` Ep 3 best `val_nll=14.2490 nats` / `top1=4.95%`; direct packed `P09L-4.5bpe` (`147,456 B`, `1.78×` smaller) `val_nll=7.4580 nats` (`2.911 BPC eq`, `ppl=1733.69`, `top1=3.48%`). **Greedy decode currently repeats `','` — excluded from production readiness claims.**

## Rebuilding

```bash
# 1. Coq / Rocq engine & audit
cd engine && make -j12 && make audit

# 2. Freestanding WASM SIMD128 AI demos (12 KB)
clang --target=wasm32 -msimd128 -O2 -nostdlib -Wall -Wextra \
  -I sdk/ml/wasm_compat -I sdk/ml -I sdk \
  -Wl,--no-entry -Wl,--export-dynamic -Wl,--allow-undefined \
  -o assets/wasm/sbp_ai_demo.wasm sdk/ml/sbp_ai_demo_wasm.c

# 3. Cards & GitHub Pages site
python3 build_cards.py --no-pdf && python3 build_index.py
```

## AI Usage Disclosure

Mathematical architecture, SBP solver design, and exact scoping of proved versus conditional or open statements are due to the author (K. Grama); Rocq/Coq 9.1.1 formalization, mechanical `Print Assumptions` auditing, multi-language library ports, verification tests, and workbook/site drafting were assisted by AI. The author takes full responsibility for the final content.

## License & Commercial Evaluation

The files written for this repository are under [`LICENSE.md`](LICENSE.md): the PolyForm Noncommercial License 1.0.0 with its patent license and patent defense sections removed, and modified to state explicitly that AI/ML model training is a commercial use (not permitted without a separate written license). **Patent status: Patent pending.**

`LICENSE.md` alone does not authorize commercial evaluation or grant patent rights. For a separate signed **30-day software** or **90-day RTL evaluation agreement** (mutual NDA available) or commercial pricing (discussed via email + NDA), email **[info@threetwoimc.com](mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry)**. GitHub Issues is reserved for noncommercial bugs and technical questions.
