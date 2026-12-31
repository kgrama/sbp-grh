# SBP — One Universal Rebase-Aware Adder

**SBP (Sign By Position)** replaces separate integer, floating-point, transcendental, and FMA units with **one universal rebase-aware adder** (`sdk/ml/sbp_ai_kernel.h` / `sbp_uop_delta` / `sbp_vec_t`), formally verified in **Coq / Rocq 9.1.1** (`engine/`, **516 modules**, zero `Admitted` and zero custom axioms in `engine/`).

One code path compiles identically to **AVX2 (8-lane)**, **WebAssembly SIMD128 (4-lane)**, **scalar**, and lowered **Verilog RTL** (`0` multipliers, `0` shifters, `0` DSP/BRAM).

## Quick Links

1. **Try Live 8-Demo WASM AI Lab:** [`sbp-ai-demo.html`](sbp-ai-demo.html) / `index.html#ai-demo` (**12 KB** freestanding `wasm32 -msimd128`, zero Emscripten, zero libc, zero float)
2. **Inspect the Single Adder Code:** [`sdk/ml/sbp_ai_kernel.h`](sdk/ml/sbp_ai_kernel.h) & [`sdk/ml/sbp_ai_cylinders_simd.h`](sdk/ml/sbp_ai_cylinders_simd.h)
3. **Open Verified Proof Map:** `index.html#engine/fractal/P00F_TwoReadings` ([`engine/P00F_TwoReadings.v`](engine/P00F_TwoReadings.v), [`engine/P07B_AICylinders.v`](engine/P07B_AICylinders.v), [`engine/P07J_SuperblockScale.v`](engine/P07J_SuperblockScale.v)–[`engine/P07P_SBP8Polar8SNR.v`](engine/P07P_SBP8Polar8SNR.v))

## Measured 1-Thread CPU Benchmarks

Measured single-threaded (`cc -O2 -march=native`) against system **`llama.cpp / ggml 0.9.7`** (`libggml-cpu.so`) and **`PyTorch 2.9.1+cu128`**. `vLLM` is not installed locally.

| Op (1-thread CPU) | SBP (`sdk/ml/` AVX2) | `llama.cpp / ggml 0.9.7` | `PyTorch 2.9.1` |
| :--- | ---: | ---: | ---: |
| **RoPE 4,096** | **`Polar8` 0.07 µs · `Polar16` 0.14 µs** (0 drift) | — | `f32` 10.69 µs |
| **RMSNorm-scale 4,096** | **`SBP16` 0.43 µs** (scale step) | `F32` 3.53 µs (full norm) | `f32` 12.59 µs (full norm) |
| **SiLU 4,096** | **`SBP16` 0.95 µs** | `F32` 1.51 µs | `f32` 4.44 µs |
| **SwiGLU 4,096** | **`SBP16` 1.24 µs** | — | `f32` 6.36 µs |
| **Softmax 4,096** | **`SBP16` 1.65 µs** | `F32` 4.25 µs | `f32` 4.36 µs |
| **GEMV 128×512** | `SBP4` **2.80 µs** · `SBP8` 3.10 µs · `SBP16` 5.37 µs | `Q8_0` 2.87 µs · `F16` 3.00 µs · `Q4_0` 3.60 µs · `BF16` 4.93 µs | `f32` 5.43 µs · `f16` 9.99 µs · `bf16` 11.73 µs |
| **GEMM 128×512×128** | `SBP4` **236.07 µs** · `SBP8` 251.30 µs · `SBP16` 428.42 µs | `Q8_0` 196.39 µs · `Q4_0` 242.14 µs · `BF16` 268.22 µs | `f32` 177.59 µs · `bf16` 4,930.65 µs · `f16` 5,113.48 µs |
| **4-bit `SBP4` / `Q4_0`** | 4.50 bpe (18 B/32) · 5.7 GOPS WASM SIMD128 | 4.50 bpe (18 B/32, FP16 scale) | — |

## What Runs on the Single Adder

- **50.05M-Param `S4` Hybrid (`diff0 → cnn0 → rnn0 → c0(KV0)`, TinyShakespeare `1.0M` train / `111.5K` val, 1 CPU thread, 0 float, 0 GPU):**
  - `Polar8 (7:1)` 8-bit: **`50.05%`** top-1 · **`1.904 nats`** (`2.747 BPC`, ppl `6.7`) · `47.73 MB` · **`41.7 ms` train** (`24.1 M tok/s`)
  - `P07L` 4.50-bpe 4-bit: **`49.90%`** top-1 (`-0.15 pt`) · **`1.917 nats`** (`2.765 BPC`, ppl `6.8`) · **`26.85 MB`** (`1.78×` smaller)
  - Formal proofs: `P07Q_FractalCNNTokenizer.v`, `P07R_FractalCNNTraining.v`, `P07S_Looped7LayerModel.v`, `P07T_S4RepoPipelineFix.v`, `P07U_SGDToAdamWHandoff.v`, `P07V_SBPInferTrainUnified.v` (0 `Admitted`, 0 custom axioms); C headers: `sdk/ml/sbp_ftok_cnn.h`, `sdk/ml/bench_s4_native_wide.c`.
  - Audited Llama-3-8B `bench_s4_native_wide.c` (`V=2048`, `D=128`, 0 `int16_t` shadow, 0 float/exp/log in train/gate, audit **`0 CRITICAL / 0 HIGH / 5 MEDIUM`**): `P71-8bit` Ep 3 best `val_nll=14.2490 nats` / `top1=4.95%` (Ep 4 rolled back via integer `ROLLBACK_ALL_LAYERS`); direct packed `P07L-4.5bpe` (`147,456 B`, `1.78×` smaller, zero unpack) `val_nll=7.4580 nats` (`2.911 BPC eq`, `ppl=1733.69`, `top1=3.48%`). Greedy decode currently repeats `','`.
- **AI Demos (`sbp-ai-demo.html`, `assets/wasm/sbp_ai_demo.wasm`):** 9 demos (8 live WASM SIMD128 looped demos + Demo 9: 50.05M S4 Hybrid benchmark & sample viewer) using `SBP8`+`Polar8` training (`[2, 253]`, zero sentinels) and `SBP4`+`Polar4` inference (4.50 bpe):
  1. Fractal Tokenizer + Radix Prefix KV + FlashAttention
  2. Oracle + Self-MTP (8 slots) + Affine Align + Guardrail
  3. MoE Router + AltUp + Sparse Draft
  4. Looped CNN / Conv-Mixer
  5. Looped RNN / GRU + PolarSSM (0 phase drift)
  6. Vision Tower (live 16×16 drawable canvas → 4×4 patches)
  7. Audio Tower (64-sample waveform → quarter-turn DFT spectrum, 0 drift)
  8. Image Recognition (4-shape `SBP4` SIMD128 classifier + guardrail margin)
- **AI & ML SDK (`sdk/ml/`):** `sbp_ai_kernel.h` (`gemm`/`gemv`, `softmax`, `rmsnorm_scale`, `relu`, `gate_comp`, `gru_blend`, `rope`, `opt_update`, `sigmoid`, `tanh`, `silu`, `swiglu`, `gelu`, `leaky_relu`), `sbp_ai_cylinders_simd.h` (`sbp_ai_dot_sbp8_n`, `sbp_ai_dot_sbp4_n`), `sbp_extracted_base.h` (`P09Z_ExtractedBaseMatmul.v` table-free dense dot + extracted complex bases & row-variability classifier), `sbp4_block.h`, `sbp4_tiled.h` (`sbp4_gemv_soa_tiled`, `polar4_gemv_soa_tiled`, `sbp4_gemm_soa_4x4`, `polar4_gemm_soa_4x4`), `sbp8_train_tile.h`, `sbp_radix_kv.h`, `sbp_fractal_tok.h` + `sbp_ftok_cnn.h` (`0.11 µs` encode / `0.58 µs` + 4L CNN p50 on 64 B sensor frames), plus Rust/Go/Java/JS ports.
- **Hardware & RTL (`riscv/`, `arduino/`):** Coq→Verilog lowered single mirror adder (`sbp_mirror_adder_lowered.v`, `sbp_rebasing_mirror_adder_lowered.v`), `4×4` systolic array (`sbp-systolic.html`), zero-FPU robotics (`sbp-arduino.html`).
- **Science, Crypto & Formal Proofs:** 10 freestanding WASM physics/chem/bio/fluid labs (`sim-domains.html`), SHA-256 & Falcon ring lab (`sbp-crypto.html`), zero-float **Falcon-512 & FIPS 202** stack verified bit-for-bit across Coq (`P09AA`–`P09AE`), extracted OCaml (`zarith`), C99 (`sdk/crypto/falcon512_sbp.h`), Python 3 (`sdk/crypto/falcon512_sbp.py`), and JS (`sdk/crypto/falcon512_sbp.mjs`), and **533 Rocq 9.1.1 modules** (`engine/`), including `P09A_CommonSBPKernel.v`, `P09B_AICylinders.v`, `P09K_SBPQuants.v`, `P09P_SBP8Polar8SNR.v`, `P09Z_ExtractedBaseMatmul.v`, `N35_TQOrbitLine.v`, `P205_LanglandsSpecialCases.v`, and `P206_BlochSpinSurface.v`.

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

## License

The files written for this repository are under `LICENSE.md`: the PolyForm Noncommercial License 1.0.0 with its patent license and patent defense sections removed, and modified to state explicitly that AI/ML model training is a commercial use (not permitted without a separate written license). No patent license is granted. Text taken from other repositories keeps the license of its source.
