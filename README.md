# SBP Documentation

This repository is a static documentation site and statement-card index for the **SBP Universal Solver formal proof engine** in **Coq / Rocq 9.1.1** (`engine/`). Every statement card, dependency flowchart, interactive workbook, and printable PDF is mechanically verified against the compiled Coq modules using `coqtop` (`About` and `Print Assumptions`).

## Repository Layout

- `engine/` — **322 pure-math `.v` modules** (`engine/_CoqProject`, `engine/README.md`): 1D number lines (`N01`–`N33`), core cylinders (`P00*`, including `P00X_TensorGeometryCylinder`), master cylinders and polyhedra (`P01`–`P03`), analytic/spectral core (`P85*`, `P87*`), conjecture pinpoints (`P108`–`P119`, including `P113c_BealConjecture`, `P116k_IntegerDynamicsAndPrimes`, `P116l_GeometryOpenProblems`, `P116n_MatrixMultiplication`, `P116o_ClassicalIntegerOpenProblems`, `P116p_GeometryOpenProblems2`, `P116q_MatrixMultOpenProblems`), universal solver witnesses (`P120`–`P120g`, 86 declarations audited by `engine/audit_assumptions.sh`), and explicit card closures (`P201`–`P204`). Zero `Admitted`, zero custom `Axiom`, zero `Parameter`, zero `Conjecture`.
- `cards/` — **7 top-level SBP Explainer cards** (`explainer-01-sbp-word.json`–`explainer-07-polyhedra-universal-solver.json`: SBP word, complex number lines, core/specialized cylinders, half-space polyhedra & Universal Solver), **69 numbered statement cards** (`01`–`69`, including `#42` Tensor Geometry, `#43` Beal, `#44`–`#50` open problems, `#51`–`#54` EH/Lehmer/Schanuel/BSD, `#55`–`#60` classical integer open problems, `#61`–`#65` geometry open problems, `#66`–`#69` matrix-multiplication/tensor-rank open problems), and the standalone NS-ERH monograph (`cards/special-ns-erh.json`), all validated by `build_cards.py`.
- `papers/` and `papers/cards/` — Generated per-card workbooks (`*-workbook.html`), dependency flowcharts (`*-flowchart.html`), LaTeX sources (`*.tex`), compiled PDFs (`*.pdf`), and companion papers/monographs.
- `index.html` — Static GitHub Pages entry point built from `map_template.html` by `build_index.py`, listing the 7 top-level SBP explainers first, 1 standalone monograph, all 69 statement cards, cited Coq declarations with `Print Assumptions` status, and all 322 engine modules. All internal links are relative (`.nojekyll` is present for static hosting).
- `sdk/` and `sdk.html` — Multi-language **SBP 4–64-bit Number System SDK** (zero-dependency C11, C++17, Rust, Go 1.22+, Java 21+, and JavaScript ES module, plus freestanding 4/8/16/32-bit pure-integer **WebAssembly (`wasm32`)** and **WebGPU (`WGSL`)** backends) with documentation in [`sdk/README.md`](sdk/README.md), 379 Rocq 9.1.1 ground-truth vectors (`sdk/vectors.json`), the reproducible `stillwater/universal` benchmark wrapper ([`run.sh`](run.sh)), and the interactive browser workbench (`sdk.html`).
- `archive/` — Historical Lean 4 `grh-lean` skeleton map (`archive/index-lean-map.html`, plus legacy `build.py` / `template.html`; text from [grh-lean](https://github.com/lsernau/grh-lean) is Apache 2.0, Copyright 2026 Anthropic, PBC).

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
