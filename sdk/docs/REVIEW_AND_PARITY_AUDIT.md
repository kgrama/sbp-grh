# Technical Review & Cross-Language Parity Audit

Formal technical review of the **SBP 4–64-bit Number System SDK** (`sdk/c`, `sdk/rust`, `sdk/go`, `sdk/java`, `sdk/js`) and the **4/8/16/32-bit pure-integer targets** (`sdk/wasm`, `sdk/wgsl`), grounded in line-by-line inspection and live execution of all test suites against `sdk/vectors.json` (Rocq 9.1.1) and engine tables (`P06`, `P07`, `P08`).

---

## 1. Executive Assessment

The SDK is a remarkably clean, self-contained, zero-dependency implementation of SBP unit-offset arithmetic across five language ecosystems (six APIs including the C++17 wrapper). All **171/171 Rocq 9.1.1 ground-truth assertions** pass in every language, alongside Berkeley TestFloat-style boundary suites, exhaustive small-float suites (`binary16`, `minifloat8`, `minifloat6`, `minifloat4`), and dynamic-range verification.

### Verified Strengths
- **Bit-exact Rocq parity with zero major numerical divergences:** All 12 proof groups in `sdk/vectors.json` match identically across C11, Rust, Go, Java 21+, and JavaScript.
- **Overflow-free wide intermediates:** C11 (`u256_mul_div_round`) and Rust eliminate intermediate overflow in cross-format scaling via GCD reduction + 256-bit long division; Go (`math/big.Int`), Java (`BigInteger`), and JS (`BigInt`) operate in exact arbitrary precision.
- **62-bit `SBP64` IEEE round-trip accuracy:** `from_double` uses a 106-bit Dekker `LN2_HI + LN2_LO` split (`ln_base == 1.0 && lin_bits >= 32`), preserving 1-LSB round-trip exactness even at high `idx` (e.g., `idx = 100`).
- **Inverted base safety:** Base `ALPHA` ($\alpha \approx 1/137.036 < 1$, `ln_base < 0`) properly flips underflow/overflow clamping and offset-conversion sign.
- **Clean compilation:** C11 compiles cleanly under `-std=c11 -O2 -Wall -Wextra -Werror`; Go passes `go vet ./...`; Java compiles cleanly under `-Xlint:all -Werror`; Rust compiles with zero warnings and zero external dependencies.

---

## 2. Cross-Language Parity Audit

### Summary Table

| # | Severity | Area | C11 / C++17 | Rust | Go 1.22+ | Java 21+ | JavaScript |
|---|---|---|---|---|---|---|---|
| 1 | **Medium** | `Word` equality semantics | Format-aligning (`operator==`) | Format-aligning (`PartialEq`) | Format-aligning (`Equals`) | **Structural** `(fmt, bits)` | Format-aligning (`.equals`) |
| 2 | **Medium** | Invalid `scale_den == 0` / `ln_base == 0` | Silent fallback to `Base::E` / IEEE guard | Silent fallback to `Base::E` / IEEE guard | Silent fallback to `BaseE` / IEEE guard | Silent fallback to `Base.E` / IEEE guard | Throws `RangeError` |
| 3 | **Minor** | API surface & metadata asymmetries | See Section 2.3 | See Section 2.3 | See Section 2.3 | See Section 2.3 | See Section 2.3 |
| 4 | **Minor** | Unchecked preconditions & test gap | No `sbp.hpp` test file | — | — | — | — |

---

### 2.1 Medium — `Word` Equality Semantics Divergence

- **C++17** `sbp::Word::operator==` (`sdk/c/sbp.hpp:89-93`), **Rust** `SbpWord::eq` (`sdk/rust/src/lib.rs:718-723`), and **JS** `SbpWord.equals` (`sdk/js/sbp.js:790-796`) align both operands to the wider format via `convert_format` before comparing bits.
- **Java** `public record Word(Format fmt, BigInteger bits)` (`sdk/java/sbp/Sbp.java:217`) uses the compiler-generated record `equals`, which performs **strict structural equality** on `fmt` (reference equality on `Format`, since `Format` does not override `equals`) and `bits`.

**Impact:** In Java, two `Word` instances representing the exact same value in different `Format` objects (e.g., `SBP8` vs `SBP16`, or two separately constructed `Format` instances) compare unequal with `.equals()`.

**Recommendation:** Override `equals` (and `hashCode` or document non-alignment) on `Sbp.Word`, or explicitly align formats via `Sbp.convertFormat` before comparing in Java.

---

### 2.2 Medium — Invalid `scale_den == 0` and `ln_base == 0` Handling

- **`scale_den == 0` in `normalize_base`:**
  - C11 (`sdk/c/sbp.c:27-33`), Rust (`sdk/rust/src/lib.rs:103-105`), and Java (`sdk/java/sbp/Sbp.java:39-43`) silently substitute `Base::E` (`1/1`, `ln_base = 1.0`).
  - JavaScript (`sdk/js/sbp.js:61`) throws `RangeError("SBP base scaleDen cannot be zero")`.
- **`ln_base == 0` in `from_double`:**
  - JavaScript (`sdk/js/sbp.js:1129`) throws `RangeError("lnBase cannot be 0")`.
  - C11, Rust, and Java proceed into IEEE division by zero and rely on `!isfinite` guards to clamp to `neg_inf`/`pos_inf`.

**Impact:** Callers validating user-supplied bases will observe silent fallback in C/Rust/Java vs thrown exceptions in JS.

**Recommendation:** Validate `scale_den != 0` and `ln_base != 0` at application boundaries, or harmonize error handling across the SDK.

---

### 2.3 Minor — API Surface & Metadata Asymmetries

| Item | Observed Difference | Locations |
|---|---|---|
| `Word.gray()` | Present in Java and JS; absent in C++17 and Rust. | `Sbp.java:265`, `sbp.js:788` |
| `Word.toDouble()` | Present in JS only. | `sbp.js:789` |
| `sbp_mirror_add`/`sub`/`reflect` | Inline convenience helpers present in C11 only. | `sbp.h:175-177` |
| `scale_base` naming | JS and Java update `name` to `"<name>^<k>"`; C11 and Rust retain the original static `name` string (zero-allocation). | `sbp.c:53-62`, `lib.rs:124-133`, `sbp.js:75-85`, `Sbp.java:62-65` |
| `scale_base` overflow | Rust uses `saturating_mul` on `scale_num`; C11 uses unchecked `sbp_i128` multiply. | `lib.rs:130`, `sbp.c:59` |
| `Base.GENERIC` | Exported as an alias for `Base.E` in Java only. | `Sbp.java:80` |
| Unary reciprocal vs conjugate | `~a` (C++ `Word`) / `!a` (Rust `SbpWord`) is reciprocal, while `~z` (C++ `Polar`) / `!z` (Rust `SbpPolar`) is **conjugate**. | `sbp.hpp:83,112`, `lib.rs:766,995` |
| `fwht` allocation | In-place mutation in C11, Rust, and Java; allocating copy in JS. | `sbp.c:1047`, `lib.rs:1301`, `Sbp.java:1000`, `sbp.js:1317` |
| `mod_inverse` return type | `bool` + `*out` in C11; `Option<i64>` in Rust; nullable `BigInteger`/`BigInt` in Java/JS. | `sbp.h:275`, `lib.rs:1289`, `Sbp.java:987`, `sbp.js:1300` |

---

### 2.4 Minor — Unchecked Preconditions, Footguns & Test Gap

1. **Bit-width shifts on Polar / `L_C` ops:** `polar_rot90`/`cx_rot90` shift by `wt - 2` (requires `wt >= 2`). `polar_mul`/`div`/`recip`/`neg` and `cx_neg`/`imag` require `wr >= 1`, `wt >= 1`, and in C11/Rust `wr + wt <= 64` to avoid UB/overflow.
2. **`fwht` / `fwht_inplace` power-of-2 requirement:** Passing an array whose length `n` is not a power of 2 silently executes a truncated butterfly loop without returning an error.
3. **`sign_by_position(nan) == true`:** Matches Coq `P00_NumberLine.sign_by_position`, which checks `c >= msb`. Always call `classify()` or `is_sentinel()` first.
4. **Separate `ln_base` parameter on IEEE bridge functions:** `sbp_to_double` / `sbp_from_double` (and `f32`/`log10`/`linear_offset` variants) take `ln_base` explicitly rather than reading `fmt.base.ln_base` (JS defaults it). Passing a mismatched `ln_base` silently produces wrong values.
5. **Compiler requirement for C11:** `sdk/c/sbp.h:28-29` uses GCC/Clang `__int128` and `unsigned __int128`; native MSVC requires Clang-CL or a portable 128-bit fallback.
6. **C++17 test coverage gap:** `sdk/c/sbp.hpp` has no dedicated automated test file in `sdk/c/` (only `test_sbp.c`, `test_berkeley.c`, and `test_ieee_small.c` exist). Adding a `test_sbp.cpp` covering `sbp::Word`, `sbp::Polar`, and cross-format alignment is recommended.
7. **`sbp_floor_div` / `sbp_round_half_away` with `den == 0`:** Rust panics, Java throws `ArithmeticException`, JS throws `RangeError`, and C11 triggers division-by-zero UB.

---

## 3. Verification & Conformance Guide

### 3.1 Rocq 9.1.1 Ground-Truth Suite (`sdk/vectors.json`, 379 Assertions)

| Proof Group | Cases | Assertions | What Is Verified |
|---|---:|---:|---|
| `presets` | 7 | 42 | `msb`, `one`, `negOne`, `largestPos`, `posInf`, `nan` for `SBP4`–`SBP64` |
| `line_ops` | 8 | 32 | `line_add`, `line_sub`, `line_reflect`, `line_scale` across `M = 0` and all 7 presets (`SBP4`–`SBP64`) |
| `klein` | 16 | 48 | `N01` Klein four-group (`notSign`, `notMult`, `notMsb`) across all 7 presets (`SBP4`–`SBP64`) |
| `vadd` | 28 | 56 | `P00F.vadd` four sign cases, cancellation, and auto-rebase across all 7 presets (`SBP4`–`SBP64`) |
| `unit_ops` | 35 | 70 | Signed `unit_mul`, `unit_div`, and `unit_recip`, sentinels, and auto-rebase across all 7 presets (`SBP4`–`SBP64`) |
| `cx` | 8 | 48 | `N07`/`P00J` 0-carry bitwise complex symmetries (`16`, `32`, and `64`-bit packed words) |
| `polar` | 5 | 35 | `P00G` polar `mul`, `div`, `add`, `sub`, `conj`, `recip`, `z * recip(z) == (Hr, 0)` (`16`, `32`, and `64`-bit packed words) |
| `gray` | 13 | 26 | `gray_encode` / `gray_decode` bijection (`4`, `8`, `16`, `32`, `48`, and `64`-bit) |
| `qleg` | 11 | 11 | Legendre symbol `qleg(p, n)` |
| `div_conv_qleg` | 3 | 3 | Divisor convolution `(1 * qleg_p)(n)` |
| `radical` | 4 | 4 | `radical(n)` |
| `eisenstein` | 4 | 4 | `eisenstein_norm(a, b)` (incl. 64-bit-scale norm) |
| **Total** | | **379** | **PASS in C11, Rust, Go 1.22+, Java 21+, and JavaScript** |

### 3.2 Additional Automated Suites

| Suite | Languages | Coverage |
|---|---|---|
| **Berkeley TestFloat Boundary Suite** | C11 (`test_berkeley.c`), Rust (`tests/berkeley.rs`), Go (`sbp_test.go`), Java (`TestSbp.java`), JS (`test_berkeley.mjs`) | Integer boundaries, Gray bijection, IEEE `f32`/`f64` subnormal/normal/max/sentinel boundaries across all 7 presets × 13 bases (including `ALPHA`), overflow recovery, and all 49 mutual format conversions |
| **Exhaustive Small-Float Suite** | C11 (`test_ieee_small.c`), Rust (`tests/ieee_small.rs`), Go (`sbp_test.go`) | Exhaustive over every bit pattern of `binary16` (1:5:10), `minifloat8` (1:4:3), `minifloat6` (1:3:2), and `minifloat4` (1:2:1) into all 7 SBP presets (sign-mirror symmetry, half-ULP round-trip, monotonicity) |
| **Width-Tier Equivalence Suite** | Rust (`width_tiers_match_128bit_reference`), Go (`TestWidthTiersMatchBigIntReference`) | 50,000 randomized trials per preset confirming `wline_add`/`sub`/`reflect` match arbitrary-precision modular reference |
| **Dynamic Range & BigInt (0 floats)** | JS (`test_dynamic_range.mjs`) | SBP-native exact BigInt verification across all 7 presets × 13 bases (uniform step = `one + 1`, two-domain homomorphisms, auto-rebase chains, 49 pairs, 64-bit polar/cx) |
| **SBP4/8/16 vs BF16 & F16 Comparator** | JS (`test_sbp_vs_bf16_f16.mjs`), Browser (`sdk.html`) | Exact `SBP64` BigInt code-space ruler across normal, F16 subnormal cliff (`scaleBase(base, 3)`), and 24-op chained two-domain ops (`SBP16` beats both `BF16` & `F16`, 0-ULP internal drift) |
| **WebAssembly (`wasm32`) Suite** | WASM (`sdk/wasm/test_wasm.mjs`) | Zero host imports, zero `float`/`double`/`math.h`/`__int128`, 132 Rocq vectors (4/8/16/32-bit), 864 `P06` `scale_at(n, W)` checks vs `engine/P06_ScaleNumerators.v`, 704 CSD ladder checks vs `engine/P07`–`P08`, sentinel/ALPHA/conversion tests, and 6 batch kernels (`14,484` B binary) |
| **WebGPU WGSL Static + Parity Suite** | WGSL (`sdk/wgsl/test_wgsl.mjs`) | Static audit (zero `f16`/`f32`/`f64`/`u64`/`i64`, delimiter balance, 9 `@compute` kernels), 1-to-1 constant-table parity vs `sdk/wasm/sbp_wasm.c`, and 742 pure-`u32` semantic parity checks vs `sdk/wasm/sbp.wasm` *(no headless GPU/`naga`/`tint` CLI in sandbox, so WGSL shader compilation on a hardware adapter should be run in a WebGPU-enabled browser)* |
