# Cross-Language API Reference

Complete reference for every exported type, constant, method, and function in the **SBP 4–64-bit Number System SDK** across **C11** (`sdk/c/sbp.h`), **C++17** (`sdk/c/sbp.hpp`), **Rust** (`sdk/rust/src/lib.rs`), **Go 1.22+** (`sdk/go/sbp.go`), **Java 21+** (`sdk/java/sbp/Sbp.java`), and **JavaScript** (`sdk/js/sbp.js`).

> **Notation:** In C11, `sbp_i128` is `__int128` and `sbp_u128` is `unsigned __int128`. In Go, package `sbp` uses `uint64` words and `*big.Int` for arbitrary-range integer primitives (all identifiers are exported in PascalCase). In Java, all methods are `public static` on `sbp.Sbp` unless listed under `Format`, `Base`, `Word`, `Polar`, or `OpResult`. In JS, all exports are named ES module exports; integer arguments accept `BigInt` or `number` (converted via `BigInt(...)` except raw `line*U32` / `line*U32N` helpers which operate on JS `number` / `Uint32Array`).

---

## 1. Types, Presets & Bases

### 1.1 Presets & Word Classes

| Concept | C11 (`sbp.h`) | Rust (`sbp_sdk`) | Go (`sbp`) | Java (`sbp.Sbp`) | JavaScript (`sbp.js`) |
|---|---|---|---|---|---|
| **Preset enum / map** | `sbp_preset_t`: `SBP_4`..`SBP_64` | `enum Preset`: `Sbp4`..`Sbp64`; `Preset::ALL`, `from_name` | `type Preset`: `SBP4`..`SBP64`; `AllPresets`, `PresetFromName` | `enum Preset`: `SBP4`..`SBP64` (`name`, `width`, `idxBits`, `linBits`) | `PRESETS.{SBP4..SBP64}` |
| **Word classification** | `sbp_class_t`: `SBP_CLS_ZERO`, `NEG_INF`, `FINITE_NEG`, `FINITE_POS`, `POS_INF`, `NAN` | `enum WordClass`: `Zero`, `NegInf`, `FiniteNeg`, `FinitePos`, `PosInf`, `NaN` | `type WordClass`: `ClassZero`, `ClassNegInf`, `ClassFiniteNeg`, `ClassFinitePos`, `ClassPosInf`, `ClassNaN` | `enum WordClass`: `ZERO`, `NEG_INF`, `FINITE_NEG`, `FINITE_POS`, `POS_INF`, `NAN` | String: `"zero"`, `"neg_inf"`, `"finite_neg"`, `"finite_pos"`, `"pos_inf"`, `"nan"` |

### 1.2 Bases (`P06`)

| Concept | C11 | Rust | Go | Java | JavaScript |
|---|---|---|---|---|---|
| **Base type** | `sbp_base_t` + `SBP_MAKE_BASE` | `Base` (`Default = E`), `Base::ALL` | `Base` (`ScaleNum`/`ScaleDen *big.Int`), `MakeBase`, `AllBases` | `record Base`, `Base.ALL`, `Base.GENERIC (= E)`, `.scaled` | Frozen `{ name, scaleNum, scaleDen, lnBase }` |
| **13 canonical constants** | `SBP_BASE_E`, `2`, `10`, `PI`, `PHI`, `SQRT2`, `SILVER`, `PLASTIC`, `TRIBONACCI`, `LIGHT_MS`, `AVOGADRO`, `INV_ALPHA`, `ALPHA` | `Base::E`, `TWO`, `TEN`, `PI`, `PHI`, `SQRT2`, `SILVER`, `PLASTIC`, `TRIBONACCI`, `LIGHT_MS`, `AVOGADRO`, `INV_ALPHA`, `ALPHA` | `BaseE`, `Base2`, `Base10`, `BasePi`, `BasePhi`, `BaseSqrt2`, `BaseSilver`, `BasePlastic`, `BaseTribonacci`, `BaseLightMs`, `BaseAvogadro`, `BaseInvAlpha`, `BaseAlpha` | `Base.E`, `TWO`, `TEN`, `PI`, `PHI`, `SQRT2`, `SILVER`, `PLASTIC`, `TRIBONACCI`, `LIGHT_MS`, `AVOGADRO`, `INV_ALPHA`, `ALPHA` | `BASES.E`, `TWO`, `TEN`, `PI`, `PHI`, `SQRT2`, `SILVER`, `PLASTIC`, `TRIBONACCI`, `LIGHT_MS`, `AVOGADRO`, `INV_ALPHA`, `ALPHA` |

### 1.3 Format & Operation Result Types

| Type | Fields |
|---|---|
| **Format** (`sbp_format_t` / `Format` / `Sbp.Format` / frozen object) | `preset` (except JS), `name`, `width`, `idx_bits`/`idxBits`, `lin_bits`/`linBits`, `rdx`, `half`, `quarter`, `mask`, `msb`, `zero` (`0`), `neg_inf`/`negInf` (`1`), `largest_neg`/`largestNeg` (`2`), `smallest_neg`/`smallestNeg` (`msb-1`), `smallest_pos`/`smallestPos` (`msb`), `largest_pos`/`largestPos` (`mask-2`), `pos_inf`/`posInf` (`mask-1`), `nan` (`mask`), `one` (`0xC0..0`), `neg_one`/`negOne` (`0x3F..F`), `base`. *(JS also exposes `W`, `I`, `L`, `span`, `full` as `BigInt`.)* |
| **OpResult / RecoverResult** (`sbp_op_result_t` / `OpResult` / `Sbp.OpResult` / frozen object) | `fmt`, `base`, `word`, `scale_factor`/`scaleFactor`, `rebased` (`scale_factor > 1`). *(JS also defines `valueOf() { return w; }`; C aliases `sbp_recover_t`; Rust aliases `RecoverResult`.)* |

### 1.4 Auxiliary Return Structs & Tuples

| Purpose | C11 Struct | Rust Tuple | Go Return | Java Return | JS Return |
|---|---|---|---|---|---|
| Two-lane product | `sbp_het_pair_t { first, second }` | `(i128, i128)` | `(*big.Int, *big.Int)` | `BigInteger[2]` | `[BigInt, BigInt]` |
| Polar / decay step | `sbp_polar_t { rho, theta }` | `(u64, u64)` | `(uint64, uint64)` | `BigInteger[2]` | `{ rho, theta }` |
| 3-lane rebase cylinder | `sbp_rcyl_t { rho, theta, beta }` | `(u64, u64, u64)` | `(uint64, uint64, uint64)` | `BigInteger[3]` | `{ rho, theta, beta }` |
| Kuttaka extended GCD | `sbp_kuttaka_t { gcd, x, y }` | `(i128, i128, i128)` | `KuttakaResult { Gcd, X, Y }` | `BigInteger[3]` | `{ gcd, x, y }` |
| Shtuka Frobenius char | `sbp_frob_t { trace, det }` | `(i64, i64)` | `FrobChar { Trace, Det }` | `long[2]` | `{ trace, det }` |
| Hyperbolic mirror pair | `sbp_hyp_pair_t { pos, mirror, sum }` | `(i128, i128, i128)` | `HyperbolicPairResult { Pos, Mirror, Sum }` | `BigInteger[3]` | `{ pos, mirror, sum }` |
| 2×2 metric tensor | `sbp_tensor2_t { trace, det, trace_free_diag_diff, off_diag }` | `(i128, i128, i128, i128)` | `Tensor2x2Invariants { Trace, Det, TraceFreeDiagDiff, OffDiag }` | `BigInteger[4]` | `{ trace, det, traceFreeDiagDiff, offDiag }` |
| Dual-reading step | Return `next` + `*residual_out` | `(i128, i128)` | `(*big.Int, *big.Int)` `(next, residual)` | `BigInteger[2]` | `{ next, residual }` |

---

## 2. Format, Word Packing & Rounding

| Operation | C11 | Rust | Go | Java | JS | Semantics & Notes |
|---|---|---|---|---|---|---|
| **Normalize base** | `sbp_normalize_base` | `normalize_base` | `NormalizeBase` | `new Base(...)` | `normalizeBase` | Reduces `scale_num / scale_den` with `scale_den > 0`. On `scale_den == 0`: C/Rust/Go/Java return `BaseE`; JS throws `RangeError`. |
| **Scale base** | `sbp_scale_base` | `scale_base` | `ScaleBase` | `base.scaled` | `scaleBase` | Computes $B \mapsto B^k$ for $k > 1$. Go/JS/Java update `name` to `"<name>^<k>"`; C/Rust keep original `name`. |
| **Create format** | `sbp_make_format` | `Format::new` | `MakeFormat` | `new Format` | `makeFormat` | C/Go clamp invalid preset index to `SBP4`; JS throws on unknown name. |
| **Scale format** | `sbp_scale_format` | `fmt.scaled` | `fmt.Scaled` | `fmt.scaled` | `scaleFormat` | Returns format with base $B^k$ (no-op if $k \le 1$). |
| **Pack `idx:lin`** | `sbp_pack_word` | `fmt.pack_word` | `fmt.PackWord` | `fmt.packWord` | `packWord` | `((idx << lin_bits) \| (lin & (rdx - 1))) & mask`. |
| **Extract `idx`** | `sbp_word_idx` | `fmt.word_idx` | `fmt.WordIdx` | `fmt.wordIdx` | `wordIdx` | `(w & mask) >> lin_bits`. |
| **Extract `lin`** | `sbp_word_lin` | `fmt.word_lin` | `fmt.WordLin` | `fmt.wordLin` | `wordLin` | `w & (rdx - 1)`. |
| **Classify code** | `sbp_classify` | `fmt.classify` | `fmt.Classify` | `fmt.classify` | `classify` | Categorizes into one of the 6 word classes. |
| **Sentinel check** | `sbp_is_sentinel` | `fmt.is_sentinel` | `fmt.IsSentinel` | `fmt.isSentinel` | `isSentinel` | `true` iff `zero`, `neg_inf`, `pos_inf`, or `nan`. |
| **Position sign** | `sbp_sign_by_position` | `fmt.sign_by_position` | `fmt.SignByPosition` | `fmt.signByPosition` | `signByPosition` | `(w & mask) >= msb`. **Caution:** returns `true` for `nan` and `false` for `zero`. |
| **Guarded negation** | `sbp_neg` | `fmt.sbp_neg` | `fmt.SbpNeg` | `fmt.sbpNeg` | `sbpNeg` | Fixes `zero` and `nan`; otherwise `mask - c`. |
| **Floor division** | `sbp_floor_div` | `floor_div` | `FloorDiv` | `floorDiv` | `floorDiv` | Exact Rocq `Z.div` toward $-\infty$. Precondition: `den != 0`. |
| **Half-away rounding** | `sbp_round_half_away` | `round_half_away` | `RoundHalfAway` | `roundHalfAway` | `roundHalfAway` | Symmetric round-half-away-from-zero. Precondition: `den != 0`. |

---

## 3. Core Unit-Offset Primitives (`P00E`) & Width-Tiered Modular Kernels

### 3.1 Arbitrary-Range Integer Primitives (`P00E`)

| Operation | Math | C11 | Rust | Java | JS |
|---|---|---|---|---|---|
| Offset add | $p + q - M$ | `sbp_line_add(M, p, q)` | `line_add(m, p, q)` | `lineAdd(M, p, q)` | `lineAdd(M, p, q)` |
| Offset sub | $p - q + M$ | `sbp_line_sub(M, p, q)` | `line_sub(m, p, q)` | `lineSub(M, p, q)` | `lineSub(M, p, q)` |
| Mirror reflect | $2M - p$ | `sbp_line_reflect(M, p)` | `line_reflect(m, p)` | `lineReflect(M, p)` | `lineReflect(M, p)` |
| Repeat scale | $n\cdot p - (n-1)\cdot M$ | `sbp_line_scale(M, n, p)` | `line_scale(m, n, p)` | `lineScale(M, n, p)` | `lineScale(M, n, p)` |
| Remap | $M + f(p - M)$ | `sbp_line_remap(M, f, ctx, p)` | `line_remap(m, f, p)` | `lineRemap(M, f, p)` | `lineRemap(M, f, p)` |
| Integrate | $p + k$ | `sbp_line_integrate(p, k)` | `line_integrate(p, k)` | `lineIntegrate(p, k)` | `lineIntegrate(p, k)` |
| Sum | $\sum d_i$ | `sbp_line_sum(ds, len)` | `line_sum(ds)` | `lineSum(ds)` | `lineSum(ds)` |
| Two-lane prod | `(line_add(Ma,a1,a2), line_add(Mb,b1,b2))` | `sbp_het_prod(Ma,Mb,a1,b1,a2,b2)` | `het_prod(...)` | `hetProd(...)` | `hetProd(...)` |
| Remapped sum | `line_add(M, a, line_remap(M, r, b))` | `sbp_het_sum(M, remap, ctx, a, b)` | `het_sum(m, remap, a, b)` | `hetSum(M, remap, a, b)` | `hetSum(M, remap, a, b)` |
| Euclidean mod | $a \bmod N \in [0, N)$ | `sbp_mod_euc(a, N)` | `mod_euc(a, n)` | `modEuc(a, N)` | `modEuc(a, n)` |
| Modular add | $(p + q - M) \bmod N$ | `sbp_line_add_mod(M, N, p, q)` | `line_add_mod(m, n, p, q)` | `lineAddMod(M, N, p, q)` | `lineAddMod(M, N, p, q)` |
| Modular sub | $(p - q + M) \bmod N$ | `sbp_line_sub_mod(M, N, p, q)` | `line_sub_mod(m, n, p, q)` | `lineSubMod(M, N, p, q)` | `lineSubMod(M, N, p, q)` |
| Modular reflect | $(2M - p) \bmod N$ | `sbp_line_reflect_mod(M, N, p)` | `line_reflect_mod(m, n, p)` | `lineReflectMod(M, N, p)` | `lineReflectMod(M, N, p)` |

### 3.2 Width-Tiered Modular Ring Kernels & Batch Loops

Auto-vectorizable branchless `add`/`sub`/`mask` kernels for `bits < 32` (`u32` tier), `bits < 64` (`u64` tier), and `bits == 64` (128-bit safe modular tier):

| Tier | C11 (`static inline` in `sbp.h`) | Rust | Java | JS |
|---|---|---|---|---|
| **32-bit scalar** | `sbp32_line_add`/`sub`/`reflect(M, mask, ...)` | `line_add_u32`/`sub_u32`/`reflect_u32` | `lineAddInt`/`SubInt`/`ReflectInt` | `lineAddU32`/`SubU32`/`ReflectU32` |
| **64-bit scalar** | `sbp64_line_add`/`sub`/`reflect(M, mask, ...)` | `line_add_u64`/`sub_u64`/`reflect_u64` | `lineAddLong`/`SubLong`/`ReflectLong` | `lineAddU64`/`SubU64`/`ReflectU64` |
| **Dynamic dispatch** | `sbp_wline_add`/`sub`/`reflect(bits, M, ...)` | `wline_add`/`sub`/`reflect` | `wlineAdd`/`Sub`/`Reflect` | `wlineAdd`/`Sub`/`Reflect` |
| **Format-scoped (C only)** | `sbp_mirror_add`/`sub`/`reflect(fmt, M, ...)` | — | — | — |
| **32-bit batch** | `sbp32_line_add_n`/`sub_n(fmt, M, a, b, out, n)` | `line_add_u32_n`/`sub_u32_n(m, mask, a, b, out)` | `lineAddIntN`/`SubIntN(M, mask, a, b, out)` | `lineAddU32N`/`SubU32N(M, mask, a, b, out)` |
| **64-bit batch** | `sbp64_line_add_n`/`sub_n(fmt, M, a, b, out, n)` | `line_add_u64_n`/`sub_u64_n(m, mask, a, b, out)` | `lineAddLongN`/`SubLongN(M, mask, a, b, out)` | `lineAddU64N`/`SubU64N(M, mask, a, b, out)` |

*Note on C11 batch loops:* `sbp32_line_*_n` and `sbp64_line_*_n` annotate pointer arguments with `SBP_RESTRICT` (`restrict` in C, `__restrict` in C++) to enable SIMD auto-vectorization; input/output buffers must not alias.

---

## 4. Signed Geometric, Offset (`P00F`) & Recovery Ops

### 4.1 Signed Geometric Ops (Mirror = `one`)

Available as both free/static functions and `Format` methods in Rust/Java.

| Operation | C11 | Rust | Java | JS | Returns |
|---|---|---|---|---|---|
| Auto-rebase mul | `sbp_unit_mul(fmt, a, b)` | `unit_mul` / `fmt.unit_mul` | `unitMul` / `fmt.unitMul` | `unitMul(fmt, a, b)` | `OpResult` |
| Auto-rebase div | `sbp_unit_div(fmt, a, b)` | `unit_div` / `fmt.unit_div` | `unitDiv` / `fmt.unitDiv` | `unitDiv(fmt, a, b)` | `OpResult` |
| Auto-rebase recip | `sbp_unit_recip(fmt, a)` | `unit_recip` / `fmt.unit_recip` | `unitRecip` / `fmt.unitRecip` | `unitRecip(fmt, a)` | `OpResult` |
| Saturating mul | `sbp_unit_mul_sat(fmt, a, b)` | `unit_mul_sat` / `fmt.unit_mul_sat` | `unitMulSat` / `fmt.unitMulSat` | `unitMulSat(fmt, a, b)` | Bare word |
| Saturating div | `sbp_unit_div_sat(fmt, a, b)` | `unit_div_sat` / `fmt.unit_div_sat` | `unitDivSat` / `fmt.unitDivSat` | `unitDivSat(fmt, a, b)` | Bare word |
| Saturating recip | `sbp_unit_recip_sat(fmt, a)` | `unit_recip_sat` / `fmt.unit_recip_sat` | `unitRecipSat` / `fmt.unitRecipSat` | `unitRecipSat(fmt, a)` | Bare word |

### 4.2 Virtual Sign-Mirror Offset Ops (`P00F.vadd`)

Flanks `mp_pos = msb`, `mp_neg = msb - 1`. Exact $O(1)$ opposite-sign cancellation (`A + sbp_neg(A) == 0`).

| Operation | C11 | Rust | Java | JS | Returns |
|---|---|---|---|---|---|
| Auto-rebase add | `sbp_log_offset_add(fmt, a, b)` | `log_offset_add` / `fmt.log_offset_add` | `logOffsetAdd` / `fmt.logOffsetAdd` | `logOffsetAdd(fmt, a, b)` | `OpResult` |
| Auto-rebase sub | `sbp_log_offset_sub(fmt, a, b)` | `log_offset_sub` / `fmt.log_offset_sub` | `logOffsetSub` / `fmt.logOffsetSub` | `logOffsetSub(fmt, a, b)` | `OpResult` |
| Saturating add | `sbp_log_offset_add_sat(fmt, a, b)` | `log_offset_add_sat` / `fmt.log_offset_add_sat` | `logOffsetAddSat` / `fmt.logOffsetAddSat` | `logOffsetAddSat(fmt, a, b)` | Bare word |
| Saturating sub | `sbp_log_offset_sub_sat(fmt, a, b)` | `log_offset_sub_sat` / `fmt.log_offset_sub_sat` | `logOffsetSubSat` / `fmt.logOffsetSubSat` | `logOffsetSubSat(fmt, a, b)` | Bare word |
| Negate | `sbp_log_offset_neg(fmt, a)` | `fmt.log_offset_neg(a)` | `logOffsetNeg` / `fmt.logOffsetNeg` | `logOffsetNeg(fmt, a)` | Bare word |

*(Note: in Rust, `log_offset_neg` is also a free function `sbp_sdk::log_offset_neg(fmt, a)`.)*

### 4.3 Direct Rebase & Overflow Recovery

| Operation | C11 | Rust | Java | JS | Notes |
|---|---|---|---|---|---|
| Rebase transport | `sbp_rebase_word(M, p, from_base, to_base)` | `rebase_word(m, p, from, to)` | `rebaseWord(M, p, fromBase, toBase)` | `rebaseWord(M, p, fromBase, toBase)` | Exact Rocq `Z.div` (`floor_div`) scaling about `M`. |
| Recover raw op | `sbp_overflow_recover_op(fmt, M, raw, lo, hi)` | `overflow_recover_op(fmt, m, raw, lo, hi)` | `overflowRecoverOp(fmt, M, raw, lo, hi)` | `overflowRecoverOp(fmt, M, raw, lo=largestNeg, hi=largestPos)` | If `raw` outside `[lo, hi]`, computes minimal `k` and returns `OpResult` with `round_half_away`. |
| Recover `line_add` | `sbp_overflow_recover_add(fmt, M, a, b)` | `overflow_recover_add(fmt, m, a, b)` | `overflowRecoverAdd(fmt, M, a, b)` | `overflowRecoverAdd(fmt, M, a, b)` | Uses `lo = M >= msb ? smallest_pos : largest_neg`, `hi = largest_pos`. |
| Recover `line_sub` | `sbp_overflow_recover_sub(fmt, M, a, b)` | `overflow_recover_sub(fmt, m, a, b)` | `overflowRecoverSub(fmt, M, a, b)` | `overflowRecoverSub(fmt, M, a, b)` | Same bounds as `recover_add`. |

---

## 5. Fluent & Operator-Overloaded Value Types

These wrappers carry `(fmt, bits)` across chained auto-rebases. When combining two words of differing width or base scale, both operands are aligned to the **wider format** (`choose_wider_format`: prefers larger bit `width`; on ties, larger `|scale_num| * other.scale_den * quarter`), using `convert_offset_format` for `+`/`-` and `convert_format` for `*`/`/`.

*Go naming:* All functions in Sections 3, 4, 6, 7, and 8 follow standard Go PascalCase equivalents (e.g., `LineAdd`, `UnitMul`, `LogOffsetAdd`, `RebaseWord`, `GrayEncode`, `PolarMul`, `CxRecip`, `ConvertFormat`, `SbpLog10`, `SbpToFloat64`, `Float64ToSbp`, `SbpToFloat32`, `Float32ToSbp`, `RcylPack`, `Sentinel2Neg`, `KuttakaGcd`, `ModInverse(a, m) (int64, bool)`, `FwhtInplace`, `Tensor2x2`, `HalfspaceDefect`, `PolyhedronOk`).

### 5.1 `Word` (`sbp::Word` / `SbpWord` / `sbp.Word` / `Sbp.Word` / `SbpWord`)

| Semantic Operation | C++17 (`sbp::Word`) | Rust (`SbpWord`) | Go (`sbp.Word`) | Java (`Sbp.Word`) | JS (`SbpWord`) |
|---|---|---|---|---|---|
| Construction | `sbp::Word(fmt, w)` | `fmt.word(bits)` | `fmt.Word(bits)` | `fmt.word(bits)` | `new sbp.SbpWord(fmt, bits)` |
| Offset sum (`vadd`) | `a + b` | `a + b` | `a.Add(b)` | `a.add(b)` | `a.add(b)` |
| Offset diff (`vadd`) | `a - b` | `a - b` | `a.Sub(b)` | `a.sub(b)` | `a.sub(b)` |
| Geometric mul (`1.0`) | `a * b` | `a * b` | `a.Mul(b)` | `a.mul(b)` | `a.mul(b)` |
| Geometric div (`1.0`) | `a / b` | `a / b` | `a.Div(b)` | `a.div(b)` | `a.div(b)` |
| Sign-mirror negate | `-a` | `-a` | `a.Neg()` | `a.neg()` | `a.neg()` |
| Geometric reciprocal | `~a` or `a.recip()` | `!a` or `a.recip()` | `a.Recip()` | `a.recip()` | `a.recip()` |
| Gray encode | — | — | `a.Gray()` | `a.gray()` | `a.gray()` |
| Decode to `double` | — | — | `a.ToFloat64()` | — | `a.toDouble()` |
| Equality | `a == b` (aligns) | `a == b` (aligns) | `a.Equals(b)` (aligns) | `a.equals(b)` (**structural**) | `a.equals(b)` (aligns) |

### 5.2 `Polar` (`sbp::Polar` / `SbpPolar` / `sbp.Polar` / `Sbp.Polar` / `SbpPolar`)

> **Operator Watch-Out:** On `Polar`, unary `~z` (C++) and `!z` (Rust) compute the **conjugate** `polar_conj`, **not** the reciprocal. Always call `.recip()` / `.Recip()` for multiplicative inverse `1/z`.

| Semantic Operation | C++17 (`sbp::Polar`) | Rust (`SbpPolar`) | Go (`sbp.Polar`) | Java (`Sbp.Polar`) | JS (`SbpPolar`) |
|---|---|---|---|---|---|
| Pack constructor | `Polar::from(...)` | `SbpPolar::from(...)` | `NewPolar(...)` | `Polar.from(...)` | `SbpPolar.from(...)` |
| Unpack | — (`sbp_polar_unpack`) | `z.unpack()` | `z.Unpack()` | `z.unpack()` | `z.unpack()` |
| Multiply (`M_r=Hr`) | `z1 * z2` | `z1 * z2` | `z1.Mul(z2)` | `z1.mul(z2)` | `z1.mul(z2)` |
| Divide (`M_r=Hr`) | `z1 / z2` | `z1 / z2` | `z1.Div(z2)` | `z1.div(z2)` | `z1.div(z2)` |
| Offset add (`M_r=0`) | `z1 + z2` | `z1 + z2` | `z1.Add(z2)` | `z1.add(z2)` | `z1.add(z2)` |
| Offset sub (`M_r=0`) | `z1 - z2` | `z1 - z2` | `z1.Sub(z2)` | `z1.sub(z2)` | `z1.sub(z2)` |
| Negate (`-z`, +180°) | `-z` | `-z` | `z.Neg()` | `z.neg()` | `z.neg()` |
| Conjugate (`~z`) | `~z` | `!z` | `z.Conj()` | `z.conj()` | `z.conj()` |
| Reciprocal (`1/z`) | `z.recip()` | `z.recip()` | `z.Recip()` | `z.recip()` | `z.recip()` |
| Rotate `+90°` (`i·z`) | `z.rot90()` | `z.rot90()` | `z.Rot90()` | `z.rot90()` | `z.rot90()` |

---

## 6. Layer 1: Polar, Complex `L_C`, Gray, Klein, Rebase Cylinder & Conversions (`N01`–`N08`)

### 6.1 Gray Code (`N04`), Klein Four-Group (`N01`) & 2-Bit Sentinels (`N08`)

| Operation | C11 | Rust | Java | JS | Notes |
|---|---|---|---|---|---|
| Gray encode | `sbp_gray_encode(x)` | `gray_encode(x)` | `grayEncode(x)` | `grayEncode(x)` | `x ^ (x >> 1)` |
| Gray decode | `sbp_gray_decode(g)` | `gray_decode(g)` | `grayDecode(g)` | `grayDecode(g)` | Inverse prefix XOR |
| Gray offset add | `sbp_gray_line_add(M, ga, gb)` | `gray_line_add(m, ga, gb)` | `grayLineAdd(M, ga, gb)` | `grayLineAdd(M, ga, gb)` | Decode → `line_add` → encode |
| Gray offset sub | `sbp_gray_line_sub(M, ga, gb)` | `gray_line_sub(m, ga, gb)` | `grayLineSub(M, ga, gb)` | `grayLineSub(M, ga, gb)` | Decode → `line_sub` → encode |
| Klein mirror ($\mathbb{Z}_2\times\mathbb{Z}_2$) | `sbp_klein_mirror(fmt, w, flip_sign, flip_unit)` | `klein_mirror` / `fmt.klein_mirror` | `kleinMirror` / `fmt.kleinMirror` | `kleinMirror(fmt, w, flipSign, flipUnit)` | `flip_sign`: XOR `mask`; `flip_unit`: XOR `msb-1`; both: XOR `msb` |
| 2-bit sentinel neg | `sbp_sentinel2_neg(s)` | `sentinel2_neg(s)` | `sentinel2Neg(s)` | `sentinel2Neg(s)` | `0→0, 1→2, 2→1, 3→3` (masked to 2 bits) |

### 6.2 Code-Anchored Polar Cylinder (`P00G`) & 1D Complex Line `L_C` (`N07`/`P00J`)

**Preconditions:** `wr >= 1`, `wt >= 1`; `rot90` requires `wt >= 2`; C/Rust require `wr + wt <= 64` (no shift overflow).

| Group | C11 | Rust | Java | JS |
|---|---|---|---|---|
| **Polar** | `sbp_polar_pack`/`unpack`/`mul`/`div`/`add`/`sub`/`conj`/`recip`/`neg`/`rot90(wr, wt, ...)` | `polar_pack`/`unpack`/`mul`/`div`/`add`/`sub`/`conj`/`recip`/`neg`/`rot90(wr, wt, ...)` | `polarPack`/`Unpack`/`Mul`/`Div`/`Add`/`Sub`/`Conj`/`Recip`/`Neg`/`Rot90(wr, wt, ...)` | `polarPack`/`Unpack`/`Mul`/`Div`/`Add`/`Sub`/`Conj`/`Recip`/`Neg`/`Rot90(Wr, Wt, ...)` |
| **Complex `L_C` (0-carry)** | `sbp_cx_recip`/`conj`/`rad`/`neg`/`imag`/`rot90(wr, wt, w)` | `cx_recip`/`conj`/`rad`/`neg`/`imag`/`rot90(wr, wt, w)` | `cxRecip`/`Conj`/`Rad`/`Neg`/`Imag`/`Rot90(wr, wt, w)` | `cxRecip`/`Conj`/`Rad`/`Neg`/`Imag`/`Rot90(Wr, Wt, w)` |
| **3-Lane Rebase Cyl (`N06`/`P00M`)** | `sbp_rcyl_pack`/`unpack(wr, wt, wb, ...)` | `rcyl_pack`/`unpack(wr, wt, wb, ...)` | `rebaseCylPack`/`Unpack(wr, wt, wb, ...)` | `rebaseCylPack`/`Unpack(Wr, Wt, Wb, ...)` |

### 6.3 Format Conversion & IEEE 754 Bridge

| Operation | C11 | Rust | Java | JS | Notes |
|---|---|---|---|---|---|
| Geo format convert | `sbp_convert_format(from, to, w)` | `convert_format(from, to, w)` | `convertFormat(from, to, w)` | `convertFormat(from, to, w)` | Around `one` mirror; handles `ln_base < 0`. C/Rust use 256-bit `u256_mul_div_round`. |
| Offset format convert | `sbp_convert_offset_format(from, to, w)` | `convert_offset_format(from, to, w)` | `convertOffsetFormat(from, to, w)` | `convertOffsetFormat(from, to, w)` | Around virtual sign-mirror flanks; flips sign if `ln_base` signs differ. |
| Exact $\log_{10}\|v\|$ | `sbp_log10(fmt, w, ln_base)` | `sbp_log10(fmt, w, ln_base)` | `sbpLog10(fmt, w, lnBase)` | `sbpLog10(fmt, w, lnBase=fmt.base.lnBase)` | No `exp()` overflow. Returns `-inf` for `0`, `+inf` for `±inf`, `NaN` for `NaN`. |
| Linear offset value | `sbp_linear_offset(fmt, w, ln_base)` | `sbp_linear_offset(fmt, w, ln_base)` | `sbpLinearOffset(fmt, w, lnBase)` | `sbpLinearOffset(fmt, w, lnBase=fmt.base.lnBase)` | $\pm \ln B \cdot d / 2^L$. |
| SBP → `f64` | `sbp_to_double(fmt, w, ln_base)` | `sbp_to_f64(fmt, w, ln_base)` | `sbpToDouble(fmt, w, lnBase)` | `sbpToDouble(fmt, w, lnBase=fmt.base.lnBase)` | Split-exponent evaluation; pass `fmt.base.ln_base`. |
| `f64` → SBP | `sbp_from_double(fmt, x, ln_base)` | `f64_to_sbp(fmt, x, ln_base)` | `doubleToSbp(fmt, x, lnBase)` | `doubleToSbp(fmt, x, lnBase=fmt.base.lnBase)` | 106-bit Dekker split for `ln_base == 1.0 && lin_bits >= 32`. JS throws on `lnBase == 0`. |
| SBP → `f32` | `sbp_to_float(fmt, w, ln_base)` | `sbp_to_f32(fmt, w, ln_base)` | `sbpToFloat(fmt, w, lnBase)` | `sbpToFloat(fmt, w, lnBase=fmt.base.lnBase)` | Cast / `Math.fround` of `f64` result. |
| `f32` → SBP | `sbp_from_float(fmt, x, ln_base)` | `f32_to_sbp(fmt, x, ln_base)` | `floatToSbp(fmt, x, lnBase)` | `floatToSbp(fmt, x, lnBase=fmt.base.lnBase)` | Widens / `Math.fround` and delegates to `f64` path. |

---

## 7. Layer 2: Analytic, Arithmetic & Kuttaka Master Cylinder (`N09`–`N26`, `P02`)

| Axis | C11 | Rust | Java | JS | Definition & Preconditions |
|---|---|---|---|---|---|
| `N09`–`N10` | `sbp_decay_osc_step(m_rho, n_rho, n_theta, rho, theta, d_rho, d_theta)` | `decay_osc_step(...)` | `decayOscStep(...)` | `decayOscStep(...)` | `(line_sub_mod(m_rho, n_rho, rho, d_rho), line_add_mod(0, n_theta, theta, d_theta))`. `n_rho, n_theta > 0`. |
| `N11` | `sbp_gauss_radial_defect(M, x)` | `gauss_radial_defect(m, x)` | `gaussRadialDefect(M, x)` | `gaussRadialDefect(M, x)` | $(x - M)^2$. |
| `N12` | `sbp_zpow_mod(a, k, p)` | `zpow_mod(a, k, p)` | `zpowMod(a, k, p)` | `zpowMod(a, k, p)` | $a^k \bmod p \in [0, p)$. Precondition: `p > 0`. |
| `N12` | `sbp_qleg(p, n)` | `qleg(p, n)` | `qleg(p, n)` | `qleg(p, n)` | Legendre symbol $\left(\frac{n}{p}\right) \in \{-1, 0, 1\}$. Precondition: odd prime `p >= 3`. |
| `N13` | `sbp_kuttaka_gcd(a, b)` | `kuttaka_gcd(a, b)` | `kuttakaGcd(a, b)` (`BigInteger` or `long` overload) | `kuttakaGcd(a, b)` | Signed least-absolute-remainder extended GCD: returns `(gcd >= 0, x, y)` with `a*x + b*y == gcd`. |
| `N14` | `sbp_divisor_conv_qleg(p, n)` | `divisor_conv_qleg(p, n)` | `divisorConvQleg(p, n)` | `divisorConvQleg(p, n)` | $\sum_{d \mid n} \text{qleg}(p, d)$. Precondition: odd prime `p`, `n >= 1`. |
| `N15` | `sbp_von_mangoldt_base(n)` | `von_mangoldt_base(n)` | `vonMangoldtBase(n)` | `vonMangoldtBase(n)` | Returns `p` if $n = p^k$ ($k \ge 1$), else `1`. |
| `N16` | `sbp_radical(n)` | `radical(n)` | `radical(n)` | `radical(n)` | $\text{rad}(n) = \prod_{p \mid n} p$ (returns `1` for $n \le 1$). |
| `N17` | `sbp_lattice_covolume2(a, b, c, d)` | `lattice_covolume2(a, b, c, d)` | `latticeCovolume2(a, b, c, d)` | `latticeCovolume2(a, b, c, d)` | $\|ad - bc\|$. |
| `N19` | `sbp_mod_inverse(a, m, *out) -> bool` | `mod_inverse(a, m) -> Option<i64>` | `modInverse(a, m) -> BigInteger` (nullable) | `modInverse(a, m) -> BigInt \| null` | Modular inverse in `[0, m)` via Kuttaka GCD; returns absent if `gcd(a, m) != 1`. Precondition: `m > 0`. |
| `N20` | `sbp_affine_cocycle(M, shift, p)` | `affine_cocycle(m, shift, p)` | `affineCocycle(M, shift, p)` | `affineCocycle(M, shift, p)` | `line_add(M, p, shift)`. |
| `N21` | `sbp_eisenstein_norm(a, b)` | `eisenstein_norm(a, b)` | `eisensteinNorm(a, b)` | `eisensteinNorm(a, b)` | $N(a + b\omega) = a^2 - ab + b^2$. |
| `N22` | `sbp_fwht_inplace(a, n)` | `fwht_inplace(a)` | `fwhtInplace(a)` | `fwht(arr)` (returns new array) | Exact integer Fast Walsh-Hadamard Transform. **Precondition:** length `n` must be a power of 2. |
| `N23`–`N26` | `sbp_idele_norm_offset(M, vals, len)` | `idele_norm_offset(m, vals)` | `ideleNormOffset(M, localVals)` | `ideleNormOffset(M, localVals)` | Left fold of `line_add(M, acc, v)` starting from `M`. |

---

## 8. Layer 3: Geometry, Solvers, Tensor & Polyhedron Cylinders (`N27`–`N33`, `P00X`, `P03e`)

| Axis | C11 | Rust | Java | JS | Definition |
|---|---|---|---|---|---|
| `N27` | `sbp_rebase_integral(p0, drives, len)` | `rebase_integral(p0, drives)` | `rebaseIntegral(p0, drives)` | `rebaseIntegral(p0, drives)` | `p0 + sum(drives)`. |
| `N28` | `sbp_hyperbolic_pair(M, p)` | `hyperbolic_pair(m, p)` | `hyperbolicPair(M, p)` | `hyperbolicPair(M, p)` | `(p, line_reflect(M, p), M)`. |
| `N29`–`N30` | `sbp_elliptic_discriminant(a, b)` | `elliptic_discriminant(a, b)` | `ellipticDiscriminant(a, b)` | `ellipticDiscriminant(a, b)` | $\Delta = -16(4a^3 + 27b^2)$ for $y^2 = x^3 + ax + b$. |
| `N31` | `sbp_shtuka_frob_char(p, a, b, c, d)` | `shtuka_frob_char(p, a, b, c, d)` | `shtukaFrobChar(p, a, b, c, d)` | `shtukaFrobChar(p, a, b, c, d)` | `((a + d) mod p, (ad - bc) mod p)`. Precondition: `p > 0`. |
| `N32` | `sbp_dual_reading_step(M, state, target, *residual_out)` | `dual_reading_step(m, state, target)` | `dualReadingStep(M, state, target)` | `dualReadingStep(M, state, target)` | `res = line_sub(M, target, state)`, `next = line_add(M, state, res)`. |
| `N33` / `P00X` | `sbp_tensor2x2_invariants(g11, g12, g22)` | `tensor2x2_invariants(g11, g12, g22)` | `tensor2x2Invariants(g11, g12, g22)` | `tensor2x2Invariants(g11, g12, g22)` | `(g11 + g22, g11*g22 - g12^2, g11 - g22, g12)`. |
| `P03e` | `sbp_halfspace_defect(coeffs, x, dim, rhs)` | `halfspace_defect(coeffs, x, rhs)` | `halfspaceDefect(coeffs, x, rhs)` | `halfSpaceDefect(coeffs, x, rhs)` | $\max(0, \langle a, x \rangle - b)$. |
| `P03e` | `sbp_polyhedron_ok(coeffs_flat, rhs, num_hs, dim, x)` | `polyhedron_ok(half_spaces, x)` | `polyhedronOk(coeffsList, rhsList, x)` | `polyhedronOk(halfSpaces, x)` | `true` iff every half-space has defect `0`. *(JS expects `[{ coeffs, rhs }, ...]`.)* |

---

## 9. WebAssembly (`sdk/wasm/`) & WebGPU WGSL (`sdk/wgsl/`) 4/8/16/32-bit Pure-Integer API

Both backends restrict formats strictly to **4, 8, 16, and 32-bit presets** (`0 = SBP4 (2:2)`, `1 = SBP8 (3:5)`, `2 = SBP16 (5:11)`, `3 = SBP32 (9:23)`), contain **zero IEEE floating-point types or calls**, perform **zero 128-bit runtime math**, and require **zero host imports**.

### Preset & Rebase Table Constants

- **Presets:** `PRESETS = { SBP4: 0, SBP8: 1, SBP16: 2, SBP32: 3 }` (no `SBP6`, `SBP48`, or `SBP64`).
- **`P06_SCALES` (24 entries, IDs `0..23`):** `E2PHI`, `PHI2E`, `E_TO_BASE2`, `BASE2_TO_E`, `SILVER_TO_BASE2`, `BASE2_TO_SILVER`, `BASE10_TO_BASE2`, `BASE2_TO_BASE10`, `E2TRIB`, `TRIB2E`, `PI`, `PLASTIC_TO_SILVER`, `SILVER_TO_PLASTIC`, `PHI2SILVER`, `SILVER2PHI`, `SILVER_TO_BASE10`, `BASE10_TO_SILVER`, `SILVER_TO_LIGHTMS`, `LIGHTMS_TO_SILVER`, `SILVER_TO_AVOGADRO`, `AVOGADRO_TO_SILVER`, `AVOGADRO`, `S2I`, `I2S`.
- **`CSD_LADDERS` (22 entries, IDs `0..21`, 242 taps with `sh <= 32`):** Same list minus `E_TO_BASE2` and `BASE2_TO_E`.

### Return Convention for Auto-Rebasing Ops

- **WASM raw exports (`sbp.wasm`):** Pack `(scale_factor << 32) | word` into a `u64` (no heap allocation, zero imports).
- **WASM JS loader (`sdk/wasm/sbp_wasm.js`):** Unpacks to `{ word, scaleFactor, rebased }` (`rebased = scaleFactor > 1`).
- **WGSL (`sdk/wgsl/sbp.wgsl`):** Returns `struct SbpOpResult { word: u32, scale_factor: u32 }`. Auto-rebasing compute kernels write words to `binding(3)` and scale factors to `binding(4)`.

### Exported Function Groups

| Group | WASM JS Loader (`loadSbpWasm()`) | Raw WASM (`sbp.wasm`) / WGSL (`sbp.wgsl`) |
|---|---|---|
| Format & word inspection | `formatInfo(p)`, `packWord`, `wordIdx`, `wordLin`, `classify`, `isSentinel`, `signByPosition`, `neg` | `sbp_width`..`sbp_nan`, `sbp_pack_word`..`sbp_neg` |
| Unit-offset line ops | `lineAddMod`, `lineSubMod`, `lineReflectMod`, `wlineAdd`, `wlineSub`, `wlineReflect`, `lineAddI64`, `lineSubI64`, `lineReflectI64`, `lineScaleI64` | Pure `u32` modular & `i64` exact line ops (WASM only for `i64`) |
| Geometric & offset ops | `unitMul`, `unitDiv`, `unitRecip`, `unitMulSat`, `unitDivSat`, `unitRecipSat`, `logOffsetAdd`, `logOffsetSub`, `logOffsetAddSat`, `logOffsetSubSat`, `logOffsetNeg`, `overflowRecoverAdd`, `overflowRecoverSub` | Both saturating (`u32`) and auto-rebasing modes; `inv = 1` for inverted bases (`ALPHA`) |
| Narrowed `P06` & `P07`/`P08` CSD | `p06ScaleCount`, `p06RebaseDisp`, `p06RebaseWord`, `csdLadderCount`, `csdEvalDisp`, `csdRebaseWord` | `sbp_p06_rebase_disp`/`word`, `sbp_csd_eval_disp`/`rebase_word` |
| Layer 1 cylinders & format conversion | `kleinMirror`, `grayEncode`, `grayDecode`, `grayLineAdd`, `grayLineSub`, `polarPack`..`polarRot90`, `cxRecip`..`cxRot90`, `rcylPack`/`Unpack`, `sentinel2Neg`, `convertFormat`, `convertOffsetFormat` | Mutual 4/8/16/32-bit geometric and offset conversion |
| WASM linear-memory batches | `batchLineAddMod`, `batchLineSubMod`, `batchUnitMulSat`, `batchLogOffsetAddSat`, `batchPolarMul`, `batchCsdRebase` | Backed by internal 4×4 KiB scratch buffer (`sbp_scratch_ptr`, `sbp_scratch_cap`) |

### WebGPU `@compute @workgroup_size(64)` Entry Points (`sdk/wgsl/sbp.wgsl`)

All kernels use bind group `0`: `binding(0)` uniform params (`count, preset, arg0, arg1, arg2`), `binding(1)` input `a`, `binding(2)` input `b`, `binding(3)` output `words`, `binding(4)` output `scale_factors`.

| WGSL Entry Point | Host Wrapper (`createSbpGpu()`) | Description |
|---|---|---|
| `k_line_add_mod` | `lineAddMod(m, mask, a, b)` | Modular `line_add` |
| `k_line_sub_mod` | `lineSubMod(m, mask, a, b)` | Modular `line_sub` |
| `k_unit_mul_sat` | `unitMulSat(preset, a, b, inv)` | Saturating geometric `unit_mul` |
| `k_unit_mul` | `unitMul(preset, a, b)` | Auto-rebasing geometric `unit_mul` (`{ words, scaleFactors }`) |
| `k_log_offset_add_sat` | `logOffsetAddSat(preset, a, b)` | Saturating `P00F.vadd` |
| `k_log_offset_add` | `logOffsetAdd(preset, a, b)` | Auto-rebasing `P00F.vadd` (`{ words, scaleFactors }`) |
| `k_polar_mul` | `polarMul(wr, wt, a, b)` | Code-anchored `P00G` polar multiply |
| `k_csd_rebase` | `csdRebase(preset, mirror, ladderId, a)` | Multiplier-free `P07`/`P08` CSD rebase |
| `k_p06_rebase` | `p06Rebase(preset, mirror, scaleId, a)` | Narrowed `P06` `scale_at(n, W)` rebase |
