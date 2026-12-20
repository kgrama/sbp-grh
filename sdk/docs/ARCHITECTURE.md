# Architecture & Mathematical Model

This document explains the representation, algebraic laws, rounding rules, base-scaling mechanics, and Rocq 9.1.1 engine provenance of the **SBP 4–64-bit Number System SDK**.

---

## 1. Bitwise Word Geometry (`P00`, `P00A`, `P00B`, `P74`)

An SBP word packs two unsigned fields into a single $W$-bit unsigned integer ($W = I + L$, with $I \ge 2$ and $L \ge 2$):

- **`idx`** (upper $I$ bits): integer exponent index in $[0, 2^I)$.
- **`lin`** (lower $L$ bits): fractional logarithmic offset in $[0, 2^L)$.

Derived format constants:

| Symbol | Formula | Meaning |
|---|---|---|
| `rdx` | $2^L$ | Radix of `lin` (codes per unit power of base $B$) |
| `half` | $2^{I-1}$ | Index count per sign rail |
| `quarter` | $2^{I-2}$ | Index span above and below `1.0` inside the positive half |
| `full` | $2^W = 2^{I+L}$ | Total unsigned code count |
| `mask` | $2^W - 1$ | Word bitmask |
| `msb` | $2^{W-1}$ | First code of the finite positive rail (`smallest_pos`) |
| `one` | $(\text{half} + \text{quarter}) \cdot \text{rdx} = \tfrac{3}{4} \cdot \text{full}$ | Multiplicative mirror (`0xC0..0` at every preset width) |
| `neg_one` | $\text{mask} - \text{one}$ | Negative unit (`0x3F..F` at every preset width) |

### Code-Line Layout

```text
  0          1            2 ... (msb - 1)   |   msb ... (2^W - 3)           2^W - 2     2^W - 1
+----------+------------+-------------------+-------------------------------+-----------+---------+
|   zero   |  neg_inf   |  finite negative  |       finite positive         |  pos_inf  |   nan   |
| (unsign) |   (-∞)     | largest -> small  |  smallest_pos -> largest_pos  |   (+∞)    | (unsign)|
+----------+------------+-------------------+-------------------------------+-----------+---------+
                            ^               ^               ^
                         neg_one     virtual sign        one (1.0)
                        (0x3F..F)   mirror: msb - 1/2    (0xC0..0)
```

Key structural invariants (proved in `P00_NumberLine.v` and `P00A_WordStructure.v`):

1. **Virtual Sign Mirror (`sign_mirror_virtual`, `sign_mirror_flanks`):** No integer code ever lands on the sign axis because $2w$ is even while $\text{full} - 1$ is odd. The two flanking codes are `smallest_neg = msb - 1` and `smallest_pos = msb`. There is no duplicate $+0$/$-0$ encoding.
2. **Multiplicative Mirror (`one_is_three_quarters`):** `one` sits at exact three-quarters of the word (`4 * one = 3 * full`), bisecting the positive half (`[msb .. 2^W - 1]`).
3. **Strict Total Order (`order_by_index`, `val_strict_mono`):** For any positive base $B > 1$, raw unsigned integer comparison orders all finite codes monotonically from `largest_neg` (`2`) up to `largest_pos` (`2^W - 3`).
4. **Guarded One's-Complement Negation (`sbp_neg`):**
   - `sbp_neg(0) = 0` and `sbp_neg(nan) = nan` (unsigned sentinels are fixed points).
   - Otherwise `sbp_neg(c) = mask - c`, pairing `neg_inf (1) ↔ pos_inf (mask - 1)`, `largest_neg (2) ↔ largest_pos (mask - 2)`, `smallest_neg (msb - 1) ↔ smallest_pos (msb)`, and `neg_one ↔ one`.

> **Pitfall — `sign_by_position(nan)` returns `true`:** Following Coq's `P00_NumberLine.sign_by_position`, the predicate computes `c >= msb`. It returns `false` for `zero` (`0`) and `neg_inf` (`1`), and `true` for `pos_inf` (`mask - 1`) and `nan` (`mask`). Always check `classify()` or `is_sentinel()` before inspecting sign.

### Zero Barrel Shifters in SBP Arithmetic vs Software Packing Shifts

Pure SBP arithmetic requires **zero barrel shifters** (`P19_NoBarrel.v`, `P07_CsdLadder.v`, and [`papers/sbp_math_unit.vhd`](../../papers/sbp_math_unit.vhd)):
- Core operations (`unit_mul`/`div`/`recip`, `log_offset_add`/`sub`, `sbp_neg`, `klein_mirror`, `cx_*`, `polar_mul`/`div`/`conj`/`neg`/`rot90`) use only integer add/sub, XOR/NOT, and fixed bit positions.
- Hardware base rebasing uses compile-time fixed CSD shift-add taps (hard-wired bit slices in RTL), not variable barrel shifters.
- Shift instructions (`<<`/`>>`) visible in the **multi-width software SDK** exist solely because `Format` (`idx_bits`, `lin_bits`, `width`) and cylinder lane widths `(wr, wt, wb)` are runtime parameters rather than fixed hardware wires, plus standard integer helper loops (`gray_decode`, `zpow_mod`, `fwht`, IEEE `f64` Dekker split, and `u256_mul_div_round`).

---

## 2. Two Mirrors & Two Readings (`P00E`, `P00F`, `P00G`)

Every arithmetic kernel in the SDK is built on **one** integer unit-offset algebra parameterized by a mirror code $M$ (`P00E_NumberLineOps.v`):

```text
line_add(M, p, q)    = p + q - M          (identity: M, associative & commutative)
line_sub(M, p, q)    = p - q + M          (inverse of line_add)
line_reflect(M, p)   = 2*M - p            (involutive mirror reflection)
line_scale(M, n, p)  = n*p - (n - 1)*M    (n-fold line_add; n = 0 returns M)
line_remap(M, f, p)  = M + f(p - M)       (displacement-space endomorphism)
line_integrate(p, k) = p + k              (accumulator step)
```

Depending on which mirror and reading you apply (`P00F_TwoReadings.v`), the **exact same integer displacement** $d$ encodes either a **product** or a **sum**:

### Reading 1: Geometric (`geo`, mirror = `one = 0xC0..0`)

For a finite code $w$ with positive magnitude representative $w_+$ (`w` if $w \ge \text{msb}$, else `sbp_neg(w)`), let $d = w_+ - \text{one}$. The represented real value is:

$$v(w) = \pm \exp\!\left(\frac{\ln B \cdot d}{2^L}\right) = \pm B^{d / 2^L}$$

- Adding displacements (`d_a + d_b`) **multiplies** real magnitudes (`unit_mul`).
- Subtracting displacements (`d_a - d_b`) **divides** real magnitudes (`unit_div`).
- Reflecting across `one` (`-d`) computes the **reciprocal** (`unit_recip`).
- **No subnormal precision cliff (`P00B_NoSubnormals.relative_step_uniform`):** Every adjacent pair of positive codes has the constant relative step:

$$\frac{v(w+1) - v(w)}{v(w)} = \exp\!\left(\frac{\ln B}{2^L}\right) - 1$$

### Reading 2: Linear / Offset (`off`, virtual sign-mirror flanks `mp_pos = msb`, `mp_neg = msb - 1`)

Let the unsigned displacement from the virtual sign-mirror flank be:
- For $w \ge \text{msb}$ (positive): $d = w - \text{msb} \ge 0$, value $+\ln B \cdot d / 2^L$.
- For $w < \text{msb}$ (negative): $d = (\text{msb} - 1) - w \ge 0$, value $-\ln B \cdot d / 2^L$.

`log_offset_add` implements the four-case virtual sign-mirror adder (`P00F.vadd`):
- Same sign: magnitude adds (`d_a + d_b`).
- Opposite sign: magnitude subtracts (`|d_a - d_b|`), keeping the sign of the larger displacement.
- Exact opposite codes (`B == sbp_neg(A)`): exact $O(1)$ cancellation to `zero` (`0`).

### Worked `SBP8` Example (`3:5`, `rdx = 32`, `msb = 0x80 = 128`, `one = 0xC0 = 192`, base *e*)

| Word | `idx:lin` | `d_geo = w - 192` | Geometric `v(w)` | `d_off = w - 128` | Offset `off(w)` |
|---|---:|---:|---:|---:|---:|
| `0xC3` (`195`) | `6:3` | `+3` | $e^{3/32} \approx 1.09828$ | `+67` | $+67/32 = +2.09375$ |
| `0xC5` (`197`) | `6:5` | `+5` | $e^{5/32} \approx 1.16912$ | `+69` | $+69/32 = +2.15625$ |
| `0x3F` (`63`) | `1:31` | `-1` (sign `−`) | $-e^{0} = -1.0$ | `-64` (`127 - 63`) | $-64/32 = -2.0$ |

- `unit_mul(0xC3, 0xC5)` → `d_geo = 3 + 5 = +8` → `192 + 8 = 200 = 0xC8` ($e^{8/32} = e^{0.25}$, `scale_factor = 1`).
- `log_offset_add(0xC3, 0xC5)` → `d_off = 67 + 69 = 136 > max_d (125)` → triggers overflow-recovery rebase with $k = \lceil 136 / 125 \rceil = 2$, `round_half_away(136, 2) = 68`, output word `128 + 68 = 196 = 0xC4` in base $e^2$ (`off = 2 * 68/32 = +4.25 = 2.09375 + 2.15625`, **exact**!).

---

## 3. Base Agnosticism & The 13 Canonical `P06` Bases

A base is stored as a reduced exact rational approximation to $\ln B$ (`scale_num / scale_den`) plus a cached IEEE `double`/`f64` value `ln_base`. Normalization always forces `scale_den > 0` and divides both terms by $\gcd(|\text{scale\_num}|, \text{scale\_den})$.

| Constant (C / Rust / Java / JS) | `name` | `scale_num` | `scale_den` | `ln_base` ($\ln B$) | Notes |
|---|---|---|---|---:|---|
| `SBP_BASE_E` / `E` | `"e"` | `1` | `1` | `1.0` | Natural base (exact rational) |
| `SBP_BASE_2` / `TWO` | `"2"` | `693147180559945` | `1000000000000000` | `0.6931471805599453` | Binary octaves |
| `SBP_BASE_10` / `TEN` | `"10"` | `2302585092994046` | `1000000000000000` | `2.302585092994046` | Decimal decades |
| `SBP_BASE_PI` / `PI` | `"pi"` | `1144729885849400` | `1000000000000000` | `1.1447298858494002` | Circular constant $\pi$ |
| `SBP_BASE_PHI` / `PHI` | `"phi"` | `481211825059603` | `1000000000000000` | `0.48121182505960347` | Golden ratio $\varphi = (1+\sqrt{5})/2$ |
| `SBP_BASE_SQRT2` / `SQRT2` | `"sqrt2"` | `346573590279973` | `1000000000000000` | `0.34657359027997264` | Half-octave $\sqrt{2}$ |
| `SBP_BASE_SILVER` / `SILVER` | `"silver"` | `881373587019543` | `1000000000000000` | `0.881373587019543` | Silver ratio $\delta_S = 1+\sqrt{2}$ |
| `SBP_BASE_PLASTIC` / `PLASTIC` | `"plastic"` | `281199574322962` | `1000000000000000` | `0.28119957432296185` | Plastic ratio $\rho \approx 1.32472$ |
| `SBP_BASE_TRIBONACCI` / `TRIBONACCI` | `"tribonacci"` | `609377863435976` | `1000000000000000` | `0.6093778634359762` | Tribonacci constant $T \approx 1.83929$ |
| `SBP_BASE_LIGHT_MS` / `LIGHT_MS` | `"light_ms"` | `1261084567063196` | `100000000000000` | `12.610845670631964` | $c \cdot \text{ms} \approx 299792.458$ |
| `SBP_BASE_AVOGADRO` / `AVOGADRO` | `"avogadro"` | `5475479100511505` | `100000000000000` | `54.75479100511505` | Avogadro $N_A \approx 6.022\times 10^{23}$ |
| `SBP_BASE_INV_ALPHA` / `INV_ALPHA` | `"inv_alpha"` | `4920243658572688` | `1000000000000000` | `4.920243658572688` | $\alpha^{-1} \approx 137.036$ |
| `SBP_BASE_ALPHA` / `ALPHA` | `"alpha"` | `-4920243658572688` | `1000000000000000` | `-4.920243658572688` | Fine-structure $\alpha < 1$ (**inverted**) |

Java additionally exposes `Sbp.Base.GENERIC` as an alias for `Sbp.Base.E`.

### Inverted Base Behavior (`ALPHA`, `ln_base < 0`)

When `scale_num < 0` (i.e., $0 < B < 1$), $B^{d / 2^L}$ is **strictly decreasing** with code $w_+$:
- Larger positive codes correspond to *smaller* real magnitudes.
- In `clamp_pos_rail` and `from_double`, underflow (`target < smallest_pos`) clamps to `pos_inf` (magnitude $\infty$), and overflow (`target > largest_pos`) clamps to `zero` (magnitude $0$).
- In `convert_offset_format`, the sign flips when converting between a positive-`ln_base` format and a negative-`ln_base` format.

### Narrowed `P06` Scale Table & `P07`/`P08` CSD Shift-Add Ladders (WASM & WebGPU WGSL)

The freestanding **WebAssembly (`sdk/wasm/`)** and **WebGPU WGSL (`sdk/wgsl/`)** backends target **4, 8, 16, and 32-bit presets only** with **zero IEEE floats** and **zero 128-bit runtime math**. Base rebasing is implemented in two bit-exact, pure-integer ways directly from the Rocq engine:

1. **Narrowed `P06` `scale_at(n, W)` (24 canonical scales):** `engine/P06_ScaleNumerators.v` stores constants at fixed-point precision `SCALE_BITS = 128` and narrows per word width via `scale_at(n, W) = n >> (128 - W)`. Splitting each constant at compile time into `(int_part = n >> 128, frac32 = (n >> 96) & 0xFFFFFFFF)` reproduces Coq `Z.div(d * scale_at(n, W), 2^W)` bit-for-bit across `W ∈ {4, 8, 16, 32}` using only 32-bit-wide products (`u64` in WASM; 16-bit-limb `mul_u32_wide` in WGSL).
2. **Multiplier-free `P07`/`P08` CSD shift-add ladders (22 ladders, 242 taps):** Derived from `engine/P07_CsdLadder.v` and `engine/P08_CsdLadderTable.v`, filtered to taps with `sh <= W` (maximum `32`). Each tap adds or subtracts `floor_shr_i32(d, sh)` (handling `sh == 0`, `sh < 0`, and `sh >= 32` without undefined behavior), requiring zero hardware multipliers or IEEE floating-point calls.

---

## 4. Auto-Rebase (`B → B^k`) vs Saturating Semantics

Every signed geometric and offset operation comes in two variants:

1. **Auto-rebasing (`unit_mul`, `log_offset_add`, etc.):** Returns an `OpResult` carrying `(fmt, base, word, scale_factor, rebased)`. If the displacement $d$ exceeds the representable margin $d_{\max}$:
   - For `unit_mul`/`unit_div`/`unit_recip`: $d_{\max} = \text{largest\_pos} - \text{one}$ if $d > 0$, else $\text{one} - \text{smallest\_pos}$.
   - For `log_offset_add`/`sub`: $d_{\max} = \text{largest\_pos} - \text{msb}$.
   - Compute the minimal integer rebase factor:

     $$k = \left\lceil \frac{|d|}{d_{\max}} \right\rceil = \left\lfloor \frac{|d| + d_{\max} - 1}{d_{\max}} \right\rfloor$$

   - Scale the base: $B \mapsto B^k$ (`scale_num *= k`, `ln_base *= k`, reduced by GCD).
   - Round symmetrically using **round-half-away-from-zero** (`round_half_away(d, k)`), preserving reciprocal symmetry $\text{op}(1/x) = 1/\text{op}(x)$.
   - Set `rebased = (k > 1)`.

2. **Saturating (`*_sat`):** Keeps the input format fixed and returns a bare word. Out-of-range geometric results clamp to `zero` or `pos_inf` (inverted when `scale_num < 0`), then apply `sbp_neg` if negative. Out-of-range `log_offset_*_sat` results clamp to `neg_inf` or `pos_inf`.

> **Rounding Distinction:** `rebase_word` (the direct `P00M`/`P06`/`P88` base-transport function) uses exact Rocq `Z.div` (`floor_div`, rounding toward $-\infty$), whereas auto-recovery (`recover_pos_disp`, `log_offset_add`, `overflow_recover_op`) and format conversion (`convert_format`, `convert_offset_format`) use symmetric `round_half_away`.

### Sentinel Truth Tables

#### `unit_mul(a, b)`
| `a \ b` | `NaN` | `0` | `±∞` | Finite (`±`) |
|---|---|---|---|---|
| **`NaN`** | `NaN` | `NaN` | `NaN` | `NaN` |
| **`0`** | `NaN` | `0` | `NaN` | `0` |
| **`±∞`** | `NaN` | `NaN` | `sgn(a)·sgn(b)·∞` | `sgn(a)·sgn(b)·∞` |
| **Finite** | `NaN` | `0` | `sgn(a)·sgn(b)·∞` | Rebased/clamped product |

#### `unit_div(a, b)`
| `a \ b` | `NaN` | `0` | `±∞` | Finite (`±`) |
|---|---|---|---|---|
| **`NaN`** | `NaN` | `NaN` | `NaN` | `NaN` |
| **`0`** | `NaN` | `NaN` | `0` | `0` |
| **`±∞`** | `NaN` | `a < msb ? -∞ : +∞` | `NaN` | `sgn(a)·sgn(b)·∞` |
| **Finite** | `NaN` | `a < msb ? -∞ : +∞` | `0` | Rebased/clamped quotient |

*(Note: for `a` finite and `b = 0`, sign follows `a < msb`, producing `-∞` for negative `a` and `+∞` for positive `a`.)*

#### `log_offset_add(a, b)`
| `a \ b` | `NaN` | `0` | `+∞` | `-∞` | Finite |
|---|---|---|---|---|---|
| **`NaN`** | `NaN` | `NaN` | `NaN` | `NaN` | `NaN` |
| **`0`** | `NaN` | `0` | `+∞` | `-∞` | `b` |
| **`+∞`** | `NaN` | `+∞` | `+∞` | `NaN` | `+∞` |
| **`-∞`** | `NaN` | `-∞` | `NaN` | `-∞` | `-∞` |
| **Finite** | `NaN` | `a` | `+∞` | `-∞` | `0` if `b = sbp_neg(a)`, else `vadd` |

---

## 5. Complex Arithmetic: Polar Cylinder (`P00G`) vs 1D Complex Line `L_C` (`N07`/`P00J`)

Both complex representations pack a radius lane `rho` (upper `Wr` bits) and an angle lane `theta` (lower `Wt` bits) into one unsigned word:

```text
w = ((rho & mask(Wr)) << Wt) | (theta & mask(Wt))
```

However, they use **incompatible mirror conventions** and must never be mixed on the same word:

| Property / Op | Polar Cylinder (`P00G`: `polar_*`) | 1D Complex Line `L_C` (`N07`/`P00J`: `cx_*`) |
|---|---|---|
| **Mirror convention** | **Code-anchored:** `M_rho = Hr = 2^(Wr-1)`, `M_theta = 0` | **Virtual-mirror:** `|z|=1` between `Hr-1` and `Hr`; real axis between `2^Wt-1` and `0` |
| **Multiplicative identity** | `(Hr, 0)` (exact: `z * recip(z) == (Hr, 0)`) | Virtual (between codes) |
| **Additive identity** | `(0, 0)` (`polar_add` uses `M_rho = 0, M_theta = 0`) | Not defined on `cx_*` |
| **Multiply / Divide** | 2 wrapped integer adds / subs (`M_rho = Hr`) | — (use XOR symmetries or domain switch) |
| **Conjugate** | `(-theta) mod 2^Wt` (0 ULP, 1 carry) | `w ^ mask(Wt)` (0-carry XOR) |
| **Reciprocal `1/z`** | `(2*Hr - rho mod 2^Wr, -theta mod 2^Wt)` | `w ^ mask(Wr + Wt)` (0-carry full NOT) |
| **Radial invert `1/|z|`** | — | `w ^ (mask(Wr) << Wt)` (0-carry XOR) |
| **Negate `-z`** | `theta ^ 2^(Wt-1)` (1-bit XOR) | `w ^ 2^(Wt-1)` (1-bit XOR) |
| **Imaginary reflection** | — | `w ^ mask(Wt - 1)` (0-carry XOR) |
| **Rotate `+90°` (`i·z`)** | `(theta + 2^(Wt-2)) mod 2^Wt` | Calls `polar_rot90` |

Note that the `cx_*` involutions form a commuting **0-carry $(\mathbb{Z}_2)^3$ bitwise symmetry group**.

---

## 6. IEEE 754 Bridge & Ultra-Wide Dynamic Range

Converting between IEEE `f64`/`f32` and SBP handles extreme exponents without spurious overflow or loss of `SBP64` precision:

- **`sbp_to_double` split exponentiation:** Splits $d = q \cdot 2^L + r$ so no low bits of a 62-bit `SBP64` displacement are lost when converting to `f64`. Computes `eh = exp(0.5 * ln_base * q)` and returns `(eh * exp(ln_base * r / rdx)) * eh`, avoiding premature overflow of `exp(ln_base * q)` near `f64::MAX`.
- **`sbp_from_double` 106-bit Dekker split:** Extracts IEEE `m ∈ [1, 2)` and unbiased exponent `e` (scaling subnormals by $2^{54}$ first). For `ln_base == 1.0 && lin_bits >= 32`, splits $\ln 2 = \text{LN2\_HI} + \text{LN2\_LO}$ (`0.6931471803691238 + 1.9082149292705877e-10`) so `e * LN2_HI * 2^32` is an exact integer, preserving **1-LSB round-trip exactness on `SBP64`** even at high `idx` (e.g., `idx = 100`).
- **Exact `sbp_log10` reader:** Returns $\log_{10}|v(w)|$ directly from the integer split $d = q \cdot 2^L + r$ without calling `exp()`. Supports the full dynamic range of `SBP48` ($10^{\pm 444.72}$), `SBP64` base *e* ($10^{\pm 7115.48}$), and `SBP64` base `AVOGADRO` ($>10^{\pm 388{,}000}$).

---

## 7. Rocq 9.1.1 Module Provenance Map

| SDK Layer / Feature | Engine Modules (`../engine/`) |
|---|---|
| Word structure, sentinels, `sbp_neg`, `idx:lin` | `P00_NumberLine.v`, `P00A_WordStructure.v`, `P74_Widths.v` |
| Uniform relative step, no subnormals | `P00B_NoSubnormals.v` |
| Signed integers & Gray code bijection / adder | `P00C_Integers.v`, `P00D_GrayAdder.v` (`N04`) |
| Core unit-offset primitives & heterogeneous ops | `P00E_NumberLineOps.v` |
| Two readings (`geo` / `off`) & virtual sign mirror (`vadd`) | `P00F_TwoReadings.v` |
| Reading domains & code-anchored polar cylinder | `P00G_ReadingDomains.v` (`N02`, `N03`) |
| Base scaling & rational rebase ladders | `P06`, `P07_CsdLadder.v`, `P08_CsdLadderTable.v`, `P85`, `P88` |
| Klein four-group bitwise NOT mirrors | `N01_SignMirrorLine.v` |
| 0-carry $(\mathbb{Z}_2)^3$ complex line `L_C` | `N07`, `P00J` |
| 3-lane rebase cylinder & 2-bit sentinels | `N06`, `P00M`, `P01`, `N08` |
| Analytic, arithmetic & Kuttaka master cylinder | `N09`–`N26`, `P02` |
| Geometry, solvers, tensor invariants & polyhedron | `N27`–`N33`, `P00X`, `P03e` |
