# Language Guides & Cookbook

Practical integration notes, compiler flags, performance patterns, and end-to-end recipes for **C11**, **C++17**, **Rust**, **Go 1.22+**, **Java 21+**, **JavaScript (ES Modules)**, **WebAssembly (`wasm32`)**, and **WebGPU (`WGSL`)**.

---

## 1. Per-Language Setup & Integration

### C11 (`sdk/c/sbp.h`, `sdk/c/sbp.c`)
- Drop `sbp.h` and `sbp.c` directly into your project; no build system required.
- Compile with `-std=c11 -O2 -lm`. Recommended warnings: `-Wall -Wextra -Werror`.
- Uses GCC/Clang `__int128` / `unsigned __int128` extensions (`__extension__ typedef`) for overflow-free `SBP64` arithmetic and 256-bit `u256_mul_div_round`. On Windows, use Clang-CL or MinGW-w64 GCC.
- Batch kernels (`sbp32_line_*_n`, `sbp64_line_*_n`) use `SBP_RESTRICT` so `-O2`/`-O3` auto-vectorizes cleanly over non-overlapping arrays.

### C++17 (`sdk/c/sbp.hpp`)
- Compile `sdk/c/sbp.c` as C11 (object file) and include `sdk/c/sbp.hpp` from C++17 sources; link with `-lm`.
- `sbp.hpp` exposes `sbp::Word` and `sbp::Polar` operator-overloaded wrappers that automatically preserve active `(fmt, bits)` across auto-rebases and align mixed widths/bases.
- Note: `sbp::Word::operator~()` is **geometric reciprocal** (`1/x`); `sbp::Polar::operator~()` is **conjugate** (`~z`). Use `.recip()` on `Polar` for `1/z`.

### Rust (`sdk/rust/`)
- Crate name: `sbp-sdk` v0.1.0, edition 2021, zero runtime dependencies.
- Add as a path dependency in your `Cargo.toml`:
  ```toml
  [dependencies]
  sbp-sdk = { path = "path/to/sdk/rust" }
  ```
- Uses `i128`/`u128` and an exact 256-bit `u256_mul_div_round` helper.
- Operator watch-out: `!word` is **geometric reciprocal** (`1/x`); `!polar` is **conjugate**. Use `.recip()` on `SbpPolar` for `1/z`.

### Go 1.22+ (`sdk/go/go.mod`, `sdk/go/sbp.go`)
- Module path: `sbp`, zero external dependencies (standard library `fmt`, `math`, `math/big` only).
- Import locally with a `replace` directive in your `go.mod`:
  ```go
  require sbp v0.0.0
  replace sbp => /path/to/sdk/go
  ```
- Global base constants (`BaseE`..`BaseAlpha`) and caller `*big.Int` fields are never mutated by `NormalizeBase` or `ScaleBase`.
- `Word.Equals` performs cross-format alignment (matching C++17, Rust, and JS), and `ModInverse` returns idiomatic `(int64, bool)`.

### Java 21+ (`sdk/java/sbp/Sbp.java`)
- Single-file package `sbp` with zero dependencies.
- Requires JDK 21+ (`record` types: `Base`, `OpResult`, `Word`, `Polar`).
- All intermediates use `java.math.BigInteger`, guaranteeing exact arbitrary-precision arithmetic.
- Compile cleanly with `-Xlint:all -Werror`.

### JavaScript ES Module (`sdk/js/sbp.js`)
- Zero-dependency ES module compatible with Node.js 18+ and all modern browsers.
- Import with `import * as sbp from "./sdk/js/sbp.js";` (use `<script type="module">` in browsers).
- Uses `BigInt` throughout except for the raw `Uint32Array` fast-path helpers (`lineAddU32`, `lineSubU32`, `lineReflectU32`, `lineAddU32N`, `lineSubU32N`).
- **Browser note:** `sdk.html` loads `sdk/js/sbp.js` and `sdk/vectors.json` via `fetch()`, so serve the repo root over HTTP (e.g., `python3 -m http.server`) rather than `file://`.

### WebAssembly (`sdk/wasm/sbp.wasm`, `sbp_wasm.c`, `sbp_wasm.js`)
- Freestanding pure-integer C11 compiled to `wasm32` (`14,484` bytes, **0 host imports**, **0 IEEE floats**, **0 `__int128`**).
- Strictly **4, 8, 16, and 32-bit presets only** (`PRESETS = { SBP4: 0, SBP8: 1, SBP16: 2, SBP32: 3 }`).
- Rebuild from source with `clang` + `wasm-ld`:
  ```bash
  ./sdk/wasm/build.sh
  ```
- Load in Node.js 18+ or any browser via `import { loadSbpWasm } from "./sdk/wasm/sbp_wasm.js";` (instantiates with `{}` empty import object). Batch helpers copy `Uint32Array` slices into the module's built-in 4×4 KiB scratch buffer.

### WebGPU WGSL (`sdk/wgsl/sbp.wgsl`, `sdk/wgsl/sbp_webgpu.js`)
- Pure `u32`/`i32` compute shader with **zero `f16`/`f32`/`f64`** and **zero `u64`/`i64`**. Uses 16-bit-limb `mul_u32_wide` for carry-safe wide products in `P06` `scale_at(n, W)` and auto-rebasing.
- Exposes 9 `@compute @workgroup_size(64)` entry points wrapped by `createSbpGpu()` in `sdk/wgsl/sbp_webgpu.js` (requires a WebGPU-capable browser exposing `navigator.gpu`).
- Use `gpu.destroy()` when finished to release the WebGPU device.

---

## 2. End-to-End Cookbook Recipes

### Recipe 1: Auto-Rebasing Chained Arithmetic

When an addition or multiplication exceeds the finite code rail, auto-rebasing transparently promotes the base $B \mapsto B^k$ and tracks it inside the returned `OpResult` or value wrapper (`Word`/`SbpWord`).

#### C++17
```cpp
#include "sbp.hpp"
#include <cassert>
#include <cstdio>

int main() {
    sbp_format_t f8 = sbp_make_format(SBP_8, SBP_BASE_E);
    sbp::Word sum = (sbp::Word(f8, 0xC3) + sbp::Word(f8, 0xC5)) + sbp::Word(f8, 0x8A);
    assert(sum.bits == 0xC9);
    assert(sum.fmt.base.scale_num == 2); // auto-rebased to e^2

    sbp_op_result_t m = sbp_unit_mul(&f8, 0xFA, 0xFA);
    assert(m.rebased && m.scale_factor == 2);
    std::printf("sum=0x%llX scale=%lld | mul=0x%llX sf=%llu\n",
        (unsigned long long)sum.bits, (long long)sum.fmt.base.scale_num,
        (unsigned long long)m.word, (unsigned long long)m.scale_factor);
    return 0;
}
```

#### Rust
```rust
use sbp_sdk::{Base, Format, Preset};

fn main() {
    let f8 = Format::new(Preset::Sbp8, Base::E);
    let sum = (f8.word(0xC3) + f8.word(0xC5)) + f8.word(0x8A);
    assert_eq!(sum.bits, 0xC9);
    assert_eq!(sum.fmt.base.scale_num, 2);

    let m = f8.unit_mul(0xFA, 0xFA);
    assert!(m.rebased && m.scale_factor == 2);
    println!("sum=0x{:X} scale={} | mul=0x{:X} sf={}", sum.bits, sum.fmt.base.scale_num, m.word, m.scale_factor);
}
```

---

#### Go 1.22+
```go
package main

import (
	"fmt"
	"sbp"
)

func main() {
	f8 := sbp.MakeFormat(sbp.SBP8, sbp.BaseE)
	sum := f8.Word(0xC3).Add(f8.Word(0xC5)).Add(f8.Word(0x8A))
	if sum.Bits != 0xC9 || sum.Fmt.Base.ScaleNum.Int64() != 2 {
		panic("unexpected auto-rebase result")
	}
	f64 := sbp.MakeFormat(sbp.SBP64, sbp.BaseE)
	fmt.Printf("sum=0x%X scale=%s | SBP64 max=10^%.2f\n",
		sum.Bits, sum.Fmt.Base.ScaleNum, sbp.SbpLog10(f64, f64.LargestPos, f64.Base.LnBase))
}
```

### Recipe 2: SIMD-Friendly Modular Ring Batch Loops

For inner loops where codes stay on the modular ring (no sentinel checks or rebasing), use the width-tiered `*_n` batch helpers. Buffers in C11 must not alias (`SBP_RESTRICT`).

#### C11
```c
#include "sbp.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

int main(void) {
    sbp_format_t f16 = sbp_make_format(SBP_16, SBP_BASE_E);
    const uint32_t a[4] = { 0xC001u, 0xC010u, 0xC100u, 0xC200u };
    const uint32_t b[4] = { 0xC002u, 0xC020u, 0xC005u, 0xC003u };
    uint32_t prod[4], back[4];

    sbp32_line_add_n(&f16, (uint32_t)f16.one, a, b, prod, 4);
    sbp32_line_sub_n(&f16, (uint32_t)f16.one, prod, b, back, 4);
    for (size_t i = 0; i < 4; i++) assert(back[i] == a[i]);
    printf("batch[0]: prod=0x%X back=0x%X\n", prod[0], back[0]);
    return 0;
}
```

#### JavaScript (`Uint32Array`)
```js
import * as sbp from "./sdk/js/sbp.js";

const f16 = sbp.makeFormat("SBP16", sbp.BASES.E);
const M = Number(f16.one), mask = Number(f16.mask);
const a = new Uint32Array([0xC001, 0xC010, 0xC100, 0xC200]);
const b = new Uint32Array([0xC002, 0xC020, 0xC005, 0xC003]);
const prod = new Uint32Array(4);
const back = new Uint32Array(4);

sbp.lineAddU32N(M, mask, a, b, prod);
sbp.lineSubU32N(M, mask, prod, b, back);
console.log("batch[0]:", "0x" + prod[0].toString(16).toUpperCase(), "0x" + back[0].toString(16).toUpperCase());
```

---

### Recipe 3: Polar Cylinder (`P00G`) vs 0-Carry Complex Line (`L_C`)

Use `Polar` / `polar_*` for code-anchored multiplication/division with exact identity `(Hr, 0)`, and `cx_*` only when working on the virtual-mirror complex line `L_C` where all six involutions are 0-carry XORs. **Never mix the two conventions on the same word.**

#### Java 21+
```java
import java.math.BigInteger;
import sbp.Sbp;

public class ComplexRecipe {
    public static void main(String[] args) {
        var z1 = Sbp.Polar.from(16, 16, BigInteger.valueOf(0x8004), BigInteger.valueOf(0x1234));
        var z2 = Sbp.Polar.from(16, 16, BigInteger.valueOf(0x8003), BigInteger.valueOf(0x0105));
        var one = Sbp.Polar.from(16, 16, BigInteger.valueOf(0x8000), BigInteger.ZERO);

        var id = z1.mul(z1.recip());
        if (!id.equals(one)) throw new AssertionError("exact polar inverse");

        // Virtual-mirror L_C 0-carry involutions (separate convention from P00G Polar!)
        BigInteger w = BigInteger.valueOf(0x80041234L);
        BigInteger inv = Sbp.cxRecip(16, 16, w);
        if (!Sbp.cxRecip(16, 16, inv).equals(w)) throw new AssertionError("cxRecip involutive");

        System.out.printf("polar z1*z2=0x%X id=0x%X | cxRecip involutive ok%n",
            z1.mul(z2).bits(), id.bits());
    }
}
```

---

### Recipe 4: Inverted Base `ALPHA` & Ultra-Wide `SBP64` Beyond `10^±308`

`SBP64` spans $10^{-7115.48}$ to $10^{+7115.48}$ in base *e* (and beyond $10^{\pm 388{,}000}$ in base `AVOGADRO`). Always read out-of-`f64`-range words with `sbp_log10` rather than `sbp_to_double`. For inverted base `ALPHA` ($\alpha \approx 1/137.036 < 1$), underflow/overflow rails invert automatically.

#### Rust
```rust
use sbp_sdk::{f64_to_sbp, sbp_log10, Base, Format, Preset};

fn main() {
    // Ultra-wide SBP64 value beyond IEEE f64 MAX (~10^308.25)
    let f64_fmt = Format::new(Preset::Sbp64, Base::E);
    let huge = f64_fmt.largest_pos;
    let log10_huge = sbp_log10(&f64_fmt, huge, f64_fmt.base.ln_base);
    println!("SBP64 largest_pos = 10^{:.2}", log10_huge);

    // Inverted base ALPHA (ln_base < 0) sentinel safety
    let f_alpha = Format::new(Preset::Sbp8, Base::ALPHA);
    assert_eq!(f64_to_sbp(&f_alpha, 1e300, f_alpha.base.ln_base), f_alpha.pos_inf);
    assert_eq!(f64_to_sbp(&f_alpha, 1e-300, f_alpha.base.ln_base), f_alpha.zero);
    println!("ALPHA clamping verified");
}
```

---

### Recipe 5: Number Theory (`Kuttaka`, `qleg`, `radical`) & Half-Space Polyhedra (`P03e`)

#### JavaScript
```js
import assert from "node:assert/strict";
import * as sbp from "./sdk/js/sbp.js";

const kg = sbp.kuttakaGcd(252n, 105n);
assert.equal(kg.gcd, 21n);
assert.equal(252n * kg.x + 105n * kg.y, 21n);
assert.equal(sbp.modInverse(3n, 11n), 4n);
assert.equal(sbp.qleg(7n, 2n), 1n);
assert.equal(sbp.radical(360n), 30n);

// Verify point x = (3, 4) satisfies: 1*x0 + 2*x1 <= 11 AND -1*x0 <= 0
const ok = sbp.polyhedronOk(
  [{ coeffs: [1n, 2n], rhs: 11n }, { coeffs: [-1n, 0n], rhs: 0n }],
  [3n, 4n]
);
assert.equal(ok, true);
console.log(`kuttaka=(${kg.gcd}, ${kg.x}, ${kg.y}) polyhedronOk=${ok}`);
```

---

## 3. Complete Build & Verification Commands

Run all commands from the repository root (outputs placed in `/tmp` so the workspace stays clean):

```bash
# C11
gcc -std=c11 -O2 -Wall -Wextra -Werror sdk/c/sbp.c sdk/c/test_sbp.c -o /tmp/test_sbp -lm && /tmp/test_sbp
gcc -std=c11 -O2 -Wall -Wextra -Werror sdk/c/sbp.c sdk/c/test_berkeley.c -o /tmp/test_berkeley -lm && /tmp/test_berkeley
gcc -std=c11 -O2 -Wall -Wextra -Werror sdk/c/sbp.c sdk/c/test_ieee_small.c -o /tmp/test_ieee_small -lm && /tmp/test_ieee_small

# Rust
cargo test --manifest-path sdk/rust/Cargo.toml --target-dir /tmp/sbp_rust_target

# Go 1.22+
cd sdk/go && go vet ./... && go test -v ./... && cd ../..

# Java 21+
javac -d /tmp/sbp_java -Xlint:all -Werror sdk/java/sbp/Sbp.java sdk/java/TestSbp.java && java -cp /tmp/sbp_java TestSbp

# JavaScript (Node.js 18+)
node sdk/js/test_sbp.mjs
node sdk/test_berkeley.mjs
node sdk/test_dynamic_range.mjs

# WebAssembly (wasm32, 4/8/16/32-bit pure integer)
./sdk/wasm/build.sh   # optional rebuild (requires clang + wasm-ld)
node sdk/wasm/test_wasm.mjs

# WebGPU WGSL (static zero-float/zero-u64 audit + table/semantic parity vs sbp.wasm)
node sdk/wgsl/test_wgsl.mjs
```
