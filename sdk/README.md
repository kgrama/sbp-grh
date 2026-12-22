# SBP 4–64-bit Number System SDK

Zero-dependency, base-agnostic, format-agnostic **pure unit-offset arithmetic** across fixed 4–64-bit words, all 33 N-series axes (`N01`–`N33`), and cylinder layers (`P00`–`P03e`, `P06`, `P74`, `P85`, `P88`). Derived from the formally verified **Rocq / Coq 9.1.1** engine in [`../engine/`](../engine/) and verified against 379 `vm_compute` ground-truth assertions across all 7 presets (`SBP4`–`SBP64`) in [`vectors.json`](vectors.json).

> **Required Notice:** Copyright (c) 2026 kgrama. Licensed under the [PolyForm Noncommercial License 1.0.0, modified: no patent license](LICENSE.md). No patent license is granted.

---

## Documentation Map

| Document | Audience & Purpose |
|---|---|
| **[Interactive Browser Workbench](../sdk.html)** | Live playground (`js/sbp.js`), browser-runnable Rocq/Berkeley/Dynamic-Range suites, source browser, 500k-op Polar vs CORDIC benchmark, and embedded Stillwater Universal report. |
| **[Universal Docker Benchmark](bench/README.md)** | Reproducible `FROM stillwater/universal:latest` extension image to run SBP scalar, pure-integer SIMD, accuracy, closure, and plot exports anywhere. |
| **[Rocq 9.1.1 Ground-Truth Vectors](vectors.json)** | 379 assertions across 12 proof groups (all 7 presets `SBP4`–`SBP64`, 16/32/64-bit `cx`/`polar`, 4–64-bit `gray`) extracted via `vm_compute`. |

---

## Language Support Matrix

All host implementations share zero external dependencies and implement the same 7 presets, 13 canonical bases, and 5 architectural layers. The freestanding **WebAssembly (`wasm32`)** and **WebGPU (`WGSL`)** backends target **4, 8, 16, and 32-bit presets only** with **zero IEEE floats**, **zero 128-bit runtime math**, and **zero host imports**.

| Language | Files | Intermediate Precision | Key Value Types | Requirements |
|---|---|---|---|---|
| **C11** | [`c/sbp.h`](c/sbp.h), [`c/sbp.c`](c/sbp.c), [`c/sbp_ieee.c`](c/sbp_ieee.c), [`c/sbp_layers23.c`](c/sbp_layers23.c) | `uint64_t` + `__int128` + 256-bit `u256_mul_div_round` | `sbp_format_t`, `sbp_base_t`, `sbp_op_result_t`, `sbp_polar_t` | C11, `-lm`, GCC/Clang `__int128` |
| **C++17** | [`c/sbp.hpp`](c/sbp.hpp) (wraps `c/sbp.h`) | Same as C11 | `sbp::Word`, `sbp::Polar` (operator-overloaded, auto-aligning) | C++17 compiler, link `c/sbp*.c -lm` |
| **Rust** | [`rust/Cargo.toml`](rust/Cargo.toml), [`rust/src/lib.rs`](rust/src/lib.rs) | `u64` + `i128`/`u128` + 256-bit `u256_mul_div_round` | `Format`, `Base`, `OpResult`, `SbpWord`, `SbpPolar` | Rust edition 2021 (`sbp-sdk` v0.1.0) |
| **Go 1.22+** | [`go/go.mod`](go/go.mod), [`go/sbp.go`](go/sbp.go) | `uint64` + `math/big.Int` (exact arbitrary precision) | `Format`, `Base`, `OpResult`, `Word`, `Polar` | Go 1.22+ (standard library only) |
| **Java 21+** | [`java/sbp/Sbp.java`](java/sbp/Sbp.java) | `BigInteger` (exact arbitrary precision) | `Format`, `Base`, `OpResult`, `Word`, `Polar` | JDK 21+ (uses `record` types) |
| **JavaScript** | [`js/sbp.js`](js/sbp.js) | `BigInt` (exact arbitrary precision) | `SbpWord`, `SbpPolar`, frozen format/base objects | Node.js 18+ or modern browser (ES module) |
| **WebAssembly (`wasm32`)** | [`wasm/sbp.wasm`](wasm/sbp.wasm), [`wasm/sbp_wasm.c`](wasm/sbp_wasm.c), [`wasm/sbp_wasm.js`](wasm/sbp_wasm.js) | **4/8/16/32-bit only** · `u32`/`i32` (0 IEEE, 0 `__int128`, 0 imports) | Packed `u64` / `{ word, scaleFactor, rebased }`, `Uint32Array` batches | Any WASM runtime (rebuild via `clang --target=wasm32`) |
| **WebGPU (`WGSL`)** | [`wgsl/sbp.wgsl`](wgsl/sbp.wgsl), [`wgsl/sbp_webgpu.js`](wgsl/sbp_webgpu.js) | **4/8/16/32-bit only** · pure `u32`/`i32` (0 IEEE, 0 `u64`/`i64`) | `SbpOpResult`, 9 `@compute @workgroup_size(64)` kernels | WebGPU-capable browser (`navigator.gpu`) |

---

## Fixed 4–64-bit Presets (Base *e*)

Every preset satisfies `W = idxBits + linBits`, places the virtual sign mirror strictly between `msb - 1` and `msb`, places `1.0` at `0xC0..0` (`4 * one = 3 * full`), and provides a **uniform relative step** `ε = exp(1/2^L) - 1` with zero subnormal precision cliff.

| Preset | Split (`I:L`) | `msb` (`smallest_pos`) | `one` (`1.0`) | `neg_one` (`-1.0`) | Sentinels (`0`, `-∞`, `+∞`, `NaN`) | `min_pos`..`max_pos` (`10^x`, base *e*) | Span (decades / dB) | Uniform Rel ULP |
|---|---:|---|---|---|---|---|---|---|
| **SBP4** | 2:2 | `0x8` | `0xC` | `0x3` | `0x0`, `0x1`, `0xE`, `0xF` | `-0.43`..`+0.11` | 0.54 / 10.9 dB | `2.84e-1` |
| **SBP6** | 2:4 | `0x20` | `0x30` | `0x0F` | `0x00`, `0x01`, `0x3E`, `0x3F` | `-0.43`..`+0.35` | 0.79 / 15.7 dB | `6.45e-2` |
| **SBP8** | 3:5 | `0x80` | `0xC0` | `0x3F` | `0x00`, `0x01`, `0xFE`, `0xFF` | `-0.87`..`+0.83` | 1.70 / 33.9 dB | `3.17e-2` |
| **SBP16** | 5:11 | `0x8000` | `0xC000` | `0x3FFF` | `0x0000`, `0x0001`, `0xFFFE`, `0xFFFF` | `-3.47`..`+3.47` | 6.95 / 139.0 dB | `4.88e-4` |
| **SBP32** | 9:23 | `0x80000000` | `0xC0000000` | `0x3FFFFFFF` | `0x00000000`, `0x00000001`, `0xFFFFFFFE`, `0xFFFFFFFF` | `-55.59`..`+55.59` | 111.18 / 2,223.6 dB | `1.19e-7` |
| **SBP48** | 12:36 | `0x800000000000` | `0xC00000000000` | `0x3FFFFFFFFFFF` | `0x000000000000`, `0x000000000001`, `0xFFFFFFFFFFFE`, `0xFFFFFFFFFFFF` | `-444.72`..`+444.72` | 889.44 / 17,788.7 dB | `1.46e-11` |
| **SBP64** | 16:48 | `0x8000000000000000` | `0xC000000000000000` | `0x3FFFFFFFFFFFFFFF` | `0x0`, `0x1`, `0xFFFFFFFFFFFFFFFE`, `0xFFFFFFFFFFFFFFFF` | `-7115.48`..`+7115.48` | 14,230.96 / 284,619.2 dB | `3.55e-15` |

Dynamic-range figures verified by `node sdk/test_dynamic_range.mjs`. `SBP32` exceeds IEEE `f32` (`10^-44.85`..`10^+38.53`); `SBP48` and `SBP64` exceed IEEE `f64` (`10^-323.3`..`10^+308.25`).

---

## 5-Minute Quickstarts

Each snippet computes:
1. Geometric multiplication `unit_mul(0xC3, 0xC5)` in `SBP8` → `0xC8` (`scale_factor = 1`).
2. Virtual sign-mirror offset sum `log_offset_add(0xC3, 0xC5)` in `SBP8` → auto-rebased `0xC4` (`scale_factor = 2`, base `e^2`).
3. IEEE `f64` round-trip of `2.0` in `SBP32` base *e*.

### C11

```c
#include "sbp.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    sbp_format_t f8 = sbp_make_format(SBP_8, SBP_BASE_E);
    sbp_op_result_t mul = sbp_unit_mul(&f8, 0xC3, 0xC5);
    sbp_op_result_t off = sbp_log_offset_add(&f8, 0xC3, 0xC5);

    sbp_format_t f32 = sbp_make_format(SBP_32, SBP_BASE_E);
    uint64_t two = sbp_from_double(&f32, 2.0, f32.base.ln_base);
    double back = sbp_to_double(&f32, two, f32.base.ln_base);

    printf("mul=0x%" PRIX64 " sf=%" PRIu64 "\n", mul.word, mul.scale_factor);
    printf("off=0x%" PRIX64 " sf=%" PRIu64 " rebased=%d\n", off.word, off.scale_factor, off.rebased);
    printf("two=0x%" PRIX64 " back=%.6f\n", two, back);
    return 0;
}
```

Compile and run from repository root:

```bash
gcc -std=c11 -O2 -Wall -Wextra -Werror -Isdk/c sdk/c/sbp.c sdk/c/sbp_ieee.c sdk/c/sbp_layers23.c main.c -o /tmp/sbp_c_qs -lm && /tmp/sbp_c_qs
```

### C++17

```cpp
#include "sbp.hpp"
#include <cinttypes>
#include <cstdio>

int main() {
    sbp_format_t f8 = sbp_make_format(SBP_8, SBP_BASE_E);
    sbp::Word a(f8, 0xC3), b(f8, 0xC5);
    sbp::Word mul = a * b;   // geometric 1.0-mirror product (auto-rebasing)
    sbp::Word off = a + b;   // P00F vadd offset sum (auto-rebasing to e^2)

    sbp_format_t f32 = sbp_make_format(SBP_32, SBP_BASE_E);
    uint64_t two = sbp_from_double(&f32, 2.0, f32.base.ln_base);
    double back = sbp_to_double(&f32, two, f32.base.ln_base);

    std::printf("mul=0x%" PRIX64 " sf=%" PRId64 "\n", mul.bits, (int64_t)mul.fmt.base.scale_num);
    std::printf("off=0x%" PRIX64 " sf=%" PRId64 "\n", off.bits, (int64_t)off.fmt.base.scale_num);
    std::printf("two=0x%" PRIX64 " back=%.6f\n", two, back);
    return 0;
}
```

```bash
gcc -std=c11 -O2 -c sdk/c/sbp.c -o /tmp/sbp.o && gcc -std=c11 -O2 -c sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o && gcc -std=c11 -O2 -c sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o
g++ -std=c++17 -O2 -Wall -Wextra -Werror -Isdk/c /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o main.cpp -o /tmp/sbp_cpp_qs -lm && /tmp/sbp_cpp_qs
```

### Rust

```rust
use sbp_sdk::{f64_to_sbp, sbp_to_f64, Base, Format, Preset};

fn main() {
    let f8 = Format::new(Preset::Sbp8, Base::E);
    let mul = f8.unit_mul(0xC3, 0xC5);
    let off = f8.log_offset_add(0xC3, 0xC5);

    let f32_fmt = Format::new(Preset::Sbp32, Base::E);
    let two = f64_to_sbp(&f32_fmt, 2.0, f32_fmt.base.ln_base);
    let back = sbp_to_f64(&f32_fmt, two, f32_fmt.base.ln_base);

    println!("mul=0x{:X} sf={}", mul.word, mul.scale_factor);
    println!("off=0x{:X} sf={} rebased={}", off.word, off.scale_factor, off.rebased);
    println!("two=0x{:X} back={:.6}", two, back);
}
```

### Go 1.22+

```go
package main

import (
	"fmt"
	"sbp"
)

func main() {
	f8 := sbp.MakeFormat(sbp.SBP8, sbp.BaseE)
	mul := f8.UnitMul(0xC3, 0xC5)
	off := f8.LogOffsetAdd(0xC3, 0xC5)

	f32 := sbp.MakeFormat(sbp.SBP32, sbp.BaseE)
	two := sbp.Float64ToSbp(f32, 2.0, f32.Base.LnBase)
	back := sbp.SbpToFloat64(f32, two, f32.Base.LnBase)

	fmt.Printf("mul=0x%X sf=%d\n", mul.Word, mul.ScaleFactor)
	fmt.Printf("off=0x%X sf=%d rebased=%t\n", off.Word, off.ScaleFactor, off.Rebased)
	fmt.Printf("two=0x%X back=%.6f\n", two, back)
}
```

### Java 21+

```java
import java.math.BigInteger;
import sbp.Sbp;

public class Quickstart {
    public static void main(String[] args) {
        var f8 = new Sbp.Format(Sbp.Preset.SBP8, Sbp.Base.E);
        var a = BigInteger.valueOf(0xC3);
        var b = BigInteger.valueOf(0xC5);
        var mul = f8.unitMul(a, b);
        var off = f8.logOffsetAdd(a, b);

        var f32 = new Sbp.Format(Sbp.Preset.SBP32, Sbp.Base.E);
        var two = Sbp.doubleToSbp(f32, 2.0, f32.base.lnBase());
        double back = Sbp.sbpToDouble(f32, two, f32.base.lnBase());

        System.out.printf("mul=0x%X sf=%s%n", mul.word(), mul.scaleFactor());
        System.out.printf("off=0x%X sf=%s rebased=%b%n", off.word(), off.scaleFactor(), off.rebased());
        System.out.printf("two=0x%X back=%.6f%n", two, back);
    }
}
```

```bash
javac -d /tmp/sbp_java -Xlint:all -Werror sdk/java/sbp/Sbp.java Quickstart.java && java -cp /tmp/sbp_java Quickstart
```

### JavaScript (ES Module)

```js
import * as sbp from "./sdk/js/sbp.js";

const f8 = sbp.makeFormat("SBP8", sbp.BASES.E);
const mul = sbp.unitMul(f8, 0xC3n, 0xC5n);
const off = sbp.logOffsetAdd(f8, 0xC3n, 0xC5n);

const f32 = sbp.makeFormat("SBP32", sbp.BASES.E);
const two = sbp.doubleToSbp(f32, 2.0);
const back = sbp.sbpToDouble(f32, two);

console.log(`mul=0x${mul.word.toString(16).toUpperCase()} sf=${mul.scaleFactor}`);
console.log(`off=0x${off.word.toString(16).toUpperCase()} sf=${off.scaleFactor} rebased=${off.rebased}`);
console.log(`two=0x${two.toString(16).toUpperCase()} back=${back.toFixed(6)}`);
```

### WebAssembly (`wasm32`, 4/8/16/32-bit Pure Integer)

```js
import { loadSbpWasm, PRESETS, P06_SCALES, CSD_LADDERS } from "./sdk/wasm/sbp_wasm.js";

const wasm = await loadSbpWasm(); // 0 host imports, 0 IEEE floats, 0 i128
const mul = wasm.unitMul(PRESETS.SBP8, 0xC3, 0xC5);
const off = wasm.logOffsetAdd(PRESETS.SBP8, 0xC3, 0xC5);
const rebased = wasm.csdRebaseWord(PRESETS.SBP32, 0xC0000000, CSD_LADDERS.E2PHI, 0xC0000100);
console.log({ mul, off, rebased, scales: wasm.p06ScaleCount(), ladders: wasm.csdLadderCount() });
```

### WebGPU (`WGSL`, 4/8/16/32-bit Pure `u32`/`i32`)

```js
import { createSbpGpu, PRESETS } from "./sdk/wgsl/sbp_webgpu.js";

const gpu = await createSbpGpu("./sdk/wgsl/sbp.wgsl");
const res = await gpu.unitMul(PRESETS.SBP8, new Uint32Array([0xC3, 0xFA]), new Uint32Array([0xC5, 0xFA]));
console.log(res.words, res.scaleFactors);
gpu.destroy();
```

---

## Running All Test Suites

From the repository root:

```bash
# C11 (Rocq vectors + unit tests + Berkeley boundaries + exhaustive small-float suite)
gcc -std=c11 -O2 -Wall -Wextra -Werror sdk/c/sbp.c sdk/c/sbp_ieee.c sdk/c/sbp_layers23.c sdk/c/test_sbp.c -o /tmp/test_sbp -lm && /tmp/test_sbp
gcc -std=c11 -O2 -Wall -Wextra -Werror sdk/c/sbp.c sdk/c/sbp_ieee.c sdk/c/sbp_layers23.c sdk/c/test_berkeley.c -o /tmp/test_berkeley -lm && /tmp/test_berkeley
gcc -std=c11 -O2 -Wall -Wextra -Werror sdk/c/sbp.c sdk/c/sbp_ieee.c sdk/c/sbp_layers23.c sdk/c/test_ieee_small.c -o /tmp/test_ieee_small -lm && /tmp/test_ieee_small

# C++17 wrapper (sbp::Word, sbp::Polar, cross-format alignment, gray)
gcc -std=c11 -O2 -c sdk/c/sbp.c -o /tmp/sbp.o && gcc -std=c11 -O2 -c sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o && gcc -std=c11 -O2 -c sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o && g++ -std=c++17 -O2 -Wall -Wextra -Werror -Isdk/c /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o sdk/c/test_sbp.cpp -o /tmp/test_sbp_cpp -lm && /tmp/test_sbp_cpp

# Rust (unit tests + Rocq vectors + Berkeley + small-float + width-tier equivalence)
cargo test --manifest-path sdk/rust/Cargo.toml --target-dir /tmp/sbp_rust_target

# Go 1.22+ (Rocq vectors + unit tests + Berkeley + exhaustive small-float + width-tier equivalence)
cd sdk/go && go vet ./... && go test -v ./... && cd ../..

# Java 21+ (Rocq vectors + unit tests + 2,240 Berkeley checks)
javac -d /tmp/sbp_java -Xlint:all -Werror sdk/java/sbp/Sbp.java sdk/java/TestSbp.java && java -cp /tmp/sbp_java TestSbp

# JavaScript (Rocq vectors + unit tests + Berkeley accuracy + SBP-native dynamic range/BigInt + BF16/F16 comparator)
node sdk/js/test_sbp.mjs
node sdk/test_berkeley.mjs
node sdk/test_dynamic_range.mjs
node sdk/test_sbp_vs_bf16_f16.mjs

# WebAssembly (wasm32, 4/8/16/32-bit pure integer) & WebGPU WGSL (static + parity vs WASM)
node sdk/wasm/test_wasm.mjs
node sdk/wgsl/test_wgsl.mjs

# Reproducible benchmark vs Stillwater Universal (Docker extension image)
./run.sh                           # auto-build (if needed) + test + scalar + simd
./run.sh --live simd               # hot-recompile from local sdk/c without rebuilding
docker build -t sbp-universal-bench -f sdk/bench/Dockerfile .
docker run --rm sbp-universal-bench              # test + scalar + simd
docker run --rm -v "$PWD/sdk/c:/work/sdk/c:ro" sbp-universal-bench simd
```

---

## License

All files in `sdk/` are licensed under the [PolyForm Noncommercial License 1.0.0, modified: no patent license](LICENSE.md).

> Required Notice: Copyright (c) 2026 kgrama. No patent license is granted.
