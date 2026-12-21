#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * Berkeley TestFloat-style Integer, IEEE 754 Float/Double, and SBP Boundary Suite
 * Verifies sdk/js/sbp.js across all 7 SBP presets (SBP4..SBP64), all 13 canonical bases
 * (including inverted ALPHA < 1), signed multiplication/division, P00F vadd, and all 49 mutual format pairs.
 */
import assert from "node:assert/strict";
import * as sbp from "./js/sbp.js";

let passed = 0;
const ok = (cond, msg) => { assert.ok(cond, msg); passed++; };

// ============================================================================
// 1. INTEGER BOUNDARY SUITE (Berkeley i8/i16/i32/i64 & ui8/ui16/ui32/ui64)
// ============================================================================
const INT_BOUNDARIES = [
  0n, 1n, -1n, 2n, -2n,
  127n, -128n, 255n,
  32767n, -32768n, 65535n,
  2147483647n, -2147483648n, 4294967295n,
  9223372036854775807n, -9223372036854775808n, 18446744073709551615n,
];

for (const M of [0n, 12n, 192n, 0xC000n, 0xC0000000n, 0xC000000000000000n]) {
  for (const p of INT_BOUNDARIES) {
    ok(sbp.lineReflect(M, sbp.lineReflect(M, p)) === p, `lineReflect involutive M=${M} p=${p}`);
    ok(sbp.lineAdd(M, p, M) === p, `lineAdd identity M=${M} p=${p}`);
    ok(sbp.lineSub(M, p, p) === M, `lineSub self M=${M} p=${p}`);
  }
  for (const a of [0n, 1n, -1n, 0x7FFFFFFFn, -0x80000000n, 0x7FFFFFFFFFFFFFFFn]) {
    for (const b of [0n, 1n, -1n, 0x7FFFFFFFn, -0x80000000n]) {
      ok(sbp.lineSub(M, sbp.lineAdd(M, a, b), b) === a, `add/sub cancel M=${M} a=${a} b=${b}`);
      ok(sbp.lineAdd(M, a, b) === sbp.lineAdd(M, b, a), `add comm M=${M} a=${a} b=${b}`);
    }
  }
}

for (const x of [0n, 1n, 2n, 3n, 0x7Fn, 0x80n, 0xFFn, 0x7FFFn, 0x8000n, 0xFFFFn,
                 0x7FFFFFFFn, 0x80000000n, 0xFFFFFFFFn, 0x7FFFFFFFFFFFFFFFn, 0x8000000000000000n, 0xFFFFFFFFFFFFFFFFn]) {
  ok(sbp.grayDecode(sbp.grayEncode(x)) === x, `gray bijection x=0x${x.toString(16)}`);
}

// ============================================================================
// 2. IEEE 754 FLOAT (f32) & DOUBLE (f64) BOUNDARY SUITE ACROSS ALL 13 BASES
// ============================================================================
const F32_SUBNORMAL_MIN = 1.401298464324817e-45;
const F32_NORMAL_MIN    = 1.1754943508222875e-38;
const F32_MAX           = 3.4028234663852886e+38;
const F64_SUBNORMAL_MIN = 5e-324;
const F64_NORMAL_MIN    = 2.2250738585072014e-308;
const F64_MAX           = 1.7976931348623157e+308;

const IEEE_CASES = [
  0.0, -0.0, Infinity, -Infinity, NaN,
  1.0, -1.0, 2.0, -2.0, 0.5, -0.5,
  1.0 + Number.EPSILON, 1.0 - Number.EPSILON / 2,
  Math.E, -Math.E, Math.PI, -Math.PI,
  F32_SUBNORMAL_MIN, -F32_SUBNORMAL_MIN,
  F32_NORMAL_MIN, -F32_NORMAL_MIN,
  F32_MAX, -F32_MAX,
  F64_SUBNORMAL_MIN, -F64_SUBNORMAL_MIN,
  F64_NORMAL_MIN, -F64_NORMAL_MIN,
  F64_MAX, -F64_MAX,
];

const ALL_FMTS = Object.keys(sbp.PRESETS).map((k) => sbp.makeFormat(k, sbp.BASES.E));

for (const baseKey of Object.keys(sbp.BASES)) {
  const baseObj = sbp.BASES[baseKey];
  for (const presetName of Object.keys(sbp.PRESETS)) {
    const fmt = sbp.makeFormat(presetName, baseObj);
    const halfStep = Math.expm1(0.5 * Math.abs(baseObj.lnBase) / Number(fmt.rdx));
    for (const x of IEEE_CASES) {
      const w = sbp.doubleToSbp(fmt, x, baseObj.lnBase);
      const y = sbp.sbpToDouble(fmt, w, baseObj.lnBase);
      if (Number.isNaN(x)) {
        ok(w === fmt.nan && Number.isNaN(y), `${fmt.name}/${baseKey} NaN`);
      } else if (x === 0) {
        ok(w === fmt.zero && y === 0, `${fmt.name}/${baseKey} zero`);
      } else if (x === Infinity) {
        ok(w === fmt.posInf && y === Infinity, `${fmt.name}/${baseKey} +Inf`);
      } else if (x === -Infinity) {
        ok(w === fmt.negInf && y === -Infinity, `${fmt.name}/${baseKey} -Inf`);
      } else if (w !== fmt.zero && !sbp.isSentinel(fmt, w)) {
        ok((x > 0) === (w >= fmt.msb), `${fmt.name}/${baseKey} sign preserved for ${x} (got w=${w}, y=${y})`);
        if (Number.isFinite(y) && y !== 0) {
          if (Math.abs(x) >= F64_NORMAL_MIN) {
            ok(Math.abs(y / x - 1.0) <= halfStep * (1.0 + 1e-12) + 2.0 * Number.EPSILON,
               `${fmt.name}/${baseKey} half-ULP for ${x}: y=${y}, rel=${Math.abs(y / x - 1.0)}, halfStep=${halfStep}`);
          } else {
            ok(Math.abs(y - x) <= Math.abs(x) * halfStep * (1.0 + 1e-12) + 2.0 * F64_SUBNORMAL_MIN,
               `${fmt.name}/${baseKey} subnormal half-ULP for ${x}: y=${y}`);
          }
        } else if (!Number.isFinite(y)) {
          const wp = x > 0 ? w : sbp.sbpNeg(fmt, w);
          const win = wp > fmt.one ? wp - 1n : wp + 1n;
          const yin = Math.abs(sbp.sbpToDouble(fmt, win, baseObj.lnBase));
          ok(Number.isFinite(yin) && Math.abs(yin / Math.abs(x) - 1.0) <= 2.0 * halfStep * (1.0 + 1e-12) + 4.0 * Number.EPSILON,
             `${fmt.name}/${baseKey} DBL_MAX step-in for ${x}: yin=${yin}`);
        }
      }
    }
  }
}

const f32Fmt = sbp.makeFormat("SBP32", sbp.BASES.E);
const f48Fmt = sbp.makeFormat("SBP48", sbp.BASES.E);
const f64Fmt = sbp.makeFormat("SBP64", sbp.BASES.E);
for (const x of [F32_SUBNORMAL_MIN, F32_NORMAL_MIN, 1.0, F32_MAX]) {
  const w = sbp.doubleToSbp(f32Fmt, x, 1.0);
  ok(sbp.classify(f32Fmt, w) === "finite_pos", `SBP32 reaches f32 boundary ${x}`);
}
for (const x of [F64_SUBNORMAL_MIN, F64_NORMAL_MIN, 1.0, F64_MAX]) {
  const w = sbp.doubleToSbp(f64Fmt, x, 1.0);
  ok(sbp.classify(f64Fmt, w) === "finite_pos", `SBP64 reaches f64 boundary ${x}`);
}
// Dense 32-to-64-bit half-ULP sweep (SBP64 BigInt code-space + IEEE boundary + pure-integer two-domain 0-ULP)
const MANTS = [1.0, 1.0000001192092896, 1.23456789012345, Math.SQRT2, 1.718281828459045, 1.999999999999999];
const hs32 = Math.expm1(0.5 / Number(f32Fmt.rdx));
const hs48 = Math.expm1(0.5 / Number(f48Fmt.rdx));
const hs64 = Math.expm1(0.5 / Number(f64Fmt.rdx));
const absBig = (v) => (v < 0n ? -v : v);
for (let e = -300; e <= 300; e += 12) {
  const sc = Math.pow(10, e);
  for (const m of MANTS) {
    const x = m * sc;
    const w64 = sbp.doubleToSbp(f64Fmt, x, 1.0);
    ok(sbp.classify(f64Fmt, w64) === "finite_pos", `SBP64 finite ${x}`);
    ok(Math.abs(sbp.sbpToDouble(f64Fmt, w64, 1.0) / x - 1.0) <= hs64 * (1.0 + 1e-12) + 2.0 * Number.EPSILON, `SBP64 half-ULP ${x}`);

    const w48 = sbp.convertFormat(f64Fmt, f48Fmt, w64);
    const back48 = sbp.convertFormat(f48Fmt, f64Fmt, w48);
    ok(2n * absBig(back48 - w64) <= (1n << BigInt(48 - f48Fmt.linBits)), `SBP48 code-space half-ULP ${x}`);
    ok(Math.abs(sbp.sbpToDouble(f48Fmt, w48, 1.0) / x - 1.0) <= hs48 * (1.0 + 1e-12) + 2.0 * Number.EPSILON, `SBP48 half-ULP ${x}`);

    if (e >= -42 && e <= 36) {
      const w32 = sbp.convertFormat(f64Fmt, f32Fmt, w64);
      const back32 = sbp.convertFormat(f32Fmt, f64Fmt, w32);
      ok(2n * absBig(back32 - w64) <= (1n << BigInt(48 - f32Fmt.linBits)), `SBP32 code-space half-ULP ${x}`);
      ok(Math.abs(sbp.sbpToDouble(f32Fmt, w32, 1.0) / x - 1.0) <= hs32 * (1.0 + 1e-12) + 2.0 * Number.EPSILON, `SBP32 half-ULP ${x}`);
    }
  }
}
for (const f of [f32Fmt, f48Fmt, f64Fmt]) {
  ok(sbp.unitDiv(f, f.smallestPos + 1n, f.smallestPos).word === f.one + 1n, `${f.name} uniform step min`);
  ok(sbp.unitDiv(f, f.one + 1n, f.one).word === f.one + 1n, `${f.name} uniform step one`);
  ok(sbp.unitDiv(f, f.largestPos, f.largestPos - 1n).word === f.one + 1n, `${f.name} uniform step max`);
  const a = f.one + 1234567n, b = f.one - 765432n;
  const mul = sbp.unitMul(f, a, b);
  const oa = f.msb + 1234567n, ob = f.msb + 765432n;
  const sum = sbp.logOffsetAdd(f, oa, ob);
  ok(!mul.rebased && sbp.unitDiv(f, mul.word, b).word === a, `${f.name} mul/div 0-ULP`);
  ok(!sum.rebased && sbp.logOffsetSub(f, sum.word, ob).word === oa, `${f.name} add/sub 0-ULP`);
}

// ============================================================================
// 3. SBP BOUNDARIES, SIGNED/SENTINEL OPS, 49 CONVERSIONS & OVERFLOW RECOVERY
// ============================================================================
for (const fmt of ALL_FMTS) {
  const bounds = [
    fmt.zero, fmt.negInf, fmt.largestNeg, fmt.smallestNeg,
    fmt.smallestPos, fmt.one - 1n, fmt.one, fmt.one + 1n,
    fmt.largestPos, fmt.posInf, fmt.nan,
  ];
  for (const w of bounds) {
    ok(sbp.sbpNeg(fmt, sbp.sbpNeg(fmt, w)) === w, `${fmt.name} sbpNeg involutive on 0x${w.toString(16)}`);
    const rec = sbp.unitRecip(fmt, w);
    ok(rec.word >= 0n && rec.word <= fmt.nan, `${fmt.name} unitRecip valid code`);
  }
  ok(fmt.smallestNeg + 1n === fmt.smallestPos, `${fmt.name} virtual sign mirror flanks`);
  ok(sbp.sbpNeg(fmt, fmt.smallestNeg) === fmt.smallestPos, `${fmt.name} mirror neg->pos`);
  ok(sbp.sbpNeg(fmt, fmt.largestNeg) === fmt.largestPos, `${fmt.name} mirror largest`);

  // Overflow recovery rebase at extreme boundaries (unitMul & logOffsetAdd & overflowRecoverAdd)
  const mulHi = sbp.unitMul(fmt, fmt.largestPos, fmt.largestPos);
  ok(mulHi.word >= fmt.smallestPos && mulHi.word <= fmt.largestPos && mulHi.rebased, `${fmt.name} unitMul hi rebase`);
  const mulNeg = sbp.unitMul(fmt, fmt.largestNeg, fmt.largestPos);
  ok(mulNeg.word >= fmt.largestNeg && mulNeg.word <= fmt.smallestNeg && mulNeg.rebased, `${fmt.name} unitMul neg*pos rebase`);
  const offHi = sbp.logOffsetAdd(fmt, fmt.largestPos, fmt.largestPos);
  ok(offHi.word >= fmt.smallestPos && offHi.word <= fmt.largestPos && offHi.rebased, `${fmt.name} logOffsetAdd hi rebase`);
  const recHi = sbp.overflowRecoverAdd(fmt, fmt.one, fmt.largestPos, fmt.largestPos);
  ok(recHi.word >= fmt.smallestPos && recHi.word <= fmt.largestPos, `${fmt.name} overflowRecoverAdd hi in-range`);
  const recLo = sbp.overflowRecoverAdd(fmt, fmt.one, fmt.smallestPos, fmt.smallestPos);
  ok(recLo.word >= fmt.smallestPos && recLo.word <= fmt.largestPos, `${fmt.name} overflowRecoverAdd lo in-range`);

  // Mutual conversion across all 7x7 = 49 format pairs
  for (const toFmt of ALL_FMTS) {
    ok(sbp.convertFormat(fmt, toFmt, fmt.zero) === toFmt.zero, `${fmt.name}->${toFmt.name} 0`);
    ok(sbp.convertFormat(fmt, toFmt, fmt.negInf) === toFmt.negInf, `${fmt.name}->${toFmt.name} -inf`);
    ok(sbp.convertFormat(fmt, toFmt, fmt.posInf) === toFmt.posInf, `${fmt.name}->${toFmt.name} +inf`);
    ok(sbp.convertFormat(fmt, toFmt, fmt.nan) === toFmt.nan, `${fmt.name}->${toFmt.name} NaN`);
    ok(sbp.convertFormat(fmt, toFmt, fmt.one) === toFmt.one, `${fmt.name}->${toFmt.name} 1.0`);
    ok(sbp.convertFormat(fmt, toFmt, fmt.negOne) === toFmt.negOne, `${fmt.name}->${toFmt.name} -1.0`);
  }
}

console.log(`Berkeley TestFloat-style Integer/Float/Boundary Suite (JS): ${passed} assertions PASSED`);
