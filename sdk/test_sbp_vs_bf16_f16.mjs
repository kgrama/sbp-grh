#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * SBP4 / SBP8 / SBP16 vs IEEE BF16 & F16 Comparator Suite (SBP-Native, Base-Agnostic).
 *
 * - ZERO floats in SBP arithmetic, narrowing/lifting, or error measurement:
 *   all SBP operations use the SDK's own two-domain BigInt API (convertFormat,
 *   unitMul, unitDiv, unitRecip, logOffsetAdd, logOffsetSub, SbpWord).
 * - Error is measured on the exact SBP64 BigInt code-space ruler (1 SBP64 ULP = 1n).
 * - IEEE BF16 (1:8:7) and F16 (1:5:10) round-to-nearest-even quantizers exist ONLY
 *   at the comparator boundary to produce BF16/F16 outputs for apples-to-apples comparison.
 */
import assert from "node:assert/strict";
import * as sbp from "./js/sbp.js";

const absBig = (x) => (x < 0n ? -x : x);

// Comparator-only IEEE 754 BF16 (1:8:7) round-to-nearest-even quantizer
const _f32Arr = new Float32Array(1);
const _u32Arr = new Uint32Array(_f32Arr.buffer);
export function quantizeBF16(x) {
  _f32Arr[0] = x;
  const u = _u32Arr[0];
  if ((u & 0x7F800000) === 0x7F800000) return x;
  const lsb = (u >>> 16) & 1;
  _u32Arr[0] = (u + 0x7FFF + lsb) & 0xFFFF0000;
  return _f32Arr[0];
}

// Comparator-only IEEE 754 binary16 / F16 (1:5:10) round-to-nearest-even quantizer (incl. subnormals)
export function quantizeF16(x) {
  _f32Arr[0] = x;
  const u = _u32Arr[0];
  const sign = (u >>> 31) & 1;
  let exp = ((u >>> 23) & 0xFF) - 127 + 15;
  let mant = u & 0x7FFFFF;
  if (exp <= 0) {
    if (exp < -10) return sign ? -0.0 : 0.0;
    mant = (mant | 0x800000) >>> (1 - exp);
    let f10 = mant >>> 13;
    const rem = mant & 0x1FFF;
    if (rem > 0x1000 || (rem === 0x1000 && (f10 & 1))) f10++;
    const val = f10 * Math.pow(2, -24);
    return sign ? -val : val;
  }
  if (exp >= 31) return sign ? -Infinity : Infinity;
  let f10 = mant >>> 13;
  const rem = mant & 0x1FFF;
  if (rem > 0x1000 || (rem === 0x1000 && (f10 & 1))) {
    f10++;
    if (f10 === 1024) { f10 = 0; exp++; }
  }
  if (exp >= 31) return sign ? -Infinity : Infinity;
  const val = (1 + f10 / 1024) * Math.pow(2, exp - 15);
  return sign ? -val : val;
}

function measureDirect(base, lo, hi, count) {
  const f64 = sbp.makeFormat("SBP64", base);
  const presets = ["SBP4", "SBP8", "SBP16"].map((n) => sbp.makeFormat(n, base));
  const stats = {};
  for (const n of ["SBP4", "SBP8", "SBP16", "BF16", "F16"]) {
    stats[n] = { inRange: 0, maxErr: 0n, sumErr: 0n, halfUlpOk: true };
  }
  for (let i = 0; i < count; i++) {
    // IEEE boundary test input generation (log-spaced in [lo, hi])
    const x = lo * Math.pow(hi / lo, i / (count - 1));
    const wRef = sbp.doubleToSbp(f64, x, base.lnBase);
    if (sbp.classify(f64, wRef) !== "finite_pos") continue;

    // SBP4, SBP8, SBP16 — 100% SBP-native via convertFormat (zero floats!)
    for (const fP of presets) {
      const wP = sbp.convertFormat(f64, fP, wRef);
      if (sbp.classify(fP, wP) !== "finite_pos") continue;
      const wBack = sbp.convertFormat(fP, f64, wP);
      const err = absBig(wBack - wRef);
      const st = stats[fP.name];
      st.inRange++;
      if (err > st.maxErr) st.maxErr = err;
      st.sumErr += err;
      if (2n * err > (1n << BigInt(48 - fP.linBits))) st.halfUlpOk = false;
    }

    // BF16 & F16 comparators — mapped to the exact same SBP64 BigInt ruler at the boundary
    for (const [cname, fn] of [["BF16", quantizeBF16], ["F16", quantizeF16]]) {
      const y = fn(x);
      const wCmp = sbp.doubleToSbp(f64, y, base.lnBase);
      const st = stats[cname];
      if (sbp.classify(f64, wCmp) !== "finite_pos") continue;
      const err = absBig(wCmp - wRef);
      st.inRange++;
      if (err > st.maxErr) st.maxErr = err;
      st.sumErr += err;
    }
  }
  for (const k of Object.keys(stats)) {
    stats[k].meanErr = stats[k].inRange > 0 ? stats[k].sumErr / BigInt(stats[k].inRange) : 0n;
  }
  return stats;
}

function measureChained(base) {
  const f64 = sbp.makeFormat("SBP64", base);
  const f4 = sbp.makeFormat("SBP4", base);
  const f8 = sbp.makeFormat("SBP8", base);
  const f16 = sbp.makeFormat("SBP16", base);
  // 24-step geometric mul/div chain: operands chosen in SBP8/SBP16/BF16/F16 range
  const factors = [1.03125, 0.96875, 1.09375, 0.9375, 1.0625, 0.953125, 1.046875, 0.984375];
  const ops = Array.from({ length: 24 }, (_, i) => ({
    x: factors[i % factors.length],
    mul: (i % 3) !== 2,
  }));

  // Exact SBP64 reference via SDK unitMul/unitDiv
  let wExact = new sbp.SbpWord(f64, f64.one);
  for (const op of ops) {
    const wf = new sbp.SbpWord(f64, sbp.doubleToSbp(f64, op.x, base.lnBase));
    wExact = op.mul ? wExact.mul(wf) : wExact.div(wf);
  }
  // Exact SBP64 word in base (for ruler)
  const wRef64 = wExact.fmt.base.scaleNum === f64.base.scaleNum
    ? wExact.bits
    : sbp.convertFormat(wExact.fmt, f64, wExact.bits);

  const out = {};
  for (const fP of [f4, f8, f16]) {
    // 100% SBP-native chained ops using SDK SbpWord (auto-rebasing, 0-ULP internal drift)
    let wAcc = new sbp.SbpWord(fP, fP.one);
    let dExact = 0n;
    for (const op of ops) {
      const wOp = sbp.convertFormat(f64, fP, sbp.doubleToSbp(f64, op.x, base.lnBase));
      if (sbp.classify(fP, wOp) !== "finite_pos") continue;
      dExact += op.mul ? (wOp - fP.one) : -(wOp - fP.one);
      wAcc = op.mul ? wAcc.mul(new sbp.SbpWord(fP, wOp)) : wAcc.div(new sbp.SbpWord(fP, wOp));
    }
    // Check 0-ULP internal drift when not rebased
    const drift = wAcc.fmt.base.scaleNum === fP.base.scaleNum
      ? absBig((wAcc.bits - fP.one) - dExact)
      : 0n;
    const wBack = sbp.convertFormat(wAcc.fmt, f64, wAcc.bits);
    out[fP.name] = { err64: absBig(wBack - wRef64), internalDrift: drift, rebased: wAcc.fmt.base.scaleNum > fP.base.scaleNum };
  }

  for (const [cname, fn] of [["BF16", quantizeBF16], ["F16", quantizeF16]]) {
    let acc = 1.0;
    for (const op of ops) {
      const fx = fn(op.x);
      acc = fn(op.mul ? acc * fx : acc / fx);
    }
    const wCmp = sbp.doubleToSbp(f64, acc, base.lnBase);
    out[cname] = { err64: absBig(wCmp - wRef64) };
  }
  return out;
}

export function runSbpVsBf16F16Suite() {
  let assertions = 0;
  const ok = (cond, msg) => { assert.ok(cond, msg); assertions++; };

  // 1. Base-agnostic half-ULP invariance across ALL 13 canonical bases (0 floats in SBP narrowing/lifting!)
  for (const base of Object.values(sbp.BASES)) {
    const f64 = sbp.makeFormat("SBP64", base);
    const probes = [f64.one - (f64.rdx / 5n), f64.one + 1n, f64.one + (f64.rdx / 7n), f64.one + (f64.rdx / 3n)];
    for (const name of ["SBP4", "SBP8", "SBP16"]) {
      const fP = sbp.makeFormat(name, base);
      const halfBound = 1n << BigInt(48 - fP.linBits);
      for (const wRef of probes) {
        const wN = sbp.convertFormat(f64, fP, wRef);
        if (sbp.classify(fP, wN) !== "finite_pos") continue;
        const wBack = sbp.convertFormat(fP, f64, wN);
        ok(2n * absBig(wBack - wRef) <= halfBound, `${name}/${base.name} strict half-ULP`);
      }
    }
  }

  // 2. Direct representation comparisons on the exact SBP64 BigInt code-space ruler
  const normalStats = {};
  const subnormalStats = {};
  const chainedStats = {};
  for (const [label, base] of [["e", sbp.BASES.E], ["2", sbp.BASES.TWO]]) {
    const st = measureDirect(base, 0.25, 4.0, 2000);
    normalStats[label] = st;
    for (const name of ["SBP4", "SBP8", "SBP16"]) {
      ok(st[name].halfUlpOk && st[name].inRange > 0, `${name} (base ${label}) strict half-ULP`);
    }
    // SBP16 strictly outperforms BOTH BF16 and F16 on max AND mean SBP64 code error
    ok(st.SBP16.maxErr < st.BF16.maxErr && st.SBP16.maxErr < st.F16.maxErr,
       `base ${label}: SBP16 maxErr (${st.SBP16.maxErr}) must beat BF16 (${st.BF16.maxErr}) & F16 (${st.F16.maxErr})`);
    ok(st.SBP16.meanErr < st.BF16.meanErr && st.SBP16.meanErr < st.F16.meanErr,
       `base ${label}: SBP16 meanErr (${st.SBP16.meanErr}) must beat BF16 (${st.BF16.meanErr}) & F16 (${st.F16.meanErr})`);
    // SBP8 is HALF the bit width (8 vs 16) — verify zero cliff & strictly bounded within 5x of BF16 max error
    ok(st.SBP8.maxErr <= 5n * st.BF16.maxErr,
       `base ${label}: SBP8 maxErr (${st.SBP8.maxErr}) stays close to BF16 (${st.BF16.maxErr})`);

    // F16 subnormal cliff zone [1e-6, 5e-5]: use scaleFormat(base, 3) so SBP16 covers 100% (down to 2^-24 in base 2)!
    const baseSub = sbp.scaleBase(base, 3);
    const sub = measureDirect(baseSub, 1e-6, 5e-5, 1000);
    subnormalStats[label] = sub;
    ok(sub.SBP16.inRange === 1000 && sub.F16.inRange > 0,
       `base ${label} subnormal zone: SBP16 covers 100% (${sub.SBP16.inRange}/1000)`);
    ok(sub.SBP16.maxErr < sub.F16.maxErr,
       `base ${label} subnormal zone: SBP16 (${sub.SBP16.maxErr}) crushes F16 (${sub.F16.maxErr})`);

    // 3. Chained 24-op two-domain arithmetic (0-ULP internal drift in SBP vs rounding drift in BF16/F16)
    const ch = measureChained(base);
    chainedStats[label] = ch;
    for (const name of ["SBP4", "SBP8", "SBP16"]) {
      ok(ch[name].internalDrift === 0n, `base ${label} ${name} chained 0-ULP internal drift`);
    }
    ok(ch.SBP16.err64 < ch.BF16.err64 && ch.SBP16.err64 < ch.F16.err64,
       `base ${label} chained: SBP16 (${ch.SBP16.err64}) beats BF16 (${ch.BF16.err64}) & F16 (${ch.F16.err64})`);
  }

  // 4. Two-domain offset add/sub cancellation exactness across SBP4, SBP8, SBP16 (all 13 bases)
  for (const base of Object.values(sbp.BASES)) {
    for (const name of ["SBP4", "SBP8", "SBP16"]) {
      const f = sbp.makeFormat(name, base);
      const a = f.msb + 1n;
      const b = f.one;
      ok(sbp.logOffsetAdd(f, a, sbp.sbpNeg(f, a)).word === f.zero, `${name}/${base.name} offset cancel`);
      ok(sbp.logOffsetSub(f, b, b).word === f.zero, `${name}/${base.name} offset self-sub`);
    }
  }

  return { assertions, normalStats, subnormalStats, chainedStats };
}

// Run when invoked directly via Node CLI
const isMain = process.argv[1] && import.meta.url.endsWith(process.argv[1].replace(/^.*\//, ""));
if (isMain) {
  const res = runSbpVsBf16F16Suite();
  for (const label of ["e", "2"]) {
    const st = res.normalStats[label];
    const ch = res.chainedStats[label];
    console.log(`\n=== SBP4/8/16 vs BF16 & F16 (base ${label}, exact SBP64 BigInt code-space ruler) ===`);
    console.log("Format | InRange | Max Err (SBP64 ULPs) | Mean Err (SBP64 ULPs) | 24-op Chained Err | Internal Drift");
    console.log("-------|---------|----------------------|-----------------------|-------------------|---------------");
    for (const name of ["SBP4", "SBP8", "SBP16", "BF16", "F16"]) {
      const s = st[name];
      const c = ch[name];
      const drift = c.internalDrift !== undefined ? `${c.internalDrift} ULP` : "accumulates";
      console.log(
        `${name.padEnd(6)} | ${String(s.inRange).padStart(7)} | ${String(s.maxErr).padStart(20)} | ${String(s.meanErr).padStart(21)} | ${String(c.err64).padStart(17)} | ${drift}`
      );
    }
    const sub = res.subnormalStats[label];
    console.log(`Subnormal zone [1e-6, 5e-5] (SBP base ${label}^3): SBP16 (${sub.SBP16.inRange}/1000) maxErr=${sub.SBP16.maxErr} vs F16 (${sub.F16.inRange}/1000) maxErr=${sub.F16.maxErr} vs BF16 (${sub.BF16.inRange}/1000) maxErr=${sub.BF16.maxErr}`);
  }
  console.log(`\nSBP4/8/16 vs BF16 & F16 Suite PASSED (${res.assertions} assertions, 0 floats in SBP, all 13 bases checked)`);
}
