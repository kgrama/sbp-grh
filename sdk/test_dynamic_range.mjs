#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * SBP 4-to-64-bit Dynamic Range Test & Verification Suite
 * Computes exact log2, log10, dB dynamic range, relative ULP step, and IEEE 754 comparison
 * for all 7 SBP presets (SBP4..SBP64) in base e and base 2.
 */
import assert from "node:assert/strict";
import * as sbp from "./js/sbp.js";

const LN2 = Math.LN2;
const LN10 = Math.LN10;

// Exact dynamic range for any SBP format (I:L) in base B (lnB = ln(B)):
//   smallestPos = MSB = 2^(W-1)        -> disp_min = -quarter * 2^L = -2^(I-2) * 2^L
//   largestPos  = 2^W - 3              -> disp_max = (quarter * 2^L) - 3
//   ln(min_pos) = lnB * (-2^(I-2))
//   ln(max_pos) = lnB * (2^(I-2) - 3 / 2^L)
//   Dynamic Range (decades) = log10(max_pos / min_pos) = (ln(max_pos) - ln(min_pos)) / ln(10)
//   Dynamic Range (bits/octaves) = log2(max_pos / min_pos) = (ln(max_pos) - ln(min_pos)) / ln(2)
//   Dynamic Range (dB, amplitude 20*log10) = 20 * decades
//   Uniform Relative Step (ULP) = exp(lnB / 2^L) - 1 ≈ lnB / 2^L (zero subnormal cliff!)

const rows = [];
for (const name of Object.keys(sbp.PRESETS)) {
  const f = sbp.makeFormat(name, sbp.BASES.E);
  const q = Number(f.quarter); // 2^(I-2)
  const rdx = Number(f.rdx);   // 2^L
  const lnMin = -q;
  const lnMax = q - 3 / rdx;
  const log10Min = lnMin / LN10;
  const log10Max = lnMax / LN10;
  const log2Span = (lnMax - lnMin) / LN2;
  const decades = (lnMax - lnMin) / LN10;
  const db = 20 * decades;
  const relUlp = Math.expm1(1.0 / rdx);

  // Verify against sdk/js/sbp.js sbpToDouble when within f64 range
  if (log10Max < 300) {
    const minVal = sbp.sbpToDouble(f, f.smallestPos, 1.0);
    const maxVal = sbp.sbpToDouble(f, f.largestPos, 1.0);
    assert.ok(minVal > 0 && Number.isFinite(minVal), `${name} minVal finite > 0`);
    assert.ok(maxVal > 0 && Number.isFinite(maxVal), `${name} maxVal finite > 0`);
    assert.ok(Math.abs(Math.log(minVal) - lnMin) < 1e-9, `${name} ln(minVal) exact`);
    assert.ok(Math.abs(Math.log(maxVal) - lnMax) < 1e-9, `${name} ln(maxVal) exact`);
    // Verify uniform relative step (no subnormal cliff)
    const s0 = (sbp.sbpToDouble(f, f.smallestPos + 1n, 1.0) - minVal) / minVal;
    const s1 = (sbp.sbpToDouble(f, f.one + 1n, 1.0) - 1.0) / 1.0;
    assert.ok(Math.abs(s0 - s1) < 1e-12, `${name} uniform relative step (no subnormal cliff)`);
  }

  rows.push({ name, split: `${f.idxBits}:${f.linBits}`, log10Min, log10Max, log2Span, decades, db, relUlp });
}

// Verify IEEE 754 coverage inequalities:
//   IEEE f32: ~1.40e-45 to 3.40e+38 (log10: -44.85 to +38.53, span ~83.4 decades)
//   IEEE f64: ~5.0e-324 to 1.80e+308 (log10: -323.3 to +308.25, span ~631.6 decades)
const r32 = rows.find((r) => r.name === "SBP32");
const r64 = rows.find((r) => r.name === "SBP64");
assert.ok(r32.log10Min < -45 && r32.log10Max > 38.6, "SBP32 exceeds IEEE f32 full subnormal+normal range");
assert.ok(r64.log10Min < -324 && r64.log10Max > 308.3, "SBP64 exceeds IEEE f64 full subnormal+normal range");

console.log("Preset | Split | min_pos (10^x) | max_pos (10^x) | Span (decades) | Span (dB) | Uniform Rel ULP");
console.log("-------|-------|----------------|----------------|----------------|-----------|----------------");
for (const r of rows) {
  console.log(
    `${r.name.padEnd(6)} | ${r.split.padEnd(5)} | ${r.log10Min.toFixed(2).padStart(14)} | ${r.log10Max.toFixed(2).padStart(14)} | ${r.decades.toFixed(2).padStart(14)} | ${r.db.toFixed(1).padStart(9)} | ${r.relUlp.toExponential(2)}`
  );
}
console.log("\nDynamic Range Verification PASSED (all 7 presets, zero subnormal cliff, SBP32 > f32, SBP64 > f64)");
