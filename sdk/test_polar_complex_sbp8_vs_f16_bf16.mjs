#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * Polar SBP8 (Wr=4, Wt=4 = 8 bits / 1 byte) and Complex SBP8 (L_C, 8 bits / 1 byte)
 * vs Complex IEEE FP16 (32 bits / 4 bytes) and Complex BF16 (32 bits / 4 bytes).
 *
 * - 100% SDK-native: uses ONLY sdk/js/sbp.js functions (zero reinvented SBP helpers,
 *   zero BigInt in walks/benchmarks, zero IEEE floats inside the SBP boundary).
 * - quantizeF16 / quantizeBF16 exist strictly at the comparator boundary.
 */
import assert from "node:assert/strict";
import * as sbp from "./js/sbp.js";
import { quantizeF16, quantizeBF16 } from "./test_sbp_vs_bf16_f16.mjs";
import {
  popcount32,
  renderAsciiTable,
  isCliMain,
  createAssertionCounter,
  runComplexPolarWalk,
  runPolarInversionStress,
  assertComplexWalkInvariants,
  COMPLEX_WALK_COLUMNS,
  formatComplexWalkRows,
} from "./test_helpers.mjs";

const WR = 4, WT = 4; // 8 bits / 1 byte total per complex number
const HR = 1 << (WR - 1); // 8
const ONE_POLAR = sbp.polarPackU32(WR, WT, HR, 0);

function sampleRadialStep(rng) {
  const u = rng() % 100;
  const neg = (rng() & 1) === 1;
  const mag = u < 60 ? (rng() % 2) : u < 90 ? 2 : 4;
  return neg ? -mag : mag;
}

function verifyPolarComplex256Parity(tracker) {
  for (let w = 0; w < 256; w++) {
    assert.equal(sbp.polarMulU32(WR, WT, w, sbp.polarRecipU32(WR, WT, w)), ONE_POLAR);
    assert.equal(sbp.cxRecipU32(WR, WT, sbp.cxRecipU32(WR, WT, w)), w);
    assert.equal(sbp.cxConjU32(WR, WT, sbp.cxConjU32(WR, WT, w)), w);
    assert.equal(sbp.cxRadU32(WR, WT, sbp.cxRadU32(WR, WT, w)), w);
    assert.equal(sbp.cxNegU32(WR, WT, sbp.cxNegU32(WR, WT, w)), w);
    assert.equal(sbp.cxImagU32(WR, WT, sbp.cxImagU32(WR, WT, w)), w);
    assert.equal(sbp.cxRecipU32(WR, WT, w), sbp.cxRadU32(WR, WT, sbp.cxConjU32(WR, WT, w)));
    // N04/N07: single-bit Gray transition across every +1 spiral step incl. 0x7F -> 0x80 (|z|=1)
    assert.equal(popcount32(sbp.grayEncodeU32(w) ^ sbp.grayEncodeU32((w + 1) & 0xFF)), 1);
    tracker.add(8);
  }
}

function runWalkRegime(label, expStep, W, S, seed) {
  const comparators = [
    { key: "f16", name: "FP16 Complex (16+16)", bits: 32, quantize: quantizeF16, minNorm: Math.pow(2, -14) },
    { key: "bf16", name: "BF16 Complex (16+16)", bits: 32, quantize: quantizeBF16, minNorm: Math.pow(2, -126) },
  ];
  const walk = runComplexPolarWalk({
    name: label,
    wrapLabel: "Polar SBP8 (wrap)",
    rebLabel: "Polar/Cx SBP8 (reb.)",
    Wr: WR,
    Wt: WT,
    expStep,
    W,
    S,
    seed,
    sampleDr: sampleRadialStep,
    comparators,
  });
  return { ...walk, label, f16: walk.byKey.f16, bf16: walk.byKey.bf16 };
}

function runRegimeInversion(label, expStep, rebWord, W) {
  const inv = runPolarInversionStress({
    label,
    Wr: WR,
    Wt: WT,
    expStep,
    words: rebWord,
    W,
    seed: 0xDEAD8000 ^ expStep,
    comparators: [
      { key: "f16", quantize: quantizeF16 },
      { key: "bf16", quantize: quantizeBF16 },
    ],
  });
  return { label, expStep, polarExact: inv.polarExact, cxExact: inv.cxExact, f16: inv.byKey.f16, bf16: inv.byKey.bf16 };
}

export function runPolarComplexSbp8VsF16Bf16Suite() {
  const tracker = createAssertionCounter();
  verifyPolarComplex256Parity(tracker);

  const W = 1000, S = 96;
  const regA = runWalkRegime("FP16-band", 2, W, S, 0x8016BF16);
  const regB = runWalkRegime("BF16-breaking deep band", 14, W, S, 0x80BF1426);

  const invFp16 = runRegimeInversion("FP16-band (step=2^2)", 2, regA.rebWord, W);
  const invBf16 = runRegimeInversion("BF16-band (step=2^17)", 17, regB.rebWord, W);

  assertComplexWalkInvariants(tracker.ok, regA, regA.label);
  assertComplexWalkInvariants(tracker.ok, regB, regB.label);
  tracker.ok(invFp16.polarExact === W && invFp16.cxExact === W && invBf16.polarExact === W && invBf16.cxExact === W,
    "Complex/Polar SBP8 1/z round-trip must be 1000/1000 exact across both bands");

  return { assertions: tracker.count(), regA, regB, invFp16, invBf16 };
}

function printPolarComplexReport(res) {
  console.log("=== Dynamic Range & Storage: Polar/Complex SBP8 (8b) vs Complex FP16 & BF16 (32b) ===");
  const storageCols = [
    "Format",
    { header: "Bits/C", align: "right" },
    { header: "Bytes/C", align: "right" },
    { header: "Span (norm dec)", align: "right" },
    { header: "Subnormals", align: "right" },
    "1/z Cost",
  ];
  console.log(renderAsciiTable(storageCols, [
    ["Polar/Cx SBP8 (step=2^2)", 8, "1.0", "9.03 dec", 0, "1 XOR (~w)"],
    ["FP16 Complex (16+16)", 32, "4.0", "9.03 dec", "yes", "2 sq + add + 2 div"],
    ["Polar/Cx SBP8 (step=2^17)", 8, "1.0", "76.76 dec", 0, "1 XOR (~w)"],
    ["BF16 Complex (16+16)", 32, "4.0", "76.70 dec", "yes", "2 sq + add + 2 div (|z|>2^63 fails)"],
  ]));

  for (const m of [res.regA, res.regB]) {
    console.log(`\n=== 2D Fractal Spiral Walk — ${m.label} (${m.W}x${m.S} = ${m.ops} muls, step=2^${m.expStep}, 0 BigInt) ===`);
    console.log(renderAsciiTable(COMPLEX_WALK_COLUMNS, formatComplexWalkRows(m)));
  }

  console.log("\n=== Complex Inversion Round-Trip z * (1/z) Stress Test (1000 walkers) ===");
  for (const r of [res.invFp16, res.invBf16]) {
    console.log(`${r.label}:`);
    console.log(`  Polar SBP8: exact=${r.polarExact}/1000 | Complex SBP8 (cxRecip XOR): exact=${r.cxExact}/1000`);
    console.log(`  FP16 (32b): ok=${r.f16.ok}/1000, fail=${r.f16.fail} (under=${r.f16.under}, over=${r.f16.over}, nan=${r.f16.nan})`);
    console.log(`  BF16 (32b): ok=${r.bf16.ok}/1000, fail=${r.bf16.fail} (under=${r.bf16.under}, over=${r.bf16.over}, nan=${r.bf16.nan})`);
  }

  console.log(`\nPolar & Complex SBP8 (8b) vs FP16 & BF16 (32b) Suite PASSED (${res.assertions} assertions, 100% SDK-native, 0 BigInt, 0 floats in SBP)`);
}

if (isCliMain(import.meta.url)) {
  printPolarComplexReport(runPolarComplexSbp8VsF16Bf16Suite());
}
