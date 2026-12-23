#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * Polar SBP4 (Wr=2, Wt=2 = 4 bits total / 0.5 bytes per complex number) AND
 * Polar SBP8 (Wr=4, Wt=4 = 8 bits total / 1 byte per complex number) vs
 * OCP FP8 E4M3 & E5M2 Complex (16 bits / 2 bytes per complex number).
 *
 * - ZERO BigInt in all walks, inversion tests, and benchmarks.
 * - ZERO IEEE floats inside the SBP boundary.
 * - FP8 E4M3FN and E5M2 quantizers exist strictly at the comparator boundary.
 */
import assert from "node:assert/strict";
import * as sbp from "./js/sbp.js";
import {
  renderAsciiTable,
  isCliMain,
  createAssertionCounter,
  runComplexPolarWalk,
  runPolarInversionStress,
  assertComplexWalkInvariants,
  COMPLEX_WALK_COLUMNS,
  formatComplexWalkRows,
} from "./test_helpers.mjs";

// Comparator-only OCP FP8 E4M3FN (1:4:3, bias 7, minSub=2^-9, minNorm=2^-6, max=448, overflow->NaN)
export function quantizeFP8_E4M3(x) {
  if (Number.isNaN(x) || !Number.isFinite(x)) return NaN;
  if (x === 0) return 0;
  const sign = x < 0 ? -1 : 1;
  const ax = Math.abs(x);
  if (ax > 448) return NaN;
  if (ax < Math.pow(2, -6)) {
    const q = Math.round(ax * Math.pow(2, 9));
    return sign * (q * Math.pow(2, -9));
  }
  const e = Math.floor(Math.log2(ax));
  const scale = Math.pow(2, 3 - e);
  const val = Math.round(ax * scale) / scale;
  return val > 448 ? NaN : sign * val;
}

// Comparator-only OCP/IEEE FP8 E5M2 (1:5:2, bias 15, minSub=2^-16, minNorm=2^-14, max=57344, overflow->Inf)
export function quantizeFP8_E5M2(x) {
  if (Number.isNaN(x) || !Number.isFinite(x)) return x;
  if (x === 0) return 0;
  const sign = x < 0 ? -1 : 1;
  const ax = Math.abs(x);
  if (ax < Math.pow(2, -14)) {
    const q = Math.round(ax * Math.pow(2, 16));
    return sign * (q * Math.pow(2, -16));
  }
  const e = Math.floor(Math.log2(ax));
  if (e > 15) return sign * Infinity;
  const scale = Math.pow(2, 2 - e);
  const val = Math.round(ax * scale) / scale;
  return val > 57344 ? sign * Infinity : sign * val;
}

// Exhaustive parity check for Polar (Wr, Wt) U32 vs BigInt
function verifyPolarParity(Wr, Wt, fullPairs) {
  const nCodes = 1 << (Wr + Wt);
  const hr = 1 << (Wr - 1);
  const onePolar = sbp.polarPackU32(Wr, Wt, hr, 0);
  let checks = 0;

  for (let w = 0; w < nCodes; w++) {
    const Wb = BigInt(w);
    assert.equal(sbp.cxRecipU32(Wr, Wt, w), Number(sbp.cxRecip(Wr, Wt, Wb)));
    assert.equal(sbp.cxConjU32(Wr, Wt, w), Number(sbp.cxConj(Wr, Wt, Wb)));
    assert.equal(sbp.cxRadU32(Wr, Wt, w), Number(sbp.cxRad(Wr, Wt, Wb)));
    assert.equal(sbp.cxNegU32(Wr, Wt, w), Number(sbp.cxNeg(Wr, Wt, Wb)));
    assert.equal(sbp.cxImagU32(Wr, Wt, w), Number(sbp.cxImag(Wr, Wt, Wb)));
    assert.equal(sbp.polarConjU32(Wr, Wt, w), Number(sbp.polarConj(Wr, Wt, Wb)));
    assert.equal(sbp.polarRecipU32(Wr, Wt, w), Number(sbp.polarRecip(Wr, Wt, Wb)));
    assert.equal(sbp.polarNegU32(Wr, Wt, w), Number(sbp.polarNeg(Wr, Wt, Wb)));
    assert.equal(sbp.polarRot90U32(Wr, Wt, w), Number(sbp.polarRot90(Wr, Wt, Wb)));
    assert.equal(sbp.polarMulU32(Wr, Wt, w, sbp.polarRecipU32(Wr, Wt, w)), onePolar);
    assert.equal(sbp.cxRecipU32(Wr, Wt, sbp.cxRecipU32(Wr, Wt, w)), w);
    checks += 11;
  }
  if (fullPairs) {
    for (let a = 0; a < nCodes; a++) {
      for (let b = 0; b < nCodes; b++) {
        assert.equal(sbp.polarMulU32(Wr, Wt, a, b), Number(sbp.polarMul(Wr, Wt, BigInt(a), BigInt(b))));
        assert.equal(sbp.polarDivU32(Wr, Wt, a, b), Number(sbp.polarDiv(Wr, Wt, BigInt(a), BigInt(b))));
        checks += 2;
      }
    }
  } else {
    for (let i = 0; i < nCodes; i++) {
      const a = i;
      const b = (i * 73 + 19) & (nCodes - 1);
      assert.equal(sbp.polarMulU32(Wr, Wt, a, b), Number(sbp.polarMul(Wr, Wt, BigInt(a), BigInt(b))));
      assert.equal(sbp.polarDivU32(Wr, Wt, a, b), Number(sbp.polarDiv(Wr, Wt, BigInt(a), BigInt(b))));
      checks += 2;
    }
  }
  return checks;
}

function samplePolar4Dr(rng) {
  const u = rng() % 100;
  if (u < 40) return 0;
  if (u < 70) return 1;
  if (u < 90) return -1;
  return -2;
}

function samplePolar8Dr(rng) {
  const u = rng() % 100;
  const neg = (rng() & 1) === 1;
  const mag = u < 60 ? (rng() % 2) : u < 90 ? 2 : 4;
  return neg ? -mag : mag;
}

export function runPolarSbp4And8VsFp8Suite() {
  const tracker = createAssertionCounter();
  tracker.add(verifyPolarParity(2, 2, true));
  tracker.add(verifyPolarParity(4, 4, false));

  const W = 1000, S = 96;
  const specs = [
    {
      name: "Polar SBP4", Wr: 2, Wt: 2, sampleDr: samplePolar4Dr,
      fp8Label: "FP8 E4M3", walkExp: 2, recipExp: 5,
      quantize: quantizeFP8_E4M3, minNorm: Math.pow(2, -6), seed: 0x4E435B94,
    },
    {
      name: "Polar SBP4", Wr: 2, Wt: 2, sampleDr: samplePolar4Dr,
      fp8Label: "FP8 E5M2", walkExp: 4, recipExp: 10,
      quantize: quantizeFP8_E5M2, minNorm: Math.pow(2, -14), seed: 0x4E525B94,
    },
    {
      name: "Polar SBP8", Wr: 4, Wt: 4, sampleDr: samplePolar8Dr,
      fp8Label: "FP8 E4M3", walkExp: 1, recipExp: 1,
      quantize: quantizeFP8_E4M3, minNorm: Math.pow(2, -6), seed: 0x8E435B94,
    },
    {
      name: "Polar SBP8", Wr: 4, Wt: 4, sampleDr: samplePolar8Dr,
      fp8Label: "FP8 E5M2", walkExp: 2, recipExp: 2,
      quantize: quantizeFP8_E5M2, minNorm: Math.pow(2, -14), seed: 0x8E525B94,
    },
  ];

  const runs = specs.map((sp) => {
    const walk = runComplexPolarWalk({
      name: sp.name,
      Wr: sp.Wr,
      Wt: sp.Wt,
      expStep: sp.walkExp,
      W,
      S,
      seed: sp.seed,
      sampleDr: sp.sampleDr,
      comparators: [{ key: "fp8", name: `${sp.fp8Label} Complex`, bits: 16, quantize: sp.quantize, minNorm: sp.minNorm }],
    });
    const inv = runPolarInversionStress({
      label: `${sp.name} vs ${sp.fp8Label}`,
      Wr: sp.Wr,
      Wt: sp.Wt,
      expStep: sp.recipExp,
      words: walk.rebWord,
      W,
      seed: 0x1F8F1F8F ^ (sp.Wr << 8),
      comparators: [{ key: "fp8", quantize: sp.quantize }],
    });
    const recip = {
      sbpExact: inv.polarExact,
      cxExact: inv.cxExact,
      fp8Ok: inv.byKey.fp8.ok,
      fp8Fail: inv.byKey.fp8.fail,
      fp8NaN: inv.byKey.fp8.nan,
      fp8Over: inv.byKey.fp8.over,
      fp8Under: inv.byKey.fp8.under,
    };
    const run = { ...walk, fp8Label: sp.fp8Label, fp8: walk.byKey.fp8, recip };
    assertComplexWalkInvariants(tracker.ok, run, `${sp.name} vs ${sp.fp8Label}`);
    tracker.ok(recip.sbpExact === W && recip.cxExact === W,
      `${sp.name} vs ${sp.fp8Label}: 1/z round-trip must be 1000/1000 exact`);
    return run;
  });

  return { assertions: tracker.count(), runs };
}

function printPolarSbp4And8Report(res) {
  console.log("=== Dynamic Range & Storage: Polar SBP4 (2+2=4b), Polar SBP8 (4+4=8b) vs OCP FP8 Complex (16b) ===");
  const storageCols = [
    "Format",
    { header: "Bits/C", align: "right" },
    { header: "Bytes/C", align: "right" },
    { header: "Span (norm dec)", align: "right" },
    { header: "Subnormals", align: "right" },
    "1/z Cost",
  ];
  console.log(renderAsciiTable(storageCols, [
    ["Polar SBP4 (2+2, step=2^5)", 4, "0.5", "4.52 dec", 0, "1 XOR (~w)"],
    ["Polar SBP8 (4+4, step=2^1)", 8, "1.0", "4.52 dec", 0, "1 XOR (~w)"],
    ["FP8 E4M3 Complex (8+8)", 16, "2.0", "4.46 dec", "yes", "2 sq + add + 2 div (NaN risk)"],
    ["Polar SBP4 (2+2, step=2^10)", 4, "0.5", "9.03 dec", 0, "1 XOR (~w)"],
    ["Polar SBP8 (4+4, step=2^2)", 8, "1.0", "9.03 dec", 0, "1 XOR (~w)"],
    ["FP8 E5M2 Complex (8+8)", 16, "2.0", "8.97 dec", "yes", "2 sq + add + 2 div (Inf risk)"],
  ]));

  for (const m of res.runs) {
    console.log(`\n=== ${m.name} (${m.bits}-bit total) vs ${m.fp8Label} Complex (16-bit) — ${m.W}x${m.S} fractal spiral, step=2^${m.expStep} ===`);
    console.log(renderAsciiTable(COMPLEX_WALK_COLUMNS, formatComplexWalkRows(m)));
  }

  console.log("\n=== Complex Inversion Round-Trip z * (1/z) Stress Test (1000 walkers) ===");
  for (const m of res.runs) {
    const r = m.recip;
    console.log(`${m.name} (${m.bits}b) vs ${m.fp8Label} (16b): SBP exact=${r.sbpExact}/1000, cxRecip XOR=${r.cxExact}/1000 | FP8 ok=${r.fp8Ok}/1000, fail=${r.fp8Fail} (under=${r.fp8Under}, over=${r.fp8Over}, nan=${r.fp8NaN})`);
  }

  console.log(`\nPolar SBP4 (4b) & SBP8 (8b) vs FP8 Suite PASSED (${res.assertions} assertions, exhaustive 16-code/256-pair SBP4 + 256-code SBP8 U32==BigInt parity, 0 BigInt in walks, 0 floats in SBP)`);
}

if (isCliMain(import.meta.url)) {
  printPolarSbp4And8Report(runPolarSbp4And8VsFp8Suite());
}
