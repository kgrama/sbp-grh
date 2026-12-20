/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import * as sbp from "./sbp.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));

// 1. Preset widths & 0xC0..0 / 0x3F..F anchors
const expectedOne = {
  SBP4:  0xCn,
  SBP6:  0x30n,
  SBP8:  0xC0n,
  SBP16: 0xC000n,
  SBP32: 0xC0000000n,
  SBP48: 0xC00000000000n,
  SBP64: 0xC000000000000000n,
};

for (const [name, expOne] of Object.entries(expectedOne)) {
  const fmt = sbp.makeFormat(name);
  assert.equal(fmt.one, expOne, `${name} one anchor`);
  assert.equal(sbp.sbpNeg(fmt, fmt.zero), fmt.zero, `${name} neg(0)=0`);
  assert.equal(sbp.sbpNeg(fmt, fmt.nan), fmt.nan, `${name} neg(NaN)=NaN`);
  assert.equal(sbp.sbpNeg(fmt, fmt.one), fmt.negOne, `${name} neg(1)=-1`);
  assert.equal(sbp.sbpNeg(fmt, fmt.negOne), fmt.one, `${name} neg(-1)=1`);
  assert.equal(sbp.classify(fmt, fmt.zero), "zero");
  assert.equal(sbp.classify(fmt, fmt.negInf), "neg_inf");
  assert.equal(sbp.classify(fmt, fmt.posInf), "pos_inf");
  assert.equal(sbp.classify(fmt, fmt.nan), "nan");
  assert.equal(sbp.classify(fmt, fmt.one), "finite_pos");
  assert.equal(sbp.classify(fmt, fmt.negOne), "finite_neg");

  // Unit-offset geometric ops (mirror = one)
  const a = sbp.packWord(fmt, fmt.half + fmt.quarter, 1n);
  const b = sbp.packWord(fmt, fmt.half + fmt.quarter, 2n);
  const prod = sbp.unitMul(fmt, a, b);
  assert.equal(sbp.unitDiv(fmt, prod, b), a, `${name} unitMul/unitDiv cancel`);
  assert.equal(sbp.unitRecip(fmt, sbp.unitRecip(fmt, a)), a, `${name} unitRecip involutive`);

  // Log-format offset sum & difference (mirror = msb)
  const sum = sbp.logOffsetAdd(fmt, a, b);
  assert.equal(sbp.logOffsetSub(fmt, sum, b), a, `${name} logOffsetAdd/Sub cancel`);
  assert.equal(sbp.logOffsetNeg(fmt, sbp.logOffsetNeg(fmt, a)), a, `${name} logOffsetNeg involutive`);
}

// 2. P00E laws & Gray adder
assert.equal(sbp.lineAdd(192n, 195n, 200n), 203n);
assert.equal(sbp.lineSub(192n, 203n, 200n), 195n);
assert.equal(sbp.lineReflect(192n, 200n), 184n);
assert.equal(sbp.lineScale(192n, 3n, 195n), 201n);
assert.equal(sbp.grayDecode(sbp.grayEncode(0x123456789ABCDEF0n)), 0x123456789ABCDEF0n);
assert.equal(sbp.grayDecode(sbp.grayLineAdd(192n, sbp.grayEncode(195n), sbp.grayEncode(200n))), 203n);

// 3. Polar & Rebase cylinders
const p1 = sbp.polarPack(8, 8, 130n, 40n);
const p2 = sbp.polarPack(8, 8, 132n, 25n);
const pm = sbp.polarMul(8, 8, p1, p2);
assert.equal(sbp.polarDiv(8, 8, pm, p2), p1);
assert.deepEqual(sbp.polarUnpack(8, 8, pm), { rho: 134n, theta: 65n });
assert.equal(sbp.polarConj(8, 8, sbp.polarConj(8, 8, p1)), p1);
assert.equal(sbp.polarRecip(8, 8, sbp.polarRecip(8, 8, p1)), p1);

const rc = sbp.rebaseCylPack(8, 8, 8, 0xABn, 0xCDn, 0xEFn);
assert.deepEqual(sbp.rebaseCylUnpack(8, 8, 8, rc), { rho: 0xABn, theta: 0xCDn, beta: 0xEFn });

// 4. Master Cylinder N09-N26
assert.equal(sbp.qleg(7n, 2n), 1n);
assert.equal(sbp.qleg(7n, 3n), -1n);
assert.equal(sbp.qleg(7n, 14n), 0n);
const kg = sbp.kuttakaGcd(252n, 105n);
assert.equal(kg.gcd, 21n);
assert.equal(252n * kg.x + 105n * kg.y, 21n);
assert.equal(sbp.divisorConvQleg(7n, 9n), 1n); // 1 + qleg(7,3) + qleg(7,9) = 1 - 1 + 1 = 1
assert.equal(sbp.vonMangoldtBase(27n), 3n);
assert.equal(sbp.vonMangoldtBase(12n), 1n);
assert.equal(sbp.radical(72n), 6n);
assert.equal(sbp.latticeCovolume2(3n, 1n, 2n, 5n), 13n);
assert.equal(sbp.modInverse(3n, 11n), 4n);
assert.equal(sbp.eisensteinNorm(3n, 2n), 7n);
assert.deepEqual(sbp.fwht([1n, 2n, 3n, 4n]), [10n, -2n, -4n, 0n]);
assert.equal(sbp.ideleNormOffset(128n, [130n, 129n, 127n]), 130n);

// 5. Geometry, Solvers, Tensor & Polyhedron N27-N33, P03e
assert.equal(sbp.rebaseIntegral(100n, [1n, 2n, 3n, 4n]), 110n);
assert.equal(sbp.hyperbolicPair(128n, 135n).sum, 128n);
assert.equal(sbp.ellipticDiscriminant(-1n, 0n), 64n);
assert.deepEqual(sbp.shtukaFrobChar(7n, 2n, 3n, 1n, 5n), { trace: 0n, det: 0n });
assert.equal(sbp.dualReadingStep(128n, 120n, 135n).next, 135n);
assert.deepEqual(sbp.tensor2x2Invariants(5n, 2n, 3n), { trace: 8n, det: 11n, traceFreeDiagDiff: 2n, offDiag: 2n });
assert.equal(sbp.halfSpaceDefect([1n, 2n], [3n, 4n], 10n), 1n);
assert.equal(sbp.polyhedronOk([{ coeffs: [1n, 2n], rhs: 11n }, { coeffs: [-1n, 0n], rhs: 0n }], [3n, 4n]), true);

// 6. Optional shared vectors.json check if present
const vecPath = path.join(__dirname, "..", "vectors.json");
if (fs.existsSync(vecPath)) {
  const vecs = JSON.parse(fs.readFileSync(vecPath, "utf8"));
  for (const v of vecs.line_ops) {
    assert.equal(sbp.lineAdd(BigInt(v.M), BigInt(v.p), BigInt(v.q)), BigInt(v.add));
    assert.equal(sbp.lineSub(BigInt(v.M), BigInt(v.p), BigInt(v.q)), BigInt(v.sub));
    assert.equal(sbp.lineReflect(BigInt(v.M), BigInt(v.p)), BigInt(v.reflect));
  }
  for (const v of vecs.qleg) {
    assert.equal(sbp.qleg(BigInt(v.p), BigInt(v.n)), BigInt(v.val));
  }
  for (const v of vecs.gray) {
    assert.equal(sbp.grayEncode(BigInt(v.x)), BigInt(v.g));
    assert.equal(sbp.grayDecode(BigInt(v.g)), BigInt(v.x));
  }
  console.log(`JS SDK: all unit tests + ${vecs.line_ops.length + vecs.qleg.length + vecs.gray.length} Rocq vectors PASSED`);
} else {
  console.log("JS SDK: all unit tests PASSED");
}
