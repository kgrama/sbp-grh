#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { loadSbpWasm, PRESETS, P06_SCALES, CSD_LADDERS } from "./sbp_wasm.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(__dirname, "..", "..");
const wasmBytes = fs.readFileSync(path.join(__dirname, "sbp.wasm"));

// 1. Verify strictly ZERO host imports & ZERO IEEE float types in compiled WASM
const mod = await WebAssembly.compile(wasmBytes);
assert.equal(WebAssembly.Module.imports(mod).length, 0, "sbp.wasm must have zero host imports");
const wasm = await loadSbpWasm(mod);
const cSrc = fs.readFileSync(path.join(__dirname, "sbp_wasm.c"), "utf8");
assert.ok(!/\b(float|double|math\.h|__int128)\b/.test(cSrc), "sbp_wasm.c must contain zero float/double/math.h/__int128");

// 2. Verify all 4/8/16/32-bit Rocq 9.1.1 ground-truth assertions from sdk/vectors.json
const vecs = JSON.parse(fs.readFileSync(path.join(root, "sdk/vectors.json"), "utf8"));
const pMap = { SBP4: PRESETS.SBP4, SBP8: PRESETS.SBP8, SBP16: PRESETS.SBP16, SBP32: PRESETS.SBP32 };
let vecChecks = 0;

for (const p of vecs.presets) {
  if (!(p.name in pMap)) continue;
  const f = wasm.formatInfo(pMap[p.name]);
  assert.equal(f.msb, Number(p.msb));
  assert.equal(f.one, Number(p.one));
  assert.equal(f.negOne, Number(p.negOne));
  assert.equal(f.largestPos, Number(p.largestPos));
  assert.equal(f.posInf, Number(p.posInf));
  assert.equal(f.nan, Number(p.nan));
  vecChecks += 6;
}
const I64_MAX = (1n << 63n) - 1n;
for (const v of vecs.line_ops) {
  if (BigInt(v.M) > I64_MAX || BigInt(v.p) > I64_MAX || BigInt(v.q) > I64_MAX) continue;
  assert.equal(wasm.lineAddI64(v.M, v.p, v.q), BigInt(v.add));
  assert.equal(wasm.lineSubI64(v.M, v.p, v.q), BigInt(v.sub));
  assert.equal(wasm.lineReflectI64(v.M, v.p), BigInt(v.reflect));
  assert.equal(wasm.lineScaleI64(v.M, v.scaleN, v.p), BigInt(v.scale));
  vecChecks += 4;
}
for (const v of vecs.klein) {
  if (!(v.preset in pMap)) continue;
  const pid = pMap[v.preset];
  assert.equal(wasm.kleinMirror(pid, Number(v.w), true, false), Number(v.notSign));
  assert.equal(wasm.kleinMirror(pid, Number(v.w), false, true), Number(v.notMult));
  assert.equal(wasm.kleinMirror(pid, Number(v.w), true, true), Number(v.notMsb));
  vecChecks += 3;
}
for (const v of vecs.vadd) {
  if (!(v.preset in pMap)) continue;
  const r = wasm.logOffsetAdd(pMap[v.preset], Number(v.a), Number(v.b));
  assert.equal(r.word, Number(v.word));
  assert.equal(r.scaleFactor, Number(v.scaleFactor));
  vecChecks += 2;
}
for (const v of vecs.unit_ops) {
  if (!(v.preset in pMap)) continue;
  const pid = pMap[v.preset];
  const r = v.op === "mul"
    ? wasm.unitMul(pid, Number(v.a), Number(v.b))
    : v.op === "div"
      ? wasm.unitDiv(pid, Number(v.a), Number(v.b))
      : wasm.unitRecip(pid, Number(v.a));
  assert.equal(r.word, Number(v.word));
  assert.equal(r.scaleFactor, Number(v.scaleFactor));
  vecChecks += 2;
}
for (const v of vecs.cx) {
  if (v.wr + v.wt > 32) continue;
  const w = Number(v.w);
  assert.equal(wasm.cxRecip(v.wr, v.wt, w), Number(v.recip));
  assert.equal(wasm.cxConj(v.wr, v.wt, w), Number(v.conj));
  assert.equal(wasm.cxRad(v.wr, v.wt, w), Number(v.rad));
  assert.equal(wasm.cxNeg(v.wr, v.wt, w), Number(v.neg));
  assert.equal(wasm.cxImag(v.wr, v.wt, w), Number(v.imag));
  assert.equal(wasm.cxRot90(v.wr, v.wt, w), Number(v.rot90));
  vecChecks += 6;
}
for (const v of vecs.polar) {
  if (v.wr + v.wt > 32) continue;
  const w1 = Number(v.w1), w2 = Number(v.w2);
  assert.equal(wasm.polarMul(v.wr, v.wt, w1, w2), Number(v.mul));
  assert.equal(wasm.polarDiv(v.wr, v.wt, w1, w2), Number(v.div));
  assert.equal(wasm.polarAdd(v.wr, v.wt, w1, w2), Number(v.add));
  assert.equal(wasm.polarSub(v.wr, v.wt, w1, w2), Number(v.sub));
  assert.equal(wasm.polarConj(v.wr, v.wt, w1), Number(v.conj1));
  assert.equal(wasm.polarRecip(v.wr, v.wt, w1), Number(v.recip1));
  assert.equal(wasm.polarMul(v.wr, v.wt, w1, wasm.polarRecip(v.wr, v.wt, w1)), Number(v.identity));
  vecChecks += 7;
}
for (const v of vecs.gray) {
  if (BigInt(v.x) > 0xFFFFFFFFn) continue;
  assert.equal(wasm.grayEncode(Number(v.x)), Number(v.g));
  assert.equal(wasm.grayDecode(Number(v.g)), Number(v.x));
  vecChecks += 2;
}

// 3. Sentinels, ALPHA inversion, auto-rebase, and all 16 mutual 4/8/16/32 conversions
for (const pid of [PRESETS.SBP4, PRESETS.SBP8, PRESETS.SBP16, PRESETS.SBP32]) {
  const f = wasm.formatInfo(pid);
  assert.equal(wasm.neg(pid, 0), 0);
  assert.equal(wasm.neg(pid, f.nan), f.nan);
  assert.equal(wasm.neg(pid, f.one), f.negOne);
  assert.equal(wasm.unitMulSat(pid, f.largestPos, f.largestPos, 0), f.posInf);
  assert.equal(wasm.unitMulSat(pid, f.largestPos, f.largestPos, 1), 0); // ALPHA inverted
  assert.equal(wasm.unitMulSat(pid, f.msb, f.msb, 0), 0);
  assert.equal(wasm.unitMulSat(pid, f.msb, f.msb, 1), f.posInf); // ALPHA inverted
  assert.equal(wasm.unitMul(pid, f.largestPos, f.largestPos).rebased, true);
  assert.equal(wasm.logOffsetAdd(pid, f.largestPos, f.largestPos).rebased, true);
  assert.equal(wasm.logOffsetAdd(pid, f.one, f.negOne).word, 0);
  for (const toPid of [PRESETS.SBP4, PRESETS.SBP8, PRESETS.SBP16, PRESETS.SBP32]) {
    const tf = wasm.formatInfo(toPid);
    assert.equal(wasm.convertFormat(pid, toPid, f.one), tf.one);
    assert.equal(wasm.convertFormat(pid, toPid, f.negOne), tf.negOne);
    assert.equal(wasm.convertFormat(pid, toPid, f.nan), tf.nan);
    assert.equal(wasm.convertOffsetFormat(pid, toPid, 0), 0);
    assert.equal(wasm.convertOffsetFormat(pid, toPid, f.posInf), tf.posInf);
  }
}

// 4. Exact bit-for-bit verification of P06 scale_at(n, W) directly against Rocq engine/P06_ScaleNumerators.v
const floorDivBig = (n, d) => (n >= 0n ? n / d : -((-n + d - 1n) / d));
const p06Src = fs.readFileSync(path.join(root, "engine/P06_ScaleNumerators.v"), "utf8");
const p06Defs = Object.fromEntries([...p06Src.matchAll(/Definition\s+((?:t128|s128)_\w+)\s*:\s*Z\s*:=\s*(\d+)\./g)].map((m) => [m[1], BigInt(m[2])]));
const p06Names = [
  "t128_e2phi", "t128_phi2e", "s128_e_to_base2", "s128_base2_to_e",
  "t128_silver_to_base2", "t128_base2_to_silver", "t128_base10_to_base2", "t128_base2_to_base10",
  "t128_e2trib", "t128_trib2e", "t128_pi", "t128_plastic_to_silver",
  "t128_silver_to_plastic", "t128_phi2silver", "t128_silver2phi", "t128_silver_to_base10",
  "t128_base10_to_silver", "t128_silver_to_lightms", "t128_lightms_to_silver", "t128_silver_to_avogadro",
  "t128_avogadro_to_silver", "t128_avogadro", "t128_s2i", "t128_i2s",
];
let p06Checks = 0;
for (let id = 0; id < p06Names.length; id++) {
  const n128 = p06Defs[p06Names[id]];
  for (const w of [4, 8, 16, 32]) {
    const scaleW = n128 >> BigInt(128 - w);
    const denom = 1n << BigInt(w);
    for (const d of [-1000, -37, -1, 0, 1, 7, 19, 1000, 123456]) {
      const exp = Number(floorDivBig(BigInt(d) * scaleW, denom));
      if (exp >= -2147483648 && exp <= 2147483647) {
        assert.equal(wasm.p06RebaseDisp(w, id, d), exp, `P06 ${p06Names[id]} W=${w} d=${d}`);
        p06Checks++;
      }
    }
  }
}

// 5. Exact bit-for-bit verification of P07/P08 CSD ladders directly against Rocq engine files
const tapDefs = {};
for (const fn of ["engine/P07_CsdLadder.v", "engine/P08_CsdLadderTable.v"]) {
  const txt = fs.readFileSync(path.join(root, fn), "utf8");
  for (const m of txt.matchAll(/Definition\s+(\w+_taps)\s*:\s*list tap\s*:=\s*\[(.*?)\]\./gs)) {
    tapDefs[m[1]] = [...m[2].matchAll(/\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)/g)].map((t) => [Number(t[1]), Number(t[2])]);
  }
}
const csdNames = [
  "e2phi_taps", "phi2e_taps", "silver_to_base2_taps", "base2_to_silver_taps",
  "base10_to_base2_taps", "base2_to_base10_taps", "e2trib_taps", "trib2e_taps",
  "pi_taps", "plastic_to_silver_taps", "silver_to_plastic_taps", "phi2silver_taps",
  "silver2phi_taps", "silver_to_base10_taps", "base10_to_silver_taps", "silver_to_lightms_taps",
  "lightms_to_silver_taps", "silver_to_avogadro_taps", "avogadro_to_silver_taps", "avogadro_taps",
  "s2i_taps", "i2s_taps",
];
const evalCsdRef = (taps, w, d) => {
  const D = BigInt(d);
  let acc = 0n;
  for (const [sh, sg] of taps) {
    if (sh > w) continue;
    const term = sh < 0 ? (D << BigInt(-sh)) : (D >> BigInt(sh));
    acc += sg < 0 ? -term : term;
  }
  return Number(acc);
};
let csdChecks = 0;
for (let id = 0; id < csdNames.length; id++) {
  const taps = tapDefs[csdNames[id]];
  for (const w of [4, 8, 16, 32]) {
    for (const d of [-1000, -13, -1, 0, 1, 13, 1000, 65537]) {
      const exp = evalCsdRef(taps, w, d);
      if (exp >= -2147483648 && exp <= 2147483647) {
        assert.equal(wasm.csdEvalDisp(w, id, d), exp, `CSD ${csdNames[id]} W=${w} d=${d}`);
        csdChecks++;
      }
    }
  }
}

// 6. Linear-memory zero-copy batch kernels
const a = new Uint32Array([0xC001, 0xC010, 0xC100, 0xC200]);
const b = new Uint32Array([0xC002, 0xC020, 0xC005, 0xC003]);
const prod = wasm.batchLineAddMod(0xC000, 0xFFFF, a, b);
const back = wasm.batchLineSubMod(0xC000, 0xFFFF, prod, b);
assert.deepEqual([...back], [...a]);

const mulBatch = wasm.batchUnitMulSat(PRESETS.SBP8, new Uint32Array([0xC3, 0xFA, 0x3F]), new Uint32Array([0xC5, 0xFA, 0xC5]));
assert.deepEqual([...mulBatch], [0xC8, 0xFE, 0x3A]);
const offBatch = wasm.batchLogOffsetAddSat(PRESETS.SBP8, new Uint32Array([138, 195]), new Uint32Array([153, 60]));
assert.deepEqual([...offBatch], [163, 0]);
const p1 = wasm.polarPack(16, 16, 0x8004, 0x1234), p2 = wasm.polarPack(16, 16, 0x8003, 0x0105);
assert.equal(wasm.batchPolarMul(16, 16, new Uint32Array([p1]), new Uint32Array([p2]))[0], wasm.polarMul(16, 16, p1, p2));
const reb = wasm.batchCsdRebase(PRESETS.SBP32, 0xC0000000, CSD_LADDERS.E2PHI, new Uint32Array([0xC0000100, 0xC0000000]));
assert.equal(reb[1], 0xC0000000);
assert.equal(reb[0], wasm.csdRebaseWord(PRESETS.SBP32, 0xC0000000, CSD_LADDERS.E2PHI, 0xC0000100));
assert.equal(wasm.p06RebaseWord(PRESETS.SBP32, 0xC0000000, P06_SCALES.E2PHI, 0xC0000000), 0xC0000000);

console.log(`WASM SDK (4/8/16/32-bit, 0 imports, 0 floats, 0 i128): ${wasmBytes.length} B | ${vecChecks} Rocq vectors | ${p06Checks} P06 checks | ${csdChecks} CSD checks PASSED`);
