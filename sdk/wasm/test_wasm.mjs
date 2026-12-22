#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import { loadSbpWasm, PRESETS, P06_SCALES, CSD_LADDERS } from "./sbp_wasm.js";
import { isCliMain, createAssertionCounter } from "../test_helpers.mjs";

const WASM_PRESETS = [PRESETS.SBP4, PRESETS.SBP8, PRESETS.SBP16, PRESETS.SBP32];
const P_MAP = { SBP4: PRESETS.SBP4, SBP8: PRESETS.SBP8, SBP16: PRESETS.SBP16, SBP32: PRESETS.SBP32 };

const P06_NAMES = [
  "t128_e2phi", "t128_phi2e", "s128_e_to_base2", "s128_base2_to_e",
  "t128_silver_to_base2", "t128_base2_to_silver", "t128_base10_to_base2", "t128_base2_to_base10",
  "t128_e2trib", "t128_trib2e", "t128_pi", "t128_plastic_to_silver",
  "t128_silver_to_plastic", "t128_phi2silver", "t128_silver2phi", "t128_silver_to_base10",
  "t128_base10_to_silver", "t128_silver_to_lightms", "t128_lightms_to_silver", "t128_silver_to_avogadro",
  "t128_avogadro_to_silver", "t128_avogadro", "t128_s2i", "t128_i2s",
];

const CSD_NAMES = [
  "e2phi_taps", "phi2e_taps", "silver_to_base2_taps", "base2_to_silver_taps",
  "base10_to_base2_taps", "base2_to_base10_taps", "e2trib_taps", "trib2e_taps",
  "pi_taps", "plastic_to_silver_taps", "silver_to_plastic_taps", "phi2silver_taps",
  "silver2phi_taps", "silver_to_base10_taps", "base10_to_silver_taps", "silver_to_lightms_taps",
  "lightms_to_silver_taps", "silver_to_avogadro_taps", "avogadro_to_silver_taps", "avogadro_taps",
  "s2i_taps", "i2s_taps",
];

const floorDivBig = (n, d) => (n >= 0n ? n / d : -((-n + d - 1n) / d));

function verifyWasmRocqVectors(t, wasm, vecs) {
  const start = t.count();
  for (const p of vecs.presets) {
    if (!(p.name in P_MAP)) continue;
    const f = wasm.formatInfo(P_MAP[p.name]);
    t.eq(f.msb, Number(p.msb));
    t.eq(f.one, Number(p.one));
    t.eq(f.negOne, Number(p.negOne));
    t.eq(f.largestPos, Number(p.largestPos));
    t.eq(f.posInf, Number(p.posInf));
    t.eq(f.nan, Number(p.nan));
  }
  const I64_MAX = (1n << 63n) - 1n;
  for (const v of vecs.line_ops) {
    if (BigInt(v.M) > I64_MAX || BigInt(v.p) > I64_MAX || BigInt(v.q) > I64_MAX) continue;
    t.eq(wasm.lineAddI64(v.M, v.p, v.q), BigInt(v.add));
    t.eq(wasm.lineSubI64(v.M, v.p, v.q), BigInt(v.sub));
    t.eq(wasm.lineReflectI64(v.M, v.p), BigInt(v.reflect));
    t.eq(wasm.lineScaleI64(v.M, v.scaleN, v.p), BigInt(v.scale));
  }
  for (const v of vecs.klein) {
    if (!(v.preset in P_MAP)) continue;
    const pid = P_MAP[v.preset];
    t.eq(wasm.kleinMirror(pid, Number(v.w), true, false), Number(v.notSign));
    t.eq(wasm.kleinMirror(pid, Number(v.w), false, true), Number(v.notMult));
    t.eq(wasm.kleinMirror(pid, Number(v.w), true, true), Number(v.notMsb));
  }
  for (const v of vecs.vadd) {
    if (!(v.preset in P_MAP)) continue;
    const r = wasm.logOffsetAdd(P_MAP[v.preset], Number(v.a), Number(v.b));
    t.eq(r.word, Number(v.word));
    t.eq(r.scaleFactor, Number(v.scaleFactor));
  }
  for (const v of vecs.unit_ops) {
    if (!(v.preset in P_MAP)) continue;
    const pid = P_MAP[v.preset];
    const r = v.op === "mul"
      ? wasm.unitMul(pid, Number(v.a), Number(v.b))
      : v.op === "div"
        ? wasm.unitDiv(pid, Number(v.a), Number(v.b))
        : wasm.unitRecip(pid, Number(v.a));
    t.eq(r.word, Number(v.word));
    t.eq(r.scaleFactor, Number(v.scaleFactor));
  }
  for (const v of vecs.cx) {
    if (v.wr + v.wt > 32) continue;
    const w = Number(v.w);
    t.eq(wasm.cxRecip(v.wr, v.wt, w), Number(v.recip));
    t.eq(wasm.cxConj(v.wr, v.wt, w), Number(v.conj));
    t.eq(wasm.cxRad(v.wr, v.wt, w), Number(v.rad));
    t.eq(wasm.cxNeg(v.wr, v.wt, w), Number(v.neg));
    t.eq(wasm.cxImag(v.wr, v.wt, w), Number(v.imag));
    t.eq(wasm.cxRot90(v.wr, v.wt, w), Number(v.rot90));
  }
  for (const v of vecs.polar) {
    if (v.wr + v.wt > 32) continue;
    const w1 = Number(v.w1), w2 = Number(v.w2);
    t.eq(wasm.polarMul(v.wr, v.wt, w1, w2), Number(v.mul));
    t.eq(wasm.polarDiv(v.wr, v.wt, w1, w2), Number(v.div));
    t.eq(wasm.polarAdd(v.wr, v.wt, w1, w2), Number(v.add));
    t.eq(wasm.polarSub(v.wr, v.wt, w1, w2), Number(v.sub));
    t.eq(wasm.polarConj(v.wr, v.wt, w1), Number(v.conj1));
    t.eq(wasm.polarRecip(v.wr, v.wt, w1), Number(v.recip1));
    t.eq(wasm.polarMul(v.wr, v.wt, w1, wasm.polarRecip(v.wr, v.wt, w1)), Number(v.identity));
  }
  for (const v of vecs.gray) {
    if (BigInt(v.x) > 0xFFFFFFFFn) continue;
    t.eq(wasm.grayEncode(Number(v.x)), Number(v.g));
    t.eq(wasm.grayDecode(Number(v.g)), Number(v.x));
  }
  return t.count() - start;
}

function verifyWasmBoundariesAndConversions(t, wasm) {
  for (const pid of WASM_PRESETS) {
    const f = wasm.formatInfo(pid);
    t.eq(wasm.neg(pid, 0), 0);
    t.eq(wasm.neg(pid, f.nan), f.nan);
    t.eq(wasm.neg(pid, f.one), f.negOne);
    t.eq(wasm.unitMulSat(pid, f.largestPos, f.largestPos, 0), f.posInf);
    t.eq(wasm.unitMulSat(pid, f.largestPos, f.largestPos, 1), 0); // ALPHA inverted
    t.eq(wasm.unitMulSat(pid, f.msb, f.msb, 0), 0);
    t.eq(wasm.unitMulSat(pid, f.msb, f.msb, 1), f.posInf); // ALPHA inverted
    t.eq(wasm.unitMul(pid, f.largestPos, f.largestPos).rebased, true);
    t.eq(wasm.logOffsetAdd(pid, f.largestPos, f.largestPos).rebased, true);
    t.eq(wasm.logOffsetAdd(pid, f.one, f.negOne).word, 0);
    for (const toPid of WASM_PRESETS) {
      const tf = wasm.formatInfo(toPid);
      t.eq(wasm.convertFormat(pid, toPid, f.one), tf.one);
      t.eq(wasm.convertFormat(pid, toPid, f.negOne), tf.negOne);
      t.eq(wasm.convertFormat(pid, toPid, f.nan), tf.nan);
      t.eq(wasm.convertOffsetFormat(pid, toPid, 0), 0);
      t.eq(wasm.convertOffsetFormat(pid, toPid, f.posInf), tf.posInf);
    }
  }
}

function verifyWasmP06Scales(t, wasm, p06Src) {
  const start = t.count();
  const p06Defs = Object.fromEntries(
    [...p06Src.matchAll(/Definition\s+((?:t128|s128)_\w+)\s*:\s*Z\s*:=\s*(\d+)\./g)].map((m) => [m[1], BigInt(m[2])])
  );
  for (let id = 0; id < P06_NAMES.length; id++) {
    const n128 = p06Defs[P06_NAMES[id]];
    for (const w of [4, 8, 16, 32]) {
      const scaleW = n128 >> BigInt(128 - w);
      const denom = 1n << BigInt(w);
      for (const d of [-1000, -37, -1, 0, 1, 7, 19, 1000, 123456]) {
        const exp = Number(floorDivBig(BigInt(d) * scaleW, denom));
        if (exp >= -2147483648 && exp <= 2147483647) {
          t.eq(wasm.p06RebaseDisp(w, id, d), exp, `P06 ${P06_NAMES[id]} W=${w} d=${d}`);
        }
      }
    }
  }
  return t.count() - start;
}

function verifyWasmCsdLadders(t, wasm, tapSources) {
  const start = t.count();
  const tapDefs = {};
  for (const txt of tapSources) {
    for (const m of txt.matchAll(/Definition\s+(\w+_taps)\s*:\s*list tap\s*:=\s*\[(.*?)\]\./gs)) {
      tapDefs[m[1]] = [...m[2].matchAll(/\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)/g)].map((p) => [Number(p[1]), Number(p[2])]);
    }
  }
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
  for (let id = 0; id < CSD_NAMES.length; id++) {
    const taps = tapDefs[CSD_NAMES[id]];
    for (const w of [4, 8, 16, 32]) {
      for (const d of [-1000, -13, -1, 0, 1, 13, 1000, 65537]) {
        const exp = evalCsdRef(taps, w, d);
        if (exp >= -2147483648 && exp <= 2147483647) {
          t.eq(wasm.csdEvalDisp(w, id, d), exp, `CSD ${CSD_NAMES[id]} W=${w} d=${d}`);
        }
      }
    }
  }
  return t.count() - start;
}

function verifyWasmBatchKernels(t, wasm) {
  const a = new Uint32Array([0xC001, 0xC010, 0xC100, 0xC200]);
  const b = new Uint32Array([0xC002, 0xC020, 0xC005, 0xC003]);
  const prod = wasm.batchLineAddMod(0xC000, 0xFFFF, a, b);
  const back = wasm.batchLineSubMod(0xC000, 0xFFFF, prod, b);
  t.deepEq([...back], [...a]);

  const mulBatch = wasm.batchUnitMulSat(PRESETS.SBP8, new Uint32Array([0xC3, 0xFA, 0x3F]), new Uint32Array([0xC5, 0xFA, 0xC5]));
  t.deepEq([...mulBatch], [0xC8, 0xFE, 0x3A]);
  const offBatch = wasm.batchLogOffsetAddSat(PRESETS.SBP8, new Uint32Array([138, 195]), new Uint32Array([153, 60]));
  t.deepEq([...offBatch], [163, 0]);
  const p1 = wasm.polarPack(16, 16, 0x8004, 0x1234), p2 = wasm.polarPack(16, 16, 0x8003, 0x0105);
  t.eq(wasm.batchPolarMul(16, 16, new Uint32Array([p1]), new Uint32Array([p2]))[0], wasm.polarMul(16, 16, p1, p2));
  const reb = wasm.batchCsdRebase(PRESETS.SBP32, 0xC0000000, CSD_LADDERS.E2PHI, new Uint32Array([0xC0000100, 0xC0000000]));
  t.eq(reb[1], 0xC0000000);
  t.eq(reb[0], wasm.csdRebaseWord(PRESETS.SBP32, 0xC0000000, CSD_LADDERS.E2PHI, 0xC0000100));
  t.eq(wasm.p06RebaseWord(PRESETS.SBP32, 0xC0000000, P06_SCALES.E2PHI, 0xC0000000), 0xC0000000);
}

/**
 * Pure WASM conformance runner (browser- and Node-compatible).
 * When `rocqSources` (`{ p06Src, tapSources }`) is supplied, also verifies P06 scales and P07/P08 CSD ladders against Rocq source.
 */
export function runWasmSuite(wasm, vecs, rocqSources = null) {
  const t = createAssertionCounter();
  const vecChecks = verifyWasmRocqVectors(t, wasm, vecs);
  verifyWasmBoundariesAndConversions(t, wasm);
  const p06Checks = rocqSources?.p06Src ? verifyWasmP06Scales(t, wasm, rocqSources.p06Src) : 0;
  const csdChecks = rocqSources?.tapSources ? verifyWasmCsdLadders(t, wasm, rocqSources.tapSources) : 0;
  verifyWasmBatchKernels(t, wasm);
  return { vecChecks, p06Checks, csdChecks, totalChecks: t.count() };
}

if (isCliMain(import.meta.url)) {
  const fs = await import("node:fs");
  const path = await import("node:path");
  const { fileURLToPath } = await import("node:url");
  const __dirname = path.dirname(fileURLToPath(import.meta.url));
  const root = path.resolve(__dirname, "..", "..");
  const wasmBytes = fs.readFileSync(path.join(__dirname, "sbp.wasm"));

  // Verify strictly zero host imports & zero IEEE float types in compiled WASM / C source
  const mod = await WebAssembly.compile(wasmBytes);
  const tCli = createAssertionCounter();
  tCli.eq(WebAssembly.Module.imports(mod).length, 0, "sbp.wasm must have zero host imports");
  const wasm = await loadSbpWasm(mod);
  const cSrc = fs.readFileSync(path.join(__dirname, "sbp_wasm.c"), "utf8");
  tCli.ok(!/\b(float|double|math\.h|__int128)\b/.test(cSrc), "sbp_wasm.c must contain zero float/double/math.h/__int128");

  const vecs = JSON.parse(fs.readFileSync(path.join(root, "sdk/vectors.json"), "utf8"));
  const rocqSources = {
    p06Src: fs.readFileSync(path.join(root, "engine/P06_ScaleNumerators.v"), "utf8"),
    tapSources: [
      fs.readFileSync(path.join(root, "engine/P07_CsdLadder.v"), "utf8"),
      fs.readFileSync(path.join(root, "engine/P08_CsdLadderTable.v"), "utf8"),
    ],
  };
  const res = runWasmSuite(wasm, vecs, rocqSources);
  console.log(`WASM SDK (4/8/16/32-bit, 0 imports, 0 floats, 0 i128): ${wasmBytes.length} B | ${res.vecChecks} Rocq vectors | ${res.p06Checks} P06 checks | ${res.csdChecks} CSD checks PASSED`);
}
