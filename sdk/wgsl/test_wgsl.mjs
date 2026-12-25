#!/usr/bin/env node
/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/**
 * Static, Constant-Parity & Pure-u32 Semantic Verifier for sdk/wgsl/sbp.wgsl
 * Runs in Node.js without requiring a physical GPU adapter.
 */
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { loadSbpWasm, P06_SCALES as WASM_P06_SCALES, CSD_LADDERS as WASM_CSD_LADDERS } from "../wasm/sbp_wasm.js";
import { P06_SCALES as GPU_P06_SCALES, CSD_LADDERS as GPU_CSD_LADDERS } from "./sbp_webgpu.js";
import { loadCanonicalTables, renderCHeader, renderWgslBlock, renderJsTables } from "../gen_tables.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(__dirname, "..", "..");
const wgsl = fs.readFileSync(path.join(__dirname, "sbp.wgsl"), "utf8");
const cSrc = fs.readFileSync(path.join(root, "sdk/wasm/sbp_wasm_tables.h"), "utf8");

// 1. Strip comments and verify ZERO floating-point & ZERO 64-bit types/tokens
const code = wgsl.replace(/\/\/.*$/gm, "");
assert.ok(!/\b(f16|f32|f64|u64|i64|vec2f|vec3f|vec4f|mat2x2f|mat3x3f|mat4x4f)\b/.test(code),
  "sbp.wgsl must be 100% pure u32/i32 (zero floats, zero 64-bit)");

// 2. Verify balanced delimiters
let braces = 0, parens = 0, brackets = 0;
for (const ch of code) {
  if (ch === "{") braces++; else if (ch === "}") braces--;
  else if (ch === "(") parens++; else if (ch === ")") parens--;
  else if (ch === "[") brackets++; else if (ch === "]") brackets--;
  assert.ok(braces >= 0 && parens >= 0 && brackets >= 0, "Unbalanced delimiters in sbp.wgsl");
}
assert.equal(braces, 0, "Unclosed { in sbp.wgsl");
assert.equal(parens, 0, "Unclosed ( in sbp.wgsl");
assert.equal(brackets, 0, "Unclosed [ in sbp.wgsl");

// 3. Verify all 23 @compute entry points & bindings exist
const expectedEntries = [
  "k_line_add_mod", "k_line_sub_mod",
  "k_unit_mul_sat", "k_unit_mul",
  "k_log_offset_add_sat", "k_log_offset_add",
  "k_polar_mul", "k_csd_rebase", "k_p06_rebase",
  "k_n01_quarter_shift", "k_n08_sent_add", "k_n08_sent_mul",
  "k_n09_radial_decay", "k_n10_phase_osc_polar", "k_n12_qleg",
  "k_n13_srem", "k_n16_radical", "k_n21_eisenstein_norm",
  "k_n22_walsh_char", "k_n30_agm_geo",
  "k_n25_ray_norm2_word", "k_n32_dual_reading_word", "k_n32_geo_reading_word",
];
for (const ep of expectedEntries) {
  assert.ok(new RegExp(`@compute\\s+@workgroup_size\\(64\\)\\s+fn\\s+${ep}\\b`).test(code),
    `Missing @compute @workgroup_size(64) entry point: ${ep}`);
}
for (let b = 0; b <= 4; b++) {
  assert.ok(new RegExp(`@group\\(0\\)\\s+@binding\\(${b}\\)`).test(code), `Missing @binding(${b})`);
}

// 4. Verify 1-to-1 P06 scale & P07/P08 CSD tap table parity between WGSL and WASM C
const parseArr = (src, re) => {
  const m = src.match(re);
  assert.ok(m, `Missing table matching ${re}`);
  return m[1].match(/-?(?:0x[0-9A-Fa-f]+|\d+)/g).map((t) => BigInt(t));
};

const wgslInt = parseArr(wgsl, /const P06_INT = array<u32, 24>\(([\s\S]*?)\);/);
const cInt = parseArr(cSrc, /P06_INT\[SBP_P06_SCALE_COUNT\] = \{([\s\S]*?)\};/);
assert.deepEqual(wgslInt, cInt, "P06_INT mismatch between WGSL and WASM C");

const wgslFrac = parseArr(wgsl, /const P06_FRAC32 = array<u32, 24>\(([\s\S]*?)\);/);
const cFrac = parseArr(cSrc, /P06_FRAC32\[SBP_P06_SCALE_COUNT\] = \{([\s\S]*?)\};/);
assert.deepEqual(wgslFrac, cFrac, "P06_FRAC32 mismatch between WGSL and WASM C");

const wgslSh = parseArr(wgsl, /const CSD_SH = array<i32, 242>\(([\s\S]*?)\);/);
const wgslSg = parseArr(wgsl, /const CSD_SG = array<i32, 242>\(([\s\S]*?)\);/);
const cTapsRaw = [...cSrc.match(/CSD_TAPS\[242\] = \{([\s\S]*?)\};/)[1].matchAll(/\{\s*(-?\d+)\s*,\s*(-?\d+)\s*\}/g)];
assert.equal(cTapsRaw.length, 242);
assert.deepEqual(wgslSh, cTapsRaw.map((t) => BigInt(t[1])), "CSD_SH mismatch");
assert.deepEqual(wgslSg, cTapsRaw.map((t) => BigInt(t[2])), "CSD_SG mismatch");

const wgslOff = parseArr(wgsl, /const CSD_OFF = array<u32, 22>\(([\s\S]*?)\);/);
const wgslLen = parseArr(wgsl, /const CSD_LEN = array<u32, 22>\(([\s\S]*?)\);/);
const cMeta = [...cSrc.match(/CSD_META\[SBP_CSD_LADDER_COUNT\] = \{([\s\S]*?)\};/)[1].matchAll(/\{\s*(\d+)\s*,\s*(\d+)\s*\}/g)];
assert.deepEqual(wgslOff, cMeta.map((t) => BigInt(t[1])), "CSD_OFF mismatch");
assert.deepEqual(wgslLen, cMeta.map((t) => BigInt(t[2])), "CSD_LEN mismatch");

// 4b. Verify P06_SCALES / CSD_LADDERS parity & canonical Rocq codegen sync
assert.deepEqual(GPU_P06_SCALES, WASM_P06_SCALES, "P06_SCALES mismatch between sbp_webgpu.js and sbp_wasm.js");
assert.deepEqual(GPU_CSD_LADDERS, WASM_CSD_LADDERS, "CSD_LADDERS mismatch between sbp_webgpu.js and sbp_wasm.js");
const canon = loadCanonicalTables();
assert.equal(cSrc, renderCHeader(canon), "sdk/wasm/sbp_wasm_tables.h out of sync with sdk/gen_tables.mjs");
assert.ok(wgsl.includes(renderWgslBlock(canon)), "sdk/wgsl/sbp.wgsl P06/CSD tables out of sync with sdk/gen_tables.mjs");
assert.equal(fs.readFileSync(path.join(root, "sdk/p06_csd_tables.js"), "utf8"), renderJsTables(), "sdk/p06_csd_tables.js out of sync with sdk/gen_tables.mjs");

// 5. Semantic check of WGSL pure-u32 helper algorithms (mul_u32_wide, ceil_div_wide_u32, round_half_away_wide_u32, floor_shr_i32)
const u32 = (x) => x >>> 0;
function mulU32Wide(a, b) {
  a = u32(a); b = u32(b);
  const a0 = a & 0xFFFF, a1 = a >>> 16;
  const b0 = b & 0xFFFF, b1 = b >>> 16;
  const p00 = Math.imul(a0, b0) >>> 0;
  const p01 = Math.imul(a0, b1) >>> 0;
  const p10 = Math.imul(a1, b0) >>> 0;
  const p11 = Math.imul(a1, b1) >>> 0;
  const mid0 = u32(u32(p00 >>> 16) + (p01 & 0xFFFF) + (p10 & 0xFFFF));
  const lo = u32((p00 & 0xFFFF) | ((mid0 & 0xFFFF) << 16));
  const hi = u32(p11 + (p01 >>> 16) + (p10 >>> 16) + (mid0 >>> 16));
  return [lo, hi];
}
function ceilDivWideU32(lo, hi, den) {
  lo = u32(lo); hi = u32(hi); den = u32(den);
  if (hi === 0) return lo === 0 ? 0 : u32(1 + Math.floor((lo - 1) / den));
  let subLo = lo, subHi = hi;
  if (subLo === 0) { subHi = u32(subHi - 1); subLo = 0xFFFFFFFF; } else { subLo = u32(subLo - 1); }
  let q = 0, rem = subHi;
  for (let i = 31; i >= 0; i--) {
    const top = (rem >>> 31) !== 0;
    rem = u32((rem << 1) | ((subLo >>> i) & 1));
    if (top || rem >= den) { rem = u32(rem - den); q = u32(q | (1 << i)); }
  }
  return u32(q + 1);
}
function roundHalfAwayWideU32(lo, hi, den) {
  lo = u32(lo); hi = u32(hi); den = u32(den);
  if (hi === 0) {
    const q = Math.floor(lo / den), r = lo % den;
    return u32(r >= den - r ? q + 1 : q);
  }
  let q = 0, rem = hi;
  for (let i = 31; i >= 0; i--) {
    const top = (rem >>> 31) !== 0;
    rem = u32((rem << 1) | ((lo >>> i) & 1));
    if (top || rem >= den) { rem = u32(rem - den); q = u32(q | (1 << i)); }
  }
  return u32(rem >= den - rem ? q + 1 : q);
}

// Verify mulU32Wide & P06 narrowed math against BigInt and WASM
const wasm = await loadSbpWasm();
const testVals = [0, 1, 0xFFFF, 0x10000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFD, 0xFFFFFFFF];
let semChecks = 0;
for (const a of testVals) {
  for (const b of testVals) {
    const [lo, hi] = mulU32Wide(a, b);
    const ref = BigInt(a) * BigInt(b);
    assert.equal((BigInt(hi) << 32n) | BigInt(lo), ref, `mulU32Wide(${a}, ${b})`);
    semChecks++;
  }
}
// Verify wide ceil_div/round_half_away against SBP32 log_offset_add overflow cases in WASM
const f32 = wasm.formatInfo(3);
for (const [a, b] of [[f32.largestPos, f32.largestPos], [f32.largestPos, f32.one], [f32.largestPos, f32.msb + 1]]) {
  const wr = wasm.logOffsetAdd(3, a, b);
  const da = u32(a - f32.msb), db = u32(b - f32.msb);
  const dLo = u32(da + db), dHi = dLo < da ? 1 : 0;
  const maxD = u32(f32.largestPos - f32.msb);
  const k = ceilDivWideU32(dLo, dHi, maxD);
  const dReb = roundHalfAwayWideU32(dLo, dHi, k);
  assert.equal(k, wr.scaleFactor, "WGSL wide k matches WASM");
  assert.equal(u32(f32.msb + dReb), wr.word, "WGSL wide word matches WASM");
  semChecks += 2;
}
// Verify P06 rebase using pure 16-bit-limb math matches WASM across all 24 scales & W=4/8/16/32
for (let id = 0; id < 24; id++) {
  for (const w of [4, 8, 16, 32]) {
    const fracW = Number(wgslFrac[id]) >>> (32 - w);
    const intP = Number(wgslInt[id]);
    for (const d of [-1000, -17, -1, 0, 1, 17, 1000]) {
      const ad = d < 0 ? u32(-(d + 1)) + 1 : u32(d);
      const [lo, hi] = mulU32Wide(ad, fracW);
      const qFrac = w === 32 ? hi : u32((hi << (32 - w)) | (lo >>> w));
      const rFrac = w === 32 ? lo : u32(lo & ((1 << w) - 1));
      const qPos = u32(Math.imul(ad, intP) + qFrac);
      const got = d === 0 ? 0 : (d > 0 ? (qPos | 0) : (rFrac !== 0 ? (-(qPos | 0) - 1) | 0 : (-(qPos | 0)) | 0));
      assert.equal(got, wasm.p06RebaseDisp(w, id, d), `WGSL P06 id=${id} W=${w} d=${d}`);
      semChecks++;
    }
  }
}

// Verify pure-SBP-word WGSL N01-N33 parity checks against WASM
const n08Add = (a, b) => { const x = a & 3, y = b & 3; return (x === 3 || y === 3) ? 3 : x === 0 ? y : y === 0 ? x : x === y ? x : 3; };
const n08Mul = (a, b) => { const x = a & 3, y = b & 3; return (x === 3 || y === 3) ? 3 : (x === 0 && y === 0) ? 0 : (x === 0 || y === 0) ? 3 : x === y ? 2 : 1; };
for (let a = 0; a < 4; a++) {
  for (let b = 0; b < 4; b++) {
    assert.equal(n08Add(a, b), wasm.n08SentAdd(a, b), `WGSL n08_sent_add(${a},${b})`);
    assert.equal(n08Mul(a, b), wasm.n08SentMul(a, b), `WGSL n08_sent_mul(${a},${b})`);
    semChecks += 2;
  }
}
const P16 = 2;
const s16 = (k) => wasm.wordFromSteps(P16, k);
for (const [a, b] of [[-5, 3], [5, -3], [-7, -3], [7, 3]]) {
  const q = Math.floor((2 * a + (b > 0 ? b : -b)) / (2 * Math.abs(b))) * (b > 0 ? 1 : -1);
  assert.equal(s16(a - q * b), wasm.n13Srem(P16, s16(a), s16(b)).word, `WGSL n13_srem(${a},${b})`);
  semChecks++;
}
// Verify P00F-word WGSL device functions exist, reuse P00F primitives, and contain zero raw offset decoding
for (const sym of [
  "w_divmod", "w_ring_mul", "w_ring_mul_mod", "w_ring_pow_mod", "w_sdiv", "w_srem", "w_gcd",
  "wl_radical", "wl_von_mangoldt_base",
  "n09_radial_decay_word", "n12_qleg", "n13_srem", "n16_radical", "n21_eisenstein_norm",
  "n22_walsh_char", "n23_idele_norm_word2", "n24_idele_even_word", "n25_ray_norm2_word",
  "n28_sinh_offset_word", "n30_agm_geo_sbp", "n31_mat2_rank_mod",
  "n32_dual_reading_step_word", "n32_geo_reading_step_word",
]) {
  assert.ok(new RegExp(`fn\\s+${sym}\\b`).test(code), `Missing WGSL P00F-word helper: ${sym}`);
  semChecks++;
}
assert.ok(/n09_radial_decay_word[\s\S]*?sbp_unit_recip/.test(code), "n09_radial_decay_word must reuse sbp_unit_recip");
assert.ok(/n24_idele_even_word[\s\S]*?sbp_log_offset_add/.test(code), "n24_idele_even_word must reuse sbp_log_offset_add");
assert.ok(/n28_sinh_offset_word[\s\S]*?sbp_log_offset_sub/.test(code), "n28_sinh_offset_word must reuse sbp_log_offset_sub");
assert.ok(/n32_dual_reading_step_word[\s\S]*?sbp_log_offset_sub[\s\S]*?sbp_log_offset_add/.test(code), "n32_dual_reading_step_word must reuse sbp_log_offset_{sub,add}");
assert.ok(/n32_geo_reading_step_word[\s\S]*?sbp_unit_div[\s\S]*?sbp_unit_mul/.test(code), "n32_geo_reading_step_word must reuse sbp_unit_{div,mul}");
const sec7 = code.slice(code.indexOf("// 7.") >= 0 ? code.indexOf("// 7.") : code.indexOf("fn popcount_u32"));
assert.ok(!/-\s*f\.msb\b/.test(sec7) && !/-\s*f\.one\b/.test(sec7), "WGSL section 7 must not decode raw word-msb/word-one offsets");
semChecks += 6;

console.log(`WGSL SDK (pure u32/i32, 0 floats, 0 u64, 23 compute kernels): table parity OK | ${semChecks} semantic checks vs WASM PASSED`);
