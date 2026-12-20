/**
 * SBP 4/8/16/32-bit Pure-Integer WebAssembly SDK — ES Module Loader (sbp_wasm.js)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly 4, 8, 16, and 32-bit presets only. Zero IEEE floats. Zero host imports. Zero 128-bit math.
 */

export const PRESETS = Object.freeze({
  SBP4:  0,
  SBP8:  1,
  SBP16: 2,
  SBP32: 3,
});

export const P06_SCALES = Object.freeze({
  E2PHI:              0,
  PHI2E:              1,
  E_TO_BASE2:         2,
  BASE2_TO_E:         3,
  SILVER_TO_BASE2:    4,
  BASE2_TO_SILVER:    5,
  BASE10_TO_BASE2:    6,
  BASE2_TO_BASE10:    7,
  E2TRIB:             8,
  TRIB2E:             9,
  PI:                 10,
  PLASTIC_TO_SILVER:  11,
  SILVER_TO_PLASTIC:  12,
  PHI2SILVER:         13,
  SILVER2PHI:         14,
  SILVER_TO_BASE10:   15,
  BASE10_TO_SILVER:   16,
  SILVER_TO_LIGHTMS:  17,
  LIGHTMS_TO_SILVER:  18,
  SILVER_TO_AVOGADRO: 19,
  AVOGADRO_TO_SILVER: 20,
  AVOGADRO:           21,
  S2I:                22,
  I2S:                23,
});

export const CSD_LADDERS = Object.freeze({
  E2PHI:              0,
  PHI2E:              1,
  SILVER_TO_BASE2:    2,
  BASE2_TO_SILVER:    3,
  BASE10_TO_BASE2:    4,
  BASE2_TO_BASE10:    5,
  E2TRIB:             6,
  TRIB2E:             7,
  PI:                 8,
  PLASTIC_TO_SILVER:  9,
  SILVER_TO_PLASTIC:  10,
  PHI2SILVER:         11,
  SILVER2PHI:         12,
  SILVER_TO_BASE10:   13,
  BASE10_TO_SILVER:   14,
  SILVER_TO_LIGHTMS:  15,
  LIGHTMS_TO_SILVER:  16,
  SILVER_TO_AVOGADRO: 17,
  AVOGADRO_TO_SILVER: 18,
  AVOGADRO:           19,
  S2I:                20,
  I2S:                21,
});

export const CLASS_NAMES = Object.freeze([
  "zero", "neg_inf", "finite_neg", "finite_pos", "pos_inf", "nan",
]);

function unpackOp(packed) {
  const v = BigInt.asUintN(64, packed);
  const word = Number(v & 0xFFFFFFFFn) >>> 0;
  const scaleFactor = Number((v >> 32n) & 0xFFFFFFFFn) >>> 0;
  return { word, scaleFactor, rebased: scaleFactor > 1 };
}

/**
 * Instantiate the freestanding SBP WASM module with zero host imports.
 * @param {string|URL|ArrayBuffer|Uint8Array|WebAssembly.Module} [source]
 */
export async function loadSbpWasm(source = new URL("./sbp.wasm", import.meta.url)) {
  let bytesOrMod;
  if (source instanceof WebAssembly.Module || source instanceof Uint8Array || source instanceof ArrayBuffer) {
    bytesOrMod = source;
  } else if (typeof process !== "undefined" && process.versions?.node && (source instanceof URL ? source.protocol === "file:" : !String(source).startsWith("http"))) {
    const fs = await import("node:fs");
    bytesOrMod = fs.readFileSync(source);
  } else {
    const res = await fetch(source);
    if (!res.ok) throw new Error(`Failed to fetch WASM module: ${res.status}`);
    bytesOrMod = await res.arrayBuffer();
  }

  const instRes = await WebAssembly.instantiate(bytesOrMod, {});
  const instance = instRes instanceof WebAssembly.Instance ? instRes : instRes.instance;
  const ex = instance.exports;
  const memory = ex.memory;
  const scratchPtr = ex.sbp_scratch_ptr() >>> 0;
  const scratchCap = ex.sbp_scratch_cap() >>> 0;

  function viewU32(byteOffset, len) {
    return new Uint32Array(memory.buffer, byteOffset, len);
  }

  function runBinaryBatch(fn, a, b, ...args) {
    const n = Math.min(a.length, b.length);
    if (n * 3 > scratchCap) throw new RangeError(`Batch length ${n} exceeds scratch capacity (${Math.floor(scratchCap / 3)})`);
    const aOff = scratchPtr;
    const bOff = scratchPtr + n * 4;
    const outOff = scratchPtr + n * 8;
    viewU32(aOff, n).set(a.subarray(0, n));
    viewU32(bOff, n).set(b.subarray(0, n));
    fn(...args, aOff, bOff, outOff, n);
    return viewU32(outOff, n).slice();
  }

  function runUnaryBatch(fn, a, ...args) {
    const n = a.length;
    if (n * 2 > scratchCap) throw new RangeError(`Batch length ${n} exceeds scratch capacity (${Math.floor(scratchCap / 2)})`);
    const inOff = scratchPtr;
    const outOff = scratchPtr + n * 4;
    viewU32(inOff, n).set(a);
    fn(...args, inOff, outOff, n);
    return viewU32(outOff, n).slice();
  }

  return Object.freeze({
    raw: ex,
    memory,
    scratchPtr,
    scratchCap,
    PRESETS,
    P06_SCALES,
    CSD_LADDERS,

    formatInfo(preset) {
      return {
        preset,
        width: ex.sbp_width(preset) >>> 0,
        idxBits: ex.sbp_idx_bits(preset) >>> 0,
        linBits: ex.sbp_lin_bits(preset) >>> 0,
        rdx: ex.sbp_rdx(preset) >>> 0,
        mask: ex.sbp_mask(preset) >>> 0,
        msb: ex.sbp_msb(preset) >>> 0,
        one: ex.sbp_one(preset) >>> 0,
        negOne: ex.sbp_neg_one(preset) >>> 0,
        largestPos: ex.sbp_largest_pos(preset) >>> 0,
        posInf: ex.sbp_pos_inf(preset) >>> 0,
        nan: ex.sbp_nan(preset) >>> 0,
      };
    },
    packWord: (p, i, l) => ex.sbp_pack_word(p, i, l) >>> 0,
    wordIdx: (p, w) => ex.sbp_word_idx(p, w) >>> 0,
    wordLin: (p, w) => ex.sbp_word_lin(p, w) >>> 0,
    classify: (p, w) => CLASS_NAMES[ex.sbp_classify(p, w) >>> 0],
    isSentinel: (p, w) => (ex.sbp_is_sentinel(p, w) >>> 0) !== 0,
    signByPosition: (p, w) => (ex.sbp_sign_by_position(p, w) >>> 0) !== 0,
    neg: (p, w) => ex.sbp_neg(p, w) >>> 0,

    lineAddMod: (m, mask, p, q) => ex.sbp_line_add_mod(m, mask, p, q) >>> 0,
    lineSubMod: (m, mask, p, q) => ex.sbp_line_sub_mod(m, mask, p, q) >>> 0,
    lineReflectMod: (m, mask, p) => ex.sbp_line_reflect_mod(m, mask, p) >>> 0,
    wlineAdd: (bits, m, a, b) => ex.sbp_wline_add(bits, m, a, b) >>> 0,
    wlineSub: (bits, m, a, b) => ex.sbp_wline_sub(bits, m, a, b) >>> 0,
    wlineReflect: (bits, m, a) => ex.sbp_wline_reflect(bits, m, a) >>> 0,
    lineAddI64: (m, p, q) => ex.sbp_line_add_i64(BigInt(m), BigInt(p), BigInt(q)),
    lineSubI64: (m, p, q) => ex.sbp_line_sub_i64(BigInt(m), BigInt(p), BigInt(q)),
    lineReflectI64: (m, p) => ex.sbp_line_reflect_i64(BigInt(m), BigInt(p)),
    lineScaleI64: (m, n, p) => ex.sbp_line_scale_i64(BigInt(m), Number(n), BigInt(p)),

    unitMul: (p, a, b) => unpackOp(ex.sbp_unit_mul(p, a, b)),
    unitDiv: (p, a, b) => unpackOp(ex.sbp_unit_div(p, a, b)),
    unitRecip: (p, a) => unpackOp(ex.sbp_unit_recip(p, a)),
    unitMulSat: (p, a, b, inv = 0) => ex.sbp_unit_mul_sat(p, a, b, inv ? 1 : 0) >>> 0,
    unitDivSat: (p, a, b, inv = 0) => ex.sbp_unit_div_sat(p, a, b, inv ? 1 : 0) >>> 0,
    unitRecipSat: (p, a, inv = 0) => ex.sbp_unit_recip_sat(p, a, inv ? 1 : 0) >>> 0,

    logOffsetAdd: (p, a, b) => unpackOp(ex.sbp_log_offset_add(p, a, b)),
    logOffsetSub: (p, a, b) => unpackOp(ex.sbp_log_offset_sub(p, a, b)),
    logOffsetAddSat: (p, a, b) => ex.sbp_log_offset_add_sat(p, a, b) >>> 0,
    logOffsetSubSat: (p, a, b) => ex.sbp_log_offset_sub_sat(p, a, b) >>> 0,
    logOffsetNeg: (p, a) => ex.sbp_log_offset_neg(p, a) >>> 0,

    overflowRecoverAdd: (p, m, a, b) => unpackOp(ex.sbp_overflow_recover_add(p, m, a, b)),
    overflowRecoverSub: (p, m, a, b) => unpackOp(ex.sbp_overflow_recover_sub(p, m, a, b)),

    p06ScaleCount: () => ex.sbp_p06_scale_count() >>> 0,
    p06RebaseDisp: (width, scaleId, d) => ex.sbp_p06_rebase_disp(width, scaleId, d) | 0,
    p06RebaseWord: (preset, mirror, scaleId, w) => ex.sbp_p06_rebase_word(preset, mirror, scaleId, w) >>> 0,
    csdLadderCount: () => ex.sbp_csd_ladder_count() >>> 0,
    csdEvalDisp: (width, ladderId, d) => ex.sbp_csd_eval_disp(width, ladderId, d) | 0,
    csdRebaseWord: (preset, mirror, ladderId, w) => ex.sbp_csd_rebase_word(preset, mirror, ladderId, w) >>> 0,

    kleinMirror: (p, w, flipSign, flipUnit) => ex.sbp_klein_mirror(p, w, flipSign ? 1 : 0, flipUnit ? 1 : 0) >>> 0,
    grayEncode: (x) => ex.sbp_gray_encode(x) >>> 0,
    grayDecode: (g) => ex.sbp_gray_decode(g) >>> 0,
    grayLineAdd: (m, ga, gb) => ex.sbp_gray_line_add(m, ga, gb) >>> 0,
    grayLineSub: (m, ga, gb) => ex.sbp_gray_line_sub(m, ga, gb) >>> 0,

    polarPack: (wr, wt, rho, theta) => ex.sbp_polar_pack(wr, wt, rho, theta) >>> 0,
    polarUnpack: (wr, wt, w) => ({
      rho: ex.sbp_polar_rho(wr, wt, w) >>> 0,
      theta: ex.sbp_polar_theta(wr, wt, w) >>> 0,
    }),
    polarMul: (wr, wt, w1, w2) => ex.sbp_polar_mul(wr, wt, w1, w2) >>> 0,
    polarDiv: (wr, wt, w1, w2) => ex.sbp_polar_div(wr, wt, w1, w2) >>> 0,
    polarAdd: (wr, wt, w1, w2) => ex.sbp_polar_add(wr, wt, w1, w2) >>> 0,
    polarSub: (wr, wt, w1, w2) => ex.sbp_polar_sub(wr, wt, w1, w2) >>> 0,
    polarConj: (wr, wt, w) => ex.sbp_polar_conj(wr, wt, w) >>> 0,
    polarRecip: (wr, wt, w) => ex.sbp_polar_recip(wr, wt, w) >>> 0,
    polarNeg: (wr, wt, w) => ex.sbp_polar_neg(wr, wt, w) >>> 0,
    polarRot90: (wr, wt, w) => ex.sbp_polar_rot90(wr, wt, w) >>> 0,

    cxRecip: (wr, wt, w) => ex.sbp_cx_recip(wr, wt, w) >>> 0,
    cxConj: (wr, wt, w) => ex.sbp_cx_conj(wr, wt, w) >>> 0,
    cxRad: (wr, wt, w) => ex.sbp_cx_rad(wr, wt, w) >>> 0,
    cxNeg: (wr, wt, w) => ex.sbp_cx_neg(wr, wt, w) >>> 0,
    cxImag: (wr, wt, w) => ex.sbp_cx_imag(wr, wt, w) >>> 0,
    cxRot90: (wr, wt, w) => ex.sbp_cx_rot90(wr, wt, w) >>> 0,

    rcylPack: (wr, wt, wb, rho, theta, beta) => ex.sbp_rcyl_pack(wr, wt, wb, rho, theta, beta) >>> 0,
    rcylUnpack: (wr, wt, wb, q) => ({
      rho: ex.sbp_rcyl_rho(wr, wt, wb, q) >>> 0,
      theta: ex.sbp_rcyl_theta(wr, wt, wb, q) >>> 0,
      beta: ex.sbp_rcyl_beta(wr, wt, wb, q) >>> 0,
    }),
    sentinel2Neg: (s) => ex.sbp_sentinel2_neg(s) >>> 0,

    convertFormat: (fromP, toP, w, inv = 0) => ex.sbp_convert_format(fromP, toP, w, inv ? 1 : 0) >>> 0,
    convertOffsetFormat: (fromP, toP, w) => ex.sbp_convert_offset_format(fromP, toP, w) >>> 0,

    batchLineAddMod: (m, mask, a, b) => runBinaryBatch(ex.sbp_batch_line_add_mod, a, b, m, mask),
    batchLineSubMod: (m, mask, a, b) => runBinaryBatch(ex.sbp_batch_line_sub_mod, a, b, m, mask),
    batchUnitMulSat: (preset, a, b, inv = 0) => runBinaryBatch(ex.sbp_batch_unit_mul_sat, a, b, preset, inv ? 1 : 0),
    batchLogOffsetAddSat: (preset, a, b) => runBinaryBatch(ex.sbp_batch_log_offset_add_sat, a, b, preset),
    batchPolarMul: (wr, wt, a, b) => runBinaryBatch(ex.sbp_batch_polar_mul, a, b, wr, wt),
    batchCsdRebase: (preset, mirror, ladderId, input) => runUnaryBatch(ex.sbp_batch_csd_rebase, input, preset, mirror, ladderId),
  });
}
