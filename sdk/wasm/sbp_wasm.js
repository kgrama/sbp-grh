/**
 * SBP 4/8/16/32-bit Pure-Integer WebAssembly SDK — ES Module Loader (sbp_wasm.js)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly 4, 8, 16, and 32-bit presets only. Zero IEEE floats. Zero host imports. Zero 128-bit math.
 */

import { P06_SCALES, CSD_LADDERS } from "../p06_csd_tables.js";

export const PRESETS = Object.freeze({
  SBP4:  0,
  SBP8:  1,
  SBP16: 2,
  SBP32: 3,
});

export { P06_SCALES, CSD_LADDERS };

export const CLASS_NAMES = Object.freeze([
  "zero", "neg_inf", "finite_neg", "finite_pos", "pos_inf", "nan",
]);

function unpackOp(packed) {
  const v = BigInt.asUintN(64, packed);
  const word = Number(v & 0xFFFFFFFFn) >>> 0;
  const scaleFactor = Number((v >> 32n) & 0xFFFFFFFFn) >>> 0;
  return { word, scaleFactor, rebased: scaleFactor > 1 };
}

function unpackU32Pair(packed) {
  const v = BigInt.asUintN(64, packed);
  const lo = Number(v & 0xFFFFFFFFn) >>> 0;
  const hi = Number((v >> 32n) & 0xFFFFFFFFn) >>> 0;
  return { hi, lo };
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

    // Pure-SBP-word N01-N33 1D Lines (P00F-only, 4/8/16/32-bit, zero IEEE, zero imports)
    wordFromSteps: (p, k) => ex.sbp_word_from_steps(p, BigInt(k)) >>> 0,
    n01NotSign: (p, c) => unpackOp(ex.sbp_n01_not_sign(p, c)),
    n01NotMult: (p, c) => unpackOp(ex.sbp_n01_not_mult(p, c)),
    n01NotMsb: (p, c) => unpackOp(ex.sbp_n01_not_msb(p, c)),
    n01Disp2: (p, c) => unpackOp(ex.sbp_n01_disp2(p, c)),
    n01Chamber2: (p, c) => ex.sbp_n01_chamber2(p, c) >>> 0,
    n01QuarterShift: (p, c) => unpackOp(ex.sbp_n01_quarter_shift(p, c)),
    n01SignedWord: (p, c) => unpackOp(ex.sbp_n01_signed_word(p, c)),
    n01OfSignedWord: (p, k) => unpackOp(ex.sbp_n01_of_signed_word(p, k)),
    n02IsDisk: (p, r) => (ex.sbp_n02_is_disk(p, r) >>> 0) !== 0,
    n02IsExterior: (p, r) => (ex.sbp_n02_is_exterior(p, r) >>> 0) !== 0,
    n02RadRecip: (p, r) => unpackOp(ex.sbp_n02_rad_recip(p, r)),
    n02ScalarToRho: (p, w) => unpackOp(ex.sbp_n02_scalar_to_rho(p, w)),
    n03PhaseRot90: (p, t) => unpackOp(ex.sbp_n03_phase_rot90(p, t)),
    n03PhaseConj: (p, t) => unpackOp(ex.sbp_n03_phase_conj(p, t)),
    n03PhaseNeg: (p, t) => unpackOp(ex.sbp_n03_phase_neg(p, t)),
    n03PhaseImag: (p, t) => unpackOp(ex.sbp_n03_phase_imag(p, t)),
    n03PhaseDisp2: (p, t) => unpackOp(ex.sbp_n03_phase_disp2(p, t)),
    n04GrayNotSign: (p, g) => unpackOp(ex.sbp_n04_gray_not_sign(p, g)),
    n04GrayNotMult: (p, g) => unpackOp(ex.sbp_n04_gray_not_mult(p, g)),
    n04GrayNotMsb: (p, g) => unpackOp(ex.sbp_n04_gray_not_msb(p, g)),
    n04GrayCircleStepXor: (p, t) => unpackOp(ex.sbp_n04_gray_circle_step_xor(p, t)),
    n05Lerp: (p, a, b, n, d) => unpackOp(ex.sbp_n05_lerp(p, a, b, n, d)),
    n05Crebase: (p, m, x, n, d) => unpackOp(ex.sbp_n05_crebase(p, m, x, n, d)),
    n05MobiusUToR: (p, u) => { const r = unpackU32Pair(ex.sbp_n05_mobius_u_to_r(p, u)); return { num: r.hi, den: r.lo }; },
    n06NotRebase: (p, b) => unpackOp(ex.sbp_n06_not_rebase(p, b)),
    n06IsFine: (p, b) => (ex.sbp_n06_is_fine(p, b) >>> 0) !== 0,
    n06IsCoarse: (p, b) => (ex.sbp_n06_is_coarse(p, b) >>> 0) !== 0,
    n06RebaseCompose: (p, b1, b2) => unpackOp(ex.sbp_n06_rebase_compose(p, b1, b2)),
    n06RebaseRatio: (p, b1, b2) => unpackOp(ex.sbp_n06_rebase_ratio(p, b1, b2)),
    n07CxSpiralStep: (wr, wt, w) => ex.sbp_n07_cx_spiral_step(wr, wt, w) >>> 0,
    n07CxGrayRecip: (wr, wt, g) => ex.sbp_n07_cx_gray_recip(wr, wt, g) >>> 0,
    n07CxIsDisk: (wr, wt, w) => (ex.sbp_n07_cx_is_disk(wr, wt, w) >>> 0) !== 0,
    n07CxIsExterior: (wr, wt, w) => (ex.sbp_n07_cx_is_exterior(wr, wt, w) >>> 0) !== 0,
    n07CxIsSentinel: (wr, wt, w) => (ex.sbp_n07_cx_is_sentinel(wr, wt, w) >>> 0) !== 0,
    n08SentNeg: (s) => ex.sbp_n08_sent_neg(s) >>> 0,
    n08SentAdd: (a, b) => ex.sbp_n08_sent_add(a, b) >>> 0,
    n08SentMul: (a, b) => ex.sbp_n08_sent_mul(a, b) >>> 0,
    n08SentRecip: (s) => ex.sbp_n08_sent_recip(s) >>> 0,
    n08SentEmbed: (p, s) => unpackOp(ex.sbp_n08_sent_embed(p, s)),
    n08SentProject: (p, w) => ex.sbp_n08_sent_project(p, w) | 0,
    n09RadialDecay: (p, w, sn, sd) => unpackOp(ex.sbp_n09_radial_decay(p, w, sn, sd)),
    n09aSpf: (p, n) => unpackOp(ex.sbp_n09a_spf(p, n)),
    n09aIsPrime: (p, n) => (ex.sbp_n09a_is_prime(p, n) >>> 0) !== 0,
    n10PhaseOscPolar: (p, rd, sn, sd, tn, td) => { const r = unpackU32Pair(ex.sbp_n10_phase_osc_polar(p, rd, sn, sd, tn, td)); return { rho: r.hi, theta: r.lo }; },
    n11GaussKernel: (p, tn, td, d) => unpackOp(ex.sbp_n11_gauss_kernel(p, tn, td, d)),
    n11GaussTimeMirror: (p, tn, td) => { const r = unpackU32Pair(ex.sbp_n11_gauss_time_mirror(p, tn, td)); return { num: r.hi, den: r.lo }; },
    n12QlegNegOne: (p, pw) => unpackOp(ex.sbp_n12_qleg_neg_one(p, pw)),
    n12Binom: (p, n, k) => unpackOp(ex.sbp_n12_binom(p, n, k)),
    n13Sdiv: (p, a, b) => unpackOp(ex.sbp_n13_sdiv(p, a, b)),
    n13Srem: (p, a, b) => unpackOp(ex.sbp_n13_srem(p, a, b)),
    n13cRamExpPade: (p, u, v, k) => { const r = unpackU32Pair(ex.sbp_n13c_ram_exp_pade(p, u, v, k)); return { num: r.hi, den: r.lo }; },
    n13dPadovan: (p, k) => unpackOp(ex.sbp_n13d_padovan(p, k)),
    n13fCoprimePart: (p, f, m) => unpackOp(ex.sbp_n13f_coprime_part(p, f, m)),
    n13fCoprimeLift: (p, n, f, m) => unpackOp(ex.sbp_n13f_coprime_lift(p, n, f, m)),
    n14DivisorCount: (p, n) => unpackOp(ex.sbp_n14_divisor_count(p, n)),
    n14DivisorSum: (p, n) => unpackOp(ex.sbp_n14_divisor_sum(p, n)),
    n15ChebyshevLcm: (p, x) => unpackOp(ex.sbp_n15_chebyshev_lcm(p, x)),
    n15VonMangoldtSbp: (p, blw, n) => unpackOp(ex.sbp_n15_von_mangoldt_sbp(p, blw, n)),
    n16IsSquarefree: (p, n) => (ex.sbp_n16_is_squarefree(p, n) >>> 0) !== 0,
    n16RadProduct: (p, a, b, c) => unpackOp(ex.sbp_n16_rad_product(p, a, b, c)),
    n18GeomSum: (p, n, x, y) => unpackOp(ex.sbp_n18_geom_sum(p, n, x, y)),
    n19HenselInvStep: (p, a, u, mSq) => unpackOp(ex.sbp_n19_hensel_inv_step(p, a, u, mSq)),
    n19HenselSqrtStep: (p, d, x, u, mSq) => unpackOp(ex.sbp_n19_hensel_sqrt_step(p, d, x, u, mSq)),
    n20Coboundary: (p, m, ch, u) => unpackOp(ex.sbp_n20_coboundary(p, m, ch, u)),
    n20aCup11: (p, m, c2g, c1g, c2h) => unpackOp(ex.sbp_n20a_cup_1_1(p, m, c2g, c1g, c2h)),
    n20aNormSum: (p, m, ch, n) => unpackOp(ex.sbp_n20a_norm_sum(p, m, ch, n)),
    n21UhpCuspSteps: (p, a, b) => unpackOp(ex.sbp_n21_uhp_cusp_steps(p, a, b)),
    n21aEisIsUnit: (p, a, b) => (ex.sbp_n21a_eis_is_unit(p, a, b) >>> 0) !== 0,
    n21aEisMul: (p, xa, xb, ya, yb) => { const r = unpackU32Pair(ex.sbp_n21a_eis_mul(p, xa, xb, ya, yb)); return { a: r.hi, b: r.lo }; },
    n22WalshChar: (p, k, x) => unpackOp(ex.sbp_n22_walsh_char(p, k, x)),
    n22HadamardSequency: (p, k, x) => unpackOp(ex.sbp_n22_hadamard_sequency(p, k, x)),
    n23IdeleInv: (p, a) => unpackOp(ex.sbp_n23_idele_inv(p, a)),
    n23IdeleNorm2: (p, arch, f0, f1) => unpackOp(ex.sbp_n23_idele_norm2(p, arch, f0, f1)),
    n24IdeleEven: (p, w) => unpackOp(ex.sbp_n24_idele_even(p, w)),
    n25RayNorm2: (p, lr, li) => unpackOp(ex.sbp_n25_ray_norm2(p, lr, li)),
    n26Chi5Polar: (p, wt, n) => { const r = unpackOp(ex.sbp_n26_chi5_polar(p, wt, n)); return { isZero: r.scaleFactor !== 0, theta: r.word }; },
    n26Chi5ReIm: (p, n) => { const r = unpackU32Pair(ex.sbp_n26_chi5_reim(p, n)); return { re: r.hi, im: r.lo }; },
    n27CayleyU: (p, a, b) => { const r = unpackU32Pair(ex.sbp_n27_cayley_u(p, a, b)); return { num: r.hi, den: r.lo }; },
    n28PellNorm: (p, d, pw, qw) => unpackOp(ex.sbp_n28_pell_norm(p, d, pw, qw)),
    n28SinhOffset: (p, w) => unpackOp(ex.sbp_n28_sinh_offset(p, w)),
    n28LambertTanhCf: (p, u, v, k) => { const r = unpackU32Pair(ex.sbp_n28_lambert_tanh_cf(p, u, v, k)); return { num: r.hi, den: r.lo }; },
    n28bRamLnRatio: (p, a, b, k) => { const r = unpackU32Pair(ex.sbp_n28b_ram_ln_ratio(p, a, b, k)); return { num: r.hi, den: r.lo }; },
    n29CurveGenus: (p, d) => unpackOp(ex.sbp_n29_curve_genus(p, d)),
    n30AgmGeo: (p, a, b) => unpackOp(ex.sbp_n30_agm_geo(p, a, b)),
    n31Mat2RankMod: (p, pw, a, b, c, d) => ex.sbp_n31_mat2_rank_mod(p, pw, a, b, c, d) >>> 0,
    n32DualReadingStep: (p, st, tg) => unpackOp(ex.sbp_n32_dual_reading_step(p, st, tg)),
    n32GeoReadingStep: (p, st, tg) => unpackOp(ex.sbp_n32_geo_reading_step(p, st, tg)),
    n32LinSolverStep: (p, mn, md, m0, b, x) => unpackOp(ex.sbp_n32_lin_solver_step(p, mn, md, m0, b, x)),
    n32DffSwitchStep: (p, s, sth, m0, b, B, C, xn, xd) => { const r = unpackU32Pair(ex.sbp_n32_dff_switch_step(p, s, sth, m0, b, B, C, xn, xd)); return { num: r.hi, den: r.lo }; },
    n33M2PosDef: (p, g11, g12, g22) => (ex.sbp_n33_m2_pos_def(p, g11, g12, g22) >>> 0) !== 0,
    n33M2ContractNum: (p, g11, g12, g22, t11, t12, t22) => unpackOp(ex.sbp_n33_m2_contract_num(p, g11, g12, g22, t11, t12, t22)),
    n33Einstein4dTrace: (p, r, lam) => unpackOp(ex.sbp_n33_einstein_4d_trace(p, r, lam)),

    // Preserved pre-existing Layer 2/3 Rocq-vector helpers
    zpowMod: (a, k, p) => ex.sbp_zpow_mod(BigInt(a), BigInt(k), BigInt(p)),
    qleg: (p, n) => ex.sbp_qleg(BigInt(p), BigInt(n)) | 0,
    kuttakaGcdVal: (a, b) => ex.sbp_kuttaka_gcd_val(BigInt(a), BigInt(b)),
    modInverse: (a, m) => ex.sbp_mod_inverse(BigInt(a), BigInt(m)),
    vonMangoldtBase: (n) => ex.sbp_von_mangoldt_base(BigInt(n)),
    radical: (n) => ex.sbp_radical(BigInt(n)),
    latticeCovolume2: (a, b, c, d) => ex.sbp_lattice_covolume2(BigInt(a), BigInt(b), BigInt(c), BigInt(d)),
    eisensteinNorm: (a, b) => ex.sbp_eisenstein_norm(BigInt(a), BigInt(b)),
    ellipticDiscriminant: (a, b) => ex.sbp_elliptic_discriminant(BigInt(a), BigInt(b)),
  });
}
