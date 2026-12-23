/**
 * Core BigInt SBP 4-to-64-bit Number System Primitives (ES Module)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Formats, canonical bases, pure unit-offset primitives (P00E/P00F),
 * signed geometric & virtual sign-mirror arithmetic with auto-rebase,
 * mutual format conversion, Gray/Klein mirrors (N01/N04), and SbpWord.
 */

import { sbpToDouble } from "./ieee_bridge.js";

// ============================================================================
// 1. FIXED PRESET FORMATS, CANONICAL BASES & WORD CLASSIFICATION (P74, P00A, P00, P06)
// ============================================================================

export const PRESETS = Object.freeze({
  SBP4:  Object.freeze({ name: "SBP4",  width: 4,  idxBits: 2,  linBits: 2  }),
  SBP6:  Object.freeze({ name: "SBP6",  width: 6,  idxBits: 2,  linBits: 4  }),
  SBP8:  Object.freeze({ name: "SBP8",  width: 8,  idxBits: 3,  linBits: 5  }),
  SBP16: Object.freeze({ name: "SBP16", width: 16, idxBits: 5,  linBits: 11 }),
  SBP32: Object.freeze({ name: "SBP32", width: 32, idxBits: 9,  linBits: 23 }),
  SBP48: Object.freeze({ name: "SBP48", width: 48, idxBits: 12, linBits: 36 }),
  SBP64: Object.freeze({ name: "SBP64", width: 64, idxBits: 16, linBits: 48 }),
});

/** Frozen enum of SBP word classifications. */
export const WORD_CLASS = Object.freeze({
  ZERO:       "zero",
  NEG_INF:    "neg_inf",
  POS_INF:    "pos_inf",
  NAN:        "nan",
  FINITE_POS: "finite_pos",
  FINITE_NEG: "finite_neg",
});

const LN_SILVER     = Math.log(1 + Math.SQRT2);
const LN_PLASTIC    = Math.log(1.32471795724474602596);
const LN_TRIBONACCI = Math.log(1.83928675521416113255);
const LN_LIGHT_MS   = Math.log(299792.458);
const LN_AVOGADRO   = Math.log(6.02214076e23);
const LN_INV_ALPHA  = Math.log(137.035999177);

export const BASES = Object.freeze({
  E:          Object.freeze({ name: "e",          scaleNum: 1n,                scaleDen: 1n,               lnBase: 1.0 }),
  TWO:        Object.freeze({ name: "2",          scaleNum: 693147180559945n,  scaleDen: 1000000000000000n, lnBase: Math.LN2 }),
  TEN:        Object.freeze({ name: "10",         scaleNum: 2302585092994046n, scaleDen: 1000000000000000n, lnBase: Math.LN10 }),
  PI:         Object.freeze({ name: "pi",         scaleNum: 1144729885849400n, scaleDen: 1000000000000000n, lnBase: Math.log(Math.PI) }),
  PHI:        Object.freeze({ name: "phi",        scaleNum: 481211825059603n,  scaleDen: 1000000000000000n, lnBase: Math.log((1 + Math.sqrt(5)) / 2) }),
  SQRT2:      Object.freeze({ name: "sqrt2",      scaleNum: 346573590279973n,  scaleDen: 1000000000000000n, lnBase: Math.LN2 / 2 }),
  SILVER:     Object.freeze({ name: "silver",     scaleNum: 881373587019543n,  scaleDen: 1000000000000000n, lnBase: LN_SILVER }),
  PLASTIC:    Object.freeze({ name: "plastic",    scaleNum: 281199574322962n,  scaleDen: 1000000000000000n, lnBase: LN_PLASTIC }),
  TRIBONACCI: Object.freeze({ name: "tribonacci", scaleNum: 609377863435976n,  scaleDen: 1000000000000000n, lnBase: LN_TRIBONACCI }),
  LIGHT_MS:   Object.freeze({ name: "light_ms",   scaleNum: 1261084567063196n, scaleDen: 100000000000000n,  lnBase: LN_LIGHT_MS }),
  AVOGADRO:   Object.freeze({ name: "avogadro",   scaleNum: 5475479100511505n, scaleDen: 100000000000000n,  lnBase: LN_AVOGADRO }),
  INV_ALPHA:  Object.freeze({ name: "inv_alpha",  scaleNum: 4920243658572688n, scaleDen: 1000000000000000n, lnBase: LN_INV_ALPHA }),
  ALPHA:      Object.freeze({ name: "alpha",      scaleNum: -4920243658572688n, scaleDen: 1000000000000000n, lnBase: -LN_INV_ALPHA }),
});

/** Exact BigInt absolute value. */
export function absBig(x) { return x < 0n ? -x : x; }

function gcdBig(a, b) {
  let x = absBig(a), y = absBig(b);
  while (y !== 0n) { const t = x % y; x = y; y = t; }
  return x === 0n ? 1n : x;
}

/**
 * Normalize a base descriptor to reduced rational form with positive denominator.
 * On zero or null scaleDen, canonically falls back to BASES.E ("e", 1/1, lnBase=1.0).
 */
export function normalizeBase(base = BASES.E) {
  if (!base || base.scaleDen === null) return BASES.E;
  let num = BigInt(base.scaleNum ?? 1n);
  let den = BigInt(base.scaleDen ?? 1n);
  if (den === 0n) return BASES.E;
  if (den < 0n) { num = -num; den = -den; }
  const g = gcdBig(num, den);
  num /= g;
  den /= g;
  const lnBase = typeof base.lnBase === "number" ? base.lnBase : Number(num) / Number(den);
  return Object.freeze({
    name: base.name ?? "generic",
    scaleNum: num,
    scaleDen: den,
    lnBase,
  });
}

export function scaleBase(base, k) {
  const K = BigInt(k);
  if (K === 1n) return normalizeBase(base);
  const b = normalizeBase(base);
  return normalizeBase({
    name: `${b.name}^${K}`,
    scaleNum: b.scaleNum * K,
    scaleDen: b.scaleDen,
    lnBase: b.lnBase * Number(K),
  });
}

/**
 * Create a base-agnostic SBP format descriptor from a preset name or object.
 * @param {string|object} presetName - One of SBP4, SBP6, SBP8, SBP16, SBP32, SBP48, SBP64
 * @param {object} [base] - Base descriptor { name, scaleNum, scaleDen, lnBase }
 */
export function makeFormat(presetName, base = BASES.E) {
  const p = typeof presetName === "string" ? PRESETS[presetName] : presetName;
  if (!p || typeof p.width !== "number") throw new Error(`Unknown SBP preset: ${presetName}`);
  const W = BigInt(p.width);
  const I = BigInt(p.idxBits);
  const L = BigInt(p.linBits);
  const rdx = 1n << L;
  const half = 1n << (I - 1n);
  const quarter = 1n << (I - 2n);
  const span = 1n << I;
  const full = 1n << W;
  const mask = full - 1n;
  const msb = 1n << (W - 1n);
  const one = (half + quarter) * rdx; // 0xC0..0 at every width
  const negOne = full - 1n - one;     // 0x3F..F at every width
  return Object.freeze({
    name: p.name,
    width: p.width,
    idxBits: p.idxBits,
    linBits: p.linBits,
    W, I, L,
    rdx, half, quarter, span, full, mask, msb,
    zero: 0n,
    negInf: 1n,
    largestNeg: 2n,
    smallestNeg: msb - 1n,
    smallestPos: msb,
    largestPos: full - 3n,
    posInf: full - 2n,
    nan: full - 1n,
    one,
    negOne,
    base: normalizeBase(base),
  });
}

export function scaleFormat(fmt, k) {
  const K = BigInt(k);
  if (K === 1n) return fmt;
  return makeFormat(fmt, scaleBase(fmt.base, K));
}

export function packWord(fmt, idx, lin) {
  return ((BigInt(idx) << fmt.L) | (BigInt(lin) & (fmt.rdx - 1n))) & fmt.mask;
}

export function wordIdx(fmt, w) {
  return (BigInt(w) & fmt.mask) >> fmt.L;
}

export function wordLin(fmt, w) {
  return BigInt(w) & (fmt.rdx - 1n);
}

export function classify(fmt, w) {
  const c = BigInt(w) & fmt.mask;
  if (c === fmt.zero) return WORD_CLASS.ZERO;
  if (c === fmt.negInf) return WORD_CLASS.NEG_INF;
  if (c === fmt.posInf) return WORD_CLASS.POS_INF;
  if (c === fmt.nan) return WORD_CLASS.NAN;
  return c >= fmt.msb ? WORD_CLASS.FINITE_POS : WORD_CLASS.FINITE_NEG;
}

/** Map a sentinel WORD_CLASS to the destination format's sentinel word, or null if finite. */
export function mapSentinel(cls, toFmt) {
  switch (cls) {
    case WORD_CLASS.ZERO: return toFmt.zero;
    case WORD_CLASS.NEG_INF: return toFmt.negInf;
    case WORD_CLASS.POS_INF: return toFmt.posInf;
    case WORD_CLASS.NAN: return toFmt.nan;
    default: return null;
  }
}

export function isSentinel(fmt, w) {
  return mapSentinel(classify(fmt, w), fmt) !== null;
}

export function signByPosition(fmt, w) {
  return (BigInt(w) & fmt.mask) >= fmt.msb;
}

/** P00_NumberLine.sbp_neg: sentinel-safe one's complement across virtual sign mirror. */
export function sbpNeg(fmt, w) {
  const c = BigInt(w) & fmt.mask;
  if (c === fmt.zero || c === fmt.nan) return c;
  return fmt.full - 1n - c;
}

/** Euclidean modulo returning [0, N). */
export function modEuc(a, n) {
  const A = BigInt(a), N = BigInt(n);
  const r = A % N;
  return r < 0n ? r + N : r;
}

/** Exact Rocq Z.div floor division (toward -infinity), used by P06/P88 rebase ladders. */
export function floorDiv(num, den) {
  let n = BigInt(num), d = BigInt(den);
  if (d === 0n) throw new RangeError("division by zero");
  if (d < 0n) { n = -n; d = -d; }
  if (n >= 0n) return n / d;
  return -(((-n) + d - 1n) / d);
}

/** Symmetric round-half-away-from-zero rational rounding (preserves op(1/x) == 1/op(x)). */
export function roundHalfAway(num, den) {
  let n = BigInt(num), d = BigInt(den);
  if (d === 0n) throw new RangeError("division by zero");
  if (d < 0n) { n = -n; d = -d; }
  const neg = n < 0n;
  const an = neg ? -n : n;
  const q = an / d;
  const r = an % d;
  const res = 2n * r >= d ? q + 1n : q;
  return neg ? -res : res;
}

function makeOpResult(fmt, word, scaleFactor = 1n) {
  const w = BigInt(word) & fmt.mask;
  const sf = BigInt(scaleFactor);
  return Object.freeze({
    fmt,
    base: fmt.base,
    word: w,
    scaleFactor: sf,
    rebased: sf > 1n,
    valueOf() { return w; },
  });
}

// ============================================================================
// 2. CORE UNIT-OFFSET PRIMITIVES (P00E_NumberLineOps & P00F_TwoReadings)
// ============================================================================

/** P00E.line_add M p q = p + q - M */
export function lineAdd(M, p, q) {
  return BigInt(p) + BigInt(q) - BigInt(M);
}

/** P00E.line_sub M p q = p - q + M */
export function lineSub(M, p, q) {
  return BigInt(p) - BigInt(q) + BigInt(M);
}

/** P00E.line_reflect M p = 2*M - p */
export function lineReflect(M, p) {
  return 2n * BigInt(M) - BigInt(p);
}

/** P00E.line_scale M n p = n*p - (n - 1)*M */
export function lineScale(M, n, p) {
  const N = BigInt(n);
  return N * BigInt(p) - (N - 1n) * BigInt(M);
}

/** P00E.line_remap M f p = M + f(p - M) */
export function lineRemap(M, f, p) {
  const m = BigInt(M);
  return m + BigInt(f(BigInt(p) - m));
}

/** P00E.line_integrate p k = p + k */
export function lineIntegrate(p, k) {
  return BigInt(p) + BigInt(k);
}

/** P00E.line_sum ds = sum(ds) */
export function lineSum(ds) {
  let acc = 0n;
  for (const d of ds) acc += BigInt(d);
  return acc;
}

/** Modular wrapped P00E ops on a ring of size N. */
export function lineAddMod(M, N, p, q) {
  return modEuc(lineAdd(M, p, q), N);
}

export function lineSubMod(M, N, p, q) {
  return modEuc(lineSub(M, p, q), N);
}

export function lineReflectMod(M, N, p) {
  return modEuc(lineReflect(M, p), N);
}

/** Width-tiered raw modular ring kernels. */
export function lineAddU32(M, mask, p, q)  { return ((p + q - M) & mask) >>> 0; }
export function lineSubU32(M, mask, p, q)  { return ((p - q + M) & mask) >>> 0; }
export function lineReflectU32(M, mask, p) { return ((2 * M - p) & mask) >>> 0; }
export function lineAddU64(M, mask, p, q)  { return BigInt.asUintN(64, p + q - M) & mask; }
export function lineSubU64(M, mask, p, q)  { return BigInt.asUintN(64, p - q + M) & mask; }
export function lineReflectU64(M, mask, p) { return BigInt.asUintN(64, 2n * M - p) & mask; }

const mask32 = (bits) => (bits >= 32 ? 0xFFFFFFFF : ((1 << bits) >>> 0) - 1);

export function wlineAdd(bits, M, a, b) {
  bits = Number(bits);
  if (bits < 32) return BigInt(lineAddU32(Number(M), mask32(bits), Number(a), Number(b)));
  if (bits < 64) return lineAddU64(BigInt(M), (1n << BigInt(bits)) - 1n, BigInt(a), BigInt(b));
  return lineAddMod(M, 1n << 64n, a, b);
}
export function wlineSub(bits, M, a, b) {
  bits = Number(bits);
  if (bits < 32) return BigInt(lineSubU32(Number(M), mask32(bits), Number(a), Number(b)));
  if (bits < 64) return lineSubU64(BigInt(M), (1n << BigInt(bits)) - 1n, BigInt(a), BigInt(b));
  return lineSubMod(M, 1n << 64n, a, b);
}
export function wlineReflect(bits, M, a) {
  bits = Number(bits);
  if (bits < 32) return BigInt(lineReflectU32(Number(M), mask32(bits), Number(a)));
  if (bits < 64) return lineReflectU64(BigInt(M), (1n << BigInt(bits)) - 1n, BigInt(a));
  return lineReflectMod(M, 1n << 64n, a);
}

/** Array forms: Uint32Array words for widths below 32, BigUint64Array words for widths 32 and 48. */
export function lineAddU32N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; return out; }
export function lineSubU32N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; return out; }
export function lineAddU64N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] + b[i] - M) & mask; return out; }
export function lineSubU64N(M, mask, a, b, out) { for (let i = 0; i < out.length; i++) out[i] = (a[i] - b[i] + M) & mask; return out; }

/** P00E.het_prod: two-lane offset product. */
export function hetProd(Ma, Mb, a1, b1, a2, b2) {
  return [lineAdd(Ma, a1, a2), lineAdd(Mb, b1, b2)];
}

/** P00E.het_sum: offset sum with remap. */
export function hetSum(M, remap, a, b) {
  return lineAdd(M, a, lineRemap(M, remap, b));
}

function ceilDivBig(num, den) {
  return num === 0n ? 0n : (num + den - 1n) / den;
}

export function clampPosRail(fmt, target, resNeg, invBase = fmt.base.scaleNum < 0n) {
  let posOut;
  if (target < fmt.smallestPos) {
    posOut = invBase ? fmt.posInf : fmt.zero;
  } else if (target > fmt.largestPos) {
    posOut = invBase ? fmt.zero : fmt.posInf;
  } else {
    posOut = target;
  }
  return resNeg ? sbpNeg(fmt, posOut) : posOut;
}

function rebaseDisp(fmt, d, maxD) {
  const k = ceilDivBig(absBig(d), maxD);
  return { outFmt: scaleFormat(fmt, k), dReb: roundHalfAway(d, k), k };
}

function recoverPosDisp(fmt, d, resNeg) {
  const rawPos = fmt.one + d;
  if (rawPos >= fmt.smallestPos && rawPos <= fmt.largestPos) {
    return makeOpResult(fmt, resNeg ? sbpNeg(fmt, rawPos) : rawPos, 1n);
  }
  const maxD = d > 0n ? (fmt.largestPos - fmt.one) : (fmt.one - fmt.smallestPos);
  const { outFmt, dReb, k } = rebaseDisp(fmt, d, maxD);
  const posWord = outFmt.one + dReb;
  return makeOpResult(outFmt, resNeg ? sbpNeg(outFmt, posWord) : posWord, k);
}

function resolveGeoMulSentinel(fmt, A, B) {
  if (A === fmt.nan || B === fmt.nan) return fmt.nan;
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  const aZero = A === fmt.zero;
  const bZero = B === fmt.zero;
  if ((aZero && bInf) || (aInf && bZero)) return fmt.nan;
  if (aZero || bZero) return fmt.zero;
  if (aInf || bInf) return (A < fmt.msb) !== (B < fmt.msb) ? fmt.negInf : fmt.posInf;
  return null;
}

function resolveGeoDivSentinel(fmt, A, B) {
  if (A === fmt.nan || B === fmt.nan) return fmt.nan;
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  const aZero = A === fmt.zero;
  const bZero = B === fmt.zero;
  if ((aZero && bZero) || (aInf && bInf)) return fmt.nan;
  if (bZero) return A < fmt.msb ? fmt.negInf : fmt.posInf;
  if (aZero || bInf) return fmt.zero;
  if (aInf) return (A < fmt.msb) !== (B < fmt.msb) ? fmt.negInf : fmt.posInf;
  return null;
}

function finiteGeoDisp(fmt, A, B) {
  const negA = A < fmt.msb;
  const negB = B < fmt.msb;
  const posA = negA ? sbpNeg(fmt, A) : A;
  const posB = negB ? sbpNeg(fmt, B) : B;
  return { da: posA - fmt.one, db: posB - fmt.one, resNeg: negA !== negB };
}

const GEO_REBASE_POLICY = Object.freeze({
  sentinel: (fmt, w) => makeOpResult(fmt, w, 1n),
  finish: (fmt, disp, resNeg) => recoverPosDisp(fmt, disp, resNeg),
});

const GEO_SAT_POLICY = Object.freeze({
  sentinel: (_fmt, w) => w,
  finish: (fmt, disp, resNeg) => clampPosRail(fmt, fmt.one + disp, resNeg),
});

function applyGeoMul(fmt, a, b, policy) {
  const A = BigInt(a) & fmt.mask;
  const B = BigInt(b) & fmt.mask;
  const sent = resolveGeoMulSentinel(fmt, A, B);
  if (sent !== null) return policy.sentinel(fmt, sent);
  const { da, db, resNeg } = finiteGeoDisp(fmt, A, B);
  return policy.finish(fmt, da + db, resNeg);
}

function applyGeoDiv(fmt, a, b, policy) {
  const A = BigInt(a) & fmt.mask;
  const B = BigInt(b) & fmt.mask;
  const sent = resolveGeoDivSentinel(fmt, A, B);
  if (sent !== null) return policy.sentinel(fmt, sent);
  const { da, db, resNeg } = finiteGeoDisp(fmt, A, B);
  return policy.finish(fmt, da - db, resNeg);
}

/**
 * Signed, sentinel-aware geometric unit-offset multiplication & division (mirror = fmt.one, P00 & P00F):
 * - unitMul / unitDiv: auto-rebase (B -> B^k) on out-of-range carries.
 * - unitMulSat / unitDivSat: fixed-base saturating variants returning a bare BigInt word.
 */
export function unitMul(fmt, a, b)    { return applyGeoMul(fmt, a, b, GEO_REBASE_POLICY); }
export function unitMulSat(fmt, a, b) { return applyGeoMul(fmt, a, b, GEO_SAT_POLICY); }
export function unitDiv(fmt, a, b)    { return applyGeoDiv(fmt, a, b, GEO_REBASE_POLICY); }
export function unitDivSat(fmt, a, b) { return applyGeoDiv(fmt, a, b, GEO_SAT_POLICY); }

/** Signed, sentinel-aware geometric reciprocal 1/a (auto-rebases extreme sub-unit codes [MSB..MSB+2]). */
export function unitRecip(fmt, a)    { return unitDiv(fmt, fmt.one, a); }
export function unitRecipSat(fmt, a) { return unitDivSat(fmt, fmt.one, a); }

function resolveOffsetSentinel(fmt, A, B) {
  if (A === fmt.nan || B === fmt.nan) return fmt.nan;
  const aInf = A === fmt.posInf || A === fmt.negInf;
  const bInf = B === fmt.posInf || B === fmt.negInf;
  if (aInf && bInf) return A === B ? A : fmt.nan;
  if (aInf) return A;
  if (bInf) return B;
  if (A === fmt.zero) return B;
  if (B === fmt.zero) return A;
  return null;
}

function recoverOffsetOverflow(fmt, raw) {
  const mpPos = fmt.msb;
  const mpNeg = fmt.msb - 1n;
  const resNeg = raw < fmt.largestNeg;
  const dRes = resNeg ? (mpNeg - raw) : (raw - mpPos);
  const maxD = fmt.largestPos - mpPos;
  const { outFmt, dReb, k } = rebaseDisp(fmt, dRes, maxD);
  return makeOpResult(outFmt, resNeg ? (mpNeg - dReb) : (mpPos + dReb), k);
}

// Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (sameSign ^ carry)
function applyLogOffsetAdd(fmt, a, b, onInRange, onOverflow) {
  const A = BigInt(a) & fmt.mask;
  const B = BigInt(b) & fmt.mask;
  const sent = resolveOffsetSentinel(fmt, A, B);
  if (sent !== null) return onInRange(fmt, sent);
  const sum = A + B;
  if (sum === fmt.mask) return onInRange(fmt, fmt.zero);
  const mpPos = fmt.msb;
  const sameSign = ((A ^ B) & mpPos) === 0n;
  const carry = sum > fmt.mask;
  const raw = sum - mpPos + (sameSign !== carry ? 1n : 0n);
  if (raw >= fmt.largestNeg && raw <= fmt.largestPos) return onInRange(fmt, raw);
  return onOverflow(fmt, raw);
}

/**
 * Virtual sign-mirror offset sum & difference (P00F.virtual_sign_mirror_four_cases, flanks mp_pos=MSB, mp_neg=MSB-1):
 * - Exact O(1) opposite-sign cancellation to 0 (A + sbpNeg(A) = 0, A - A = 0)
 * - Sentinel propagation & automatic overflow-recovery rebase (B -> B^k) when da + db > largestPos - MSB
 */
export function logOffsetAdd(fmt, a, b) {
  return applyLogOffsetAdd(fmt, a, b, (f, w) => makeOpResult(f, w, 1n), recoverOffsetOverflow);
}

export function logOffsetAddSat(fmt, a, b) {
  return applyLogOffsetAdd(fmt, a, b, (_f, w) => w, (f, raw) => (raw < f.largestNeg ? f.negInf : f.posInf));
}

export function logOffsetNeg(fmt, a) {
  return sbpNeg(fmt, a);
}

export function logOffsetSub(fmt, a, b) {
  return logOffsetAdd(fmt, a, sbpNeg(fmt, b));
}

export function logOffsetSubSat(fmt, a, b) {
  return logOffsetAddSat(fmt, a, sbpNeg(fmt, b));
}

// ============================================================================
// 2b. FLUENT SBP WORD VALUE TYPE & FORMAT CONVERSION
// ============================================================================

/**
 * Mutual SBP-to-SBP geometric format conversion (around 1.0 mirror, symmetric roundHalfAway, handles lnBase < 0).
 */
export function convertFormat(fromFmt, toFmt, w) {
  const cls = classify(fromFmt, w);
  const sent = mapSentinel(cls, toFmt);
  if (sent !== null) return sent;
  const neg = cls === WORD_CLASS.FINITE_NEG;
  const posW = neg ? sbpNeg(fromFmt, w) : (BigInt(w) & fromFmt.mask);
  const d = posW - fromFmt.one;
  const num = d * toFmt.rdx * fromFmt.base.scaleNum * toFmt.base.scaleDen;
  const den = fromFmt.rdx * fromFmt.base.scaleDen * toFmt.base.scaleNum;
  const dTo = roundHalfAway(num, den);
  return clampPosRail(toFmt, toFmt.one + dTo, neg);
}

/**
 * Mutual SBP-to-SBP linear/offset-reading format conversion (around virtual sign-mirror flanks mp_pos=MSB, mp_neg=MSB-1).
 */
export function convertOffsetFormat(fromFmt, toFmt, w) {
  const cls = classify(fromFmt, w);
  const sent = mapSentinel(cls, toFmt);
  if (sent !== null) return sent;
  let neg = cls === WORD_CLASS.FINITE_NEG;
  const c = BigInt(w) & fromFmt.mask;
  const d = neg ? ((fromFmt.msb - 1n) - c) : (c - fromFmt.msb);
  if ((fromFmt.base.scaleNum < 0n) !== (toFmt.base.scaleNum < 0n)) neg = !neg;
  const num = d * toFmt.rdx * absBig(fromFmt.base.scaleNum) * toFmt.base.scaleDen;
  const den = fromFmt.rdx * fromFmt.base.scaleDen * absBig(toFmt.base.scaleNum);
  const dTo = roundHalfAway(num, den);
  const maxD = toFmt.largestPos - toFmt.msb;
  if (dTo > maxD) return neg ? toFmt.negInf : toFmt.posInf;
  return neg ? ((toFmt.msb - 1n) - dTo) : (toFmt.msb + dTo);
}

function sameFormatScale(f1, f2) {
  return f1.width === f2.width &&
    f1.idxBits === f2.idxBits &&
    f1.base.scaleNum * f2.base.scaleDen === f2.base.scaleNum * f1.base.scaleDen;
}

function chooseWiderFormat(f1, f2) {
  if (f1.width !== f2.width) return f1.width > f2.width ? f1 : f2;
  const span1 = absBig(f1.base.scaleNum) * f2.base.scaleDen * f1.quarter;
  const span2 = absBig(f2.base.scaleNum) * f1.base.scaleDen * f2.quarter;
  return span1 >= span2 ? f1 : f2;
}

/**
 * Fluent SBP Word value type carrying its active (fmt, bits) across auto-rebases:
 *   a.add(b) / a.sub(b) -> P00F virtual sign-mirror offset sum / diff (auto-rebasing)
 *   a.mul(b) / a.div(b) -> P00F geometric 1.0-mirror product / quotient (auto-rebasing)
 *   a.neg()             -> sentinel-safe sign-mirror negation (sbpNeg)
 *   a.recip()           -> geometric reciprocal (auto-rebasing)
 */
export class SbpWord {
  constructor(fmt, bits) {
    this.fmt = fmt;
    this.bits = BigInt(bits) & fmt.mask;
  }
  static _alignWith(lhs, rhs, convert) {
    if (!(rhs instanceof SbpWord)) return [lhs.fmt, lhs.bits, BigInt(rhs) & lhs.fmt.mask];
    if (sameFormatScale(lhs.fmt, rhs.fmt)) return [lhs.fmt, lhs.bits, rhs.bits];
    const common = chooseWiderFormat(lhs.fmt, rhs.fmt);
    const a = sameFormatScale(lhs.fmt, common) ? lhs.bits : convert(lhs.fmt, common, lhs.bits);
    const b = sameFormatScale(rhs.fmt, common) ? rhs.bits : convert(rhs.fmt, common, rhs.bits);
    return [common, a, b];
  }
  static _alignGeo(lhs, rhs) { return SbpWord._alignWith(lhs, rhs, convertFormat); }
  static _alignOff(lhs, rhs) { return SbpWord._alignWith(lhs, rhs, convertOffsetFormat); }
  add(rhs) {
    const [f, a, b] = SbpWord._alignOff(this, rhs);
    const r = logOffsetAdd(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  sub(rhs) {
    const [f, a, b] = SbpWord._alignOff(this, rhs);
    const r = logOffsetSub(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  mul(rhs) {
    const [f, a, b] = SbpWord._alignGeo(this, rhs);
    const r = unitMul(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  div(rhs) {
    const [f, a, b] = SbpWord._alignGeo(this, rhs);
    const r = unitDiv(f, a, b);
    return new SbpWord(r.fmt, r.word);
  }
  neg()      { return new SbpWord(this.fmt, sbpNeg(this.fmt, this.bits)); }
  recip()    { const r = unitRecip(this.fmt, this.bits); return new SbpWord(r.fmt, r.word); }
  gray()     { return new SbpWord(this.fmt, grayEncode(this.bits)); }
  toDouble() { return sbpToDouble(this.fmt, this.bits, this.fmt.base.lnBase); }
  _equalsWith(o, align) {
    if (!(o instanceof SbpWord)) return this.bits === BigInt(o);
    const [, a, b] = align(this, o);
    return a === b;
  }
  /** Geometric-domain equality (aligns via convertFormat around 1.0). */
  equalsGeo(o)    { return this._equalsWith(o, SbpWord._alignGeo); }
  /** Virtual sign-mirror offset equality (aligns via convertOffsetFormat around MSB). */
  equalsOffset(o) { return this._equalsWith(o, SbpWord._alignOff); }
  /** Alias for equalsGeo(o) (geometric-domain equality). */
  equals(o)       { return this.equalsGeo(o); }
  valueOf() { return this.bits; }
}

/** Rebase transport between bases (P00M / N06 / P06 / P88): exact Rocq Z.div floor scaling about mirror M. */
export function rebaseWord(M, p, fromBase, toBase) {
  const num = BigInt(fromBase.scaleNum) * BigInt(toBase.scaleDen);
  const den = BigInt(fromBase.scaleDen) * BigInt(toBase.scaleNum);
  return lineRemap(M, (d) => floorDiv(d * num, den), p);
}

/**
 * Overflow Recovery Rebase: computes raw line op around mirror M and, if outside [lo, hi],
 * scales the base by the minimal integer k >= 2 so M + roundHalfAway(raw - M, k) fits cleanly.
 */
export function overflowRecoverOp(fmt, M, raw, lo = fmt.largestNeg, hi = fmt.largestPos) {
  const m = BigInt(M);
  const r = BigInt(raw);
  if (r >= lo && r <= hi) return makeOpResult(fmt, r, 1n);
  const d = r - m;
  const maxD = d > 0n ? (hi - m) : (m - lo);
  const { outFmt, dReb, k } = rebaseDisp(fmt, d, maxD);
  return makeOpResult(outFmt, m + dReb, k);
}

export function overflowRecoverAdd(fmt, M, a, b) {
  const lo = BigInt(M) >= fmt.msb ? fmt.smallestPos : fmt.largestNeg;
  return overflowRecoverOp(fmt, M, lineAdd(M, a, b), lo, fmt.largestPos);
}

export function overflowRecoverSub(fmt, M, a, b) {
  const lo = BigInt(M) >= fmt.msb ? fmt.smallestPos : fmt.largestNeg;
  return overflowRecoverOp(fmt, M, lineSub(M, a, b), lo, fmt.largestPos);
}

/** N04 / P00C / P00D: Gray code bijection & Gray offset adder. */
export function grayEncode(x) {
  const v = BigInt(x);
  return v ^ (v >> 1n);
}

export function grayDecode(g) {
  let v = BigInt(g);
  let x = v;
  while ((v >>= 1n) > 0n) x ^= v;
  return x;
}

export function grayLineAdd(M, ga, gb) {
  return grayEncode(lineAdd(M, grayDecode(ga), grayDecode(gb)));
}

export function grayLineSub(M, ga, gb) {
  return grayEncode(lineSub(M, grayDecode(ga), grayDecode(gb)));
}

/**
 * N01_SignMirrorLine.sbp_not_klein_four_group: commuting (Z2 x Z2) bitwise NOT Klein four-group:
 * - flipSign -> not_sign W (XOR all W bits [W-1:0])
 * - flipUnit -> not_mult W (XOR sub-MSB bits [W-2:0], preserving MSB)
 * - both     -> not_msb  W (XOR MSB [W-1] only)
 */
export function kleinMirror(fmt, w, flipSign, flipUnit) {
  let c = BigInt(w) & fmt.mask;
  if (flipSign) c ^= fmt.mask;
  if (flipUnit) c ^= (fmt.msb - 1n);
  return c;
}
