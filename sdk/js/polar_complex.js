/**
 * Layer 1: Polar, Rebase & Complex Cylinders (N02-N08, P00G, P00J, P00M, P01)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */

import { wlineAdd, wlineSub, wlineReflect } from "./core_bigint.js";

const _polarFormatCache = new Map();

/**
 * Cached frozen descriptor for a BigInt (Wr, Wt) Polar / Complex cylinder format.
 */
export function PolarFormat(Wr, Wt) {
  const nWr = Number(Wr);
  const nWt = Number(Wt);
  const key = `${nWr}:${nWt}`;
  let pf = _polarFormatCache.get(key);
  if (pf) return pf;
  const wr = BigInt(nWr);
  const wt = BigInt(nWt);
  const maskR = (1n << wr) - 1n;
  const maskT = (1n << wt) - 1n;
  pf = Object.freeze({
    Wr: nWr,
    Wt: nWt,
    wr,
    wt,
    maskR,
    maskT,
    maskW: (1n << (wr + wt)) - 1n,
    mr: wr >= 1n ? (1n << (wr - 1n)) : 0n,
    halfTurn: wt >= 1n ? (1n << (wt - 1n)) : 0n,
    quarterTurn: wt >= 2n ? (1n << (wt - 2n)) : 0n,
    maskHi: maskR << wt,
    maskTm1: wt >= 1n ? (1n << (wt - 1n)) - 1n : 0n,
  });
  _polarFormatCache.set(key, pf);
  return pf;
}

/** N02 / N03 / P00G / P00J: Code-Anchored Polar Cylinder (L_rho x S^1_theta). */
export function polarPack(Wr, Wt, rho, theta) {
  const pf = PolarFormat(Wr, Wt);
  return ((BigInt(rho) & pf.maskR) << pf.wt) | (BigInt(theta) & pf.maskT);
}

export function polarUnpack(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  const v = BigInt(w);
  return { rho: (v >> pf.wt) & pf.maskR, theta: v & pf.maskT };
}

/** P00G code-anchored polar multiply: radial mirror Hr = 2^(Wr-1), phase mirror 0. */
export function polarMul(Wr, Wt, w1, w2) {
  const pf = PolarFormat(Wr, Wt);
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineAdd(Wr, pf.mr, a.rho, b.rho), wlineAdd(Wt, 0n, a.theta, b.theta));
}

export function polarDiv(Wr, Wt, w1, w2) {
  const pf = PolarFormat(Wr, Wt);
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineSub(Wr, pf.mr, a.rho, b.rho), wlineSub(Wt, 0n, a.theta, b.theta));
}

/** Componentwise offset sum / diff on (rho, theta) with additive radial mirror M = 0 ((0,0) is additive identity). */
export function polarAdd(Wr, Wt, w1, w2) {
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineAdd(Wr, 0n, a.rho, b.rho), wlineAdd(Wt, 0n, a.theta, b.theta));
}

export function polarSub(Wr, Wt, w1, w2) {
  const a = polarUnpack(Wr, Wt, w1);
  const b = polarUnpack(Wr, Wt, w2);
  return polarPack(Wr, Wt, wlineSub(Wr, 0n, a.rho, b.rho), wlineSub(Wt, 0n, a.theta, b.theta));
}

export function polarConj(Wr, Wt, w) {
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, wlineReflect(Wt, 0n, a.theta));
}

/** P00G / P00J Section 4 code-anchored reciprocal: (2*Hr - rho) mod 2^Wr, (-theta) mod 2^Wt so z * (1/z) == (Hr, 0). */
export function polarRecip(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, wlineReflect(Wr, pf.mr, a.rho), wlineReflect(Wt, 0n, a.theta));
}

export function polarNeg(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, a.theta ^ pf.halfTurn);
}

export function polarRot90(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  const a = polarUnpack(Wr, Wt, w);
  return polarPack(Wr, Wt, a.rho, wlineAdd(Wt, 0n, a.theta, pf.quarterTurn));
}

/**
 * N07_ComplexLine / P00J_PolarMirrorCylinder: 0-carry single-word bitwise complex symmetry group (Z2)^3
 * on the virtual-mirror 1D complex line L_C (|z|=1 between Hr-1 and Hr; real axis between 2^Wt-1 and 0).
 */
export function cxRecip(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  return (BigInt(w) & pf.maskW) ^ pf.maskW;
}

export function cxConj(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  return (BigInt(w) & pf.maskW) ^ pf.maskT;
}

export function cxRad(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  return (BigInt(w) & pf.maskW) ^ pf.maskHi;
}

export function cxNeg(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  return (BigInt(w) & pf.maskW) ^ pf.halfTurn;
}

export function cxImag(Wr, Wt, w) {
  const pf = PolarFormat(Wr, Wt);
  return (BigInt(w) & pf.maskW) ^ pf.maskTm1;
}

export function cxRot90(Wr, Wt, w) {
  return polarRot90(Wr, Wt, w);
}

/**
 * Fluent Polar / Complex SBP Word (L_rho x S^1_theta):
 *   z1.mul(z2) / z1.div(z2) -> polarMul / polarDiv (radial mirror Hr = 2^(Wr-1))
 *   z1.add(z2) / z1.sub(z2) -> polarAdd / polarSub (componentwise offset sum / diff, radial mirror 0)
 *   z.neg() / z.rot90()     -> half-turn negation (-z) / quarter-turn (+90 deg, i*z)
 *   z.conj() / z.recip()    -> code-anchored conjugate & exact inverse (z * z.recip() == 1)
 */
export class SbpPolar {
  constructor(Wr, Wt, bits) {
    const pf = PolarFormat(Wr, Wt);
    this.Wr = Wr;
    this.Wt = Wt;
    this.mask = pf.maskW;
    this.bits = BigInt(bits) & this.mask;
  }
  static from(Wr, Wt, rho, theta) { return new SbpPolar(Wr, Wt, polarPack(Wr, Wt, rho, theta)); }
  unpack()   { return polarUnpack(this.Wr, this.Wt, this.bits); }
  mul(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarMul(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  div(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarDiv(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  add(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarAdd(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  sub(rhs)   { return new SbpPolar(this.Wr, this.Wt, polarSub(this.Wr, this.Wt, this.bits, rhs.bits ?? rhs)); }
  neg()      { return new SbpPolar(this.Wr, this.Wt, polarNeg(this.Wr, this.Wt, this.bits)); }
  rot90()    { return new SbpPolar(this.Wr, this.Wt, polarRot90(this.Wr, this.Wt, this.bits)); }
  conj()     { return new SbpPolar(this.Wr, this.Wt, polarConj(this.Wr, this.Wt, this.bits)); }
  recip()    { return new SbpPolar(this.Wr, this.Wt, polarRecip(this.Wr, this.Wt, this.bits)); }
  equals(o)  { return this.bits === (o.bits ?? BigInt(o)); }
  valueOf()  { return this.bits; }
}

/** N06 / P00M / P01: 3-Lane Rebase Cylinder (L_rho x S^1_theta x L_beta). */
export function rebaseCylPack(Wr, Wt, Wb, rho, theta, beta) {
  const wt = BigInt(Wt), wb = BigInt(Wb);
  const mr = (1n << BigInt(Wr)) - 1n;
  const mt = (1n << wt) - 1n;
  const mb = (1n << wb) - 1n;
  return ((((BigInt(rho) & mr) << wt) | (BigInt(theta) & mt)) << wb) | (BigInt(beta) & mb);
}

export function rebaseCylUnpack(Wr, Wt, Wb, q) {
  const wt = BigInt(Wt), wb = BigInt(Wb);
  const v = BigInt(q);
  return {
    rho: (v >> (wt + wb)) & ((1n << BigInt(Wr)) - 1n),
    theta: (v >> wb) & ((1n << wt) - 1n),
    beta: v & ((1n << wb) - 1n),
  };
}

/** N08: Minimal 2-bit sentinel line (0=zero, 1=-inf, 2=+inf, 3=NaN). */
export function sentinel2Neg(s) {
  const v = BigInt(s) & 3n;
  return (v === 0n || v === 3n) ? v : (3n - v);
}
