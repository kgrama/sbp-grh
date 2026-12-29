/*
 * sbp_micro.js — Exact JS/ES Module mirror of sdk/c/sbp_micro.h
 *
 * Zero dependencies, zero float, zero BigInt.
 * Matches every sbp_u_* function in sdk/c/sbp_micro.h bit-for-bit:
 *   - engine/P00F_TwoReadings.v         (virtual sign mirror, ONE/MSB switch)
 *   - engine/P00J_PolarMirrorCylinder.v (wrap-free Polar8/Polar16 S^1)
 *   - engine/P07J_SuperblockScale.v     (relative-scale delta alignment)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */

export const SBP_U8_MSB   = 0x80;
export const SBP_U8_ONE   = 0xC0;
export const SBP_U8_Q     = 0x40;
export const SBP_U8_MASK  = 0xFF;
export const SBP_U8_TOP   = 0xFD;

export const SBP_U16_MSB  = 0x8000;
export const SBP_U16_ONE  = 0xC000;
export const SBP_U16_Q    = 0x4000;
export const SBP_U16_MASK = 0xFFFF;
export const SBP_U16_TOP  = 0xFFFD;

export const sbp_u_fmt8  = () => ({ msb: SBP_U8_MSB,  one: SBP_U8_ONE,  q: SBP_U8_Q,  mask: SBP_U8_MASK,  top: SBP_U8_TOP });
export const sbp_u_fmt16 = () => ({ msb: SBP_U16_MSB, one: SBP_U16_ONE, q: SBP_U16_Q, mask: SBP_U16_MASK, top: SBP_U16_TOP });

export const sbp_u_is_sentinel = (f, w) => (w <= 1 || w > f.top) ? 1 : 0;

/* Explicit P00F reading switches (MSB <-> ONE) */
export const sbp_u_off_to_geo = (f, a) => (a + (f.one - f.msb)) | 0;
export const sbp_u_geo_to_off = (f, a) => (a - (f.one - f.msb)) | 0;

/* Superblock-scale delta alignment (P07J_SuperblockScale.v) */
export const sbp_u_align_delta = (d, s_from, s_to, q) => (d + (s_from - s_to) * q) | 0;

export function sbp_u_rebase(f, raw, lo, hi, betaRef) {
  const step = f.q | 0;
  let r = raw | 0;
  while (r > hi) { r = (r - step) | 0; if (betaRef) betaRef.beta = (betaRef.beta + 1) | 0; }
  while (r < lo) { r = (r + step) | 0; if (betaRef) betaRef.beta = (betaRef.beta - 1) | 0; }
  return r & 0xFFFF;
}

/* Linear reading ops (exact P00F virtual sign mirror +0=msb, -0=msb-1) */
export const sbp_u_lin_disp = (f, a) => (a < f.msb ? (a + 1 - f.msb) : (a - f.msb)) | 0;
export const sbp_u_lin_neg  = (f, a) => sbp_u_is_sentinel(f, a) ? a : ((f.mask - a) & 0xFFFF);

export function sbp_u_lin_add(f, a, b, betaRef) {
  const d = (sbp_u_lin_disp(f, a) + sbp_u_lin_disp(f, b)) | 0;
  const raw = d < 0 ? ((f.msb - 1 + d) | 0) : ((f.msb + d) | 0);
  return sbp_u_rebase(f, raw, 2, f.top, betaRef);
}

export function sbp_u_lin_sub(f, a, b, betaRef) {
  const d = (sbp_u_lin_disp(f, a) - sbp_u_lin_disp(f, b)) | 0;
  const raw = d < 0 ? ((f.msb - 1 + d) | 0) : ((f.msb + d) | 0);
  return sbp_u_rebase(f, raw, 2, f.top, betaRef);
}

/* Geometric reading ops (sign-fold + add/sub around ONE + XNOR restore) */
export function sbp_u_geo_mul(f, a, b, betaRef) {
  if (a === f.mask || b === f.mask) return f.mask;
  if (a === 0 || b === 0) return 0;
  const sa = a < f.msb ? 1 : 0;
  const sb = b < f.msb ? 1 : 0;
  const ma = sa ? (f.mask - a) : a;
  const mb = sb ? (f.mask - b) : b;
  const mag = sbp_u_rebase(f, (ma + mb - f.one) | 0, f.msb, f.top, betaRef);
  return (sa ^ sb) ? ((f.mask - mag) & 0xFFFF) : mag;
}

export function sbp_u_geo_div(f, a, b, betaRef) {
  if (a === f.mask || b === f.mask || b === 0) return f.mask;
  if (a === 0) return 0;
  const sa = a < f.msb ? 1 : 0;
  const sb = b < f.msb ? 1 : 0;
  const ma = sa ? (f.mask - a) : a;
  const mb = sb ? (f.mask - b) : b;
  const mag = sbp_u_rebase(f, (ma - mb + f.one) | 0, f.msb, f.top, betaRef);
  return (sa ^ sb) ? ((f.mask - mag) & 0xFFFF) : mag;
}

export function sbp_u_geo_sqrt(f, a) {
  if (a < f.msb || sbp_u_is_sentinel(f, a)) return f.mask;
  return (f.one + ((a - f.one) >> 1)) & 0xFFFF;
}

/* Wrap-free Polar8 (4:4) & Polar16 (8:8) on S^1 */
export const sbp_u_p8_pack  = (rho, th) => (((rho & 0x0F) << 4) | (th & 0x0F)) & 0xFF;
export const sbp_u_p8_rho   = (w)       => (w >>> 4) & 0x0F;
export const sbp_u_p8_theta = (w)       => w & 0x0F;
export const sbp_u_p8_turn  = (w, dth)  => ((w & 0xF0) | ((w + dth) & 0x0F)) & 0xFF;
export const sbp_u_p8_rot90 = (w)       => sbp_u_p8_turn(w, 4);
export const sbp_u_p8_conj  = (w)       => sbp_u_p8_pack(sbp_u_p8_rho(w), 0x0F - sbp_u_p8_theta(w));

export const sbp_u_p16_pack  = (rho, th) => (((rho & 0xFF) << 8) | (th & 0xFF)) & 0xFFFF;
export const sbp_u_p16_rho   = (w)       => (w >>> 8) & 0xFF;
export const sbp_u_p16_theta = (w)       => w & 0xFF;
export const sbp_u_p16_turn  = (w, dth)  => ((w & 0xFF00) | (((w & 0x00FF) + dth) & 0x00FF)) & 0xFFFF;
export const sbp_u_p16_rot90 = (w)       => sbp_u_p16_turn(w, 64);
export const sbp_u_p16_conj  = (w)       => sbp_u_p16_pack(sbp_u_p16_rho(w), 0xFF - sbp_u_p16_theta(w));
