// sbp_ml.js — Pure 32-bit integer SBP-ML SDK (zero BigInt, zero float math, zero LUTs)
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.

export const P8_44_R_MID = 8, P8_44_R_MAX = 15, P8_44_R_HALF = 8, P8_44_T_MASK = 0x0F;
export const P8_71_R_MID = 64, P8_71_R_MAX = 127, P8_71_R_HALF = 64;
export const P16_88_R_MID = 128, P16_88_R_MAX = 255, P16_88_R_HALF = 128, P16_88_T_MASK = 0xFF;
export const SBP16_MSB = 0x8000, SBP16_ONE = 0xC000, SBP16_Q = 0x1000, SBP16_MASK = 0xFFFF;

export const p8_44Pack = (r, t) => (((r & 0x0F) << 4) | (t & 0x0F)) & 0xFF;
export const p8_44Rho = (w) => (w >>> 4) & 0x0F;
export const p8_44Theta = (w) => w & 0x0F;
export const p8_71Pack = (s, r) => (r === 0 ? 0 : ((((s & 1) << 7) | (r & 0x7F)) & 0xFF));
export const p8_71Sign = (w) => (w >>> 7) & 1;
export const p8_71Rho = (w) => w & 0x7F;
export const p16_88Pack = (r, t) => (((r & 0xFF) << 8) | (t & 0xFF)) & 0xFFFF;
export const p16_88Rho = (w) => (w >>> 8) & 0xFF;
export const p16_88Theta = (w) => w & 0xFF;

function rebase(raw, minW, maxW, stride, st, key) {
  let b = 0;
  while (raw > maxW) { raw = (raw - stride) | 0; b = (b + 1) | 0; }
  while (raw < minW) { raw = (raw + stride) | 0; b = (b - 1) | 0; }
  if (st) st[key] = (st[key] + b) | 0;
  return raw | 0;
}

export function p8_44Mul(a, b, st, key = "beta") {
  const r = rebase((p8_44Rho(a) + p8_44Rho(b) - P8_44_R_MID) | 0, 0, P8_44_R_MAX, P8_44_R_HALF, st, key);
  return p8_44Pack(r, (p8_44Theta(a) + p8_44Theta(b)) & P8_44_T_MASK);
}
export function p8_44Div(a, b, st, key = "beta") {
  const r = rebase((p8_44Rho(a) - p8_44Rho(b) + P8_44_R_MID) | 0, 0, P8_44_R_MAX, P8_44_R_HALF, st, key);
  return p8_44Pack(r, (p8_44Theta(a) - p8_44Theta(b)) & P8_44_T_MASK);
}
export const p16_88Rot90 = (a) => p16_88Pack(p16_88Rho(a), (p16_88Theta(a) + 64) & P16_88_T_MASK);

export const p8_71Neg = (a) => (a === 0 ? 0 : (a ^ 0x80) & 0xFF);
export function p8_71Mul(a, b, st, key) {
  if (a === 0 || b === 0) return 0;
  const r = rebase((p8_71Rho(a) + p8_71Rho(b) - P8_71_R_MID) | 0, 1, P8_71_R_MAX, P8_71_R_HALF, st, key);
  return p8_71Pack(p8_71Sign(a) ^ p8_71Sign(b), r);
}
export function p8_71Div(a, b, st, key) {
  if (a === 0 || b === 0) return 0;
  const r = rebase((p8_71Rho(a) - p8_71Rho(b) + P8_71_R_MID) | 0, 1, P8_71_R_MAX, P8_71_R_HALF, st, key);
  return p8_71Pack(p8_71Sign(a) ^ p8_71Sign(b), r);
}
export function p8_71Add(a, b, st, key) {
  if (a === 0) return b;
  if (b === 0) return a;
  let da = (p8_71Rho(a) - P8_71_R_MID) | 0;
  let db = (p8_71Rho(b) - P8_71_R_MID) | 0;
  if (p8_71Sign(a)) da = -da;
  if (p8_71Sign(b)) db = -db;
  const sum = (da + db) | 0;
  const s = sum < 0 ? 1 : 0;
  const mag = sum < 0 ? -sum : sum;
  const r = rebase((P8_71_R_MID + mag) | 0, 1, P8_71_R_MAX, P8_71_R_HALF, st, key);
  return p8_71Pack(s, r);
}
export const p8_71Sub = (a, b, st, key) => p8_71Add(a, p8_71Neg(b), st, key);
export function p8_71Sqrt(a) {
  if (a === 0) return 0;
  const r = (P8_71_R_MID + ((p8_71Rho(a) - P8_71_R_MID) >> 1)) | 0;
  return p8_71Pack(0, r === 0 ? 1 : r);
}

export const sbp16Mul = (a, b, st, key) => rebase((a + b - SBP16_ONE) | 0, SBP16_MSB, SBP16_MASK, SBP16_Q, st, key) & SBP16_MASK;
export const sbp16Div = (a, b, st, key) => rebase((a - b + SBP16_ONE) | 0, SBP16_MSB, SBP16_MASK, SBP16_Q, st, key) & SBP16_MASK;
export function sbp16Add(a, b, st, key) {
  const da = a >= SBP16_MSB ? (a - SBP16_MSB) | 0 : -((SBP16_MSB - 1 - a) | 0);
  const db = b >= SBP16_MSB ? (b - SBP16_MSB) | 0 : -((SBP16_MSB - 1 - b) | 0);
  const sum = (da + db) | 0;
  const raw = sum >= 0 ? (SBP16_MSB + sum) | 0 : (SBP16_MSB - 1 + sum) | 0;
  return rebase(raw, 0, SBP16_MASK, SBP16_MSB, st, key) & SBP16_MASK;
}
export const sbp16Sub = (a, b, st, key) => sbp16Add(a, ((2 * SBP16_MSB - 1) - b) & SBP16_MASK, st, key);
export const sbp16Sqrt = (a) => (SBP16_ONE + ((a - SBP16_ONE) >> 1)) & SBP16_MASK;

export function adamwStepP8_71(st, g, b1, omb1, b2, omb2, lr, wd, eps) {
  const g2 = p8_71Mul(g, g, st, "betaV");
  st.m = p8_71Add(p8_71Mul(b1, st.m, st, "betaM"), p8_71Mul(omb1, g, st, "betaM"), st, "betaM");
  st.v = p8_71Add(p8_71Mul(b2, st.v, st, "betaV"), p8_71Mul(omb2, g2, st, "betaV"), st, "betaV");
  const den = p8_71Add(p8_71Sqrt(st.v), eps, st, "betaV");
  const step = p8_71Div(st.m, den, st, "betaW");
  st.w = p8_71Sub(p8_71Mul(wd, st.w, st, "betaW"), p8_71Mul(lr, step, st, "betaW"), st, "betaW");
}

export function adamwStepSbp16(st, g, b1, omb1, b2, omb2, lr, wd, eps) {
  const g2 = sbp16Mul(g, g, st, "betaV");
  st.m = sbp16Add(sbp16Mul(b1, st.m, st, "betaM"), sbp16Mul(omb1, g, st, "betaM"), st, "betaM");
  st.v = sbp16Add(sbp16Mul(b2, st.v, st, "betaV"), sbp16Mul(omb2, g2, st, "betaV"), st, "betaV");
  const den = sbp16Add(sbp16Sqrt(st.v), eps, st, "betaV");
  const step = sbp16Div(st.m, den, st, "betaW");
  st.w = sbp16Sub(sbp16Mul(wd, st.w, st, "betaW"), sbp16Mul(lr, step, st, "betaW"), st, "betaW");
}
