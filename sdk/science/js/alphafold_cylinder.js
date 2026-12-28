// alphafold_cylinder.js — Packed SBP16 & Polar16(8:8) AlphaFold Cylinder (ES module)
export const SBP16_MSB = 0x8000, SBP16_ONE = 0xC000, SBP16_Q = 0x1000, SBP16_MASK = 0xFFFF;
export const P16_R_MID = 128, P16_R_MAX = 255, P16_R_HALF = 128, P16_T_MOD = 256;

const zMod = (a, n) => (((a % n) + n) % n) | 0;
function rebase(raw, minW, maxW, stride) {
  let beta = 0;
  while (raw > maxW) { raw = (raw - stride) | 0; beta = (beta + 1) | 0; }
  while (raw < minW) { raw = (raw + stride) | 0; beta = (beta - 1) | 0; }
  return { word: raw & 0xFFFF, beta };
}
export const sbp16Mul = (a, b) => rebase((a + b - SBP16_ONE) | 0, SBP16_MSB, SBP16_MASK, SBP16_Q);
export const sbp16Neg = (a) => ((2 * SBP16_MSB - 1) - a) & SBP16_MASK;
export function sbp16Add(a, b) {
  const da = a >= SBP16_MSB ? (a - SBP16_MSB) | 0 : -((SBP16_MSB - 1 - a) | 0);
  const db = b >= SBP16_MSB ? (b - SBP16_MSB) | 0 : -((SBP16_MSB - 1 - b) | 0);
  const s = (da + db) | 0;
  return rebase(s >= 0 ? (SBP16_MSB + s) | 0 : (SBP16_MSB - 1 + s) | 0, 0, SBP16_MASK, SBP16_MSB);
}
export const sbp16Sub = (a, b) => sbp16Add(a, sbp16Neg(b));
export const wordHistShift = (m, scores) => scores.map((s) => sbp16Sub(s, m).word);
export function wordHistSum(scores) {
  let acc = SBP16_MSB;
  for (let i = scores.length - 1; i >= 0; i--) acc = sbp16Add(scores[i], acc).word;
  return acc;
}
export const p16Pack = (r, t) => ((zMod(r, 256) << 8) | zMod(t, 256)) & 0xFFFF;
export const p16Rho = (w) => (w >>> 8) & 0xFF;
export const p16Theta = (w) => w & 0xFF;
export function p16Mul(a, b) {
  const rr = rebase((p16Rho(a) + p16Rho(b) - P16_R_MID) | 0, 0, P16_R_MAX, P16_R_HALF);
  return { word: p16Pack(rr.word, zMod((p16Theta(a) + p16Theta(b)) | 0, P16_T_MOD)), beta: rr.beta };
}
export const intercept = (d, b, phi, psi, om, hist) => ({ afw_dist_sbp16: d, afw_beta: b, afw_phi_p16: phi, afw_psi_p16: psi, afw_omega_p16: om, afw_hist_sbp16: hist.slice() });
export const rotate = (dp, dq, dw, c) => ({
  ...c,
  afw_phi_p16: p16Mul(c.afw_phi_p16, p16Pack(P16_R_MID, dp)).word,
  afw_psi_p16: p16Mul(c.afw_psi_p16, p16Pack(P16_R_MID, dq)).word,
  afw_omega_p16: p16Mul(c.afw_omega_p16, p16Pack(P16_R_MID, dw)).word,
});
export function rebaseCyl(sc, m, c) {
  const dr = sbp16Mul(c.afw_dist_sbp16, sc);
  return { ...c, afw_dist_sbp16: dr.word, afw_beta: (c.afw_beta + dr.beta) | 0, afw_hist_sbp16: wordHistShift(m, c.afw_hist_sbp16) };
}
