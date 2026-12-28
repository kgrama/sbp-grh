// alphafold_cylinder.rs — Packed SBP16 & Polar16(8:8) AlphaFold Cylinder (Rust)
// Matches Coq/Rocq-extracted hardware_specs/alphafold_cylinder.ml verbatim.

pub const SBP16_MSB: u32 = 0x8000;
pub const SBP16_ONE: u32 = 0xC000;
pub const SBP16_Q: u32 = 0x1000;
pub const SBP16_MASK: u32 = 0xFFFF;
pub const P16_R_MID: i32 = 128;
pub const P16_R_MAX: i32 = 255;
pub const P16_R_HALF: i32 = 128;
pub const P16_T_MOD: i32 = 256;

#[inline] fn z_mod(a: i32, n: i32) -> i32 { a.rem_euclid(n) }
#[inline] fn rebase(mut raw: i32, min_w: i32, max_w: i32, stride: i32) -> (u16, i32) {
    let mut beta = 0i32;
    while raw > max_w { raw -= stride; beta += 1; }
    while raw < min_w { raw += stride; beta -= 1; }
    ((raw & 0xFFFF) as u16, beta)
}

pub fn sbp16_mul(a: u16, b: u16) -> (u16, i32) { rebase(a as i32 + b as i32 - SBP16_ONE as i32, SBP16_MSB as i32, SBP16_MASK as i32, SBP16_Q as i32) }
pub fn sbp16_neg(a: u16) -> u16 { (((2 * SBP16_MSB - 1) - a as u32) & SBP16_MASK) as u16 }
pub fn sbp16_add(a: u16, b: u16) -> (u16, i32) {
    let da = if a as u32 >= SBP16_MSB { (a as u32 - SBP16_MSB) as i32 } else { -((SBP16_MSB - 1 - a as u32) as i32) };
    let db = if b as u32 >= SBP16_MSB { (b as u32 - SBP16_MSB) as i32 } else { -((SBP16_MSB - 1 - b as u32) as i32) };
    let s = da + db;
    let raw = if s >= 0 { SBP16_MSB as i32 + s } else { (SBP16_MSB - 1) as i32 + s };
    rebase(raw, 0, SBP16_MASK as i32, SBP16_MSB as i32)
}
pub fn sbp16_sub(a: u16, b: u16) -> (u16, i32) { sbp16_add(a, sbp16_neg(b)) }
pub fn word_hist_shift(m: u16, scores: &[u16]) -> Vec<u16> { scores.iter().map(|&s| sbp16_sub(s, m).0).collect() }
pub fn word_hist_sum(scores: &[u16]) -> u16 {
    let mut acc = SBP16_MSB as u16;
    for &s in scores.iter().rev() { acc = sbp16_add(s, acc).0; }
    acc
}

pub fn p16_pack(rho: i32, theta: i32) -> u16 { (((z_mod(rho, 256) << 8) | z_mod(theta, 256)) & 0xFFFF) as u16 }
pub fn p16_rho(w: u16) -> i32 { ((w >> 8) & 0xFF) as i32 }
pub fn p16_theta(w: u16) -> i32 { (w & 0xFF) as i32 }
pub fn p16_mul(a: u16, b: u16) -> (u16, i32) {
    let (rr, bb) = rebase(p16_rho(a) + p16_rho(b) - P16_R_MID, 0, P16_R_MAX, P16_R_HALF);
    let tt = z_mod(p16_theta(a) + p16_theta(b), P16_T_MOD);
    (p16_pack(rr as i32, tt), bb)
}

#[derive(Clone, Debug)]
pub struct AlphaFoldWordCyl {
    pub afw_dist_sbp16: u16,
    pub afw_beta: i32,
    pub afw_phi_p16: u16,
    pub afw_psi_p16: u16,
    pub afw_omega_p16: u16,
    pub afw_hist_sbp16: Vec<u16>,
}

pub fn intercept(d: u16, b: i32, phi: u16, psi: u16, om: u16, h: Vec<u16>) -> AlphaFoldWordCyl {
    AlphaFoldWordCyl { afw_dist_sbp16: d, afw_beta: b, afw_phi_p16: phi, afw_psi_p16: psi, afw_omega_p16: om, afw_hist_sbp16: h }
}
pub fn rotate(dp: i32, dq: i32, dw: i32, c: AlphaFoldWordCyl) -> AlphaFoldWordCyl {
    AlphaFoldWordCyl {
        afw_phi_p16: p16_mul(c.afw_phi_p16, p16_pack(P16_R_MID, dp)).0,
        afw_psi_p16: p16_mul(c.afw_psi_p16, p16_pack(P16_R_MID, dq)).0,
        afw_omega_p16: p16_mul(c.afw_omega_p16, p16_pack(P16_R_MID, dw)).0,
        ..c
    }
}
pub fn rebase_cyl(sc: u16, m: u16, c: AlphaFoldWordCyl) -> AlphaFoldWordCyl {
    let (dw, db) = sbp16_mul(c.afw_dist_sbp16, sc);
    AlphaFoldWordCyl { afw_dist_sbp16: dw, afw_beta: c.afw_beta + db, afw_hist_sbp16: word_hist_shift(m, &c.afw_hist_sbp16), ..c }
}

fn main() {
    let c = intercept(0xC100, 0, p16_pack(140, 40), p16_pack(130, -60), p16_pack(128, 128), vec![0x8010, 0x8020, 0x8018, 0x8008]);
    let r = rotate(10, -5, 0, c);
    let b = rebase_cyl(0xC080, 0x8004, r);
    assert_eq!((b.afw_dist_sbp16, b.afw_beta, b.afw_phi_p16, b.afw_psi_p16, b.afw_omega_p16, word_hist_sum(&b.afw_hist_sbp16)),
               (0xC180, 0, 0x8C32, 0x82BF, 0x8080, 0x8040));
    println!("PASS: Rust SBP16+Polar16 (dist=0x{:04X} beta={} phi=0x{:04X} psi=0x{:04X} om=0x{:04X} hsum=0x{:04X})",
             b.afw_dist_sbp16, b.afw_beta, b.afw_phi_p16, b.afw_psi_p16, b.afw_omega_p16, word_hist_sum(&b.afw_hist_sbp16));
}
