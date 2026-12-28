// sbp_ml.rs — Pure u32/i32 SBP-ML SDK (zero u64/i64/f32/f64, zero LUTs)
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.

pub const P8_44_R_MID: u32 = 8;
pub const P8_44_R_MAX: u32 = 15;
pub const P8_44_R_HALF: u32 = 8;
pub const P8_44_T_MASK: u32 = 0x0F;

pub const P8_71_R_MID: u32 = 64;
pub const P8_71_R_MAX: u32 = 127;
pub const P8_71_R_HALF: u32 = 64;

pub const SBP8_MSB: u32 = 0x80;
pub const SBP8_ONE: u32 = 0xC0;
pub const SBP8_Q: u32 = 0x20;
pub const SBP8_MASK: u32 = 0xFF;

pub const P16_88_R_MID: u32 = 128;
pub const P16_88_R_MAX: u32 = 255;
pub const P16_88_R_HALF: u32 = 128;
pub const P16_88_T_MASK: u32 = 0xFF;

pub const SBP16_MSB: u32 = 0x8000;
pub const SBP16_ONE: u32 = 0xC000;
pub const SBP16_Q: u32 = 0x1000;
pub const SBP16_MASK: u32 = 0xFFFF;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Res { pub word: u32, pub beta: i32 }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdamWState8 { pub w: u8, pub m: u8, pub v: u8, pub beta_w: i32, pub beta_m: i32, pub beta_v: i32 }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdamWState16 { pub w: u16, pub m: u16, pub v: u16, pub beta_w: i32, pub beta_m: i32, pub beta_v: i32 }

#[inline] pub fn p8_44_pack(r: u32, t: u32) -> u8 { (((r & 0x0F) << 4) | (t & 0x0F)) as u8 }
#[inline] pub fn p8_44_rho(w: u8) -> u32 { ((w >> 4) & 0x0F) as u32 }
#[inline] pub fn p8_44_theta(w: u8) -> u32 { (w & 0x0F) as u32 }

#[inline] pub fn p8_71_pack(s: u32, r: u32) -> u8 { if r == 0 { 0 } else { (((s & 1) << 7) | (r & 0x7F)) as u8 } }
#[inline] pub fn p8_71_sign(w: u8) -> u32 { ((w >> 7) & 1) as u32 }
#[inline] pub fn p8_71_rho(w: u8) -> u32 { (w & 0x7F) as u32 }

#[inline] pub fn p16_88_pack(r: u32, t: u32) -> u16 { (((r & 0xFF) << 8) | (t & 0xFF)) as u16 }
#[inline] pub fn p16_88_rho(w: u16) -> u32 { ((w >> 8) & 0xFF) as u32 }
#[inline] pub fn p16_88_theta(w: u16) -> u32 { (w & 0xFF) as u32 }

#[inline]
pub fn rebase_i32(mut raw: i32, min_w: i32, max_w: i32, stride: i32) -> Res {
    let mut beta: i32 = 0;
    while raw > max_w { raw -= stride; beta += 1; }
    while raw < min_w { raw += stride; beta -= 1; }
    Res { word: raw as u32, beta }
}

#[inline] pub fn geo_mul(one: u32, min_w: u32, max_w: u32, stride: u32, a: u32, b: u32) -> Res {
    rebase_i32(a as i32 + b as i32 - one as i32, min_w as i32, max_w as i32, stride as i32)
}
#[inline] pub fn geo_div(one: u32, min_w: u32, max_w: u32, stride: u32, a: u32, b: u32) -> Res {
    rebase_i32(a as i32 - b as i32 + one as i32, min_w as i32, max_w as i32, stride as i32)
}
#[inline] pub fn geo_sqrt(one: u32, a: u32) -> u32 {
    (one as i32 + ((a as i32 - one as i32) >> 1)) as u32
}
#[inline] pub fn off_neg(msb: u32, mask: u32, a: u32) -> u32 {
    (msb.wrapping_mul(2).wrapping_sub(1).wrapping_sub(a)) & mask
}
#[inline] pub fn off_add(msb: u32, max_w: u32, stride: u32, a: u32, b: u32) -> Res {
    let da = if a >= msb { (a - msb) as i32 } else { -((msb - 1 - a) as i32) };
    let db = if b >= msb { (b - msb) as i32 } else { -((msb - 1 - b) as i32) };
    let sum = da + db;
    let raw = if sum >= 0 { msb as i32 + sum } else { (msb - 1) as i32 + sum };
    rebase_i32(raw, 0, max_w as i32, stride as i32)
}
#[inline] pub fn off_sub(msb: u32, max_w: u32, stride: u32, a: u32, b: u32) -> Res {
    off_add(msb, max_w, stride, a, off_neg(msb, max_w, b))
}
#[inline] pub fn switch_off_to_geo(msb: u32, one: u32, min_w: u32, max_w: u32, stride: u32, w: u32, beta: &mut i32) -> u32 {
    let d = if w >= msb { (w - msb) as i32 } else { -((msb - 1 - w) as i32) };
    let r = rebase_i32(one as i32 + d, min_w as i32, max_w as i32, stride as i32);
    *beta += r.beta; r.word
}

pub fn p8_44_mul(a: u8, b: u8, beta: &mut i32) -> u8 {
    let r = geo_mul(P8_44_R_MID, 0, P8_44_R_MAX, P8_44_R_HALF, p8_44_rho(a), p8_44_rho(b));
    *beta += r.beta; p8_44_pack(r.word, (p8_44_theta(a) + p8_44_theta(b)) & P8_44_T_MASK)
}
pub fn p8_44_div(a: u8, b: u8, beta: &mut i32) -> u8 {
    let r = geo_div(P8_44_R_MID, 0, P8_44_R_MAX, P8_44_R_HALF, p8_44_rho(a), p8_44_rho(b));
    *beta += r.beta; p8_44_pack(r.word, p8_44_theta(a).wrapping_sub(p8_44_theta(b)) & P8_44_T_MASK)
}
pub fn p8_44_conj(a: u8) -> u8 { p8_44_pack(p8_44_rho(a), 0u32.wrapping_sub(p8_44_theta(a)) & P8_44_T_MASK) }
pub fn p8_44_neg(a: u8) -> u8 { a ^ 0x08 }
pub fn p8_44_rot90(a: u8) -> u8 { p8_44_pack(p8_44_rho(a), (p8_44_theta(a) + 4) & P8_44_T_MASK) }
pub fn p8_44_sqrt(a: u8) -> u8 { p8_44_pack(geo_sqrt(P8_44_R_MID, p8_44_rho(a)), p8_44_theta(a) >> 1) }

pub fn p8_71_neg(a: u8) -> u8 { if a == 0 { 0 } else { a ^ 0x80 } }
pub fn p8_71_mul(a: u8, b: u8, beta: &mut i32) -> u8 {
    if a == 0 || b == 0 { return 0; }
    let r = geo_mul(P8_71_R_MID, 1, P8_71_R_MAX, P8_71_R_HALF, p8_71_rho(a), p8_71_rho(b));
    *beta += r.beta; p8_71_pack(p8_71_sign(a) ^ p8_71_sign(b), r.word)
}
pub fn p8_71_div(a: u8, b: u8, beta: &mut i32) -> u8 {
    if a == 0 || b == 0 { return 0; }
    let r = geo_div(P8_71_R_MID, 1, P8_71_R_MAX, P8_71_R_HALF, p8_71_rho(a), p8_71_rho(b));
    *beta += r.beta; p8_71_pack(p8_71_sign(a) ^ p8_71_sign(b), r.word)
}
pub fn p8_71_add(a: u8, b: u8, beta: &mut i32) -> u8 {
    if a == 0 { return b; }
    if b == 0 { return a; }
    let mut da = p8_71_rho(a) as i32 - P8_71_R_MID as i32;
    let mut db = p8_71_rho(b) as i32 - P8_71_R_MID as i32;
    if p8_71_sign(a) != 0 { da = -da; }
    if p8_71_sign(b) != 0 { db = -db; }
    let sum = da + db;
    let s = if sum < 0 { 1 } else { 0 };
    let mag = if sum < 0 { -sum } else { sum };
    let r = rebase_i32(P8_71_R_MID as i32 + mag, 1, P8_71_R_MAX as i32, P8_71_R_HALF as i32);
    *beta += r.beta; p8_71_pack(s, r.word)
}
pub fn p8_71_sub(a: u8, b: u8, beta: &mut i32) -> u8 { p8_71_add(a, p8_71_neg(b), beta) }
pub fn p8_71_sqrt(a: u8) -> u8 {
    if a == 0 { return 0; }
    let mut r = geo_sqrt(P8_71_R_MID, p8_71_rho(a));
    if r == 0 { r = 1; }
    p8_71_pack(0, r)
}

pub fn sbp8_mul(a: u8, b: u8, beta: &mut i32) -> u8 {
    let r = geo_mul(SBP8_ONE, SBP8_MSB, SBP8_MASK, SBP8_Q, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP8_MASK) as u8
}
pub fn sbp8_div(a: u8, b: u8, beta: &mut i32) -> u8 {
    let r = geo_div(SBP8_ONE, SBP8_MSB, SBP8_MASK, SBP8_Q, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP8_MASK) as u8
}
pub fn sbp8_add(a: u8, b: u8, beta: &mut i32) -> u8 {
    let r = off_add(SBP8_MSB, SBP8_MASK, SBP8_MSB, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP8_MASK) as u8
}
pub fn sbp8_sub(a: u8, b: u8, beta: &mut i32) -> u8 {
    let r = off_sub(SBP8_MSB, SBP8_MASK, SBP8_MSB, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP8_MASK) as u8
}

pub fn p16_88_mul(a: u16, b: u16, beta: &mut i32) -> u16 {
    let r = geo_mul(P16_88_R_MID, 0, P16_88_R_MAX, P16_88_R_HALF, p16_88_rho(a), p16_88_rho(b));
    *beta += r.beta; p16_88_pack(r.word, (p16_88_theta(a) + p16_88_theta(b)) & P16_88_T_MASK)
}
pub fn p16_88_div(a: u16, b: u16, beta: &mut i32) -> u16 {
    let r = geo_div(P16_88_R_MID, 0, P16_88_R_MAX, P16_88_R_HALF, p16_88_rho(a), p16_88_rho(b));
    *beta += r.beta; p16_88_pack(r.word, p16_88_theta(a).wrapping_sub(p16_88_theta(b)) & P16_88_T_MASK)
}
pub fn p16_88_conj(a: u16) -> u16 { p16_88_pack(p16_88_rho(a), 0u32.wrapping_sub(p16_88_theta(a)) & P16_88_T_MASK) }
pub fn p16_88_neg(a: u16) -> u16 { a ^ 0x0080 }
pub fn p16_88_rot90(a: u16) -> u16 { p16_88_pack(p16_88_rho(a), (p16_88_theta(a) + 64) & P16_88_T_MASK) }
pub fn p16_88_sqrt(a: u16) -> u16 { p16_88_pack(geo_sqrt(P16_88_R_MID, p16_88_rho(a)), p16_88_theta(a) >> 1) }

pub fn sbp16_mul(a: u16, b: u16, beta: &mut i32) -> u16 {
    let r = geo_mul(SBP16_ONE, SBP16_MSB, SBP16_MASK, SBP16_Q, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP16_MASK) as u16
}
pub fn sbp16_div(a: u16, b: u16, beta: &mut i32) -> u16 {
    let r = geo_div(SBP16_ONE, SBP16_MSB, SBP16_MASK, SBP16_Q, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP16_MASK) as u16
}
pub fn sbp16_add(a: u16, b: u16, beta: &mut i32) -> u16 {
    let r = off_add(SBP16_MSB, SBP16_MASK, SBP16_MSB, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP16_MASK) as u16
}
pub fn sbp16_sub(a: u16, b: u16, beta: &mut i32) -> u16 {
    let r = off_sub(SBP16_MSB, SBP16_MASK, SBP16_MSB, a as u32, b as u32);
    *beta += r.beta; (r.word & SBP16_MASK) as u16
}
pub fn sbp16_neg(a: u16) -> u16 { off_neg(SBP16_MSB, SBP16_MASK, a as u32) as u16 }
pub fn sbp16_sqrt(a: u16) -> u16 { (geo_sqrt(SBP16_ONE, a as u32) & SBP16_MASK) as u16 }

pub fn adamw_step_p8_71(st: &mut AdamWState8, g: u8, b1: u8, omb1: u8, b2: u8, omb2: u8, lr: u8, wd: u8, eps: u8) {
    let g2 = p8_71_mul(g, g, &mut st.beta_v);
    let m1 = p8_71_mul(b1, st.m, &mut st.beta_m);
    let m2 = p8_71_mul(omb1, g, &mut st.beta_m);
    st.m = p8_71_add(m1, m2, &mut st.beta_m);
    let v1 = p8_71_mul(b2, st.v, &mut st.beta_v);
    let v2 = p8_71_mul(omb2, g2, &mut st.beta_v);
    st.v = p8_71_add(v1, v2, &mut st.beta_v);
    let den = p8_71_add(p8_71_sqrt(st.v), eps, &mut st.beta_v);
    let step = p8_71_div(st.m, den, &mut st.beta_w);
    let dec = p8_71_mul(wd, st.w, &mut st.beta_w);
    let upd = p8_71_mul(lr, step, &mut st.beta_w);
    st.w = p8_71_sub(dec, upd, &mut st.beta_w);
}

pub fn adamw_step_sbp16(st: &mut AdamWState16, g: u16, b1: u16, omb1: u16, b2: u16, omb2: u16, lr: u16, wd: u16, eps: u16) {
    let g2 = sbp16_mul(g, g, &mut st.beta_v);
    let m1 = sbp16_mul(b1, st.m, &mut st.beta_m);
    let m2 = sbp16_mul(omb1, g, &mut st.beta_m);
    st.m = sbp16_add(m1, m2, &mut st.beta_m);
    let v1 = sbp16_mul(b2, st.v, &mut st.beta_v);
    let v2 = sbp16_mul(omb2, g2, &mut st.beta_v);
    st.v = sbp16_add(v1, v2, &mut st.beta_v);
    let den = sbp16_add(sbp16_sqrt(st.v), eps, &mut st.beta_v);
    let step = sbp16_div(st.m, den, &mut st.beta_w);
    let dec = sbp16_mul(wd, st.w, &mut st.beta_w);
    let upd = sbp16_mul(lr, step, &mut st.beta_w);
    st.w = sbp16_sub(dec, upd, &mut st.beta_w);
}

pub fn softmax_sbp16(logits: &[u16], probs: &mut [u16], beta: &mut i32) {
    if logits.is_empty() { return; }
    let mut max_w = logits[0];
    for &x in &logits[1..] { if x > max_w { max_w = x; } }
    let mut sum_off = SBP16_MSB as u16;
    for i in 0..logits.len() {
        let d = sbp16_sub(logits[i], max_w, beta);
        let g = switch_off_to_geo(SBP16_MSB, SBP16_ONE, SBP16_MSB, SBP16_MASK, SBP16_Q, d as u32, beta);
        probs[i] = g as u16;
        sum_off = sbp16_add(sum_off, g as u16, beta);
    }
    let sum_geo = switch_off_to_geo(SBP16_MSB, SBP16_ONE, SBP16_MSB, SBP16_MASK, SBP16_Q, sum_off as u32, beta);
    for p in probs.iter_mut() { *p = sbp16_div(*p, sum_geo as u16, beta); }
}

fn main() {
    let mut b = 0i32;
    let a = p8_44_pack(10, 3);
    let c = p8_44_pack(9, 5);
    assert_eq!(p8_44_div(p8_44_mul(a, c, &mut b), c, &mut b), a);
    assert_eq!(b, 0);
    assert_eq!(p16_88_rho(p16_88_rot90(p16_88_pack(160, 37))), 160);
    let sq = (SBP16_ONE + 200) as u16;
    let rt = sbp16_sqrt(sq);
    assert_eq!(sbp16_mul(rt, rt, &mut b), sq);

    let mut st71 = AdamWState8 { w: p8_71_pack(0, 64), m: p8_71_pack(0, 64), v: p8_71_pack(0, 56), beta_w: 0, beta_m: 0, beta_v: 0 };
    let mut sts16 = AdamWState16 { w: SBP16_ONE as u16, m: SBP16_MSB as u16, v: (SBP16_MSB + 10) as u16, beta_w: 0, beta_m: 0, beta_v: 0 };
    for _ in 0..500 {
        adamw_step_p8_71(&mut st71, p8_71_pack(0, 60), p8_71_pack(0, 63), p8_71_pack(0, 56),
                         p8_71_pack(0, 64), p8_71_pack(0, 50), p8_71_pack(0, 56), p8_71_pack(0, 63), p8_71_pack(0, 40));
        adamw_step_sbp16(&mut sts16, (SBP16_ONE - 64) as u16, (SBP16_ONE - 16) as u16, (SBP16_ONE - 256) as u16,
                         (SBP16_ONE - 4) as u16, (SBP16_ONE - 512) as u16, (SBP16_ONE - 256) as u16, (SBP16_ONE - 8) as u16, (SBP16_ONE - 1024) as u16);
    }
    assert_eq!((st71.w, st71.beta_w, st71.beta_m, st71.beta_v), (0xCE, 49, 85, 172));
    assert_eq!((sts16.w, sts16.beta_w, sts16.beta_m, sts16.beta_v), (0x2E02, -1919, 243, 461));
    println!("PASS: Rust sbp_ml (exact parity with C)");
}
