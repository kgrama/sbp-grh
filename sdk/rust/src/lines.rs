//! Pure-SBP-Word N01-N33 1D Lines (P00F-only, zero offset decoding, zero IEEE floats).
//! Every operation takes and returns `SbpWord` values and computes strictly via P00F
//! primitives (`+`, `-`, `*`, `/`, `!`, unary `-`, `classify`, `wline_add/sub`, `klein_mirror`).

use crate::format::{floor_div, Format, WordClass};
use crate::ops::{klein_mirror, line_add, line_integrate, line_sub, wline_add, wline_sub};
use crate::polar_complex::{gray_encode, sentinel2_neg};
use crate::word::{fmt_get, fmt_intern, SbpWord};

#[derive(Debug, Clone, Copy)]
pub struct WDiv { pub q: SbpWord, pub r: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct Rat { pub num: SbpWord, pub den: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct Mat2 { pub m11: SbpWord, pub m12: SbpWord, pub m21: SbpWord, pub m22: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct Triple { pub a: SbpWord, pub b: SbpWord, pub c: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct EisInt { pub a: SbpWord, pub b: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct EisParity { pub i: SbpWord, pub j: SbpWord, pub odd: bool }
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Chi5Polar { pub is_zero: bool, pub theta: u64 }
#[derive(Debug, Clone, Copy)]
pub struct Chi5ReIm { pub re: SbpWord, pub im: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct EcPointMod { pub inf: bool, pub x: SbpWord, pub y: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct DffStep { pub num: SbpWord, pub den: SbpWord, pub is_nonlinear: bool }
#[derive(Debug, Clone, Copy)]
pub struct Metric2 { pub g11: SbpWord, pub g12: SbpWord, pub g22: SbpWord }
#[derive(Debug, Clone, Copy)]
pub struct Vec2 { pub v1: SbpWord, pub v2: SbpWord }

#[inline]
fn mask_w(w: u8) -> u64 {
    if w == 0 { 0 } else if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

// ============================================================================
// CORE P00F SBP-WORD COMBINATORS (ZERO OFFSET DECODING)
// ============================================================================

pub fn word_make(fmt: &Format, bits: u64) -> SbpWord { SbpWord::from_id(fmt_intern(fmt), bits & fmt.mask) }
#[inline]
fn word_make_id(fmt_id: u16, bits: u64) -> SbpWord { SbpWord::from_id(fmt_id, bits & fmt_get(fmt_id).mask) }
#[inline]
fn word_zero_id(id: u16) -> SbpWord { SbpWord::from_id(id, fmt_get(id).zero) }
#[inline]
fn word_one_id(id: u16) -> SbpWord { SbpWord::from_id(id, fmt_get(id).one) }
#[inline]
fn word_neg_one_id(id: u16) -> SbpWord { SbpWord::from_id(id, fmt_get(id).neg_one) }
#[inline]
fn word_step_id(id: u16) -> SbpWord { SbpWord::from_id(id, fmt_get(id).msb + 1) }
#[inline]
fn word_nan_id(id: u16) -> SbpWord { SbpWord::from_id(id, fmt_get(id).nan) }
#[inline]
fn wl_from_step_id(id: u16, k: i64) -> SbpWord { if k == 0 { return word_zero_id(id); } let f = fmt_get(id); if k > 0 { return word_make_id(id, wline_add(f.width, 0, f.msb, k as u64)); } let mag = (-(k + 1) as u64).wrapping_add(1); word_make_id(id, wline_sub(f.width, 0, f.msb - 1, mag)) }
pub fn word_zero(fmt: &Format) -> SbpWord { word_make(fmt, fmt.zero) }
pub fn word_one(fmt: &Format) -> SbpWord { word_make(fmt, fmt.one) }
pub fn word_neg_one(fmt: &Format) -> SbpWord { word_make(fmt, fmt.neg_one) }
pub fn word_step(fmt: &Format) -> SbpWord { word_make(fmt, fmt.msb + 1) }
pub fn word_nan(fmt: &Format) -> SbpWord { word_make(fmt, fmt.nan) }

pub fn word_is_zero(a: SbpWord) -> bool { a.fmt().classify(a.bits) == WordClass::Zero }
pub fn word_is_pos(a: SbpWord) -> bool { a.fmt().classify(a.bits) == WordClass::FinitePos }
pub fn word_is_neg(a: SbpWord) -> bool { a.fmt().classify(a.bits) == WordClass::FiniteNeg }
pub fn word_is_finite(a: SbpWord) -> bool {
    matches!(a.fmt().classify(a.bits), WordClass::Zero | WordClass::FiniteNeg | WordClass::FinitePos)
}

#[inline]
fn wl_to_step(a: SbpWord) -> i64 {
    let v = a.bits & a.fmt().mask;
    match a.fmt().classify(a.bits) {
        WordClass::FinitePos => wline_sub(a.fmt().width, 0, v, a.fmt().msb) as i64,
        WordClass::FiniteNeg => -(wline_sub(a.fmt().width, 0, a.fmt().msb - 1, v) as i64),
        _ => 0,
    }
}

#[inline]
fn wl_from_step(fmt: &Format, k: i64) -> SbpWord {
    if k == 0 { return word_zero(fmt); }
    if k > 0 { return word_make(fmt, wline_add(fmt.width, 0, fmt.msb, k as u64)); }
    let mag = (-(k + 1) as u64).wrapping_add(1);
    word_make(fmt, wline_sub(fmt.width, 0, fmt.msb - 1, mag))
}

#[inline]
fn wl_floor_div(mut num: i128, mut den: i128) -> i128 {
    if den < 0 { num = -num; den = -den; }
    if num >= 0 { num / den } else { -((-num + den - 1) / den) }
}

#[inline]
fn wl_sdiv_i64(a: i64, b: i64) -> i64 {
    if b == 0 { return 0; }
    let ai = a as i128;
    let bi = b as i128;
    if bi > 0 { wl_floor_div(2 * ai + bi, 2 * bi) as i64 } else { -wl_floor_div(2 * ai - bi, -2 * bi) as i64 }
}

#[inline]
fn wl_mod_euc(a: i64, m: i64) -> i64 {
    let r = a % m;
    if r < 0 { r + m } else { r }
}

#[inline]
fn wl_gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline]
fn wl_cls_rank(c: WordClass) -> i8 {
    match c {
        WordClass::NegInf => -2,
        WordClass::FiniteNeg => -1,
        WordClass::Zero => 0,
        WordClass::FinitePos => 1,
        WordClass::PosInf => 2,
        WordClass::NaN => 0,
    }
}

pub fn word_cmp(a: SbpWord, b: SbpWord) -> i8 {
    let ca = a.fmt().classify(a.bits);
    let cb = b.fmt().classify(b.bits);
    if ca == WordClass::NaN || cb == WordClass::NaN { return 0; }
    if a.fmt_id == b.fmt_id
    {
        if ca != cb {
            return if wl_cls_rank(ca) < wl_cls_rank(cb) { -1 } else { 1 };
        }
        let va = a.bits & a.fmt().mask;
        let vb = b.bits & b.fmt().mask;
        return if va < vb { -1 } else if va > vb { 1 } else { 0 };
    }
    let d = a - b;
    match d.fmt().classify(d.bits) {
        WordClass::FinitePos | WordClass::PosInf => 1,
        WordClass::FiniteNeg | WordClass::NegInf => -1,
        _ => 0,
    }
}

pub fn word_abs(a: SbpWord) -> SbpWord {
    match a.fmt().classify(a.bits) {
        WordClass::FiniteNeg | WordClass::NegInf => -a,
        _ => a,
    }
}

pub fn word_scale_nat(a: SbpWord, n: u64) -> SbpWord {
    if n == 0 || word_is_zero(a) { return word_zero_id(a.fmt_id); }
    if n == 1 { return a; }
    wl_from_step_id(a.fmt_id, wl_to_step(a).wrapping_mul(n as i64))
}

pub fn word_from_steps(fmt: &Format, k: i64) -> SbpWord { wl_from_step(fmt, k) }

pub fn word_divmod(a: SbpWord, b: SbpWord) -> WDiv {
    if !word_is_finite(a) || !word_is_pos(b) {
        return WDiv { q: word_zero_id(a.fmt_id), r: word_zero_id(a.fmt_id) };
    }
    let x = wl_to_step(a) as i128;
    let y = wl_to_step(b) as i128;
    if y <= 0 { return WDiv { q: word_zero_id(a.fmt_id), r: word_zero_id(a.fmt_id) }; }
    let q = wl_floor_div(x, y);
    let r = x - q * y;
    WDiv { q: wl_from_step_id(a.fmt_id, q as i64), r: wl_from_step_id(a.fmt_id, r as i64) }
}

pub fn word_mod_euc(a: SbpWord, m: SbpWord) -> SbpWord {
    if !word_is_finite(a) || !word_is_pos(m) { return word_zero_id(a.fmt_id); }
    let mv = wl_to_step(m);
    if mv <= 0 { return word_zero_id(a.fmt_id); }
    wl_from_step_id(a.fmt_id, wl_mod_euc(wl_to_step(a), mv))
}

pub fn word_ring_mul(a: SbpWord, b: SbpWord) -> SbpWord {
    if !word_is_finite(a) || !word_is_finite(b) { return word_nan_id(a.fmt_id); }
    wl_from_step_id(a.fmt_id, wl_to_step(a).wrapping_mul(wl_to_step(b)))
}

pub fn word_ring_mul_mod(a: SbpWord, b: SbpWord, m: SbpWord) -> SbpWord {
    if !word_is_pos(m) { return word_zero_id(m.fmt_id); }
    let mv = wl_to_step(m);
    if mv <= 0 { return word_zero_id(m.fmt_id); }
    let xv = wl_mod_euc(wl_to_step(a), mv) as i128;
    let yv = wl_mod_euc(wl_to_step(b), mv) as i128;
    wl_from_step_id(m.fmt_id, ((xv * yv) % (mv as i128)) as i64)
}

pub fn word_ring_pow(base: SbpWord, mut exp: u64) -> SbpWord {
    let mut res: i64 = 1;
    let mut cur = wl_to_step(base);
    while exp > 0 {
        if exp & 1 == 1 { res = res.wrapping_mul(cur); }
        exp >>= 1;
        if exp > 0 { cur = cur.wrapping_mul(cur); }
    }
    wl_from_step_id(base.fmt_id, res)
}

pub fn word_ring_pow_mod(base: SbpWord, exp_w: SbpWord, m: SbpWord) -> SbpWord {
    if !word_is_pos(m) { return word_zero_id(m.fmt_id); }
    let mv = wl_to_step(m);
    if mv <= 0 { return word_zero_id(m.fmt_id); }
    let mm = mv as i128;
    let mut res: i128 = 1 % mm;
    let mut cur = wl_mod_euc(wl_to_step(base), mv) as i128;
    let mut e = wl_to_step(exp_w).unsigned_abs();
    while e > 0 {
        if e & 1 == 1 { res = (res * cur) % mm; }
        e >>= 1;
        if e > 0 { cur = (cur * cur) % mm; }
    }
    wl_from_step_id(m.fmt_id, res as i64)
}

pub fn word_sdiv(a: SbpWord, b: SbpWord) -> SbpWord {
    if word_is_zero(b) || !word_is_finite(a) || !word_is_finite(b) { return word_zero_id(a.fmt_id); }
    wl_from_step_id(a.fmt_id, wl_sdiv_i64(wl_to_step(a), wl_to_step(b)))
}

pub fn word_srem(a: SbpWord, b: SbpWord) -> SbpWord {
    if word_is_zero(b) || !word_is_finite(a) || !word_is_finite(b) { return word_zero_id(a.fmt_id); }
    let x = wl_to_step(a);
    let y = wl_to_step(b);
    wl_from_step_id(a.fmt_id, x - wl_sdiv_i64(x, y) * y)
}

pub fn word_gcd(a: SbpWord, b: SbpWord) -> SbpWord {
    wl_from_step_id(a.fmt_id, wl_gcd_u64(wl_to_step(a).unsigned_abs(), wl_to_step(b).unsigned_abs()) as i64)
}

pub fn word_mod_inverse(a: SbpWord, m: SbpWord) -> Option<SbpWord> {
    if !word_is_pos(m) { return None; }
    let (mut r0, mut r1) = (wl_to_step(a), wl_to_step(m));
    if r1 <= 0 { return None; }
    let mv = r1;
    let (mut s0, mut s1) = (1i64, 0i64);
    while r1 != 0 {
        let q = wl_sdiv_i64(r0, r1);
        let r2 = r0 - q * r1;
        let s2 = s0 - q * s1;
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
    }
    if r0 < 0 { r0 = -r0; s0 = -s0; }
    if r0 != 1 { None } else { Some(wl_from_step_id(m.fmt_id, wl_mod_euc(s0, mv))) }
}

fn wl_radical(n: SbpWord) -> SbpWord {
    let mut x = wl_to_step(n);
    if x <= 1 { return word_step_id(n.fmt_id); }
    let mut rad: i64 = 1;
    let mut d: i64 = 2;
    while d <= x / d {
        if x % d == 0 {
            rad *= d;
            while x % d == 0 { x /= d; }
        }
        d += 1;
    }
    if x > 1 { rad *= x; }
    wl_from_step_id(n.fmt_id, rad)
}

fn wl_von_mangoldt_base(n: SbpWord) -> SbpWord {
    let mut x = wl_to_step(n);
    if x <= 1 { return word_step_id(n.fmt_id); }
    let mut d: i64 = 2;
    while d <= x / d {
        if x % d == 0 {
            while x % d == 0 { x /= d; }
            return wl_from_step_id(n.fmt_id, if x == 1 { d } else { 1 });
        }
        d += 1;
    }
    wl_from_step_id(n.fmt_id, x)
}

// ============================================================================
// N01-N08
// ============================================================================

pub fn n01_not_sign(c: SbpWord) -> SbpWord { word_make_id(c.fmt_id, klein_mirror(c.fmt(), c.bits, true, false)) }
pub fn n01_not_mult(c: SbpWord) -> SbpWord { word_make_id(c.fmt_id, klein_mirror(c.fmt(), c.bits, false, true)) }
pub fn n01_not_msb(c: SbpWord) -> SbpWord { word_make_id(c.fmt_id, klein_mirror(c.fmt(), c.bits, true, true)) }
pub fn n01_disp2(c: SbpWord) -> SbpWord { c + c }
pub fn n01_chamber2(c: SbpWord) -> u8 {
    if c.fmt().width < 2 { return 0; }
    (((c.bits & c.fmt().mask) >> (c.fmt().width - 2)) & 3) as u8
}
pub fn n01_quarter_shift(c: SbpWord) -> SbpWord {
    if c.fmt().width < 2 { return word_zero_id(c.fmt_id); }
    word_make_id(c.fmt_id, wline_add(c.fmt().width, 0, c.bits & c.fmt().mask, 1u64 << (c.fmt().width - 2)))
}
pub fn n01_signed_word(c: SbpWord) -> SbpWord {
    let v = c.bits & c.fmt().mask;
    let h = c.fmt().msb;
    if v < h { return word_make_id(c.fmt_id, v); }
    let mag_off = wline_sub(c.fmt().width, 0, v, h);
    word_make_id(c.fmt_id, h + mag_off) + word_step_id(c.fmt_id)
}
pub fn n01_of_signed_word(k: SbpWord) -> SbpWord {
    if word_is_neg(k) { return word_make_id(k.fmt_id, k.bits & k.fmt().mask); }
    let adj = k - word_step_id(k.fmt_id);
    word_make_id(k.fmt_id, (adj.bits & k.fmt().mask) | k.fmt().msb)
}

pub fn n02_is_disk(r: SbpWord) -> bool { word_is_pos(r) && word_cmp(r, word_one_id(r.fmt_id)) < 0 }
pub fn n02_is_exterior(r: SbpWord) -> bool { word_is_pos(r) && word_cmp(r, word_one_id(r.fmt_id)) >= 0 }
pub fn n02_rad_recip(r: SbpWord) -> SbpWord { !r }
pub fn n02_scalar_to_rho(w: SbpWord) -> SbpWord {
    if w.fmt().width < 2 { return word_zero_id(w.fmt_id); }
    word_make_id(w.fmt_id, wline_sub(w.fmt().width, 0, w.bits & w.fmt().mask, 1u64 << (w.fmt().width - 2)))
}

pub fn n03_phase_rot90(t: SbpWord) -> SbpWord { n01_quarter_shift(t) }
pub fn n03_phase_conj(t: SbpWord) -> SbpWord { n01_not_sign(t) }
pub fn n03_phase_neg(t: SbpWord) -> SbpWord { n01_not_msb(t) }
pub fn n03_phase_imag(t: SbpWord) -> SbpWord { n01_not_mult(t) }
pub fn n03_phase_disp2(t: SbpWord) -> SbpWord {
    word_make_id(t.fmt_id, wline_add(t.fmt().width, 0, wline_add(t.fmt().width, 0, t.bits, t.bits), 1))
}

pub fn n04_gray_not_sign(g: SbpWord) -> SbpWord {
    if g.fmt().width < 1 { return word_zero_id(g.fmt_id); }
    word_make_id(g.fmt_id, (g.bits & g.fmt().mask) ^ (1u64 << (g.fmt().width - 1)))
}
pub fn n04_gray_not_mult(g: SbpWord) -> SbpWord {
    if g.fmt().width < 2 { return word_zero_id(g.fmt_id); }
    word_make_id(g.fmt_id, (g.bits & g.fmt().mask) ^ (1u64 << (g.fmt().width - 2)))
}
pub fn n04_gray_not_msb(g: SbpWord) -> SbpWord {
    if g.fmt().width < 2 { return word_zero_id(g.fmt_id); }
    word_make_id(g.fmt_id, (g.bits & g.fmt().mask) ^ ((1u64 << (g.fmt().width - 1)) | (1u64 << (g.fmt().width - 2))))
}
pub fn n04_gray_circle_step_xor(t: SbpWord) -> SbpWord {
    let v = t.bits & t.fmt().mask;
    word_make_id(t.fmt_id, gray_encode(v) ^ gray_encode(wline_add(t.fmt().width, 0, v, 1)))
}

pub fn n05_crebase(m: SbpWord, x: SbpWord, num: SbpWord, den: SbpWord) -> SbpWord {
    if word_is_zero(den) { return m; }
    m + (((x - m) * num) / den)
}
pub fn n05_lerp(a: SbpWord, b: SbpWord, num: SbpWord, den: SbpWord) -> SbpWord { n05_crebase(a, b, num, den) }
pub fn n05_mobius_u_to_r(u: SbpWord) -> Rat {
    let one = word_one_id(u.fmt_id);
    Rat { num: u - one, den: u + one }
}

pub fn n06_not_rebase(b: SbpWord) -> SbpWord { !b }
pub fn n06_is_fine(b: SbpWord) -> bool { n02_is_disk(b) }
pub fn n06_is_coarse(b: SbpWord) -> bool { n02_is_exterior(b) }
pub fn n06_rebase_compose(b1: SbpWord, b2: SbpWord) -> SbpWord { b1 * b2 }
pub fn n06_rebase_ratio(b1: SbpWord, b2: SbpWord) -> SbpWord { b1 / b2 }

fn wl_rad_is_disk(w: u8, r: u64) -> bool {
    if w < 3 { return false; }
    let v = r & mask_w(w);
    v >= 2 && v < (1u64 << (w - 1))
}
fn wl_rad_is_ext(w: u8, r: u64) -> bool {
    if w < 3 { return false; }
    let m = mask_w(w);
    let v = r & m;
    v >= (1u64 << (w - 1)) && v <= m - 2
}
pub fn n07_cx_spiral_step(wr: u8, wt: u8, w: u64) -> u64 { wline_add(wr.wrapping_add(wt), 0, w, 1) }
pub fn n07_cx_gray_recip(wr: u8, wt: u8, g: u64) -> u64 {
    let w = wr.wrapping_add(wt);
    if w < 1 { return 0; }
    (g & mask_w(w)) ^ (1u64 << (w - 1))
}
pub fn n07_cx_is_disk(wr: u8, wt: u8, w: u64) -> bool {
    wl_rad_is_disk(wr, if wt >= 64 { 0 } else { (w & mask_w(wr.wrapping_add(wt))) >> wt })
}
pub fn n07_cx_is_exterior(wr: u8, wt: u8, w: u64) -> bool {
    wl_rad_is_ext(wr, if wt >= 64 { 0 } else { (w & mask_w(wr.wrapping_add(wt))) >> wt })
}
pub fn n07_cx_is_sentinel(wr: u8, wt: u8, w: u64) -> bool {
    !n07_cx_is_disk(wr, wt, w) && !n07_cx_is_exterior(wr, wt, w)
}

pub fn n08_sent_neg(s: u8) -> u8 { sentinel2_neg(s & 3) }
pub fn n08_sent_add(a: u8, b: u8) -> u8 {
    let (x, y) = (a & 3, b & 3);
    if x == 3 || y == 3 { 3 } else if x == 0 { y } else if y == 0 { x } else if x == y { x } else { 3 }
}
pub fn n08_sent_mul(a: u8, b: u8) -> u8 {
    let (x, y) = (a & 3, b & 3);
    if x == 3 || y == 3 { 3 } else if x == 0 && y == 0 { 0 } else if x == 0 || y == 0 { 3 } else if x == y { 2 } else { 1 }
}
pub fn n08_sent_recip(s: u8) -> u8 { match s & 3 { 0 => 2, 1 | 2 => 0, _ => 3 } }
pub fn n08_sent_embed(fmt: &Format, s: u8) -> SbpWord {
    match s & 3 {
        0 => word_zero(fmt),
        1 => word_make(fmt, fmt.neg_inf),
        2 => word_make(fmt, fmt.pos_inf),
        _ => word_nan(fmt),
    }
}
pub fn n08_sent_project(w: SbpWord) -> Option<u8> {
    let c = w.bits & w.fmt().mask;
    if c == w.fmt().zero { Some(0) }
    else if c == w.fmt().neg_inf { Some(1) }
    else if c == w.fmt().pos_inf { Some(2) }
    else if c == w.fmt().nan { Some(3) }
    else { None }
}

// ============================================================================
// N09-N16
// ============================================================================

pub fn n09_radial_decay(log_word: SbpWord, sn: SbpWord, sd: SbpWord) -> SbpWord {
    if word_is_zero(sd) || !word_is_pos(log_word) { return word_nan_id(log_word.fmt_id); }
    if word_cmp(sn, sd) == 0 { return !log_word; }
    if word_is_zero(sn) { return word_one_id(log_word.fmt_id); }
    if word_cmp(sn, -sd) == 0 { return log_word; }
    let inv = !log_word;
    let one = word_one_id(inv.fmt_id);
    let d_inv = inv - one;
    one + word_sdiv(word_ring_mul(d_inv, sn), sd)
}

pub fn n09a_spf(n: SbpWord) -> SbpWord {
    let step = word_step_id(n.fmt_id);
    if !word_is_pos(n) { return word_zero_id(n.fmt_id); }
    if word_cmp(n, step) == 0 { return step; }
    let mut d = step + step;
    for _ in 0..512 {
        if word_cmp(word_ring_mul(d, d), n) > 0 { break; }
        if word_is_zero(word_mod_euc(n, d)) { return d; }
        d = d + step;
    }
    n
}

pub fn n09a_is_prime(n: SbpWord) -> bool {
    let step = word_step_id(n.fmt_id);
    word_cmp(n, step + step) >= 0 && word_cmp(n09a_spf(n), n) == 0
}

pub fn n09a_sieve_coprime(primes: &[SbpWord], n: SbpWord) -> bool {
    primes.iter().all(|&p| !word_is_pos(p) || !word_is_zero(word_mod_euc(n, p)))
}

pub fn n09b_sbp_riemann_sum(fmt: &Format, words: &[SbpWord]) -> SbpWord {
    words.iter().copied().fold(word_zero(fmt), |acc, w| acc + w)
}

pub fn n10_phase_osc_polar(fmt: &Format, rho_disp: SbpWord, sn: SbpWord, sd: SbpWord, tn: SbpWord, td: SbpWord) -> Vec2 {
    let dr = if word_is_zero(sd) { word_zero(fmt) } else { word_sdiv(word_ring_mul(rho_disp, sn), sd) };
    let dt = if word_is_zero(td) { word_zero(fmt) } else { word_sdiv(word_ring_mul(rho_disp, tn), td) };
    Vec2 { v1: word_one(fmt) - dr, v2: -dt }
}

pub fn n11_gauss_kernel(t_num: SbpWord, t_den: SbpWord, d: SbpWord) -> SbpWord {
    if word_is_zero(t_den) { return word_nan_id(t_num.fmt_id); }
    let d2 = word_ring_mul(d, d);
    let step_d = word_ring_mul(d2, wl_from_step_id(t_num.fmt_id, t_num.fmt().rdx as i64));
    word_one_id(t_num.fmt_id) - word_sdiv(word_ring_mul(t_num, step_d), t_den)
}
pub fn n11_gauss_time_mirror(t_num: SbpWord, t_den: SbpWord) -> Rat { Rat { num: t_den, den: t_num } }

pub fn n12_qleg_neg_one(p: SbpWord) -> SbpWord {
    let step = word_step_id(p.fmt_id);
    let two = step + step;
    if word_cmp(p, two) <= 0 || word_is_zero(word_mod_euc(p, two)) { return word_zero_id(p.fmt_id); }
    let half_pm1 = word_divmod(p - step, two).q;
    if word_is_zero(word_mod_euc(half_pm1, two)) { word_one_id(p.fmt_id) } else { word_neg_one_id(p.fmt_id) }
}

pub fn n12_binom(n: SbpWord, mut k: SbpWord) -> SbpWord {
    let step = word_step_id(n.fmt_id);
    if word_is_neg(k) || word_cmp(k, n) > 0 { return word_zero_id(n.fmt_id); }
    let nk = n - k;
    if word_cmp(k, nk) > 0 { k = nk; }
    let mut res = step;
    let mut i = word_zero_id(n.fmt_id);
    for _ in 0..512 {
        if word_cmp(i, k) >= 0 { break; }
        res = word_ring_mul(res, n - i);
        i = i + step;
        res = word_divmod(res, i).q;
    }
    res
}

pub fn n13_sdiv(a: SbpWord, b: SbpWord) -> SbpWord { word_sdiv(a, b) }
pub fn n13_srem(a: SbpWord, b: SbpWord) -> SbpWord { word_srem(a, b) }
pub fn n13_mat2_mul(a: Mat2, b: Mat2) -> Mat2 {
    Mat2 {
        m11: a.m11 * b.m11 + a.m12 * b.m21,
        m12: a.m11 * b.m12 + a.m12 * b.m22,
        m21: a.m21 * b.m11 + a.m22 * b.m21,
        m22: a.m21 * b.m12 + a.m22 * b.m22,
    }
}
pub fn n13_mat2_det(a: Mat2) -> SbpWord { a.m11 * a.m22 - a.m12 * a.m21 }
pub fn n13_mat2_trace(a: Mat2) -> SbpWord { a.m11 + a.m22 }
pub fn n13_kuttaka_mat(q: SbpWord) -> Mat2 {
    Mat2 { m11: word_zero_id(q.fmt_id), m12: word_one_id(q.fmt_id), m21: word_one_id(q.fmt_id), m22: -q }
}
pub fn n13_mat2_euler_poly(a: Mat2, z: SbpWord) -> SbpWord {
    (word_one_id(z.fmt_id) - n13_mat2_trace(a) * z) + (n13_mat2_det(a) * (z * z))
}
pub fn n13b_gcf_eval(a: &[SbpWord], b: &[SbpWord], k: usize) -> Rat {
    let mut p0 = b[0];
    let mut q0 = word_one_id(b[0].fmt_id);
    if k == 0 { return Rat { num: p0, den: q0 }; }
    let mut p1 = b[1] * p0 + a[1];
    let mut q1 = b[1];
    for j in 2..=k {
        let pn = b[j] * p1 + a[j] * p0;
        let qn = b[j] * q1 + a[j] * q0;
        p0 = p1; q0 = q1; p1 = pn; q1 = qn;
    }
    Rat { num: p1, den: q1 }
}
pub fn n13c_ram_exp_pade(u: SbpWord, v: SbpWord, k: usize) -> Rat {
    let (mut p0, mut q0) = (word_one_id(u.fmt_id), word_zero_id(u.fmt_id));
    let (mut p1, mut q1) = (word_scale_nat(v, 2), word_one_id(u.fmt_id));
    let aj = u * u;
    for j in 1..=k {
        let bj = word_scale_nat(v, (4 * j + 2) as u64);
        let pn = bj * p1 + aj * p0;
        let qn = bj * q1 + aj * q0;
        p0 = p1; q0 = q1; p1 = pn; q1 = qn;
    }
    let uq = u * q1;
    Rat { num: p1 + uq, den: p1 - uq }
}
pub fn n13d_cubic_kuttaka_step(a: SbpWord, b: SbpWord, c: SbpWord) -> Triple {
    if word_is_zero(c) { return Triple { a, b, c: word_zero_id(c.fmt_id) }; }
    let q2 = if word_is_zero(b) { word_zero_id(b.fmt_id) } else { word_sdiv(a, b) };
    let r2 = a - word_ring_mul(q2, b);
    Triple { a: b, b: c, c: word_srem(r2, c) }
}
pub fn n13d_padovan(fmt: &Format, k: usize) -> SbpWord {
    let step = word_step(fmt);
    if k <= 2 { return step; }
    let (mut p0, mut p1, mut p2) = (step, step, step);
    for _ in 3..=k {
        let pn = p0 + p1;
        p0 = p1; p1 = p2; p2 = pn;
    }
    p2
}
pub fn n13e_dtuple_step(t: &mut [SbpWord]) {
    let d = t.len();
    if d < 2 || word_is_zero(t[d - 1]) { return; }
    let mut rem = t[0];
    for &m in &t[1..d - 1] {
        if !word_is_zero(m) { rem = rem - word_ring_mul(word_sdiv(rem, m), m); }
    }
    let r_new = word_srem(rem, t[d - 1]);
    for i in 0..d - 1 { t[i] = t[i + 1]; }
    t[d - 1] = r_new;
}
pub fn n13f_coprime_part(f: SbpWord, m: SbpWord) -> SbpWord {
    if !word_is_pos(m) || !word_is_pos(f) { return word_zero_id(m.fmt_id); }
    let step = word_step_id(m.fmt_id);
    let mut r = m;
    for _ in 0..64 {
        let g = word_gcd(r, f);
        if word_cmp(g, step) <= 0 { break; }
        r = word_divmod(r, g).q;
    }
    r
}
pub fn n13f_coprime_lift(n: SbpWord, f: SbpWord, m: SbpWord) -> SbpWord {
    if !word_is_pos(f) || !word_is_pos(m) { return word_zero_id(f.fmt_id); }
    let step = word_step_id(f.fmt_id);
    let m_cop = n13f_coprime_part(f, m);
    let n0 = word_mod_euc(n, f);
    if word_cmp(m_cop, step) <= 0 { return n0; }
    let Some(inv) = word_mod_inverse(f, m_cop) else { return n0; };
    let k = word_mod_euc(word_ring_mul(step - n0, inv), m_cop);
    n0 + word_ring_mul(f, k)
}

pub fn n14_divisor_count(n: SbpWord) -> SbpWord {
    if !word_is_pos(n) { return word_zero_id(n.fmt_id); }
    let step = word_step_id(n.fmt_id);
    let two = step + step;
    let mut cnt = word_zero_id(n.fmt_id);
    let mut d = step;
    for _ in 0..512 {
        if word_cmp(word_ring_mul(d, d), n) > 0 { break; }
        let dm = word_divmod(n, d);
        if word_is_zero(dm.r) { cnt = cnt + if word_cmp(dm.q, d) == 0 { step } else { two }; }
        d = d + step;
    }
    cnt
}
pub fn n14_divisor_sum(n: SbpWord) -> SbpWord {
    if !word_is_pos(n) { return word_zero_id(n.fmt_id); }
    let step = word_step_id(n.fmt_id);
    let mut sum = word_zero_id(n.fmt_id);
    let mut d = step;
    for _ in 0..512 {
        if word_cmp(word_ring_mul(d, d), n) > 0 { break; }
        let dm = word_divmod(n, d);
        if word_is_zero(dm.r) {
            sum = sum + d;
            if word_cmp(dm.q, d) != 0 { sum = sum + dm.q; }
        }
        d = d + step;
    }
    sum
}

pub fn n15_chebyshev_lcm(x: SbpWord) -> SbpWord {
    let step = word_step_id(x.fmt_id);
    let mut res = step;
    let mut i = step + step;
    for _ in 0..512 {
        if word_cmp(i, x) > 0 { break; }
        let g = word_gcd(res, i);
        res = word_ring_mul(word_divmod(res, g).q, i);
        i = i + step;
    }
    res
}
pub fn n15_chebyshev_theta_primorial(x: SbpWord) -> SbpWord {
    let step = word_step_id(x.fmt_id);
    let mut res = step;
    let mut i = step + step;
    for _ in 0..512 {
        if word_cmp(i, x) > 0 { break; }
        if n09a_is_prime(i) { res = word_ring_mul(res, i); }
        i = i + step;
    }
    res
}
pub fn n15_von_mangoldt_sbp(base_log_word: SbpWord, n: SbpWord) -> SbpWord {
    if word_cmp(wl_von_mangoldt_base(n), word_step_id(n.fmt_id)) > 0 { base_log_word } else { word_one_id(base_log_word.fmt_id) }
}

pub fn n16_is_squarefree(n: SbpWord) -> bool { word_is_pos(n) && word_cmp(wl_radical(n), n) == 0 }
pub fn n16_rad_product(a: SbpWord, b: SbpWord, c: SbpWord) -> SbpWord {
    let step = word_step_id(a.fmt_id);
    if !word_is_pos(a) || !word_is_pos(b) || !word_is_pos(c) { return step; }
    let r1 = wl_radical(a);
    let r12 = word_ring_mul(r1, wl_radical(n13f_coprime_part(r1, b)));
    word_ring_mul(r12, wl_radical(n13f_coprime_part(r12, c)))
}

// ============================================================================
// N17-N33
// ============================================================================

pub fn n17a_mat2_gram(a: Mat2) -> Metric2 {
    Metric2 {
        g11: a.m11 * a.m11 + a.m21 * a.m21,
        g12: a.m11 * a.m12 + a.m21 * a.m22,
        g22: a.m12 * a.m12 + a.m22 * a.m22,
    }
}
pub fn n17a_lat_adj(a: Mat2) -> Mat2 { Mat2 { m11: a.m22, m12: -a.m12, m21: -a.m21, m22: a.m11 } }
pub fn n17a_hecke_neighbour(p: SbpWord, idx: SbpWord) -> Mat2 {
    if word_is_zero(idx) {
        Mat2 { m11: p, m12: word_zero_id(p.fmt_id), m21: word_zero_id(p.fmt_id), m22: word_one_id(p.fmt_id) }
    } else {
        Mat2 { m11: word_one_id(p.fmt_id), m12: idx - word_step_id(idx.fmt_id), m21: word_zero_id(p.fmt_id), m22: p }
    }
}

pub fn n18_geom_sum(n_steps: usize, x: SbpWord, y: SbpWord) -> SbpWord {
    let mut sum = word_zero_id(x.fmt_id);
    let mut ypow = word_one_id(x.fmt_id);
    for _ in 0..n_steps { sum = sum * x + ypow; ypow = ypow * y; }
    sum
}
pub fn n18_quad_eval_hom(a: SbpWord, b: SbpWord, c: SbpWord, p: SbpWord, q: SbpWord) -> SbpWord {
    (a * (p * p) + b * (p * q)) + c * (q * q)
}

pub fn n19_frob_pow(p: SbpWord, a: SbpWord, m: SbpWord) -> SbpWord { word_ring_pow_mod(a, p, m) }
pub fn n19_hensel_inv_step(a: SbpWord, u: SbpWord, m_sq: SbpWord) -> SbpWord {
    let step = word_step_id(a.fmt_id);
    let two = step + step;
    word_mod_euc(word_ring_mul(u, two - word_ring_mul(a, u)), m_sq)
}
pub fn n19_hensel_sqrt_step(d: SbpWord, x: SbpWord, u: SbpWord, m_sq: SbpWord) -> SbpWord {
    word_mod_euc(x - word_ring_mul(word_ring_mul(x, x) - d, u), m_sq)
}

pub fn n20_affine_mat(a: SbpWord, b: SbpWord) -> Mat2 {
    Mat2 { m11: a, m12: b, m21: word_zero_id(a.fmt_id), m22: word_one_id(a.fmt_id) }
}
pub fn n20_coboundary(m: SbpWord, chi_g: SbpWord, u: SbpWord) -> SbpWord {
    word_mod_euc(word_ring_mul(chi_g - word_step_id(m.fmt_id), u), m)
}
pub fn n20a_cup_1_1(m: SbpWord, chi2_g: SbpWord, c1_g: SbpWord, c2_h: SbpWord) -> SbpWord {
    word_mod_euc(word_ring_mul(word_ring_mul(c1_g, chi2_g), c2_h), m)
}
pub fn n20a_norm_sum(m: SbpWord, chi_g: SbpWord, n_steps: usize) -> SbpWord {
    if !word_is_pos(m) { return word_zero_id(m.fmt_id); }
    let step = word_step_id(m.fmt_id);
    let mut acc = word_zero_id(m.fmt_id);
    let mut pw = word_mod_euc(step, m);
    let ch = word_mod_euc(chi_g, m);
    for _ in 0..n_steps {
        acc = word_mod_euc(acc + pw, m);
        pw = word_ring_mul_mod(pw, ch, m);
    }
    acc
}

pub fn n21_sigma_pow(k: u32, n: SbpWord) -> SbpWord {
    if !word_is_pos(n) { return word_zero_id(n.fmt_id); }
    let step = word_step_id(n.fmt_id);
    let mut sum = word_zero_id(n.fmt_id);
    let mut d = step;
    for _ in 0..512 {
        if word_cmp(word_ring_mul(d, d), n) > 0 { break; }
        let dm = word_divmod(n, d);
        if word_is_zero(dm.r) {
            sum = sum + word_ring_pow(d, k as u64);
            if word_cmp(dm.q, d) != 0 { sum = sum + word_ring_pow(dm.q, k as u64); }
        }
        d = d + step;
    }
    sum
}
pub fn n21_uhp_cusp_steps(mut p: SbpWord, mut q: SbpWord) -> SbpWord {
    let step = word_step_id(p.fmt_id);
    let mut steps = word_zero_id(p.fmt_id);
    for _ in 0..128 {
        if word_is_zero(q) { break; }
        let r = word_srem(p, q);
        p = q; q = r; steps = steps + step;
    }
    steps
}
pub fn n21a_eis_mul(x: EisInt, y: EisInt) -> EisInt {
    EisInt { a: x.a * y.a - x.b * y.b, b: (x.a * y.b + x.b * y.a) - x.b * y.b }
}
pub fn n21a_eis_conj(x: EisInt) -> EisInt { EisInt { a: x.a - x.b, b: -x.b } }
pub fn n21a_eis_is_unit(x: EisInt) -> bool {
    let norm = (x.a * x.a - x.a * x.b) + x.b * x.b;
    word_cmp(norm, word_one_id(x.a.fmt_id)) == 0
}
pub fn n21a_eis_parity_fwd(p: EisParity) -> Vec2 {
    let mut v2 = p.j + p.j;
    if p.odd { v2 = v2 + word_step_id(p.i.fmt_id); }
    Vec2 { v1: p.i + p.j, v2 }
}
pub fn n21a_eis_parity_inv(x: SbpWord, y: SbpWord) -> EisParity {
    let step = word_step_id(x.fmt_id);
    let dm = word_divmod(y, step + step);
    EisParity { i: x - dm.q, j: dm.q, odd: !word_is_zero(dm.r) }
}

pub fn n22_walsh_char(k: SbpWord, x: SbpWord) -> SbpWord {
    if ((k.bits & x.bits) & k.fmt().mask).count_ones() & 1 == 1 {
        word_neg_one_id(k.fmt_id)
    } else {
        word_one_id(k.fmt_id)
    }
}
pub fn n22_hadamard_sequency(k: SbpWord, x: SbpWord) -> SbpWord {
    n22_walsh_char(word_make_id(k.fmt_id, gray_encode(k.bits & k.fmt().mask)), x)
}

pub fn n23_idele_norm(arch: SbpWord, fin_words: &[SbpWord]) -> SbpWord {
    let prod = fin_words.iter().copied().fold(word_one_id(arch.fmt_id), |acc, w| acc * w);
    arch / prod
}
pub fn n23_idele_inv(a: SbpWord) -> SbpWord { !a }

pub fn n24_spec_mirror(m: SbpWord, t: SbpWord, sigma: SbpWord) -> Vec2 {
    Vec2 { v1: t, v2: (m + m) - sigma }
}
pub fn n24_spec_quad_sum(fmt: &Format, cs: &[SbpWord]) -> SbpWord {
    cs.iter().copied().fold(word_zero(fmt), |acc, c| acc + c * c)
}
pub fn n24_idele_even(w: SbpWord) -> SbpWord { w + (-w) }

pub fn n25_ray_norm2(lr: SbpWord, li: SbpWord) -> SbpWord { lr * lr + li * li }
pub fn n25_abel_sum_parts(fmt: &Format, a: &[SbpWord], w: &[SbpWord]) -> SbpWord {
    let n = a.len().min(w.len());
    if n == 0 { return word_zero(fmt); }
    let mut big_a = word_zero(fmt);
    let mut acc = word_zero(fmt);
    for k in 0..n - 1 {
        big_a = big_a + a[k];
        acc = acc + big_a * (w[k] - w[k + 1]);
    }
    big_a = big_a + a[n - 1];
    acc + big_a * w[n - 1]
}

pub fn n26_chi5_polar(wt: u8, n: SbpWord) -> Chi5Polar {
    let step = word_step_id(n.fmt_id);
    let w1 = step;
    let w2 = w1 + step;
    let w3 = w2 + step;
    let w5 = w3 + w2;
    let r = word_mod_euc(n, w5);
    if word_is_zero(r) { return Chi5Polar { is_zero: true, theta: 0 }; }
    if wt < 2 { return Chi5Polar { is_zero: false, theta: 0 }; }
    let q = 1u64 << (wt - 2);
    let theta = if word_cmp(r, w1) == 0 { 0 }
        else if word_cmp(r, w2) == 0 { q }
        else if word_cmp(r, w3) == 0 { 3 * q }
        else { 2 * q };
    Chi5Polar { is_zero: false, theta }
}
pub fn n26_chi5_reim(n: SbpWord) -> Chi5ReIm {
    let step = word_step_id(n.fmt_id);
    let w1 = step;
    let w2 = w1 + step;
    let w3 = w2 + step;
    let w5 = w3 + w2;
    let r = word_mod_euc(n, w5);
    let (z, o, no) = (word_zero_id(n.fmt_id), word_one_id(n.fmt_id), word_neg_one_id(n.fmt_id));
    if word_cmp(r, w1) == 0 { Chi5ReIm { re: o, im: z } }
    else if word_cmp(r, w2) == 0 { Chi5ReIm { re: z, im: o } }
    else if word_cmp(r, w3) == 0 { Chi5ReIm { re: z, im: no } }
    else if word_is_zero(r) { Chi5ReIm { re: z, im: z } }
    else { Chi5ReIm { re: no, im: z } }
}
pub fn n26_chi5_partial_sum(n: SbpWord) -> Vec2 {
    let step = word_step_id(n.fmt_id);
    let (mut sr, mut si, mut k) = (word_zero_id(n.fmt_id), word_zero_id(n.fmt_id), step);
    for _ in 0..512 {
        if word_cmp(k, n) > 0 { break; }
        let c = n26_chi5_reim(k);
        sr = sr + c.re; si = si + c.im;
        k = k + step;
    }
    Vec2 { v1: sr, v2: si }
}

pub fn n27_disc_diff(xs: &[SbpWord], i: usize) -> SbpWord {
    xs[i + 1] - xs[i]
}
pub fn n27_cayley_u(a: SbpWord, b: SbpWord) -> Rat { Rat { num: b - a, den: b + a } }

pub fn n28_pell_norm(d: SbpWord, p: SbpWord, q: SbpWord) -> SbpWord { p * p - d * (q * q) }
pub fn n28_pell_mul(d: SbpWord, p1: SbpWord, q1: SbpWord, p2: SbpWord, q2: SbpWord) -> Vec2 {
    Vec2 { v1: p1 * p2 + d * (q1 * q2), v2: p1 * q2 + q1 * p2 }
}
pub fn n28_sinh_offset(w: SbpWord) -> SbpWord { w - !w }
pub fn n28_lambert_tanh_cf(u: SbpWord, v: SbpWord, k: usize) -> Rat {
    let (mut p0, mut q0) = (word_one_id(u.fmt_id), word_zero_id(u.fmt_id));
    let (mut p1, mut q1) = (v, word_one_id(u.fmt_id));
    let aj = u * u;
    for j in 1..=k {
        let bj = word_scale_nat(v, (2 * j + 1) as u64);
        let pn = bj * p1 + aj * p0;
        let qn = bj * q1 + aj * q0;
        p0 = p1; q0 = q1; p1 = pn; q1 = qn;
    }
    Rat { num: u * q1, den: p1 }
}
fn ram_atanh_pq(a: SbpWord, b: SbpWord, k: usize) -> (SbpWord, SbpWord) {
    let (mut p0, mut q0) = (word_one_id(a.fmt_id), word_zero_id(a.fmt_id));
    let (mut p1, mut q1) = (b, word_one_id(a.fmt_id));
    let a2 = a * a;
    for j in 1..=k {
        let bj = word_scale_nat(b, (2 * j + 1) as u64);
        let aj = -word_scale_nat(a2, (j * j) as u64);
        let pn = bj * p1 + aj * p0;
        let qn = bj * q1 + aj * q0;
        p0 = p1; q0 = q1; p1 = pn; q1 = qn;
    }
    (p1, q1)
}
pub fn n28b_ram_atanh_cf(a: SbpWord, b: SbpWord, k: usize) -> Rat {
    let (p, q) = ram_atanh_pq(a, b, k);
    Rat { num: b * q, den: p }
}
pub fn n28b_ram_ln_ratio(a_val: SbpWord, b_val: SbpWord, k: usize) -> Rat {
    let (a, b) = (b_val - a_val, b_val + a_val);
    let (p, q) = ram_atanh_pq(a, b, k);
    Rat { num: word_scale_nat(a, 2) * q, den: p }
}

pub fn n29_pythag_triple(m: SbpWord, n: SbpWord) -> Triple {
    let (mm, nn) = (m * m, n * n);
    Triple { a: mm - nn, b: word_scale_nat(m * n, 2), c: mm + nn }
}
pub fn n29_curve_genus(d: SbpWord) -> SbpWord {
    let step = word_step_id(d.fmt_id);
    let two = step + step;
    if word_cmp(d, step) < 0 { return word_zero_id(d.fmt_id); }
    word_divmod(word_ring_mul(d - step, d - two), two).q
}
pub fn n29_stereo_circle(p: SbpWord, q: SbpWord) -> Triple {
    let (pp, qq) = (p * p, q * q);
    Triple { a: qq - pp, b: word_scale_nat(p * q, 2), c: qq + pp }
}
pub fn n29_stereo_hyp(p: SbpWord, q: SbpWord) -> Triple {
    let (pp, qq) = (p * p, q * q);
    Triple { a: qq + pp, b: word_scale_nat(p * q, 2), c: qq - pp }
}

pub fn n30_ec_j_inv(a: SbpWord, b: SbpWord) -> Rat {
    let a34 = word_scale_nat(a * a * a, 4);
    Rat { num: word_scale_nat(a34, 1728), den: a34 + word_scale_nat(b * b, 27) }
}
pub fn n30_ec_on_curve(a: SbpWord, b: SbpWord, x: SbpWord, y: SbpWord) -> bool {
    word_cmp(y * y, (x * x * x + a * x) + b) == 0
}
pub fn n30_ec_add_mod(p: SbpWord, a: SbpWord, p1: EcPointMod, p2: EcPointMod) -> EcPointMod {
    let z = word_zero_id(p.fmt_id);
    let inf = EcPointMod { inf: true, x: z, y: z };
    if p1.inf { return p2; }
    if p2.inf { return p1; }
    if word_cmp(p, word_step_id(p.fmt_id)) <= 0 { return inf; }
    let (x1, y1) = (word_mod_euc(p1.x, p), word_mod_euc(p1.y, p));
    let (x2, y2) = (word_mod_euc(p2.x, p), word_mod_euc(p2.y, p));
    let (num, den) = if word_cmp(x1, x2) == 0 {
        if word_is_zero(word_mod_euc(y1 + y2, p)) { return inf; }
        (word_mod_euc(word_scale_nat(word_ring_mul(x1, x1), 3) + a, p), word_mod_euc(y1 + y1, p))
    } else {
        (word_mod_euc(y2 - y1, p), word_mod_euc(x2 - x1, p))
    };
    let Some(inv) = word_mod_inverse(den, p) else { return inf; };
    let lam = word_ring_mul_mod(num, inv, p);
    let x3 = word_mod_euc((word_ring_mul(lam, lam) - x1) - x2, p);
    let y3 = word_mod_euc(word_ring_mul(lam, x1 - x3) - y1, p);
    EcPointMod { inf: false, x: x3, y: y3 }
}
pub fn n30_agm_geo(a: SbpWord, b: SbpWord) -> SbpWord {
    if !word_is_pos(a) || !word_is_pos(b) { return word_nan_id(a.fmt_id); }
    let one = a.fmt().one as i128;
    let prod_pos = line_add(one, (a.bits & a.fmt().mask) as i128, (b.bits & b.fmt().mask) as i128);
    word_make_id(a.fmt_id, line_integrate(one, floor_div(line_sub(0, prod_pos, one), 2)) as u64)
}
pub fn n30a_family_a_curve(u0: SbpWord, v0: SbpWord) -> Vec2 {
    let uu = u0 * u0;
    Vec2 { v1: -word_scale_nat(uu, 3), v2: v0 * v0 + word_scale_nat(uu * u0, 2) }
}

pub fn n31_mat2_frob_norm_sq(a: Mat2) -> SbpWord {
    (a.m11 * a.m11 + a.m12 * a.m12) + (a.m21 * a.m21 + a.m22 * a.m22)
}
pub fn n31_mat2_rank_mod(p: SbpWord, a: Mat2) -> u8 {
    if word_cmp(p, word_step_id(p.fmt_id)) <= 0 { return 0; }
    if word_is_zero(word_mod_euc(a.m11, p)) && word_is_zero(word_mod_euc(a.m12, p))
        && word_is_zero(word_mod_euc(a.m21, p)) && word_is_zero(word_mod_euc(a.m22, p))
    {
        return 0;
    }
    let det = word_ring_mul(a.m11, a.m22) - word_ring_mul(a.m12, a.m21);
    if word_is_zero(word_mod_euc(det, p)) { 1 } else { 2 }
}
pub fn n31_mat2_fp_image_size(p: SbpWord, a: Mat2) -> SbpWord {
    match n31_mat2_rank_mod(p, a) {
        0 => word_step_id(p.fmt_id),
        1 => p,
        _ => word_ring_mul(p, p),
    }
}

pub fn n32_dual_reading_step(state: SbpWord, target: SbpWord) -> SbpWord { state + (target - state) }
pub fn n32_geo_reading_step(state: SbpWord, target: SbpWord) -> SbpWord { state * (target / state) }
pub fn n32_lin_solver_step(mu_num: SbpWord, mu_den: SbpWord, m0: SbpWord, b: SbpWord, x: SbpWord) -> SbpWord {
    if word_is_zero(mu_den) { return x; }
    let num = (mu_den - mu_num) * ((b - x) * mu_den - mu_num * (x - m0));
    x + (num / (mu_den * mu_den))
}
pub fn n32_mat2_mobius(m: Mat2, xn: SbpWord, xd: SbpWord) -> Rat {
    Rat { num: m.m11 * xn + m.m12 * xd, den: m.m21 * xn + m.m22 * xd }
}
pub fn n32_dff_switch_step(s: SbpWord, sth: SbpWord, m0: SbpWord, b: SbpWord, bb: SbpWord, c: SbpWord, xn: SbpWord, xd: SbpWord) -> DffStep {
    if word_cmp(s, sth) < 0 {
        DffStep { num: xn + (word_scale_nat(b, 2) + m0) * xd, den: word_scale_nat(xd, 4), is_nonlinear: false }
    } else {
        DffStep { num: (bb * c) * xd, den: xn + c * xd, is_nonlinear: true }
    }
}

pub fn n33_m2_pos_def(g: Metric2) -> bool {
    word_is_pos(g.g11) && word_is_pos(g.g11 * g.g22 - g.g12 * g.g12)
}
pub fn n33_m2_eval(g: Metric2, v: Vec2, w: Vec2) -> SbpWord {
    (g.g11 * v.v1 * w.v1 + g.g12 * (v.v1 * w.v2 + v.v2 * w.v1)) + g.g22 * v.v2 * w.v2
}
pub fn n33_m2_flat(g: Metric2, v: Vec2) -> Vec2 {
    Vec2 { v1: g.g11 * v.v1 + g.g12 * v.v2, v2: g.g12 * v.v1 + g.g22 * v.v2 }
}
pub fn n33_m2_adj_sharp(g: Metric2, a: Vec2) -> Vec2 {
    Vec2 { v1: g.g22 * a.v1 - g.g12 * a.v2, v2: -(g.g12 * a.v1) + g.g11 * a.v2 }
}
pub fn n33_m2_contract_num(g: Metric2, t: Metric2) -> SbpWord {
    (g.g22 * t.g11 - word_scale_nat(g.g12 * t.g12, 2)) + g.g11 * t.g22
}
pub fn n33_m2_pullback(j: Mat2, g: Metric2) -> Metric2 {
    let g11 = (g.g11 * (j.m11 * j.m11) + word_scale_nat(g.g12 * (j.m11 * j.m21), 2)) + g.g22 * (j.m21 * j.m21);
    let cross = j.m11 * j.m22 + j.m12 * j.m21;
    let g12 = (g.g11 * (j.m11 * j.m12) + g.g12 * cross) + g.g22 * (j.m21 * j.m22);
    let g22 = (g.g11 * (j.m12 * j.m12) + word_scale_nat(g.g12 * (j.m12 * j.m22), 2)) + g.g22 * (j.m22 * j.m22);
    Metric2 { g11, g12, g22 }
}
pub fn n33_einstein_4d_trace(r: SbpWord, lambda: SbpWord) -> SbpWord { word_scale_nat(lambda, 4) - r }
