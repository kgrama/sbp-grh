//! SBP 4-to-64-bit Number System SDK (Rust)
//! License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
//! Copyright (c) 2026 kgrama. No patent license is granted.
//!
//! Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
//! and cylinder layers (P00-P03e, P06, P85, P88, P94, P96), derived from the Rocq/Coq 9.1.1 engine.
//!
//! Zero external dependencies. Uses `u64` words and `i128`/`u128` intermediates for exact 64-bit ops.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Preset {
    Sbp4,
    Sbp6,
    Sbp8,
    Sbp16,
    Sbp32,
    Sbp48,
    Sbp64,
}

impl Preset {
    pub const ALL: [Self; 7] = [
        Self::Sbp4, Self::Sbp6, Self::Sbp8, Self::Sbp16, Self::Sbp32, Self::Sbp48, Self::Sbp64,
    ];
    pub fn from_name(s: &str) -> Option<Self> {
        match s {
            "SBP4"  => Some(Self::Sbp4),
            "SBP6"  => Some(Self::Sbp6),
            "SBP8"  => Some(Self::Sbp8),
            "SBP16" => Some(Self::Sbp16),
            "SBP32" => Some(Self::Sbp32),
            "SBP48" => Some(Self::Sbp48),
            "SBP64" => Some(Self::Sbp64),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordClass {
    Zero,
    NegInf,
    FiniteNeg,
    FinitePos,
    PosInf,
    NaN,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Base {
    pub name: &'static str,
    pub scale_num: i128,
    pub scale_den: i128,
    pub ln_base: f64,
}

impl Base {
    pub const E: Self          = Self { name: "e",          scale_num: 1,                  scale_den: 1,                 ln_base: 1.0 };
    pub const TWO: Self        = Self { name: "2",          scale_num: 693147180559945,    scale_den: 1_000_000_000_000_000, ln_base: core::f64::consts::LN_2 };
    pub const TEN: Self        = Self { name: "10",         scale_num: 2302585092994046,   scale_den: 1_000_000_000_000_000, ln_base: core::f64::consts::LN_10 };
    pub const PI: Self         = Self { name: "pi",         scale_num: 1144729885849400,   scale_den: 1_000_000_000_000_000, ln_base: 1.1447298858494002 };
    pub const PHI: Self        = Self { name: "phi",        scale_num: 481211825059603,    scale_den: 1_000_000_000_000_000, ln_base: 0.48121182505960347 };
    pub const SQRT2: Self      = Self { name: "sqrt2",      scale_num: 346573590279973,    scale_den: 1_000_000_000_000_000, ln_base: core::f64::consts::LN_2 * 0.5 };
    pub const SILVER: Self     = Self { name: "silver",     scale_num: 881373587019543,    scale_den: 1_000_000_000_000_000, ln_base: 0.881373587019543 };
    pub const PLASTIC: Self    = Self { name: "plastic",    scale_num: 281199574322962,    scale_den: 1_000_000_000_000_000, ln_base: 0.28119957432296185 };
    pub const TRIBONACCI: Self = Self { name: "tribonacci", scale_num: 609377863435976,    scale_den: 1_000_000_000_000_000, ln_base: 0.6093778634359762 };
    pub const LIGHT_MS: Self   = Self { name: "light_ms",   scale_num: 1261084567063196,   scale_den: 100_000_000_000_000,   ln_base: 12.610845670631964 };
    pub const AVOGADRO: Self   = Self { name: "avogadro",   scale_num: 5475479100511505,   scale_den: 100_000_000_000_000,   ln_base: 54.75479100511505 };
    pub const INV_ALPHA: Self  = Self { name: "inv_alpha",  scale_num: 4920243658572688,   scale_den: 1_000_000_000_000_000, ln_base: 4.920243658572688 };
    pub const ALPHA: Self      = Self { name: "alpha",      scale_num: -4920243658572688,  scale_den: 1_000_000_000_000_000, ln_base: -4.920243658572688 };

    pub const ALL: [Self; 13] = [
        Self::E, Self::TWO, Self::TEN, Self::PI, Self::PHI, Self::SQRT2,
        Self::SILVER, Self::PLASTIC, Self::TRIBONACCI, Self::LIGHT_MS,
        Self::AVOGADRO, Self::INV_ALPHA, Self::ALPHA,
    ];
}

impl Default for Base {
    fn default() -> Self { Self::E }
}

#[inline]
fn u64_mask(bits: u8) -> u64 {
    if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 }
}

#[inline]
fn abs_u128(x: i128) -> u128 {
    x.unsigned_abs()
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

pub fn normalize_base(mut b: Base) -> Base {
    if b.scale_den == 0 {
        return Base::E;
    }
    if b.scale_den < 0 {
        b.scale_num = -b.scale_num;
        b.scale_den = -b.scale_den;
    }
    let g = gcd_u128(abs_u128(b.scale_num), abs_u128(b.scale_den));
    if g > 1 {
        let neg = b.scale_num < 0;
        let an = abs_u128(b.scale_num) / g;
        let ad = abs_u128(b.scale_den) / g;
        b.scale_num = if neg { -(an as i128) } else { an as i128 };
        b.scale_den = ad as i128;
    }
    if b.ln_base == 0.0 && b.scale_num != 0 {
        b.ln_base = (b.scale_num as f64) / (b.scale_den as f64);
    }
    b
}

pub fn scale_base(base: Base, k: u64) -> Base {
    let mut b = normalize_base(base);
    if k <= 1 { return b; }
    let g = gcd_u128(k as u128, abs_u128(b.scale_den));
    let km = (k as u128) / g;
    b.scale_den = (abs_u128(b.scale_den) / g) as i128;
    b.scale_num = b.scale_num.saturating_mul(km as i128);
    b.ln_base *= k as f64;
    normalize_base(b)
}

/// Exact Rocq `Z.div` floor division (toward -infinity), used by P06/P88/P96 rebase ladders.
pub fn floor_div(mut num: i128, mut den: i128) -> i128 {
    assert!(den != 0, "division by zero");
    if den < 0 { num = -num; den = -den; }
    if num >= 0 { num / den }
    else {
        let an = abs_u128(num);
        let ad = den as u128;
        -(((an + ad - 1) / ad) as i128)
    }
}

/// Symmetric round-half-away-from-zero rational rounding (preserves `op(1/x) == 1/op(x)`).
pub fn round_half_away(mut num: i128, mut den: i128) -> i128 {
    assert!(den != 0, "division by zero");
    if den < 0 { num = -num; den = -den; }
    let neg = num < 0;
    let an = abs_u128(num);
    let ad = den as u128;
    let mut q = an / ad;
    let r = an % ad;
    if r >= ad - r { q += 1; }
    if neg { -(q as i128) } else { q as i128 }
}

fn u256_mul_div_round(mut a: u128, mut b: u128, mut den: u128) -> Option<u128> {
    let g1 = gcd_u128(a, den);
    a /= g1; den /= g1;
    let g2 = gcd_u128(b, den);
    b /= g2; den /= g2;

    let (a0, a1) = (a as u64 as u128, a >> 64);
    let (b0, b1) = (b as u64 as u128, b >> 64);
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    let lo = (p00 & 0xFFFF_FFFF_FFFF_FFFF) | (mid << 64);

    if hi == 0 {
        let mut q = lo / den;
        let r = lo % den;
        if r >= den - r { q = q.checked_add(1)?; }
        return Some(q);
    }
    if hi >= den { return None; }
    let mut q = 0u128;
    let mut rem = hi;
    for bit in (0..128).rev() {
        let top = (rem >> 127) != 0;
        rem = (rem << 1) | ((lo >> bit) & 1);
        if top || rem >= den {
            rem = rem.wrapping_sub(den);
            q |= 1u128 << bit;
        }
    }
    if rem >= den - rem {
        q = q.checked_add(1)?;
    }
    Some(q)
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Format {
    pub preset: Preset,
    pub name: &'static str,
    pub width: u8,
    pub idx_bits: u8,
    pub lin_bits: u8,
    pub rdx: u64,
    pub half: u64,
    pub quarter: u64,
    pub mask: u64,
    pub msb: u64,
    pub zero: u64,
    pub neg_inf: u64,
    pub largest_neg: u64,
    pub smallest_neg: u64,
    pub smallest_pos: u64,
    pub largest_pos: u64,
    pub pos_inf: u64,
    pub nan: u64,
    pub one: u64,
    pub neg_one: u64,
    pub base: Base,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OpResult {
    pub fmt: Format,
    pub base: Base,
    pub word: u64,
    pub scale_factor: u64,
    pub rebased: bool,
}

pub type RecoverResult = OpResult;

impl OpResult {
    fn new(fmt: Format, word: u64, scale_factor: u64) -> Self {
        Self {
            fmt,
            base: fmt.base,
            word: word & fmt.mask,
            scale_factor,
            rebased: scale_factor > 1,
        }
    }
}

impl Format {
    pub fn new(preset: Preset, base: Base) -> Self {
        let (name, width, idx_bits, lin_bits) = match preset {
            Preset::Sbp4  => ("SBP4",  4u8,  2u8,  2u8),
            Preset::Sbp6  => ("SBP6",  6u8,  2u8,  4u8),
            Preset::Sbp8  => ("SBP8",  8u8,  3u8,  5u8),
            Preset::Sbp16 => ("SBP16", 16u8, 5u8,  11u8),
            Preset::Sbp32 => ("SBP32", 32u8, 9u8,  23u8),
            Preset::Sbp48 => ("SBP48", 48u8, 12u8, 36u8),
            Preset::Sbp64 => ("SBP64", 64u8, 16u8, 48u8),
        };
        let rdx = 1u64 << lin_bits;
        let half = 1u64 << (idx_bits - 1);
        let quarter = 1u64 << (idx_bits - 2);
        let mask = u64_mask(width);
        let msb = 1u64 << (width - 1);
        let one = (half + quarter) * rdx;
        let neg_one = mask - one;
        let base = normalize_base(base);
        Self {
            preset, name, width, idx_bits, lin_bits, rdx, half, quarter, mask, msb,
            zero: 0,
            neg_inf: 1,
            largest_neg: 2,
            smallest_neg: msb - 1,
            smallest_pos: msb,
            largest_pos: mask - 2,
            pos_inf: mask - 1,
            nan: mask,
            one,
            neg_one,
            base,
        }
    }

    pub fn scaled(&self, k: u64) -> Self {
        if k <= 1 { *self } else { Self::new(self.preset, scale_base(self.base, k)) }
    }

    pub fn pack_word(&self, idx: u64, lin: u64) -> u64 {
        ((idx << self.lin_bits) | (lin & (self.rdx - 1))) & self.mask
    }

    pub fn word_idx(&self, w: u64) -> u64 { (w & self.mask) >> self.lin_bits }
    pub fn word_lin(&self, w: u64) -> u64 { w & (self.rdx - 1) }

    pub fn classify(&self, w: u64) -> WordClass {
        let c = w & self.mask;
        if c == self.zero { WordClass::Zero }
        else if c == self.neg_inf { WordClass::NegInf }
        else if c == self.pos_inf { WordClass::PosInf }
        else if c == self.nan { WordClass::NaN }
        else if c >= self.msb { WordClass::FinitePos }
        else { WordClass::FiniteNeg }
    }

    pub fn is_sentinel(&self, w: u64) -> bool {
        matches!(self.classify(w), WordClass::Zero | WordClass::NegInf | WordClass::PosInf | WordClass::NaN)
    }

    pub fn sign_by_position(&self, w: u64) -> bool { (w & self.mask) >= self.msb }

    pub fn sbp_neg(&self, w: u64) -> u64 {
        let c = w & self.mask;
        if c == self.zero || c == self.nan { c } else { self.mask - c }
    }

    /// Signed, sentinel-aware geometric ops (mirror = `one`) with automatic overflow-recovery rebase.
    pub fn unit_mul(&self, a: u64, b: u64) -> OpResult { unit_mul(self, a, b) }
    pub fn unit_div(&self, a: u64, b: u64) -> OpResult { unit_div(self, a, b) }
    pub fn unit_recip(&self, a: u64) -> OpResult       { unit_recip(self, a) }
    pub fn unit_mul_sat(&self, a: u64, b: u64) -> u64  { unit_mul_sat(self, a, b) }
    pub fn unit_div_sat(&self, a: u64, b: u64) -> u64  { unit_div_sat(self, a, b) }
    pub fn unit_recip_sat(&self, a: u64) -> u64        { unit_recip_sat(self, a) }

    /// P00F virtual sign-mirror offset sum/diff (`vadd` across `mp_pos=msb, mp_neg=msb-1`) with auto-rebase.
    pub fn log_offset_add(&self, a: u64, b: u64) -> OpResult { log_offset_add(self, a, b) }
    pub fn log_offset_sub(&self, a: u64, b: u64) -> OpResult { log_offset_sub(self, a, b) }
    pub fn log_offset_add_sat(&self, a: u64, b: u64) -> u64  { log_offset_add_sat(self, a, b) }
    pub fn log_offset_sub_sat(&self, a: u64, b: u64) -> u64  { log_offset_sub_sat(self, a, b) }
    pub fn log_offset_neg(&self, a: u64) -> u64              { self.sbp_neg(a) }

    /// P94/P96 geometric 1.0-anchored dominant+chain-correction add/sub.
    pub fn rebase_dominant_add(&self, a: u64, b: u64) -> OpResult { rebase_dominant_add(self, a, b) }
    pub fn rebase_dominant_sub(&self, a: u64, b: u64) -> OpResult { rebase_dominant_sub(self, a, b) }

    /// N01 commuting (Z2 x Z2) Klein four-group of bitwise NOT involutions.
    pub fn klein_mirror(&self, w: u64, flip_sign: bool, flip_unit: bool) -> u64 {
        klein_mirror(self, w, flip_sign, flip_unit)
    }

    pub fn word(&self, bits: u64) -> SbpWord {
        SbpWord { fmt: *self, bits: bits & self.mask }
    }
}

fn clamp_pos_rail(fmt: &Format, target: i128, res_neg: bool) -> u64 {
    let inv = fmt.base.scale_num < 0;
    let pos_out = if target < fmt.smallest_pos as i128 {
        if inv { fmt.pos_inf } else { fmt.zero }
    } else if target > fmt.largest_pos as i128 {
        if inv { fmt.zero } else { fmt.pos_inf }
    } else {
        target as u64
    };
    if res_neg { fmt.sbp_neg(pos_out) } else { pos_out }
}

fn recover_pos_disp(fmt: &Format, d: i128, res_neg: bool) -> OpResult {
    let raw_pos = (fmt.one as i128) + d;
    if raw_pos >= fmt.smallest_pos as i128 && raw_pos <= fmt.largest_pos as i128 {
        let out = if res_neg { fmt.sbp_neg(raw_pos as u64) } else { raw_pos as u64 };
        return OpResult::new(*fmt, out, 1);
    }
    let max_d = if d > 0 { (fmt.largest_pos - fmt.one) as u128 } else { (fmt.one - fmt.smallest_pos) as u128 };
    let ad = abs_u128(d);
    let k = ((ad + max_d - 1) / max_d) as u64;
    let d_reb = round_half_away(d, k as i128);
    let out_fmt = fmt.scaled(k);
    let pos_w = ((out_fmt.one as i128) + d_reb) as u64;
    let out_w = if res_neg { out_fmt.sbp_neg(pos_w) } else { pos_w };
    OpResult::new(out_fmt, out_w, k)
}

pub fn unit_mul(fmt: &Format, a: u64, b: u64) -> OpResult {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    if a == fmt.nan || b == fmt.nan { return OpResult::new(*fmt, fmt.nan, 1); }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    let (a_z, b_z) = (a == fmt.zero, b == fmt.zero);
    if (a_z && b_inf) || (a_inf && b_z) { return OpResult::new(*fmt, fmt.nan, 1); }
    if a_z || b_z { return OpResult::new(*fmt, fmt.zero, 1); }
    let (neg_a, neg_b) = (a < fmt.msb, b < fmt.msb);
    let res_neg = neg_a != neg_b;
    if a_inf || b_inf { return OpResult::new(*fmt, if res_neg { fmt.neg_inf } else { fmt.pos_inf }, 1); }
    let pos_a = if neg_a { fmt.sbp_neg(a) } else { a };
    let pos_b = if neg_b { fmt.sbp_neg(b) } else { b };
    let d_sum = (pos_a as i128 - fmt.one as i128) + (pos_b as i128 - fmt.one as i128);
    recover_pos_disp(fmt, d_sum, res_neg)
}

pub fn unit_mul_sat(fmt: &Format, a: u64, b: u64) -> u64 {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    if a == fmt.nan || b == fmt.nan { return fmt.nan; }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    let (a_z, b_z) = (a == fmt.zero, b == fmt.zero);
    if (a_z && b_inf) || (a_inf && b_z) { return fmt.nan; }
    if a_z || b_z { return fmt.zero; }
    let (neg_a, neg_b) = (a < fmt.msb, b < fmt.msb);
    let res_neg = neg_a != neg_b;
    if a_inf || b_inf { return if res_neg { fmt.neg_inf } else { fmt.pos_inf }; }
    let pos_a = if neg_a { fmt.sbp_neg(a) } else { a };
    let pos_b = if neg_b { fmt.sbp_neg(b) } else { b };
    let target = (fmt.one as i128) + (pos_a as i128 - fmt.one as i128) + (pos_b as i128 - fmt.one as i128);
    clamp_pos_rail(fmt, target, res_neg)
}

pub fn unit_div(fmt: &Format, a: u64, b: u64) -> OpResult {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    if a == fmt.nan || b == fmt.nan { return OpResult::new(*fmt, fmt.nan, 1); }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    let (a_z, b_z) = (a == fmt.zero, b == fmt.zero);
    if (a_z && b_z) || (a_inf && b_inf) { return OpResult::new(*fmt, fmt.nan, 1); }
    if b_z { return OpResult::new(*fmt, if a < fmt.msb { fmt.neg_inf } else { fmt.pos_inf }, 1); }
    if a_z || b_inf { return OpResult::new(*fmt, fmt.zero, 1); }
    let (neg_a, neg_b) = (a < fmt.msb, b < fmt.msb);
    let res_neg = neg_a != neg_b;
    if a_inf { return OpResult::new(*fmt, if res_neg { fmt.neg_inf } else { fmt.pos_inf }, 1); }
    let pos_a = if neg_a { fmt.sbp_neg(a) } else { a };
    let pos_b = if neg_b { fmt.sbp_neg(b) } else { b };
    let d_diff = (pos_a as i128 - fmt.one as i128) - (pos_b as i128 - fmt.one as i128);
    recover_pos_disp(fmt, d_diff, res_neg)
}

pub fn unit_div_sat(fmt: &Format, a: u64, b: u64) -> u64 {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    if a == fmt.nan || b == fmt.nan { return fmt.nan; }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    let (a_z, b_z) = (a == fmt.zero, b == fmt.zero);
    if (a_z && b_z) || (a_inf && b_inf) { return fmt.nan; }
    if b_z { return if a < fmt.msb { fmt.neg_inf } else { fmt.pos_inf }; }
    if a_z || b_inf { return fmt.zero; }
    let (neg_a, neg_b) = (a < fmt.msb, b < fmt.msb);
    let res_neg = neg_a != neg_b;
    if a_inf { return if res_neg { fmt.neg_inf } else { fmt.pos_inf }; }
    let pos_a = if neg_a { fmt.sbp_neg(a) } else { a };
    let pos_b = if neg_b { fmt.sbp_neg(b) } else { b };
    let target = (fmt.one as i128) + (pos_a as i128 - fmt.one as i128) - (pos_b as i128 - fmt.one as i128);
    clamp_pos_rail(fmt, target, res_neg)
}

pub fn unit_recip(fmt: &Format, a: u64) -> OpResult { unit_div(fmt, fmt.one, a) }
pub fn unit_recip_sat(fmt: &Format, a: u64) -> u64  { unit_div_sat(fmt, fmt.one, a) }

pub fn log_offset_add(fmt: &Format, a: u64, b: u64) -> OpResult {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    if a == fmt.nan || b == fmt.nan { return OpResult::new(*fmt, fmt.nan, 1); }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    if a_inf && b_inf { return OpResult::new(*fmt, if a == b { a } else { fmt.nan }, 1); }
    if a_inf { return OpResult::new(*fmt, a, 1); }
    if b_inf { return OpResult::new(*fmt, b, 1); }
    if a == fmt.zero { return OpResult::new(*fmt, b, 1); }
    if b == fmt.zero { return OpResult::new(*fmt, a, 1); }
    if b == fmt.sbp_neg(a) { return OpResult::new(*fmt, fmt.zero, 1); }

    let mp_pos = fmt.msb;
    let mp_neg = fmt.msb - 1;
    let (neg_a, neg_b) = (a < mp_pos, b < mp_pos);
    let da = if neg_a { (mp_neg - a) as u128 } else { (a - mp_pos) as u128 };
    let db = if neg_b { (mp_neg - b) as u128 } else { (b - mp_pos) as u128 };

    let (res_neg, d_res) = if neg_a == neg_b { (neg_a, da + db) }
                           else if da > db { (neg_a, da - db) }
                           else { (neg_b, db - da) };

    let max_d = (fmt.largest_pos - mp_pos) as u128;
    if d_res <= max_d {
        let w = if res_neg { mp_neg - (d_res as u64) } else { mp_pos + (d_res as u64) };
        return OpResult::new(*fmt, w, 1);
    }
    let k = ((d_res + max_d - 1) / max_d) as u64;
    let d_reb = round_half_away(d_res as i128, k as i128) as u64;
    let out_fmt = fmt.scaled(k);
    let w = if res_neg { mp_neg - d_reb } else { mp_pos + d_reb };
    OpResult::new(out_fmt, w, k)
}

pub fn log_offset_add_sat(fmt: &Format, a: u64, b: u64) -> u64 {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    if a == fmt.nan || b == fmt.nan { return fmt.nan; }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    if a_inf && b_inf { return if a == b { a } else { fmt.nan }; }
    if a_inf { return a; }
    if b_inf { return b; }
    if a == fmt.zero { return b; }
    if b == fmt.zero { return a; }
    if b == fmt.sbp_neg(a) { return fmt.zero; }

    let mp_pos = fmt.msb;
    let mp_neg = fmt.msb - 1;
    let (neg_a, neg_b) = (a < mp_pos, b < mp_pos);
    let da = if neg_a { (mp_neg - a) as u128 } else { (a - mp_pos) as u128 };
    let db = if neg_b { (mp_neg - b) as u128 } else { (b - mp_pos) as u128 };
    let (res_neg, d_res) = if neg_a == neg_b { (neg_a, da + db) }
                           else if da > db { (neg_a, da - db) }
                           else { (neg_b, db - da) };
    let max_d = (fmt.largest_pos - mp_pos) as u128;
    if d_res > max_d { return if res_neg { fmt.neg_inf } else { fmt.pos_inf }; }
    if res_neg { mp_neg - (d_res as u64) } else { mp_pos + (d_res as u64) }
}

pub fn log_offset_neg(fmt: &Format, a: u64) -> u64 { fmt.sbp_neg(a) }
pub fn log_offset_sub(fmt: &Format, a: u64, b: u64) -> OpResult { log_offset_add(fmt, a, fmt.sbp_neg(b)) }
pub fn log_offset_sub_sat(fmt: &Format, a: u64, b: u64) -> u64  { log_offset_add_sat(fmt, a, fmt.sbp_neg(b)) }

// ============================================================================
// P94 / P96 EXACT 128-BIT STAGE CHAIN (ZERO EXP / ZERO LN)
// ============================================================================

#[derive(Clone, Copy)]
struct P96S128 { top: u64, hi64: u64, lo64: u64 }

#[derive(Clone, Copy)]
struct P96Stage { to: P96S128, back: P96S128, k0: i64, end: i64, pts: [i64; 6] }

const P96_SUM: [P96Stage; 6] = [
    P96Stage { to: P96S128 { top: 3, hi64: 0x8E62AC9DA88D28A4, lo64: 0xB0C19C7D41180197 }, back: P96S128 { top: 0, hi64: 0x47FCB1FF5DC21112, lo64: 0x54A74D890FC4CCBF }, k0: 0,  end: 11794364,  pts: [20677627, 16777216, 13453232, 10673300, 8388608, 6540075] },
    P96Stage { to: P96S128 { top: 2, hi64: 0x13FD8124F32434A2, lo64: 0x63C75F4076C79883 }, back: P96S128 { top: 0, hi64: 0x7B30B2BB14582652, lo64: 0xF810812A5A31C083 }, k0: 2,  end: 28256881,  pts: [5639459, 3694511, 2374075, 1504989, 945363, 590291] },
    P96Stage { to: P96S128 { top: 1, hi64: 0xA419C04531462B8F, lo64: 0xF910E44BAD429094 }, back: P96S128 { top: 0, hi64: 0x9C00300A5D2F2A9E, lo64: 0x25F2FA69565DF079 }, k0: 5,  end: 51118320,  pts: [638909, 351041, 191967, 104702, 57024, 31033] },
    P96Stage { to: P96S128 { top: 1, hi64: 0x2274AA148DE07CEE, lo64: 0x38138651DFD2A977 }, back: P96S128 { top: 0, hi64: 0xE1A1B30BCEA13660, lo64: 0xD8F99E8DD2518A53 }, k0: 6,  end: 81328472,  pts: [47949, 19891, 8244, 3416, 1415, 586] },
    P96Stage { to: P96S128 { top: 1, hi64: 0, lo64: 0 },                                   back: P96S128 { top: 1, hi64: 0, lo64: 0 },                                   k0: 9,  end: 117440512, pts: [1035, 381, 140, 52, 19, 7] },
    P96Stage { to: P96S128 { top: 0, hi64: 0xDFA22FDD8CFD9612, lo64: 0xAC6FC499F6F932F5 }, back: P96S128 { top: 1, hi64: 0x250D048E7A1BD0BD, lo64: 0x5F956C6A843F4998 }, k0: 12, end: 138415082, pts: [8, 3, 1, 0, 0, 0] },
];

const P96_DIF: [P96Stage; 6] = [
    P96Stage { to: P96S128 { top: 3, hi64: 0x8E62AC9DA88D28A4, lo64: 0xB0C19C7D41180197 }, back: P96S128 { top: 0, hi64: 0x47FCB1FF5DC21112, lo64: 0x54A74D890FC4CCBF }, k0: 0,  end: 11794364,  pts: [-513432385, -41943040, -25165824, -16777216, -11712592, -8388608] },
    P96Stage { to: P96S128 { top: 2, hi64: 0x13FD8124F32434A2, lo64: 0x63C75F4076C79883 }, back: P96S128 { top: 0, hi64: 0x7B30B2BB14582652, lo64: 0xF810812A5A31C083 }, k0: 2,  end: 28256881,  pts: [-8388608, -4694097, -2749149, -1647304, -999585, -610982] },
    P96Stage { to: P96S128 { top: 1, hi64: 0xA419C04531462B8F, lo64: 0xF910E44BAD429094 }, back: P96S128 { top: 0, hi64: 0x9C00300A5D2F2A9E, lo64: 0x25F2FA69565DF079 }, k0: 5,  end: 51118320,  pts: [-670011, -360227, -194681, -105504, -57261, -31103] },
    P96Stage { to: P96S128 { top: 1, hi64: 0x2274AA148DE07CEE, lo64: 0x38138651DFD2A977 }, back: P96S128 { top: 0, hi64: 0xE1A1B30BCEA13660, lo64: 0xD8F99E8DD2518A53 }, k0: 6,  end: 81328472,  pts: [-48192, -19932, -8251, -3417, -1415, -586] },
    P96Stage { to: P96S128 { top: 1, hi64: 0, lo64: 0 },                                   back: P96S128 { top: 1, hi64: 0, lo64: 0 },                                   k0: 9,  end: 117440512, pts: [-1035, -381, -140, -52, -19, -7] },
    P96Stage { to: P96S128 { top: 0, hi64: 0xDFA22FDD8CFD9612, lo64: 0xAC6FC499F6F932F5 }, back: P96S128 { top: 1, hi64: 0x250D048E7A1BD0BD, lo64: 0x5F956C6A843F4998 }, k0: 12, end: 144229622, pts: [-8, -3, -1, 0, 0, 0] },
];

fn p96_rb(x: i64, s: P96S128) -> i64 {
    if x == 0 { return 0; }
    let neg = x < 0;
    let ax = x.unsigned_abs() as u128;
    let p0 = ax * (s.lo64 as u128);
    let p1 = ax * (s.hi64 as u128) + (p0 >> 64);
    let q_pos = (ax * (s.top as u128) + (p1 >> 64)) as i64;
    if !neg { return q_pos; }
    let rem_nz = ((p1 as u64) != 0) || ((p0 as u64) != 0);
    if rem_nz { -q_pos - 1 } else { -q_pos }
}

fn p96_piece(st: &P96Stage, g: i64) -> i64 {
    const CH_R: i64 = 1 << 23;
    let lo = st.k0 * CH_R;
    let hi = (st.k0 + 5) * CH_R - 1;
    let gc = p96_rb(g, st.to).clamp(lo, hi);
    let idx = ((gc >> 23) - st.k0) as usize;
    let frac = gc & (CH_R - 1);
    let interp = st.pts[idx] + (floor_div(((st.pts[idx + 1] - st.pts[idx]) as i128) * (frac as i128), CH_R as i128) as i64);
    p96_rb(interp, st.back)
}

pub fn p96_chain_sum(g: i64) -> i64 {
    for st in &P96_SUM {
        if g < st.end { return p96_piece(st, g); }
    }
    0
}

pub fn p96_chain_dif(g: i64) -> i64 {
    for st in &P96_DIF {
        if g < st.end { return p96_piece(st, g); }
    }
    0
}

pub fn p96_dif_sq(g: i64, fuel: usize) -> i64 {
    const SQ_T: i64 = 1 << 24;
    let (mut cur, mut acc) = (g, 0i64);
    for _ in 0..fuel {
        if cur > 0 && cur < SQ_T {
            acc -= p96_chain_sum(cur);
            cur *= 2;
        } else {
            return p96_chain_dif(cur) + acc;
        }
    }
    p96_chain_dif(cur) + acc
}

pub fn p96_corr_chain(same_sign: bool, g: i64) -> i64 {
    if same_sign { p96_chain_sum(g) } else { p96_dif_sq(g, 25) }
}

fn rebase_dominant_engine(fmt: &Format, a: u64, b: u64, is_sub: bool, auto_recover: bool) -> (OpResult, u64) {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    let fixed = |w: u64| (OpResult::new(*fmt, w, 1), w);
    if is_sub && a == b { return fixed(fmt.zero); }
    if !is_sub && b == fmt.sbp_neg(a) { return fixed(fmt.zero); }
    if a == fmt.nan || b == fmt.nan { return fixed(fmt.nan); }

    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    let a_pos = a >= fmt.msb;
    let eff_b_pos = if is_sub { !(b >= fmt.msb) } else { b >= fmt.msb };
    if a_inf || b_inf {
        let w = if a_inf && b_inf { if a_pos == eff_b_pos { a } else { fmt.nan } }
                else if a_inf { a }
                else if is_sub { fmt.sbp_neg(b) } else { b };
        return fixed(w);
    }
    if a == fmt.zero && b == fmt.zero { return fixed(fmt.zero); }
    if a == fmt.zero { return fixed(if is_sub { fmt.sbp_neg(b) } else { b }); }
    if b == fmt.zero { return fixed(a); }

    let same_sign = a_pos == eff_b_pos;
    let fold_a = if a_pos { a } else { fmt.sbp_neg(a) };
    let fold_b = if b >= fmt.msb { b } else { fmt.sbp_neg(b) };
    let da = (fold_a as i128) - (fmt.one as i128);
    let db = (fold_b as i128) - (fmt.one as i128);
    let inv = fmt.base.scale_num < 0;
    let a_is_dom = if inv { da <= db } else { db <= da };
    let (dom, sub, dom_pos) = if a_is_dom { (da, db, a_pos) } else { (db, da, eff_b_pos) };
    let gap = abs_u128(dom - sub);
    if !same_sign && gap == 0 { return fixed(fmt.zero); }

    let abs_num = abs_u128(fmt.base.scale_num);
    let den = abs_u128(fmt.base.scale_den);
    let corr_codes: i128 = if fmt.width == 32 && fmt.lin_bits == 23 && abs_num == 1 && den == 1 && !inv {
        let g64 = gap.min(200_000_000) as i64;
        p96_corr_chain(same_sign, g64) as i128
    } else {
        let mut extra_doublings = 0i128;
        let mn = 23u8.min(fmt.lin_bits);
        let r_num = 1u128 << (23 - mn);
        let r_den = 1u128 << (fmt.lin_bits - mn);
        let mut g_work = gap * r_num;
        if !same_sign && gap > 0 {
            while g_work.saturating_mul(abs_num) < den.saturating_mul(r_den) {
                g_work <<= 1;
                extra_doublings += 1;
            }
        }
        let g23 = u256_mul_div_round(g_work, abs_num, den * r_den)
            .map(|v| v.min(200_000_000) as i64)
            .unwrap_or(200_000_000);
        let g23 = if !same_sign && g23 <= 0 { 1 } else { g23 };
        let mut c23 = p96_corr_chain(same_sign, g23) as i128;
        if extra_doublings > 0 { c23 -= extra_doublings * (p96_chain_sum(0) as i128); }
        let c_neg = c23 < 0;
        let mc_u = u256_mul_div_round(abs_u128(c23) * r_den, den, abs_num * r_num).unwrap_or(0);
        let mag_corr = if c_neg { -(mc_u as i128) } else { mc_u as i128 };
        if inv { -mag_corr } else { mag_corr }
    };

    let d_out = dom + corr_codes;
    if auto_recover {
        let r = recover_pos_disp(fmt, d_out, !dom_pos);
        (r, r.word)
    } else {
        let w = clamp_pos_rail(fmt, (fmt.one as i128) + d_out, !dom_pos);
        fixed(w)
    }
}

pub fn rebase_dominant_add(fmt: &Format, a: u64, b: u64) -> OpResult { rebase_dominant_engine(fmt, a, b, false, true).0 }
pub fn rebase_dominant_sub(fmt: &Format, a: u64, b: u64) -> OpResult { rebase_dominant_engine(fmt, a, b, true, true).0 }
pub fn rebase_dominant_add_sat(fmt: &Format, a: u64, b: u64) -> u64  { rebase_dominant_engine(fmt, a, b, false, false).1 }
pub fn rebase_dominant_sub_sat(fmt: &Format, a: u64, b: u64) -> u64  { rebase_dominant_engine(fmt, a, b, true, false).1 }

fn same_format_scale(f1: &Format, f2: &Format) -> bool {
    f1.width == f2.width &&
        f1.idx_bits == f2.idx_bits &&
        f1.base.scale_num * f2.base.scale_den == f2.base.scale_num * f1.base.scale_den
}

fn choose_wider_format(f1: &Format, f2: &Format) -> Format {
    if f1.width != f2.width { return if f1.width > f2.width { *f1 } else { *f2 }; }
    let s1 = abs_u128(f1.base.scale_num) * abs_u128(f2.base.scale_den) * (f1.quarter as u128);
    let s2 = abs_u128(f2.base.scale_num) * abs_u128(f1.base.scale_den) * (f2.quarter as u128);
    if s1 >= s2 { *f1 } else { *f2 }
}

/// Operator-overloaded SBP word value type carrying its active `(fmt, bits)` across auto-rebases:
/// - `a + b` / `a - b`: P00F virtual sign-mirror offset sum / difference (auto-rebasing)
/// - `a * b` / `a / b`: P00F geometric 1.0-mirror product / quotient (auto-rebasing)
/// - `-a`: sentinel-safe sign-mirror negation (`sbp_neg`)
/// - `!a`: geometric unit-offset reciprocal (auto-rebasing)
#[derive(Debug, Clone, Copy)]
pub struct SbpWord {
    pub fmt: Format,
    pub bits: u64,
}

impl SbpWord {
    fn align_geo(self, rhs: Self) -> (Format, u64, u64) {
        if same_format_scale(&self.fmt, &rhs.fmt) { return (self.fmt, self.bits, rhs.bits); }
        let cf = choose_wider_format(&self.fmt, &rhs.fmt);
        let a = if same_format_scale(&self.fmt, &cf) { self.bits } else { convert_format(&self.fmt, &cf, self.bits) };
        let b = if same_format_scale(&rhs.fmt, &cf)  { rhs.bits }  else { convert_format(&rhs.fmt, &cf, rhs.bits) };
        (cf, a, b)
    }
    fn align_off(self, rhs: Self) -> (Format, u64, u64) {
        if same_format_scale(&self.fmt, &rhs.fmt) { return (self.fmt, self.bits, rhs.bits); }
        let cf = choose_wider_format(&self.fmt, &rhs.fmt);
        let a = if same_format_scale(&self.fmt, &cf) { self.bits } else { convert_offset_format(&self.fmt, &cf, self.bits) };
        let b = if same_format_scale(&rhs.fmt, &cf)  { rhs.bits }  else { convert_offset_format(&rhs.fmt, &cf, rhs.bits) };
        (cf, a, b)
    }
    pub fn dom_add(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_geo(rhs);
        let r = rebase_dominant_add(&cf, a, b);
        Self { fmt: r.fmt, bits: r.word }
    }
    pub fn dom_sub(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_geo(rhs);
        let r = rebase_dominant_sub(&cf, a, b);
        Self { fmt: r.fmt, bits: r.word }
    }
    pub fn recip(self) -> Self { !self }
}

impl PartialEq for SbpWord {
    fn eq(&self, other: &Self) -> bool {
        let (_, a, b) = (*self).align_geo(*other);
        a == b
    }
}

impl core::ops::Add for SbpWord {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_off(rhs);
        let r = log_offset_add(&cf, a, b);
        Self { fmt: r.fmt, bits: r.word }
    }
}

impl core::ops::Sub for SbpWord {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_off(rhs);
        let r = log_offset_sub(&cf, a, b);
        Self { fmt: r.fmt, bits: r.word }
    }
}

impl core::ops::Mul for SbpWord {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_geo(rhs);
        let r = unit_mul(&cf, a, b);
        Self { fmt: r.fmt, bits: r.word }
    }
}

impl core::ops::Div for SbpWord {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        let (cf, a, b) = self.align_geo(rhs);
        let r = unit_div(&cf, a, b);
        Self { fmt: r.fmt, bits: r.word }
    }
}

impl core::ops::Neg for SbpWord {
    type Output = Self;
    fn neg(self) -> Self { Self { fmt: self.fmt, bits: self.fmt.sbp_neg(self.bits) } }
}

impl core::ops::Not for SbpWord {
    type Output = Self;
    fn not(self) -> Self {
        let r = unit_recip(&self.fmt, self.bits);
        Self { fmt: r.fmt, bits: r.word }
    }
}

// ============================================================================
// 2. CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
// ============================================================================

pub fn line_add(m: i128, p: i128, q: i128) -> i128 { p + q - m }
pub fn line_sub(m: i128, p: i128, q: i128) -> i128 { p - q + m }
pub fn line_reflect(m: i128, p: i128) -> i128 { 2 * m - p }
pub fn line_scale(m: i128, n: u64, p: i128) -> i128 { (n as i128) * p - ((n as i128) - 1) * m }
pub fn line_remap<F: Fn(i128) -> i128>(m: i128, f: F, p: i128) -> i128 { m + f(p - m) }
pub fn line_integrate(p: i128, k: i128) -> i128 { p + k }
pub fn line_sum(ds: &[i64]) -> i128 { ds.iter().map(|&x| x as i128).sum() }
pub fn het_prod(ma: i128, mb: i128, a1: i128, b1: i128, a2: i128, b2: i128) -> (i128, i128) {
    (line_add(ma, a1, a2), line_add(mb, b1, b2))
}
pub fn het_sum<F: Fn(i128) -> i128>(m: i128, remap: F, a: i128, b: i128) -> i128 {
    line_add(m, a, line_remap(m, remap, b))
}

pub fn mod_euc(a: i128, n: u128) -> u64 {
    let nn = n as i128;
    let mut r = a % nn;
    if r < 0 { r += nn; }
    r as u64
}

pub fn line_add_mod(m: i128, n: u128, p: i128, q: i128) -> u64 { mod_euc(line_add(m, p, q), n) }
pub fn line_sub_mod(m: i128, n: u128, p: i128, q: i128) -> u64 { mod_euc(line_sub(m, p, q), n) }
pub fn line_reflect_mod(m: i128, n: u128, p: i128) -> u64      { mod_euc(line_reflect(m, p), n) }

pub fn rebase_word(m: i128, p: i128, from: Base, to: Base) -> i128 {
    let num = from.scale_num * to.scale_den;
    let den = from.scale_den * to.scale_num;
    m + floor_div((p - m) * num, den)
}

pub fn overflow_recover_op(fmt: &Format, m: i128, raw: i128, lo: i128, hi: i128) -> RecoverResult {
    if raw >= lo && raw <= hi {
        return OpResult::new(*fmt, raw as u64, 1);
    }
    let d = raw - m;
    let max_d = if d > 0 { (hi - m) as u128 } else { (m - lo) as u128 };
    let ad = abs_u128(d);
    let k = ((ad + max_d - 1) / max_d) as u64;
    let w = (m + round_half_away(d, k as i128)) as u64;
    let out_fmt = fmt.scaled(k);
    OpResult::new(out_fmt, w, k)
}

pub fn overflow_recover_add(fmt: &Format, m: i128, a: u64, b: u64) -> RecoverResult {
    let lo = if m >= fmt.msb as i128 { fmt.smallest_pos as i128 } else { fmt.largest_neg as i128 };
    overflow_recover_op(fmt, m, line_add(m, a as i128, b as i128), lo, fmt.largest_pos as i128)
}

pub fn overflow_recover_sub(fmt: &Format, m: i128, a: u64, b: u64) -> RecoverResult {
    let lo = if m >= fmt.msb as i128 { fmt.smallest_pos as i128 } else { fmt.largest_neg as i128 };
    overflow_recover_op(fmt, m, line_sub(m, a as i128, b as i128), lo, fmt.largest_pos as i128)
}

// ============================================================================
// 3. LAYER 1: POLAR, GRAY, REBASE & COMPLEX CYLINDERS (N01-N08)
// ============================================================================

pub fn gray_encode(x: u64) -> u64 { x ^ (x >> 1) }

pub fn gray_decode(mut g: u64) -> u64 {
    let mut x = g;
    while { g >>= 1; g > 0 } { x ^= g; }
    x
}

pub fn gray_line_add(m: u64, ga: u64, gb: u64) -> u64 {
    gray_encode(line_add(m as i128, gray_decode(ga) as i128, gray_decode(gb) as i128) as u64)
}

pub fn gray_line_sub(m: u64, ga: u64, gb: u64) -> u64 {
    gray_encode(line_sub(m as i128, gray_decode(ga) as i128, gray_decode(gb) as i128) as u64)
}

pub fn klein_mirror(fmt: &Format, w: u64, flip_sign: bool, flip_unit: bool) -> u64 {
    let mut c = w & fmt.mask;
    if flip_sign { c ^= fmt.mask; }
    if flip_unit { c ^= fmt.msb - 1; }
    c
}

#[inline(always)] pub fn line_add_u32(m: u32, mask: u32, p: u32, q: u32) -> u32 { p.wrapping_add(q).wrapping_sub(m) & mask }
#[inline(always)] pub fn line_sub_u32(m: u32, mask: u32, p: u32, q: u32) -> u32 { p.wrapping_sub(q).wrapping_add(m) & mask }
#[inline(always)] pub fn line_reflect_u32(m: u32, mask: u32, p: u32) -> u32     { m.wrapping_mul(2).wrapping_sub(p) & mask }
#[inline(always)] pub fn line_add_u64(m: u64, mask: u64, p: u64, q: u64) -> u64 { p.wrapping_add(q).wrapping_sub(m) & mask }
#[inline(always)] pub fn line_sub_u64(m: u64, mask: u64, p: u64, q: u64) -> u64 { p.wrapping_sub(q).wrapping_add(m) & mask }
#[inline(always)] pub fn line_reflect_u64(m: u64, mask: u64, p: u64) -> u64     { m.wrapping_mul(2).wrapping_sub(p) & mask }

#[inline]
pub fn wline_add(bits: u8, m: u64, a: u64, b: u64) -> u64 {
    if bits < 32 { line_add_u32(m as u32, (1u32 << bits) - 1, a as u32, b as u32) as u64 }
    else if bits < 64 { line_add_u64(m, (1u64 << bits) - 1, a, b) }
    else { line_add_mod(m as i128, 1u128 << 64, a as i128, b as i128) }
}
#[inline]
pub fn wline_sub(bits: u8, m: u64, a: u64, b: u64) -> u64 {
    if bits < 32 { line_sub_u32(m as u32, (1u32 << bits) - 1, a as u32, b as u32) as u64 }
    else if bits < 64 { line_sub_u64(m, (1u64 << bits) - 1, a, b) }
    else { line_sub_mod(m as i128, 1u128 << 64, a as i128, b as i128) }
}
#[inline]
pub fn wline_reflect(bits: u8, m: u64, a: u64) -> u64 {
    if bits < 32 { line_reflect_u32(m as u32, (1u32 << bits) - 1, a as u32) as u64 }
    else if bits < 64 { line_reflect_u64(m, (1u64 << bits) - 1, a) }
    else { line_reflect_mod(m as i128, 1u128 << 64, a as i128) }
}

pub fn line_add_u32_n(m: u32, mask: u32, a: &[u32], b: &[u32], out: &mut [u32]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) { *o = line_add_u32(m, mask, x, y); }
}
pub fn line_sub_u32_n(m: u32, mask: u32, a: &[u32], b: &[u32], out: &mut [u32]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) { *o = line_sub_u32(m, mask, x, y); }
}
pub fn line_add_u64_n(m: u64, mask: u64, a: &[u64], b: &[u64], out: &mut [u64]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) { *o = line_add_u64(m, mask, x, y); }
}
pub fn line_sub_u64_n(m: u64, mask: u64, a: &[u64], b: &[u64], out: &mut [u64]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) { *o = line_sub_u64(m, mask, x, y); }
}

pub fn polar_pack(wr: u8, wt: u8, rho: u64, theta: u64) -> u64 {
    ((rho & u64_mask(wr)) << wt) | (theta & u64_mask(wt))
}

pub fn polar_unpack(wr: u8, wt: u8, w: u64) -> (u64, u64) {
    ((w >> wt) & u64_mask(wr), w & u64_mask(wt))
}

pub fn polar_mul(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(wr, wt, wline_add(wr, 1u64 << (wr - 1), r1, r2), wline_add(wt, 0, t1, t2))
}

pub fn polar_div(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(wr, wt, wline_sub(wr, 1u64 << (wr - 1), r1, r2), wline_sub(wt, 0, t1, t2))
}

pub fn polar_add(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(wr, wt, wline_add(wr, 0, r1, r2), wline_add(wt, 0, t1, t2))
}

pub fn polar_sub(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    polar_pack(wr, wt, wline_sub(wr, 0, r1, r2), wline_sub(wt, 0, t1, t2))
}

pub fn polar_conj(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, r, wline_reflect(wt, 0, t))
}

pub fn polar_recip(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    let mr = 1u64 << (wr - 1);
    polar_pack(wr, wt, wline_reflect(wr, mr, r), wline_reflect(wt, 0, t))
}

pub fn polar_neg(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, r, t ^ (1u64 << (wt - 1)))
}

pub fn polar_rot90(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, r, wline_add(wt, 0, t, 1u64 << (wt - 2)))
}

/// N07 / P00J 0-carry single-word bitwise complex symmetry group (Z2)^3.
pub fn cx_recip(wr: u8, wt: u8, w: u64) -> u64 { let m = u64_mask(wr + wt); (w & m) ^ m }
pub fn cx_conj(wr: u8, wt: u8, w: u64) -> u64  { (w & u64_mask(wr + wt)) ^ u64_mask(wt) }
pub fn cx_rad(wr: u8, wt: u8, w: u64) -> u64   { (w & u64_mask(wr + wt)) ^ (u64_mask(wr) << wt) }
pub fn cx_neg(wr: u8, wt: u8, w: u64) -> u64   { (w & u64_mask(wr + wt)) ^ (1u64 << (wt - 1)) }
pub fn cx_imag(wr: u8, wt: u8, w: u64) -> u64  { (w & u64_mask(wr + wt)) ^ u64_mask(wt - 1) }
pub fn cx_rot90(wr: u8, wt: u8, w: u64) -> u64 { polar_rot90(wr, wt, w) }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SbpPolar {
    pub wr: u8,
    pub wt: u8,
    pub bits: u64,
}

impl SbpPolar {
    pub fn from(wr: u8, wt: u8, rho: u64, theta: u64) -> Self {
        Self { wr, wt, bits: polar_pack(wr, wt, rho, theta) }
    }
    pub fn unpack(&self) -> (u64, u64) { polar_unpack(self.wr, self.wt, self.bits) }
    pub fn recip(&self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_recip(self.wr, self.wt, self.bits) } }
    pub fn rot90(&self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_rot90(self.wr, self.wt, self.bits) } }
}

impl core::ops::Mul for SbpPolar {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_mul(self.wr, self.wt, self.bits, rhs.bits) } }
}
impl core::ops::Div for SbpPolar {
    type Output = Self;
    fn div(self, rhs: Self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_div(self.wr, self.wt, self.bits, rhs.bits) } }
}
impl core::ops::Add for SbpPolar {
    type Output = Self;
    fn add(self, rhs: Self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_add(self.wr, self.wt, self.bits, rhs.bits) } }
}
impl core::ops::Sub for SbpPolar {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_sub(self.wr, self.wt, self.bits, rhs.bits) } }
}
impl core::ops::Neg for SbpPolar {
    type Output = Self;
    fn neg(self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_neg(self.wr, self.wt, self.bits) } }
}
impl core::ops::Not for SbpPolar {
    type Output = Self;
    fn not(self) -> Self { Self { wr: self.wr, wt: self.wt, bits: polar_conj(self.wr, self.wt, self.bits) } }
}

pub fn convert_format(from: &Format, to: &Format, w: u64) -> u64 {
    match from.classify(w) {
        WordClass::Zero => to.zero,
        WordClass::NegInf => to.neg_inf,
        WordClass::PosInf => to.pos_inf,
        WordClass::NaN => to.nan,
        cls => {
            let neg = cls == WordClass::FiniteNeg;
            let pos_w = if neg { from.sbp_neg(w) } else { w & from.mask };
            let d = (pos_w as i128) - (from.one as i128);
            let mn = from.lin_bits.min(to.lin_bits);
            let r_to = 1u128 << (to.lin_bits - mn);
            let r_from = 1u128 << (from.lin_bits - mn);
            let s_num = abs_u128(from.base.scale_num) * abs_u128(to.base.scale_den);
            let s_den = abs_u128(from.base.scale_den) * abs_u128(to.base.scale_num);
            let flip_d = (from.base.scale_num < 0) != (to.base.scale_num < 0);
            let d_neg = (d < 0) != flip_d;
            let target = match u256_mul_div_round(abs_u128(d) * r_to, s_num, r_from * s_den) {
                Some(mag) if mag <= (1u128 << 120) => {
                    let d_to = if d == 0 { 0 } else if d_neg { -(mag as i128) } else { mag as i128 };
                    (to.one as i128) + d_to
                }
                _ => if d_neg { -(1i128 << 120) } else { 1i128 << 120 },
            };
            clamp_pos_rail(to, target, neg)
        }
    }
}

pub fn convert_offset_format(from: &Format, to: &Format, w: u64) -> u64 {
    match from.classify(w) {
        WordClass::Zero => to.zero,
        WordClass::NegInf => to.neg_inf,
        WordClass::PosInf => to.pos_inf,
        WordClass::NaN => to.nan,
        cls => {
            let mut neg = cls == WordClass::FiniteNeg;
            let c = w & from.mask;
            let d = if neg { (from.msb - 1) - c } else { c - from.msb };
            if (from.base.scale_num < 0) != (to.base.scale_num < 0) { neg = !neg; }
            let mn = from.lin_bits.min(to.lin_bits);
            let r_to = 1u128 << (to.lin_bits - mn);
            let r_from = 1u128 << (from.lin_bits - mn);
            let s_num = abs_u128(from.base.scale_num) * abs_u128(to.base.scale_den);
            let s_den = abs_u128(from.base.scale_den) * abs_u128(to.base.scale_num);
            let max_d = (to.largest_pos - to.msb) as u128;
            match u256_mul_div_round((d as u128) * r_to, s_num, r_from * s_den) {
                Some(d_to) if d_to <= max_d => {
                    if neg { (to.msb - 1) - (d_to as u64) } else { to.msb + (d_to as u64) }
                }
                _ => if neg { to.neg_inf } else { to.pos_inf },
            }
        }
    }
}

pub fn sbp_log10(fmt: &Format, w: u64, ln_base: f64) -> f64 {
    match fmt.classify(w) {
        WordClass::Zero => f64::NEG_INFINITY,
        WordClass::NaN => f64::NAN,
        WordClass::PosInf | WordClass::NegInf => f64::INFINITY,
        cls => {
            let neg = cls == WordClass::FiniteNeg;
            let pos_w = if neg { fmt.sbp_neg(w) } else { w & fmt.mask };
            let d = (pos_w as i128) - (fmt.one as i128);
            let rdx = fmt.rdx as i128;
            let q_idx = d / rdx;
            let r_lin = d - q_idx * rdx;
            let base_exp = (q_idx as f64) + (r_lin as f64) / (fmt.rdx as f64);
            (ln_base * base_exp) / core::f64::consts::LN_10
        }
    }
}

pub fn sbp_linear_offset(fmt: &Format, w: u64, ln_base: f64) -> f64 {
    match fmt.classify(w) {
        WordClass::Zero => 0.0,
        WordClass::NegInf => f64::NEG_INFINITY,
        WordClass::PosInf => f64::INFINITY,
        WordClass::NaN => f64::NAN,
        _ => {
            let c = w & fmt.mask;
            let neg = c < fmt.msb;
            let d = if neg { (fmt.msb - 1) - c } else { c - fmt.msb };
            let q_idx = d / fmt.rdx;
            let r_lin = d - q_idx * fmt.rdx;
            let mag = ln_base * ((q_idx as f64) + (r_lin as f64) / (fmt.rdx as f64));
            if neg { -mag } else { mag }
        }
    }
}

pub fn sbp_to_f64(fmt: &Format, w: u64, ln_base: f64) -> f64 {
    match fmt.classify(w) {
        WordClass::Zero => 0.0,
        WordClass::NegInf => f64::NEG_INFINITY,
        WordClass::PosInf => f64::INFINITY,
        WordClass::NaN => f64::NAN,
        cls => {
            let neg = cls == WordClass::FiniteNeg;
            let pos_w = if neg { fmt.sbp_neg(w) } else { w & fmt.mask };
            let d = (pos_w as i128) - (fmt.one as i128);
            let rdx = fmt.rdx as i128;
            let q_idx = d / rdx;
            let r_lin = d - q_idx * rdx;
            let half_a = 0.5 * ln_base * (q_idx as f64);
            let b = ln_base * ((r_lin as f64) / (fmt.rdx as f64));
            let eh = half_a.exp();
            let val = (eh * b.exp()) * eh;
            if neg { -val } else { val }
        }
    }
}

#[inline]
fn round_half_away_f64(v: f64) -> f64 {
    if v < 0.0 { -(-v + 0.5).floor() } else { (v + 0.5).floor() }
}

fn frexp_f64(abs_x: f64) -> (f64, i32) {
    let mut v = abs_x;
    let mut exp_adj = 0i32;
    if v < f64::MIN_POSITIVE {
        v *= 18014398509481984.0; // 2^54
        exp_adj = -54;
    }
    let bits = v.to_bits();
    let raw_exp = ((bits >> 52) & 0x7FF) as i32;
    let e = raw_exp - 1023 + exp_adj;
    let m = f64::from_bits((bits & 0x000F_FFFF_FFFF_FFFF) | 0x3FF0_0000_0000_0000);
    (m, e)
}

pub fn f64_to_sbp(fmt: &Format, x: f64, ln_base: f64) -> u64 {
    if x.is_nan() { return fmt.nan; }
    if x == 0.0 { return fmt.zero; }
    if x.is_infinite() { return if x.is_sign_negative() { fmt.neg_inf } else { fmt.pos_inf }; }
    let neg = x < 0.0;
    const LN2_HI: f64 = 0.6931471803691238;
    const LN2_LO: f64 = 1.9082149292705877e-10;
    let (m, e) = frexp_f64(x.abs());
    let rdx_d = fmt.rdx as f64;

    let d: i128 = if ln_base == 1.0 && fmt.lin_bits >= 32 {
        let hi_shift = (((e as f64) * LN2_HI * 4294967296.0).round() as i128) << (fmt.lin_bits - 32);
        let lo_part = ((e as f64) * LN2_LO + m.ln()) * rdx_d;
        hi_shift + (round_half_away_f64(lo_part) as i128)
    } else if (ln_base - core::f64::consts::LN_2).abs() < 1e-16 {
        let lo_part = (m.ln() / core::f64::consts::LN_2) * rdx_d;
        (e as i128) * (fmt.rdx as i128) + (round_half_away_f64(lo_part) as i128)
    } else {
        let ln_hi = (e as f64) * LN2_HI;
        let ln_lo = (e as f64) * LN2_LO + m.ln();
        let q_f = ((ln_hi + ln_lo) / ln_base).trunc();
        let rem = (ln_hi - q_f * ln_base) + ln_lo;
        let raw_r = (rem / ln_base) * rdx_d;
        if !raw_r.is_finite() || !q_f.is_finite() || q_f.abs() > 1e18 {
            return if neg { fmt.neg_inf } else { fmt.pos_inf };
        }
        (q_f as i128) * (fmt.rdx as i128) + (round_half_away_f64(raw_r) as i128)
    };

    let target = (fmt.one as i128) + d;
    let inv = ln_base < 0.0;
    let out = if target < (fmt.smallest_pos as i128) {
        if inv { fmt.pos_inf } else { fmt.zero }
    } else if target > (fmt.largest_pos as i128) {
        if inv { fmt.zero } else { fmt.pos_inf }
    } else {
        target as u64
    };
    if neg { fmt.sbp_neg(out) } else { out }
}

pub fn sbp_to_f32(fmt: &Format, w: u64, ln_base: f64) -> f32 {
    sbp_to_f64(fmt, w, ln_base) as f32
}

pub fn f32_to_sbp(fmt: &Format, x: f32, ln_base: f64) -> u64 {
    f64_to_sbp(fmt, x as f64, ln_base)
}

pub fn rcyl_pack(wr: u8, wt: u8, wb: u8, rho: u64, theta: u64, beta: u64) -> u64 {
    ((((rho & u64_mask(wr)) << wt) | (theta & u64_mask(wt))) << wb) | (beta & u64_mask(wb))
}

pub fn rcyl_unpack(wr: u8, wt: u8, wb: u8, q: u64) -> (u64, u64, u64) {
    ((q >> (wt + wb)) & u64_mask(wr), (q >> wb) & u64_mask(wt), q & u64_mask(wb))
}

pub fn sentinel2_neg(s: u8) -> u8 {
    let v = s & 3;
    if v == 0 || v == 3 { v } else { 3 - v }
}

// ============================================================================
// 4. LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26)
// ============================================================================

pub fn decay_osc_step(m_rho: i128, n_rho: u128, n_theta: u128, rho: u64, theta: u64, d_rho: u64, d_theta: u64) -> (u64, u64) {
    (
        line_sub_mod(m_rho, n_rho, rho as i128, d_rho as i128),
        line_add_mod(0, n_theta, theta as i128, d_theta as i128),
    )
}

pub fn gauss_radial_defect(m: i128, x: i128) -> i128 { let d = x - m; d * d }

pub fn zpow_mod(a: i64, mut k: u64, p: i64) -> i64 {
    let mut base = mod_euc(a as i128, p as u128) as i128;
    let mut res = mod_euc(1, p as u128) as i128;
    let pm = p as i128;
    while k > 0 {
        if (k & 1) == 1 { res = (res * base) % pm; }
        base = (base * base) % pm;
        k >>= 1;
    }
    res as i64
}

pub fn qleg(p: i64, n: i64) -> i8 {
    let r = mod_euc(n as i128, p as u128) as i64;
    if r == 0 { return 0; }
    if zpow_mod(r, ((p - 1) / 2) as u64, p) == 1 { 1 } else { -1 }
}

pub fn kuttaka_gcd(a: i64, b: i64) -> (i128, i128, i128) {
    let (mut r0, mut r1) = (a as i128, b as i128);
    let (mut s0, mut s1) = (1i128, 0i128);
    let (mut t0, mut t1) = (0i128, 1i128);
    while r1 != 0 {
        let q = (2 * r0 + if r0 >= 0 { r1 } else { -r1 }) / (2 * r1);
        let r2 = r0 - q * r1;
        let s2 = s0 - q * s1;
        let t2 = t0 - q * t1;
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
        t0 = t1; t1 = t2;
    }
    if r0 < 0 { r0 = -r0; s0 = -s0; t0 = -t0; }
    (r0, s0, t0)
}

pub fn divisor_conv_qleg(p: i64, n: i64) -> i64 {
    let mut sum = 0i64;
    let mut d = 1i64;
    while (d as i128) * (d as i128) <= (n as i128) {
        if n % d == 0 {
            sum += qleg(p, d) as i64;
            let q = n / d;
            if q != d { sum += qleg(p, q) as i64; }
        }
        d += 1;
    }
    sum
}

pub fn von_mangoldt_base(mut n: i64) -> i64 {
    if n <= 1 { return 1; }
    let mut d = 2i64;
    while (d as i128) * (d as i128) <= (n as i128) {
        if n % d == 0 {
            while n % d == 0 { n /= d; }
            return if n == 1 { d } else { 1 };
        }
        d += 1;
    }
    n
}

pub fn radical(mut n: i64) -> i64 {
    if n <= 1 { return 1; }
    let mut rad = 1i64;
    let mut d = 2i64;
    while (d as i128) * (d as i128) <= (n as i128) {
        if n % d == 0 {
            rad *= d;
            while n % d == 0 { n /= d; }
        }
        d += 1;
    }
    if n > 1 { rad *= n; }
    rad
}

pub fn lattice_covolume2(a: i64, b: i64, c: i64, d: i64) -> i128 {
    ((a as i128) * (d as i128) - (b as i128) * (c as i128)).abs()
}

pub fn mod_inverse(a: i64, m: i64) -> Option<i64> {
    let (g, x, _) = kuttaka_gcd(a, m);
    if g != 1 { None } else { Some(mod_euc(x, m as u128) as i64) }
}

pub fn affine_cocycle(m: i128, shift: i128, p: i128) -> i128 { line_add(m, p, shift) }

pub fn eisenstein_norm(a: i64, b: i64) -> i128 {
    let (a, b) = (a as i128, b as i128);
    a * a - a * b + b * b
}

pub fn fwht_inplace(a: &mut [i64]) {
    let n = a.len();
    let mut len = 1;
    while len < n {
        let mut i = 0;
        while i < n {
            for j in 0..len {
                let u = a[i + j];
                let v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
            i += len << 1;
        }
        len <<= 1;
    }
}

pub fn idele_norm_offset(m: i128, vals: &[i64]) -> i128 {
    vals.iter().fold(m, |acc, &v| line_add(m, acc, v as i128))
}

// ============================================================================
// 5. LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
// ============================================================================

pub fn rebase_integral(p0: i128, drives: &[i64]) -> i128 { line_integrate(p0, line_sum(drives)) }

pub fn hyperbolic_pair(m: i128, p: i128) -> (i128, i128, i128) {
    let r = line_reflect(m, p);
    (p, r, line_add(m, p, r))
}

pub fn elliptic_discriminant(a: i64, b: i64) -> i128 {
    let (a, b) = (a as i128, b as i128);
    -16 * (4 * a * a * a + 27 * b * b)
}

pub fn shtuka_frob_char(p: i64, a: i64, b: i64, c: i64, d: i64) -> (i64, i64) {
    (
        mod_euc((a as i128) + (d as i128), p as u128) as i64,
        mod_euc((a as i128) * (d as i128) - (b as i128) * (c as i128), p as u128) as i64,
    )
}

pub fn dual_reading_step(m: i128, state: i128, target: i128) -> (i128, i128) {
    let res = line_sub(m, target, state);
    (line_add(m, state, res), res)
}

pub fn tensor2x2_invariants(g11: i64, g12: i64, g22: i64) -> (i128, i128, i128, i128) {
    let (a, b, c) = (g11 as i128, g12 as i128, g22 as i128);
    (a + c, a * c - b * b, a - c, b)
}

pub fn halfspace_defect(coeffs: &[i64], x: &[i64], rhs: i64) -> i128 {
    let dot: i128 = coeffs.iter().zip(x.iter()).map(|(&a, &b)| (a as i128) * (b as i128)).sum();
    let diff = dot - (rhs as i128);
    if diff > 0 { diff } else { 0 }
}

pub fn polyhedron_ok(half_spaces: &[(&[i64], i64)], x: &[i64]) -> bool {
    half_spaces.iter().all(|&(coeffs, rhs)| halfspace_defect(coeffs, x, rhs) == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json_field<'a>(obj: &'a str, key: &str) -> &'a str {
        let pat = format!("\"{}\"", key);
        let idx = obj.find(&pat).expect("missing json key");
        let after = &obj[idx + pat.len()..];
        let colon = after.find(':').unwrap();
        let rest = after[colon + 1..].trim_start();
        if let Some(stripped) = rest.strip_prefix('"') {
            let end = stripped.find('"').unwrap();
            &stripped[..end]
        } else {
            let end = rest.find(|c: char| c == ',' || c == '}' || c.is_whitespace()).unwrap_or(rest.len());
            &rest[..end]
        }
    }

    fn json_objects<'a>(doc: &'a str, section: &str) -> Vec<&'a str> {
        let pat = format!("\"{}\"", section);
        let s = doc.find(&pat).expect("missing json section");
        let arr_start = s + doc[s..].find('[').unwrap();
        let arr_end = arr_start + doc[arr_start..].find(']').unwrap();
        let slice = &doc[arr_start..=arr_end];
        let mut out = Vec::new();
        let mut pos = 0;
        while let Some(o) = slice[pos..].find('{') {
            let start = pos + o;
            let end = start + slice[start..].find('}').unwrap();
            out.push(&slice[start..=end]);
            pos = end + 1;
        }
        out
    }

    #[test]
    fn test_rocq_9_1_1_vectors_json() {
        let doc = include_str!("../../vectors.json");
        let mut checks = 0usize;

        for obj in json_objects(doc, "presets") {
            let p = Preset::from_name(json_field(obj, "name")).unwrap();
            let f = Format::new(p, Base::E);
            assert_eq!(f.msb, json_field(obj, "msb").parse::<u64>().unwrap());
            assert_eq!(f.one, json_field(obj, "one").parse::<u64>().unwrap());
            assert_eq!(f.neg_one, json_field(obj, "negOne").parse::<u64>().unwrap());
            assert_eq!(f.largest_pos, json_field(obj, "largestPos").parse::<u64>().unwrap());
            assert_eq!(f.pos_inf, json_field(obj, "posInf").parse::<u64>().unwrap());
            assert_eq!(f.nan, json_field(obj, "nan").parse::<u64>().unwrap());
            checks += 6;
        }
        for obj in json_objects(doc, "line_ops") {
            let m: i128 = json_field(obj, "M").parse().unwrap();
            let p: i128 = json_field(obj, "p").parse().unwrap();
            let q: i128 = json_field(obj, "q").parse().unwrap();
            assert_eq!(line_add(m, p, q), json_field(obj, "add").parse().unwrap());
            assert_eq!(line_sub(m, p, q), json_field(obj, "sub").parse().unwrap());
            assert_eq!(line_reflect(m, p), json_field(obj, "reflect").parse().unwrap());
            let sn: u64 = json_field(obj, "scaleN").parse().unwrap();
            assert_eq!(line_scale(m, sn, p), json_field(obj, "scale").parse().unwrap());
            checks += 4;
        }
        for obj in json_objects(doc, "klein") {
            let f = Format::new(Preset::from_name(json_field(obj, "preset")).unwrap(), Base::E);
            let w: u64 = json_field(obj, "w").parse().unwrap();
            assert_eq!(f.klein_mirror(w, true, false), json_field(obj, "notSign").parse().unwrap());
            assert_eq!(f.klein_mirror(w, false, true), json_field(obj, "notMult").parse().unwrap());
            assert_eq!(f.klein_mirror(w, true, true), json_field(obj, "notMsb").parse().unwrap());
            checks += 3;
        }
        let f8 = Format::new(Preset::Sbp8, Base::E);
        for obj in json_objects(doc, "vadd_sbp8") {
            let a: u64 = json_field(obj, "a").parse().unwrap();
            let b: u64 = json_field(obj, "b").parse().unwrap();
            let r = f8.log_offset_add(a, b);
            assert_eq!(r.word, json_field(obj, "word").parse().unwrap());
            assert_eq!(r.scale_factor, json_field(obj, "scaleFactor").parse().unwrap());
            checks += 2;
        }
        for obj in json_objects(doc, "unit_ops_sbp8") {
            let op = json_field(obj, "op");
            let a: u64 = json_field(obj, "a").parse().unwrap();
            let b: u64 = json_field(obj, "b").parse().unwrap();
            let r = if op == "mul" { f8.unit_mul(a, b) } else { f8.unit_recip(a) };
            assert_eq!(r.word, json_field(obj, "word").parse().unwrap());
            assert_eq!(r.scale_factor, json_field(obj, "scaleFactor").parse().unwrap());
            checks += 2;
        }
        for obj in json_objects(doc, "cx32") {
            let w: u64 = json_field(obj, "w").parse().unwrap();
            assert_eq!(cx_recip(16, 16, w), json_field(obj, "recip").parse().unwrap());
            assert_eq!(cx_conj(16, 16, w), json_field(obj, "conj").parse().unwrap());
            assert_eq!(cx_rad(16, 16, w), json_field(obj, "rad").parse().unwrap());
            assert_eq!(cx_neg(16, 16, w), json_field(obj, "neg").parse().unwrap());
            assert_eq!(cx_imag(16, 16, w), json_field(obj, "imag").parse().unwrap());
            assert_eq!(cx_rot90(16, 16, w), json_field(obj, "rot90").parse().unwrap());
            checks += 6;
        }
        for obj in json_objects(doc, "polar32") {
            let w1: u64 = json_field(obj, "w1").parse().unwrap();
            let w2: u64 = json_field(obj, "w2").parse().unwrap();
            assert_eq!(polar_mul(16, 16, w1, w2), json_field(obj, "mul").parse().unwrap());
            assert_eq!(polar_div(16, 16, w1, w2), json_field(obj, "div").parse().unwrap());
            assert_eq!(polar_add(16, 16, w1, w2), json_field(obj, "add").parse().unwrap());
            assert_eq!(polar_sub(16, 16, w1, w2), json_field(obj, "sub").parse().unwrap());
            assert_eq!(polar_conj(16, 16, w1), json_field(obj, "conj1").parse().unwrap());
            assert_eq!(polar_recip(16, 16, w1), json_field(obj, "recip1").parse().unwrap());
            assert_eq!(polar_mul(16, 16, w1, polar_recip(16, 16, w1)), json_field(obj, "identity").parse().unwrap());
            checks += 7;
        }
        for obj in json_objects(doc, "chainSum") {
            let g: i64 = json_field(obj, "g").parse().unwrap();
            assert_eq!(p96_chain_sum(g), json_field(obj, "val").parse().unwrap());
            checks += 1;
        }
        for obj in json_objects(doc, "difSq") {
            let g: i64 = json_field(obj, "g").parse().unwrap();
            assert_eq!(p96_dif_sq(g, 25), json_field(obj, "val").parse().unwrap());
            checks += 1;
        }
        let p96_sec = &doc[doc.find("\"p96\"").unwrap()..];
        let f32_fmt = Format::new(Preset::Sbp32, Base::E);
        let one32: u64 = json_field(p96_sec, "one32").parse().unwrap();
        let two32: u64 = json_field(p96_sec, "two32").parse().unwrap();
        assert_eq!(f32_fmt.rebase_dominant_add(one32, one32).word, json_field(p96_sec, "onePlusOne").parse().unwrap());
        assert_eq!(f32_fmt.rebase_dominant_sub(two32, one32).word, json_field(p96_sec, "twoMinusOne").parse().unwrap());
        assert_eq!(f32_fmt.rebase_dominant_sub(0xC123_4567, 0xC123_4567).word, 0);
        assert_eq!(f32_fmt.rebase_dominant_add(0xC123_4567, f32_fmt.sbp_neg(0xC123_4567)).word, 0);
        checks += 4;

        for obj in json_objects(doc, "gray") {
            let x: u64 = json_field(obj, "x").parse().unwrap();
            let g: u64 = json_field(obj, "g").parse().unwrap();
            assert_eq!(gray_encode(x), g);
            assert_eq!(gray_decode(g), x);
            checks += 2;
        }
        for obj in json_objects(doc, "qleg") {
            let p: i64 = json_field(obj, "p").parse().unwrap();
            let n: i64 = json_field(obj, "n").parse().unwrap();
            assert_eq!(qleg(p, n), json_field(obj, "val").parse().unwrap());
            checks += 1;
        }
        for obj in json_objects(doc, "div_conv_qleg") {
            let p: i64 = json_field(obj, "p").parse().unwrap();
            let n: i64 = json_field(obj, "n").parse().unwrap();
            assert_eq!(divisor_conv_qleg(p, n), json_field(obj, "val").parse().unwrap());
            checks += 1;
        }
        for obj in json_objects(doc, "radical") {
            let n: i64 = json_field(obj, "n").parse().unwrap();
            assert_eq!(radical(n), json_field(obj, "val").parse().unwrap());
            checks += 1;
        }
        for obj in json_objects(doc, "eisenstein") {
            let a: i64 = json_field(obj, "a").parse().unwrap();
            let b: i64 = json_field(obj, "b").parse().unwrap();
            assert_eq!(eisenstein_norm(a, b), json_field(obj, "val").parse().unwrap());
            checks += 1;
        }
        assert_eq!(checks, 185);
    }

    #[test]
    fn test_berkeley_boundaries_and_operators() {
        let ieee_cases = [
            0.0, -0.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN,
            1.0, -1.0, 2.0, -2.0, 0.5, -0.5,
            1.0 + f64::EPSILON, 1.0 - f64::EPSILON * 0.5,
            1.401298464324817e-45, -1.401298464324817e-45,
            3.4028234663852886e38, -3.4028234663852886e38,
            5e-324, -5e-324, f64::MIN_POSITIVE, -f64::MIN_POSITIVE, f64::MAX, -f64::MAX,
        ];
        for b in Base::ALL {
            for p in Preset::ALL {
                let f = Format::new(p, b);
                for &x in &ieee_cases {
                    let w = f64_to_sbp(&f, x, f.base.ln_base);
                    let y = sbp_to_f64(&f, w, f.base.ln_base);
                    if x.is_nan() { assert!(w == f.nan && y.is_nan()); }
                    else if x == 0.0 { assert!(w == f.zero && y == 0.0); }
                    else if x == f64::INFINITY { assert!(w == f.pos_inf && y == f64::INFINITY); }
                    else if x == f64::NEG_INFINITY { assert!(w == f.neg_inf && y == f64::NEG_INFINITY); }
                    else if w != f.zero { assert_eq!(x > 0.0, y > 0.0); }
                }
            }
        }

        // SBP64 62-bit 1-LSB roundtrip at idx = 100
        let f64_fmt = Format::new(Preset::Sbp64, Base::E);
        let w_base = f64_fmt.one + (100u64 << 48);
        let v0 = sbp_to_f64(&f64_fmt, w_base, 1.0);
        let v1 = sbp_to_f64(&f64_fmt, w_base + 1, 1.0);
        assert_ne!(v0, v1);
        assert_eq!(f64_to_sbp(&f64_fmt, v1, 1.0), w_base + 1);

        // SbpWord & SbpPolar operator tests
        let f8 = Format::new(Preset::Sbp8, Base::E);
        let s = (f8.word(0xC3) + f8.word(0xC5)) + f8.word(0x8A);
        assert_eq!(s.bits, 0xC9);
        assert_eq!(s.fmt.base.scale_num, 2);

        let z1 = SbpPolar::from(16, 16, 100, 500);
        let z2 = SbpPolar::from(16, 16, 200, 300);
        assert_ne!(z1 + z2, z1 * z2);
        assert_eq!((z1 + z2) - z2, z1);
        assert_eq!(z1 * z1.recip(), SbpPolar::from(16, 16, 0x8000, 0));

        // 49 mutual format conversions & new P00E/P03e APIs
        for p1 in Preset::ALL {
            let fa = Format::new(p1, Base::E);
            for p2 in Preset::ALL {
                let fb = Format::new(p2, Base::E);
                assert_eq!(convert_format(&fa, &fb, fa.one), fb.one);
                assert_eq!(convert_format(&fa, &fb, fa.neg_one), fb.neg_one);
                assert_eq!(convert_format(&fa, &fb, fa.nan), fb.nan);
            }
        }
        assert_eq!(line_remap(128, |d| d + 10, 135), 145);
        assert_eq!(het_prod(128, 0, 130, 10, 135, 20), (137, 30));
        assert_eq!(het_sum(128, |d| d + 10, 130, 135), 147);
        assert_eq!(hyperbolic_pair(128, 135), (135, 121, 128));
        assert!(polyhedron_ok(&[(&[1, 2], 11), (&[-1, 0], 0)], &[3, 4]));
        assert_ne!(elliptic_discriminant(2_000_000, 0), 0);
        assert_eq!(kuttaka_gcd(5_000_000_000_000_000_000, 2_500_000_000_000_000_000).0, 2_500_000_000_000_000_000);
    }

    #[test]
    fn width_tiers_match_128bit_reference() {
        let mut s: u64 = 0x9E3779B97F4A7C15;
        let mut next = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        for p in Preset::ALL {
            let f = Format::new(p, Base::default());
            let n = 1u128 << f.width;
            for _ in 0..50_000 {
                let (a, b) = (next() & f.mask, next() & f.mask);
                assert_eq!(wline_add(f.width, f.one, a, b), line_add_mod(f.one as i128, n, a as i128, b as i128));
                assert_eq!(wline_sub(f.width, f.one, a, b), line_sub_mod(f.one as i128, n, a as i128, b as i128));
                assert_eq!(wline_reflect(f.width, f.one, a), line_reflect_mod(f.one as i128, n, a as i128));
                assert_eq!(wline_add(f.width, f.msb, a, b), line_add_mod(f.msb as i128, n, a as i128, b as i128));
            }
        }
    }
}
