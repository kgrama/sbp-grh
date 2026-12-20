//! SBP 4-to-64-bit Number System SDK (Rust)
//! License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
//! Copyright (c) 2026 kgrama. No patent license is granted.
//!
//! Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
//! and cylinder layers (P00-P03e), derived from the Rocq/Coq 9.1.1 formal proof engine.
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
    pub scale_num: i64,
    pub scale_den: i64,
    pub ln_base: f64,
}

impl Base {
    pub const E: Self     = Self { name: "e",     scale_num: 1,       scale_den: 1,       ln_base: 1.0 };
    pub const TWO: Self   = Self { name: "2",     scale_num: 693147,  scale_den: 1000000, ln_base: core::f64::consts::LN_2 };
    pub const TEN: Self   = Self { name: "10",    scale_num: 2302585, scale_den: 1000000, ln_base: core::f64::consts::LN_10 };
    pub const PI: Self    = Self { name: "pi",    scale_num: 1144730, scale_den: 1000000, ln_base: 1.1447298858494002 };
    pub const PHI: Self       = Self { name: "phi",       scale_num: 481212,   scale_den: 1000000, ln_base: 0.48121182505960347 };
    pub const SQRT2: Self     = Self { name: "sqrt2",     scale_num: 346574,   scale_den: 1000000, ln_base: core::f64::consts::LN_2 * 0.5 };
    pub const AVOGADRO: Self  = Self { name: "avogadro",  scale_num: 54754791, scale_den: 1000000, ln_base: 54.754791093593524 };
    pub const INV_ALPHA: Self = Self { name: "inv_alpha", scale_num: 4920244,  scale_den: 1000000, ln_base: 4.920243647022479 };
    pub const ALPHA: Self     = Self { name: "alpha",     scale_num: -4920244, scale_den: 1000000, ln_base: -4.920243647022479 };
}

impl Default for Base {
    fn default() -> Self { Self::E }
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

#[inline]
fn u64_mask(bits: u8) -> u64 {
    if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 }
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
        let base = if base.scale_den == 0 { Base::default() } else { base };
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

    /// Geometric reading (mirror = one): unit-offset product / quotient / reciprocal.
    pub fn unit_mul(&self, a: u64, b: u64) -> u64 { wline_add(self.width, self.one, a, b) }
    pub fn unit_div(&self, a: u64, b: u64) -> u64 { wline_sub(self.width, self.one, a, b) }
    pub fn unit_recip(&self, a: u64) -> u64       { wline_reflect(self.width, self.one, a) }

    /// Offset reading (mirror = msb): log-format offset sum / difference / negation.
    pub fn log_offset_add(&self, a: u64, b: u64) -> u64 { wline_add(self.width, self.msb, a, b) }
    pub fn log_offset_sub(&self, a: u64, b: u64) -> u64 { wline_sub(self.width, self.msb, a, b) }
    pub fn log_offset_neg(&self, a: u64) -> u64         { wline_reflect(self.width, self.msb, a) }

    pub fn klein_mirror(&self, w: u64, flip_sign: bool, flip_unit: bool) -> u64 {
        let mut c = w & self.mask;
        if flip_sign { c = self.mask - c; }
        if flip_unit { c = self.unit_recip(c); }
        c
    }

    pub fn word(&self, bits: u64) -> SbpWord {
        SbpWord { fmt: *self, bits: bits & self.mask }
    }
}

/// Operator-overloaded SBP word value type:
/// - `a + b` / `a - b`: log-format offset sum / difference (mirror = MSB)
/// - `a * b` / `a / b`: geometric unit-offset product / quotient (mirror = 1.0)
/// - `-a`: sentinel-safe sign-mirror negation (`sbp_neg`)
/// - `!a`: geometric unit-offset reciprocal (mirror = 1.0)
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct SbpWord {
    pub fmt: Format,
    pub bits: u64,
}

impl core::ops::Add for SbpWord {
    type Output = Self;
    fn add(self, rhs: Self) -> Self { Self { fmt: self.fmt, bits: self.fmt.log_offset_add(self.bits, rhs.bits) } }
}

impl core::ops::Sub for SbpWord {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self { Self { fmt: self.fmt, bits: self.fmt.log_offset_sub(self.bits, rhs.bits) } }
}

impl core::ops::Mul for SbpWord {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self { Self { fmt: self.fmt, bits: self.fmt.unit_mul(self.bits, rhs.bits) } }
}

impl core::ops::Div for SbpWord {
    type Output = Self;
    fn div(self, rhs: Self) -> Self { Self { fmt: self.fmt, bits: self.fmt.unit_div(self.bits, rhs.bits) } }
}

impl core::ops::Neg for SbpWord {
    type Output = Self;
    fn neg(self) -> Self { Self { fmt: self.fmt, bits: self.fmt.sbp_neg(self.bits) } }
}

impl core::ops::Not for SbpWord {
    type Output = Self;
    fn not(self) -> Self { Self { fmt: self.fmt, bits: self.fmt.unit_recip(self.bits) } }
}

// ============================================================================
// 2. CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
// ============================================================================

pub fn line_add(m: i128, p: i128, q: i128) -> i128 { p + q - m }
pub fn line_sub(m: i128, p: i128, q: i128) -> i128 { p - q + m }
pub fn line_reflect(m: i128, p: i128) -> i128 { 2 * m - p }
pub fn line_scale(m: i128, n: u64, p: i128) -> i128 { (n as i128) * p - ((n as i128) - 1) * m }
pub fn line_integrate(p: i128, k: i128) -> i128 { p + k }
pub fn line_sum(ds: &[i64]) -> i128 { ds.iter().map(|&x| x as i128).sum() }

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
    let num = (from.scale_num as i128) * (to.scale_den as i128);
    let den = (from.scale_den as i128) * (to.scale_num as i128);
    m + ((p - m) * num) / den
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RecoverResult {
    pub word: u64,
    pub base: Base,
    pub scale_factor: u64,
    pub rebased: bool,
}

fn overflow_recover_op(fmt: &Format, m: i128, raw: i128) -> RecoverResult {
    let lo = if m == fmt.one as i128 { fmt.smallest_pos as i128 } else { fmt.largest_neg as i128 };
    let hi = fmt.largest_pos as i128;
    if raw >= lo && raw <= hi {
        return RecoverResult { word: raw as u64, base: fmt.base, scale_factor: 1, rebased: false };
    }
    let d = raw - m;
    let mut k = 2u64;
    loop {
        let w = m + d / (k as i128);
        if w >= lo && w <= hi {
            let mut nb = fmt.base;
            nb.scale_num *= k as i64;
            nb.ln_base *= k as f64;
            return RecoverResult { word: w as u64, base: nb, scale_factor: k, rebased: true };
        }
        k <<= 1;
    }
}

pub fn overflow_recover_add(fmt: &Format, m: i128, a: u64, b: u64) -> RecoverResult {
    overflow_recover_op(fmt, m, line_add(m, a as i128, b as i128))
}

pub fn overflow_recover_sub(fmt: &Format, m: i128, a: u64, b: u64) -> RecoverResult {
    overflow_recover_op(fmt, m, line_sub(m, a as i128, b as i128))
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

// ----------------------------------------------------------------------------
// Width-tiered kernels (mirror reads reduced mod 2^bits by a mask).
//   bits < 32      : u32 arithmetic
//   bits 32..=63   : u64 arithmetic (SBP32, SBP48)
//   bits == 64     : 128-bit intermediates (line_*_mod)
// Results are identical to the 128-bit line_*_mod path; the narrow tiers auto-vectorise.
// ----------------------------------------------------------------------------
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

/// Array forms: `u32` words for widths below 32, `u64` words for widths 32 and 48.
/// `m` is `fmt.one` for multiply/divide and `fmt.msb` for offset add/subtract.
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
    let r = wline_add(wr, 1u64 << (wr - 1), r1, r2);
    let t = wline_add(wt, 0, t1, t2);
    polar_pack(wr, wt, r, t)
}

pub fn polar_div(wr: u8, wt: u8, w1: u64, w2: u64) -> u64 {
    let (r1, t1) = polar_unpack(wr, wt, w1);
    let (r2, t2) = polar_unpack(wr, wt, w2);
    let r = wline_sub(wr, 1u64 << (wr - 1), r1, r2);
    let t = wline_sub(wt, 0, t1, t2);
    polar_pack(wr, wt, r, t)
}

pub fn polar_conj(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, r, wline_reflect(wt, 0, t))
}

pub fn polar_recip(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    polar_pack(wr, wt, u64_mask(wr) - r, wline_reflect(wt, 0, t))
}

pub fn polar_neg(wr: u8, wt: u8, w: u64) -> u64 {
    let (r, t) = polar_unpack(wr, wt, w);
    let half_turn = 1u64 << (wt - 1);
    polar_pack(wr, wt, r, wline_add(wt, 0, t, half_turn))
}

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
    fn add(self, rhs: Self) -> Self { self * rhs }
}
impl core::ops::Sub for SbpPolar {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self { self / rhs }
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
            let num = d * (to.rdx as i128) * (from.base.scale_num as i128) * (to.base.scale_den as i128);
            let den = (from.rdx as i128) * (from.base.scale_den as i128) * (to.base.scale_num as i128);
            let target = (to.one as i128) + (num / den);
            let out = if target < (to.smallest_pos as i128) { to.zero }
                      else if target > (to.largest_pos as i128) { to.pos_inf }
                      else { target as u64 };
            if neg { to.sbp_neg(out) } else { out }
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
            let d = ((pos_w as i128) - (fmt.one as i128)) as f64;
            let val = (ln_base * (d / (fmt.rdx as f64))).exp();
            if neg { -val } else { val }
        }
    }
}

pub fn f64_to_sbp(fmt: &Format, x: f64, ln_base: f64) -> u64 {
    if x.is_nan() { return fmt.nan; }
    if x == 0.0 { return fmt.zero; }
    if x.is_infinite() { return if x.is_sign_negative() { fmt.neg_inf } else { fmt.pos_inf }; }
    let neg = x < 0.0;
    let df = ((x.abs().ln() / ln_base) * (fmt.rdx as f64)).round();
    if !df.is_finite() { return if neg { fmt.neg_inf } else { fmt.pos_inf }; }
    let target = (fmt.one as i128) + (df as i128);
    let out = if target < (fmt.smallest_pos as i128) { fmt.zero }
              else if target > (fmt.largest_pos as i128) { fmt.pos_inf }
              else { target as u64 };
    if neg { fmt.sbp_neg(out) } else { out }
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

pub fn kuttaka_gcd(a: i64, b: i64) -> (i64, i64, i64) {
    let (mut r0, mut r1) = (a, b);
    let (mut s0, mut s1) = (1i64, 0i64);
    let (mut t0, mut t1) = (0i64, 1i64);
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
    while d * d <= n {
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
    while d * d <= n {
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
    while d * d <= n {
        if n % d == 0 {
            rad *= d;
            while n % d == 0 { n /= d; }
        }
        d += 1;
    }
    if n > 1 { rad *= n; }
    rad
}

pub fn lattice_covolume2(a: i64, b: i64, c: i64, d: i64) -> i64 { (a * d - b * c).abs() }

pub fn mod_inverse(a: i64, m: i64) -> Option<i64> {
    let (g, x, _) = kuttaka_gcd(a, m);
    if g != 1 { None } else { Some(mod_euc(x as i128, m as u128) as i64) }
}

pub fn affine_cocycle(m: i128, shift: i128, p: i128) -> i128 { line_add(m, p, shift) }
pub fn eisenstein_norm(a: i64, b: i64) -> i64 { a * a - a * b + b * b }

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
pub fn elliptic_discriminant(a: i64, b: i64) -> i64 { -16 * (4 * a * a * a + 27 * b * b) }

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

pub fn tensor2x2_invariants(g11: i64, g12: i64, g22: i64) -> (i64, i64, i64, i64) {
    (g11 + g22, g11 * g22 - g12 * g12, g11 - g22, g12)
}

pub fn halfspace_defect(coeffs: &[i64], x: &[i64], rhs: i64) -> i64 {
    let dot: i128 = coeffs.iter().zip(x.iter()).map(|(&a, &b)| (a as i128) * (b as i128)).sum();
    let diff = dot - (rhs as i128);
    if diff > 0 { diff as i64 } else { 0 }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_presets_and_unit_offset_ops() {
        let cases = [
            (Preset::Sbp4,  0xCu64),
            (Preset::Sbp6,  0x30u64),
            (Preset::Sbp8,  0xC0u64),
            (Preset::Sbp16, 0xC000u64),
            (Preset::Sbp32, 0xC000_0000u64),
            (Preset::Sbp48, 0xC000_0000_0000u64),
            (Preset::Sbp64, 0xC000_0000_0000_0000u64),
        ];
        for (preset, exp_one) in cases {
            let f = Format::new(preset, Base::default());
            assert_eq!(f.one, exp_one);
            assert_eq!(f.sbp_neg(f.zero), f.zero);
            assert_eq!(f.sbp_neg(f.nan), f.nan);
            assert_eq!(f.sbp_neg(f.one), f.neg_one);
            assert_eq!(f.sbp_neg(f.neg_one), f.one);

            let a = f.pack_word(f.half + f.quarter, 1);
            let b = f.pack_word(f.half + f.quarter, 2);
            let prod = f.unit_mul(a, b);
            assert_eq!(f.unit_div(prod, b), a);
            assert_eq!(f.unit_recip(f.unit_recip(a)), a);

            let sum = f.log_offset_add(a, b);
            assert_eq!(f.log_offset_sub(sum, b), a);
            assert_eq!(f.log_offset_neg(f.log_offset_neg(a)), a);
        }
    }

    #[test]
    fn test_cylinders_and_n_series() {
        assert_eq!(line_add(192, 195, 200), 203);
        assert_eq!(line_sub(192, 203, 200), 195);
        assert_eq!(line_reflect(192, 200), 184);
        assert_eq!(gray_decode(gray_encode(0x1234_5678_9ABC_DEF0)), 0x1234_5678_9ABC_DEF0);

        let p1 = polar_pack(8, 8, 130, 40);
        let p2 = polar_pack(8, 8, 132, 25);
        let pm = polar_mul(8, 8, p1, p2);
        assert_eq!(polar_div(8, 8, pm, p2), p1);
        assert_eq!(polar_unpack(8, 8, pm), (134, 65));

        assert_eq!(qleg(7, 2), 1);
        assert_eq!(qleg(7, 3), -1);
        assert_eq!(qleg(7, 14), 0);
        let (g, x, y) = kuttaka_gcd(252, 105);
        assert_eq!(g, 21);
        assert_eq!(252 * x + 105 * y, 21);
        assert_eq!(divisor_conv_qleg(7, 9), 1);
        assert_eq!(von_mangoldt_base(27), 3);
        assert_eq!(radical(72), 6);
        assert_eq!(lattice_covolume2(3, 1, 2, 5), 13);
        assert_eq!(mod_inverse(3, 11), Some(4));
        assert_eq!(eisenstein_norm(3, 2), 7);

        let mut w = [1, 2, 3, 4];
        fwht_inplace(&mut w);
        assert_eq!(w, [10, -2, -4, 0]);

        assert_eq!(rebase_integral(100, &[1, 2, 3, 4]), 110);
        assert_eq!(elliptic_discriminant(-1, 0), 64);
        assert_eq!(shtuka_frob_char(7, 2, 3, 1, 5), (0, 0));
        assert_eq!(tensor2x2_invariants(5, 2, 3), (8, 11, 2, 2));
        assert_eq!(halfspace_defect(&[1, 2], &[3, 4], 10), 1);
    }
    #[test]
    fn width_tiers_match_128bit_reference() {
        let presets = [Preset::Sbp4, Preset::Sbp6, Preset::Sbp8, Preset::Sbp16, Preset::Sbp32, Preset::Sbp48, Preset::Sbp64];
        let mut s: u64 = 0x9E3779B97F4A7C15;
        let mut next = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        for p in presets {
            let f = Format::new(p, Base::default());
            let n = 1u128 << f.width;
            for _ in 0..200_000 {
                let (a, b) = (next() & f.mask, next() & f.mask);
                assert_eq!(f.unit_mul(a, b), line_add_mod(f.one as i128, n, a as i128, b as i128));
                assert_eq!(f.unit_div(a, b), line_sub_mod(f.one as i128, n, a as i128, b as i128));
                assert_eq!(f.unit_recip(a), line_reflect_mod(f.one as i128, n, a as i128));
                assert_eq!(f.log_offset_add(a, b), line_add_mod(f.msb as i128, n, a as i128, b as i128));
                assert_eq!(f.log_offset_sub(a, b), line_sub_mod(f.msb as i128, n, a as i128, b as i128));
                assert_eq!(f.log_offset_neg(a), line_reflect_mod(f.msb as i128, n, a as i128));
            }
        }
    }
}
