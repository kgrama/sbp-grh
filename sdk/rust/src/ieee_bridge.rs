//! IEEE-754 (`f64` / `f32`) bridge conversions for SBP words (isolated from SBP-native ops).

use crate::format::{clamp_pos_rail_with_polarity, Format, RailPolarity, WordClass};

const SBP_LN2_HI: f64 = 0.6931471803691238;
const SBP_LN2_LO: f64 = 1.9082149292705877e-10;
const SBP_EXP_OVERFLOW: f64 = 710.0;
const SBP_EXP_UNDERFLOW: f64 = -746.0;
const SUBNORMAL_SCALE: f64 = 18_014_398_509_481_984.0; // 2^54
const DEKKER_SHIFT32: f64 = 4_294_967_296.0; // 2^32

fn decode_finite_idx_lin(fmt: &Format, w: u64, cls: WordClass) -> (bool, i128, i128) {
    let neg = cls == WordClass::FiniteNeg;
    let pos_w = if neg { fmt.sbp_neg(w) } else { w & fmt.mask };
    let d = (pos_w as i128) - (fmt.one as i128);
    let rdx = fmt.rdx as i128;
    let q_idx = d / rdx;
    let r_lin = d - q_idx * rdx;
    (neg, q_idx, r_lin)
}

pub fn sbp_log10(fmt: &Format, w: u64, ln_base: f64) -> f64 {
    match fmt.classify(w) {
        WordClass::Zero => f64::NEG_INFINITY,
        WordClass::NaN => f64::NAN,
        WordClass::PosInf | WordClass::NegInf => f64::INFINITY,
        cls => {
            let (_, q_idx, r_lin) = decode_finite_idx_lin(fmt, w, cls);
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
            if neg {
                -mag
            } else {
                mag
            }
        }
    }
}

/// Dekker exact product (Veltkamp split 2^27 + 1): `a * b == p_hi + p_lo` exactly.
#[inline]
fn dekker_two_prod(a: f64, b: f64) -> (f64, f64) {
    const SPLIT: f64 = 134_217_729.0;
    let p = a * b;
    let ca = SPLIT * a;
    let ah = ca - (ca - a);
    let al = a - ah;
    let cb = SPLIT * b;
    let bh = cb - (cb - b);
    let bl = b - bh;
    (p, ((ah * bh - p) + ah * bl + al * bh) + al * bl)
}

#[inline]
fn ldexp_f64(m: f64, k: i32) -> f64 {
    if k > 1024 {
        return f64::INFINITY;
    }
    if k < -1075 {
        return 0.0;
    }
    if k > 1023 {
        (m * 2f64.powi(1023)) * 2f64.powi(k - 1023)
    } else if k < -1022 {
        (m * 2f64.powi(-512)) * 2f64.powi(k + 512)
    } else {
        m * 2f64.powi(k)
    }
}

pub fn sbp_to_f64(fmt: &Format, w: u64, ln_base: f64) -> f64 {
    match fmt.classify(w) {
        WordClass::Zero => 0.0,
        WordClass::NegInf => f64::NEG_INFINITY,
        WordClass::PosInf => f64::INFINITY,
        WordClass::NaN => f64::NAN,
        cls => {
            let (neg, q_idx, r_lin) = decode_finite_idx_lin(fmt, w, cls);
            let q_d = q_idx as f64;
            let frac_d = (r_lin as f64) / (fmt.rdx as f64);
            let approx = ln_base * (q_d + frac_d);
            if approx > SBP_EXP_OVERFLOW {
                return if neg {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                };
            }
            if approx < SBP_EXP_UNDERFLOW {
                return 0.0;
            }
            let val = if (ln_base - core::f64::consts::LN_2).abs() < 1e-16 {
                ldexp_f64((frac_d * core::f64::consts::LN_2).exp(), q_idx as i32)
            } else {
                let (p_hi, p_lo) = dekker_two_prod(q_d, ln_base);
                let b = ln_base * frac_d;
                let total = p_hi + (p_lo + b);
                let k_f = (total / core::f64::consts::LN_2 + 0.5).floor();
                let rem = ((p_hi - k_f * SBP_LN2_HI) + (p_lo - k_f * SBP_LN2_LO)) + b;
                ldexp_f64(rem.exp(), k_f as i32)
            };
            if neg {
                -val
            } else {
                val
            }
        }
    }
}

#[inline]
fn round_half_away_f64(v: f64) -> f64 {
    if v < 0.0 {
        -(-v + 0.5).floor()
    } else {
        (v + 0.5).floor()
    }
}

fn frexp_f64(abs_x: f64) -> (f64, i32) {
    let mut v = abs_x;
    let mut exp_adj = 0i32;
    if v < f64::MIN_POSITIVE {
        v *= SUBNORMAL_SCALE;
        exp_adj = -54;
    }
    let bits = v.to_bits();
    let raw_exp = ((bits >> 52) & 0x7FF) as i32;
    let e = raw_exp - 1023 + exp_adj;
    let m = f64::from_bits((bits & 0x000F_FFFF_FFFF_FFFF) | 0x3FF0_0000_0000_0000);
    (m, e)
}

pub fn f64_to_sbp(fmt: &Format, x: f64, ln_base: f64) -> u64 {
    if x.is_nan() {
        return fmt.nan;
    }
    if x == 0.0 {
        return fmt.zero;
    }
    if x.is_infinite() {
        return if x.is_sign_negative() {
            fmt.neg_inf
        } else {
            fmt.pos_inf
        };
    }
    let neg = x < 0.0;
    let (m, e) = frexp_f64(x.abs());
    let rdx_d = fmt.rdx as f64;

    let d: i128 = if ln_base == 1.0 && fmt.lin_bits >= 32 {
        let hi_shift =
            (((e as f64) * SBP_LN2_HI * DEKKER_SHIFT32).round() as i128) << (fmt.lin_bits - 32);
        let lo_part = ((e as f64) * SBP_LN2_LO + m.ln()) * rdx_d;
        hi_shift + (round_half_away_f64(lo_part) as i128)
    } else if (ln_base - core::f64::consts::LN_2).abs() < 1e-16 {
        let lo_part = (m.ln() / core::f64::consts::LN_2) * rdx_d;
        (e as i128) * (fmt.rdx as i128) + (round_half_away_f64(lo_part) as i128)
    } else {
        let ln_hi = (e as f64) * SBP_LN2_HI;
        let ln_lo = (e as f64) * SBP_LN2_LO + m.ln();
        let q_f = ((ln_hi + ln_lo) / ln_base).trunc();
        if !q_f.is_finite() || q_f.abs() > 1e18 {
            return if neg { fmt.neg_inf } else { fmt.pos_inf };
        }
        let (p_hi, p_lo) = dekker_two_prod(q_f, ln_base);
        let rem = ((ln_hi - p_hi) + ln_lo) - p_lo;
        let raw_r = (rem / ln_base) * rdx_d;
        if !raw_r.is_finite() {
            return if neg { fmt.neg_inf } else { fmt.pos_inf };
        }
        (q_f as i128) * (fmt.rdx as i128) + (round_half_away_f64(raw_r) as i128)
    };

    clamp_pos_rail_with_polarity(
        fmt,
        (fmt.one as i128) + d,
        neg,
        RailPolarity::from_ln_base(ln_base),
    )
}

pub fn sbp_to_f32(fmt: &Format, w: u64, ln_base: f64) -> f32 {
    sbp_to_f64(fmt, w, ln_base) as f32
}

pub fn f32_to_sbp(fmt: &Format, x: f32, ln_base: f64) -> u64 {
    f64_to_sbp(fmt, x as f64, ln_base)
}
