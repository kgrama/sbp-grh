//! Core unit-offset primitives (P00E & P00F), sentinel-aware arithmetic, and width-tiered line ops.

use crate::format::{
    abs_u128, ceil_div_u128, clamp_pos_rail, floor_div, round_half_away, Base, Format, OpResult,
    RecoverResult,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GeoOp {
    Mul,
    Div,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OverflowMode {
    AutoRebase,
    Saturate,
}

fn recover_pos_disp(fmt: &Format, d: i128, res_neg: bool) -> OpResult {
    let raw_pos = (fmt.one as i128) + d;
    if raw_pos >= fmt.smallest_pos as i128 && raw_pos <= fmt.largest_pos as i128 {
        let out = if res_neg {
            fmt.sbp_neg(raw_pos as u64)
        } else {
            raw_pos as u64
        };
        return OpResult::new(*fmt, out, 1);
    }
    let max_d = if d > 0 {
        (fmt.largest_pos - fmt.one) as u128
    } else {
        (fmt.one - fmt.smallest_pos) as u128
    };
    let k = ceil_div_u128(abs_u128(d), max_d);
    let d_reb = round_half_away(d, k as i128);
    let out_fmt = fmt.scaled(k);
    let pos_w = ((out_fmt.one as i128) + d_reb) as u64;
    let out_w = if res_neg {
        out_fmt.sbp_neg(pos_w)
    } else {
        pos_w
    };
    OpResult::new(out_fmt, out_w, k)
}

fn unit_geo_sentinel(fmt: &Format, a: u64, b: u64, op: GeoOp) -> Option<u64> {
    if a == fmt.nan || b == fmt.nan {
        return Some(fmt.nan);
    }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    let (a_z, b_z) = (a == fmt.zero, b == fmt.zero);
    match op {
        GeoOp::Div => {
            if (a_z && b_z) || (a_inf && b_inf) {
                return Some(fmt.nan);
            }
            if b_z {
                return Some(if a < fmt.msb { fmt.neg_inf } else { fmt.pos_inf });
            }
            if a_z || b_inf {
                return Some(fmt.zero);
            }
        }
        GeoOp::Mul => {
            if (a_z && b_inf) || (a_inf && b_z) {
                return Some(fmt.nan);
            }
            if a_z || b_z {
                return Some(fmt.zero);
            }
        }
    }
    if a_inf || b_inf {
        let res_neg = (a < fmt.msb) != (b < fmt.msb);
        return Some(if res_neg { fmt.neg_inf } else { fmt.pos_inf });
    }
    None
}

fn unit_geo_finite_disp(fmt: &Format, a: u64, b: u64, op: GeoOp) -> (i128, bool) {
    let (neg_a, neg_b) = (a < fmt.msb, b < fmt.msb);
    let res_neg = neg_a != neg_b;
    let pos_a = if neg_a { fmt.sbp_neg(a) } else { a };
    let pos_b = if neg_b { fmt.sbp_neg(b) } else { b };
    let da = pos_a as i128 - fmt.one as i128;
    let db = pos_b as i128 - fmt.one as i128;
    let disp = match op {
        GeoOp::Mul => da + db,
        GeoOp::Div => da - db,
    };
    (disp, res_neg)
}

fn unit_geo(fmt: &Format, a: u64, b: u64, op: GeoOp, mode: OverflowMode) -> OpResult {
    let (a, b) = (a & fmt.mask, b & fmt.mask);
    if let Some(sent) = unit_geo_sentinel(fmt, a, b, op) {
        return OpResult::new(*fmt, sent, 1);
    }
    let (disp, res_neg) = unit_geo_finite_disp(fmt, a, b, op);
    match mode {
        OverflowMode::AutoRebase => recover_pos_disp(fmt, disp, res_neg),
        OverflowMode::Saturate => {
            OpResult::new(*fmt, clamp_pos_rail(fmt, fmt.one as i128 + disp, res_neg), 1)
        }
    }
}

pub fn unit_mul(fmt: &Format, a: u64, b: u64) -> OpResult {
    unit_geo(fmt, a, b, GeoOp::Mul, OverflowMode::AutoRebase)
}

pub fn unit_mul_sat(fmt: &Format, a: u64, b: u64) -> u64 {
    unit_geo(fmt, a, b, GeoOp::Mul, OverflowMode::Saturate).word
}

pub fn unit_div(fmt: &Format, a: u64, b: u64) -> OpResult {
    unit_geo(fmt, a, b, GeoOp::Div, OverflowMode::AutoRebase)
}

pub fn unit_div_sat(fmt: &Format, a: u64, b: u64) -> u64 {
    unit_geo(fmt, a, b, GeoOp::Div, OverflowMode::Saturate).word
}

pub fn unit_recip(fmt: &Format, a: u64) -> OpResult {
    unit_div(fmt, fmt.one, a)
}

pub fn unit_recip_sat(fmt: &Format, a: u64) -> u64 {
    unit_div_sat(fmt, fmt.one, a)
}

fn log_offset_sentinel(fmt: &Format, a: u64, b: u64) -> Option<u64> {
    if a == fmt.nan || b == fmt.nan {
        return Some(fmt.nan);
    }
    let a_inf = a == fmt.pos_inf || a == fmt.neg_inf;
    let b_inf = b == fmt.pos_inf || b == fmt.neg_inf;
    if a_inf && b_inf {
        return Some(if a == b { a } else { fmt.nan });
    }
    if a_inf {
        return Some(a);
    }
    if b_inf {
        return Some(b);
    }
    if a == fmt.zero {
        return Some(b);
    }
    if b == fmt.zero {
        return Some(a);
    }
    None
}

fn rebase_log_offset(fmt: &Format, w: u64, res_neg: bool) -> OpResult {
    let mp_neg = fmt.msb - 1;
    let d_res = (if res_neg {
        mp_neg.wrapping_sub(w)
    } else {
        w.wrapping_sub(fmt.msb)
    }) & fmt.mask;
    let max_d = fmt.largest_pos - fmt.msb;
    let k = 1 + (d_res - 1) / max_d;
    let mut q = d_res / k;
    let r = d_res % k;
    if r >= k - r {
        q += 1;
    }
    let out_fmt = fmt.scaled(k);
    let w_reb = if res_neg { mp_neg - q } else { fmt.msb + q };
    OpResult::new(out_fmt, w_reb, k)
}

// Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (same_sign ^ carry)
fn log_offset_add_with_mode(fmt: &Format, a: u64, b: u64, mode: OverflowMode) -> OpResult {
    let mask = fmt.mask;
    let (a, b) = (a & mask, b & mask);
    if let Some(sent) = log_offset_sentinel(fmt, a, b) {
        return OpResult::new(*fmt, sent, 1);
    }

    let msb = fmt.msb;
    let (sum, wrapped) = a.overflowing_add(b);
    let carry = wrapped || sum > mask;
    if !carry && sum == mask {
        return OpResult::new(*fmt, fmt.zero, 1);
    }
    let same_sign = ((a ^ b) & msb) == 0;
    let w = sum
        .wrapping_sub(msb)
        .wrapping_add(u64::from(same_sign ^ carry))
        & mask;
    if !same_sign {
        return OpResult::new(*fmt, w, 1);
    }
    let res_neg = a < msb;
    let in_range = if res_neg {
        w >= 2 && w < msb
    } else {
        w >= msb && w <= fmt.largest_pos
    };
    if in_range {
        return OpResult::new(*fmt, w, 1);
    }
    match mode {
        OverflowMode::Saturate => {
            OpResult::new(*fmt, if res_neg { fmt.neg_inf } else { fmt.pos_inf }, 1)
        }
        OverflowMode::AutoRebase => rebase_log_offset(fmt, w, res_neg),
    }
}

pub fn log_offset_add(fmt: &Format, a: u64, b: u64) -> OpResult {
    log_offset_add_with_mode(fmt, a, b, OverflowMode::AutoRebase)
}

pub fn log_offset_add_sat(fmt: &Format, a: u64, b: u64) -> u64 {
    log_offset_add_with_mode(fmt, a, b, OverflowMode::Saturate).word
}

pub fn log_offset_neg(fmt: &Format, a: u64) -> u64 {
    fmt.sbp_neg(a)
}

pub fn log_offset_sub(fmt: &Format, a: u64, b: u64) -> OpResult {
    log_offset_add(fmt, a, fmt.sbp_neg(b))
}

pub fn log_offset_sub_sat(fmt: &Format, a: u64, b: u64) -> u64 {
    log_offset_add_sat(fmt, a, fmt.sbp_neg(b))
}

/// N01 commuting (Z2 x Z2) Klein four-group of bitwise NOT involutions.
pub fn klein_mirror(fmt: &Format, w: u64, flip_sign: bool, flip_unit: bool) -> u64 {
    let mut c = w & fmt.mask;
    if flip_sign {
        c ^= fmt.mask;
    }
    if flip_unit {
        c ^= fmt.msb - 1;
    }
    c
}

// ============================================================================
// CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
// ============================================================================

pub fn line_add(m: i128, p: i128, q: i128) -> i128 {
    p + q - m
}
pub fn line_sub(m: i128, p: i128, q: i128) -> i128 {
    p - q + m
}
pub fn line_reflect(m: i128, p: i128) -> i128 {
    2 * m - p
}
pub fn line_scale(m: i128, n: u64, p: i128) -> i128 {
    (n as i128) * p - ((n as i128) - 1) * m
}
pub fn line_remap<F: Fn(i128) -> i128>(m: i128, f: F, p: i128) -> i128 {
    m + f(p - m)
}
pub fn line_integrate(p: i128, k: i128) -> i128 {
    p + k
}
pub fn line_sum(ds: &[i64]) -> i128 {
    ds.iter().map(|&x| x as i128).sum()
}
pub fn het_prod(ma: i128, mb: i128, a1: i128, b1: i128, a2: i128, b2: i128) -> (i128, i128) {
    (line_add(ma, a1, a2), line_add(mb, b1, b2))
}
pub fn het_sum<F: Fn(i128) -> i128>(m: i128, remap: F, a: i128, b: i128) -> i128 {
    line_add(m, a, line_remap(m, remap, b))
}

pub fn mod_euc(a: i128, n: u128) -> u64 {
    let nn = n as i128;
    let mut r = a % nn;
    if r < 0 {
        r += nn;
    }
    r as u64
}

pub fn line_add_mod(m: i128, n: u128, p: i128, q: i128) -> u64 {
    mod_euc(line_add(m, p, q), n)
}
pub fn line_sub_mod(m: i128, n: u128, p: i128, q: i128) -> u64 {
    mod_euc(line_sub(m, p, q), n)
}
pub fn line_reflect_mod(m: i128, n: u128, p: i128) -> u64 {
    mod_euc(line_reflect(m, p), n)
}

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
    let max_d = if d > 0 {
        (hi - m) as u128
    } else {
        (m - lo) as u128
    };
    let k = ceil_div_u128(abs_u128(d), max_d);
    let w = (m + round_half_away(d, k as i128)) as u64;
    let out_fmt = fmt.scaled(k);
    OpResult::new(out_fmt, w, k)
}

fn recover_lower_bound(fmt: &Format, m: i128) -> i128 {
    if m >= fmt.msb as i128 {
        fmt.smallest_pos as i128
    } else {
        fmt.largest_neg as i128
    }
}

pub fn overflow_recover_add(fmt: &Format, m: i128, a: u64, b: u64) -> RecoverResult {
    let lo = recover_lower_bound(fmt, m);
    overflow_recover_op(fmt, m, line_add(m, a as i128, b as i128), lo, fmt.largest_pos as i128)
}

pub fn overflow_recover_sub(fmt: &Format, m: i128, a: u64, b: u64) -> RecoverResult {
    let lo = recover_lower_bound(fmt, m);
    overflow_recover_op(fmt, m, line_sub(m, a as i128, b as i128), lo, fmt.largest_pos as i128)
}

#[inline(always)]
pub fn line_add_u32(m: u32, mask: u32, p: u32, q: u32) -> u32 {
    p.wrapping_add(q).wrapping_sub(m) & mask
}
#[inline(always)]
pub fn line_sub_u32(m: u32, mask: u32, p: u32, q: u32) -> u32 {
    p.wrapping_sub(q).wrapping_add(m) & mask
}
#[inline(always)]
pub fn line_reflect_u32(m: u32, mask: u32, p: u32) -> u32 {
    m.wrapping_mul(2).wrapping_sub(p) & mask
}
#[inline(always)]
pub fn line_add_u64(m: u64, mask: u64, p: u64, q: u64) -> u64 {
    p.wrapping_add(q).wrapping_sub(m) & mask
}
#[inline(always)]
pub fn line_sub_u64(m: u64, mask: u64, p: u64, q: u64) -> u64 {
    p.wrapping_sub(q).wrapping_add(m) & mask
}
#[inline(always)]
pub fn line_reflect_u64(m: u64, mask: u64, p: u64) -> u64 {
    m.wrapping_mul(2).wrapping_sub(p) & mask
}

#[inline]
pub fn wline_add(bits: u8, m: u64, a: u64, b: u64) -> u64 {
    if bits < 32 {
        line_add_u32(m as u32, (1u32 << bits) - 1, a as u32, b as u32) as u64
    } else if bits < 64 {
        line_add_u64(m, (1u64 << bits) - 1, a, b)
    } else {
        line_add_mod(m as i128, 1u128 << 64, a as i128, b as i128)
    }
}

#[inline]
pub fn wline_sub(bits: u8, m: u64, a: u64, b: u64) -> u64 {
    if bits < 32 {
        line_sub_u32(m as u32, (1u32 << bits) - 1, a as u32, b as u32) as u64
    } else if bits < 64 {
        line_sub_u64(m, (1u64 << bits) - 1, a, b)
    } else {
        line_sub_mod(m as i128, 1u128 << 64, a as i128, b as i128)
    }
}

#[inline]
pub fn wline_reflect(bits: u8, m: u64, a: u64) -> u64 {
    if bits < 32 {
        line_reflect_u32(m as u32, (1u32 << bits) - 1, a as u32) as u64
    } else if bits < 64 {
        line_reflect_u64(m, (1u64 << bits) - 1, a)
    } else {
        line_reflect_mod(m as i128, 1u128 << 64, a as i128)
    }
}

pub fn line_add_u32_n(m: u32, mask: u32, a: &[u32], b: &[u32], out: &mut [u32]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
        *o = line_add_u32(m, mask, x, y);
    }
}

pub fn line_sub_u32_n(m: u32, mask: u32, a: &[u32], b: &[u32], out: &mut [u32]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
        *o = line_sub_u32(m, mask, x, y);
    }
}

pub fn line_add_u64_n(m: u64, mask: u64, a: &[u64], b: &[u64], out: &mut [u64]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
        *o = line_add_u64(m, mask, x, y);
    }
}

pub fn line_sub_u64_n(m: u64, mask: u64, a: &[u64], b: &[u64], out: &mut [u64]) {
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
        *o = line_sub_u64(m, mask, x, y);
    }
}
