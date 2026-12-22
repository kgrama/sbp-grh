// SBP 4/8/16/32-bit Pure-Integer WebGPU Compute Shader Library (WGSL)
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// Strictly 4, 8, 16, and 32-bit presets only (0=SBP4, 1=SBP8, 2=SBP16, 3=SBP32).
// 100% pure integer WGSL: zero floating-point types, zero 64-bit types, zero 128-bit math.
// Mirrors sdk/wasm/sbp_wasm.c 1-to-1: P00-P00G, narrowed P06 scale_at(n, W),
// P07/P08 CSD shift-add ladders, and Layer 1 cylinders (N01-N08).

struct SbpFormat {
    width: u32,
    idx_bits: u32,
    lin_bits: u32,
    rdx: u32,
    mask: u32,
    msb: u32,
    one: u32,
    neg_one: u32,
    largest_pos: u32,
    pos_inf: u32,
    nan: u32,
}

struct SbpOpResult {
    word: u32,
    scale_factor: u32,
}

struct SbpDispatchParams {
    count: u32,
    preset: u32,
    arg0: u32,
    arg1: u32,
    arg2: u32,
    _pad0: u32,
    _pad1: u32,
    _pad2: u32,
}

@group(0) @binding(0) var<uniform> params: SbpDispatchParams;
@group(0) @binding(1) var<storage, read> in_a: array<u32>;
@group(0) @binding(2) var<storage, read> in_b: array<u32>;
@group(0) @binding(3) var<storage, read_write> out_w: array<u32>;
@group(0) @binding(4) var<storage, read_write> out_sf: array<u32>;

// ============================================================================
// 1. PURE u32/i32 HELPERS (ZERO 64-BIT, ZERO IEEE)
// ============================================================================

fn mask_bits(bits: u32) -> u32 {
    if (bits == 0u) { return 0u; }
    if (bits >= 32u) { return 0xFFFFFFFFu; }
    return (1u << bits) - 1u;
}

fn abs_i32(x: i32) -> u32 {
    if (x < 0) { return u32(-(x + 1)) + 1u; }
    return u32(x);
}

fn ceil_div_u32(num: u32, den: u32) -> u32 {
    if (num == 0u) { return 0u; }
    return 1u + (num - 1u) / den;
}

fn round_half_away_u32(num: u32, den: u32) -> u32 {
    let q = num / den;
    let r = num % den;
    if (r >= den - r) { return q + 1u; }
    return q;
}

// Unsigned 32x32 -> 64-bit product returned as vec2<u32>(lo, hi) using 16-bit limbs.
fn mul_u32_wide(a: u32, b: u32) -> vec2<u32> {
    let a0 = a & 0xFFFFu;
    let a1 = a >> 16u;
    let b0 = b & 0xFFFFu;
    let b1 = b >> 16u;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid0 = (p00 >> 16u) + (p01 & 0xFFFFu) + (p10 & 0xFFFFu);
    let lo = (p00 & 0xFFFFu) | ((mid0 & 0xFFFFu) << 16u);
    let hi = p11 + (p01 >> 16u) + (p10 >> 16u) + (mid0 >> 16u);
    return vec2<u32>(lo, hi);
}

// Exact arithmetic floor shift matching Rocq Z.shiftr (toward -infinity).
fn floor_shr_i32(v: i32, sh: i32) -> i32 {
    if (sh == 0) { return v; }
    if (sh < 0) { return bitcast<i32>(bitcast<u32>(v) << u32(-sh)); }
    if (sh >= 32) {
        if (v < 0) { return -1; }
        return 0;
    }
    let s = u32(sh);
    if (v >= 0) { return bitcast<i32>(bitcast<u32>(v) >> s); }
    return bitcast<i32>(~((~bitcast<u32>(v)) >> s));
}

// ============================================================================
// 2. PRESETS & WORD STRUCTURE (STRICTLY 4, 8, 16, 32-BIT)
// ============================================================================

fn sbp_make_format(preset: u32) -> SbpFormat {
    let idx = preset & 3u;
    var w: u32 = 32u;
    var ib: u32 = 9u;
    var lb: u32 = 23u;
    if (idx == 0u) { w = 4u; ib = 2u; lb = 2u; }
    else if (idx == 1u) { w = 8u; ib = 3u; lb = 5u; }
    else if (idx == 2u) { w = 16u; ib = 5u; lb = 11u; }
    let rdx = 1u << lb;
    let half = 1u << (ib - 1u);
    let quarter = 1u << (ib - 2u);
    let mask = mask_bits(w);
    let msb = 1u << (w - 1u);
    let one = (half + quarter) * rdx;
    return SbpFormat(w, ib, lb, rdx, mask, msb, one, mask - one, mask - 2u, mask - 1u, mask);
}

fn sbp_pack_word(f: SbpFormat, idx: u32, lin: u32) -> u32 {
    return ((idx << f.lin_bits) | (lin & (f.rdx - 1u))) & f.mask;
}

fn sbp_word_idx(f: SbpFormat, w: u32) -> u32 { return (w & f.mask) >> f.lin_bits; }
fn sbp_word_lin(f: SbpFormat, w: u32) -> u32 { return w & (f.rdx - 1u); }

fn sbp_classify(f: SbpFormat, w: u32) -> u32 {
    let c = w & f.mask;
    if (c == 0u) { return 0u; }
    if (c == 1u) { return 1u; }
    if (c == f.pos_inf) { return 4u; }
    if (c == f.nan) { return 5u; }
    if (c >= f.msb) { return 3u; }
    return 2u;
}

fn sbp_is_sentinel(f: SbpFormat, w: u32) -> bool {
    let k = sbp_classify(f, w);
    return k == 0u || k == 1u || k == 4u || k == 5u;
}

fn sbp_sign_by_position(f: SbpFormat, w: u32) -> bool {
    return (w & f.mask) >= f.msb;
}

fn sbp_neg(f: SbpFormat, w: u32) -> u32 {
    let c = w & f.mask;
    if (c == 0u || c == f.nan) { return c; }
    return f.mask - c;
}

// ============================================================================
// 3. CORE UNIT-OFFSET PRIMITIVES (P00E & P00F)
// ============================================================================

fn sbp_line_add_mod(m: u32, mask: u32, p: u32, q: u32) -> u32 { return (p + q - m) & mask; }
fn sbp_line_sub_mod(m: u32, mask: u32, p: u32, q: u32) -> u32 { return (p - q + m) & mask; }
fn sbp_line_reflect_mod(m: u32, mask: u32, p: u32) -> u32     { return (2u * m - p) & mask; }
fn sbp_wline_add(bits: u32, m: u32, a: u32, b: u32) -> u32    { return (a + b - m) & mask_bits(bits); }
fn sbp_wline_sub(bits: u32, m: u32, a: u32, b: u32) -> u32    { return (a - b + m) & mask_bits(bits); }
fn sbp_wline_reflect(bits: u32, m: u32, a: u32) -> u32        { return (2u * m - a) & mask_bits(bits); }

struct SbpDispStep {
    done: bool,
    word: u32,
    res_neg: bool,
    d_neg: bool,
    d_mag: u32,
}

struct SbpOffsetStep {
    done: bool,
    word: u32,
    res_neg: bool,
}

fn unit_pos_disp_parts(f: SbpFormat, w: u32) -> vec2<u32> {
    var pos = w;
    if (w < f.msb) { pos = sbp_neg(f, w); }
    let is_neg = pos < f.one;
    return vec2<u32>(select(0u, 1u, is_neg), select(pos - f.one, f.one - pos, is_neg));
}

fn unit_combine_disp(da: vec2<u32>, db: vec2<u32>, res_neg: bool) -> SbpDispStep {
    let da_neg = da.x != 0u;
    let db_neg = db.x != 0u;
    var d_neg = false;
    var d_mag: u32 = 0u;
    if (da_neg == db_neg) {
        d_neg = da_neg;
        d_mag = da.y + db.y; // fits in u32 since each <= quarter*rdx <= 2^30
    } else if (da.y >= db.y) {
        d_neg = da_neg;
        d_mag = da.y - db.y;
    } else {
        d_neg = db_neg;
        d_mag = db.y - da.y;
    }
    return SbpDispStep(false, 0u, res_neg, d_neg, d_mag);
}

fn unit_mul_step(f: SbpFormat, a: u32, b: u32) -> SbpDispStep {
    let A = a & f.mask;
    let B = b & f.mask;
    if (A == f.nan || B == f.nan) { return SbpDispStep(true, f.nan, false, false, 0u); }
    let a_inf = A == f.pos_inf || A == 1u;
    let b_inf = B == f.pos_inf || B == 1u;
    let a_z = A == 0u;
    let b_z = B == 0u;
    if ((a_z && b_inf) || (a_inf && b_z)) { return SbpDispStep(true, f.nan, false, false, 0u); }
    if (a_z || b_z) { return SbpDispStep(true, 0u, false, false, 0u); }
    if (a_inf || b_inf) {
        let res_neg = (A < f.msb) != (B < f.msb);
        return SbpDispStep(true, select(f.pos_inf, 1u, res_neg), false, false, 0u);
    }
    return unit_combine_disp(unit_pos_disp_parts(f, A), unit_pos_disp_parts(f, B), (A < f.msb) != (B < f.msb));
}

fn unit_div_step(f: SbpFormat, a: u32, b: u32) -> SbpDispStep {
    let A = a & f.mask;
    let B = b & f.mask;
    if (A == f.nan || B == f.nan) { return SbpDispStep(true, f.nan, false, false, 0u); }
    let a_inf = A == f.pos_inf || A == 1u;
    let b_inf = B == f.pos_inf || B == 1u;
    let a_z = A == 0u;
    let b_z = B == 0u;
    if ((a_z && b_z) || (a_inf && b_inf)) { return SbpDispStep(true, f.nan, false, false, 0u); }
    if (b_z) { return SbpDispStep(true, select(f.pos_inf, 1u, A < f.msb), false, false, 0u); }
    if (a_z || b_inf) { return SbpDispStep(true, 0u, false, false, 0u); }
    if (a_inf) {
        let res_neg = (A < f.msb) != (B < f.msb);
        return SbpDispStep(true, select(f.pos_inf, 1u, res_neg), false, false, 0u);
    }
    let db = unit_pos_disp_parts(f, B);
    return unit_combine_disp(unit_pos_disp_parts(f, A), vec2<u32>(1u - db.x, db.y), (A < f.msb) != (B < f.msb));
}

fn unit_finish_reb(f: SbpFormat, s: SbpDispStep) -> SbpOpResult {
    if (s.done) { return SbpOpResult(s.word, 1u); }
    let max_d = select(f.largest_pos - f.one, f.one - f.msb, s.d_neg);
    if (s.d_mag <= max_d) {
        let pos_w = select(f.one + s.d_mag, f.one - s.d_mag, s.d_neg);
        return SbpOpResult(select(pos_w, sbp_neg(f, pos_w), s.res_neg), 1u);
    }
    let k = ceil_div_u32(s.d_mag, max_d);
    let m_reb = round_half_away_u32(s.d_mag, k);
    let pos_w = select(f.one + m_reb, f.one - m_reb, s.d_neg);
    return SbpOpResult(select(pos_w, sbp_neg(f, pos_w), s.res_neg), k);
}

fn unit_finish_sat(f: SbpFormat, s: SbpDispStep, under_sat: u32, over_sat: u32) -> u32 {
    if (s.done) { return s.word; }
    let max_d = select(f.largest_pos - f.one, f.one - f.msb, s.d_neg);
    if (s.d_mag <= max_d) {
        let pos_w = select(f.one + s.d_mag, f.one - s.d_mag, s.d_neg);
        return select(pos_w, sbp_neg(f, pos_w), s.res_neg);
    }
    let pos_out = select(over_sat, under_sat, s.d_neg);
    return select(pos_out, sbp_neg(f, pos_out), s.res_neg);
}

fn sbp_unit_mul(f: SbpFormat, a: u32, b: u32) -> SbpOpResult { return unit_finish_reb(f, unit_mul_step(f, a, b)); }
fn sbp_unit_div(f: SbpFormat, a: u32, b: u32) -> SbpOpResult { return unit_finish_reb(f, unit_div_step(f, a, b)); }
fn sbp_unit_recip(f: SbpFormat, a: u32) -> SbpOpResult       { return unit_finish_reb(f, unit_div_step(f, f.one, a)); }
fn sbp_unit_mul_sat(f: SbpFormat, a: u32, b: u32, under_sat: u32, over_sat: u32) -> u32 { return unit_finish_sat(f, unit_mul_step(f, a, b), under_sat, over_sat); }
fn sbp_unit_div_sat(f: SbpFormat, a: u32, b: u32, under_sat: u32, over_sat: u32) -> u32 { return unit_finish_sat(f, unit_div_step(f, a, b), under_sat, over_sat); }
fn sbp_unit_recip_sat(f: SbpFormat, a: u32, under_sat: u32, over_sat: u32) -> u32       { return unit_finish_sat(f, unit_div_step(f, f.one, a), under_sat, over_sat); }

// Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (same_sign ^ carry)
fn log_offset_add_step(f: SbpFormat, a: u32, b: u32) -> SbpOffsetStep {
    let mask = f.mask;
    let A = a & mask;
    let B = b & mask;
    if (A == f.nan || B == f.nan) { return SbpOffsetStep(true, f.nan, false); }
    let a_inf = A == f.pos_inf || A == 1u;
    let b_inf = B == f.pos_inf || B == 1u;
    if (a_inf && b_inf) {
        if (A == B) { return SbpOffsetStep(true, A, false); }
        return SbpOffsetStep(true, f.nan, false);
    }
    if (a_inf) { return SbpOffsetStep(true, A, false); }
    if (b_inf) { return SbpOffsetStep(true, B, false); }
    if (A == 0u) { return SbpOffsetStep(true, B, false); }
    if (B == 0u) { return SbpOffsetStep(true, A, false); }

    let msb = f.msb;
    let sum = A + B;
    let carry = (sum < A) || (sum > mask);
    if (!carry && sum == mask) { return SbpOffsetStep(true, 0u, false); }
    let same_sign = ((A ^ B) & msb) == 0u;
    let cin = select(0u, 1u, same_sign != carry);
    let w = (sum - msb + cin) & mask;
    if (!same_sign) { return SbpOffsetStep(true, w, false); }
    let res_neg = A < msb;
    let in_range = select(w >= msb && w <= f.largest_pos, w >= 2u && w < msb, res_neg);
    if (in_range) { return SbpOffsetStep(true, w, res_neg); }
    return SbpOffsetStep(false, w, res_neg);
}

fn sbp_log_offset_add(f: SbpFormat, a: u32, b: u32) -> SbpOpResult {
    let s = log_offset_add_step(f, a, b);
    if (s.done) { return SbpOpResult(s.word, 1u); }
    let mp_neg = f.msb - 1u;
    let d_res = select(s.word - f.msb, mp_neg - s.word, s.res_neg) & f.mask;
    let max_d = f.largest_pos - f.msb;
    let k = 1u + (d_res - 1u) / max_d;
    let q = d_res / k;
    let r = d_res - q * k;
    let d_reb = q + select(0u, 1u, r >= k - r);
    let w_reb = select(f.msb + d_reb, mp_neg - d_reb, s.res_neg);
    return SbpOpResult(w_reb, k);
}

fn sbp_log_offset_sub(f: SbpFormat, a: u32, b: u32) -> SbpOpResult { return sbp_log_offset_add(f, a, sbp_neg(f, b)); }

fn sbp_log_offset_add_sat(f: SbpFormat, a: u32, b: u32) -> u32 {
    let s = log_offset_add_step(f, a, b);
    if (s.done) { return s.word; }
    return select(f.pos_inf, 1u, s.res_neg);
}

fn sbp_log_offset_sub_sat(f: SbpFormat, a: u32, b: u32) -> u32 { return sbp_log_offset_add_sat(f, a, sbp_neg(f, b)); }
fn sbp_log_offset_neg(f: SbpFormat, a: u32) -> u32                 { return sbp_neg(f, a); }

// ============================================================================
// 4. NARROWED P06 SCALES (scale_at(n, W)) & P07/P08 CSD SHIFT-ADD LADDERS
// ============================================================================

// BEGIN GENERATED P06/CSD TABLES (sdk/gen_tables.mjs — DO NOT EDIT)
const SBP_P06_SCALE_COUNT: u32 = 24u;
const P06_INT = array<u32, 24>(
    2u, 0u, 1u, 0u, 1u, 0u, 3u, 0u,
    1u, 0u, 1u, 0u, 3u, 0u, 1u, 0u,
    2u, 0u, 14u, 0u, 62u, 54u, 0u, 5u
);
const P06_FRAC32 = array<u32, 24>(
    0x13FD8124u, 0x7B30B2BBu, 0x71547652u, 0xB17217F7u,
    0x4584846Cu, 0xC9541CBDu, 0x5269E12Fu, 0x4D104D42u,
    0xA419C045u, 0x9C00300Au, 0x250D048Eu, 0x51AD0FF7u,
    0x2263C27Eu, 0x8BC54E61u, 0xD4E1D502u, 0x61FD965Au,
    0x9CCC8C05u, 0x11E451BAu, 0x4EE46BF9u, 0x041EE9EEu,
    0x1FDFB7CFu, 0xC1411F66u, 0x2DDB99F6u, 0x951CE80Au
);
const SBP_CSD_LADDER_COUNT: u32 = 22u;
const CSD_SH = array<i32, 242>(
    -1,4,6,15,17,24,27,30,32,
    1,6,8,10,12,17,18,20,23,25,26,30,32,
    0,2,6,7,9,14,17,22,25,28,30,
    0,2,5,8,10,12,14,19,22,25,26,31,
    -2,1,3,4,7,9,12,13,15,19,24,27,28,32,
    2,4,7,8,12,18,20,23,25,26,31,
    -1,2,3,6,11,13,15,18,26,30,32,
    1,3,6,18,20,29,31,
    0,3,6,8,12,15,16,22,25,28,31,
    2,4,7,10,12,15,16,20,29,
    -2,0,3,7,9,11,14,18,23,25,31,
    1,5,6,10,14,16,18,20,23,25,27,32,
    -1,3,5,6,8,11,15,19,21,23,24,31,
    1,3,7,15,17,20,21,23,26,27,30,31,
    -1,1,3,6,8,10,12,14,17,20,22,30,32,
    4,7,11,14,18,20,23,26,30,32,
    -4,-1,2,4,8,11,14,17,20,22,29,31,
    6,11,16,20,21,23,28,32,
    -6,-1,3,11,18,21,26,28,
    -6,-3,0,2,8,10,16,19,25,27,29,32,
    3,4,7,11,14,17,19,21,23,29,31,
    -2,-1,1,4,6,8,11,14,16,20,21,29,31
);
const CSD_SG = array<i32, 242>(
    1,1,1,-1,-1,1,1,1,1,
    1,-1,-1,1,-1,1,1,-1,1,1,1,-1,-1,
    1,1,1,1,-1,1,1,1,1,-1,-1,
    1,-1,1,1,1,1,1,1,-1,1,1,-1,
    1,-1,-1,-1,1,1,-1,-1,1,-1,1,1,1,-1,
    1,1,-1,-1,1,1,1,-1,-1,-1,1,
    1,-1,-1,1,1,-1,1,-1,1,1,1,
    1,1,-1,1,-1,1,1,
    1,1,1,1,1,-1,-1,1,1,1,-1,
    1,1,1,-1,-1,-1,-1,1,-1,
    1,-1,1,1,1,-1,1,-1,1,1,-1,
    1,1,1,-1,1,1,1,1,-1,1,-1,1,
    1,-1,-1,-1,1,-1,1,-1,-1,-1,-1,1,
    1,-1,1,-1,-1,1,1,-1,1,1,-1,-1,
    1,1,1,-1,1,-1,1,-1,1,1,-1,1,1,
    1,1,-1,1,1,1,1,-1,-1,-1,
    1,-1,1,1,-1,-1,1,1,-1,-1,-1,1,
    1,1,-1,-1,-1,1,-1,-1,
    1,-1,1,-1,-1,-1,-1,1,
    1,-1,-1,-1,1,1,1,1,-1,-1,1,-1,
    1,1,-1,-1,-1,-1,1,-1,1,-1,-1,
    1,1,-1,1,1,1,1,-1,1,-1,-1,1,1
);
const CSD_OFF = array<u32, 22>(
    0u, 9u, 22u, 33u, 45u, 59u, 70u, 81u,
    88u, 99u, 108u, 119u, 131u, 143u, 155u, 168u,
    178u, 190u, 198u, 206u, 218u, 229u
);
const CSD_LEN = array<u32, 22>(
    9u, 13u, 11u, 12u, 14u, 11u, 11u, 7u,
    11u, 9u, 11u, 12u, 12u, 12u, 13u, 10u,
    12u, 8u, 8u, 12u, 11u, 13u
);
// END GENERATED P06/CSD TABLES

fn sbp_csd_eval_disp(width: u32, ladder_id: u32, d: i32) -> i32 {
    if (d == 0 || ladder_id >= SBP_CSD_LADDER_COUNT) { return 0; }
    var w: i32 = 32;
    if (width == 4u || width == 8u || width == 16u || width == 32u) { w = i32(width); }
    let off = CSD_OFF[ladder_id];
    let len = CSD_LEN[ladder_id];
    var acc: i32 = 0;
    for (var i: u32 = 0u; i < len; i = i + 1u) {
        let sh = CSD_SH[off + i];
        if (sh > w) { continue; }
        let term = floor_shr_i32(d, sh);
        if (CSD_SG[off + i] < 0) { acc = acc - term; }
        else { acc = acc + term; }
    }
    return acc;
}

fn sbp_csd_rebase_word(f: SbpFormat, mirror: u32, ladder_id: u32, w: u32) -> u32 {
    let d = bitcast<i32>(w & f.mask) - bitcast<i32>(mirror);
    return bitcast<u32>(bitcast<i32>(mirror) + sbp_csd_eval_disp(f.width, ladder_id, d)) & f.mask;
}

// ============================================================================
// 5. LAYER 1: KLEIN, GRAY, POLAR, COMPLEX L_C, RCYL & CONVERSIONS (N01-N08)
// ============================================================================

fn sbp_klein_mirror(f: SbpFormat, w: u32, flip_sign: bool, flip_unit: bool) -> u32 {
    var c = w & f.mask;
    if (flip_sign) { c = c ^ f.mask; }
    if (flip_unit) { c = c ^ (f.msb - 1u); }
    return c;
}

fn sbp_gray_encode(x: u32) -> u32 { return x ^ (x >> 1u); }

fn sbp_gray_decode(g_in: u32) -> u32 {
    var g = g_in;
    var x = g;
    loop {
        g = g >> 1u;
        if (g == 0u) { break; }
        x = x ^ g;
    }
    return x;
}

fn sbp_gray_line_add(m: u32, ga: u32, gb: u32) -> u32 { return sbp_gray_encode(sbp_gray_decode(ga) + sbp_gray_decode(gb) - m); }
fn sbp_gray_line_sub(m: u32, ga: u32, gb: u32) -> u32 { return sbp_gray_encode(sbp_gray_decode(ga) - sbp_gray_decode(gb) + m); }

fn sbp_polar_pack(wr: u32, wt: u32, rho: u32, theta: u32) -> u32 { return ((rho & mask_bits(wr)) << wt) | (theta & mask_bits(wt)); }
fn sbp_polar_rho(wr: u32, wt: u32, w: u32) -> u32                 { return (w >> wt) & mask_bits(wr); }
fn sbp_polar_theta(wt: u32, w: u32) -> u32                        { return w & mask_bits(wt); }

fn sbp_polar_mul(wr: u32, wt: u32, w1: u32, w2: u32) -> u32 {
    let r1 = sbp_polar_rho(wr, wt, w1); let t1 = sbp_polar_theta(wt, w1);
    let r2 = sbp_polar_rho(wr, wt, w2); let t2 = sbp_polar_theta(wt, w2);
    return sbp_polar_pack(wr, wt, sbp_wline_add(wr, 1u << (wr - 1u), r1, r2), sbp_wline_add(wt, 0u, t1, t2));
}
fn sbp_polar_div(wr: u32, wt: u32, w1: u32, w2: u32) -> u32 {
    let r1 = sbp_polar_rho(wr, wt, w1); let t1 = sbp_polar_theta(wt, w1);
    let r2 = sbp_polar_rho(wr, wt, w2); let t2 = sbp_polar_theta(wt, w2);
    return sbp_polar_pack(wr, wt, sbp_wline_sub(wr, 1u << (wr - 1u), r1, r2), sbp_wline_sub(wt, 0u, t1, t2));
}
fn sbp_polar_add(wr: u32, wt: u32, w1: u32, w2: u32) -> u32 {
    return sbp_polar_pack(wr, wt, sbp_wline_add(wr, 0u, sbp_polar_rho(wr, wt, w1), sbp_polar_rho(wr, wt, w2)), sbp_wline_add(wt, 0u, sbp_polar_theta(wt, w1), sbp_polar_theta(wt, w2)));
}
fn sbp_polar_sub(wr: u32, wt: u32, w1: u32, w2: u32) -> u32 {
    return sbp_polar_pack(wr, wt, sbp_wline_sub(wr, 0u, sbp_polar_rho(wr, wt, w1), sbp_polar_rho(wr, wt, w2)), sbp_wline_sub(wt, 0u, sbp_polar_theta(wt, w1), sbp_polar_theta(wt, w2)));
}
fn sbp_polar_conj(wr: u32, wt: u32, w: u32) -> u32  { return sbp_polar_pack(wr, wt, sbp_polar_rho(wr, wt, w), sbp_wline_reflect(wt, 0u, sbp_polar_theta(wt, w))); }
fn sbp_polar_recip(wr: u32, wt: u32, w: u32) -> u32 { return sbp_polar_pack(wr, wt, sbp_wline_reflect(wr, 1u << (wr - 1u), sbp_polar_rho(wr, wt, w)), sbp_wline_reflect(wt, 0u, sbp_polar_theta(wt, w))); }
fn sbp_polar_neg(wr: u32, wt: u32, w: u32) -> u32   { return sbp_polar_pack(wr, wt, sbp_polar_rho(wr, wt, w), sbp_polar_theta(wt, w) ^ (1u << (wt - 1u))); }
fn sbp_polar_rot90(wr: u32, wt: u32, w: u32) -> u32 { return sbp_polar_pack(wr, wt, sbp_polar_rho(wr, wt, w), sbp_wline_add(wt, 0u, sbp_polar_theta(wt, w), 1u << (wt - 2u))); }

fn sbp_cx_recip(wr: u32, wt: u32, w: u32) -> u32 { let m = mask_bits(wr + wt); return (w & m) ^ m; }
fn sbp_cx_conj(wr: u32, wt: u32, w: u32) -> u32  { return (w & mask_bits(wr + wt)) ^ mask_bits(wt); }
fn sbp_cx_rad(wr: u32, wt: u32, w: u32) -> u32   { return (w & mask_bits(wr + wt)) ^ (mask_bits(wr) << wt); }
fn sbp_cx_neg(wr: u32, wt: u32, w: u32) -> u32   { return (w & mask_bits(wr + wt)) ^ (1u << (wt - 1u)); }
fn sbp_cx_imag(wr: u32, wt: u32, w: u32) -> u32  { return (w & mask_bits(wr + wt)) ^ mask_bits(wt - 1u); }
fn sbp_cx_rot90(wr: u32, wt: u32, w: u32) -> u32 { return sbp_polar_rot90(wr, wt, w); }

fn sbp_rcyl_pack(wr: u32, wt: u32, wb: u32, rho: u32, theta: u32, beta: u32) -> u32 {
    return ((((rho & mask_bits(wr)) << wt) | (theta & mask_bits(wt))) << wb) | (beta & mask_bits(wb));
}
fn sbp_rcyl_rho(wr: u32, wt: u32, wb: u32, q: u32) -> u32   { return (q >> (wt + wb)) & mask_bits(wr); }
fn sbp_rcyl_theta(wt: u32, wb: u32, q: u32) -> u32          { return (q >> wb) & mask_bits(wt); }
fn sbp_rcyl_beta(wb: u32, q: u32) -> u32                    { return q & mask_bits(wb); }

fn sbp_sentinel2_neg(s: u32) -> u32 {
    let v = s & 3u;
    if (v == 0u || v == 3u) { return v; }
    return 3u - v;
}

fn sbp_convert_format(from: SbpFormat, to: SbpFormat, w: u32, under_sat: u32, over_sat: u32) -> u32 {
    let cls = sbp_classify(from, w);
    if (cls == 0u) { return 0u; }
    if (cls == 1u) { return 1u; }
    if (cls == 4u) { return to.pos_inf; }
    if (cls == 5u) { return to.nan; }
    let neg = cls == 2u;
    let pos_w = select(w & from.mask, sbp_neg(from, w), neg);
    let d_neg = pos_w < from.one;
    let d_mag = select(pos_w - from.one, from.one - pos_w, d_neg);
    var mag_to: u32 = 0u;
    var ovf = false;
    if (to.lin_bits >= from.lin_bits) {
        let sh = to.lin_bits - from.lin_bits;
        mag_to = d_mag << sh;
        if (sh > 0u && (mag_to >> sh) != d_mag) { ovf = true; }
    } else {
        let sh = from.lin_bits - to.lin_bits;
        mag_to = round_half_away_u32(d_mag, 1u << sh);
    }
    let max_d = select(to.largest_pos - to.one, to.one - to.msb, d_neg);
    if (ovf || mag_to > max_d) {
        let pos_out = select(over_sat, under_sat, d_neg);
        return select(pos_out, sbp_neg(to, pos_out), neg);
    }
    let pos_w_to = select(to.one + mag_to, to.one - mag_to, d_neg);
    return select(pos_w_to, sbp_neg(to, pos_w_to), neg);
}

fn sbp_convert_offset_format(from: SbpFormat, to: SbpFormat, w: u32) -> u32 {
    let cls = sbp_classify(from, w);
    if (cls == 0u) { return 0u; }
    if (cls == 1u) { return 1u; }
    if (cls == 4u) { return to.pos_inf; }
    if (cls == 5u) { return to.nan; }
    let neg = cls == 2u;
    let c = w & from.mask;
    let d = select(c - from.msb, (from.msb - 1u) - c, neg);
    var d_to: u32 = 0u;
    var ovf = false;
    if (to.lin_bits >= from.lin_bits) {
        let sh = to.lin_bits - from.lin_bits;
        d_to = d << sh;
        if (sh > 0u && (d_to >> sh) != d) { ovf = true; }
    } else {
        let sh = from.lin_bits - to.lin_bits;
        d_to = round_half_away_u32(d, 1u << sh);
    }
    let max_d = to.largest_pos - to.msb;
    if (ovf || d_to > max_d) { return select(to.pos_inf, 1u, neg); }
    return select(to.msb + d_to, (to.msb - 1u) - d_to, neg);
}

// ============================================================================
// 6. WEBGPU @compute KERNELS
// ============================================================================

@compute @workgroup_size(64)
fn k_line_add_mod(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    out_w[i] = sbp_line_add_mod(params.arg0, params.arg1, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_line_sub_mod(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    out_w[i] = sbp_line_sub_mod(params.arg0, params.arg1, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_unit_mul_sat(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let under_sat = select(0u, f.pos_inf, params.arg0 != 0u);
    let over_sat = select(f.pos_inf, 0u, params.arg0 != 0u);
    out_w[i] = sbp_unit_mul_sat(f, in_a[i], in_b[i], under_sat, over_sat);
}

@compute @workgroup_size(64)
fn k_unit_mul(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let r = sbp_unit_mul(f, in_a[i], in_b[i]);
    out_w[i] = r.word;
    out_sf[i] = r.scale_factor;
}

@compute @workgroup_size(64)
fn k_log_offset_add_sat(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = sbp_log_offset_add_sat(f, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_log_offset_add(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let r = sbp_log_offset_add(f, in_a[i], in_b[i]);
    out_w[i] = r.word;
    out_sf[i] = r.scale_factor;
}

@compute @workgroup_size(64)
fn k_polar_mul(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    out_w[i] = sbp_polar_mul(params.arg0, params.arg1, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_csd_rebase(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = sbp_csd_rebase_word(f, params.arg0, params.arg1, in_a[i]);
}

@compute @workgroup_size(64)
fn k_p06_rebase(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = sbp_p06_rebase_word(f, params.arg0, params.arg1, in_a[i]);
}
