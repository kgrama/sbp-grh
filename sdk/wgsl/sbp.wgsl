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

// ============================================================================
// 7. PURE-SBP-WORD u32/i32 N01-N33 LINE FUNCTIONS & COMPUTE KERNELS (P00F-ONLY)
// ============================================================================

fn popcount_u32(x_in: u32) -> u32 {
    var x = x_in;
    var c: u32 = 0u;
    loop {
        if (x == 0u) { break; }
        x = x & (x - 1u);
        c = c + 1u;
    }
    return c;
}

fn floor_div_i32(num_in: i32, den_in: i32) -> i32 {
    var num = num_in;
    var den = den_in;
    if (den < 0) { num = -num; den = -den; }
    if (num >= 0) { return num / den; }
    return -((-num + den - 1) / den);
}

fn w_zero(f: SbpFormat) -> u32    { return 0u; }
fn w_one(f: SbpFormat) -> u32     { return f.one; }
fn w_neg_one(f: SbpFormat) -> u32 { return f.neg_one; }
fn w_step(f: SbpFormat) -> u32    { return f.msb + 1u; }
fn w_nan(f: SbpFormat) -> u32     { return f.nan; }

fn w_add(f: SbpFormat, a: u32, b: u32) -> u32 { return sbp_log_offset_add(f, a, b).word; }
fn w_sub(f: SbpFormat, a: u32, b: u32) -> u32 { return sbp_log_offset_sub(f, a, b).word; }
fn w_mul(f: SbpFormat, a: u32, b: u32) -> u32 { return sbp_unit_mul(f, a, b).word; }
fn w_div(f: SbpFormat, a: u32, b: u32) -> u32 { return sbp_unit_div(f, a, b).word; }
fn w_neg(f: SbpFormat, a: u32) -> u32         { return sbp_neg(f, a); }
fn w_recip(f: SbpFormat, a: u32) -> u32       { return sbp_unit_recip(f, a).word; }

fn w_is_zero(f: SbpFormat, a: u32) -> bool { return sbp_classify(f, a) == 0u; }
fn w_is_pos(f: SbpFormat, a: u32) -> bool  { return sbp_classify(f, a) == 3u; }
fn w_is_neg(f: SbpFormat, a: u32) -> bool  { return sbp_classify(f, a) == 2u; }
fn w_is_finite(f: SbpFormat, a: u32) -> bool {
    let c = sbp_classify(f, a);
    return c == 0u || c == 2u || c == 3u;
}

fn wl_to_step(f: SbpFormat, a: u32) -> i32 {
    let c = sbp_classify(f, a);
    let v = a & f.mask;
    if (c == 3u) { return bitcast<i32>(sbp_wline_sub(f.width, 0u, v, f.msb)); }
    if (c == 2u) { return -bitcast<i32>(sbp_wline_sub(f.width, 0u, f.msb - 1u, v)); }
    return 0;
}

fn wl_from_step(f: SbpFormat, k: i32) -> u32 {
    if (k == 0) { return 0u; }
    if (k > 0) { return sbp_wline_add(f.width, 0u, f.msb, u32(k)); }
    return sbp_wline_sub(f.width, 0u, f.msb - 1u, abs_i32(k));
}

fn wl_mod_euc_i32(a: i32, m: i32) -> i32 {
    let r = a % m;
    if (r < 0) { return r + m; }
    return r;
}

fn wl_sdiv_i32(a: i32, b: i32) -> i32 {
    if (b == 0) { return 0; }
    if (b > 0) { return floor_div_i32(2 * a + b, 2 * b); }
    return -floor_div_i32(2 * a - b, -2 * b);
}

fn w_cmp(f: SbpFormat, a: u32, b: u32) -> i32 {
    let ca = sbp_classify(f, a);
    let cb = sbp_classify(f, b);
    if (ca == 5u || cb == 5u) { return 0; }
    if (ca != cb) {
        var ra: i32 = 0; var rb: i32 = 0;
        if (ca == 1u) { ra = -2; } else if (ca == 2u) { ra = -1; } else if (ca == 3u) { ra = 1; } else if (ca == 4u) { ra = 2; }
        if (cb == 1u) { rb = -2; } else if (cb == 2u) { rb = -1; } else if (cb == 3u) { rb = 1; } else if (cb == 4u) { rb = 2; }
        if (ra < rb) { return -1; }
        return 1;
    }
    let va = a & f.mask; let vb = b & f.mask;
    if (va < vb) { return -1; }
    if (va > vb) { return 1; }
    return 0;
}

fn w_abs(f: SbpFormat, a: u32) -> u32 {
    let c = sbp_classify(f, a);
    if (c == 2u || c == 1u) { return w_neg(f, a); }
    return a & f.mask;
}

fn w_scale_nat(f: SbpFormat, a: u32, n: u32) -> u32 {
    if (n == 0u || w_is_zero(f, a)) { return 0u; }
    if (n == 1u) { return a & f.mask; }
    return wl_from_step(f, wl_to_step(f, a) * i32(n));
}

fn w_from_steps(f: SbpFormat, k: i32) -> u32 { return wl_from_step(f, k); }

struct SbpWDiv {
    q: u32,
    r: u32,
}

fn w_divmod_pos(f: SbpFormat, a: u32, b: u32) -> SbpWDiv {
    if (!w_is_finite(f, a) || !w_is_pos(f, b)) { return SbpWDiv(0u, 0u); }
    let x = wl_to_step(f, a);
    let y = wl_to_step(f, b);
    if (y <= 0) { return SbpWDiv(0u, 0u); }
    let q = floor_div_i32(x, y);
    let r = x - q * y;
    return SbpWDiv(wl_from_step(f, q), wl_from_step(f, r));
}

fn w_divmod(f: SbpFormat, a: u32, b: u32) -> SbpWDiv { return w_divmod_pos(f, a, b); }

fn w_mod_euc(f: SbpFormat, a: u32, m: u32) -> u32 {
    if (!w_is_finite(f, a) || !w_is_pos(f, m)) { return 0u; }
    let mv = wl_to_step(f, m);
    if (mv <= 0) { return 0u; }
    return wl_from_step(f, wl_mod_euc_i32(wl_to_step(f, a), mv));
}

fn w_ring_mul(f: SbpFormat, a: u32, b: u32) -> u32 {
    if (!w_is_finite(f, a) || !w_is_finite(f, b)) { return f.nan; }
    return wl_from_step(f, wl_to_step(f, a) * wl_to_step(f, b));
}

fn w_ring_mul_mod(f: SbpFormat, a: u32, b: u32, m: u32) -> u32 {
    if (!w_is_pos(f, m)) { return 0u; }
    let mv = wl_to_step(f, m);
    if (mv <= 0) { return 0u; }
    let xv = u32(wl_mod_euc_i32(wl_to_step(f, a), mv));
    let yv = u32(wl_mod_euc_i32(wl_to_step(f, b), mv));
    let pr = mul_u32_wide(xv, yv);
    var rem = pr.y % u32(mv);
    for (var i: i32 = 31; i >= 0; i = i - 1) {
        let top = (rem >> 31u) != 0u;
        rem = (rem << 1u) | ((pr.x >> u32(i)) & 1u);
        if (top || rem >= u32(mv)) { rem = rem - u32(mv); }
    }
    return wl_from_step(f, i32(rem));
}

fn w_ring_pow_mod(f: SbpFormat, base: u32, exp_w: u32, m: u32) -> u32 {
    if (!w_is_pos(f, m)) { return 0u; }
    let mv = wl_to_step(f, m);
    if (mv <= 0) { return 0u; }
    var res = wl_from_step(f, 1 % mv);
    var cur = wl_from_step(f, wl_mod_euc_i32(wl_to_step(f, base), mv));
    var e = abs_i32(wl_to_step(f, exp_w));
    loop {
        if (e == 0u) { break; }
        if ((e & 1u) != 0u) { res = w_ring_mul_mod(f, res, cur, m); }
        e = e >> 1u;
        if (e != 0u) { cur = w_ring_mul_mod(f, cur, cur, m); }
    }
    return res;
}

fn w_sdiv(f: SbpFormat, a: u32, b: u32) -> u32 {
    if (w_is_zero(f, b) || !w_is_finite(f, a) || !w_is_finite(f, b)) { return 0u; }
    return wl_from_step(f, wl_sdiv_i32(wl_to_step(f, a), wl_to_step(f, b)));
}

fn w_srem(f: SbpFormat, a: u32, b: u32) -> u32 {
    if (w_is_zero(f, b) || !w_is_finite(f, a) || !w_is_finite(f, b)) { return 0u; }
    let x = wl_to_step(f, a);
    let y = wl_to_step(f, b);
    return wl_from_step(f, x - wl_sdiv_i32(x, y) * y);
}

fn w_gcd(f: SbpFormat, a: u32, b: u32) -> u32 {
    var x = abs_i32(wl_to_step(f, a));
    var y = abs_i32(wl_to_step(f, b));
    loop {
        if (y == 0u) { break; }
        let t = x % y;
        x = y;
        y = t;
    }
    return wl_from_step(f, i32(x));
}

fn wl_radical(f: SbpFormat, n: u32) -> u32 {
    var x = wl_to_step(f, n);
    if (x <= 1) { return w_step(f); }
    var rad: i32 = 1;
    var d: i32 = 2;
    loop {
        if (d > x / d) { break; }
        if (x % d == 0) {
            rad = rad * d;
            loop {
                if (x % d != 0) { break; }
                x = x / d;
            }
        }
        d = d + 1;
    }
    if (x > 1) { rad = rad * x; }
    return wl_from_step(f, rad);
}

fn wl_von_mangoldt_base(f: SbpFormat, n: u32) -> u32 {
    var x = wl_to_step(f, n);
    if (x <= 1) { return w_step(f); }
    var d: i32 = 2;
    loop {
        if (d > x / d) { break; }
        if (x % d == 0) {
            loop {
                if (x % d != 0) { break; }
                x = x / d;
            }
            if (x == 1) { return wl_from_step(f, d); }
            return w_step(f);
        }
        d = d + 1;
    }
    return wl_from_step(f, x);
}

// N01: Sign Mirror & Signed Word Bijection
fn n01_not_sign(f: SbpFormat, c: u32) -> u32 { return (c & f.mask) ^ f.mask; }
fn n01_not_mult(f: SbpFormat, c: u32) -> u32 { return (c & f.mask) ^ (f.msb - 1u); }
fn n01_not_msb(f: SbpFormat, c: u32) -> u32  { return (c & f.mask) ^ f.msb; }
fn n01_disp2(f: SbpFormat, c: u32) -> SbpOpResult { return sbp_log_offset_add(f, c, c); }
fn n01_chamber2(f: SbpFormat, c: u32) -> u32 { if (f.width < 2u) { return 0u; } return ((c & f.mask) >> (f.width - 2u)) & 3u; }
fn n01_quarter_shift(f: SbpFormat, c: u32) -> u32 {
    if (f.width < 2u) { return 0u; }
    return sbp_wline_add(f.width, 0u, c & f.mask, 1u << (f.width - 2u));
}
fn n01_signed_word(f: SbpFormat, c: u32) -> u32 {
    let v = c & f.mask;
    if (v < f.msb) { return v; }
    let mag_off = sbp_wline_sub(f.width, 0u, v, f.msb);
    return w_add(f, f.msb + mag_off, w_step(f));
}
fn n01_of_signed_word(f: SbpFormat, k: u32) -> u32 {
    if (w_is_neg(f, k)) { return k & f.mask; }
    let adj = w_sub(f, k, w_step(f));
    return (adj & f.mask) | f.msb;
}

// N02 / N03 / N04 / N05 / N06 / N07
fn n02_is_disk(f: SbpFormat, r: u32) -> bool     { return w_is_pos(f, r) && w_cmp(f, r, w_one(f)) < 0; }
fn n02_is_exterior(f: SbpFormat, r: u32) -> bool { return w_is_pos(f, r) && w_cmp(f, r, w_one(f)) >= 0; }
fn n02_rad_recip(f: SbpFormat, r: u32) -> SbpOpResult { return sbp_unit_recip(f, r); }
fn n02_scalar_to_rho(f: SbpFormat, wv: u32) -> u32 {
    if (f.width < 2u) { return 0u; }
    return sbp_wline_sub(f.width, 0u, wv & f.mask, 1u << (f.width - 2u));
}
fn n03_phase_rot90(f: SbpFormat, t: u32) -> u32 { return n01_quarter_shift(f, t); }
fn n03_phase_conj(f: SbpFormat, t: u32) -> u32  { return n01_not_sign(f, t); }
fn n03_phase_neg(f: SbpFormat, t: u32) -> u32   { return n01_not_msb(f, t); }
fn n03_phase_imag(f: SbpFormat, t: u32) -> u32  { return n01_not_mult(f, t); }
fn n04_gray_not_sign(f: SbpFormat, g: u32) -> u32 { if (f.width < 1u) { return 0u; } return (g & f.mask) ^ f.msb; }
fn n04_gray_not_mult(f: SbpFormat, g: u32) -> u32 { if (f.width < 2u) { return 0u; } return (g & f.mask) ^ (1u << (f.width - 2u)); }
fn n04_gray_not_msb(f: SbpFormat, g: u32) -> u32  { if (f.width < 2u) { return 0u; } return (g & f.mask) ^ (f.msb | (1u << (f.width - 2u))); }
fn n05_crebase(f: SbpFormat, m: u32, x: u32, num: u32, den: u32) -> SbpOpResult {
    if (w_is_zero(f, den)) { return SbpOpResult(m & f.mask, 1u); }
    return sbp_log_offset_add(f, m, w_div(f, w_mul(f, w_sub(f, x, m), num), den));
}
fn n05_lerp(f: SbpFormat, a: u32, b: u32, num: u32, den: u32) -> SbpOpResult { return n05_crebase(f, a, b, num, den); }
fn n06_rebase_compose(f: SbpFormat, b1: u32, b2: u32) -> SbpOpResult { return sbp_unit_mul(f, b1, b2); }
fn n06_rebase_ratio(f: SbpFormat, b1: u32, b2: u32) -> SbpOpResult   { return sbp_unit_div(f, b1, b2); }
fn n07_cx_spiral_step(wr: u32, wt: u32, w: u32) -> u32 { return sbp_wline_add(wr + wt, 0u, w, 1u); }
fn n07_cx_gray_recip(wr: u32, wt: u32, g: u32) -> u32  { let w = wr + wt; if (w < 1u) { return 0u; } return (g & mask_bits(w)) ^ (1u << (w - 1u)); }

// N08: 2-Bit Sentinel Algebra
fn n08_sent_neg(s: u32) -> u32 { return sbp_sentinel2_neg(s & 3u); }
fn n08_sent_add(a: u32, b: u32) -> u32 {
    let x = a & 3u; let y = b & 3u;
    if (x == 3u || y == 3u) { return 3u; }
    if (x == 0u) { return y; }
    if (y == 0u) { return x; }
    if (x == y) { return x; }
    return 3u;
}
fn n08_sent_mul(a: u32, b: u32) -> u32 {
    let x = a & 3u; let y = b & 3u;
    if (x == 3u || y == 3u) { return 3u; }
    if (x == 0u && y == 0u) { return 0u; }
    if (x == 0u || y == 0u) { return 3u; }
    if (x == y) { return 2u; }
    return 1u;
}
fn n08_sent_recip(s: u32) -> u32 {
    let v = s & 3u;
    if (v == 0u) { return 2u; }
    if (v == 1u || v == 2u) { return 0u; }
    return 3u;
}

// N09 / N09a / N10 / N11
fn n09_radial_decay_word(f: SbpFormat, log_word: u32, sn: u32, sd: u32) -> SbpOpResult {
    if (w_is_zero(f, sd) || !w_is_pos(f, log_word)) { return SbpOpResult(f.nan, 1u); }
    if (w_cmp(f, sn, sd) == 0) { return sbp_unit_recip(f, log_word); }
    if (w_is_zero(f, sn)) { return SbpOpResult(f.one, 1u); }
    if (w_cmp(f, sn, w_neg(f, sd)) == 0) { return SbpOpResult(log_word & f.mask, 1u); }
    let inv = w_recip(f, log_word);
    let one = w_one(f);
    let d_inv = w_sub(f, inv, one);
    let scaled = w_sdiv(f, w_ring_mul(f, d_inv, sn), sd);
    return sbp_log_offset_add(f, one, scaled);
}

fn n09a_spf(f: SbpFormat, n: u32) -> u32 {
    let step = w_step(f);
    if (!w_is_pos(f, n)) { return 0u; }
    if (w_cmp(f, n, step) == 0) { return step; }
    var d = w_add(f, step, step);
    for (var i: u32 = 0u; i < 256u; i = i + 1u) {
        if (w_cmp(f, w_ring_mul(f, d, d), n) > 0) { break; }
        if (w_is_zero(f, w_mod_euc(f, n, d))) { return d; }
        d = w_add(f, d, step);
    }
    return n & f.mask;
}
fn n09a_is_prime(f: SbpFormat, n: u32) -> bool {
    let step = w_step(f);
    let two = w_add(f, step, step);
    return w_cmp(f, n, two) >= 0 && w_cmp(f, n09a_spf(f, n), n) == 0;
}

fn n10_phase_osc_polar(f: SbpFormat, rho_disp: u32, sn: u32, sd: u32, tn: u32, td: u32) -> vec2<u32> {
    let dr = select(0u, w_sdiv(f, w_ring_mul(f, rho_disp, sn), sd), !w_is_zero(f, sd));
    let dt = select(0u, w_sdiv(f, w_ring_mul(f, rho_disp, tn), td), !w_is_zero(f, td));
    return vec2<u32>(w_sub(f, w_one(f), dr), w_neg(f, dt));
}

// N12-N16: Quadratic, Kuttaka, Divisor, Von Mangoldt, Radical
fn n12_qleg(f: SbpFormat, p: u32, n: u32) -> u32 {
    let step = w_step(f);
    let two = w_add(f, step, step);
    if (w_cmp(f, p, two) <= 0) { return 0u; }
    let r = w_mod_euc(f, n, p);
    if (w_is_zero(f, r)) { return 0u; }
    let half_pm1 = w_divmod_pos(f, w_sub(f, p, step), two).q;
    if (w_cmp(f, w_ring_pow_mod(f, r, half_pm1, p), step) == 0) { return f.one; }
    return f.neg_one;
}
fn n13_sdiv(f: SbpFormat, a: u32, b: u32) -> u32 { return w_sdiv(f, a, b); }
fn n13_srem(f: SbpFormat, a: u32, b: u32) -> u32 { return w_srem(f, a, b); }
fn n13_kuttaka_gcd(f: SbpFormat, a: u32, b: u32) -> u32 { return w_gcd(f, a, b); }
fn n15_von_mangoldt_sbp(f: SbpFormat, base_log_word: u32, n: u32) -> u32 {
    if (w_cmp(f, wl_von_mangoldt_base(f, n), w_step(f)) > 0) { return base_log_word & f.mask; }
    return f.one;
}
fn n16_radical(f: SbpFormat, n: u32) -> u32 { return wl_radical(f, n); }

// N17-N33: Lattice, Hensel, Cohomology, Eisenstein, Walsh, Ray, Chi5, Pell, Curve, AGM, Shtuka, Solver, Tensor
fn n19_hensel_inv_step(f: SbpFormat, a: u32, u: u32, m_sq: u32) -> u32 {
    let step = w_step(f);
    let two = w_add(f, step, step);
    return w_mod_euc(f, w_ring_mul(f, u, w_sub(f, two, w_ring_mul(f, a, u))), m_sq);
}
fn n20_coboundary(f: SbpFormat, m: u32, chi_g: u32, u: u32) -> u32 {
    return w_mod_euc(f, w_ring_mul(f, w_sub(f, chi_g, w_step(f)), u), m);
}
fn n21_eisenstein_norm(f: SbpFormat, a: u32, b: u32) -> u32 {
    return w_add(f, w_sub(f, w_mul(f, a, a), w_mul(f, a, b)), w_mul(f, b, b));
}
fn n22_walsh_char(f: SbpFormat, k: u32, x: u32) -> u32 {
    if ((popcount_u32((k & x) & f.mask) & 1u) != 0u) { return f.neg_one; }
    return f.one;
}
fn n22_hadamard_sequency(f: SbpFormat, k: u32, x: u32) -> u32 {
    return n22_walsh_char(f, sbp_gray_encode(k & f.mask), x);
}
fn n23_idele_norm_word2(f: SbpFormat, arch: u32, f0: u32, f1: u32) -> SbpOpResult {
    let p_res = sbp_unit_mul(f, f0, f1);
    let q_res = sbp_unit_div(f, arch, p_res.word);
    return SbpOpResult(q_res.word, p_res.scale_factor * q_res.scale_factor);
}
fn n24_idele_even_word(f: SbpFormat, w: u32) -> SbpOpResult {
    return sbp_log_offset_add(f, w, sbp_neg(f, w));
}
fn n25_ray_norm2_word(f: SbpFormat, lr: u32, li: u32) -> SbpOpResult {
    let r2 = sbp_unit_mul(f, lr, lr);
    let i2 = sbp_unit_mul(f, li, li);
    let sum = sbp_log_offset_add(f, r2.word, i2.word);
    return SbpOpResult(sum.word, r2.scale_factor * i2.scale_factor * sum.scale_factor);
}
fn n28_pell_norm(f: SbpFormat, d: u32, p: u32, q: u32) -> u32 {
    return w_sub(f, w_mul(f, p, p), w_mul(f, d, w_mul(f, q, q)));
}
fn n28_sinh_offset_word(f: SbpFormat, w: u32) -> SbpOpResult {
    let inv = sbp_unit_recip(f, w);
    let diff = sbp_log_offset_sub(f, w, inv.word);
    return SbpOpResult(diff.word, inv.scale_factor * diff.scale_factor);
}
fn n29_curve_genus(f: SbpFormat, d: u32) -> u32 {
    let step = w_step(f);
    let two = w_add(f, step, step);
    if (w_cmp(f, d, step) < 0) { return 0u; }
    return w_divmod_pos(f, w_ring_mul(f, w_sub(f, d, step), w_sub(f, d, two)), two).q;
}
fn n30_agm_geo_sbp(f: SbpFormat, a: u32, b: u32) -> u32 {
    if (!w_is_pos(f, a) || !w_is_pos(f, b)) { return f.nan; }
    let prod_pos = sbp_wline_add(f.width, f.one, a & f.mask, b & f.mask);
    let d = bitcast<i32>(sbp_wline_sub(f.width, 0u, prod_pos, f.one));
    return (f.one + bitcast<u32>(floor_div_i32(d, 2))) & f.mask;
}
fn n31_mat2_rank_mod(f: SbpFormat, p: u32, a: u32, b: u32, c: u32, d: u32) -> u32 {
    if (w_cmp(f, p, w_step(f)) <= 0) { return 0u; }
    if (w_is_zero(f, w_mod_euc(f, a, p)) && w_is_zero(f, w_mod_euc(f, b, p)) &&
        w_is_zero(f, w_mod_euc(f, c, p)) && w_is_zero(f, w_mod_euc(f, d, p))) { return 0u; }
    let det = w_sub(f, w_ring_mul(f, a, d), w_ring_mul(f, b, c));
    if (w_is_zero(f, w_mod_euc(f, det, p))) { return 1u; }
    return 2u;
}
fn n32_dual_reading_step_word(f: SbpFormat, state: u32, target: u32) -> SbpOpResult {
    let res = sbp_log_offset_sub(f, target, state);
    let out = sbp_log_offset_add(f, state, res.word);
    return SbpOpResult(out.word, res.scale_factor * out.scale_factor);
}
fn n32_geo_reading_step_word(f: SbpFormat, state: u32, target: u32) -> SbpOpResult {
    let ratio = sbp_unit_div(f, target, state);
    let out = sbp_unit_mul(f, state, ratio.word);
    return SbpOpResult(out.word, ratio.scale_factor * out.scale_factor);
}
fn n33_m2_pos_def(f: SbpFormat, g11: u32, g12: u32, g22: u32) -> bool {
    if (!w_is_pos(f, g11)) { return false; }
    return w_is_pos(f, w_sub(f, w_mul(f, g11, g22), w_mul(f, g12, g12)));
}
fn n33_einstein_4d_trace(f: SbpFormat, r: u32, lam: u32) -> u32 {
    return w_sub(f, w_scale_nat(f, lam, 4u), r);
}

// Batched @compute kernels for N01-N33 pure-SBP-word lines
@compute @workgroup_size(64)
fn k_n01_quarter_shift(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = n01_quarter_shift(f, in_a[i]);
}

@compute @workgroup_size(64)
fn k_n08_sent_add(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    out_w[i] = n08_sent_add(in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_n08_sent_mul(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    out_w[i] = n08_sent_mul(in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_n09_radial_decay(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let r = n09_radial_decay_word(f, in_a[i], params.arg0, params.arg1);
    out_w[i] = r.word;
    out_sf[i] = r.scale_factor;
}

@compute @workgroup_size(64)
fn k_n10_phase_osc_polar(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let step = w_step(f);
    let rt = n10_phase_osc_polar(f, in_a[i], in_b[i], step, params.arg0, step);
    out_w[i] = rt.x;
    out_sf[i] = rt.y;
}

@compute @workgroup_size(64)
fn k_n12_qleg(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = n12_qleg(f, params.arg0, in_a[i]);
}

@compute @workgroup_size(64)
fn k_n13_srem(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = n13_srem(f, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_n16_radical(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = n16_radical(f, in_a[i]);
}

@compute @workgroup_size(64)
fn k_n21_eisenstein_norm(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = n21_eisenstein_norm(f, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_n22_walsh_char(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = n22_walsh_char(f, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_n30_agm_geo(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    out_w[i] = n30_agm_geo_sbp(f, in_a[i], in_b[i]);
}

@compute @workgroup_size(64)
fn k_n25_ray_norm2_word(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let r = n25_ray_norm2_word(f, in_a[i], in_b[i]);
    out_w[i] = r.word;
    out_sf[i] = r.scale_factor;
}

@compute @workgroup_size(64)
fn k_n32_dual_reading_word(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let r = n32_dual_reading_step_word(f, in_a[i], in_b[i]);
    out_w[i] = r.word;
    out_sf[i] = r.scale_factor;
}

@compute @workgroup_size(64)
fn k_n32_geo_reading_word(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x; if (i >= params.count) { return; }
    let f = sbp_make_format(params.preset);
    let r = n32_geo_reading_step_word(f, in_a[i], in_b[i]);
    out_w[i] = r.word;
    out_sf[i] = r.scale_factor;
}
