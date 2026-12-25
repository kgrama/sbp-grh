/*
 * SBP 4-to-64-bit Number System SDK — C++17 Operator-Overloaded Wrapper (sbp.hpp)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Wraps sdk/c/sbp.h with auto-rebasing & format-aligning value types `sbp::Word` and `sbp::Polar`:
 *   a + b  -> P00F virtual sign-mirror offset sum (vadd, auto-rebasing)
 *   a - b  -> P00F virtual sign-mirror offset diff (vadd, auto-rebasing)
 *   a * b  -> P00F geometric 1.0-mirror product (auto-rebasing)
 *   a / b  -> P00F geometric 1.0-mirror quotient (auto-rebasing)
 *   -a     -> sentinel-safe sign-mirror negation (sbp_neg)
 *   ~a     -> geometric reciprocal (auto-rebasing)
 */
#ifndef SBP_HPP
#define SBP_HPP

#include "sbp.h"

namespace sbp {

inline bool same_format_scale(const sbp_format_t &f1, const sbp_format_t &f2) {
    return f1.width == f2.width &&
           f1.idx_bits == f2.idx_bits &&
           f1.base.scale_num * f2.base.scale_den == f2.base.scale_num * f1.base.scale_den;
}

inline sbp_format_t choose_wider_format(const sbp_format_t &f1, const sbp_format_t &f2) {
    if (f1.width != f2.width) return f1.width > f2.width ? f1 : f2;
    sbp_i128 a1 = f1.base.scale_num < 0 ? -f1.base.scale_num : f1.base.scale_num;
    sbp_i128 a2 = f2.base.scale_num < 0 ? -f2.base.scale_num : f2.base.scale_num;
    return (a1 * f2.base.scale_den * (sbp_i128)f1.quarter >= a2 * f1.base.scale_den * (sbp_i128)f2.quarter) ? f1 : f2;
}

struct Word {
    sbp_format_t fmt;
    uint64_t bits;

    Word(const sbp_format_t &f, uint64_t w) : fmt(f), bits(w & f.mask) {}

    Word operator+(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_offset_format, cf, a, b);
        sbp_op_result_t r = sbp_log_offset_add(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator-(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_offset_format, cf, a, b);
        sbp_op_result_t r = sbp_log_offset_sub(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator*(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_format, cf, a, b);
        sbp_op_result_t r = sbp_unit_mul(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator/(const Word &rhs) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, sbp_convert_format, cf, a, b);
        sbp_op_result_t r = sbp_unit_div(&cf, a, b);
        return Word(r.fmt, r.word);
    }
    Word operator-() const { return Word(fmt, sbp_neg(&fmt, bits)); }
    Word operator~() const {
        sbp_op_result_t r = sbp_unit_recip(&fmt, bits);
        return Word(r.fmt, r.word);
    }
    Word recip() const { return ~(*this); }
    Word gray() const  { return Word(fmt, sbp_gray_encode(bits)); }

    /** Geometric-domain equality (aligns via sbp_convert_format around 1.0). */
    bool equals_geo(const Word &rhs) const {
        return equals_with(rhs, sbp_convert_format);
    }
    /** Virtual sign-mirror offset equality (aligns via sbp_convert_offset_format around MSB). */
    bool equals_offset(const Word &rhs) const {
        return equals_with(rhs, sbp_convert_offset_format);
    }
    /** Geometric-domain equality (alias for equals_geo). */
    bool operator==(const Word &rhs) const { return equals_geo(rhs); }
    bool operator!=(const Word &rhs) const { return !equals_geo(rhs); }

    sbp_word_t raw_word() const { return sbp_w_make(&fmt, bits); }
    static Word from_raw(const sbp_word_t &w) { return Word(*sbp_fmt_get(w.fmt_id), w.bits); }
    static Word from_steps(const sbp_format_t &f, int64_t k) { return from_raw(sbp_w_from_steps(&f, k)); }

private:
    using ConvertFn = uint64_t (*)(const sbp_format_t *, const sbp_format_t *, uint64_t);
    bool equals_with(const Word &rhs, ConvertFn convert) const {
        sbp_format_t cf; uint64_t a, b;
        align_pair(rhs, convert, cf, a, b);
        return a == b;
    }
    void align_pair(const Word &rhs, ConvertFn convert, sbp_format_t &cf, uint64_t &a, uint64_t &b) const {
        if (same_format_scale(fmt, rhs.fmt)) {
            cf = fmt; a = bits; b = rhs.bits;
            return;
        }
        cf = choose_wider_format(fmt, rhs.fmt);
        a = same_format_scale(fmt, cf) ? bits : convert(&fmt, &cf, bits);
        b = same_format_scale(rhs.fmt, cf) ? rhs.bits : convert(&rhs.fmt, &cf, rhs.bits);
    }
};

struct Polar {
    uint8_t wr, wt;
    uint64_t bits;

    Polar(uint8_t wr_, uint8_t wt_, uint64_t w)
        : wr(wr_), wt(wt_), bits(w & ((wr_ + wt_ >= 64) ? UINT64_MAX : ((1ULL << (wr_ + wt_)) - 1ULL))) {}
    static Polar from(uint8_t wr_, uint8_t wt_, uint64_t rho, uint64_t theta) {
        return Polar(wr_, wt_, sbp_polar_pack(wr_, wt_, rho, theta));
    }

    Polar operator*(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_mul(wr, wt, bits, rhs.bits)); }
    Polar operator/(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_div(wr, wt, bits, rhs.bits)); }
    Polar operator+(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_add(wr, wt, bits, rhs.bits)); }
    Polar operator-(const Polar &rhs) const { return Polar(wr, wt, sbp_polar_sub(wr, wt, bits, rhs.bits)); }
    Polar operator-() const                 { return Polar(wr, wt, sbp_polar_neg(wr, wt, bits)); }
    Polar operator~() const                 { return Polar(wr, wt, sbp_polar_conj(wr, wt, bits)); }
    Polar recip() const                     { return Polar(wr, wt, sbp_polar_recip(wr, wt, bits)); }
    Polar rot90() const                     { return Polar(wr, wt, sbp_polar_rot90(wr, wt, bits)); }

    bool operator==(const Polar &rhs) const { return bits == rhs.bits && wr == rhs.wr && wt == rhs.wt; }
    bool operator!=(const Polar &rhs) const { return !(*this == rhs); }
};

struct Complex {
    uint8_t wr, wt;
    uint64_t bits;

    Complex(uint8_t wr_, uint8_t wt_, uint64_t w)
        : wr(wr_), wt(wt_), bits(w & (((uint8_t)(wr_ + wt_) >= 64) ? UINT64_MAX : ((1ULL << (wr_ + wt_)) - 1ULL))) {}
    static Complex from(uint8_t wr_, uint8_t wt_, uint64_t rho, uint64_t theta) {
        return Complex(wr_, wt_, sbp_polar_pack(wr_, wt_, rho, theta));
    }
    Complex recip() const      { return Complex(wr, wt, sbp_cx_recip(wr, wt, bits)); }
    Complex conj() const       { return Complex(wr, wt, sbp_cx_conj(wr, wt, bits)); }
    Complex rad() const        { return Complex(wr, wt, sbp_cx_rad(wr, wt, bits)); }
    Complex neg() const        { return Complex(wr, wt, sbp_cx_neg(wr, wt, bits)); }
    Complex imag() const       { return Complex(wr, wt, sbp_cx_imag(wr, wt, bits)); }
    Complex rot90() const      { return Complex(wr, wt, sbp_cx_rot90(wr, wt, bits)); }
    Complex spiral_step() const{ return Complex(wr, wt, sbp_n07_cx_spiral_step(wr, wt, bits)); }
    Complex gray_recip() const { return Complex(wr, wt, sbp_n07_cx_gray_recip(wr, wt, bits)); }
    bool is_disk() const       { return sbp_n07_cx_is_disk(wr, wt, bits); }
    bool is_exterior() const   { return sbp_n07_cx_is_exterior(wr, wt, bits); }
    bool is_sentinel() const   { return sbp_n07_cx_is_sentinel(wr, wt, bits); }
    bool operator==(const Complex &rhs) const { return bits == rhs.bits && wr == rhs.wr && wt == rhs.wt; }
    bool operator!=(const Complex &rhs) const { return !(*this == rhs); }
};

struct Mat2 {
    sbp_mat2_t raw;
    Mat2(const Word &m11, const Word &m12, const Word &m21, const Word &m22)
        : raw{m11.raw_word(), m12.raw_word(), m21.raw_word(), m22.raw_word()} {}
    explicit Mat2(sbp_mat2_t r) : raw(r) {}
    Mat2 operator*(const Mat2 &rhs) const { return Mat2(sbp_n13_mat2_mul(raw, rhs.raw)); }
    Word det() const                       { return Word::from_raw(sbp_n13_mat2_det(raw)); }
    Word trace() const                     { return Word::from_raw(sbp_n13_mat2_trace(raw)); }
    Word euler_poly(const Word &z) const   { return Word::from_raw(sbp_n13_mat2_euler_poly(raw, z.raw_word())); }
    sbp_metric2_t gram() const             { return sbp_n17a_mat2_gram(raw); }
    Mat2 adj() const                       { return Mat2(sbp_n17a_lat_adj(raw)); }
    Word frob_norm_sq() const              { return Word::from_raw(sbp_n31_mat2_frob_norm_sq(raw)); }
    uint8_t rank_mod(const Word &p) const  { return sbp_n31_mat2_rank_mod(p.raw_word(), raw); }
    Word fp_image_size(const Word &p) const{ return Word::from_raw(sbp_n31_mat2_fp_image_size(p.raw_word(), raw)); }
    sbp_rat_t mobius(const Word &num, const Word &den) const { return sbp_n32_mat2_mobius(raw, num.raw_word(), den.raw_word()); }
};

struct EisInt {
    sbp_eis_t raw;
    EisInt(const Word &a, const Word &b) : raw{a.raw_word(), b.raw_word()} {}
    explicit EisInt(sbp_eis_t r) : raw(r) {}
    EisInt operator*(const EisInt &rhs) const { return EisInt(sbp_n21a_eis_mul(raw, rhs.raw)); }
    EisInt conj() const                       { return EisInt(sbp_n21a_eis_conj(raw)); }
    bool is_unit() const                      { return sbp_n21a_eis_is_unit(raw); }
    Word norm() const {
        return Word::from_raw(sbp_w_add(sbp_w_sub(sbp_w_mul(raw.a, raw.a), sbp_w_mul(raw.a, raw.b)), sbp_w_mul(raw.b, raw.b)));
    }
};

struct Metric2 {
    sbp_metric2_t raw;
    Metric2(const Word &g11, const Word &g12, const Word &g22)
        : raw{g11.raw_word(), g12.raw_word(), g22.raw_word()} {}
    explicit Metric2(sbp_metric2_t r) : raw(r) {}
    bool pos_def() const                                      { return sbp_n33_m2_pos_def(raw); }
    Word eval(sbp_vec2_t v, sbp_vec2_t w) const               { return Word::from_raw(sbp_n33_m2_eval(raw, v, w)); }
    sbp_vec2_t flat(sbp_vec2_t v) const                       { return sbp_n33_m2_flat(raw, v); }
    sbp_vec2_t adj_sharp(sbp_vec2_t a) const                  { return sbp_n33_m2_adj_sharp(raw, a); }
    Word contract_num(const Metric2 &t) const                 { return Word::from_raw(sbp_n33_m2_contract_num(raw, t.raw)); }
    Metric2 pullback(const Mat2 &J) const                     { return Metric2(sbp_n33_m2_pullback(J.raw, raw)); }
};

namespace lines {
using ::sbp_w_make;
using ::sbp_w_zero;
using ::sbp_w_one;
using ::sbp_w_neg_one;
using ::sbp_w_step;
using ::sbp_w_nan;
using ::sbp_w_add;
using ::sbp_w_sub;
using ::sbp_w_mul;
using ::sbp_w_div;
using ::sbp_w_neg;
using ::sbp_w_recip;
using ::sbp_w_is_zero;
using ::sbp_w_is_pos;
using ::sbp_w_is_neg;
using ::sbp_w_is_finite;
using ::sbp_w_cmp;
using ::sbp_w_abs;
using ::sbp_w_scale_nat;
using ::sbp_w_from_steps;
using ::sbp_w_divmod;
using ::sbp_w_mod_euc;
using ::sbp_w_ring_mul;
using ::sbp_w_ring_mul_mod;
using ::sbp_w_ring_pow;
using ::sbp_w_ring_pow_mod;
using ::sbp_w_sdiv;
using ::sbp_w_srem;
using ::sbp_w_gcd;
using ::sbp_w_mod_inverse;
using ::sbp_n01_not_sign;
using ::sbp_n01_not_mult;
using ::sbp_n01_not_msb;
using ::sbp_n01_disp2;
using ::sbp_n01_chamber2;
using ::sbp_n01_quarter_shift;
using ::sbp_n01_signed_word;
using ::sbp_n01_of_signed_word;
using ::sbp_n02_is_disk;
using ::sbp_n02_is_exterior;
using ::sbp_n02_rad_recip;
using ::sbp_n02_scalar_to_rho;
using ::sbp_n03_phase_rot90;
using ::sbp_n03_phase_conj;
using ::sbp_n03_phase_neg;
using ::sbp_n03_phase_imag;
using ::sbp_n03_phase_disp2;
using ::sbp_n04_gray_not_sign;
using ::sbp_n04_gray_not_mult;
using ::sbp_n04_gray_not_msb;
using ::sbp_n04_gray_circle_step_xor;
using ::sbp_n05_lerp;
using ::sbp_n05_crebase;
using ::sbp_n05_mobius_u_to_r;
using ::sbp_n06_not_rebase;
using ::sbp_n06_is_fine;
using ::sbp_n06_is_coarse;
using ::sbp_n06_rebase_compose;
using ::sbp_n06_rebase_ratio;
using ::sbp_n07_cx_spiral_step;
using ::sbp_n07_cx_gray_recip;
using ::sbp_n07_cx_is_disk;
using ::sbp_n07_cx_is_exterior;
using ::sbp_n07_cx_is_sentinel;
using ::sbp_n08_sent_neg;
using ::sbp_n08_sent_add;
using ::sbp_n08_sent_mul;
using ::sbp_n08_sent_recip;
using ::sbp_n08_sent_embed;
using ::sbp_n08_sent_project;
using ::sbp_n09_radial_decay;
using ::sbp_n09a_spf;
using ::sbp_n09a_is_prime;
using ::sbp_n09a_sieve_coprime;
using ::sbp_n09b_sbp_riemann_sum;
using ::sbp_n10_phase_osc_polar;
using ::sbp_n11_gauss_kernel;
using ::sbp_n11_gauss_time_mirror;
using ::sbp_n12_qleg_neg_one;
using ::sbp_n12_binom;
using ::sbp_n13_sdiv;
using ::sbp_n13_srem;
using ::sbp_n13_mat2_mul;
using ::sbp_n13_mat2_det;
using ::sbp_n13_mat2_trace;
using ::sbp_n13_kuttaka_mat;
using ::sbp_n13_mat2_euler_poly;
using ::sbp_n13b_gcf_eval;
using ::sbp_n13c_ram_exp_pade;
using ::sbp_n13d_cubic_kuttaka_step;
using ::sbp_n13d_padovan;
using ::sbp_n13e_dtuple_step;
using ::sbp_n13f_coprime_part;
using ::sbp_n13f_coprime_lift;
using ::sbp_n14_divisor_count;
using ::sbp_n14_divisor_sum;
using ::sbp_n15_chebyshev_lcm;
using ::sbp_n15_chebyshev_theta_primorial;
using ::sbp_n15_von_mangoldt_sbp;
using ::sbp_n16_is_squarefree;
using ::sbp_n16_rad_product;
using ::sbp_n17a_mat2_gram;
using ::sbp_n17a_lat_adj;
using ::sbp_n17a_hecke_neighbour;
using ::sbp_n18_geom_sum;
using ::sbp_n18_quad_eval_hom;
using ::sbp_n19_frob_pow;
using ::sbp_n19_hensel_inv_step;
using ::sbp_n19_hensel_sqrt_step;
using ::sbp_n20_affine_mat;
using ::sbp_n20_coboundary;
using ::sbp_n20a_cup_1_1;
using ::sbp_n20a_norm_sum;
using ::sbp_n21_sigma_pow;
using ::sbp_n21_uhp_cusp_steps;
using ::sbp_n21a_eis_mul;
using ::sbp_n21a_eis_conj;
using ::sbp_n21a_eis_is_unit;
using ::sbp_n21a_eis_parity_fwd;
using ::sbp_n21a_eis_parity_inv;
using ::sbp_n22_walsh_char;
using ::sbp_n22_hadamard_sequency;
using ::sbp_n23_idele_norm;
using ::sbp_n23_idele_inv;
using ::sbp_n24_spec_mirror;
using ::sbp_n24_spec_quad_sum;
using ::sbp_n24_idele_even;
using ::sbp_n25_ray_norm2;
using ::sbp_n25_abel_sum_parts;
using ::sbp_n26_chi5_polar;
using ::sbp_n26_chi5_reim;
using ::sbp_n26_chi5_partial_sum;
using ::sbp_n27_disc_diff;
using ::sbp_n27_cayley_u;
using ::sbp_n28_pell_norm;
using ::sbp_n28_pell_mul;
using ::sbp_n28_sinh_offset;
using ::sbp_n28_lambert_tanh_cf;
using ::sbp_n28b_ram_atanh_cf;
using ::sbp_n28b_ram_ln_ratio;
using ::sbp_n29_pythag_triple;
using ::sbp_n29_curve_genus;
using ::sbp_n29_stereo_circle;
using ::sbp_n29_stereo_hyp;
using ::sbp_n30_ec_j_inv;
using ::sbp_n30_ec_on_curve;
using ::sbp_n30_ec_add_mod;
using ::sbp_n30_agm_geo;
using ::sbp_n30a_family_a_curve;
using ::sbp_n31_mat2_frob_norm_sq;
using ::sbp_n31_mat2_rank_mod;
using ::sbp_n31_mat2_fp_image_size;
using ::sbp_n32_dual_reading_step;
using ::sbp_n32_geo_reading_step;
using ::sbp_n32_lin_solver_step;
using ::sbp_n32_mat2_mobius;
using ::sbp_n32_dff_switch_step;
using ::sbp_n33_m2_pos_def;
using ::sbp_n33_m2_eval;
using ::sbp_n33_m2_flat;
using ::sbp_n33_m2_adj_sharp;
using ::sbp_n33_m2_contract_num;
using ::sbp_n33_m2_pullback;
using ::sbp_n33_einstein_4d_trace;
} // namespace lines

} // namespace sbp

#endif /* SBP_HPP */
