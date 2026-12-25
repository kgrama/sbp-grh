/*
 * SBP 4-to-64-bit Pure-SBP-Word N01-N33 Lines API (C11 / C++17 compatible)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Every N01-N33 operation takes and returns SBP words (sbp_word_t) and computes
 * strictly via P00F two-reading word primitives (unit_mul/div/recip,
 * log_offset_add/sub, sbp_neg, classify, convert_format, convert_offset_format).
 * ZERO raw integer offset decoding, ZERO IEEE floating-point types or ops.
 */
#ifndef SBP_LINES_H
#define SBP_LINES_H

#ifndef SBP_H
#include "sbp.h"
#endif

/* Compact 16-byte SBP word value type carrying registered preset/format id + bits */
typedef struct {
    uint16_t fmt_id;
    uint64_t bits;
} sbp_word_t;

/* Thread-safe format/preset id registry (0..6 = base-e SBP_4..SBP_64, 7+ = interned/rebased) */
uint16_t            sbp_fmt_intern(const sbp_format_t *fmt);
const sbp_format_t *sbp_fmt_get(uint16_t fmt_id);
static inline sbp_word_t sbp_w_make_id(uint16_t fmt_id, uint64_t bits) {
    sbp_word_t w = { fmt_id, bits };
    return w;
}

/* All composite line value types hold SBP words (zero IEEE, zero raw integer payloads) */
typedef struct { sbp_word_t q; sbp_word_t r; } sbp_wdiv_t;
typedef struct { sbp_word_t num; sbp_word_t den; } sbp_rat_t;
typedef struct { sbp_word_t m11; sbp_word_t m12; sbp_word_t m21; sbp_word_t m22; } sbp_mat2_t;
typedef struct { sbp_word_t a; sbp_word_t b; sbp_word_t c; } sbp_triple_t;
typedef struct { sbp_word_t a; sbp_word_t b; } sbp_eis_t;
typedef struct { sbp_word_t i; sbp_word_t j; bool odd; } sbp_eis_parity_t;
typedef struct { bool is_zero; uint64_t theta; } sbp_chi5_polar_t;
typedef struct { sbp_word_t re; sbp_word_t im; } sbp_chi5_reim_t;
typedef struct { bool inf; sbp_word_t x; sbp_word_t y; } sbp_ec_pt_t;
typedef struct { sbp_word_t num; sbp_word_t den; bool is_nonlinear; } sbp_dff_step_t;
typedef struct { sbp_word_t g11; sbp_word_t g12; sbp_word_t g22; } sbp_metric2_t;
typedef struct { sbp_word_t v1; sbp_word_t v2; } sbp_vec2_t;

/* Core P00F SBP-word combinators (zero offset decoding) */
sbp_word_t sbp_w_make(const sbp_format_t *fmt, uint64_t bits);
sbp_word_t sbp_w_zero(const sbp_format_t *fmt);
sbp_word_t sbp_w_one(const sbp_format_t *fmt);
sbp_word_t sbp_w_neg_one(const sbp_format_t *fmt);
sbp_word_t sbp_w_step(const sbp_format_t *fmt);
sbp_word_t sbp_w_nan(const sbp_format_t *fmt);
sbp_word_t sbp_w_add(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_sub(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_mul(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_div(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_neg(sbp_word_t a);
sbp_word_t sbp_w_recip(sbp_word_t a);
bool       sbp_w_is_zero(sbp_word_t a);
bool       sbp_w_is_pos(sbp_word_t a);
bool       sbp_w_is_neg(sbp_word_t a);
bool       sbp_w_is_finite(sbp_word_t a);
int8_t     sbp_w_cmp(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_abs(sbp_word_t a);
sbp_word_t sbp_w_scale_nat(sbp_word_t a, uint64_t n);
sbp_word_t sbp_w_from_steps(const sbp_format_t *fmt, int64_t k);
sbp_wdiv_t sbp_w_divmod(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_mod_euc(sbp_word_t a, sbp_word_t m);
sbp_word_t sbp_w_ring_mul(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_ring_mul_mod(sbp_word_t a, sbp_word_t b, sbp_word_t m);
sbp_word_t sbp_w_ring_pow(sbp_word_t base, uint64_t exp);
sbp_word_t sbp_w_ring_pow_mod(sbp_word_t base, sbp_word_t exp_w, sbp_word_t m);
sbp_word_t sbp_w_sdiv(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_srem(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_w_gcd(sbp_word_t a, sbp_word_t b);
bool       sbp_w_mod_inverse(sbp_word_t a, sbp_word_t m, sbp_word_t *out);

/* N01: Sign Mirror Line & Signed Word Bijection */
sbp_word_t sbp_n01_not_sign(sbp_word_t c);
sbp_word_t sbp_n01_not_mult(sbp_word_t c);
sbp_word_t sbp_n01_not_msb(sbp_word_t c);
sbp_word_t sbp_n01_disp2(sbp_word_t c);
uint8_t    sbp_n01_chamber2(sbp_word_t c);
sbp_word_t sbp_n01_quarter_shift(sbp_word_t c);
sbp_word_t sbp_n01_signed_word(sbp_word_t c);
sbp_word_t sbp_n01_of_signed_word(sbp_word_t k);

/* N02: Radial Log Line */
bool       sbp_n02_is_disk(sbp_word_t r);
bool       sbp_n02_is_exterior(sbp_word_t r);
sbp_word_t sbp_n02_rad_recip(sbp_word_t r);
sbp_word_t sbp_n02_scalar_to_rho(sbp_word_t w);

/* N03: Phase Circle Line */
sbp_word_t sbp_n03_phase_rot90(sbp_word_t t);
sbp_word_t sbp_n03_phase_conj(sbp_word_t t);
sbp_word_t sbp_n03_phase_neg(sbp_word_t t);
sbp_word_t sbp_n03_phase_imag(sbp_word_t t);
sbp_word_t sbp_n03_phase_disp2(sbp_word_t t);

/* N04: Gray Line */
sbp_word_t sbp_n04_gray_not_sign(sbp_word_t g);
sbp_word_t sbp_n04_gray_not_mult(sbp_word_t g);
sbp_word_t sbp_n04_gray_not_msb(sbp_word_t g);
sbp_word_t sbp_n04_gray_circle_step_xor(sbp_word_t t);

/* N05: Base-Independent Mirror & Mobius Line */
sbp_word_t sbp_n05_lerp(sbp_word_t a, sbp_word_t b, sbp_word_t num, sbp_word_t den);
sbp_word_t sbp_n05_crebase(sbp_word_t M, sbp_word_t x, sbp_word_t num, sbp_word_t den);
sbp_rat_t  sbp_n05_mobius_u_to_r(sbp_word_t u);

/* N06: Rebase Line */
sbp_word_t sbp_n06_not_rebase(sbp_word_t b);
bool       sbp_n06_is_fine(sbp_word_t b);
bool       sbp_n06_is_coarse(sbp_word_t b);
sbp_word_t sbp_n06_rebase_compose(sbp_word_t b1, sbp_word_t b2);
sbp_word_t sbp_n06_rebase_ratio(sbp_word_t b1, sbp_word_t b2);

/* N07: Complex Line (single-word packed SBP Complex) */
uint64_t sbp_n07_cx_spiral_step(uint8_t Wr, uint8_t Wt, uint64_t w);
uint64_t sbp_n07_cx_gray_recip(uint8_t Wr, uint8_t Wt, uint64_t g);
bool     sbp_n07_cx_is_disk(uint8_t Wr, uint8_t Wt, uint64_t w);
bool     sbp_n07_cx_is_exterior(uint8_t Wr, uint8_t Wt, uint64_t w);
bool     sbp_n07_cx_is_sentinel(uint8_t Wr, uint8_t Wt, uint64_t w);

/* N08: Complete 2-Bit Sentinel Algebra */
uint8_t    sbp_n08_sent_neg(uint8_t s);
uint8_t    sbp_n08_sent_add(uint8_t a, uint8_t b);
uint8_t    sbp_n08_sent_mul(uint8_t a, uint8_t b);
uint8_t    sbp_n08_sent_recip(uint8_t s);
sbp_word_t sbp_n08_sent_embed(const sbp_format_t *fmt, uint8_t s);
int8_t     sbp_n08_sent_project(sbp_word_t w);

/* N09 / N09a / N09b: Radial Decay, Prime Sieve & Offset Sum */
sbp_word_t sbp_n09_radial_decay(sbp_word_t log_word, sbp_word_t sn, sbp_word_t sd);
sbp_word_t sbp_n09a_spf(sbp_word_t n);
bool       sbp_n09a_is_prime(sbp_word_t n);
bool       sbp_n09a_sieve_coprime(const sbp_word_t *primes, size_t len, sbp_word_t n);
sbp_word_t sbp_n09b_sbp_riemann_sum(const sbp_format_t *fmt, const sbp_word_t *words, size_t len);

/* N10: Phase Oscillation Line (radial SBP word + phase SBP word) */
sbp_vec2_t sbp_n10_phase_osc_polar(const sbp_format_t *fmt, sbp_word_t rho_disp,
                                   sbp_word_t sn, sbp_word_t sd, sbp_word_t tn, sbp_word_t td);

/* N11: Gaussian Line */
sbp_word_t sbp_n11_gauss_kernel(sbp_word_t t_num, sbp_word_t t_den, sbp_word_t d);
sbp_rat_t  sbp_n11_gauss_time_mirror(sbp_word_t t_num, sbp_word_t t_den);

/* N12: Quadratic Line */
sbp_word_t sbp_n12_qleg_neg_one(sbp_word_t p);
sbp_word_t sbp_n12_binom(sbp_word_t n, sbp_word_t k);

/* N13 / N13a-N13f: Signed Kuttaka, GCF, Pade, Cubic & d-Tuple, Coprime Lift */
sbp_word_t   sbp_n13_sdiv(sbp_word_t a, sbp_word_t b);
sbp_word_t   sbp_n13_srem(sbp_word_t a, sbp_word_t b);
sbp_mat2_t   sbp_n13_mat2_mul(sbp_mat2_t A, sbp_mat2_t B);
sbp_word_t   sbp_n13_mat2_det(sbp_mat2_t A);
sbp_word_t   sbp_n13_mat2_trace(sbp_mat2_t A);
sbp_mat2_t   sbp_n13_kuttaka_mat(sbp_word_t q);
sbp_word_t   sbp_n13_mat2_euler_poly(sbp_mat2_t A, sbp_word_t z);
sbp_rat_t    sbp_n13b_gcf_eval(const sbp_word_t *a, const sbp_word_t *b, size_t k);
sbp_rat_t    sbp_n13c_ram_exp_pade(sbp_word_t u, sbp_word_t v, size_t k);
sbp_triple_t sbp_n13d_cubic_kuttaka_step(sbp_word_t a, sbp_word_t b, sbp_word_t c);
sbp_word_t   sbp_n13d_padovan(const sbp_format_t *fmt, size_t k);
void         sbp_n13e_dtuple_step(sbp_word_t *t, size_t d);
sbp_word_t   sbp_n13f_coprime_part(sbp_word_t f, sbp_word_t M);
sbp_word_t   sbp_n13f_coprime_lift(sbp_word_t n, sbp_word_t f, sbp_word_t M);

/* N14: Divisor Convolution Line */
sbp_word_t sbp_n14_divisor_count(sbp_word_t n);
sbp_word_t sbp_n14_divisor_sum(sbp_word_t n);

/* N15: Von Mangoldt & Chebyshev Line */
sbp_word_t sbp_n15_chebyshev_lcm(sbp_word_t X);
sbp_word_t sbp_n15_chebyshev_theta_primorial(sbp_word_t X);
sbp_word_t sbp_n15_von_mangoldt_sbp(sbp_word_t base_log_word, sbp_word_t n);

/* N16: Radical Line */
bool       sbp_n16_is_squarefree(sbp_word_t n);
sbp_word_t sbp_n16_rad_product(sbp_word_t a, sbp_word_t b, sbp_word_t c);

/* N17 / N17a: Lattice Covolume & Hecke Neighbours */
sbp_metric2_t sbp_n17a_mat2_gram(sbp_mat2_t A);
sbp_mat2_t    sbp_n17a_lat_adj(sbp_mat2_t A);
sbp_mat2_t    sbp_n17a_hecke_neighbour(sbp_word_t p, sbp_word_t idx);

/* N18: Liouville Line */
sbp_word_t sbp_n18_geom_sum(size_t n_steps, sbp_word_t x, sbp_word_t y);
sbp_word_t sbp_n18_quad_eval_hom(sbp_word_t a, sbp_word_t b, sbp_word_t c, sbp_word_t p, sbp_word_t q);

/* N19: Residue & Hensel Lifting Line */
sbp_word_t sbp_n19_frob_pow(sbp_word_t p, sbp_word_t a, sbp_word_t m);
sbp_word_t sbp_n19_hensel_inv_step(sbp_word_t a, sbp_word_t u, sbp_word_t m_sq);
sbp_word_t sbp_n19_hensel_sqrt_step(sbp_word_t D, sbp_word_t x, sbp_word_t u, sbp_word_t m_sq);

/* N20 / N20a: Affine Cocycle & Bloch-Kato Cohomology Line */
sbp_mat2_t sbp_n20_affine_mat(sbp_word_t a, sbp_word_t b);
sbp_word_t sbp_n20_coboundary(sbp_word_t m, sbp_word_t chi_g, sbp_word_t u);
sbp_word_t sbp_n20a_cup_1_1(sbp_word_t m, sbp_word_t chi2_g, sbp_word_t c1_g, sbp_word_t c2_h);
sbp_word_t sbp_n20a_norm_sum(sbp_word_t m, sbp_word_t chi_g, size_t n_steps);

/* N21 / N21a: Eisenstein & Norm-Parity Line */
sbp_word_t       sbp_n21_sigma_pow(uint32_t k, sbp_word_t n);
sbp_word_t       sbp_n21_uhp_cusp_steps(sbp_word_t p, sbp_word_t q);
sbp_eis_t        sbp_n21a_eis_mul(sbp_eis_t x, sbp_eis_t y);
sbp_eis_t        sbp_n21a_eis_conj(sbp_eis_t x);
bool             sbp_n21a_eis_is_unit(sbp_eis_t x);
sbp_vec2_t       sbp_n21a_eis_parity_fwd(sbp_eis_parity_t p);
sbp_eis_parity_t sbp_n21a_eis_parity_inv(sbp_word_t x, sbp_word_t y);

/* N22: Walsh-Hadamard Line */
sbp_word_t sbp_n22_walsh_char(sbp_word_t k, sbp_word_t x);
sbp_word_t sbp_n22_hadamard_sequency(sbp_word_t k, sbp_word_t x);

/* N23: Idele Norm Line */
sbp_word_t sbp_n23_idele_norm(sbp_word_t arch, const sbp_word_t *fin_words, size_t len);
sbp_word_t sbp_n23_idele_inv(sbp_word_t a);

/* N24: Explicit Spectral Line */
sbp_vec2_t sbp_n24_spec_mirror(sbp_word_t m, sbp_word_t t, sbp_word_t sigma);
sbp_word_t sbp_n24_spec_quad_sum(const sbp_format_t *fmt, const sbp_word_t *cs, size_t len);
sbp_word_t sbp_n24_idele_even(sbp_word_t w);

/* N25: Log-Deriv Ray Line */
sbp_word_t sbp_n25_ray_norm2(sbp_word_t lr, sbp_word_t li);
sbp_word_t sbp_n25_abel_sum_parts(const sbp_format_t *fmt, const sbp_word_t *a, const sbp_word_t *w, size_t len);

/* N26: Complex Primitive Dirichlet Character Line (chi5) */
sbp_chi5_polar_t sbp_n26_chi5_polar(uint8_t Wt, sbp_word_t n);
sbp_chi5_reim_t  sbp_n26_chi5_reim(sbp_word_t n);
sbp_vec2_t       sbp_n26_chi5_partial_sum(sbp_word_t N);

/* N27: Rebase Integral Line */
sbp_word_t sbp_n27_disc_diff(const sbp_word_t *xs, size_t len, size_t i);
sbp_rat_t  sbp_n27_cayley_u(sbp_word_t a, sbp_word_t b);

/* N28 / N28a / N28b: Hyperbolic, Pell & Ramanujan Atanh/Ln CF Line */
sbp_word_t sbp_n28_pell_norm(sbp_word_t D, sbp_word_t p, sbp_word_t q);
sbp_vec2_t sbp_n28_pell_mul(sbp_word_t D, sbp_word_t p1, sbp_word_t q1, sbp_word_t p2, sbp_word_t q2);
sbp_word_t sbp_n28_sinh_offset(sbp_word_t w);
sbp_rat_t  sbp_n28_lambert_tanh_cf(sbp_word_t u, sbp_word_t v, size_t k);
sbp_rat_t  sbp_n28b_ram_atanh_cf(sbp_word_t a, sbp_word_t b, size_t k);
sbp_rat_t  sbp_n28b_ram_ln_ratio(sbp_word_t A, sbp_word_t B, size_t k);

/* N29: Curve Line */
sbp_triple_t sbp_n29_pythag_triple(sbp_word_t m, sbp_word_t n);
sbp_word_t   sbp_n29_curve_genus(sbp_word_t d);
sbp_triple_t sbp_n29_stereo_circle(sbp_word_t p, sbp_word_t q);
sbp_triple_t sbp_n29_stereo_hyp(sbp_word_t p, sbp_word_t q);

/* N30 / N30a: Elliptic Curve & Weierstrass Lattice Line */
sbp_rat_t   sbp_n30_ec_j_inv(sbp_word_t A, sbp_word_t B);
bool        sbp_n30_ec_on_curve(sbp_word_t A, sbp_word_t B, sbp_word_t x, sbp_word_t y);
sbp_ec_pt_t sbp_n30_ec_add_mod(sbp_word_t p, sbp_word_t A, sbp_ec_pt_t P, sbp_ec_pt_t Q);
sbp_word_t  sbp_n30_agm_geo(sbp_word_t a, sbp_word_t b);
sbp_vec2_t  sbp_n30a_family_a_curve(sbp_word_t u0, sbp_word_t v0);

/* N31 / N31a: Shtuka Line */
sbp_word_t sbp_n31_mat2_frob_norm_sq(sbp_mat2_t A);
uint8_t    sbp_n31_mat2_rank_mod(sbp_word_t p, sbp_mat2_t A);
sbp_word_t sbp_n31_mat2_fp_image_size(sbp_word_t p, sbp_mat2_t A);

/* N32: Two-Readings Dual Solver & Mobius DFF Line */
sbp_word_t     sbp_n32_dual_reading_step(sbp_word_t state, sbp_word_t target);
sbp_word_t     sbp_n32_geo_reading_step(sbp_word_t state, sbp_word_t target);
sbp_word_t     sbp_n32_lin_solver_step(sbp_word_t mu_num, sbp_word_t mu_den, sbp_word_t m0, sbp_word_t b, sbp_word_t x);
sbp_rat_t      sbp_n32_mat2_mobius(sbp_mat2_t M, sbp_word_t xn, sbp_word_t xd);
sbp_dff_step_t sbp_n32_dff_switch_step(sbp_word_t s, sbp_word_t sth, sbp_word_t m0, sbp_word_t b,
                                       sbp_word_t B, sbp_word_t C, sbp_word_t xn, sbp_word_t xd);

/* N33: Tensor Geometry Line */
bool          sbp_n33_m2_pos_def(sbp_metric2_t g);
sbp_word_t    sbp_n33_m2_eval(sbp_metric2_t g, sbp_vec2_t v, sbp_vec2_t w);
sbp_vec2_t    sbp_n33_m2_flat(sbp_metric2_t g, sbp_vec2_t v);
sbp_vec2_t    sbp_n33_m2_adj_sharp(sbp_metric2_t g, sbp_vec2_t a);
sbp_word_t    sbp_n33_m2_contract_num(sbp_metric2_t g, sbp_metric2_t t);
sbp_metric2_t sbp_n33_m2_pullback(sbp_mat2_t J, sbp_metric2_t g);
sbp_word_t    sbp_n33_einstein_4d_trace(sbp_word_t R, sbp_word_t Lambda);

#endif /* SBP_LINES_H */
