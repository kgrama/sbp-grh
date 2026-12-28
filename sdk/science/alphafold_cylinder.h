/*
 * alphafold_cylinder.h — Packed SBP16 & Polar16(8:8) AlphaFold Cylinder (C11)
 * Matches Coq/Rocq-extracted hardware_specs/alphafold_cylinder.ml verbatim.
 * Pure 32-bit integer (uint16_t packed words + int32_t rebase delta).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_SCIENCE_ALPHAFOLD_CYLINDER_H
#define SBP_SCIENCE_ALPHAFOLD_CYLINDER_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define AF_SBP16_MSB   0x8000u
#define AF_SBP16_ONE   0xC000u
#define AF_SBP16_Q     0x1000u
#define AF_SBP16_MASK  0xFFFFu

#define AF_P16_R_MID   128u
#define AF_P16_R_MAX   255u
#define AF_P16_R_HALF  128u
#define AF_P16_T_MOD   256

typedef struct {
    uint16_t word;
    int32_t  beta;
} af_res16_t;

static inline int32_t af_z_mod(int32_t a, int32_t n) {
    int32_t r = a % n;
    return (r < 0) ? (r + n) : r;
}

static inline int32_t af_z_div_floor(int32_t a, int32_t b) {
    int32_t q = a / b, r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) q--;
    return q;
}

static inline af_res16_t af_rebase(int32_t raw, int32_t min_w, int32_t max_w, int32_t stride) {
    int32_t beta = 0;
    while (raw > max_w) { raw -= stride; beta++; }
    while (raw < min_w) { raw += stride; beta--; }
    af_res16_t r = { (uint16_t)(raw & 0xFFFF), beta };
    return r;
}

/* Packed SBP16 ops (mirror = 0xC000 for geo, virtual sign mirror 0x8000/0x7FFF for off) */
static inline af_res16_t af_sbp16_mul(uint16_t a, uint16_t b) {
    return af_rebase((int32_t)a + (int32_t)b - (int32_t)AF_SBP16_ONE,
                     (int32_t)AF_SBP16_MSB, (int32_t)AF_SBP16_MASK, (int32_t)AF_SBP16_Q);
}
static inline af_res16_t af_sbp16_div(uint16_t a, uint16_t b) {
    return af_rebase((int32_t)a - (int32_t)b + (int32_t)AF_SBP16_ONE,
                     (int32_t)AF_SBP16_MSB, (int32_t)AF_SBP16_MASK, (int32_t)AF_SBP16_Q);
}
static inline af_res16_t af_sbp16_recip(uint16_t a) {
    return af_rebase(2 * (int32_t)AF_SBP16_ONE - (int32_t)a,
                     (int32_t)AF_SBP16_MSB, (int32_t)AF_SBP16_MASK, (int32_t)AF_SBP16_Q);
}
static inline uint16_t af_sbp16_sqrt(uint16_t a) {
    return (uint16_t)((int32_t)AF_SBP16_ONE + af_z_div_floor((int32_t)a - (int32_t)AF_SBP16_ONE, 2));
}
static inline uint16_t af_sbp16_neg(uint16_t a) {
    return (uint16_t)(((2u * AF_SBP16_MSB - 1u) - (uint32_t)a) & AF_SBP16_MASK);
}
static inline af_res16_t af_sbp16_add(uint16_t a, uint16_t b) {
    int32_t da = (a >= AF_SBP16_MSB) ? (int32_t)(a - AF_SBP16_MSB) : -(int32_t)(AF_SBP16_MSB - 1u - a);
    int32_t db = (b >= AF_SBP16_MSB) ? (int32_t)(b - AF_SBP16_MSB) : -(int32_t)(AF_SBP16_MSB - 1u - b);
    int32_t s = da + db;
    int32_t raw = (s >= 0) ? ((int32_t)AF_SBP16_MSB + s) : ((int32_t)(AF_SBP16_MSB - 1u) + s);
    return af_rebase(raw, 0, (int32_t)AF_SBP16_MASK, (int32_t)AF_SBP16_MSB);
}
static inline af_res16_t af_sbp16_sub(uint16_t a, uint16_t b) {
    return af_sbp16_add(a, af_sbp16_neg(b));
}

static inline void af_word_hist_shift(uint16_t m, const uint16_t *in, uint16_t *out, size_t len) {
    for (size_t i = 0; i < len; i++) out[i] = af_sbp16_sub(in[i], m).word;
}
static inline uint16_t af_word_hist_sum(const uint16_t *scores, size_t len) {
    uint16_t acc = (uint16_t)AF_SBP16_MSB;
    for (size_t i = len; i > 0; i--) acc = af_sbp16_add(scores[i - 1], acc).word;
    return acc;
}

/* Packed Polar16 (8:8): upper byte rho (mid=128), lower byte theta (mod 256) */
static inline uint16_t af_p16_pack(int32_t rho, int32_t theta) {
    return (uint16_t)((af_z_mod(rho, 256) << 8) | af_z_mod(theta, 256));
}
static inline uint32_t af_p16_rho(uint16_t w)   { return (uint32_t)((w >> 8) & 0xFFu); }
static inline uint32_t af_p16_theta(uint16_t w) { return (uint32_t)(w & 0xFFu); }

static inline af_res16_t af_p16_mul(uint16_t a, uint16_t b) {
    af_res16_t rr = af_rebase((int32_t)af_p16_rho(a) + (int32_t)af_p16_rho(b) - (int32_t)AF_P16_R_MID,
                              0, (int32_t)AF_P16_R_MAX, (int32_t)AF_P16_R_HALF);
    int32_t tt = af_z_mod((int32_t)af_p16_theta(a) + (int32_t)af_p16_theta(b), AF_P16_T_MOD);
    af_res16_t out = { af_p16_pack((int32_t)rr.word, tt), rr.beta };
    return out;
}
static inline af_res16_t af_p16_div(uint16_t a, uint16_t b) {
    af_res16_t rr = af_rebase((int32_t)af_p16_rho(a) - (int32_t)af_p16_rho(b) + (int32_t)AF_P16_R_MID,
                              0, (int32_t)AF_P16_R_MAX, (int32_t)AF_P16_R_HALF);
    int32_t tt = af_z_mod((int32_t)af_p16_theta(a) - (int32_t)af_p16_theta(b), AF_P16_T_MOD);
    af_res16_t out = { af_p16_pack((int32_t)rr.word, tt), rr.beta };
    return out;
}
static inline uint16_t af_p16_conj(uint16_t w)  { return af_p16_pack((int32_t)af_p16_rho(w), -(int32_t)af_p16_theta(w)); }
static inline uint16_t af_p16_rot90(uint16_t w) { return af_p16_pack((int32_t)af_p16_rho(w), (int32_t)af_p16_theta(w) + 64); }
static inline uint16_t af_p16_sqrt(uint16_t w) {
    return af_p16_pack((int32_t)AF_P16_R_MID + af_z_div_floor((int32_t)af_p16_rho(w) - (int32_t)AF_P16_R_MID, 2),
                       af_z_div_floor((int32_t)af_p16_theta(w), 2));
}

typedef struct {
    uint16_t  afw_dist_sbp16;
    int32_t   afw_beta;
    uint16_t  afw_phi_p16;
    uint16_t  afw_psi_p16;
    uint16_t  afw_omega_p16;
    uint16_t *afw_hist_sbp16;
    size_t    afw_hist_len;
} af_word_cyl_t;

static inline af_word_cyl_t af_word_cyl_intercept(uint16_t dist_w, int32_t beta,
                                                  uint16_t phi_p16, uint16_t psi_p16, uint16_t omega_p16,
                                                  uint16_t *hist, size_t hist_len) {
    af_word_cyl_t c = { dist_w, beta, phi_p16, psi_p16, omega_p16, hist, hist_len };
    return c;
}
static inline af_word_cyl_t af_word_cyl_rotate(int32_t dphi, int32_t dpsi, int32_t domega, af_word_cyl_t c) {
    c.afw_phi_p16   = af_p16_mul(c.afw_phi_p16,   af_p16_pack((int32_t)AF_P16_R_MID, dphi)).word;
    c.afw_psi_p16   = af_p16_mul(c.afw_psi_p16,   af_p16_pack((int32_t)AF_P16_R_MID, dpsi)).word;
    c.afw_omega_p16 = af_p16_mul(c.afw_omega_p16, af_p16_pack((int32_t)AF_P16_R_MID, domega)).word;
    return c;
}
static inline af_word_cyl_t af_word_cyl_rebase(uint16_t scale_sbp16, uint16_t m_sbp16, af_word_cyl_t c) {
    af_res16_t dr = af_sbp16_mul(c.afw_dist_sbp16, scale_sbp16);
    c.afw_dist_sbp16 = dr.word;
    c.afw_beta += dr.beta;
    if (c.afw_hist_sbp16) af_word_hist_shift(m_sbp16, c.afw_hist_sbp16, c.afw_hist_sbp16, c.afw_hist_len);
    return c;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_SCIENCE_ALPHAFOLD_CYLINDER_H */
