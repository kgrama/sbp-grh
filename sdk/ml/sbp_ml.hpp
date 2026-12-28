/*
 * sbp_ml.hpp — C++17 wrapper for SBP-ML SDK (pure uint32_t / int32_t, zero float/uint64_t)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_ML_HPP
#define SBP_ML_HPP

#include "sbp_ml.h"

namespace sbp_ml {

using Res = sbp_ml_res_t;
using AdamWStateP8_44  = sbp_ml_adamw_state_p8_44_t;
using AdamWStateP8_71  = sbp_ml_adamw_state_p8_71_t;
using AdamWStateP16_88 = sbp_ml_adamw_state_p16_88_t;
using AdamWStateSbp16  = sbp_ml_adamw_state_sbp16_t;

inline uint8_t p8_44_pack(uint32_t r, uint32_t t) noexcept { return sbp_ml_p8_44_pack(r, t); }
inline uint32_t p8_44_rho(uint8_t w) noexcept { return sbp_ml_p8_44_rho(w); }
inline uint32_t p8_44_theta(uint8_t w) noexcept { return sbp_ml_p8_44_theta(w); }
inline uint8_t p8_44_mul(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p8_44_mul(a, b, beta); }
inline uint8_t p8_44_div(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p8_44_div(a, b, beta); }
inline uint8_t p8_44_conj(uint8_t a) noexcept { return sbp_ml_p8_44_conj(a); }
inline uint8_t p8_44_neg(uint8_t a) noexcept { return sbp_ml_p8_44_neg(a); }
inline uint8_t p8_44_rot90(uint8_t a) noexcept { return sbp_ml_p8_44_rot90(a); }
inline uint8_t p8_44_sqrt(uint8_t a) noexcept { return sbp_ml_p8_44_sqrt(a); }

inline uint8_t p8_71_pack(uint32_t s, uint32_t r) noexcept { return sbp_ml_p8_71_pack(s, r); }
inline uint32_t p8_71_sign(uint8_t w) noexcept { return sbp_ml_p8_71_sign(w); }
inline uint32_t p8_71_rho(uint8_t w) noexcept { return sbp_ml_p8_71_rho(w); }
inline uint8_t p8_71_mul(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p8_71_mul(a, b, beta); }
inline uint8_t p8_71_div(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p8_71_div(a, b, beta); }
inline uint8_t p8_71_add(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p8_71_add(a, b, beta); }
inline uint8_t p8_71_sub(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p8_71_sub(a, b, beta); }
inline uint8_t p8_71_neg(uint8_t a) noexcept { return sbp_ml_p8_71_neg(a); }
inline uint8_t p8_71_sqrt(uint8_t a) noexcept { return sbp_ml_p8_71_sqrt(a); }

inline uint8_t sbp8_mul(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp8_mul(a, b, beta); }
inline uint8_t sbp8_div(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp8_div(a, b, beta); }
inline uint8_t sbp8_add(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp8_add(a, b, beta); }
inline uint8_t sbp8_sub(uint8_t a, uint8_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp8_sub(a, b, beta); }
inline uint8_t sbp8_neg(uint8_t a) noexcept { return sbp_ml_sbp8_neg(a); }
inline uint8_t sbp8_sqrt(uint8_t a) noexcept { return sbp_ml_sbp8_sqrt(a); }

inline uint16_t p16_88_pack(uint32_t r, uint32_t t) noexcept { return sbp_ml_p16_88_pack(r, t); }
inline uint32_t p16_88_rho(uint16_t w) noexcept { return sbp_ml_p16_88_rho(w); }
inline uint32_t p16_88_theta(uint16_t w) noexcept { return sbp_ml_p16_88_theta(w); }
inline uint16_t p16_88_mul(uint16_t a, uint16_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p16_88_mul(a, b, beta); }
inline uint16_t p16_88_div(uint16_t a, uint16_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_p16_88_div(a, b, beta); }
inline uint16_t p16_88_conj(uint16_t a) noexcept { return sbp_ml_p16_88_conj(a); }
inline uint16_t p16_88_neg(uint16_t a) noexcept { return sbp_ml_p16_88_neg(a); }
inline uint16_t p16_88_rot90(uint16_t a) noexcept { return sbp_ml_p16_88_rot90(a); }
inline uint16_t p16_88_sqrt(uint16_t a) noexcept { return sbp_ml_p16_88_sqrt(a); }

inline uint16_t sbp16_mul(uint16_t a, uint16_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp16_mul(a, b, beta); }
inline uint16_t sbp16_div(uint16_t a, uint16_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp16_div(a, b, beta); }
inline uint16_t sbp16_add(uint16_t a, uint16_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp16_add(a, b, beta); }
inline uint16_t sbp16_sub(uint16_t a, uint16_t b, int32_t *beta = nullptr) noexcept { return sbp_ml_sbp16_sub(a, b, beta); }
inline uint16_t sbp16_neg(uint16_t a) noexcept { return sbp_ml_sbp16_neg(a); }
inline uint16_t sbp16_sqrt(uint16_t a) noexcept { return sbp_ml_sbp16_sqrt(a); }

inline void adamw_step(AdamWStateP8_44 &st, uint8_t g, uint8_t b1, uint8_t omb1,
                       uint8_t b2, uint8_t omb2, uint8_t lr, uint8_t wd, uint8_t eps) noexcept {
    sbp_ml_adamw_step_p8_44(&st, g, b1, omb1, b2, omb2, lr, wd, eps);
}
inline void adamw_step(AdamWStateP8_71 &st, uint8_t g, uint8_t b1, uint8_t omb1,
                       uint8_t b2, uint8_t omb2, uint8_t lr, uint8_t wd, uint8_t eps) noexcept {
    sbp_ml_adamw_step_p8_71(&st, g, b1, omb1, b2, omb2, lr, wd, eps);
}
inline void adamw_step(AdamWStateP16_88 &st, uint16_t g, uint16_t b1, uint16_t omb1,
                       uint16_t b2, uint16_t omb2, uint16_t lr, uint16_t wd, uint16_t eps) noexcept {
    sbp_ml_adamw_step_p16_88(&st, g, b1, omb1, b2, omb2, lr, wd, eps);
}
inline void adamw_step(AdamWStateSbp16 &st, uint16_t g, uint16_t b1, uint16_t omb1,
                       uint16_t b2, uint16_t omb2, uint16_t lr, uint16_t wd, uint16_t eps) noexcept {
    sbp_ml_adamw_step_sbp16(&st, g, b1, omb1, b2, omb2, lr, wd, eps);
}

} // namespace sbp_ml
#endif
