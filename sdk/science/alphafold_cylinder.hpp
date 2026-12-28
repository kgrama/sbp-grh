#ifndef SBP_SCIENCE_ALPHAFOLD_CYLINDER_HPP
#define SBP_SCIENCE_ALPHAFOLD_CYLINDER_HPP

#include "alphafold_cylinder.h"

namespace sbp::science {
using Res16 = af_res16_t;
using AlphaFoldWordCyl = af_word_cyl_t;
inline uint16_t p16_pack(int32_t r, int32_t t) noexcept { return af_p16_pack(r, t); }
inline uint16_t hist_sum(const uint16_t *s, size_t n) noexcept { return af_word_hist_sum(s, n); }
inline AlphaFoldWordCyl intercept(uint16_t d, int32_t b, uint16_t phi, uint16_t psi, uint16_t om,
                                  uint16_t *h, size_t n) noexcept {
    return af_word_cyl_intercept(d, b, phi, psi, om, h, n);
}
inline AlphaFoldWordCyl rotate(int32_t dp, int32_t dq, int32_t dw, AlphaFoldWordCyl c) noexcept {
    return af_word_cyl_rotate(dp, dq, dw, c);
}
inline AlphaFoldWordCyl rebase(uint16_t sc, uint16_t m, AlphaFoldWordCyl c) noexcept {
    return af_word_cyl_rebase(sc, m, c);
}
}
#endif
