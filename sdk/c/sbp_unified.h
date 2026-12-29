/*
 * sbp_unified.h — Single Unified Umbrella Header for the SBP Stack
 *
 * One include gives access to all verified SBP domains built on the
 * single structural-sign / Two-Readings / Polar primitive:
 *   1. Core & Polar        : sdk/c/sbp.h, sdk/c/sbp_two_readings.h
 *   2. Unified AI/ML & SIMD: sdk/ml/sbp_ai_kernel.h
 *      (SBP8/SBP16/Polar8/Polar16 GEMM/GEMV, Softmax, FlashAttention,
 *       RMSNorm, ReLU, GatedAct, GRU, RoPE, Optimizer, Sigmoid/Tanh/SiLU/
 *       SwiGLU/GELU/LeakyReLU)
 *   3. Crypto (NTRU/DG)    : sdk/crypto/sbp_ntru_dg.h
 *   4. Science Cylinders   : sdk/science/alphafold_cylinder.h
 *
 * Individual headers remain standalone for freestanding WASM, Arduino,
 * CUDA, and Tenstorrent builds.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_UNIFIED_H
#define SBP_UNIFIED_H

#include "sbp.h"
#include "sbp_two_readings.h"
#include "../ml/sbp_ai_kernel.h"
#include "../crypto/sbp_ntru_dg.h"
#include "../science/alphafold_cylinder.h"

#endif /* SBP_UNIFIED_H */
