(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g_FourierIntegral.v — Gaussian Fourier Channels & Improper Transform
    (P85 sum/ops series).

    Re-export facade for `P85g1_RiemannCalculus`, `P85g2_GaussianIntegral`,
    and the decomposed submodules:
      - [P85g_FourierIntegralCore]: channels (`gauss_fourier_cos`,
        `gauss_fourier_sin`), parity, continuity/integrability, constructive
        improper integral existence (`gauss_fourier_cos_improper_sig`),
        normalization (`gauss_fourier_cos_at_0_1`), and quadratic moment bounds.
      - [P85g_FourierIntegralTransform]: exact evaluation at `t = 1`
        (`gauss_fourier_1_eval`) and general scaling transform for all `0 < t`
        (`gauss_fourier_transform`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P85g1_RiemannCalculus
                        P85g2_GaussianIntegral
                        P85g_FourierIntegralCore
                        P85g_FourierIntegralTransform.
