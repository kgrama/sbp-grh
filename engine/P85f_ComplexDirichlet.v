(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85f_ComplexDirichlet.v — Complex Exponents n^(-s), Limits & Infinite
    Series, Complex/Polar N-Term Zero Predicates, Primality (Znumtheory.prime),
    Dirichlet Series, Zeta & Eta Convergence, and Euler Factors composed on
    the SBP Decay-Oscillation Cylinder (P00Q_DecayOscillationCylinder).

    Composes the foundational SBP layers (N05_ContinuousLine, N07_ComplexLine,
    N09_RadialDecayLine, N10_PhaseOscillationLine, P00N_CompositeHyperplane,
    P00P_SbpLogHeights, P00Q_DecayOscillationCylinder, P00R_CylinderEquivalence):

      1. Complex Exponents on the SBP Universal Cylinder (Section 1):
         - `c_exp_cyl rho theta := cyl_decode (cyl_finite rho theta)`
         - `nat_cpow_neg n s = c_exp_cyl (-sigma * ln n) (-t * ln n)`
      2. Complex/Polar N-Term Sums & Zero Predicates (Section 2):
         - `c_is_zero_iff_norm`, `polar_sum_is_zero_iff`,
           `polar_antipodal_cancels`, `polar_quadrature_cancels`, `c_sum_triangle`.
      3. Limits, Dirichlet Series & Zeta Partial Sums (Section 3):
         - `c_lim`, `c_infinite_sum`, `dirichlet_partial`, `zeta_partial`.
      4. Primality (`Znumtheory.prime`) & Euler Factors (Section 4):
         - `primes_2_3_5_7`, `euler_factor_geometric_converges`,
           `euler_partial_nonzero`.
      5. Critical Strip, Dirichlet Eta & Real-Axis Non-Vanishing (Section 5):
         - `critical_strip_mirror_invariant`, `eta_partial`,
           `eta_real_converges_and_nonzero_in_critical_strip`.
      6. Composed Cylinder Convergence & Discrete Word Bridge (Section 6):
         - `dirichlet_converges_re_gt_1` & `zeta_converges_re_gt_1` (ALL `1 < Re(s)`),
           composed from `N09_RadialDecayLine` via `P00Q_DecayOscillationCylinder`.
         - `eta_converges_re_pos` (ALL `0 < Re(s)` and ALL `Im(s) : R`),
           composed from `P00Q_DecayOscillationCylinder.dcyl_alternating_converges`.
         - `rcyl_is_c_exp_cyl`, `rcyl_not_recip_is_c_inv`,
           `cx_word_is_c_exp_cyl`, `cx_word_recip_is_c_inv`.
      7. Euler Product Identity & Full `Re(s) > 1` Non-Vanishing (Section 7):
         - Composes `P85e_EulerSieve` (`primes_up_to`, `not_div_by_list_mul_prime`,
           `Rsum_nat_tail_cv_0`) with `euler_partial` and `zeta_partial`:
         - `zeta_nonzero_re_gt_1`: `1 < Re(s) -> zeta(s) <> 0`.
         - `euler_product_converges_to_zeta`:
             `forall s Z, 1 < fst s -> c_lim (zeta_partial s) Z -> c_lim (fun P => euler_partial (primes_up_to P) s) Z`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)


From SBP Require Export P85f1_ComplexSeriesCore P85f2_ComplexEulerSieve.

Notation in_critical_strip := P85f1_ComplexSeriesCore.in_critical_strip (only parsing).
