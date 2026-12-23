(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d2_MovingBaseErhClosures.v — Moving-Base Quasi-ERH and Full ERH Closures.
 *
 *  Derives zero-free half-plane (Quasi-ERH) and full ERH/RH/GRH/Dedekind
 *  strip closures from the moving-base SBP drift bounds in
 *  [P125d1_MovingBaseCore]:
 *    1. [moving_base_quasi_erh_closure]: bounded value dial + linear-in-[ln X]
 *       base-drift cap => Quasi-ERH at any [beta] in [[1/2, 1)].
 *    2. [sublog_moving_base_implies_unforced_ns_confinement] &
 *       [sublog_moving_base_closes_full_erh]: bounded value dial +
 *       sub-logarithmic base drift [alpha(beta_c X) = o(ln X)] => full RH,
 *       GRH, and Eisenstein/quadratic/Abelian Dedekind strip clauses.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f1_ComplexSeriesCore
                        P87an1_ComplexPrimitiveCylCore
                        P87ap_LandauRightHalfZeroFree P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108h_CfKuttakaSpectralOp P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation
                        P108q1_RamanujanCfStepCore P108s1_FiniteConductorCore
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116e_NSInstabilityAndForcedBridge
                        P116j_UnforcedNsErhEmbodiment
                        P87ad1_GraySpectralPinpoint
                        P125d1_MovingBaseCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. MOVING-BASE DRIFT => QUASI-ERH AT ANY beta IN [1/2, 1)                 *)
(** ========================================================================= *)

Theorem moving_base_quasi_erh_closure :
  forall (Qr lnB0 Qb lnBb Mr Mb D rate beta : R)
         (q : Z) (phi : Z -> R) (c_q : R) (rho_c beta_c : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    1 / 2 <= beta < 1 ->
    0 <= rate ->
    (Rabs lnB0 * D / Qr) * rate <= beta - 1 / 2 ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    linear_base_drift_le Qb lnBb Mb rate beta_c ->
    (forall s L, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D rate beta q phi c_q rho_c beta_c
         Hq Hprim HQr HlnB0 HQb Hbeta Hrate Hslope Hval Hgain Hdrift.
  apply (prime_remainder_beta_decay_closes_beta_zero_free q phi c_q beta Hq Hprim Hbeta).
  exact (moving_base_drift_implies_beta_decay Qr lnB0 Qb lnBb Mr Mb D rate beta
           q c_q rho_c beta_c HQr HlnB0 HQb Hbeta Hrate Hslope Hval Hgain Hdrift).
Qed.

(** ========================================================================= *)
(** 2. SUB-LOGARITHMIC BASE DRIFT CLOSES FULL ERH (NO FIXED BASE)             *)
(** ========================================================================= *)

Theorem sublog_moving_base_implies_unforced_ns_confinement :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (q : Z) (c_q : R) (rho_c beta_c : nat -> R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    sublog_base_drift Qb lnBb Mb beta_c ->
    forall eps : R, 0 < eps ->
      exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
        forall X : nat, (1 <= X)%nat ->
          prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S.
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q c_q rho_c beta_c
         HQr HlnB0 HQb Hval Hgain Hsub eps Heps.
  destruct (moving_base_drift_implies_beta_decay Qr lnB0 Qb lnBb Mr Mb D 0 (1 / 2)
              q c_q rho_c beta_c HQr HlnB0 HQb ltac:(lra) ltac:(lra) ltac:(lra)
              Hval Hgain Hsub eps Heps) as [C0 [HC0 Hbd]].
  exists (C0 + 1), 1, 1; repeat split; try lra.
  intros X HX.
  assert (Hg_le : prime_erh_gain_eps q c_q eps X <= C0).
  { unfold prime_erh_gain_eps.
    pose proof (Hbd X HX) as Hx.
    change (Rabs (prime_rem_q q c_q X) <= C0 * exp ((1 / 2 - 1 + eps) * ln (INR X))) in Hx.
    apply Rle_trans with (C0 * exp ((1 / 2 - 1 + eps) * ln (INR X)) * exp ((1 / 2 - eps) * ln (INR X))).
    - apply Rmult_le_compat_r; [left; apply exp_pos | exact Hx].
    - rewrite Rmult_assoc, <- exp_plus.
      replace ((1 / 2 - 1 + eps) * ln (INR X) + (1 / 2 - eps) * ln (INR X)) with 0 by lra.
      rewrite exp_0, Rmult_1_r; lra. }
  unfold prime_unforced_omega, ns_instability_omega.
  pose proof (prime_erh_gain_eps_nonneg q c_q eps X) as Hnn.
  replace ((C0 + 1) * 1 / 1) with (C0 + 1) by field.
  apply Rmult_le_compat; lra.
Qed.

Theorem sublog_moving_base_closes_full_erh :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    (forall q : Z, (1 < q)%Z ->
       exists (c_q : R) (rho_c beta_c : nat -> R),
         value_dial_bounded Mr D rho_c /\
         prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c /\
         sublog_base_drift Qb lnBb Mb beta_c) ->
    critical_line_eta /\
    riemann_hypothesis /\
    (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
       (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
          forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
       (forall s L, in_critical_strip s ->
          c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
    (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
    (forall (p : Z), Z.prime p -> (2 < p)%Z ->
       forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
    (forall (p0 : Z) (ps : list Z),
       Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
       forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb Hall.
  apply (proj1 (proj1 unforced_ns_erh_equivalence_and_converse) 1%Z [1%Z] 0 ltac:(lia) ltac:(discriminate)).
  intros q Hq.
  destruct (Hall q Hq) as [c_q [rho_c [beta_c [Hval [Hgain Hsub]]]]].
  exists c_q; intros eps Heps.
  exact (sublog_moving_base_implies_unforced_ns_confinement Qr lnB0 Qb lnBb Mr Mb D
           q c_q rho_c beta_c HQr HlnB0 HQb Hval Hgain Hsub eps Heps).
Qed.

Corollary sublog_moving_base_closes_hilbert_polya :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (W_op : Z) (gs : list Z) (alpha : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> (1 <= W_op)%Z -> gs <> [] ->
    (forall q : Z, (1 < q)%Z ->
       exists (c_q : R) (rho_c beta_c : nat -> R),
         value_dial_bounded Mr D rho_c /\
         prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c /\
         sublog_base_drift Qb lnBb Mb beta_c) ->
    forall s : C, in_critical_strip s -> eta_zero s ->
      u_closed_to_S1 (fst s) = (-1, 0) /\
      c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
      exists (V_op : Z -> R) (f : Z -> C) (lam : C),
        is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
        (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
        0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
        snd lam = 0 /\ s = (u_sign_mirror, fst lam).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D W_op gs alpha HQr HlnB0 HQb HW Hgs Hall s Hs Hz.
  destruct (sublog_moving_base_closes_full_erh Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb Hall)
    as [_ [Hrh _]].
  destruct (hilbert_polya_circle_four_way_iff_rh W_op gs alpha HW Hgs) as [H1 [H2 H3]].
  pose proof (proj1 H1 Hrh) as HP1.
  pose proof (proj1 H2 HP1) as HP2.
  pose proof (proj1 H3 HP2) as HP3.
  exact (conj (HP1 s Hs Hz) (conj (HP2 s Hs Hz) (HP3 s Hs Hz))).
Qed.
