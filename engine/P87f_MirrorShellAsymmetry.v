(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87f_MirrorShellAsymmetry.v — Mirror-Shell Cylinder Separation, Real-Valued
    Mirror Ring, and Quadrant Confinement (P87 composed analysis series).

    Built directly on `P00R_CylinderEquivalence`, `P85m1_PsiEtaKernel`,
    `P87c_PsiEtaModular`, `P87d_EtaZeroMirror`, and `P87e_CylinderEta`:
      1. Mellin-Theta Cylinder Pair (`xi_cyl_plus`, `xi_cyl_minus`) for `t > 1`:
           - Exact decode to `psi_mellin_integrand` at `cyl_to_strip rho theta`
             and its mirror `s_mirror (cyl_to_strip rho theta)`.
           - On the mirror ring `rho = 0`: identical radial shell for all `t > 1`.
           - Off the mirror ring `rho <> 0`: strictly non-equivalent cylinders
             (`~ cyl_equiv`, `cyl_decode <>`) for EVERY `t > 1` by
             `P00R_CylinderEquivalence.cyl_diff_rad_neq` (`rho * ln t <> 0`).
      2. Exact Cylinder Decomposition of `xi_pole_term` and `xi_integrand`:
           - `xi_pole_term_cyl`: exact `(fst, snd)` closed form in `(rho, theta)`.
           - `xi_pole_im_neg_quadrant`: strictly negative imaginary pole term on
             the open positive quadrant `0 < rho < 1/2, 0 < theta`.
           - `xi_integrand_cyl_re_im`: exact `exp(rho/2*ln t) +/- exp(-rho/2*ln t)`
             radial-asymmetry formulas.
           - `xi_real_on_mirror`: on the mirror ring `rho = 0`, `xi(1/2 + i*theta)`
             is strictly real (`snd X = 0`).
      3. Positive-Quadrant Confinement:
           - `cyl_eta_nonzero_on_real_axis`: no `.zero` sentinel on `theta = 0`.
           - `cyl_quadrant_confinement` & `xi_quadrant_nonvanishing_implies_mirror`:
             non-vanishing on `0 < rho < 1/2, 0 < theta` forces every critical-strip
             zero onto the virtual mirror ring `rho = 0`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp Ranalysis1 RiemannInt.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N07_ComplexLine
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85h1_HeatKernelC1 P85i_JacobiTheta P85l1_GammaIntegral
                        P85m1_PsiEtaKernel P85m2_MellinEta P87c_PsiEtaModular
                        P87d_EtaZeroMirror P87e_CylinderEta.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. MELLIN-THETA CYLINDER PAIR & MIRROR-SHELL SEPARATION (`P00R`)          *)
(** ========================================================================= *)

Lemma psi_val_pos : forall t, 0 < t -> 0 < psi_val t.
Proof.
  intros t Ht.
  destruct (psi_partial_converges t Ht) as [P [HP HP0]].
  rewrite <- (psi_val_unique t P Ht HP). exact HP0.
Qed.

Definition xi_cyl_plus (rho theta t : R) : cyl_val :=
  cyl_finite (ln (psi_val t) + (rho / 2 - 3 / 4) * ln t) ((theta / 2) * ln t).

Definition xi_cyl_minus (rho theta t : R) : cyl_val :=
  cyl_finite (ln (psi_val t) + (- rho / 2 - 3 / 4) * ln t) (- (theta / 2) * ln t).

Lemma xi_cyl_plus_decode : forall rho theta t,
  0 < t ->
  cyl_decode (xi_cyl_plus rho theta t) =
    psi_mellin_integrand (cyl_to_strip rho theta) t.
Proof.
  intros rho theta t Ht.
  pose proof (psi_val_pos t Ht) as Hpsi.
  unfold xi_cyl_plus, psi_mellin_integrand, r_cpow, c_exp_cyl, cyl_decode,
         c_scale, s_half, cyl_to_strip, u_sign_mirror, ccx_re, ccx_im, cval_exp;
    cbn [fst snd].
  rewrite !Rminus_0_r, !Rdiv_1_r.
  replace (ln (psi_val t) + (rho / 2 - 3 / 4) * ln t)
    with (ln (psi_val t) + (- ln t) + ((rho + 1 / 2) / 2 * ln t)) by field.
  rewrite !exp_plus, exp_Ropp, !exp_ln by assumption.
  f_equal; field; lra.
Qed.

Lemma xi_cyl_minus_decode : forall rho theta t,
  0 < t ->
  cyl_decode (xi_cyl_minus rho theta t) =
    psi_mellin_integrand (s_mirror (cyl_to_strip rho theta)) t.
Proof.
  intros rho theta t Ht.
  pose proof (psi_val_pos t Ht) as Hpsi.
  unfold xi_cyl_minus, psi_mellin_integrand, r_cpow, c_exp_cyl, cyl_decode,
         c_scale, s_half, s_mirror, cyl_to_strip, u_not_sign, u_sign_mirror,
         ccx_re, ccx_im, cval_exp;
    cbn [fst snd].
  rewrite !Rminus_0_r, !Rdiv_1_r.
  replace (ln (psi_val t) + (- rho / 2 - 3 / 4) * ln t)
    with (ln (psi_val t) + (- ln t) + ((1 - (rho + 1 / 2)) / 2 * ln t)) by field.
  rewrite !exp_plus, exp_Ropp, !exp_ln by assumption.
  replace (- (theta / 2) * ln t) with (- theta / 2 * ln t) by field.
  f_equal; field; lra.
Qed.

(** On the virtual mirror ring `rho = 0`, both Mellin-theta cylinder shells
    have the exact same radial coordinate for every `t > 0`. *)
Theorem xi_cyl_mirror_rad_match : forall t,
  ln (psi_val t) + (0 / 2 - 3 / 4) * ln t =
  ln (psi_val t) + (- 0 / 2 - 3 / 4) * ln t.
Proof.
  intros t. field.
Qed.

(** Off the mirror ring (`rho <> 0`), the two Mellin-theta cylinder shells are
    strictly non-equivalent for EVERY `t > 1` (separated in radius by `rho * ln t <> 0`),
    by `P00R_CylinderEquivalence.cyl_diff_rad_neq`. *)
Theorem xi_cyl_off_mirror_neq : forall rho theta t,
  rho <> 0 -> 1 < t ->
  ~ cyl_equiv (xi_cyl_plus rho theta t) (xi_cyl_minus rho theta t) /\
  cyl_decode (xi_cyl_plus rho theta t) <> cyl_decode (xi_cyl_minus rho theta t).
Proof.
  intros rho theta t Hrho Ht.
  assert (Hln : 0 < ln t) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hrad_neq :
    ln (psi_val t) + (rho / 2 - 3 / 4) * ln t <>
    ln (psi_val t) + (- rho / 2 - 3 / 4) * ln t).
  { intros Heq.
    assert (Hmul : rho * ln t = 0) by lra.
    destruct (Rmult_integral _ _ Hmul); lra. }
  pose proof (cyl_diff_rad_neq _ (theta / 2 * ln t) _ (- (theta / 2) * ln t) Hrad_neq) as Hdec.
  split; [| exact Hdec].
  apply (proj2 (cyl_not_equiv_iff_decode_neq _ _)). exact Hdec.
Qed.

(** ========================================================================= *)
(** 2. EXACT CYLINDER DECOMPOSITION OF `xi_pole_term`, `xi_integrand`, &      *)
(**    REAL-VALUEDNESS OF `xi` ON THE VIRTUAL MIRROR RING (`rho = 0`)         *)
(** ========================================================================= *)

Definition xi_pole_denom (rho theta : R) : R :=
  (rho * rho - 1 / 4 - theta * theta) * (rho * rho - 1 / 4 - theta * theta) +
  (2 * rho * theta) * (2 * rho * theta).

Lemma xi_pole_denom_pos : forall rho theta,
  - (1 / 2) < rho < 1 / 2 -> 0 < xi_pole_denom rho theta.
Proof.
  intros rho theta [H1 H2]. unfold xi_pole_denom.
  assert (Hre : rho * rho - 1 / 4 - theta * theta < 0) by nra.
  nra.
Qed.

Theorem xi_pole_term_cyl : forall rho theta,
  xi_pole_term (cyl_to_strip rho theta) =
    ((rho * rho - 1 / 4 - theta * theta) / xi_pole_denom rho theta,
     (- (2 * rho * theta)) / xi_pole_denom rho theta).
Proof.
  intros rho theta.
  unfold xi_pole_term, cyl_to_strip, u_sign_mirror, c_inv, c_norm2, c_mul, c_sub, c_one, xi_pole_denom;
    cbn [fst snd].
  replace ((rho + 1 / 2) * (rho + 1 / 2 - 1) - theta * (theta - 0))
    with (rho * rho - 1 / 4 - theta * theta) by field.
  replace ((rho + 1 / 2) * (theta - 0) + theta * (rho + 1 / 2 - 1))
    with (2 * rho * theta) by field.
  reflexivity.
Qed.

Corollary xi_pole_im_zero_on_mirror : forall theta,
  snd (xi_pole_term (cyl_to_strip 0 theta)) = 0.
Proof.
  intros theta. rewrite xi_pole_term_cyl; cbn [snd].
  replace (- (2 * 0 * theta)) with 0 by ring. unfold Rdiv; ring.
Qed.

Corollary xi_pole_im_neg_quadrant : forall rho theta,
  0 < rho < 1 / 2 -> 0 < theta ->
  snd (xi_pole_term (cyl_to_strip rho theta)) < 0.
Proof.
  intros rho theta [Hr0 Hr1] Ht.
  rewrite xi_pole_term_cyl; cbn [snd].
  pose proof (xi_pole_denom_pos rho theta ltac:(lra)) as Hd.
  assert (Hnum : - (2 * rho * theta) < 0) by nra.
  assert (Hinv : 0 < / xi_pole_denom rho theta) by (apply Rinv_0_lt_compat; exact Hd).
  unfold Rdiv; nra.
Qed.

Theorem xi_integrand_cyl_re_im : forall rho theta t,
  0 < t ->
  fst (xi_integrand (cyl_to_strip rho theta) t) =
    psi_val t * exp (- (3 / 4) * ln t) *
      (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t)) * cos (theta / 2 * ln t) /\
  snd (xi_integrand (cyl_to_strip rho theta) t) =
    psi_val t * exp (- (3 / 4) * ln t) *
      (exp (rho / 2 * ln t) - exp (- rho / 2 * ln t)) * sin (theta / 2 * ln t).
Proof.
  intros rho theta t Ht.
  unfold xi_integrand, c_add; cbn [fst snd].
  rewrite <- (xi_cyl_plus_decode rho theta t Ht), <- (xi_cyl_minus_decode rho theta t Ht).
  unfold xi_cyl_plus, xi_cyl_minus, cyl_decode; cbn [fst snd].
  destruct (ccx_0_1_eval (ln (psi_val t) + (rho / 2 - 3 / 4) * ln t) (theta / 2 * ln t)) as [Hr1 Hi1].
  destruct (ccx_0_1_eval (ln (psi_val t) + (- rho / 2 - 3 / 4) * ln t) (- (theta / 2) * ln t)) as [Hr2 Hi2].
  rewrite Hr1, Hi1, Hr2, Hi2.
  pose proof (psi_val_pos t Ht) as Hpsi.
  rewrite !exp_plus, !exp_ln by exact Hpsi.
  replace ((rho / 2 - 3 / 4) * ln t) with (- (3 / 4) * ln t + rho / 2 * ln t) by field.
  replace ((- rho / 2 - 3 / 4) * ln t) with (- (3 / 4) * ln t + - rho / 2 * ln t) by field.
  rewrite !exp_plus.
  replace (- (theta / 2) * ln t) with (- (theta / 2 * ln t)) by field.
  rewrite cos_neg, sin_neg.
  split; ring.
Qed.

(** On the virtual mirror ring `rho = 0`, the imaginary part of `xi_integrand`
    vanishes identically for all `t > 0`. *)
Corollary xi_integrand_im_zero_on_mirror : forall theta t,
  0 < t -> snd (xi_integrand (cyl_to_strip 0 theta) t) = 0.
Proof.
  intros theta t Ht.
  destruct (xi_integrand_cyl_re_im 0 theta t Ht) as [_ Him].
  rewrite Him.
  replace (0 / 2 * ln t) with 0 by field.
  replace (- 0 / 2 * ln t) with 0 by field.
  ring.
Qed.

(** Classical Reality on the Critical Line (native SBP cylinder proof):
    for every `theta : R`, `xi(1/2 + i*theta)` is purely real (`snd X = 0`). *)
Theorem xi_real_on_mirror : forall theta X,
  xi_spec (cyl_to_strip 0 theta) X -> snd X = 0.
Proof.
  intros theta X [J [_ [Him ->]]].
  unfold c_add; cbn [snd].
  rewrite xi_pole_im_zero_on_mirror.
  assert (Hzero : improper_int_1_inf (fct_cte 0) 0).
  { split.
    - intros B HB. constructor. apply RiemannInt_P14.
    - intros eps Heps. exists 1. split; [lra |]. intros B pr HB.
      rewrite (RiemannInt_P5 pr (RiemannInt_P14 1 B 0)), RiemannInt_P15.
      replace (0 * (B - 1) - 0) with 0 by ring. rewrite Rabs_R0; exact Heps. }
  assert (Hext : improper_int_1_inf (fun t => snd (xi_integrand (cyl_to_strip 0 theta) t)) 0).
  { apply (improper_int_1_inf_ext (fct_cte 0) _ 0).
    - intros t Ht. unfold fct_cte. symmetry. apply xi_integrand_im_zero_on_mirror. lra.
    - destruct Him as [Hri _]. exact Hri.
    - exact Hzero. }
  pose proof (improper_int_1_inf_unique _ _ _ Him Hext) as HJ0.
  lra.
Qed.

(** ========================================================================= *)
(** 3. POSITIVE-QUADRANT CONFINEMENT (`0 < rho < 1/2, 0 < theta`)             *)
(** ========================================================================= *)

Theorem cyl_eta_nonzero_on_real_axis : forall rho,
  - (1 / 2) < rho < 1 / 2 ->
  ~ cyl_eta_has_val rho 0 cyl_zero.
Proof.
  intros rho [H1 H2] Hz.
  rewrite cyl_eta_zero_iff in Hz.
  destruct Hz as [E [HE HE0]].
  destruct (eta_real_converges_and_nonzero_in_critical_strip
              (rho + u_sign_mirror)
              ltac:(unfold u_sign_mirror; lra)
              ltac:(unfold u_sign_mirror; lra))
    as [E' [HE' (_ & _ & _ & Hnz)]].
  unfold cyl_to_strip in HE.
  assert (Heq : E = E').
  { destruct E as [a1 b1], E' as [a2 b2], HE as [Hr1 Hi1], HE' as [Hr2 Hi2]; cbn [fst snd] in *.
    f_equal; [exact (UL_sequence _ _ _ Hr1 Hr2) | exact (UL_sequence _ _ _ Hi1 Hi2)]. }
  subst E'. exact (Hnz HE0).
Qed.

(** By Klein four-group symmetry (`P87e`) + real-axis nonvanishing, ruling out
    `.zero` on the single open positive quadrant `0 < rho < 1/2, 0 < theta`
    confines every critical-strip zero to the virtual mirror ring `rho = 0`. *)
Theorem cyl_quadrant_confinement :
  (forall rho theta, 0 < rho < 1 / 2 -> 0 < theta ->
     ~ cyl_eta_has_val rho theta cyl_zero) ->
  forall rho theta, - (1 / 2) < rho < 1 / 2 ->
    cyl_eta_has_val rho theta cyl_zero -> rho = 0.
Proof.
  intros Hquad.
  apply cyl_mirror_confinement.
  intros rho theta Hrho Hz.
  destruct (Rtotal_order theta 0) as [Hlt | [Heq | Hgt]].
  - apply (Hquad rho (- theta) Hrho ltac:(lra)).
    apply (proj1 (cyl_eta_zero_ang_flip rho theta)). exact Hz.
  - subst theta.
    exact (cyl_eta_nonzero_on_real_axis rho ltac:(lra) Hz).
  - exact (Hquad rho theta Hrho Hgt Hz).
Qed.

(** Equivalent confinement stated directly on `xi_spec` in the positive quadrant. *)
Theorem xi_quadrant_nonvanishing_implies_mirror :
  (forall rho theta X, 0 < rho < 1 / 2 -> 0 < theta ->
     xi_spec (cyl_to_strip rho theta) X -> ~ c_is_zero X) ->
  forall rho theta, - (1 / 2) < rho < 1 / 2 ->
    cyl_eta_has_val rho theta cyl_zero -> rho = 0.
Proof.
  intros Hxi.
  apply cyl_quadrant_confinement.
  intros rho theta Hrho Ht Hz.
  destruct (xi_exists (cyl_to_strip rho theta)) as [X HX].
  apply (Hxi rho theta X Hrho Ht HX).
  apply (proj1 (eta_zero_iff_xi_zero (cyl_to_strip rho theta) X
                  (proj1 (cyl_in_strip_iff rho theta) ltac:(lra)) HX)).
  exact (proj1 (cyl_eta_zero_iff rho theta) Hz).
Qed.
