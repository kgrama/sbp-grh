(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87g_LowHeightZeroFree.v — Explicit Low-Height Zero-Free Band on the SBP
    Cylinder (`|theta| <= 3`, P87 composed analysis series).

    Singular file proving that neither `xi` nor `eta` vanishes anywhere in the
    critical strip `-1/2 < rho < 1/2` for `|theta| <= 3`:
      1. `xi_pole_re_upper`: for `-1/2 < rho < 1/2`,
           `fst (xi_pole_term (cyl_to_strip rho theta)) < - / (5/4 + theta^2)`.
      2. `xi_integrand_re_dom`: for `-1/2 < rho < 1/2` and `1 <= t`,
           `|fst (xi_integrand (cyl_to_strip rho theta) t)| <= (2 / (1 - exp(-PI))) * exp(-PI * t)`.
      3. `xi_re_neg_low_height`: for `-1/2 < rho < 1/2`, `Rabs theta <= 3`,
           `xi_spec (cyl_to_strip rho theta) X -> fst X < 0` (hence `~ c_is_zero X`).
      4. `cyl_eta_nonzero_low_height`: for `-1/2 < rho < 1/2`, `Rabs theta <= 3`,
           `~ cyl_eta_has_val rho theta cyl_zero`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra Lia Rseries SeqProp Ratan.
From SBP Require Import N05_ContinuousLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85m1_PsiEtaKernel P87c_PsiEtaModular
                        P87d_EtaZeroMirror P87e_CylinderEta
                        P87f_MirrorShellAsymmetry.

Open Scope R_scope.

(** Elementary lower bound `3 < PI` from `Stdlib.Reals.Ratan.PI_tg`. *)
Lemma PI_gt_3 : 3 < PI.
Proof.
  pose proof (PI_ineq 3) as [Hlo _].
  replace (sum_f_R0 (tg_alt PI_tg) (S (2 * 3))) with (33976 / 45045) in Hlo
    by (unfold tg_alt, PI_tg; simpl; field).
  lra.
Qed.

(** Elementary exponential lower bound `11 < exp PI` from `exp_ineq1` and `3 < PI`. *)
Lemma exp_PI_gt_11 : 11 < exp PI.
Proof.
  pose proof PI_gt_3 as Hpi.
  assert (Hstep : 3 / 2 < exp (PI / 6)).
  { pose proof (exp_ineq1 (PI / 6) ltac:(lra)). lra. }
  assert (Hexp2 : 9 / 4 < exp (PI / 3)).
  { replace (PI / 3) with (PI / 6 + PI / 6) by field. rewrite exp_plus. nra. }
  assert (Hexp3 : 27 / 8 < exp (PI / 2)).
  { replace (PI / 2) with (PI / 3 + PI / 6) by field. rewrite exp_plus. nra. }
  replace PI with (PI / 2 + PI / 2) by field. rewrite exp_plus. nra.
Qed.

(** Exact pole-term dominance: for `-1/2 < rho < 1/2` and ALL `theta : R`,
    `fst (xi_pole_term (cyl_to_strip rho theta)) < - / (5/4 + theta^2)`. *)
Lemma xi_pole_re_upper : forall rho theta,
  - (1 / 2) < rho < 1 / 2 ->
  fst (xi_pole_term (cyl_to_strip rho theta)) < - / (5 / 4 + theta * theta).
Proof.
  intros rho theta [H1 H2].
  rewrite xi_pole_term_cyl; cbn [fst].
  set (A := 1 / 4 - rho * rho + theta * theta).
  assert (HA_pos : 0 < A) by (unfold A; nra).
  assert (HA_le : A <= 1 / 4 + theta * theta) by (unfold A; nra).
  assert (Hr2 : 4 * rho * rho < 1) by nra.
  assert (Ht2 : 0 <= theta * theta) by nra.
  assert (H4r : 4 * rho * rho * (theta * theta) < A) by (unfold A; nra).
  assert (HD_pos : 0 < xi_pole_denom rho theta)
    by (apply xi_pole_denom_pos; lra).
  assert (HD_lt : xi_pole_denom rho theta < A * (5 / 4 + theta * theta)).
  { unfold xi_pole_denom.
    replace ((rho * rho - 1 / 4 - theta * theta) * (rho * rho - 1 / 4 - theta * theta))
      with (A * A) by (unfold A; ring).
    replace ((2 * rho * theta) * (2 * rho * theta))
      with (4 * rho * rho * (theta * theta)) by ring.
    nra. }
  assert (Hnum : rho * rho - 1 / 4 - theta * theta = - A) by (unfold A; ring).
  rewrite Hnum.
  assert (Hpos5 : 0 < 5 / 4 + theta * theta) by nra.
  unfold Rdiv.
  replace (- A * / xi_pole_denom rho theta) with (- (A * / xi_pole_denom rho theta)) by ring.
  apply Ropp_lt_contravar.
  apply (Rmult_lt_reg_r (xi_pole_denom rho theta)); [exact HD_pos |].
  rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  apply (Rmult_lt_reg_l (5 * / 4 + theta * theta)); [lra |].
  rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by lra.
  lra.
Qed.

(** Exponential domination of `fst (xi_integrand)` on `t >= 1` for `-1/2 < rho < 1/2`. *)
Lemma xi_integrand_re_dom : forall rho theta t,
  - (1 / 2) < rho < 1 / 2 -> 1 <= t ->
  Rabs (fst (xi_integrand (cyl_to_strip rho theta) t)) <=
    (2 * / (1 - exp (- PI))) * exp (- PI * t).
Proof.
  intros rho theta t [H1 H2] Ht.
  destruct (xi_integrand_cyl_re_im rho theta t ltac:(lra)) as [Hre _].
  rewrite Hre.
  assert (Hln : 0 <= ln t).
  { rewrite <- ln_1. destruct Ht as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hp1 : exp (- (3 / 4) * ln t) * exp (rho / 2 * ln t) <= 1).
  { rewrite <- exp_plus, <- exp_0.
    destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - (3 / 4) * ln t + rho / 2 * ln t <= 0)) as [Hlt | Heq].
    - left; apply exp_increasing; exact Hlt.
    - rewrite Heq; right; reflexivity. }
  assert (Hp2 : exp (- (3 / 4) * ln t) * exp (- rho / 2 * ln t) <= 1).
  { rewrite <- exp_plus, <- exp_0.
    destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - (3 / 4) * ln t + - rho / 2 * ln t <= 0)) as [Hlt | Heq].
    - left; apply exp_increasing; exact Hlt.
    - rewrite Heq; right; reflexivity. }
  pose proof (psi_val_decay_ge1 t Ht) as [Hpsi0 Hpsi_ub].
  pose proof (COS_bound (theta / 2 * ln t)) as [Hc1 Hc2].
  assert (Hcos : Rabs (cos (theta / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
  assert (Hfac_pos : 0 <= exp (- (3 / 4) * ln t) * (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t))).
  { pose proof (exp_pos (- (3 / 4) * ln t)); pose proof (exp_pos (rho / 2 * ln t));
    pose proof (exp_pos (- rho / 2 * ln t)); nra. }
  assert (Hfac_le : exp (- (3 / 4) * ln t) * (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t)) <= 2) by lra.
  rewrite Rabs_mult, Rabs_pos_eq by nra.
  apply Rle_trans with (psi_val t * exp (- (3 / 4) * ln t) *
                          (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t)) * 1);
    [apply Rmult_le_compat_l; [| exact Hcos];
     replace (psi_val t * exp (- (3 / 4) * ln t) * (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t)))
       with (psi_val t * (exp (- (3 / 4) * ln t) * (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t)))) by ring;
     nra |].
  replace (psi_val t * exp (- (3 / 4) * ln t) * (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t)) * 1)
    with (psi_val t * (exp (- (3 / 4) * ln t) * (exp (rho / 2 * ln t) + exp (- rho / 2 * ln t)))) by ring.
  apply Rle_trans with (psi_val t * 2); [nra |].
  nra.
Qed.

(** Uniform bound on the real part of the `xi` integral: `|fst J| < 1 / 15`. *)
Lemma xi_integral_re_bound : forall rho theta (J : C),
  - (1 / 2) < rho < 1 / 2 ->
  improper_int_1_inf (fun t => fst (xi_integrand (cyl_to_strip rho theta) t)) (fst J) ->
  Rabs (fst J) < 1 / 15.
Proof.
  intros rho theta J Hrho Hre.
  pose proof PI_gt_3 as Hpi.
  pose proof exp_PI_gt_11 as Hexp.
  assert (Hepi : exp (- PI) < / 11).
  { rewrite exp_Ropp. apply Rinv_lt_contravar; nra. }
  assert (H1m : 10 / 11 < 1 - exp (- PI)) by lra.
  set (C0 := 2 * / (1 - exp (- PI))).
  assert (HC0 : 0 < C0) by (unfold C0; apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]).
  assert (Hdom_int : improper_int_1_inf (fun t => C0 * exp (- PI * t)) (C0 * (exp (- PI) / PI))).
  { apply improper_int_1_inf_scale. apply improper_int_1_inf_exp_decay. lra. }
  pose proof (improper_int_1_inf_bound _ _ _ _
                (fun t Ht => xi_integrand_re_dom rho theta t Hrho Ht) Hre Hdom_int) as Hbd.
  apply Rle_lt_trans with (C0 * (exp (- PI) / PI)); [exact Hbd |].
  assert (Hinv1 : / (1 - exp (- PI)) < 11 / 10).
  { apply (Rmult_lt_reg_l (1 - exp (- PI))); [lra |].
    rewrite Rinv_r by lra. lra. }
  assert (Hinv2 : / PI < / 3) by (apply Rinv_lt_contravar; lra).
  pose proof (exp_pos (- PI)).
  unfold C0, Rdiv in *.
  assert (Hinv1_pos : 0 < / (1 - exp (- PI))) by (apply Rinv_0_lt_compat; lra).
  assert (Hinv2_pos : 0 < / PI) by (apply Rinv_0_lt_compat; lra).
  assert (Hp1 : exp (- PI) * / PI < / 11 * / 3) by nra.
  assert (Hprod : 2 * / (1 - exp (- PI)) * (exp (- PI) * / PI) < 2 * (11 / 10) * (/ 11 * / 3)) by nra.
  lra.
Qed.

(** Main Theorem (Low-Height Zero-Free Band for `xi`):
    for EVERY `rho` in `(-1/2, 1/2)` and EVERY `|theta| <= 3`, `fst X < 0`,
    hence `xi(cyl_to_strip rho theta) <> 0`. *)
Theorem xi_re_neg_low_height : forall rho theta X,
  - (1 / 2) < rho < 1 / 2 ->
  Rabs theta <= 3 ->
  xi_spec (cyl_to_strip rho theta) X ->
  fst X < 0 /\ ~ c_is_zero X.
Proof.
  intros rho theta X Hrho Hth [J [Hre [_ ->]]].
  unfold c_add; cbn [fst].
  pose proof (xi_pole_re_upper rho theta Hrho) as Hpole.
  pose proof (xi_integral_re_bound rho theta J Hrho Hre) as Hint.
  assert (Hth2 : theta * theta <= 9).
  { pose proof (Rle_abs theta); pose proof (Rle_abs (- theta)); rewrite Rabs_Ropp in *; nra. }
  assert (Hpole_num : fst (xi_pole_term (cyl_to_strip rho theta)) < - (4 / 41)).
  { apply Rlt_le_trans with (- / (5 / 4 + theta * theta)); [exact Hpole |].
    apply Ropp_le_contravar.
    replace (4 / 41) with (/ (41 / 4)) by field.
    apply Rinv_le_contravar; nra. }
  pose proof (Rle_abs (fst J)).
  assert (Hneg : fst (xi_pole_term (cyl_to_strip rho theta)) + fst J < 0) by lra.
  split; [exact Hneg |].
  intros Hz. unfold c_is_zero, c_zero in Hz.
  pose proof (f_equal fst Hz) as H0; cbn [fst] in H0; lra.
Qed.

(** Corollary (Low-Height Zero-Free Band on the SBP Cylinder):
    no `.zero` sentinel of `eta` lies in `-1/2 < rho < 1/2, |theta| <= 3`. *)
Theorem cyl_eta_nonzero_low_height : forall rho theta,
  - (1 / 2) < rho < 1 / 2 ->
  Rabs theta <= 3 ->
  ~ cyl_eta_has_val rho theta cyl_zero.
Proof.
  intros rho theta Hrho Hth Hz.
  destruct (xi_exists (cyl_to_strip rho theta)) as [X HX].
  destruct (xi_re_neg_low_height rho theta X Hrho Hth HX) as [_ Hnz].
  apply Hnz.
  apply (proj1 (eta_zero_iff_xi_zero (cyl_to_strip rho theta) X
                  (proj1 (cyl_in_strip_iff rho theta) Hrho) HX)).
  exact (proj1 (cyl_eta_zero_iff rho theta) Hz).
Qed.

(** ========================================================================= *)
(** 4. VARIANT (BASE-B) TRANSPORT & REBASE INVARIANCE                         *)
(** ========================================================================= *)

Definition variant_coord (lnB inv : R) : R := inv / lnB.
Definition variant_low_height_cutoff (lnB : R) : R := 3 / Rabs lnB.
Definition variant_strip_halfwidth (lnB : R) : R := 1 / (2 * Rabs lnB).

Lemma variant_rebase_law : forall lnB1 lnB2 r1,
  lnB1 <> 0 -> lnB2 <> 0 ->
  lnB2 * (r1 * (lnB1 / lnB2)) = lnB1 * r1.
Proof.
  intros lnB1 lnB2 r1 H1 H2; field; exact H2.
Qed.

Lemma variant_ratio_invariant : forall lnB r,
  lnB <> 0 ->
  Rabs r / variant_low_height_cutoff lnB = Rabs (lnB * r) / 3.
Proof.
  intros lnB r HlnB.
  unfold variant_low_height_cutoff.
  rewrite Rabs_mult.
  assert (Hpos : 0 < Rabs lnB) by (apply Rabs_pos_lt; exact HlnB).
  field; lra.
Qed.

(** Variant (base-B) form of the low-height zero-free band:
    for ANY base `lnB <> 0`, every variant pair `(r_rho, r_theta)` with
    `|r_rho| < 1 / (2 |lnB|)` and `|r_theta| <= 3 / |lnB|` decodes to a
    point in the invariant band `-1/2 < rho < 1/2, |theta| <= 3`, hence
    cannot hit `cyl_zero`. *)
Theorem cyl_eta_nonzero_low_height_variant : forall lnB r_rho r_theta,
  lnB <> 0 ->
  Rabs r_rho < variant_strip_halfwidth lnB ->
  Rabs r_theta <= variant_low_height_cutoff lnB ->
  ~ cyl_eta_has_val (lnB * r_rho) (lnB * r_theta) cyl_zero.
Proof.
  intros lnB r_rho r_theta HlnB Hrr Hrt.
  assert (Hpos : 0 < Rabs lnB) by (apply Rabs_pos_lt; exact HlnB).
  unfold variant_strip_halfwidth in Hrr; unfold variant_low_height_cutoff in Hrt.
  assert (Hrho_abs : Rabs (lnB * r_rho) < 1 / 2).
  { rewrite Rabs_mult.
    assert (Hmul : Rabs lnB * Rabs r_rho < Rabs lnB * (1 / (2 * Rabs lnB)))
      by (apply Rmult_lt_compat_l; assumption).
    replace (Rabs lnB * (1 / (2 * Rabs lnB))) with (1 / 2) in Hmul by (field; lra); exact Hmul. }
  assert (Hth_abs : Rabs (lnB * r_theta) <= 3).
  { rewrite Rabs_mult.
    assert (Hmul : Rabs lnB * Rabs r_theta <= Rabs lnB * (3 / Rabs lnB))
      by (apply Rmult_le_compat_l; lra).
    replace (Rabs lnB * (3 / Rabs lnB)) with 3 in Hmul by (field; lra); exact Hmul. }
  apply cyl_eta_nonzero_low_height; [| exact Hth_abs].
  unfold Rabs in Hrho_abs; destruct (Rcase_abs (lnB * r_rho)) in Hrho_abs; lra.
Qed.

(** Exact rebase transport of the variant low-height zero-free band from
    any base `lnB1 <> 0` to any base `lnB2 <> 0`. *)
Theorem cyl_eta_nonzero_low_height_rebase : forall lnB1 lnB2 r_rho1 r_theta1,
  lnB1 <> 0 -> lnB2 <> 0 ->
  Rabs r_rho1 < variant_strip_halfwidth lnB1 ->
  Rabs r_theta1 <= variant_low_height_cutoff lnB1 ->
  ~ cyl_eta_has_val (lnB2 * (r_rho1 * (lnB1 / lnB2)))
                    (lnB2 * (r_theta1 * (lnB1 / lnB2))) cyl_zero.
Proof.
  intros lnB1 lnB2 r_rho1 r_theta1 H1 H2 Hrr Hrt.
  rewrite !variant_rebase_law by assumption.
  exact (cyl_eta_nonzero_low_height_variant lnB1 r_rho1 r_theta1 H1 Hrr Hrt).
Qed.
