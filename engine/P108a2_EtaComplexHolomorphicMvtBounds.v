(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108a2_EtaComplexHolomorphicMvtBounds.v — Pairwise MVT Derivative
    Bounds for Critical-Strip Eta Analytic Continuation.

    Part 2 of [P108a2_EtaComplexHolomorphic]:
      - [exp_neg_pos_ln_ge], [deriv_x_pow_ln1_bound], [deriv_x_pow_ln2_bound].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra.
From SBP Require Import P108a2_EtaComplexHolomorphicCore.

Open Scope R_scope.

Lemma exp_neg_pos_ln_ge : forall (alpha a b : R),
  0 <= alpha -> 1 <= a -> a <= b ->
  exp (- alpha * ln b) <= exp (- alpha * ln a).
Proof.
  intros alpha a b Ha H1 Hab.
  assert (Hln : ln a <= ln b).
  { destruct Hab as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hle : - alpha * ln b <= - alpha * ln a) by nra.
  destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

Lemma deriv_x_pow_ln1_bound : forall (a sg t d0 : R),
  1 <= a -> 0 < d0 -> d0 < sg ->
  let u1 := fun x => ln x * exp (- sg * ln x) * cos (t * ln x) in
  let v1 := fun x => - ln x * exp (- sg * ln x) * sin (t * ln x) in
  Rabs (u1 (a + 1) - u1 a) <= (1 + (Rabs sg + Rabs t) / d0) * exp (- (1 + sg - d0) * ln a) /\
  Rabs (v1 (a + 1) - v1 a) <= (1 + (Rabs sg + Rabs t) / d0) * exp (- (1 + sg - d0) * ln a).
Proof.
  intros a sg t d0 Ha Hd0 Hsg u1 v1.
  set (u1' := fun x => (exp (- sg * ln x) / x) *
                       ((1 - sg * ln x) * cos (t * ln x) - t * ln x * sin (t * ln x))).
  set (v1' := fun x => - (exp (- sg * ln x) / x) *
                       ((1 - sg * ln x) * sin (t * ln x) + t * ln x * cos (t * ln x))).
  assert (Hu1_d : forall x, a <= x <= a + 1 -> derivable_pt_lim u1 x (u1' x)).
  { intros x [Hx1 _]. assert (Hx0 : 0 < x) by lra.
    pose proof (derivable_pt_lim_ln x Hx0) as Hln.
    assert (He : derivable_pt_lim (fun y => exp (- sg * ln y)) x (exp (- sg * ln x) * (- sg * / x))).
    { exact (derivable_pt_lim_comp _ exp x _ _ (derivable_pt_lim_scal ln (- sg) x (/ x) Hln) (derivable_pt_lim_exp _)). }
    assert (Hc : derivable_pt_lim (fun y => cos (t * ln y)) x (- sin (t * ln x) * (t * / x))).
    { exact (derivable_pt_lim_comp _ cos x _ _ (derivable_pt_lim_scal ln t x (/ x) Hln) (derivable_pt_lim_cos _)). }
    pose proof (derivable_pt_lim_mult ln (fun y => exp (- sg * ln y)) x _ _ Hln He) as H12.
    pose proof (derivable_pt_lim_mult (fun y => ln y * exp (- sg * ln y)) (fun y => cos (t * ln y)) x _ _ H12 Hc) as Hall.
    intros eps Heps. destruct (Hall eps Heps) as [d Hd].
    exists d. intros h Hh1 Hh2.
    replace ((u1 (x + h) - u1 x) / h - u1' x)
      with (((fun y => ln y * exp (- sg * ln y) * cos (t * ln y)) (x + h) -
             (fun y => ln y * exp (- sg * ln y) * cos (t * ln y)) x) / h -
            ((/ x * exp (- sg * ln x) + ln x * (exp (- sg * ln x) * (- sg * / x))) * cos (t * ln x) +
             ln x * exp (- sg * ln x) * (- sin (t * ln x) * (t * / x))))
      by (unfold u1, u1'; field; lra).
    apply Hd; assumption. }
  assert (Hv1_d : forall x, a <= x <= a + 1 -> derivable_pt_lim v1 x (v1' x)).
  { intros x [Hx1 _]. assert (Hx0 : 0 < x) by lra.
    pose proof (derivable_pt_lim_ln x Hx0) as Hln.
    assert (He : derivable_pt_lim (fun y => exp (- sg * ln y)) x (exp (- sg * ln x) * (- sg * / x))).
    { exact (derivable_pt_lim_comp _ exp x _ _ (derivable_pt_lim_scal ln (- sg) x (/ x) Hln) (derivable_pt_lim_exp _)). }
    assert (Hs : derivable_pt_lim (fun y => sin (t * ln y)) x (cos (t * ln x) * (t * / x))).
    { exact (derivable_pt_lim_comp _ sin x _ _ (derivable_pt_lim_scal ln t x (/ x) Hln) (derivable_pt_lim_sin _)). }
    pose proof (derivable_pt_lim_mult ln (fun y => exp (- sg * ln y)) x _ _ Hln He) as H12.
    pose proof (derivable_pt_lim_mult (fun y => ln y * exp (- sg * ln y)) (fun y => sin (t * ln y)) x _ _ H12 Hs) as H123.
    pose proof (derivable_pt_lim_scal (fun y => ln y * exp (- sg * ln y) * sin (t * ln y)) (- 1) x _ H123) as Hall.
    intros eps Heps. destruct (Hall eps Heps) as [d Hd].
    exists d. intros h Hh1 Hh2.
    replace ((v1 (x + h) - v1 x) / h - v1' x)
      with ((mult_real_fct (- 1) (fun y => ln y * exp (- sg * ln y) * sin (t * ln y)) (x + h) -
             mult_real_fct (- 1) (fun y => ln y * exp (- sg * ln y) * sin (t * ln y)) x) / h -
            - 1 * ((/ x * exp (- sg * ln x) + ln x * (exp (- sg * ln x) * (- sg * / x))) * sin (t * ln x) +
                   ln x * exp (- sg * ln x) * (cos (t * ln x) * (t * / x))))
      by (unfold v1, v1', mult_real_fct; field; lra).
    apply Hd; assumption. }
  assert (Hbd : forall x, a <= x <= a + 1 ->
    Rabs (u1' x) <= (1 + (Rabs sg + Rabs t) / d0) * exp (- (1 + sg - d0) * ln a) /\
    Rabs (v1' x) <= (1 + (Rabs sg + Rabs t) / d0) * exp (- (1 + sg - d0) * ln a)).
  { intros x [Hx1 Hx2].
    assert (Hx_ge1 : 1 <= x) by lra.
    assert (Hx0 : 0 < x) by lra.
    assert (Hln0 : 0 <= ln x).
    { rewrite <- ln_1; destruct Hx_ge1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    pose proof (ln_le_exp_div_pos d0 x Hd0 Hx_ge1) as Hln_bd.
    assert (He_ge1 : 1 <= exp (d0 * ln x)).
    { rewrite <- exp_0. destruct (Rle_lt_or_eq_dec 0 (d0 * ln x) ltac:(nra)) as [Hlt | Heq];
      [left; apply exp_increasing; exact Hlt | rewrite <- Heq; right; reflexivity]. }
    assert (Hfac : exp (- sg * ln x) / x = exp (- (1 + sg) * ln x)).
    { replace (exp (- sg * ln x) / x) with (exp (- sg * ln x) * / exp (ln x))
        by (rewrite exp_ln; [reflexivity | exact Hx0]).
      rewrite <- exp_Ropp, <- exp_plus. f_equal; ring. }
    assert (Hpow_le : exp (- (1 + sg - d0) * ln x) <= exp (- (1 + sg - d0) * ln a)).
    { apply exp_neg_pos_ln_ge; lra. }
    assert (Hbra : 1 + (Rabs sg + Rabs t) * ln x <= (1 + (Rabs sg + Rabs t) / d0) * exp (d0 * ln x)).
    { pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      assert (Hterm : (Rabs sg + Rabs t) * ln x <= (Rabs sg + Rabs t) * (exp (d0 * ln x) / d0)) by nra.
      replace ((Rabs sg + Rabs t) * (exp (d0 * ln x) / d0))
        with (((Rabs sg + Rabs t) / d0) * exp (d0 * ln x)) in Hterm by (field; lra).
      nra. }
    assert (Hprod : exp (- (1 + sg) * ln x) * (1 + (Rabs sg + Rabs t) * ln x) <=
                    (1 + (Rabs sg + Rabs t) / d0) * exp (- (1 + sg - d0) * ln a)).
    { assert (H1 : exp (- (1 + sg) * ln x) * (1 + (Rabs sg + Rabs t) * ln x) <=
                   exp (- (1 + sg) * ln x) * ((1 + (Rabs sg + Rabs t) / d0) * exp (d0 * ln x))).
      { apply Rmult_le_compat_l; [left; apply exp_pos | exact Hbra]. }
      eapply Rle_trans; [exact H1 |].
      replace (exp (- (1 + sg) * ln x) * ((1 + (Rabs sg + Rabs t) / d0) * exp (d0 * ln x)))
        with ((1 + (Rabs sg + Rabs t) / d0) * (exp (- (1 + sg) * ln x) * exp (d0 * ln x))) by ring.
      rewrite <- exp_plus.
      replace (- (1 + sg) * ln x + d0 * ln x) with (- (1 + sg - d0) * ln x) by ring.
      apply Rmult_le_compat_l; [| exact Hpow_le].
      pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      unfold Rdiv; assert (0 < / d0) by (apply Rinv_0_lt_compat; exact Hd0); nra. }
    pose proof (COS_bound (t * ln x)) as Hc.
    pose proof (SIN_bound (t * ln x)) as Hs.
    assert (Hc1 : Rabs (cos (t * ln x)) <= 1) by (unfold Rabs; destruct Rcase_abs; lra).
    assert (Hs1 : Rabs (sin (t * ln x)) <= 1) by (unfold Rabs; destruct Rcase_abs; lra).
    split.
    - unfold u1'. rewrite Hfac, Rabs_mult, Rabs_pos_eq by (left; apply exp_pos).
      eapply Rle_trans; [| exact Hprod].
      apply Rmult_le_compat_l; [left; apply exp_pos |].
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite Rabs_Ropp, !Rabs_mult.
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rmult_le_compat_r; [apply Rabs_pos | apply Rabs_triang] |].
      rewrite Rabs_R1, Rabs_Ropp, Rabs_mult, (Rabs_pos_eq (ln x) Hln0).
      pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      assert (Ht1 : (1 + Rabs sg * ln x) * Rabs (cos (t * ln x)) <= 1 + Rabs sg * ln x)
        by (assert (0 <= 1 + Rabs sg * ln x) by nra; nra).
      assert (Ht2 : Rabs t * ln x * Rabs (sin (t * ln x)) <= Rabs t * ln x)
        by (assert (0 <= Rabs t * ln x) by nra; nra).
      lra.
    - unfold v1'. rewrite Rabs_mult, Rabs_Ropp, Hfac, Rabs_pos_eq by (left; apply exp_pos).
      eapply Rle_trans; [| exact Hprod].
      apply Rmult_le_compat_l; [left; apply exp_pos |].
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult.
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rmult_le_compat_r; [apply Rabs_pos | apply Rabs_triang] |].
      rewrite Rabs_R1, Rabs_Ropp, Rabs_mult, (Rabs_pos_eq (ln x) Hln0).
      pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      assert (Ht1 : (1 + Rabs sg * ln x) * Rabs (sin (t * ln x)) <= 1 + Rabs sg * ln x)
        by (assert (0 <= 1 + Rabs sg * ln x) by nra; nra).
      assert (Ht2 : Rabs t * ln x * Rabs (cos (t * ln x)) <= Rabs t * ln x)
        by (assert (0 <= Rabs t * ln x) by nra; nra).
      lra. }
  destruct (MVT_cor2 u1 u1' a (a + 1) ltac:(lra) Hu1_d) as [c1 [Heq1 Hr1]].
  destruct (MVT_cor2 v1 v1' a (a + 1) ltac:(lra) Hv1_d) as [c2 [Heq2 Hr2]].
  split.
  - rewrite Heq1. replace (a + 1 - a) with 1 by ring. rewrite Rmult_1_r.
    apply (proj1 (Hbd c1 ltac:(lra))).
  - rewrite Heq2. replace (a + 1 - a) with 1 by ring. rewrite Rmult_1_r.
    apply (proj2 (Hbd c2 ltac:(lra))).
Qed.

Lemma deriv_x_pow_ln2_bound : forall (a sg t d0 : R),
  1 <= a -> 0 < d0 -> 2 * d0 < sg ->
  let u2 := fun x => (ln x * ln x) * exp (- sg * ln x) * cos (t * ln x) in
  let v2 := fun x => - (ln x * ln x) * exp (- sg * ln x) * sin (t * ln x) in
  Rabs (u2 (a + 1) - u2 a) <= (2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * exp (- (1 + sg - 2 * d0) * ln a) /\
  Rabs (v2 (a + 1) - v2 a) <= (2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * exp (- (1 + sg - 2 * d0) * ln a).
Proof.
  intros a sg t d0 Ha Hd0 Hsg u2 v2.
  set (u2' := fun x => (exp (- sg * ln x) / x) *
                       ((2 * ln x - sg * (ln x * ln x)) * cos (t * ln x) -
                        t * (ln x * ln x) * sin (t * ln x))).
  set (v2' := fun x => - (exp (- sg * ln x) / x) *
                       ((2 * ln x - sg * (ln x * ln x)) * sin (t * ln x) +
                        t * (ln x * ln x) * cos (t * ln x))).
  assert (Hu2_d : forall x, a <= x <= a + 1 -> derivable_pt_lim u2 x (u2' x)).
  { intros x [Hx1 _]. assert (Hx0 : 0 < x) by lra.
    pose proof (derivable_pt_lim_ln x Hx0) as Hln.
    pose proof (derivable_pt_lim_mult ln ln x (/ x) (/ x) Hln Hln) as Hln2.
    assert (He : derivable_pt_lim (fun y => exp (- sg * ln y)) x (exp (- sg * ln x) * (- sg * / x))).
    { exact (derivable_pt_lim_comp _ exp x _ _ (derivable_pt_lim_scal ln (- sg) x (/ x) Hln) (derivable_pt_lim_exp _)). }
    assert (Hc : derivable_pt_lim (fun y => cos (t * ln y)) x (- sin (t * ln x) * (t * / x))).
    { exact (derivable_pt_lim_comp _ cos x _ _ (derivable_pt_lim_scal ln t x (/ x) Hln) (derivable_pt_lim_cos _)). }
    pose proof (derivable_pt_lim_mult (fun y => ln y * ln y) (fun y => exp (- sg * ln y)) x _ _ Hln2 He) as H12.
    pose proof (derivable_pt_lim_mult (fun y => (ln y * ln y) * exp (- sg * ln y)) (fun y => cos (t * ln y)) x _ _ H12 Hc) as Hall.
    intros eps Heps. destruct (Hall eps Heps) as [d Hd].
    exists d. intros h Hh1 Hh2.
    replace ((u2 (x + h) - u2 x) / h - u2' x)
      with (((fun y => (ln y * ln y) * exp (- sg * ln y) * cos (t * ln y)) (x + h) -
             (fun y => (ln y * ln y) * exp (- sg * ln y) * cos (t * ln y)) x) / h -
            (((/ x * ln x + ln x * / x) * exp (- sg * ln x) +
              (ln x * ln x) * (exp (- sg * ln x) * (- sg * / x))) * cos (t * ln x) +
             (ln x * ln x) * exp (- sg * ln x) * (- sin (t * ln x) * (t * / x))))
      by (unfold u2, u2'; field; lra).
    apply Hd; assumption. }
  assert (Hv2_d : forall x, a <= x <= a + 1 -> derivable_pt_lim v2 x (v2' x)).
  { intros x [Hx1 _]. assert (Hx0 : 0 < x) by lra.
    pose proof (derivable_pt_lim_ln x Hx0) as Hln.
    pose proof (derivable_pt_lim_mult ln ln x (/ x) (/ x) Hln Hln) as Hln2.
    assert (He : derivable_pt_lim (fun y => exp (- sg * ln y)) x (exp (- sg * ln x) * (- sg * / x))).
    { exact (derivable_pt_lim_comp _ exp x _ _ (derivable_pt_lim_scal ln (- sg) x (/ x) Hln) (derivable_pt_lim_exp _)). }
    assert (Hs : derivable_pt_lim (fun y => sin (t * ln y)) x (cos (t * ln x) * (t * / x))).
    { exact (derivable_pt_lim_comp _ sin x _ _ (derivable_pt_lim_scal ln t x (/ x) Hln) (derivable_pt_lim_sin _)). }
    pose proof (derivable_pt_lim_mult (fun y => ln y * ln y) (fun y => exp (- sg * ln y)) x _ _ Hln2 He) as H12.
    pose proof (derivable_pt_lim_mult (fun y => (ln y * ln y) * exp (- sg * ln y)) (fun y => sin (t * ln y)) x _ _ H12 Hs) as H123.
    pose proof (derivable_pt_lim_scal (fun y => (ln y * ln y) * exp (- sg * ln y) * sin (t * ln y)) (- 1) x _ H123) as Hall.
    intros eps Heps. destruct (Hall eps Heps) as [d Hd].
    exists d. intros h Hh1 Hh2.
    replace ((v2 (x + h) - v2 x) / h - v2' x)
      with ((mult_real_fct (- 1) (fun y => (ln y * ln y) * exp (- sg * ln y) * sin (t * ln y)) (x + h) -
             mult_real_fct (- 1) (fun y => (ln y * ln y) * exp (- sg * ln y) * sin (t * ln y)) x) / h -
            - 1 * (((/ x * ln x + ln x * / x) * exp (- sg * ln x) +
                    (ln x * ln x) * (exp (- sg * ln x) * (- sg * / x))) * sin (t * ln x) +
                   (ln x * ln x) * exp (- sg * ln x) * (cos (t * ln x) * (t * / x))))
      by (unfold v2, v2', mult_real_fct; field; lra).
    apply Hd; assumption. }
  assert (Hbd : forall x, a <= x <= a + 1 ->
    Rabs (u2' x) <= (2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * exp (- (1 + sg - 2 * d0) * ln a) /\
    Rabs (v2' x) <= (2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * exp (- (1 + sg - 2 * d0) * ln a)).
  { intros x [Hx1 Hx2].
    assert (Hx_ge1 : 1 <= x) by lra.
    assert (Hx0 : 0 < x) by lra.
    assert (Hln0 : 0 <= ln x).
    { rewrite <- ln_1; destruct Hx_ge1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    pose proof (ln_le_exp_div_pos d0 x Hd0 Hx_ge1) as Hln_bd.
    assert (He_ge1 : 1 <= exp (d0 * ln x)).
    { rewrite <- exp_0. destruct (Rle_lt_or_eq_dec 0 (d0 * ln x) ltac:(nra)) as [Hlt | Heq];
      [left; apply exp_increasing; exact Hlt | rewrite <- Heq; right; reflexivity]. }
    assert (Hfac : exp (- sg * ln x) / x = exp (- (1 + sg) * ln x)).
    { replace (exp (- sg * ln x) / x) with (exp (- sg * ln x) * / exp (ln x))
        by (rewrite exp_ln; [reflexivity | exact Hx0]).
      rewrite <- exp_Ropp, <- exp_plus. f_equal; ring. }
    assert (Hpow_le : exp (- (1 + sg - 2 * d0) * ln x) <= exp (- (1 + sg - 2 * d0) * ln a)).
    { apply exp_neg_pos_ln_ge; lra. }
    assert (Hln2_bd : ln x * ln x <= (exp (d0 * ln x) * exp (d0 * ln x)) / (d0 * d0)).
    { assert (Hsq : ln x * ln x <= (exp (d0 * ln x) / d0) * (exp (d0 * ln x) / d0)) by nra.
      replace ((exp (d0 * ln x) / d0) * (exp (d0 * ln x) / d0))
        with ((exp (d0 * ln x) * exp (d0 * ln x)) / (d0 * d0)) in Hsq by (field; lra).
      exact Hsq. }
    assert (Hbra : 2 * ln x + (Rabs sg + Rabs t) * (ln x * ln x) <=
                   (2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * (exp (d0 * ln x) * exp (d0 * ln x))).
    { pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      assert (H1 : 2 * ln x <= (2 / d0) * (exp (d0 * ln x) * exp (d0 * ln x))).
      { assert (Ht : 2 * ln x <= 2 * (exp (d0 * ln x) / d0)) by lra.
        replace (2 * (exp (d0 * ln x) / d0)) with ((2 / d0) * exp (d0 * ln x)) in Ht by (field; lra).
        assert (H2d : 0 < 2 / d0) by (apply Rdiv_lt_0_compat; lra).
        nra. }
      assert (H2 : (Rabs sg + Rabs t) * (ln x * ln x) <=
                   ((Rabs sg + Rabs t) / (d0 * d0)) * (exp (d0 * ln x) * exp (d0 * ln x))).
      { assert (Ht : (Rabs sg + Rabs t) * (ln x * ln x) <=
                     (Rabs sg + Rabs t) * ((exp (d0 * ln x) * exp (d0 * ln x)) / (d0 * d0))) by nra.
        replace ((Rabs sg + Rabs t) * ((exp (d0 * ln x) * exp (d0 * ln x)) / (d0 * d0)))
          with (((Rabs sg + Rabs t) / (d0 * d0)) * (exp (d0 * ln x) * exp (d0 * ln x))) in Ht by (field; lra).
        exact Ht. }
      lra. }
    assert (Hprod : exp (- (1 + sg) * ln x) * (2 * ln x + (Rabs sg + Rabs t) * (ln x * ln x)) <=
                    (2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * exp (- (1 + sg - 2 * d0) * ln a)).
    { assert (H1 : exp (- (1 + sg) * ln x) * (2 * ln x + (Rabs sg + Rabs t) * (ln x * ln x)) <=
                   exp (- (1 + sg) * ln x) *
                     ((2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * (exp (d0 * ln x) * exp (d0 * ln x)))).
      { apply Rmult_le_compat_l; [left; apply exp_pos | exact Hbra]. }
      eapply Rle_trans; [exact H1 |].
      replace (exp (- (1 + sg) * ln x) *
                 ((2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) * (exp (d0 * ln x) * exp (d0 * ln x))))
        with ((2 / d0 + (Rabs sg + Rabs t) / (d0 * d0)) *
              (exp (- (1 + sg) * ln x) * exp (d0 * ln x) * exp (d0 * ln x))) by ring.
      rewrite <- !exp_plus.
      replace (- (1 + sg) * ln x + d0 * ln x + d0 * ln x) with (- (1 + sg - 2 * d0) * ln x) by ring.
      apply Rmult_le_compat_l; [| exact Hpow_le].
      pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      assert (0 < 2 / d0) by (apply Rdiv_lt_0_compat; lra).
      assert (0 < / (d0 * d0)) by (apply Rinv_0_lt_compat; nra).
      unfold Rdiv; nra. }
    pose proof (COS_bound (t * ln x)) as Hc.
    pose proof (SIN_bound (t * ln x)) as Hs.
    assert (Hc1 : Rabs (cos (t * ln x)) <= 1) by (unfold Rabs; destruct Rcase_abs; lra).
    assert (Hs1 : Rabs (sin (t * ln x)) <= 1) by (unfold Rabs; destruct Rcase_abs; lra).
    assert (Hln2_0 : 0 <= ln x * ln x) by nra.
    split.
    - unfold u2'. rewrite Hfac, Rabs_mult, Rabs_pos_eq by (left; apply exp_pos).
      eapply Rle_trans; [| exact Hprod].
      apply Rmult_le_compat_l; [left; apply exp_pos |].
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite Rabs_Ropp, !Rabs_mult.
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rmult_le_compat_r; [apply Rabs_pos | apply Rabs_triang] |].
      rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq (ln x) Hln0), (Rabs_pos_eq 2 ltac:(lra)).
      pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      assert (Ht1 : (2 * ln x + Rabs sg * (ln x * ln x)) * Rabs (cos (t * ln x)) <= 2 * ln x + Rabs sg * (ln x * ln x))
        by (assert (0 <= 2 * ln x + Rabs sg * (ln x * ln x)) by nra; nra).
      assert (Ht2 : Rabs t * (ln x * ln x) * Rabs (sin (t * ln x)) <= Rabs t * (ln x * ln x))
        by (assert (0 <= Rabs t * (ln x * ln x)) by nra; nra).
      lra.
    - unfold v2'. rewrite Rabs_mult, Rabs_Ropp, Hfac, Rabs_pos_eq by (left; apply exp_pos).
      eapply Rle_trans; [| exact Hprod].
      apply Rmult_le_compat_l; [left; apply exp_pos |].
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult.
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rmult_le_compat_r; [apply Rabs_pos | apply Rabs_triang] |].
      rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq (ln x) Hln0), (Rabs_pos_eq 2 ltac:(lra)).
      pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
      assert (Ht1 : (2 * ln x + Rabs sg * (ln x * ln x)) * Rabs (sin (t * ln x)) <= 2 * ln x + Rabs sg * (ln x * ln x))
        by (assert (0 <= 2 * ln x + Rabs sg * (ln x * ln x)) by nra; nra).
      assert (Ht2 : Rabs t * (ln x * ln x) * Rabs (cos (t * ln x)) <= Rabs t * (ln x * ln x))
        by (assert (0 <= Rabs t * (ln x * ln x)) by nra; nra).
      lra. }
  destruct (MVT_cor2 u2 u2' a (a + 1) ltac:(lra) Hu2_d) as [c1 [Heq1 Hr1]].
  destruct (MVT_cor2 v2 v2' a (a + 1) ltac:(lra) Hv2_d) as [c2 [Heq2 Hr2]].
  split.
  - rewrite Heq1. replace (a + 1 - a) with 1 by ring. rewrite Rmult_1_r.
    apply (proj1 (Hbd c1 ltac:(lra))).
  - rewrite Heq2. replace (a + 1 - a) with 1 by ring. rewrite Rmult_1_r.
    apply (proj2 (Hbd c2 ltac:(lra))).
Qed.
