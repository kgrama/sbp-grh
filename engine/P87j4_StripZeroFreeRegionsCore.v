(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j4_StripZeroFreeRegionsCore.v — Analytic Strip Helper Bounds
    (Riemann integral unit bound, complex limit tail bound, p-series &
    harmonic bounds, elementary log/exp inequalities, horizontal r_cpow bound).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P87h_EulerPhasePositivity
                        P87j2_BoundaryEtaNonVanishing.

Open Scope R_scope.

Lemma riemann_int_unit_abs_le : forall (f : R -> R) a b M
  (Hpr : Riemann_integrable f a b),
  b - a = 1 ->
  (forall x, a <= x <= b -> Rabs (f x) <= M) ->
  Rabs (RiemannInt Hpr) <= M.
Proof.
  intros f a b M Hpr Hlen Hfx.
  assert (Hab : a <= b) by lra.
  assert (Habs : Riemann_integrable (fun u => Rabs (f u)) a b)
    by (apply RiemannInt_P16; exact Hpr).
  assert (Hbd : Riemann_integrable (fct_cte M) a b) by apply RiemannInt_P14.
  eapply Rle_trans; [apply (RiemannInt_P17 Hpr Habs Hab) |].
  eapply Rle_trans; [apply (RiemannInt_P19 Habs Hbd Hab) |].
  - intros x Hx; apply Hfx; lra.
  - rewrite (RiemannInt_P5 Hbd (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen; lra.
Qed.

Lemma c_lim_abs_le_from : forall u Z (M : nat) B,
  c_lim u Z ->
  (forall N, (M <= N)%nat -> c_abs (u N) <= B) ->
  c_abs Z <= B.
Proof.
  intros u Z M B Hlim Hbd.
  pose proof (c_lim_abs _ _ Hlim) as Ha.
  destruct (Rle_lt_dec (c_abs Z) B) as [Hle | Hgt]; [exact Hle | exfalso].
  destruct (Ha ((c_abs Z - B) / 2) ltac:(lra)) as [N HN].
  specialize (HN (Nat.max M N) ltac:(lia)).
  pose proof (Hbd (Nat.max M N) ltac:(lia)).
  unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
Qed.

Lemma pseries_3_2_ub : exists S32 : R,
  1 <= S32 /\ forall N, Rsum_nat (radial_decay (3 / 2)) N <= S32.
Proof.
  destruct (pseries_converges_gt_1 (3 / 2) ltac:(lra)) as [S32 HS32].
  assert (HS32_le : forall N, Rsum_nat (radial_decay (3 / 2)) N <= S32).
  { intros N. destruct (Rle_lt_dec (Rsum_nat (radial_decay (3 / 2)) N) S32) as [Hle | Hgt];
      [exact Hle | exfalso].
    destruct (HS32 ((Rsum_nat (radial_decay (3 / 2)) N - S32) / 2) ltac:(lra)) as [K HK].
    specialize (HK (Nat.max N K) ltac:(lia)).
    pose proof (Rsum_nat_mono (radial_decay (3 / 2)) N (Nat.max N K)
                  (radial_decay_nonneg (3 / 2)) ltac:(lia)).
    unfold R_dist in HK; destruct (Rabs_def2 _ _ HK); lra. }
  exists S32. split; [| exact HS32_le].
  pose proof (HS32_le 1%nat) as H1.
  cbn [Rsum_nat] in H1. unfold radial_decay in H1.
  change (INR 1) with 1 in H1. rewrite ln_1, Rmult_0_r, exp_0 in H1; lra.
Qed.

Lemma radial_decay_3_2_tail_le : forall M K,
  (1 <= M)%nat ->
  Rsum_nat (fun j => radial_decay (3 / 2) (M + j)%nat) K <= 2 / sqrt (INR M).
Proof.
  intros M K HM.
  set (g := fun x => - 2 * exp (- (1 / 2) * ln x)).
  assert (Hstep : forall n, (1 <= n)%nat ->
    radial_decay (3 / 2) n <= g (INR (S n)) - g (INR n)).
  { intros n Hn.
    assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
    assert (Hlt : INR n < INR (S n)) by (apply lt_INR; lia).
    set (dg := fun x => exp (- (3 / 2) * ln x)).
    assert (Hderiv : forall x, INR n <= x <= INR (S n) -> derivable_pt_lim g x (dg x)).
    { intros x [Hx1 Hx2]. assert (Hx0 : 0 < x) by lra.
      assert (Hln : derivable_pt_lim (fun u => - (1 / 2) * ln u) x (- (1 / 2) * / x))
        by (apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx0).
      assert (Hexp : derivable_pt_lim (fun u => exp (- (1 / 2) * ln u)) x
                       (exp (- (1 / 2) * ln x) * (- (1 / 2) * / x)))
        by (apply (derivable_pt_lim_comp (fun u => - (1 / 2) * ln u) exp x);
            [exact Hln | apply derivable_pt_lim_exp]).
      unfold dg.
      replace (exp (- (3 / 2) * ln x))
        with (- 2 * (exp (- (1 / 2) * ln x) * (- (1 / 2) * / x))).
      - unfold g; apply derivable_pt_lim_scal; exact Hexp.
      - replace (/ x) with (exp (- ln x)) by (rewrite exp_Ropp, exp_ln by exact Hx0; reflexivity).
        replace (- 2 * (exp (- (1 / 2) * ln x) * (- (1 / 2) * exp (- ln x))))
          with (exp (- (1 / 2) * ln x) * exp (- ln x)) by field.
        rewrite <- exp_plus. f_equal; field. }
    destruct (MVT_cor2 g dg (INR n) (INR (S n)) Hlt Hderiv) as [c [Hdiff [Hc1 Hc2]]].
    rewrite S_INR in Hdiff. replace (INR n + 1 - INR n) with 1 in Hdiff by ring.
    rewrite Rmult_1_r in Hdiff. unfold dg in Hdiff. rewrite <- S_INR in Hdiff.
    unfold radial_decay.
    assert (Hln_lt : ln c < ln (INR (S n))) by (apply ln_increasing; lra).
    pose proof (exp_increasing (- (3 / 2) * ln (INR (S n))) (- (3 / 2) * ln c) ltac:(nra)).
    lra. }
  assert (Htele : Rsum_nat (fun j => radial_decay (3 / 2) (M + j)%nat) K <=
                  g (INR (M + K)%nat) - g (INR M)).
  { induction K as [| k IH].
    - cbn [Rsum_nat]. replace (M + 0)%nat with M by lia. lra.
    - cbn [Rsum_nat].
      pose proof (Hstep (M + k)%nat ltac:(lia)) as Hk.
      replace (S (M + k)) with (M + S k)%nat in Hk by lia.
      lra. }
  assert (HM0 : 0 < INR M) by (apply lt_0_INR; lia).
  assert (HMK0 : 0 < INR (M + K)) by (apply lt_0_INR; lia).
  assert (HgMK : g (INR (M + K)%nat) < 0)
    by (unfold g; pose proof (exp_pos (- (1 / 2) * ln (INR (M + K)))); lra).
  assert (Hsqrt_eq : exp (- (1 / 2) * ln (INR M)) = / sqrt (INR M)).
  { set (e := exp (- (1 / 2) * ln (INR M))).
    assert (He_pos : 0 < e) by (unfold e; apply exp_pos).
    assert (HsqM : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM0).
    assert (He2 : e * e = / INR M).
    { unfold e. rewrite <- exp_plus.
      replace (- (1 / 2) * ln (INR M) + - (1 / 2) * ln (INR M)) with (- ln (INR M)) by field.
      rewrite exp_Ropp, exp_ln by exact HM0; reflexivity. }
    assert (Hs2 : / sqrt (INR M) * / sqrt (INR M) = / INR M).
    { replace (/ sqrt (INR M) * / sqrt (INR M)) with (/ (sqrt (INR M) * sqrt (INR M)))
        by (field; lra).
      rewrite sqrt_sqrt by lra; reflexivity. }
    assert (Hinv_pos : 0 < / sqrt (INR M)) by (apply Rinv_0_lt_compat; exact HsqM).
    assert (Hdiff0 : (e - / sqrt (INR M)) * (e + / sqrt (INR M)) = 0) by lra.
    nra. }
  assert (HgM : - g (INR M) = 2 / sqrt (INR M)).
  { unfold g; rewrite Hsqrt_eq; unfold Rdiv; ring. }
  lra.
Qed.

Lemma harmonic_sum_from1_le : forall M,
  (1 <= M)%nat ->
  Rsum_nat (fun k => / INR (S k)) M <= 1 + ln (INR M).
Proof.
  intros M HM. induction M as [| m IH]; [lia |].
  destruct m as [| m'].
  - cbn [Rsum_nat INR]; rewrite Rinv_1, ln_1; lra.
  - specialize (IH ltac:(lia)).
    change (Rsum_nat (fun k => / INR (S k)) (S (S m')))
      with (Rsum_nat (fun k => / INR (S k)) (S m') + / INR (S (S m'))).
    assert (Ha0 : 0 < INR (S m')) by (apply lt_0_INR; lia).
    assert (Hb0 : 0 < INR (S (S m'))) by (apply lt_0_INR; lia).
    assert (H1 : 1 - INR (S m') / INR (S (S m')) = / INR (S (S m'))).
    { rewrite S_INR with (n := S m'); field; lra. }
    assert (Hexp : INR (S m') / INR (S (S m')) <= exp (- / INR (S (S m')))).
    { pose proof (exp_ineq1_le (- / INR (S (S m')))) as He; lra. }
    assert (Hln : ln (INR (S m') / INR (S (S m'))) <= - / INR (S (S m'))).
    { rewrite <- (ln_exp (- / INR (S (S m')))).
      destruct Hexp as [Hlt | ->];
        [left; apply ln_increasing; [apply Rdiv_lt_0_compat; assumption | exact Hlt]
        | right; reflexivity]. }
    unfold Rdiv in Hln; rewrite ln_mult, ln_Rinv in Hln
      by (try exact Ha0; try exact Hb0; apply Rinv_0_lt_compat; exact Hb0).
    lra.
Qed.

Lemma exp_half_lt_2_and_ln_2_gt_half :
  exp (1 / 2) < 2 /\ 1 / 2 < ln 2.
Proof.
  pose proof (exp_ineq1 (- (1 / 2)) ltac:(lra)) as H1.
  rewrite exp_Ropp in H1.
  pose proof (exp_pos (1 / 2)) as Hep.
  assert (He : exp (1 / 2) < 2).
  { apply (Rmult_lt_reg_r (/ exp (1 / 2))); [apply Rinv_0_lt_compat; exact Hep |].
    rewrite Rinv_r by lra.
    apply (Rmult_lt_reg_l (/ 2)); [lra |].
    replace (/ 2 * 1) with (1 + - (1 / 2)) by field.
    replace (/ 2 * (2 * / exp (1 / 2))) with (/ exp (1 / 2)) by (field; lra).
    exact H1. }
  split; [exact He |].
  rewrite <- (ln_exp (1 / 2)); apply ln_increasing; [exact Hep | exact He].
Qed.

Lemma ln_3_gt_1 : 1 < ln 3.
Proof.
  pose proof (exp_ineq1 (- (1 / 6)) ltac:(lra)) as H1.
  rewrite exp_Ropp in H1.
  pose proof (exp_pos (1 / 6)) as Hep.
  assert (He6 : exp (1 / 6) < 6 / 5).
  { apply (Rmult_lt_reg_r (/ exp (1 / 6))); [apply Rinv_0_lt_compat; exact Hep |].
    rewrite Rinv_r by lra.
    apply (Rmult_lt_reg_l (5 / 6)); [lra |].
    replace (5 / 6 * 1) with (1 + - (1 / 6)) by field.
    replace (5 / 6 * (6 / 5 * / exp (1 / 6))) with (/ exp (1 / 6)) by (field; lra).
    exact H1. }
  assert (Hexp1 : exp 1 = pow (exp (1 / 6)) 6).
  { replace (exp 1) with (exp (1 / 6 + (1 / 6 + (1 / 6 + (1 / 6 + (1 / 6 + 1 / 6))))))
      by (f_equal; field).
    rewrite !exp_plus; simpl; ring. }
  assert (Hsq_pos : 0 < exp (1 / 6) * exp (1 / 6)) by nra.
  assert (Hcu_pos : 0 < exp (1 / 6) * exp (1 / 6) * exp (1 / 6)) by nra.
  assert (Hsq : exp (1 / 6) * exp (1 / 6) < (6 / 5) * (6 / 5)) by nra.
  assert (Hcu : exp (1 / 6) * exp (1 / 6) * exp (1 / 6) < (6 / 5) * (6 / 5) * (6 / 5)) by nra.
  assert (H6 : pow (exp (1 / 6)) 6 < pow (6 / 5) 6).
  { simpl.
    replace (exp (1 / 6) * (exp (1 / 6) * (exp (1 / 6) * (exp (1 / 6) * (exp (1 / 6) * (exp (1 / 6) * 1))))))
      with ((exp (1 / 6) * exp (1 / 6) * exp (1 / 6)) * (exp (1 / 6) * exp (1 / 6) * exp (1 / 6))) by ring.
    replace (6 / 5 * (6 / 5 * (6 / 5 * (6 / 5 * (6 / 5 * (6 / 5 * 1))))))
      with (((6 / 5) * (6 / 5) * (6 / 5)) * ((6 / 5) * (6 / 5) * (6 / 5))) by ring.
    nra. }
  assert (H65 : pow (6 / 5) 6 = 46656 / 15625) by (simpl; field).
  rewrite H65 in H6.
  rewrite <- (ln_exp 1); apply ln_increasing; [apply exp_pos | lra].
Qed.

Lemma ln_abs_add_3_gt_1 : forall t : R, 1 < ln (Rabs t + 3).
Proof.
  intros t. pose proof (Rabs_pos t) as Ht. pose proof ln_3_gt_1 as H3.
  destruct Ht as [Hpos | Heq].
  - apply Rlt_trans with (ln 3); [exact H3 | apply ln_increasing; lra].
  - rewrite <- Heq, Rplus_0_l; exact H3.
Qed.

Lemma ln_double_add_3_le : forall t : R,
  ln (Rabs (2 * t) + 3) <= 2 * ln (Rabs t + 3).
Proof.
  intros t. pose proof (Rabs_pos t) as Ht.
  rewrite Rabs_mult, Rabs_pos_eq with (x := 2) by lra.
  assert (Hle : 2 * Rabs t + 3 <= (Rabs t + 3) * (Rabs t + 3)) by nra.
  replace (2 * ln (Rabs t + 3)) with (ln ((Rabs t + 3) * (Rabs t + 3)))
    by (rewrite ln_mult; lra).
  destruct Hle as [Hlt | Heq]; [left; apply ln_increasing; lra | rewrite Heq; right; reflexivity].
Qed.

Lemma r_cpow_horiz_diff_le : forall a x1 x2 y,
  1 <= a -> x2 <= x1 ->
  c_abs (c_sub (r_cpow a (x2, y)) (r_cpow a (x1, y))) <=
  exp (x1 * ln a) * ((x1 - x2) * ln a).
Proof.
  intros a x1 x2 y Ha Hx.
  assert (Hln : 0 <= ln a).
  { rewrite <- ln_1. destruct Ha as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  rewrite !r_cpow_cartesian.
  unfold c_sub, c_abs, c_norm2; cbn [fst snd].
  set (e1 := exp (x1 * ln a)). set (e2 := exp (x2 * ln a)).
  set (phi := y * ln a).
  pose proof (sin2_cos2 phi) as Hsc; unfold Rsqr in Hsc.
  replace ((e2 * cos phi - e1 * cos phi) * (e2 * cos phi - e1 * cos phi) +
           (e2 * sin phi - e1 * sin phi) * (e2 * sin phi - e1 * sin phi))
    with ((e1 - e2) * (e1 - e2) * (sin phi * sin phi + cos phi * cos phi)) by ring.
  rewrite Hsc, Rmult_1_r.
  assert (Hed : 0 <= e1 - e2).
  { unfold e1, e2.
    destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : x2 * ln a <= x1 * ln a)) as [Hlt | Heq];
      [pose proof (exp_increasing _ _ Hlt); lra | rewrite Heq; lra]. }
  rewrite sqrt_square by exact Hed.
  replace (e1 - e2) with (e1 * (1 - exp (- ((x1 - x2) * ln a)))).
  - apply Rmult_le_compat_l; [unfold e1; left; apply exp_pos |].
    apply one_sub_exp_neg_le; nra.
  - unfold e1, e2. replace (x2 * ln a) with (x1 * ln a + - ((x1 - x2) * ln a)) by ring.
    rewrite exp_plus; ring.
Qed.
