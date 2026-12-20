(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j4_StripZeroFreeRegions.v — Analytic Strip Helper Lemmas &
    Unconditional Critical-Strip Zero-Free Region.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity.
From SBP Require Import P87j1_BoundaryPoleBounds P87j2_BoundaryEtaNonVanishing
                        P87j3_EulerMaclaurinCont.

Open Scope R_scope.

(** ========================================================================= *)
(** 8. DYNAMIC CUTOFF POLYLOGARITHMIC ZERO-FREE REGION: O((ln(|t|+3))^(-9))   *)
(** ========================================================================= *)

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

Lemma zeta_em_term_bound : forall sg t k,
  1 / 2 <= sg -> (sg, t) <> (1, 0) ->
  c_abs (zeta_em_term (sg, t) k) <= 2 * (Rabs sg + Rabs t) * radial_decay (3 / 2) k.
Proof.
  intros sg t k Hsg Hnz.
  set (a := INR (S k)). set (b := INR (S (S k))).
  assert (Ha1 : 1 <= a) by (unfold a; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hab : a <= b) by (unfold a, b; apply le_INR; lia).
  assert (Hlen : b - a = 1) by (unfold a, b; rewrite S_INR; ring).
  assert (Hpr_re : Riemann_integrable
    (fun u => fst (r_cpow a (- sg, - t)) - fst (r_cpow u (- sg, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx.
    apply (continuity_pt_minus (fun _ => fst (r_cpow a (- sg, - t)))
                               (fun u => fst (r_cpow u (- sg, - t))));
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const
      | apply r_cpow_re_cont; lra]. }
  assert (Hpr_im : Riemann_integrable
    (fun u => snd (r_cpow a (- sg, - t)) - snd (r_cpow u (- sg, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx.
    apply (continuity_pt_minus (fun _ => snd (r_cpow a (- sg, - t)))
                               (fun u => snd (r_cpow u (- sg, - t))));
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const
      | apply r_cpow_im_cont; lra]. }
  rewrite (zeta_em_term_int_eq sg t k Hpr_re Hpr_im Hnz); cbn [fst snd].
  assert (Hstep_bd : forall c, a <= c <= b ->
    exp (- sg * ln c) / c <= radial_decay (3 / 2) k).
  { intros c [Hc1 Hc2].
    assert (Hc0 : 0 < c) by lra.
    assert (Hln_a : 0 <= ln a).
    { rewrite <- ln_1. destruct Ha1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hln_ac : ln a <= ln c).
    { destruct Hc1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    unfold radial_decay, Rdiv.
    replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by exact Hc0; reflexivity).
    rewrite <- exp_plus.
    replace (- sg * ln c + - ln c) with (- (sg + 1) * ln c) by ring.
    assert (Hle : - (sg + 1) * ln c <= - (3 / 2) * ln a) by nra.
    destruct Hle as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
  assert (Hdiff_bd : forall x, a <= x <= b ->
    Rabs (fst (r_cpow a (- sg, - t)) - fst (r_cpow x (- sg, - t))) <=
      (Rabs sg + Rabs t) * radial_decay (3 / 2) k /\
    Rabs (snd (r_cpow a (- sg, - t)) - snd (r_cpow x (- sg, - t))) <=
      (Rabs sg + Rabs t) * radial_decay (3 / 2) k).
  { intros x [Hx1 Hx2].
    destruct Hx1 as [Hxlt | <-]; [| rewrite !Rminus_diag, !Rabs_R0;
      pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
      pose proof (radial_decay_nonneg (3 / 2) k); split; nra].
    assert (Hxa : Rabs (x - a) <= 1) by (rewrite Rabs_pos_eq by lra; lra).
    split.
    - destruct (MVT_cor2 (fun u => fst (r_cpow u (- sg, - t)))
                  (fun u => (- sg * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg * ln u) / u)
                  a x Hxlt (fun c Hc => proj1 (r_cpow_neg_deriv sg t c ltac:(lra))))
        as [c [Hdiff [Hc1 Hc2]]].
      rewrite Rabs_minus_sym, Hdiff; unfold Rdiv; rewrite !Rabs_mult.
      pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
      assert (Hc_le : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hs_le : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Htrig : Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) <= Rabs sg + Rabs t).
      { eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, Rabs_Ropp. pose proof (Rabs_pos sg); pose proof (Rabs_pos t); nra. }
      assert (Hec_bd := Hstep_bd c ltac:(lra)).
      rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
      rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
      replace (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * exp (- sg * ln c) * / c * Rabs (x - a))
        with (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * (exp (- sg * ln c) / c) * Rabs (x - a))
        by (unfold Rdiv; ring).
      assert (Hec_nn : 0 <= exp (- sg * ln c) / c) by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
      pose proof (Rabs_pos (- sg * cos (- t * ln c) + t * sin (- t * ln c)));
      pose proof (Rabs_pos (x - a)); pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
      pose proof (radial_decay_nonneg (3 / 2) k).
      assert (Hp1 : Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * (exp (- sg * ln c) / c) <=
                    (Rabs sg + Rabs t) * radial_decay (3 / 2) k) by nra.
      assert (Hp2 : 0 <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k) by nra.
      nra.
    - destruct (MVT_cor2 (fun u => snd (r_cpow u (- sg, - t)))
                  (fun u => (- sg * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg * ln u) / u)
                  a x Hxlt (fun c Hc => proj2 (r_cpow_neg_deriv sg t c ltac:(lra))))
        as [c [Hdiff [Hc1 Hc2]]].
      rewrite Rabs_minus_sym, Hdiff; unfold Rdiv; rewrite !Rabs_mult.
      pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
      assert (Hc_le : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hs_le : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Htrig : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) <= Rabs sg + Rabs t).
      { replace (- sg * sin (- t * ln c) - t * cos (- t * ln c))
          with (- sg * sin (- t * ln c) + (- t) * cos (- t * ln c)) by ring.
        eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, !Rabs_Ropp. pose proof (Rabs_pos sg); pose proof (Rabs_pos t); nra. }
      assert (Hec_bd := Hstep_bd c ltac:(lra)).
      rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
      rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
      replace (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * exp (- sg * ln c) * / c * Rabs (x - a))
        with (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) / c) * Rabs (x - a))
        by (unfold Rdiv; ring).
      assert (Hec_nn : 0 <= exp (- sg * ln c) / c) by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
      pose proof (Rabs_pos (- sg * sin (- t * ln c) - t * cos (- t * ln c)));
      pose proof (Rabs_pos (x - a)); pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
      pose proof (radial_decay_nonneg (3 / 2) k).
      assert (Hp1 : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) / c) <=
                    (Rabs sg + Rabs t) * radial_decay (3 / 2) k) by nra.
      assert (Hp2 : 0 <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k) by nra.
      nra. }
  assert (Hre_le : Rabs (RiemannInt Hpr_re) <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k)
    by (apply riemann_int_unit_abs_le; [exact Hlen | intros x Hx; exact (proj1 (Hdiff_bd x Hx))]).
  assert (Him_le : Rabs (RiemannInt Hpr_im) <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k)
    by (apply riemann_int_unit_abs_le; [exact Hlen | intros x Hx; exact (proj2 (Hdiff_bd x Hx))]).
  pose proof (proj2 (proj2 (c_abs_components (RiemannInt Hpr_re, RiemannInt Hpr_im)))) as Hcomp.
  cbn [fst snd] in Hcomp.
  replace (2 * (Rabs sg + Rabs t) * radial_decay (3 / 2) k)
    with ((Rabs sg + Rabs t) * radial_decay (3 / 2) k +
          (Rabs sg + Rabs t) * radial_decay (3 / 2) k) by ring.
  eapply Rle_trans; [exact Hcomp | apply Rplus_le_compat; [exact Hre_le | exact Him_le]].
Qed.

Lemma zeta_em_term_horiz_diff_bound : forall sg1 sg2 t k,
  3 / 4 <= sg1 -> sg1 < sg2 -> sg2 <= 2 -> t <> 0 ->
  c_abs (c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k)) <=
  2 * (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k.
Proof.
  intros sg1 sg2 t k Hsg1 H12 Hsg2 Ht.
  assert (Hnz1 : (sg1, t) <> (1, 0)) by (intros Heq; inversion Heq; lra).
  assert (Hnz2 : (sg2, t) <> (1, 0)) by (intros Heq; inversion Heq; lra).
  set (a := INR (S k)). set (b := INR (S (S k))).
  assert (Ha1 : 1 <= a) by (unfold a; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hab : a <= b) by (unfold a, b; apply le_INR; lia).
  assert (Hlen : b - a = 1) by (unfold a, b; rewrite S_INR; ring).
  assert (Hpr_re1 : Riemann_integrable
    (fun u => fst (r_cpow a (- sg1, - t)) - fst (r_cpow u (- sg1, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx. apply (continuity_pt_minus (fun _ => fst (r_cpow a (- sg1, - t))) (fun u => fst (r_cpow u (- sg1, - t))));
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const | apply r_cpow_re_cont; lra]. }
  assert (Hpr_im1 : Riemann_integrable
    (fun u => snd (r_cpow a (- sg1, - t)) - snd (r_cpow u (- sg1, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx. apply (continuity_pt_minus (fun _ => snd (r_cpow a (- sg1, - t))) (fun u => snd (r_cpow u (- sg1, - t))));
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const | apply r_cpow_im_cont; lra]. }
  assert (Hpr_re2 : Riemann_integrable
    (fun u => fst (r_cpow a (- sg2, - t)) - fst (r_cpow u (- sg2, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx. apply (continuity_pt_minus (fun _ => fst (r_cpow a (- sg2, - t))) (fun u => fst (r_cpow u (- sg2, - t))));
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const | apply r_cpow_re_cont; lra]. }
  assert (Hpr_im2 : Riemann_integrable
    (fun u => snd (r_cpow a (- sg2, - t)) - snd (r_cpow u (- sg2, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx. apply (continuity_pt_minus (fun _ => snd (r_cpow a (- sg2, - t))) (fun u => snd (r_cpow u (- sg2, - t))));
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const | apply r_cpow_im_cont; lra]. }
  set (g_re := fun u => fst (r_cpow u (- sg2, - t)) - fst (r_cpow u (- sg1, - t))).
  set (g_im := fun u => snd (r_cpow u (- sg2, - t)) - snd (r_cpow u (- sg1, - t))).
  assert (Hpr_re_d : Riemann_integrable (fun u => g_re a - g_re u) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx.
    apply (continuity_pt_minus (fun _ => g_re a) g_re);
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const |].
    unfold g_re; apply continuity_pt_minus; apply r_cpow_re_cont; lra. }
  assert (Hpr_im_d : Riemann_integrable (fun u => g_im a - g_im u) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros x Hx.
    apply (continuity_pt_minus (fun _ => g_im a) g_im);
      [apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const |].
    unfold g_im; apply continuity_pt_minus; apply r_cpow_im_cont; lra. }
  assert (Hpr_re_p10 : Riemann_integrable
    (fun u => (fst (r_cpow a (- sg2, - t)) - fst (r_cpow u (- sg2, - t))) +
              (- 1) * (fst (r_cpow a (- sg1, - t)) - fst (r_cpow u (- sg1, - t)))) a b)
    by (apply RiemannInt_P10; [exact Hpr_re2 | exact Hpr_re1]).
  assert (Hpr_im_p10 : Riemann_integrable
    (fun u => (snd (r_cpow a (- sg2, - t)) - snd (r_cpow u (- sg2, - t))) +
              (- 1) * (snd (r_cpow a (- sg1, - t)) - snd (r_cpow u (- sg1, - t)))) a b)
    by (apply RiemannInt_P10; [exact Hpr_im2 | exact Hpr_im1]).
  assert (Hri_re_eq : fst (c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k)) = RiemannInt Hpr_re_d).
  { unfold c_sub; cbn [fst snd].
    rewrite (zeta_em_term_int_eq sg2 t k Hpr_re2 Hpr_im2 Hnz2).
    rewrite (zeta_em_term_int_eq sg1 t k Hpr_re1 Hpr_im1 Hnz1).
    cbn [fst snd]. change (INR (S k)) with a; change (INR (S (S k))) with b.
    pose proof (RiemannInt_P13 Hpr_re2 Hpr_re1 Hpr_re_p10) as H13.
    rewrite (RiemannInt_ext_le _ _ a b Hpr_re_d Hpr_re_p10 Hab
               (fun x _ => ltac:(unfold g_re; ring))).
    lra. }
  assert (Hri_im_eq : snd (c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k)) = RiemannInt Hpr_im_d).
  { unfold c_sub; cbn [fst snd].
    rewrite (zeta_em_term_int_eq sg2 t k Hpr_re2 Hpr_im2 Hnz2).
    rewrite (zeta_em_term_int_eq sg1 t k Hpr_re1 Hpr_im1 Hnz1).
    cbn [fst snd]. change (INR (S k)) with a; change (INR (S (S k))) with b.
    pose proof (RiemannInt_P13 Hpr_im2 Hpr_im1 Hpr_im_p10) as H13.
    rewrite (RiemannInt_ext_le _ _ a b Hpr_im_d Hpr_im_p10 Hab
               (fun x _ => ltac:(unfold g_im; ring))).
    lra. }
  assert (Hdec_bd : forall c, a <= c <= b ->
    exp (- sg2 * ln c) / c <= radial_decay (3 / 2) k /\
    exp (- sg1 * ln c) / c * ln c <= 4 * radial_decay (3 / 2) k).
  { intros c [Hc1 Hc2].
    assert (Hc0 : 0 < c) by lra.
    assert (Hln_a : 0 <= ln a).
    { rewrite <- ln_1. destruct Ha1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hln_ac : ln a <= ln c).
    { destruct Hc1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    unfold radial_decay, Rdiv.
    replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by exact Hc0; reflexivity).
    split.
    - rewrite <- exp_plus.
      replace (- sg2 * ln c + - ln c) with (- (sg2 + 1) * ln c) by ring.
      assert (Hle : - (sg2 + 1) * ln c <= - (3 / 2) * ln a) by nra.
      destruct Hle as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity].
    - rewrite <- exp_plus.
      replace (- sg1 * ln c + - ln c) with (- (sg1 + 1) * ln c) by ring.
      assert (H74 : exp (- (sg1 + 1) * ln c) <= exp (- (7 / 4) * ln c)).
      { assert (Hle : - (sg1 + 1) * ln c <= - (7 / 4) * ln c) by nra.
        destruct Hle as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
      pose proof (ln_le_4_root4 c ltac:(lra)) as Hln4.
      apply Rle_trans with (exp (- (7 / 4) * ln c) * (4 * exp (ln c / 4))).
      + apply Rmult_le_compat; [left; apply exp_pos | lra | exact H74 | exact Hln4].
      + replace (exp (- (7 / 4) * ln c) * (4 * exp (ln c / 4)))
          with (4 * (exp (- (7 / 4) * ln c) * exp (ln c / 4))) by ring.
        rewrite <- exp_plus.
        replace (- (7 / 4) * ln c + ln c / 4) with (- (3 / 2) * ln c) by field.
        assert (Hle : - (3 / 2) * ln c <= - (3 / 2) * ln a) by nra.
        fold a.
        destruct Hle as [Hl | Heq]; [pose proof (exp_increasing _ _ Hl); lra | rewrite Heq; lra]. }
  assert (Hexp_diff_bd : forall c, a <= c <= b ->
    Rabs ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c) <=
      (sg2 - sg1) * (4 * radial_decay (3 / 2) k)).
  { intros c [Hc1 Hc2].
    assert (Hc0 : 0 < c) by lra.
    assert (Hln_c : 0 <= ln c).
    { rewrite <- ln_1. destruct (Rle_lt_or_eq_dec 1 c ltac:(lra)) as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    replace ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c)
      with (- (exp (- sg1 * ln c) / c * (1 - exp (- ((sg2 - sg1) * ln c))))).
    - rewrite Rabs_Ropp, Rabs_mult, Rabs_pos_eq by (left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Hc0]).
      assert (H1m_nn : 0 <= 1 - exp (- ((sg2 - sg1) * ln c))).
      { destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - ((sg2 - sg1) * ln c) <= 0)) as [Hl | Heq'];
          [pose proof (exp_increasing _ _ Hl); rewrite exp_0 in *; lra | rewrite Heq', exp_0; lra]. }
      rewrite Rabs_pos_eq by exact H1m_nn.
      pose proof (one_sub_exp_neg_le ((sg2 - sg1) * ln c) ltac:(nra)) as H1m.
      apply Rle_trans with (exp (- sg1 * ln c) / c * ((sg2 - sg1) * ln c));
        [apply Rmult_le_compat_l; [left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Hc0] | exact H1m] |].
      replace (exp (- sg1 * ln c) / c * ((sg2 - sg1) * ln c))
        with ((sg2 - sg1) * (exp (- sg1 * ln c) / c * ln c)) by ring.
      apply Rmult_le_compat_l; [lra | exact (proj2 (Hdec_bd c ltac:(lra)))].
    - replace (- sg2 * ln c) with (- sg1 * ln c + - ((sg2 - sg1) * ln c)) by ring.
      rewrite exp_plus. field; lra. }
  assert (Hg_bd : forall x, a <= x <= b ->
    Rabs (g_re a - g_re x) <= (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k /\
    Rabs (g_im a - g_im x) <= (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k).
  { intros x [Hx1 Hx2].
    destruct Hx1 as [Hxlt | <-]; [| rewrite !Rminus_diag, !Rabs_R0;
      pose proof (Rabs_pos t); pose proof (radial_decay_nonneg (3 / 2) k);
      assert (H9t : 0 <= (9 + 4 * Rabs t) * (sg2 - sg1)) by nra;
      assert (Hnn : 0 <= (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k) by (apply Rmult_le_pos; assumption);
      split; exact Hnn].
    assert (Hxa : Rabs (x - a) <= 1) by (rewrite Rabs_pos_eq by lra; lra).
    assert (Hrad_nn : 0 <= radial_decay (3 / 2) k) by apply radial_decay_nonneg.
    split.
    - set (dg := fun u =>
        (- sg2 * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg2 * ln u) / u -
        (- sg1 * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg1 * ln u) / u).
      destruct (MVT_cor2 g_re dg a x Hxlt
                  (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                     (proj1 (r_cpow_neg_deriv sg2 t c ltac:(lra)))
                     (proj1 (r_cpow_neg_deriv sg1 t c ltac:(lra)))))
        as [c [Hdiff [Hc1 Hc2]]].
      rewrite Rabs_minus_sym, Hdiff, Rabs_mult.
      assert (Hrew : dg c =
        - (sg2 - sg1) * cos (- t * ln c) * (exp (- sg2 * ln c) / c) +
        (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) *
          ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c))
        by (unfold dg; field; lra).
      rewrite Hrew.
      pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
      assert (Hcos : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hsin : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hsg1_abs : Rabs sg1 <= 2) by (rewrite Rabs_pos_eq by lra; lra).
      assert (Htrig : Rabs (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) <= 2 + Rabs t).
      { eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, Rabs_Ropp.
        pose proof (Rabs_pos sg1); pose proof (Rabs_pos (cos (- t * ln c)));
        pose proof (Rabs_pos (sin (- t * ln c))); pose proof (Rabs_pos t); nra. }
      assert (Hdgc : Rabs (- (sg2 - sg1) * cos (- t * ln c) * (exp (- sg2 * ln c) / c) +
                           (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) *
                             ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c)) <=
                     (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k).
      { eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := sg2 - sg1) by lra.
        rewrite Rabs_pos_eq with (x := exp (- sg2 * ln c) / c)
          by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
        pose proof (proj1 (Hdec_bd c ltac:(lra))) as Hd1.
        pose proof (Hexp_diff_bd c ltac:(lra)) as Hd2.
        pose proof (Rabs_pos (cos (- t * ln c)));
        pose proof (Rabs_pos (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)));
        pose proof (Rabs_pos ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c));
        pose proof (Rabs_pos t).
        assert (Hp1 : (sg2 - sg1) * Rabs (cos (- t * ln c)) * (exp (- sg2 * ln c) / c) <=
                      (sg2 - sg1) * radial_decay (3 / 2) k).
        { apply Rle_trans with ((sg2 - sg1) * 1 * radial_decay (3 / 2) k);
            [apply Rmult_le_compat; [nra | left; apply Rdiv_lt_0_compat; [apply exp_pos | lra] | nra | exact Hd1] | lra]. }
        assert (Hp2 : Rabs (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) *
                      Rabs ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c) <=
                      (2 + Rabs t) * ((sg2 - sg1) * (4 * radial_decay (3 / 2) k)))
          by (apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Htrig | exact Hd2]).
        replace ((9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k)
          with ((sg2 - sg1) * radial_decay (3 / 2) k +
                (2 + Rabs t) * ((sg2 - sg1) * (4 * radial_decay (3 / 2) k))) by ring.
        lra. }
      pose proof (Rabs_pos (- (sg2 - sg1) * cos (- t * ln c) * (exp (- sg2 * ln c) / c) +
                           (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) *
                             ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c))).
      pose proof (Rabs_pos (x - a)); pose proof (Rabs_pos t).
      assert (H9t : 0 <= (9 + 4 * Rabs t) * (sg2 - sg1)) by nra.
      assert (Hp_nn : 0 <= (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k)
        by (apply Rmult_le_pos; assumption).
      apply Rle_trans with (((9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k) * 1);
        [apply Rmult_le_compat; assumption || lra | lra].
    - set (dg := fun u =>
        (- sg2 * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg2 * ln u) / u -
        (- sg1 * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg1 * ln u) / u).
      destruct (MVT_cor2 g_im dg a x Hxlt
                  (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                     (proj2 (r_cpow_neg_deriv sg2 t c ltac:(lra)))
                     (proj2 (r_cpow_neg_deriv sg1 t c ltac:(lra)))))
        as [c [Hdiff [Hc1 Hc2]]].
      rewrite Rabs_minus_sym, Hdiff, Rabs_mult.
      assert (Hrew : dg c =
        - (sg2 - sg1) * sin (- t * ln c) * (exp (- sg2 * ln c) / c) +
        (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) *
          ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c))
        by (unfold dg; field; lra).
      rewrite Hrew.
      pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
      assert (Hcos : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hsin : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hsg1_abs : Rabs sg1 <= 2) by (rewrite Rabs_pos_eq by lra; lra).
      assert (Htrig : Rabs (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) <= 2 + Rabs t).
      { replace (- sg1 * sin (- t * ln c) - t * cos (- t * ln c))
          with (- sg1 * sin (- t * ln c) + (- t) * cos (- t * ln c)) by ring.
        eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, !Rabs_Ropp.
        pose proof (Rabs_pos sg1); pose proof (Rabs_pos (cos (- t * ln c)));
        pose proof (Rabs_pos (sin (- t * ln c))); pose proof (Rabs_pos t); nra. }
      assert (Hdgc : Rabs (- (sg2 - sg1) * sin (- t * ln c) * (exp (- sg2 * ln c) / c) +
                           (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) *
                             ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c)) <=
                     (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k).
      { eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := sg2 - sg1) by lra.
        rewrite Rabs_pos_eq with (x := exp (- sg2 * ln c) / c)
          by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
        pose proof (proj1 (Hdec_bd c ltac:(lra))) as Hd1.
        pose proof (Hexp_diff_bd c ltac:(lra)) as Hd2.
        pose proof (Rabs_pos (sin (- t * ln c)));
        pose proof (Rabs_pos (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)));
        pose proof (Rabs_pos ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c));
        pose proof (Rabs_pos t).
        assert (Hp1 : (sg2 - sg1) * Rabs (sin (- t * ln c)) * (exp (- sg2 * ln c) / c) <=
                      (sg2 - sg1) * radial_decay (3 / 2) k).
        { apply Rle_trans with ((sg2 - sg1) * 1 * radial_decay (3 / 2) k);
            [apply Rmult_le_compat; [nra | left; apply Rdiv_lt_0_compat; [apply exp_pos | lra] | nra | exact Hd1] | lra]. }
        assert (Hp2 : Rabs (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) *
                      Rabs ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c) <=
                      (2 + Rabs t) * ((sg2 - sg1) * (4 * radial_decay (3 / 2) k)))
          by (apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Htrig | exact Hd2]).
        replace ((9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k)
          with ((sg2 - sg1) * radial_decay (3 / 2) k +
                (2 + Rabs t) * ((sg2 - sg1) * (4 * radial_decay (3 / 2) k))) by ring.
        lra. }
      pose proof (Rabs_pos (- (sg2 - sg1) * sin (- t * ln c) * (exp (- sg2 * ln c) / c) +
                           (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) *
                             ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c))).
      pose proof (Rabs_pos (x - a)); pose proof (Rabs_pos t).
      assert (H9t : 0 <= (9 + 4 * Rabs t) * (sg2 - sg1)) by nra.
      assert (Hp_nn : 0 <= (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k)
        by (apply Rmult_le_pos; assumption).
      apply Rle_trans with (((9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k) * 1);
        [apply Rmult_le_compat; assumption || lra | lra]. }
  assert (Hre_le : Rabs (fst (c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k))) <=
                   (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k).
  { rewrite Hri_re_eq. apply riemann_int_unit_abs_le; [exact Hlen | intros x Hx; exact (proj1 (Hg_bd x Hx))]. }
  assert (Him_le : Rabs (snd (c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k))) <=
                   (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k).
  { rewrite Hri_im_eq. apply riemann_int_unit_abs_le; [exact Hlen | intros x Hx; exact (proj2 (Hg_bd x Hx))]. }
  eapply Rle_trans; [apply (proj2 (proj2 (c_abs_components _))) | nra].
Qed.


Theorem zeta_em_horiz_lipschitz : forall t,
  t <> 0 ->
  exists L_em : R, 0 < L_em /\
    forall sg1 sg2 Z1 Z2,
      3 / 4 <= sg1 -> sg1 <= sg2 -> sg2 <= 2 ->
      c_lim (zeta_em_partial (sg1, t)) Z1 ->
      c_lim (zeta_em_partial (sg2, t)) Z2 ->
      c_abs (c_sub Z2 Z1) <= L_em * (sg2 - sg1).
Proof.
  intros t Ht.
  destruct pseries_3_2_ub as [S32 [HS32_ge1 HS32_le]].
  set (L_em := / (t * t) + 2 * (9 + 4 * Rabs t) * S32).
  assert (HL_pos : 0 < L_em).
  { unfold L_em.
    assert (Ht2 : 0 < / (t * t)) by (apply Rinv_0_lt_compat; nra).
    pose proof (Rabs_pos t); nra. }
  exists L_em. split; [exact HL_pos |].
  intros sg1 sg2 Z1 Z2 Hsg1 H12 Hsg2 HZ1 HZ2.
  destruct (Rle_lt_or_eq_dec sg1 sg2 H12) as [Hlt | ->].
  - assert (Hpole_bd :
      c_abs (c_sub (c_inv (c_sub (sg2, t) c_one)) (c_inv (c_sub (sg1, t) c_one))) <=
      / (t * t) * (sg2 - sg1)).
    { set (z1 := (sg1 - 1, t)). set (z2 := (sg2 - 1, t)).
      replace (c_sub (sg1, t) c_one) with z1 by (unfold z1, c_sub, c_one; cbn [fst snd]; f_equal; ring).
      replace (c_sub (sg2, t) c_one) with z2 by (unfold z2, c_sub, c_one; cbn [fst snd]; f_equal; ring).
      assert (Hpole_eq : c_sub (c_inv z2) (c_inv z1) = c_mul (c_sub z1 z2) (c_mul (c_inv z1) (c_inv z2))).
      { unfold z1, z2, c_sub, c_inv, c_mul, c_norm2; cbn [fst snd].
        assert (Ht2 : 0 < t * t) by (destruct (Rtotal_order t 0) as [H | [H | H]]; [nra | contradiction | nra]).
        pose proof (Rle_0_sqr (sg1 - 1)); pose proof (Rle_0_sqr (sg2 - 1)); unfold Rsqr in *.
        assert (Hd1p : 0 < (sg1 - 1) * (sg1 - 1) + t * t) by lra.
        assert (Hd2p : 0 < (sg2 - 1) * (sg2 - 1) + t * t) by lra.
        f_equal; field; split; lra. }
      rewrite Hpole_eq, !c_abs_mul.
      assert (Hz12 : c_abs (c_sub z1 z2) = sg2 - sg1).
      { unfold z1, z2, c_abs, c_norm2, c_sub; cbn [fst snd].
        replace ((sg1 - 1 - (sg2 - 1)) * (sg1 - 1 - (sg2 - 1)) + (t - t) * (t - t))
          with ((sg2 - sg1) * (sg2 - sg1)) by ring.
        apply sqrt_square; lra. }
      pose proof (c_abs_inv_t_le (sg1 - 1) t Ht) as Hi1.
      pose proof (c_abs_inv_t_le (sg2 - 1) t Ht) as Hi2.
      fold z1 in Hi1; fold z2 in Hi2.
      pose proof (c_abs_nonneg (c_inv z1)); pose proof (c_abs_nonneg (c_inv z2)).
      assert (Hinv_t2 : / Rabs t * / Rabs t = / (t * t)).
      { assert (Hat : Rabs t <> 0) by (apply Rabs_no_R0; exact Ht).
        rewrite <- Rinv_mult. f_equal.
        rewrite <- Rabs_mult, Rabs_pos_eq by nra; reflexivity. }
      rewrite Hz12.
      apply Rle_trans with ((sg2 - sg1) * (/ Rabs t * / Rabs t)); [| rewrite Hinv_t2; lra].
      apply Rmult_le_compat_l; [lra | apply Rmult_le_compat; assumption]. }
    assert (Hterm_bd : forall k,
      c_abs (c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k)) <=
      2 * (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k)
      by (intros k; exact (zeta_em_term_horiz_diff_bound sg1 sg2 t k Hsg1 Hlt Hsg2 Ht)).
    assert (Hpart_bd : forall N,
      c_abs (c_sub (zeta_em_partial (sg2, t) N) (zeta_em_partial (sg1, t) N)) <= L_em * (sg2 - sg1)).
    { intros N.
      set (d := fun k => c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k)).
      assert (Hsplit :
        c_sub (zeta_em_partial (sg2, t) N) (zeta_em_partial (sg1, t) N) =
        c_add (c_sub (c_inv (c_sub (sg2, t) c_one)) (c_inv (c_sub (sg1, t) c_one)))
              (c_sum d N)).
      { unfold zeta_em_partial.
        induction N as [| m IH].
        - cbn [c_sum]; destruct (c_inv (c_sub (sg2, t) c_one)), (c_inv (c_sub (sg1, t) c_one));
            unfold c_add, c_sub, c_zero; cbn [fst snd]; f_equal; ring.
        - cbn [c_sum].
          replace (c_sub (c_add (c_inv (c_sub (sg2, t) c_one)) (c_add (c_sum (zeta_em_term (sg2, t)) m) (zeta_em_term (sg2, t) m)))
                         (c_add (c_inv (c_sub (sg1, t) c_one)) (c_add (c_sum (zeta_em_term (sg1, t)) m) (zeta_em_term (sg1, t) m))))
            with (c_add (c_sub (c_add (c_inv (c_sub (sg2, t) c_one)) (c_sum (zeta_em_term (sg2, t)) m))
                               (c_add (c_inv (c_sub (sg1, t) c_one)) (c_sum (zeta_em_term (sg1, t)) m)))
                        (d m))
            by (unfold d; destruct (c_inv (c_sub (sg2, t) c_one)), (c_inv (c_sub (sg1, t) c_one)),
                        (c_sum (zeta_em_term (sg2, t)) m), (c_sum (zeta_em_term (sg1, t)) m),
                        (zeta_em_term (sg2, t) m), (zeta_em_term (sg1, t) m);
                unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
          rewrite IH.
          destruct (c_sub (c_inv (c_sub (sg2, t) c_one)) (c_inv (c_sub (sg1, t) c_one))),
                   (c_sum d m), (d m); unfold c_add; cbn [fst snd]; f_equal; ring. }
      rewrite Hsplit.
      eapply Rle_trans; [apply c_abs_triang |].
      assert (Hsum_bd : c_abs (c_sum d N) <= 2 * (9 + 4 * Rabs t) * S32 * (sg2 - sg1)).
      { eapply Rle_trans; [apply c_sum_triangle |].
        assert (Hs1 : Rsum_nat (fun k => c_abs (d k)) N <=
                      2 * (9 + 4 * Rabs t) * (sg2 - sg1) * Rsum_nat (radial_decay (3 / 2)) N).
        { clear Hsplit. induction N as [| m IH]; cbn [Rsum_nat]; [lra |].
          pose proof (Hterm_bd m) as Hm; fold (d m) in Hm.
          rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [exact IH | exact Hm]. }
        eapply Rle_trans; [exact Hs1 |].
        replace (2 * (9 + 4 * Rabs t) * S32 * (sg2 - sg1))
          with (2 * (9 + 4 * Rabs t) * (sg2 - sg1) * S32) by ring.
        apply Rmult_le_compat_l; [pose proof (Rabs_pos t); nra | exact (HS32_le N)]. }
      unfold L_em; lra. }
    pose proof (c_lim_abs _ _ (c_lim_sub _ _ _ _ HZ2 HZ1)) as Ha_cv.
    destruct (Rle_lt_dec (c_abs (c_sub Z2 Z1)) (L_em * (sg2 - sg1))) as [Hle | Hgt]; [exact Hle | exfalso].
    destruct (Ha_cv ((c_abs (c_sub Z2 Z1) - L_em * (sg2 - sg1)) / 2) ltac:(lra)) as [N HN].
    specialize (HN N ltac:(lia)); pose proof (Hpart_bd N).
    unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
  - rewrite (c_lim_unique _ _ _ HZ1 HZ2).
    replace (c_sub Z2 Z2) with c_zero by (destruct Z2; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    unfold c_abs, c_norm2, c_zero; cbn [fst snd].
    replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0. lra.
Qed.

(** UNCONDITIONAL CRITICAL-STRIP ZERO-FREE REGION (`Re(s) = 1` & narrow strip):
    For EVERY `t <> 0`, constructs an explicit `delta_zfr in (0, 1/8]` such that
    `zeta_em(sg, t) <> 0` on `1 - delta_zfr < sg <= 1` AND `eta(sg, t) <> 0`
    on `1 - delta_zfr < sg < 1`, with ZERO extra hypotheses. *)
Theorem unconditional_critical_strip_zero_free_region : forall t : R,
  t <> 0 ->
  exists delta_zfr : R,
    0 < delta_zfr /\
    delta_zfr <= 1 / 8 /\
    (forall sg, 1 - delta_zfr < sg <= 1 ->
      ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)) /\
    (forall sg, 1 - delta_zfr < sg < 1 ->
      ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E)).
Proof.
  intros t Ht.
  destruct (zeta_em_horiz_lipschitz t Ht) as [L_em [HL_pos Hlip]].
  set (M2 := / Rabs (2 * t) + 4 * (2 + Rabs (2 * t))).
  assert (HM2 : 0 < M2).
  { unfold M2. assert (H2t : 0 < Rabs (2 * t)) by (apply Rabs_pos_lt; lra).
    pose proof (Rinv_0_lt_compat _ H2t); lra. }
  set (K_t := 8 * pow (L_em * (5 / 4)) 4 * M2).
  assert (HK_pos : 0 < K_t).
  { unfold K_t. assert (Hp : 0 < pow (L_em * (5 / 4)) 4) by (apply pow_lt; lra).
    nra. }
  set (delta_zfr := Rmin (1 / 8) (/ (5 * K_t + 1))).
  assert (Hd_pos : 0 < delta_zfr)
    by (unfold delta_zfr; apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]).
  assert (Hd18 : delta_zfr <= 1 / 8) by (unfold delta_zfr; apply Rmin_l).
  assert (HdK : delta_zfr <= / (5 * K_t + 1)) by (unfold delta_zfr; apply Rmin_r).
  assert (Hzeta_contradict : forall sg d,
    3 / 4 <= sg -> sg <= 1 ->
    0 < d -> 1 + d <= 2 ->
    1 + d - sg <= (5 / 4) * d ->
    K_t * d < 1 ->
    (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em) -> False).
  { intros sg d Hsg34 Hsg1 Hd0 Hd1 Hgap HKd [Z_em [HZem HZem0]].
    unfold c_is_zero in HZem0; subst Z_em.
    set (sg' := 1 + d).
    assert (Hsg' : 1 < sg' <= 2) by (unfold sg'; lra).
    destruct (zeta_converges_re_gt_1 (sg', 0) ltac:(cbn [fst]; lra)) as [Z0 HZ0].
    destruct (zeta_converges_re_gt_1 (sg', t) ltac:(cbn [fst]; lra)) as [Z1 HZ1].
    destruct (zeta_converges_re_gt_1 (sg', 2 * t) ltac:(cbn [fst]; lra)) as [Z2 HZ2].
    pose proof (zeta_341_ge_1 sg' t Z0 Z1 Z2 (proj1 Hsg') HZ0 HZ1 HZ2) as H341.
    pose proof (zeta_real_pole_bound sg' Z0 Hsg' HZ0) as HB0.
    pose proof (zeta_off_real_bound sg' (2 * t) Z2 Hsg' ltac:(lra) HZ2) as HB2.
    pose proof (zeta_em_agrees_re_gt_1 sg' t Z1 (proj1 Hsg') HZ1) as HZm1.
    pose proof (Hlip sg sg' c_zero Z1 Hsg34 ltac:(unfold sg'; lra) (proj2 Hsg') HZem HZm1) as HB1_raw.
    replace (c_sub Z1 c_zero) with Z1 in HB1_raw
      by (destruct Z1; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    assert (HB1 : c_abs Z1 <= (L_em * (5 / 4)) * d).
    { eapply Rle_trans; [exact HB1_raw |].
      unfold sg' in *. replace (L_em * (5 / 4) * d) with (L_em * ((5 / 4) * d)) by ring.
      apply Rmult_le_compat_l; [lra | exact Hgap]. }
    replace (sg' - 1) with d in HB0 by (unfold sg'; ring).
    assert (Hpow0 : pow (c_abs Z0) 3 <= 8 / pow d 3).
    { assert (Hle3 : pow (c_abs Z0) 3 <= pow (2 / d) 3).
      { simpl. pose proof (c_abs_nonneg Z0).
        assert (H2d : 0 < 2 / d) by (apply Rdiv_lt_0_compat; lra).
        assert (Hsq : c_abs Z0 * c_abs Z0 <= (2 / d) * (2 / d)) by nra. nra. }
      replace (pow (2 / d) 3) with (8 / pow d 3) in Hle3 by (simpl; field; lra).
      exact Hle3. }
    assert (Hpow1 : pow (c_abs Z1) 4 <= pow (L_em * (5 / 4)) 4 * pow d 4).
    { assert (Hle4 : pow (c_abs Z1) 4 <= pow ((L_em * (5 / 4)) * d) 4).
      { simpl. pose proof (c_abs_nonneg Z1).
        assert (Hld : 0 <= (L_em * (5 / 4)) * d) by nra.
        assert (Hsq : c_abs Z1 * c_abs Z1 <= ((L_em * (5 / 4)) * d) * ((L_em * (5 / 4)) * d)) by nra. nra. }
      replace (pow ((L_em * (5 / 4)) * d) 4) with (pow (L_em * (5 / 4)) 4 * pow d 4) in Hle4 by (simpl; ring).
      exact Hle4. }
    assert (Hupper : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2 <= K_t * d).
    { assert (Hnn0 : 0 <= pow (c_abs Z0) 3) by (apply pow_le, c_abs_nonneg).
      assert (Hnn1 : 0 <= pow (c_abs Z1) 4) by (apply pow_le, c_abs_nonneg).
      assert (Hnn2 : 0 <= c_abs Z2) by apply c_abs_nonneg.
      assert (Hp01 : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 <= (8 / pow d 3) * (pow (L_em * (5 / 4)) 4 * pow d 4))
        by (apply Rmult_le_compat; assumption).
      assert (Hsimp : (8 / pow d 3) * (pow (L_em * (5 / 4)) 4 * pow d 4) = 8 * pow (L_em * (5 / 4)) 4 * d)
        by (simpl; field; lra).
      rewrite Hsimp in Hp01.
      apply Rle_trans with ((8 * pow (L_em * (5 / 4)) 4 * d) * M2);
        [apply Rmult_le_compat; [nra | exact Hnn2 | exact Hp01 | exact HB2] | unfold K_t; lra]. }
    lra. }
  assert (Hzeta_zfr : forall sg, 1 - delta_zfr < sg <= 1 ->
    ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)).
  { intros sg [Hsg_lo Hsg_hi] Hex.
    destruct Hsg_hi as [Hlt | Heq].
    - set (d := 4 * (1 - sg)).
      assert (HdK4 : K_t * d < 1).
      { unfold d.
        assert (Hdel_lt : 1 - sg < / (5 * K_t + 1)) by lra.
        apply Rlt_trans with (K_t * (4 * / (5 * K_t + 1))); [nra |].
        apply (Rmult_lt_reg_r (5 * K_t + 1)); [lra |].
        replace (K_t * (4 * / (5 * K_t + 1)) * (5 * K_t + 1))
          with (4 * K_t * (/ (5 * K_t + 1) * (5 * K_t + 1))) by ring.
        rewrite Rinv_l by lra. lra. }
      apply (Hzeta_contradict sg d ltac:(lra) ltac:(lra) ltac:(unfold d; lra)
               ltac:(unfold d; lra) ltac:(unfold d; lra) HdK4 Hex).
    - subst sg.
      set (d := Rmin (1 / 4) (/ (2 * K_t + 1))).
      assert (Hd0 : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]).
      assert (Hd14 : d <= 1 / 4) by (unfold d; apply Rmin_l).
      assert (HdK2 : d <= / (2 * K_t + 1)) by (unfold d; apply Rmin_r).
      assert (HKd : K_t * d < 1).
      { apply Rle_lt_trans with (K_t * / (2 * K_t + 1)); [nra |].
        apply (Rmult_lt_reg_r (2 * K_t + 1)); [lra |].
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
      apply (Hzeta_contradict 1 d ltac:(lra) ltac:(lra) Hd0 ltac:(lra) ltac:(lra) HKd Hex). }
  exists delta_zfr. repeat split; try assumption.
  intros sg [Hsg_lo Hsg_hi] [E [HE HE0]].
  assert (Hnz : (sg, t) <> (1, 0)) by (intros Heq; inversion Heq; lra).
  destruct (zeta_em_converges sg t ltac:(lra) Hnz) as [Z_em HZm].
  pose proof (eta_eq_factor_mul_zeta_em sg t E Z_em ltac:(lra) Hnz HE HZm) as Hrel.
  unfold c_is_zero in HE0. rewrite HE0 in Hrel.
  symmetry in Hrel.
  destruct (proj1 (c_mul_zero_iff _ _) Hrel) as [Hf0 | HZ0].
  - exact (eta_factor_nonzero_strip (sg, t) ltac:(cbn [fst]; lra) Hf0).
  - exact (Hzeta_zfr sg ltac:(lra) (ex_intro _ Z_em (conj HZm HZ0))).
Qed.
