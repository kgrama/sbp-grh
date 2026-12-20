(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j2_BoundaryEtaNonVanishing.v — Eta Lipschitz & Boundary Non-Vanishing
    (Sections 3–4 of P87j_BoundaryNonVanishing).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity.
From SBP Require Import P87j1_BoundaryPoleBounds.

Open Scope R_scope.

(** ========================================================================= *)
(** 3. LIPSCHITZ CONTINUITY OF `eta(sg, theta)` AT `sg = 1`                   *)
(** ========================================================================= *)

Lemma one_sub_exp_neg_le : forall y, 0 <= y -> 1 - exp (- y) <= y.
Proof.
  intros y [Hypos | <-]; [| rewrite Ropp_0, exp_0; lra].
  pose proof (exp_ineq1 (- y) ltac:(lra)); lra.
Qed.

Lemma ln_le_2_sqrt : forall c, 1 <= c -> ln c <= 2 * exp (ln c / 2).
Proof.
  intros c Hc.
  assert (Hln : 0 <= ln c).
  { rewrite <- ln_1. destruct Hc as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  destruct Hln as [Hlpos | Heq].
  - pose proof (exp_ineq1 (ln c / 2) ltac:(lra)). lra.
  - rewrite <- Heq, Rdiv_0_l, exp_0; lra.
Qed.

Lemma eta_pair_lipschitz : forall sg theta k,
  1 < sg <= 2 -> (1 <= k)%nat ->
  let p := fun s => c_sub (nat_cpow_neg (2 * k - 1)%nat s) (nat_cpow_neg (2 * k)%nat s) in
  c_abs (c_sub (p (sg, theta)) (p (1, theta))) <=
    2 * (3 + 2 * Rabs theta) * (sg - 1) * radial_decay (3 / 2) (k - 1)%nat.
Proof.
  intros sg theta k [Hsg1 Hsg2] Hk p.
  set (a := INR (2 * k - 1)).
  set (b := INR (2 * k)).
  assert (Ha1 : 1 <= a) by (unfold a; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hab : a < b) by (unfold a, b; apply lt_INR; lia).
  assert (Hb_eq : b - a = 1).
  { unfold a, b. replace (2 * k)%nat with (S (2 * k - 1)) at 1 by lia. rewrite S_INR; ring. }
  assert (Hka : INR k <= a) by (unfold a; apply le_INR; lia).
  assert (Hdec_bd : forall c, a <= c <= b ->
    exp (- 2 * ln c) <= radial_decay (3 / 2) (k - 1)%nat /\
    exp (- 2 * ln c) * ln c <= 2 * radial_decay (3 / 2) (k - 1)%nat).
  { intros c [Hc1 Hc2].
    unfold radial_decay. replace (S (k - 1)) with k by lia.
    assert (Hln_c : 0 <= ln c).
    { rewrite <- ln_1. destruct (Rle_lt_or_eq_dec 1 c ltac:(lra)) as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hk0 : 0 < INR k) by (apply lt_0_INR; lia).
    assert (Hln_kc : ln (INR k) <= ln c).
    { destruct (Rle_lt_or_eq_dec (INR k) c ltac:(lra)) as [Hl | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
    split.
    - assert (Hle : - 2 * ln c <= - (3 / 2) * ln (INR k)) by nra.
      destruct Hle as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity].
    - pose proof (ln_le_2_sqrt c ltac:(lra)) as Hln2.
      apply Rle_trans with (exp (- 2 * ln c) * (2 * exp (ln c / 2)));
        [pose proof (exp_pos (- 2 * ln c)); nra |].
      replace (exp (- 2 * ln c) * (2 * exp (ln c / 2))) with (2 * (exp (- 2 * ln c) * exp (ln c / 2))) by ring.
      rewrite <- exp_plus.
      replace (- 2 * ln c + ln c / 2) with (- (3 / 2) * ln c) by field.
      assert (Hle : - (3 / 2) * ln c <= - (3 / 2) * ln (INR k)) by nra.
      destruct Hle as [Hl | Heq]; [pose proof (exp_increasing _ _ Hl); lra | rewrite Heq; lra]. }
  assert (Hre_bd : Rabs (fst (c_sub (p (sg, theta)) (p (1, theta)))) <=
                   (3 + 2 * Rabs theta) * (sg - 1) * radial_decay (3 / 2) (k - 1)%nat).
  { set (g := fun u => fst (r_cpow u (- sg, - theta)) - fst (r_cpow u (- 1, - theta))).
    set (dg := fun u =>
      (- sg * cos (- theta * ln u) + theta * sin (- theta * ln u)) * exp (- sg * ln u) / u -
      (- 1 * cos (- theta * ln u) + theta * sin (- theta * ln u)) * exp (- 1 * ln u) / u).
    assert (Heq : fst (c_sub (p (sg, theta)) (p (1, theta))) = g a - g b).
    { unfold p, g, a, b; rewrite <- !r_cpow_nat_neg by lia; rewrite !r_cpow_cartesian;
        unfold c_sub; cbn [fst snd];
        replace (Ropp 1) with (- 1) by ring; ring. }
    rewrite Heq, Rabs_minus_sym.
    destruct (MVT_cor2 g dg a b Hab
                (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                   (proj1 (r_cpow_neg_deriv_bound sg theta c ltac:(lra) ltac:(lra)))
                   (proj1 (r_cpow_neg_deriv_bound 1 theta c ltac:(lra) ltac:(lra)))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Hdiff, Hb_eq, Rmult_1_r.
    unfold dg.
    assert (Hc0 : 0 < c) by lra.
    assert (Hln_c : 0 <= ln c).
    { rewrite <- ln_1. destruct (Rle_lt_or_eq_dec 1 c ltac:(lra)) as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hrew :
      (- sg * cos (- theta * ln c) + theta * sin (- theta * ln c)) * exp (- sg * ln c) / c -
      (- 1 * cos (- theta * ln c) + theta * sin (- theta * ln c)) * exp (- 1 * ln c) / c =
      - (sg - 1) * cos (- theta * ln c) * (exp (- sg * ln c) / c) +
      (- 1 * cos (- theta * ln c) + theta * sin (- theta * ln c)) *
        ((exp (- sg * ln c) - exp (- 1 * ln c)) / c)) by (field; lra).
    rewrite Hrew.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := sg - 1) by lra.
    pose proof (COS_bound (- theta * ln c)); pose proof (SIN_bound (- theta * ln c)).
    assert (Hcos : Rabs (cos (- theta * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hsin : Rabs (sin (- theta * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hec1 : Rabs (exp (- sg * ln c) / c) <= exp (- 2 * ln c)).
    { rewrite Rabs_pos_eq by (left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Hc0]).
      unfold Rdiv.
      replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by exact Hc0; reflexivity).
      rewrite <- exp_plus.
      destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - sg * ln c + - ln c <= - 2 * ln c)) as [Hl | Heq'];
        [left; apply exp_increasing; exact Hl | rewrite Heq'; right; reflexivity]. }
    assert (Hec2 : Rabs ((exp (- sg * ln c) - exp (- 1 * ln c)) / c) <= (sg - 1) * (exp (- 2 * ln c) * ln c)).
    { replace ((exp (- sg * ln c) - exp (- 1 * ln c)) / c)
        with (- (exp (- 2 * ln c) * (1 - exp (- ((sg - 1) * ln c))))).
      - rewrite Rabs_Ropp, Rabs_mult, Rabs_pos_eq by (left; apply exp_pos).
        assert (H1m_pos : 0 <= 1 - exp (- ((sg - 1) * ln c))).
        { destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - ((sg - 1) * ln c) <= 0)) as [Hl | Heq'];
            [pose proof (exp_increasing _ _ Hl); rewrite exp_0 in *; lra | rewrite Heq', exp_0; lra]. }
        rewrite Rabs_pos_eq by exact H1m_pos.
        pose proof (one_sub_exp_neg_le ((sg - 1) * ln c) ltac:(nra)) as H1m.
        replace ((sg - 1) * (exp (- 2 * ln c) * ln c))
          with (exp (- 2 * ln c) * ((sg - 1) * ln c)) by ring.
        apply Rmult_le_compat_l; [left; apply exp_pos | exact H1m].
      - replace (- 2 * ln c) with (- 1 * ln c + - ln c) by ring.
        replace (- sg * ln c) with (- 1 * ln c + - ((sg - 1) * ln c)) by ring.
        rewrite !exp_plus, exp_Ropp, exp_ln by exact Hc0.
        field; lra. }
    assert (Htrig : Rabs (- 1 * cos (- theta * ln c) + theta * sin (- theta * ln c)) <= 1 + Rabs theta).
    { eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult.
      replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra).
      pose proof (Rabs_pos theta); nra. }
    destruct (Hdec_bd c ltac:(lra)) as [Hd1 Hd2].
    pose proof (Rabs_pos (cos (- theta * ln c))); pose proof (Rabs_pos (exp (- sg * ln c) / c)).
    pose proof (Rabs_pos (- 1 * cos (- theta * ln c) + theta * sin (- theta * ln c))).
    pose proof (Rabs_pos ((exp (- sg * ln c) - exp (- 1 * ln c)) / c)).
    pose proof (Rabs_pos theta); pose proof (exp_pos (- 2 * ln c)).
    assert (Hp1 : (sg - 1) * Rabs (cos (- theta * ln c)) * Rabs (exp (- sg * ln c) / c) <=
                  (sg - 1) * radial_decay (3 / 2) (k - 1)%nat).
    { apply Rle_trans with ((sg - 1) * 1 * exp (- 2 * ln c));
        [apply Rmult_le_compat; nra | nra]. }
    assert (Hp2 : Rabs (- 1 * cos (- theta * ln c) + theta * sin (- theta * ln c)) *
                  Rabs ((exp (- sg * ln c) - exp (- 1 * ln c)) / c) <=
                  (1 + Rabs theta) * ((sg - 1) * (2 * radial_decay (3 / 2) (k - 1)%nat))).
    { apply Rmult_le_compat; try lra; eapply Rle_trans; [exact Hec2 | apply Rmult_le_compat_l; lra]. }
    lra. }
  assert (Him_bd : Rabs (snd (c_sub (p (sg, theta)) (p (1, theta)))) <=
                   (3 + 2 * Rabs theta) * (sg - 1) * radial_decay (3 / 2) (k - 1)%nat).
  { set (g := fun u => snd (r_cpow u (- sg, - theta)) - snd (r_cpow u (- 1, - theta))).
    set (dg := fun u =>
      (- sg * sin (- theta * ln u) - theta * cos (- theta * ln u)) * exp (- sg * ln u) / u -
      (- 1 * sin (- theta * ln u) - theta * cos (- theta * ln u)) * exp (- 1 * ln u) / u).
    assert (Heq : snd (c_sub (p (sg, theta)) (p (1, theta))) = g a - g b).
    { unfold p, g, a, b; rewrite <- !r_cpow_nat_neg by lia; rewrite !r_cpow_cartesian;
        unfold c_sub; cbn [fst snd];
        replace (Ropp 1) with (- 1) by ring; ring. }
    rewrite Heq, Rabs_minus_sym.
    destruct (MVT_cor2 g dg a b Hab
                (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                   (proj2 (r_cpow_neg_deriv_bound sg theta c ltac:(lra) ltac:(lra)))
                   (proj2 (r_cpow_neg_deriv_bound 1 theta c ltac:(lra) ltac:(lra)))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Hdiff, Hb_eq, Rmult_1_r.
    unfold dg.
    assert (Hc0 : 0 < c) by lra.
    assert (Hln_c : 0 <= ln c).
    { rewrite <- ln_1. destruct (Rle_lt_or_eq_dec 1 c ltac:(lra)) as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hrew :
      (- sg * sin (- theta * ln c) - theta * cos (- theta * ln c)) * exp (- sg * ln c) / c -
      (- 1 * sin (- theta * ln c) - theta * cos (- theta * ln c)) * exp (- 1 * ln c) / c =
      - (sg - 1) * sin (- theta * ln c) * (exp (- sg * ln c) / c) +
      (- 1 * sin (- theta * ln c) - theta * cos (- theta * ln c)) *
        ((exp (- sg * ln c) - exp (- 1 * ln c)) / c)) by (field; lra).
    rewrite Hrew.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := sg - 1) by lra.
    pose proof (COS_bound (- theta * ln c)); pose proof (SIN_bound (- theta * ln c)).
    assert (Hcos : Rabs (cos (- theta * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hsin : Rabs (sin (- theta * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hec1 : Rabs (exp (- sg * ln c) / c) <= exp (- 2 * ln c)).
    { rewrite Rabs_pos_eq by (left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Hc0]).
      unfold Rdiv.
      replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by exact Hc0; reflexivity).
      rewrite <- exp_plus.
      destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - sg * ln c + - ln c <= - 2 * ln c)) as [Hl | Heq'];
        [left; apply exp_increasing; exact Hl | rewrite Heq'; right; reflexivity]. }
    assert (Hec2 : Rabs ((exp (- sg * ln c) - exp (- 1 * ln c)) / c) <= (sg - 1) * (exp (- 2 * ln c) * ln c)).
    { replace ((exp (- sg * ln c) - exp (- 1 * ln c)) / c)
        with (- (exp (- 2 * ln c) * (1 - exp (- ((sg - 1) * ln c))))).
      - rewrite Rabs_Ropp, Rabs_mult, Rabs_pos_eq by (left; apply exp_pos).
        assert (H1m_pos : 0 <= 1 - exp (- ((sg - 1) * ln c))).
        { destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - ((sg - 1) * ln c) <= 0)) as [Hl | Heq'];
            [pose proof (exp_increasing _ _ Hl); rewrite exp_0 in *; lra | rewrite Heq', exp_0; lra]. }
        rewrite Rabs_pos_eq by exact H1m_pos.
        pose proof (one_sub_exp_neg_le ((sg - 1) * ln c) ltac:(nra)) as H1m.
        replace ((sg - 1) * (exp (- 2 * ln c) * ln c))
          with (exp (- 2 * ln c) * ((sg - 1) * ln c)) by ring.
        apply Rmult_le_compat_l; [left; apply exp_pos | exact H1m].
      - replace (- 2 * ln c) with (- 1 * ln c + - ln c) by ring.
        replace (- sg * ln c) with (- 1 * ln c + - ((sg - 1) * ln c)) by ring.
        rewrite !exp_plus, exp_Ropp, exp_ln by exact Hc0.
        field; lra. }
    assert (Htrig : Rabs (- 1 * sin (- theta * ln c) - theta * cos (- theta * ln c)) <= 1 + Rabs theta).
    { replace (- 1 * sin (- theta * ln c) - theta * cos (- theta * ln c))
        with (- 1 * sin (- theta * ln c) + (- theta) * cos (- theta * ln c)) by ring.
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult, Rabs_Ropp.
      replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra).
      pose proof (Rabs_pos theta); nra. }
    destruct (Hdec_bd c ltac:(lra)) as [Hd1 Hd2].
    pose proof (Rabs_pos (sin (- theta * ln c))); pose proof (Rabs_pos (exp (- sg * ln c) / c)).
    pose proof (Rabs_pos (- 1 * sin (- theta * ln c) - theta * cos (- theta * ln c))).
    pose proof (Rabs_pos ((exp (- sg * ln c) - exp (- 1 * ln c)) / c)).
    pose proof (Rabs_pos theta); pose proof (exp_pos (- 2 * ln c)).
    assert (Hp1 : (sg - 1) * Rabs (sin (- theta * ln c)) * Rabs (exp (- sg * ln c) / c) <=
                  (sg - 1) * radial_decay (3 / 2) (k - 1)%nat).
    { apply Rle_trans with ((sg - 1) * 1 * exp (- 2 * ln c));
        [apply Rmult_le_compat; nra | nra]. }
    assert (Hp2 : Rabs (- 1 * sin (- theta * ln c) - theta * cos (- theta * ln c)) *
                  Rabs ((exp (- sg * ln c) - exp (- 1 * ln c)) / c) <=
                  (1 + Rabs theta) * ((sg - 1) * (2 * radial_decay (3 / 2) (k - 1)%nat))).
    { apply Rmult_le_compat; try lra; eapply Rle_trans; [exact Hec2 | apply Rmult_le_compat_l; lra]. }
    lra. }
  destruct (c_sub (p (sg, theta)) (p (1, theta))) as [u v];
    unfold c_abs, c_norm2; cbn [fst snd] in *.
  apply Rle_trans with (Rabs u + Rabs v); [| lra].
  rewrite <- (sqrt_square (Rabs u + Rabs v))
    by (pose proof (Rabs_pos u); pose proof (Rabs_pos v); lra).
  apply sqrt_le_1_alt.
  assert (Hu : u * u = Rabs u * Rabs u)
    by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr u); unfold Rsqr in *; lra); reflexivity).
  assert (Hv : v * v = Rabs v * Rabs v)
    by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr v); unfold Rsqr in *; lra); reflexivity).
  pose proof (Rabs_pos u); pose proof (Rabs_pos v); nra.
Qed.

Lemma eta_lipschitz_at_1 : forall theta,
  exists L : R, 0 <= L /\
    forall sg E1 Esg,
      1 < sg <= 2 ->
      c_lim (eta_partial (1, theta)) E1 ->
      c_lim (eta_partial (sg, theta)) Esg ->
      c_abs (c_sub Esg E1) <= L * (sg - 1).
Proof.
  intros theta.
  destruct (pseries_converges_gt_1 (3 / 2) ltac:(lra)) as [S32 HS32].
  assert (HS32_le : forall N, Rsum_nat (radial_decay (3 / 2)) N <= S32).
  { intros N. destruct (Rle_lt_dec (Rsum_nat (radial_decay (3 / 2)) N) S32) as [Hle | Hgt];
      [exact Hle | exfalso].
    destruct (HS32 ((Rsum_nat (radial_decay (3 / 2)) N - S32) / 2) ltac:(lra)) as [K HK].
    specialize (HK (Nat.max N K) ltac:(lia)).
    pose proof (Rsum_nat_mono (radial_decay (3 / 2)) N (Nat.max N K)
                  (radial_decay_nonneg (3 / 2)) ltac:(lia)).
    unfold R_dist in HK; destruct (Rabs_def2 _ _ HK); lra. }
  assert (HS32_nn : 0 <= S32) by (pose proof (HS32_le 0%nat); cbn [Rsum_nat] in *; lra).
  exists (2 * (3 + 2 * Rabs theta) * S32).
  split; [pose proof (Rabs_pos theta); nra |].
  intros sg E1 Esg Hsg HE1 HEsg.
  assert (Hpair : forall s N,
    eta_partial s (2 * N)%nat =
    c_sum (fun k => c_sub (nat_cpow_neg (2 * S k - 1)%nat s) (nat_cpow_neg (2 * S k)%nat s)) N).
  { intros s. induction N as [| m IH].
    - unfold eta_partial, c_sum_from1; reflexivity.
    - replace (2 * S m)%nat with (S (S (2 * m))) by lia.
      unfold eta_partial, c_sum_from1 in *; cbn [c_sum].
      rewrite IH.
      assert (Hp1 : pow (-1) (S (2 * m) - 1) = 1).
      { replace (S (2 * m) - 1)%nat with (2 * m)%nat by lia.
        clear; induction m as [| k IHk]; [reflexivity |].
        replace (2 * S k)%nat with (S (S (2 * k))) by lia; cbn [pow]; rewrite IHk; ring. }
      assert (Hp2 : pow (-1) (S (S (2 * m)) - 1) = - 1).
      { replace (S (S (2 * m)) - 1)%nat with (S (2 * m))%nat by lia.
        cbn [pow].
        assert (H2m : pow (-1) (2 * m) = 1).
        { clear; induction m as [| k IHk]; [reflexivity |].
          replace (2 * S k)%nat with (S (S (2 * k))) by lia; cbn [pow]; rewrite IHk; ring. }
        rewrite H2m; ring. }
      rewrite Hp1, Hp2.
      replace (2 * S m - 1)%nat with (S (2 * m)) by lia.
      replace (2 * S m)%nat with (S (S (2 * m))) by lia.
      destruct (c_sum _ m), (nat_cpow_neg (S (2 * m)) s), (nat_cpow_neg (S (S (2 * m))) s);
        unfold c_add, c_sub, c_scale; simpl; f_equal; ring. }
  assert (Hdiff_bd : forall N,
    c_abs (c_sub (eta_partial (sg, theta) (2 * N)%nat) (eta_partial (1, theta) (2 * N)%nat)) <=
    2 * (3 + 2 * Rabs theta) * S32 * (sg - 1)).
  { intros N. rewrite !Hpair.
    set (d := fun k =>
      c_sub (c_sub (nat_cpow_neg (2 * S k - 1)%nat (sg, theta)) (nat_cpow_neg (2 * S k)%nat (sg, theta)))
            (c_sub (nat_cpow_neg (2 * S k - 1)%nat (1, theta)) (nat_cpow_neg (2 * S k)%nat (1, theta)))).
    assert (Hlin :
      c_sub (c_sum (fun k => c_sub (nat_cpow_neg (2 * S k - 1)%nat (sg, theta)) (nat_cpow_neg (2 * S k)%nat (sg, theta))) N)
            (c_sum (fun k => c_sub (nat_cpow_neg (2 * S k - 1)%nat (1, theta)) (nat_cpow_neg (2 * S k)%nat (1, theta))) N) =
      c_sum d N).
    { induction N as [| m IH]; cbn [c_sum].
      - unfold c_sub, c_zero; simpl; f_equal; ring.
      - rewrite <- IH; unfold d.
        destruct (c_sum _ m), (c_sum _ m),
                 (c_sub (nat_cpow_neg (2 * S m - 1)%nat (sg, theta)) _),
                 (c_sub (nat_cpow_neg (2 * S m - 1)%nat (1, theta)) _);
          unfold c_add, c_sub; simpl; f_equal; ring. }
    rewrite Hlin.
    eapply Rle_trans; [apply c_sum_triangle |].
    assert (Hsum_le : Rsum_nat (fun k => c_abs (d k)) N <=
                      2 * (3 + 2 * Rabs theta) * (sg - 1) * Rsum_nat (radial_decay (3 / 2)) N).
    { clear Hlin. induction N as [| m IH]; cbn [Rsum_nat]; [lra |].
      pose proof (eta_pair_lipschitz sg theta (S m) Hsg ltac:(lia)) as Hm.
      replace (S m - 1)%nat with m in Hm by lia.
      cbv beta zeta in Hm; fold (d m) in Hm. rewrite Rmult_plus_distr_l; lra. }
    apply Rle_trans with (2 * (3 + 2 * Rabs theta) * (sg - 1) * Rsum_nat (radial_decay (3 / 2)) N);
      [exact Hsum_le |].
    replace (2 * (3 + 2 * Rabs theta) * S32 * (sg - 1))
      with (2 * (3 + 2 * Rabs theta) * (sg - 1) * S32) by ring.
    apply Rmult_le_compat_l; [pose proof (Rabs_pos theta); nra | exact (HS32_le N)]. }
  assert (Hcv_diff : c_lim (fun N => c_sub (eta_partial (sg, theta) (2 * N)%nat)
                                          (eta_partial (1, theta) (2 * N)%nat))
                           (c_sub Esg E1)).
  { destruct HE1 as [Hr1 Hi1], HEsg as [Hrs His].
    split; intros eps Heps.
    - destruct (Hrs (eps / 2) ltac:(lra)) as [N1 HN1].
      destruct (Hr1 (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2). intros n Hn.
      specialize (HN1 (2 * n)%nat ltac:(lia)); specialize (HN2 (2 * n)%nat ltac:(lia)).
      unfold c_sub, R_dist in *; cbn [fst] in *.
      replace (fst (eta_partial (sg, theta) (2 * n)%nat) - fst (eta_partial (1, theta) (2 * n)%nat) -
               (fst Esg - fst E1))
        with ((fst (eta_partial (sg, theta) (2 * n)%nat) - fst Esg) +
              (- (fst (eta_partial (1, theta) (2 * n)%nat) - fst E1))) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp; lra.
    - destruct (His (eps / 2) ltac:(lra)) as [N1 HN1].
      destruct (Hi1 (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2). intros n Hn.
      specialize (HN1 (2 * n)%nat ltac:(lia)); specialize (HN2 (2 * n)%nat ltac:(lia)).
      unfold c_sub, R_dist in *; cbn [snd] in *.
      replace (snd (eta_partial (sg, theta) (2 * n)%nat) - snd (eta_partial (1, theta) (2 * n)%nat) -
               (snd Esg - snd E1))
        with ((snd (eta_partial (sg, theta) (2 * n)%nat) - snd Esg) +
              (- (snd (eta_partial (1, theta) (2 * n)%nat) - snd E1))) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp; lra. }
  pose proof (c_lim_abs _ _ Hcv_diff) as Ha_cv.
  destruct (Rle_lt_dec (c_abs (c_sub Esg E1)) (2 * (3 + 2 * Rabs theta) * S32 * (sg - 1))) as [Hle | Hgt];
    [exact Hle | exfalso].
  destruct (Ha_cv ((c_abs (c_sub Esg E1) - 2 * (3 + 2 * Rabs theta) * S32 * (sg - 1)) / 2) ltac:(lra))
    as [N HN].
  specialize (HN N ltac:(lia)); pose proof (Hdiff_bd N).
  unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
Qed.

(** ========================================================================= *)
(** 4. MAIN THEOREM: BOUNDARY NON-VANISHING ON `Re(s) = 1` (`rho = 1/2`)      *)
(** ========================================================================= *)

Lemma eta_zeta_lim_gt_1 : forall s Z E,
  c_lim (zeta_partial s) Z ->
  c_lim (eta_partial s) E ->
  E = c_mul (eta_factor s) Z.
Proof.
  intros s Z E [Hzr Hzi] [Her Hei].
  set (f := c_scale 2 (nat_cpow_neg 2%nat s)).
  assert (Hsub : c_lim (fun N => c_sub (zeta_partial s (2 * N)%nat) (eta_partial s (2 * N)%nat))
                       (c_sub Z E)).
  { split; intros eps Heps.
    - destruct (Hzr (eps / 2) ltac:(lra)) as [N1 HN1].
      destruct (Her (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2). intros n Hn.
      specialize (HN1 (2 * n)%nat ltac:(lia)); specialize (HN2 (2 * n)%nat ltac:(lia)).
      unfold c_sub, R_dist in *; cbn [fst] in *.
      replace (fst (zeta_partial s (2 * n)%nat) - fst (eta_partial s (2 * n)%nat) - (fst Z - fst E))
        with ((fst (zeta_partial s (2 * n)%nat) - fst Z) + (- (fst (eta_partial s (2 * n)%nat) - fst E))) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp; lra.
    - destruct (Hzi (eps / 2) ltac:(lra)) as [N1 HN1].
      destruct (Hei (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2). intros n Hn.
      specialize (HN1 (2 * n)%nat ltac:(lia)); specialize (HN2 (2 * n)%nat ltac:(lia)).
      unfold c_sub, R_dist in *; cbn [snd] in *.
      replace (snd (zeta_partial s (2 * n)%nat) - snd (eta_partial s (2 * n)%nat) - (snd Z - snd E))
        with ((snd (zeta_partial s (2 * n)%nat) - snd Z) + (- (snd (eta_partial s (2 * n)%nat) - snd E))) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp; lra. }
  assert (Hmul : c_lim (fun N => c_mul f (zeta_partial s N)) (c_mul f Z)).
  { destruct f as [fr fi].
    split; unfold c_mul; cbn [fst snd].
    - apply CV_minus; [apply CV_mult; [intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto | exact Hzr]
                      | apply CV_mult; [intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto | exact Hzi]].
    - apply CV_plus; [apply CV_mult; [intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto | exact Hzi]
                     | apply CV_mult; [intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto | exact Hzr]]. }
  assert (Heq : c_sub Z E = c_mul f Z).
  { destruct Hsub as [Hsr Hsi], Hmul as [Hmr Hmi].
    assert (Hmr' : Un_cv (fun N => fst (c_sub (zeta_partial s (2 * N)%nat) (eta_partial s (2 * N)%nat))) (fst (c_mul f Z))).
    { intros e He; destruct (Hmr e He) as [N HN]; exists N; intros n Hn; rewrite eta_zeta_partial_relation; apply HN; exact Hn. }
    assert (Hmi' : Un_cv (fun N => snd (c_sub (zeta_partial s (2 * N)%nat) (eta_partial s (2 * N)%nat))) (snd (c_mul f Z))).
    { intros e He; destruct (Hmi e He) as [N HN]; exists N; intros n Hn; rewrite eta_zeta_partial_relation; apply HN; exact Hn. }
    destruct (c_sub Z E), (c_mul f Z); cbn [fst snd] in *.
    f_equal; [exact (UL_sequence _ _ _ Hsr Hmr') | exact (UL_sequence _ _ _ Hsi Hmi')]. }
  unfold eta_factor; fold f; destruct Z, E, f; unfold c_sub, c_mul, c_one in *; cbn [fst snd] in *; inversion Heq; f_equal; lra.
Qed.

Lemma eta_factor_diff_le : forall sg theta,
  1 < sg <= 2 ->
  c_abs (c_sub (eta_factor (sg, theta)) (eta_factor (1, theta))) <= (sg - 1) * ln 2.
Proof.
  intros sg theta [Hsg1 Hsg2].
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold eta_factor, c_sub, c_one, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
  replace (INR 2) with 2 by (simpl; ring).
  destruct (ccx_0_1_eval (- sg * ln 2) (- theta * ln 2)) as [Hr1 Hi1].
  destruct (ccx_0_1_eval (Ropp 1 * ln 2) (- theta * ln 2)) as [Hr2 Hi2].
  rewrite Hr1, Hi1, Hr2, Hi2.
  replace (Ropp 1 * ln 2) with (- 1 * ln 2) by ring.
  unfold c_abs, c_norm2; cbn [fst snd].
  set (d := 2 * exp (- 1 * ln 2) - 2 * exp (- sg * ln 2)).
  assert (Hd_eq : d = 1 - exp (- ((sg - 1) * ln 2))).
  { unfold d. replace (- 1 * ln 2) with (- ln 2) by ring.
    replace (- sg * ln 2) with (- ln 2 + - ((sg - 1) * ln 2)) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln by lra; field. }
  assert (Hd_nn : 0 <= d).
  { rewrite Hd_eq. pose proof (exp_increasing (- ((sg - 1) * ln 2)) 0 ltac:(nra)); rewrite exp_0 in *; lra. }
  pose proof (sin2_cos2 (- theta * ln 2)) as Hsc; unfold Rsqr in Hsc.
  replace ((1 - 2 * (exp (- sg * ln 2) * cos (- theta * ln 2)) -
            (1 - 2 * (exp (- 1 * ln 2) * cos (- theta * ln 2)))) *
           (1 - 2 * (exp (- sg * ln 2) * cos (- theta * ln 2)) -
            (1 - 2 * (exp (- 1 * ln 2) * cos (- theta * ln 2)))) +
           (0 - 2 * (exp (- sg * ln 2) * sin (- theta * ln 2)) -
            (0 - 2 * (exp (- 1 * ln 2) * sin (- theta * ln 2)))) *
           (0 - 2 * (exp (- sg * ln 2) * sin (- theta * ln 2)) -
            (0 - 2 * (exp (- 1 * ln 2) * sin (- theta * ln 2)))))
    with (d * d * (sin (- theta * ln 2) * sin (- theta * ln 2) +
                   cos (- theta * ln 2) * cos (- theta * ln 2)))
    by (unfold d; ring).
  rewrite Hsc, Rmult_1_r, sqrt_square by exact Hd_nn.
  rewrite Hd_eq. apply one_sub_exp_neg_le; nra.
Qed.

(** HADAMARD-DE LA VALLEE POUSSIN BOUNDARY NON-VANISHING (`Re(s) = 1`):
    for EVERY `theta <> 0` where `eta_factor (1, theta) <> c_zero`,
    `eta(1 + i*theta) <> 0`! *)
Theorem eta_nonzero_on_boundary : forall theta,
  theta <> 0 ->
  eta_factor (1, theta) <> c_zero ->
  ~ (exists E : C, c_lim (eta_partial (1, theta)) E /\ c_is_zero E).
Proof.
  intros theta Hth Hfnz [E1 [HE1 HE1_0]].
  unfold c_is_zero in HE1_0; subst E1.
  destruct (eta_lipschitz_at_1 theta) as [L [HL Hlip]].
  set (c := c_abs (eta_factor (1, theta)) / 2).
  assert (Hc_pos : 0 < c).
  { unfold c. destruct (eta_factor (1, theta)) as [a b] eqn:Ef.
    unfold c_abs, c_norm2; cbn [fst snd].
    assert (Hp : 0 < a * a + b * b).
    { destruct (Req_dec a 0) as [-> | Ha]; [destruct (Req_dec b 0) as [-> | Hb]; [exfalso; apply Hfnz; reflexivity | nra] | nra]. }
    pose proof (sqrt_lt_R0 _ Hp); lra. }
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  set (M2 := / Rabs (2 * theta) + 4 * (2 + Rabs (2 * theta))).
  assert (HM2 : 0 < M2).
  { unfold M2. assert (H2t : 0 < Rabs (2 * theta)) by (apply Rabs_pos_lt; lra).
    pose proof (Rinv_0_lt_compat _ H2t); lra. }
  set (K := 8 * pow (L / c) 4 * M2).
  assert (HK : 0 <= K).
  { unfold K. assert (Hlc : 0 <= L / c) by (unfold Rdiv; pose proof (Rinv_0_lt_compat c Hc_pos); nra).
    pose proof (pow_le (L / c) 4 Hlc); nra. }
  set (d := Rmin (Rmin 1 (c / ln 2)) (/ (2 * K + 1))).
  assert (Hd_pos : 0 < d).
  { unfold d; apply Rmin_pos; [apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; assumption]
                              | apply Rinv_0_lt_compat; lra]. }
  assert (Hd1 : d <= 1) by (unfold d; eapply Rle_trans; [apply Rmin_l | apply Rmin_l]).
  assert (Hdc : d <= c / ln 2) by (unfold d; eapply Rle_trans; [apply Rmin_l | apply Rmin_r]).
  assert (HdK : d <= / (2 * K + 1)) by (unfold d; apply Rmin_r).
  set (sg := 1 + d).
  assert (Hsg : 1 < sg <= 2) by (unfold sg; lra).
  destruct (zeta_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; lra)) as [Z0 HZ0].
  destruct (zeta_converges_re_gt_1 (sg, theta) ltac:(cbn [fst]; lra)) as [Z1 HZ1].
  destruct (zeta_converges_re_gt_1 (sg, 2 * theta) ltac:(cbn [fst]; lra)) as [Z2 HZ2].
  destruct (eta_converges_re_pos (sg, theta) ltac:(cbn [fst]; lra)) as [Esg HEsg].
  pose proof (zeta_341_ge_1 sg theta Z0 Z1 Z2 (proj1 Hsg) HZ0 HZ1 HZ2) as H341.
  pose proof (zeta_real_pole_bound sg Z0 Hsg HZ0) as HB0.
  pose proof (zeta_off_real_bound sg (2 * theta) Z2 Hsg ltac:(lra) HZ2) as HB2.
  pose proof (Hlip sg c_zero Esg Hsg HE1 HEsg) as HLip.
  replace (c_sub Esg c_zero) with Esg in HLip
    by (destruct Esg; unfold c_sub, c_zero; simpl; f_equal; ring).
  pose proof (eta_zeta_lim_gt_1 (sg, theta) Z1 Esg HZ1 HEsg) as Hrel.
  assert (Hf_ge : c <= c_abs (eta_factor (sg, theta))).
  { pose proof (eta_factor_diff_le sg theta Hsg) as Hfd.
    pose proof (c_abs_triang (eta_factor (sg, theta))
                  (c_sub (eta_factor (1, theta)) (eta_factor (sg, theta)))) as Htri.
    replace (c_add (eta_factor (sg, theta))
                   (c_sub (eta_factor (1, theta)) (eta_factor (sg, theta))))
      with (eta_factor (1, theta)) in Htri
      by (destruct (eta_factor (sg, theta)), (eta_factor (1, theta));
          unfold c_add, c_sub; simpl; f_equal; ring).
    assert (Hsym : c_abs (c_sub (eta_factor (1, theta)) (eta_factor (sg, theta))) =
                   c_abs (c_sub (eta_factor (sg, theta)) (eta_factor (1, theta)))).
    { destruct (eta_factor (1, theta)), (eta_factor (sg, theta));
        unfold c_abs, c_norm2, c_sub; simpl; f_equal; ring. }
    rewrite Hsym in Htri.
    assert (Hdl : (sg - 1) * ln 2 <= c).
    { replace (sg - 1) with d by (unfold sg; ring).
      apply (Rmult_le_reg_r (/ ln 2)); [apply Rinv_0_lt_compat; exact Hln2 |].
      rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. exact Hdc. }
    unfold c in *; lra. }
  assert (HB1 : c_abs Z1 <= (L / c) * d).
  { assert (Habs_rel : c_abs Esg = c_abs (eta_factor (sg, theta)) * c_abs Z1)
      by (rewrite Hrel; apply c_abs_mul).
    replace (sg - 1) with d in HLip by (unfold sg; ring).
    apply (Rmult_le_reg_l c); [exact Hc_pos |].
    replace (c * ((L / c) * d)) with (L * d) by (field; lra).
    pose proof (c_abs_nonneg Z1); nra. }
  replace (sg - 1) with d in HB0 by (unfold sg; ring).
  assert (Hpow0 : pow (c_abs Z0) 3 <= 8 / pow d 3).
  { assert (Hle3 : pow (c_abs Z0) 3 <= pow (2 / d) 3).
    { simpl. pose proof (c_abs_nonneg Z0).
      assert (H2d : 0 < 2 / d) by (apply Rdiv_lt_0_compat; lra).
      assert (Hsq : c_abs Z0 * c_abs Z0 <= (2 / d) * (2 / d)) by nra. nra. }
    replace (pow (2 / d) 3) with (8 / pow d 3) in Hle3 by (simpl; field; lra).
    exact Hle3. }
  assert (Hpow1 : pow (c_abs Z1) 4 <= pow (L / c) 4 * pow d 4).
  { assert (Hle4 : pow (c_abs Z1) 4 <= pow ((L / c) * d) 4).
    { simpl. pose proof (c_abs_nonneg Z1).
      assert (Hld : 0 <= (L / c) * d) by (unfold Rdiv; pose proof (Rinv_0_lt_compat c Hc_pos); nra).
      assert (Hsq : c_abs Z1 * c_abs Z1 <= ((L / c) * d) * ((L / c) * d)) by nra. nra. }
    replace (pow ((L / c) * d) 4) with (pow (L / c) 4 * pow d 4) in Hle4 by (simpl; ring).
    exact Hle4. }
  assert (Hupper : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2 <= K * d).
  { assert (Hnn0 : 0 <= pow (c_abs Z0) 3) by (apply pow_le, c_abs_nonneg).
    assert (Hnn1 : 0 <= pow (c_abs Z1) 4) by (apply pow_le, c_abs_nonneg).
    assert (Hnn2 : 0 <= c_abs Z2) by apply c_abs_nonneg.
    assert (Hp01 : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 <= (8 / pow d 3) * (pow (L / c) 4 * pow d 4)).
    { apply Rmult_le_compat; assumption. }
    assert (Hsimp : (8 / pow d 3) * (pow (L / c) 4 * pow d 4) = 8 * pow (L / c) 4 * d).
    { simpl. field; lra. }
    rewrite Hsimp in Hp01.
    apply Rle_trans with ((8 * pow (L / c) 4 * d) * M2).
    - apply Rmult_le_compat; [nra | exact Hnn2 | exact Hp01 | exact HB2].
    - unfold K; lra. }
  assert (HKd : K * d < 1).
  { apply Rle_lt_trans with (K * / (2 * K + 1)); [nra |].
    apply (Rmult_lt_reg_r (2 * K + 1)); [lra |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
  lra.
Qed.

(** Cylinder form: on the right boundary shell `rho = 1/2`, no non-spurious
    `.zero` sentinel exists for any `theta <> 0`. *)
Theorem cyl_eta_nonzero_on_boundary : forall theta,
  theta <> 0 ->
  eta_factor (1, theta) <> c_zero ->
  ~ cyl_eta_has_val (1 / 2) theta cyl_zero.
Proof.
  intros theta Hth Hfnz Hz.
  apply (eta_nonzero_on_boundary theta Hth Hfnz).
  rewrite cyl_eta_zero_iff in Hz.
  replace (cyl_to_strip (1 / 2) theta) with (1, theta) in Hz
    by (unfold cyl_to_strip, u_sign_mirror; f_equal; field).
  exact Hz.
Qed.
