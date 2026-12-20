(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87am4_DirichletAllTCollar.v — Vertical Lipschitz & Unconditional All-t
    Zero-Free Collar CF for Dirichlet L(s, chi_p)
    (Section 3 part 2 of P87am_DirichletRamanujanKuttaka).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N12_QuadraticLine N13_SignedCFLine
                        N15_VonMangoldtLine
                        P00R_CylinderEquivalence P02b_PrimePositionCylinder P03d_PrimeKuttakaCF
                        P85d_HeterodyneDifference P85e_EulerSieve P85f_ComplexDirichlet
                        P85l1_GammaIntegral
                        P87h_EulerPhasePositivity P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder P87s_KuttakaModularInversion
                        P87t_RamanujanCFError P87u_AllOddPrimePeriodZero
                        P87v_QuadraticL1NonZero P87ac_VonMangoldtHetCF
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.
From SBP Require Import P87am1_DirichletHeterodyneCF P87am2_DirichletEuler341
                        P87am3_DirichletPolylogBounds.

Open Scope R_scope.

Lemma sin_abs_le : forall x, Rabs (sin x) <= Rabs x.
Proof.
  intros x.
  destruct (Rtotal_order x 0) as [Hlt | [-> | Hgt]].
  - destruct (MVT_cor2 sin cos x 0 Hlt (fun c _ => derivable_pt_lim_sin c)) as [c [Hdiff _]].
    rewrite sin_0 in Hdiff.
    replace (sin x) with (- cos c * (0 - x)) by lra.
    rewrite Rabs_mult, Rabs_Ropp.
    pose proof (COS_bound c); assert (Hc : Rabs (cos c) <= 1) by (apply Rabs_le; lra).
    replace (Rabs (0 - x)) with (Rabs x) by (rewrite Rabs_minus_sym; f_equal; ring).
    pose proof (Rabs_pos x); nra.
  - rewrite sin_0, Rabs_R0; lra.
  - destruct (MVT_cor2 sin cos 0 x Hgt (fun c _ => derivable_pt_lim_sin c)) as [c [Hdiff _]].
    rewrite sin_0 in Hdiff.
    replace (sin x) with (cos c * (x - 0)) by lra.
    rewrite Rabs_mult.
    pose proof (COS_bound c); assert (Hc : Rabs (cos c) <= 1) by (apply Rabs_le; lra).
    replace (x - 0) with x by ring. pose proof (Rabs_pos x); nra.
Qed.

Lemma one_sub_cos_abs_le : forall x, Rabs (1 - cos x) <= Rabs x.
Proof.
  intros x.
  destruct (Rtotal_order x 0) as [Hlt | [-> | Hgt]].
  - destruct (MVT_cor2 cos (fun u => - sin u) x 0 Hlt (fun c _ => derivable_pt_lim_cos c)) as [c [Hdiff _]].
    rewrite cos_0 in Hdiff.
    replace (1 - cos x) with (- sin c * (0 - x)) by lra.
    rewrite Rabs_mult, Rabs_Ropp.
    pose proof (SIN_bound c); assert (Hs : Rabs (sin c) <= 1) by (apply Rabs_le; lra).
    replace (Rabs (0 - x)) with (Rabs x) by (rewrite Rabs_minus_sym; f_equal; ring).
    pose proof (Rabs_pos x); nra.
  - rewrite cos_0, Rminus_diag, Rabs_R0; lra.
  - destruct (MVT_cor2 cos (fun u => - sin u) 0 x Hgt (fun c _ => derivable_pt_lim_cos c)) as [c [Hdiff _]].
    rewrite cos_0 in Hdiff.
    replace (1 - cos x) with (sin c * (x - 0)) by lra.
    rewrite Rabs_mult.
    pose proof (SIN_bound c); assert (Hs : Rabs (sin c) <= 1) by (apply Rabs_le; lra).
    replace (x - 0) with x by ring. pose proof (Rabs_pos x); nra.
Qed.

Lemma qleg_L_vert_lipschitz : forall p S32 sg t L_sgt L_sg0,
  Z.prime p -> (2 < p)%Z ->
  (forall N, Rsum_nat (radial_decay (3 / 2)) N <= S32) ->
  3 / 4 <= sg -> sg <= 2 ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L_sgt ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (sg, 0)) L_sg0 ->
  c_abs (c_sub L_sgt L_sg0) <= 18 * S32 * IZR p * Rabs t.
Proof.
  intros p S32 sg t L_sgt L_sg0 Hp Hp2 HS32 Hsg1 Hsg2 Hsgt Hsg0.
  set (chi := qleg_cyl p).
  assert (HS32_nn : 0 <= S32).
  { pose proof (HS32 0%nat); cbn [Rsum_nat] in *; lra. }
  assert (Hchar_bd : forall N, c_abs (char_sum chi N) <= IZR p).
  { intros N. pose proof (char_sum_bounded (Z.to_nat p) chi (qleg_cyl_is_dirichlet p Hp Hp2)
                            (qleg_all_odd_prime_char_sum_zero p Hp Hp2) N) as Hb.
    rewrite INR_IZR_INZ, Z2Nat.id in Hb by lia; exact Hb. }
  assert (Hstep_diff : forall n, (1 <= n)%nat ->
    c_abs (c_sub (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))
                 (c_sub (nat_cpow_neg n (sg, 0)) (nat_cpow_neg (S n) (sg, 0)))) <=
    18 * Rabs t * radial_decay (3 / 2) (n - 1)%nat).
  { intros n Hn.
    set (a := INR n). set (b := INR (S n)).
    assert (Ha1 : 1 <= a) by (unfold a; replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    assert (Hab : a < b) by (unfold a, b; apply lt_INR; lia).
    assert (Hlen : b - a = 1) by (unfold a, b; rewrite S_INR; ring).
    set (h_re := fun u => fst (r_cpow u (- sg, - t)) - fst (r_cpow u (- sg, - 0))).
    set (h_im := fun u => snd (r_cpow u (- sg, - t)) - snd (r_cpow u (- sg, - 0))).
    assert (Heq_re : fst (c_sub (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))
                                (c_sub (nat_cpow_neg n (sg, 0)) (nat_cpow_neg (S n) (sg, 0)))) =
                     h_re a - h_re b).
    { rewrite <- !r_cpow_nat_neg by lia. unfold h_re, a, b, c_sub; cbn [fst snd]; ring. }
    assert (Heq_im : snd (c_sub (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))
                                (c_sub (nat_cpow_neg n (sg, 0)) (nat_cpow_neg (S n) (sg, 0)))) =
                     h_im a - h_im b).
    { rewrite <- !r_cpow_nat_neg by lia. unfold h_im, a, b, c_sub; cbn [fst snd]; ring. }
    assert (H9rad : forall c, a <= c <= b ->
      (2 * ln c + 1) * (exp (- sg * ln c) / c) <= 9 * radial_decay (3 / 2) (n - 1)%nat).
    { intros c [Hc1 Hc2].
      assert (Hc0 : 0 < c) by lra.
      assert (Hln_a : 0 <= ln a) by (rewrite <- ln_1; apply ln_le_compat; lra).
      assert (Hln_c : 0 <= ln c) by (rewrite <- ln_1; apply ln_le_compat; lra).
      assert (Hln_ac : ln a <= ln c) by (apply ln_le_compat; lra).
      pose proof (ln_le_4_root4 c ltac:(lra)) as Hln4.
      assert (H1_e : 1 <= exp (ln c / 4))
        by (rewrite <- exp_0; destruct Hln_c; [left; apply exp_increasing; lra | rewrite <- H; replace (0 / 4) with 0 by field; right; reflexivity]).
      unfold radial_decay, Rdiv; replace (S (n - 1)) with n by lia; fold a.
      replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by exact Hc0; reflexivity).
      rewrite <- exp_plus; replace (- sg * ln c + - ln c) with (- (sg + 1) * ln c) by ring.
      assert (H74 : exp (- (sg + 1) * ln c) <= exp (- (7 / 4) * ln c)).
      { assert (Hle : - (sg + 1) * ln c <= - (7 / 4) * ln c) by nra.
        destruct Hle as [Hl | He]; [left; apply exp_increasing; exact Hl | rewrite He; right; reflexivity]. }
      apply Rle_trans with ((9 * exp (ln c / 4)) * exp (- (7 / 4) * ln c));
        [apply Rmult_le_compat; [lra | left; apply exp_pos | lra | exact H74] |].
      replace ((9 * exp (ln c / 4)) * exp (- (7 / 4) * ln c))
        with (9 * (exp (ln c / 4) * exp (- (7 / 4) * ln c))) by ring.
      rewrite <- exp_plus; replace (ln c / 4 + - (7 / 4) * ln c) with (- (3 / 2) * ln c) by field.
      assert (Hle : - (3 / 2) * ln c <= - (3 / 2) * ln a) by nra.
      destruct Hle as [Hl | He]; [pose proof (exp_increasing _ _ Hl); lra | rewrite He; lra]. }
    assert (Hre_le : Rabs (h_re a - h_re b) <= 9 * Rabs t * radial_decay (3 / 2) (n - 1)%nat).
    { set (dh := fun u =>
        (- sg * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg * ln u) / u -
        (- sg * cos (- 0 * ln u) + 0 * sin (- 0 * ln u)) * exp (- sg * ln u) / u).
      destruct (MVT_cor2 h_re dh a b Hab
                  (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                     (proj1 (r_cpow_neg_deriv sg t c ltac:(lra)))
                     (proj1 (r_cpow_neg_deriv sg 0 c ltac:(lra)))))
        as [c [Hdiff [Hc1 Hc2]]].
      rewrite Rabs_minus_sym, Hdiff, Hlen, Rmult_1_r.
      replace (dh c) with
        ((sg * (1 - cos (- t * ln c)) + t * sin (- t * ln c)) * (exp (- sg * ln c) / c))
        by (unfold dh; replace (- 0 * ln c) with 0 by ring; rewrite cos_0, sin_0; field; lra).
      rewrite Rabs_mult, Rabs_pos_eq with (x := exp (- sg * ln c) / c)
        by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
      assert (Hln_c : 0 <= ln c) by (rewrite <- ln_1; apply ln_le_compat; lra).
      assert (Htrig : Rabs (sg * (1 - cos (- t * ln c)) + t * sin (- t * ln c)) <= (2 * ln c + 1) * Rabs t).
      { eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, Rabs_pos_eq with (x := sg) by lra.
        pose proof (one_sub_cos_abs_le (- t * ln c)) as H1c.
        rewrite Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := ln c) in H1c by exact Hln_c.
        pose proof (SIN_bound (- t * ln c)); assert (Hs : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
        pose proof (Rabs_pos t); pose proof (Rabs_pos (1 - cos (- t * ln c)));
        pose proof (Rabs_pos (sin (- t * ln c))); nra. }
      pose proof (H9rad c ltac:(lra)) as H9c.
      pose proof (Rabs_pos (sg * (1 - cos (- t * ln c)) + t * sin (- t * ln c)));
      pose proof (Rabs_pos t);
      pose proof (Rdiv_lt_0_compat (exp (- sg * ln c)) c (exp_pos _) ltac:(lra)).
      apply Rle_trans with ((2 * ln c + 1) * Rabs t * (exp (- sg * ln c) / c));
        [apply Rmult_le_compat_r; [lra | exact Htrig] |].
      replace ((2 * ln c + 1) * Rabs t * (exp (- sg * ln c) / c))
        with (Rabs t * ((2 * ln c + 1) * (exp (- sg * ln c) / c))) by ring.
      replace (9 * Rabs t * radial_decay (3 / 2) (n - 1)%nat)
        with (Rabs t * (9 * radial_decay (3 / 2) (n - 1)%nat)) by ring.
      apply Rmult_le_compat_l; [lra | exact H9c]. }
    assert (Him_le : Rabs (h_im a - h_im b) <= 9 * Rabs t * radial_decay (3 / 2) (n - 1)%nat).
    { set (dh := fun u =>
        (- sg * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg * ln u) / u -
        (- sg * sin (- 0 * ln u) - 0 * cos (- 0 * ln u)) * exp (- sg * ln u) / u).
      destruct (MVT_cor2 h_im dh a b Hab
                  (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                     (proj2 (r_cpow_neg_deriv sg t c ltac:(lra)))
                     (proj2 (r_cpow_neg_deriv sg 0 c ltac:(lra)))))
        as [c [Hdiff [Hc1 Hc2]]].
      rewrite Rabs_minus_sym, Hdiff, Hlen, Rmult_1_r.
      replace (dh c) with
        ((- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) / c))
        by (unfold dh; replace (- 0 * ln c) with 0 by ring; rewrite cos_0, sin_0; field; lra).
      rewrite Rabs_mult, Rabs_pos_eq with (x := exp (- sg * ln c) / c)
        by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
      assert (Hln_c : 0 <= ln c) by (rewrite <- ln_1; apply ln_le_compat; lra).
      assert (Htrig : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) <= (2 * ln c + 1) * Rabs t).
      { replace (- sg * sin (- t * ln c) - t * cos (- t * ln c))
          with (- sg * sin (- t * ln c) + (- t) * cos (- t * ln c)) by ring.
        eapply Rle_trans; [apply Rabs_triang |].
        rewrite !Rabs_mult, !Rabs_Ropp, Rabs_pos_eq with (x := sg) by lra.
        pose proof (sin_abs_le (- t * ln c)) as H1s.
        rewrite Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := ln c) in H1s by exact Hln_c.
        pose proof (COS_bound (- t * ln c)); assert (Hc : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
        pose proof (Rabs_pos t); pose proof (Rabs_pos (sin (- t * ln c)));
        pose proof (Rabs_pos (cos (- t * ln c))); nra. }
      pose proof (H9rad c ltac:(lra)) as H9c.
      pose proof (Rabs_pos (- sg * sin (- t * ln c) - t * cos (- t * ln c)));
      pose proof (Rabs_pos t);
      pose proof (Rdiv_lt_0_compat (exp (- sg * ln c)) c (exp_pos _) ltac:(lra)).
      apply Rle_trans with ((2 * ln c + 1) * Rabs t * (exp (- sg * ln c) / c));
        [apply Rmult_le_compat_r; [lra | exact Htrig] |].
      replace ((2 * ln c + 1) * Rabs t * (exp (- sg * ln c) / c))
        with (Rabs t * ((2 * ln c + 1) * (exp (- sg * ln c) / c))) by ring.
      replace (9 * Rabs t * radial_decay (3 / 2) (n - 1)%nat)
        with (Rabs t * (9 * radial_decay (3 / 2) (n - 1)%nat)) by ring.
      apply Rmult_le_compat_l; [lra | exact H9c]. }
    pose proof (proj2 (proj2 (c_abs_components (c_sub (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))
                                                     (c_sub (nat_cpow_neg n (sg, 0)) (nat_cpow_neg (S n) (sg, 0))))))) as Hcomp.
    rewrite Heq_re, Heq_im in Hcomp.
    assert (H9sum : 9 * Rabs t * radial_decay (3 / 2) (n - 1)%nat +
                    9 * Rabs t * radial_decay (3 / 2) (n - 1)%nat =
                    18 * Rabs t * radial_decay (3 / 2) (n - 1)%nat) by ring.
    lra. }
  set (B := 18 * S32 * IZR p * Rabs t).
  destruct (Rle_lt_dec (c_abs (c_sub L_sgt L_sg0)) B) as [Hle | Hgt]; [exact Hle | exfalso].
  set (eps := (c_abs (c_sub L_sgt L_sg0) - B) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  assert (Hlim_diff : c_lim (fun N => c_sub (dirichlet_L_partial chi (sg, t) N)
                                             (dirichlet_L_partial chi (sg, 0) N))
                            (c_sub L_sgt L_sg0))
    by (apply c_lim_sub; assumption).
  pose proof (c_lim_abs _ _ Hlim_diff) as Ha_diff.
  destruct (Ha_diff (eps / 2) ltac:(lra)) as [N1 HN1].
  assert (HpR_pos : 0 < IZR p) by (apply IZR_lt; lia).
  destruct (exp_neg_sg_cv_0 sg ltac:(lra) (eps / (4 * IZR p)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2].
  set (N := Nat.max N1 N2).
  specialize (HN1 (S N) ltac:(unfold N; lia)).
  specialize (HN2 N ltac:(unfold N; lia)).
  unfold R_dist in HN1, HN2; rewrite Rminus_0_r, Rabs_pos_eq in HN2 by (left; apply exp_pos).
  assert (Habel_diff :
    c_sub (dirichlet_L_partial chi (sg, t) (S N)) (dirichlet_L_partial chi (sg, 0) (S N)) =
    c_add (c_mul (char_sum chi (S N)) (c_sub (nat_cpow_neg (S N) (sg, t)) (nat_cpow_neg (S N) (sg, 0))))
          (c_sum_from1 (fun n => c_mul (char_sum chi n)
                                       (c_sub (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))
                                              (c_sub (nat_cpow_neg n (sg, 0)) (nat_cpow_neg (S n) (sg, 0))))) N)).
  { rewrite !abel_summation_dirichlet.
    unfold c_sum_from1.
    set (St := c_sum (fun k => c_mul (char_sum chi (S k)) (c_sub (nat_cpow_neg (S k) (sg, t)) (nat_cpow_neg (S (S k)) (sg, t)))) N).
    set (S0 := c_sum (fun k => c_mul (char_sum chi (S k)) (c_sub (nat_cpow_neg (S k) (sg, 0)) (nat_cpow_neg (S (S k)) (sg, 0)))) N).
    assert (Hs :
      c_sub St S0 =
      c_sum (fun k => c_mul (char_sum chi (S k))
                            (c_sub (c_sub (nat_cpow_neg (S k) (sg, t)) (nat_cpow_neg (S (S k)) (sg, t)))
                                   (c_sub (nat_cpow_neg (S k) (sg, 0)) (nat_cpow_neg (S (S k)) (sg, 0))))) N).
    { unfold St, S0. rewrite c_sum_sub.
      generalize N; intros K; induction K as [| k IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH; f_equal.
      destruct (char_sum chi (S k)), (nat_cpow_neg (S k) (sg, t)), (nat_cpow_neg (S (S k)) (sg, t)),
               (nat_cpow_neg (S k) (sg, 0)), (nat_cpow_neg (S (S k)) (sg, 0));
        unfold c_mul, c_sub; simpl; f_equal; ring. }
    rewrite <- Hs.
    destruct (char_sum chi (S N)), (nat_cpow_neg (S N) (sg, t)), (nat_cpow_neg (S N) (sg, 0)), St, S0;
      unfold c_add, c_sub, c_mul; simpl; f_equal; ring. }
  assert (Hbd_term : c_abs (c_mul (char_sum chi (S N))
                                   (c_sub (nat_cpow_neg (S N) (sg, t)) (nat_cpow_neg (S N) (sg, 0)))) < eps / 2).
  { rewrite c_abs_mul.
    pose proof (Hchar_bd (S N)).
    assert (Hpow_diff : c_abs (c_sub (nat_cpow_neg (S N) (sg, t)) (nat_cpow_neg (S N) (sg, 0))) <=
                        2 * exp (- sg * ln (INR (S N)))).
    { eapply Rle_trans; [apply c_abs_sub_triang |].
      rewrite !nat_cpow_neg_abs; cbn [fst]; lra. }
    assert (Hmul_lt : 2 * IZR p * exp (- sg * ln (INR (S N))) < eps / 2).
    { apply (Rmult_lt_reg_l (/ (4 * IZR p))); [apply Rinv_0_lt_compat; lra |].
      replace (/ (4 * IZR p) * (2 * IZR p * exp (- sg * ln (INR (S N)))))
        with ((1 / 2) * exp (- sg * ln (INR (S N)))) by (field; lra).
      replace (/ (4 * IZR p) * (eps / 2)) with ((1 / 2) * (eps / (4 * IZR p))) by (field; lra).
      lra. }
    pose proof (c_abs_nonneg (char_sum chi (S N)));
    pose proof (c_abs_nonneg (c_sub (nat_cpow_neg (S N) (sg, t)) (nat_cpow_neg (S N) (sg, 0)))).
    nra. }
  assert (Hsum_term : c_abs (c_sum_from1 (fun n => c_mul (char_sum chi n)
                                                         (c_sub (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))
                                                                (c_sub (nat_cpow_neg n (sg, 0)) (nat_cpow_neg (S n) (sg, 0))))) N) <= B).
  { unfold c_sum_from1. eapply Rle_trans; [apply c_sum_triangle |].
    assert (Hs : Rsum_nat (fun k => c_abs (c_mul (char_sum chi (S k))
                                                 (c_sub (c_sub (nat_cpow_neg (S k) (sg, t)) (nat_cpow_neg (S (S k)) (sg, t)))
                                                        (c_sub (nat_cpow_neg (S k) (sg, 0)) (nat_cpow_neg (S (S k)) (sg, 0)))))) N <=
                 18 * IZR p * Rabs t * Rsum_nat (radial_decay (3 / 2)) N).
    { clear Habel_diff HN1 HN2 Hbd_term.
      generalize N; intros K; induction K as [| k IH]; cbn [Rsum_nat]; [lra |].
      rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [exact IH |].
      rewrite c_abs_mul.
      pose proof (Hchar_bd (S k)).
      pose proof (Hstep_diff (S k) ltac:(lia)) as Hd; replace (S k - 1)%nat with k in Hd by lia.
      pose proof (c_abs_nonneg (char_sum chi (S k)));
      pose proof (c_abs_nonneg (c_sub (c_sub (nat_cpow_neg (S k) (sg, t)) (nat_cpow_neg (S (S k)) (sg, t)))
                                      (c_sub (nat_cpow_neg (S k) (sg, 0)) (nat_cpow_neg (S (S k)) (sg, 0)))));
      nra. }
    eapply Rle_trans; [exact Hs |].
    pose proof (HS32 N).
    unfold B; replace (18 * S32 * IZR p * Rabs t) with (18 * IZR p * Rabs t * S32) by ring.
    apply Rmult_le_compat_l; [pose proof (Rabs_pos t); repeat apply Rmult_le_pos; lra | assumption]. }
  assert (Htot : c_abs (c_sub (dirichlet_L_partial chi (sg, t) (S N))
                              (dirichlet_L_partial chi (sg, 0) (S N))) < eps / 2 + B).
  { rewrite Habel_diff. eapply Rle_lt_trans; [apply c_abs_triang |]. lra. }
  apply Rabs_def2 in HN1. unfold eps in *. lra.
Qed.

Theorem qleg_dirichlet_unconditional_zero_free_collar_cf :
  forall p : Z, Z.prime p -> (2 < p)%Z ->
  exists B0_p B1_p : R,
    8 <= B0_p /\ 0 < B1_p /\
    forall t : R,
      let u := dirichlet_height_cf_u p t in
      let D_chi := B0_p + B1_p * pow (ln ((1 + u) / (1 - u))) 9 in
      let C_chi := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D_chi) 1 in
      let delta_chi := rm12 C_chi / rm22 C_chi in
      (0 < rm22 C_chi /\ rmat2_det C_chi = - 1) /\
      (0 < delta_chi /\ delta_chi <= 1 / 8 /\
       (/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs t + 3))) 9 <= delta_chi) /\
      (forall sg, 1 - delta_chi < sg <= 1 ->
         ~ (exists L, c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L /\ c_is_zero L)).
Proof.
  intros p Hp Hp2.
  destruct pseries_3_2_ub as [S32 [HS32_ge1 HS32_le]].
  destruct (qleg_L1_exists_pos p Hp Hp2) as [L10 [HL10 [HL10_pos HL10_im]]].
  assert (HL10_abs : c_abs L10 = fst L10).
  { destruct L10 as [lr li]; cbn [fst snd] in *. subst li.
    unfold c_abs, c_norm2; cbn [fst snd]. rewrite Rmult_0_r, Rplus_0_r, sqrt_square by lra; reflexivity. }
  assert (HpR : 3 <= IZR p) by (apply IZR_le; lia).
  pose proof (ln_pt_gt_1 p 0 Hp2) as Hln3p.
  rewrite Rabs_R0, Rplus_0_l in Hln3p.
  set (A_p := 18 * S32 * IZR p + 72 * pow (ln (IZR p * 3)) 2 + 1).
  assert (HA_p : 1 <= A_p).
  { unfold A_p. pose proof (pow_le (ln (IZR p * 3)) 2 ltac:(lra)). nra. }
  set (r_p := Rmin (1 / (8 * ln (IZR p * 3) + 8)) (fst L10 / (2 * A_p))).
  assert (Hr_p_pos : 0 < r_p).
  { unfold r_p. apply Rmin_pos; apply Rdiv_lt_0_compat; lra. }
  assert (Hr_p_18 : r_p <= 1 / 8).
  { unfold r_p. eapply Rle_trans; [apply Rmin_l |].
    apply (Rmult_le_reg_r (8 * ln (IZR p * 3) + 8)); [lra |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
  assert (Hr_p_4ln : r_p <= / (4 * ln (IZR p * 3))).
  { unfold r_p. eapply Rle_trans; [apply Rmin_l |].
    replace (1 / (8 * ln (IZR p * 3) + 8)) with (/ (8 * ln (IZR p * 3) + 8)) by (unfold Rdiv; ring).
    apply Rinv_le_contravar; lra. }
  assert (Hr_p_Ap : r_p <= fst L10 / (2 * A_p)) by (unfold r_p; apply Rmin_r).
  assert (Hsmall_box : forall sg t,
    1 - r_p < sg <= 1 -> Rabs t <= r_p ->
    ~ (exists L, c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L /\ c_is_zero L)).
  { intros sg t [Hsg_lo Hsg_hi] Htr [L [HL HL0]].
    unfold c_is_zero in HL0; subst L.
    destruct (qleg_all_odd_prime_L_converges_re_pos p (sg, 0) Hp Hp2 ltac:(cbn [fst]; lra)) as [L_sg0 HL_sg0].
    assert (Hsg_min0 : qleg_sg_min p 0 <= sg).
    { unfold qleg_sg_min; rewrite Rabs_R0, Rplus_0_l.
      apply Rmax_lub; lra. }
    pose proof (qleg_L_vert_lipschitz p S32 sg t c_zero L_sg0 Hp Hp2 HS32_le ltac:(lra) ltac:(lra)
                  HL HL_sg0) as Hvert.
    pose proof (qleg_L_polylog_horiz_lipschitz p 0 sg 1 L_sg0 L10 Hp Hp2 Hsg_min0 Hsg_hi ltac:(lra)
                  HL_sg0 HL10) as Hhor.
    rewrite Rabs_R0, Rplus_0_l in Hhor.
    assert (Hdiff_10 : c_abs (c_sub L10 c_zero) = fst L10).
    { replace (c_sub L10 c_zero) with L10
        by (destruct L10; unfold c_sub, c_zero; simpl; f_equal; ring).
      exact HL10_abs. }
    assert (Htri : c_abs (c_sub L10 c_zero) <=
                   c_abs (c_sub L10 L_sg0) + c_abs (c_sub L_sg0 c_zero)).
    { replace (c_sub L10 c_zero) with (c_add (c_sub L10 L_sg0) (c_sub L_sg0 c_zero))
        by (destruct L10, L_sg0; unfold c_add, c_sub, c_zero; simpl; f_equal; ring).
      apply c_abs_triang. }
    assert (Hsym : c_abs (c_sub L_sg0 c_zero) = c_abs (c_sub c_zero L_sg0))
      by (destruct L_sg0; unfold c_abs, c_norm2, c_sub, c_zero; simpl; f_equal; ring).
    rewrite Hdiff_10, Hsym in Htri.
    assert (Hlt_L10 : (18 * S32 * IZR p) * Rabs t + 72 * pow (ln (IZR p * 3)) 2 * (1 - sg) < fst L10).
    { pose proof (pow_le (ln (IZR p * 3)) 2 ltac:(lra)).
      assert (H1_b : (18 * S32 * IZR p) * Rabs t <= (18 * S32 * IZR p) * r_p)
        by (apply Rmult_le_compat_l; [repeat apply Rmult_le_pos; lra | exact Htr]).
      assert (H2_b : 72 * pow (ln (IZR p * 3)) 2 * (1 - sg) <= 72 * pow (ln (IZR p * 3)) 2 * r_p)
        by (apply Rmult_le_compat_l; [nra | lra]).
      assert (Hsum_Ap : (18 * S32 * IZR p) * r_p + 72 * pow (ln (IZR p * 3)) 2 * r_p = (A_p - 1) * r_p)
        by (unfold A_p; ring).
      assert (H3_b : (A_p - 1) * r_p < A_p * r_p) by nra.
      assert (H4_b : A_p * r_p <= A_p * (fst L10 / (2 * A_p))) by nra.
      replace (A_p * (fst L10 / (2 * A_p))) with (fst L10 / 2) in H4_b by (field; lra).
      lra. }
    lra. }
  destruct (zeta_em_polylog_growth 1 ltac:(lra)) as [C_grow [HCg_pos Hgrow]].
  set (C_z2_p := Rmax (2 * C_grow) (/ (2 * r_p) + 12)).
  assert (HCz2_pos : 0 < C_z2_p).
  { unfold C_z2_p. eapply Rlt_le_trans; [| apply Rmax_l]; lra. }
  assert (Hzeta2_bd : forall t sg' Z2,
    r_p < Rabs t -> 1 < sg' -> sg' <= 2 ->
    c_lim (zeta_partial (sg', 2 * t)) Z2 ->
    c_abs Z2 <= C_z2_p * ln (IZR p * (Rabs t + 3))).
  { intros t sg' Z2 Htrp Hsg'1 Hsg'2 HZ2.
    pose proof (ln_pt_gt_1 p t Hp2) as HLpt.
    destruct (Rle_lt_dec (Rabs (2 * t)) 1) as [H2t_le | H2t_gt].
    - assert (H2t_nz : 2 * t <> 0).
      { intros H0. assert (t = 0) by lra; subst; rewrite Rabs_R0 in Htrp; lra. }
      pose proof (zeta_off_real_bound sg' (2 * t) Z2 (conj Hsg'1 Hsg'2) H2t_nz HZ2) as Hoff.
      assert (Hinv : / Rabs (2 * t) <= / (2 * r_p)).
      { apply Rinv_le_contravar; [lra | rewrite Rabs_mult, Rabs_pos_eq with (x := 2) by lra; lra]. }
      assert (Hle1 : c_abs Z2 <= / (2 * r_p) + 12) by lra.
      assert (Hle2 : / (2 * r_p) + 12 <= C_z2_p) by (unfold C_z2_p; apply Rmax_r).
      nra.
    - pose proof (zeta_em_agrees_re_gt_1 sg' (2 * t) Z2 Hsg'1 HZ2) as HZm2.
      assert (H2t_sg_min : polylog_sg_min (2 * t) <= sg').
      { unfold polylog_sg_min. apply Rmax_lub; [lra |].
        pose proof (ln_abs_add_3_gt_1 (2 * t)) as Hln2t.
        assert (Hinv : 0 < / (4 * ln (Rabs (2 * t) + 3))) by (apply Rinv_0_lt_compat; lra).
        lra. }
      pose proof (Hgrow (2 * t) sg' Z2 H2t_gt H2t_sg_min Hsg'2 HZm2) as Hg.
      pose proof (ln_double_add_3_le t) as Hdbl.
      assert (Hln_inc : ln (Rabs t + 3) <= ln (IZR p * (Rabs t + 3))).
      { apply ln_le_compat; [pose proof (Rabs_pos t); lra | pose proof (Rabs_pos t); nra]. }
      assert (Hcg : 2 * C_grow <= C_z2_p) by (unfold C_z2_p; apply Rmax_l).
      pose proof (Rabs_pos t); nra. }
  set (K_p := 16 * pow (72 * (5 / 4)) 4 * C_z2_p).
  assert (HKp_pos : 0 < K_p) by (unfold K_p; assert (0 < pow (72 * (5 / 4)) 4) by (apply pow_lt; lra); nra).
  set (B0_p := Rmax 8 (/ r_p + 1)).
  set (B1_p := Rmax 4 (4 * K_p)).
  exists B0_p, B1_p.
  assert (HB0_8 : 8 <= B0_p) by (unfold B0_p; apply Rmax_l).
  assert (HB0_rp : / r_p + 1 <= B0_p) by (unfold B0_p; apply Rmax_r).
  assert (HB1_4 : 4 <= B1_p) by (unfold B1_p; apply Rmax_l).
  assert (HB1_4K : 4 * K_p <= B1_p) by (unfold B1_p; apply Rmax_r).
  split; [exact HB0_8 | split; [lra |]].
  intros t u D_chi C_chi delta_chi.
  pose proof (ln_pt_gt_1 p t Hp2) as HL1.
  set (L := ln (IZR p * (Rabs t + 3))) in *.
  assert (Hpow_ge1 : forall k : nat, 1 <= pow L k).
  { induction k as [| k IH]; cbn [pow]; [lra | nra]. }
  pose proof (Hpow_ge1 9%nat) as HL9_ge1.
  pose proof (Hpow_ge1 8%nat) as HL8_ge1.
  destruct (dirichlet_height_cf_u_spec p t Hp2) as [_ [_ Hu_eq]].
  fold u in Hu_eq.
  assert (HD_eq : D_chi = B0_p + B1_p * pow L 9)
    by (unfold D_chi; rewrite Hu_eq; reflexivity).
  assert (HD_gt8 : 8 < D_chi) by (rewrite HD_eq; nra).
  assert (Hrm12 : rm12 C_chi = 1).
  { unfold C_chi, ew_chain, rmat2_mul, ew_step_mat, zfr_collar_cf_a, zfr_collar_cf_b;
      cbn [rm11 rm12 rm21 rm22]; ring. }
  assert (Hrm22 : rm22 C_chi = D_chi).
  { unfold C_chi, ew_chain, rmat2_mul, ew_step_mat, zfr_collar_cf_a, zfr_collar_cf_b;
      cbn [rm11 rm12 rm21 rm22]; ring. }
  assert (Hdet : rmat2_det C_chi = - 1).
  { unfold rmat2_det, C_chi, ew_chain, rmat2_mul, ew_step_mat, zfr_collar_cf_a, zfr_collar_cf_b;
      cbn [rm11 rm12 rm21 rm22]; ring. }
  assert (Hdel_eq : delta_chi = / (B0_p + B1_p * pow L 9)).
  { unfold delta_chi; rewrite Hrm12, Hrm22, HD_eq; field; lra. }
  assert (Hd_pos : 0 < delta_chi) by (rewrite Hdel_eq; apply Rinv_0_lt_compat; lra).
  assert (Hd_18 : delta_chi <= 1 / 8).
  { rewrite Hdel_eq; replace (1 / 8) with (/ 8) by field; apply Rinv_le_contravar; lra. }
  split; [split; [rewrite Hrm22; lra | exact Hdet] |].
  split.
  - split; [exact Hd_pos | split; [exact Hd_18 |]].
    rewrite Hdel_eq.
    replace (/ (B0_p + B1_p) / pow L 9) with (/ ((B0_p + B1_p) * pow L 9))
      by (field; split; lra).
    apply Rinv_le_contravar; nra.
  - destruct (Rle_lt_dec (Rabs t) r_p) as [Hsmall | Hlarge].
    + intros sg [Hsg_lo Hsg_hi].
      assert (Hd_lt_rp : delta_chi < r_p).
      { rewrite Hdel_eq. apply Rlt_le_trans with (/ (/ r_p + 1)).
        - apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [pose proof (Rinv_0_lt_compat r_p Hr_p_pos); lra | lra] |].
          assert (0 < B1_p * pow L 9) by nra; lra.
        - assert (Hinv_pos : 0 < / r_p + 1) by (pose proof (Rinv_0_lt_compat r_p Hr_p_pos); lra).
          apply (Rmult_le_reg_l (/ r_p + 1)); [exact Hinv_pos |].
          rewrite Rinv_r by lra.
          replace ((/ r_p + 1) * r_p) with (1 + r_p) by (field; lra); lra. }
      apply Hsmall_box; lra.
    + assert (HL_le_L9 : L <= pow L 9) by (change (pow L 9) with (L * pow L 8); nra).
      assert (Hd_lt_4L : delta_chi < / (4 * L)).
      { rewrite Hdel_eq; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; lra |].
        assert (4 * L <= B1_p * pow L 9) by nra; lra. }
      set (K_pt := K_p * pow L 9).
      assert (HKpt_pos : 0 < K_pt) by (unfold K_pt; nra).
      assert (HL_contradict : forall sg d,
        qleg_sg_min p t <= sg -> sg <= 1 ->
        0 < d -> 1 + d <= 2 ->
        1 + d - sg <= (5 / 4) * d ->
        K_pt * d < 1 ->
        (exists L0, c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L0 /\ c_is_zero L0) -> False).
      { intros sg d Hsg_min Hsg1 Hd0 Hd1 Hgap HKd [L0 [HL0 H0]].
        unfold c_is_zero in H0; subst L0.
        set (sg' := 1 + d).
        assert (Hsg' : 1 < sg' <= 2) by (unfold sg'; lra).
        destruct (zeta_converges_re_gt_1 (sg', 0) ltac:(cbn [fst]; lra)) as [Z0 HZ0].
        destruct (qleg_L_converges_re_gt_1 p (sg', t) Hp Hp2 ltac:(cbn [fst]; lra)) as [L1 HL1_lim].
        destruct (zeta_converges_re_gt_1 (sg', 2 * t) ltac:(cbn [fst]; lra)) as [Z2 HZ2].
        pose proof (qleg_twisted_341_ge_half p sg' t Z0 L1 Z2 Hp Hp2 (proj1 Hsg') HZ0 HL1_lim HZ2) as H341.
        pose proof (zeta_real_pole_bound sg' Z0 Hsg' HZ0) as HB0.
        pose proof (qleg_L_polylog_horiz_lipschitz p t sg sg' c_zero L1 Hp Hp2 Hsg_min
                      ltac:(unfold sg'; lra) (proj2 Hsg') HL0 HL1_lim) as HB1_raw.
        replace (c_sub L1 c_zero) with L1 in HB1_raw
          by (destruct L1; unfold c_sub, c_zero; simpl; f_equal; ring).
        fold L in HB1_raw.
        assert (HB1 : c_abs L1 <= (72 * (5 / 4) * pow L 2) * d).
        { eapply Rle_trans; [exact HB1_raw |].
          replace ((72 * (5 / 4) * pow L 2) * d) with (72 * pow L 2 * ((5 / 4) * d)) by ring.
          apply Rmult_le_compat_l; [assert (0 <= pow L 2) by (apply pow_le; lra); nra |].
          unfold sg' in Hgap; exact Hgap. }
        pose proof (Hzeta2_bd t sg' Z2 Hlarge (proj1 Hsg') (proj2 Hsg') HZ2) as HB2.
        fold L in HB2.
        replace (sg' - 1) with d in HB0 by (unfold sg'; ring).
        assert (Hpow0 : pow (c_abs Z0) 3 <= 8 / pow d 3).
        { assert (Hle3 : pow (c_abs Z0) 3 <= pow (2 / d) 3).
          { simpl. pose proof (c_abs_nonneg Z0).
            assert (0 < 2 / d) by (apply Rdiv_lt_0_compat; lra).
            assert (c_abs Z0 * c_abs Z0 <= (2 / d) * (2 / d)) by nra. nra. }
          replace (pow (2 / d) 3) with (8 / pow d 3) in Hle3 by (simpl; field; lra); exact Hle3. }
        assert (Hpow1 : pow (c_abs L1) 4 <= pow (72 * (5 / 4)) 4 * pow L 8 * pow d 4).
        { assert (Hle4 : pow (c_abs L1) 4 <= pow ((72 * (5 / 4) * pow L 2) * d) 4).
          { simpl. pose proof (c_abs_nonneg L1).
            assert (0 <= pow L 2) by (apply pow_le; lra).
            assert (0 <= (72 * (5 / 4) * pow L 2) * d) by nra.
            assert (c_abs L1 * c_abs L1 <= ((72 * (5 / 4) * pow L 2) * d) * ((72 * (5 / 4) * pow L 2) * d)) by nra.
            nra. }
          replace (pow ((72 * (5 / 4) * pow L 2) * d) 4)
            with (pow (72 * (5 / 4)) 4 * pow L 8 * pow d 4) in Hle4 by (simpl; ring); exact Hle4. }
        assert (Hupper : 2 * pow (c_abs Z0) 3 * pow (c_abs L1) 4 * c_abs Z2 <= K_pt * d).
        { assert (Hnn0 : 0 <= pow (c_abs Z0) 3) by (apply pow_le, c_abs_nonneg).
          assert (Hnn1 : 0 <= pow (c_abs L1) 4) by (apply pow_le, c_abs_nonneg).
          assert (Hnn2 : 0 <= c_abs Z2) by apply c_abs_nonneg.
          assert (Hp01 : pow (c_abs Z0) 3 * pow (c_abs L1) 4 <=
                         (8 / pow d 3) * (pow (72 * (5 / 4)) 4 * pow L 8 * pow d 4))
            by (apply Rmult_le_compat; assumption).
          replace ((8 / pow d 3) * (pow (72 * (5 / 4)) 4 * pow L 8 * pow d 4))
            with (8 * pow (72 * (5 / 4)) 4 * pow L 8 * d) in Hp01 by (simpl; field; lra).
          assert (Hnn_p01 : 0 <= 8 * pow (72 * (5 / 4)) 4 * pow L 8 * d)
            by (assert (0 <= pow (72 * (5 / 4)) 4) by (apply pow_le; lra); nra).
          apply Rle_trans with (2 * ((8 * pow (72 * (5 / 4)) 4 * pow L 8 * d) * (C_z2_p * L))).
          - replace (2 * pow (c_abs Z0) 3 * pow (c_abs L1) 4 * c_abs Z2)
              with (2 * ((pow (c_abs Z0) 3 * pow (c_abs L1) 4) * c_abs Z2)) by ring.
            apply Rmult_le_compat_l;
              [lra | apply Rmult_le_compat; [apply Rmult_le_pos; assumption | exact Hnn2 | exact Hp01 | exact HB2]].
          - replace (2 * ((8 * pow (72 * (5 / 4)) 4 * pow L 8 * d) * (C_z2_p * L)))
              with ((16 * pow (72 * (5 / 4)) 4 * C_z2_p) * (L * pow L 8) * d) by field.
            change (L * pow L 8) with (pow L 9).
            unfold K_pt, K_p; lra. }
        lra. }
      intros sg [Hsg_lo Hsg_hi] Hex.
      assert (Hsg_min : qleg_sg_min p t <= sg)
        by (unfold qleg_sg_min; fold L; apply Rmax_lub; lra).
      destruct Hsg_hi as [Hlt | Heq].
      * set (d := 4 * (1 - sg)).
        assert (HKd : K_pt * d < 1).
        { unfold d, K_pt.
          apply Rlt_le_trans with (K_p * pow L 9 * (4 * delta_chi)); [apply Rmult_lt_compat_l; [nra | lra] |].
          rewrite Hdel_eq.
          replace (K_p * pow L 9 * (4 * / (B0_p + B1_p * pow L 9)))
            with ((4 * K_p * pow L 9) / (B0_p + B1_p * pow L 9)) by (unfold Rdiv; ring).
          apply (Rmult_le_reg_r (B0_p + B1_p * pow L 9)); [lra |].
          unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
          assert (4 * K_p * pow L 9 <= B1_p * pow L 9)
            by (apply Rmult_le_compat_r; [apply pow_le; lra | lra]); lra. }
        exact (HL_contradict sg d Hsg_min ltac:(lra) ltac:(unfold d; lra)
                 ltac:(unfold d; lra) ltac:(unfold d; lra) HKd Hex).
      * subst sg.
        set (d := Rmin (1 / 4) (/ (2 * K_pt + 1))).
        assert (Hd0 : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]).
        assert (Hd14 : d <= 1 / 4) by (unfold d; apply Rmin_l).
        assert (HdK2 : d <= / (2 * K_pt + 1)) by (unfold d; apply Rmin_r).
        assert (HKd : K_pt * d < 1).
        { apply Rle_lt_trans with (K_pt * / (2 * K_pt + 1)); [nra |].
          apply (Rmult_lt_reg_r (2 * K_pt + 1)); [lra |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
        exact (HL_contradict 1 d Hsg_min ltac:(lra) Hd0 ltac:(lra) ltac:(lra) HKd Hex).
Qed.


Corollary qleg_dirichlet_collar_height_cf_converges :
  forall p : Z, Z.prime p -> (2 < p)%Z ->
  (exists B0_p B1_p : R,
    8 <= B0_p /\ 0 < B1_p /\
    forall t : R,
      let u := dirichlet_height_cf_u p t in
      let D_chi := B0_p + B1_p * pow (ln ((1 + u) / (1 - u))) 9 in
      let C_chi := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D_chi) 1 in
      let delta_chi := rm12 C_chi / rm22 C_chi in
      (0 < rm22 C_chi /\ rmat2_det C_chi = - 1) /\
      (0 < delta_chi /\ delta_chi <= 1 / 8 /\
       (/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs t + 3))) 9 <= delta_chi) /\
      (forall sg, 1 - delta_chi < sg <= 1 ->
         ~ (exists L, c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L /\ c_is_zero L))) /\
  (forall t : R, exists L : R,
    0 <= L /\
    Un_cv (fun k => gcf_p (ram_ln_a (dirichlet_height_cf_u p t)) ram_ln_b k /
                    gcf_q (ram_ln_a (dirichlet_height_cf_u p t)) ram_ln_b k) L).
Proof.
  intros p Hp Hp2. split.
  - exact (qleg_dirichlet_unconditional_zero_free_collar_cf p Hp Hp2).
  - intro t. exact (dirichlet_height_cf_ram_ln_converges p t Hp2).
Qed.
