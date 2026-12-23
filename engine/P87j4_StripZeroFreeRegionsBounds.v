(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j4_StripZeroFreeRegionsBounds.v — Euler–Maclaurin Term Bounds
    for `zeta_em_term` and Horizontal Differences in the Critical Strip.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral
                        P87j2_BoundaryEtaNonVanishing P87j3_EulerMaclaurinCont
                        P87j4_StripZeroFreeRegionsCore.

Open Scope R_scope.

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
