(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j1_BoundaryPoleBounds.v — Real-Axis Pole & Off-Real Bounds for Zeta
    (Sections 1–2 of P87j_BoundaryNonVanishing).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. REAL-AXIS POLE BOUND: `|zeta(sg, 0)| <= 2 / (sg - 1)` FOR `1 < sg <= 2` *)
(** ========================================================================= *)

Lemma zeta_real_pole_bound : forall sg Z0,
  1 < sg <= 2 ->
  c_lim (zeta_partial (sg, 0)) Z0 ->
  c_abs Z0 <= 2 / (sg - 1).
Proof.
  intros sg [zr zi] [Hsg1 Hsg2] [Hzr Hzi]. cbn [fst snd] in Hzr, Hzi.
  assert (Hre_step : forall k, (1 <= k)%nat ->
    exp (- sg * ln (INR (S k))) <=
    (exp ((1 - sg) * ln (INR k)) - exp ((1 - sg) * ln (INR (S k)))) / (sg - 1)).
  { intros k Hk.
    assert (Hk0 : 0 < INR k) by (apply lt_0_INR; lia).
    assert (Hklt : INR k < INR (S k)) by (apply lt_INR; lia).
    set (F := fun x => - exp ((1 - sg) * ln x) / (sg - 1)).
    set (dF := fun x => exp (- sg * ln x)).
    assert (Hderiv : forall x, INR k <= x <= INR (S k) -> derivable_pt_lim F x (dF x)).
    { intros x [Hx1 Hx2]. assert (Hx0 : 0 < x) by lra.
      assert (Hln : derivable_pt_lim (fun u => (1 - sg) * ln u) x ((1 - sg) * / x)).
      { apply derivable_pt_lim_scal; apply derivable_pt_lim_ln; exact Hx0. }
      assert (Hexp : derivable_pt_lim (fun u => exp ((1 - sg) * ln u)) x
                       (exp ((1 - sg) * ln x) * ((1 - sg) * / x))).
      { apply (derivable_pt_lim_comp (fun u => (1 - sg) * ln u) exp x);
          [exact Hln | apply derivable_pt_lim_exp]. }
      unfold F, dF.
      replace (exp (- sg * ln x)) with
        ((- / (sg - 1)) * (exp ((1 - sg) * ln x) * ((1 - sg) * / x))).
      - unfold Rdiv.
        assert (Hscal : derivable_pt_lim (fun u => (- / (sg - 1)) * exp ((1 - sg) * ln u)) x
                          ((- / (sg - 1)) * (exp ((1 - sg) * ln x) * ((1 - sg) * / x))))
          by (apply derivable_pt_lim_scal; exact Hexp).
        intros eps Heps. destruct (Hscal eps Heps) as [del Hdel].
        exists del. intros h Hh0 Hh1.
        replace (- exp ((1 - sg) * ln (x + h)) * / (sg - 1) - - exp ((1 - sg) * ln x) * / (sg - 1))
          with ((- / (sg - 1)) * exp ((1 - sg) * ln (x + h)) - (- / (sg - 1)) * exp ((1 - sg) * ln x)) by ring.
        apply Hdel; assumption.
      - replace (- sg * ln x) with ((1 - sg) * ln x + (- ln x)) by ring.
        rewrite exp_plus, exp_Ropp, exp_ln by exact Hx0.
        field; split; lra. }
    destruct (MVT_cor2 F dF (INR k) (INR (S k)) Hklt Hderiv) as [c [Hdiff [Hc1 Hc2]]].
    rewrite S_INR in Hdiff.
    replace (INR k + 1 - INR k) with 1 in Hdiff by ring.
    rewrite Rmult_1_r in Hdiff.
    unfold F, dF in Hdiff. rewrite <- S_INR in Hdiff.
    assert (Hmono : exp (- sg * ln (INR (S k))) <= exp (- sg * ln c)).
    { assert (Hln_le : ln c < ln (INR (S k))) by (apply ln_increasing; lra).
      left; apply exp_increasing; nra. }
    lra. }
  assert (Hpart : forall N, (1 <= N)%nat ->
    fst (zeta_partial (sg, 0) N) <= 2 / (sg - 1) /\ snd (zeta_partial (sg, 0) N) = 0).
  { intros N HN.
    assert (Hre_sum : forall M, (1 <= M)%nat ->
      fst (zeta_partial (sg, 0) M) <= 1 + (1 - exp ((1 - sg) * ln (INR M))) / (sg - 1)).
    { induction M as [| m IH]; [lia |].
      destruct m as [| m'].
      - intros _. unfold zeta_partial, c_sum_from1; cbn [c_sum fst].
        rewrite nat_cpow_neg_one; unfold c_add, c_zero, c_one; cbn [fst].
        change (INR 1) with 1. rewrite ln_1, Rmult_0_r, exp_0.
        replace (1 - 1) with 0 by ring. unfold Rdiv; lra.
      - intros _. specialize (IH ltac:(lia)).
        unfold zeta_partial, c_sum_from1 in *.
        change (c_sum (fun k => nat_cpow_neg (S k) (sg, 0)) (S (S m')))
          with (c_add (c_sum (fun k => nat_cpow_neg (S k) (sg, 0)) (S m'))
                      (nat_cpow_neg (S (S m')) (sg, 0))).
        unfold c_add; cbn [fst].
        assert (Hterm : fst (nat_cpow_neg (S (S m')) (sg, 0)) = exp (- sg * ln (INR (S (S m'))))).
        { unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
          destruct (ccx_0_1_eval (- sg * ln (INR (S (S m')))) (- 0 * ln (INR (S (S m'))))) as [Hr _].
          rewrite Hr. replace (- 0 * ln (INR (S (S m')))) with 0 by ring.
          rewrite cos_0; ring. }
        rewrite Hterm.
        pose proof (Hre_step (S m') ltac:(lia)) as Hst.
        replace (1 + (1 - exp ((1 - sg) * ln (INR (S (S m'))))) / (sg - 1))
          with (1 + (1 - exp ((1 - sg) * ln (INR (S m')))) / (sg - 1) +
                (exp ((1 - sg) * ln (INR (S m'))) - exp ((1 - sg) * ln (INR (S (S m'))))) / (sg - 1))
          by (field; lra).
        lra. }
    assert (Him_zero : forall M, snd (zeta_partial (sg, 0) M) = 0).
    { induction M as [| m IH]; unfold zeta_partial, c_sum_from1 in *; cbn [c_sum].
      - unfold c_zero; reflexivity.
      - unfold c_add; cbn [snd]. rewrite IH.
        unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
        destruct (ccx_0_1_eval (- sg * ln (INR (S m))) (- 0 * ln (INR (S m)))) as [_ Hi].
        rewrite Hi. replace (- 0 * ln (INR (S m))) with 0 by ring.
        rewrite sin_0; ring. }
    split; [| apply Him_zero].
    pose proof (Hre_sum N HN) as Hle.
    pose proof (exp_pos ((1 - sg) * ln (INR N))) as Hep.
    assert (H1 : (1 - exp ((1 - sg) * ln (INR N))) / (sg - 1) <= 1 / (sg - 1)).
    { unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | lra]. }
    assert (H2 : 1 <= 1 / (sg - 1)).
    { apply (Rmult_le_reg_r (sg - 1)); [lra |].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
    lra. }
  assert (Hzi0 : zi = 0).
  { apply (UL_sequence (fun n => snd (zeta_partial (sg, 0) n)) zi 0); [exact Hzi |].
    intros eps Heps. exists 1%nat. intros n Hn. unfold R_dist.
    rewrite (proj2 (Hpart n Hn)), Rminus_0_r, Rabs_R0; exact Heps. }
  assert (Hzr_nonneg : 0 <= zr).
  { assert (Hnn : forall n, 0 <= fst (zeta_partial (sg, 0) n)).
    { induction n as [| k IH]; unfold zeta_partial, c_sum_from1 in *; cbn [c_sum].
      - unfold c_zero; cbn [fst]; lra.
      - unfold c_add; cbn [fst].
        assert (Ht : 0 <= fst (nat_cpow_neg (S k) (sg, 0))).
        { unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
          destruct (ccx_0_1_eval (- sg * ln (INR (S k))) (- 0 * ln (INR (S k)))) as [Hr _].
          rewrite Hr. replace (- 0 * ln (INR (S k))) with 0 by ring.
          rewrite cos_0. pose proof (exp_pos (- sg * ln (INR (S k)))); lra. }
        lra. }
    destruct (Rle_lt_dec 0 zr) as [Hle | Hlt]; [exact Hle | exfalso].
    destruct (Hzr (- zr / 2) ltac:(lra)) as [N HN].
    specialize (HN N ltac:(lia)); specialize (Hnn N).
    unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra. }
  assert (Hzr_ub : zr <= 2 / (sg - 1)).
  { destruct (Rle_lt_dec zr (2 / (sg - 1))) as [Hle | Hlt]; [exact Hle | exfalso].
    destruct (Hzr ((zr - 2 / (sg - 1)) / 2) ltac:(lra)) as [N HN].
    specialize (HN (S N) ltac:(lia)).
    pose proof (proj1 (Hpart (S N) ltac:(lia))).
    unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra. }
  subst zi. unfold c_abs, c_norm2; cbn [fst snd].
  rewrite Rmult_0_r, Rplus_0_r, sqrt_square by exact Hzr_nonneg. exact Hzr_ub.
Qed.

(** ========================================================================= *)
(** 2. OFF-REAL BOUND: `|zeta(sg, t)| <= / |t| + 4*(2 + |t|)` FOR `1 < sg <= 2` *)
(** ========================================================================= *)

Lemma r_cpow_neg_deriv_bound : forall sg t x,
  1 <= sg <= 2 -> 0 < x ->
  derivable_pt_lim (fun u => fst (r_cpow u (- sg, - t))) x
    ((- sg * cos (- t * ln x) + t * sin (- t * ln x)) * exp (- sg * ln x) / x) /\
  derivable_pt_lim (fun u => snd (r_cpow u (- sg, - t))) x
    ((- sg * sin (- t * ln x) - t * cos (- t * ln x)) * exp (- sg * ln x) / x).
Proof.
  intros sg t x [Hsg1 Hsg2] Hx.
  assert (Hre_eq : forall u, fst (r_cpow u (- sg, - t)) = exp (- sg * ln u) * cos (- t * ln u)).
  { intros u. rewrite r_cpow_cartesian; reflexivity. }
  assert (Him_eq : forall u, snd (r_cpow u (- sg, - t)) = exp (- sg * ln u) * sin (- t * ln u)).
  { intros u. rewrite r_cpow_cartesian; reflexivity. }
  assert (Hexp : derivable_pt_lim (fun u => exp (- sg * ln u)) x
                   (exp (- sg * ln x) * (- sg * / x))).
  { apply (derivable_pt_lim_comp (fun u => - sg * ln u) exp x);
      [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_exp]. }
  assert (Hcos : derivable_pt_lim (fun u => cos (- t * ln u)) x
                   (- sin (- t * ln x) * (- t * / x))).
  { apply (derivable_pt_lim_comp (fun u => - t * ln u) cos x);
      [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_cos]. }
  assert (Hsin : derivable_pt_lim (fun u => sin (- t * ln u)) x
                   (cos (- t * ln x) * (- t * / x))).
  { apply (derivable_pt_lim_comp (fun u => - t * ln u) sin x);
      [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_sin]. }
  split.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hcos).
    intros eps Heps. destruct (Hm eps Heps) as [del Hdel].
    exists del. intros h Hh0 Hh1. rewrite !Hre_eq.
    replace ((- sg * cos (- t * ln x) + t * sin (- t * ln x)) * exp (- sg * ln x) / x)
      with (exp (- sg * ln x) * (- sg * / x) * cos (- t * ln x) +
            exp (- sg * ln x) * (- sin (- t * ln x) * (- t * / x))) by (field; lra).
    apply Hdel; assumption.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hsin).
    intros eps Heps. destruct (Hm eps Heps) as [del Hdel].
    exists del. intros h Hh0 Hh1. rewrite !Him_eq.
    replace ((- sg * sin (- t * ln x) - t * cos (- t * ln x)) * exp (- sg * ln x) / x)
      with (exp (- sg * ln x) * (- sg * / x) * sin (- t * ln x) +
            exp (- sg * ln x) * (cos (- t * ln x) * (- t * / x))) by (field; lra).
    apply Hdel; assumption.
Qed.

Lemma r_cpow_neg_diff_on_unit : forall sg t k x,
  1 <= sg <= 2 -> (1 <= k)%nat -> INR k <= x <= INR (S k) ->
  Rabs (fst (r_cpow (INR k) (- sg, - t)) - fst (r_cpow x (- sg, - t))) <=
    (2 + Rabs t) / (INR k * INR k) /\
  Rabs (snd (r_cpow (INR k) (- sg, - t)) - snd (r_cpow x (- sg, - t))) <=
    (2 + Rabs t) / (INR k * INR k).
Proof.
  intros sg t k x Hsg Hk [Hx1 Hx2].
  assert (HkR : 1 <= INR k) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hk).
  destruct Hx1 as [Hxlt | <-]; [| rewrite !Rminus_diag, !Rabs_R0;
    split; (left; apply Rdiv_lt_0_compat; [pose proof (Rabs_pos t); lra | nra])].
  assert (Hbd : forall c, INR k <= c <= x ->
    exp (- sg * ln c) / c <= / (INR k * INR k)).
  { intros c [Hc1 Hc2].
    assert (Hln : 0 <= ln c) by (rewrite <- ln_1; destruct (Rle_lt_or_eq_dec 1 c ltac:(lra)) as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
    assert (Hexp_le : exp (- sg * ln c) <= / c).
    { replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by lra; reflexivity).
      destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - sg * ln c <= - ln c)) as [Hl | Heq];
        [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
    apply Rle_trans with (/ c / c).
    - unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Hexp_le].
    - replace (/ c / c) with (/ (c * c)) by (field; lra).
      apply Rinv_le_contravar; nra. }
  split.
  - destruct (MVT_cor2 (fun u => fst (r_cpow u (- sg, - t)))
                (fun u => (- sg * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg * ln u) / u)
                (INR k) x Hxlt (fun c Hc => proj1 (r_cpow_neg_deriv_bound sg t c Hsg ltac:(lra))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Rabs_minus_sym, Hdiff; unfold Rdiv; rewrite !Rabs_mult.
    pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
    assert (Htrig : Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) <= 2 + Rabs t).
    { eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq by lra.
      assert (Hc_le : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hs_le : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      pose proof (Rabs_pos t); nra. }
    assert (Hxk : Rabs (x - INR k) <= 1) by (rewrite S_INR in Hx2; rewrite Rabs_pos_eq by lra; lra).
    assert (Hec_pos : 0 < exp (- sg * ln c) / c) by (apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
    assert (Hec_bd := Hbd c ltac:(lra)).
    rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
    rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
    replace (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * exp (- sg * ln c) * / c * Rabs (x - INR k))
      with (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * (exp (- sg * ln c) / c) * Rabs (x - INR k)) by (unfold Rdiv; ring).
    apply Rle_trans with ((2 + Rabs t) * (/ (INR k * INR k)) * 1); [| unfold Rdiv; lra].
    assert (Hp1 : Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * (exp (- sg * ln c) / c) <=
                  (2 + Rabs t) * / (INR k * INR k))
      by (pose proof (Rabs_pos (- sg * cos (- t * ln c) + t * sin (- t * ln c)));
          pose proof (Rabs_pos t); nra).
    pose proof (Rabs_pos (x - INR k)); pose proof (Rabs_pos t).
    assert (Hp2 : 0 <= (2 + Rabs t) * / (INR k * INR k))
      by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]).
    nra.
  - destruct (MVT_cor2 (fun u => snd (r_cpow u (- sg, - t)))
                (fun u => (- sg * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg * ln u) / u)
                (INR k) x Hxlt (fun c Hc => proj2 (r_cpow_neg_deriv_bound sg t c Hsg ltac:(lra))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Rabs_minus_sym, Hdiff; unfold Rdiv; rewrite !Rabs_mult.
    pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
    assert (Htrig : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) <= 2 + Rabs t).
    { replace (- sg * sin (- t * ln c) - t * cos (- t * ln c))
        with (- sg * sin (- t * ln c) + (- t) * cos (- t * ln c)) by ring.
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult, !Rabs_Ropp, Rabs_pos_eq by lra.
      assert (Hc_le : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hs_le : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      pose proof (Rabs_pos t); nra. }
    assert (Hxk : Rabs (x - INR k) <= 1) by (rewrite S_INR in Hx2; rewrite Rabs_pos_eq by lra; lra).
    assert (Hec_pos : 0 < exp (- sg * ln c) / c) by (apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
    assert (Hec_bd := Hbd c ltac:(lra)).
    rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
    rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
    replace (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * exp (- sg * ln c) * / c * Rabs (x - INR k))
      with (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) / c) * Rabs (x - INR k)) by (unfold Rdiv; ring).
    apply Rle_trans with ((2 + Rabs t) * (/ (INR k * INR k)) * 1); [| unfold Rdiv; lra].
    assert (Hp1 : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) / c) <=
                  (2 + Rabs t) * / (INR k * INR k))
      by (pose proof (Rabs_pos (- sg * sin (- t * ln c) - t * cos (- t * ln c)));
          pose proof (Rabs_pos t); nra).
    pose proof (Rabs_pos (x - INR k)); pose proof (Rabs_pos t).
    assert (Hp2 : 0 <= (2 + Rabs t) * / (INR k * INR k))
      by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]).
    nra.
Qed.

Lemma zeta_off_real_bound : forall sg t Z,
  1 < sg <= 2 -> t <> 0 ->
  c_lim (zeta_partial (sg, t)) Z ->
  c_abs Z <= / Rabs t + 4 * (2 + Rabs t).
Proof.
  intros sg t Z [Hsg1 Hsg2] Ht HZ.
  assert (H1ms_nz : (1 - sg, - t) <> c_zero).
  { intros Heq. inversion Heq; lra. }
  assert (Hstep : forall k, (1 <= k)%nat ->
    let diff := c_sub (nat_cpow_neg k (sg, t))
                  (c_mul (c_inv (1 - sg, - t))
                     (c_sub (r_cpow (INR (S k)) (1 - sg, - t))
                            (r_cpow (INR k) (1 - sg, - t)))) in
    Rabs (fst diff) <= (2 + Rabs t) / (INR k * INR k) /\
    Rabs (snd diff) <= (2 + Rabs t) / (INR k * INR k)).
  { intros k Hk diff.
    assert (Hk0 : 0 < INR k) by (apply lt_0_INR; lia).
    assert (Hkle : INR k <= INR (S k)) by (apply le_INR; lia).
    assert (Hpr_re : Riemann_integrable (fun u => fst (r_cpow u (1 - sg, - t)) / u) (INR k) (INR (S k))).
    { apply continuity_implies_RiemannInt; [exact Hkle |].
      intros u Hu. unfold Rdiv; apply continuity_pt_mult;
        [apply r_cpow_re_cont; lra | apply continuity_pt_inv; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | lra]]. }
    assert (Hpr_im : Riemann_integrable (fun u => snd (r_cpow u (1 - sg, - t)) / u) (INR k) (INR (S k))).
    { apply continuity_implies_RiemannInt; [exact Hkle |].
      intros u Hu. unfold Rdiv; apply continuity_pt_mult;
        [apply r_cpow_im_cont; lra | apply continuity_pt_inv; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | lra]]. }
    pose proof (RiemannInt_r_cpow_haar (1 - sg, - t) (INR k) (INR (S k)) Hpr_re Hpr_im H1ms_nz Hk0 Hkle) as Hftc.
    assert (Hre_eq : forall u, 0 < u -> fst (r_cpow u (1 - sg, - t)) / u = fst (r_cpow u (- sg, - t))).
    { intros u Hu. rewrite !r_cpow_cartesian; cbn [fst snd].
      replace ((1 - sg) * ln u) with (ln u + - sg * ln u) by ring.
      rewrite exp_plus, exp_ln by exact Hu. field; lra. }
    assert (Him_eq : forall u, 0 < u -> snd (r_cpow u (1 - sg, - t)) / u = snd (r_cpow u (- sg, - t))).
    { intros u Hu. rewrite !r_cpow_cartesian; cbn [fst snd].
      replace ((1 - sg) * ln u) with (ln u + - sg * ln u) by ring.
      rewrite exp_plus, exp_ln by exact Hu. field; lra. }
    assert (Hkc : nat_cpow_neg k (sg, t) = r_cpow (INR k) (- sg, - t)).
    { unfold nat_cpow_neg, r_cpow; cbn [fst snd]; reflexivity. }
    assert (Hlen : INR (S k) - INR k = 1) by (rewrite S_INR; ring).
    unfold diff. rewrite <- Hftc, Hkc; unfold c_sub; cbn [fst snd].
    split.
    - set (g := fun u => fct_cte (fst (r_cpow (INR k) (- sg, - t))) u +
                         (- 1) * (fst (r_cpow u (1 - sg, - t)) / u)).
      assert (Hpr_c : Riemann_integrable (fct_cte (fst (r_cpow (INR k) (- sg, - t)))) (INR k) (INR (S k)))
        by apply RiemannInt_P14.
      assert (Hpr_g : Riemann_integrable g (INR k) (INR (S k)))
        by (unfold g; apply RiemannInt_P10; [exact Hpr_c | exact Hpr_re]).
      assert (Hval : fst (r_cpow (INR k) (- sg, - t)) - RiemannInt Hpr_re = RiemannInt Hpr_g).
      { symmetry. pose proof (RiemannInt_P13 Hpr_c Hpr_re Hpr_g) as H13.
        rewrite (RiemannInt_P5 Hpr_c (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen in H13.
        unfold g in *; lra. }
      rewrite Hval.
      assert (Habs_ri : Riemann_integrable (fun u => Rabs (g u)) (INR k) (INR (S k)))
        by (apply RiemannInt_P16; exact Hpr_g).
      assert (Hbd_ri : Riemann_integrable (fct_cte ((2 + Rabs t) / (INR k * INR k))) (INR k) (INR (S k)))
        by apply RiemannInt_P14.
      eapply Rle_trans; [apply (RiemannInt_P17 Hpr_g Habs_ri Hkle) |].
      eapply Rle_trans; [apply (RiemannInt_P19 Habs_ri Hbd_ri Hkle) |].
      + intros x [Hx1 Hx2]. unfold g, fct_cte.
        replace (fst (r_cpow (INR k) (- sg, - t)) + - 1 * (fst (r_cpow x (1 - sg, - t)) / x))
          with (fst (r_cpow (INR k) (- sg, - t)) - fst (r_cpow x (1 - sg, - t)) / x) by ring.
        rewrite Hre_eq by lra.
        exact (proj1 (r_cpow_neg_diff_on_unit sg t k x ltac:(lra) Hk ltac:(lra))).
      + rewrite (RiemannInt_P5 Hbd_ri (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen; lra.
    - set (g := fun u => fct_cte (snd (r_cpow (INR k) (- sg, - t))) u +
                         (- 1) * (snd (r_cpow u (1 - sg, - t)) / u)).
      assert (Hpr_c : Riemann_integrable (fct_cte (snd (r_cpow (INR k) (- sg, - t)))) (INR k) (INR (S k)))
        by apply RiemannInt_P14.
      assert (Hpr_g : Riemann_integrable g (INR k) (INR (S k)))
        by (unfold g; apply RiemannInt_P10; [exact Hpr_c | exact Hpr_im]).
      assert (Hval : snd (r_cpow (INR k) (- sg, - t)) - RiemannInt Hpr_im = RiemannInt Hpr_g).
      { symmetry. pose proof (RiemannInt_P13 Hpr_c Hpr_im Hpr_g) as H13.
        rewrite (RiemannInt_P5 Hpr_c (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen in H13.
        unfold g in *; lra. }
      rewrite Hval.
      assert (Habs_ri : Riemann_integrable (fun u => Rabs (g u)) (INR k) (INR (S k)))
        by (apply RiemannInt_P16; exact Hpr_g).
      assert (Hbd_ri : Riemann_integrable (fct_cte ((2 + Rabs t) / (INR k * INR k))) (INR k) (INR (S k)))
        by apply RiemannInt_P14.
      eapply Rle_trans; [apply (RiemannInt_P17 Hpr_g Habs_ri Hkle) |].
      eapply Rle_trans; [apply (RiemannInt_P19 Habs_ri Hbd_ri Hkle) |].
      + intros x [Hx1 Hx2]. unfold g, fct_cte.
        replace (snd (r_cpow (INR k) (- sg, - t)) + - 1 * (snd (r_cpow x (1 - sg, - t)) / x))
          with (snd (r_cpow (INR k) (- sg, - t)) - snd (r_cpow x (1 - sg, - t)) / x) by ring.
        rewrite Him_eq by lra.
        exact (proj2 (r_cpow_neg_diff_on_unit sg t k x ltac:(lra) Hk ltac:(lra))).
      + rewrite (RiemannInt_P5 Hbd_ri (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen; lra. }
  assert (Htele : forall N, (1 <= N)%nat ->
    c_abs (c_sub (zeta_partial (sg, t) N)
                 (c_mul (c_inv (1 - sg, - t))
                    (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one)))
    <= 4 * (2 + Rabs t)).
  { intros N HN.
    set (d := fun k => c_sub (nat_cpow_neg (S k) (sg, t))
                 (c_mul (c_inv (1 - sg, - t))
                    (c_sub (r_cpow (INR (S (S k))) (1 - sg, - t))
                           (r_cpow (INR (S k)) (1 - sg, - t))))).
    assert (Heq_sum :
      c_sub (zeta_partial (sg, t) N)
            (c_mul (c_inv (1 - sg, - t))
               (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one)) =
      c_sum d N).
    { clear HN. induction N as [| m IH].
      - unfold zeta_partial, c_sum_from1; cbn [c_sum].
        change (INR 1) with 1. rewrite r_cpow_1.
        destruct (c_inv (1 - sg, - t)); unfold c_sub, c_mul, c_one, c_zero; simpl; f_equal; ring.
      - unfold zeta_partial, c_sum_from1 in *; cbn [c_sum].
        rewrite <- IH. unfold d.
        destruct (c_sum (fun k => nat_cpow_neg (S k) (sg, t)) m),
                 (nat_cpow_neg (S m) (sg, t)),
                 (c_inv (1 - sg, - t)),
                 (r_cpow (INR (S m)) (1 - sg, - t)),
                 (r_cpow (INR (S (S m))) (1 - sg, - t));
          unfold c_add, c_sub, c_mul, c_one; simpl; f_equal; ring. }
    rewrite Heq_sum.
    eapply Rle_trans; [apply c_sum_triangle |].
    assert (Hd_bd : forall k, c_abs (d k) <= 2 * (2 + Rabs t) * / (INR (S k) * INR (S k))).
    { intros k. destruct (Hstep (S k) ltac:(lia)) as [Hr Hi].
      fold (d k) in Hr, Hi.
      destruct (d k) as [a b]; unfold c_abs, c_norm2; cbn [fst snd] in *.
      apply Rle_trans with (Rabs a + Rabs b).
      - rewrite <- (sqrt_square (Rabs a + Rabs b))
          by (pose proof (Rabs_pos a); pose proof (Rabs_pos b); lra).
        apply sqrt_le_1_alt.
        assert (Ha : a * a = Rabs a * Rabs a)
          by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr a); unfold Rsqr in *; lra); reflexivity).
        assert (Hb : b * b = Rabs b * Rabs b)
          by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr b); unfold Rsqr in *; lra); reflexivity).
        pose proof (Rabs_pos a); pose proof (Rabs_pos b); nra.
      - unfold Rdiv in *; lra. }
    assert (Hsum_bd : Rsum_nat (fun k => c_abs (d k)) N <=
                      2 * (2 + Rabs t) * Rsum_nat (fun k => / (INR (S k) * INR (S k))) N).
    { clear HN Heq_sum. induction N as [| m IH]; cbn [Rsum_nat]; [lra |].
      rewrite Rmult_plus_distr_l. apply Rplus_le_compat; [exact IH | exact (Hd_bd m)]. }
    pose proof (inv_sq_sum_le N HN) as Hsq.
    assert (HinvN : 0 < / INR N) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
    pose proof (Rabs_pos t). nra. }
  assert (Htail_cv : c_lim (fun N => r_cpow (INR (S N)) (1 - sg, - t)) c_zero).
  { assert (Habs_cv : Un_cv (fun N => exp ((1 - sg) * ln (INR (S N)))) 0).
    { intros eps Heps.
      destruct (archimed (exp (/ (sg - 1) * ln (/ eps + 1)))) as [Hu _].
      exists (Z.to_nat (Z.max 0 (up (exp (/ (sg - 1) * ln (/ eps + 1)))))).
      intros n Hn. unfold R_dist. rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
      assert (Hbig : exp (/ (sg - 1) * ln (/ eps + 1)) < INR (S n)).
      { apply Rlt_le_trans with (IZR (up (exp (/ (sg - 1) * ln (/ eps + 1))))); [exact Hu |].
        apply Rle_trans with (IZR (Z.max 0 (up (exp (/ (sg - 1) * ln (/ eps + 1)))))); [apply IZR_le; lia |].
        rewrite INR_IZR_INZ. apply IZR_le.
        rewrite <- (Z2Nat.id (Z.max 0 _)) by lia. lia. }
      assert (Hln_big : / (sg - 1) * ln (/ eps + 1) < ln (INR (S n))).
      { rewrite <- (ln_exp (/ (sg - 1) * ln (/ eps + 1))).
        apply ln_increasing; [apply exp_pos | exact Hbig]. }
      assert (Hprod : ln (/ eps + 1) < (sg - 1) * ln (INR (S n))).
      { apply (Rmult_lt_reg_l (/ (sg - 1))); [apply Rinv_0_lt_compat; lra |].
        rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra; exact Hln_big. }
      assert (Hexp_lt : exp ((1 - sg) * ln (INR (S n))) < / (/ eps + 1)).
      { replace ((1 - sg) * ln (INR (S n))) with (- ((sg - 1) * ln (INR (S n)))) by ring.
        rewrite exp_Ropp.
        replace (/ (/ eps + 1)) with (/ exp (ln (/ eps + 1)))
          by (rewrite exp_ln by (pose proof (Rinv_0_lt_compat eps Heps); lra); reflexivity).
        apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; apply exp_pos |].
        apply exp_increasing; exact Hprod. }
      apply Rlt_trans with (/ (/ eps + 1)); [exact Hexp_lt |].
      apply (Rmult_lt_reg_l (/ eps + 1)); [pose proof (Rinv_0_lt_compat eps Heps); lra |].
      rewrite Rinv_r by (pose proof (Rinv_0_lt_compat eps Heps); lra).
      replace ((/ eps + 1) * eps) with (1 + eps) by (field; lra); lra. }
    split; intros eps Heps; destruct (Habs_cv eps Heps) as [N HN]; exists N; intros n Hn;
      specialize (HN n Hn); unfold R_dist in *; rewrite Rminus_0_r in *;
      rewrite r_cpow_cartesian; cbn [fst snd]; rewrite Rabs_mult;
      rewrite Rabs_pos_eq in HN by (left; apply exp_pos);
      rewrite Rabs_pos_eq by (left; apply exp_pos).
    - pose proof (COS_bound (- t * ln (INR (S n))));
      assert (Hc : Rabs (cos (- t * ln (INR (S n)))) <= 1) by (apply Rabs_le; lra);
      pose proof (exp_pos ((1 - sg) * ln (INR (S n)))); nra.
    - pose proof (SIN_bound (- t * ln (INR (S n))));
      assert (Hs : Rabs (sin (- t * ln (INR (S n)))) <= 1) by (apply Rabs_le; lra);
      pose proof (exp_pos ((1 - sg) * ln (INR (S n)))); nra. }
  assert (Hinv_bd : c_abs (c_inv (1 - sg, - t)) <= / Rabs t).
  { unfold c_abs, c_inv, c_norm2; cbn [fst snd].
    set (d := (1 - sg) * (1 - sg) + - t * - t).
    assert (Hd : t * t <= d) by (unfold d; nra).
    assert (Ht2 : 0 < t * t) by nra.
    replace ((1 - sg) / d * ((1 - sg) / d) + - - t / d * (- - t / d))
      with (/ d) by (unfold d; field; nra).
    rewrite sqrt_inv by lra.
    rewrite <- (sqrt_Rsqr_abs t); unfold Rsqr.
    apply Rinv_le_contravar; [apply sqrt_lt_R0; exact Ht2 | apply sqrt_le_1_alt; exact Hd]. }
  destruct (Rle_lt_dec (c_abs Z) (/ Rabs t + 4 * (2 + Rabs t))) as [Hle | Hgt]; [exact Hle | exfalso].
  set (eps := (c_abs Z - (/ Rabs t + 4 * (2 + Rabs t))) / 3).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  pose proof (c_lim_abs _ _ HZ) as HZa.
  pose proof (c_lim_abs _ _ Htail_cv) as HTa.
  assert (H0 : c_abs c_zero = 0) by (unfold c_abs, c_norm2, c_zero; simpl; replace (0*0+0*0) with 0 by ring; apply sqrt_0).
  rewrite H0 in HTa.
  destruct (HZa eps Heps) as [N1 HN1].
  destruct (HTa (eps / (c_abs (c_inv (1 - sg, - t)) + 1)) ltac:(apply Rdiv_lt_0_compat; [exact Heps | pose proof (c_abs_nonneg (c_inv (1 - sg, - t))); lra])) as [N2 HN2].
  set (N := S (Nat.max N1 N2)).
  specialize (HN1 N ltac:(unfold N; lia)); specialize (HN2 N ltac:(unfold N; lia)).
  pose proof (Htele N ltac:(unfold N; lia)) as HtN.
  assert (Htri : c_abs (zeta_partial (sg, t) N) <=
    4 * (2 + Rabs t) + c_abs (c_inv (1 - sg, - t)) * (1 + c_abs (r_cpow (INR (S N)) (1 - sg, - t)))).
  { pose proof (c_abs_triang
      (c_sub (zeta_partial (sg, t) N)
             (c_mul (c_inv (1 - sg, - t)) (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one)))
      (c_mul (c_inv (1 - sg, - t)) (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one))) as H1.
    replace (c_add (c_sub (zeta_partial (sg, t) N)
                          (c_mul (c_inv (1 - sg, - t)) (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one)))
                   (c_mul (c_inv (1 - sg, - t)) (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one)))
      with (zeta_partial (sg, t) N) in H1
      by (destruct (zeta_partial (sg, t) N), (c_mul _ _); unfold c_add, c_sub; simpl; f_equal; ring).
    rewrite c_abs_mul in H1.
    assert (Hsub1 : c_abs (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one) <=
                    1 + c_abs (r_cpow (INR (S N)) (1 - sg, - t))).
    { replace (c_sub (r_cpow (INR (S N)) (1 - sg, - t)) c_one)
        with (c_add (r_cpow (INR (S N)) (1 - sg, - t)) (-1, 0))
        by (destruct (r_cpow _ _); unfold c_sub, c_add, c_one; simpl; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang |].
      unfold c_abs, c_norm2; cbn [fst snd].
      replace (-1 * -1 + 0 * 0) with 1 by ring; rewrite sqrt_1; lra. }
    pose proof (c_abs_nonneg (c_inv (1 - sg, - t))); nra. }
  unfold R_dist in HN1, HN2.
  rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg.
  assert (Hprod : c_abs (c_inv (1 - sg, - t)) * c_abs (r_cpow (INR (S N)) (1 - sg, - t)) < eps).
  { pose proof (c_abs_nonneg (c_inv (1 - sg, - t))); pose proof (c_abs_nonneg (r_cpow (INR (S N)) (1 - sg, - t))).
    apply Rle_lt_trans with ((c_abs (c_inv (1 - sg, - t)) + 1) * c_abs (r_cpow (INR (S N)) (1 - sg, - t))); [nra |].
    apply (Rmult_lt_reg_l (/ (c_abs (c_inv (1 - sg, - t)) + 1))); [apply Rinv_0_lt_compat; lra |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
    replace (/ (c_abs (c_inv (1 - sg, - t)) + 1) * eps) with (eps / (c_abs (c_inv (1 - sg, - t)) + 1)) by (field; lra).
    exact HN2. }
  destruct (Rabs_def2 _ _ HN1); unfold eps in *; lra.
Qed.
