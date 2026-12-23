(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108a2_EtaComplexHolomorphicCore.v — Complex Holomorphicity of eta(s) on
    Re(s) > 1 and Second-Order MVT Taylor Remainder Bounds.

    Part 1 of [P108a2_EtaComplexHolomorphic]:
      - [eta_deriv_partial], [ln_le_exp_div_pos], [mvt_second_order_bound],
        [nat_cpow_neg_taylor2], and [eta_holomorphic_re_gt_1].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra Rseries SeqProp List.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N08_SentinelLine
                        P00P_SbpLogHeights P00Q_DecayOscillationCylinder
                        P00R_CylinderEquivalence
                        P85e_EulerSieve P85f_ComplexDirichlet
                        P108a1_EtaStripRealMirror.

Open Scope R_scope.

(** ========================================================================= *)
(** 6. TRUE COMPLEX HOLOMORPHICITY OF THE INFINITE LIMIT eta(s) ON Re(s) > 1  *)
(** ========================================================================= *)

Definition eta_deriv_partial (s : C) (N : nat) : C :=
  c_sum_from1 (fun n => c_scale (pow (- 1) n * ln (INR n)) (nat_cpow_neg n s)) N.

Lemma ln_le_exp_div_pos : forall a x : R,
  0 < a -> 1 <= x -> ln x <= exp (a * ln x) / a.
Proof.
  intros a x Ha Hx.
  pose proof (exp_ineq1_le (a * ln x)) as He.
  apply (Rmult_le_reg_r a); [exact Ha |].
  replace (exp (a * ln x) / a * a) with (exp (a * ln x)) by (field; lra).
  lra.
Qed.

Lemma mvt_second_order_bound : forall (f f' f'' : R -> R) (M : R),
  0 <= M ->
  (forall tau, 0 <= tau <= 1 -> derivable_pt_lim f tau (f' tau)) ->
  (forall tau, 0 <= tau <= 1 -> derivable_pt_lim f' tau (f'' tau)) ->
  (forall tau, 0 <= tau <= 1 -> Rabs (f'' tau) <= M) ->
  Rabs (f 1 - f 0 - f' 0) <= M.
Proof.
  intros f f' f'' M HM Hf Hf' Hbd.
  (* Define g(tau) = f(tau) - f(0) - tau * f'(0); then g(0) = 0, g'(tau) = f'(tau) - f'(0) *)
  set (g := fun tau => f tau - f 0 - tau * f' 0).
  set (g' := fun tau => f' tau - f' 0).
  assert (Hg' : forall tau, 0 <= tau <= 1 -> derivable_pt_lim g tau (g' tau)).
  { intros tau Htau. unfold g, g'.
    pose proof (Hf tau Htau) as Hft.
    intros eps Heps. destruct (Hft eps Heps) as [d Hd].
    exists d. intros h H1 H2.
    replace (((f (tau + h) - f 0 - (tau + h) * f' 0) - (f tau - f 0 - tau * f' 0)) / h - (f' tau - f' 0))
      with ((f (tau + h) - f tau) / h - f' tau) by (field; exact H1).
    apply Hd; assumption. }
  assert (Hfp_bd : forall tau, 0 <= tau <= 1 -> Rabs (g' tau) <= M).
  { intros tau [Ht0 Ht1]. unfold g'.
    destruct Ht0 as [Ht0 | <-].
    - assert (Hpr : forall c, 0 <= c <= tau -> derivable_pt_lim f' c (f'' c)).
      { intros c Hc; apply Hf'; lra. }
      destruct (MVT_cor2 f' f'' 0 tau Ht0 Hpr) as [c [Hceq Hcrng]].
      rewrite Hceq, Rminus_0_r, Rabs_mult, Rabs_pos_eq with (x := tau) by lra.
      pose proof (Hbd c ltac:(lra)) as Hc.
      assert (Hle : Rabs (f'' c) * tau <= M * 1) by nra. lra.
    - rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; exact HM. }
  assert (Hpr_g : forall c, 0 <= c <= 1 -> derivable_pt_lim g c (g' c)) by exact Hg'.
  destruct (MVT_cor2 g g' 0 1 ltac:(lra) Hpr_g) as [c [Hceq Hcrng]].
  replace (f 1 - f 0 - f' 0) with (g 1 - g 0) by (unfold g; ring).
  rewrite Hceq, Rminus_0_r, Rmult_1_r.
  apply Hfp_bd; lra.
Qed.

Lemma nat_cpow_neg_taylor2 : forall (n : nat) (sg t hr hi d0 : R),
  (1 <= n)%nat -> 0 < d0 ->
  c_abs (hr, hi) <= d0 ->
  let L := ln (INR n) in
  let z0 := nat_cpow_neg n (sg, t) in
  let zh := nat_cpow_neg n (sg + hr, t + hi) in
  let dz := c_mul (c_scale (- L) z0) (hr, hi) in
  Rabs (fst (c_sub (c_sub zh z0) dz)) <=
    2 * (L * L) * (hr * hr + hi * hi) * exp (- (sg - d0) * L) /\
  Rabs (snd (c_sub (c_sub zh z0) dz)) <=
    2 * (L * L) * (hr * hr + hi * hi) * exp (- (sg - d0) * L).
Proof.
  intros n sg t hr hi d0 Hn Hd0 Hh L z0 zh dz.
  assert (HnR : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
  assert (HL0 : 0 <= L).
  { unfold L; rewrite <- ln_1; destruct HnR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hhr_abs : Rabs hr <= d0).
  { eapply Rle_trans; [| exact Hh]. apply (proj1 (c_abs_components (hr, hi))). }
  set (u := fun tau => exp (- (sg + tau * hr) * L) * cos ((t + tau * hi) * L)).
  set (v := fun tau => - exp (- (sg + tau * hr) * L) * sin ((t + tau * hi) * L)).
  set (u' := fun tau => - L * (hr * u tau - hi * v tau)).
  set (v' := fun tau => - L * (hr * v tau + hi * u tau)).
  set (u'' := fun tau => L * L * ((hr * hr - hi * hi) * u tau - 2 * hr * hi * v tau)).
  set (v'' := fun tau => L * L * ((hr * hr - hi * hi) * v tau + 2 * hr * hi * u tau)).
  assert (Hu_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim u tau (u' tau)).
  { intros tau _. unfold u', u, v.
    assert (He : derivable_pt_lim (fun x => exp (- (sg + x * hr) * L)) tau
                   (exp (- (sg + tau * hr) * L) * (- hr * L))).
    { assert (Hl : derivable_pt_lim (fun x => - (sg + x * hr) * L) tau (- hr * L)).
      { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
        replace ((- (sg + (tau + h) * hr) * L - - (sg + tau * hr) * L) / h - - hr * L) with 0 by (field; exact H1).
        rewrite Rabs_R0; exact Heps. }
      exact (derivable_pt_lim_comp _ exp tau _ _ Hl (derivable_pt_lim_exp _)). }
    assert (Hc : derivable_pt_lim (fun x => cos ((t + x * hi) * L)) tau
                   (- sin ((t + tau * hi) * L) * (hi * L))).
    { assert (Hl : derivable_pt_lim (fun x => (t + x * hi) * L) tau (hi * L)).
      { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
        replace (((t + (tau + h) * hi) * L - (t + tau * hi) * L) / h - hi * L) with 0 by (field; exact H1).
        rewrite Rabs_R0; exact Heps. }
      exact (derivable_pt_lim_comp _ cos tau _ _ Hl (derivable_pt_lim_cos _)). }
    pose proof (derivable_pt_lim_mult _ _ tau _ _ He Hc) as Hm.
    intros eps Heps. destruct (Hm eps Heps) as [d Hd].
    exists d. intros h H1 H2.
    replace ((exp (- (sg + (tau + h) * hr) * L) * cos ((t + (tau + h) * hi) * L) -
              exp (- (sg + tau * hr) * L) * cos ((t + tau * hi) * L)) / h -
             - L * (hr * (exp (- (sg + tau * hr) * L) * cos ((t + tau * hi) * L)) -
                    hi * (- exp (- (sg + tau * hr) * L) * sin ((t + tau * hi) * L))))
      with (((fun x => exp (- (sg + x * hr) * L)) (tau + h) * (fun x => cos ((t + x * hi) * L)) (tau + h) -
             (fun x => exp (- (sg + x * hr) * L)) tau * (fun x => cos ((t + x * hi) * L)) tau) / h -
            (exp (- (sg + tau * hr) * L) * (- hr * L) * cos ((t + tau * hi) * L) +
             exp (- (sg + tau * hr) * L) * (- sin ((t + tau * hi) * L) * (hi * L))))
      by (field; exact H1).
    apply Hd; assumption. }
  assert (Hv_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim v tau (v' tau)).
  { intros tau _. unfold v', u, v.
    assert (He : derivable_pt_lim (fun x => - exp (- (sg + x * hr) * L)) tau
                   (- (exp (- (sg + tau * hr) * L) * (- hr * L)))).
    { apply derivable_pt_lim_opp.
      assert (Hl : derivable_pt_lim (fun x => - (sg + x * hr) * L) tau (- hr * L)).
      { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
        replace ((- (sg + (tau + h) * hr) * L - - (sg + tau * hr) * L) / h - - hr * L) with 0 by (field; exact H1).
        rewrite Rabs_R0; exact Heps. }
      exact (derivable_pt_lim_comp _ exp tau _ _ Hl (derivable_pt_lim_exp _)). }
    assert (Hs : derivable_pt_lim (fun x => sin ((t + x * hi) * L)) tau
                   (cos ((t + tau * hi) * L) * (hi * L))).
    { assert (Hl : derivable_pt_lim (fun x => (t + x * hi) * L) tau (hi * L)).
      { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
        replace (((t + (tau + h) * hi) * L - (t + tau * hi) * L) / h - hi * L) with 0 by (field; exact H1).
        rewrite Rabs_R0; exact Heps. }
      exact (derivable_pt_lim_comp _ sin tau _ _ Hl (derivable_pt_lim_sin _)). }
    pose proof (derivable_pt_lim_mult _ _ tau _ _ He Hs) as Hm.
    intros eps Heps. destruct (Hm eps Heps) as [d Hd].
    exists d. intros h H1 H2.
    replace ((- exp (- (sg + (tau + h) * hr) * L) * sin ((t + (tau + h) * hi) * L) -
              - exp (- (sg + tau * hr) * L) * sin ((t + tau * hi) * L)) / h -
             - L * (hr * (- exp (- (sg + tau * hr) * L) * sin ((t + tau * hi) * L)) +
                    hi * (exp (- (sg + tau * hr) * L) * cos ((t + tau * hi) * L))))
      with (((fun x => - exp (- (sg + x * hr) * L)) (tau + h) * (fun x => sin ((t + x * hi) * L)) (tau + h) -
             (fun x => - exp (- (sg + x * hr) * L)) tau * (fun x => sin ((t + x * hi) * L)) tau) / h -
            (- (exp (- (sg + tau * hr) * L) * (- hr * L)) * sin ((t + tau * hi) * L) +
             - exp (- (sg + tau * hr) * L) * (cos ((t + tau * hi) * L) * (hi * L))))
      by (field; exact H1).
    apply Hd; assumption. }
  assert (Hu'_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim u' tau (u'' tau)).
  { intros tau Htau. unfold u', u''.
    pose proof (derivable_pt_lim_minus _ _ tau _ _
                  (derivable_pt_lim_scal u hr tau (u' tau) (Hu_d tau Htau))
                  (derivable_pt_lim_scal v hi tau (v' tau) (Hv_d tau Htau))) as Hlin.
    pose proof (derivable_pt_lim_scal _ (- L) tau _ Hlin) as Hsc.
    intros eps Heps. destruct (Hsc eps Heps) as [d Hd].
    exists d. intros h H1 H2.
    replace ((- L * (hr * u (tau + h) - hi * v (tau + h)) - - L * (hr * u tau - hi * v tau)) / h -
             L * L * ((hr * hr - hi * hi) * u tau - 2 * hr * hi * v tau))
      with ((mult_real_fct (- L) (minus_fct (mult_real_fct hr u) (mult_real_fct hi v)) (tau + h) -
             mult_real_fct (- L) (minus_fct (mult_real_fct hr u) (mult_real_fct hi v)) tau) / h -
            - L * (hr * u' tau - hi * v' tau))
      by (unfold mult_real_fct, minus_fct, u', v'; field; exact H1).
    apply Hd; assumption. }
  assert (Hv'_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim v' tau (v'' tau)).
  { intros tau Htau. unfold v', v''.
    pose proof (derivable_pt_lim_plus _ _ tau _ _
                  (derivable_pt_lim_scal v hr tau (v' tau) (Hv_d tau Htau))
                  (derivable_pt_lim_scal u hi tau (u' tau) (Hu_d tau Htau))) as Hlin.
    pose proof (derivable_pt_lim_scal _ (- L) tau _ Hlin) as Hsc.
    intros eps Heps. destruct (Hsc eps Heps) as [d Hd].
    exists d. intros h H1 H2.
    replace ((- L * (hr * v (tau + h) + hi * u (tau + h)) - - L * (hr * v tau + hi * u tau)) / h -
             L * L * ((hr * hr - hi * hi) * v tau + 2 * hr * hi * u tau))
      with ((mult_real_fct (- L) (plus_fct (mult_real_fct hr v) (mult_real_fct hi u)) (tau + h) -
             mult_real_fct (- L) (plus_fct (mult_real_fct hr v) (mult_real_fct hi u)) tau) / h -
            - L * (hr * v' tau + hi * u' tau))
      by (unfold mult_real_fct, plus_fct, u', v'; field; exact H1).
    apply Hd; assumption. }
  assert (Hexp_bd : forall tau, 0 <= tau <= 1 -> exp (- (sg + tau * hr) * L) <= exp (- (sg - d0) * L)).
  { intros tau [Ht0 Ht1].
    pose proof (Rle_abs hr) as H1. pose proof (Rle_abs (- hr)) as H2. rewrite Rabs_Ropp in H2.
    assert (Htau_hr : - d0 <= tau * hr) by nra.
    assert (Hle : - (sg + tau * hr) * L <= - (sg - d0) * L).
    { apply Rmult_le_compat_r; [exact HL0 | lra]. }
    destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Huv_bd : forall tau, 0 <= tau <= 1 ->
    Rabs (u tau) <= exp (- (sg - d0) * L) /\ Rabs (v tau) <= exp (- (sg - d0) * L)).
  { intros tau Htau. pose proof (Hexp_bd tau Htau) as He.
    pose proof (exp_pos (- (sg + tau * hr) * L)) as Hep.
    pose proof (COS_bound ((t + tau * hi) * L)) as Hc.
    pose proof (SIN_bound ((t + tau * hi) * L)) as Hs.
    unfold u, v. split.
    - rewrite Rabs_mult, Rabs_pos_eq by lra.
      assert (Hc1 : Rabs (cos ((t + tau * hi) * L)) <= 1) by (unfold Rabs; destruct Rcase_abs; lra).
      nra.
    - rewrite Rabs_mult, Rabs_Ropp, Rabs_pos_eq by lra.
      assert (Hs1 : Rabs (sin ((t + tau * hi) * L)) <= 1) by (unfold Rabs; destruct Rcase_abs; lra).
      nra. }
  assert (Hcoef_bd : Rabs (hr * hr - hi * hi) + Rabs (2 * hr * hi) <= 2 * (hr * hr + hi * hi)).
  { assert (H1 : Rabs (hr * hr - hi * hi) <= hr * hr + hi * hi) by (unfold Rabs; destruct Rcase_abs; nra).
    assert (H2 : Rabs (2 * hr * hi) <= hr * hr + hi * hi)
      by (pose proof (Rle_0_sqr (hr - hi)); pose proof (Rle_0_sqr (hr + hi));
          unfold Rsqr in *; unfold Rabs; destruct Rcase_abs; lra).
    lra. }
  assert (HM0 : 0 <= 2 * (L * L) * (hr * hr + hi * hi) * exp (- (sg - d0) * L)).
  { assert (H1 : 0 <= L * L) by nra. assert (H2 : 0 <= hr * hr + hi * hi) by nra.
    apply Rmult_le_pos; [nra | left; apply exp_pos]. }
  assert (Hu''_bd : forall tau, 0 <= tau <= 1 ->
    Rabs (u'' tau) <= 2 * (L * L) * (hr * hr + hi * hi) * exp (- (sg - d0) * L)).
  { intros tau Htau. destruct (Huv_bd tau Htau) as [Hu1 Hv1].
    unfold u''. rewrite Rabs_mult, Rabs_pos_eq with (x := L * L) by nra.
    eapply Rle_trans; [apply Rmult_le_compat_l; [nra | apply Rabs_triang] |].
    rewrite Rabs_Ropp, (Rabs_mult _ (u tau)), (Rabs_mult _ (v tau)).
    pose proof (Rabs_pos (hr * hr - hi * hi)). pose proof (Rabs_pos (2 * hr * hi)).
    pose proof (exp_pos (- (sg - d0) * L)).
    assert (Hmid : Rabs (hr * hr - hi * hi) * Rabs (u tau) + Rabs (2 * hr * hi) * Rabs (v tau) <=
                   2 * (hr * hr + hi * hi) * exp (- (sg - d0) * L)) by nra.
    replace (2 * (L * L) * (hr * hr + hi * hi) * exp (- (sg - d0) * L))
      with ((L * L) * (2 * (hr * hr + hi * hi) * exp (- (sg - d0) * L))) by ring.
    apply Rmult_le_compat_l; [nra | exact Hmid]. }
  assert (Hv''_bd : forall tau, 0 <= tau <= 1 ->
    Rabs (v'' tau) <= 2 * (L * L) * (hr * hr + hi * hi) * exp (- (sg - d0) * L)).
  { intros tau Htau. destruct (Huv_bd tau Htau) as [Hu1 Hv1].
    unfold v''. rewrite Rabs_mult, Rabs_pos_eq with (x := L * L) by nra.
    eapply Rle_trans; [apply Rmult_le_compat_l; [nra | apply Rabs_triang] |].
    rewrite (Rabs_mult _ (v tau)), (Rabs_mult _ (u tau)).
    pose proof (Rabs_pos (hr * hr - hi * hi)). pose proof (Rabs_pos (2 * hr * hi)).
    pose proof (exp_pos (- (sg - d0) * L)).
    assert (Hmid : Rabs (hr * hr - hi * hi) * Rabs (v tau) + Rabs (2 * hr * hi) * Rabs (u tau) <=
                   2 * (hr * hr + hi * hi) * exp (- (sg - d0) * L)) by nra.
    replace (2 * (L * L) * (hr * hr + hi * hi) * exp (- (sg - d0) * L))
      with ((L * L) * (2 * (hr * hr + hi * hi) * exp (- (sg - d0) * L))) by ring.
    apply Rmult_le_compat_l; [nra | exact Hmid]. }
  assert (Hmatch :
    fst (c_sub (c_sub zh z0) dz) = u 1 - u 0 - u' 0 /\
    snd (c_sub (c_sub zh z0) dz) = v 1 - v 0 - v' 0).
  { unfold dz, zh, z0, c_sub, c_mul, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd]; fold L.
    destruct (ccx_0_1_eval (- (sg + hr) * L) (- (t + hi) * L)) as [Hr1 Hi1].
    destruct (ccx_0_1_eval (- sg * L) (- t * L)) as [Hr0 Hi0].
    rewrite !Hr1, !Hi1, !Hr0, !Hi0.
    unfold u', v', u, v.
    replace (sg + 1 * hr) with (sg + hr) by ring.
    replace (sg + 0 * hr) with sg by ring.
    replace (t + 1 * hi) with (t + hi) by ring.
    replace (t + 0 * hi) with t by ring.
    replace (- (t + hi) * L) with (- ((t + hi) * L)) by ring.
    replace (- t * L) with (- (t * L)) by ring.
    rewrite !cos_neg, !sin_neg. split; ring. }
  destruct Hmatch as [Hm1 Hm2]. rewrite Hm1, Hm2.
  split.
  - apply (mvt_second_order_bound u u' u'' _ HM0 Hu_d Hu'_d Hu''_bd).
  - apply (mvt_second_order_bound v v' v'' _ HM0 Hv_d Hv'_d Hv''_bd).
Qed.

(** TRUE COMPLEX HOLOMORPHICITY OF THE INFINITE LIMIT eta(s) ON Re(s) > 1:
    for every [s = (sg, t)] with [1 < sg], the derivative series
    [eta_deriv_partial s] converges to a complex derivative [D : C], and there
    exists a local quadratic constant [K_s >= 0] such that for ALL complex
    perturbations [h] with [c_abs h <= (sg - 1) / 4] and limits
    [E0 = eta(s)], [Eh = eta(s + h)]:
      [c_abs (Eh - E0 - D * h) <= K_s * (c_abs h)^2],
    hence [forall eps > 0, exists delta > 0, c_abs h < delta -> c_abs (Eh - E0 - D * h) <= eps * c_abs h]! *)
Theorem eta_holomorphic_re_gt_1 : forall sg t : R,
  1 < sg ->
  exists (E0 D : C) (K_s : R),
    c_lim (eta_partial (sg, t)) E0 /\
    c_lim (eta_deriv_partial (sg, t)) D /\
    0 <= K_s /\
    (forall h Eh,
       c_abs h <= (sg - 1) / 4 ->
       c_lim (eta_partial (c_add (sg, t) h)) Eh ->
       c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= K_s * (c_abs h * c_abs h)) /\
    (forall eps : R, 0 < eps ->
       exists delta : R, 0 < delta /\
       forall h Eh,
         c_abs h < delta ->
         c_lim (eta_partial (c_add (sg, t) h)) Eh ->
         c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= eps * c_abs h).
Proof.
  intros sg t Hsg.
  set (d0 := (sg - 1) / 4).
  assert (Hd0 : 0 < d0) by (unfold d0; lra).
  assert (Hsg_d0 : 1 < sg - d0) by (unfold d0; lra).
  assert (Hsg_3d0 : 1 < sg - 3 * d0) by (unfold d0; lra).
  destruct (eta_converges_re_pos (sg, t) ltac:(simpl; lra)) as [E0 HE0].
  (* 1. Convergence of eta_deriv_partial (sg, t) *)
  assert (Hder_dom : forall k,
    c_abs (c_scale (pow (- 1) (S k) * ln (INR (S k))) (nat_cpow_neg (S k) (sg, t))) <=
    (/ d0) * radial_decay (sg - d0) k).
  { intro k.
    assert (H1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (HL0 : 0 <= ln (INR (S k)))
      by (rewrite <- ln_1; destruct H1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
    assert (Hpow1 : Rabs (pow (- 1) (S k)) = 1).
    { clear. induction (S k) as [| m IH]; cbn [pow]; [apply Rabs_R1 |].
      rewrite Rabs_mult, IH. replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra); ring. }
    assert (Hsc_abs : forall a z, c_abs (c_scale a z) = Rabs a * c_abs z).
    { intros a [zr zi]. unfold c_abs, c_norm2, c_scale; cbn [fst snd].
      replace (a * zr * (a * zr) + a * zi * (a * zi)) with ((a * a) * (zr * zr + zi * zi)) by ring.
      rewrite sqrt_mult by nra. replace (a * a) with (Rsqr a) by reflexivity.
      rewrite sqrt_Rsqr_abs; reflexivity. }
    rewrite Hsc_abs, Rabs_mult, Hpow1, Rmult_1_l, Rabs_pos_eq by exact HL0.
    rewrite nat_cpow_neg_abs; cbn [fst].
    pose proof (ln_le_exp_div_pos d0 (INR (S k)) Hd0 H1) as Hln.
    unfold radial_decay.
    assert (Hmul : ln (INR (S k)) * exp (- sg * ln (INR (S k))) <=
                   (exp (d0 * ln (INR (S k))) / d0) * exp (- sg * ln (INR (S k)))).
    { apply Rmult_le_compat_r; [left; apply exp_pos | exact Hln]. }
    replace (exp (d0 * ln (INR (S k))) / d0 * exp (- sg * ln (INR (S k))))
      with (/ d0 * (exp (d0 * ln (INR (S k))) * exp (- sg * ln (INR (S k))))) in Hmul by (field; lra).
    rewrite <- exp_plus in Hmul.
    replace (d0 * ln (INR (S k)) + - sg * ln (INR (S k)))
      with (- (sg - d0) * ln (INR (S k))) in Hmul by ring.
    exact Hmul. }
  assert (HDr : exists Dr, Un_cv (Rsum_nat (fun k => fst (c_scale (pow (- 1) (S k) * ln (INR (S k))) (nat_cpow_neg (S k) (sg, t))))) Dr).
  { apply Rsum_nat_converges_of_pseries_dom with (/ d0) (sg - d0); [left; apply Rinv_0_lt_compat; exact Hd0 | exact Hsg_d0 |].
    intro k; eapply Rle_trans; [apply c_abs_components | apply Hder_dom]. }
  assert (HDi : exists Di, Un_cv (Rsum_nat (fun k => snd (c_scale (pow (- 1) (S k) * ln (INR (S k))) (nat_cpow_neg (S k) (sg, t))))) Di).
  { apply Rsum_nat_converges_of_pseries_dom with (/ d0) (sg - d0); [left; apply Rinv_0_lt_compat; exact Hd0 | exact Hsg_d0 |].
    intro k; eapply Rle_trans; [apply c_abs_components | apply Hder_dom]. }
  destruct HDr as [Dr HDr], HDi as [Di HDi].
  set (D := (Dr, Di)).
  assert (HD : c_lim (eta_deriv_partial (sg, t)) D).
  { unfold c_lim, eta_deriv_partial, c_sum_from1, D; simpl. split; intros eps Heps.
    - destruct (HDr eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj1 (c_sum_components _ n)); apply HN; exact Hn.
    - destruct (HDi eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj2 (c_sum_components _ n)); apply HN; exact Hn. }
  (* 2. Convergent dominating p-series at exponent sg - 3*d0 = 1 + d0 > 1 *)
  assert (HSp : exists Sp, Un_cv (Rsum_nat (radial_decay (sg - 3 * d0))) Sp).
  { apply Rsum_nat_converges_of_pseries_dom with 1 (sg - 3 * d0); [lra | exact Hsg_3d0 |].
    intro k. unfold radial_decay. rewrite Rabs_pos_eq by (left; apply exp_pos). lra. }
  destruct HSp as [Sp HSp].
  assert (HSp_nonneg : 0 <= Sp).
  { destruct (Rle_lt_dec 0 Sp) as [Hle | Hgt]; [exact Hle |].
    exfalso. destruct (HSp (- Sp / 2) ltac:(lra)) as [N HN].
    pose proof (HN N ltac:(lia)) as Hd. unfold R_dist in Hd. apply Rabs_def2 in Hd.
    assert (Hnn : forall m, 0 <= Rsum_nat (radial_decay (sg - 3 * d0)) m).
    { induction m as [| m' IHm]; cbn [Rsum_nat]; [lra |].
      assert (Hr0 : 0 <= radial_decay (sg - 3 * d0) m') by (unfold radial_decay; left; apply exp_pos).
      lra. }
    pose proof (Hnn N); lra. }
  set (K_s := 4 * Sp / (d0 * d0)).
  assert (HKs0 : 0 <= K_s).
  { unfold K_s, Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]. }
  exists E0, D, K_s.
  assert (Hquad : forall h Eh,
    c_abs h <= d0 ->
    c_lim (eta_partial (c_add (sg, t) h)) Eh ->
    c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= K_s * (c_abs h * c_abs h)).
  { intros [hr hi] Eh Hh HEh.
    assert (Hcabs_sq : c_abs (hr, hi) * c_abs (hr, hi) = hr * hr + hi * hi).
    { unfold c_abs, c_norm2; cbn [fst snd]. apply sqrt_def; nra. }
    (* Partial sum bound for every N *)
    assert (Hpart : forall N,
      Rabs (fst (c_sub (c_sub (eta_partial (sg + hr, t + hi) N) (eta_partial (sg, t) N))
                       (c_mul (eta_deriv_partial (sg, t) N) (hr, hi)))) <=
        (2 / (d0 * d0)) * (hr * hr + hi * hi) * Rsum_nat (radial_decay (sg - 3 * d0)) N /\
      Rabs (snd (c_sub (c_sub (eta_partial (sg + hr, t + hi) N) (eta_partial (sg, t) N))
                       (c_mul (eta_deriv_partial (sg, t) N) (hr, hi)))) <=
        (2 / (d0 * d0)) * (hr * hr + hi * hi) * Rsum_nat (radial_decay (sg - 3 * d0)) N).
    { induction N as [| k [IHr IHi]].
      - unfold eta_partial, eta_deriv_partial, c_sum_from1; cbn [c_sum Rsum_nat].
        unfold c_sub, c_mul, c_zero; simpl.
        replace (0 - 0 - (0 * hr - 0 * hi)) with 0 by ring.
        replace (0 - 0 - (0 * hi + 0 * hr)) with 0 by ring.
        rewrite Rabs_R0; lra.
      - unfold eta_partial, eta_deriv_partial, c_sum_from1 in *; cbn [c_sum Rsum_nat].
        replace (S k - 1)%nat with k by lia.
        destruct (nat_cpow_neg_taylor2 (S k) sg t hr hi d0 ltac:(lia) Hd0 Hh) as [Htr Hti].
        assert (HL2_bd :
          2 * (ln (INR (S k)) * ln (INR (S k))) * (hr * hr + hi * hi) *
            exp (- (sg - d0) * ln (INR (S k))) <=
          (2 / (d0 * d0)) * (hr * hr + hi * hi) * radial_decay (sg - 3 * d0) k).
        { assert (H1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
          assert (HL0 : 0 <= ln (INR (S k)))
            by (rewrite <- ln_1; destruct H1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
          pose proof (ln_le_exp_div_pos d0 (INR (S k)) Hd0 H1) as Hln.
          assert (Hsq : ln (INR (S k)) * ln (INR (S k)) <=
                        (exp (d0 * ln (INR (S k))) / d0) * (exp (d0 * ln (INR (S k))) / d0)) by nra.
          assert (Hmul : 2 * (ln (INR (S k)) * ln (INR (S k))) * (hr * hr + hi * hi) *
                           exp (- (sg - d0) * ln (INR (S k))) <=
                         2 * ((exp (d0 * ln (INR (S k))) / d0) * (exp (d0 * ln (INR (S k))) / d0)) *
                           (hr * hr + hi * hi) * exp (- (sg - d0) * ln (INR (S k)))).
          { apply Rmult_le_compat_r; [left; apply exp_pos |].
            apply Rmult_le_compat_r; [nra |].
            apply Rmult_le_compat_l; [lra | exact Hsq]. }
          eapply Rle_trans; [exact Hmul |].
          unfold radial_decay.
          replace (2 * (exp (d0 * ln (INR (S k))) / d0 * (exp (d0 * ln (INR (S k))) / d0)) *
                     (hr * hr + hi * hi) * exp (- (sg - d0) * ln (INR (S k))))
            with ((2 / (d0 * d0)) * (hr * hr + hi * hi) *
                  (exp (d0 * ln (INR (S k))) * exp (d0 * ln (INR (S k))) * exp (- (sg - d0) * ln (INR (S k)))))
            by (field; lra).
          rewrite <- !exp_plus.
          replace (d0 * ln (INR (S k)) + d0 * ln (INR (S k)) + - (sg - d0) * ln (INR (S k)))
            with (- (sg - 3 * d0) * ln (INR (S k))) by ring. lra. }
        assert (Hpow1 : Rabs (pow (- 1) k) = 1).
        { clear. induction k as [| m IH]; cbn [pow]; [apply Rabs_R1 |].
          rewrite Rabs_mult, IH. replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra); ring. }
        set (A_h := c_sum (fun m => c_scale (pow (- 1) (S m - 1)) (nat_cpow_neg (S m) (sg + hr, t + hi))) k) in *.
        set (A_0 := c_sum (fun m => c_scale (pow (- 1) (S m - 1)) (nat_cpow_neg (S m) (sg, t))) k) in *.
        set (A_d := c_sum (fun m => c_scale (pow (- 1) (S m) * ln (INR (S m))) (nat_cpow_neg (S m) (sg, t))) k) in *.
        set (zh := nat_cpow_neg (S k) (sg + hr, t + hi)) in *.
        set (z0 := nat_cpow_neg (S k) (sg, t)) in *.
        split.
        + replace (fst (c_sub (c_sub (c_add A_h (c_scale (pow (- 1) k) zh))
                                     (c_add A_0 (c_scale (pow (- 1) k) z0)))
                              (c_mul (c_add A_d (c_scale (pow (- 1) (S k) * ln (INR (S k))) z0)) (hr, hi))))
            with (fst (c_sub (c_sub A_h A_0) (c_mul A_d (hr, hi))) +
                  pow (- 1) k * fst (c_sub (c_sub zh z0) (c_mul (c_scale (- ln (INR (S k))) z0) (hr, hi))))
            by (destruct A_h, A_0, A_d, zh, z0; unfold c_add, c_sub, c_mul, c_scale; cbn [fst snd pow]; ring).
          eapply Rle_trans; [apply Rabs_triang |].
          rewrite Rabs_mult, Hpow1, Rmult_1_l. lra.
        + replace (snd (c_sub (c_sub (c_add A_h (c_scale (pow (- 1) k) zh))
                                     (c_add A_0 (c_scale (pow (- 1) k) z0)))
                              (c_mul (c_add A_d (c_scale (pow (- 1) (S k) * ln (INR (S k))) z0)) (hr, hi))))
            with (snd (c_sub (c_sub A_h A_0) (c_mul A_d (hr, hi))) +
                  pow (- 1) k * snd (c_sub (c_sub zh z0) (c_mul (c_scale (- ln (INR (S k))) z0) (hr, hi))))
            by (destruct A_h, A_0, A_d, zh, z0; unfold c_add, c_sub, c_mul, c_scale; cbn [fst snd pow]; ring).
          eapply Rle_trans; [apply Rabs_triang |].
          rewrite Rabs_mult, Hpow1, Rmult_1_l. lra. }
    (* Pass N -> inf on both components *)
    assert (Hlim_re :
      Un_cv (fun N => fst (c_sub (c_sub (eta_partial (sg + hr, t + hi) N) (eta_partial (sg, t) N))
                                 (c_mul (eta_deriv_partial (sg, t) N) (hr, hi))))
            (fst (c_sub (c_sub Eh E0) (c_mul D (hr, hi))))).
    { destruct HEh as [HEhr _], HE0 as [HE0r _], HD as [HDr_c HDi_c].
      unfold c_sub, c_mul; cbn [fst snd].
      apply CV_minus; [apply CV_minus; [exact HEhr | exact HE0r] |].
      apply CV_minus;
        [apply CV_mult; [exact HDr_c | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]
        | apply CV_mult; [exact HDi_c | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]]. }
    assert (Hlim_im :
      Un_cv (fun N => snd (c_sub (c_sub (eta_partial (sg + hr, t + hi) N) (eta_partial (sg, t) N))
                                 (c_mul (eta_deriv_partial (sg, t) N) (hr, hi))))
            (snd (c_sub (c_sub Eh E0) (c_mul D (hr, hi))))).
    { destruct HEh as [_ HEhi], HE0 as [_ HE0i], HD as [HDr_c HDi_c].
      unfold c_sub, c_mul; cbn [fst snd].
      apply CV_minus; [apply CV_minus; [exact HEhi | exact HE0i] |].
      apply CV_plus;
        [apply CV_mult; [exact HDr_c | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]
        | apply CV_mult; [exact HDi_c | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]]. }
    assert (Hlim_le : forall (u_n : nat -> R) (L_u : R),
      Un_cv u_n L_u ->
      (forall N, Rabs (u_n N) <= (2 / (d0 * d0)) * (hr * hr + hi * hi) * Rsum_nat (radial_decay (sg - 3 * d0)) N) ->
      Rabs L_u <= (2 / (d0 * d0)) * (hr * hr + hi * hi) * Sp).
    { intros u_n L_u Hcu Hbd.
      destruct (Rle_lt_dec (Rabs L_u) ((2 / (d0 * d0)) * (hr * hr + hi * hi) * Sp)) as [Hle | Hgt]; [exact Hle |].
      exfalso.
      set (gap := Rabs L_u - (2 / (d0 * d0)) * (hr * hr + hi * hi) * Sp).
      assert (Hgap : 0 < gap) by (unfold gap; lra).
      destruct (Hcu (gap / 2) ltac:(lra)) as [N1 HN1].
      set (C_f := (2 / (d0 * d0)) * (hr * hr + hi * hi) + 1).
      assert (HCf : 0 < C_f) by (unfold C_f, Rdiv; assert (0 < / (d0 * d0)) by (apply Rinv_0_lt_compat; nra); nra).
      destruct (HSp (gap / (2 * C_f)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2].
      set (n := Nat.max N1 N2).
      pose proof (HN1 n ltac:(unfold n; lia)) as H1.
      pose proof (HN2 n ltac:(unfold n; lia)) as H2.
      pose proof (Hbd n) as Hbn.
      unfold R_dist in H1, H2. apply Rabs_def2 in H1; apply Rabs_def2 in H2.
      assert (Habs_diff : Rabs L_u - Rabs (u_n n) <= Rabs (u_n n - L_u)).
      { pose proof (Rabs_triang_inv L_u (u_n n)) as Hti.
        rewrite <- Rabs_Ropp with (x := L_u - u_n n) in Hti.
        replace (- (L_u - u_n n)) with (u_n n - L_u) in Hti by ring. lra. }
      assert (Hmul2 : (2 / (d0 * d0)) * (hr * hr + hi * hi) * (Rsum_nat (radial_decay (sg - 3 * d0)) n - Sp) <= gap / 2).
      { assert (Hcoef : 0 <= (2 / (d0 * d0)) * (hr * hr + hi * hi))
          by (unfold Rdiv; assert (0 < / (d0 * d0)) by (apply Rinv_0_lt_compat; nra); nra).
        assert (Hlt_c : (2 / (d0 * d0)) * (hr * hr + hi * hi) < C_f) by (unfold C_f; lra).
        assert (Hstep : (2 / (d0 * d0)) * (hr * hr + hi * hi) * (Rsum_nat (radial_decay (sg - 3 * d0)) n - Sp) <=
                        C_f * (gap / (2 * C_f))).
        { destruct (Rle_lt_dec (Rsum_nat (radial_decay (sg - 3 * d0)) n - Sp) 0).
          - assert (0 <= C_f * (gap / (2 * C_f))) by (unfold Rdiv; assert (0 < / (2 * C_f)) by (apply Rinv_0_lt_compat; lra); nra). nra.
          - nra. }
        replace (C_f * (gap / (2 * C_f))) with (gap / 2) in Hstep by (field; lra).
        assert (H1abs : Rabs (u_n n - L_u) < gap / 2) by (apply Rabs_def1; lra).
      unfold gap in *; lra. }
      assert (H1abs : Rabs (u_n n - L_u) < gap / 2) by (apply Rabs_def1; lra).
      unfold gap in *; lra. }
    pose proof (Hlim_le _ _ Hlim_re (fun N => proj1 (Hpart N))) as Hre_bd.
    pose proof (Hlim_le _ _ Hlim_im (fun N => proj2 (Hpart N))) as Him_bd.
    set (W := c_sub (c_sub Eh E0) (c_mul D (hr, hi))) in *.
    assert (Hcabs_tri : c_abs W <= Rabs (fst W) + Rabs (snd W)).
    { destruct W as [wr wi]; unfold c_abs, c_norm2; cbn [fst snd].
      rewrite <- (sqrt_square (Rabs wr + Rabs wi))
        by (pose proof (Rabs_pos wr); pose proof (Rabs_pos wi); lra).
      apply sqrt_le_1_alt.
      pose proof (Rabs_pos wr); pose proof (Rabs_pos wi).
      pose proof (Rle_abs wr); pose proof (Rle_abs (- wr)).
      pose proof (Rle_abs wi); pose proof (Rle_abs (- wi)).
      rewrite !Rabs_Ropp in *; nra. }
    eapply Rle_trans; [exact Hcabs_tri |].
    rewrite Hcabs_sq. unfold K_s.
    replace (4 * Sp / (d0 * d0) * (hr * hr + hi * hi))
      with (2 * ((2 / (d0 * d0)) * (hr * hr + hi * hi) * Sp)) by (field; lra).
    lra. }
  split; [exact HE0 |].
  split; [exact HD |].
  split; [exact HKs0 |].
  split; [exact Hquad |].
  intros eps Heps.
  exists (Rmin d0 (eps / (K_s + 1))).
  split.
  - apply Rmin_pos; [exact Hd0 | apply Rdiv_lt_0_compat; lra].
  - intros h Eh Hh HEh.
    assert (Hh1 : c_abs h <= d0) by (eapply Rle_trans; [left; exact Hh | apply Rmin_l]).
    assert (Hh2 : c_abs h < eps / (K_s + 1)) by (eapply Rlt_le_trans; [exact Hh | apply Rmin_r]).
    pose proof (Hquad h Eh Hh1 HEh) as Hq.
    assert (Hh0 : 0 <= c_abs h) by (unfold c_abs; apply sqrt_pos).
    assert (HK_le : K_s * c_abs h <= eps).
    { apply (Rmult_le_reg_r (/ (K_s + 1))); [apply Rinv_0_lt_compat; lra |].
      replace (eps * / (K_s + 1)) with (eps / (K_s + 1)) by reflexivity.
      assert (H1 : K_s * c_abs h * / (K_s + 1) <= c_abs h).
      { replace (K_s * c_abs h * / (K_s + 1)) with ((K_s / (K_s + 1)) * c_abs h) by (field; lra).
        assert (Hfrac : K_s / (K_s + 1) <= 1).
        { apply (Rmult_le_reg_r (K_s + 1)); [lra |].
          replace (K_s / (K_s + 1) * (K_s + 1)) with K_s by (field; lra). lra. }
        nra. }
      lra. }
    eapply Rle_trans; [exact Hq | nra].
Qed.
