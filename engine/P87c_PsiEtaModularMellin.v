(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87c_PsiEtaModularMellin.v — Critical-Strip Mellin–Xi Identity (P87 series).

    Assembles the `(0, 1]` head integral (`mellin_psi_eta_head_0_1`) and the
    algebraic pole-term cancellation (`mellin_xi_algebraic_assembly`) with
    `P87c_PsiEtaModularScale` to prove the direct critical-strip identity:
      `int_0^infty psi_eta(t) * t^(s/2 - 1) dt = (1 - 2^(1-s)) * xi(s)`
    for `0 < Re(s) < 1`, without analytic continuation.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N07_ComplexLine
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P85m1_PsiEtaKernel P85m2_MellinEta
                        P87c_PsiEtaModularCore P87c_PsiEtaModularScale.

Open Scope R_scope.

(** `(0, 1]` half = `1/s + J2 - w2 * (J2 + K2)`. *)
Lemma mellin_psi_eta_head_0_1 : forall s J2
  (Hpr_K2r : Riemann_integrable (fun u => fst (psi_mellin_integrand (s_mirror s) u)) (/ 4) 1)
  (Hpr_K2i : Riemann_integrable (fun u => snd (psi_mellin_integrand (s_mirror s) u)) (/ 4) 1),
  0 < fst s < 1 ->
  improper_int_1_inf (fun t => fst (psi_mellin_integrand (s_mirror s) t)) (fst J2) ->
  improper_int_1_inf (fun t => snd (psi_mellin_integrand (s_mirror s) t)) (snd J2) ->
  let K2 := (RiemannInt Hpr_K2r, RiemannInt Hpr_K2i) in
  let w2 := c_scale 2 (nat_cpow_neg 2%nat s) in
  improper_int_0_1 (fun t => fst (mellin_psi_eta_integrand s t))
    (fst (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))) /\
  improper_int_0_1 (fun t => snd (mellin_psi_eta_integrand s t))
    (snd (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))).
Proof.
  intros [x y] J2 Hpr_K2r Hpr_K2i [Hx0 Hx1] HJ2r HJ2i K2 w2; cbn [fst snd] in Hx0, Hx1.
  set (s := (x, y)).
  change (x, y) with s in Hpr_K2r, Hpr_K2i, HJ2r, HJ2i, K2, w2.
  set (sm := s_mirror s).
  fold sm in Hpr_K2r, Hpr_K2i, HJ2r, HJ2i, K2.
  assert (HT1 : improper_int_0_1 (fun t => (1 / 2) * (fst (r_cpow t (s_half s)) / t)) (fst (c_inv s)) /\
                improper_int_0_1 (fun t => (1 / 2) * (snd (r_cpow t (s_half s)) / t)) (snd (c_inv s))).
  { pose proof (beta_integral_eval 0%nat (s_half s) ltac:(unfold s_half, s; cbn [fst]; lra)) as [Hbr Hbi].
    cbn [euler_inv_prod] in Hbr, Hbi.
    assert (Hinv_sh : c_scale (1 / 2) (c_inv (s_half s)) = c_inv s).
    { unfold c_scale, c_inv, c_norm2, s_half, s; cbn [fst snd].
      assert (Hn2 : 0 < x * x + y * y) by nra. f_equal; field; lra. }
    pose proof (improper_int_0_1_scale (1 / 2) _ _ Hbr) as Hbr'.
    pose proof (improper_int_0_1_scale (1 / 2) _ _ Hbi) as Hbi'.
    pose proof (f_equal fst Hinv_sh) as Hsr; pose proof (f_equal snd Hinv_sh) as Hsi; unfold c_scale in Hsr, Hsi; cbn [fst snd] in Hsr, Hsi.
    rewrite Hsr in Hbr'; rewrite Hsi in Hbi'.
    split.
    - eapply improper_int_0_1_ext; [| | exact Hbr'];
        [intros t _; cbn [pow]; ring
        | intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; apply continuity_pt_scal; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]].
    - eapply improper_int_0_1_ext; [| | exact Hbi'];
        [intros t _; cbn [pow]; ring
        | intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; apply continuity_pt_scal; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]]. }
  assert (Hsqrt_pos : forall t, 0 < t ->
    c_scale (/ sqrt t) (r_cpow t (s_half s)) = r_cpow (/ t) (s_half sm)).
  { intros t Ht. rewrite !r_cpow_cartesian. unfold c_scale, s_half, sm, s_mirror, s, u_not_sign; cbn [fst snd].
    rewrite ln_Rinv by exact Ht.
    rewrite (inv_sqrt_exp_ln t Ht).
    replace ((1 - x) / 2 * - ln t) with (- (1 / 2) * ln t + x / 2 * ln t) by lra.
    rewrite exp_plus. replace (- y / 2 * - ln t) with (y / 2 * ln t) by lra.
    f_equal; ring. }
  assert (HJ2r' : improper_int_1_inf (fun u => (psi_val u * fst (r_cpow u (s_half sm))) / u) (fst J2)).
  { apply (improper_int_1_inf_ext (fun u => fst (psi_mellin_integrand sm u)) _ _);
      [intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [fst]; field; lra
      | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_re_cont]; lra | apply continuity_pt_inv_pos; lra]]
      | exact HJ2r]. }
  assert (HJ2i' : improper_int_1_inf (fun u => (psi_val u * snd (r_cpow u (s_half sm))) / u) (snd J2)).
  { apply (improper_int_1_inf_ext (fun u => snd (psi_mellin_integrand sm u)) _ _);
      [intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [snd]; field; lra
      | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_im_cont]; lra | apply continuity_pt_inv_pos; lra]]
      | exact HJ2i]. }
  assert (HT2 : improper_int_0_1 (fun t => (psi_val (/ t) * fst (r_cpow (/ t) (s_half sm))) / t) (fst J2) /\
                improper_int_0_1 (fun t => (psi_val (/ t) * snd (r_cpow (/ t) (s_half sm))) / t) (snd J2)).
  { split.
    - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ t) * fst (r_cpow (/ t) (s_half sm))) (fst J2)
                      (fun t Ht => continuity_pt_mult _ _ t (continuity_pt_comp Rinv psi_val t (continuity_pt_inv_pos t Ht) (psi_val_cont (/ t) (Rinv_0_lt_compat t Ht)))
                                     (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_re_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
      eapply improper_int_1_inf_ext; [| | exact HJ2r'];
        [intros u Hu; rewrite Rinv_inv; reflexivity
        | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun v => psi_val (/ v)) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv psi_val (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply psi_val_cont; rewrite Rinv_inv; lra]] | apply (continuity_pt_comp Rinv (fun v => fst (r_cpow (/ v) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_re_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]]].
    - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ t) * snd (r_cpow (/ t) (s_half sm))) (snd J2)
                      (fun t Ht => continuity_pt_mult _ _ t (continuity_pt_comp Rinv psi_val t (continuity_pt_inv_pos t Ht) (psi_val_cont (/ t) (Rinv_0_lt_compat t Ht)))
                                     (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_im_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
      eapply improper_int_1_inf_ext; [| | exact HJ2i'];
        [intros u Hu; rewrite Rinv_inv; reflexivity
        | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun v => psi_val (/ v)) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv psi_val (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply psi_val_cont; rewrite Rinv_inv; lra]] | apply (continuity_pt_comp Rinv (fun v => snd (r_cpow (/ v) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_im_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]]]. }
  assert (Hpr_K2r' : Riemann_integrable (fun u => (psi_val u * fst (r_cpow u (s_half sm))) / u) (Rmin 1 (/ 4)) (Rmax 1 (/ 4))).
  { rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
    apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_re_cont]; lra | apply continuity_pt_inv_pos; lra]]. }
  assert (Hpr_K2i' : Riemann_integrable (fun u => (psi_val u * snd (r_cpow u (s_half sm))) / u) (Rmin 1 (/ 4)) (Rmax 1 (/ 4))).
  { rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
    apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_im_cont]; lra | apply continuity_pt_inv_pos; lra]]. }
  assert (HK2r_e : RiemannInt Hpr_K2r' = fst K2).
  { unfold K2; cbn [fst]. generalize Hpr_K2r'. rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
    intros p. apply RiemannInt_P18; [lra | intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [fst]; field; lra]. }
  assert (HK2i_e : RiemannInt Hpr_K2i' = snd K2).
  { unfold K2; cbn [snd]. generalize Hpr_K2i'. rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
    intros p. apply RiemannInt_P18; [lra | intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [snd]; field; lra]. }
  pose proof (improper_int_1_inf_scale_shift (/ 4) (fun u => psi_val u * fst (r_cpow u (s_half sm))) (fst J2) Hpr_K2r' ltac:(lra)
                (fun u Hu => continuity_pt_mult _ _ u (psi_val_cont u Hu) (r_cpow_re_cont (s_half sm) u Hu)) HJ2r') as Hsh2r.
  pose proof (improper_int_1_inf_scale_shift (/ 4) (fun u => psi_val u * snd (r_cpow u (s_half sm))) (snd J2) Hpr_K2i' ltac:(lra)
                (fun u Hu => continuity_pt_mult _ _ u (psi_val_cont u Hu) (r_cpow_im_cont (s_half sm) u Hu)) HJ2i') as Hsh2i.
  destruct (Rle_lt_dec (/ 4) 1) as [_ | H4]; [| lra].
  rewrite HK2r_e in Hsh2r; rewrite HK2i_e in Hsh2i.
  pose proof (improper_int_1_inf_cmul w2
                (fun v => ((psi_val (/ 4 * v) * fst (r_cpow (/ 4 * v) (s_half sm))) / v,
                           (psi_val (/ 4 * v) * snd (r_cpow (/ 4 * v) (s_half sm))) / v))
                (c_add J2 K2) (conj Hsh2r Hsh2i)) as [Hm2r Hm2i].
  assert (Hw2_sm : forall v, 0 < v -> c_mul w2 (r_cpow (/ 4 * v) (s_half sm)) = r_cpow v (s_half sm)).
  { intros v Hv. unfold w2. rewrite <- r_cpow_4_mirror_half, r_cpow_mul_base by lra. fold sm.
    replace (c_mul (r_cpow 4 (s_half sm)) (c_mul (r_cpow (/ 4) (s_half sm)) (r_cpow v (s_half sm))))
      with (c_mul (c_mul (r_cpow 4 (s_half sm)) (r_cpow (/ 4) (s_half sm))) (r_cpow v (s_half sm)))
      by (destruct (r_cpow 4 (s_half sm)), (r_cpow (/ 4) (s_half sm)), (r_cpow v (s_half sm)); unfold c_mul; simpl; f_equal; ring).
    replace (c_mul (r_cpow 4 (s_half sm)) (r_cpow (/ 4) (s_half sm)))
      with (r_cpow (4 * / 4) (s_half sm)) by (apply r_cpow_mul_base; lra).
    rewrite Rinv_r by lra. rewrite r_cpow_1.
    destruct (r_cpow v (s_half sm)); unfold c_mul, c_one; simpl; f_equal; ring. }
  assert (HT3_1inf :
    improper_int_1_inf (fun v => (psi_val (/ 4 * v) * fst (r_cpow v (s_half sm))) / v) (fst (c_mul w2 (c_add J2 K2))) /\
    improper_int_1_inf (fun v => (psi_val (/ 4 * v) * snd (r_cpow v (s_half sm))) / v) (snd (c_mul w2 (c_add J2 K2)))).
  { split.
    - eapply improper_int_1_inf_ext; [| | exact Hm2r].
      + intros v Hv. pose proof (f_equal fst (Hw2_sm v ltac:(lra))) as Hvr.
        unfold c_mul in Hvr |- *; cbn [fst snd] in *.
        replace (fst w2 * (psi_val (/ 4 * v) * fst (r_cpow (/ 4 * v) (s_half sm)) / v) -
                 snd w2 * (psi_val (/ 4 * v) * snd (r_cpow (/ 4 * v) (s_half sm)) / v))
          with ((psi_val (/ 4 * v) / v) * (fst w2 * fst (r_cpow (/ 4 * v) (s_half sm)) - snd w2 * snd (r_cpow (/ 4 * v) (s_half sm))))
          by (field; lra).
        rewrite Hvr. field; lra.
      + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros v Hv; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp (fun y0 => / 4 * y0) psi_val v); [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply psi_val_cont; lra] | apply r_cpow_re_cont; lra] | apply continuity_pt_inv_pos; lra]].
    - eapply improper_int_1_inf_ext; [| | exact Hm2i].
      + intros v Hv. pose proof (f_equal snd (Hw2_sm v ltac:(lra))) as Hvi.
        unfold c_mul in Hvi |- *; cbn [fst snd] in *.
        replace (fst w2 * (psi_val (/ 4 * v) * snd (r_cpow (/ 4 * v) (s_half sm)) / v) +
                 snd w2 * (psi_val (/ 4 * v) * fst (r_cpow (/ 4 * v) (s_half sm)) / v))
          with ((psi_val (/ 4 * v) / v) * (fst w2 * snd (r_cpow (/ 4 * v) (s_half sm)) + snd w2 * fst (r_cpow (/ 4 * v) (s_half sm))))
          by (field; lra).
        rewrite Hvi. field; lra.
      + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros v Hv; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp (fun y0 => / 4 * y0) psi_val v); [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply psi_val_cont; lra] | apply r_cpow_im_cont; lra] | apply continuity_pt_inv_pos; lra]]. }
  assert (HT3 : improper_int_0_1 (fun t => (psi_val (/ (4 * t)) * fst (r_cpow (/ t) (s_half sm))) / t) (fst (c_mul w2 (c_add J2 K2))) /\
                improper_int_0_1 (fun t => (psi_val (/ (4 * t)) * snd (r_cpow (/ t) (s_half sm))) / t) (snd (c_mul w2 (c_add J2 K2)))).
  { assert (Hcont_p4 : forall t, 0 < t -> continuity_pt (fun y0 => psi_val (/ (4 * y0))) t).
    { intros t Ht. apply (continuity_pt_comp (fun y0 => / (4 * y0)) psi_val t).
      - apply (continuity_pt_comp (fun y0 => 4 * y0) Rinv t);
          [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply continuity_pt_inv_pos; lra].
      - apply psi_val_cont; apply Rinv_0_lt_compat; lra. }
    split.
    - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ (4 * t)) * fst (r_cpow (/ t) (s_half sm))) _
                      (fun t Ht => continuity_pt_mult _ _ t (Hcont_p4 t Ht)
                                     (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_re_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
      eapply improper_int_1_inf_ext; [| | exact (proj1 HT3_1inf)].
      + intros u Hu. replace (/ (4 * / u)) with (/ 4 * u) by (field; lra). rewrite Rinv_inv. reflexivity.
      + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun y0 => psi_val (/ (4 * y0))) u); [apply continuity_pt_inv_pos; lra | apply Hcont_p4; apply Rinv_0_lt_compat; lra] | apply (continuity_pt_comp Rinv (fun y0 => fst (r_cpow (/ y0) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_re_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]].
    - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ (4 * t)) * snd (r_cpow (/ t) (s_half sm))) _
                      (fun t Ht => continuity_pt_mult _ _ t (Hcont_p4 t Ht)
                                     (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_im_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
      eapply improper_int_1_inf_ext; [| | exact (proj2 HT3_1inf)].
      + intros u Hu. replace (/ (4 * / u)) with (/ 4 * u) by (field; lra). rewrite Rinv_inv. reflexivity.
      + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun y0 => psi_val (/ (4 * y0))) u); [apply continuity_pt_inv_pos; lra | apply Hcont_p4; apply Rinv_0_lt_compat; lra] | apply (continuity_pt_comp Rinv (fun y0 => snd (r_cpow (/ y0) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_im_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]]. }
  pose proof (improper_int_0_1_add _ _ _ _ (proj1 HT1)
                (improper_int_0_1_add _ _ _ _ (proj1 HT2) (improper_int_0_1_scale (- 1) _ _ (proj1 HT3)))) as H0r.
  pose proof (improper_int_0_1_add _ _ _ _ (proj2 HT1)
                (improper_int_0_1_add _ _ _ _ (proj2 HT2) (improper_int_0_1_scale (- 1) _ _ (proj2 HT3)))) as H0i.
  replace (fst (c_inv s) + (fst J2 + - 1 * fst (c_mul w2 (c_add J2 K2))))
    with (fst (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))) in H0r by (unfold c_add, c_sub; cbn [fst]; ring).
  replace (snd (c_inv s) + (snd J2 + - 1 * snd (c_mul w2 (c_add J2 K2))))
    with (snd (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))) in H0i by (unfold c_add, c_sub; cbn [snd]; ring).
  split.
  - eapply improper_int_0_1_ext; [| | exact H0r].
    + intros t Ht. unfold mellin_psi_eta_integrand, c_scale; cbn [fst].
      rewrite (psi_eta_modular t (proj1 Ht)).
      pose proof (f_equal fst (Hsqrt_pos t (proj1 Ht))) as Hsr; unfold c_scale in Hsr; cbn [fst] in Hsr.
      pose proof (sqrt_lt_R0 t (proj1 Ht)).
      replace ((1 / 2 + / sqrt t * (psi_val (/ t) - psi_val (/ (4 * t)))) / t * fst (r_cpow t (s_half s)))
        with (1 / 2 * (fst (r_cpow t (s_half s)) / t) +
              ((psi_val (/ t) * (/ sqrt t * fst (r_cpow t (s_half s)))) / t +
               - 1 * ((psi_val (/ (4 * t)) * (/ sqrt t * fst (r_cpow t (s_half s)))) / t))) by (field; split; lra).
      rewrite Hsr. reflexivity.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj1 (mellin_psi_eta_cont s t ltac:(lra)))].
  - eapply improper_int_0_1_ext; [| | exact H0i].
    + intros t Ht. unfold mellin_psi_eta_integrand, c_scale; cbn [snd].
      rewrite (psi_eta_modular t (proj1 Ht)).
      pose proof (f_equal snd (Hsqrt_pos t (proj1 Ht))) as Hsi; unfold c_scale in Hsi; cbn [snd] in Hsi.
      pose proof (sqrt_lt_R0 t (proj1 Ht)).
      replace ((1 / 2 + / sqrt t * (psi_val (/ t) - psi_val (/ (4 * t)))) / t * snd (r_cpow t (s_half s)))
        with (1 / 2 * (snd (r_cpow t (s_half s)) / t) +
              ((psi_val (/ t) * (/ sqrt t * snd (r_cpow t (s_half s)))) / t +
               - 1 * ((psi_val (/ (4 * t)) * (/ sqrt t * snd (r_cpow t (s_half s)))) / t))) by (field; split; lra).
      rewrite Hsi. reflexivity.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj2 (mellin_psi_eta_cont s t ltac:(lra)))].
Qed.

(** Algebraic assembly: `(0, 1] + [1, infty) = (1 - w2) * X`. *)
Lemma mellin_xi_algebraic_assembly : forall s X J1 J2 K1 K2,
  0 < fst s < 1 ->
  X = c_add (xi_pole_term s) (c_add J1 J2) ->
  K2 = c_add K1 (c_sub (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one))
                       (c_mul (c_inv (s_mirror s)) (c_sub c_one (r_cpow 2 (c_sub s c_one))))) ->
  let w2 := c_scale 2 (nat_cpow_neg 2%nat s) in
  c_add (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))
        (c_sub J1 (c_mul w2 (c_sub J1 K1))) =
  c_mul (eta_factor s) X.
Proof.
  intros [x y] X J1 J2 K1 K2 [Hx0 Hx1] HX_eq HK2_eq w2; cbn [fst snd] in Hx0, Hx1.
  set (s := (x, y)).
  change (x, y) with s in HX_eq, HK2_eq, w2.
  set (sm := s_mirror s).
  fold sm in HK2_eq.
  rewrite HX_eq, HK2_eq. unfold eta_factor. fold w2.
  assert (Hw2_2s : c_mul w2 (r_cpow 2 s) = (2, 0)).
  { unfold w2. rewrite <- r_cpow_nat_neg by lia.
    replace (INR 2) with 2 by (simpl; ring).
    rewrite c_scale_mul_l, <- r_cpow_add_exp.
    replace (c_add (- fst s, - snd s) s) with c_zero
      by (destruct s; unfold c_add, c_zero; simpl; f_equal; ring).
    replace (r_cpow 2 c_zero) with c_one
      by (rewrite r_cpow_cartesian; unfold c_zero, c_one; cbn [fst snd]; rewrite !Rmult_0_l, exp_0, cos_0, sin_0; f_equal; ring).
    unfold c_scale, c_one; simpl; f_equal; ring. }
  assert (Hw2_2sm1 : c_mul w2 (r_cpow 2 (c_sub s c_one)) = c_one).
  { replace (c_sub s c_one) with (c_add s (- 1, 0))
      by (destruct s; unfold c_sub, c_add, c_one; simpl; f_equal; ring).
    rewrite r_cpow_add_exp.
    replace (c_mul w2 (c_mul (r_cpow 2 s) (r_cpow 2 (- 1, 0))))
      with (c_mul (c_mul w2 (r_cpow 2 s)) (r_cpow 2 (- 1, 0)))
      by (destruct w2, (r_cpow 2 s), (r_cpow 2 (- 1, 0)); unfold c_mul; simpl; f_equal; ring).
    rewrite Hw2_2s, r_cpow_cartesian; cbn [fst snd].
    rewrite Rmult_0_l, cos_0, sin_0.
    replace (- 1 * ln 2) with (- ln 2) by ring. rewrite exp_Ropp, exp_ln by lra.
    unfold c_mul, c_one; simpl; f_equal; field. }
  assert (Hpole_sum : c_add (c_inv s) (c_inv sm) = c_scale (- 1) (xi_pole_term s)).
  { unfold xi_pole_term, sm, s_mirror, s, u_not_sign, c_add, c_inv, c_mul, c_sub, c_one, c_scale, c_norm2; cbn [fst snd].
    assert (H1 : 0 < x * x + y * y) by nra.
    assert (H2 : 0 < (1 - x) * (1 - x) + - y * - y) by nra.
    assert (H3 : 0 < (x * (x - 1) - y * (y - 0)) * (x * (x - 1) - y * (y - 0)) +
                     (x * (y - 0) + y * (x - 1)) * (x * (y - 0) + y * (x - 1))).
    { replace ((x * (x - 1) - y * (y - 0)) * (x * (x - 1) - y * (y - 0)) +
               (x * (y - 0) + y * (x - 1)) * (x * (y - 0) + y * (x - 1)))
        with ((x * x + y * y) * ((1 - x) * (1 - x) + (- y) * (- y))) by ring. nra. }
    f_equal; field; repeat split; lra. }
  assert (Hpole_eq :
    c_sub (c_inv s)
          (c_mul w2 (c_sub (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one))
                           (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one)))))) =
    c_mul (c_sub c_one w2) (xi_pole_term s)).
  { assert (H_a : c_mul w2 (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)) =
                  c_mul (c_inv s) (c_sub (2, 0) w2)).
    { rewrite <- Hw2_2s.
      destruct w2, (c_inv s), (r_cpow 2 s); unfold c_mul, c_sub, c_one; simpl; f_equal; ring. }
    assert (H_b : c_mul w2 (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one)))) =
                  c_mul (c_inv sm) (c_sub w2 c_one)).
    { rewrite <- Hw2_2sm1 at 3.
      destruct w2, (c_inv sm), (r_cpow 2 (c_sub s c_one)); unfold c_mul, c_sub, c_one; simpl; f_equal; ring. }
    assert (Hdist : forall a b c, c_mul a (c_sub b c) = c_sub (c_mul a b) (c_mul a c))
      by (intros [a1 a2] [b1 b2] [c1 c2]; unfold c_mul, c_sub; simpl; f_equal; ring).
    rewrite Hdist, H_a, H_b.
    assert (Hfac : c_sub (c_inv s) (c_sub (c_mul (c_inv s) (c_sub (2, 0) w2)) (c_mul (c_inv sm) (c_sub w2 c_one))) =
                   c_mul (c_sub w2 c_one) (c_add (c_inv s) (c_inv sm)))
      by (destruct w2, (c_inv s), (c_inv sm); unfold c_mul, c_add, c_sub, c_one; simpl; f_equal; ring).
    rewrite Hfac, Hpole_sum.
    destruct w2, (xi_pole_term s); unfold c_mul, c_sub, c_one, c_scale; simpl; f_equal; ring. }
  set (P1 := c_sub (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one))
                   (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one))))).
  fold P1 in Hpole_eq.
  assert (Hrew :
    c_add (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 (c_add K1 P1)))))
          (c_sub J1 (c_mul w2 (c_sub J1 K1))) =
    c_add (c_sub (c_inv s) (c_mul w2 P1)) (c_mul (c_sub c_one w2) (c_add J1 J2)))
    by (destruct (c_inv s), J1, J2, w2, K1, P1; unfold c_add, c_sub, c_mul, c_one; simpl; f_equal; ring).
  rewrite Hrew, Hpole_eq.
  destruct (c_sub c_one w2), (xi_pole_term s), (c_add J1 J2); unfold c_add, c_mul; simpl; f_equal; ring.
Qed.

(** Direct critical-strip Mellin–Xi identity (no analytic continuation needed!):
    `int_0^infty psi_eta(t) * t^(s/2 - 1) dt = (1 - 2^(1-s)) * xi(s)` for `0 < Re(s) < 1`. *)
Theorem mellin_psi_eta_eq_xi : forall s X,
  0 < fst s < 1 ->
  xi_spec s X ->
  c_improper_int_pos (mellin_psi_eta_integrand s) (c_mul (eta_factor s) X).
Proof.
  intros s X Hs HX.
  set (sm := s_mirror s).
  destruct (psi_mellin_1_inf_exists s) as [J1 [HJ1r HJ1i]].
  destruct (psi_mellin_1_inf_exists sm) as [J2 [HJ2r HJ2i]].
  assert (HX_eq : X = c_add (xi_pole_term s) (c_add J1 J2)).
  { apply (xi_unique s X _ HX).
    exists (c_add J1 J2). split; [| split; [| reflexivity]];
      apply improper_int_1_inf_add; assumption. }
  assert (Hpr_K1r : Riemann_integrable (fun u => fst (psi_mellin_integrand s u)) 1 4)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj1 (psi_mellin_cont s u ltac:(lra)))]).
  assert (Hpr_K1i : Riemann_integrable (fun u => snd (psi_mellin_integrand s u)) 1 4)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj2 (psi_mellin_cont s u ltac:(lra)))]).
  assert (Hpr_K2r : Riemann_integrable (fun u => fst (psi_mellin_integrand sm u)) (/ 4) 1)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj1 (psi_mellin_cont sm u ltac:(lra)))]).
  assert (Hpr_K2i : Riemann_integrable (fun u => snd (psi_mellin_integrand sm u)) (/ 4) 1)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj2 (psi_mellin_cont sm u ltac:(lra)))]).
  set (K1 := (RiemannInt Hpr_K1r, RiemannInt Hpr_K1i)).
  set (K2 := (RiemannInt Hpr_K2r, RiemannInt Hpr_K2i)).
  set (w2 := c_scale 2 (nat_cpow_neg 2%nat s)).
  pose proof (mellin_finite_modular_rel s Hpr_K1r Hpr_K1i Hpr_K2r Hpr_K2i Hs) as HK2_eq.
  pose proof (mellin_psi_eta_tail_1_inf s J1 Hpr_K1r Hpr_K1i HJ1r HJ1i) as H_1_inf.
  pose proof (mellin_psi_eta_head_0_1 s J2 Hpr_K2r Hpr_K2i Hs HJ2r HJ2i) as H_0_1.
  pose proof (mellin_xi_algebraic_assembly s X J1 J2 K1 K2 Hs HX_eq HK2_eq) as Halg.
  cbn zeta in H_1_inf, H_0_1, Halg.
  fold K1 K2 w2 in H_1_inf, H_0_1, Halg.
  rewrite <- Halg.
  split;
    [exists (fst (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))),
            (fst (c_sub J1 (c_mul w2 (c_sub J1 K1))));
     split; [exact (proj1 H_0_1) | split; [exact (proj1 H_1_inf) | unfold c_add; cbn [fst]; reflexivity]]
    | exists (snd (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))),
             (snd (c_sub J1 (c_mul w2 (c_sub J1 K1))));
      split; [exact (proj2 H_0_1) | split; [exact (proj2 H_1_inf) | unfold c_add; cbn [snd]; reflexivity]]].
Qed.
