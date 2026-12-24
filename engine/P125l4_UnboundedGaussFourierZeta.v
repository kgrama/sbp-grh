(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125l4_UnboundedGaussFourierZeta.v — Unbounded Improper Gaussian Fourier
 *   Transform on (-inf, +inf), Wavy-Plane Unification ([zeta], [L(zeta(sigma), chi)]),
 *   and Critical-Line Parseval Divergence ([sigma = 1/2]).
 *
 *  Part 4 of the unbounded wavy-plane FFT suite ([P125l1]–[P125l4]).
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N09b_RiemannCalculusLine
                        N11_GaussianLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P85g_FourierIntegral
                        P87k_DirichletCylinderL
                        P125j_ZetaSubstitutedDirichletL
                        P125k_ComplexFftWavyPlane
                        P125l1_UnboundedDirichletCore
                        P125l2_UnboundedFftTower
                        P125l3_UnboundedBohrFourier.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. UNBOUNDED IMPROPER GAUSSIAN FOURIER TRANSFORM ON (-inf, +inf)          *)
(** ========================================================================= *)

Lemma continuity_gauss_mul : forall a (f : R -> R),
  0 < a -> continuity f -> continuity (fun t => gauss_kernel a t * f t).
Proof.
  intros a f _ Hf x.
  exact (continuity_pt_mult _ _ x
    (derivable_continuous_pt _ x (exist _ _ (gauss_kernel_deriv a x))) (Hf x)).
Qed.

Lemma continuity_gauss_mode : forall a sg n xi,
  0 < a ->
  continuity (fun t => gauss_kernel a t * fst (c_mul (nat_cpow_neg n (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) /\
  continuity (fun t => gauss_kernel a t * snd (c_mul (nat_cpow_neg n (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))).
Proof.
  intros a sg n xi Ha.
  destruct (continuity_dirichlet_term c_one n sg) as [Hr0 Hi0].
  assert (H1 : forall t, c_mul c_one (nat_cpow_neg n (sg, t)) = nat_cpow_neg n (sg, t))
    by (intro t; destruct (nat_cpow_neg n (sg, t)); unfold c_mul, c_one; cbn [fst snd]; f_equal; ring).
  assert (Hr : continuity (fun t => fst (nat_cpow_neg n (sg, t))))
    by (intro x; exact (continuity_pt_eq _ _ x (fun t => f_equal fst (eq_sym (H1 t))) (Hr0 x))).
  assert (Hi : continuity (fun t => snd (nat_cpow_neg n (sg, t))))
    by (intro x; exact (continuity_pt_eq _ _ x (fun t => f_equal snd (eq_sym (H1 t))) (Hi0 x))).
  destruct (continuity_c_mul_exp (fun t => nat_cpow_neg n (sg, t)) (- 2 * PI * xi) Hr Hi) as [Hmr Hmi].
  split; apply continuity_gauss_mul; assumption.
Qed.

Lemma continuity_gauss_chi_mode : forall a chi sg xi k,
  0 < a ->
  continuity (fun t => gauss_kernel a t * fst (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) /\
  continuity (fun t => gauss_kernel a t * snd (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))).
Proof.
  intros a chi sg xi k Ha.
  destruct (continuity_bohr_term chi sg (- 2 * PI * xi) k) as [Hr Hi].
  split; apply continuity_gauss_mul; assumption.
Qed.

Lemma continuity_gauss_L : forall M chi Hchi sg Hsg a xi,
  0 < a ->
  let h := fun t => c_scale (gauss_kernel a t)
                    (c_mul (dirichlet_L_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
  continuity (fun t => fst (h t)) /\ continuity (fun t => snd (h t)).
Proof.
  intros M chi Hchi sg Hsg a xi Ha h.
  destruct (continuity_bohr_L M chi Hchi sg Hsg (- 2 * PI * xi)) as [Hr Hi].
  split; apply continuity_gauss_mul; assumption.
Qed.

Lemma gauss_fourier_sin_improper_zero : forall a xi,
  0 < a ->
  let Hf := fun N : nat => @continuity_implies_RiemannInt (gauss_fourier_sin a xi) (- INR N) (INR N)
    ltac:(pose proof (pos_INR N); lra)
    (fun x _ => continuity_pt_mult _ _ x
      (derivable_continuous_pt _ x (exist _ _ (gauss_kernel_deriv a x)))
      (continuity_pt_lin_sin (2 * PI * xi) x)) in
  improper_int_R (gauss_fourier_sin a xi) Hf 0.
Proof.
  intros a xi _ Hf eps Heps; exists 0%nat; intros N _.
  unfold R_dist; rewrite Rminus_0_r.
  rewrite (RiemannInt_odd _ (INR N) (Hf N) (pos_INR N)
    (gauss_fourier_sin_odd a xi)
    (fun x _ => continuity_pt_mult _ _ x
      (derivable_continuous_pt _ x (exist _ _ (gauss_kernel_deriv a x)))
      (continuity_pt_lin_sin (2 * PI * xi) x))).
  rewrite Rabs_R0; exact Heps.
Qed.

Lemma gauss_kernel_int_le : forall a N,
  0 < a ->
  RiemannInt (gauss_fourier_cos_integrable a 0 (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)) <= / sqrt a.
Proof.
  intros a N Ha.
  set (pr := fun M : nat => gauss_fourier_cos_integrable a 0 (- INR M) (INR M) ltac:(pose proof (pos_INR M); lra)).
  assert (Hgrow : forall M1 M2, (M1 <= M2)%nat -> RiemannInt (pr M1) <= RiemannInt (pr M2)).
  { intros M1 M2 HM.
    assert (Hl : Riemann_integrable (gauss_fourier_cos a 0) (- INR M2) (- INR M1))
      by (apply gauss_fourier_cos_integrable; pose proof (le_INR _ _ HM); lra).
    assert (Hr : Riemann_integrable (gauss_fourier_cos a 0) (INR M1) (INR M2))
      by (apply gauss_fourier_cos_integrable; pose proof (le_INR _ _ HM); lra).
    assert (Hm : Riemann_integrable (gauss_fourier_cos a 0) (- INR M2) (INR M1))
      by (apply gauss_fourier_cos_integrable; pose proof (pos_INR M1); pose proof (le_INR _ _ HM); lra).
    assert (H1 := RiemannInt_P26 Hl (pr M1) Hm).
    assert (H2 := RiemannInt_P26 Hm Hr (pr M2)).
    assert (Hnn_l : 0 <= RiemannInt Hl).
    { pose proof (RiemannInt_P19 (RiemannInt_P14 (- INR M2) (- INR M1) 0) Hl ltac:(pose proof (le_INR _ _ HM); lra)
        (fun x _ => ltac:(unfold fct_cte, gauss_fourier_cos; replace (2 * PI * 0 * x) with 0 by ring; rewrite cos_0, Rmult_1_r; apply gauss_kernel_nonneg))) as HH.
      rewrite RiemannInt_P15 in HH; lra. }
    assert (Hnn_r : 0 <= RiemannInt Hr).
    { pose proof (RiemannInt_P19 (RiemannInt_P14 (INR M1) (INR M2) 0) Hr ltac:(pose proof (le_INR _ _ HM); lra)
        (fun x _ => ltac:(unfold fct_cte, gauss_fourier_cos; replace (2 * PI * 0 * x) with 0 by ring; rewrite cos_0, Rmult_1_r; apply gauss_kernel_nonneg))) as HH.
      rewrite RiemannInt_P15 in HH; lra. }
    lra. }
  pose proof (gauss_fourier_transform a 0 Ha) as Hlim.
  replace (gauss_kernel (/ a) 0) with 1 in Hlim by (unfold gauss_kernel; replace (- PI * / a * 0 * 0) with 0 by ring; symmetry; apply exp_0).
  rewrite Rmult_1_r in Hlim.
  destruct (Rle_or_lt (RiemannInt (pr N)) (/ sqrt a)) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  cbn zeta in Hlim.
  destruct (Hlim ((RiemannInt (pr N) - / sqrt a) / 2) ltac:(lra)) as [M HM].
  pose proof (Hgrow N (Nat.max N M) (Nat.le_max_l _ _)).
  pose proof (HM (Nat.max N M) (Nat.le_max_r _ _)) as Hd; unfold R_dist in Hd.
  match type of Hd with Rabs (RiemannInt ?p - _) < _ => rewrite (RiemannInt_P5 p (pr (Nat.max N M))) in Hd end.
  pose proof (Rle_abs (RiemannInt (pr (Nat.max N M)) - / sqrt a)); lra.
Qed.

Theorem unbounded_gauss_fourier_dirichlet_mode : forall a sg n xi (Ha : 0 < a), (1 <= n)%nat ->
  let g_re := fun t => gauss_kernel a t * fst (c_mul (nat_cpow_neg n (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
  let g_im := fun t => gauss_kernel a t * snd (c_mul (nat_cpow_neg n (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
  let Hf_re := fun N : nat => @continuity_implies_RiemannInt g_re (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
    (fun x _ => proj1 (continuity_gauss_mode a sg n xi Ha) x) in
  let Hf_im := fun N : nat => @continuity_implies_RiemannInt g_im (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
    (fun x _ => proj2 (continuity_gauss_mode a sg n xi Ha) x) in
  improper_int_R g_re Hf_re (exp (- sg * ln (INR n)) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR n) / (2 * PI)))) /\
  improper_int_R g_im Hf_im 0.
Proof.
  intros a sg n xi Ha _ g_re g_im Hf_re Hf_im.
  set (xi' := xi + ln (INR n) / (2 * PI)).
  set (amp := exp (- sg * ln (INR n))).
  pose proof PI_RGT_0.
  assert (Hre_eq : forall t, g_re t = amp * gauss_fourier_cos a xi' t).
  { intro t; unfold g_re, amp, xi', gauss_fourier_cos, nat_cpow_neg; rewrite !c_exp_cyl_eval, exp_0, !Rmult_1_l; unfold c_mul; cbn [fst snd].
    replace (exp (- sg * ln (INR n)) * cos (- t * ln (INR n)) * cos (- 2 * PI * xi * t) -
             exp (- sg * ln (INR n)) * sin (- t * ln (INR n)) * sin (- 2 * PI * xi * t))
      with (exp (- sg * ln (INR n)) * cos (- t * ln (INR n) + (- 2 * PI * xi * t))) by (rewrite cos_plus; ring).
    replace (- t * ln (INR n) + - 2 * PI * xi * t) with (- (2 * PI * (xi + ln (INR n) / (2 * PI)) * t)) by (field; lra).
    rewrite cos_neg; ring. }
  assert (Him_eq : forall t, g_im t = - amp * gauss_fourier_sin a xi' t).
  { intro t; unfold g_im, amp, xi', gauss_fourier_sin, nat_cpow_neg; rewrite !c_exp_cyl_eval, exp_0, !Rmult_1_l; unfold c_mul; cbn [fst snd].
    replace (exp (- sg * ln (INR n)) * cos (- t * ln (INR n)) * sin (- 2 * PI * xi * t) +
             exp (- sg * ln (INR n)) * sin (- t * ln (INR n)) * cos (- 2 * PI * xi * t))
      with (exp (- sg * ln (INR n)) * sin (- t * ln (INR n) + (- 2 * PI * xi * t))) by (rewrite sin_plus; ring).
    replace (- t * ln (INR n) + - 2 * PI * xi * t) with (- (2 * PI * (xi + ln (INR n) / (2 * PI)) * t)) by (field; lra).
    rewrite sin_neg; ring. }
  split.
  - pose proof (CV_mult _ _ _ _ (CV_const amp) (gauss_fourier_transform a xi' Ha)) as Hlim.
    intros eps Heps; destruct (Hlim eps Heps) as [N0 HN0]; exists N0; intros N HN.
    assert (pr_c := gauss_fourier_cos_integrable a xi' (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)).
    assert (pr_s : Riemann_integrable (fun t => 0 + amp * gauss_fourier_cos a xi' t) (- INR N) (INR N))
      by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr_c]).
    assert (Heq : RiemannInt (Hf_re N) = amp * RiemannInt pr_c).
    { transitivity (RiemannInt pr_s);
        [exact (RiemannInt_P18 (Hf_re N) pr_s ltac:(pose proof (pos_INR N); lra) (fun x _ => ltac:(rewrite Hre_eq; ring))) |].
      pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) pr_c pr_s) as HA; rewrite RiemannInt_P15 in HA; unfold fct_cte in *; lra. }
    rewrite Heq; pose proof (HN0 N HN) as Hn0;
    match type of Hn0 with Rdist (_ * RiemannInt ?p) _ < _ => rewrite (RiemannInt_P5 pr_c p); exact Hn0 end.
  - intros eps Heps; exists 0%nat; intros N _; unfold R_dist; rewrite Rminus_0_r.
    rewrite (RiemannInt_odd g_im (INR N) (Hf_im N) (pos_INR N)
      (fun x => ltac:(rewrite !Him_eq, gauss_fourier_sin_odd; ring))
      (fun x _ => proj2 (continuity_gauss_mode a sg n xi Ha) x)).
    rewrite Rabs_R0; exact Heps.
Qed.

Theorem unbounded_gauss_fourier_L_improper : forall M chi Hchi sg Hsg a xi (Ha : 0 < a),
  let g_spec := fun k =>
    c_scale (exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))))
            (cyl_decode (chi (S k))) in
  let h := fun t => c_scale (gauss_kernel a t)
                    (c_mul (dirichlet_L_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
  let Hf_re := fun N : nat => @continuity_implies_RiemannInt (fun t => fst (h t)) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
    (fun x _ => proj1 (continuity_gauss_L M chi Hchi sg Hsg a xi Ha) x) in
  let Hf_im := fun N : nat => @continuity_implies_RiemannInt (fun t => snd (h t)) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
    (fun x _ => proj2 (continuity_gauss_L M chi Hchi sg Hsg a xi Ha) x) in
  exists G : C,
    c_lim (c_sum g_spec) G /\
    improper_int_R (fun t => fst (h t)) Hf_re (fst G) /\
    improper_int_R (fun t => snd (h t)) Hf_im (snd G).
Proof.
  intros M chi Hchi sg Hsg a xi Ha g_spec h Hf_re Hf_im.
  assert (Hsqa : 0 < sqrt a) by (apply sqrt_lt_R0; exact Ha).
  assert (Hspec_conv : exists G : C, c_lim (c_sum g_spec) G).
  { assert (Hdom : forall k, c_abs (g_spec k) <= (/ sqrt a) * radial_decay sg k).
    { intro k; unfold g_spec.
      assert (Hsc_nn : 0 <= exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))))
        by (apply Rmult_le_pos; [left; apply exp_pos | apply Rmult_le_pos; [left; apply Rinv_0_lt_compat; exact Hsqa | apply gauss_kernel_nonneg]]).
      assert (Hsc_abs : c_abs (c_scale (exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)))) (cyl_decode (chi (S k)))) =
                        exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))) * c_abs (cyl_decode (chi (S k)))).
      { set (sc := exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)))).
        destruct (cyl_decode (chi (S k))); unfold c_abs, c_norm2, c_scale; cbn [fst snd].
        replace (sc * r * (sc * r) + sc * r0 * (sc * r0)) with ((sc * sc) * (r * r + r0 * r0)) by ring.
        rewrite sqrt_mult by nra; rewrite sqrt_square by exact Hsc_nn; reflexivity. }
      rewrite Hsc_abs.
      assert (Hg_le1 : gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)) <= 1).
      { unfold gauss_kernel; rewrite <- exp_0.
        pose proof PI_RGT_0; assert (Hia : 0 < / a) by (apply Rinv_0_lt_compat; exact Ha).
        set (u := xi + ln (INR (S k)) / (2 * PI)).
        destruct (Req_dec u 0) as [Hu0 | Hnz];
          [rewrite Hu0; replace (- PI * / a * 0 * 0) with 0 by ring; rewrite exp_0; lra |].
        left; apply exp_increasing.
        assert (Huu : 0 < u * u) by (destruct (Rtotal_order u 0) as [Hlt | [Heq | Hgt]]; [nra | contradiction | nra]).
        assert (Hpi : 0 < PI * / a) by (apply Rmult_lt_0_compat; lra).
        pose proof (Rmult_lt_0_compat _ _ Hpi Huu); lra. }
      pose proof (cyl_unit_or_zero_abs_le_1 (chi (S k)) (dchi_unit M chi Hchi (S k))).
      pose proof (gauss_kernel_nonneg (/ a) (xi + ln (INR (S k)) / (2 * PI))).
      pose proof (exp_pos (- sg * ln (INR (S k)))).
      assert (0 < / sqrt a) by (apply Rinv_0_lt_compat; exact Hsqa).
      unfold radial_decay.
      pose proof (c_abs_nonneg (cyl_decode (chi (S k)))).
      assert (Hprod_le1 : gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)) * c_abs (cyl_decode (chi (S k))) <= 1)
        by nra.
      assert (Hpos_e : 0 <= exp (- sg * ln (INR (S k))) * / sqrt a) by (apply Rmult_le_pos; lra).
      replace (exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))) * c_abs (cyl_decode (chi (S k))))
        with ((exp (- sg * ln (INR (S k))) * / sqrt a) * (gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)) * c_abs (cyl_decode (chi (S k))))) by ring.
      replace (/ sqrt a * exp (- sg * ln (INR (S k)))) with ((exp (- sg * ln (INR (S k))) * / sqrt a) * 1) by ring.
      apply Rmult_le_compat_l; [exact Hpos_e | exact Hprod_le1]. }
    destruct (Rsum_nat_converges_of_pseries_dom (fun k => fst (g_spec k)) (/ sqrt a) sg
                (Rlt_le _ _ (Rinv_0_lt_compat _ Hsqa)) Hsg (fun k => Rle_trans _ _ _ (proj1 (c_abs_components _)) (Hdom k))) as [Gr HGr].
    destruct (Rsum_nat_converges_of_pseries_dom (fun k => snd (g_spec k)) (/ sqrt a) sg
                (Rlt_le _ _ (Rinv_0_lt_compat _ Hsqa)) Hsg (fun k => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (Hdom k))) as [Gi HGi].
    exists (Gr, Gi); split; intros eps Heps;
      [destruct (HGr eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj1 (c_sum_components _ n)); exact (HN n Hn) |
       destruct (HGi eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj2 (c_sum_components _ n)); exact (HN n Hn)]. }
  destruct Hspec_conv as [G [HGr HGi]].
  exists G; split; [exact (conj HGr HGi) |].
  assert (Hterm_cv : forall k,
    let fk_r := fun t => gauss_kernel a t * fst (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
    let fk_i := fun t => gauss_kernel a t * snd (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
    forall (pr_r : forall N, Riemann_integrable fk_r (- INR N) (INR N))
           (pr_i : forall N, Riemann_integrable fk_i (- INR N) (INR N)),
    improper_int_R fk_r pr_r (fst (g_spec k)) /\
    improper_int_R fk_i pr_i (snd (g_spec k))).
  { intros k fk_r fk_i pr_r pr_i.
    destruct (unbounded_gauss_fourier_dirichlet_mode a sg (S k) xi Ha ltac:(lia)) as [Hmr Hmi].
    set (c := cyl_decode (chi (S k))).
    assert (Hlin_r : forall N,
      RiemannInt (pr_r N) = fst c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj1 (continuity_gauss_mode a sg (S k) xi Ha) x))
      - snd c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj2 (continuity_gauss_mode a sg (S k) xi Ha) x))).
    { intro N; set (pr1 := @continuity_implies_RiemannInt _ (- INR N) (INR N) _ _); set (pr2 := @continuity_implies_RiemannInt _ (- INR N) (INR N) _ _).
      assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * (gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N))
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr1]).
      assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * (gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) +
                                                 (- snd c) * (gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N))
        by (apply RiemannInt_P10; [exact Hl1 | exact pr2]).
      transitivity (RiemannInt Hl2);
        [exact (RiemannInt_P18 (pr_r N) Hl2 ltac:(pose proof (pos_INR N); lra) (fun x _ => ltac:(unfold fk_r, c; rewrite c_mul_assoc; destruct (cyl_decode (chi (S k))), (c_mul (nat_cpow_neg _ _) _); unfold c_mul; cbn [fst snd]; ring))) |].
      pose proof (RiemannInt_P13 Hl1 pr2 Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) pr1 Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra. }
    assert (Hlin_i : forall N,
      RiemannInt (pr_i N) = fst c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj2 (continuity_gauss_mode a sg (S k) xi Ha) x))
      + snd c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj1 (continuity_gauss_mode a sg (S k) xi Ha) x))).
    { intro N; set (pr2 := @continuity_implies_RiemannInt (fun t => gauss_kernel a t * snd _) (- INR N) (INR N) _ _); set (pr1 := @continuity_implies_RiemannInt (fun t => gauss_kernel a t * fst _) (- INR N) (INR N) _ _).
      assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * (gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N))
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr2]).
      assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * (gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) +
                                                 snd c * (gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N))
        by (apply RiemannInt_P10; [exact Hl1 | exact pr1]).
      transitivity (RiemannInt Hl2);
        [exact (RiemannInt_P18 (pr_i N) Hl2 ltac:(pose proof (pos_INR N); lra) (fun x _ => ltac:(unfold fk_i, c; rewrite c_mul_assoc; destruct (cyl_decode (chi (S k))), (c_mul (nat_cpow_neg _ _) _); unfold c_mul; cbn [fst snd]; ring))) |].
      pose proof (RiemannInt_P13 Hl1 pr1 Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) pr2 Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra. }
    split.
    - pose proof (CV_minus _ _ _ _ (CV_mult _ _ _ _ (CV_const (fst c)) Hmr) (CV_mult _ _ _ _ (CV_const (snd c)) Hmi)) as Hl.
      replace (fst c * (exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)))) - snd c * 0)
        with (fst (g_spec k)) in Hl by (unfold g_spec, c_scale, c; cbn [fst]; ring).
      intros eps Heps; destruct (Hl eps Heps) as [N0 HN0]; exists N0; intros N HN; rewrite Hlin_r; exact (HN0 N HN).
    - pose proof (CV_plus _ _ _ _ (CV_mult _ _ _ _ (CV_const (fst c)) Hmi) (CV_mult _ _ _ _ (CV_const (snd c)) Hmr)) as Hl.
      replace (fst c * 0 + snd c * (exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)))))
        with (snd (g_spec k)) in Hl by (unfold g_spec, c_scale, c; cbn [snd]; ring).
      intros eps Heps; destruct (Hl eps Heps) as [N0 HN0]; exists N0; intros N HN; rewrite Hlin_i; exact (HN0 N HN). }
  assert (Hre_cont : continuity (fun t => fst (h t)))
    by exact (proj1 (continuity_gauss_L M chi Hchi sg Hsg a xi Ha)).
  assert (Him_cont : continuity (fun t => snd (h t)))
    by exact (proj2 (continuity_gauss_L M chi Hchi sg Hsg a xi Ha)).
  assert (Hside : forall (proj : C -> R) (Hproj_lin : forall z w, proj (c_sub z w) = proj z - proj w)
    (Hproj_sc : forall c z, proj (c_scale c z) = c * proj z)
    (Hproj_le : forall z, Rabs (proj z) <= c_abs z)
    (Hproj_cont : continuity (fun t => proj (h t)))
    (Hpr : forall N, Riemann_integrable (fun t => proj (h t)) (- INR N) (INR N))
    (g_lim : R)
    (Hg_cv : Un_cv (Rsum_nat (fun k => proj (g_spec k))) g_lim)
    (fk_cont : forall k x, continuity_pt (fun t => gauss_kernel a t * proj (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) x)
    (fk_lim : forall k (prk : forall N, Riemann_integrable (fun t => gauss_kernel a t * proj (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N)),
      improper_int_R (fun t => gauss_kernel a t * proj (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) prk (proj (g_spec k)))
    (Hlin_sum : forall K x,
      Rsum_nat (fun k => gauss_kernel a x * proj (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, x))) (c_exp_cyl 0 (- 2 * PI * xi * x)))) K =
      gauss_kernel a x * proj (c_mul (dirichlet_L_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x)))),
    improper_int_R (fun t => proj (h t)) Hpr g_lim).
  { intros proj Hproj_lin Hproj_sc Hproj_le Hproj_cont Hpr g_lim Hg_cv fk_cont fk_lim Hlin_sum eps Heps.
    destruct (pseries_val_spec sg Hsg (eps * sqrt a / 3) ltac:(nra)) as [N1 HN1].
    destruct (Hg_cv (eps / 3) ltac:(lra)) as [N2 HN2].
    set (K := Nat.max N1 N2).
    set (fk := fun k t => gauss_kernel a t * proj (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))).
    set (pr_k := fun k N => @continuity_implies_RiemannInt (fk k) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) (fun x _ => fk_cont k x)).
    assert (Hsum_cv_gen : forall m, Un_cv (fun N => Rsum_nat (fun k => RiemannInt (pr_k k N)) m)
                                            (Rsum_nat (fun k => proj (g_spec k)) m)).
    { induction m as [| m IH]; cbn [Rsum_nat]; [exact (CV_const 0) | apply CV_plus; [exact IH | exact (fk_lim m (pr_k m))]]. }
    destruct (Hsum_cv_gen K (eps / 3) ltac:(lra)) as [N0 HN0]; exists N0; intros N HN.
    pose proof (HN0 N HN) as H2; unfold R_dist in H2.
    pose proof (HN2 K (Nat.le_max_r _ _)) as H3; unfold R_dist in H3.
    assert (Hfk_sum_cont : continuity (fun t => Rsum_nat (fun k => fk k t) K))
      by (apply continuity_Rsum_nat; intros k _; exact (fk_cont k)).
    set (pr_sum := @continuity_implies_RiemannInt (fun t => Rsum_nat (fun k => fk k t) K) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
      (fun x _ => Hfk_sum_cont x)).
    assert (Hsum_eq := RiemannInt_Rsum_nat fk (- INR N) (INR N) K (fun k => pr_k k N) pr_sum ltac:(pose proof (pos_INR N); lra) (fun k _ x _ => fk_cont k x)).
    assert (Hdiff_pr : Riemann_integrable (fun t => proj (h t) + (- 1) * Rsum_nat (fun k => fk k t) K) (- INR N) (INR N))
      by (apply RiemannInt_P10; [exact (Hpr N) | exact pr_sum]).
    assert (Htail_lt : pseries_val sg Hsg - Rsum_nat (radial_decay sg) K < eps * sqrt a / 3).
    { pose proof (HN1 K (Nat.le_max_l _ _)) as Hd; unfold R_dist in Hd.
      rewrite Rabs_minus_sym in Hd; eapply Rle_lt_trans; [apply Rle_abs | exact Hd]. }
    assert (Hdiff1 : Rabs (RiemannInt (Hpr N) - RiemannInt pr_sum) < eps / 3).
    { replace (RiemannInt (Hpr N) - RiemannInt pr_sum) with (RiemannInt Hdiff_pr)
        by (pose proof (RiemannInt_P13 (Hpr N) pr_sum Hdiff_pr); lra).
      assert (Habs_pr := @continuity_implies_RiemannInt (fun t => Rabs (proj (h t) + (- 1) * Rsum_nat (fun k => fk k t) K)) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => continuity_pt_comp _ Rabs x (continuity_pt_plus _ _ x (Hproj_cont x)
          (continuity_pt_scal _ _ x (Hfk_sum_cont x)))
          (Rcontinuity_abs _))).
      set (dom_pr := gauss_fourier_cos_integrable a 0 (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)).
      assert (dom_sc : Riemann_integrable (fun t => 0 + (pseries_val sg Hsg - Rsum_nat (radial_decay sg) K) * gauss_fourier_cos a 0 t) (- INR N) (INR N))
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact dom_pr]).
      eapply Rle_lt_trans; [exact (RiemannInt_P17 Hdiff_pr Habs_pr ltac:(pose proof (pos_INR N); lra)) |].
      eapply Rle_lt_trans; [apply (RiemannInt_P19 Habs_pr dom_sc ltac:(pose proof (pos_INR N); lra)) |].
      - intros x _; unfold gauss_fourier_cos; replace (2 * PI * 0 * x) with 0 by ring; rewrite cos_0, Rmult_1_r, Rplus_0_l.
        unfold fk; rewrite Hlin_sum; unfold h; rewrite Hproj_sc.
        replace (gauss_kernel a x * proj (c_mul (dirichlet_L_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (- 2 * PI * xi * x))) +
                 (- 1) * (gauss_kernel a x * proj (c_mul (dirichlet_L_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x)))))
          with (gauss_kernel a x * (proj (c_mul (dirichlet_L_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (- 2 * PI * xi * x))) -
                                    proj (c_mul (dirichlet_L_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x))))) by ring.
        rewrite <- Hproj_lin, Rabs_mult, Rabs_pos_eq by apply gauss_kernel_nonneg.
        rewrite Rmult_comm; apply Rmult_le_compat_r; [apply gauss_kernel_nonneg |].
        replace (c_sub (c_mul (dirichlet_L_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (- 2 * PI * xi * x)))
                       (c_mul (dirichlet_L_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x))))
          with (c_mul (c_sub (dirichlet_L_val M chi Hchi sg Hsg x) (dirichlet_L_partial chi (sg, x) K)) (c_exp_cyl 0 (- 2 * PI * xi * x)))
          by (destruct (dirichlet_L_val M chi Hchi sg Hsg x), (dirichlet_L_partial chi (sg, x) K), (c_exp_cyl 0 (- 2 * PI * xi * x)); unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [exact (Hproj_le _) |].
        rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r.
        exact (proj1 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) x K).
      - pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) dom_pr dom_sc) as HA; rewrite RiemannInt_P15 in HA; unfold fct_cte in *.
        pose proof (gauss_kernel_int_le a N Ha) as Hgi.
        assert (Hnn : 0 <= pseries_val sg Hsg - Rsum_nat (radial_decay sg) K)
          by (pose proof (proj1 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) 0 K); pose proof (c_abs_nonneg (c_sub (dirichlet_L_val M chi Hchi sg Hsg 0) (dirichlet_L_partial chi (sg, 0) K))); lra).
        assert (Hgi_nn : 0 <= RiemannInt dom_pr).
        { pose proof (RiemannInt_P19 (RiemannInt_P14 (- INR N) (INR N) 0) dom_pr ltac:(pose proof (pos_INR N); lra)
            (fun x _ => ltac:(unfold fct_cte, gauss_fourier_cos; replace (2 * PI * 0 * x) with 0 by ring; rewrite cos_0, Rmult_1_r; apply gauss_kernel_nonneg))) as HH.
          rewrite RiemannInt_P15 in HH; lra. }
        match type of Hgi with RiemannInt ?p <= _ => rewrite (RiemannInt_P5 p dom_pr) in Hgi end.
        apply Rle_lt_trans with ((pseries_val sg Hsg - Rsum_nat (radial_decay sg) K) * / sqrt a); [nra |].
        apply Rmult_lt_compat_r with (r := / sqrt a) in Htail_lt; [| apply Rinv_0_lt_compat; exact Hsqa].
        replace (eps * sqrt a / 3 * / sqrt a) with (eps / 3) in Htail_lt by (field; lra); lra. }
    unfold R_dist; replace (RiemannInt (Hpr N) - g_lim)
      with ((RiemannInt (Hpr N) - RiemannInt pr_sum) + (RiemannInt pr_sum - Rsum_nat (fun k => proj (g_spec k)) K) + (Rsum_nat (fun k => proj (g_spec k)) K - g_lim)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |]; pose proof (Rabs_triang (RiemannInt (Hpr N) - RiemannInt pr_sum) (RiemannInt pr_sum - Rsum_nat (fun k => proj (g_spec k)) K)); rewrite Hsum_eq in *; lra. }
  split.
  - apply (Hside fst (fun z w => eq_refl) (fun c z => eq_refl) (fun z => proj1 (c_abs_components z)) Hre_cont Hf_re (fst G)).
    + intros eps Heps; destruct (HGr eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- (proj1 (c_sum_components _ n)); exact (HN n Hn).
    + intros k x; exact (proj1 (continuity_gauss_chi_mode a chi sg xi k Ha) x).
    + intros k prk; exact (proj1 (Hterm_cv k prk (fun N => @continuity_implies_RiemannInt _ (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) (fun x _ => proj2 (continuity_gauss_chi_mode a chi sg xi k Ha) x)))).
    + intros K x; unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; induction K; cbn [Rsum_nat c_sum]; [unfold c_mul, c_zero; destruct (c_exp_cyl 0 _); cbn [fst snd]; ring | rewrite IHK; unfold c_add, c_mul; destruct (c_sum _ _), (c_mul _ _), (c_exp_cyl 0 _); cbn [fst snd]; ring].
  - apply (Hside snd (fun z w => eq_refl) (fun c z => eq_refl) (fun z => proj1 (proj2 (c_abs_components z))) Him_cont Hf_im (snd G)).
    + intros eps Heps; destruct (HGi eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- (proj2 (c_sum_components _ n)); exact (HN n Hn).
    + intros k x; exact (proj2 (continuity_gauss_chi_mode a chi sg xi k Ha) x).
    + intros k prk; exact (proj2 (Hterm_cv k (fun N => @continuity_implies_RiemannInt _ (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) (fun x _ => proj1 (continuity_gauss_chi_mode a chi sg xi k Ha) x)) prk)).
    + intros K x; unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; induction K; cbn [Rsum_nat c_sum]; [unfold c_mul, c_zero; destruct (c_exp_cyl 0 _); cbn [fst snd]; ring | rewrite IHK; unfold c_add, c_mul; destruct (c_sum _ _), (c_mul _ _), (c_exp_cyl 0 _); cbn [fst snd]; ring].
Qed.

(** ========================================================================= *)
(** 5. UNBOUNDED WAVY-PLANE UNIFICATION (zeta, L(zeta(sigma), chi)) &         *)
(**    CRITICAL-LINE PARSEVAL DIVERGENCE (sigma = 1/2)                        *)
(** ========================================================================= *)

Definition chi_triv : nat -> cyl_val := fun _ => cyl_finite 0 0.

Lemma chi_triv_is_dirichlet : is_dirichlet_cyl 1 chi_triv.
Proof.
  refine (mk_dirichlet_cyl 1 chi_triv (le_n 1) (fun _ => eq_refl) _ _ _).
  - exact (cyl_equiv_refl _).
  - intros m n; unfold chi_triv, cyl_mul, cline_add; cbn.
    repeat split; [ring | f_equal; ring | f_equal; ring].
  - intro n; exact (cyl_equiv_refl _).
Qed.

Lemma zeta_subst_energy_eq_pseries : forall sg Hsg,
  dirichlet_L_parseval_energy 1 chi_triv chi_triv_is_dirichlet sg Hsg =
  pseries_val (2 * sg) ltac:(lra).
Proof.
  intros sg Hsg.
  apply (UL_sequence _ _ _ (dirichlet_L_parseval_energy_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg)).
  intros eps Heps; destruct (pseries_val_spec (2 * sg) ltac:(lra) eps Heps) as [N0 HN0]; exists N0; intros N HN.
  rewrite (Rsum_nat_ext _ (radial_decay (2 * sg)) N).
  - exact (HN0 N HN).
  - intros k _; unfold chi_triv; rewrite <- c_abs_sq.
    change (c_abs (cyl_decode (cyl_finite 0 0))) with (c_abs (c_exp_cyl 0 0)).
    rewrite c_exp_cyl_abs, exp_0; ring.
Qed.

Theorem unbounded_zeta_fft_and_bohr_agree : forall sg (Hsg : 1 < sg),
  Un_cv (dyadic_fft_parseval_avg 1 chi_triv chi_triv_is_dirichlet sg Hsg)
        (pseries_val (2 * sg) ltac:(lra)) /\
  (let pr_n := fun T (HT : 0 < T) =>
     @continuity_implies_RiemannInt
       (fun t => c_norm2 (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))
       (- T) T ltac:(lra)
       (fun x _ => proj2 (proj2 (dirichlet_L_val_continuous 1 chi_triv chi_triv_is_dirichlet sg Hsg)) x) in
   R_lim_inf (fun T => match Rlt_dec 0 T with
                       | left HT => / (2 * T) * RiemannInt (pr_n T HT)
                       | right _ => 0
                       end)
             (pseries_val (2 * sg) ltac:(lra))) /\
  (let Z := fst (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg 0) in
   exists HZ : 1 < Z,
     forall M chi (Hchi : is_dirichlet_cyl M chi),
       Un_cv (dyadic_fft_parseval_avg M chi Hchi Z HZ)
             (dirichlet_L_parseval_energy M chi Hchi Z HZ)).
Proof.
  intros sg Hsg.
  rewrite <- (zeta_subst_energy_eq_pseries sg Hsg).
  split; [exact (unbounded_fft_tower_parseval_L 1 chi_triv chi_triv_is_dirichlet sg Hsg) |].
  split; [exact (unbounded_bohr_parseval_L 1 chi_triv chi_triv_is_dirichlet sg Hsg) |].
  destruct (zeta_subst_real_gt_1_converges sg Hsg) as [Z0 [HZ0 [HZ0_gt1 _]]].
  assert (Heq_z : forall N, zeta_partial (sg, 0) N = dirichlet_L_partial chi_triv (sg, 0) N).
  { intro N; unfold zeta_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1.
    induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
    rewrite IH; f_equal; unfold chi_triv; change (cyl_decode (cyl_finite 0 0)) with (c_exp_cyl 0 0).
    rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0; destruct (nat_cpow_neg (S k) (sg, 0));
      unfold c_mul; cbn [fst snd]; f_equal; ring. }
  assert (Hval_eq : dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg 0 = Z0).
  { pose proof (dirichlet_L_val_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg 0) as [Hr1 Hi1].
    destruct HZ0 as [Hr2 Hi2]; destruct (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg 0), Z0; cbn [fst snd] in *.
    f_equal.
    - apply (UL_sequence (fun N => fst (zeta_partial (sg, 0) N))); [intros e He; destruct (Hr1 e He) as [N HN]; exists N; intros n Hn; rewrite Heq_z; exact (HN n Hn) | exact Hr2].
    - apply (UL_sequence (fun N => snd (zeta_partial (sg, 0) N))); [intros e He; destruct (Hi1 e He) as [N HN]; exists N; intros n Hn; rewrite Heq_z; exact (HN n Hn) | exact Hi2]. }
  cbn zeta; rewrite Hval_eq; exists HZ0_gt1.
  intros M chi Hchi.
  exact (unbounded_fft_tower_parseval_L M chi Hchi _ _).
Qed.

(** At the critical line [sigma = 1/2], the diagonal Parseval series is the
    harmonic series [sum 1/n], which diverges to [+infinity]. *)
Theorem critical_line_parseval_diverges_harmonic :
  forall B : R, exists N : nat, B < Rsum_nat (fun k => radial_decay (2 * (1 / 2)) k) N.
Proof.
  assert (Hrd : forall k, radial_decay (2 * (1 / 2)) k = / INR (S k)).
  { intro k; unfold radial_decay.
    replace (- (2 * (1 / 2)) * ln (INR (S k))) with (- ln (INR (S k))) by field.
    rewrite exp_Ropp, exp_ln by (apply lt_0_INR; lia); reflexivity. }
  assert (Hdyad : forall m : nat,
    1 + INR m / 2 <= Rsum_nat (fun k => / INR (S k)) (Nat.pow 2 m)).
  { induction m as [| m IH].
    - cbn [Nat.pow Rsum_nat INR]; lra.
    - assert (Hshift : forall n a,
        Rsum_nat (fun k => / INR (S k)) (a + n)%nat =
        Rsum_nat (fun k => / INR (S k)) a + Rsum_nat (fun j => / INR (S (a + j))) n).
      { intros n a; induction n as [| n' IHn]; [rewrite Nat.add_0_r; cbn [Rsum_nat]; ring |].
        replace (a + S n')%nat with (S (a + n')) by lia; cbn [Rsum_nat]; rewrite IHn; ring. }
      assert (Hlb_blk : forall n, (n <= Nat.pow 2 m)%nat ->
        INR n / (2 * INR (Nat.pow 2 m)) <= Rsum_nat (fun j => / INR (S (Nat.pow 2 m + j))) n).
      { induction n as [| n' IHn]; intro Hn; cbn [Rsum_nat]; [cbn [INR]; unfold Rdiv; lra |].
        pose proof (IHn ltac:(lia)) as Hih.
        assert (Hterm : / (2 * INR (Nat.pow 2 m)) <= / INR (S (Nat.pow 2 m + n'))).
        { apply Rinv_le_contravar; [apply lt_0_INR; lia |].
          replace (2 * INR (Nat.pow 2 m)) with (INR (2 * Nat.pow 2 m)) by (rewrite mult_INR; cbn [INR]; ring).
          apply le_INR; lia. }
        rewrite S_INR; unfold Rdiv in *; lra. }
      replace (Nat.pow 2 (S m)) with (Nat.pow 2 m + Nat.pow 2 m)%nat by (cbn [Nat.pow]; lia).
      rewrite Hshift.
      pose proof (Hlb_blk (Nat.pow 2 m) (le_n _)) as Hb.
      assert (Hp : 0 < INR (Nat.pow 2 m)) by (apply lt_0_INR; pose proof (nat_lt_pow2 m); lia).
      replace (INR (Nat.pow 2 m) / (2 * INR (Nat.pow 2 m))) with (1 / 2) in Hb by (field; lra).
      rewrite S_INR; lra. }
  intro B.
  destruct (archimed (2 * B)) as [Hu _].
  set (m := Z.to_nat (Z.max 0 (up (2 * B)))).
  exists (Nat.pow 2 m).
  rewrite (Rsum_nat_ext (fun k => radial_decay (2 * (1 / 2)) k) (fun k => / INR (S k)) (Nat.pow 2 m) (fun k _ => Hrd k)).
  assert (Hm_gt : 2 * B < INR m).
  { apply Rlt_le_trans with (IZR (up (2 * B))); [exact Hu |].
    apply Rle_trans with (IZR (Z.max 0 (up (2 * B)))); [apply IZR_le; lia |].
    rewrite INR_IZR_INZ; apply IZR_le; unfold m; rewrite Z2Nat.id by lia; lia. }
  pose proof (Hdyad m); lra.
Qed.
