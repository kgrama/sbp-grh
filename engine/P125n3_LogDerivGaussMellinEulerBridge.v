(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125n3_LogDerivGaussMellinEulerBridge.v — Unbounded Improper Gaussian
 *   Fourier Transform on [-L'/L] and Unified Euler-Product / Prime-Cylinder /
 *   Mellin-Theta ([P87ao]) Bridge.
 *
 *  Part 3 of the log-derivative wavy-plane FFT suite ([P125n1]–[P125n3]):
 *    1. Improper Gaussian Fourier transform on (-inf, +inf) for
 *       [-L'/L(sigma+it, chi)] ([unbounded_gauss_fourier_vm_improper]), with
 *       Gaussian peaks strictly on prime powers [xi = -k*ln(p)/(2*PI)]
 *       ([vm_gauss_spec_zero_of_not_prime_pow], [vm_gauss_spec_prime_pow]).
 *    2. Unified [-zeta'/zeta] Euler-product + prime-cylinder + radix-4 +
 *       radix-13 Rader + Bohr-Fourier + Gaussian Fourier + 3-4-1 positivity
 *       bridge ([zeta_log_deriv_euler_prime_cylinder_bridge]).
 *    3. Unified primitive [L(s, chi)] bridge connecting:
 *         - [sigma > 1]: log-derivative, prime-power FFT/Bohr spiking,
 *           and radix-2/4/13/Bohr Parseval agreement;
 *         - [0 < Re(s) < 1]: Mellin-theta functional equation ([P87ao]).
 *
 *  Every theorem in [P125n1]–[P125n3] is 100% unconditional.
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N09b_RiemannCalculusLine
                        N11_GaussianLine
                        N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85f_ComplexDirichlet
                        P85g_FourierIntegral
                        P87k_DirichletCylinderL
                        P87w_EulerLogDeriv
                        P87an1_ComplexPrimitiveCylCore
                        P87ao_ComplexPrimitiveFunctionalEq
                        P87ap3a1_DirichletLogDerivCore
                        P87ar_PrimeCylinderSum
                        P125k_ComplexFftWavyPlane
                        P125l1_UnboundedDirichletCore
                        P125l2_UnboundedFftTower
                        P125l3_UnboundedBohrFourier
                        P125l4_UnboundedGaussFourierZeta
                        P125m1_GeneralAndRadix4Fft
                        P125m2_Radix13AndRaderFft
                        P125m3_UnboundedRadixFftTowers
                        P125n1_LogDerivPrimeCylinderCore
                        P125n2_LogDerivUnboundedFftAndBohr.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. IMPROPER GAUSSIAN FOURIER TRANSFORM ON (-inf, +inf) FOR [-L'/L]        *)
(** ========================================================================= *)

Lemma continuity_gauss_vm_mode : forall a chi sg xi k,
  0 < a ->
  continuity (fun t => gauss_kernel a t * fst (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) /\
  continuity (fun t => gauss_kernel a t * snd (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))).
Proof.
  intros a chi sg xi k Ha.
  destruct (continuity_bohr_vm_term chi sg (- 2 * PI * xi) k) as [Hr Hi].
  split; apply continuity_gauss_mul; assumption.
Qed.

Lemma continuity_gauss_vm_L : forall M chi Hchi sg Hsg a xi,
  0 < a ->
  let h := fun t => c_scale (gauss_kernel a t)
                    (c_mul (dirichlet_vm_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
  continuity (fun t => fst (h t)) /\ continuity (fun t => snd (h t)).
Proof.
  intros M chi Hchi sg Hsg a xi Ha h.
  destruct (continuity_bohr_vm_L M chi Hchi sg Hsg (- 2 * PI * xi)) as [Hr Hi].
  split; apply continuity_gauss_mul; assumption.
Qed.

Definition vm_gauss_spec (chi : nat -> cyl_val) (sg a xi : R) (k : nat) : C :=
  c_scale (von_mangoldt (S k) * exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))))
          (cyl_decode (chi (S k))).

Lemma vm_gauss_spec_zero_of_not_prime_pow : forall chi sg a xi k,
  (~ exists p m : nat, is_prime_nat p /\ (1 <= m)%nat /\ S k = Nat.pow p m) ->
  vm_gauss_spec chi sg a xi k = c_zero.
Proof.
  intros chi sg a xi k Hnot; unfold vm_gauss_spec.
  rewrite (von_mangoldt_zero_of_not_prime_pow (S k) Hnot).
  destruct (cyl_decode (chi (S k))); unfold c_scale, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Lemma vm_gauss_spec_prime_pow : forall (lnB : R) chi sg a xi p m,
  lnB <> 0 -> is_prime_nat p -> (1 <= m)%nat ->
  vm_gauss_spec chi sg a xi (pred (Nat.pow p m)) =
  c_scale (bvcyl_inv_rho (pp_cyl lnB p) * exp (- sg * INR m * ln (INR p)) *
           (/ sqrt a * gauss_kernel (/ a) (xi + bvcyl_inv_rho (pp_cyl lnB (Nat.pow p m)) / (2 * PI))))
          (cyl_decode (chi (Nat.pow p m))).
Proof.
  intros lnB chi sg a xi p m HlnB Hp Hm; unfold vm_gauss_spec.
  pose proof (prime_nat_ge_2 p Hp) as Hp2.
  assert (Hpos : (1 <= Nat.pow p m)%nat) by (pose proof (Nat.pow_lower_bound p m ltac:(lia)); lia).
  replace (S (pred (Nat.pow p m))) with (Nat.pow p m) by lia.
  destruct (prime_cylinder_vm_amplitude lnB p m HlnB Hp Hm) as [Hvm [Hln Hsc]].
  rewrite Hvm, Hln; rewrite Hsc at 1; f_equal; f_equal; f_equal; f_equal; ring.
Qed.

Theorem unbounded_gauss_fourier_vm_improper : forall M chi Hchi sg Hsg a xi (Ha : 0 < a),
  let g_spec := vm_gauss_spec chi sg a xi in
  let h := fun t => c_scale (gauss_kernel a t)
                    (c_mul (dirichlet_vm_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
  let Hf_re := fun N : nat => @continuity_implies_RiemannInt (fun t => fst (h t)) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
    (fun x _ => proj1 (continuity_gauss_vm_L M chi Hchi sg Hsg a xi Ha) x) in
  let Hf_im := fun N : nat => @continuity_implies_RiemannInt (fun t => snd (h t)) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
    (fun x _ => proj2 (continuity_gauss_vm_L M chi Hchi sg Hsg a xi Ha) x) in
  exists G : C,
    c_lim (c_sum g_spec) G /\
    improper_int_R (fun t => fst (h t)) Hf_re (fst G) /\
    improper_int_R (fun t => snd (h t)) Hf_im (snd G).
Proof.
  intros M chi Hchi sg Hsg a xi Ha g_spec h Hf_re Hf_im.
  assert (Hsqa : 0 < sqrt a) by (apply sqrt_lt_R0; exact Ha).
  assert (Heps_pos : 0 < vm_eps sg) by exact (vm_eps_pos sg Hsg).
  set (Hsg'_gt1 := vm_sg'_gt_1 sg Hsg).
  assert (Hspec_conv : exists G : C, c_lim (c_sum g_spec) G).
  { assert (Hdom : forall k, c_abs (g_spec k) <= (/ (sqrt a * vm_eps sg)) * radial_decay (vm_sg' sg) k).
    { intro k; unfold g_spec, vm_gauss_spec.
      assert (Hvm0 := von_mangoldt_nonneg (S k)).
      assert (Hg_nn := gauss_kernel_nonneg (/ a) (xi + ln (INR (S k)) / (2 * PI))).
      assert (Hg_le1 : gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)) <= 1).
      { unfold gauss_kernel; rewrite <- exp_0.
        pose proof PI_RGT_0; assert (Hia : 0 < / a) by (apply Rinv_0_lt_compat; exact Ha).
        set (u := xi + ln (INR (S k)) / (2 * PI)).
        destruct (Req_dec u 0) as [Hu0 | Hnz];
          [rewrite Hu0; replace (- PI * / a * 0 * 0) with 0 by ring; rewrite exp_0; lra |].
        left; apply exp_increasing.
        assert (Huu : 0 < u * u) by (destruct (Rtotal_order u 0) as [? | [? | ?]]; [nra | contradiction | nra]).
        pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ H Hia) Huu); lra. }
      assert (Hsc_nn : 0 <= von_mangoldt (S k) * exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))))
        by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact Hvm0 | left; apply exp_pos] | apply Rmult_le_pos; [left; apply Rinv_0_lt_compat; exact Hsqa | exact Hg_nn]]).
      rewrite c_abs_scale, Rabs_pos_eq by exact Hsc_nn.
      pose proof (vm_term_abs_le M chi Hchi sg Hsg 0 k) as Hvt.
      rewrite c_abs_mul, c_abs_scale, Rabs_pos_eq, nat_cpow_neg_abs in Hvt by exact Hvm0; cbn [fst] in Hvt.
      assert (H1 : von_mangoldt (S k) * exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))) * c_abs (cyl_decode (chi (S k))) <=
                   (/ sqrt a) * (von_mangoldt (S k) * c_abs (cyl_decode (chi (S k))) * exp (- sg * ln (INR (S k))))).
      { replace (von_mangoldt (S k) * exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))) * c_abs (cyl_decode (chi (S k))))
          with ((/ sqrt a * (von_mangoldt (S k) * c_abs (cyl_decode (chi (S k))) * exp (- sg * ln (INR (S k))))) * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI))) by ring.
        replace (/ sqrt a * (von_mangoldt (S k) * c_abs (cyl_decode (chi (S k))) * exp (- sg * ln (INR (S k)))))
          with ((/ sqrt a * (von_mangoldt (S k) * c_abs (cyl_decode (chi (S k))) * exp (- sg * ln (INR (S k))))) * 1) at 2 by ring.
        apply Rmult_le_compat_l; [apply Rmult_le_pos; [left; apply Rinv_0_lt_compat; exact Hsqa | apply Rmult_le_pos; [apply Rmult_le_pos; [exact Hvm0 | apply c_abs_nonneg] | left; apply exp_pos]] | exact Hg_le1]. }
      eapply Rle_trans; [exact H1 |].
      eapply Rle_trans; [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact Hsqa | exact Hvt] |].
      right; rewrite Rinv_mult; ring. }
    assert (HC_nn : 0 <= / (sqrt a * vm_eps sg)) by (left; apply Rinv_0_lt_compat; nra).
    destruct (Rsum_nat_converges_of_pseries_dom (fun k => fst (g_spec k)) (/ (sqrt a * vm_eps sg)) (vm_sg' sg)
                HC_nn Hsg'_gt1 (fun k => Rle_trans _ _ _ (proj1 (c_abs_components _)) (Hdom k))) as [Gr HGr].
    destruct (Rsum_nat_converges_of_pseries_dom (fun k => snd (g_spec k)) (/ (sqrt a * vm_eps sg)) (vm_sg' sg)
                HC_nn Hsg'_gt1 (fun k => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (Hdom k))) as [Gi HGi].
    exists (Gr, Gi); split; intros eps Heps;
      [destruct (HGr eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj1 (c_sum_components _ n)); exact (HN n Hn) |
       destruct (HGi eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj2 (c_sum_components _ n)); exact (HN n Hn)]. }
  destruct Hspec_conv as [G [HGr HGi]].
  exists G; split; [exact (conj HGr HGi) |].
  assert (Hterm_cv : forall k,
    let fk_r := fun t => gauss_kernel a t * fst (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
    let fk_i := fun t => gauss_kernel a t * snd (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t))) in
    forall (pr_r : forall N, Riemann_integrable fk_r (- INR N) (INR N))
           (pr_i : forall N, Riemann_integrable fk_i (- INR N) (INR N)),
    improper_int_R fk_r pr_r (fst (g_spec k)) /\ improper_int_R fk_i pr_i (snd (g_spec k))).
  { intros k fk_r fk_i pr_r pr_i.
    destruct (unbounded_gauss_fourier_dirichlet_mode a sg (S k) xi Ha ltac:(lia)) as [Hmr Hmi].
    set (c := c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))).
    assert (Hlin_r : forall N,
      RiemannInt (pr_r N) = fst c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj1 (continuity_gauss_mode a sg (S k) xi Ha) x))
      - snd c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj2 (continuity_gauss_mode a sg (S k) xi Ha) x))).
    { intro N; set (pr1 := @continuity_implies_RiemannInt _ (- INR N) (INR N) _ _); set (pr2 := @continuity_implies_RiemannInt _ (- INR N) (INR N) _ _).
      assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * (gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N)) by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr1]).
      assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * (gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) + (- snd c) * (gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N)) by (apply RiemannInt_P10; [exact Hl1 | exact pr2]).
      transitivity (RiemannInt Hl2);
        [exact (RiemannInt_P18 (pr_r N) Hl2 ltac:(pose proof (pos_INR N); lra) (fun x _ => ltac:(unfold fk_r, c; rewrite c_mul_assoc; destruct (c_scale _ _), (c_mul (nat_cpow_neg _ _) _); unfold c_mul; cbn [fst snd]; ring))) |].
      pose proof (RiemannInt_P13 Hl1 pr2 Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) pr1 Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra. }
    assert (Hlin_i : forall N,
      RiemannInt (pr_i N) = fst c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj2 (continuity_gauss_mode a sg (S k) xi Ha) x))
      + snd c * RiemannInt (@continuity_implies_RiemannInt
        (fun t => gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => proj1 (continuity_gauss_mode a sg (S k) xi Ha) x))).
    { intro N; set (pr2 := @continuity_implies_RiemannInt (fun t => gauss_kernel a t * snd _) (- INR N) (INR N) _ _); set (pr1 := @continuity_implies_RiemannInt (fun t => gauss_kernel a t * fst _) (- INR N) (INR N) _ _).
      assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * (gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N)) by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr2]).
      assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * (gauss_kernel a t * snd (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) + snd c * (gauss_kernel a t * fst (c_mul (nat_cpow_neg (S k) (sg, t)) (c_exp_cyl 0 (- 2 * PI * xi * t))))) (- INR N) (INR N)) by (apply RiemannInt_P10; [exact Hl1 | exact pr1]).
      transitivity (RiemannInt Hl2);
        [exact (RiemannInt_P18 (pr_i N) Hl2 ltac:(pose proof (pos_INR N); lra) (fun x _ => ltac:(unfold fk_i, c; rewrite c_mul_assoc; destruct (c_scale _ _), (c_mul (nat_cpow_neg _ _) _); unfold c_mul; cbn [fst snd]; ring))) |].
      pose proof (RiemannInt_P13 Hl1 pr1 Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) pr2 Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra. }
    split.
    - pose proof (CV_minus _ _ _ _ (CV_mult _ _ _ _ (CV_const (fst c)) Hmr) (CV_mult _ _ _ _ (CV_const (snd c)) Hmi)) as Hl.
      replace (fst c * (exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)))) - snd c * 0)
        with (fst (g_spec k)) in Hl by (unfold g_spec, vm_gauss_spec, c, c_scale; cbn [fst]; ring).
      intros eps Heps; destruct (Hl eps Heps) as [N0 HN0]; exists N0; intros N HN; rewrite Hlin_r; exact (HN0 N HN).
    - pose proof (CV_plus _ _ _ _ (CV_mult _ _ _ _ (CV_const (fst c)) Hmi) (CV_mult _ _ _ _ (CV_const (snd c)) Hmr)) as Hl.
      replace (fst c * 0 + snd c * (exp (- sg * ln (INR (S k))) * (/ sqrt a * gauss_kernel (/ a) (xi + ln (INR (S k)) / (2 * PI)))))
        with (snd (g_spec k)) in Hl by (unfold g_spec, vm_gauss_spec, c, c_scale; cbn [snd]; ring).
      intros eps Heps; destruct (Hl eps Heps) as [N0 HN0]; exists N0; intros N HN; rewrite Hlin_i; exact (HN0 N HN). }
  assert (Hside : forall (proj : C -> R) (Hproj_lin : forall z w, proj (c_sub z w) = proj z - proj w)
    (Hproj_sc : forall c z, proj (c_scale c z) = c * proj z)
    (Hproj_le : forall z, Rabs (proj z) <= c_abs z)
    (Hproj_cont : continuity (fun t => proj (h t)))
    (Hpr : forall N, Riemann_integrable (fun t => proj (h t)) (- INR N) (INR N))
    (g_lim : R)
    (Hg_cv : Un_cv (Rsum_nat (fun k => proj (g_spec k))) g_lim)
    (fk_cont : forall k x, continuity_pt (fun t => gauss_kernel a t * proj (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) x)
    (fk_lim : forall k (prk : forall N, Riemann_integrable (fun t => gauss_kernel a t * proj (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) (- INR N) (INR N)),
      improper_int_R (fun t => gauss_kernel a t * proj (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))) prk (proj (g_spec k)))
    (Hlin_sum : forall K x,
      Rsum_nat (fun k => gauss_kernel a x * proj (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, x))) (c_exp_cyl 0 (- 2 * PI * xi * x)))) K =
      gauss_kernel a x * proj (c_mul (dirichlet_vm_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x)))),
    improper_int_R (fun t => proj (h t)) Hpr g_lim).
  { intros proj Hproj_lin Hproj_sc Hproj_le Hproj_cont Hpr g_lim Hg_cv fk_cont fk_lim Hlin_sum eps Heps.
    destruct (pseries_val_spec (vm_sg' sg) Hsg'_gt1 (eps * sqrt a * vm_eps sg / 3)
      ltac:(apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption |] | lra]; assumption)) as [N1 HN1].
    destruct (Hg_cv (eps / 3) ltac:(lra)) as [N2 HN2].
    set (K := Nat.max N1 N2).
    set (fk := fun k t => gauss_kernel a t * proj (c_mul (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (- 2 * PI * xi * t)))).
    set (pr_k := fun k N => @continuity_implies_RiemannInt (fk k) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) (fun x _ => fk_cont k x)).
    assert (Hsum_cv_gen : forall m, Un_cv (fun N => Rsum_nat (fun k => RiemannInt (pr_k k N)) m) (Rsum_nat (fun k => proj (g_spec k)) m))
      by (induction m as [| m IH]; cbn [Rsum_nat]; [exact (CV_const 0) | apply CV_plus; [exact IH | exact (fk_lim m (pr_k m))]]).
    destruct (Hsum_cv_gen K (eps / 3) ltac:(lra)) as [N0 HN0]; exists N0; intros N HN.
    pose proof (HN0 N HN) as H2; pose proof (HN2 K (Nat.le_max_r _ _)) as H3; unfold R_dist in H2, H3.
    assert (Hfk_sum_cont : continuity (fun t => Rsum_nat (fun k => fk k t) K)) by (apply continuity_Rsum_nat; intros k _; exact (fk_cont k)).
    set (pr_sum := @continuity_implies_RiemannInt (fun t => Rsum_nat (fun k => fk k t) K) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) (fun x _ => Hfk_sum_cont x)).
    assert (Hsum_eq := RiemannInt_Rsum_nat fk (- INR N) (INR N) K (fun k => pr_k k N) pr_sum ltac:(pose proof (pos_INR N); lra) (fun k _ x _ => fk_cont k x)).
    assert (Hdiff_pr : Riemann_integrable (fun t => proj (h t) + (- 1) * Rsum_nat (fun k => fk k t) K) (- INR N) (INR N)) by (apply RiemannInt_P10; [exact (Hpr N) | exact pr_sum]).
    set (tail_bd := (/ vm_eps sg) * (pseries_val (vm_sg' sg) Hsg'_gt1 - Rsum_nat (radial_decay (vm_sg' sg)) K)).
    assert (Htail_lt : tail_bd < eps * sqrt a / 3).
    { pose proof (HN1 K (Nat.le_max_l _ _)) as Hd; unfold R_dist in Hd; rewrite Rabs_minus_sym in Hd.
      assert (Hp_lt : pseries_val (vm_sg' sg) Hsg'_gt1 - Rsum_nat (radial_decay (vm_sg' sg)) K < eps * sqrt a * vm_eps sg / 3)
        by (eapply Rle_lt_trans; [apply Rle_abs | exact Hd]).
      unfold tail_bd; apply Rmult_lt_compat_l with (r := / vm_eps sg) in Hp_lt; [| apply Rinv_0_lt_compat; exact Heps_pos].
      replace (/ vm_eps sg * (eps * sqrt a * vm_eps sg / 3)) with (eps * sqrt a / 3) in Hp_lt by (field; lra); exact Hp_lt. }
    assert (Hdiff1 : Rabs (RiemannInt (Hpr N) - RiemannInt pr_sum) < eps / 3).
    { replace (RiemannInt (Hpr N) - RiemannInt pr_sum) with (RiemannInt Hdiff_pr) by (pose proof (RiemannInt_P13 (Hpr N) pr_sum Hdiff_pr); lra).
      assert (Habs_pr := @continuity_implies_RiemannInt (fun t => Rabs (proj (h t) + (- 1) * Rsum_nat (fun k => fk k t) K)) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)
        (fun x _ => continuity_pt_comp _ Rabs x (continuity_pt_plus _ _ x (Hproj_cont x) (continuity_pt_scal _ _ x (Hfk_sum_cont x))) (Rcontinuity_abs _))).
      set (dom_pr := gauss_fourier_cos_integrable a 0 (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)).
      assert (dom_sc : Riemann_integrable (fun t => 0 + tail_bd * gauss_fourier_cos a 0 t) (- INR N) (INR N)) by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact dom_pr]).
      eapply Rle_lt_trans; [exact (RiemannInt_P17 Hdiff_pr Habs_pr ltac:(pose proof (pos_INR N); lra)) |].
      eapply Rle_lt_trans; [apply (RiemannInt_P19 Habs_pr dom_sc ltac:(pose proof (pos_INR N); lra)) |].
      - intros x _; unfold gauss_fourier_cos; replace (2 * PI * 0 * x) with 0 by ring; rewrite cos_0, Rmult_1_r, Rplus_0_l.
        unfold fk; rewrite Hlin_sum; unfold h; rewrite Hproj_sc.
        replace (gauss_kernel a x * proj (c_mul (dirichlet_vm_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (- 2 * PI * xi * x))) + (- 1) * (gauss_kernel a x * proj (c_mul (dirichlet_vm_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x)))))
          with (gauss_kernel a x * (proj (c_mul (dirichlet_vm_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (- 2 * PI * xi * x))) - proj (c_mul (dirichlet_vm_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x))))) by ring.
        rewrite <- Hproj_lin, Rabs_mult, Rabs_pos_eq by apply gauss_kernel_nonneg.
        rewrite Rmult_comm; apply Rmult_le_compat_r; [apply gauss_kernel_nonneg |].
        replace (c_sub (c_mul (dirichlet_vm_val M chi Hchi sg Hsg x) (c_exp_cyl 0 (- 2 * PI * xi * x))) (c_mul (dirichlet_vm_partial chi (sg, x) K) (c_exp_cyl 0 (- 2 * PI * xi * x))))
          with (c_mul (c_sub (dirichlet_vm_val M chi Hchi sg Hsg x) (dirichlet_vm_partial chi (sg, x) K)) (c_exp_cyl 0 (- 2 * PI * xi * x)))
          by (destruct (dirichlet_vm_val M chi Hchi sg Hsg x), (dirichlet_vm_partial chi (sg, x) K), (c_exp_cyl 0 (- 2 * PI * xi * x)); unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [exact (Hproj_le _) |]; rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r.
        exact (proj1 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) x K).
      - pose proof (RiemannInt_P13 (RiemannInt_P14 _ _ 0) dom_pr dom_sc) as HA; rewrite RiemannInt_P15 in HA; unfold fct_cte in *.
        pose proof (gauss_kernel_int_le a N Ha) as Hgi.
        assert (Hnn : 0 <= tail_bd) by exact (Rle_trans _ _ _ (c_abs_nonneg _) (proj1 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) 0 K)).
        assert (Hgi_nn : 0 <= RiemannInt dom_pr).
        { pose proof (RiemannInt_P19 (RiemannInt_P14 (- INR N) (INR N) 0) dom_pr ltac:(pose proof (pos_INR N); lra)
            (fun x _ => ltac:(unfold fct_cte, gauss_fourier_cos; replace (2 * PI * 0 * x) with 0 by ring; rewrite cos_0, Rmult_1_r; apply gauss_kernel_nonneg))) as HH.
          rewrite RiemannInt_P15 in HH; lra. }
        match type of Hgi with RiemannInt ?p <= _ => rewrite (RiemannInt_P5 p dom_pr) in Hgi end.
        apply Rle_lt_trans with (tail_bd * / sqrt a); [nra |].
        apply Rmult_lt_compat_r with (r := / sqrt a) in Htail_lt; [| apply Rinv_0_lt_compat; exact Hsqa].
        replace (eps * sqrt a / 3 * / sqrt a) with (eps / 3) in Htail_lt by (field; lra); lra. }
    unfold R_dist; replace (RiemannInt (Hpr N) - g_lim)
      with ((RiemannInt (Hpr N) - RiemannInt pr_sum) + (RiemannInt pr_sum - Rsum_nat (fun k => proj (g_spec k)) K) + (Rsum_nat (fun k => proj (g_spec k)) K - g_lim)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |]; pose proof (Rabs_triang (RiemannInt (Hpr N) - RiemannInt pr_sum) (RiemannInt pr_sum - Rsum_nat (fun k => proj (g_spec k)) K)); rewrite Hsum_eq in *; lra. }
  split.
  - apply (Hside fst (fun z w => eq_refl) (fun c z => eq_refl) (fun z => proj1 (c_abs_components z)) (proj1 (continuity_gauss_vm_L M chi Hchi sg Hsg a xi Ha)) Hf_re (fst G)).
    + intros eps Heps; destruct (HGr eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- (proj1 (c_sum_components _ n)); exact (HN n Hn).
    + intros k x; exact (proj1 (continuity_gauss_vm_mode a chi sg xi k Ha) x).
    + intros k prk; exact (proj1 (Hterm_cv k prk (fun N => @continuity_implies_RiemannInt _ (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) (fun x _ => proj2 (continuity_gauss_vm_mode a chi sg xi k Ha) x)))).
    + intros K x; unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1; induction K; cbn [Rsum_nat c_sum];
        [unfold c_mul, c_zero; destruct (c_exp_cyl 0 _); cbn [fst snd]; ring |
         rewrite IHK; unfold c_add, c_mul; destruct (c_sum _ _), (c_mul _ _), (c_exp_cyl 0 _); cbn [fst snd]; ring].
  - apply (Hside snd (fun z w => eq_refl) (fun c z => eq_refl) (fun z => proj1 (proj2 (c_abs_components z))) (proj2 (continuity_gauss_vm_L M chi Hchi sg Hsg a xi Ha)) Hf_im (snd G)).
    + intros eps Heps; destruct (HGi eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- (proj2 (c_sum_components _ n)); exact (HN n Hn).
    + intros k x; exact (proj2 (continuity_gauss_vm_mode a chi sg xi k Ha) x).
    + intros k prk; exact (proj2 (Hterm_cv k (fun N => @continuity_implies_RiemannInt _ (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) (fun x _ => proj1 (continuity_gauss_vm_mode a chi sg xi k Ha) x)) prk)).
    + intros K x; unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1; induction K; cbn [Rsum_nat c_sum];
        [unfold c_mul, c_zero; destruct (c_exp_cyl 0 _); cbn [fst snd]; ring |
         rewrite IHK; unfold c_add, c_mul; destruct (c_sum _ _), (c_mul _ _), (c_exp_cyl 0 _); cbn [fst snd]; ring].
Qed.

(** ========================================================================= *)
(** 2. UNIFIED [-zeta'/zeta] EULER PRODUCT + PRIME CYLINDER + FFT + 3-4-1     *)
(** ========================================================================= *)

Theorem zeta_log_deriv_euler_prime_cylinder_bridge :
  forall (sg : R) (Hsg : 1 < sg) (lnB : R),
    lnB <> 0 ->
    (* (1) Euler product & log-derivative identity for all t *)
    (forall t : R,
      let Z := dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
      let V := dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
      let D := dirichlet_L_deriv_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
      V = c_mul (c_sub c_zero D) (c_inv Z) /\
      ~ c_is_zero Z /\
      c_lim (fun P => euler_partial (N09a_PrimeSieveLine.primes_up_to P) (sg, t)) Z) /\
    (* (2) Strict prime-power spiking across radix-4 & radix-13 Rader FFT towers *)
    (forall (p k : nat),
      is_prime_nat p -> (1 <= k)%nat ->
      c_lim (radix4_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
            (c_mul (c_scale (bvcyl_inv_rho (pp_cyl lnB p)) c_one) (c_exp_cyl (- sg * INR k * ln (INR p)) 0)) /\
      c_lim (radix13_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
            (c_mul (c_scale (bvcyl_inv_rho (pp_cyl lnB p)) c_one) (c_exp_cyl (- sg * INR k * ln (INR p)) 0))) /\
    (forall w : R,
      (forall p k : nat, is_prime_nat p -> (1 <= k)%nat -> w <> INR k * ln (INR p)) ->
      c_lim (radix4_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg w) c_zero /\
      c_lim (radix13_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg w) c_zero) /\
    (* (3) De la Vallee Poussin 3-4-1 log-derivative positivity *)
    (forall theta : R,
      0 <= 3 * fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg 0) +
           4 * fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg theta) +
               fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg (2 * theta))).
Proof.
  intros sg Hsg lnB HlnB.
  split; [intro t; exact (zeta_vm_eq_neg_log_deriv_and_euler sg Hsg t) |].
  split.
  - intros p k Hp Hk.
    destruct (proj1 (unbounded_radix_vm_fft_extract_prime_powers 4 1 chi_triv chi_triv_is_dirichlet sg Hsg ltac:(lia)) p k lnB Hp Hk HlnB) as [H4 Heq].
    destruct (proj1 (unbounded_radix_vm_fft_extract_prime_powers 13 1 chi_triv chi_triv_is_dirichlet sg Hsg ltac:(lia)) p k lnB Hp Hk HlnB) as [H13 _].
    assert (Hchi1 : cyl_decode (chi_triv (Nat.pow p k)) = c_one)
      by (unfold chi_triv; change (cyl_decode (cyl_finite 0 0)) with (c_exp_cyl 0 0); rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0; unfold c_one; f_equal; ring).
    rewrite Hchi1 in H4, H13, Heq; split;
      [destruct H4 as [Hr Hi]; split; intros e He; [destruct (Hr e He) as [N HN]; exists N; intros L HL; rewrite radix4_vm_mod_bin0_eq, <- Heq; exact (HN L HL) | destruct (Hi e He) as [N HN]; exists N; intros L HL; rewrite radix4_vm_mod_bin0_eq, <- Heq; exact (HN L HL)] |
       destruct H13 as [Hr Hi]; split; intros e He; [destruct (Hr e He) as [N HN]; exists N; intros L HL; rewrite radix13_vm_mod_bin0_eq, <- Heq; exact (HN L HL) | destruct (Hi e He) as [N HN]; exists N; intros L HL; rewrite radix13_vm_mod_bin0_eq, <- Heq; exact (HN L HL)]].
  - split.
    + intros w Hw; split;
        [exact (proj2 (unbounded_radix4_vm_fft_prime_spectrum 1 chi_triv chi_triv_is_dirichlet sg Hsg) w Hw) |
         exact (proj2 (unbounded_radix13_vm_fft_prime_spectrum 1 chi_triv chi_triv_is_dirichlet sg Hsg) w Hw)].
    + intro theta.
      assert (Hvm_cv : forall t, c_lim (von_mangoldt_partial (sg, t)) (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)).
      { intro t; destruct (dirichlet_vm_val_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg t) as [Hr Hi].
        split; intros e He;
          [destruct (Hr e He) as [N HN]; exists N; intros n Hn; rewrite von_mangoldt_partial_eq_triv; exact (HN n Hn) |
           destruct (Hi e He) as [N HN]; exists N; intros n Hn; rewrite von_mangoldt_partial_eq_triv; exact (HN n Hn)]. }
      exact (von_mangoldt_341_nonneg sg theta _ _ _ Hsg (Hvm_cv 0) (Hvm_cv theta) (Hvm_cv (2 * theta))).
Qed.

(** ========================================================================= *)
(** 3. PRIMITIVE L(s, chi): MELLIN-THETA (P87ao) + LOG-DERIVATIVE BRIDGE      *)
(** ========================================================================= *)

Theorem primitive_L_log_deriv_mellin_theta_bridge :
  forall (q : Z) (phi : Z -> R) (Hq : (1 < q)%Z) (Hprim : is_primitive_phase_char q phi),
    let chi := phase_char_cyl q phi in
    let Hchi := phase_char_cyl_is_dirichlet q phi (proj1 Hprim) in
    (* (1) Right half-plane Re(s) > 1: log-deriv, radix-4/13/Bohr Parseval & prime spikes *)
    (forall sg (Hsg : 1 < sg),
      (forall t, c_mul (dirichlet_L_val (Z.to_nat q) chi Hchi sg Hsg t)
                       (dirichlet_vm_val (Z.to_nat q) chi Hchi sg Hsg t) =
                 c_sub c_zero (dirichlet_L_deriv_val (Z.to_nat q) chi Hchi sg Hsg t)) /\
      Un_cv (radix4_vm_fft_parseval_avg (Z.to_nat q) chi Hchi sg Hsg)
            (dirichlet_vm_parseval_energy (Z.to_nat q) chi Hchi sg Hsg) /\
      Un_cv (radix13_vm_fft_parseval_avg (Z.to_nat q) chi Hchi sg Hsg)
            (dirichlet_vm_parseval_energy (Z.to_nat q) chi Hchi sg Hsg) /\
      (let pr_n := fun T (HT : 0 < T) =>
         @continuity_implies_RiemannInt (fun t => c_norm2 (dirichlet_vm_val (Z.to_nat q) chi Hchi sg Hsg t))
           (- T) T ltac:(lra) (fun x _ => proj2 (proj2 (dirichlet_vm_val_continuous (Z.to_nat q) chi Hchi sg Hsg)) x) in
       R_lim_inf (fun T => match Rlt_dec 0 T with
                           | left HT => / (2 * T) * RiemannInt (pr_n T HT)
                           | right _ => 0
                           end)
                 (dirichlet_vm_parseval_energy (Z.to_nat q) chi Hchi sg Hsg))) /\
    (* (2) Critical strip 0 < Re(s) < 1: Mellin-theta functional equation (P87ao) *)
    (forall (s L L' : C),
      in_critical_strip s ->
      c_lim (dirichlet_L_partial chi s) L ->
      c_lim (dirichlet_L_partial (phase_char_cyl q (fun n => - phi n)) (1 - fst s, - snd s)) L' ->
      (c_is_zero L <-> c_is_zero L')).
Proof.
  intros q phi Hq Hprim chi Hchi.
  split.
  - intros sg Hsg; repeat split.
    + intro t; exact (dirichlet_vm_is_neg_log_deriv (Z.to_nat q) chi Hchi sg Hsg t).
    + exact (unbounded_radix4_vm_fft_parseval (Z.to_nat q) chi Hchi sg Hsg).
    + exact (unbounded_radix13_vm_fft_parseval (Z.to_nat q) chi Hchi sg Hsg).
    + exact (unbounded_bohr_vm_parseval (Z.to_nat q) chi Hchi sg Hsg).
  - intros s L L' Hstrip HL HL'.
    exact (complex_primitive_L_functional_eq_zero_iff q phi s L L' Hq Hprim Hstrip HL HL').
Qed.
