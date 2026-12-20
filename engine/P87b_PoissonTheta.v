(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87b_PoissonTheta.v — Jacobi Theta Modularity & Shifted Odd Poisson Summation
    (P87 series).

    Re-exports [P87b1_ShiftedPoissonEven] and proves:
      1. [jacobi_theta_modular]: [x0 = 0] specialization [theta(1/t) = sqrt t * theta(t)].
      2. [shifted_poisson_odd]: for ALL [t > 0] and [Rabs x0 < 1],
           [- 4 * PI / sqrt t * sum k * sin(2*PI*k*x0) * exp(-PI*k^2/t) -> F_heat_d1 t Ht x0].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N09b_RiemannCalculusLine N11_GaussianLine
                        P85g1_RiemannCalculus P85i_JacobiTheta
                        P85k_DirichletKernel P85h1_HeatKernelC1
                        P85h2_HeatFourierCoeff P87a_DirichletLocalisation.
From SBP Require Export P87b1_ShiftedPoissonEven.

Open Scope R_scope.

Theorem jacobi_theta_modular : forall t T1 T2,
  0 < t ->
  Un_cv (theta_partial t) T1 ->
  Un_cv (theta_partial (/ t)) T2 ->
  T2 = sqrt t * T1.
Proof.
  intros t T1 T2 Ht HT1 HT2.
  assert (Hsqt : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
  assert (HF0 : F_heat t Ht 0 = T1).
  { pose proof (F_heat_spec t Ht 0) as H0.
    assert (H0' : Un_cv (theta_partial t) (F_heat t Ht 0)).
    { intros eps Heps. destruct (H0 eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite <- theta_is_periodized_at_0. apply HN; exact Hn. }
    exact (UL_sequence _ _ _ H0' HT1). }
  pose proof (shifted_poisson_even t Ht 0) as Hcv0.
  assert (Hcv1 : Un_cv (fun K => / sqrt t * theta_partial (/ t) K) T1).
  { rewrite <- HF0. intros eps Heps. destruct (Hcv0 eps Heps) as [N HN]. exists N. intros K HK.
    replace (theta_partial (/ t) K)
      with (1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * 0) * gauss_kernel (/ t) (INR (S k))) K).
    - apply HN; exact HK.
    - unfold theta_partial, psi_partial. do 2 f_equal.
      assert (Hc0 : forall k, cos (2 * PI * INR k * 0) = 1)
        by (intros k; replace (2 * PI * INR k * 0) with 0 by ring; exact cos_0).
      clear - Hc0; induction K as [| j IH]; cbn [Rsum_nat];
        [reflexivity | rewrite IH, Hc0; ring]. }
  assert (Hcv2 : Un_cv (fun K => / sqrt t * theta_partial (/ t) K) (/ sqrt t * T2)).
  { intros eps Heps. destruct (HT2 (eps * sqrt t) ltac:(nra)) as [N HN]. exists N. intros K HK.
    specialize (HN K HK). unfold R_dist in *.
    replace (/ sqrt t * theta_partial (/ t) K - / sqrt t * T2)
      with (/ sqrt t * (theta_partial (/ t) K - T2)) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq (/ sqrt t)) by (left; apply Rinv_0_lt_compat; exact Hsqt).
    apply Rmult_lt_compat_l with (r := / sqrt t) in HN; [| apply Rinv_0_lt_compat; exact Hsqt].
    replace (/ sqrt t * (eps * sqrt t)) with eps in HN by (field; lra). exact HN. }
  pose proof (UL_sequence _ _ _ Hcv1 Hcv2) as Heq.
  apply Rmult_eq_reg_l with (/ sqrt t); [| pose proof (Rinv_0_lt_compat _ Hsqt); lra].
  rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra. symmetry; exact Heq.
Qed.

Theorem shifted_poisson_odd : forall t (Ht : 0 < t) (x0 : R),
  Rabs x0 < 1 ->
  Un_cv (fun K =>
    - 4 * PI / sqrt t * Rsum_nat (fun k =>
      INR (S k) * sin (2 * PI * INR (S k) * x0) * gauss_kernel (/ t) (INR (S k))) K)
    (F_heat_d1 t Ht x0).
Proof.
  intros t Ht x0 Hx0.
  pose proof PI_RGT_0 as Hpi.
  assert (Hsqt : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
  set (Fsum := fun K x =>
    / sqrt t * (1 + 2 * Rsum_nat (fun k =>
      cos (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K)).
  set (Fsum' := fun K x =>
    - 4 * PI / sqrt t * Rsum_nat (fun k =>
      INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K).
  assert (HS_deriv : forall K x, derivable_pt_lim (Fsum K) x (Fsum' K x)).
  { intros K x. unfold Fsum, Fsum'.
    assert (Hterm : forall k, derivable_pt_lim
      (fun u => cos (2 * PI * INR (S k) * u) * gauss_kernel (/ t) (INR (S k))) x
      (- (2 * PI * INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))))).
    { intros k.
      assert (Hc : derivable_pt_lim (fun u => cos (2 * PI * INR (S k) * u)) x
                                    (- sin (2 * PI * INR (S k) * x) * (2 * PI * INR (S k)))).
      { assert (Hl : derivable_pt_lim (fun u => 2 * PI * INR (S k) * u) x (2 * PI * INR (S k))).
        { intros eps Heps; exists (mkposreal 1 Rlt_0_1); intros h Hh _.
          replace ((2 * PI * INR (S k) * (x + h) - 2 * PI * INR (S k) * x) / h - 2 * PI * INR (S k))
            with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps. }
        exact (derivable_pt_lim_comp (fun u => 2 * PI * INR (S k) * u) cos x _ _ Hl
                 (derivable_pt_lim_cos _)). }
      replace (- (2 * PI * INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))))
        with ((- sin (2 * PI * INR (S k) * x) * (2 * PI * INR (S k))) * gauss_kernel (/ t) (INR (S k)) +
              cos (2 * PI * INR (S k) * x) * 0) by ring.
      exact (derivable_pt_lim_mult (fun u => cos (2 * PI * INR (S k) * u))
               (fun _ => gauss_kernel (/ t) (INR (S k))) x _ 0 Hc
               (derivable_pt_lim_const _ x)). }
    assert (Hsum_d : derivable_pt_lim
      (fun u => Rsum_nat (fun k => cos (2 * PI * INR (S k) * u) * gauss_kernel (/ t) (INR (S k))) K) x
      (Rsum_nat (fun k => - (2 * PI * INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k)))) K)).
    { induction K as [| k IH]; cbn [Rsum_nat];
        [apply derivable_pt_lim_const | apply derivable_pt_lim_plus; [exact IH | apply Hterm]]. }
    assert (Hopp : Rsum_nat (fun k => - (2 * PI * INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k)))) K =
                   - (2 * PI * Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K)).
    { clear; induction K as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]. }
    rewrite Hopp in Hsum_d.
    replace (- 4 * PI / sqrt t * Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K)
      with (/ sqrt t * (0 + 2 * - (2 * PI * Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K)))
      by (field; lra).
    apply derivable_pt_lim_scal, derivable_pt_lim_plus;
      [apply derivable_pt_lim_const | apply derivable_pt_lim_scal; exact Hsum_d]. }
  set (r := exp (- PI / (2 * t))).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; assert (Hinv : 0 < / (2 * t)) by (apply Rinv_0_lt_compat; lra); unfold Rdiv; nra).
  set (B := 8 * sqrt t / (1 - r)).
  assert (HB0 : 0 < B) by (unfold B; apply Rdiv_lt_0_compat; lra).
  assert (Hterm_bd : forall k x,
    Rabs (INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) <=
    (2 * t / PI) * pow r (S k)).
  { intros k x.
    rewrite !Rabs_mult, (Rabs_pos_eq (INR (S k))) by apply pos_INR.
    rewrite (Rabs_pos_eq (gauss_kernel (/ t) (INR (S k)))) by apply gauss_kernel_nonneg.
    pose proof (SIN_bound (2 * PI * INR (S k) * x)) as Hsin.
    assert (Hsa : Rabs (sin (2 * PI * INR (S k) * x)) <= 1) by (apply Rabs_le; lra).
    assert (Hk1 : 1 <= INR (S k)) by (rewrite S_INR; pose proof (pos_INR k); lra).
    assert (Hg_le : gauss_kernel (/ t) (INR (S k)) <= exp (- (PI / t) * INR (S k))).
    { unfold gauss_kernel.
      assert (Hle : - PI * / t * INR (S k) * INR (S k) <= - (PI / t) * INR (S k)).
      { unfold Rdiv. assert (Hinv : 0 < / t) by (apply Rinv_0_lt_compat; lra).
        assert (Hp : 0 < PI * / t) by nra.
        assert (Hkk : INR (S k) <= INR (S k) * INR (S k)) by nra.
        replace (- PI * / t * INR (S k) * INR (S k))
          with (- (PI * / t) * (INR (S k) * INR (S k))) by ring.
        nra. }
      destruct Hle as [Hl | ->]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
    pose proof (exp_half_dom_linear (PI / t) (INR (S k)) ltac:(apply Rdiv_lt_0_compat; lra) ltac:(apply pos_INR)) as Hlin.
    replace (2 / (PI / t)) with (2 * t / PI) in Hlin by (field; lra).
    replace (pow r (S k)) with (exp (- (PI / t) * INR (S k) / 2))
      by (unfold r; rewrite pow_exp_INR; f_equal; field; lra).
    pose proof (pos_INR (S k)). pose proof (gauss_kernel_nonneg (/ t) (INR (S k))).
    pose proof (Rabs_pos (sin (2 * PI * INR (S k) * x))).
    assert (Hs1 : INR (S k) * Rabs (sin (2 * PI * INR (S k) * x)) <= INR (S k)) by nra.
    assert (Hs2 : INR (S k) * Rabs (sin (2 * PI * INR (S k) * x)) * gauss_kernel (/ t) (INR (S k))
                  <= INR (S k) * exp (- (PI / t) * INR (S k))).
    { apply Rmult_le_compat; [nra | exact (gauss_kernel_nonneg (/ t) (INR (S k))) | exact Hs1 | exact Hg_le]. }
    lra. }
  assert (Htail_S' : forall M K x, (M <= K)%nat ->
    Rabs (Fsum' K x - Fsum' M x) <= B * pow r (S M)).
  { intros M K x HMK. unfold Fsum'.
    replace (- 4 * PI / sqrt t * Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K -
             - 4 * PI / sqrt t * Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) M)
      with (- (4 * PI / sqrt t) * (Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K -
                                   Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) M)) by (field; lra).
    rewrite Rabs_mult, Rabs_Ropp, Rabs_pos_eq by (left; apply Rdiv_lt_0_compat; lra).
    assert (Hdiff_bd : Rabs (Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) K -
                             Rsum_nat (fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))) M) <=
                       (2 * t / PI) * (Rsum_nat (fun k => pow r (S k)) K - Rsum_nat (fun k => pow r (S k)) M)).
    { set (fn := fun k => INR (S k) * sin (2 * PI * INR (S k) * x) * gauss_kernel (/ t) (INR (S k))).
      change (Rabs (Rsum_nat fn K - Rsum_nat fn M) <= (2 * t / PI) * (Rsum_nat (fun k => pow r (S k)) K - Rsum_nat (fun k => pow r (S k)) M)).
      induction K as [| j IH]; [assert (M = O) by lia; subst; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra |].
      destruct (le_lt_dec M j) as [Hle | Hgt].
      - specialize (IH Hle). cbn [Rsum_nat].
        replace (Rsum_nat fn j + fn j - Rsum_nat fn M) with ((Rsum_nat fn j - Rsum_nat fn M) + fn j) by ring.
        eapply Rle_trans; [apply Rabs_triang |].
        pose proof (Hterm_bd j x) as Htb. fold (fn j) in Htb.
        assert (Ht2 : 0 < 2 * t / PI) by (apply Rdiv_lt_0_compat; lra).
        replace (Rsum_nat (fun k => pow r (S k)) j + pow r (S j) - Rsum_nat (fun k => pow r (S k)) M)
          with ((Rsum_nat (fun k => pow r (S k)) j - Rsum_nat (fun k => pow r (S k)) M) + pow r (S j)) by ring.
        lra.
      - assert (M = S j) by lia; subst; rewrite !Rminus_diag_eq, Rabs_R0 by reflexivity; lra. }
    assert (Hsum_r : Rsum_nat (fun k => pow r (S k)) K - Rsum_nat (fun k => pow r (S k)) M <=
                     pow r (S M) / (1 - r)).
    { assert (Htail : forall n, Rsum_nat (fun k => pow r (S k)) (M + n)%nat - Rsum_nat (fun k => pow r (S k)) M =
                                pow r (S M) * Rsum_nat (fun k => pow r k) n).
      { induction n as [| n IH]; [rewrite Nat.add_0_r; cbn [Rsum_nat]; ring |].
        rewrite Nat.add_succ_r; cbn [Rsum_nat].
        replace (Rsum_nat (fun k => pow r (S k)) (M + n)%nat + pow r (S (M + n)) - Rsum_nat (fun k => pow r (S k)) M)
          with ((Rsum_nat (fun k => pow r (S k)) (M + n)%nat - Rsum_nat (fun k => pow r (S k)) M) + pow r (S (M + n))) by ring.
        rewrite IH. replace (S (M + n))%nat with (S M + n)%nat by lia. rewrite pow_add. ring. }
      replace K with (M + (K - M))%nat by lia.
      rewrite Htail.
      pose proof (geom_Rsum_bound r (K - M) Hr0 Hr1) as Hgb.
      pose proof (pow_lt r (S M) Hr0). pose proof (pow_lt r (K - M) Hr0).
      assert (Hi : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
      unfold Rdiv in *.
      assert (Hnum : (1 - pow r (K - M)) * / (1 - r) <= / (1 - r)) by nra.
      rewrite Hgb.
      apply Rmult_le_compat_l; [left; apply pow_lt; exact Hr0 | exact Hnum]. }
    assert (Hcoef : 4 * PI / sqrt t * ((2 * t / PI) * (pow r (S M) / (1 - r))) = B * pow r (S M)).
    { unfold B. replace t with (sqrt t * sqrt t) at 2 by (apply sqrt_sqrt; lra). field; lra. }
    rewrite <- Hcoef.
    assert (H4p : 0 < 4 * PI / sqrt t) by (apply Rdiv_lt_0_compat; lra).
    assert (H2t : 0 < 2 * t / PI) by (apply Rdiv_lt_0_compat; lra).
    apply Rmult_le_compat_l; [left; exact H4p |].
    eapply Rle_trans; [exact Hdiff_bd |].
    apply Rmult_le_compat_l; [left; exact H2t | exact Hsum_r]. }
  destruct (F_heat_C1_on_open_unit t Ht) as [HF_der _].
  pose proof (HF_der x0 Hx0) as Hfx0.
  assert (Hmvt_lim : forall M, Rabs (F_heat_d1 t Ht x0 - Fsum' M x0) <= B * pow r (S M)).
  { intros M.
    set (e1 := B * pow r (S M)).
    destruct (Rle_lt_dec (Rabs (F_heat_d1 t Ht x0 - Fsum' M x0)) e1) as [Hle | Hgt]; [exact Hle | exfalso].
    set (delta := (Rabs (F_heat_d1 t Ht x0 - Fsum' M x0) - e1) / 3).
    assert (Hdel0 : 0 < delta) by (unfold delta; lra).
    destruct (Hfx0 delta Hdel0) as [d1 Hd1].
    destruct (HS_deriv M x0 delta Hdel0) as [d2 Hd2].
    set (h := Rmin ((1 - Rabs x0) / 2) (Rmin (pos d1) (pos d2)) / 2).
    assert (Hh0 : 0 < h)
      by (unfold h; pose proof (cond_pos d1); pose proof (cond_pos d2);
          apply Rdiv_lt_0_compat; [apply Rmin_pos; [apply Rdiv_lt_0_compat; lra | apply Rmin_pos; lra] | lra]).
    assert (Hh1 : Rabs h < pos d1)
      by (rewrite Rabs_pos_eq by lra; unfold h;
          pose proof (cond_pos d1); pose proof (cond_pos d2);
          pose proof (Rmin_r ((1 - Rabs x0) / 2) (Rmin (pos d1) (pos d2)));
          pose proof (Rmin_l (pos d1) (pos d2)); lra).
    assert (Hh2 : Rabs h < pos d2)
      by (rewrite Rabs_pos_eq by lra; unfold h;
          pose proof (cond_pos d1); pose proof (cond_pos d2);
          pose proof (Rmin_r ((1 - Rabs x0) / 2) (Rmin (pos d1) (pos d2)));
          pose proof (Rmin_r (pos d1) (pos d2)); lra).
    specialize (Hd1 h ltac:(lra) Hh1).
    specialize (Hd2 h ltac:(lra) Hh2).
    assert (Hfin : forall K, (M <= K)%nat ->
      Rabs ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) <= e1).
    { intros K HMK.
      destruct (MVT_cor2 (fun u => Fsum K u - Fsum M u) (fun u => Fsum' K u - Fsum' M u) x0 (x0 + h) ltac:(lra)
                  (fun u _ => derivable_pt_lim_minus _ _ u _ _ (HS_deriv K u) (HS_deriv M u)))
        as [c [Hmv _]].
      replace ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h)
        with (((Fsum K (x0 + h) - Fsum M (x0 + h)) - (Fsum K x0 - Fsum M x0)) / h) by (field; lra).
      rewrite Hmv.
      replace (((Fsum' K c - Fsum' M c) * (x0 + h - x0)) / h) with (Fsum' K c - Fsum' M c) by (field; lra).
      exact (Htail_S' M K c HMK). }
    assert (Hlim_h : Rabs ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) <= e1).
    { destruct (Rle_lt_dec (Rabs ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h)) e1)
        as [Hl | Hg]; [exact Hl | exfalso].
      set (e2 := (Rabs ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) - e1) / 2).
      assert (He2 : 0 < e2) by (unfold e2; lra).
      destruct (shifted_poisson_even t Ht (x0 + h) (e2 * h / 2) ltac:(apply Rdiv_lt_0_compat; nra)) as [K1 HK1].
      destruct (shifted_poisson_even t Ht x0 (e2 * h / 2) ltac:(apply Rdiv_lt_0_compat; nra)) as [K2 HK2].
      set (K := Nat.max M (Nat.max K1 K2)).
      pose proof (Hfin K ltac:(unfold K; lia)) as Hfk.
      pose proof (HK1 K ltac:(unfold K; lia)) as H1.
      pose proof (HK2 K ltac:(unfold K; lia)) as H2.
      unfold R_dist in H1, H2; fold (Fsum K (x0 + h)) in H1; fold (Fsum K x0) in H2.
      assert (Hdf : Rabs (((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) -
                          ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h)) < e2).
      { replace (((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) -
                 ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h))
          with (((F_heat t Ht (x0 + h) - Fsum K (x0 + h)) - (F_heat t Ht x0 - Fsum K x0)) / h) by (field; lra).
        unfold Rdiv; rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq h) by lra.
        apply Rmult_lt_reg_r with h; [exact Hh0 |].
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
        eapply Rle_lt_trans; [apply Rabs_triang |].
        rewrite Rabs_Ropp, (Rabs_minus_sym (F_heat t Ht (x0 + h))), (Rabs_minus_sym (F_heat t Ht x0)). unfold e2 in *; lra. }
      pose proof (Rabs_triang (((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) -
                               ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h))
                              ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h)) as Htr.
      replace ((((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) -
                ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h)) +
               ((Fsum K (x0 + h) - Fsum K x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h))
        with ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h) in Htr by ring.
      unfold e2 in *; lra. }
    assert (Htri : Rabs (F_heat_d1 t Ht x0 - Fsum' M x0) <=
                   Rabs ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - F_heat_d1 t Ht x0) +
                   Rabs ((Fsum M (x0 + h) - Fsum M x0) / h - Fsum' M x0) +
                   Rabs ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h)).
    { replace (F_heat_d1 t Ht x0 - Fsum' M x0)
        with (- ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - F_heat_d1 t Ht x0) +
              ((Fsum M (x0 + h) - Fsum M x0) / h - Fsum' M x0) +
              ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - (Fsum M (x0 + h) - Fsum M x0) / h)) by ring.
      eapply Rle_trans; [apply Rabs_triang |].
      pose proof (Rabs_triang (- ((F_heat t Ht (x0 + h) - F_heat t Ht x0) / h - F_heat_d1 t Ht x0))
                              ((Fsum M (x0 + h) - Fsum M x0) / h - Fsum' M x0)) as Htr.
      rewrite Rabs_Ropp in Htr. lra. }
    unfold delta in *; lra. }
  intros eps Heps.
  destruct (pow_lt_1_zero r ltac:(rewrite Rabs_pos_eq; lra) (eps / (B + 1)) ltac:(apply Rdiv_lt_0_compat; lra))
    as [M HM].
  exists M. intros K HK.
  pose proof (Hmvt_lim K) as Hk.
  pose proof (HM (S K) ltac:(lia)) as HKs.
  unfold R_dist in *; rewrite Rabs_pos_eq in HKs by (left; apply pow_lt; exact Hr0).
  fold (Fsum' K x0). rewrite Rabs_minus_sym.
  apply Rle_lt_trans with (B * pow r (S K)); [exact Hk |].
  apply Rlt_trans with (B * (eps / (B + 1))); [nra |].
  apply Rmult_lt_reg_r with (B + 1); [lra |].
  replace (B * (eps / (B + 1)) * (B + 1)) with (B * eps) by (field; lra). nra.
Qed.

