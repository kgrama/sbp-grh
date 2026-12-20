(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85h2_HeatFourierCoeff.v — Exact Fourier Cosine Coefficients of the
    Periodized Gaussian Heat Kernel `F_heat` on `[0, 1/2]` (P85 series).

    Composes `P85g_FourierIntegral`, `P85k_DirichletKernel`, and `P85h1_HeatKernelC1`:
      `2 * int_0^(1/2) F_heat(x) * cos(2 * PI * k * x) dx = (1 / sqrt t) * g_{1/t}(k)`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N09_RadialDecayLine N11_GaussianLine
                        P85g_FourierIntegral P85h_PoissonPeriodize
                        P85k_DirichletKernel P85h1_HeatKernelC1.

Open Scope R_scope.

Lemma cos_2PI_k_shift : forall k x n,
  cos (2 * PI * INR k * (x + INR n)) = cos (2 * PI * INR k * x).
Proof.
  intros k x n. induction n as [| m IH].
  - cbn [INR]. rewrite Rplus_0_r. reflexivity.
  - rewrite S_INR.
    replace (2 * PI * INR k * (x + (INR m + 1)))
      with (2 * PI * INR k * (x + INR m) + INR (2 * k) * PI)
      by (rewrite mult_INR; change (INR 2) with 2; ring).
    rewrite cos_plus, sin_INR_PI.
    assert (Hcos2k : cos (INR (2 * k) * PI) = 1).
    { clear. induction k as [| j IHj].
      - cbn [Nat.mul INR]. rewrite Rmult_0_l. apply cos_0.
      - replace (2 * S j)%nat with (S (S (2 * j))) by lia.
        rewrite !S_INR.
        replace ((INR (2 * j) + 1 + 1) * PI) with (INR (2 * j) * PI + PI + PI) by ring.
        rewrite !cos_plus, !sin_PI, !cos_PI, IHj. ring. }
    rewrite Hcos2k. lra.
Qed.

Lemma cos_2PI_k_shift_neg : forall k x n,
  cos (2 * PI * INR k * (x - INR n)) = cos (2 * PI * INR k * x).
Proof.
  intros k x n.
  pose proof (cos_2PI_k_shift k (x - INR n) n) as H.
  replace (x - INR n + INR n) with x in H by ring. symmetry; exact H.
Qed.

Theorem gauss_period_fourier_coeff : forall t (Ht : 0 < t) (k : nat)
  (pr : Riemann_integrable (fun x => F_heat t Ht x * cos (2 * PI * INR k * x)) 0 (1 / 2)),
  2 * RiemannInt pr = / sqrt t * gauss_kernel (/ t) (INR k).
Proof.
  intros t Ht k pr.
  pose proof PI_RGT_0 as Hpi.
  assert (Hcont_F : forall x, - (1 / 2) <= x <= 1 / 2 -> continuity_pt (F_heat t Ht) x).
  { intros x [Hx1 Hx2].
    destruct (F_heat_C1_on_half t Ht) as [Hd _].
    destruct (Rle_lt_dec 0 x) as [Hp | Hn].
    - apply derivable_continuous_pt; eexists; apply Hd; lra.
    - assert (Hopp : continuity_pt (fun u => F_heat t Ht (- u)) x).
      { apply (continuity_pt_comp Ropp (F_heat t Ht) x).
        - apply derivable_continuous_pt; exists (- 1); intros e0 He0; exists (mkposreal 1 ltac:(lra));
          intros h Hh _; replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He0.
        - apply derivable_continuous_pt; eexists; apply Hd; lra. }
      intros eps Heps; destruct (Hopp eps Heps) as [d [Hdp Hdc]]; exists d; split; [exact Hdp |].
      intros y Hy. rewrite <- (F_heat_even t Ht y), <- (F_heat_even t Ht x). apply Hdc; exact Hy. }
  assert (Hcont_c : continuity (fun x => cos (2 * PI * INR k * x))).
  { intros x. apply (continuity_pt_comp (fun u => 2 * PI * INR k * u) cos x);
      [apply derivable_continuous_pt; exists (2 * PI * INR k); intros e0 He0; exists (mkposreal 1 ltac:(lra));
       intros h Hh _; replace ((2 * PI * INR k * (x + h) - 2 * PI * INR k * x) / h - 2 * PI * INR k) with 0 by (field; exact Hh);
       rewrite Rabs_R0; exact He0
      | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos]. }
  assert (Hpr_sym : Riemann_integrable (fun x => F_heat t Ht x * cos (2 * PI * INR k * x)) (- (1 / 2)) (1 / 2)).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply continuity_pt_mult; [apply Hcont_F; exact Hx | apply Hcont_c]]. }
  assert (H2_eq : 2 * RiemannInt pr = RiemannInt Hpr_sym).
  { symmetry. apply RiemannInt_even; [lra | | intros x Hx; apply continuity_pt_mult; [apply Hcont_F; exact Hx | apply Hcont_c]].
    intros x. rewrite F_heat_even. replace (2 * PI * INR k * - x) with (- (2 * PI * INR k * x)) by ring.
    rewrite cos_neg; reflexivity. }
  rewrite H2_eq.
  assert (Hpart_int : forall N : nat,
    forall (prP : Riemann_integrable (fun x => gauss_shift_partial t x N * cos (2 * PI * INR k * x)) (- (1 / 2)) (1 / 2))
           (prG : Riemann_integrable (gauss_fourier_cos t (INR k)) (- (INR N + 1 / 2)) (INR N + 1 / 2)),
    RiemannInt prP = RiemannInt prG).
  { induction N as [| m IH]; intros prP prG.
    - assert (Heq : forall a b, a = - (1 / 2) -> b = 1 / 2 ->
        forall p : Riemann_integrable (gauss_fourier_cos t (INR k)) a b, RiemannInt prP = RiemannInt p).
      { intros a b -> -> p. apply RiemannInt_P18; [lra | intros x _; unfold gauss_shift_partial, gauss_fourier_cos; cbn [Rsum_nat]; ring]. }
      exact (Heq (- (INR 0 + 1 / 2)) (INR 0 + 1 / 2) ltac:(cbn [INR]; lra) ltac:(cbn [INR]; lra) prG).
    - assert (Hcont_p : forall j, continuity (fun x => gauss_shift_partial t x j * cos (2 * PI * INR k * x))).
      { intros j x. apply continuity_pt_mult; [| apply Hcont_c].
        unfold gauss_shift_partial. apply continuity_pt_plus;
          [apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv |].
        induction j as [| i IHi]; cbn [Rsum_nat]; [apply continuity_pt_const; unfold constant; intros; reflexivity |].
        apply continuity_pt_plus; [exact IHi | apply continuity_pt_plus].
        - apply (continuity_pt_comp (fun u => u + INR (S i)) (gauss_kernel t) x);
            [apply continuity_pt_plus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                       | apply continuity_pt_const; unfold constant; intros; reflexivity]
            | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv].
        - apply (continuity_pt_comp (fun u => u - INR (S i)) (gauss_kernel t) x);
            [apply continuity_pt_minus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                        | apply continuity_pt_const; unfold constant; intros; reflexivity]
            | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]. }
      set (pr_m := continuity_implies_RiemannInt (ltac:(lra) : - (1 / 2) <= 1 / 2) (fun x _ => Hcont_p m x)).
      set (pr_Gm := gauss_fourier_cos_integrable t (INR k) (- (INR m + 1 / 2)) (INR m + 1 / 2)
                      ltac:(pose proof (pos_INR m); lra)).
      assert (Hpr_plus : Riemann_integrable (fun x => gauss_kernel t (x + INR (S m)) * cos (2 * PI * INR k * x)) (- (1 / 2)) (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_mult; [| apply Hcont_c]].
        apply (continuity_pt_comp (fun u => u + INR (S m)) (gauss_kernel t) x);
          [apply continuity_pt_plus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                     | apply continuity_pt_const; unfold constant; intros; reflexivity]
          | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]. }
      assert (Hpr_minus : Riemann_integrable (fun x => gauss_kernel t (x - INR (S m)) * cos (2 * PI * INR k * x)) (- (1 / 2)) (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_mult; [| apply Hcont_c]].
        apply (continuity_pt_comp (fun u => u - INR (S m)) (gauss_kernel t) x);
          [apply continuity_pt_minus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                      | apply continuity_pt_const; unfold constant; intros; reflexivity]
          | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]. }
      assert (Hpr_R : Riemann_integrable (gauss_fourier_cos t (INR k)) (INR m + 1 / 2) (INR (S m) + 1 / 2))
        by (apply gauss_fourier_cos_integrable; rewrite S_INR; lra).
      assert (Hpr_L : Riemann_integrable (gauss_fourier_cos t (INR k)) (- (INR (S m) + 1 / 2)) (- (INR m + 1 / 2)))
        by (apply gauss_fourier_cos_integrable; rewrite S_INR; lra).
      assert (Hshift_R : RiemannInt Hpr_plus = RiemannInt Hpr_R).
      { assert (Hsub1 : Riemann_integrable (fun u => 1 * gauss_fourier_cos t (INR k) (1 * u + INR (S m))) (- (1 / 2)) (1 / 2)).
        { apply continuity_implies_RiemannInt; [lra | intros u _; apply continuity_pt_scal].
          apply (continuity_pt_comp (fun w => 1 * w + INR (S m)) (gauss_fourier_cos t (INR k)) u);
            [apply derivable_continuous_pt; exists 1; intros e0 He0; exists (mkposreal 1 ltac:(lra));
             intros h Hh _; replace ((1 * (u + h) + INR (S m) - (1 * u + INR (S m))) / h - 1) with 0 by (field; exact Hh);
             rewrite Rabs_R0; exact He0
            | apply gauss_fourier_cos_continuous]. }
        assert (HprR' : Riemann_integrable (gauss_fourier_cos t (INR k)) (1 * - (1 / 2) + INR (S m)) (1 * (1 / 2) + INR (S m)))
          by (apply gauss_fourier_cos_integrable; lra).
        pose proof (RiemannInt_lin_subst (gauss_fourier_cos t (INR k)) 1 (INR (S m)) (- (1 / 2)) (1 / 2)
                      Hsub1 HprR' Rlt_0_1 ltac:(lra) (fun u _ => gauss_fourier_cos_continuous t (INR k) u)) as Hls.
        assert (He1 : RiemannInt Hpr_plus = RiemannInt Hsub1).
        { apply RiemannInt_P18; [lra | intros u _; unfold gauss_fourier_cos; rewrite Rmult_1_l;
            replace (1 * u + INR (S m)) with (u + INR (S m)) by ring; rewrite cos_2PI_k_shift; ring]. }
        assert (He2 : RiemannInt HprR' = RiemannInt Hpr_R).
        { assert (Hgen : forall a b, a = INR m + 1 / 2 -> b = INR (S m) + 1 / 2 ->
            forall p : Riemann_integrable (gauss_fourier_cos t (INR k)) a b, RiemannInt p = RiemannInt Hpr_R)
            by (intros a b -> -> p; apply RiemannInt_P5).
          exact (Hgen (1 * - (1 / 2) + INR (S m)) (1 * (1 / 2) + INR (S m)) ltac:(rewrite S_INR; lra) ltac:(lra) HprR'). }
        lra. }
      assert (Hshift_L : RiemannInt Hpr_minus = RiemannInt Hpr_L).
      { assert (Hsub1 : Riemann_integrable (fun u => 1 * gauss_fourier_cos t (INR k) (1 * u + (- INR (S m)))) (- (1 / 2)) (1 / 2)).
        { apply continuity_implies_RiemannInt; [lra | intros u _; apply continuity_pt_scal].
          apply (continuity_pt_comp (fun w => 1 * w + - INR (S m)) (gauss_fourier_cos t (INR k)) u);
            [apply derivable_continuous_pt; exists 1; intros e0 He0; exists (mkposreal 1 ltac:(lra));
             intros h Hh _; replace ((1 * (u + h) + - INR (S m) - (1 * u + - INR (S m))) / h - 1) with 0 by (field; exact Hh);
             rewrite Rabs_R0; exact He0
            | apply gauss_fourier_cos_continuous]. }
        assert (HprL' : Riemann_integrable (gauss_fourier_cos t (INR k)) (1 * - (1 / 2) + - INR (S m)) (1 * (1 / 2) + - INR (S m)))
          by (apply gauss_fourier_cos_integrable; lra).
        pose proof (RiemannInt_lin_subst (gauss_fourier_cos t (INR k)) 1 (- INR (S m)) (- (1 / 2)) (1 / 2)
                      Hsub1 HprL' Rlt_0_1 ltac:(lra) (fun u _ => gauss_fourier_cos_continuous t (INR k) u)) as Hls.
        assert (He1 : RiemannInt Hpr_minus = RiemannInt Hsub1).
        { apply RiemannInt_P18; [lra | intros u _; unfold gauss_fourier_cos; rewrite Rmult_1_l;
            replace (1 * u + - INR (S m)) with (u - INR (S m)) by ring; rewrite cos_2PI_k_shift_neg; ring]. }
        assert (He2 : RiemannInt HprL' = RiemannInt Hpr_L).
        { assert (Hgen : forall a b, a = - (INR (S m) + 1 / 2) -> b = - (INR m + 1 / 2) ->
            forall p : Riemann_integrable (gauss_fourier_cos t (INR k)) a b, RiemannInt p = RiemannInt Hpr_L)
            by (intros a b -> -> p; apply RiemannInt_P5).
          exact (Hgen (1 * - (1 / 2) + - INR (S m)) (1 * (1 / 2) + - INR (S m)) ltac:(lra) ltac:(rewrite S_INR; lra) HprL'). }
        lra. }
      assert (Hsum1 : Riemann_integrable (fun x => gauss_shift_partial t x m * cos (2 * PI * INR k * x) +
                                                   1 * (gauss_kernel t (x + INR (S m)) * cos (2 * PI * INR k * x))) (- (1 / 2)) (1 / 2))
        by (apply RiemannInt_P10; [exact pr_m | exact Hpr_plus]).
      assert (Hsum2 : Riemann_integrable (fun x => (gauss_shift_partial t x m * cos (2 * PI * INR k * x) +
                                                    1 * (gauss_kernel t (x + INR (S m)) * cos (2 * PI * INR k * x))) +
                                                   1 * (gauss_kernel t (x - INR (S m)) * cos (2 * PI * INR k * x))) (- (1 / 2)) (1 / 2))
        by (apply RiemannInt_P10; [exact Hsum1 | exact Hpr_minus]).
      pose proof (RiemannInt_P13 pr_m Hpr_plus Hsum1) as E1.
      pose proof (RiemannInt_P13 Hsum1 Hpr_minus Hsum2) as E2.
      assert (Ep_eq : RiemannInt prP = RiemannInt Hsum2)
        by (apply RiemannInt_P18; [lra | intros x _; unfold gauss_shift_partial; cbn [Rsum_nat]; ring]).
      set (pr_mid := gauss_fourier_cos_integrable t (INR k) (- (INR (S m) + 1 / 2)) (INR m + 1 / 2)
                       ltac:(rewrite S_INR; pose proof (pos_INR m); lra)).
      pose proof (RiemannInt_P26 Hpr_L pr_Gm pr_mid) as Hc1.
      pose proof (RiemannInt_P26 pr_mid Hpr_R prG) as Hc2.
      pose proof (IH pr_m pr_Gm) as HIH.
      lra. }
  pose proof (gauss_fourier_transform t (INR k) Ht) as Hft. cbv zeta in Hft.
  unfold improper_int_R in Hft.
  set (pr_sym_N := fun N : nat =>
    gauss_fourier_cos_integrable t (INR k) (- (INR N + 1 / 2)) (INR N + 1 / 2)
      ltac:(pose proof (pos_INR N); lra)).
  assert (Hcv_rhs : Un_cv (fun N => RiemannInt (pr_sym_N N)) (/ sqrt t * gauss_kernel (/ t) (INR k))).
  { intros eps Heps.
    destruct (Hft (eps / 2) ltac:(lra)) as [N1 HN1].
    set (r := exp (- PI * t)).
    assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
    assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
    set (M := - ln (Rmin 1 (eps / 2)) / (PI * t)).
    destruct (archimed M) as [Hu _].
    exists (Nat.max 1 (Nat.max N1 (Z.to_nat (Z.max 0 (up M))))). intros N HN.
    set (prN := gauss_fourier_cos_integrable t (INR k) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)).
    set (prL := gauss_fourier_cos_integrable t (INR k) (- (INR N + 1 / 2)) (- INR N) ltac:(lra)).
    set (prR := gauss_fourier_cos_integrable t (INR k) (INR N) (INR N + 1 / 2) ltac:(lra)).
    set (prM := gauss_fourier_cos_integrable t (INR k) (- (INR N + 1 / 2)) (INR N) ltac:(pose proof (pos_INR N); lra)).
    pose proof (RiemannInt_P26 prL prN prM) as Hc1.
    pose proof (RiemannInt_P26 prM prR (pr_sym_N N)) as Hc2.
    assert (Hbd_lr : Rabs (RiemannInt prL) <= (1 / 2) * exp (- PI * t * INR N) /\
                     Rabs (RiemannInt prR) <= (1 / 2) * exp (- PI * t * INR N)).
    { assert (HN1' : 1 <= INR N) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      assert (Hbd : forall a b (Hab : a <= b) (pr0 : Riemann_integrable (gauss_fourier_cos t (INR k)) a b),
        (forall x, a <= x <= b -> INR N <= x * x) ->
        Rabs (RiemannInt pr0) <= (b - a) * exp (- PI * t * INR N)).
      { intros a b Hab pr0 Hx2.
        assert (Habs0 : Riemann_integrable (fun x => Rabs (gauss_fourier_cos t (INR k) x)) a b).
        { apply continuity_implies_RiemannInt; [exact Hab | intros x _;
            exact (continuity_pt_comp (gauss_fourier_cos t (INR k)) Rabs x
                     (gauss_fourier_cos_continuous t (INR k) x) (Rcontinuity_abs _))]. }
        apply Rle_trans with (RiemannInt Habs0); [apply RiemannInt_P17; exact Hab |].
        apply Rle_trans with (RiemannInt (RiemannInt_P14 a b (exp (- PI * t * INR N)))).
        - apply RiemannInt_P19; [exact Hab | intros x [Hx1 Hx2']; unfold fct_cte, gauss_fourier_cos, gauss_kernel].
          rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
          pose proof (COS_bound (2 * PI * INR k * x)).
          assert (Hc : Rabs (cos (2 * PI * INR k * x)) <= 1) by (apply Rabs_le; lra).
          assert (Hpit : 0 < PI * t) by nra.
          assert (Hxsq : INR N <= x * x) by (apply Hx2; lra).
          assert (He : - PI * t * x * x <= - PI * t * INR N) by nra.
          assert (Hg : exp (- PI * t * x * x) <= exp (- PI * t * INR N))
            by (destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]).
          pose proof (exp_pos (- PI * t * x * x)). nra.
        - rewrite RiemannInt_P15. lra. }
      split.
      - pose proof (Hbd (- (INR N + 1 / 2)) (- INR N) ltac:(lra) prL ltac:(intros x [Hx1 Hx2]; nra)) as HL. lra.
      - pose proof (Hbd (INR N) (INR N + 1 / 2) ltac:(lra) prR ltac:(intros x [Hx1 Hx2]; nra)) as HR. lra. }
    assert (Hexp_lt : exp (- PI * t * INR N) < eps / 2).
    { assert (HNgt : M < INR N).
      { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
        apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
        rewrite (INR_IZR_INZ N). apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. lia. }
      apply Rlt_le_trans with (Rmin 1 (eps / 2)); [| apply Rmin_r].
      assert (Hmp : 0 < Rmin 1 (eps / 2)) by (apply Rmin_pos; lra).
      rewrite <- (exp_ln (Rmin 1 (eps / 2)) Hmp). apply exp_increasing.
      unfold M in HNgt.
      pose proof (Rmult_lt_compat_l (PI * t) _ _ ltac:(nra) HNgt) as Hlt.
      replace (PI * t * (- ln (Rmin 1 (eps / 2)) / (PI * t))) with (- ln (Rmin 1 (eps / 2))) in Hlt by (field; nra).
      lra. }
    pose proof (HN1 N ltac:(lia)) as H1N. unfold R_dist in *.
    replace (RiemannInt (pr_sym_N N) - / sqrt t * gauss_kernel (/ t) (INR k))
      with ((RiemannInt prL + RiemannInt prR) + (RiemannInt prN - / sqrt t * gauss_kernel (/ t) (INR k))) by lra.
    apply Rle_lt_trans with (Rabs (RiemannInt prL + RiemannInt prR) +
                             Rabs (RiemannInt prN - / sqrt t * gauss_kernel (/ t) (INR k))); [apply Rabs_triang |].
    match type of H1N with Rabs (RiemannInt ?p - _) < _ => rewrite (RiemannInt_P5 prN p) end.
    pose proof (Rabs_triang (RiemannInt prL) (RiemannInt prR)). lra. }
  assert (Hcv_lhs : Un_cv (fun N => RiemannInt (pr_sym_N N)) (RiemannInt Hpr_sym)).
  { set (r := exp (- PI * t)). set (B := 2 * exp (4 * PI * t)).
    assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
    assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
    intros eps Heps.
    set (M := - ln (Rmin 1 (eps * (1 - r) / (B + 1))) / (PI * t)).
    destruct (archimed M) as [Hu _].
    exists (Z.to_nat (Z.max 0 (up M))). intros N HN.
    assert (Hcont_p : continuity (fun x => gauss_shift_partial t x N * cos (2 * PI * INR k * x))).
    { intros x. apply continuity_pt_mult; [| apply Hcont_c].
      unfold gauss_shift_partial. apply continuity_pt_plus;
        [apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv |].
      clear HN. induction N as [| i IHi]; cbn [Rsum_nat]; [apply continuity_pt_const; unfold constant; intros; reflexivity |].
      apply continuity_pt_plus; [exact IHi | apply continuity_pt_plus].
      - apply (continuity_pt_comp (fun u => u + INR (S i)) (gauss_kernel t) x);
          [apply continuity_pt_plus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                     | apply continuity_pt_const; unfold constant; intros; reflexivity]
          | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv].
      - apply (continuity_pt_comp (fun u => u - INR (S i)) (gauss_kernel t) x);
          [apply continuity_pt_minus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                      | apply continuity_pt_const; unfold constant; intros; reflexivity]
          | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]. }
    set (prP := continuity_implies_RiemannInt (ltac:(lra) : - (1 / 2) <= 1 / 2) (fun x _ => Hcont_p x)).
    unfold R_dist. rewrite <- (Hpart_int N prP (pr_sym_N N)), Rabs_minus_sym.
    assert (Hdiff_pr : Riemann_integrable
      (fun x => F_heat t Ht x * cos (2 * PI * INR k * x) + (- 1) * (gauss_shift_partial t x N * cos (2 * PI * INR k * x)))
      (- (1 / 2)) (1 / 2)) by (apply RiemannInt_P10; [exact Hpr_sym | exact prP]).
    pose proof (RiemannInt_P13 Hpr_sym prP Hdiff_pr) as Hlin.
    replace (RiemannInt Hpr_sym - RiemannInt prP) with (RiemannInt Hdiff_pr) by lra.
    assert (Habs_d : Riemann_integrable
      (fun x => Rabs (F_heat t Ht x * cos (2 * PI * INR k * x) + (- 1) * (gauss_shift_partial t x N * cos (2 * PI * INR k * x))))
      (- (1 / 2)) (1 / 2)).
    { apply continuity_implies_RiemannInt; [lra | intros x Hx].
      apply (continuity_pt_comp _ Rabs x); [| apply Rcontinuity_abs].
      apply continuity_pt_plus;
        [apply continuity_pt_mult; [apply Hcont_F; exact Hx | apply Hcont_c]
        | apply continuity_pt_scal; apply Hcont_p]. }
    apply Rle_lt_trans with (RiemannInt Habs_d); [apply RiemannInt_P17; lra |].
    apply Rle_lt_trans with (RiemannInt (RiemannInt_P14 (- (1 / 2)) (1 / 2) (B * pow r N / (1 - r)))).
    - apply RiemannInt_P19; [lra | intros x [Hx1 Hx2]; unfold fct_cte].
      replace (F_heat t Ht x * cos (2 * PI * INR k * x) + (- 1) * (gauss_shift_partial t x N * cos (2 * PI * INR k * x)))
        with ((F_heat t Ht x - gauss_shift_partial t x N) * cos (2 * PI * INR k * x)) by ring.
      rewrite Rabs_mult. pose proof (COS_bound (2 * PI * INR k * x)).
      assert (Hc : Rabs (cos (2 * PI * INR k * x)) <= 1) by (apply Rabs_le; lra).
      pose proof (F_heat_unif_tail t Ht x N ltac:(apply Rabs_le; lra)) as Huf.
      pose proof (Rabs_pos (F_heat t Ht x - gauss_shift_partial t x N)).
      unfold B, r in *. nra.
    - rewrite RiemannInt_P15.
      assert (HNgt : M < INR N).
      { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
        apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
        rewrite (INR_IZR_INZ N). apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. lia. }
      assert (HrN_lt : pow r N < eps * (1 - r) / (B + 1)).
      { unfold r. rewrite pow_exp_INR.
        apply Rlt_le_trans with (Rmin 1 (eps * (1 - r) / (B + 1))); [| apply Rmin_r].
        assert (Hmp : 0 < Rmin 1 (eps * (1 - r) / (B + 1)))
          by (apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; [nra | unfold B; pose proof (exp_pos (4 * PI * t)); lra]]).
        rewrite <- (exp_ln (Rmin 1 (eps * (1 - r) / (B + 1))) Hmp). apply exp_increasing.
        unfold M in HNgt.
        pose proof (Rmult_lt_compat_l (PI * t) _ _ ltac:(nra) HNgt) as Hlt.
        replace (PI * t * (- ln (Rmin 1 (eps * (1 - r) / (B + 1))) / (PI * t)))
          with (- ln (Rmin 1 (eps * (1 - r) / (B + 1)))) in Hlt by (field; nra).
        replace (INR N * (- PI * t)) with (- (PI * t * INR N)) by ring. lra. }
      assert (HBp : 0 < B) by (unfold B; pose proof (exp_pos (4 * PI * t)); lra).
      assert (Hi : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
      assert (H1 : B * pow r N / (1 - r) < B * (eps * (1 - r) / (B + 1)) / (1 - r)).
      { unfold Rdiv.
        replace (B * pow r N * / (1 - r)) with ((B * / (1 - r)) * pow r N) by ring.
        replace (B * (eps * (1 - r) * / (B + 1)) * / (1 - r))
          with ((B * / (1 - r)) * (eps * (1 - r) * / (B + 1))) by ring.
        apply Rmult_lt_compat_l; [nra | exact HrN_lt]. }
      assert (H2 : B * (eps * (1 - r) / (B + 1)) / (1 - r) < eps).
      { unfold Rdiv. apply Rmult_lt_reg_r with (B + 1); [lra |].
        replace (B * (eps * (1 - r) * / (B + 1)) * / (1 - r) * (B + 1))
          with (B * eps * ((1 - r) * / (1 - r)) * (/ (B + 1) * (B + 1))) by ring.
        rewrite Rinv_r, Rinv_l by lra. nra. }
      lra. }
  exact (UL_sequence _ _ _ Hcv_lhs Hcv_rhs).
Qed.
