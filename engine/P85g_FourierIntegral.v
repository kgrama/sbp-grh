(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g_FourierIntegral.v — Gaussian Fourier Channels & Improper Transform
    (P85 sum/ops series).

    Composes `N11_GaussianLine`, `P85g1_RiemannCalculus`, and
    `P85g2_GaussianIntegral`:
      - `gauss_fourier_cos` (even), `gauss_fourier_sin` (odd)
      - `gauss_fourier_cos_continuous`, `gauss_fourier_cos_integrable`
      - `gauss_fourier_cos_improper_sig`: constructive improper Fourier
        cosine transform for ALL `0 < t` and ALL `xi : R`
      - `gauss_fourier_cos_at_0_1`: exact normalization
        `int_{-infty}^{infty} exp(-PI * x^2) * cos(0) dx = 1` (from `P85g2.gauss_integral_1`)

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import N09_RadialDecayLine N11_GaussianLine.
From SBP Require Export P85g1_RiemannCalculus P85g2_GaussianIntegral.

Open Scope R_scope.

Definition gauss_fourier_cos (t xi x : R) : R :=
  gauss_kernel t x * cos (2 * PI * xi * x).

Definition gauss_fourier_sin (t xi x : R) : R :=
  gauss_kernel t x * sin (2 * PI * xi * x).

Theorem gauss_fourier_cos_even : forall t xi x,
  gauss_fourier_cos t xi (- x) = gauss_fourier_cos t xi x.
Proof.
  intros t xi x. unfold gauss_fourier_cos.
  rewrite gauss_kernel_even.
  replace (2 * PI * xi * - x) with (- (2 * PI * xi * x)) by ring.
  rewrite cos_neg. reflexivity.
Qed.

Theorem gauss_fourier_sin_odd : forall t xi x,
  gauss_fourier_sin t xi (- x) = - gauss_fourier_sin t xi x.
Proof.
  intros t xi x. unfold gauss_fourier_sin.
  rewrite gauss_kernel_even.
  replace (2 * PI * xi * - x) with (- (2 * PI * xi * x)) by ring.
  rewrite sin_neg. ring.
Qed.

Lemma gauss_fourier_cos_continuous : forall t xi,
  continuity (gauss_fourier_cos t xi).
Proof.
  intros t xi x. unfold gauss_fourier_cos.
  apply continuity_pt_mult.
  - apply derivable_continuous_pt. eexists; apply gauss_kernel_deriv.
  - apply (continuity_pt_comp (fun u => 2 * PI * xi * u) cos x).
    + apply derivable_continuous_pt.
      exists (2 * PI * xi). intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((2 * PI * xi * (x + h) - 2 * PI * xi * x) / h - 2 * PI * xi) with 0
        by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    + apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos.
Qed.

Lemma gauss_fourier_cos_integrable : forall t xi a b,
  a <= b -> Riemann_integrable (gauss_fourier_cos t xi) a b.
Proof.
  intros t xi a b Hab.
  apply continuity_implies_RiemannInt; [exact Hab |].
  intros x _. apply gauss_fourier_cos_continuous.
Qed.

Theorem gauss_fourier_cos_improper_sig : forall t xi,
  0 < t ->
  let Hf := fun N : nat => gauss_fourier_cos_integrable t xi (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) in
  {L : R | improper_int_R (gauss_fourier_cos t xi) Hf L}.
Proof.
  intros t xi Ht Hf.
  set (r := exp (- PI * t)).
  pose proof PI_RGT_0.
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  assert (Hstep : forall k : nat,
    Rabs (RiemannInt (Hf (S k)) - RiemannInt (Hf k)) <= 2 * pow r k).
  { intros k.
    assert (Hle1 : - INR (S k) <= - INR k) by (rewrite S_INR; lra).
    assert (Hle2 : - INR k <= INR k) by (pose proof (pos_INR k); lra).
    assert (Hle3 : INR k <= INR (S k)) by (rewrite S_INR; lra).
    pose proof (gauss_fourier_cos_integrable t xi (- INR (S k)) (- INR k) Hle1) as Hleft.
    pose proof (gauss_fourier_cos_integrable t xi (INR k) (INR (S k)) Hle3) as Hright.
    pose proof (gauss_fourier_cos_integrable t xi (- INR (S k)) (INR k) ltac:(lra)) as Hmid.
    assert (Hch1 : RiemannInt Hmid = RiemannInt Hleft + RiemannInt (Hf k))
      by (symmetry; apply RiemannInt_P26).
    assert (Hch2 : RiemannInt (Hf (S k)) = RiemannInt Hmid + RiemannInt Hright)
      by (symmetry; apply RiemannInt_P26).
    replace (RiemannInt (Hf (S k)) - RiemannInt (Hf k))
      with (RiemannInt Hleft + RiemannInt Hright) by lra.
    apply Rle_trans with (Rabs (RiemannInt Hleft) + Rabs (RiemannInt Hright));
      [apply Rabs_triang |].
    assert (Hbd_int : forall a b (Hab : a <= b) (pr : Riemann_integrable (gauss_fourier_cos t xi) a b),
      (forall x, a <= x <= b -> Rabs (gauss_fourier_cos t xi x) <= pow r k) ->
      Rabs (RiemannInt pr) <= (b - a) * pow r k).
    { intros a b Hab pr Hx.
      assert (Habs_pr : Riemann_integrable (fun x => Rabs (gauss_fourier_cos t xi x)) a b).
      { apply continuity_implies_RiemannInt; [exact Hab |].
        intros x _.
        exact (continuity_pt_comp (gauss_fourier_cos t xi) Rabs x
                 (gauss_fourier_cos_continuous t xi x)
                 (Rcontinuity_abs (gauss_fourier_cos t xi x))). }
      apply Rle_trans with (RiemannInt Habs_pr).
      - apply RiemannInt_P17; exact Hab.
      - apply Rle_trans with (RiemannInt (RiemannInt_P14 a b (pow r k))).
        + apply RiemannInt_P19; [exact Hab | intros x [Hx1 Hx2]; apply Hx; lra].
        + rewrite RiemannInt_P15. lra. }
    assert (Hbd_r : Rabs (RiemannInt Hright) <= pow r k).
    { replace (pow r k) with ((INR (S k) - INR k) * pow r k) by (rewrite S_INR; ring).
      apply Hbd_int; [exact Hle3 |].
      intros x [Hx1 Hx2]. unfold gauss_fourier_cos.
      rewrite Rabs_mult, (Rabs_pos_eq (gauss_kernel t x)) by apply gauss_kernel_nonneg.
      pose proof (COS_bound (2 * PI * xi * x)).
      assert (Hc : Rabs (cos (2 * PI * xi * x)) <= 1) by (apply Rabs_le; lra).
      assert (Hg : gauss_kernel t x <= pow r k).
      { unfold gauss_kernel, r. rewrite pow_exp_INR.
        assert (Hpit : 0 < PI * t) by nra.
        pose proof (pos_INR k).
        assert (Hxsq : INR k <= x * x).
        { destruct k as [| k']; [cbn [INR]; nra |].
          assert (H1k : 1 <= INR (S k')) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
          nra. }
        assert (He : - PI * t * x * x <= INR k * (- PI * t)) by nra.
        destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      pose proof (gauss_kernel_nonneg t x). nra. }
    assert (Hbd_l : Rabs (RiemannInt Hleft) <= pow r k).
    { replace (pow r k) with ((- INR k - - INR (S k)) * pow r k) by (rewrite S_INR; ring).
      apply Hbd_int; [exact Hle1 |].
      intros x [Hx1 Hx2]. unfold gauss_fourier_cos.
      rewrite Rabs_mult, (Rabs_pos_eq (gauss_kernel t x)) by apply gauss_kernel_nonneg.
      pose proof (COS_bound (2 * PI * xi * x)).
      assert (Hc : Rabs (cos (2 * PI * xi * x)) <= 1) by (apply Rabs_le; lra).
      assert (Hg : gauss_kernel t x <= pow r k).
      { unfold gauss_kernel, r. rewrite pow_exp_INR.
        assert (Hpit : 0 < PI * t) by nra.
        pose proof (pos_INR k).
        assert (Hxsq : INR k <= x * x).
        { destruct k as [| k']; [cbn [INR]; nra |].
          assert (H1k : 1 <= INR (S k')) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
          nra. }
        assert (He : - PI * t * x * x <= INR k * (- PI * t)) by nra.
        destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      pose proof (gauss_kernel_nonneg t x). nra. }
    lra. }
  set (d := fun k : nat => RiemannInt (Hf (S k)) - RiemannInt (Hf k)).
  destruct (Rsum_nat_converges_of_geom_dom_sig d 2 r ltac:(lra) Hr0 Hr1 Hstep) as [L HL].
  assert (Htele : forall N, Rsum_nat d N = RiemannInt (Hf N) - RiemannInt (Hf 0%nat)).
  { induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold d; ring]. }
  assert (Hf0 : RiemannInt (Hf 0%nat) = 0).
  { generalize (Hf 0%nat). replace (- INR 0) with 0 by (cbn [INR]; ring).
    change (INR 0) with 0. intros pr0. apply RiemannInt_P9. }
  exists L. unfold improper_int_R. intros eps Heps.
  destruct (HL eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). rewrite Htele, Hf0, Rminus_0_r in HN. exact HN.
Qed.

(** Normalization at `t = 1, xi = 0`: composed from `P85g2_GaussianIntegral.gauss_integral_1`. *)
Theorem gauss_fourier_cos_at_0_1 :
  let Hf := fun N : nat => gauss_fourier_cos_integrable 1 0 (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) in
  improper_int_R (gauss_fourier_cos 1 0) Hf 1.
Proof.
  intros Hf.
  pose proof gauss_integral_1 as Hg1. cbv zeta in Hg1.
  unfold improper_int_R in *. intros eps Heps.
  destruct (Hg1 eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn).
  replace (RiemannInt (Hf n))
    with (RiemannInt (continuity_implies_RiemannInt
                        (ltac:(pose proof (pos_INR n); lra) : - INR n <= INR n)
                        (fun x _ => derivable_continuous_pt (gauss_kernel 1) x
                                      (exist _ _ (gauss_kernel_deriv 1 x))))).
  - exact HN.
  - apply RiemannInt_P18; [pose proof (pos_INR n); lra |].
    intros x _. unfold gauss_fourier_cos.
    replace (2 * PI * 0 * x) with 0 by ring. rewrite cos_0; ring.
Qed.

(** ========================================================================= *)
(** GAUSSIAN FOURIER TRANSFORM: `int_{-infty}^{infty} e^(-PI*t*x^2) cos(2*PI*xi*x) dx
                                  = (1 / sqrt t) * e^(-PI*xi^2 / t)`          *)
(** ========================================================================= *)

(** Elementary Gaussian quadratic domination: `x^2 * exp(-PI * x^2) <= (2 / PI) * exp(-PI * x^2 / 2)`. *)
Lemma gauss_x2_bound : forall x : R,
  x * x * gauss_kernel 1 x <= (2 / PI) * exp (- PI * x * x / 2).
Proof.
  intros x. unfold gauss_kernel. pose proof PI_RGT_0 as Hpi.
  set (u := PI * x * x / 2).
  assert (Hu : 0 <= u) by (unfold u; assert (Hx2 : 0 <= x * x) by nra; nra).
  assert (Hexp_u : u <= exp u).
  { destruct Hu as [Hpos | <-]; [pose proof (exp_ineq1 u ltac:(lra)); lra | rewrite exp_0; lra]. }
  assert (Hinv : u * exp (- u) <= 1).
  { rewrite exp_Ropp.
    apply Rmult_le_reg_r with (exp u); [apply exp_pos |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by (pose proof (exp_pos u); lra).
    exact Hexp_u. }
  replace (- PI * 1 * x * x) with (- u + - u) by (unfold u; field; lra).
  rewrite exp_plus.
  replace (x * x * (exp (- u) * exp (- u))) with ((2 / PI) * (u * exp (- u)) * exp (- u))
    by (unfold u; field; lra).
  replace (- PI * x * x / 2) with (- u) by (unfold u; field; lra).
  assert (H2pi : 0 < 2 / PI) by (apply Rdiv_lt_0_compat; lra).
  pose proof (exp_pos (- u)). assert (H2e : 0 < (2 / PI) * exp (- u)) by nra. nra.
Qed.

(** Uniform bound on `int_{-N}^N x^2 * exp(-PI * x^2) dx` for ALL `N : nat`. *)
Lemma gauss_x2_int_bound : forall N : nat,
  forall pr : Riemann_integrable (fun x => x * x * gauss_kernel 1 x) (- INR N) (INR N),
  RiemannInt pr <= (4 / PI) / (1 - exp (- PI / 2)).
Proof.
  intros N pr.
  pose proof PI_RGT_0 as Hpi.
  set (r := exp (- PI / 2)).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; lra).
  assert (H2pi : 0 < 2 / PI) by (apply Rdiv_lt_0_compat; lra).
  assert (Hbound_step : forall M : nat,
    forall prM : Riemann_integrable (fun x => x * x * gauss_kernel 1 x) (- INR M) (INR M),
    RiemannInt prM <= (4 / PI) * Rsum_nat (fun k => pow r k) M).
  { induction M as [| k IH]; intros prM.
    - cbn [Rsum_nat]. replace ((4 / PI) * 0) with 0 by ring.
      assert (H0 : RiemannInt prM = 0).
      { generalize prM. replace (- INR 0) with 0 by (cbn [INR]; ring).
        change (INR 0) with 0. intros p0. apply RiemannInt_P9. }
      lra.
    - assert (Hcont : continuity (fun x => x * x * gauss_kernel 1 x)).
      { intros x. apply continuity_pt_mult;
          [apply continuity_pt_mult; apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
          | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]. }
      assert (Hle1 : - INR (S k) <= - INR k) by (rewrite S_INR; lra).
      assert (Hle2 : - INR k <= INR k) by (pose proof (pos_INR k); lra).
      assert (Hle3 : INR k <= INR (S k)) by (rewrite S_INR; lra).
      set (prL := continuity_implies_RiemannInt Hle1 (fun x _ => Hcont x)).
      set (prK := continuity_implies_RiemannInt Hle2 (fun x _ => Hcont x)).
      set (prR := continuity_implies_RiemannInt Hle3 (fun x _ => Hcont x)).
      set (prM1 := continuity_implies_RiemannInt (ltac:(lra) : - INR (S k) <= INR k) (fun x _ => Hcont x)).
      pose proof (RiemannInt_P26 prL prK prM1) as Hc1.
      pose proof (RiemannInt_P26 prM1 prR prM) as Hc2.
      assert (Hpt : forall x, INR k <= x * x -> x * x * gauss_kernel 1 x <= (2 / PI) * pow r k).
      { intros x Hx2.
        apply Rle_trans with ((2 / PI) * exp (- PI * x * x / 2)); [apply gauss_x2_bound |].
        apply Rmult_le_compat_l; [lra |].
        unfold r. rewrite pow_exp_INR.
        assert (He : - PI * x * x / 2 <= INR k * (- PI / 2)) by nra.
        destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      assert (HbdR : RiemannInt prR <= (2 / PI) * pow r k).
      { apply Rle_trans with (RiemannInt (RiemannInt_P14 (INR k) (INR (S k)) ((2 / PI) * pow r k))).
        - apply RiemannInt_P19; [exact Hle3 | intros x [Hx1 Hx2]; unfold fct_cte; apply Hpt].
          destruct k as [| k']; [cbn [INR]; nra |].
          assert (H1k : 1 <= INR (S k')) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia). nra.
        - rewrite RiemannInt_P15, S_INR. lra. }
      assert (HbdL : RiemannInt prL <= (2 / PI) * pow r k).
      { apply Rle_trans with (RiemannInt (RiemannInt_P14 (- INR (S k)) (- INR k) ((2 / PI) * pow r k))).
        - apply RiemannInt_P19; [exact Hle1 | intros x [Hx1 Hx2]; unfold fct_cte; apply Hpt].
          destruct k as [| k']; [cbn [INR]; nra |].
          assert (H1k : 1 <= INR (S k')) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia). nra.
        - rewrite RiemannInt_P15, S_INR. lra. }
      pose proof (IH prK) as HIH. cbn [Rsum_nat]. lra. }
  apply Rle_trans with ((4 / PI) * Rsum_nat (fun k => pow r k) N); [apply Hbound_step |].
  rewrite geom_Rsum_bound by assumption.
  pose proof (pow_lt r N Hr0).
  assert (Hinv : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
  assert (H4pi : 0 < 4 / PI) by (apply Rdiv_lt_0_compat; lra).
  assert (Hle1 : (1 - pow r N) / (1 - r) <= / (1 - r)) by (unfold Rdiv; nra).
  unfold Rdiv in *. nra.
Qed.

(** Exact evaluation at `t = 1`: `int_{-infty}^{infty} exp(-PI * x^2) * cos(2 * PI * xi * x) dx = exp(-PI * xi^2)`. *)
Theorem gauss_fourier_1_eval : forall xi,
  let Hf := fun N : nat => gauss_fourier_cos_integrable 1 xi (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) in
  improper_int_R (gauss_fourier_cos 1 xi) Hf (gauss_kernel 1 xi).
Proof.
  pose (H := fun y => proj1_sig (gauss_fourier_cos_improper_sig 1 y Rlt_0_1)).
  assert (HH : forall y,
    improper_int_R (gauss_fourier_cos 1 y)
      (fun N : nat => gauss_fourier_cos_integrable 1 y (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra))
      (H y)).
  { intros y. exact (proj2_sig (gauss_fourier_cos_improper_sig 1 y Rlt_0_1)). }
  assert (HH0 : H 0 = 1).
  { exact (UL_sequence _ _ _ (HH 0) gauss_fourier_cos_at_0_1). }
  (* Step 1: ODE H'(y) = - 2 * PI * y * H(y) for all y : R *)
  assert (Hode : forall y, derivable_pt_lim H y (- 2 * PI * y * H y)).
  { intros y.
    pose proof PI_RGT_0 as Hpi.
    set (C := (4 / PI) / (1 - exp (- PI / 2))).
    assert (HC : 0 < C).
    { unfold C. apply Rdiv_lt_0_compat; [apply Rdiv_lt_0_compat; lra |].
      assert (Hr1 : exp (- PI / 2) < 1) by (rewrite <- exp_0; apply exp_increasing; lra). lra. }
    set (M := 4 * PI * PI * C + 1).
    assert (HM : 0 < M) by (unfold M; nra).
    intros eps Heps.
    set (d := eps / M).
    assert (Hd : 0 < d) by (unfold d; apply Rdiv_lt_0_compat; lra).
    exists (mkposreal d Hd). intros h Hh Hhd.
    set (pr_yh := fun N : nat => gauss_fourier_cos_integrable 1 (y + h) (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)).
    set (pr_y  := fun N : nat => gauss_fourier_cos_integrable 1 y (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra)).
    assert (Hfin_bd : forall N : nat,
      Rabs ((RiemannInt (pr_yh N) - RiemannInt (pr_y N)) / h - (- 2 * PI * y * RiemannInt (pr_y N))) <=
        4 * PI * PI * C * Rabs h + 2 * gauss_kernel 1 (INR N)).
    { intros N.
      assert (HN : - INR N <= INR N) by (pose proof (pos_INR N); lra).
      (* IBP: int_{-N}^N (-2*PI*x*g(x)) * sin(2*PI*y*x) dx = [g(x)*sin(2*PI*y*x)]_{-N}^N - 2*PI*y * H_N(y) *)
      assert (Hcont_u' : continuity (fun x => - 2 * PI * 1 * x * gauss_kernel 1 x)).
      { intros x. apply continuity_pt_mult;
          [apply continuity_pt_scal; apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
          | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]. }
      assert (Hcont_v : continuity (fun x => sin (2 * PI * y * x))).
      { intros x. apply (continuity_pt_comp (fun z => 2 * PI * y * z) sin x).
        - apply derivable_continuous_pt; exists (2 * PI * y).
          intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h0 Hh0 _.
          replace ((2 * PI * y * (x + h0) - 2 * PI * y * x) / h0 - 2 * PI * y) with 0 by (field; exact Hh0).
          rewrite Rabs_R0; exact He0.
        - apply derivable_continuous_pt; eexists; apply derivable_pt_lim_sin. }
      assert (Hcont_v' : continuity (fun x => 2 * PI * y * cos (2 * PI * y * x))).
      { intros x. apply continuity_pt_scal.
        apply (continuity_pt_comp (fun z => 2 * PI * y * z) cos x).
        - apply derivable_continuous_pt; exists (2 * PI * y).
          intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h0 Hh0 _.
          replace ((2 * PI * y * (x + h0) - 2 * PI * y * x) / h0 - 2 * PI * y) with 0 by (field; exact Hh0).
          rewrite Rabs_R0; exact He0.
        - apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos. }
      assert (Hv_deriv : forall x, derivable_pt_lim (fun z => sin (2 * PI * y * z)) x (2 * PI * y * cos (2 * PI * y * x))).
      { intros x.
        assert (Hl : derivable_pt_lim (fun z => 2 * PI * y * z) x (2 * PI * y)).
        { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h0 Hh0 _.
          replace ((2 * PI * y * (x + h0) - 2 * PI * y * x) / h0 - 2 * PI * y) with 0 by (field; exact Hh0).
          rewrite Rabs_R0; exact He0. }
        replace (2 * PI * y * cos (2 * PI * y * x)) with (cos (2 * PI * y * x) * (2 * PI * y)) by ring.
        exact (derivable_pt_lim_comp (fun z => 2 * PI * y * z) sin x (2 * PI * y) (cos (2 * PI * y * x)) Hl (derivable_pt_lim_sin _)). }
      assert (Hpr_ibp1 : Riemann_integrable (fun x => - 2 * PI * 1 * x * gauss_kernel 1 x * sin (2 * PI * y * x)) (- INR N) (INR N)).
      { apply continuity_implies_RiemannInt; [exact HN | intros x _; apply continuity_pt_mult; [apply Hcont_u' | apply Hcont_v]]. }
      assert (Hpr_ibp2 : Riemann_integrable (fun x => gauss_kernel 1 x * (2 * PI * y * cos (2 * PI * y * x))) (- INR N) (INR N)).
      { apply continuity_implies_RiemannInt; [exact HN | intros x _; apply continuity_pt_mult;
          [apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv | apply Hcont_v']]. }
      pose proof (RiemannInt_ibp (gauss_kernel 1) (fun x => - 2 * PI * 1 * x * gauss_kernel 1 x)
                    (fun x => sin (2 * PI * y * x)) (fun x => 2 * PI * y * cos (2 * PI * y * x))
                    (- INR N) (INR N) Hpr_ibp1 Hpr_ibp2 HN
                    (fun x _ => gauss_kernel_deriv 1 x) (fun x _ => Hv_deriv x)
                    (fun x _ => Hcont_u' x) (fun x _ => Hcont_v' x)) as Hibp.
      assert (Hibp2_eq : RiemannInt Hpr_ibp2 = 2 * PI * y * RiemannInt (pr_y N)).
      { assert (Hsc : Riemann_integrable (fun x => 0 + (2 * PI * y) * gauss_fourier_cos 1 y x) (- INR N) (INR N))
          by (apply RiemannInt_P10; [apply RiemannInt_P14 | apply pr_y]).
        pose proof (RiemannInt_P13 (RiemannInt_P14 (- INR N) (INR N) 0) (pr_y N) Hsc) as Hlin.
        rewrite RiemannInt_P15 in Hlin.
        transitivity (RiemannInt Hsc); [| unfold fct_cte in Hlin; rewrite Hlin; ring].
        apply RiemannInt_P18; [exact HN | intros x _; unfold gauss_fourier_cos; ring]. }
      (* Combine (H_N(y+h) - H_N(y))/h - int(-2*PI*x*g(x)*sin(2*PI*y*x)) into one integral *)
      set (rem := fun x =>
        (gauss_fourier_cos 1 (y + h) x - gauss_fourier_cos 1 y x) / h -
        (- 2 * PI * 1 * x * gauss_kernel 1 x * sin (2 * PI * y * x))).
      assert (Hrem_cont : continuity rem).
      { intros x. unfold rem. apply continuity_pt_minus.
        - unfold Rdiv. apply continuity_pt_mult; [apply continuity_pt_minus; apply gauss_fourier_cos_continuous
                                                | apply continuity_pt_const; unfold constant; intros; reflexivity].
        - apply continuity_pt_mult; [apply Hcont_u' | apply Hcont_v]. }
      assert (Hrem_pr : Riemann_integrable rem (- INR N) (INR N))
        by (apply continuity_implies_RiemannInt; [exact HN | intros x _; apply Hrem_cont]).
      assert (Hrem_eq : (RiemannInt (pr_yh N) - RiemannInt (pr_y N)) / h - RiemannInt Hpr_ibp1 = RiemannInt Hrem_pr).
      { assert (H1 : Riemann_integrable (fun x => gauss_fourier_cos 1 (y + h) x + (- 1) * gauss_fourier_cos 1 y x) (- INR N) (INR N))
          by (apply RiemannInt_P10; [apply pr_yh | apply pr_y]).
        assert (H2 : Riemann_integrable (fun x => 0 + (/ h) * (gauss_fourier_cos 1 (y + h) x + (- 1) * gauss_fourier_cos 1 y x)) (- INR N) (INR N))
          by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact H1]).
        assert (H3 : Riemann_integrable (fun x => (0 + (/ h) * (gauss_fourier_cos 1 (y + h) x + (- 1) * gauss_fourier_cos 1 y x)) +
                                                  (- 1) * (- 2 * PI * 1 * x * gauss_kernel 1 x * sin (2 * PI * y * x))) (- INR N) (INR N))
          by (apply RiemannInt_P10; [exact H2 | exact Hpr_ibp1]).
        pose proof (RiemannInt_P13 (pr_yh N) (pr_y N) H1) as E1.
        pose proof (RiemannInt_P13 (RiemannInt_P14 (- INR N) (INR N) 0) H1 H2) as E2.
        pose proof (RiemannInt_P13 H2 Hpr_ibp1 H3) as E3.
        rewrite RiemannInt_P15 in E2. unfold fct_cte in E2.
        assert (E4 : RiemannInt H3 = RiemannInt Hrem_pr)
          by (apply RiemannInt_P18; [exact HN | intros x _; unfold rem, Rdiv; ring]).
        rewrite <- E4, E3, E2, E1. unfold Rdiv. ring. }
      assert (Hrem_pt : forall x, Rabs (rem x) <= (4 * PI * PI * Rabs h) * (x * x * gauss_kernel 1 x)).
      { intros x.
        set (cs := fun z => cos (2 * PI * z * x)).
        set (cs' := fun z => - 2 * PI * x * sin (2 * PI * z * x)).
        set (cs'' := fun z => - 4 * PI * PI * x * x * cos (2 * PI * z * x)).
        assert (Hcs' : forall z, derivable_pt_lim cs z (cs' z)).
        { intros z. unfold cs, cs'.
          assert (Hl : derivable_pt_lim (fun w => 2 * PI * w * x) z (2 * PI * x)).
          { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h0 Hh0 _.
            replace ((2 * PI * (z + h0) * x - 2 * PI * z * x) / h0 - 2 * PI * x) with 0 by (field; exact Hh0).
            rewrite Rabs_R0; exact He0. }
          replace (- 2 * PI * x * sin (2 * PI * z * x)) with (- sin (2 * PI * z * x) * (2 * PI * x)) by ring.
          exact (derivable_pt_lim_comp (fun w => 2 * PI * w * x) cos z (2 * PI * x) (- sin (2 * PI * z * x)) Hl (derivable_pt_lim_cos _)). }
        assert (Hcs'' : forall z, derivable_pt_lim cs' z (cs'' z)).
        { intros z. unfold cs', cs''.
          assert (Hl : derivable_pt_lim (fun w => 2 * PI * w * x) z (2 * PI * x)).
          { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h0 Hh0 _.
            replace ((2 * PI * (z + h0) * x - 2 * PI * z * x) / h0 - 2 * PI * x) with 0 by (field; exact Hh0).
            rewrite Rabs_R0; exact He0. }
          assert (Hs : derivable_pt_lim (fun w => sin (2 * PI * w * x)) z (cos (2 * PI * z * x) * (2 * PI * x)))
            by exact (derivable_pt_lim_comp (fun w => 2 * PI * w * x) sin z (2 * PI * x) (cos (2 * PI * z * x)) Hl (derivable_pt_lim_sin _)).
          replace (- 4 * PI * PI * x * x * cos (2 * PI * z * x))
            with ((- 2 * PI * x) * (cos (2 * PI * z * x) * (2 * PI * x))) by ring.
          exact (derivable_pt_lim_scal (fun w => sin (2 * PI * w * x)) (- 2 * PI * x) z _ Hs). }
        assert (Hc1 : exists c1, (cs (y + h) - cs y) / h = cs' c1 /\ Rabs (c1 - y) <= Rabs h).
        { destruct (Rtotal_order h 0) as [Hneg | [H0' | Hpos]].
          - destruct (MVT_cor2 cs cs' (y + h) y ltac:(lra) (fun z _ => Hcs' z)) as [c1 [Hmv [Ha1 Hb1]]].
            exists c1. split;
              [replace (cs (y + h) - cs y) with (- (cs y - cs (y + h))) by ring; rewrite Hmv; field; exact Hh
              | rewrite (Rabs_left h Hneg); apply Rabs_le; lra].
          - contradiction.
          - destruct (MVT_cor2 cs cs' y (y + h) ltac:(lra) (fun z _ => Hcs' z)) as [c1 [Hmv [Ha1 Hb1]]].
            exists c1. split; [rewrite Hmv; field; exact Hh | rewrite (Rabs_pos_eq h) by lra; apply Rabs_le; lra]. }
        destruct Hc1 as [c1 [Heq1 Hc1d]].
        assert (Hc2 : exists c2, Rabs (cs' c1 - cs' y) = Rabs (cs'' c2) * Rabs (c1 - y)).
        { destruct (Rtotal_order c1 y) as [Hlt | [-> | Hgt]].
          - destruct (MVT_cor2 cs' cs'' c1 y Hlt (fun z _ => Hcs'' z)) as [c2 [Hmv _]].
            exists c2. rewrite Rabs_minus_sym, Hmv, Rabs_mult, (Rabs_minus_sym y c1). reflexivity.
          - exists y. rewrite !Rminus_diag_eq, !Rabs_R0, Rmult_0_r by reflexivity. reflexivity.
          - destruct (MVT_cor2 cs' cs'' y c1 Hgt (fun z _ => Hcs'' z)) as [c2 [Hmv _]].
            exists c2. rewrite Hmv, Rabs_mult. reflexivity. }
        destruct Hc2 as [c2 Heq2].
        replace (rem x) with (gauss_kernel 1 x * (cs' c1 - cs' y))
          by (rewrite <- Heq1; unfold rem, gauss_fourier_cos, cs, cs'; field; exact Hh).
        rewrite Rabs_mult, (Rabs_pos_eq (gauss_kernel 1 x)) by apply gauss_kernel_nonneg.
        rewrite Heq2.
        assert (Hcs''_bd : Rabs (cs'' c2) <= 4 * PI * PI * (x * x)).
        { unfold cs''.
          replace (- 4 * PI * PI * x * x * cos (2 * PI * c2 * x))
            with (- (4 * PI * PI * (x * x)) * cos (2 * PI * c2 * x)) by ring.
          rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (4 * PI * PI * (x * x)))
            by (assert (Hx2 : 0 <= x * x) by nra; assert (Hpi2 : 0 <= 4 * PI * PI) by nra; nra).
          pose proof (COS_bound (2 * PI * c2 * x)).
          assert (Hc : Rabs (cos (2 * PI * c2 * x)) <= 1) by (apply Rabs_le; lra).
          assert (Hx2 : 0 <= x * x) by nra. assert (Hpi2 : 0 <= 4 * PI * PI) by nra.
          assert (Hp : 0 <= 4 * PI * PI * (x * x)) by nra. nra. }
        pose proof (gauss_kernel_nonneg 1 x). pose proof (Rabs_pos (cs'' c2)).
        pose proof (Rabs_pos (c1 - y)). pose proof (Rabs_pos h).
        assert (H1' : Rabs (cs'' c2) * Rabs (c1 - y) <= 4 * PI * PI * (x * x) * Rabs h) by nra.
        nra. }
      (* Integrate the pointwise bound and add the IBP boundary term *)
      assert (Hrem_int_bd : Rabs (RiemannInt Hrem_pr) <= 4 * PI * PI * C * Rabs h).
      { assert (Habs_pr : Riemann_integrable (fun x => Rabs (rem x)) (- INR N) (INR N)).
        { apply continuity_implies_RiemannInt; [exact HN | intros x _;
            exact (continuity_pt_comp rem Rabs x (Hrem_cont x) (Rcontinuity_abs (rem x)))]. }
        assert (Hx2_pr : Riemann_integrable (fun x => x * x * gauss_kernel 1 x) (- INR N) (INR N)).
        { apply continuity_implies_RiemannInt; [exact HN | intros x _;
            apply continuity_pt_mult;
            [apply continuity_pt_mult; apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
            | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]]. }
        set (k0 := 4 * PI * PI * Rabs h).
        assert (Hk0 : 0 <= k0) by (unfold k0; pose proof (Rabs_pos h); assert (Hpi2 : 0 <= 4 * PI * PI) by nra; nra).
        assert (Hsc_pr : Riemann_integrable (fun x => 0 + k0 * (x * x * gauss_kernel 1 x)) (- INR N) (INR N))
          by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hx2_pr]).
        pose proof (RiemannInt_P13 (RiemannInt_P14 (- INR N) (INR N) 0) Hx2_pr Hsc_pr) as Hlin.
        rewrite RiemannInt_P15 in Hlin. unfold fct_cte in Hlin.
        apply Rle_trans with (RiemannInt Habs_pr); [apply RiemannInt_P17; exact HN |].
        apply Rle_trans with (RiemannInt Hsc_pr).
        - apply RiemannInt_P19; [exact HN | intros x _; rewrite Rplus_0_l; apply Hrem_pt].
        - rewrite Hlin. pose proof (gauss_x2_int_bound N Hx2_pr) as Hxb.
          fold C in Hxb. unfold k0 in *. nra. }
      assert (Hbdy : Rabs (gauss_kernel 1 (INR N) * sin (2 * PI * y * INR N) -
                           gauss_kernel 1 (- INR N) * sin (2 * PI * y * - INR N)) <=
                     2 * gauss_kernel 1 (INR N)).
      { rewrite gauss_kernel_even.
        replace (gauss_kernel 1 (INR N) * sin (2 * PI * y * INR N) -
                 gauss_kernel 1 (INR N) * sin (2 * PI * y * - INR N))
          with (gauss_kernel 1 (INR N) * (sin (2 * PI * y * INR N) - sin (2 * PI * y * - INR N))) by ring.
        rewrite Rabs_mult, (Rabs_pos_eq (gauss_kernel 1 (INR N))) by apply gauss_kernel_nonneg.
        pose proof (SIN_bound (2 * PI * y * INR N)).
        pose proof (SIN_bound (2 * PI * y * - INR N)).
        assert (Hs : Rabs (sin (2 * PI * y * INR N) - sin (2 * PI * y * - INR N)) <= 2) by (apply Rabs_le; lra).
        pose proof (gauss_kernel_nonneg 1 (INR N)). nra. }
      replace ((RiemannInt (pr_yh N) - RiemannInt (pr_y N)) / h - - 2 * PI * y * RiemannInt (pr_y N))
        with (RiemannInt Hrem_pr +
              (gauss_kernel 1 (INR N) * sin (2 * PI * y * INR N) -
               gauss_kernel 1 (- INR N) * sin (2 * PI * y * - INR N)))
        by (rewrite <- Hrem_eq, Hibp, Hibp2_eq; ring).
      apply Rle_trans with (Rabs (RiemannInt Hrem_pr) +
                            Rabs (gauss_kernel 1 (INR N) * sin (2 * PI * y * INR N) -
                                  gauss_kernel 1 (- INR N) * sin (2 * PI * y * - INR N)));
        [apply Rabs_triang | lra]. }
    (* Pass N -> infty: LHS -> |(H(y+h)-H(y))/h - (-2*PI*y*H(y))|, RHS -> 4*PI^2*C*|h| < eps *)
    assert (Hlim_bd : Rabs ((H (y + h) - H y) / h - (- 2 * PI * y * H y)) <= 4 * PI * PI * C * Rabs h).
    { set (L0 := (H (y + h) - H y) / h - (- 2 * PI * y * H y)).
      set (B0 := 4 * PI * PI * C * Rabs h).
      destruct (Rle_lt_dec (Rabs L0) B0) as [Hle | Hgt]; [exact Hle |].
      exfalso.
      set (e1 := (Rabs L0 - B0) / 3).
      assert (He1 : 0 < e1) by (unfold e1; lra).
      destruct (HH (y + h) (e1 * Rabs h / 3)
                  ltac:(apply Rdiv_lt_0_compat; [pose proof (Rabs_pos_lt h Hh); nra | lra])) as [N1 HN1].
      destruct (HH y (e1 / (3 * (1 / Rabs h + 2 * PI * Rabs y + 1)))
                  ltac:(apply Rdiv_lt_0_compat; [exact He1 |
                        assert (Hi : 0 < 1 / Rabs h) by (apply Rdiv_lt_0_compat; [lra | apply Rabs_pos_lt; exact Hh]);
                        pose proof (Rabs_pos y); nra])) as [N2 HN2].
      set (Mg := - ln (Rmin 1 (e1 / 2)) / PI).
      destruct (archimed Mg) as [Hmg _].
      set (N := Nat.max 1 (Nat.max (Nat.max N1 N2) (Z.to_nat (Z.max 0 (up Mg))))).
      pose proof (Hfin_bd N) as HfN.
      pose proof (HN1 N ltac:(unfold N; lia)) as H1N.
      pose proof (HN2 N ltac:(unfold N; lia)) as H2N.
      unfold R_dist in H1N, H2N.
      assert (Hgn : 2 * gauss_kernel 1 (INR N) < e1).
      { assert (HN1' : 1 <= INR N) by (replace 1 with (INR 1) by reflexivity; apply le_INR; unfold N; lia).
        assert (HNgt : Mg < INR N).
        { apply Rlt_le_trans with (IZR (up Mg)); [exact Hmg |].
          apply Rle_trans with (IZR (Z.max 0 (up Mg))); [apply IZR_le; lia |].
          rewrite (INR_IZR_INZ N). apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up Mg))) by lia. unfold N; lia. }
        assert (Hmp : 0 < Rmin 1 (e1 / 2)) by (apply Rmin_pos; lra).
        assert (Hg_lt : gauss_kernel 1 (INR N) < e1 / 2).
        { unfold gauss_kernel.
          apply Rle_lt_trans with (exp (- PI * INR N)).
          - assert (Hnsq : INR N <= INR N * INR N) by nra.
            assert (He : - PI * 1 * INR N * INR N <= - PI * INR N) by nra.
            destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
          - apply Rlt_le_trans with (Rmin 1 (e1 / 2)); [| apply Rmin_r].
            rewrite <- (exp_ln (Rmin 1 (e1 / 2)) Hmp). apply exp_increasing.
            unfold Mg in HNgt.
            pose proof (Rmult_lt_compat_l PI _ _ Hpi HNgt) as Hlt.
            replace (PI * (- ln (Rmin 1 (e1 / 2)) / PI)) with (- ln (Rmin 1 (e1 / 2))) in Hlt by (field; lra).
            lra. }
        lra. }
      set (LN := (RiemannInt (pr_yh N) - RiemannInt (pr_y N)) / h - (- 2 * PI * y * RiemannInt (pr_y N))).
      assert (Hdiff_N : Rabs (L0 - LN) < e1).
      { unfold L0, LN.
        replace ((H (y + h) - H y) / h - - 2 * PI * y * H y -
                 ((RiemannInt (pr_yh N) - RiemannInt (pr_y N)) / h - - 2 * PI * y * RiemannInt (pr_y N)))
          with ((H (y + h) - RiemannInt (pr_yh N)) / h +
                (- / h + 2 * PI * y) * (H y - RiemannInt (pr_y N))) by (field; exact Hh).
        apply Rle_lt_trans with (Rabs ((H (y + h) - RiemannInt (pr_yh N)) / h) +
                                 Rabs ((- / h + 2 * PI * y) * (H y - RiemannInt (pr_y N))));
          [apply Rabs_triang |].
        assert (Ht1 : Rabs ((H (y + h) - RiemannInt (pr_yh N)) / h) < e1 / 3).
        { unfold Rdiv. rewrite Rabs_mult, Rabs_inv, Rabs_minus_sym.
          pose proof (Rabs_pos_lt h Hh) as Hah.
          apply Rmult_lt_reg_r with (Rabs h); [exact Hah |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
          match type of H1N with Rabs (RiemannInt ?p - _) < _ => rewrite (RiemannInt_P5 (pr_yh N) p) end.
          unfold Rdiv in H1N. lra. }
        assert (Ht2 : Rabs ((- / h + 2 * PI * y) * (H y - RiemannInt (pr_y N))) < e1 / 3).
        { rewrite Rabs_mult, Rabs_minus_sym.
          assert (Hfac : Rabs (- / h + 2 * PI * y) <= 1 / Rabs h + 2 * PI * Rabs y).
          { apply Rle_trans with (Rabs (- / h) + Rabs (2 * PI * y)); [apply Rabs_triang |].
            rewrite Rabs_Ropp, Rabs_inv, !Rabs_mult, (Rabs_pos_eq 2), (Rabs_pos_eq PI) by lra.
            unfold Rdiv. lra. }
          assert (Hdenom : 0 < 1 / Rabs h + 2 * PI * Rabs y + 1)
            by (assert (Hi : 0 < 1 / Rabs h) by (apply Rdiv_lt_0_compat; [lra | apply Rabs_pos_lt; exact Hh]);
                pose proof (Rabs_pos y); nra).
          match type of H2N with Rabs (RiemannInt ?p - _) < _ => rewrite (RiemannInt_P5 (pr_y N) p) end.
          match type of H2N with Rabs ?d < _ =>
            apply Rle_lt_trans with ((1 / Rabs h + 2 * PI * Rabs y + 1) * Rabs d);
              [apply Rmult_le_compat_r; [apply Rabs_pos | lra] |]
          end.
          apply Rmult_lt_compat_l with (r := 1 / Rabs h + 2 * PI * Rabs y + 1) in H2N; [| exact Hdenom].
          set (D := 1 / Rabs h + 2 * PI * Rabs y + 1) in *.
          replace (D * (e1 / (3 * D))) with (e1 / 3) in H2N by (field; lra).
          exact H2N. }
        lra. }
      assert (Htri : Rabs L0 <= Rabs (L0 - LN) + Rabs LN).
      { replace L0 with ((L0 - LN) + LN) at 1 by ring. apply Rabs_triang. }
      fold LN in HfN. unfold e1, B0 in *. lra. }
    assert (Hhd' : Rabs h < eps / M) by (cbn [pos] in Hhd; unfold d in Hhd; exact Hhd).
    apply Rle_lt_trans with (4 * PI * PI * C * Rabs h); [exact Hlim_bd |].
    apply Rlt_le_trans with (M * Rabs h).
    - unfold M. pose proof (Rabs_pos_lt h Hh). nra.
    - apply Rmult_lt_compat_l with (r := M) in Hhd'; [| exact HM].
      replace (M * (eps / M)) with eps in Hhd' by (field; lra). lra. }
  (* Step 2: K(y) = exp(PI * y^2) * H(y) has K'(y) = 0, so K(y) = K(0) = 1 *)
  assert (Hval_all : forall y, H y = gauss_kernel 1 y).
  { intros y.
    set (K := fun z => exp (PI * z * z) * H z).
    assert (HK' : forall z, derivable_pt_lim K z 0).
    { intros z. unfold K.
      assert (Hpoly : derivable_pt_lim (fun w => PI * w * w) z (2 * PI * z)).
      { intros e0 He0.
        set (d0 := Rmin 1 (e0 / (PI + 1))).
        assert (Hd0 : 0 < d0) by (unfold d0; pose proof PI_RGT_0; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra]).
        exists (mkposreal d0 Hd0). intros h0 Hh0 Hh0d.
        replace ((PI * (z + h0) * (z + h0) - PI * z * z) / h0 - 2 * PI * z) with (PI * h0) by (field; exact Hh0).
        pose proof PI_RGT_0. rewrite Rabs_mult, (Rabs_pos_eq PI) by lra.
        assert (Hlt : Rabs h0 < e0 / (PI + 1)) by (apply Rlt_le_trans with d0; [exact Hh0d | unfold d0; apply Rmin_r]).
        assert (Hkey : PI * (e0 / (PI + 1)) <= e0).
        { unfold Rdiv. apply Rmult_le_reg_r with (PI + 1); [lra |].
          replace (PI * (e0 * / (PI + 1)) * (PI + 1)) with (PI * e0 * (/ (PI + 1) * (PI + 1))) by ring.
          rewrite Rinv_l by lra. nra. }
        pose proof (Rabs_pos h0). nra. }
      assert (He' : derivable_pt_lim (fun w => exp (PI * w * w)) z (exp (PI * z * z) * (2 * PI * z)))
        by exact (derivable_pt_lim_comp (fun w => PI * w * w) exp z _ _ Hpoly (derivable_pt_lim_exp _)).
      replace 0 with (exp (PI * z * z) * (2 * PI * z) * H z + exp (PI * z * z) * (- 2 * PI * z * H z)) by ring.
      exact (derivable_pt_lim_mult (fun w => exp (PI * w * w)) H z _ _ He' (Hode z)). }
    assert (HK_eq : K y = K 0).
    { destruct (Rle_lt_dec 0 y) as [Hpos | Hneg].
      - apply (deriv_zero_const K 0 y Hpos (fun z _ => HK' z)).
      - symmetry. apply (deriv_zero_const K y 0 ltac:(lra) (fun z _ => HK' z)). }
    unfold K in HK_eq. replace (PI * 0 * 0) with 0 in HK_eq by ring.
    rewrite exp_0, HH0, Rmult_1_l in HK_eq.
    unfold gauss_kernel.
    replace (- PI * 1 * y * y) with (- (PI * y * y)) by ring.
    rewrite exp_Ropp.
    apply Rmult_eq_reg_l with (exp (PI * y * y)); [| pose proof (exp_pos (PI * y * y)); lra].
    rewrite HK_eq, Rinv_r by (pose proof (exp_pos (PI * y * y)); lra). reflexivity. }
  intros xi Hf. rewrite <- (Hval_all xi). exact (HH xi).
Qed.

(** Full Gaussian Fourier Transform for ALL `0 < t` and ALL `xi : R`:
    `int_{-infty}^{infty} exp(-PI * t * x^2) * cos(2 * PI * xi * x) dx
       = (1 / sqrt t) * exp(-PI * xi^2 / t)`. *)
Theorem gauss_fourier_transform : forall t xi,
  0 < t ->
  let Hf := fun N : nat => gauss_fourier_cos_integrable t xi (- INR N) (INR N) ltac:(pose proof (pos_INR N); lra) in
  improper_int_R (gauss_fourier_cos t xi) Hf (/ sqrt t * gauss_kernel (/ t) xi).
Proof.
  intros t xi Ht Hf.
  pose proof PI_RGT_0 as Hpi.
  assert (Hsqt : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
  set (xi' := xi / sqrt t).
  pose proof (gauss_fourier_1_eval xi') as H1. cbv zeta in H1.
  (* Replace gauss_kernel 1 xi' with gauss_kernel (/ t) xi *)
  assert (Hker : gauss_kernel 1 xi' = gauss_kernel (/ t) xi).
  { unfold gauss_kernel, xi', Rdiv. f_equal.
    replace (- PI * 1 * (xi * / sqrt t) * (xi * / sqrt t))
      with (- PI * (/ sqrt t * / sqrt t) * xi * xi) by ring.
    rewrite <- Rinv_mult, sqrt_sqrt by lra. ring. }
  rewrite Hker in H1.
  unfold improper_int_R in *. intros eps Heps.
  destruct (H1 (eps * sqrt t / 2) ltac:(apply Rdiv_lt_0_compat; nra)) as [N1 HN1].
  set (M := - ln (Rmin 1 (eps * sqrt t * PI / 4)) / PI).
  destruct (archimed M) as [Hu _].
  set (K := Nat.max 1 (Nat.max N1 (Z.to_nat (Z.max 0 (up M))))).
  set (N0 := (Z.to_nat (Z.max 0 (up (INR K / sqrt t))) + 1)%nat).
  exists N0. intros N HN.
  (* Linear subst u = sqrt t * x transforms int_{-N}^N g_t(x) cos(2*PI*xi*x) dx
     to (/ sqrt t) * int_{-sqrt t * N}^{sqrt t * N} g_1(u) cos(2*PI*xi'*u) du *)
  assert (HN_pos : - INR N <= INR N) by (pose proof (pos_INR N); lra).
  assert (Hsub : Riemann_integrable
    (fun x => sqrt t * gauss_fourier_cos 1 xi' (sqrt t * x + 0)) (- INR N) (INR N)).
  { apply continuity_implies_RiemannInt; [exact HN_pos | intros x _; apply continuity_pt_scal].
    apply (continuity_pt_comp (fun w => sqrt t * w + 0) (gauss_fourier_cos 1 xi') x).
    - apply derivable_continuous_pt; exists (sqrt t).
      intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h0 Hh0 _.
      replace ((sqrt t * (x + h0) + 0 - (sqrt t * x + 0)) / h0 - sqrt t) with 0 by (field; exact Hh0).
      rewrite Rabs_R0; exact He0.
    - apply gauss_fourier_cos_continuous. }
  assert (Hpr_a : Riemann_integrable (gauss_fourier_cos 1 xi')
                    (sqrt t * - INR N + 0) (sqrt t * INR N + 0))
    by (apply gauss_fourier_cos_integrable; pose proof (pos_INR N); nra).
  pose proof (RiemannInt_lin_subst (gauss_fourier_cos 1 xi') (sqrt t) 0 (- INR N) (INR N)
                Hsub Hpr_a Hsqt HN_pos (fun u _ => gauss_fourier_cos_continuous 1 xi' u)) as Hls.
  assert (Hsc : RiemannInt Hsub = sqrt t * RiemannInt (Hf N)).
  { assert (Hsc_pr : Riemann_integrable (fun x => 0 + sqrt t * gauss_fourier_cos t xi x) (- INR N) (INR N))
      by (apply RiemannInt_P10; [apply RiemannInt_P14 | apply Hf]).
    pose proof (RiemannInt_P13 (RiemannInt_P14 (- INR N) (INR N) 0) (Hf N) Hsc_pr) as Hlin.
    rewrite RiemannInt_P15 in Hlin.
    transitivity (RiemannInt Hsc_pr); [| unfold fct_cte in Hlin; rewrite Hlin; ring].
    apply RiemannInt_P18; [exact HN_pos | intros x _; rewrite Rplus_0_l].
    unfold gauss_fourier_cos, gauss_kernel, xi'. f_equal. f_equal.
    - f_equal. replace (- PI * 1 * (sqrt t * x + 0) * (sqrt t * x + 0))
        with (- PI * (sqrt t * sqrt t) * x * x) by ring.
      rewrite sqrt_sqrt by lra. ring.
    - f_equal. field. lra. }
  (* Compare int_{-sqrt t * N}^{sqrt t * N} with int_{-K}^K using tail bound on [K, sqrt t * N] *)
  assert (HsqN_ge_K : INR K <= sqrt t * INR N).
  { destruct (archimed (INR K / sqrt t)) as [Huk _].
    assert (Hgt : INR K / sqrt t < INR N).
    { apply Rlt_le_trans with (IZR (up (INR K / sqrt t))); [exact Huk |].
      apply Rle_trans with (IZR (Z.max 0 (up (INR K / sqrt t)))); [apply IZR_le; lia |].
      rewrite (INR_IZR_INZ N). apply IZR_le.
      rewrite <- (Z2Nat.id (Z.max 0 (up (INR K / sqrt t)))) by lia. unfold N0 in HN; lia. }
    apply Rmult_lt_compat_l with (r := sqrt t) in Hgt; [| exact Hsqt].
    replace (sqrt t * (INR K / sqrt t)) with (INR K) in Hgt by (field; lra). lra. }
  set (prK := gauss_fourier_cos_integrable 1 xi' (- INR K) (INR K) ltac:(pose proof (pos_INR K); lra)).
  assert (Htail_bd : Rabs (RiemannInt Hpr_a - RiemannInt prK) < eps * sqrt t / 2).
  { pose (a := sqrt t * INR N).
    assert (Ha_eq1 : sqrt t * - INR N + 0 = - a) by (unfold a; ring).
    assert (Ha_eq2 : sqrt t * INR N + 0 = a) by (unfold a; ring).
    assert (Hpr_a' : Riemann_integrable (gauss_fourier_cos 1 xi') (- a) a)
      by (apply gauss_fourier_cos_integrable; pose proof (pos_INR K); lra).
    assert (Heq_a : RiemannInt Hpr_a = RiemannInt Hpr_a').
    { assert (Hgen : forall u v, u = - a -> v = a ->
        forall p : Riemann_integrable (gauss_fourier_cos 1 xi') u v, RiemannInt p = RiemannInt Hpr_a').
      { intros u v -> -> p. apply RiemannInt_P5. }
      exact (Hgen _ _ Ha_eq1 Ha_eq2 Hpr_a). }
    rewrite Heq_a.
    assert (HleL : - a <= - INR K) by (unfold a; lra).
    assert (HleR : INR K <= a) by (unfold a; lra).
    set (prL := gauss_fourier_cos_integrable 1 xi' (- a) (- INR K) HleL).
    set (prR := gauss_fourier_cos_integrable 1 xi' (INR K) a HleR).
    set (prM := gauss_fourier_cos_integrable 1 xi' (- a) (INR K) ltac:(pose proof (pos_INR K); lra)).
    pose proof (RiemannInt_P26 prL prK prM) as Hc1.
    pose proof (RiemannInt_P26 prM prR Hpr_a') as Hc2.
    replace (RiemannInt Hpr_a' - RiemannInt prK) with (RiemannInt prL + RiemannInt prR) by lra.
    (* Bound |int_K^a| <= int_K^a exp(-PI * u) du <= exp(-PI * K) / PI *)
    assert (Hexp_int : forall u v (Huv : u <= v), 1 <= u ->
      forall pr : Riemann_integrable (gauss_fourier_cos 1 xi') u v,
      Rabs (RiemannInt pr) <= exp (- PI * u) / PI).
    { intros u v Huv Hu1 pr.
      assert (Habs_pr : Riemann_integrable (fun x => Rabs (gauss_fourier_cos 1 xi' x)) u v).
      { apply continuity_implies_RiemannInt; [exact Huv | intros x _;
          exact (continuity_pt_comp (gauss_fourier_cos 1 xi') Rabs x
                   (gauss_fourier_cos_continuous 1 xi' x) (Rcontinuity_abs _))]. }
      assert (He_cont : continuity (fun x => exp (- PI * x))).
      { intros x. apply (continuity_pt_comp (fun w => - PI * w) exp x);
          [apply derivable_continuous_pt; exists (- PI); intros e0 He0; exists (mkposreal 1 ltac:(lra));
           intros h0 Hh0 _; replace ((- PI * (x + h0) - - PI * x) / h0 - - PI) with 0 by (field; exact Hh0);
           rewrite Rabs_R0; exact He0
          | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp]. }
      set (pr_e := continuity_implies_RiemannInt Huv (fun x _ => He_cont x)).
      apply Rle_trans with (RiemannInt Habs_pr); [apply RiemannInt_P17; exact Huv |].
      apply Rle_trans with (RiemannInt pr_e).
      - apply RiemannInt_P19; [exact Huv | intros x [Hx1 Hx2]].
        unfold gauss_fourier_cos, gauss_kernel.
        rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
        pose proof (COS_bound (2 * PI * xi' * x)).
        assert (Hc : Rabs (cos (2 * PI * xi' * x)) <= 1) by (apply Rabs_le; lra).
        assert (Hge : exp (- PI * 1 * x * x) <= exp (- PI * x)).
        { assert (Hx2' : x <= x * x) by nra. assert (He : - PI * 1 * x * x <= - PI * x) by nra.
          destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
        pose proof (exp_pos (- PI * 1 * x * x)). nra.
      - assert (Hanti : forall x, derivable_pt_lim (fun w => - exp (- PI * w) / PI) x (exp (- PI * x))).
        { intros x.
          assert (Hl : derivable_pt_lim (fun w => - PI * w) x (- PI)).
          { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h0 Hh0 _.
            replace ((- PI * (x + h0) - - PI * x) / h0 - - PI) with 0 by (field; exact Hh0).
            rewrite Rabs_R0; exact He0. }
          assert (He' : derivable_pt_lim (fun w => exp (- PI * w)) x (exp (- PI * x) * - PI))
            by exact (derivable_pt_lim_comp (fun w => - PI * w) exp x _ _ Hl (derivable_pt_lim_exp _)).
          assert (Hs : derivable_pt_lim (fun w => (- / PI) * exp (- PI * w)) x ((- / PI) * (exp (- PI * x) * - PI)))
            by (apply derivable_pt_lim_scal; exact He').
          intros e0 He0. destruct (Hs e0 He0) as [d0 Hd0]. exists d0. intros h0 Hh0 Hh0d.
          specialize (Hd0 h0 Hh0 Hh0d).
          replace ((- exp (- PI * (x + h0)) / PI - - exp (- PI * x) / PI) / h0 - exp (- PI * x))
            with (((- / PI) * exp (- PI * (x + h0)) - (- / PI) * exp (- PI * x)) / h0 -
                  (- / PI) * (exp (- PI * x) * - PI)) by (field; split; lra).
          exact Hd0. }
        rewrite (RiemannInt_ftc _ (fun w => - exp (- PI * w) / PI) u v pr_e Huv
                   (fun x _ => He_cont x) (fun x _ => Hanti x)).
        assert (Hev : 0 < exp (- PI * v) / PI) by (apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
        lra. }
    assert (HK1 : 1 <= INR K) by (replace 1 with (INR 1) by reflexivity; apply le_INR; unfold K; lia).
    pose proof (Hexp_int (INR K) a HleR HK1 prR) as HbdR.
    assert (HbdL : Rabs (RiemannInt prL) <= exp (- PI * INR K) / PI).
    { assert (HprL' : Riemann_integrable (fun u => gauss_fourier_cos 1 xi' (- u)) (- a) (- INR K)).
      { apply continuity_implies_RiemannInt; [exact HleL | intros x _;
          apply (continuity_pt_comp Ropp (gauss_fourier_cos 1 xi') x);
          [apply derivable_continuous_pt; exists (- 1); intros e0 He0; exists (mkposreal 1 ltac:(lra));
           intros h0 Hh0 _; replace ((- (x + h0) - - x) / h0 - - 1) with 0 by (field; exact Hh0);
           rewrite Rabs_R0; exact He0
          | apply gauss_fourier_cos_continuous]]. }
      assert (Heq1 : RiemannInt prL = RiemannInt HprL')
        by (apply RiemannInt_P18; [exact HleL | intros x _; symmetry; apply gauss_fourier_cos_even]).
      rewrite Heq1, (RiemannInt_reflect _ (INR K) a HprL' prR HleR (fun x _ => gauss_fourier_cos_continuous 1 xi' x)).
      exact HbdR. }
    assert (HK_gt : M < INR K).
    { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
      apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
      rewrite (INR_IZR_INZ K). apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. unfold K; lia. }
    assert (Hexp_K : exp (- PI * INR K) < eps * sqrt t * PI / 4).
    { apply Rlt_le_trans with (Rmin 1 (eps * sqrt t * PI / 4)); [| apply Rmin_r].
      assert (Hmp : 0 < Rmin 1 (eps * sqrt t * PI / 4))
        by (apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; [assert (He_sq : 0 < eps * sqrt t) by nra; nra | lra]]).
      rewrite <- (exp_ln (Rmin 1 (eps * sqrt t * PI / 4)) Hmp). apply exp_increasing.
      unfold M in HK_gt.
      pose proof (Rmult_lt_compat_l PI _ _ Hpi HK_gt) as Hlt.
      replace (PI * (- ln (Rmin 1 (eps * sqrt t * PI / 4)) / PI))
        with (- ln (Rmin 1 (eps * sqrt t * PI / 4))) in Hlt by (field; lra).
      lra. }
    apply Rle_lt_trans with (Rabs (RiemannInt prL) + Rabs (RiemannInt prR)); [apply Rabs_triang |].
    assert (H2pi : 2 * (exp (- PI * INR K) / PI) < eps * sqrt t / 2).
    { apply Rmult_lt_compat_l with (r := 2 / PI) in Hexp_K; [| apply Rdiv_lt_0_compat; lra].
      replace (2 / PI * (eps * sqrt t * PI / 4)) with (eps * sqrt t / 2) in Hexp_K by (field; lra).
      replace (2 * (exp (- PI * INR K) / PI)) with (2 / PI * exp (- PI * INR K)) by (field; lra).
      exact Hexp_K. }
    lra. }
  (* Combine via triangle inequality and divide by sqrt t *)
  pose proof (HN1 K ltac:(unfold K; lia)) as HK1_bd.
  unfold R_dist in *.
  replace (RiemannInt (Hf N) - / sqrt t * gauss_kernel (/ t) xi)
    with (/ sqrt t * ((RiemannInt Hpr_a - RiemannInt prK) + (RiemannInt prK - gauss_kernel (/ t) xi)))
    by (rewrite <- Hls, Hsc; field; lra).
  rewrite Rabs_mult, (Rabs_pos_eq (/ sqrt t)) by (left; apply Rinv_0_lt_compat; exact Hsqt).
  assert (Hsum_lt : Rabs ((RiemannInt Hpr_a - RiemannInt prK) + (RiemannInt prK - gauss_kernel (/ t) xi)) <
                    eps * sqrt t).
  { apply Rle_lt_trans with (Rabs (RiemannInt Hpr_a - RiemannInt prK) +
                             Rabs (RiemannInt prK - gauss_kernel (/ t) xi));
      [apply Rabs_triang |].
    match type of HK1_bd with Rabs (RiemannInt ?p - _) < _ => rewrite (RiemannInt_P5 prK p) at 2 end.
    lra. }
  apply Rmult_lt_compat_l with (r := / sqrt t) in Hsum_lt; [| apply Rinv_0_lt_compat; exact Hsqt].
  replace (/ sqrt t * (eps * sqrt t)) with eps in Hsum_lt by (field; lra).
  exact Hsum_lt.
Qed.
