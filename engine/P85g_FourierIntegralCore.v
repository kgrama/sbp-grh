(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g_FourierIntegralCore.v — Gaussian Fourier Channels, Existence,
    Normalization & Quadratic Moment Bounds (P85 sum/ops series).

    Part 1 of [P85g_FourierIntegral]:
      - `gauss_fourier_cos` (even), `gauss_fourier_sin` (odd)
      - `gauss_fourier_cos_continuous`, `gauss_fourier_cos_integrable`
      - `gauss_fourier_cos_improper_sig`: constructive improper Fourier
        cosine transform for ALL `0 < t` and ALL `xi : R`
      - `gauss_fourier_cos_at_0_1`: exact normalization
        `int_{-infty}^{infty} exp(-PI * x^2) * cos(0) dx = 1` (from `P85g2.gauss_integral_1`)
      - `gauss_x2_bound`, `gauss_x2_int_bound`: uniform quadratic moment bound
        on `int_{-N}^N x^2 * exp(-PI * x^2) dx`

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
    assert (Hbd_pt : forall x, INR k <= x * x -> Rabs (gauss_fourier_cos t xi x) <= pow r k).
    { intros x Hxsq. unfold gauss_fourier_cos.
      rewrite Rabs_mult, (Rabs_pos_eq (gauss_kernel t x)) by apply gauss_kernel_nonneg.
      pose proof (COS_bound (2 * PI * xi * x)).
      assert (Hc : Rabs (cos (2 * PI * xi * x)) <= 1) by (apply Rabs_le; lra).
      assert (Hg : gauss_kernel t x <= pow r k).
      { unfold gauss_kernel, r. rewrite pow_exp_INR.
        assert (Hpit : 0 < PI * t) by nra.
        pose proof (pos_INR k).
        assert (He : - PI * t * x * x <= INR k * (- PI * t)) by nra.
        destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      pose proof (gauss_kernel_nonneg t x). nra. }
    assert (Hbd_r : Rabs (RiemannInt Hright) <= pow r k).
    { replace (pow r k) with ((INR (S k) - INR k) * pow r k) by (rewrite S_INR; ring).
      apply Hbd_int; [exact Hle3 |].
      intros x [Hx1 Hx2]. apply Hbd_pt.
      destruct k as [| k']; [cbn [INR]; nra |].
      assert (H1k : 1 <= INR (S k')) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      nra. }
    assert (Hbd_l : Rabs (RiemannInt Hleft) <= pow r k).
    { replace (pow r k) with ((- INR k - - INR (S k)) * pow r k) by (rewrite S_INR; ring).
      apply Hbd_int; [exact Hle1 |].
      intros x [Hx1 Hx2]. apply Hbd_pt.
      destruct k as [| k']; [cbn [INR]; nra |].
      assert (H1k : 1 <= INR (S k')) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      nra. }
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
