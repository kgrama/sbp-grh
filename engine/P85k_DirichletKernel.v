(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85k_DirichletKernel.v — 1D Trigonometric Dirichlet Kernel on `[0, 1/2]`
    (P85 sum/ops series).

    Pure 1D trigonometric kernel primitives on top of `N09_RadialDecayLine`
    and `P85g1_RiemannCalculus`:
      1. `dirichlet_kernel K x = 1 + 2 * sum_{k=1}^K cos(2 * PI * k * x)`
      2. `dirichlet_kernel_continuous`
      3. `dirichlet_kernel_closed_form`:
           `sin (PI * x) * dirichlet_kernel K x = sin ((2 * INR K + 1) * PI * x)`
      4. `dirichlet_kernel_int_half`:
           `int_0^(1/2) (dirichlet_kernel K) = 1 / 2`
      5. `sin_ge_2x_on_half`:
           `0 <= x <= 1 / 2 -> 2 * x <= sin (PI * x)`

    Localisation at 0 lives in `P87a_DirichletLocalisation.v`.
    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import N09_RadialDecayLine P85g1_RiemannCalculus.

Open Scope R_scope.

Definition dirichlet_kernel (K : nat) (x : R) : R :=
  1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * x)) K.

Lemma dirichlet_kernel_continuous : forall K,
  continuity (dirichlet_kernel K).
Proof.
  intros K x. unfold dirichlet_kernel.
  apply continuity_pt_plus; [apply continuity_pt_const; unfold constant; intros; reflexivity |].
  apply continuity_pt_scal.
  induction K as [| k IH]; cbn [Rsum_nat].
  - apply continuity_pt_const; unfold constant; intros; reflexivity.
  - apply continuity_pt_plus; [exact IH |].
    apply (continuity_pt_comp (fun u => 2 * PI * INR (S k) * u) cos x).
    + apply derivable_continuous_pt; exists (2 * PI * INR (S k)).
      intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
      replace ((2 * PI * INR (S k) * (x + h) - 2 * PI * INR (S k) * x) / h - 2 * PI * INR (S k))
        with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    + apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos.
Qed.

Lemma two_sin_cos : forall a b : R,
  2 * sin a * cos b = sin (b + a) - sin (b - a).
Proof.
  intros a b. rewrite sin_plus, sin_minus. ring.
Qed.

Theorem dirichlet_kernel_closed_form : forall K x,
  sin (PI * x) * dirichlet_kernel K x = sin ((2 * INR K + 1) * PI * x).
Proof.
  induction K as [| k IH]; intros x; unfold dirichlet_kernel in *; cbn [Rsum_nat].
  - cbn [INR]. replace (1 + 2 * 0) with 1 by ring. rewrite Rmult_1_r. f_equal; ring.
  - rewrite S_INR.
    replace (sin (PI * x) * (1 + 2 * (Rsum_nat (fun k0 => cos (2 * PI * INR (S k0) * x)) k +
                                      cos (2 * PI * (INR k + 1) * x))))
      with (sin (PI * x) * (1 + 2 * Rsum_nat (fun k0 => cos (2 * PI * INR (S k0) * x)) k) +
            2 * sin (PI * x) * cos (2 * PI * (INR k + 1) * x)) by ring.
    rewrite IH, two_sin_cos.
    replace (2 * PI * (INR k + 1) * x + PI * x) with ((2 * (INR k + 1) + 1) * PI * x) by ring.
    replace (2 * PI * (INR k + 1) * x - PI * x) with ((2 * INR k + 1) * PI * x) by ring.
    ring.
Qed.

Lemma sin_INR_PI : forall n : nat, sin (INR n * PI) = 0.
Proof.
  induction n as [| k IH].
  - cbn [INR]. rewrite Rmult_0_l. apply sin_0.
  - rewrite S_INR. replace ((INR k + 1) * PI) with (INR k * PI + PI) by ring.
    rewrite sin_plus, sin_PI, cos_PI, IH. ring.
Qed.

Lemma cos_2PI_Sk_int_half : forall k : nat,
  forall pr : Riemann_integrable (fun x => cos (2 * PI * INR (S k) * x)) 0 (1 / 2),
  RiemannInt pr = 0.
Proof.
  intros k pr.
  pose proof PI_RGT_0 as Hpi.
  assert (Hk : 0 < INR (S k)) by (apply lt_0_INR; lia).
  set (c := 2 * PI * INR (S k)).
  assert (Hc : 0 < c) by (unfold c; nra).
  assert (Hcont : forall x, 0 <= x <= 1 / 2 -> continuity_pt (fun u => cos (c * u)) x).
  { intros x _. apply (continuity_pt_comp (fun u => c * u) cos x).
    - apply derivable_continuous_pt; exists c.
      intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
      replace ((c * (x + h) - c * x) / h - c) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact He0.
    - apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos. }
  assert (Hderiv : forall x, 0 <= x <= 1 / 2 ->
    derivable_pt_lim (fun u => sin (c * u) / c) x (cos (c * x))).
  { intros x _.
    assert (Hl : derivable_pt_lim (fun u => c * u) x c).
    { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
      replace ((c * (x + h) - c * x) / h - c) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact He0. }
    assert (Hs : derivable_pt_lim (fun u => sin (c * u)) x (cos (c * x) * c))
      by exact (derivable_pt_lim_comp (fun u => c * u) sin x c (cos (c * x)) Hl (derivable_pt_lim_sin _)).
    assert (Hsc : derivable_pt_lim (fun u => / c * sin (c * u)) x (/ c * (cos (c * x) * c)))
      by (apply derivable_pt_lim_scal; exact Hs).
    intros e0 He0; destruct (Hsc e0 He0) as [d Hd]; exists d; intros h Hh Hhd.
    specialize (Hd h Hh Hhd).
    replace ((sin (c * (x + h)) / c - sin (c * x) / c) / h - cos (c * x))
      with ((/ c * sin (c * (x + h)) - / c * sin (c * x)) / h - / c * (cos (c * x) * c))
      by (field; split; lra).
    exact Hd. }
  pose proof (RiemannInt_ftc (fun u => cos (c * u)) (fun u => sin (c * u) / c) 0 (1 / 2) pr ltac:(lra) Hcont Hderiv) as Hftc.
  rewrite Hftc.
  replace (c * (1 / 2)) with (INR (S k) * PI) by (unfold c; field).
  replace (c * 0) with 0 by ring.
  rewrite sin_INR_PI, sin_0. field; lra.
Qed.

Theorem dirichlet_kernel_int_half : forall K : nat,
  forall pr : Riemann_integrable (dirichlet_kernel K) 0 (1 / 2),
  RiemannInt pr = 1 / 2.
Proof.
  induction K as [| k IH]; intros pr.
  - transitivity (RiemannInt (RiemannInt_P14 0 (1 / 2) 1));
      [apply RiemannInt_P18; [lra | intros x _; unfold dirichlet_kernel, fct_cte; cbn [Rsum_nat]; ring]
      | rewrite RiemannInt_P15; lra].
  - assert (Hpr_k : Riemann_integrable (dirichlet_kernel k) 0 (1 / 2))
      by (apply continuity_implies_RiemannInt; [lra | intros x _; apply dirichlet_kernel_continuous]).
    assert (Hpr_c : Riemann_integrable (fun x => cos (2 * PI * INR (S k) * x)) 0 (1 / 2)).
    { apply continuity_implies_RiemannInt; [lra | intros x _].
      apply (continuity_pt_comp (fun u => 2 * PI * INR (S k) * u) cos x);
        [apply derivable_continuous_pt; exists (2 * PI * INR (S k));
         intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h Hh _;
         replace ((2 * PI * INR (S k) * (x + h) - 2 * PI * INR (S k) * x) / h - 2 * PI * INR (S k))
           with 0 by (field; exact Hh); rewrite Rabs_R0; exact He0
        | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos]. }
    assert (Hsum : Riemann_integrable (fun x => dirichlet_kernel k x + 2 * cos (2 * PI * INR (S k) * x)) 0 (1 / 2))
      by (apply RiemannInt_P10; [exact Hpr_k | exact Hpr_c]).
    pose proof (RiemannInt_P13 Hpr_k Hpr_c Hsum) as Hlin.
    transitivity (RiemannInt Hsum).
    + apply RiemannInt_P18; [lra | intros x _; unfold dirichlet_kernel; cbn [Rsum_nat]; ring].
    + rewrite Hlin, (IH Hpr_k), (cos_2PI_Sk_int_half k Hpr_c). ring.
Qed.

Theorem sin_ge_2x_on_half : forall x,
  0 <= x <= 1 / 2 -> 2 * x <= sin (PI * x).
Proof.
  intros x [Hx1 Hx2].
  set (h := fun u => sin (PI * u) - 2 * u).
  set (h' := fun u => PI * cos (PI * u) - 2).
  assert (Hh0 : h 0 = 0) by (unfold h; rewrite Rmult_0_r, sin_0; ring).
  assert (Hh_half : h (1 / 2) = 0) by (unfold h; replace (PI * (1 / 2)) with (PI / 2) by field; rewrite sin_PI2; field).
  assert (Hh' : forall u, derivable_pt_lim h u (h' u)).
  { intros u. unfold h, h'.
    assert (Hl : derivable_pt_lim (fun w => PI * w) u PI).
    { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros d Hd _.
      replace ((PI * (u + d) - PI * u) / d - PI) with 0 by (field; exact Hd).
      rewrite Rabs_R0; exact He0. }
    assert (Hs : derivable_pt_lim (fun w => sin (PI * w)) u (PI * cos (PI * u))).
    { replace (PI * cos (PI * u)) with (cos (PI * u) * PI) by ring.
      exact (derivable_pt_lim_comp (fun w => PI * w) sin u PI (cos (PI * u)) Hl (derivable_pt_lim_sin _)). }
    assert (H2 : derivable_pt_lim (fun w => 2 * w) u 2).
    { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros d Hd _.
      replace ((2 * (u + d) - 2 * u) / d - 2) with 0 by (field; exact Hd).
      rewrite Rabs_R0; exact He0. }
    exact (derivable_pt_lim_minus (fun w => sin (PI * w)) (fun w => 2 * w) u _ _ Hs H2). }
  destruct (Rle_lt_dec 0 (h x)) as [Hge | Hlt]; [unfold h in Hge; lra |].
  exfalso.
  assert (Hx_pos : 0 < x) by (destruct Hx1 as [? | <-]; [assumption | lra]).
  assert (Hx_lt : x < 1 / 2) by (destruct Hx2 as [? | ->]; [assumption | lra]).
  destruct (MVT_cor2 h h' 0 x Hx_pos (fun u _ => Hh' u)) as [c1 [Hmv1 [Hc1a Hc1b]]].
  destruct (MVT_cor2 h h' x (1 / 2) Hx_lt (fun u _ => Hh' u)) as [c2 [Hmv2 [Hc2a Hc2b]]].
  rewrite Hh0, Rminus_0_r in Hmv1. rewrite Hh_half in Hmv2.
  assert (H1 : h' c1 < 0) by nra.
  assert (H2 : 0 < h' c2) by nra.
  pose proof PI_RGT_0 as Hpi.
  assert (Hcos_dec : cos (PI * c2) < cos (PI * c1)) by (apply cos_decreasing_1; nra).
  unfold h' in H1, H2. nra.
Qed.
