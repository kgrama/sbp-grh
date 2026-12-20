(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87aq3_WeakFEPairTheta.v — Weak Functional-Equation Theta Pairs
 *   (`WeakFEPair`) and Rapid Decay Scaling/Product Closure.
 *
 *  Ported from OpenAI Lean (`OAI/NumberTheory/DirichletL/`,
 *  `SevenEighths.ThetaProduct` as exposed in `HeckeSevenEighths.lean`).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Rpower Lra.
From SBP Require Import P00R_CylinderEquivalence P85f1_ComplexSeriesCore P87ap2a_HolomorphicBoxCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPLEX & RPOWER HELPERS                                               *)
(** ========================================================================= *)

Lemma c_mul_nz_of_nz : forall z w : C,
  z <> c_zero -> w <> c_zero -> c_mul z w <> c_zero.
Proof.
  intros z w Hz Hw Hmul.
  assert (Hn : c_norm2 (c_mul z w) = 0)
    by (rewrite Hmul; unfold c_norm2, c_zero; cbn [fst snd]; ring).
  rewrite c_norm2_mul in Hn.
  destruct (Rmult_integral _ _ Hn) as [Hz0 | Hw0].
  - apply Hz. destruct z as [zx zy]; unfold c_norm2, c_zero in *; cbn [fst snd] in *.
    f_equal; nra.
  - apply Hw. destruct w as [wx wy]; unfold c_norm2, c_zero in *; cbn [fst snd] in *.
    f_equal; nra.
Qed.

Lemma c_scale_nz_of_nz : forall (k : R) (z : C),
  k <> 0 -> z <> c_zero -> c_scale k z <> c_zero.
Proof.
  intros k [x y] Hk Hz Hsc.
  unfold c_scale, c_zero in Hsc; cbn [fst snd] in Hsc.
  inversion Hsc as [[Hx Hy]].
  apply Hz. unfold c_zero; f_equal; nra.
Qed.

Lemma Rpower_zero_exp : forall x : R,
  Rpower x 0 = 1.
Proof.
  intro x. unfold Rpower. rewrite Rmult_0_l, exp_0. reflexivity.
Qed.

Lemma Rpower_pos_local : forall x r : R,
  0 < Rpower x r.
Proof.
  intros x r. unfold Rpower. apply exp_pos.
Qed.

Lemma Rpower_mul_base : forall u x r : R,
  0 < u -> 0 < x ->
  Rpower (u * x) r = Rpower u r * Rpower x r.
Proof.
  intros u x r Hu Hx. unfold Rpower.
  rewrite ln_mult, Rmult_plus_distr_l, exp_plus by assumption.
  reflexivity.
Qed.

Lemma Rpower_add_exp : forall x r1 r2 : R,
  Rpower x (r1 + r2) = Rpower x r1 * Rpower x r2.
Proof.
  intros x r1 r2. unfold Rpower.
  rewrite Rmult_plus_distr_r, exp_plus. reflexivity.
Qed.

Lemma Rpower_Rinv_base : forall u k : R,
  0 < u ->
  Rpower (/ u) k = Rpower u (- k).
Proof.
  intros u k Hu. unfold Rpower.
  rewrite ln_Rinv by exact Hu.
  f_equal; ring.
Qed.

(** ========================================================================= *)
(** 2. RAPID DECAY AT INFINITY & PRODUCT / RESCALING CLOSURE                  *)
(** ========================================================================= *)

Definition is_big_O_rpow_at_top (g : R -> C) (r : R) : Prop :=
  exists M X0 : R,
    0 <= M /\ 0 < X0 /\
    forall x : R, X0 <= x -> c_abs (g x) <= M * Rpower x r.

Definition rapid_decay_sub (f : R -> C) (a : C) : Prop :=
  forall r : R, is_big_O_rpow_at_top (fun x => c_sub (f x) a) r.

Theorem rapid_product_sub : forall (f g : R -> C) (a b : C),
  rapid_decay_sub f a ->
  rapid_decay_sub g b ->
  rapid_decay_sub (fun x => c_mul (f x) (g x)) (c_mul a b).
Proof.
  intros f g a b Hf Hg r.
  destruct (Hf r) as [Mf [Xf [HMf [HXf Hfb]]]].
  destruct (Hg r) as [Mg [Xg [HMg [HXg Hgb]]]].
  destruct (Hg 0) as [Mg0 [Xg0 [HMg0 [HXg0 Hg0b]]]].
  set (C_g := Mg0 + c_abs b).
  assert (HCg_nn : 0 <= C_g) by (unfold C_g; pose proof (c_abs_nonneg b); lra).
  set (M := Mf * C_g + c_abs a * Mg).
  set (X0 := Rmax Xf (Rmax Xg Xg0)).
  assert (HX0_pos : 0 < X0).
  { unfold X0. eapply Rlt_le_trans; [exact HXf | apply Rmax_l]. }
  exists M, X0. split; [unfold M; pose proof (c_abs_nonneg a); nra | split; [exact HX0_pos |]].
  intros x Hx.
  assert (Hx_f : Xf <= x) by (eapply Rle_trans; [unfold X0; apply Rmax_l | exact Hx]).
  assert (Hx_g : Xg <= x).
  { eapply Rle_trans; [| exact Hx]. unfold X0.
    eapply Rle_trans; [apply Rmax_l | apply Rmax_r]. }
  assert (Hx_g0 : Xg0 <= x).
  { eapply Rle_trans; [| exact Hx]. unfold X0.
    eapply Rle_trans; [apply Rmax_r | apply Rmax_r]. }
  assert (Hgx_bd : c_abs (g x) <= C_g).
  { replace (g x) with (c_add (c_sub (g x) b) b)
      by (destruct (g x), b; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [apply c_abs_triang |].
    pose proof (Hg0b x Hx_g0) as H0.
    rewrite Rpower_zero_exp, Rmult_1_r in H0.
    unfold C_g; lra. }
  replace (c_sub (c_mul (f x) (g x)) (c_mul a b))
    with (c_add (c_mul (c_sub (f x) a) (g x)) (c_mul a (c_sub (g x) b)))
    by (destruct (f x), (g x), a, b; unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
  eapply Rle_trans; [apply c_abs_triang |].
  rewrite !c_abs_mul.
  pose proof (Hfb x Hx_f) as Hfx.
  pose proof (Hgb x Hx_g) as Hgx.
  pose proof (c_abs_nonneg (c_sub (f x) a)) as Hfa_nn.
  pose proof (c_abs_nonneg (g x)) as Hg_nn.
  pose proof (c_abs_nonneg a) as Ha_nn.
  pose proof (Rpower_pos_local x r) as Hrp_pos.
  assert (H1 : c_abs (c_sub (f x) a) * c_abs (g x) <= Mf * C_g * Rpower x r).
  { apply Rle_trans with ((Mf * Rpower x r) * C_g);
      [apply Rmult_le_compat; assumption | lra]. }
  assert (H2 : c_abs a * c_abs (c_sub (g x) b) <= c_abs a * Mg * Rpower x r).
  { apply Rle_trans with (c_abs a * (Mg * Rpower x r));
      [apply Rmult_le_compat_l; assumption | lra]. }
  unfold M; lra.
Qed.

Theorem rapid_rescale : forall (f : R -> C) (a : C) (u : R),
  0 < u ->
  rapid_decay_sub f a ->
  rapid_decay_sub (fun x => f (u * x)) a.
Proof.
  intros f a u Hu Hf r.
  destruct (Hf r) as [M [X0 [HM [HX0 Hfb]]]].
  set (X1 := Rmax 1 (X0 / u)).
  assert (HX1_pos : 0 < X1) by (unfold X1; pose proof (Rmax_l 1 (X0 / u)); lra).
  exists (M * Rpower u r), X1.
  split; [pose proof (Rpower_pos_local u r); nra | split; [exact HX1_pos |]].
  intros x Hx.
  assert (Hx_ge_1 : 1 <= x) by (eapply Rle_trans; [unfold X1; apply Rmax_l | exact Hx]).
  assert (Hux_ge_X0 : X0 <= u * x).
  { assert (Hx_ge_div : X0 / u <= x) by (eapply Rle_trans; [unfold X1; apply Rmax_r | exact Hx]).
    apply (Rmult_le_compat_l u) in Hx_ge_div; [| lra].
    replace (u * (X0 / u)) with X0 in Hx_ge_div by (field; lra).
    exact Hx_ge_div. }
  pose proof (Hfb (u * x) Hux_ge_X0) as Hbd.
  rewrite Rpower_mul_base in Hbd by lra.
  lra.
Qed.

(** ========================================================================= *)
(** 3. WEAK FUNCTIONAL-EQUATION PAIRS (`WeakFEPair`)                          *)
(** ========================================================================= *)

Record WeakFEPair : Type := mk_weak_fe_pair {
  fe_f     : R -> C;
  fe_g     : R -> C;
  fe_k     : R;
  fe_eps   : C;
  fe_f0    : C;
  fe_g0    : C;
  fe_k_pos : 0 < fe_k;
  fe_eps_nz : fe_eps <> c_zero;
  fe_eq    : forall x : R, 0 < x ->
               fe_f (1 / x) = c_scale (Rpower x fe_k) (c_mul fe_eps (fe_g x));
  fe_f_top : rapid_decay_sub fe_f fe_f0;
  fe_g_top : rapid_decay_sub fe_g fe_g0
}.

Definition weak_fe_pair_product (P Q : WeakFEPair) : WeakFEPair.
Proof.
  refine (mk_weak_fe_pair
    (fun x => c_mul (fe_f P x) (fe_f Q x))
    (fun x => c_mul (fe_g P x) (fe_g Q x))
    (fe_k P + fe_k Q)
    (c_mul (fe_eps P) (fe_eps Q))
    (c_mul (fe_f0 P) (fe_f0 Q))
    (c_mul (fe_g0 P) (fe_g0 Q))
    _ _ _ _ _).
  - exact (Rplus_lt_0_compat _ _ (fe_k_pos P) (fe_k_pos Q)).
  - exact (c_mul_nz_of_nz _ _ (fe_eps_nz P) (fe_eps_nz Q)).
  - intros x Hx. rewrite (fe_eq P x Hx), (fe_eq Q x Hx), Rpower_add_exp.
    destruct (fe_eps P), (fe_eps Q), (fe_g P x), (fe_g Q x).
    unfold c_scale, c_mul; cbn [fst snd]; f_equal; ring.
  - exact (rapid_product_sub _ _ _ _ (fe_f_top P) (fe_f_top Q)).
  - exact (rapid_product_sub _ _ _ _ (fe_g_top P) (fe_g_top Q)).
Defined.

Definition weak_fe_pair_rescale (P : WeakFEPair) (u : R) (hu : 0 < u) : WeakFEPair.
Proof.
  refine (mk_weak_fe_pair
    (fun x => fe_f P (u * x))
    (fun x => fe_g P (/ u * x))
    (fe_k P)
    (c_scale (Rpower u (- fe_k P)) (fe_eps P))
    (fe_f0 P)
    (fe_g0 P)
    (fe_k_pos P)
    _ _ _ _).
  - apply c_scale_nz_of_nz; [pose proof (Rpower_pos_local u (- fe_k P)); lra | exact (fe_eps_nz P)].
  - intros x Hx.
    assert (Hux : 0 < / u * x) by (apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; exact hu | exact Hx]).
    replace (u * (1 / x)) with (1 / (/ u * x)) by (field; lra).
    rewrite (fe_eq P (/ u * x) Hux).
    rewrite Rpower_mul_base by (try apply Rinv_0_lt_compat; assumption).
    rewrite Rpower_Rinv_base by exact hu.
    destruct (fe_eps P), (fe_g P (/ u * x)).
    unfold c_scale, c_mul; cbn [fst snd]; f_equal; ring.
  - exact (rapid_rescale _ _ u hu (fe_f_top P)).
  - exact (rapid_rescale _ _ (/ u) (Rinv_0_lt_compat u hu) (fe_g_top P)).
Defined.

Lemma weak_fe_pair_product_k : forall P Q : WeakFEPair,
  fe_k (weak_fe_pair_product P Q) = fe_k P + fe_k Q.
Proof. intros P Q; reflexivity. Qed.

Lemma weak_fe_pair_rescale_k : forall (P : WeakFEPair) (u : R) (hu : 0 < u),
  fe_k (weak_fe_pair_rescale P u hu) = fe_k P.
Proof. intros P u hu; reflexivity. Qed.
