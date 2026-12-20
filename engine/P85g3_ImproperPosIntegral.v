(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g3_ImproperPosIntegral.v — Improper Integrals on (0, infty) &
    Radial-Mirror Substitutions (P85 sum/ops series).

    Extends `P85g1_RiemannCalculus` to the positive half-line `(0, infty)`,
    canonically split at the radial mirror point `t = 1` (`N02_RadialLogLine`):
      1. Finite-interval Haar scaling (`RiemannInt_scale_haar`) and radial-mirror
         inversion (`RiemannInt_inv_haar`: `int_a^b f(t)/t dt = int_{1/b}^{1/a} f(1/u)/u du`).
      2. Elementary power and exponential benchmarks (`RiemannInt_power_eval`,
         `RiemannInt_exp_decay_eval`).
      3. Improper integral predicates `improper_int_0_1`, `improper_int_1_inf`,
         and `improper_int_pos` (split at `t = 1`), with uniqueness, extensionality,
         linearity, radial-mirror inversion, Haar scaling, comparison bounds, and
         constructive `sig` domination convergence via `R_complete`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import P85g1_RiemannCalculus.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE-INTERVAL SUBSTITUTIONS & ELEMENTARY EVALUATIONS ON (0, infty)   *)
(** ========================================================================= *)

Lemma derivable_pt_lim_inv_pos : forall x,
  0 < x -> derivable_pt_lim Rinv x (- / (x * x)).
Proof.
  intros x Hx eps Heps.
  set (d := Rmin (x / 2) (eps * (x * x * (x / 2)))).
  assert (Hx2 : 0 < x * x) by nra.
  assert (Hx3 : 0 < x * x * (x / 2)) by nra.
  assert (Hd : 0 < d) by (unfold d; apply Rmin_glb_lt; nra).
  exists (mkposreal d Hd). intros h Hh Hhd. simpl in Hhd.
  assert (Hh1 : Rabs h < x / 2) by (unfold d in Hhd; pose proof (Rmin_l (x / 2) (eps * (x * x * (x / 2)))); lra).
  assert (Hxh : x / 2 < x + h) by (destruct (Rabs_def2 _ _ Hh1); lra).
  assert (Hx3h : 0 < x * x * (x + h)) by nra.
  replace ((/ (x + h) - / x) / h - - / (x * x))
    with (h / (x * x * (x + h))) by (field; repeat split; lra).
  unfold Rdiv. rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (x * x * (x + h))) by lra.
  assert (Hinv_le : / (x * x * (x + h)) <= / (x * x * (x / 2)))
    by (apply Rinv_le_contravar; nra).
  assert (Hbd : Rabs h < eps * (x * x * (x / 2)))
    by (unfold d in Hhd; pose proof (Rmin_r (x / 2) (eps * (x * x * (x / 2)))); lra).
  apply Rle_lt_trans with (Rabs h * / (x * x * (x / 2)));
    [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hinv_le] |].
  assert (Hinv_pos : 0 < / (x * x * (x / 2))) by (apply Rinv_0_lt_compat; exact Hx3).
  apply Rlt_le_trans with ((eps * (x * x * (x / 2))) * / (x * x * (x / 2))); [nra |].
  right; field; lra.
Qed.

Lemma continuity_pt_inv_pos : forall x,
  0 < x -> continuity_pt Rinv x.
Proof.
  intros x Hx. apply derivable_continuous_pt.
  exists (- / (x * x)). exact (derivable_pt_lim_inv_pos x Hx).
Qed.

Lemma continuity_pt_ln_pos : forall x,
  0 < x -> continuity_pt ln x.
Proof.
  intros x Hx. apply derivable_continuous_pt.
  exists (/ x). exact (derivable_pt_lim_ln x Hx).
Qed.

(** Haar scaling on `[a, b]`: `int_a^b f(c*t)/t dt = int_{c*a}^{c*b} f(u)/u du`. *)
Theorem RiemannInt_scale_haar : forall f c a b
  (pr1 : Riemann_integrable (fun t => f (c * t) / t) a b)
  (pr2 : Riemann_integrable (fun u => f u / u) (c * a) (c * b)),
  0 < c -> 0 < a -> a <= b ->
  (forall u, c * a <= u <= c * b -> continuity_pt f u) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros f c a b pr1 pr2 Hc Ha Hab Hf.
  assert (Hcont : forall u, c * a + 0 <= u <= c * b + 0 -> continuity_pt (fun y => f y / y) u).
  { intros u Hu. unfold Rdiv.
    apply continuity_pt_mult; [apply Hf; lra | apply continuity_pt_inv_pos; nra]. }
  assert (pr1' : Riemann_integrable (fun t => c * (f (c * t + 0) / (c * t + 0))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros t Ht. apply continuity_pt_scal.
    apply (continuity_pt_comp (fun y => c * y + 0) (fun y => f y / y) t).
    - apply derivable_continuous_pt. exists c.
      intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((c * (t + h) + 0 - (c * t + 0)) / h - c) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    - apply Hcont; nra. }
  assert (pr2' : Riemann_integrable (fun u => f u / u) (c * a + 0) (c * b + 0)).
  { rewrite !Rplus_0_r. exact pr2. }
  assert (Heq1 : RiemannInt pr1 = RiemannInt pr1').
  { apply RiemannInt_P18; [exact Hab | intros t Ht].
    assert (Ht0 : 0 < t) by lra.
    rewrite Rplus_0_r. field; split; lra. }
  assert (Heq2 : RiemannInt pr2' = RiemannInt pr2).
  { generalize pr2'. rewrite !Rplus_0_r. intros p. apply RiemannInt_P5. }
  rewrite Heq1, <- Heq2.
  exact (RiemannInt_lin_subst (fun u => f u / u) c 0 a b pr1' pr2' Hc Hab Hcont).
Qed.

(** Radial-mirror inversion on `[a, b]`:
    `int_{1/b}^{1/a} f(1/u)/u du = int_a^b f(t)/t dt`. *)
Theorem RiemannInt_inv_haar : forall f a b
  (pr1 : Riemann_integrable (fun u => f (/ u) / u) (/ b) (/ a))
  (pr2 : Riemann_integrable (fun t => f t / t) a b),
  0 < a -> a <= b ->
  (forall t, a <= t <= b -> continuity_pt f t) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros f a b pr1 pr2 Ha Hab Hf.
  assert (Hb : 0 < b) by lra.
  assert (Hinv_ab : / b <= / a).
  { destruct Hab as [Hlt | ->]; [left; apply Rinv_lt_contravar; nra | right; reflexivity]. }
  assert (Hg_cont : forall t, a <= t <= b -> continuity_pt (fun y => f y / y) t).
  { intros t Ht. unfold Rdiv.
    apply continuity_pt_mult; [apply Hf; exact Ht | apply continuity_pt_inv_pos; lra]. }
  assert (Hf1_cont : forall u, / b <= u <= / a -> continuity_pt (fun y => f (/ y) / y) u).
  { intros u Hu.
    assert (Hu_pos : 0 < u) by (pose proof (Rinv_0_lt_compat b Hb); lra).
    assert (Hiu_bd : a <= / u <= b).
    { split.
      - rewrite <- (Rinv_inv a).
        destruct (proj2 Hu) as [Hlt | ->]; [left; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [exact Hu_pos | apply Rinv_0_lt_compat; exact Ha] | exact Hlt] | right; reflexivity].
      - rewrite <- (Rinv_inv b).
        destruct (proj1 Hu) as [Hlt | <-]; [left; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; exact Hb | exact Hu_pos] | exact Hlt] | right; reflexivity]. }
    unfold Rdiv. apply continuity_pt_mult.
    - apply (continuity_pt_comp Rinv f u); [apply continuity_pt_inv_pos; exact Hu_pos | apply Hf; exact Hiu_bd].
    - apply continuity_pt_inv_pos; exact Hu_pos. }
  set (P := primitive Hab (FTC_P1 Hab Hg_cont)).
  assert (Hderiv : forall u, / b <= u <= / a ->
    derivable_pt_lim (fun y => - P (/ y)) u (f (/ u) / u)).
  { intros u Hu.
    assert (Hu_pos : 0 < u) by (pose proof (Rinv_0_lt_compat b Hb); lra).
    assert (Hiu_bd : a <= / u <= b).
    { split.
      - rewrite <- (Rinv_inv a).
        destruct (proj2 Hu) as [Hlt | ->]; [left; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [exact Hu_pos | apply Rinv_0_lt_compat; exact Ha] | exact Hlt] | right; reflexivity].
      - rewrite <- (Rinv_inv b).
        destruct (proj1 Hu) as [Hlt | <-]; [left; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; exact Hb | exact Hu_pos] | exact Hlt] | right; reflexivity]. }
    assert (Hinv_d : derivable_pt_lim Rinv u (- / (u * u))) by (apply derivable_pt_lim_inv_pos; exact Hu_pos).
    assert (HP : derivable_pt_lim P (/ u) (f (/ u) / / u))
      by exact (RiemannInt_P28 Hab Hg_cont Hiu_bd).
    assert (Hc : derivable_pt_lim (fun y => P (/ y)) u ((f (/ u) / / u) * (- / (u * u))))
      by exact (derivable_pt_lim_comp Rinv P u (- / (u * u)) (f (/ u) / / u) Hinv_d HP).
    replace (f (/ u) / u) with (- ((f (/ u) / / u) * (- / (u * u)))) by (field; lra).
    exact (derivable_pt_lim_opp (fun y => P (/ y)) u _ Hc). }
  rewrite (RiemannInt_ftc _ (fun y => - P (/ y)) (/ b) (/ a) pr1 Hinv_ab Hf1_cont Hderiv).
  rewrite !Rinv_inv.
  replace (- P a - - P b) with (P b - P a) by ring.
  symmetry. exact (RiemannInt_P20 Hab (FTC_P1 Hab Hg_cont) pr2).
Qed.

(** Elementary power integral on `[a, b]`: `int_a^b t^(alpha-1) dt = (b^alpha - a^alpha)/alpha`. *)
Theorem RiemannInt_power_eval : forall alpha a b
  (pr : Riemann_integrable (fun t => exp ((alpha - 1) * ln t)) a b),
  alpha <> 0 -> 0 < a -> a <= b ->
  RiemannInt pr = (exp (alpha * ln b) - exp (alpha * ln a)) / alpha.
Proof.
  intros alpha a b pr Hnz Ha Hab.
  assert (Hcont : forall t, a <= t <= b -> continuity_pt (fun y => exp ((alpha - 1) * ln y)) t).
  { intros t Ht.
    apply (continuity_pt_comp (fun y => (alpha - 1) * ln y) exp t).
    - apply continuity_pt_scal; apply continuity_pt_ln_pos; lra.
    - apply derivable_continuous_pt; exists (exp ((alpha - 1) * ln t)); apply derivable_pt_lim_exp. }
  assert (Hderiv : forall t, a <= t <= b ->
    derivable_pt_lim (fun y => exp (alpha * ln y) / alpha) t (exp ((alpha - 1) * ln t))).
  { intros t Ht. assert (Ht0 : 0 < t) by lra.
    assert (H1 : derivable_pt_lim (fun y => alpha * ln y) t (alpha * / t)).
    { apply derivable_pt_lim_scal. apply derivable_pt_lim_ln; exact Ht0. }
    assert (H2 : derivable_pt_lim (fun y => exp (alpha * ln y)) t (exp (alpha * ln t) * (alpha * / t))).
    { exact (derivable_pt_lim_comp (fun y => alpha * ln y) exp t (alpha * / t) (exp (alpha * ln t))
               H1 (derivable_pt_lim_exp _)). }
    assert (H3 : derivable_pt_lim (fun y => / alpha * exp (alpha * ln y)) t
                   (/ alpha * (exp (alpha * ln t) * (alpha * / t)))).
    { apply derivable_pt_lim_scal; exact H2. }
    assert (Heq_val : / alpha * (exp (alpha * ln t) * (alpha * / t)) = exp ((alpha - 1) * ln t)).
    { replace ((alpha - 1) * ln t) with (alpha * ln t + - ln t) by ring.
      rewrite exp_plus, exp_Ropp, exp_ln by exact Ht0.
      field; split; lra. }
    rewrite Heq_val in H3.
    intros eps Heps. destruct (H3 eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
    replace ((exp (alpha * ln (t + h)) / alpha - exp (alpha * ln t) / alpha) / h)
      with ((/ alpha * exp (alpha * ln (t + h)) - / alpha * exp (alpha * ln t)) / h) by (field; split; lra).
    apply Hd; assumption. }
  rewrite (RiemannInt_ftc _ (fun y => exp (alpha * ln y) / alpha) a b pr Hab Hcont Hderiv).
  field; exact Hnz.
Qed.

(** Elementary exponential decay integral on `[a, b]`: `int_a^b exp(-c*t) dt = (exp(-c*a) - exp(-c*b))/c`. *)
Theorem RiemannInt_exp_decay_eval : forall c a b
  (pr : Riemann_integrable (fun t => exp (- c * t)) a b),
  0 < c -> a <= b ->
  RiemannInt pr = (exp (- c * a) - exp (- c * b)) / c.
Proof.
  intros c a b pr Hc Hab.
  assert (Hcont : forall t, a <= t <= b -> continuity_pt (fun y => exp (- c * y)) t).
  { intros t Ht.
    apply (continuity_pt_comp (fun y => - c * y) exp t).
    - apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id.
    - apply derivable_continuous_pt; exists (exp (- c * t)); apply derivable_pt_lim_exp. }
  assert (Hderiv : forall t, a <= t <= b ->
    derivable_pt_lim (fun y => - exp (- c * y) / c) t (exp (- c * t))).
  { intros t Ht.
    assert (H1 : derivable_pt_lim (fun y => - c * y) t (- c)).
    { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((- c * (t + h) - - c * t) / h - - c) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps. }
    assert (H2 : derivable_pt_lim (fun y => exp (- c * y)) t (exp (- c * t) * (- c))).
    { exact (derivable_pt_lim_comp (fun y => - c * y) exp t (- c) (exp (- c * t))
               H1 (derivable_pt_lim_exp _)). }
    assert (H3 : derivable_pt_lim (fun y => (- / c) * exp (- c * y)) t
                   ((- / c) * (exp (- c * t) * (- c)))).
    { apply derivable_pt_lim_scal; exact H2. }
    replace ((- / c) * (exp (- c * t) * (- c))) with (exp (- c * t)) in H3 by (field; lra).
    intros eps Heps. destruct (H3 eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
    replace ((- exp (- c * (t + h)) / c - - exp (- c * t) / c) / h)
      with (((- / c) * exp (- c * (t + h)) - (- / c) * exp (- c * t)) / h) by (field; split; lra).
    apply Hd; assumption. }
  rewrite (RiemannInt_ftc _ (fun y => - exp (- c * y) / c) a b pr Hab Hcont Hderiv).
  field; lra.
Qed.

(** ========================================================================= *)
(** 2. IMPROPER INTEGRAL PREDICATES ON (0, 1], [1, infty), AND (0, infty)     *)
(** ========================================================================= *)

Definition improper_int_1_inf (f : R -> R) (L : R) : Prop :=
  (forall B, 1 <= B -> inhabited (Riemann_integrable f 1 B)) /\
  forall eps, 0 < eps ->
    exists B0, 1 <= B0 /\
      forall B (pr : Riemann_integrable f 1 B), B0 <= B ->
        Rabs (RiemannInt pr - L) < eps.

Definition improper_int_0_1 (f : R -> R) (L : R) : Prop :=
  (forall a, 0 < a <= 1 -> inhabited (Riemann_integrable f a 1)) /\
  forall eps, 0 < eps ->
    exists a0, 0 < a0 <= 1 /\
      forall a (pr : Riemann_integrable f a 1), 0 < a <= a0 ->
        Rabs (RiemannInt pr - L) < eps.

Definition improper_int_pos (f : R -> R) (L : R) : Prop :=
  exists L0 L1, improper_int_0_1 f L0 /\ improper_int_1_inf f L1 /\ L = L0 + L1.

(** ========================================================================= *)
(** 3. UNIQUENESS, EXTENSIONALITY, LINEARITY, AND COMPARISON                  *)
(** ========================================================================= *)

Lemma improper_int_1_inf_unique : forall f L1 L2,
  improper_int_1_inf f L1 -> improper_int_1_inf f L2 -> L1 = L2.
Proof.
  intros f L1 L2 [Hri1 Hcv1] [_ Hcv2].
  destruct (Req_dec L1 L2) as [Heq | Hneq]; [exact Heq | exfalso].
  set (eps := Rabs (L1 - L2) / 2).
  assert (Heps : 0 < eps) by (unfold eps; pose proof (Rabs_pos_lt (L1 - L2) ltac:(lra)); lra).
  destruct (Hcv1 eps Heps) as [B1 [HB1 H1]].
  destruct (Hcv2 eps Heps) as [B2 [HB2 H2]].
  set (B := Rmax B1 B2).
  assert (HB : 1 <= B) by (unfold B; pose proof (Rmax_l B1 B2); lra).
  destruct (Hri1 B HB) as [prB].
  specialize (H1 B prB (Rmax_l B1 B2)).
  specialize (H2 B prB (Rmax_r B1 B2)).
  assert (Htri : Rabs (L1 - L2) <= Rabs (RiemannInt prB - L1) + Rabs (RiemannInt prB - L2)).
  { replace (L1 - L2) with ((RiemannInt prB - L2) + - (RiemannInt prB - L1)) by ring.
    apply Rle_trans with (Rabs (RiemannInt prB - L2) + Rabs (- (RiemannInt prB - L1)));
      [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  unfold eps in *; lra.
Qed.

Lemma improper_int_0_1_unique : forall f L1 L2,
  improper_int_0_1 f L1 -> improper_int_0_1 f L2 -> L1 = L2.
Proof.
  intros f L1 L2 [Hri1 Hcv1] [_ Hcv2].
  destruct (Req_dec L1 L2) as [Heq | Hneq]; [exact Heq | exfalso].
  set (eps := Rabs (L1 - L2) / 2).
  assert (Heps : 0 < eps) by (unfold eps; pose proof (Rabs_pos_lt (L1 - L2) ltac:(lra)); lra).
  destruct (Hcv1 eps Heps) as [a1 [Ha1 H1]].
  destruct (Hcv2 eps Heps) as [a2 [Ha2 H2]].
  set (a := Rmin a1 a2).
  assert (Ha : 0 < a <= 1).
  { unfold a; split; [apply Rmin_glb_lt; lra | pose proof (Rmin_l a1 a2); lra]. }
  destruct (Hri1 a Ha) as [pra].
  specialize (H1 a pra (conj (proj1 Ha) (Rmin_l a1 a2))).
  specialize (H2 a pra (conj (proj1 Ha) (Rmin_r a1 a2))).
  assert (Htri : Rabs (L1 - L2) <= Rabs (RiemannInt pra - L1) + Rabs (RiemannInt pra - L2)).
  { replace (L1 - L2) with ((RiemannInt pra - L2) + - (RiemannInt pra - L1)) by ring.
    apply Rle_trans with (Rabs (RiemannInt pra - L2) + Rabs (- (RiemannInt pra - L1)));
      [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  unfold eps in *; lra.
Qed.

Lemma improper_int_pos_unique : forall f L1 L2,
  improper_int_pos f L1 -> improper_int_pos f L2 -> L1 = L2.
Proof.
  intros f L1 L2 [a0 [a1 [Ha0 [Ha1 ->]]]] [b0 [b1 [Hb0 [Hb1 ->]]]].
  rewrite (improper_int_0_1_unique f a0 b0 Ha0 Hb0).
  rewrite (improper_int_1_inf_unique f a1 b1 Ha1 Hb1).
  reflexivity.
Qed.

Lemma improper_int_1_inf_ext : forall f g L,
  (forall t, 1 <= t -> f t = g t) ->
  (forall B, 1 <= B -> inhabited (Riemann_integrable g 1 B)) ->
  improper_int_1_inf f L ->
  improper_int_1_inf g L.
Proof.
  intros f g L Hext Hrig [Hrif Hcv].
  split; [exact Hrig |].
  intros eps Heps. destruct (Hcv eps Heps) as [B0 [HB0 H]].
  exists B0. split; [exact HB0 |].
  intros B pr HB. destruct (Hrif B ltac:(lra)) as [prf].
  rewrite <- (RiemannInt_P18 prf pr ltac:(lra) (fun x Hx => Hext x ltac:(lra))).
  apply H; exact HB.
Qed.

Lemma improper_int_0_1_ext : forall f g L,
  (forall t, 0 < t <= 1 -> f t = g t) ->
  (forall a, 0 < a <= 1 -> inhabited (Riemann_integrable g a 1)) ->
  improper_int_0_1 f L ->
  improper_int_0_1 g L.
Proof.
  intros f g L Hext Hrig [Hrif Hcv].
  split; [exact Hrig |].
  intros eps Heps. destruct (Hcv eps Heps) as [a0 [Ha0 H]].
  exists a0. split; [exact Ha0 |].
  intros a pr Ha. destruct (Hrif a ltac:(lra)) as [prf].
  rewrite <- (RiemannInt_P18 prf pr ltac:(lra) (fun x Hx => Hext x ltac:(lra))).
  apply H; exact Ha.
Qed.

Lemma improper_int_pos_ext : forall f g L,
  (forall t, 0 < t -> f t = g t) ->
  (forall a, 0 < a <= 1 -> inhabited (Riemann_integrable g a 1)) ->
  (forall B, 1 <= B -> inhabited (Riemann_integrable g 1 B)) ->
  improper_int_pos f L ->
  improper_int_pos g L.
Proof.
  intros f g L Hext Hri0 Hri1 [L0 [L1 [H0 [H1 ->]]]].
  exists L0, L1. split; [| split; [| reflexivity]].
  - apply (improper_int_0_1_ext f g L0 (fun t Ht => Hext t (proj1 Ht)) Hri0 H0).
  - apply (improper_int_1_inf_ext f g L1 (fun t Ht => Hext t ltac:(lra)) Hri1 H1).
Qed.

(* Use RiemannInt_P10 directly: `fun t => f t + 1 * g t`, via an equality-of-functions helper. *)
Lemma Riemann_integrable_ext_fun : forall (f g : R -> R) a b,
  (forall x, f x = g x) ->
  Riemann_integrable f a b -> Riemann_integrable g a b.
Proof.
  intros f g a b Hfg pr.
  intros eps. destruct (pr eps) as [phi [psi [H1 H2]]].
  exists phi, psi. split; [intros t Ht; rewrite <- Hfg; apply H1; exact Ht | exact H2].
Qed.

Lemma improper_int_1_inf_add : forall f g Lf Lg,
  improper_int_1_inf f Lf -> improper_int_1_inf g Lg ->
  improper_int_1_inf (fun t => f t + g t) (Lf + Lg).
Proof.
  intros f g Lf Lg [Hrif Hcvf] [Hrig Hcvg].
  assert (Hri : forall B, 1 <= B -> inhabited (Riemann_integrable (fun t => f t + g t) 1 B)).
  { intros B HB. destruct (Hrif B HB) as [prf]; destruct (Hrig B HB) as [prg]. constructor.
    apply (Riemann_integrable_ext_fun (fun t => f t + 1 * g t) (fun t => f t + g t) 1 B);
      [intros t; ring | apply RiemannInt_P10; [exact prf | exact prg]]. }
  split; [exact Hri |].
  intros eps Heps.
  destruct (Hcvf (eps / 2) ltac:(lra)) as [B1 [HB1 Hf]].
  destruct (Hcvg (eps / 2) ltac:(lra)) as [B2 [HB2 Hg]].
  exists (Rmax B1 B2). split; [pose proof (Rmax_l B1 B2); lra |].
  intros B pr HB.
  assert (HB1' : B1 <= B) by (pose proof (Rmax_l B1 B2); lra).
  assert (HB2' : B2 <= B) by (pose proof (Rmax_r B1 B2); lra).
  assert (HB' : 1 <= B) by lra.
  destruct (Hrif B HB') as [prf]; destruct (Hrig B HB') as [prg].
  assert (Hlin_pr : Riemann_integrable (fun t => f t + 1 * g t) 1 B)
    by (apply RiemannInt_P10; [exact prf | exact prg]).
  assert (Heq_pr : RiemannInt pr = RiemannInt Hlin_pr)
    by (apply RiemannInt_P18; [exact HB' | intros x _; ring]).
  rewrite Heq_pr.
  rewrite (RiemannInt_P13 prf prg Hlin_pr).
  replace (RiemannInt prf + 1 * RiemannInt prg - (Lf + Lg))
    with ((RiemannInt prf - Lf) + (RiemannInt prg - Lg)) by ring.
  apply Rle_lt_trans with (Rabs (RiemannInt prf - Lf) + Rabs (RiemannInt prg - Lg));
    [apply Rabs_triang |].
  pose proof (Hf B prf HB1'). pose proof (Hg B prg HB2'). lra.
Qed.

Lemma improper_int_1_inf_scale : forall c f L,
  improper_int_1_inf f L ->
  improper_int_1_inf (fun t => c * f t) (c * L).
Proof.
  intros c f L [Hrif Hcvf].
  assert (Hri : forall B, 1 <= B -> inhabited (Riemann_integrable (fun t => c * f t) 1 B)).
  { intros B HB. destruct (Hrif B HB) as [prf]. constructor.
    apply (Riemann_integrable_ext_fun (fun t => fct_cte 0 t + c * f t) (fun t => c * f t) 1 B);
      [intros t; unfold fct_cte; ring | apply RiemannInt_P10; [apply RiemannInt_P14 | exact prf]]. }
  split; [exact Hri |].
  intros eps Heps.
  destruct (Hcvf (eps / (Rabs c + 1)) ltac:(apply Rdiv_lt_0_compat; [exact Heps | pose proof (Rabs_pos c); lra]))
    as [B0 [HB0 Hf]].
  exists B0. split; [exact HB0 |].
  intros B pr HB.
  assert (HB' : 1 <= B) by lra.
  destruct (Hrif B HB') as [prf].
  assert (Hpr0 : Riemann_integrable (fct_cte 0) 1 B) by apply RiemannInt_P14.
  assert (Hlin : Riemann_integrable (fun t => fct_cte 0 t + c * f t) 1 B)
    by (apply RiemannInt_P10; [exact Hpr0 | exact prf]).
  assert (Heq_pr : RiemannInt pr = RiemannInt Hlin)
    by (apply RiemannInt_P18; [exact HB' | intros x _; unfold fct_cte; ring]).
  rewrite Heq_pr.
  rewrite (RiemannInt_P13 Hpr0 prf Hlin), RiemannInt_P15.
  replace (0 * (B - 1) + c * RiemannInt prf - c * L)
    with (c * (RiemannInt prf - L)) by ring.
  rewrite Rabs_mult.
  pose proof (Hf B prf HB) as Hfb.
  pose proof (Rabs_pos c).
  assert (He2 : 0 < eps / (Rabs c + 1)) by (apply Rdiv_lt_0_compat; lra).
  assert (Hle : Rabs c * Rabs (RiemannInt prf - L) <= Rabs c * (eps / (Rabs c + 1))) by nra.
  assert (Hlt : Rabs c * (eps / (Rabs c + 1)) < eps).
  { unfold Rdiv.
    assert (Hinv : 0 < / (Rabs c + 1)) by (apply Rinv_0_lt_compat; lra).
    replace (Rabs c * (eps * / (Rabs c + 1))) with (eps * (Rabs c * / (Rabs c + 1))) by ring.
    assert (Hf1 : Rabs c * / (Rabs c + 1) < 1).
    { apply Rmult_lt_reg_r with (Rabs c + 1); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra. lra. }
    nra. }
  lra.
Qed.

Lemma improper_int_0_1_add : forall f g Lf Lg,
  improper_int_0_1 f Lf -> improper_int_0_1 g Lg ->
  improper_int_0_1 (fun t => f t + g t) (Lf + Lg).
Proof.
  intros f g Lf Lg [Hrif Hcvf] [Hrig Hcvg].
  assert (Hri : forall a, 0 < a <= 1 -> inhabited (Riemann_integrable (fun t => f t + g t) a 1)).
  { intros a Ha. destruct (Hrif a Ha) as [prf]; destruct (Hrig a Ha) as [prg]. constructor.
    apply (Riemann_integrable_ext_fun (fun t => f t + 1 * g t) (fun t => f t + g t) a 1);
      [intros t; ring | apply RiemannInt_P10; [exact prf | exact prg]]. }
  split; [exact Hri |].
  intros eps Heps.
  destruct (Hcvf (eps / 2) ltac:(lra)) as [a1 [Ha1 Hf]].
  destruct (Hcvg (eps / 2) ltac:(lra)) as [a2 [Ha2 Hg]].
  exists (Rmin a1 a2).
  split; [split; [apply Rmin_glb_lt; lra | pose proof (Rmin_l a1 a2); lra] |].
  intros a pr Ha.
  assert (Ha1' : 0 < a <= a1) by (pose proof (Rmin_l a1 a2); lra).
  assert (Ha2' : 0 < a <= a2) by (pose proof (Rmin_r a1 a2); lra).
  assert (Ha' : 0 < a <= 1) by lra.
  destruct (Hrif a Ha') as [prf]; destruct (Hrig a Ha') as [prg].
  assert (Hlin_pr : Riemann_integrable (fun t => f t + 1 * g t) a 1)
    by (apply RiemannInt_P10; [exact prf | exact prg]).
  assert (Heq_pr : RiemannInt pr = RiemannInt Hlin_pr)
    by (apply RiemannInt_P18; [exact (proj2 Ha') | intros x _; ring]).
  rewrite Heq_pr.
  rewrite (RiemannInt_P13 prf prg Hlin_pr).
  replace (RiemannInt prf + 1 * RiemannInt prg - (Lf + Lg))
    with ((RiemannInt prf - Lf) + (RiemannInt prg - Lg)) by ring.
  apply Rle_lt_trans with (Rabs (RiemannInt prf - Lf) + Rabs (RiemannInt prg - Lg));
    [apply Rabs_triang |].
  pose proof (Hf a prf Ha1'). pose proof (Hg a prg Ha2'). lra.
Qed.

Lemma improper_int_0_1_scale : forall c f L,
  improper_int_0_1 f L ->
  improper_int_0_1 (fun t => c * f t) (c * L).
Proof.
  intros c f L [Hrif Hcvf].
  assert (Hri : forall a, 0 < a <= 1 -> inhabited (Riemann_integrable (fun t => c * f t) a 1)).
  { intros a Ha. destruct (Hrif a Ha) as [prf]. constructor.
    apply (Riemann_integrable_ext_fun (fun t => fct_cte 0 t + c * f t) (fun t => c * f t) a 1);
      [intros t; unfold fct_cte; ring | apply RiemannInt_P10; [apply RiemannInt_P14 | exact prf]]. }
  split; [exact Hri |].
  intros eps Heps.
  destruct (Hcvf (eps / (Rabs c + 1)) ltac:(apply Rdiv_lt_0_compat; [exact Heps | pose proof (Rabs_pos c); lra]))
    as [a0 [Ha0 Hf]].
  exists a0. split; [exact Ha0 |].
  intros a pr Ha.
  assert (Ha' : 0 < a <= 1) by lra.
  destruct (Hrif a Ha') as [prf].
  assert (Hpr0 : Riemann_integrable (fct_cte 0) a 1) by apply RiemannInt_P14.
  assert (Hlin : Riemann_integrable (fun t => fct_cte 0 t + c * f t) a 1)
    by (apply RiemannInt_P10; [exact Hpr0 | exact prf]).
  assert (Heq_pr : RiemannInt pr = RiemannInt Hlin)
    by (apply RiemannInt_P18; [exact (proj2 Ha') | intros x _; unfold fct_cte; ring]).
  rewrite Heq_pr.
  rewrite (RiemannInt_P13 Hpr0 prf Hlin), RiemannInt_P15.
  replace (0 * (1 - a) + c * RiemannInt prf - c * L)
    with (c * (RiemannInt prf - L)) by ring.
  rewrite Rabs_mult.
  pose proof (Hf a prf Ha) as Hfb.
  pose proof (Rabs_pos c).
  assert (He2 : 0 < eps / (Rabs c + 1)) by (apply Rdiv_lt_0_compat; lra).
  assert (Hle : Rabs c * Rabs (RiemannInt prf - L) <= Rabs c * (eps / (Rabs c + 1))) by nra.
  assert (Hlt : Rabs c * (eps / (Rabs c + 1)) < eps).
  { unfold Rdiv.
    assert (Hinv : 0 < / (Rabs c + 1)) by (apply Rinv_0_lt_compat; lra).
    replace (Rabs c * (eps * / (Rabs c + 1))) with (eps * (Rabs c * / (Rabs c + 1))) by ring.
    assert (Hf1 : Rabs c * / (Rabs c + 1) < 1).
    { apply Rmult_lt_reg_r with (Rabs c + 1); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra. lra. }
    nra. }
  lra.
Qed.

Lemma improper_int_pos_add : forall f g Lf Lg,
  improper_int_pos f Lf -> improper_int_pos g Lg ->
  improper_int_pos (fun t => f t + g t) (Lf + Lg).
Proof.
  intros f g Lf Lg [a0 [a1 [Ha0 [Ha1 ->]]]] [b0 [b1 [Hb0 [Hb1 ->]]]].
  exists (a0 + b0), (a1 + b1). split; [| split; [| ring]].
  - apply improper_int_0_1_add; assumption.
  - apply improper_int_1_inf_add; assumption.
Qed.

Lemma improper_int_pos_scale : forall c f L,
  improper_int_pos f L ->
  improper_int_pos (fun t => c * f t) (c * L).
Proof.
  intros c f L [a0 [a1 [Ha0 [Ha1 ->]]]].
  exists (c * a0), (c * a1). split; [| split; [| ring]].
  - apply improper_int_0_1_scale; assumption.
  - apply improper_int_1_inf_scale; assumption.
Qed.

Lemma improper_int_1_inf_bound : forall f g L G,
  (forall t, 1 <= t -> Rabs (f t) <= g t) ->
  improper_int_1_inf f L -> improper_int_1_inf g G ->
  Rabs L <= G.
Proof.
  intros f g L G Hdom [Hrif Hcvf] [Hrig Hcvg].
  destruct (Rle_lt_dec (Rabs L) G) as [Hle | Hgt]; [exact Hle | exfalso].
  set (eps := (Rabs L - G) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (Hcvf eps Heps) as [B1 [HB1 Hf]].
  destruct (Hcvg eps Heps) as [B2 [HB2 Hg]].
  set (B := Rmax B1 B2).
  assert (HB : 1 <= B) by (unfold B; pose proof (Rmax_l B1 B2); lra).
  destruct (Hrif B HB) as [prf]; destruct (Hrig B HB) as [prg].
  pose proof (Hf B prf (Rmax_l B1 B2)) as Hfb.
  pose proof (Hg B prg (Rmax_r B1 B2)) as Hgb.
  assert (Habs_ri : Riemann_integrable (fun t => Rabs (f t)) 1 B)
    by (apply RiemannInt_P16; exact prf).
  pose proof (RiemannInt_P17 prf Habs_ri HB) as Hp17.
  pose proof (RiemannInt_P19 Habs_ri prg HB (fun x Hx => Hdom x ltac:(lra))) as Hp19.
  pose proof (Rabs_triang_inv L (RiemannInt prf)) as Hinv.
  rewrite Rabs_minus_sym in Hinv.
  assert (Hg_up : RiemannInt prg < G + eps)
    by (destruct (Rabs_def2 _ _ Hgb); lra).
  unfold eps in *; lra.
Qed.

Lemma improper_int_0_1_bound : forall f g L G,
  (forall t, 0 < t <= 1 -> Rabs (f t) <= g t) ->
  improper_int_0_1 f L -> improper_int_0_1 g G ->
  Rabs L <= G.
Proof.
  intros f g L G Hdom [Hrif Hcvf] [Hrig Hcvg].
  destruct (Rle_lt_dec (Rabs L) G) as [Hle | Hgt]; [exact Hle | exfalso].
  set (eps := (Rabs L - G) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (Hcvf eps Heps) as [a1 [Ha1 Hf]].
  destruct (Hcvg eps Heps) as [a2 [Ha2 Hg]].
  set (a := Rmin a1 a2).
  assert (Ha : 0 < a <= 1) by (unfold a; split; [apply Rmin_glb_lt; lra | pose proof (Rmin_l a1 a2); lra]).
  destruct (Hrif a Ha) as [prf]; destruct (Hrig a Ha) as [prg].
  pose proof (Hf a prf (conj (proj1 Ha) (Rmin_l a1 a2))) as Hfb.
  pose proof (Hg a prg (conj (proj1 Ha) (Rmin_r a1 a2))) as Hgb.
  assert (Habs_ri : Riemann_integrable (fun t => Rabs (f t)) a 1)
    by (apply RiemannInt_P16; exact prf).
  pose proof (RiemannInt_P17 prf Habs_ri (proj2 Ha)) as Hp17.
  pose proof (RiemannInt_P19 Habs_ri prg (proj2 Ha) (fun x Hx => Hdom x ltac:(lra))) as Hp19.
  pose proof (Rabs_triang_inv L (RiemannInt prf)) as Hinv.
  rewrite Rabs_minus_sym in Hinv.
  assert (Hg_up : RiemannInt prg < G + eps)
    by (destruct (Rabs_def2 _ _ Hgb); lra).
  unfold eps in *; lra.
Qed.

Theorem improper_int_pos_bound : forall f g L G,
  (forall t, 0 < t -> Rabs (f t) <= g t) ->
  improper_int_pos f L -> improper_int_pos g G ->
  Rabs L <= G.
Proof.
  intros f g L G Hdom [a0 [a1 [Ha0 [Ha1 ->]]]] [b0 [b1 [Hb0 [Hb1 ->]]]].
  pose proof (improper_int_0_1_bound f g a0 b0 (fun t Ht => Hdom t (proj1 Ht)) Ha0 Hb0).
  pose proof (improper_int_1_inf_bound f g a1 b1 (fun t Ht => Hdom t ltac:(lra)) Ha1 Hb1).
  pose proof (Rabs_triang a0 a1). lra.
Qed.

(** ========================================================================= *)
(** 4. RADIAL-MIRROR INVERSION & HAAR SCALING FOR IMPROPER INTEGRALS          *)
(** ========================================================================= *)

Theorem improper_int_0_1_inv_haar : forall f L,
  (forall t, 0 < t -> continuity_pt f t) ->
  (improper_int_0_1 (fun t => f t / t) L <->
   improper_int_1_inf (fun u => f (/ u) / u) L).
Proof.
  intros f L Hf.
  assert (Hri0 : forall a, 0 < a <= 1 -> Riemann_integrable (fun t => f t / t) a 1).
  { intros a Ha. apply continuity_implies_RiemannInt; [lra |].
    intros t Ht. unfold Rdiv; apply continuity_pt_mult; [apply Hf; lra | apply continuity_pt_inv_pos; lra]. }
  assert (Hri1 : forall B, 1 <= B -> Riemann_integrable (fun u => f (/ u) / u) 1 B).
  { intros B HB. apply continuity_implies_RiemannInt; [exact HB |].
    intros u Hu. unfold Rdiv; apply continuity_pt_mult.
    - apply (continuity_pt_comp Rinv f u); [apply continuity_pt_inv_pos; lra | apply Hf; apply Rinv_0_lt_compat; lra].
    - apply continuity_pt_inv_pos; lra. }
  split; intros [_ Hcv]; split;
    [intros B HB; constructor; apply Hri1; exact HB | | intros a Ha; constructor; apply Hri0; exact Ha |].
  - intros eps Heps. destruct (Hcv eps Heps) as [a0 [Ha0 H]].
    exists (/ a0). split.
    + rewrite <- Rinv_1.
      destruct (proj2 Ha0) as [Hlt | ->]; [left; apply Rinv_lt_contravar; lra | right; reflexivity].
    + intros B pr HB.
      assert (HBpos : 0 < B) by (pose proof (Rinv_0_lt_compat a0 (proj1 Ha0)); lra).
      assert (Hib : 0 < / B <= a0).
      { split; [apply Rinv_0_lt_compat; exact HBpos |].
        rewrite <- (Rinv_inv a0).
        destruct HB as [Hlt | <-]; [left; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; exact (proj1 Ha0) | exact HBpos] | exact Hlt] | right; reflexivity]. }
      assert (pr' : Riemann_integrable (fun u => f (/ u) / u) (/ 1) (/ (/ B))).
      { rewrite Rinv_1, Rinv_inv. exact pr. }
      assert (Heq_pr : RiemannInt pr = RiemannInt pr').
      { generalize pr'. rewrite Rinv_1, Rinv_inv. intros p. apply RiemannInt_P5. }
      rewrite Heq_pr.
      rewrite (RiemannInt_inv_haar f (/ B) 1 pr' (Hri0 (/ B) ltac:(lra)) (proj1 Hib) ltac:(lra) (fun t Ht => Hf t ltac:(lra))).
      apply H; exact Hib.
  - intros eps Heps. destruct (Hcv eps Heps) as [B0 [HB0 H]].
    exists (/ B0). split.
    + split; [apply Rinv_0_lt_compat; lra |].
      rewrite <- Rinv_1.
      destruct HB0 as [Hlt | <-]; [left; apply Rinv_lt_contravar; lra | right; reflexivity].
    + intros a pr Ha.
      assert (Hia : B0 <= / a).
      { rewrite <- (Rinv_inv B0).
        destruct (proj2 Ha) as [Hlt | ->]; [left; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [exact (proj1 Ha) | apply Rinv_0_lt_compat; lra] | exact Hlt] | right; reflexivity]. }
      assert (pr' : Riemann_integrable (fun u => f (/ u) / u) (/ 1) (/ a)).
      { rewrite Rinv_1. apply Hri1; lra. }
      assert (Ha1 : a <= 1).
      { apply Rle_trans with (/ B0); [exact (proj2 Ha) |].
        rewrite <- Rinv_1. destruct HB0 as [Hlt | <-]; [left; apply Rinv_lt_contravar; lra | right; reflexivity]. }
      rewrite <- (RiemannInt_inv_haar f a 1 pr' pr (proj1 Ha) Ha1 (fun t Ht => Hf t ltac:(lra))).
      assert (Heq_pr : RiemannInt pr' = RiemannInt (Hri1 (/ a) ltac:(lra))).
      { generalize pr'. rewrite Rinv_1. intros p. apply RiemannInt_P5. }
      rewrite Heq_pr. apply H; exact Hia.
Qed.

(** Haar scaling on `(0, infty)`: `int_0^infty f(c*t)/t dt = int_0^infty f(u)/u du` (`c > 0`). *)
Theorem improper_int_pos_scale_haar : forall f c L,
  0 < c ->
  (forall t, 0 < t -> continuity_pt f t) ->
  improper_int_pos (fun u => f u / u) L ->
  improper_int_pos (fun t => f (c * t) / t) L.
Proof.
  intros f c L Hc Hf [L0 [L1 [[Hri0 Hcv0] [[Hri1 Hcv1] ->]]]].
  assert (Hcont_fc : forall t, 0 < t -> continuity_pt (fun y => f (c * y) / y) t).
  { intros t Ht. unfold Rdiv. apply continuity_pt_mult.
    - apply (continuity_pt_comp (fun y => c * y) f t).
      + apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id.
      + apply Hf; nra.
    - apply continuity_pt_inv_pos; exact Ht. }
  assert (Hri_fc0 : forall a, 0 < a <= 1 -> Riemann_integrable (fun t => f (c * t) / t) a 1)
    by (intros a Ha; apply continuity_implies_RiemannInt; [lra | intros t Ht; apply Hcont_fc; lra]).
  assert (Hri_fc1 : forall B, 1 <= B -> Riemann_integrable (fun t => f (c * t) / t) 1 B)
    by (intros B HB; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; apply Hcont_fc; lra]).
  assert (Hcont_fu : forall u, 0 < u -> continuity_pt (fun y => f y / y) u)
    by (intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply Hf; exact Hu | apply continuity_pt_inv_pos; exact Hu]).
  destruct (Rle_lt_dec c 1) as [Hc1 | Hc1].
  - (* Case c <= 1: split [c*a, c] + [c, 1] = [c*a, 1], and [c, c*B] = [c, 1] + [1, c*B] *)
    assert (Hprc : Riemann_integrable (fun u => f u / u) c 1)
      by (apply continuity_implies_RiemannInt; [exact Hc1 | intros u Hu; apply Hcont_fu; lra]).
    set (I := RiemannInt Hprc).
    exists (L0 - I), (L1 + I). split; [| split; [| ring]].
    + split; [intros a Ha; constructor; apply Hri_fc0; exact Ha |].
      intros eps Heps. destruct (Hcv0 eps Heps) as [a0 [Ha0 H]].
      exists (Rmin 1 (a0 / c)).
      split; [split; [apply Rmin_glb_lt; [lra | apply Rdiv_lt_0_compat; lra] | apply Rmin_l] |].
      intros a pr Ha.
      assert (Ha1 : a <= 1) by (pose proof (Rmin_l 1 (a0 / c)); lra).
      assert (Hca : 0 < c * a <= a0).
      { split; [nra |].
        assert (Ha_bd : a <= a0 / c) by (pose proof (Rmin_r 1 (a0 / c)); lra).
        apply Rle_trans with (c * (a0 / c)); [nra | replace (c * (a0 / c)) with a0 by (field; lra); lra]. }
      assert (Hpr_ca_c : Riemann_integrable (fun u => f u / u) (c * a) (c * 1))
        by (apply continuity_implies_RiemannInt; [nra | intros u Hu; apply Hcont_fu; nra]).
      rewrite (RiemannInt_scale_haar f c a 1 pr Hpr_ca_c Hc (proj1 Ha) Ha1 (fun u Hu => Hf u ltac:(nra))).
      assert (Hpr_ca_c' : Riemann_integrable (fun u => f u / u) (c * a) c)
        by (rewrite Rmult_1_r in Hpr_ca_c; exact Hpr_ca_c).
      assert (Heq_c : RiemannInt Hpr_ca_c = RiemannInt Hpr_ca_c').
      { generalize Hpr_ca_c. rewrite Rmult_1_r. intros p. apply RiemannInt_P5. }
      rewrite Heq_c.
      destruct (Hri0 (c * a) ltac:(lra)) as [pr_ca].
      pose proof (RiemannInt_P26 Hpr_ca_c' Hprc pr_ca) as Hch.
      replace (RiemannInt Hpr_ca_c' - (L0 - I)) with (RiemannInt pr_ca - L0) by (unfold I; lra).
      apply H; exact Hca.
    + split; [intros B HB; constructor; apply Hri_fc1; exact HB |].
      intros eps Heps. destruct (Hcv1 eps Heps) as [B0 [HB0 H]].
      exists (Rmax 1 (B0 / c)). split; [apply Rmax_l |].
      intros B pr HB.
      assert (HB1 : 1 <= B) by (pose proof (Rmax_l 1 (B0 / c)); lra).
      assert (HcB : B0 <= c * B).
      { assert (HB_bd : B0 / c <= B) by (pose proof (Rmax_r 1 (B0 / c)); lra).
        apply Rle_trans with (c * (B0 / c)); [replace (c * (B0 / c)) with B0 by (field; lra); lra | nra]. }
      assert (Hpr_c_cB : Riemann_integrable (fun u => f u / u) (c * 1) (c * B))
        by (apply continuity_implies_RiemannInt; [nra | intros u Hu; apply Hcont_fu; nra]).
      rewrite (RiemannInt_scale_haar f c 1 B pr Hpr_c_cB Hc ltac:(lra) HB1 (fun u Hu => Hf u ltac:(nra))).
      assert (Hpr_c_cB' : Riemann_integrable (fun u => f u / u) c (c * B))
        by (rewrite Rmult_1_r in Hpr_c_cB; exact Hpr_c_cB).
      assert (Heq_c : RiemannInt Hpr_c_cB = RiemannInt Hpr_c_cB').
      { generalize Hpr_c_cB. rewrite Rmult_1_r. intros p. apply RiemannInt_P5. }
      rewrite Heq_c.
      destruct (Hri1 (c * B) ltac:(lra)) as [pr_cB].
      pose proof (RiemannInt_P26 Hprc pr_cB Hpr_c_cB') as Hch.
      replace (RiemannInt Hpr_c_cB' - (L1 + I)) with (RiemannInt pr_cB - L1) by (unfold I; lra).
      apply H; exact HcB.
  - (* Case 1 < c: split [c*a, c] = [c*a, 1] + [1, c] (for small a), and [1, c] + [c, c*B] = [1, c*B] *)
    assert (Hprc : Riemann_integrable (fun u => f u / u) 1 c)
      by (apply continuity_implies_RiemannInt; [lra | intros u Hu; apply Hcont_fu; lra]).
    set (I := RiemannInt Hprc).
    exists (L0 + I), (L1 - I). split; [| split; [| ring]].
    + split; [intros a Ha; constructor; apply Hri_fc0; exact Ha |].
      intros eps Heps. destruct (Hcv0 eps Heps) as [a0 [Ha0 H]].
      exists (Rmin 1 (a0 / c)).
      split; [split; [apply Rmin_glb_lt; [lra | apply Rdiv_lt_0_compat; lra] | apply Rmin_l] |].
      intros a pr Ha.
      assert (Ha1 : a <= 1) by (pose proof (Rmin_l 1 (a0 / c)); lra).
      assert (Hca : 0 < c * a <= a0).
      { split; [nra |].
        assert (Ha_bd : a <= a0 / c) by (pose proof (Rmin_r 1 (a0 / c)); lra).
        apply Rle_trans with (c * (a0 / c)); [nra | replace (c * (a0 / c)) with a0 by (field; lra); lra]. }
      assert (Hpr_ca_c : Riemann_integrable (fun u => f u / u) (c * a) (c * 1))
        by (apply continuity_implies_RiemannInt; [nra | intros u Hu; apply Hcont_fu; nra]).
      rewrite (RiemannInt_scale_haar f c a 1 pr Hpr_ca_c Hc (proj1 Ha) Ha1 (fun u Hu => Hf u ltac:(nra))).
      assert (Hpr_ca_c' : Riemann_integrable (fun u => f u / u) (c * a) c)
        by (rewrite Rmult_1_r in Hpr_ca_c; exact Hpr_ca_c).
      assert (Heq_c : RiemannInt Hpr_ca_c = RiemannInt Hpr_ca_c').
      { generalize Hpr_ca_c. rewrite Rmult_1_r. intros p. apply RiemannInt_P5. }
      rewrite Heq_c.
      destruct (Hri0 (c * a) ltac:(lra)) as [pr_ca].
      pose proof (RiemannInt_P26 pr_ca Hprc Hpr_ca_c') as Hch.
      replace (RiemannInt Hpr_ca_c' - (L0 + I)) with (RiemannInt pr_ca - L0) by (unfold I; lra).
      apply H; exact Hca.
    + split; [intros B HB; constructor; apply Hri_fc1; exact HB |].
      intros eps Heps. destruct (Hcv1 eps Heps) as [B0 [HB0 H]].
      exists (Rmax 1 (B0 / c)). split; [apply Rmax_l |].
      intros B pr HB.
      assert (HB1 : 1 <= B) by (pose proof (Rmax_l 1 (B0 / c)); lra).
      assert (HcB : B0 <= c * B).
      { assert (HB_bd : B0 / c <= B) by (pose proof (Rmax_r 1 (B0 / c)); lra).
        apply Rle_trans with (c * (B0 / c)); [replace (c * (B0 / c)) with B0 by (field; lra); lra | nra]. }
      assert (Hpr_c_cB : Riemann_integrable (fun u => f u / u) (c * 1) (c * B))
        by (apply continuity_implies_RiemannInt; [nra | intros u Hu; apply Hcont_fu; nra]).
      rewrite (RiemannInt_scale_haar f c 1 B pr Hpr_c_cB Hc ltac:(lra) HB1 (fun u Hu => Hf u ltac:(nra))).
      assert (Hpr_c_cB' : Riemann_integrable (fun u => f u / u) c (c * B))
        by (rewrite Rmult_1_r in Hpr_c_cB; exact Hpr_c_cB).
      assert (Heq_c : RiemannInt Hpr_c_cB = RiemannInt Hpr_c_cB').
      { generalize Hpr_c_cB. rewrite Rmult_1_r. intros p. apply RiemannInt_P5. }
      rewrite Heq_c.
      destruct (Hri1 (c * B) ltac:(lra)) as [pr_cB].
      pose proof (RiemannInt_P26 Hprc Hpr_c_cB' pr_cB) as Hch.
      replace (RiemannInt Hpr_c_cB' - (L1 - I)) with (RiemannInt pr_cB - L1) by (unfold I; lra).
      apply H; exact HcB.
Qed.

(** ========================================================================= *)
(** 5. BENCHMARKS & CONSTRUCTIVE DOMINATION CONVERGENCE                       *)
(** ========================================================================= *)

Lemma improper_int_1_inf_exp_decay : forall c,
  0 < c ->
  improper_int_1_inf (fun t => exp (- c * t)) (exp (- c) / c).
Proof.
  intros c Hc.
  assert (Hri : forall B, 1 <= B -> Riemann_integrable (fun t => exp (- c * t)) 1 B).
  { intros B HB. apply continuity_implies_RiemannInt; [exact HB |].
    intros t _. apply (continuity_pt_comp (fun y => - c * y) exp t).
    - apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id.
    - apply derivable_continuous_pt; exists (exp (- c * t)); apply derivable_pt_lim_exp. }
  split; [intros B HB; constructor; apply Hri; exact HB |].
  intros eps Heps.
  set (B0 := Rmax 1 ((1 / (c * eps)) / c + 1)).
  exists B0. split; [unfold B0; apply Rmax_l |].
  intros B pr HB.
  rewrite (RiemannInt_exp_decay_eval c 1 B pr Hc ltac:(unfold B0 in HB; pose proof (Rmax_l 1 ((1 / (c * eps)) / c + 1)); lra)).
  replace ((exp (- c * 1) - exp (- c * B)) / c - exp (- c) / c)
    with (- (exp (- c * B) / c)) by (replace (- c * 1) with (- c) by ring; field; lra).
  rewrite Rabs_Ropp, Rabs_pos_eq by (left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Hc]).
  assert (HcB_pos : 0 < c * B) by (unfold B0 in HB; pose proof (Rmax_l 1 ((1 / (c * eps)) / c + 1)); nra).
  assert (Hexp_le : exp (- c * B) <= / (c * B)).
  { replace (- c * B) with (- (c * B)) by ring.
    rewrite exp_Ropp.
    apply Rinv_le_contravar; [exact HcB_pos |].
    pose proof (exp_ineq1 (c * B) ltac:(lra)). lra. }
  assert (Hgt : 1 / (c * eps) < c * B).
  { assert (HB_gt : (1 / (c * eps)) / c + 1 <= B)
      by (unfold B0 in HB; pose proof (Rmax_r 1 ((1 / (c * eps)) / c + 1)); lra).
    assert (H1 : 1 / (c * eps) + c <= c * B).
    { apply Rle_trans with (c * ((1 / (c * eps)) / c + 1));
        [replace (c * ((1 / (c * eps)) / c + 1)) with (1 / (c * eps) + c) by (field; split; lra); lra | nra]. }
    lra. }
  apply Rle_lt_trans with (/ (c * B) / c);
    [unfold Rdiv; pose proof (Rinv_0_lt_compat c Hc); nra |].
  apply Rmult_lt_reg_r with (c * (c * B)); [nra |].
  replace (/ (c * B) / c * (c * (c * B))) with 1 by (field; repeat split; nra).
  assert (Hce : 0 < c * eps) by nra.
  replace (eps * (c * (c * B))) with ((c * eps) * (c * B)) by ring.
  assert (H2 : (c * eps) * (1 / (c * eps)) < (c * eps) * (c * B)) by nra.
  replace ((c * eps) * (1 / (c * eps))) with 1 in H2 by (field; repeat split; lra).
  exact H2.
Qed.

Lemma improper_int_0_1_power : forall alpha,
  0 < alpha ->
  improper_int_0_1 (fun t => exp ((alpha - 1) * ln t)) (/ alpha).
Proof.
  intros alpha Ha.
  assert (Hri : forall a, 0 < a <= 1 -> Riemann_integrable (fun t => exp ((alpha - 1) * ln t)) a 1).
  { intros a Ha0. apply continuity_implies_RiemannInt; [lra |].
    intros t Ht. apply (continuity_pt_comp (fun y => (alpha - 1) * ln y) exp t).
    - apply continuity_pt_scal; apply continuity_pt_ln_pos; lra.
    - apply derivable_continuous_pt; exists (exp ((alpha - 1) * ln t)); apply derivable_pt_lim_exp. }
  split; [intros a Ha0; constructor; apply Hri; exact Ha0 |].
  intros eps Heps.
  set (a0 := Rmin 1 (exp (- (1 / (alpha * eps) + 1) / alpha))).
  assert (Ha0_pos : 0 < a0) by (unfold a0; apply Rmin_glb_lt; [lra | apply exp_pos]).
  exists a0. split; [split; [exact Ha0_pos | unfold a0; apply Rmin_l] |].
  intros a pr Haa.
  rewrite (RiemannInt_power_eval alpha a 1 pr ltac:(lra) (proj1 Haa) ltac:(unfold a0 in Haa; pose proof (Rmin_l 1 (exp (- (1 / (alpha * eps) + 1) / alpha))); lra)).
  rewrite ln_1, Rmult_0_r, exp_0.
  replace ((1 - exp (alpha * ln a)) / alpha - / alpha) with (- (exp (alpha * ln a) / alpha)) by (field; lra).
  rewrite Rabs_Ropp, Rabs_pos_eq by (left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Ha]).
  assert (Hln_le : alpha * ln a <= - (1 / (alpha * eps) + 1)).
  { assert (Ha_le : a <= exp (- (1 / (alpha * eps) + 1) / alpha))
      by (unfold a0 in Haa; pose proof (Rmin_r 1 (exp (- (1 / (alpha * eps) + 1) / alpha))); lra).
    assert (Hln : ln a <= - (1 / (alpha * eps) + 1) / alpha).
    { rewrite <- (ln_exp (- (1 / (alpha * eps) + 1) / alpha)).
      destruct Ha_le as [Hlt | ->]; [left; apply ln_increasing; [exact (proj1 Haa) | exact Hlt] | right; reflexivity]. }
    apply Rle_trans with (alpha * (- (1 / (alpha * eps) + 1) / alpha));
      [nra | replace (alpha * (- (1 / (alpha * eps) + 1) / alpha)) with (- (1 / (alpha * eps) + 1)) by (field; split; lra); lra]. }
  assert (Hpos_d : 0 < 1 / (alpha * eps) + 1) by (assert (Hae : 0 < alpha * eps) by nra; pose proof (Rdiv_lt_0_compat 1 (alpha * eps) ltac:(lra) Hae); lra).
  assert (Hexp_le : exp (alpha * ln a) <= / (1 / (alpha * eps) + 1)).
  { apply Rle_trans with (exp (- (1 / (alpha * eps) + 1))).
    - destruct Hln_le as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
    - rewrite exp_Ropp. apply Rinv_le_contravar; [exact Hpos_d |].
      pose proof (exp_ineq1 (1 / (alpha * eps) + 1) ltac:(lra)). lra. }
  apply Rle_lt_trans with (/ (1 / (alpha * eps) + 1) / alpha);
    [unfold Rdiv; pose proof (Rinv_0_lt_compat alpha Ha); nra |].
  apply Rmult_lt_reg_r with (alpha * (1 / (alpha * eps) + 1)); [nra |].
  replace (/ (1 / (alpha * eps) + 1) / alpha * (alpha * (1 / (alpha * eps) + 1))) with 1 by (field; repeat split; nra).
  assert (Hae : 0 < alpha * eps) by nra.
  replace (eps * (alpha * (1 / (alpha * eps) + 1))) with (1 + alpha * eps) by (field; repeat split; nra).
  lra.
Qed.

(** Constructive domination convergence on `[1, infty)` via `R_complete`. *)
Theorem improper_int_1_inf_of_dom_sig : forall f g G,
  (forall t, 1 <= t -> continuity_pt f t) ->
  (forall t, 1 <= t -> Rabs (f t) <= g t) ->
  improper_int_1_inf g G ->
  {L : R | improper_int_1_inf f L}.
Proof.
  intros f g G Hf Hdom [Hrig Hcvg].
  assert (Hrif : forall B, 1 <= B -> Riemann_integrable f 1 B)
    by (intros B HB; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; apply Hf; lra]).
  set (seq := fun n : nat => RiemannInt (Hrif (INR (S n)) ltac:(replace 1 with (INR 1) by reflexivity; apply le_INR; lia))).
  assert (Hcauchy : Cauchy_crit seq).
  { intros eps Heps.
    destruct (Hcvg (eps / 2) ltac:(lra)) as [B0 [HB0 Hg]].
    destruct (archimed B0) as [Harch _].
    exists (Z.to_nat (up B0)). intros n m Hn Hm.
    assert (Hmain : forall p q, (Z.to_nat (up B0) <= p)%nat -> (p <= q)%nat ->
      Rabs (seq q - seq p) < eps).
    { intros p q Hp Hpq.
      assert (HpB : B0 <= INR (S p)).
      { assert (Hu : (0 <= up B0)%Z) by (apply le_IZR; simpl; lra).
        assert (Hle : IZR (up B0) <= INR p).
        { rewrite <- (Z2Nat.id (up B0)) by exact Hu.
          rewrite <- INR_IZR_INZ. apply le_INR; exact Hp. }
        rewrite S_INR; lra. }
      assert (HpqR : INR (S p) <= INR (S q)) by (apply le_INR; lia).
      assert (Hri_pq : Riemann_integrable f (INR (S p)) (INR (S q)))
        by (apply continuity_implies_RiemannInt; [exact HpqR | intros t Ht; apply Hf; lra]).
      assert (Hch : RiemannInt (Hrif (INR (S p)) ltac:(lra)) + RiemannInt Hri_pq =
                    RiemannInt (Hrif (INR (S q)) ltac:(lra)))
        by (apply RiemannInt_P26).
      unfold seq.
      rewrite (RiemannInt_P5 _ (Hrif (INR (S q)) ltac:(lra))).
      rewrite (RiemannInt_P5 _ (Hrif (INR (S p)) ltac:(lra))).
      replace (RiemannInt (Hrif (INR (S q)) ltac:(lra)) - RiemannInt (Hrif (INR (S p)) ltac:(lra)))
        with (RiemannInt Hri_pq) by lra.
      assert (Habs_ri : Riemann_integrable (fun t => Rabs (f t)) (INR (S p)) (INR (S q)))
        by (apply RiemannInt_P16; exact Hri_pq).
      destruct (Hrig (INR (S p)) ltac:(lra)) as [pr_gp].
      destruct (Hrig (INR (S q)) ltac:(lra)) as [pr_gq].
      assert (Hg_pq : Riemann_integrable g (INR (S p)) (INR (S q)))
        by (apply RiemannInt_P23 with 1; [exact pr_gq | lra]).
      pose proof (RiemannInt_P17 Hri_pq Habs_ri HpqR) as Hp17.
      pose proof (RiemannInt_P19 Habs_ri Hg_pq HpqR (fun x Hx => Hdom x ltac:(lra))) as Hp19.
      pose proof (RiemannInt_P26 pr_gp Hg_pq pr_gq) as Hchg.
      pose proof (Hg (INR (S p)) pr_gp HpB) as Hgp.
      pose proof (Hg (INR (S q)) pr_gq ltac:(lra)) as Hgq.
      assert (Hdiff : Rabs (RiemannInt Hg_pq) < eps).
      { replace (RiemannInt Hg_pq) with ((RiemannInt pr_gq - G) +
                                         - (RiemannInt pr_gp - G)) by lra.
        apply Rle_lt_trans with (Rabs (RiemannInt pr_gq - G) +
                                 Rabs (- (RiemannInt pr_gp - G)));
          [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
      pose proof (Rle_abs (RiemannInt Hg_pq)). lra. }
    unfold R_dist.
    destruct (le_lt_dec m n); [apply Hmain; lia | rewrite Rabs_minus_sym; apply Hmain; lia]. }
  destruct (R_complete seq Hcauchy) as [L HL].
  exists L. split; [intros B HB; constructor; apply Hrif; exact HB |].
  intros eps Heps.
  destruct (HL (eps / 2) ltac:(lra)) as [N HN].
  destruct (Hcvg (eps / 4) ltac:(lra)) as [B0 [HB0 Hg]].
  exists (Rmax B0 (INR (S N))).
  split; [pose proof (Rmax_l B0 (INR (S N))); lra |].
  intros B pr HB.
  destruct (archimed B) as [Harch _].
  set (M := Nat.max N (Z.to_nat (up B))).
  assert (HBM : B <= INR (S M)).
  { assert (Hu : (0 <= up B)%Z) by (apply le_IZR; simpl; pose proof (Rmax_l B0 (INR (S N))); lra).
    assert (Hle : IZR (up B) <= INR M).
    { rewrite <- (Z2Nat.id (up B)) by exact Hu.
      rewrite <- INR_IZR_INZ. apply le_INR; unfold M; lia. }
    rewrite S_INR; lra. }
  assert (HB1 : 1 <= B) by (pose proof (Rmax_l B0 (INR (S N))); lra).
  assert (Hri_BM : Riemann_integrable f B (INR (S M)))
    by (apply continuity_implies_RiemannInt; [exact HBM | intros t Ht; apply Hf; lra]).
  set (prM := Hrif (INR (S M)) ltac:(lra)).
  pose proof (RiemannInt_P26 pr Hri_BM prM) as Hch.
  assert (Htail : Rabs (RiemannInt Hri_BM) < eps / 2).
  { assert (Habs_ri : Riemann_integrable (fun t => Rabs (f t)) B (INR (S M)))
      by (apply RiemannInt_P16; exact Hri_BM).
    destruct (Hrig B HB1) as [pr_gB].
    destruct (Hrig (INR (S M)) ltac:(lra)) as [pr_gM].
    assert (Hg_BM : Riemann_integrable g B (INR (S M)))
      by (apply RiemannInt_P23 with 1; [exact pr_gM | lra]).
    pose proof (RiemannInt_P17 Hri_BM Habs_ri HBM) as Hp17.
    pose proof (RiemannInt_P19 Habs_ri Hg_BM HBM (fun x Hx => Hdom x ltac:(lra))) as Hp19.
    pose proof (RiemannInt_P26 pr_gB Hg_BM pr_gM) as Hchg.
    pose proof (Hg B pr_gB ltac:(pose proof (Rmax_l B0 (INR (S N))); lra)) as HgB.
    pose proof (Hg (INR (S M)) pr_gM ltac:(pose proof (Rmax_l B0 (INR (S N))); lra)) as HgM.
    assert (Hdiff : Rabs (RiemannInt Hg_BM) < eps / 2).
    { replace (RiemannInt Hg_BM) with ((RiemannInt pr_gM - G) +
                                       - (RiemannInt pr_gB - G)) by lra.
      apply Rle_lt_trans with (Rabs (RiemannInt pr_gM - G) +
                               Rabs (- (RiemannInt pr_gB - G)));
        [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
    pose proof (Rle_abs (RiemannInt Hg_BM)). lra. }
  specialize (HN M ltac:(unfold M; lia)). unfold R_dist, seq in HN.
  rewrite (RiemannInt_P5 _ prM) in HN.
  replace (RiemannInt pr - L) with ((RiemannInt prM - L) + - RiemannInt Hri_BM) by lra.
  apply Rle_lt_trans with (Rabs (RiemannInt prM - L) + Rabs (- RiemannInt Hri_BM));
    [apply Rabs_triang | rewrite Rabs_Ropp; lra].
Qed.

(** Constructive domination convergence on `(0, 1]` via radial-mirror inversion to `[1, infty)`! *)
Theorem improper_int_0_1_of_dom_sig : forall f g G,
  (forall t, 0 < t -> continuity_pt f t) ->
  (forall t, 0 < t -> continuity_pt g t) ->
  (forall t, 0 < t <= 1 -> Rabs (f t) <= g t) ->
  improper_int_0_1 g G ->
  {L : R | improper_int_0_1 f L}.
Proof.
  intros f g G Hf Hg Hdom Hg0.
  set (f_hat := fun u => f (/ u) / (u * u)).
  set (g_hat := fun u => g (/ u) / (u * u)).
  assert (Hf_eq : forall t, 0 < t -> f t = (fun x => x * f x) t / t) by (intros t Ht; field; lra).
  assert (Hg_eq : forall t, 0 < t -> g t = (fun x => x * g x) t / t) by (intros t Ht; field; lra).
  assert (Hcont_xf : forall t, 0 < t -> continuity_pt (fun x => x * f x) t).
  { intros t Ht. apply continuity_pt_mult; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply Hf; exact Ht]. }
  assert (Hcont_xg : forall t, 0 < t -> continuity_pt (fun x => x * g x) t).
  { intros t Ht. apply continuity_pt_mult; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply Hg; exact Ht]. }
  assert (Hg0' : improper_int_0_1 (fun t => (fun x => x * g x) t / t) G).
  { apply (improper_int_0_1_ext g _ G (fun t Ht => Hg_eq t (proj1 Ht))); [| exact Hg0].
    intros a Ha. constructor. apply continuity_implies_RiemannInt; [lra |].
    intros t Ht. unfold Rdiv; apply continuity_pt_mult; [apply Hcont_xg; lra | apply continuity_pt_inv_pos; lra]. }
  pose proof (proj1 (improper_int_0_1_inv_haar (fun x => x * g x) G Hcont_xg) Hg0') as Hg1.
  assert (Hf_hat_cont : forall u, 1 <= u -> continuity_pt (fun y => (/ y * f (/ y)) / y) u).
  { intros u Hu. unfold Rdiv. apply continuity_pt_mult.
    - apply (continuity_pt_comp Rinv (fun x => x * f x) u);
        [apply continuity_pt_inv_pos; lra | apply Hcont_xf; apply Rinv_0_lt_compat; lra].
    - apply continuity_pt_inv_pos; lra. }
  assert (Hdom1 : forall u, 1 <= u -> Rabs ((/ u * f (/ u)) / u) <= (/ u * g (/ u)) / u).
  { intros u Hu.
    assert (Hiu : 0 < / u <= 1).
    { split; [apply Rinv_0_lt_compat; lra |].
      rewrite <- Rinv_1. destruct Hu as [Hlt | <-]; [left; apply Rinv_lt_contravar; lra | right; reflexivity]. }
    replace ((/ u * f (/ u)) / u) with ((/ (u * u)) * f (/ u)) by (field; lra).
    replace ((/ u * g (/ u)) / u) with ((/ (u * u)) * g (/ u)) by (field; lra).
    rewrite Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; nra).
    apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; nra | apply Hdom; exact Hiu]. }
  destruct (improper_int_1_inf_of_dom_sig (fun u => (/ u * f (/ u)) / u)
              (fun u => (/ u * g (/ u)) / u) G Hf_hat_cont Hdom1 Hg1) as [L HL1].
  exists L.
  pose proof (proj2 (improper_int_0_1_inv_haar (fun x => x * f x) L Hcont_xf) HL1) as HL0'.
  apply (improper_int_0_1_ext (fun t => (t * f t) / t) f L);
    [intros t Ht; field; lra | | exact HL0'].
  intros a Ha. constructor. apply continuity_implies_RiemannInt; [lra | intros t Ht; apply Hf; lra].
Qed.
