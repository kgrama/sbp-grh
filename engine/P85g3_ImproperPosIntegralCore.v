(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g3_ImproperPosIntegralCore.v — Finite-Interval Substitutions,
    Improper Integral Predicates on (0, infty), Linearity, and Comparison
    (P85 sum/ops series).

    Part 1 of [P85g3_ImproperPosIntegral]:
      1. Finite-interval Haar scaling (`RiemannInt_scale_haar`), radial-mirror
         inversion (`RiemannInt_inv_haar`), and elementary power/exponential
         benchmarks (`RiemannInt_power_eval`, `RiemannInt_exp_decay_eval`).
      2. Improper integral predicates `improper_int_0_1`, `improper_int_1_inf`,
         and `improper_int_pos` (split at `t = 1`).
      3. Uniqueness, extensionality, linearity, and comparison bounds.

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
