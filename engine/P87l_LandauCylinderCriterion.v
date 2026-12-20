(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87l_LandauCylinderCriterion.v — Cylinder-Native Landau Non-Negative Ray
    Dominance, Abscissa Convergence, and One-Sided Tail Criterion
    (P87 composed analysis series).

    Singular cylinder-native model of Item 2 (Landau / one-sided criterion):
      1. `landau_nonneg_real_dom`: for any non-negative sequence `a : nat -> R`,
         the zero-phase ray `theta = 0` dominates every phase `theta : R` at
         every partial sum:
           `c_abs (dirichlet_partial (fun n => (a n, 0)) (sg, theta) N) <=
            fst (dirichlet_partial (fun n => (a n, 0)) (sg, 0) N)`.
      2. `landau_nonneg_converges_of_real_bound`: if the zero-phase ray at `sg0`
         is bounded above by `M`, then `dirichlet_partial (fun n => (a n, 0)) (sg, theta)`
         converges for ALL `sg >= sg0` and ALL `theta : R`, with `c_abs L <= M`.
      3. `one_sided_tail_cyl_dom`: any one-sided bound `E v <= C * exp ((beta - 1) * v)`
         turns `F v := C * exp ((beta - 1) * v) - E v` into a non-negative radial
         shell whose zero-phase Laplace/Mellin ray dominates every phase `theta`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87h_EulerPhasePositivity.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. LANDAU ZERO-PHASE RAY DOMINANCE ON THE SBP CYLINDER                    *)
(** ========================================================================= *)

Lemma nonneg_term_abs_eq_real : forall (a : nat -> R) sg theta n,
  0 <= a n ->
  c_abs (c_mul (a n, 0) (nat_cpow_neg n (sg, theta))) =
    fst (c_mul (a n, 0) (nat_cpow_neg n (sg, 0))).
Proof.
  intros a sg theta n Ha.
  rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst snd].
  assert (Ha_abs : c_abs (a n, 0) = a n).
  { unfold c_abs, c_norm2; cbn [fst snd].
    rewrite Rmult_0_r, Rplus_0_r, sqrt_square by exact Ha; reflexivity. }
  rewrite Ha_abs.
  unfold c_mul, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
  destruct (ccx_0_1_eval (- sg * ln (INR n)) (- 0 * ln (INR n))) as [Hr Hi].
  rewrite Hr, Hi. replace (- 0 * ln (INR n)) with 0 by ring.
  rewrite cos_0, sin_0; ring.
Qed.

Theorem landau_nonneg_real_dom : forall (a : nat -> R) sg theta N,
  (forall n, (1 <= n)%nat -> 0 <= a n) ->
  c_abs (dirichlet_partial (fun n => (a n, 0)) (sg, theta) N) <=
    fst (dirichlet_partial (fun n => (a n, 0)) (sg, 0) N).
Proof.
  intros a sg theta N Ha.
  unfold dirichlet_partial, c_sum_from1.
  eapply Rle_trans; [apply c_sum_triangle |].
  induction N as [| k IH]; cbn [Rsum_nat c_sum].
  - unfold c_zero; cbn [fst]; lra.
  - unfold c_add; cbn [fst].
    rewrite (nonneg_term_abs_eq_real a sg theta (S k) (Ha (S k) ltac:(lia))).
    lra.
Qed.

(** ========================================================================= *)
(** 2. ABSCISSA CONVERGENCE FROM REAL-RAY BOUND (LANDAU HALF-PLANE)           *)
(** ========================================================================= *)

Lemma nonneg_Rsum_converges_of_bound : forall (f : nat -> R) M,
  (forall k, 0 <= f k) ->
  (forall N, Rsum_nat f N <= M) ->
  exists L : R, Un_cv (Rsum_nat f) L /\ L <= M.
Proof.
  intros f M Hf Hbd.
  assert (Hinc : Un_growing (Rsum_nat f)).
  { intros n; cbn [Rsum_nat]; pose proof (Hf n); lra. }
  assert (Hmaj : has_ub (Rsum_nat f)) by (exists M; intros y [n ->]; apply Hbd).
  destruct (Un_cv_crit (Rsum_nat f) Hinc Hmaj) as [L HL].
  exists L. split; [exact HL |].
  destruct (Rle_lt_dec L M) as [Hle | Hgt]; [exact Hle | exfalso].
  destruct (HL ((L - M) / 2) ltac:(lra)) as [N HN].
  specialize (HN N ltac:(lia)); pose proof (Hbd N).
  unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
Qed.

Lemma Rsum_converges_of_dom_bound : forall (f g : nat -> R) M,
  (forall k, Rabs (f k) <= g k) ->
  (forall N, Rsum_nat g N <= M) ->
  exists L : R, Un_cv (Rsum_nat f) L.
Proof.
  intros f g M Hfg Hbd.
  assert (Hg_nn : forall k, 0 <= g k) by (intros k; pose proof (Rabs_pos (f k)); pose proof (Hfg k); lra).
  destruct (nonneg_Rsum_converges_of_bound g M Hg_nn Hbd) as [Lg [HLg _]].
  assert (Hc : Cauchy_crit (Rsum_nat f)); [| destruct (R_complete _ Hc) as [L HL]; exists L; exact HL].
  intros eps Heps.
  destruct (HLg (eps / 2) ltac:(lra)) as [N HN].
  exists N. intros n m Hn Hm.
  assert (Hdiff : forall p q, (p <= q)%nat -> Rabs (Rsum_nat f q - Rsum_nat f p) <= Rsum_nat g q - Rsum_nat g p).
  { intros p q Hpq. induction q as [| k IH]; [assert (p = O) by lia; subst; cbn [Rsum_nat]; rewrite Rminus_diag, Rabs_R0; lra |].
    destruct (le_lt_dec p k) as [Hle | Hgt].
    - cbn [Rsum_nat].
      replace (Rsum_nat f k + f k - Rsum_nat f p) with ((Rsum_nat f k - Rsum_nat f p) + f k) by ring.
      eapply Rle_trans; [apply Rabs_triang |].
      specialize (IH Hle); specialize (Hfg k); lra.
    - assert (p = S k) by lia; subst; rewrite !Rminus_diag, Rabs_R0; lra. }
  pose proof (HN n Hn) as Hn'. pose proof (HN m Hm) as Hm'.
  unfold R_dist in *.
  destruct (Rabs_def2 _ _ Hn') as [Hn1 Hn2], (Rabs_def2 _ _ Hm') as [Hm1 Hm2].
  destruct (le_lt_dec m n) as [Hle | Hgt].
  - eapply Rle_lt_trans; [apply (Hdiff m n Hle) | lra].
  - rewrite Rabs_minus_sym. eapply Rle_lt_trans; [apply (Hdiff n m ltac:(lia)) | lra].
Qed.

(** Landau Half-Plane Convergence Theorem on the SBP Cylinder:
    if the non-negative zero-phase ray at `sg0` is bounded by `M`, then the
    Dirichlet series converges everywhere in the closed half-plane `sg >= sg0`
    for ALL phases `theta : R`, with `c_abs L <= M`. *)
Theorem landau_nonneg_converges_of_real_bound : forall (a : nat -> R) sg0 M sg theta,
  (forall n, (1 <= n)%nat -> 0 <= a n) ->
  (forall N, fst (dirichlet_partial (fun n => (a n, 0)) (sg0, 0) N) <= M) ->
  sg0 <= sg ->
  exists L : C,
    c_lim (dirichlet_partial (fun n => (a n, 0)) (sg, theta)) L /\
    c_abs L <= M.
Proof.
  intros a sg0 M sg theta Ha Hbd Hsg.
  set (g := fun k => fst (c_mul (a (S k), 0) (nat_cpow_neg (S k) (sg0, 0)))).
  assert (Hg_sum : forall N, Rsum_nat g N = fst (dirichlet_partial (fun n => (a n, 0)) (sg0, 0) N)).
  { induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
    unfold dirichlet_partial, c_sum_from1 in *; cbn [c_sum]; unfold c_add; cbn [fst].
    rewrite IH; reflexivity. }
  assert (Hg_bd : forall N, Rsum_nat g N <= M) by (intros N; rewrite Hg_sum; apply Hbd).
  assert (Hterm_le : forall k,
    c_abs (c_mul (a (S k), 0) (nat_cpow_neg (S k) (sg, theta))) <= g k).
  { intros k. rewrite (nonneg_term_abs_eq_real a sg theta (S k) (Ha (S k) ltac:(lia))).
    unfold g, c_mul, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
    destruct (ccx_0_1_eval (- sg * ln (INR (S k))) (- 0 * ln (INR (S k)))) as [Hr1 Hi1].
    destruct (ccx_0_1_eval (- sg0 * ln (INR (S k))) (- 0 * ln (INR (S k)))) as [Hr2 Hi2].
    rewrite Hr1, Hi1, Hr2, Hi2. replace (- 0 * ln (INR (S k))) with 0 by ring.
    rewrite cos_0, sin_0.
    assert (Hln : 0 <= ln (INR (S k))).
    { rewrite <- ln_1.
      assert (Hge1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      destruct Hge1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hexp : exp (- sg * ln (INR (S k))) <= exp (- sg0 * ln (INR (S k)))).
    { destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - sg * ln (INR (S k)) <= - sg0 * ln (INR (S k)))) as [Hl | Heq];
        [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
    pose proof (Ha (S k) ltac:(lia)); nra. }
  assert (Hre : exists Lr, Un_cv (Rsum_nat (fun k => fst (c_mul (a (S k), 0) (nat_cpow_neg (S k) (sg, theta))))) Lr).
  { apply (Rsum_converges_of_dom_bound _ g M); [| exact Hg_bd].
    intros k; eapply Rle_trans; [apply c_abs_components | apply Hterm_le]. }
  assert (Him : exists Li, Un_cv (Rsum_nat (fun k => snd (c_mul (a (S k), 0) (nat_cpow_neg (S k) (sg, theta))))) Li).
  { apply (Rsum_converges_of_dom_bound _ g M); [| exact Hg_bd].
    intros k; eapply Rle_trans; [apply c_abs_components | apply Hterm_le]. }
  destruct Hre as [Lr HLr], Him as [Li HLi].
  assert (HL : c_lim (dirichlet_partial (fun n => (a n, 0)) (sg, theta)) (Lr, Li)).
  { split; intros eps Heps.
    - destruct (HLr eps Heps) as [N HN]; exists N; intros n Hn.
      unfold dirichlet_partial, c_sum_from1; rewrite (proj1 (c_sum_components _ n)); apply HN; exact Hn.
    - destruct (HLi eps Heps) as [N HN]; exists N; intros n Hn.
      unfold dirichlet_partial, c_sum_from1; rewrite (proj2 (c_sum_components _ n)); apply HN; exact Hn. }
  exists (Lr, Li). split; [exact HL |].
  pose proof (c_lim_abs _ _ HL) as HLa.
  destruct (Rle_lt_dec (c_abs (Lr, Li)) M) as [Hle | Hgt]; [exact Hle | exfalso].
  destruct (HLa ((c_abs (Lr, Li) - M) / 2) ltac:(lra)) as [N HN].
  specialize (HN N ltac:(lia)).
  assert (HN_bd : c_abs (dirichlet_partial (fun n => (a n, 0)) (sg, theta) N) <= M).
  { unfold dirichlet_partial, c_sum_from1.
    eapply Rle_trans; [apply c_sum_triangle |].
    eapply Rle_trans; [| exact (Hg_bd N)].
    clear HL HLr HLi HLa HN.
    induction N as [| k IH]; cbn [Rsum_nat]; [lra | pose proof (Hterm_le k); lra]. }
  unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
Qed.

(** ========================================================================= *)
(** 3. ONE-SIDED TAIL CRITERION ON THE CONTINUOUS LAPLACE/MELLIN CYLINDER     *)
(** ========================================================================= *)

Theorem one_sided_tail_cyl_dom : forall (E : R -> R) C beta v0 v sg theta,
  (forall u, v0 <= u -> E u <= C * exp ((beta - 1) * u)) ->
  v0 <= v ->
  let F := fun u => C * exp ((beta - 1) * u) - E u in
  0 <= F v /\
  c_abs (c_scale (F v) (c_exp_cyl ((1 - sg) * v) (- theta * v))) =
    F v * exp ((1 - sg) * v).
Proof.
  intros E C beta v0 v sg theta Hone Hv F.
  assert (HF : 0 <= F v) by (unfold F; pose proof (Hone v Hv); lra).
  split; [exact HF |].
  replace (c_scale (F v) (c_exp_cyl ((1 - sg) * v) (- theta * v)))
    with (c_mul (F v, 0) (c_exp_cyl ((1 - sg) * v) (- theta * v)))
    by (destruct (c_exp_cyl _ _); unfold c_scale, c_mul; simpl; f_equal; ring).
  rewrite c_abs_mul, c_exp_cyl_abs.
  unfold c_abs, c_norm2; cbn [fst snd].
  rewrite Rmult_0_r, Rplus_0_r, sqrt_square by exact HF; reflexivity.
Qed.
