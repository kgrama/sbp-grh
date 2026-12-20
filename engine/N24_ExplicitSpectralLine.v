(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N24_ExplicitSpectralLine.v — Pure 1D Explicit-Formula / Spectral Dual Line.
 *
 *  Pairs the Von Mangoldt prime-power axis ([N15_VonMangoldtLine]) and the
 *  idele log-norm quotient line ([N23_IdeleNormLine]) with the 1D real
 *  spectral collapse line [sg = 1/2] ([N05_ContinuousLine.u_sign_mirror]):
 *    1. Spectral 2D-to-1D collapse coordinate [spec_coord], reflection
 *       [spec_mirror] across the real spectral line [spec_on_real_line]:
 *         - Exact involution [spec_mirror_invol].
 *         - Intertwining with the SBP sign mirror [spec_coord_u_not_sign].
 *         - Exact characterization of the 1D real spectral line
 *           [spec_on_real_line_iff] and symmetric collapse distance
 *           [spec_collapse_dist_sym].
 *    2. Symmetric prime-power explicit-formula sum [weil_prime_sum] and
 *       weight sum [weil_prime_weight_sum]:
 *         - Even reflection symmetry [weil_prime_sum_even_sym].
 *         - Non-negativity for non-negative test functions
 *           [weil_prime_sum_nonneg_of_pos].
 *         - Explicit L-infinity / weight-sum absolute bound
 *           [weil_prime_sum_abs_bound].
 *    3. Finite spectral quadratic functional [spec_quad_sum]:
 *         - Exact real-line spectral positivity [spec_quad_sum_nonneg]
 *           and vanishing characterization [spec_quad_sum_zero_iff].
 *    4. Idele-to-spectral even pairing [idele_spectral_even_eval]:
 *         - Invariance under idele inversion [idele_inv] and principal
 *           quotient equivalence [idele_quot_eq]
 *           ([idele_spectral_even_mirror_invar]).
 *         - Collapse of all principal rational ideles to [2 * f 0]
 *           ([idele_spectral_even_principal]).
 *
 *  Pure 1D N-series layer: ZERO P* imports, zero [vm_compute], zero [Admitted],
 *  zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
Import ListNotations.
From SBP Require Import N05_ContinuousLine N13_SignedCFLine
                        N15_VonMangoldtLine N23_IdeleNormLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SPECTRAL 2D-TO-1D COLLAPSE COORDINATE & REAL-LINE MIRROR               *)
(** ========================================================================= *)

Definition spec_coord (sg t : R) : R * R :=
  (t, sg - u_sign_mirror).

Definition spec_mirror (z : R * R) : R * R :=
  (fst z, - snd z).

Definition spec_on_real_line (z : R * R) : Prop :=
  snd z = 0.

Theorem spec_mirror_invol : forall z : R * R,
  spec_mirror (spec_mirror z) = z.
Proof.
  destruct z as [x y]. unfold spec_mirror; simpl.
  f_equal. ring.
Qed.

Theorem spec_coord_u_not_sign : forall sg t : R,
  spec_coord (u_not_sign sg) t = spec_mirror (spec_coord sg t).
Proof.
  intros sg t.
  unfold spec_coord, spec_mirror, u_not_sign, u_sign_mirror; simpl.
  f_equal. lra.
Qed.

Lemma spec_on_real_line_coord_iff : forall sg t : R,
  spec_on_real_line (spec_coord sg t) <-> sg = u_sign_mirror.
Proof.
  intros sg t.
  unfold spec_on_real_line, spec_coord, u_sign_mirror; simpl.
  lra.
Qed.

Lemma spec_mirror_fixed_iff : forall z : R * R,
  spec_mirror z = z <-> spec_on_real_line z.
Proof.
  destruct z as [x y].
  unfold spec_mirror, spec_on_real_line; simpl.
  split; intro H.
  - injection H as Hy. lra.
  - f_equal. lra.
Qed.

Theorem spec_on_real_line_iff : forall (sg t : R) (z : R * R),
  (spec_on_real_line (spec_coord sg t) <-> sg = u_sign_mirror) /\
  (spec_mirror z = z <-> spec_on_real_line z).
Proof.
  intros sg t z.
  split; [apply spec_on_real_line_coord_iff | apply spec_mirror_fixed_iff].
Qed.

Lemma spec_mirror_dist_eq : forall z : R * R,
  Rabs (snd (spec_mirror z)) = Rabs (snd z).
Proof.
  intro z. unfold spec_mirror; simpl. apply Rabs_Ropp.
Qed.

Lemma spec_coord_dist_unit_bound : forall sg t : R,
  in_unit_closed sg ->
  0 <= Rabs (snd (spec_coord sg t)) <= 1 / 2.
Proof.
  intros sg t [H0 H1].
  unfold spec_coord, u_sign_mirror; simpl.
  split; [apply Rabs_pos |].
  unfold Rabs. destruct (Rcase_abs (sg - 1 / 2)); lra.
Qed.

Theorem spec_collapse_dist_sym : forall (z : R * R) (sg t : R),
  Rabs (snd (spec_mirror z)) = Rabs (snd z) /\
  (in_unit_closed sg -> 0 <= Rabs (snd (spec_coord sg t)) <= 1 / 2).
Proof.
  intros z sg t.
  split; [apply spec_mirror_dist_eq | apply spec_coord_dist_unit_bound].
Qed.

(** ========================================================================= *)
(** 2. SYMMETRIC PRIME-POWER EXPLICIT-FORMULA SUM                             *)
(** ========================================================================= *)

Definition weil_prime_term (f : R -> R) (n : nat) : R :=
  (von_mangoldt n / sqrt (INR n)) * (f (ln (INR n)) + f (- ln (INR n))).

Definition weil_prime_sum (f : R -> R) (X : nat) : R :=
  Rsum_l (map (weil_prime_term f) (seq 1 X)).

Definition weil_prime_weight_sum (X : nat) : R :=
  Rsum_l (map (fun n => von_mangoldt n / sqrt (INR n)) (seq 1 X)).

Lemma Rsum_l_nonneg : forall l : list R,
  (forall x, In x l -> 0 <= x) ->
  0 <= Rsum_l l.
Proof.
  induction l as [| a rest IH]; intro H; simpl.
  - lra.
  - pose proof (H a (or_introl eq_refl)) as Ha.
    assert (Hrest : 0 <= Rsum_l rest).
    { apply IH. intros x Hx. apply H. right. exact Hx. }
    lra.
Qed.

Lemma Rabs_Rsum_l_le : forall l : list R,
  Rabs (Rsum_l l) <= Rsum_l (map Rabs l).
Proof.
  induction l as [| a rest IH]; simpl.
  - rewrite Rabs_R0. lra.
  - eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Lemma weil_prime_weight_nonneg : forall n : nat,
  0 <= von_mangoldt n / sqrt (INR n).
Proof.
  intro n. destruct n as [| n'].
  - rewrite von_mangoldt_0. unfold Rdiv. lra.
  - apply Rmult_le_pos; [apply von_mangoldt_nonneg |].
    left. apply Rinv_0_lt_compat. apply sqrt_lt_R0.
    apply lt_0_INR. lia.
Qed.

Theorem weil_prime_weight_sum_nonneg : forall X : nat,
  0 <= weil_prime_weight_sum X.
Proof.
  intro X. unfold weil_prime_weight_sum.
  apply Rsum_l_nonneg. intros x Hx.
  apply in_map_iff in Hx. destruct Hx as [n [<- _]].
  apply weil_prime_weight_nonneg.
Qed.

Theorem weil_prime_sum_even_sym : forall (f : R -> R) (X : nat),
  weil_prime_sum (fun x => f (- x)) X = weil_prime_sum f X.
Proof.
  intros f X. unfold weil_prime_sum.
  apply Rsum_l_map_ext. intros n _.
  unfold weil_prime_term. rewrite Ropp_involutive. ring.
Qed.

Theorem weil_prime_sum_nonneg_of_pos : forall (f : R -> R) (X : nat),
  (forall x, 0 <= f x) ->
  0 <= weil_prime_sum f X.
Proof.
  intros f X Hf. unfold weil_prime_sum.
  apply Rsum_l_nonneg. intros x Hx.
  apply in_map_iff in Hx. destruct Hx as [n [<- _]].
  unfold weil_prime_term.
  apply Rmult_le_pos; [apply weil_prime_weight_nonneg |].
  pose proof (Hf (ln (INR n))).
  pose proof (Hf (- ln (INR n))).
  lra.
Qed.

Theorem weil_prime_sum_abs_bound : forall (f : R -> R) (M : R) (X : nat),
  0 <= M ->
  (forall x, Rabs (f x) <= M) ->
  Rabs (weil_prime_sum f X) <= 2 * M * weil_prime_weight_sum X.
Proof.
  intros f M X HM Hf.
  unfold weil_prime_sum, weil_prime_weight_sum.
  eapply Rle_trans; [apply Rabs_Rsum_l_le |].
  rewrite map_map, <- Rsum_l_map_scale.
  apply Rsum_l_map_le. intros n _.
  unfold weil_prime_term.
  rewrite Rabs_mult, (Rabs_pos_eq (von_mangoldt n / sqrt (INR n)))
    by apply weil_prime_weight_nonneg.
  assert (Hsum : Rabs (f (ln (INR n)) + f (- ln (INR n))) <= 2 * M).
  { eapply Rle_trans; [apply Rabs_triang |].
    pose proof (Hf (ln (INR n))).
    pose proof (Hf (- ln (INR n))).
    lra. }
  pose proof (weil_prime_weight_nonneg n).
  nra.
Qed.

(** ========================================================================= *)
(** 3. FINITE SPECTRAL QUADRATIC FUNCTIONAL (REAL-LINE POSITIVITY)            *)
(** ========================================================================= *)

Definition spec_quad_sum (cs : list R) : R :=
  Rsum_l (map (fun c => c * c) cs).

Theorem spec_quad_sum_nonneg : forall cs : list R,
  0 <= spec_quad_sum cs.
Proof.
  intro cs. unfold spec_quad_sum.
  apply Rsum_l_nonneg. intros x Hx.
  apply in_map_iff in Hx. destruct Hx as [c [<- _]].
  nra.
Qed.

Theorem spec_quad_sum_app : forall cs1 cs2 : list R,
  spec_quad_sum (cs1 ++ cs2) = spec_quad_sum cs1 + spec_quad_sum cs2.
Proof.
  intros cs1 cs2. unfold spec_quad_sum.
  rewrite map_app, Rsum_l_app. reflexivity.
Qed.

Theorem spec_quad_sum_zero_iff : forall cs : list R,
  spec_quad_sum cs = 0 <-> Forall (fun c => c = 0) cs.
Proof.
  induction cs as [| c rest IH]; unfold spec_quad_sum in *; simpl.
  - split; intro H; [constructor | reflexivity].
  - split; intro H.
    + assert (Hrest : 0 <= Rsum_l (map (fun x => x * x) rest))
        by apply spec_quad_sum_nonneg.
      assert (Hc2 : 0 <= c * c) by nra.
      assert (Hc0 : c = 0) by nra.
      assert (Hr0 : Rsum_l (map (fun x => x * x) rest) = 0) by lra.
      constructor; [exact Hc0 | apply IH; exact Hr0].
    + inversion H as [| ? ? Hc Hrest]; subst.
      rewrite (proj2 IH Hrest). ring.
Qed.

(** ========================================================================= *)
(** 4. IDELE-TO-SPECTRAL EVEN PAIRING & PRINCIPAL COLLAPSE                    *)
(** ========================================================================= *)

Definition idele_spectral_even_eval (f : R -> R) (a : finite_idele) : R :=
  f (idele_log_norm a) + f (- idele_log_norm a).

Lemma idele_spectral_even_inv : forall (f : R -> R) (a : finite_idele),
  idele_spectral_even_eval f (idele_inv a) = idele_spectral_even_eval f a.
Proof.
  intros f a. unfold idele_spectral_even_eval.
  rewrite idele_log_norm_inv, Ropp_involutive. ring.
Qed.

Lemma idele_spectral_even_quot_compat : forall (f : R -> R) (a b : finite_idele),
  idele_quot_eq a b ->
  idele_spectral_even_eval f a = idele_spectral_even_eval f b.
Proof.
  intros f a b Hab. unfold idele_spectral_even_eval, idele_quot_eq in *.
  rewrite Hab. reflexivity.
Qed.

Theorem idele_spectral_even_principal : forall (f : R -> R) (xs : list (nat * Z)),
  idele_spectral_even_eval f (idele_principal xs) = 2 * f 0.
Proof.
  intros f xs. unfold idele_spectral_even_eval.
  destruct (idele_principal_collapses_to_intercept xs) as [H0 _].
  rewrite H0, Ropp_0. ring.
Qed.

Theorem idele_spectral_even_mirror_invar : forall (f : R -> R) (a b : finite_idele),
  idele_spectral_even_eval f (idele_inv a) = idele_spectral_even_eval f a /\
  (idele_quot_eq a b -> idele_spectral_even_eval f a = idele_spectral_even_eval f b).
Proof.
  intros f a b.
  split; [apply idele_spectral_even_inv | apply idele_spectral_even_quot_compat].
Qed.

(** ========================================================================= *)
(** 5. KUTTAKA / CONTINUED-FRACTION WEIL POSITIVITY                           *)
(** ========================================================================= *)

(** Prime-power explicit-formula sum on any squared test function `g(x) = f(x)^2`
    is unconditionally non-negative (prime-side Weil positivity). *)
Theorem weil_prime_sq_nonneg : forall (f : R -> R) (X : nat),
  0 <= weil_prime_sum (fun x => f x * f x) X.
Proof.
  intros f X. apply weil_prime_sum_nonneg_of_pos.
  intros x. pose proof (Rle_0_sqr (f x)). unfold Rsqr in *; lra.
Qed.

Theorem weil_prime_sq_abs_bound : forall (f : R -> R) (M : R) (X : nat),
  0 <= M ->
  (forall x, Rabs (f x) <= M) ->
  0 <= weil_prime_sum (fun x => f x * f x) X /\
  weil_prime_sum (fun x => f x * f x) X <= 2 * (M * M) * weil_prime_weight_sum X.
Proof.
  intros f M X HM Hf.
  pose proof (weil_prime_sq_nonneg f X) as Hnn.
  split; [exact Hnn |].
  assert (Hsq : forall x, Rabs (f x * f x) <= M * M).
  { intros x. rewrite Rabs_mult.
    pose proof (Rabs_pos (f x)). specialize (Hf x). nra. }
  pose proof (weil_prime_sum_abs_bound (fun x => f x * f x) (M * M) X ltac:(nra) Hsq) as Hab.
  rewrite Rabs_pos_eq in Hab by exact Hnn. exact Hab.
Qed.

Theorem kuttaka_det_sq_one : forall (k : nat) (a b : Z),
  let st := kuttaka_ext_iter k a b in
  (mat2_det (ke_M st) * mat2_det (ke_M st) = 1)%Z /\
  IZR (mat2_det (ke_M st)) * IZR (mat2_det (ke_M st)) = 1.
Proof.
  intros k a b st.
  destruct (kuttaka_bezout_mirror_inv k a b) as [_ [_ Hdet]].
  fold st in Hdet.
  assert (Hz : (mat2_det (ke_M st) * mat2_det (ke_M st) = 1)%Z).
  { rewrite Hdet. apply Z_neg1_pow_sq. }
  split; [exact Hz |].
  rewrite <- mult_IZR, Hz. reflexivity.
Qed.

(** Kuttaka CF Weil quadratic form on integer partial quotients `qs`:
    strictly non-negative, vanishing iff every quotient is `0`. *)
Definition kuttaka_weil_quad (qs : list Z) : R :=
  spec_quad_sum (map IZR qs).

Theorem kuttaka_weil_quad_nonneg : forall qs,
  0 <= kuttaka_weil_quad qs.
Proof.
  intros qs. unfold kuttaka_weil_quad. apply spec_quad_sum_nonneg.
Qed.

(** Unified Kuttaka / CF Weil Positivity Theorem on `N24_ExplicitSpectralLine`:
    combines unimodular Kuttaka norm-1 (`det^2 = 1`), exponential Kuttaka
    halving (`2^k * |r_k| <= |b|`), real-line spectral quadratic positivity,
    and even squared-test prime-power Weil positivity with L-infinity bound. *)
Theorem kuttaka_cf_weil_positivity :
  forall (k X : nat) (a b : Z) (cs : list R) (f : R -> R),
  let st := kuttaka_ext_iter k a b in
  IZR (mat2_det (ke_M st)) * IZR (mat2_det (ke_M st)) = 1 /\
  (2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k a b)) <= Z.abs b)%Z /\
  0 <= spec_quad_sum cs /\
  0 <= weil_prime_sum (fun x => f x * f x) X /\
  0 <= spec_quad_sum cs + weil_prime_sum (fun x => f x * f x) X /\
  weil_prime_sum (fun x => f (- x) * f (- x)) X =
    weil_prime_sum (fun x => f x * f x) X.
Proof.
  intros k X a b cs f st.
  destruct (kuttaka_det_sq_one k a b) as [_ Hdet1].
  fold st in Hdet1.
  pose proof (kuttaka_halving k a b) as Hhalf.
  pose proof (spec_quad_sum_nonneg cs) as Hq.
  pose proof (weil_prime_sq_nonneg f X) as Hw.
  pose proof (weil_prime_sum_even_sym (fun x => f x * f x) X) as Hsym.
  repeat split; try assumption; lra.
Qed.
