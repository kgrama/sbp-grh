(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87aq2_PrimeGapRatioCore.v — Prime-Gap Ratio Algebra, Periodic
 *   Character Sum Bounds, and Unsmoothing Estimates.
 *
 *  Ported from OpenAI Lean (`OAI/NumberTheory/PrimeGaps/RatioAlgebra.lean`,
 *  `RatioReduction.lean`, `ZeroFreeBounds.lean`, `Main.lean`).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Lia Reals Lra List.
From SBP Require Import N09_RadialDecayLine N15_VonMangoldtLine
                        P00R_CylinderEquivalence P85f1_ComplexSeriesCore
                        P87ap2a_HolomorphicBoxCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PRIME GAP & RATIO-INCREASE ALGEBRA                                     *)
(** ========================================================================= *)

Theorem div_lt_div_succ_iff_gap : forall (a b : R) (n : nat),
  (1 <= n)%nat ->
  (a / INR n < b / INR (S n) <-> a / INR n < b - a).
Proof.
  intros a b n Hn.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (HSnR : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (HS_eq : INR (S n) = INR n + 1) by apply S_INR.
  split; intro H.
  - apply (Rmult_lt_reg_r (INR n)); [exact HnR |].
    replace (a / INR n * INR n) with a by (field; lra).
    apply (Rmult_lt_compat_r (INR n * INR (S n))) in H; [| nra].
    replace (a / INR n * (INR n * INR (S n))) with (a * INR (S n)) in H by (field; lra).
    replace (b / INR (S n) * (INR n * INR (S n))) with (b * INR n) in H by (field; lra).
    rewrite HS_eq in H. nra.
  - apply (Rmult_lt_reg_r (INR n * INR (S n))); [nra |].
    replace (a / INR n * (INR n * INR (S n))) with (a * INR (S n)) by (field; lra).
    replace (b / INR (S n) * (INR n * INR (S n))) with (b * INR n) by (field; lra).
    apply (Rmult_lt_compat_r (INR n)) in H; [| exact HnR].
    replace (a / INR n * INR n) with a in H by (field; lra).
    rewrite HS_eq. nra.
Qed.

Corollary div_lt_div_succ_of_gap : forall (a b t : R) (n : nat),
  (1 <= n)%nat ->
  a / INR n <= t ->
  t < b - a ->
  a / INR n < b / INR (S n).
Proof.
  intros a b t n Hn Hbd Hgap.
  apply (proj2 (div_lt_div_succ_iff_gap a b n Hn)). lra.
Qed.

Definition large_gap_index (p_seq : nat -> nat) (C : R) (n : nat) : Prop :=
  (1 <= n)%nat /\
  C * ln (INR (p_seq n)) < INR (p_seq (S n)) - INR (p_seq n).

Definition ratio_increase_index (p_seq : nat -> nat) (n : nat) : Prop :=
  (1 <= n)%nat /\
  INR (p_seq n) / INR n < INR (p_seq (S n)) / INR (S n).

Theorem ratio_increase_iff_gap : forall (p_seq : nat -> nat) (n : nat),
  ratio_increase_index p_seq n <->
  (1 <= n)%nat /\ INR (p_seq n) / INR n < INR (p_seq (S n)) - INR (p_seq n).
Proof.
  intros p_seq n. unfold ratio_increase_index. split; intros [Hn H]; split; try exact Hn.
  - exact (proj1 (div_lt_div_succ_iff_gap (INR (p_seq n)) (INR (p_seq (S n))) n Hn) H).
  - exact (proj2 (div_lt_div_succ_iff_gap (INR (p_seq n)) (INR (p_seq (S n))) n Hn) H).
Qed.

Theorem ratio_increase_of_large_gap : forall (p_seq : nat -> nat) (C : R) (n : nat),
  INR (p_seq n) / INR n <= C * ln (INR (p_seq n)) ->
  large_gap_index p_seq C n ->
  ratio_increase_index p_seq n.
Proof.
  intros p_seq C n Hbd [Hn Hgap].
  apply ratio_increase_iff_gap. split; [exact Hn | lra].
Qed.

Theorem eventually_large_gap_implies_ratio_increase :
  forall (p_seq : nat -> nat) (C : R),
  (exists N0 : nat, forall n : nat, (N0 <= n)%nat ->
     INR (p_seq n) / INR n <= C * ln (INR (p_seq n))) ->
  exists N0 : nat, forall n : nat, (N0 <= n)%nat ->
    large_gap_index p_seq C n -> ratio_increase_index p_seq n.
Proof.
  intros p_seq C [N0 HN0]. exists N0.
  intros n Hn Hgap. apply (ratio_increase_of_large_gap p_seq C n (HN0 n Hn) Hgap).
Qed.

(** ========================================================================= *)
(** 2. PERIODIC CHARACTER SUM & CHARACTER MEAN BOUNDS                         *)
(** ========================================================================= *)

Lemma c_sum_add_split : forall (f : nat -> C) (a b : nat),
  c_sum f (a + b) = c_add (c_sum f a) (c_sum (fun k => f (a + k)%nat) b).
Proof.
  intros f a b. induction b as [| b' IH]; simpl.
  - rewrite Nat.add_0_r. unfold c_add, c_zero. destruct (c_sum f a); cbn [fst snd]; f_equal; ring.
  - replace (a + S b')%nat with (S (a + b')) by lia. simpl.
    rewrite IH. unfold c_add. destruct (c_sum f a), (c_sum (fun k => f (a + k)%nat) b'), (f (a + b')%nat);
      cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_zero_add_l : forall (z : C),
  c_add c_zero z = z.
Proof.
  intros [x y]. unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Lemma Rsum_nat_const_le : forall (g : nat -> R) (D : R) (N : nat),
  (forall n : nat, g n <= D) ->
  Rsum_nat g N <= INR N * D.
Proof.
  intros g D N Hg. induction N as [| k IH]; cbn [Rsum_nat].
  - rewrite Rmult_0_l; lra.
  - rewrite S_INR. pose proof (Hg k). lra.
Qed.

Theorem periodic_c_sum_abs_le_mul : forall (f : nat -> C) (q : nat) (D : R),
  (1 <= q)%nat ->
  0 <= D ->
  (forall n : nat, f (q + n)%nat = f n) ->
  c_sum f q = c_zero ->
  (forall n : nat, c_abs (f n) <= D) ->
  forall N : nat, c_abs (c_sum f N) <= INR q * D.
Proof.
  intros f q D Hq HD Hper Hz Hbd N.
  induction N as [N IH] using lt_wf_ind.
  destruct (lt_dec N q) as [Hlt | Hge].
  - apply Rle_trans with (Rsum_nat (fun k => c_abs (f k)) N); [apply c_sum_triangle |].
    apply Rle_trans with (INR N * D); [apply Rsum_nat_const_le; exact Hbd |].
    assert (INR N <= INR q) by (apply le_INR; lia). nra.
  - replace N with (q + (N - q))%nat by lia.
    rewrite c_sum_add_split, Hz, c_sum_zero_add_l.
    replace (c_sum (fun k => f (q + k)%nat) (N - q)) with (c_sum f (N - q)).
    + apply IH; lia.
    + clear -Hper. induction (N - q)%nat as [| m IHm]; simpl; [reflexivity | rewrite IHm, Hper; reflexivity].
Qed.

Definition character_mean (chi : nat -> C) (q : nat) : C :=
  c_scale (/ INR q) (c_sum chi q).

Theorem character_mean_abs_le_1 : forall (chi : nat -> C) (q : nat),
  (1 <= q)%nat ->
  (forall n : nat, c_abs (chi n) <= 1) ->
  c_abs (character_mean chi q) <= 1.
Proof.
  intros chi q Hq Hbd.
  unfold character_mean. rewrite c_abs_scale.
  assert (HqR : 0 < INR q) by (apply lt_0_INR; lia).
  rewrite Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact HqR).
  apply Rle_trans with (/ INR q * Rsum_nat (fun k => c_abs (chi k)) q).
  - apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HqR | apply c_sum_triangle].
  - apply Rle_trans with (/ INR q * (INR q * 1)).
    + apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HqR | apply Rsum_nat_const_le; exact Hbd].
    + rewrite Rmult_1_r, Rinv_l by lra. lra.
Qed.

Theorem character_mean_eq_zero : forall (chi : nat -> C) (q : nat),
  (1 <= q)%nat ->
  c_sum chi q = c_zero ->
  character_mean chi q = c_zero.
Proof.
  intros chi q Hq Hz.
  unfold character_mean. rewrite Hz.
  unfold c_scale, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

(** ========================================================================= *)
(** 3. PREFIX UNSMOOTHING BOUND                                               *)
(** ========================================================================= *)

Theorem prefix_unsmoothing_bound :
  forall (err_prefix main_coeff : C) (E_x E_xh h M_coeff : R),
  0 < h ->
  0 <= M_coeff ->
  0 <= E_x ->
  0 <= E_xh ->
  c_abs err_prefix <= (E_xh + E_x) / h + (h + 1) * M_coeff + c_abs main_coeff * h / 2 ->
  forall (x D Q A B L : R),
  0 < x -> 0 <= D -> 0 <= Q -> 0 <= A -> 1 <= L ->
  E_x <= D * Q * x ^ 2 * exp (- (B + 2 * A + 2) * ln L) + x ->
  E_xh <= 4 * D * Q * x ^ 2 * exp (- (B + 2 * A + 2) * ln L) + 2 * x ->
  Q <= 3 * exp (B * ln L) ->
  h = x * exp (- (A + 2) * ln L) ->
  1 <= h ->
  M_coeff <= 2 * L ->
  c_abs main_coeff <= 2 ->
  exp ((2 * A + 2) * ln L) <= x ->
  c_abs err_prefix <= (15 * D + 8) * x * exp (- A * ln L).
Proof.
  intros err_prefix main_coeff E_x E_xh h M_coeff Hh HM HE1 HE2 Hmain
         x D Q A B L Hx HD HQ HA HL HEx HEhx HQbd Hh_eq Hh1 HMbd Hmc Hxpow.
  assert (Hexp_pos : forall r, 0 < exp r) by (intro; apply exp_pos).
  assert (HlnL : 0 <= ln L).
  { rewrite <- ln_1. destruct HL as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hpow_K : exp ((A + 2) * ln L) <= exp ((2 * A + 2) * ln L)).
  { assert (Harg : (A + 2) * ln L <= (2 * A + 2) * ln L) by nra.
    destruct Harg as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite <- Heq; right; reflexivity]. }
  assert (Hinv_h : / h = exp ((A + 2) * ln L) / x).
  { rewrite Hh_eq.
    replace (- (A + 2) * ln L) with (- ((A + 2) * ln L)) by ring.
    replace (/ (x * exp (- ((A + 2) * ln L))))
      with ((/ exp (- ((A + 2) * ln L))) / x) by (unfold Rdiv; field; split; [pose proof (Hexp_pos (- ((A + 2) * ln L))); lra | lra]).
    rewrite <- exp_Ropp. f_equal; f_equal; ring. }
  assert (Hterm1 : (E_xh + E_x) / h <= (15 * D + 3) * x * exp (- A * ln L)).
  { assert (Hnum : E_xh + E_x <= 5 * D * (3 * exp (B * ln L)) * x ^ 2 * exp (- (B + 2 * A + 2) * ln L) + 3 * x).
    { assert (Hdq : 5 * D * Q * x ^ 2 * exp (- (B + 2 * A + 2) * ln L) <=
                    5 * D * (3 * exp (B * ln L)) * x ^ 2 * exp (- (B + 2 * A + 2) * ln L)).
      { apply Rmult_le_compat_r; [left; apply exp_pos |].
        apply Rmult_le_compat_r; [simpl; nra |].
        nra. }
      lra. }
    assert (Hdiv : (E_xh + E_x) / h <=
                   (15 * D * (exp (B * ln L) * exp (- (B + 2 * A + 2) * ln L)) * x ^ 2 + 3 * x) * / h).
    { unfold Rdiv at 1. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hh |].
      lra. }
    eapply Rle_trans; [exact Hdiv |].
    rewrite <- exp_plus, Hinv_h.
    replace (B * ln L + - (B + 2 * A + 2) * ln L) with (- (2 * A + 2) * ln L) by ring.
    replace ((15 * D * exp (- (2 * A + 2) * ln L) * x ^ 2 + 3 * x) * (exp ((A + 2) * ln L) / x))
      with (15 * D * x * (exp (- (2 * A + 2) * ln L) * exp ((A + 2) * ln L)) + 3 * exp ((A + 2) * ln L))
      by (simpl; field; lra).
    rewrite <- exp_plus.
    replace (- (2 * A + 2) * ln L + (A + 2) * ln L) with (- A * ln L) by ring.
    assert (Hx_bound : exp ((A + 2) * ln L) <= x * exp (- A * ln L)).
    { apply Rle_trans with (exp ((2 * A + 2) * ln L) * exp (- A * ln L)).
      - rewrite <- exp_plus.
        replace ((2 * A + 2) * ln L + - A * ln L) with ((A + 2) * ln L) by ring. lra.
      - apply Rmult_le_compat_r; [left; apply exp_pos | exact Hxpow]. }
    nra. }
  assert (Hterm2 : (h + 1) * M_coeff <= 4 * x * exp (- A * ln L)).
  { assert (HhL : h * L <= x * exp (- A * ln L)).
    { rewrite Hh_eq.
      replace (x * exp (- (A + 2) * ln L) * L) with (x * (exp (- (A + 2) * ln L) * exp (ln L)))
        by (rewrite exp_ln by lra; ring).
      rewrite <- exp_plus.
      replace (- (A + 2) * ln L + ln L) with (- (A + 1) * ln L) by ring.
      apply Rmult_le_compat_l; [lra |].
      assert (Harg : - (A + 1) * ln L <= - A * ln L) by nra.
      destruct Harg as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite <- Heq; right; reflexivity]. }
    assert (H1 : (h + 1) * M_coeff <= (2 * h) * (2 * L)) by nra.
    nra. }
  assert (Hterm3 : c_abs main_coeff * h / 2 <= x * exp (- A * ln L)).
  { assert (Hle_h : c_abs main_coeff * h / 2 <= h) by nra.
    assert (Hh_le_x : h <= x * exp (- A * ln L)).
    { rewrite Hh_eq. apply Rmult_le_compat_l; [lra |].
      assert (Harg : - (A + 2) * ln L <= - A * ln L) by nra.
      destruct Harg as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite <- Heq; right; reflexivity]. }
    lra. }
  lra.
Qed.
