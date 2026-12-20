(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03c_KisinJumpFrame.v — p-adic *Kuttaka* / Kisin Jump-Lattice Frame Cylinder
 *
 *  Built strictly on [Stdlib] + [N13_SignedCFLine] + [N19_ResidueModLine] +
 *  [P00P_SbpLogHeights] + [P01b_ShearKuttakaLAR] (zero higher-P imports,
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom]):
 *    1. Unimodular *kuttaka* frame invariance [kuttaka_frame_det_abs]:
 *       left-multiplying by [kuttaka_mat q] preserves [Z.abs (mat2_det A)].
 *    2. Exact 2x2 adjugate / Cramer denominator clearing [mat2_mul_adj_exact]:
 *       [A * mat2_adj A = det(A) * I], so [det(A)] clears all denominators.
 *    3. 2D Kisin / Smith Jump-Lattice Frame [is_kisin_jump_frame p j1 j2 A]:
 *       if [U * A * V = diag(p^j1, p^j2)] for unimodular [U, V] ([det = +-1]),
 *       then:
 *         - [kisin_jump_det_eq]:       [Z.abs (mat2_det A) = p ^ Z.of_nat (j1 + j2)]
 *         - [kisin_jump_log_denom_eq]: [ln (IZR (Z.abs (mat2_det A))) =
 *                                       INR (j1 + j2) * ln (IZR p)]
 *         - [kisin_jump_clears_denom]: [p ^ Z.of_nat (j1 + j2)] clears the
 *           denominator of [A] (exact [P00P_SbpLogHeights] denominator bound).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith List ZArith Reals Lra Lia.
From SBP Require Import N13_SignedCFLine N19_ResidueModLine
                        P00P_SbpLogHeights P01b_ShearKuttakaLAR.
From SBP Require Export N13a_KuttakaSolverLine.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. UNIMODULAR KUTTAKA FRAME INVARIANCE & EXACT ADJUGATE CLEARING          *)
(** ========================================================================= *)

Definition mat2_adj (A : mat2) : mat2 :=
  mk_mat2 (m22 A) (- m12 A) (- m21 A) (m11 A).

Definition mat2_diag (d1 d2 : Z) : mat2 :=
  mk_mat2 d1 0 0 d2.

Theorem kuttaka_frame_det_abs : forall q A,
  Z.abs (mat2_det (mat2_mul (kuttaka_mat q) A)) = Z.abs (mat2_det A).
Proof.
  intros q A.
  rewrite mat2_det_mul, kuttaka_mat_det.
  lia.
Qed.

Theorem mat2_mul_adj_exact : forall A,
  mat2_mul A (mat2_adj A) = mat2_diag (mat2_det A) (mat2_det A).
Proof.
  intros [a b c d].
  unfold mat2_mul, mat2_adj, mat2_diag, mat2_det; cbn [m11 m12 m21 m22].
  f_equal; ring.
Qed.

Theorem mat2_adj_mul_exact : forall A,
  mat2_mul (mat2_adj A) A = mat2_diag (mat2_det A) (mat2_det A).
Proof.
  intros [a b c d].
  unfold mat2_mul, mat2_adj, mat2_diag, mat2_det; cbn [m11 m12 m21 m22].
  f_equal; ring.
Qed.

(** ========================================================================= *)
(** 2. 2D KISIN / SMITH JUMP-LATTICE FRAME & VALUATION-JUMP DENOMINATOR BOUND *)
(** ========================================================================= *)

Definition is_unimodular (U : mat2) : Prop :=
  mat2_det U = 1 \/ mat2_det U = -1.

Definition is_kisin_jump_frame (p : Z) (j1 j2 : nat) (A : mat2) : Prop :=
  exists U V : mat2,
    is_unimodular U /\
    is_unimodular V /\
    mat2_mul (mat2_mul U A) V = mat2_diag (p ^ Z.of_nat j1) (p ^ Z.of_nat j2).

Theorem kisin_jump_det_eq : forall p j1 j2 A,
  0 < p ->
  is_kisin_jump_frame p j1 j2 A ->
  Z.abs (mat2_det A) = p ^ Z.of_nat (j1 + j2).
Proof.
  intros p j1 j2 A Hp [U [V [HU [HV Heq]]]].
  assert (Hdet : mat2_det (mat2_mul (mat2_mul U A) V) =
                 mat2_det (mat2_diag (p ^ Z.of_nat j1) (p ^ Z.of_nat j2)))
    by (rewrite Heq; reflexivity).
  rewrite !mat2_det_mul in Hdet.
  assert (Hrhs : mat2_det (mat2_diag (p ^ Z.of_nat j1) (p ^ Z.of_nat j2)) =
                 p ^ Z.of_nat (j1 + j2)).
  { unfold mat2_diag, mat2_det; cbn [m11 m12 m21 m22].
    rewrite Nat2Z.inj_add, Z.pow_add_r by lia. ring. }
  rewrite Hrhs in Hdet.
  assert (Hpos : 0 <= p ^ Z.of_nat (j1 + j2)) by (apply Z.pow_nonneg; lia).
  destruct HU as [Hu | Hu]; destruct HV as [Hv | Hv]; rewrite Hu, Hv in Hdet; lia.
Qed.

(** Exact log-denominator bound from the jump exponents [j1 + j2]. *)
Theorem kisin_jump_log_denom_eq : forall p j1 j2 A,
  0 < p ->
  is_kisin_jump_frame p j1 j2 A ->
  (ln (IZR (Z.abs (mat2_det A))) = INR (j1 + j2) * ln (IZR p))%R.
Proof.
  intros p j1 j2 A Hp Hframe.
  rewrite (kisin_jump_det_eq p j1 j2 A Hp Hframe).
  assert (HpR : (0 < IZR p)%R) by (apply IZR_lt; exact Hp).
  induction (j1 + j2)%nat as [| n IH].
  - cbn [Z.of_nat Z.pow INR]. rewrite ln_1. ring.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite mult_IZR, S_INR.
    assert (Hpn : (0 < IZR (p ^ Z.of_nat n))%R).
    { apply IZR_lt. apply Z.pow_pos_nonneg; lia. }
    rewrite ln_mult by assumption.
    rewrite IH. ring.
Qed.

(** The jump-sum power [p^(j1 + j2)] clears all denominators of [A] up to sign. *)
Theorem kisin_jump_clears_denom : forall p j1 j2 A,
  0 < p ->
  is_kisin_jump_frame p j1 j2 A ->
  let D := p ^ Z.of_nat (j1 + j2) in
  mat2_mul A (mat2_adj A) = mat2_diag D D \/
  mat2_mul A (mat2_adj A) = mat2_diag (- D) (- D).
Proof.
  intros p j1 j2 A Hp Hframe D.
  pose proof (kisin_jump_det_eq p j1 j2 A Hp Hframe) as Hdet.
  fold D in Hdet.
  rewrite mat2_mul_adj_exact.
  destruct (Z.le_gt_cases 0 (mat2_det A)) as [Hge | Hlt].
  - left. replace (mat2_det A) with D by lia. reflexivity.
  - right. replace (mat2_det A) with (- D) by lia. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. KUTTAKA MIRROR-INTERCEPT & CLOSED JUMP-LATTICE BOUNDS                  *)
(** ========================================================================= *)

(** Kuttaka singular-sentinel ([det = 0]) separation & exact sign-flip mirror:
    left-multiplying by [kuttaka_mat q] reflects [det] across [0], preserves
    [|det|], and preserves non-singularity. *)
Theorem kuttaka_mirror_flips_det_preserves_abs : forall q A,
  mat2_det (mat2_mul (kuttaka_mat q) A) = - mat2_det A /\
  Z.abs (mat2_det (mat2_mul (kuttaka_mat q) A)) = Z.abs (mat2_det A) /\
  (mat2_det A <> 0 <-> mat2_det (mat2_mul (kuttaka_mat q) A) <> 0).
Proof.
  intros q A.
  assert (Hflip : mat2_det (mat2_mul (kuttaka_mat q) A) = - mat2_det A).
  { rewrite mat2_det_mul, kuttaka_mat_det. ring. }
  repeat split; try exact Hflip.
  - rewrite Hflip. lia.
  - rewrite Hflip. lia.
  - rewrite Hflip. lia.
Qed.

(** Any Kisin jump-lattice frame with [2 <= p] is strictly separated from the
    singular sentinel [det = 0]: [1 <= |det A|]. *)
Theorem kisin_jump_det_sentinel_sep : forall p j1 j2 A,
  2 <= p ->
  is_kisin_jump_frame p j1 j2 A ->
  1 <= Z.abs (mat2_det A) /\ mat2_det A <> 0.
Proof.
  intros p j1 j2 A Hp Hframe.
  rewrite (kisin_jump_det_eq p j1 j2 A ltac:(lia) Hframe).
  assert (Hpos : 0 < p ^ Z.of_nat (j1 + j2)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (kisin_jump_det_eq p j1 j2 A ltac:(lia) Hframe) as Hdet.
  lia.
Qed.

(** Swap unimodular matrix [S_swap = [[0, 1], [1, 0]] = kuttaka_mat 0]. *)
Definition S_swap : mat2 := mk_mat2 0 1 1 0.

Lemma S_swap_eq_kuttaka_0 : S_swap = kuttaka_mat 0.
Proof.
  reflexivity.
Qed.

Lemma S_swap_det : mat2_det S_swap = -1.
Proof.
  reflexivity.
Qed.

Lemma S_swap_unimodular : is_unimodular S_swap.
Proof.
  right. exact S_swap_det.
Qed.

Lemma S_swap_involutive : mat2_mul S_swap S_swap = mat2_id.
Proof.
  reflexivity.
Qed.

Lemma S_swap_conj_diag : forall d1 d2,
  mat2_mul (mat2_mul S_swap (mat2_diag d1 d2)) S_swap = mat2_diag d2 d1.
Proof.
  intros d1 d2.
  unfold S_swap, mat2_mul, mat2_diag; cbn [m11 m12 m21 m22]; f_equal; ring.
Qed.

(** Jump-exponent swap mirror ([j1 <-> j2]): conjugating [diag(p^j1, p^j2)]
    by [S_swap = kuttaka_mat 0] swaps [j1] and [j2] while preserving
    unimodularity. *)
Theorem kisin_jump_swap_mirror : forall p j1 j2 A,
  is_kisin_jump_frame p j1 j2 A ->
  is_kisin_jump_frame p j2 j1 A.
Proof.
  intros p j1 j2 A [U [V [HU [HV Heq]]]].
  exists (mat2_mul S_swap U), (mat2_mul V S_swap).
  repeat split.
  - unfold is_unimodular in *.
    rewrite mat2_det_mul, S_swap_det.
    destruct HU as [Hu | Hu]; rewrite Hu; [right | left]; lia.
  - unfold is_unimodular in *.
    rewrite mat2_det_mul, S_swap_det.
    destruct HV as [Hv | Hv]; rewrite Hv; [right | left]; lia.
  - rewrite <- (mat2_mul_assoc S_swap U A).
    rewrite (mat2_mul_assoc (mat2_mul S_swap (mat2_mul U A)) V S_swap).
    rewrite <- (mat2_mul_assoc S_swap (mat2_mul U A) V).
    rewrite Heq.
    apply S_swap_conj_diag.
Qed.

(** Jump-exponent asymmetry with balanced-frame mirror intercept [j1 = j2]. *)
Definition jump_asym (j1 j2 : nat) : Z :=
  Z.of_nat j1 - Z.of_nat j2.

(** Closed jump-asymmetry intercept bounds (algebraic + real-analytic). *)
Theorem kisin_jump_asymmetry_bounds : forall p j1 j2 A,
  2 <= p ->
  is_kisin_jump_frame p j1 j2 A ->
  jump_asym j2 j1 = - jump_asym j1 j2 /\
  (jump_asym j1 j2 = 0 <-> j1 = j2) /\
  0 <= Z.abs (jump_asym j1 j2) <= Z.of_nat (j1 + j2) /\
  (Rabs (INR j1 - INR j2) * ln (IZR p) <= ln (IZR (Z.abs (mat2_det A))))%R.
Proof.
  intros p j1 j2 A Hp Hframe.
  repeat split.
  - unfold jump_asym. lia.
  - unfold jump_asym. lia.
  - unfold jump_asym. lia.
  - unfold jump_asym. lia.
  - unfold jump_asym. lia.
  - rewrite (kisin_jump_log_denom_eq p j1 j2 A ltac:(lia) Hframe).
    rewrite plus_INR.
    assert (Hln_pos : (0 <= ln (IZR p))%R).
    { rewrite <- ln_1.
      left. apply ln_increasing; [lra |].
      apply IZR_lt. lia. }
    assert (Hj1 : (0 <= INR j1)%R) by apply pos_INR.
    assert (Hj2 : (0 <= INR j2)%R) by apply pos_INR.
    assert (Habs : (Rabs (INR j1 - INR j2) <= INR j1 + INR j2)%R).
    { unfold Rabs. destruct (Rcase_abs (INR j1 - INR j2)); lra. }
    apply Rmult_le_compat_r; assumption.
Qed.

(** ========================================================================= *)
(** 5. UNIMODULAR KUTTAKA CHAIN COVOLUME INVARIANCE                           *)
(** ========================================================================= *)

Theorem kuttaka_chain_preserves_covolume : forall qs A,
  Z.abs (mat2_det (mat2_mul (kuttaka_mat_chain qs) A)) = Z.abs (mat2_det A) /\
  (ln (IZR (Z.abs (mat2_det (mat2_mul (kuttaka_mat_chain qs) A)))) =
   ln (IZR (Z.abs (mat2_det A))))%R.
Proof.
  intros qs A.
  assert (Habs : Z.abs (mat2_det (mat2_mul (kuttaka_mat_chain qs) A)) = Z.abs (mat2_det A)).
  { rewrite mat2_det_mul, kuttaka_mat_chain_det, Z.abs_mul, Z_abs_neg1_pow. lia. }
  split; [exact Habs | rewrite Habs; reflexivity].
Qed.

(** ========================================================================= *)
(** 6. JACOBI TRIDIAGONAL CHAIN GRAM DETERMINANT (NormOfChain)                *)
(** ========================================================================= *)

Section JacobiChainNorm.
Local Open Scope R_scope.

Fixpoint jacobi_chain_det (b c : nat -> R) (k : nat) : R :=
  match k with
  | O => 1
  | S O => b 1%nat
  | S (S m as n) => b (S n) * jacobi_chain_det b c n - (c n * c n) * jacobi_chain_det b c m
  end.

Fixpoint jacobi_half_prod (b : nat -> R) (k : nat) : R :=
  match k with
  | O => 1
  | S k' => jacobi_half_prod b k' * (b (S k') / 2)
  end.

Theorem jacobi_chain_det_step_lower : forall b c,
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  (forall j, (1 <= j)%nat -> c j * c j <= b j * b (S j) / 4) ->
  forall k,
    0 < jacobi_chain_det b c k /\
    (b (S k) / 2) * jacobi_chain_det b c k <= jacobi_chain_det b c (S k).
Proof.
  intros b c Hb Hdom k.
  assert (Hpair : forall n,
    (0 < jacobi_chain_det b c n /\
     (b (S n) / 2) * jacobi_chain_det b c n <= jacobi_chain_det b c (S n)) /\
    (0 < jacobi_chain_det b c (S n) /\
     (b (S (S n)) / 2) * jacobi_chain_det b c (S n) <= jacobi_chain_det b c (S (S n)))).
  { induction n as [| m [Hm Hm1]].
    - pose proof (Hb 1%nat ltac:(lia)) as Hb1.
      pose proof (Hb 2%nat ltac:(lia)) as Hb2.
      pose proof (Hdom 1%nat ltac:(lia)) as Hc1.
      cbn [jacobi_chain_det].
      repeat split; nra.
    - destruct Hm as [HD0 Hstep0].
      destruct Hm1 as [HD1 Hstep1].
      split; [split; assumption |].
      pose proof (Hb (S (S m)) ltac:(lia)) as Hbm2.
      pose proof (Hb (S (S (S m))) ltac:(lia)) as Hbm3.
      pose proof (Hdom (S (S m)) ltac:(lia)) as Hcm2.
      assert (HD2_pos : 0 < jacobi_chain_det b c (S (S m))) by nra.
      split; [exact HD2_pos |].
      change (jacobi_chain_det b c (S (S (S m))))
        with (b (S (S (S m))) * jacobi_chain_det b c (S (S m)) -
              (c (S (S m)) * c (S (S m))) * jacobi_chain_det b c (S m)).
      assert (H2D : b (S (S m)) * jacobi_chain_det b c (S m) <=
                    2 * jacobi_chain_det b c (S (S m))) by lra.
      assert (Hc_mul : (c (S (S m)) * c (S (S m))) * jacobi_chain_det b c (S m) <=
                       (b (S (S m)) * b (S (S (S m))) / 4) * jacobi_chain_det b c (S m))
        by nra.
      assert (Hhalf_mul : (b (S (S (S m))) / 4) * (b (S (S m)) * jacobi_chain_det b c (S m)) <=
                          (b (S (S (S m))) / 2) * jacobi_chain_det b c (S (S m))) by nra.
      lra. }
  exact (proj1 (Hpair k)).
Qed.

Theorem jacobi_chain_det_diag_dom_pos : forall b c,
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  (forall j, (1 <= j)%nat -> c j * c j <= b j * b (S j) / 4) ->
  forall k,
    0 < jacobi_half_prod b k /\
    jacobi_half_prod b k <= jacobi_chain_det b c k /\
    0 < jacobi_chain_det b c k.
Proof.
  intros b c Hb Hdom. induction k as [| k' IH].
  - cbn [jacobi_half_prod jacobi_chain_det]. lra.
  - destruct IH as [Hp_pos [Hle _]].
    destruct (jacobi_chain_det_step_lower b c Hb Hdom k') as [Hk_pos Hstep].
    destruct (jacobi_chain_det_step_lower b c Hb Hdom (S k')) as [Hsk_pos _].
    pose proof (Hb (S k') ltac:(lia)) as Hbsk.
    change (jacobi_half_prod b (S k')) with (jacobi_half_prod b k' * (b (S k') / 2)).
    repeat split; try nra; exact Hsk_pos.
Qed.

Theorem jacobi_chain_det_diag_dom_sqrt : forall b c,
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  (forall j, (1 <= j)%nat -> Rabs (c j) <= sqrt (b j * b (S j)) / 2) ->
  forall k,
    0 < jacobi_half_prod b k /\
    jacobi_half_prod b k <= jacobi_chain_det b c k /\
    0 < jacobi_chain_det b c k.
Proof.
  intros b c Hb Hsqrt.
  apply jacobi_chain_det_diag_dom_pos; [exact Hb |].
  intros j Hj.
  pose proof (Hb j Hj) as Hbj.
  pose proof (Hb (S j) ltac:(lia)) as Hbsj.
  pose proof (Hsqrt j Hj) as Hrj.
  assert (Habs_nn : 0 <= Rabs (c j)) by apply Rabs_pos.
  assert (Hsq_eq : c j * c j = Rabs (c j) * Rabs (c j)).
  { unfold Rabs. destruct (Rcase_abs (c j)); ring. }
  assert (Hrhs_sq : (sqrt (b j * b (S j)) / 2) * (sqrt (b j * b (S j)) / 2) =
                    b j * b (S j) / 4).
  { replace ((sqrt (b j * b (S j)) / 2) * (sqrt (b j * b (S j)) / 2))
      with ((sqrt (b j * b (S j)) * sqrt (b j * b (S j))) / 4) by field.
    rewrite sqrt_def; nra. }
  assert (Hle2 : Rabs (c j) * Rabs (c j) <=
                 (sqrt (b j * b (S j)) / 2) * (sqrt (b j * b (S j)) / 2)) by nra.
  lra.
Qed.

End JacobiChainNorm.
