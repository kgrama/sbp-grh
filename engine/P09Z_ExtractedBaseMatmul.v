(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09Z_ExtractedBaseMatmul.v — Table-Free Dense Matmul with Extracted Complex Bases.
 *
 *  Formalizes the separation between:
 *    - Dense inner matmul over raw SBP weight/activation entries (zero tables,
 *      zero scales, zero rebasing inside the inner loop).
 *    - Complex base matmul over extracted per-row / per-tensor / per-block bases
 *      (combined outside the dense inner loop via complex multiplication).
 *
 *  Inherits directly from:
 *    - [P00_NumberLine] / [P00F_TwoReadings]
 *    - [N06_RebaseLine] (general L_beta rebase — ANY base ratio, not just 2^k)
 *    - [P09A_CommonSBPKernel] (unified SBP4 / SBP8 / SBP16 / Polar descriptors)
 *
 *  C11 SDK mirror:
 *    - sdk/ml/sbp_extracted_base.h  (zero float, zero libm, zero malloc)
 *    - sdk/ml/test_extracted_base.c (bit-exact parity with vm_compute tests below)
 *    - sdk/ml/sbp_ai_cylinders_simd.h (sbp_ai_dot_sbp8_n, sbp_ai_dot_sbp4_n)
 *    - sdk/ml/sbp4_tiled.h (sbp4_gemv_soa_tiled, polar4_gemv_soa_tiled,
 *                           sbp4_gemm_soa_4x4, polar4_gemm_soa_4x4)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Lia.
From SBP Require Import
  P00_NumberLine
  P00F_TwoReadings
  N06_RebaseLine
  P09A_CommonSBPKernel.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Complex Base Representation (Table-Free, Pure Z)                       *)
(* ========================================================================= *)

Record cbase : Type := mk_cbase {
  cb_re : Z;
  cb_im : Z
}.

Definition cb_zero : cbase := mk_cbase 0 0.
Definition cb_one  : cbase := mk_cbase 1 0.

Definition cb_add (a b : cbase) : cbase :=
  mk_cbase (cb_re a + cb_re b) (cb_im a + cb_im b).

Definition cb_mul (a b : cbase) : cbase :=
  mk_cbase (cb_re a * cb_re b - cb_im a * cb_im b)
           (cb_re a * cb_im b + cb_im a * cb_re b).

Definition cb_conj (a : cbase) : cbase :=
  mk_cbase (cb_re a) (- cb_im a).

Definition cb_scale (b : cbase) (s : Z) : cbase :=
  mk_cbase (cb_re b * s) (cb_im b * s).

Definition cb_norm_sq (a : cbase) : Z :=
  cb_re a * cb_re a + cb_im a * cb_im a.

Theorem cb_mul_comm : forall a b, cb_mul a b = cb_mul b a.
Proof.
  intros [ar ai] [br bi]; unfold cb_mul; simpl; f_equal; lia.
Qed.

Theorem cb_mul_assoc : forall a b c, cb_mul (cb_mul a b) c = cb_mul a (cb_mul b c).
Proof.
  intros [ar ai] [br bi] [cr ci]; unfold cb_mul; simpl; f_equal; lia.
Qed.

Theorem cb_mul_one_r : forall a, cb_mul a cb_one = a.
Proof.
  intros [ar ai]; unfold cb_mul, cb_one; simpl; f_equal; lia.
Qed.

Theorem cb_mul_add_distr_l : forall a b c,
  cb_mul a (cb_add b c) = cb_add (cb_mul a b) (cb_mul a c).
Proof.
  intros [ar ai] [br bi] [cr ci]; unfold cb_mul, cb_add; simpl; f_equal; lia.
Qed.

Theorem cb_norm_sq_mul : forall a b,
  cb_norm_sq (cb_mul a b) = cb_norm_sq a * cb_norm_sq b.
Proof.
  intros [ar ai] [br bi]; unfold cb_norm_sq, cb_mul; simpl; lia.
Qed.

Theorem cb_scale_zero : forall b, cb_scale b 0 = cb_zero.
Proof.
  intros [br bi]; unfold cb_scale, cb_zero; simpl; f_equal; lia.
Qed.

Theorem cb_scale_add : forall b s1 s2,
  cb_scale b (s1 + s2) = cb_add (cb_scale b s1) (cb_scale b s2).
Proof.
  intros [br bi] s1 s2; unfold cb_scale, cb_add; simpl; f_equal; lia.
Qed.

(* ========================================================================= *)
(* 2. Dense Inner Dot Product (Zero Tables, Zero Scales Inside Loop)         *)
(* ========================================================================= *)

Fixpoint dense_dot (ws xs : list Z) : Z :=
  match ws, xs with
  | w :: wr, x :: xr => w * x + dense_dot wr xr
  | _, _ => 0
  end.

(** SBP sign-mirror geometric inner dot (inherits P09A / P09B dense_mac):
    pure dense integer loop with zero tables and zero scales inside. *)
Fixpoint sbp_dense_dot (f : sbp_kfmt) (ws xs : list Z) : Z :=
  match ws, xs with
  | w :: wr, x :: xr =>
      let sw := kf_msb f <=? w in
      let sx := kf_msb f <=? x in
      let mw := if sw then w else kf_mask f - w in
      let mx := if sx then x else kf_mask f - x in
      let dm := (mw - kf_one f) + (mx - kf_one f) in
      (if Bool.eqb sw sx then dm else -dm) + sbp_dense_dot f wr xr
  | _, _ => 0
  end.

(** Naive element-wise expanded dot where each entry carries its extracted
    complex base (bw for weights, bx for activations). *)
Fixpoint cbase_expanded_dot (bw bx : cbase) (ws xs : list Z) : cbase :=
  match ws, xs with
  | w :: wr, x :: xr =>
      cb_add (cb_mul (cb_scale bw w) (cb_scale bx x))
             (cbase_expanded_dot bw bx wr xr)
  | _, _ => cb_zero
  end.

Lemma cb_mul_scale_both : forall bw bx w x,
  cb_mul (cb_scale bw w) (cb_scale bx x) = cb_scale (cb_mul bw bx) (w * x).
Proof.
  intros [wr wi] [xr xi] w x; unfold cb_mul, cb_scale; simpl; f_equal; lia.
Qed.

(** Main Factorization Theorem (per-row / per-tensor extracted base):
    Pulling the complex bases (bw, bx) completely outside the dense loop
    produces the EXACT same result as multiplying bases at every element. *)
Theorem extracted_base_dot_factors : forall bw bx ws xs,
  cbase_expanded_dot bw bx ws xs = cb_scale (cb_mul bw bx) (dense_dot ws xs).
Proof.
  intros bw bx ws.
  induction ws as [|w wr IH]; intros [|x xr]; simpl.
  - symmetry; apply cb_scale_zero.
  - symmetry; apply cb_scale_zero.
  - symmetry; apply cb_scale_zero.
  - rewrite IH.
    rewrite cb_mul_scale_both.
    symmetry; apply cb_scale_add.
Qed.

(** Same factorization for SBP's sign-mirror dense dot (SBP4 / SBP8 / SBP16). *)
Definition sbp_factored_dot (f : sbp_kfmt) (bw bx : cbase) (ws xs : list Z) : cbase :=
  cb_scale (cb_mul bw bx) (sbp_dense_dot f ws xs).

Theorem sbp_factored_dot_sbp4_matches_sbp8_one : forall bw bx,
  sbp_factored_dot kfmt_sbp4 bw bx [kf_one kfmt_sbp4] [kf_one kfmt_sbp4] =
  sbp_factored_dot kfmt_sbp8 bw bx [kf_one kfmt_sbp8] [kf_one kfmt_sbp8].
Proof.
  intros bw bx; unfold sbp_factored_dot; simpl.
  replace (kf_msb kfmt_sbp4 <=? kf_one kfmt_sbp4) with true by reflexivity.
  replace (kf_msb kfmt_sbp8 <=? kf_one kfmt_sbp8) with true by reflexivity.
  simpl; f_equal; lia.
Qed.

(* ========================================================================= *)
(* 3. Block-Factored Base Separation (SBP4 Superblocks + Row/Tensor Unify)   *)
(* ========================================================================= *)

Record cblk : Type := mk_cblk {
  blk_base : cbase;
  blk_data : list Z
}.

Fixpoint block_dot_factored (wblks xblks : list cblk) : cbase :=
  match wblks, xblks with
  | wb :: wr, xb :: xr =>
      cb_add (cb_scale (cb_mul (blk_base wb) (blk_base xb))
                       (dense_dot (blk_data wb) (blk_data xb)))
             (block_dot_factored wr xr)
  | _, _ => cb_zero
  end.

Lemma dense_dot_app : forall w1 w2 x1 x2,
  List.length w1 = List.length x1 ->
  dense_dot (w1 ++ w2) (x1 ++ x2) = dense_dot w1 x1 + dense_dot w2 x2.
Proof.
  induction w1 as [|w wr IH]; intros w2 [|x xr] x2 Hlen; simpl in *; try lia.
  rewrite IH by lia; lia.
Qed.

(** When all blocks share one row/tensor base (bw, bx), block-factored dot
    collapses identically to a single row/tensor complex-base multiplication. *)
Theorem block_dot_single_base_collapses : forall bw bx ws xs,
  List.length ws = List.length xs ->
  Forall2 (fun w x => List.length w = List.length x) ws xs ->
  block_dot_factored (map (mk_cblk bw) ws) (map (mk_cblk bx) xs) =
  cb_scale (cb_mul bw bx) (dense_dot (concat ws) (concat xs)).
Proof.
  intros bw bx ws xs Hlen Hpair.
  induction Hpair as [|w x wr xr Hwl Hrest IH]; simpl.
  - symmetry; apply cb_scale_zero.
  - rewrite IH by (simpl in Hlen; lia).
    rewrite dense_dot_app by exact Hwl.
    rewrite cb_scale_add.
    reflexivity.
Qed.

(* ========================================================================= *)
(* 4. Base Composition Bridge to N06_RebaseLine (Arbitrary Base Ratio)       *)
(* ========================================================================= *)

(** Combining extracted SBP L_beta bases outside the dense loop obeys the
    exact commutative group laws of [N06_RebaseLine]. *)
Theorem extracted_sbp_base_compose_laws : forall Mb b1 b2 b3,
  k_rebase_compose Mb b1 b2 = k_rebase_compose Mb b2 b1 /\
  k_rebase_compose Mb (k_rebase_compose Mb b1 b2) b3 =
    k_rebase_compose Mb b1 (k_rebase_compose Mb b2 b3) /\
  k_rebase_compose Mb b1 Mb = b1 /\
  k_rebase_ratio Mb (k_rebase_compose Mb b1 b2) b2 = b1.
Proof.
  intros Mb b1 b2 b3.
  pose proof (k_rebase_laws Mb b1 b2 b3) as [H1 [H2 [H3 [H4 _]]]].
  auto.
Qed.

(* ========================================================================= *)
(* 5. Concrete Verification Tests (vm_compute)                               *)
(* ========================================================================= *)

Example test_extracted_complex_base_factor :
  let bw := mk_cbase 3 4 in
  let bx := mk_cbase 2 (-1) in
  let ws := [5; -2; 7; 1] in
  let xs := [3; 4; -1; 2] in
  cbase_expanded_dot bw bx ws xs = cb_scale (cb_mul bw bx) (dense_dot ws xs) /\
  cb_mul bw bx = mk_cbase 10 5 /\
  dense_dot ws xs = 2 /\
  cb_scale (cb_mul bw bx) (dense_dot ws xs) = mk_cbase 20 10.
Proof.
  vm_compute; repeat split; reflexivity.
Qed.

Example test_block_factored_complex_bases :
  let wblks := [mk_cblk (mk_cbase 2 1) [1; 2]; mk_cblk (mk_cbase 0 3) [3; -1]] in
  let xblks := [mk_cblk (mk_cbase 1 1) [4; 5]; mk_cblk (mk_cbase 2 0) [1; 2]] in
  block_dot_factored wblks xblks = mk_cbase 14 48.
Proof.
  vm_compute; reflexivity.
Qed.

Example test_sbp8_sign_mirror_dense_dot :
  let w := [0xC3; 0x3C] in  (* +3, -3 around ONE=0xC0 / mirror 0xFF *)
  let x := [0xC2; 0xC1] in  (* +2, +1 around ONE=0xC0 *)
  sbp_dense_dot kfmt_sbp8 w x = 1.  (* (+5) + (-4) = +1 *)
Proof.
  vm_compute; reflexivity.
Qed.
