(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116q_MatrixMultOpenProblemsBorderRank.v — Border Rank vs. Exact Tensor
 *   Rank (2x2 upper-triangular Toeplitz map: border rank <= 2 via
 *   (a0 + eps*a1)(b0 + eps*b1) - a0*b0, exact rank = 3).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Rpower Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P116n_MatrixMultiplication.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 3. BORDER RANK VS. EXACT TENSOR RANK (2x2 UPPER-TRIANGULAR TOEPLITZ)      *)
(** ========================================================================= *)

Definition toeplitz2_eval (a0 a1 b0 b1 : R) : R * R :=
  (a0 * b0, a0 * b1 + a1 * b0).

Record Toeplitz2Term : Type := mk_t2_term {
  t2_u0 : R; t2_u1 : R;
  t2_v0 : R; t2_v1 : R;
  t2_w0 : R; t2_w1 : R
}.

Fixpoint sum_t2_terms (ts : list Toeplitz2Term) (a0 a1 b0 b1 : R) : R * R :=
  match ts with
  | [] => (0, 0)
  | t :: rest =>
      let p := (t2_u0 t * a0 + t2_u1 t * a1) * (t2_v0 t * b0 + t2_v1 t * b1) in
      let (r0, r1) := sum_t2_terms rest a0 a1 b0 b1 in
      (t2_w0 t * p + r0, t2_w1 t * p + r1)
  end.

Definition toeplitz2_rank_le (r : nat) : Prop :=
  exists ts : list Toeplitz2Term,
    length ts = r /\
    forall a0 a1 b0 b1 : R, sum_t2_terms ts a0 a1 b0 b1 = toeplitz2_eval a0 a1 b0 b1.

Definition toeplitz2_border_rank_le (r : nat) : Prop :=
  exists E1 E2 : R -> R -> R -> R -> R,
    forall eps : R, 0 < eps ->
      exists ts : list Toeplitz2Term,
        length ts = r /\
        forall a0 a1 b0 b1 : R,
          sum_t2_terms ts a0 a1 b0 b1 =
          (a0 * b0 + eps * E1 a0 a1 b0 b1, a0 * b1 + a1 * b0 + eps * E2 a0 a1 b0 b1).

Theorem toeplitz2_border_rank_le_2 : toeplitz2_border_rank_le 2%nat.
Proof.
  exists (fun _ _ _ _ => 0), (fun _ a1 _ b1 => a1 * b1).
  intros eps Heps.
  exists [ mk_t2_term 1 eps 1 eps 0 (/ eps);
           mk_t2_term 1 0   1 0   1 (- / eps) ].
  split; [reflexivity |].
  intros a0 a1 b0 b1. cbn [sum_t2_terms t2_u0 t2_u1 t2_v0 t2_v1 t2_w0 t2_w1].
  f_equal; field; lra.
Qed.

Theorem toeplitz2_exact_rank_le_3 : toeplitz2_rank_le 3%nat.
Proof.
  exists [ mk_t2_term 1 0 1 0 1 0;
           mk_t2_term 1 0 0 1 0 1;
           mk_t2_term 0 1 1 0 0 1 ].
  split; [reflexivity |].
  intros a0 a1 b0 b1. cbn [sum_t2_terms t2_u0 t2_u1 t2_v0 t2_v1 t2_w0 t2_w1].
  unfold toeplitz2_eval. f_equal; ring.
Qed.

Theorem toeplitz2_exact_rank_gt_2 : ~ toeplitz2_rank_le 2%nat.
Proof.
  intros [ts [Hlen Heq]].
  destruct ts as [| t1 [| t2 [| t3 rest]]]; cbn [length] in Hlen; try discriminate.
  assert (H00_1 : fst (sum_t2_terms [t1; t2] 1 0 1 0) = 1)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H01_1 : fst (sum_t2_terms [t1; t2] 1 0 0 1) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H01_2 : snd (sum_t2_terms [t1; t2] 1 0 0 1) = 1)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [snd]; ring).
  assert (H10_1 : fst (sum_t2_terms [t1; t2] 0 1 1 0) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H10_2 : snd (sum_t2_terms [t1; t2] 0 1 1 0) = 1)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [snd]; ring).
  assert (H11_1 : fst (sum_t2_terms [t1; t2] 0 1 0 1) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H11_2 : snd (sum_t2_terms [t1; t2] 0 1 0 1) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [snd]; ring).
  cbn [sum_t2_terms fst snd] in H00_1, H01_1, H01_2, H10_1, H10_2, H11_1, H11_2.
  destruct t1 as [u10 u11 v10 v11 w10 w11].
  destruct t2 as [u20 u21 v20 v21 w20 w21].
  cbn [t2_u0 t2_u1 t2_v0 t2_v1 t2_w0 t2_w1] in *.
  set (x1 := u10 * v10). set (y1 := u10 * v11). set (z1 := u11 * v10). set (q1 := u11 * v11).
  set (x2 := u20 * v20). set (y2 := u20 * v21). set (z2 := u21 * v20). set (q2 := u21 * v21).
  assert (Hdet1 : x1 * q1 - y1 * z1 = 0) by (unfold x1, y1, z1, q1; ring).
  assert (Hdet2 : x2 * q2 - y2 * z2 = 0) by (unfold x2, y2, z2, q2; ring).
  assert (Hx : w10 * x1 + w20 * x2 = 1) by (unfold x1, x2; nra).
  assert (Hy : w10 * y1 + w20 * y2 = 0) by (unfold y1, y2; nra).
  assert (Hy' : w11 * y1 + w21 * y2 = 1) by (unfold y1, y2; nra).
  assert (Hz : w10 * z1 + w20 * z2 = 0) by (unfold z1, z2; nra).
  assert (Hz' : w11 * z1 + w21 * z2 = 1) by (unfold z1, z2; nra).
  assert (Hq : w10 * q1 + w20 * q2 = 0) by (unfold q1, q2; nra).
  assert (Hq' : w11 * q1 + w21 * q2 = 0) by (unfold q1, q2; nra).
  set (D := w10 * w21 - w20 * w11).
  assert (Hcram : forall a1 a2 c1 c2,
    w10 * a1 + w20 * a2 = c1 -> w11 * a1 + w21 * a2 = c2 ->
    D * a1 = w21 * c1 - w20 * c2 /\ D * a2 = w10 * c2 - w11 * c1).
  { intros a1 a2 c1 c2 H1 H2. rewrite <- H1, <- H2. unfold D. split; ring. }
  destruct (Hcram y1 y2 0 1 Hy Hy') as [Hy1_eq Hy2_eq].
  destruct (Hcram z1 z2 0 1 Hz Hz') as [Hz1_eq Hz2_eq].
  destruct (Hcram q1 q2 0 0 Hq Hq') as [Hq1_eq Hq2_eq].
  assert (Hw20_0 : w20 = 0).
  { assert (Hsq : D * D * (x1 * q1 - y1 * z1) = 0) by (rewrite Hdet1; ring).
    replace (D * D * (x1 * q1 - y1 * z1)) with (x1 * (D * (D * q1)) - (D * y1) * (D * z1))
      in Hsq by ring.
    rewrite Hq1_eq, Hy1_eq, Hz1_eq in Hsq.
    assert (Hwsq : w20 * w20 = 0) by lra.
    nra. }
  assert (Hw10_0 : w10 = 0).
  { assert (Hsq : D * D * (x2 * q2 - y2 * z2) = 0) by (rewrite Hdet2; ring).
    replace (D * D * (x2 * q2 - y2 * z2)) with (x2 * (D * (D * q2)) - (D * y2) * (D * z2))
      in Hsq by ring.
    rewrite Hq2_eq, Hy2_eq, Hz2_eq in Hsq.
    assert (Hwsq : w10 * w10 = 0) by lra.
    nra. }
  rewrite Hw10_0, Hw20_0 in Hx. lra.
Qed.

Definition border_rank_gap_conjecture : Prop :=
  toeplitz2_border_rank_le 2%nat /\ ~ toeplitz2_rank_le 2%nat /\ toeplitz2_rank_le 3%nat.

Theorem toeplitz2_gap_witnessed : border_rank_gap_conjecture.
Proof.
  exact (conj toeplitz2_border_rank_le_2 (conj toeplitz2_exact_rank_gt_2 toeplitz2_exact_rank_le_3)).
Qed.

Definition border_rank_polyhedron (r_border r_exact : R) : list HalfSpace :=
  [ mk_halfspace [1; -1] 0; mk_halfspace [1; 0] r_border; mk_halfspace [- 1; 0] (- r_border);
    mk_halfspace [0; 1] r_exact; mk_halfspace [0; - 1] (- r_exact) ].

Theorem border_rank_polyhedron_feasible_iff : forall r_border r_exact : R,
  (exists u v, in_polyhedron (border_rank_polyhedron r_border r_exact) [u; v]) <->
  r_border <= r_exact.
Proof.
  intros r_border r_exact. split.
  - intros [u [v Hp]]. unfold in_polyhedron, border_rank_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 Hp3]; subst.
    inversion Hp3 as [| ? ? H4 Hp4]; subst.
    inversion Hp4 as [| ? ? H5 _]; subst.
    unfold in_halfspace in H1, H2, H3, H4, H5;
      cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4, H5. lra.
  - intros Hle. exists r_border, r_exact.
    unfold in_polyhedron, border_rank_polyhedron.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil.
Qed.
