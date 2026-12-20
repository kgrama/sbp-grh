(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P110b_PiRothPrefixBridge.v — Unconditional Finite-Prefix Closure
 *   from Tail Diophantine Exponent > 2 to Full [P110_Roth.roth_statement]
 *
 *  Given any irrational [alpha] and any tail bound [forall nu > 2, exists Q, ...]
 *  (such as OpenAI's [PiExponent.lean] bound for [PI]), constructs a positive
 *  lower bound over the finite prefix [1 <= q < Q] via [archimed] and discharges
 *  [P110_Roth.roth_statement alpha].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Reals Rpower Lra Lia.
From SBP Require Import P110_Roth.

Open Scope R_scope.

Definition is_irrational (x : R) : Prop :=
  forall (p : Z) (q : nat), (1 <= q)%nat -> x <> IZR p / INR q.

Lemma exists_min_dist_at_q : forall (alpha : R) (q : nat),
  is_irrational alpha ->
  (1 <= q)%nat ->
  exists d_q : R, 0 < d_q /\
    forall p : Z, d_q <= Rabs (alpha - IZR p / INR q).
Proof.
  intros alpha q Hirr Hq.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  destruct (archimed (alpha * INR q)) as [Hup1 Hup2].
  set (m := (up (alpha * INR q) - 1)%Z).
  assert (Hm_le : IZR m <= alpha * INR q).
  { unfold m. rewrite minus_IZR. simpl. lra. }
  assert (Hm1_gt : alpha * INR q < IZR (m + 1)).
  { unfold m. replace (up (alpha * INR q) - 1 + 1)%Z with (up (alpha * INR q)) by lia. exact Hup1. }
  set (dm := Rabs (alpha - IZR m / INR q)).
  set (dm1 := Rabs (alpha - IZR (m + 1) / INR q)).
  assert (Hdm_pos : 0 < dm).
  { unfold dm. apply Rabs_pos_lt. intro Heq.
    apply (Hirr m q Hq). lra. }
  assert (Hdm1_pos : 0 < dm1).
  { unfold dm1. apply Rabs_pos_lt. intro Heq.
    apply (Hirr (m + 1)%Z q Hq). lra. }
  exists (Rmin dm dm1). split; [apply Rmin_pos; assumption |].
  intro p.
  destruct (Z_le_gt_dec p m) as [Hp_le | Hp_gt].
  - assert (HIp : IZR p <= IZR m) by (apply IZR_le; exact Hp_le).
    assert (Hfrac_le : IZR p / INR q <= IZR m / INR q).
    { unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hq_pos | exact HIp]. }
    assert (Hm_div : IZR m / INR q <= alpha).
    { apply (Rmult_le_reg_r (INR q) _ _ Hq_pos). unfold Rdiv.
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact Hm_le. }
    apply Rle_trans with dm; [apply Rmin_l |].
    unfold dm.
    rewrite (Rabs_pos_eq (alpha - IZR m / INR q)) by lra.
    rewrite (Rabs_pos_eq (alpha - IZR p / INR q)) by lra.
    lra.
  - assert (Hp1 : (m + 1 <= p)%Z) by lia.
    assert (HIp1 : IZR (m + 1) <= IZR p) by (apply IZR_le; exact Hp1).
    assert (Hfrac_le : IZR (m + 1) / INR q <= IZR p / INR q).
    { unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hq_pos | exact HIp1]. }
    assert (Hm1_div : alpha < IZR (m + 1) / INR q).
    { apply (Rmult_lt_reg_r (INR q) _ _ Hq_pos). unfold Rdiv.
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact Hm1_gt. }
    apply Rle_trans with dm1; [apply Rmin_r |].
    unfold dm1.
    rewrite Rabs_left by lra.
    rewrite Rabs_left by lra.
    lra.
Qed.

Lemma exists_prefix_pos_const : forall (alpha eps : R) (Q : nat),
  is_irrational alpha ->
  0 < eps ->
  exists C_pre : R, 0 < C_pre /\
    forall (p : Z) (q : nat),
      (1 <= q < Q)%nat ->
      C_pre / Rpower (INR q) (2 + eps) <= Rabs (alpha - IZR p / INR q).
Proof.
  intros alpha eps Q Hirr Heps.
  induction Q as [| Q' [C' [HC'pos HC']]].
  - exists 1. split; [lra |]. intros p q Hq. lia.
  - destruct Q' as [| q0].
    + exists 1. split; [lra |]. intros p q Hq. lia.
    + destruct (exists_min_dist_at_q alpha (S q0) Hirr ltac:(lia)) as [dq [Hdq_pos Hdq]].
      assert (Hpow_pos : 0 < Rpower (INR (S q0)) (2 + eps)) by (unfold Rpower; apply exp_pos).
      exists (Rmin C' (dq * Rpower (INR (S q0)) (2 + eps))).
      split.
      * apply Rmin_pos; [exact HC'pos | apply Rmult_lt_0_compat; assumption].
      * intros p q [Hq1 Hq_lt].
        destruct (Nat.eq_dec q (S q0)) as [-> | Hne].
        -- apply Rle_trans with (dq * Rpower (INR (S q0)) (2 + eps) / Rpower (INR (S q0)) (2 + eps)).
           ++ unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hpow_pos | apply Rmin_r].
           ++ replace (dq * Rpower (INR (S q0)) (2 + eps) / Rpower (INR (S q0)) (2 + eps))
                with dq by (field; lra).
              apply Hdq.
        -- apply Rle_trans with (C' / Rpower (INR q) (2 + eps)).
           ++ assert (Hpq : 0 < Rpower (INR q) (2 + eps)) by (unfold Rpower; apply exp_pos).
              unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hpq | apply Rmin_l].
           ++ apply HC'. lia.
Qed.

Theorem irrational_tail_implies_roth_statement : forall (alpha : R),
  is_irrational alpha ->
  (forall nu : R, 2 < nu ->
     exists Q : nat, (2 <= Q)%nat /\
       forall (p : Z) (q : nat), (Q <= q)%nat ->
         Rpower (INR q) (- nu) <= Rabs (alpha - IZR p / INR q)) ->
  roth_statement alpha.
Proof.
  intros alpha Hirr Htail eps Heps.
  destruct (Htail (2 + eps) ltac:(lra)) as [Q [HQ Htail_bd]].
  destruct (exists_prefix_pos_const alpha eps Q Hirr Heps) as [C_pre [HCpre_pos HCpre]].
  exists (Rmin 1 C_pre). split; [apply Rmin_pos; lra |].
  intros p q Hq Hne.
  assert (Hpow_pos : 0 < Rpower (INR q) (2 + eps)) by (unfold Rpower; apply exp_pos).
  destruct (le_lt_dec Q q) as [Hbig | Hsmall].
  - apply Rle_trans with (1 / Rpower (INR q) (2 + eps)).
    + unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hpow_pos | apply Rmin_l].
    + replace (1 / Rpower (INR q) (2 + eps)) with (Rpower (INR q) (- (2 + eps))).
      * apply Htail_bd. exact Hbig.
      * unfold Rdiv, Rpower. rewrite Rmult_1_l, <- exp_Ropp. f_equal. ring.
  - apply Rle_trans with (C_pre / Rpower (INR q) (2 + eps)).
    + unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hpow_pos | apply Rmin_r].
    + apply HCpre. lia.
Qed.

Theorem tail_implies_irrational : forall (alpha : R),
  (forall nu : R, 2 < nu ->
     exists Q : nat, (2 <= Q)%nat /\
       forall (p : Z) (q : nat), (Q <= q)%nat ->
         Rpower (INR q) (- nu) <= Rabs (alpha - IZR p / INR q)) ->
  is_irrational alpha.
Proof.
  intros alpha Htail p q Hq Heq.
  destruct (Htail 3 ltac:(lra)) as [Q [HQ Hbd]].
  set (k := S Q); set (p' := (Z.of_nat k * p)%Z); set (q' := (k * q)%nat).
  assert (Hq'_ge : (Q <= q')%nat) by (unfold q', k; nia).
  pose proof (Hbd p' q' Hq'_ge) as Hle.
  assert (Heq' : alpha = IZR p' / INR q').
  { unfold p', q'. rewrite mult_IZR, mult_INR, <- INR_IZR_INZ.
    assert (Hk0 : 0 < INR k) by (apply lt_0_INR; unfold k; lia).
    assert (Hq0 : 0 < INR q) by (apply lt_0_INR; exact Hq).
    rewrite Heq; field; split; lra. }
  rewrite Heq', Rminus_diag_eq, Rabs_R0 in Hle by reflexivity.
  unfold Rpower in Hle; match type of Hle with exp ?X <= 0 => pose proof (exp_pos X) end; lra.
Qed.

Theorem tail_implies_roth_statement : forall (alpha : R),
  (forall nu : R, 2 < nu ->
     exists Q : nat, (2 <= Q)%nat /\
       forall (p : Z) (q : nat), (Q <= q)%nat ->
         Rpower (INR q) (- nu) <= Rabs (alpha - IZR p / INR q)) ->
  roth_statement alpha.
Proof.
  intros alpha Htail.
  exact (irrational_tail_implies_roth_statement alpha (tail_implies_irrational alpha Htail) Htail).
Qed.
