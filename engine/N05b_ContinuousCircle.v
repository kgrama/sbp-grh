(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N05b_ContinuousCircle.v — Global Homeomorphism (0, 1) <-> R,
    Continuous Rebase & Compact Circle Closure RP^1 ~= S^1.

    Continuation of [N05a_ContinuousCore] (Sections 5-7 of N05_ContinuousLine).
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Ranalysis1.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps
                        P00F_TwoReadings N01_SignMirrorLine N05a_ContinuousCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 5. GLOBAL HOMEOMORPHISM (0, 1) <-> R ACROSS THE CONTINUOUS SIGN MIRROR    *)
(** ========================================================================= *)

Definition u_to_R (u : R) : R :=
  if Rlt_dec u (1 / 2) then (u - 1 / 2) / u else (u - 1 / 2) / (1 - u).

Definition R_to_u (y : R) : R :=
  if Rlt_dec y 0 then 1 / (2 * (1 - y)) else (y + 1 / 2) / (y + 1).

(** Anchor values: sign mirror -> 0, positive mirror -> +1, negative mirror -> -1. *)
Theorem u_to_R_anchors :
  u_to_R u_sign_mirror = 0 /\
  u_to_R u_pos_one = 1 /\
  u_to_R u_neg_one = -1.
Proof.
  unfold u_to_R, u_sign_mirror, u_pos_one, u_neg_one.
  repeat split; destruct (Rlt_dec _ (1 / 2)); try lra; field.
Qed.

Theorem u_to_R_sign : forall u,
  in_unit_open u ->
  (u < 1 / 2 -> u_to_R u < 0) /\
  (u = 1 / 2 -> u_to_R u = 0) /\
  (1 / 2 < u -> 0 < u_to_R u).
Proof.
  intros u [H0 H1]. unfold u_to_R. repeat split; intros H.
  - destruct (Rlt_dec u (1 / 2)); [| lra].
    apply Ropp_lt_cancel. rewrite Ropp_0.
    replace (- ((u - 1 / 2) / u)) with ((1 / 2 - u) / u) by (field; lra).
    apply Rdiv_lt_0_compat; lra.
  - subst. destruct (Rlt_dec (1 / 2) (1 / 2)); [lra | field].
  - destruct (Rlt_dec u (1 / 2)); [lra |].
    apply Rdiv_lt_0_compat; lra.
Qed.

(** Exact algebraic symmetries of the continuous Klein four-group under u_to_R. *)
Theorem u_to_R_not_sign : forall u,
  in_unit_open u -> u_to_R (u_not_sign u) = - u_to_R u.
Proof.
  intros u [H0 H1]. unfold u_to_R, u_not_sign.
  destruct (Rlt_dec (1 - u) (1 / 2)); destruct (Rlt_dec u (1 / 2));
    try lra; try (field; lra).
  assert (Hu : u = 1 / 2) by lra. subst. field.
Qed.

Theorem u_to_R_not_mult : forall u,
  in_unit_open u -> u <> 1 / 2 -> u_to_R (u_not_mult u) = / u_to_R u.
Proof.
  intros u [H0 H1] Hne. unfold u_to_R, u_not_mult.
  destruct (Rlt_dec u (1 / 2)); destruct (Rlt_dec _ (1 / 2));
    try lra; field; lra.
Qed.

Theorem u_to_R_not_msb : forall u,
  in_unit_open u -> u <> 1 / 2 -> u_to_R (u_not_msb u) = - / u_to_R u.
Proof.
  intros u Hu Hne.
  destruct (u_klein_four_group u Hu Hne) as [_ [_ [_ [Hsm _]]]].
  rewrite <- Hsm.
  destruct (u_not_mult_preserves_open_nonzero u Hu Hne) as [Hm _].
  rewrite u_to_R_not_sign by exact Hm.
  rewrite u_to_R_not_mult by assumption.
  reflexivity.
Qed.

(** Exact global bijection (0, 1) <-> R. *)
Theorem R_to_u_in_open : forall y, in_unit_open (R_to_u y).
Proof.
  intros y. unfold in_unit_open, R_to_u.
  destruct (Rlt_dec y 0) as [Hneg | Hnn].
  - split.
    + apply Rdiv_lt_0_compat; lra.
    + apply (Rmult_lt_reg_r (2 * (1 - y))); [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
  - split.
    + apply Rdiv_lt_0_compat; lra.
    + apply (Rmult_lt_reg_r (y + 1)); [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
Qed.

Theorem u_to_R_R_to_u : forall y, u_to_R (R_to_u y) = y.
Proof.
  intros y. unfold u_to_R, R_to_u.
  destruct (Rlt_dec y 0) as [Hneg | Hnn].
  - destruct (Rlt_dec (1 / (2 * (1 - y))) (1 / 2)) as [Hlt | Hge].
    + field. lra.
    + exfalso. apply Hge.
      apply (Rmult_lt_reg_r (2 * (1 - y))); [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
  - destruct (Rlt_dec ((y + 1 / 2) / (y + 1)) (1 / 2)) as [Hlt | Hge].
    + exfalso.
      assert (H1 : 1 / 2 <= (y + 1 / 2) / (y + 1)).
      { apply (Rmult_le_reg_r (y + 1)); [lra |].
        replace ((y + 1 / 2) / (y + 1) * (y + 1)) with (y + 1 / 2) by (field; lra). lra. }
      lra.
    + field. lra.
Qed.

Theorem R_to_u_u_to_R : forall u,
  in_unit_open u -> R_to_u (u_to_R u) = u.
Proof.
  intros u [H0 H1]. unfold R_to_u, u_to_R.
  destruct (Rlt_dec u (1 / 2)) as [Hlt | Hge].
  - destruct (Rlt_dec ((u - 1 / 2) / u) 0) as [Hneg | Hnn].
    + field. lra.
    + exfalso. apply Hnn.
      apply Ropp_lt_cancel. rewrite Ropp_0.
      replace (- ((u - 1 / 2) / u)) with ((1 / 2 - u) / u) by (field; lra).
      apply Rdiv_lt_0_compat; lra.
  - destruct (Rlt_dec ((u - 1 / 2) / (1 - u)) 0) as [Hneg | Hnn].
    + exfalso.
      assert (Hnn' : 0 <= (u - 1 / 2) / (1 - u)).
      { unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
      lra.
    + field. lra.
Qed.

(** Strict monotonicity in both directions (order isomorphism (0, 1) <-> R). *)
Theorem u_to_R_strict_mono : forall u1 u2,
  in_unit_open u1 -> in_unit_open u2 -> u1 < u2 ->
  u_to_R u1 < u_to_R u2.
Proof.
  intros u1 u2 [H10 H11] [H20 H21] Hlt.
  unfold u_to_R.
  destruct (Rlt_dec u1 (1 / 2)); destruct (Rlt_dec u2 (1 / 2)).
  - apply (Rmult_lt_reg_r (u1 * u2)); [nra |].
    replace ((u1 - 1 / 2) / u1 * (u1 * u2)) with ((u1 - 1 / 2) * u2) by (field; lra).
    replace ((u2 - 1 / 2) / u2 * (u1 * u2)) with ((u2 - 1 / 2) * u1) by (field; lra).
    nra.
  - apply Rlt_le_trans with 0.
    + apply Ropp_lt_cancel. rewrite Ropp_0.
      replace (- ((u1 - 1 / 2) / u1)) with ((1 / 2 - u1) / u1) by (field; lra).
      apply Rdiv_lt_0_compat; lra.
    + unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
  - lra.
  - apply (Rmult_lt_reg_r ((1 - u1) * (1 - u2))); [nra |].
    replace ((u1 - 1 / 2) / (1 - u1) * ((1 - u1) * (1 - u2)))
      with ((u1 - 1 / 2) * (1 - u2)) by (field; lra).
    replace ((u2 - 1 / 2) / (1 - u2) * ((1 - u1) * (1 - u2)))
      with ((u2 - 1 / 2) * (1 - u1)) by (field; lra).
    nra.
Qed.

Theorem R_to_u_strict_mono : forall y1 y2,
  y1 < y2 -> R_to_u y1 < R_to_u y2.
Proof.
  intros y1 y2 Hlt.
  destruct (Rtotal_order (R_to_u y1) (R_to_u y2)) as [H | [Heq | Hgt]].
  - exact H.
  - exfalso.
    assert (Hy : u_to_R (R_to_u y1) = u_to_R (R_to_u y2)) by (rewrite Heq; reflexivity).
    rewrite !u_to_R_R_to_u in Hy. lra.
  - exfalso.
    pose proof (u_to_R_strict_mono _ _ (R_to_u_in_open y2) (R_to_u_in_open y1) Hgt) as Hc.
    rewrite !u_to_R_R_to_u in Hc. lra.
Qed.

(** Continuity of u_to_R at EVERY point u in (0, 1), including across u = 1/2. *)
Theorem u_to_R_continuous : forall u,
  in_unit_open u -> continuity_pt u_to_R u.
Proof.
  intros u [H0 H1] eps Heps.
  destruct (Rtotal_order u (1 / 2)) as [Hlt | [Heq | Hgt]].
  - (* Negative half: u in (0, 1/2) *)
    set (d1 := Rmin (u / 2) (1 / 2 - u)).
    set (d2 := eps * u * u).
    exists (Rmin d1 d2). split.
    + unfold d1, d2. apply Rmin_pos; [apply Rmin_pos; lra |].
      apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; lra.
    + intros x [_ Hdist]. unfold dist in *; simpl in *; unfold R_dist in *.
      assert (Hd1 : Rabs (x - u) < d1) by (eapply Rlt_le_trans; [exact Hdist | apply Rmin_l]).
      assert (Hd2 : Rabs (x - u) < d2) by (eapply Rlt_le_trans; [exact Hdist | apply Rmin_r]).
      assert (Hlo : Rabs (x - u) < u / 2) by (eapply Rlt_le_trans; [exact Hd1 | apply Rmin_l]).
      assert (Hhi : Rabs (x - u) < 1 / 2 - u) by (eapply Rlt_le_trans; [exact Hd1 | apply Rmin_r]).
      apply Rabs_def2 in Hlo. apply Rabs_def2 in Hhi.
      assert (Hx_lo : u / 2 < x) by lra.
      assert (Hx_hi : x < 1 / 2) by lra.
      unfold u_to_R.
      destruct (Rlt_dec x (1 / 2)); destruct (Rlt_dec u (1 / 2)); try lra.
      replace ((x - 1 / 2) / x - (u - 1 / 2) / u)
        with ((x - u) / (2 * x * u)) by (field; lra).
      rewrite Rabs_div_pos by nra.
      apply (Rmult_lt_reg_r (2 * x * u)); [nra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by nra. rewrite Rmult_1_r.
      unfold d2 in Hd2.
      assert (Hmul : eps * (u * u) < eps * (2 * x * u)) by (apply Rmult_lt_compat_l; [lra | nra]).
      lra.
  - (* On the continuous sign mirror: u = 1/2 *)
    subst u.
    exists (Rmin (1 / 4) (eps / 4)). split.
    + apply Rmin_pos; lra.
    + intros x [_ Hdist]. unfold dist in *; simpl in *; unfold R_dist in *.
      assert (Hd1 : Rabs (x - 1 / 2) < 1 / 4)
        by (eapply Rlt_le_trans; [exact Hdist | apply Rmin_l]).
      assert (Hdx : Rabs (x - 1 / 2) < eps / 4)
        by (eapply Rlt_le_trans; [exact Hdist | apply Rmin_r]).
      apply Rabs_def2 in Hd1.
      assert (Hx_lo : 1 / 4 < x) by lra.
      assert (Hx_hi : x < 3 / 4) by lra.
      unfold u_to_R.
      destruct (Rlt_dec (1 / 2) (1 / 2)); [lra |].
      replace ((1 / 2 - 1 / 2) / (1 - 1 / 2)) with 0 by field.
      rewrite Rminus_0_r.
      destruct (Rlt_dec x (1 / 2)).
      * rewrite Rabs_div_pos by lra.
        apply (Rmult_lt_reg_r x); [lra |].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
      * rewrite Rabs_div_pos by lra.
        apply (Rmult_lt_reg_r (1 - x)); [lra |].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
  - (* Positive half: u in (1/2, 1) *)
    set (d1 := Rmin ((1 - u) / 2) (u - 1 / 2)).
    set (d2 := eps * (1 - u) * (1 - u)).
    exists (Rmin d1 d2). split.
    + unfold d1, d2. apply Rmin_pos; [apply Rmin_pos; lra |].
      apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; lra.
    + intros x [_ Hdist]. unfold dist in *; simpl in *; unfold R_dist in *.
      assert (Hd1 : Rabs (x - u) < d1) by (eapply Rlt_le_trans; [exact Hdist | apply Rmin_l]).
      assert (Hd2 : Rabs (x - u) < d2) by (eapply Rlt_le_trans; [exact Hdist | apply Rmin_r]).
      assert (Hhi : Rabs (x - u) < (1 - u) / 2) by (eapply Rlt_le_trans; [exact Hd1 | apply Rmin_l]).
      assert (Hlo : Rabs (x - u) < u - 1 / 2) by (eapply Rlt_le_trans; [exact Hd1 | apply Rmin_r]).
      apply Rabs_def2 in Hlo. apply Rabs_def2 in Hhi.
      assert (Hx_lo : 1 / 2 < x) by lra.
      assert (Hx_hi : (1 - u) / 2 < 1 - x) by lra.
      unfold u_to_R.
      destruct (Rlt_dec x (1 / 2)); destruct (Rlt_dec u (1 / 2)); try lra.
      replace ((x - 1 / 2) / (1 - x) - (u - 1 / 2) / (1 - u))
        with ((x - u) / (2 * (1 - x) * (1 - u))) by (field; lra).
      rewrite Rabs_div_pos by nra.
      apply (Rmult_lt_reg_r (2 * (1 - x) * (1 - u))); [nra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by nra. rewrite Rmult_1_r.
      unfold d2 in Hd2.
      assert (Hmul : eps * ((1 - u) * (1 - u)) < eps * (2 * (1 - x) * (1 - u)))
        by (apply Rmult_lt_compat_l; [lra | nra]).
      lra.
Qed.

(** Global Lipschitz bound: |R_to_u x - R_to_u y| <= (1/2) * |x - y| on all R,
    which immediately implies uniform continuity of R_to_u everywhere. *)
Theorem R_to_u_lipschitz : forall x y,
  Rabs (R_to_u x - R_to_u y) <= (1 / 2) * Rabs (x - y).
Proof.
  intros x y.
  assert (Hneg_lip : forall a b, a <= 0 -> b <= 0 ->
    Rabs (1 / (2 * (1 - a)) - 1 / (2 * (1 - b))) <= (1 / 2) * Rabs (a - b)).
  { intros a b Ha Hb.
    replace (1 / (2 * (1 - a)) - 1 / (2 * (1 - b)))
      with ((a - b) / (2 * (1 - a) * (1 - b))) by (field; lra).
    rewrite Rabs_div_pos by nra.
    apply (Rmult_le_reg_r (2 * (1 - a) * (1 - b))); [nra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by nra. rewrite Rmult_1_r.
    pose proof (Rabs_pos (a - b)).
    assert (Hge1 : 1 <= (1 - a) * (1 - b)) by nra.
    replace (1 * / 2 * Rabs (a - b) * (2 * (1 - a) * (1 - b)))
      with (Rabs (a - b) * ((1 - a) * (1 - b))) by field.
    nra. }
  assert (Hpos_lip : forall a b, 0 <= a -> 0 <= b ->
    Rabs ((a + 1 / 2) / (a + 1) - (b + 1 / 2) / (b + 1)) <= (1 / 2) * Rabs (a - b)).
  { intros a b Ha Hb.
    replace ((a + 1 / 2) / (a + 1) - (b + 1 / 2) / (b + 1))
      with ((a - b) / (2 * (a + 1) * (b + 1))) by (field; lra).
    rewrite Rabs_div_pos by nra.
    apply (Rmult_le_reg_r (2 * (a + 1) * (b + 1))); [nra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by nra. rewrite Rmult_1_r.
    pose proof (Rabs_pos (a - b)).
    assert (Hge1 : 1 <= (a + 1) * (b + 1)) by nra.
    replace (1 * / 2 * Rabs (a - b) * (2 * (a + 1) * (b + 1)))
      with (Rabs (a - b) * ((a + 1) * (b + 1))) by field.
    nra. }
  unfold R_to_u.
  destruct (Rlt_dec x 0); destruct (Rlt_dec y 0).
  - apply Hneg_lip; lra.
  - (* x < 0 <= y: split through 0 where both branches equal 1/2 *)
    replace (1 / (2 * (1 - x)) - (y + 1 / 2) / (y + 1))
      with ((1 / (2 * (1 - x)) - 1 / (2 * (1 - 0))) +
            ((0 + 1 / 2) / (0 + 1) - (y + 1 / 2) / (y + 1))) by (field; lra).
    eapply Rle_trans; [apply Rabs_triang |].
    pose proof (Hneg_lip x 0 ltac:(lra) ltac:(lra)) as H1.
    pose proof (Hpos_lip 0 y ltac:(lra) ltac:(lra)) as H2.
    rewrite (Rabs_left (x - 0)) in H1 by lra.
    rewrite (Rabs_left1 (0 - y)) in H2 by lra.
    rewrite (Rabs_left (x - y)) by lra. lra.
  - (* y < 0 <= x: split through 0 *)
    replace ((x + 1 / 2) / (x + 1) - 1 / (2 * (1 - y)))
      with (((x + 1 / 2) / (x + 1) - (0 + 1 / 2) / (0 + 1)) +
            (1 / (2 * (1 - 0)) - 1 / (2 * (1 - y)))) by (field; lra).
    eapply Rle_trans; [apply Rabs_triang |].
    pose proof (Hpos_lip x 0 ltac:(lra) ltac:(lra)) as H1.
    pose proof (Hneg_lip 0 y ltac:(lra) ltac:(lra)) as H2.
    rewrite (Rabs_pos_eq (x - 0)) in H1 by lra.
    rewrite (Rabs_pos_eq (0 - y)) in H2 by lra.
    rewrite (Rabs_pos_eq (x - y)) by lra. lra.
  - apply Hpos_lip; lra.
Qed.

Theorem R_to_u_continuous : forall y, continuity_pt R_to_u y.
Proof.
  intros y eps Heps.
  exists (2 * eps). split; [lra |].
  intros x [_ Hdist]. unfold dist in *; simpl in *; unfold R_dist in *.
  eapply Rle_lt_trans; [apply R_to_u_lipschitz | lra].
Qed.

(** ========================================================================= *)
(** 6. CONTINUOUS REBASE & VIRTUAL-MIRROR COMMUTATION                         *)
(** ========================================================================= *)

(** Continuous SBP rebase from base lnB_src to base lnB_dst about mirror M:
    scales displacement (x - M) by the exact ratio lnB_src / lnB_dst. *)
Definition crebase (M lnB_src lnB_dst x : R) : R :=
  cline_scale M (lnB_src / lnB_dst) x.

Theorem crebase_mirror_fixed : forall M lnB_src lnB_dst,
  crebase M lnB_src lnB_dst M = M.
Proof. intros. unfold crebase, cline_scale. ring. Qed.

Theorem crebase_id : forall M lnB x,
  0 < lnB -> crebase M lnB lnB x = x.
Proof. intros M lnB x H. unfold crebase, cline_scale. field. lra. Qed.

Theorem crebase_comp : forall M lnB1 lnB2 lnB3 x,
  0 < lnB1 -> 0 < lnB2 -> 0 < lnB3 ->
  crebase M lnB2 lnB3 (crebase M lnB1 lnB2 x) = crebase M lnB1 lnB3 x.
Proof.
  intros M lnB1 lnB2 lnB3 x H1 H2 H3.
  unfold crebase, cline_scale. field. split; lra.
Qed.

Theorem crebase_inv : forall M lnB1 lnB2 x,
  0 < lnB1 -> 0 < lnB2 ->
  crebase M lnB2 lnB1 (crebase M lnB1 lnB2 x) = x.
Proof.
  intros M lnB1 lnB2 x H1 H2.
  rewrite crebase_comp by assumption.
  apply crebase_id; assumption.
Qed.

(** Continuous rebase preserves the mirror-offset algebra (isomorphism). *)
Theorem crebase_add : forall M lnB1 lnB2 x y,
  crebase M lnB1 lnB2 (cline_add M x y) =
  cline_add M (crebase M lnB1 lnB2 x) (crebase M lnB1 lnB2 y).
Proof. intros. unfold crebase. apply cline_scale_distrib. Qed.

(** Virtual-mirror commutation: rebase commutes with reflection across M
    (continuous counterpart of P107a_MirrorPlaneRebase). *)
Theorem crebase_commutes_reflect : forall M lnB1 lnB2 x,
  crebase M lnB1 lnB2 (cline_reflect M x) =
  cline_reflect M (crebase M lnB1 lnB2 x).
Proof. intros. unfold crebase, cline_scale, cline_reflect. ring. Qed.

(** Commutation with the normalized virtual sign mirror u = 1/2 (u_not_sign). *)
Theorem crebase_commutes_u_not_sign : forall lnB1 lnB2 u,
  0 < lnB2 ->
  crebase u_sign_mirror lnB1 lnB2 (u_not_sign u) =
  u_not_sign (crebase u_sign_mirror lnB1 lnB2 u).
Proof. intros. unfold crebase, cline_scale, u_sign_mirror, u_not_sign. field. lra. Qed.

(** Value preservation: rebasing a displacement from lnB_src to lnB_dst
    preserves P00F's geometric reading `geo` identically. *)
Theorem crebase_preserves_geo : forall Q M lnB_src lnB_dst x,
  0 < Q -> 0 < lnB_src -> 0 < lnB_dst ->
  geo Q lnB_dst (crebase M lnB_src lnB_dst x - M) = geo Q lnB_src (x - M).
Proof.
  intros Q M lnB_src lnB_dst x HQ H1 H2.
  unfold geo, crebase, cline_scale. f_equal. field. split; lra.
Qed.

Theorem crebase_strict_mono : forall M lnB1 lnB2 x y,
  0 < lnB1 -> 0 < lnB2 -> x < y ->
  crebase M lnB1 lnB2 x < crebase M lnB1 lnB2 y.
Proof.
  intros M lnB1 lnB2 x y H1 H2 Hxy.
  unfold crebase, cline_scale.
  assert (Hr : 0 < lnB1 / lnB2) by (apply Rdiv_lt_0_compat; lra).
  nra.
Qed.

(** ========================================================================= *)
(** 7. CLOSURE OF (0, 1) TO [0, 1], TWO-POINT COMPACTIFICATION, AND RP^1 ~= S^1 *)
(** ========================================================================= *)

(** Closed unit interval [0, 1], adjoining the two boundary endpoints 0 (-inf)
    and 1 (+inf) to the open normalized SBP line (0, 1). *)
Definition in_unit_closed (u : R) : Prop := 0 <= u <= 1.

Theorem in_unit_open_incl_closed : forall u,
  in_unit_open u -> in_unit_closed u.
Proof.
  intros u [H0 H1]. unfold in_unit_closed. lra.
Qed.

Theorem u_not_sign_preserves_closed : forall u,
  in_unit_closed u -> in_unit_closed (u_not_sign u).
Proof.
  intros u [H0 H1]. unfold in_unit_closed, u_not_sign. lra.
Qed.

Theorem u_not_sign_swaps_endpoints :
  u_not_sign 0 = 1 /\ u_not_sign 1 = 0.
Proof.
  unfold u_not_sign. split; ring.
Qed.

(** Every point in [0, 1] lies within distance 1/2 of the sign mirror u = 1/2,
    and the two boundary endpoints 0 and 1 uniquely maximize this distance. *)
Theorem u_closed_mirror_dist_bound : forall u,
  in_unit_closed u ->
  (0 <= Rabs (u - u_sign_mirror) <= 1 / 2) /\
  (Rabs (u - u_sign_mirror) = 1 / 2 <-> u = 0 \/ u = 1).
Proof.
  intros u [H0 H1]. unfold u_sign_mirror, Rabs.
  destruct (Rcase_abs (u - 1 / 2)); split; lra.
Qed.

(** Two-point compactification of (0, 1) <-> R, adjoining -inf and +inf. *)
Inductive u_ext : Type :=
  | ue_neg_inf
  | ue_fin (u : R)
  | ue_pos_inf.

Definition ue_not_sign (x : u_ext) : u_ext :=
  match x with
  | ue_neg_inf => ue_pos_inf
  | ue_fin u   => ue_fin (u_not_sign u)
  | ue_pos_inf => ue_neg_inf
  end.

Definition ue_valid (x : u_ext) : Prop :=
  match x with
  | ue_neg_inf => True
  | ue_fin u   => in_unit_open u
  | ue_pos_inf => True
  end.

Theorem ue_not_sign_invol : forall x,
  ue_not_sign (ue_not_sign x) = x.
Proof.
  intros [| u |]; simpl; try reflexivity.
  f_equal. apply u_not_sign_involutive.
Qed.

Theorem ue_not_sign_preserves_valid : forall x,
  ue_valid x -> ue_valid (ue_not_sign x).
Proof.
  intros [| u |] H; simpl in *; try exact I.
  apply u_not_sign_preserves_open; exact H.
Qed.

Theorem ue_not_sign_swaps_infs :
  ue_not_sign ue_neg_inf = ue_pos_inf /\
  ue_not_sign ue_pos_inf = ue_neg_inf.
Proof.
  split; reflexivity.
Qed.

(** One-point / projective circle closure RP^1 ~= S^1:
    glues the endpoints u = 0 (-inf) and u = 1 (+inf) at (1, 0) on S^1,
    placing the sign mirror u = 1/2 at the antipode (-1, 0), and turning
    u_not_sign into exact complex conjugation (horizontal reflection). *)
Definition u_closed_to_S1 (u : R) : R * R :=
  (cos (2 * PI * u), sin (2 * PI * u)).

Theorem u_closed_to_S1_unit_circle : forall u,
  let '(X, Y) := u_closed_to_S1 u in
  X * X + Y * Y = 1.
Proof.
  intros u. unfold u_closed_to_S1.
  pose proof (sin2_cos2 (2 * PI * u)) as Hsc.
  unfold Rsqr in Hsc. lra.
Qed.

Theorem u_closed_to_S1_glues_endpoints :
  u_closed_to_S1 0 = (1, 0) /\ u_closed_to_S1 1 = (1, 0).
Proof.
  unfold u_closed_to_S1. split.
  - replace (2 * PI * 0) with 0 by ring.
    rewrite cos_0, sin_0. reflexivity.
  - replace (2 * PI * 1) with (2 * PI) by ring.
    rewrite cos_2PI, sin_2PI. reflexivity.
Qed.

Theorem u_closed_to_S1_sign_mirror_antipode :
  u_closed_to_S1 u_sign_mirror = (-1, 0).
Proof.
  unfold u_closed_to_S1, u_sign_mirror.
  replace (2 * PI * (1 / 2)) with PI by field.
  rewrite cos_PI, sin_PI. reflexivity.
Qed.

Theorem u_closed_to_S1_not_sign_conj : forall u,
  u_closed_to_S1 (u_not_sign u) =
  (fst (u_closed_to_S1 u), - snd (u_closed_to_S1 u)).
Proof.
  intros u. unfold u_closed_to_S1, u_not_sign. simpl.
  replace (2 * PI * (1 - u)) with (2 * PI - 2 * PI * u) by ring.
  rewrite cos_minus, sin_minus, cos_2PI, sin_2PI.
  f_equal; ring.
Qed.
