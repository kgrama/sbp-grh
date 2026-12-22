(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116l_GeometryOpenProblemsHadwigerNelson.v — Hadwiger-Nelson Chromatic
 *   Number of the Plane (4 <= chi(R^2) <= 7):
 *   Euclidean [N33.Metric2] unit-distance graph, Moser spindle lower bound
 *   (not 3-colorable), explicit Isbell shifted-brick 7-coloring, and P03e polyhedron.
 *
 *  Composes:
 *    - N33_TensorGeometryLine      (`Metric2`, `mk_metric2`, `m2_eval`)
 *    - P03e_HalfSpacePolyhedron    (`HalfSpace`, `mk_halfspace`, `rdot`,
 *                                   `in_halfspace`, `in_polyhedron`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import N33_TensorGeometryLine P03e_HalfSpacePolyhedron.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. HADWIGER-NELSON CHROMATIC NUMBER OF THE PLANE (4 <= chi(R^2) <= 7)     *)
(** ========================================================================= *)

Definition unit_dist_R2 (p q : R * R) : Prop :=
  (fst p - fst q) * (fst p - fst q) + (snd p - snd q) * (snd p - snd q) = 1.

Lemma unit_dist_R2_sym : forall p q : R * R,
  unit_dist_R2 p q -> unit_dist_R2 q p.
Proof.
  intros [x1 y1] [x2 y2] H. unfold unit_dist_R2 in *. cbn [fst snd] in *. lra.
Qed.

Theorem unit_dist_iff_euclid_metric : forall p q : R * R,
  unit_dist_R2 p q <->
  m2_eval (mk_metric2 1 0 1) (fst p - fst q, snd p - snd q) (fst p - fst q, snd p - snd q) = 1.
Proof.
  intros [x1 y1] [x2 y2].
  unfold unit_dist_R2, m2_eval. cbn [g11 g12 g22 fst snd]. split; lra.
Qed.

Definition valid_unit_coloring (k : nat) (c : R * R -> nat) : Prop :=
  (forall p : R * R, (c p < k)%nat) /\
  (forall p q : R * R, unit_dist_R2 p q -> c p <> c q).

Definition plane_k_colorable (k : nat) : Prop :=
  exists c : R * R -> nat, valid_unit_coloring k c.

Definition hadwiger_nelson_exact (k : nat) : Prop :=
  plane_k_colorable k /\ ~ plane_k_colorable (k - 1)%nat.

Definition rot2 (cs sn : R) (p : R * R) : R * R :=
  (cs * fst p - sn * snd p, sn * fst p + cs * snd p).

Lemma rot2_preserves_unit_dist : forall cs sn p q,
  cs * cs + sn * sn = 1 ->
  unit_dist_R2 p q ->
  unit_dist_R2 (rot2 cs sn p) (rot2 cs sn q).
Proof.
  intros cs sn [x1 y1] [x2 y2] Hrot Huv.
  unfold unit_dist_R2, rot2 in *. cbn [fst snd] in *.
  replace
    ((cs * x1 - sn * y1 - (cs * x2 - sn * y2)) *
     (cs * x1 - sn * y1 - (cs * x2 - sn * y2)) +
     (sn * x1 + cs * y1 - (sn * x2 + cs * y2)) *
     (sn * x1 + cs * y1 - (sn * x2 + cs * y2)))
    with ((cs * cs + sn * sn) * ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2))) by ring.
  rewrite Hrot, Huv. ring.
Qed.

(** Explicit 7 vertices of the Moser spindle. *)
Definition ms_O : R * R := (0, 0).
Definition ms_A : R * R := (1 / 2, sqrt 3 / 2).
Definition ms_B : R * R := (- (1 / 2), sqrt 3 / 2).
Definition ms_C : R * R := (0, sqrt 3).
Definition ms_cs : R := 5 / 6.
Definition ms_sn : R := sqrt 11 / 6.
Definition ms_A' : R * R := rot2 ms_cs ms_sn ms_A.
Definition ms_B' : R * R := rot2 ms_cs ms_sn ms_B.
Definition ms_C' : R * R := rot2 ms_cs ms_sn ms_C.

Theorem moser_spindle_edges :
  unit_dist_R2 ms_O ms_A /\ unit_dist_R2 ms_O ms_B /\ unit_dist_R2 ms_A ms_B /\
  unit_dist_R2 ms_A ms_C /\ unit_dist_R2 ms_B ms_C /\
  unit_dist_R2 ms_O ms_A' /\ unit_dist_R2 ms_O ms_B' /\ unit_dist_R2 ms_A' ms_B' /\
  unit_dist_R2 ms_A' ms_C' /\ unit_dist_R2 ms_B' ms_C' /\
  unit_dist_R2 ms_C ms_C'.
Proof.
  pose proof (sqrt_sqrt 3 ltac:(lra)) as Hs3.
  pose proof (sqrt_sqrt 11 ltac:(lra)) as Hs11.
  assert (Hrot : ms_cs * ms_cs + ms_sn * ms_sn = 1) by (unfold ms_cs, ms_sn; nra).
  assert (HOrot : rot2 ms_cs ms_sn ms_O = ms_O).
  { unfold rot2, ms_O. cbn [fst snd]. f_equal; ring. }
  assert (HOA : unit_dist_R2 ms_O ms_A) by (unfold unit_dist_R2, ms_O, ms_A; cbn [fst snd]; nra).
  assert (HOB : unit_dist_R2 ms_O ms_B) by (unfold unit_dist_R2, ms_O, ms_B; cbn [fst snd]; nra).
  assert (HAB : unit_dist_R2 ms_A ms_B) by (unfold unit_dist_R2, ms_A, ms_B; cbn [fst snd]; lra).
  assert (HAC : unit_dist_R2 ms_A ms_C) by (unfold unit_dist_R2, ms_A, ms_C; cbn [fst snd]; nra).
  assert (HBC : unit_dist_R2 ms_B ms_C) by (unfold unit_dist_R2, ms_B, ms_C; cbn [fst snd]; nra).
  assert (HCC' : unit_dist_R2 ms_C ms_C').
  { unfold unit_dist_R2, ms_C', ms_C, rot2, ms_cs, ms_sn. cbn [fst snd].
    match goal with |- ?L = 1 =>
      assert (Heqc : L = ((sqrt 11 * sqrt 11 + 1) * (sqrt 3 * sqrt 3)) / 36) by field;
      rewrite Heqc
    end.
    rewrite Hs3, Hs11. lra. }
  repeat split; try assumption;
    [ rewrite <- HOrot; apply (rot2_preserves_unit_dist _ _ _ _ Hrot HOA)
    | rewrite <- HOrot; apply (rot2_preserves_unit_dist _ _ _ _ Hrot HOB)
    | apply (rot2_preserves_unit_dist _ _ _ _ Hrot HAB)
    | apply (rot2_preserves_unit_dist _ _ _ _ Hrot HAC)
    | apply (rot2_preserves_unit_dist _ _ _ _ Hrot HBC) ].
Qed.

Theorem moser_spindle_not_3_colorable : ~ plane_k_colorable 3%nat.
Proof.
  intros [c [Hbd Hdiff]].
  destruct moser_spindle_edges as
    [HOA [HOB [HAB [HAC [HBC [HOA' [HOB' [HA'B' [HA'C' [HB'C' HCC']]]]]]]]]].
  pose proof (Hbd ms_O) as HcO.
  pose proof (Hbd ms_A) as HcA.
  pose proof (Hbd ms_B) as HcB.
  pose proof (Hbd ms_C) as HcC.
  pose proof (Hbd ms_A') as HcA'.
  pose proof (Hbd ms_B') as HcB'.
  pose proof (Hbd ms_C') as HcC'.
  pose proof (Hdiff _ _ HOA).
  pose proof (Hdiff _ _ HOB).
  pose proof (Hdiff _ _ HAB).
  pose proof (Hdiff _ _ HAC).
  pose proof (Hdiff _ _ HBC).
  pose proof (Hdiff _ _ HOA').
  pose proof (Hdiff _ _ HOB').
  pose proof (Hdiff _ _ HA'B').
  pose proof (Hdiff _ _ HA'C').
  pose proof (Hdiff _ _ HB'C').
  pose proof (Hdiff _ _ HCC').
  lia.
Qed.

(** Explicit shifted-brick 7-coloring (Isbell) of the Euclidean plane. *)
Definition floor_R (x : R) : Z := (up x - 1)%Z.

Lemma floor_R_spec : forall x : R,
  IZR (floor_R x) <= x /\ x < IZR (floor_R x) + 1.
Proof.
  intros x. unfold floor_R. rewrite minus_IZR.
  destruct (archimed x) as [Hup1 Hup2]. cbn [IZR]. lra.
Qed.

Definition hn_bw : R := 4 / 5.
Definition hn_bh : R := 11 / 20.

Definition brick_j (p : R * R) : Z := floor_R (snd p / hn_bh).

Definition brick_i (p : R * R) : Z :=
  floor_R ((fst p + IZR (brick_j p) * (hn_bw / 3)) / hn_bw).

Definition brick7_color (p : R * R) : nat :=
  Z.to_nat ((brick_i p + 2 * brick_j p) mod 7)%Z.

Lemma brick_coords_bounds : forall p : R * R,
  hn_bh * IZR (brick_j p) <= snd p /\
  snd p < hn_bh * (IZR (brick_j p) + 1) /\
  hn_bw * IZR (brick_i p) - IZR (brick_j p) * (hn_bw / 3) <= fst p /\
  fst p < hn_bw * (IZR (brick_i p) + 1) - IZR (brick_j p) * (hn_bw / 3).
Proof.
  intros p.
  destruct (floor_R_spec (snd p / hn_bh)) as [Hj1 Hj2]. fold (brick_j p) in Hj1, Hj2.
  destruct (floor_R_spec ((fst p + IZR (brick_j p) * (hn_bw / 3)) / hn_bw)) as [Hi1 Hi2].
  fold (brick_i p) in Hi1, Hi2.
  unfold hn_bh, hn_bw in *. repeat split; lra.
Qed.

Lemma isbell_brick_disjoint : forall p q : R * R,
  (brick_j p <= brick_j q)%Z ->
  brick7_color p = brick7_color q ->
  ~ unit_dist_R2 p q.
Proof.
  intros p q Hjpq Heqc Hunit.
  unfold brick7_color in Heqc.
  pose proof (Z.mod_pos_bound (brick_i p + 2 * brick_j p) 7 ltac:(lia)) as Hpbd.
  pose proof (Z.mod_pos_bound (brick_i q + 2 * brick_j q) 7 ltac:(lia)) as Hqbd.
  assert (Hmod : ((brick_i p + 2 * brick_j p) mod 7 = (brick_i q + 2 * brick_j q) mod 7)%Z) by lia.
  set (dj := (brick_j q - brick_j p)%Z).
  set (di := (brick_i q - brick_i p)%Z).
  assert (Hdj0 : (0 <= dj)%Z) by (unfold dj; lia).
  assert (Ht : exists t : Z, (di + 2 * dj = 7 * t)%Z).
  { set (A := (brick_i p + 2 * brick_j p)%Z).
    set (B := (brick_i q + 2 * brick_j q)%Z).
    exists (B / 7 - A / 7)%Z.
    pose proof (Z.div_mod A 7 ltac:(lia)) as HA.
    pose proof (Z.div_mod B 7 ltac:(lia)) as HB.
    unfold di, dj. fold A B in Hmod. lia. }
  destruct (brick_coords_bounds p) as [yp1 [yp2 [xp1 xp2]]].
  destruct (brick_coords_bounds q) as [yq1 [yq2 [xq1 xq2]]].
  set (dx := fst q - fst p).
  set (dy := snd q - snd p).
  assert (Hunit' : dx * dx + dy * dy = 1).
  { unfold dx, dy. unfold unit_dist_R2 in Hunit. lra. }
  assert (Hdy_lo : hn_bh * (IZR dj - 1) < dy).
  { unfold dy, dj. rewrite minus_IZR. unfold hn_bh in *. lra. }
  assert (Hdy_hi : dy < hn_bh * (IZR dj + 1)).
  { unfold dy, dj. rewrite minus_IZR. unfold hn_bh in *. lra. }
  assert (Hdx_lo : hn_bw * (IZR di - 1) - IZR dj * (hn_bw / 3) < dx).
  { unfold dx, di, dj. rewrite !minus_IZR. unfold hn_bw in *. lra. }
  assert (Hdx_hi : dx < hn_bw * (IZR di + 1) - IZR dj * (hn_bw / 3)).
  { unfold dx, di, dj. rewrite !minus_IZR. unfold hn_bw in *. lra. }
  destruct Ht as [t Ht].
  assert (Hdi_R : IZR di = 7 * IZR t - 2 * IZR dj).
  { assert (HeqZ : di = (7 * t - 2 * dj)%Z) by lia.
    rewrite HeqZ, minus_IZR, !mult_IZR. cbn [IZR]. ring. }
  destruct (Z.le_gt_cases 3 dj) as [Hdj3 | Hdj_lt3].
  - assert (Hdj3_R : 3 <= IZR dj) by (replace 3 with (IZR 3) by (cbn [IZR]; lra); apply IZR_le; exact Hdj3).
    unfold hn_bh in Hdy_lo. assert (1 < dy) by nra. nra.
  - assert (Hcases : dj = 0%Z \/ dj = 1%Z \/ dj = 2%Z) by lia.
    destruct Hcases as [-> | [-> | ->]]; cbn [IZR] in *.
    + rewrite Hdi_R in Hdx_lo, Hdx_hi. unfold hn_bw, hn_bh in *.
      destruct (Z.eq_dec t 0) as [-> | Htn0]; cbn [IZR] in *.
      * nra.
      * destruct (Z.le_gt_cases t 0) as [Ht1 | Hgt0].
        -- assert (Ht_le : (t <= -1)%Z) by lia.
           assert (HtR : IZR t <= -1) by (replace (-1) with (IZR (-1)) by (cbn [IZR]; lra); apply IZR_le; exact Ht_le).
           nra.
        -- assert (Ht_ge : (1 <= t)%Z) by lia.
           assert (HtR : 1 <= IZR t) by (replace 1 with (IZR 1) by reflexivity; apply IZR_le; exact Ht_ge).
           nra.
    + rewrite Hdi_R in Hdx_lo, Hdx_hi. unfold hn_bw, hn_bh in *.
      destruct (Z.le_gt_cases t 0) as [Ht0 | Hgt0].
      * assert (HtR : IZR t <= 0) by (replace 0 with (IZR 0) by reflexivity; apply IZR_le; exact Ht0).
        nra.
      * assert (Ht_ge : (1 <= t)%Z) by lia.
        assert (HtR : 1 <= IZR t) by (replace 1 with (IZR 1) by reflexivity; apply IZR_le; exact Ht_ge).
        nra.
    + rewrite Hdi_R in Hdx_lo, Hdx_hi. unfold hn_bw, hn_bh in *.
      destruct (Z.le_gt_cases t 0) as [Ht0 | Hgt0].
      * assert (HtR : IZR t <= 0) by (replace 0 with (IZR 0) by reflexivity; apply IZR_le; exact Ht0).
        nra.
      * assert (Ht_ge : (1 <= t)%Z) by lia.
        assert (HtR : 1 <= IZR t) by (replace 1 with (IZR 1) by reflexivity; apply IZR_le; exact Ht_ge).
        nra.
Qed.

Theorem isbell_brick_7_colorable : plane_k_colorable 7%nat.
Proof.
  exists brick7_color. split.
  - intros p. unfold brick7_color.
    pose proof (Z.mod_pos_bound (brick_i p + 2 * brick_j p) 7 ltac:(lia)) as Hbd.
    lia.
  - intros p q Hunit Heqc.
    destruct (Z.le_gt_cases (brick_j p) (brick_j q)) as [Hpq | Hqp].
    + exact (isbell_brick_disjoint p q Hpq Heqc Hunit).
    + exact (isbell_brick_disjoint q p ltac:(lia) (eq_sym Heqc) (unit_dist_R2_sym p q Hunit)).
Qed.

Theorem hadwiger_nelson_bounds :
  ~ plane_k_colorable 3%nat /\ plane_k_colorable 7%nat.
Proof.
  split; [exact moser_spindle_not_3_colorable | exact isbell_brick_7_colorable].
Qed.

Definition hadwiger_nelson_polyhedron (chi : R) : list HalfSpace :=
  [ mk_halfspace [-1] (- chi);
    mk_halfspace [1] chi;
    mk_halfspace [-1] (-4);
    mk_halfspace [1] 7 ].

Theorem hadwiger_nelson_polyhedron_feasible_iff : forall chi : R,
  (exists u : R, in_polyhedron (hadwiger_nelson_polyhedron chi) [u]) <->
  (4 <= chi /\ chi <= 7).
Proof.
  intros chi. unfold hadwiger_nelson_polyhedron, in_polyhedron. split.
  - intros [u Hp].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros [H4 H7]. exists chi.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.
