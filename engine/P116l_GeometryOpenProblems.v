(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116l_GeometryOpenProblems.v — Open Problems in Discrete & Metric Geometry:
 *   1. Hadwiger-Nelson Chromatic Number of the Plane (4 <= chi(R^2) <= 7):
 *      Euclidean [N33.Metric2] unit-distance graph, Moser spindle lower bound
 *      (not 3-colorable), explicit Isbell shifted-brick 7-coloring, and P03e polyhedron.
 *   2. Kissing Number Problem (tau_1 = 2, tau_2 >= 6, tau_d >= 2d, and universal
 *      D_d root-system lower bound tau_d >= 2 d (d - 1) giving tau_3 >= 12,
 *      tau_4 >= 24, tau_5 >= 40, plus P03e half-space equivalence & 5D polyhedron).
 *
 *  Composes:
 *    - N33_TensorGeometryLine      (`Metric2`, `mk_metric2`, `m2_eval`)
 *    - P03e_HalfSpacePolyhedron    (`HalfSpace`, `mk_halfspace`, `rdot`,
 *                                   `in_halfspace`, `in_polyhedron`)
 *    - P03e1_PolyhedronFejerRelax  (`rvec_sub`, `rvec_norm2`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import N33_TensorGeometryLine P03e_HalfSpacePolyhedron
                        P03e1_PolyhedronFejerRelax.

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

(** ========================================================================= *)
(** 2. KISSING NUMBER PROBLEM IN DIMENSION d (1D, 2D, 2d, AND D_d ROOTS)      *)
(** ========================================================================= *)

Definition kissing_pair_sep (x y : list R) : Prop :=
  4 <= rvec_norm2 (rvec_sub x y).

Definition kissing_config (d : nat) (pts : list (list R)) : Prop :=
  Forall (fun x => length x = d /\ rvec_norm2 x = 4) pts /\
  forall i j : nat, (i < j)%nat -> (j < length pts)%nat ->
    kissing_pair_sep (nth i pts []) (nth j pts []).

Definition kissing_number_is (d k : nat) : Prop :=
  (exists pts : list (list R), length pts = k /\ kissing_config d pts) /\
  (forall pts : list (list R), kissing_config d pts -> (length pts <= k)%nat).

Lemma rvec_norm2_sub_expand : forall x y : list R,
  length x = length y ->
  rvec_norm2 (rvec_sub x y) = rvec_norm2 x - 2 * rdot x y + rvec_norm2 y.
Proof.
  induction x as [| x0 xs IH]; intros [| y0 ys] Hlen; cbn [length] in Hlen; try lia.
  - unfold rvec_norm2, rvec_sub, rvec_add, rvec_scale. cbn [map rdot]. ring.
  - unfold rvec_norm2, rvec_sub, rvec_add, rvec_scale in *. cbn [map rdot] in *.
    specialize (IH ys ltac:(lia)).
    rewrite IH. ring.
Qed.

Theorem kissing_sep_iff_halfspace : forall (d : nat) (x y : list R),
  length x = d -> length y = d ->
  rvec_norm2 x = 4 -> rvec_norm2 y = 4 ->
  (kissing_pair_sep x y <-> in_halfspace (mk_halfspace x 2) y).
Proof.
  intros d x y Hlx Hly Hnx Hny.
  unfold kissing_pair_sep, in_halfspace. cbn [hs_normal hs_rhs].
  rewrite rvec_norm2_sub_expand by lia.
  rewrite Hnx, Hny. lra.
Qed.

Theorem kissing_1d_exact : kissing_number_is 1%nat 2%nat.
Proof.
  split.
  - exists [[-2]; [2]]. split; [reflexivity |]. split.
    + repeat (apply Forall_cons; [split; [reflexivity | unfold rvec_norm2; cbn [rdot]; ring] |]).
      apply Forall_nil.
    + intros i j Hij Hlen. cbn [length] in Hlen.
      assert (Hi0 : i = 0%nat /\ j = 1%nat) by lia. destruct Hi0 as [-> ->].
      cbn [nth]. unfold kissing_pair_sep, rvec_norm2, rvec_sub, rvec_add, rvec_scale. cbn [map rdot]. lra.
  - intros pts [Hfa Hsep].
    destruct (Nat.le_gt_cases (length pts) 2) as [Hle | Hgt]; [exact Hle |].
    exfalso.
    rewrite Forall_forall in Hfa.
    assert (Hpt : forall idx, (idx < 3)%nat ->
      nth idx pts [] = [2] \/ nth idx pts [] = [-2]).
    { intros idx Hidx.
      assert (Hin : In (nth idx pts []) pts) by (apply nth_In; lia).
      destruct (Hfa _ Hin) as [Hlen Hnrm].
      destruct (nth idx pts []) as [| a [| b tl]]; cbn [length] in Hlen; try lia.
      unfold rvec_norm2 in Hnrm. cbn [rdot] in Hnrm.
      assert (Ha : a = 2 \/ a = -2) by nra.
      destruct Ha as [-> | ->]; [left | right]; reflexivity. }
    destruct (Hpt 0%nat ltac:(lia)) as [H0 | H0];
      destruct (Hpt 1%nat ltac:(lia)) as [H1 | H1];
      destruct (Hpt 2%nat ltac:(lia)) as [H2 | H2];
      [ pose proof (Hsep 0%nat 1%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H0, H1 in Hs
      | pose proof (Hsep 0%nat 1%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H0, H1 in Hs
      | pose proof (Hsep 0%nat 2%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H0, H2 in Hs
      | pose proof (Hsep 1%nat 2%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H1, H2 in Hs
      | pose proof (Hsep 1%nat 2%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H1, H2 in Hs
      | pose proof (Hsep 0%nat 2%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H0, H2 in Hs
      | pose proof (Hsep 0%nat 1%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H0, H1 in Hs
      | pose proof (Hsep 0%nat 1%nat ltac:(lia) ltac:(lia)) as Hs; rewrite H0, H1 in Hs ];
      unfold kissing_pair_sep, rvec_norm2, rvec_sub, rvec_add, rvec_scale in Hs; cbn [map rdot] in Hs; lra.
Qed.

Theorem kissing_2d_lower_6 :
  exists pts : list (list R), length pts = 6%nat /\ kissing_config 2%nat pts.
Proof.
  pose proof (sqrt_sqrt 3 ltac:(lra)) as Hs3.
  set (pts := [[2; 0]; [1; sqrt 3]; [-1; sqrt 3]; [-2; 0]; [-1; - sqrt 3]; [1; - sqrt 3]]).
  exists pts. split; [reflexivity |]. split.
  - unfold pts.
    repeat (apply Forall_cons; [split; [reflexivity | unfold rvec_norm2; cbn [rdot]; nra] |]).
    apply Forall_nil.
  - intros i j Hij Hlen. unfold pts in Hlen. cbn [length] in Hlen.
    assert (Hfa : Forall (fun x => length x = 2%nat /\ rvec_norm2 x = 4) pts).
    { unfold pts.
      repeat (apply Forall_cons; [split; [reflexivity | unfold rvec_norm2; cbn [rdot]; nra] |]).
      apply Forall_nil. }
    rewrite Forall_forall in Hfa.
    assert (Hin_i : In (nth i pts []) pts) by (apply nth_In; unfold pts; cbn [length]; lia).
    assert (Hin_j : In (nth j pts []) pts) by (apply nth_In; unfold pts; cbn [length]; lia).
    destruct (Hfa _ Hin_i) as [Hl_i Hn_i].
    destruct (Hfa _ Hin_j) as [Hl_j Hn_j].
    apply (proj2 (kissing_sep_iff_halfspace 2%nat _ _ Hl_i Hl_j Hn_i Hn_j)).
    unfold in_halfspace. cbn [hs_normal hs_rhs].
    do 6 (destruct i as [| i]; [do 6 (destruct j as [| j]; [try lia; unfold pts; cbn [nth rdot]; nra |]); lia |]); lia.
Qed.

(** Helpers for n-dimensional coordinate lists via [map f (seq m k)]. *)
Fixpoint sum_map (m k : nat) (f : nat -> R) : R :=
  match k with
  | O => 0
  | S k' => f m + sum_map (S m) k' f
  end.

Lemma rdot_map_seq : forall (m k : nat) (f g : nat -> R),
  rdot (map f (seq m k)) (map g (seq m k)) = sum_map m k (fun t => f t * g t).
Proof.
  intros m k f g. revert m. induction k as [| k' IH]; intros m; cbn [seq map rdot sum_map].
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma sum_map_ext : forall m k f g,
  (forall t, (m <= t)%nat -> (t < m + k)%nat -> f t = g t) ->
  sum_map m k f = sum_map m k g.
Proof.
  intros m k f g Hext. revert m Hext.
  induction k as [| k' IH]; intros m Hext; cbn [sum_map]; [reflexivity |].
  rewrite Hext by lia. rewrite (IH (S m) ltac:(intros; apply Hext; lia)). reflexivity.
Qed.

Lemma sum_map_add : forall m k f g,
  sum_map m k (fun t => f t + g t) = sum_map m k f + sum_map m k g.
Proof.
  intros m k f g. revert m. induction k as [| k' IH]; intros m; cbn [sum_map]; [lra |].
  rewrite IH. ring.
Qed.

Lemma sum_map_delta : forall (m k a : nat) (c : R),
  sum_map m k (fun t => if Nat.eqb t a then c else 0) =
  if (Nat.leb m a && Nat.ltb a (m + k))%bool then c else 0.
Proof.
  intros m k a c. revert m. induction k as [| k' IH]; intros m; cbn [sum_map].
  - destruct (Nat.leb m a && Nat.ltb a (m + 0))%bool eqn:Hb; [| reflexivity].
    apply andb_true_iff in Hb as [H1 H2].
    apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. lia.
  - rewrite IH.
    destruct (Nat.eqb m a) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst a.
      replace (Nat.leb (S m) m) with false by (symmetry; apply Nat.leb_gt; lia).
      replace (Nat.leb m m && Nat.ltb m (m + S k'))%bool with true
        by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]).
      cbn [andb]. ring.
    + apply Nat.eqb_neq in Heq.
      replace (Nat.leb m a && Nat.ltb a (m + S k'))%bool
        with (Nat.leb (S m) a && Nat.ltb a (S m + k'))%bool.
      * ring.
      * destruct (Nat.leb (S m) a) eqn:Hsm; destruct (Nat.ltb a (S m + k'))%bool eqn:Hlt;
          cbn [andb];
          [ symmetry; apply andb_true_iff; split;
              [apply Nat.leb_le in Hsm; apply Nat.leb_le; lia | apply Nat.ltb_lt in Hlt; apply Nat.ltb_lt; lia]
          | symmetry; apply andb_false_iff; right; apply Nat.ltb_ge in Hlt; apply Nat.ltb_ge; lia
          | symmetry; apply andb_false_iff; left; apply Nat.leb_gt in Hsm; apply Nat.leb_gt; lia
          | symmetry; apply andb_false_iff; left; apply Nat.leb_gt in Hsm; apply Nat.leb_gt; lia ].
Qed.

Definition basis_vec (d i : nat) (c : R) : list R :=
  map (fun k => if Nat.eqb k i then c else 0) (seq 0 d).

Lemma basis_vec_length : forall d i c, length (basis_vec d i c) = d.
Proof.
  intros d i c. unfold basis_vec. rewrite length_map, length_seq. reflexivity.
Qed.

Lemma basis_vec_norm2 : forall d i c,
  (i < d)%nat -> rvec_norm2 (basis_vec d i c) = c * c.
Proof.
  intros d i c Hid. unfold rvec_norm2, basis_vec.
  rewrite rdot_map_seq.
  rewrite (sum_map_ext 0 d _ (fun t => if Nat.eqb t i then c * c else 0))
    by (intros t _ _; destruct (Nat.eqb t i); ring).
  rewrite sum_map_delta.
  replace (Nat.leb 0 i && Nat.ltb i (0 + d))%bool with true
    by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]).
  reflexivity.
Qed.

Lemma sum_map_zero : forall m k, sum_map m k (fun _ => 0) = 0.
Proof.
  intros m k. revert m. induction k as [| k' IH]; intros m; cbn [sum_map]; [reflexivity | rewrite IH; ring].
Qed.

Lemma basis_vec_rdot : forall d i j c1 c2,
  rdot (basis_vec d i c1) (basis_vec d j c2) =
  if Nat.eqb i j && Nat.ltb i d then c1 * c2 else 0.
Proof.
  intros d i j c1 c2. unfold basis_vec. rewrite rdot_map_seq.
  destruct (Nat.eqb i j) eqn:Hij.
  - apply Nat.eqb_eq in Hij. subst j.
    rewrite (sum_map_ext 0 d _ (fun t => if Nat.eqb t i then c1 * c2 else 0))
      by (intros t _ _; destruct (Nat.eqb t i); ring).
    rewrite sum_map_delta.
    replace (Nat.leb 0 i) with true by (symmetry; apply Nat.leb_le; lia).
    replace (0 + d)%nat with d by lia.
    reflexivity.
  - apply Nat.eqb_neq in Hij.
    rewrite (sum_map_ext 0 d _ (fun _ => 0)).
    + rewrite sum_map_zero. cbn [andb]. reflexivity.
    + intros t _ _. destruct (Nat.eqb t i) eqn:Hti; destruct (Nat.eqb t j) eqn:Htj; try ring.
      apply Nat.eqb_eq in Hti; apply Nat.eqb_eq in Htj. lia.
Qed.

(** Cross-polytope kissing configuration: 2d points in R^d for all d >= 1. *)
Definition cross_polytope_pts (d : nat) : list (list R) :=
  flat_map (fun i => [basis_vec d i 2; basis_vec d i (-2)]) (seq 0 d).

Theorem kissing_cross_polytope_lower : forall d : nat,
  (1 <= d)%nat ->
  exists pts : list (list R), length pts = (2 * d)%nat /\ kissing_config d pts.
Proof.
  intros d Hd.
  set (specs := flat_map (fun i : nat => [(i, 2); (i, -2)]) (seq 0 d)).
  set (mk := fun p : nat * R => basis_vec d (fst p) (snd p)).
  exists (map mk specs).
  assert (Hlen : length specs = (2 * d)%nat).
  { unfold specs. clear mk.
    assert (Hseq : forall m k, length (flat_map (fun i : nat => [(i, 2); (i, -2)]) (seq m k)) = (2 * k)%nat).
    { intros m k. revert m. induction k as [| k' IH]; intros m; cbn [seq flat_map app length]; [lia | rewrite IH; lia]. }
    apply Hseq. }
  assert (Hspec_ok : Forall (fun p => (fst p < d)%nat /\ (snd p = 2 \/ snd p = -2)) specs).
  { apply Forall_forall. intros [i c] Hin. unfold specs in Hin.
    apply in_flat_map in Hin as [k [Hk Hmem]]. apply in_seq in Hk.
    destruct Hmem as [Heq | [Heq | []]]; inversion Heq; subst; cbn [fst snd]; split; [lia | left; reflexivity | lia | right; reflexivity]. }
  assert (Hnd : NoDup specs).
  { unfold specs.
    assert (Hnodup_seq : forall m k, NoDup (flat_map (fun i : nat => [(i, 2); (i, -2)]) (seq m k))).
    { intros m k. revert m. induction k as [| k' IH]; intros m; cbn [seq flat_map].
      - constructor.
      - constructor.
        + intros Hin. destruct Hin as [Heq | Hin]; [inversion Heq; lra |].
          apply in_flat_map in Hin as [t [Ht [Hmem | [Hmem | []]]]];
            apply in_seq in Ht; inversion Hmem; lia.
        + constructor; [| apply IH].
          intros Hin. apply in_flat_map in Hin as [t [Ht [Hmem | [Hmem | []]]]];
            apply in_seq in Ht; inversion Hmem; lia. }
    apply Hnodup_seq. }
  split; [rewrite length_map; exact Hlen |].
  split.
  - apply Forall_forall. intros v Hv. apply in_map_iff in Hv as [p [<- Hp]].
    rewrite Forall_forall in Hspec_ok. destruct (Hspec_ok p Hp) as [Hlt Hc].
    unfold mk. split; [apply basis_vec_length | rewrite basis_vec_norm2 by exact Hlt; destruct Hc as [-> | ->]; lra].
  - intros i j Hij Hlm. rewrite length_map in Hlm.
    assert (Hin_i : In (nth i specs (0%nat, 2)) specs) by (apply nth_In; lia).
    assert (Hin_j : In (nth j specs (0%nat, 2)) specs) by (apply nth_In; lia).
    rewrite Forall_forall in Hspec_ok.
    destruct (Hspec_ok _ Hin_i) as [Hli Hci].
    destruct (Hspec_ok _ Hin_j) as [Hlj Hcj].
    set (pi := nth i specs (0%nat, 2)) in *.
    set (pj := nth j specs (0%nat, 2)) in *.
    assert (Hne : pi <> pj).
    { intros Heq. pose proof (proj1 (NoDup_nth specs (0%nat, 2)) Hnd) as Hndn.
      pose proof (Hndn i j ltac:(lia) ltac:(lia) Heq). lia. }
    rewrite (@nth_indep _ (map mk specs) i [] (mk (0%nat, 2)) ltac:(rewrite length_map; lia)),
            (@nth_indep _ (map mk specs) j [] (mk (0%nat, 2)) ltac:(rewrite length_map; lia)),
            (map_nth mk specs (0%nat, 2) i), (map_nth mk specs (0%nat, 2) j).
    assert (Hni : rvec_norm2 (mk pi) = 4)
      by (unfold mk; rewrite basis_vec_norm2 by exact Hli; destruct Hci as [-> | ->]; lra).
    assert (Hnj : rvec_norm2 (mk pj) = 4)
      by (unfold mk; rewrite basis_vec_norm2 by exact Hlj; destruct Hcj as [-> | ->]; lra).
    apply (proj2 (kissing_sep_iff_halfspace d (mk pi) (mk pj)
                   (basis_vec_length _ _ _) (basis_vec_length _ _ _) Hni Hnj)).
    unfold in_halfspace, mk. cbn [hs_normal hs_rhs].
    rewrite basis_vec_rdot.
    destruct (Nat.eqb (fst pi) (fst pj)) eqn:Heqf;
      destruct (Nat.ltb (fst pi) d) eqn:Hlti; cbn [andb]; [| lra | lra | lra].
    apply Nat.eqb_eq in Heqf.
    destruct pi as [ai ci], pj as [aj cj]; cbn [fst snd] in *. subst aj.
    destruct Hci as [-> | ->]; destruct Hcj as [-> | ->]; try congruence; lra.
Qed.

(** Universal D_d root-system kissing configuration: 2 d (d - 1) points for d >= 2. *)
Fixpoint pairs_lt (d : nat) : list (nat * nat) :=
  match d with
  | O => []
  | S d' => pairs_lt d' ++ map (fun a => (a, d')) (seq 0 d')
  end.

Lemma pairs_lt_spec : forall d p,
  In p (pairs_lt d) <-> (fst p < snd p /\ snd p < d)%nat.
Proof.
  induction d as [| d' IH]; intros [a b]; cbn [pairs_lt fst snd].
  - split; [intros [] | lia].
  - rewrite in_app_iff, in_map_iff, IH. cbn [fst snd]. split.
    + intros [H | [x [Heq Hx]]].
      * lia.
      * apply in_seq in Hx. inversion Heq; subst. lia.
    + intros [Hab Hbd]. destruct (Nat.eq_dec b d') as [-> | Hne].
      * right. exists a. split; [reflexivity | apply in_seq; lia].
      * left. lia.
Qed.

Lemma NoDup_map_inj : forall {A B : Type} (f : A -> B) (l : list A),
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hinj Hnd. induction Hnd as [| x xs Hnin _ IH]; cbn [map]; [constructor |].
  constructor; [| exact IH].
  intros Hin. apply in_map_iff in Hin as [y [Hyx Hys]]. apply Hinj in Hyx. subst. exact (Hnin Hys).
Qed.

Lemma pairs_lt_NoDup : forall d, NoDup (pairs_lt d).
Proof.
  induction d as [| d' IH]; cbn [pairs_lt]; [constructor |].
  apply NoDup_app; [exact IH | |].
  - apply NoDup_map_inj; [| apply seq_NoDup].
    intros x y Hxy; inversion Hxy; reflexivity.
  - intros [a b] H1 H2.
    apply pairs_lt_spec in H1. apply in_map_iff in H2 as [x [Heq _]].
    inversion Heq; subst. cbn [snd] in H1. lia.
Qed.

Lemma pairs_lt_length_double : forall d,
  (2 * length (pairs_lt d) = d * (d - 1))%nat.
Proof.
  induction d as [| d' IH]; cbn [pairs_lt]; [simpl; lia |].
  rewrite length_app, length_map, length_seq. destruct d' as [| d'']; cbn [Nat.sub] in *; nia.
Qed.

Definition bsign (b : bool) : R := if b then 1 else -1.

Definition dn_specs (d : nat) : list (nat * nat * bool * bool) :=
  flat_map (fun ab : nat * nat =>
    let '(a, b) := ab in
    [(a, b, true, true); (a, b, true, false); (a, b, false, true); (a, b, false, false)])
    (pairs_lt d).

Definition dn_coord (d a b : nat) (sa sb : bool) (t : nat) : R :=
  (if Nat.eqb t a then bsign sa * sqrt 2 else 0) +
  (if Nat.eqb t b then bsign sb * sqrt 2 else 0).

Definition dn_of_spec (d : nat) (sp : nat * nat * bool * bool) : list R :=
  let '(a, b, sa, sb) := sp in
  map (dn_coord d a b sa sb) (seq 0 d).

Lemma dn_of_spec_norm2 : forall d a b sa sb,
  (a < b)%nat -> (b < d)%nat ->
  rvec_norm2 (dn_of_spec d (a, b, sa, sb)) = 4.
Proof.
  intros d a b sa sb Hab Hbd.
  unfold rvec_norm2, dn_of_spec. rewrite rdot_map_seq.
  pose proof (sqrt_sqrt 2 ltac:(lra)) as Hs2.
  assert (Hext : forall t, (0 <= t)%nat -> (t < 0 + d)%nat ->
    dn_coord d a b sa sb t * dn_coord d a b sa sb t =
    (if Nat.eqb t a then 2 else 0) + (if Nat.eqb t b then 2 else 0)).
  { intros t _ _. unfold dn_coord, bsign.
    destruct (Nat.eqb t a) eqn:Hta; destruct (Nat.eqb t b) eqn:Htb.
    - apply Nat.eqb_eq in Hta; apply Nat.eqb_eq in Htb. lia.
    - apply Nat.eqb_eq in Hta. destruct sa; nra.
    - apply Nat.eqb_eq in Htb. destruct sb; nra.
    - ring. }
  rewrite (sum_map_ext 0 d _ _ Hext), sum_map_add, !sum_map_delta.
  replace (Nat.leb 0 a && Nat.ltb a (0 + d))%bool with true
    by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]).
  replace (Nat.leb 0 b && Nat.ltb b (0 + d))%bool with true
    by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]).
  lra.
Qed.

Lemma dn_of_spec_rdot_le_2 : forall d a1 b1 s1 s1' a2 b2 s2 s2',
  (a1 < b1)%nat -> (b1 < d)%nat ->
  (a2 < b2)%nat -> (b2 < d)%nat ->
  (a1, b1, s1, s1') <> (a2, b2, s2, s2') ->
  rdot (dn_of_spec d (a1, b1, s1, s1')) (dn_of_spec d (a2, b2, s2, s2')) <= 2.
Proof.
  intros d a1 b1 s1 s1' a2 b2 s2 s2' H1 Hb1 H2 Hb2 Hneq.
  unfold dn_of_spec. rewrite rdot_map_seq.
  pose proof (sqrt_sqrt 2 ltac:(lra)) as Hs2.
  set (c11 := bsign s1 * bsign s2 * 2).
  set (c12 := bsign s1 * bsign s2' * 2).
  set (c21 := bsign s1' * bsign s2 * 2).
  set (c22 := bsign s1' * bsign s2' * 2).
  assert (Hext : forall t, (0 <= t)%nat -> (t < 0 + d)%nat ->
    dn_coord d a1 b1 s1 s1' t * dn_coord d a2 b2 s2 s2' t =
    ((if Nat.eqb t a1 && Nat.eqb t a2 then c11 else 0) +
     (if Nat.eqb t a1 && Nat.eqb t b2 then c12 else 0)) +
    ((if Nat.eqb t b1 && Nat.eqb t a2 then c21 else 0) +
     (if Nat.eqb t b1 && Nat.eqb t b2 then c22 else 0))).
  { intros t _ _.
    unfold dn_coord, c11, c12, c21, c22.
    set (sq2 := sqrt 2). fold sq2.
    assert (H2s : 2 = sq2 * sq2) by (unfold sq2; symmetry; exact Hs2).
    destruct (Nat.eqb t a1); destruct (Nat.eqb t b1);
      destruct (Nat.eqb t a2); destruct (Nat.eqb t b2); cbn [andb];
      try rewrite !H2s; ring. }
  rewrite (sum_map_ext 0 d _ _ Hext), !sum_map_add.
  assert (Hpair : forall i j c,
    sum_map 0 d (fun t => if (Nat.eqb t i && Nat.eqb t j)%bool then c else 0) =
    if (Nat.eqb i j && Nat.ltb i d)%bool then c else 0).
  { intros i j c.
    destruct (Nat.eqb i j) eqn:Hij.
    - apply Nat.eqb_eq in Hij. subst j.
      rewrite (sum_map_ext 0 d _ (fun t => if Nat.eqb t i then c else 0))
        by (intros t _ _; rewrite andb_diag; reflexivity).
      rewrite sum_map_delta.
      replace (Nat.leb 0 i) with true by (symmetry; apply Nat.leb_le; lia).
      replace (0 + d)%nat with d by lia. reflexivity.
    - apply Nat.eqb_neq in Hij.
      rewrite (sum_map_ext 0 d _ (fun _ => 0)).
      + rewrite sum_map_zero. reflexivity.
      + intros t _ _. destruct (Nat.eqb t i) eqn:Hti; destruct (Nat.eqb t j) eqn:Htj; try reflexivity.
        apply Nat.eqb_eq in Hti; apply Nat.eqb_eq in Htj. lia. }
  rewrite !Hpair.
  repeat match goal with |- context [Nat.ltb ?x d] =>
    replace (Nat.ltb x d) with true by (symmetry; apply Nat.ltb_lt; lia) end.
  destruct (Nat.eqb a1 a2) eqn:E11;
    destruct (Nat.eqb a1 b2) eqn:E12;
    destruct (Nat.eqb b1 a2) eqn:E21;
    destruct (Nat.eqb b1 b2) eqn:E22;
    cbn [andb];
    repeat match goal with H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H end;
    try lia;
    unfold c11, c12, c21, c22, bsign;
    destruct s1, s1', s2, s2';
    try (exfalso; apply Hneq; subst; reflexivity);
    lra.
Qed.

Theorem kissing_Dn_root_lower : forall d : nat,
  (2 <= d)%nat ->
  exists pts : list (list R),
    length pts = (2 * d * (d - 1))%nat /\ kissing_config d pts.
Proof.
  intros d Hd.
  exists (map (dn_of_spec d) (dn_specs d)).
  assert (Hlen_flat : forall l : list (nat * nat),
    length (flat_map (fun ab : nat * nat => let '(a, b) := ab in
      [(a, b, true, true); (a, b, true, false); (a, b, false, true); (a, b, false, false)]) l) =
    (4 * length l)%nat).
  { induction l as [| [a b] tl IH]; cbn [flat_map app length]; [lia | rewrite IH; lia]. }
  assert (Hlen : length (dn_specs d) = (2 * d * (d - 1))%nat).
  { unfold dn_specs. rewrite Hlen_flat. pose proof (pairs_lt_length_double d). lia. }
  assert (Hsp_ok : Forall (fun sp =>
    let '(a, b, _, _) := sp in (a < b)%nat /\ (b < d)%nat) (dn_specs d)).
  { apply Forall_forall. intros [[[a b] s1] s2] Hin.
    unfold dn_specs in Hin. apply in_flat_map in Hin as [[a0 b0] [Hpl Hmem]].
    apply pairs_lt_spec in Hpl. cbn [fst snd] in Hpl.
    destruct Hmem as [He | [He | [He | [He | []]]]]; inversion He; subst; exact Hpl. }
  assert (Hnd : NoDup (dn_specs d)).
  { unfold dn_specs.
    assert (Hnd_ab : forall l : list (nat * nat), NoDup l ->
      NoDup (flat_map (fun ab : nat * nat => let '(a, b) := ab in
        [(a, b, true, true); (a, b, true, false); (a, b, false, true); (a, b, false, false)]) l)).
    { intros l Hndl. induction Hndl as [| [a b] tl Hnin _ IH]; cbn [flat_map app]; [constructor |].
      assert (Hdisj : forall s1 s2, ~ In (a, b, s1, s2)
        (flat_map (fun ab : nat * nat => let '(a0, b0) := ab in
          [(a0, b0, true, true); (a0, b0, true, false); (a0, b0, false, true); (a0, b0, false, false)]) tl)).
      { intros s1 s2 Hin. apply in_flat_map in Hin as [[a0 b0] [Htl Hmem]].
        destruct Hmem as [He | [He | [He | [He | []]]]]; inversion He; subst; exact (Hnin Htl). }
      do 4 (apply NoDup_cons; [
        intros Hin; cbn [In] in Hin;
          repeat match goal with
          | H : _ \/ _ |- _ => destruct H as [He | H]; [inversion He | ]
          end; exact (Hdisj _ _ Hin)
        | ]); exact IH. }
    apply Hnd_ab, pairs_lt_NoDup. }
  split; [rewrite length_map; exact Hlen |].
  split.
  - apply Forall_forall. intros v Hv. apply in_map_iff in Hv as [[[[a b] sa] sb] [<- Hin]].
    rewrite Forall_forall in Hsp_ok. destruct (Hsp_ok _ Hin) as [Hab Hbd].
    split; [unfold dn_of_spec; rewrite length_map, length_seq; reflexivity |].
    apply dn_of_spec_norm2; assumption.
  - intros i j Hij Hlm. rewrite length_map in Hlm.
    set (dflt := (0%nat, 1%nat, true, true)).
    assert (Hin_i : In (nth i (dn_specs d) dflt) (dn_specs d)) by (apply nth_In; lia).
    assert (Hin_j : In (nth j (dn_specs d) dflt) (dn_specs d)) by (apply nth_In; lia).
    rewrite Forall_forall in Hsp_ok.
    pose proof (Hsp_ok _ Hin_i) as Hoki.
    pose proof (Hsp_ok _ Hin_j) as Hokj.
    destruct (nth i (dn_specs d) dflt) as [[[ai bi] si1] si2] eqn:Ei.
    destruct (nth j (dn_specs d) dflt) as [[[aj bj] sj1] sj2] eqn:Ej.
    destruct Hoki as [Hai Hbi]. destruct Hokj as [Haj Hbj].
    assert (Hne : (ai, bi, si1, si2) <> (aj, bj, sj1, sj2)).
    { intros Heq. pose proof (proj1 (NoDup_nth (dn_specs d) dflt) Hnd) as Hndn.
      rewrite <- Ei, <- Ej in Heq. pose proof (Hndn i j ltac:(lia) ltac:(lia) Heq). lia. }
    rewrite (@nth_indep _ (map (dn_of_spec d) (dn_specs d)) i [] (dn_of_spec d dflt) ltac:(rewrite length_map; lia)),
            (@nth_indep _ (map (dn_of_spec d) (dn_specs d)) j [] (dn_of_spec d dflt) ltac:(rewrite length_map; lia)),
            (map_nth (dn_of_spec d) (dn_specs d) dflt i),
            (map_nth (dn_of_spec d) (dn_specs d) dflt j), Ei, Ej.
    apply (proj2 (kissing_sep_iff_halfspace d _ _
      ltac:(unfold dn_of_spec; rewrite length_map, length_seq; reflexivity)
      ltac:(unfold dn_of_spec; rewrite length_map, length_seq; reflexivity)
      (dn_of_spec_norm2 d ai bi si1 si2 Hai Hbi)
      (dn_of_spec_norm2 d aj bj sj1 sj2 Haj Hbj))).
    unfold in_halfspace. cbn [hs_normal hs_rhs].
    apply dn_of_spec_rdot_le_2; assumption.
Qed.

Theorem kissing_3d_lower_12 :
  exists pts : list (list R), length pts = 12%nat /\ kissing_config 3%nat pts.
Proof.
  destruct (kissing_Dn_root_lower 3%nat ltac:(lia)) as [pts [Hlen Hcfg]].
  exists pts. split; [lia | exact Hcfg].
Qed.

Theorem kissing_4d_lower_24 :
  exists pts : list (list R), length pts = 24%nat /\ kissing_config 4%nat pts.
Proof.
  destruct (kissing_Dn_root_lower 4%nat ltac:(lia)) as [pts [Hlen Hcfg]].
  exists pts. split; [lia | exact Hcfg].
Qed.

Theorem kissing_5d_lower_40 :
  exists pts : list (list R), length pts = 40%nat /\ kissing_config 5%nat pts.
Proof.
  destruct (kissing_Dn_root_lower 5%nat ltac:(lia)) as [pts [Hlen Hcfg]].
  exists pts. split; [lia | exact Hcfg].
Qed.

Definition kissing_5d_polyhedron (tau5 : R) : list HalfSpace :=
  [ mk_halfspace [-1] (- tau5);
    mk_halfspace [1] tau5;
    mk_halfspace [-1] (-40);
    mk_halfspace [1] 44 ].

Theorem kissing_5d_polyhedron_feasible_iff : forall tau5 : R,
  (exists u : R, in_polyhedron (kissing_5d_polyhedron tau5) [u]) <->
  (40 <= tau5 /\ tau5 <= 44).
Proof.
  intros tau5. unfold kissing_5d_polyhedron, in_polyhedron. split.
  - intros [u Hp].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros [H40 H44]. exists tau5.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.
