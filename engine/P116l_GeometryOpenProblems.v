(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116l_GeometryOpenProblems.v — Open Problems in Discrete & Metric Geometry:
 *   1. Hadwiger-Nelson Chromatic Number of the Plane (4 <= chi(R^2) <= 7)
 *   2. Kissing Number Problem in Dimension d (1D, 2D, 2d, and D_d roots)
 *
 *  Re-export facade for:
 *    - [P116l_GeometryOpenProblemsHadwigerNelson]: Euclidean [N33.Metric2]
 *      unit-distance graph, Moser spindle lower bound, explicit Isbell
 *      shifted-brick 7-coloring, and P03e polyhedron.
 *    - [P116l_GeometryOpenProblemsKissing]: spherical kissing configurations,
 *      P03e half-space equivalence, exact 1D optimality, 2D hexagon,
 *      2d cross-polytope, universal D_d root-system lower bound, and 5D
 *      polyhedron.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import List Reals.
From SBP Require Import N33_TensorGeometryLine P03e_HalfSpacePolyhedron
                        P03e1_PolyhedronFejerRelax.
From SBP Require Export P116l_GeometryOpenProblemsHadwigerNelson
                        P116l_GeometryOpenProblemsKissing.

Import ListNotations.
Open Scope R_scope.

(* Preserve qualified P116l_GeometryOpenProblems.<decl> resolution for card anchors. *)
Notation unit_dist_R2 := P116l_GeometryOpenProblemsHadwigerNelson.unit_dist_R2 (only parsing).
Notation plane_k_colorable := P116l_GeometryOpenProblemsHadwigerNelson.plane_k_colorable (only parsing).
Notation kissing_config := P116l_GeometryOpenProblemsKissing.kissing_config (only parsing).

(* Preserve qualified P116l_GeometryOpenProblems.<decl> extraction for HW specs. *)
Definition ms_O : R * R := P116l_GeometryOpenProblemsHadwigerNelson.ms_O.
Definition ms_A : R * R := P116l_GeometryOpenProblemsHadwigerNelson.ms_A.
Definition ms_B : R * R := P116l_GeometryOpenProblemsHadwigerNelson.ms_B.
Definition ms_C : R * R := P116l_GeometryOpenProblemsHadwigerNelson.ms_C.
Definition hadwiger_nelson_polyhedron (chi : R) : list HalfSpace :=
  P116l_GeometryOpenProblemsHadwigerNelson.hadwiger_nelson_polyhedron chi.
Definition dn_specs (d : nat) : list (nat * nat * bool * bool) :=
  P116l_GeometryOpenProblemsKissing.dn_specs d.
Definition kissing_5d_polyhedron (tau5 : R) : list HalfSpace :=
  P116l_GeometryOpenProblemsKissing.kissing_5d_polyhedron tau5.

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem rot2_preserves_unit_dist : forall cs sn p q,
  cs * cs + sn * sn = 1 ->
  unit_dist_R2 p q ->
  unit_dist_R2 (rot2 cs sn p) (rot2 cs sn q).
Proof. exact P116l_GeometryOpenProblemsHadwigerNelson.rot2_preserves_unit_dist. Qed.

Theorem moser_spindle_edges :
  unit_dist_R2 ms_O ms_A /\ unit_dist_R2 ms_O ms_B /\ unit_dist_R2 ms_A ms_B /\
  unit_dist_R2 ms_A ms_C /\ unit_dist_R2 ms_B ms_C /\
  unit_dist_R2 ms_O ms_A' /\ unit_dist_R2 ms_O ms_B' /\ unit_dist_R2 ms_A' ms_B' /\
  unit_dist_R2 ms_A' ms_C' /\ unit_dist_R2 ms_B' ms_C' /\
  unit_dist_R2 ms_C ms_C'.
Proof. exact P116l_GeometryOpenProblemsHadwigerNelson.moser_spindle_edges. Qed.

Theorem moser_spindle_not_3_colorable : ~ plane_k_colorable 3%nat.
Proof. exact P116l_GeometryOpenProblemsHadwigerNelson.moser_spindle_not_3_colorable. Qed.

Theorem floor_R_spec : forall x : R,
  IZR (floor_R x) <= x /\ x < IZR (floor_R x) + 1.
Proof. exact P116l_GeometryOpenProblemsHadwigerNelson.floor_R_spec. Qed.

Theorem isbell_brick_7_colorable : plane_k_colorable 7%nat.
Proof. exact P116l_GeometryOpenProblemsHadwigerNelson.isbell_brick_7_colorable. Qed.

Theorem hadwiger_nelson_bounds :
  ~ plane_k_colorable 3%nat /\ plane_k_colorable 7%nat.
Proof. exact P116l_GeometryOpenProblemsHadwigerNelson.hadwiger_nelson_bounds. Qed.

Theorem hadwiger_nelson_polyhedron_feasible_iff : forall chi : R,
  (exists u : R, in_polyhedron (hadwiger_nelson_polyhedron chi) [u]) <->
  (4 <= chi /\ chi <= 7).
Proof. exact P116l_GeometryOpenProblemsHadwigerNelson.hadwiger_nelson_polyhedron_feasible_iff. Qed.

Theorem kissing_sep_iff_halfspace : forall (d : nat) (x y : list R),
  length x = d -> length y = d ->
  rvec_norm2 x = 4 -> rvec_norm2 y = 4 ->
  (kissing_pair_sep x y <-> in_halfspace (mk_halfspace x 2) y).
Proof. exact P116l_GeometryOpenProblemsKissing.kissing_sep_iff_halfspace. Qed.

Theorem kissing_1d_exact : kissing_number_is 1%nat 2%nat.
Proof. exact P116l_GeometryOpenProblemsKissing.kissing_1d_exact. Qed.

Theorem kissing_2d_lower_6 :
  exists pts : list (list R), length pts = 6%nat /\ kissing_config 2%nat pts.
Proof. exact P116l_GeometryOpenProblemsKissing.kissing_2d_lower_6. Qed.

Theorem kissing_cross_polytope_lower : forall d : nat,
  (1 <= d)%nat ->
  exists pts : list (list R), length pts = (2 * d)%nat /\ kissing_config d pts.
Proof. exact P116l_GeometryOpenProblemsKissing.kissing_cross_polytope_lower. Qed.

Theorem kissing_Dn_root_lower : forall d : nat,
  (2 <= d)%nat ->
  exists pts : list (list R),
    length pts = (2 * d * (d - 1))%nat /\ kissing_config d pts.
Proof. exact P116l_GeometryOpenProblemsKissing.kissing_Dn_root_lower. Qed.

Theorem kissing_5d_lower_40 :
  exists pts : list (list R), length pts = 40%nat /\ kissing_config 5%nat pts.
Proof. exact P116l_GeometryOpenProblemsKissing.kissing_5d_lower_40. Qed.

Theorem kissing_5d_polyhedron_feasible_iff : forall tau5 : R,
  (exists u : R, in_polyhedron (kissing_5d_polyhedron tau5) [u]) <->
  (40 <= tau5 /\ tau5 <= 44).
Proof. exact P116l_GeometryOpenProblemsKissing.kissing_5d_polyhedron_feasible_iff. Qed.
