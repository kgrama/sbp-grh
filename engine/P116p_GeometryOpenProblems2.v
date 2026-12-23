(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116p_GeometryOpenProblems2.v — Five Classical Open Problems in Geometry:
 *   1. Sphere Packing Density (1D unit lattice, 2D hex > square, E_8 > Z^8 by 16x, D_d packs)
 *   2. Kakeya / Besicovitch Conjecture (Euclidean Kakeya sets & F_p^2 finite-field lower bound p(p+1)/2)
 *   3. Inscribed Square / Toeplitz Conjecture (circles, ellipses, centrally symmetric star curves via IVT)
 *   4. Erdos Unit-Distance & Distinct-Distances (2-circle 2-point cap, no K_{2,3}, line n-1 lower bound)
 *   5. Borsuk Partition Problem (1D via completeness, 2D width-1 regular hexagon in 3 kites diam <= 19/20)
 *
 *  Re-export facade for:
 *    - [P116p_GeometryOpenProblems2PackingKakeya]: Euclidean sphere packing,
 *      1D/D_n/2D/E_8 bounds, Euclidean & F_p^2 Kakeya sets, and P03e polyhedra.
 *    - [P116p_GeometryOpenProblems2SquareErdos]: planar squared distance
 *      [dist2_R2], Toeplitz inscribed square results, Erdos unit-distance
 *      pairs, no-K_{2,3} bound, and line lower bound.
 *    - [P116p_GeometryOpenProblems2Borsuk]: Borsuk partition conjecture,
 *      1D proof via completeness, 2D width-1 hexagon 3-kite cover, and P03e
 *      dimension polyhedron.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Reals Rpower Ranalysis1.
From SBP Require Import P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax
                        P116l_GeometryOpenProblems.
From SBP Require Export P116p_GeometryOpenProblems2PackingKakeya
                        P116p_GeometryOpenProblems2SquareErdos
                        P116p_GeometryOpenProblems2Borsuk.

Import ListNotations.
Open Scope R_scope.

(* Preserve qualified P116p_GeometryOpenProblems2.<decl> resolution for helper predicates. *)
Notation sphere_packing := P116p_GeometryOpenProblems2PackingKakeya.sphere_packing (only parsing).
Notation is_kakeya_set := P116p_GeometryOpenProblems2PackingKakeya.is_kakeya_set (only parsing).
Notation is_square_R2 := P116p_GeometryOpenProblems2SquareErdos.is_square_R2 (only parsing).
Notation in_width1_hex := P116p_GeometryOpenProblems2Borsuk.in_width1_hex (only parsing).

(* Preserve qualified P116p_GeometryOpenProblems2.<decl> extraction for HW specs. *)
Definition sphere_packing_polyhedron (delta lo hi : R) : list HalfSpace :=
  P116p_GeometryOpenProblems2PackingKakeya.sphere_packing_polyhedron delta lo hi.
Definition kakeya_dim_polyhedron (dim d : R) : list HalfSpace :=
  P116p_GeometryOpenProblems2PackingKakeya.kakeya_dim_polyhedron dim d.
Definition mem_pair (pt : nat * nat) (l : list (nat * nat)) : bool :=
  P116p_GeometryOpenProblems2PackingKakeya.mem_pair pt l.
Definition dist2_R2 (p q : R * R) : R :=
  P116p_GeometryOpenProblems2SquareErdos.dist2_R2 p q.
Definition count_unit_pairs (pts : list (R * R)) : nat :=
  P116p_GeometryOpenProblems2SquareErdos.count_unit_pairs pts.
Definition erdos_unit_exp_polyhedron (alpha : R) : list HalfSpace :=
  P116p_GeometryOpenProblems2SquareErdos.erdos_unit_exp_polyhedron alpha.
Definition rot120 (p : R * R) : R * R :=
  P116p_GeometryOpenProblems2Borsuk.rot120 p.
Definition borsuk_open_polyhedron (d : R) : list HalfSpace :=
  P116p_GeometryOpenProblems2Borsuk.borsuk_open_polyhedron d.

(* Preserve canonical Definition declarations for card-referenced anchors. *)
Definition sphere_packing_density_pinpoint
    (d : nat) (density_of : list (list R) -> R) (delta_star : R) : Prop :=
  P116p_GeometryOpenProblems2PackingKakeya.sphere_packing_density_pinpoint d density_of delta_star.

Definition kakeya_dim_conjecture (d : nat) (dim_of : (list R -> Prop) -> R) : Prop :=
  P116p_GeometryOpenProblems2PackingKakeya.kakeya_dim_conjecture d dim_of.

Definition fp_kakeya_2d (p : nat) (K : list (nat * nat)) : Prop :=
  P116p_GeometryOpenProblems2PackingKakeya.fp_kakeya_2d p K.

Definition toeplitz_inscribed_square_conjecture : Prop :=
  P116p_GeometryOpenProblems2SquareErdos.toeplitz_inscribed_square_conjecture.

Definition erdos_unit_distance_conjecture : Prop :=
  P116p_GeometryOpenProblems2SquareErdos.erdos_unit_distance_conjecture.

Definition borsuk_conjecture_at (d : nat) : Prop :=
  P116p_GeometryOpenProblems2Borsuk.borsuk_conjecture_at d.

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem packing_1d_unit_lattice : forall N : nat,
  sphere_packing 1%nat 1 (map (fun k => [2 * INR k]) (seq 0%nat N)).
Proof. exact P116p_GeometryOpenProblems2PackingKakeya.packing_1d_unit_lattice. Qed.

Theorem packing_2d_hex_beats_square :
  PI / 4 < PI / (2 * sqrt 3).
Proof. exact P116p_GeometryOpenProblems2PackingKakeya.packing_2d_hex_beats_square. Qed.

Theorem packing_e8_beats_cubic_8d :
  (PI ^ 4 / 24) / 256 < PI ^ 4 / 384 /\
  PI ^ 4 / 384 = 16 * ((PI ^ 4 / 24) / 256).
Proof. exact P116p_GeometryOpenProblems2PackingKakeya.packing_e8_beats_cubic_8d. Qed.

Theorem packing_dn_unit_spheres : forall d : nat,
  (2 <= d)%nat ->
  exists pts : list (list R), length pts = (2 * d * (d - 1))%nat /\ sphere_packing d 1 pts.
Proof. exact P116p_GeometryOpenProblems2PackingKakeya.packing_dn_unit_spheres. Qed.

Theorem sphere_packing_polyhedron_feasible_iff : forall delta lo hi : R,
  (exists u : R, in_polyhedron (sphere_packing_polyhedron delta lo hi) [u]) <->
  (lo <= delta /\ delta <= hi).
Proof. exact P116p_GeometryOpenProblems2PackingKakeya.sphere_packing_polyhedron_feasible_iff. Qed.

Theorem fp_kakeya_2d_lower_bound : forall (p : nat) (K : list (nat * nat)),
  Z.prime (Z.of_nat p) -> fp_kakeya_2d p K -> (p * (p + 1) <= 2 * length K)%nat.
Proof. exact P116p_GeometryOpenProblems2PackingKakeya.fp_kakeya_2d_lower_bound. Qed.

Theorem kakeya_dim_polyhedron_feasible_iff : forall dim d : R,
  (exists u1 u2 : R, in_polyhedron (kakeya_dim_polyhedron dim d) [u1; u2]) <->
  dim = d.
Proof. exact P116p_GeometryOpenProblems2PackingKakeya.kakeya_dim_polyhedron_feasible_iff. Qed.

Theorem inscribed_square_circle : forall r : R,
  0 < r ->
  exists p1 p2 p3 p4 : R * R,
    (forall p, In p [p1; p2; p3; p4] -> fst p * fst p + snd p * snd p = r * r) /\
    is_square_R2 p1 p2 p3 p4.
Proof. exact P116p_GeometryOpenProblems2SquareErdos.inscribed_square_circle. Qed.

Theorem inscribed_square_ellipse : forall a b : R,
  0 < a -> 0 < b ->
  exists p1 p2 p3 p4 : R * R,
    (forall p, In p [p1; p2; p3; p4] -> (fst p / a) * (fst p / a) + (snd p / b) * (snd p / b) = 1) /\
    is_square_R2 p1 p2 p3 p4.
Proof. exact P116p_GeometryOpenProblems2SquareErdos.inscribed_square_ellipse. Qed.

Theorem inscribed_square_centrally_symmetric_star : forall rad_fn : R -> R,
  continuity rad_fn ->
  (forall th, 0 < rad_fn th) ->
  (forall th, rad_fn (th + PI) = rad_fn th) ->
  exists th : R,
    is_square_R2
      (rad_fn th * cos th, rad_fn th * sin th)
      (rad_fn (th + PI / 2) * cos (th + PI / 2), rad_fn (th + PI / 2) * sin (th + PI / 2))
      (rad_fn (th + PI) * cos (th + PI), rad_fn (th + PI) * sin (th + PI))
      (rad_fn (th + 3 * PI / 2) * cos (th + 3 * PI / 2), rad_fn (th + 3 * PI / 2) * sin (th + 3 * PI / 2)).
Proof. exact P116p_GeometryOpenProblems2SquareErdos.inscribed_square_centrally_symmetric_star. Qed.

Theorem unit_circles_at_most_2_intersections : forall c1 c2 p1 p2 p3 : R * R,
  c1 <> c2 ->
  p1 <> p2 -> p1 <> p3 -> p2 <> p3 ->
  unit_dist_R2 c1 p1 -> unit_dist_R2 c2 p1 ->
  unit_dist_R2 c1 p2 -> unit_dist_R2 c2 p2 ->
  unit_dist_R2 c1 p3 -> unit_dist_R2 c2 p3 ->
  False.
Proof. exact P116p_GeometryOpenProblems2SquareErdos.unit_circles_at_most_2_intersections. Qed.

Theorem unit_dist_graph_no_K23 : forall c1 c2 p1 p2 p3 : R * R,
  c1 <> c2 -> p1 <> p2 -> p1 <> p3 -> p2 <> p3 ->
  ~ (unit_dist_R2 c1 p1 /\ unit_dist_R2 c2 p1 /\
     unit_dist_R2 c1 p2 /\ unit_dist_R2 c2 p2 /\
     unit_dist_R2 c1 p3 /\ unit_dist_R2 c2 p3).
Proof. exact P116p_GeometryOpenProblems2SquareErdos.unit_dist_graph_no_K23. Qed.

Theorem line_points_unit_pairs : forall n : nat,
  (1 <= n)%nat ->
  count_unit_pairs (map (fun k => (INR k, 0)) (seq 0%nat n)) = (n - 1)%nat.
Proof. exact P116p_GeometryOpenProblems2SquareErdos.line_points_unit_pairs. Qed.

Theorem erdos_unit_exp_polyhedron_feasible_iff : forall alpha : R,
  (exists u : R, in_polyhedron (erdos_unit_exp_polyhedron alpha) [u]) <->
  (1 <= alpha /\ alpha <= 4 / 3).
Proof. exact P116p_GeometryOpenProblems2SquareErdos.erdos_unit_exp_polyhedron_feasible_iff. Qed.

Theorem borsuk_1d_true : borsuk_conjecture_at 1%nat.
Proof. exact P116p_GeometryOpenProblems2Borsuk.borsuk_1d_true. Qed.

Theorem borsuk_2d_hexagon_3_cover :
  exists K0 K1 K2 : R * R -> Prop,
    (forall p, in_width1_hex p -> K0 p \/ K1 p \/ K2 p) /\
    (forall K, (K = K0 \/ K = K1 \/ K = K2) ->
       forall p q, K p -> K q -> dist2_R2 p q <= (19 / 20) * (19 / 20)).
Proof. exact P116p_GeometryOpenProblems2Borsuk.borsuk_2d_hexagon_3_cover. Qed.

Theorem borsuk_open_polyhedron_feasible_iff : forall d : R,
  (exists u : R, in_polyhedron (borsuk_open_polyhedron d) [u]) <->
  (4 <= d /\ d <= 63).
Proof. exact P116p_GeometryOpenProblems2Borsuk.borsuk_open_polyhedron_feasible_iff. Qed.
