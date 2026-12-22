(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00V_SelmerCylinder.v — Pure Selmer Cylinder (Intersection of N19, N20, N17)
 *
 *  Re-export facade for:
 *    - [P00V_SelmerCylinderCore]: Selmer cylinder definition ([in_selmer_cylinder]),
 *      local-constraint monotonicity and triviality, reduced coordinate vectors
 *      ([cocycle_vec]), and N17 Cartesian box cardinality bounds.
 *    - [P00V_SelmerCylinderNegMirror]: modular negation mirror
 *      [v |-> (m - v) mod m] on residues/cocycles/vectors, fixed-point and
 *      open-pair bounds, and canonical orbit partition
 *      ([selmer_neg_mirror_orbit_partition]).
 *    - [P00V_SelmerCylinderCompMirror]: bitwise/complement mirror
 *      [v |-> m - 1 - v], intercept distinctness, and joint count preservation.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List.
From SBP Require Export P00V_SelmerCylinderCore
                        P00V_SelmerCylinderNegMirror
                        P00V_SelmerCylinderCompMirror.

Open Scope Z_scope.

(* Preserve qualified P00V_SelmerCylinder.<decl> resolution for card anchors. *)
Notation in_selmer_cylinder := P00V_SelmerCylinderCore.in_selmer_cylinder (only parsing).
Notation cocycle_vec := P00V_SelmerCylinderCore.cocycle_vec (only parsing).

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem selmer_cylinder_count_bound : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals (gens : list G) (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  (length cs <= (Z.to_nat m) ^ (length gens))%nat.
Proof.
  exact (@P00V_SelmerCylinderCore.selmer_cylinder_count_bound).
Qed.

Corollary selmer_cylinder_active_count_bound : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals (active_gens : list G) (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  (length cs <= (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  exact (@P00V_SelmerCylinderCore.selmer_cylinder_active_count_bound).
Qed.

Theorem selmer_neg_mirror_orbit_partition :
  forall {G : Type} m (mulG : G -> G -> G) (chi : G -> Z)
    locals (active_gens : list G) (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  (forall v, In v (map (cocycle_vec m active_gens) cs) ->
    In (vec_neg_mirror m v) (map (cocycle_vec m active_gens) cs)) ->
  let vs := map (cocycle_vec m active_gens) cs in
  let fixed_vs := filter (fun v => vec_eqb v (vec_neg_mirror m v)) vs in
  let lower_vs := filter (fun v => vec_ltb v (vec_neg_mirror m v)) vs in
  length cs = (2 * length lower_vs + length fixed_vs)%nat /\
  (2 * length lower_vs + length fixed_vs <= (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  exact (@P00V_SelmerCylinderNegMirror.selmer_neg_mirror_orbit_partition).
Qed.
