(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ag_RankRamanujanCF.v — Analytic-vs-Algebraic Rank (BSD / Selmer /
 *   Arakelov): Ramanujan Continued Fractions, Kuttaka Transfer Matrices,
 *   Selmer-Cylinder Rank Ceiling, and Explicit Open Gap Isolation (Facade)
 *
 *  Re-export facade for:
 *    - [P87ag_RankRamanujanCFCore]: leading-term Ramanujan CF & Arakelov
 *      degree-0 intercept, Selmer-cylinder rank mirror ceiling, open BSD gap
 *      isolation (`rank_gap`, `rank_leading_polyhedron`, `bsd_rank_gap_isolated`),
 *      and `N04` Gray-point / `P87ad` Ricci-flow polyhedron bridge.
 *    - [P87ag_RankRamanujanCFWeierstrass]: concrete Weierstrass curves
 *      `E(F_p)`, local Euler factor at `s = 1`, smooth local force-polyhedron
 *      bridge, prime-field fiber & Frobenius trace bounds, and global Euler
 *      log-`L`-series convergence (`s > 2` unconditionally, `s > 3/2` under
 *      `hasse_trace_bound`).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Znumtheory List Reals.
From SBP Require Import N09_RadialDecayLine
                        P00V_SelmerCylinder
                        P03e_HalfSpacePolyhedron
                        P85e_EulerSieve
                        P87t_RamanujanCFError
                        P87ad_HilbertPolyaSpectral.
From SBP Require Export P87ag_RankRamanujanCFCore
                        P87ag_RankRamanujanCFWeierstrass.
Import ListNotations.

Open Scope R_scope.

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem selmer_rank_mirror_ceiling :
  forall {G : Type} (m : Z) (mulG : G -> G -> G) (chi : G -> Z)
    (locals : list ((G -> Z) -> Prop)) (active_gens : list G)
    (cs : list (G -> Z)) (r_alg : nat),
  (0 < m)%Z ->
  (2 <= Z.to_nat m)%nat ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  ((Z.to_nat m) ^ r_alg <= length cs)%nat ->
  (length cs <= (Z.to_nat m) ^ (length active_gens))%nat /\
  (r_alg <= length active_gens)%nat /\
  NoDup (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs) /\
  NoDup (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs) /\
  (length (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs) <=
   (Z.to_nat m) ^ (length active_gens))%nat /\
  (length (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs) <=
   (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  exact (@P87ag_RankRamanujanCFCore.selmer_rank_mirror_ceiling).
Qed.

Theorem bsd_rank_gap_isolated :
  forall (ord_L r_alg : nat) (L_star Omega Reg Sha tam tors : R),
  0 < L_star -> 0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  (rank_gap ord_L r_alg = 0%Z <-> ord_L = r_alg) /\
  ((exists u_L u_num u_tor,
      in_polyhedron (rank_leading_polyhedron L_star Omega Reg Sha tam tors)
                    [u_L; u_num; u_tor]) <->
   L_star * (tors * tors) = Omega * Reg * Sha * tam).
Proof.
  exact P87ag_RankRamanujanCFCore.bsd_rank_gap_isolated.
Qed.

Theorem ec_local_L_factor_at_1 : forall A B p,
  (1 <= p)%nat ->
  ec_local_L_factor A B p 1 = INR (ec_point_count_p A B p) / INR p /\
  0 < ec_local_L_factor A B p 1.
Proof.
  exact P87ag_RankRamanujanCFWeierstrass.ec_local_L_factor_at_1.
Qed.

Theorem ec_weierstrass_bsd_force_bridge :
  forall A B p Omega Reg Sha tam tors,
  (2 <= p)%nat ->
  ec_is_smooth A B p ->
  0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  let L_p := ec_local_L_factor A B p 1 in
  0 < L_p /\
  Un_cv (ram_exp_mobius (ln L_p)) L_p /\
  ((exists u_L u_num u_tor,
      in_polyhedron (rank_leading_polyhedron L_p Omega Reg Sha tam tors)
                    [u_L; u_num; u_tor]) <->
   INR (ec_point_count_p A B p) / INR p * (tors * tors) = Omega * Reg * Sha * tam) /\
  (INR (ec_point_count_p A B p) / INR p * (tors * tors) = Omega * Reg * Sha * tam ->
   exists x_star,
     length x_star = 3%nat /\
     in_polyhedron (rank_leading_polyhedron L_p Omega Reg Sha tam tors) x_star /\
     (forall pt0 r_c, 0 < r_c -> r_c < 1 -> length pt0 = 3%nat ->
        Forall (fun hs => forall k : nat,
          hs_defect hs (poly_relax_iter r_c x_star pt0 k) <=
          pow (1 - r_c) k * hs_defect hs pt0)
          (rank_leading_polyhedron L_p Omega Reg Sha tam tors) /\
        (forall i, Un_cv (fun k => nth i (poly_relax_iter r_c x_star pt0 k) 0)
                         (nth i x_star 0)))).
Proof.
  exact P87ag_RankRamanujanCFWeierstrass.ec_weierstrass_bsd_force_bridge.
Qed.

Theorem ec_point_count_and_trace_bound : forall (A B : Z) (p : nat),
  Z.prime (Z.of_nat p) ->
  (1 <= ec_point_count_p A B p <= 2 * p + 1)%nat /\
  (Z.abs (ec_frobenius_trace A B p) <= Z.of_nat p)%Z.
Proof.
  exact P87ag_RankRamanujanCFWeierstrass.ec_point_count_and_trace_bound.
Qed.

Theorem ec_global_L_unconditional_converges_gt_2 :
  forall (A B : Z) (s : R),
  2 < s ->
  (forall P, (2 <= P)%nat -> forall p, In p (P85e_EulerSieve.primes_up_to P) ->
     0 < ec_local_L_factor A B p s) /\
  exists L_glob : R,
    Un_cv (ec_global_log_L_partial A B s) L_glob /\
    Un_cv (ram_exp_mobius L_glob) (exp L_glob).
Proof.
  exact P87ag_RankRamanujanCFWeierstrass.ec_global_L_unconditional_converges_gt_2.
Qed.

Theorem ec_global_L_hasse_converges_gt_3_2 :
  forall (A B : Z) (s : R),
  hasse_trace_bound A B ->
  3 / 2 < s ->
  (forall P, (2 <= P)%nat -> forall p, In p (P85e_EulerSieve.primes_up_to P) ->
     0 < ec_local_L_factor A B p s) /\
  exists L_glob : R,
    Un_cv (ec_global_log_L_partial A B s) L_glob /\
    Un_cv (ram_exp_mobius L_glob) (exp L_glob).
Proof.
  exact P87ag_RankRamanujanCFWeierstrass.ec_global_L_hasse_converges_gt_3_2.
Qed.
