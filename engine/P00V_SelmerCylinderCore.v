(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00V_SelmerCylinderCore.v — Core Selmer Cylinder & Cartesian Box Bounds
 *
 *  Part of [P00V_SelmerCylinder]: defines the Selmer cylinder as the
 *  intersection of 1-cocycles ([N20_AffineCocycleLine]) with local mod-m
 *  constraints ([N19_ResidueModLine]), proves local-constraint monotonicity
 *  and triviality, and establishes finite cardinality bounds via [N17.cart_pow],
 *  plus shared range/NoDup/fixed-point helpers for mirror submodules.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia.
From SBP Require Import N17_SiegelPigeonholeLine N19_ResidueModLine N20_AffineCocycleLine.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SELMER CYLINDER AS INTERSECTION OF LOCAL CONSTRAINTS                   *)
(** ========================================================================= *)

Definition in_selmer_cylinder {G : Type} (m : Z) (mulG : G -> G -> G)
    (chi : G -> Z) (locals : list ((G -> Z) -> Prop)) (c : G -> Z) : Prop :=
  is_1_cocycle m mulG chi c /\ Forall (fun L => L c) locals.

Lemma selmer_cylinder_shrink_cons : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) L locals c,
  in_selmer_cylinder m mulG chi (L :: locals) c ->
  in_selmer_cylinder m mulG chi locals c.
Proof.
  intros G m mulG chi L locals c [Hcoc Hloc].
  inversion Hloc; subst.
  split; assumption.
Qed.

Lemma selmer_cylinder_shrink_app : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals1 locals2 c,
  in_selmer_cylinder m mulG chi (locals1 ++ locals2) c ->
  in_selmer_cylinder m mulG chi locals1 c /\
  in_selmer_cylinder m mulG chi locals2 c.
Proof.
  intros G m mulG chi locals1 locals2 c [Hcoc Hloc].
  apply Forall_app in Hloc as [H1 H2].
  split; split; assumption.
Qed.

(** Local unramified / vanishing constraint at a place [g]. *)
Definition local_kill {G : Type} (m : Z) (g : G) : (G -> Z) -> Prop :=
  fun c => res_eq m (c g) 0.

Definition selmer_trivial {G : Type} (m : Z) (mulG : G -> G -> G)
    (chi : G -> Z) (locals : list ((G -> Z) -> Prop)) : Prop :=
  forall c, in_selmer_cylinder m mulG chi locals c ->
    cohom_eq m chi c (fun _ => 0).

Theorem selmer_all_killed_trivial : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals,
  0 < m ->
  (forall c, in_selmer_cylinder m mulG chi locals c -> forall g, res_eq m (c g) 0) ->
  selmer_trivial m mulG chi locals.
Proof.
  intros G m mulG chi locals Hm Hkill c Hsel.
  exists 0. intros g.
  unfold coboundary.
  replace (c g - 0) with (c g) by ring.
  replace ((chi g - 1) * 0) with 0 by ring.
  exact (Hkill c Hsel g).
Qed.

(** ========================================================================= *)
(** 2. FINITE CARDINALITY BOUND VIA N17 CARTESIAN BOX                         *)
(** ========================================================================= *)

Definition cocycle_vec {G : Type} (m : Z) (gens : list G) (c : G -> Z) : list Z :=
  map (fun g => res_red m (c g)) gens.

Lemma in_cart_pow_of_Forall : forall (base : list Z) (l : list Z),
  Forall (fun x => In x base) l ->
  In l (cart_pow base (length l)).
Proof.
  intros base l Hall.
  induction Hall as [| x xs Hx Hxs IH]; cbn [length cart_pow].
  - left. reflexivity.
  - apply in_flat_map. exists x. split; [exact Hx |].
    apply in_map_iff. exists xs. split; [reflexivity | exact IH].
Qed.

Lemma in_res_box_iff : forall m x,
  0 < m -> (In x (res_box m) <-> 0 <= x < m).
Proof.
  intros m x Hm. unfold res_box. split.
  - intros Hin. apply in_map_iff in Hin as [k [<- Hk]].
    apply in_seq in Hk. lia.
  - intros [Hlo Hhi]. apply in_map_iff.
    exists (Z.to_nat x). split; [lia | apply in_seq; lia].
Qed.

Lemma cocycle_vec_in_res_box : forall {G : Type} m (gens : list G) (c : G -> Z),
  0 < m ->
  In (cocycle_vec m gens c) (cart_pow (res_box m) (length gens)).
Proof.
  intros G m gens c Hm.
  unfold cocycle_vec.
  replace (length gens) with (length (map (fun g => res_red m (c g)) gens))
    by apply length_map.
  apply in_cart_pow_of_Forall.
  rewrite Forall_map.
  apply Forall_forall. intros g _.
  apply res_red_in_box. exact Hm.
Qed.

Lemma cocycle_vec_entry_range : forall {G : Type} m (gens : list G) (c : G -> Z) x,
  0 < m ->
  In x (cocycle_vec m gens c) ->
  0 <= x < m.
Proof.
  intros G m gens c x Hm Hx.
  apply in_res_box_iff; [exact Hm |].
  pose proof (cocycle_vec_in_res_box m gens c Hm) as Hcp.
  apply in_cart_pow_iff in Hcp as [_ Hcp].
  apply Hcp. exact Hx.
Qed.

Lemma NoDup_map_invol_on_range : forall m (f : list Z -> list Z) (vs : list (list Z)),
  (forall v, (forall x, In x v -> 0 <= x < m) -> f (f v) = v) ->
  NoDup vs ->
  (forall v, In v vs -> forall x, In x v -> 0 <= x < m) ->
  NoDup (map f vs).
Proof.
  intros m f vs Hinvol Hnd Hrng.
  apply NoDup_map_on; [exact Hnd |].
  intros u v Hu Hv Heq.
  rewrite <- (Hinvol u (Hrng u Hu)).
  rewrite <- (Hinvol v (Hrng v Hv)).
  rewrite Heq. reflexivity.
Qed.

Lemma selmer_mirror_singleton_fixed_bound :
  forall {G : Type} m (f : Z -> Z) (c0 : Z)
    (active_gens : list G) (fixed_cs : list (G -> Z)),
  0 < m ->
  (forall v, 0 <= v < m -> f v = v -> v = c0) ->
  NoDup (map (cocycle_vec m active_gens) fixed_cs) ->
  Forall (fun c => map f (cocycle_vec m active_gens c) =
                   cocycle_vec m active_gens c) fixed_cs ->
  (length fixed_cs <= 1)%nat.
Proof.
  intros G m f c0 active_gens fixed_cs Hm Hfix_val Hnd Hfix.
  replace (length fixed_cs) with (length (map (cocycle_vec m active_gens) fixed_cs))
    by apply length_map.
  assert (Hincl : incl (map (cocycle_vec m active_gens) fixed_cs)
                       [repeat c0 (length active_gens)]).
  { intros v Hv. apply in_map_iff in Hv as [c [<- Hc]].
    left. symmetry.
    rewrite Forall_forall in Hfix. specialize (Hfix c Hc).
    unfold cocycle_vec in *.
    rewrite map_map in Hfix.
    replace (length active_gens) with (length (map (fun g => res_red m (c g)) active_gens))
      by apply length_map.
    revert Hfix. clear -Hm Hfix_val.
    induction active_gens as [| g gs IH]; intros Hfix; [reflexivity |].
    cbn [map length repeat] in *.
    injection Hfix as Hhd Htl.
    f_equal.
    - apply Hfix_val; [apply Z.mod_pos_bound; exact Hm | exact Hhd].
    - apply IH. exact Htl. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hle.
  cbn [length] in Hle. exact Hle.
Qed.

(** Any [NoDup] list of reduced Selmer coordinate vectors on [gens] has
    cardinality at most [(Z.to_nat m) ^ (length gens)]. *)
Theorem selmer_cylinder_count_bound : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals (gens : list G) (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  (length cs <= (Z.to_nat m) ^ (length gens))%nat.
Proof.
  intros G m mulG chi locals gens cs Hm Hnd _.
  replace (length cs) with (length (map (cocycle_vec m gens) cs)) by apply length_map.
  assert (Hincl : incl (map (cocycle_vec m gens) cs)
                       (cart_pow (res_box m) (length gens))).
  { intros v Hv. apply in_map_iff in Hv as [c [<- _]].
    apply cocycle_vec_in_res_box. exact Hm. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hle.
  rewrite cart_pow_length, res_box_length in Hle by lia.
  exact Hle.
Qed.

(** Sharpened count when local constraints kill all generators outside
    [active_gens]: the Selmer cardinality drops to [(Z.to_nat m) ^ (length active_gens)]. *)
Corollary selmer_cylinder_active_count_bound : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals (active_gens : list G) (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  (length cs <= (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  intros G m mulG chi locals active_gens cs Hm Hnd Hsel.
  eapply selmer_cylinder_count_bound; eassumption.
Qed.

(** When 0 active generators remain (all places killed by local constraints),
    at most 1 Selmer class survives (trivial Selmer / denominator 1). *)
Corollary selmer_zero_active_unique : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m []) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  (length cs <= 1)%nat.
Proof.
  intros G m mulG chi locals cs Hm Hnd Hsel.
  pose proof (selmer_cylinder_active_count_bound m mulG chi locals [] cs Hm Hnd Hsel) as Hle.
  cbn [length Nat.pow] in Hle. exact Hle.
Qed.
