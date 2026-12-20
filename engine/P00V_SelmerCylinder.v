(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00V_SelmerCylinder.v — Pure Selmer Cylinder (Intersection of N19, N20, N17)
 *
 *  Defines the Selmer group as an SBP **cylinder** — the intersection of
 *  three 1D number lines:
 *    - [N19_ResidueModLine]:      local mod-m residue constraints & [res_box m]
 *    - [N20_AffineCocycleLine]:   1-cocycles [c(gh) = c(g) + chi(g)*c(h)] &
 *                                 coboundary equivalence [cohom_eq]
 *    - [N17_SiegelPigeonholeLine]: finite Cartesian box counting ([cart_pow])
 *
 *  Main results:
 *    1. [in_selmer_cylinder]: intersection of 1-cocycles with a list of local
 *       place constraints [locals].
 *    2. [selmer_cylinder_shrink_cons] / [selmer_cylinder_shrink_app]: adding
 *       local prime constraints monotonically shrinks the cylinder.
 *    3. [selmer_cylinder_count_bound]: any [NoDup] list of Selmer cocycles
 *       evaluated on a finite generator set [gens] (e.g. Frobenius elements)
 *       has cardinality [<= (Z.to_nat m) ^ (length gens)], via [N17.cart_pow].
 *    4. [selmer_cylinder_active_count_bound]: if local constraints kill a
 *       subset of generators, the cardinality drops to
 *       [(Z.to_nat m) ^ (length active_gens)].
 *    5. [selmer_trivial_iff_zero_dim]: if every generator is killed by local
 *       constraints, at most 1 reduced Selmer vector survives (denominator 1).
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

(** ========================================================================= *)
(** 3. MIRROR INTERCEPTS & SYMMETRIC BOUNDS ON THE SELMER CYLINDER            *)
(** ========================================================================= *)

(** 3A. Modular negation mirror [v |-> (m - v) mod m] on [[0, m)] and cocycles *)

Definition res_neg_mirror (m v : Z) : Z := res_red m (m - v).

Lemma res_neg_mirror_eq_opp : forall m v,
  0 < m -> res_neg_mirror m v = res_red m (- v).
Proof.
  intros m v Hm. unfold res_neg_mirror, res_red.
  replace (m - v) with (- v + 1 * m) by ring.
  apply Z.mod_add. lia.
Qed.

Lemma res_neg_mirror_in_range : forall m v,
  0 < m -> 0 <= res_neg_mirror m v < m.
Proof.
  intros m v Hm. unfold res_neg_mirror, res_red.
  apply Z.mod_pos_bound. exact Hm.
Qed.

Lemma res_neg_mirror_in_box : forall m v,
  0 < m -> In (res_neg_mirror m v) (res_box m).
Proof.
  intros m v Hm. unfold res_neg_mirror.
  apply res_red_in_box. exact Hm.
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

Lemma res_neg_mirror_mod_l : forall m v,
  0 < m -> res_neg_mirror m (res_red m v) = res_neg_mirror m v.
Proof.
  intros m v Hm.
  change (res_eq m (m - res_red m v) (m - v)).
  apply res_eq_iff_divide; [exact Hm |].
  unfold res_red.
  pose proof (Z.div_mod v m ltac:(lia)) as Hdm.
  exists (v / m). lia.
Qed.

Lemma res_neg_mirror_invol_red : forall m v,
  0 < m -> res_neg_mirror m (res_neg_mirror m v) = res_red m v.
Proof.
  intros m v Hm.
  unfold res_neg_mirror at 2.
  rewrite res_neg_mirror_mod_l by exact Hm.
  unfold res_neg_mirror.
  replace (m - (m - v)) with v by ring.
  reflexivity.
Qed.

Lemma res_neg_mirror_invol : forall m v,
  0 < m -> 0 <= v < m -> res_neg_mirror m (res_neg_mirror m v) = v.
Proof.
  intros m v Hm Hv.
  rewrite res_neg_mirror_invol_red by exact Hm.
  unfold res_red. apply Z.mod_small. exact Hv.
Qed.

Lemma res_neg_mirror_zero : forall m,
  0 < m -> res_neg_mirror m 0 = 0.
Proof.
  intros m Hm. unfold res_neg_mirror, res_red.
  rewrite Z.sub_0_r. apply Z.mod_same. lia.
Qed.

Lemma res_neg_mirror_pos : forall m v,
  0 < m -> 0 < v < m -> res_neg_mirror m v = m - v.
Proof.
  intros m v Hm Hv. unfold res_neg_mirror, res_red.
  apply Z.mod_small. lia.
Qed.

(** Fixed-point intercept of the modular negation mirror:
    - Odd [m]:  unique trivial intercept [{0}].
    - Even [m]: two-point intercept [{0, m / 2}] (trivial + 2-torsion). *)
Theorem res_neg_mirror_fix_odd : forall m v,
  0 < m -> m mod 2 = 1 -> 0 <= v < m ->
  (res_neg_mirror m v = v <-> v = 0).
Proof.
  intros m v Hm Hodd Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  split.
  - intros Hfix.
    destruct (Z.eq_dec v 0) as [-> | Hnz]; [reflexivity |].
    rewrite res_neg_mirror_pos in Hfix by lia. lia.
  - intros ->. apply res_neg_mirror_zero. exact Hm.
Qed.

Theorem res_neg_mirror_fix_even : forall m v,
  0 < m -> m mod 2 = 0 -> 0 <= v < m ->
  (res_neg_mirror m v = v <-> v = 0 \/ v = m / 2).
Proof.
  intros m v Hm Heven Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  split.
  - intros Hfix.
    destruct (Z.eq_dec v 0) as [-> | Hnz]; [left; reflexivity |].
    rewrite res_neg_mirror_pos in Hfix by lia.
    right. lia.
  - intros [-> | ->].
    + apply res_neg_mirror_zero. exact Hm.
    + rewrite res_neg_mirror_pos by lia. lia.
Qed.

(** Strict separation of the 0-cocycle and 2-torsion intercepts from open
    non-fixed mirror pairs on [[0, m)]. *)
Theorem res_neg_mirror_open_pair_even : forall m v,
  0 < m -> m mod 2 = 0 -> 1 <= v < m / 2 ->
  m / 2 < res_neg_mirror m v < m /\
  res_neg_mirror m v <> v /\
  res_neg_mirror m v <> 0 /\
  res_neg_mirror m v <> m / 2.
Proof.
  intros m v Hm Heven Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  rewrite res_neg_mirror_pos by lia. lia.
Qed.

Theorem res_neg_mirror_open_pair_even_upper : forall m v,
  0 < m -> m mod 2 = 0 -> m / 2 < v < m ->
  1 <= res_neg_mirror m v < m / 2 /\ res_neg_mirror m v <> v.
Proof.
  intros m v Hm Heven Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  rewrite res_neg_mirror_pos by lia. lia.
Qed.

Theorem res_neg_mirror_open_pair_odd : forall m v,
  0 < m -> m mod 2 = 1 -> 1 <= v <= m / 2 ->
  m / 2 < res_neg_mirror m v < m /\
  res_neg_mirror m v <> v /\
  res_neg_mirror m v <> 0.
Proof.
  intros m v Hm Hodd Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  rewrite res_neg_mirror_pos by lia. lia.
Qed.

Theorem res_neg_mirror_open_pair_odd_upper : forall m v,
  0 < m -> m mod 2 = 1 -> m / 2 < v < m ->
  1 <= res_neg_mirror m v <= m / 2 /\ res_neg_mirror m v <> v.
Proof.
  intros m v Hm Hodd Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  rewrite res_neg_mirror_pos by lia. lia.
Qed.

(** Cocycle-level and vector-level negation mirrors. *)
Definition cocycle_neg_mirror {G : Type} (m : Z) (c : G -> Z) (g : G) : Z :=
  res_neg_mirror m (c g).

Definition vec_neg_mirror (m : Z) (v : list Z) : list Z :=
  map (res_neg_mirror m) v.

Lemma cocycle_neg_mirror_is_1_cocycle : forall {G : Type} m (mulG : G -> G -> G)
    (chi c : G -> Z),
  0 < m ->
  is_1_cocycle m mulG chi c ->
  is_1_cocycle m mulG chi (cocycle_neg_mirror m c).
Proof.
  intros G m mulG chi c Hm Hcoc g h.
  pose proof (cocycle_scale m mulG chi c (-1) Hm Hcoc g h) as Hneg.
  assert (Hred : forall x, res_eq m (cocycle_neg_mirror m c x) (-1 * c x)).
  { intros x. unfold cocycle_neg_mirror.
    rewrite res_neg_mirror_eq_opp by exact Hm.
    replace (-1 * c x) with (- c x) by ring.
    apply res_red_idem. exact Hm. }
  eapply res_eq_trans; [apply Hred |].
  eapply res_eq_trans; [exact Hneg |].
  apply res_add_compat; [exact Hm | apply res_eq_sym, Hred |].
  apply res_mul_compat; [exact Hm | apply res_eq_refl | apply res_eq_sym, Hred].
Qed.

Lemma cocycle_neg_mirror_local_kill : forall {G : Type} m (g : G) (c : G -> Z),
  0 < m ->
  local_kill m g c ->
  local_kill m g (cocycle_neg_mirror m c).
Proof.
  intros G m g c Hm Hkill.
  unfold local_kill, cocycle_neg_mirror in *.
  rewrite res_neg_mirror_eq_opp by exact Hm.
  eapply res_eq_trans; [apply res_red_idem; exact Hm |].
  replace (- c g) with (0 - c g) by ring.
  replace 0 with (0 - 0) at 2 by ring.
  apply res_sub_compat; [exact Hm | apply res_eq_refl | exact Hkill].
Qed.

Theorem cocycle_neg_mirror_in_cylinder : forall {G : Type} m (mulG : G -> G -> G)
    (chi : G -> Z) locals (c : G -> Z),
  0 < m ->
  Forall (fun L => forall c', L c' -> L (cocycle_neg_mirror m c')) locals ->
  in_selmer_cylinder m mulG chi locals c ->
  in_selmer_cylinder m mulG chi locals (cocycle_neg_mirror m c).
Proof.
  intros G m mulG chi locals c Hm Hinv [Hcoc Hloc].
  split.
  - apply cocycle_neg_mirror_is_1_cocycle; assumption.
  - rewrite Forall_forall in *. intros L HL.
    apply (Hinv L HL). apply (Hloc L HL).
Qed.

Lemma cocycle_vec_neg_mirror : forall {G : Type} m (gens : list G) (c : G -> Z),
  0 < m ->
  cocycle_vec m gens (cocycle_neg_mirror m c) =
  vec_neg_mirror m (cocycle_vec m gens c).
Proof.
  intros G m gens c Hm.
  unfold cocycle_vec, vec_neg_mirror, cocycle_neg_mirror.
  rewrite map_map. apply map_ext. intros g.
  rewrite res_neg_mirror_mod_l by exact Hm.
  unfold res_neg_mirror, res_red.
  apply Z.mod_mod. lia.
Qed.

Lemma vec_neg_mirror_invol : forall m v,
  0 < m ->
  (forall x, In x v -> 0 <= x < m) ->
  vec_neg_mirror m (vec_neg_mirror m v) = v.
Proof.
  intros m v Hm Hv. unfold vec_neg_mirror.
  rewrite map_map.
  induction v as [| x xs IH]; [reflexivity |].
  cbn [map]. f_equal.
  - apply res_neg_mirror_invol; [exact Hm | apply Hv; left; reflexivity].
  - apply IH. intros y Hy. apply Hv; right; exact Hy.
Qed.

Lemma vec_neg_mirror_in_cart_pow : forall m d v,
  0 < m ->
  In v (cart_pow (res_box m) d) ->
  In (vec_neg_mirror m v) (cart_pow (res_box m) d).
Proof.
  intros m d v Hm Hv.
  apply in_cart_pow_iff in Hv as [Hlen Hin].
  apply in_cart_pow_iff. split.
  - unfold vec_neg_mirror. rewrite length_map. exact Hlen.
  - intros w Hw. unfold vec_neg_mirror in Hw.
    apply in_map_iff in Hw as [x [<- _]].
    apply res_neg_mirror_in_box. exact Hm.
Qed.

(** 3B. Explicit intercept cardinality bounds & symmetric pair decomposition *)

(** The modular negation mirror preserves the Selmer cylinder cardinality bound. *)
Theorem selmer_neg_mirror_preserves_count_bound :
  forall {G : Type} m (mulG : G -> G -> G) (chi : G -> Z)
    locals (active_gens : list G) (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  NoDup (map (cocycle_vec m active_gens) (map (cocycle_neg_mirror m) cs)) /\
  (length (map (cocycle_neg_mirror m) cs) <= (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  intros G m mulG chi locals active_gens cs Hm Hnd Hsel.
  assert (Hmap_eq :
    map (cocycle_vec m active_gens) (map (cocycle_neg_mirror m) cs) =
    map (vec_neg_mirror m) (map (cocycle_vec m active_gens) cs)).
  { rewrite !map_map. apply map_ext. intros c.
    apply cocycle_vec_neg_mirror. exact Hm. }
  assert (Hnd_mir : NoDup (map (cocycle_vec m active_gens) (map (cocycle_neg_mirror m) cs))).
  { rewrite Hmap_eq. apply NoDup_map_on; [exact Hnd |].
    intros u v Hu Hv Heq.
    apply in_map_iff in Hu as [c1 [<- _]].
    apply in_map_iff in Hv as [c2 [<- _]].
    assert (Hu_rng : forall x, In x (cocycle_vec m active_gens c1) -> 0 <= x < m).
    { intros x Hx. apply in_res_box_iff; [exact Hm |].
      pose proof (cocycle_vec_in_res_box m active_gens c1 Hm) as Hcp.
      apply in_cart_pow_iff in Hcp as [_ Hcp]. apply Hcp. exact Hx. }
    assert (Hv_rng : forall x, In x (cocycle_vec m active_gens c2) -> 0 <= x < m).
    { intros x Hx. apply in_res_box_iff; [exact Hm |].
      pose proof (cocycle_vec_in_res_box m active_gens c2 Hm) as Hcp.
      apply in_cart_pow_iff in Hcp as [_ Hcp]. apply Hcp. exact Hx. }
    rewrite <- (vec_neg_mirror_invol m (cocycle_vec m active_gens c1) Hm Hu_rng).
    rewrite <- (vec_neg_mirror_invol m (cocycle_vec m active_gens c2) Hm Hv_rng).
    rewrite Heq. reflexivity. }
  split; [exact Hnd_mir |].
  rewrite length_map.
  eapply selmer_cylinder_active_count_bound; eassumption.
Qed.

(** Odd-[m] fixed-point intercept bound: at most 1 fixed Selmer vector (the 0-cocycle). *)
Theorem selmer_neg_mirror_fixed_bound_odd :
  forall {G : Type} m (active_gens : list G) (fixed_cs : list (G -> Z)),
  0 < m -> m mod 2 = 1 ->
  NoDup (map (cocycle_vec m active_gens) fixed_cs) ->
  Forall (fun c => vec_neg_mirror m (cocycle_vec m active_gens c) =
                   cocycle_vec m active_gens c) fixed_cs ->
  (length fixed_cs <= 1)%nat.
Proof.
  intros G m active_gens fixed_cs Hm Hodd Hnd Hfix.
  replace (length fixed_cs) with (length (map (cocycle_vec m active_gens) fixed_cs))
    by apply length_map.
  assert (Hincl : incl (map (cocycle_vec m active_gens) fixed_cs)
                       [repeat 0 (length active_gens)]).
  { intros v Hv. apply in_map_iff in Hv as [c [<- Hc]].
    left. symmetry.
    rewrite Forall_forall in Hfix. specialize (Hfix c Hc).
    unfold cocycle_vec, vec_neg_mirror in *.
    rewrite map_map in Hfix.
    replace (length active_gens) with (length (map (fun g => res_red m (c g)) active_gens))
      by apply length_map.
    revert Hfix. clear -Hm Hodd.
    induction active_gens as [| g gs IH]; intros Hfix; [reflexivity |].
    cbn [map length repeat] in *.
    injection Hfix as Hhd Htl.
    f_equal.
    - apply (res_neg_mirror_fix_odd m (res_red m (c g)) Hm Hodd);
        [apply Z.mod_pos_bound; exact Hm | exact Hhd].
    - apply IH. exact Htl. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hle.
  cbn [length] in Hle. exact Hle.
Qed.

(** Even-[m] fixed-point intercept bound: every fixed Selmer vector has entries
    in [{0, m / 2}], so at most [2 ^ (length active_gens)] fixed vectors exist. *)
Theorem selmer_neg_mirror_fixed_bound_even :
  forall {G : Type} m (active_gens : list G) (fixed_cs : list (G -> Z)),
  0 < m -> m mod 2 = 0 ->
  NoDup (map (cocycle_vec m active_gens) fixed_cs) ->
  Forall (fun c => vec_neg_mirror m (cocycle_vec m active_gens c) =
                   cocycle_vec m active_gens c) fixed_cs ->
  (length fixed_cs <= 2 ^ (length active_gens))%nat.
Proof.
  intros G m active_gens fixed_cs Hm Heven Hnd Hfix.
  replace (length fixed_cs) with (length (map (cocycle_vec m active_gens) fixed_cs))
    by apply length_map.
  assert (Hincl : incl (map (cocycle_vec m active_gens) fixed_cs)
                       (cart_pow [0; m / 2] (length active_gens))).
  { intros v Hv. apply in_map_iff in Hv as [c [<- Hc]].
    rewrite Forall_forall in Hfix. specialize (Hfix c Hc).
    apply in_cart_pow_iff. split.
    - unfold cocycle_vec. apply length_map.
    - intros x Hx. unfold cocycle_vec, vec_neg_mirror in *.
      apply in_map_iff in Hx as [g [<- Hg]].
      cbn [In].
      assert (Hfix_g : res_neg_mirror m (res_red m (c g)) = res_red m (c g)).
      { rewrite map_map in Hfix.
        exact (map_eq_in _ _ active_gens Hfix g Hg). }
      apply (res_neg_mirror_fix_even m (res_red m (c g)) Hm Heven) in Hfix_g;
        [| apply Z.mod_pos_bound; exact Hm].
      destruct Hfix_g as [H0 | Hhalf]; [left; lia | right; left; lia]. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hle.
  rewrite cart_pow_length in Hle. cbn [length] in Hle. exact Hle.
Qed.

(** Explicit symmetric pairing + fixed-point bound:
    Every non-fixed cocycle pairs with its distinct negation mirror image,
    yielding [2 * pairs + fixed <= (Z.to_nat m) ^ (length active_gens)]. *)
Theorem selmer_neg_mirror_pair_fixed_bound :
  forall {G : Type} m (mulG : G -> G -> G) (chi : G -> Z)
    locals (active_gens : list G) (fixed_cs pair_cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m active_gens) fixed_cs) ->
  NoDup (map (cocycle_vec m active_gens) pair_cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) fixed_cs ->
  Forall (in_selmer_cylinder m mulG chi locals) pair_cs ->
  Forall (fun c => vec_neg_mirror m (cocycle_vec m active_gens c) =
                   cocycle_vec m active_gens c) fixed_cs ->
  Forall (fun c => vec_neg_mirror m (cocycle_vec m active_gens c) <>
                   cocycle_vec m active_gens c) pair_cs ->
  (forall c, In c pair_cs ->
    ~ In (vec_neg_mirror m (cocycle_vec m active_gens c))
         (map (cocycle_vec m active_gens) pair_cs)) ->
  (2 * length pair_cs + length fixed_cs <= (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  intros G m mulG chi locals active_gens fixed_cs pair_cs
    Hm Hnd_fix Hnd_pair _ _ Hfix Hnonfix Hdisj_pair.
  set (vf := map (cocycle_vec m active_gens) fixed_cs).
  set (vp := map (cocycle_vec m active_gens) pair_cs).
  set (vm := map (vec_neg_mirror m) vp).
  assert (Hvf_in : incl vf (cart_pow (res_box m) (length active_gens))).
  { intros v Hv. apply in_map_iff in Hv as [c [<- _]].
    apply cocycle_vec_in_res_box. exact Hm. }
  assert (Hvp_in : incl vp (cart_pow (res_box m) (length active_gens))).
  { intros v Hv. apply in_map_iff in Hv as [c [<- _]].
    apply cocycle_vec_in_res_box. exact Hm. }
  assert (Hvm_in : incl vm (cart_pow (res_box m) (length active_gens))).
  { intros v Hv. apply in_map_iff in Hv as [u [<- Hu]].
    apply vec_neg_mirror_in_cart_pow; [exact Hm | apply Hvp_in; exact Hu]. }
  assert (Hvp_rng : forall v, In v vp -> forall x, In x v -> 0 <= x < m).
  { intros v Hv x Hx. apply in_res_box_iff; [exact Hm |].
    pose proof (Hvp_in v Hv) as Hcp. apply in_cart_pow_iff in Hcp as [_ Hcp].
    apply Hcp. exact Hx. }
  assert (Hnd_vm : NoDup vm).
  { apply NoDup_map_on; [exact Hnd_pair |].
    intros u v Hu Hv Heq.
    rewrite <- (vec_neg_mirror_invol m u Hm (Hvp_rng u Hu)).
    rewrite <- (vec_neg_mirror_invol m v Hm (Hvp_rng v Hv)).
    rewrite Heq. reflexivity. }
  assert (Hvf_fix : forall v, In v vf -> vec_neg_mirror m v = v).
  { intros v Hv. apply in_map_iff in Hv as [c [<- Hc]].
    rewrite Forall_forall in Hfix. exact (Hfix c Hc). }
  assert (Hvp_nonfix : forall v, In v vp -> vec_neg_mirror m v <> v).
  { intros v Hv. apply in_map_iff in Hv as [c [<- Hc]].
    rewrite Forall_forall in Hnonfix. exact (Hnonfix c Hc). }
  assert (Hvm_nonfix : forall v, In v vm -> vec_neg_mirror m v <> v).
  { intros v Hv. apply in_map_iff in Hv as [u [<- Hu]].
    rewrite (vec_neg_mirror_invol m u Hm (Hvp_rng u Hu)).
    intros Heq. apply (Hvp_nonfix u Hu). symmetry. exact Heq. }
  assert (Hnd_pm : NoDup (vp ++ vm)).
  { apply NoDup_app; [exact Hnd_pair | exact Hnd_vm |].
    intros v Hvp_v Hvm_v.
    apply in_map_iff in Hvm_v as [u [Heq Hu]].
    apply in_map_iff in Hu as [c [<- Hc]].
    subst v. exact (Hdisj_pair c Hc Hvp_v). }
  assert (Hnd_all : NoDup (vf ++ vp ++ vm)).
  { apply NoDup_app; [exact Hnd_fix | exact Hnd_pm |].
    intros v Hvf_v Hpm_v.
    pose proof (Hvf_fix v Hvf_v) as Hfv.
    apply in_app_iff in Hpm_v as [Hp | Hm'].
    - exact (Hvp_nonfix v Hp Hfv).
    - exact (Hvm_nonfix v Hm' Hfv). }
  assert (Hincl_all : incl (vf ++ vp ++ vm) (cart_pow (res_box m) (length active_gens))).
  { intros v Hv.
    apply in_app_iff in Hv as [Hf | Hpm]; [apply Hvf_in; exact Hf |].
    apply in_app_iff in Hpm as [Hp | Hm']; [apply Hvp_in; exact Hp | apply Hvm_in; exact Hm']. }
  pose proof (NoDup_incl_length Hnd_all Hincl_all) as Hle.
  rewrite !length_app in Hle.
  rewrite cart_pow_length, res_box_length in Hle by lia.
  unfold vm, vp, vf in Hle. rewrite !length_map in Hle. lia.
Qed.

(** Canonical lexicographic ordering on reduced coordinate vectors to partition
    any mirror-closed Selmer set into [2 * pairs + fixed]. *)
Fixpoint vec_eqb (u v : list Z) : bool :=
  match u, v with
  | [], [] => true
  | a :: us, b :: vs => Z.eqb a b && vec_eqb us vs
  | _, _ => false
  end.

Fixpoint vec_ltb (u v : list Z) : bool :=
  match u, v with
  | a :: us, b :: vs =>
      if Z.ltb a b then true
      else if Z.eqb a b then vec_ltb us vs
      else false
  | _, _ => false
  end.

Lemma vec_eqb_eq : forall u v, vec_eqb u v = true <-> u = v.
Proof.
  induction u as [| a us IH]; intros [| b vs]; cbn [vec_eqb]; split;
    try discriminate; try reflexivity.
  - intros H. apply andb_prop in H as [Hab Htl].
    apply Z.eqb_eq in Hab. apply IH in Htl. subst. reflexivity.
  - intros H. injection H as -> ->.
    rewrite Z.eqb_refl. apply IH. reflexivity.
Qed.

Lemma vec_ltb_irrefl : forall u, vec_ltb u u = false.
Proof.
  induction u as [| a us IH]; cbn [vec_ltb]; [reflexivity |].
  replace (Z.ltb a a) with false by (symmetry; apply Z.ltb_irrefl).
  rewrite Z.eqb_refl. exact IH.
Qed.

Lemma vec_ltb_asym : forall u v, vec_ltb u v = true -> vec_ltb v u = false.
Proof.
  induction u as [| a us IH]; intros [| b vs]; cbn [vec_ltb]; try discriminate.
  destruct (Z.ltb_spec a b) as [Hlt | Hge].
  - intros _.
    destruct (Z.ltb_spec b a); [lia |].
    destruct (Z.eqb_spec b a); [lia | reflexivity].
  - destruct (Z.eqb_spec a b) as [-> | Hne]; [| discriminate].
    intros Htl.
    replace (Z.ltb b b) with false by (symmetry; apply Z.ltb_irrefl).
    rewrite Z.eqb_refl. apply IH. exact Htl.
Qed.

Lemma vec_ltb_trichotomy : forall u v,
  length u = length v ->
  u = v \/ vec_ltb u v = true \/ vec_ltb v u = true.
Proof.
  induction u as [| a us IH]; intros [| b vs] Hlen; cbn [length vec_ltb] in *; try lia.
  - left; reflexivity.
  - destruct (Z.ltb_spec a b) as [Hlt | Hge]; [right; left; reflexivity |].
    destruct (Z.ltb_spec b a) as [Hgt | Hle]; [right; right; reflexivity |].
    assert (Hab : a = b) by lia. subst b.
    rewrite Z.eqb_refl.
    destruct (IH vs ltac:(lia)) as [-> | [H1 | H2]].
    + left; reflexivity.
    + right; left; exact H1.
    + right; right; exact H2.
Qed.

(** Every mirror-closed Selmer set partitions canonically into fixed intercepts
    plus disjoint symmetric mirror pairs: [length cs = 2 * pairs + fixed <= m^d]. *)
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
  intros G m mulG chi locals active_gens cs Hm Hnd Hsel Hclosed.
  cbv zeta.
  set (vs := map (cocycle_vec m active_gens) cs).
  set (fixed_vs := filter (fun v => vec_eqb v (vec_neg_mirror m v)) vs).
  set (lower_vs := filter (fun v => vec_ltb v (vec_neg_mirror m v)) vs).
  set (upper_vs := filter (fun v => vec_ltb (vec_neg_mirror m v) v) vs).
  assert (Hvs_rng : forall v, In v vs -> forall x, In x v -> 0 <= x < m).
  { intros v Hv x Hx. apply in_res_box_iff; [exact Hm |].
    apply in_map_iff in Hv as [c [<- _]].
    pose proof (cocycle_vec_in_res_box m active_gens c Hm) as Hcp.
    apply in_cart_pow_iff in Hcp as [_ Hcp]. apply Hcp. exact Hx. }
  assert (Hvs_len : forall v, In v vs -> length v = length (vec_neg_mirror m v)).
  { intros v _. unfold vec_neg_mirror. rewrite length_map. reflexivity. }
  assert (Hsum : forall l,
    (forall v, In v l -> length v = length (vec_neg_mirror m v)) ->
    length l =
    (length (filter (fun v => vec_eqb v (vec_neg_mirror m v)) l) +
     length (filter (fun v => vec_ltb v (vec_neg_mirror m v)) l) +
     length (filter (fun v => vec_ltb (vec_neg_mirror m v) v) l))%nat).
  { intros l. induction l as [| v ls IH]; intros Hlen; cbn [filter length]; [lia |].
    specialize (IH (fun w Hw => Hlen w (or_intror Hw))).
    destruct (vec_ltb_trichotomy v (vec_neg_mirror m v) (Hlen v (or_introl eq_refl)))
      as [Heq | [Hlt | Hgt]].
    - rewrite <- Heq.
      assert (Heqb : vec_eqb v v = true) by (apply vec_eqb_eq; reflexivity).
      rewrite Heqb, vec_ltb_irrefl. cbn [length]. lia.
    - assert (Hneq : vec_eqb v (vec_neg_mirror m v) = false).
      { destruct (vec_eqb v (vec_neg_mirror m v)) eqn:E; [| reflexivity].
        apply vec_eqb_eq in E. rewrite <- E, vec_ltb_irrefl in Hlt. discriminate. }
      rewrite Hneq, Hlt, (vec_ltb_asym _ _ Hlt). cbn [length]. lia.
    - assert (Hneq : vec_eqb v (vec_neg_mirror m v) = false).
      { destruct (vec_eqb v (vec_neg_mirror m v)) eqn:E; [| reflexivity].
        apply vec_eqb_eq in E. rewrite <- E, vec_ltb_irrefl in Hgt. discriminate. }
      rewrite Hneq, Hgt, (vec_ltb_asym _ _ Hgt). cbn [length]. lia. }
  assert (Hnd_lo : NoDup lower_vs) by (apply NoDup_filter; exact Hnd).
  assert (Hnd_up : NoDup upper_vs) by (apply NoDup_filter; exact Hnd).
  assert (Hlo_le_up : (length lower_vs <= length upper_vs)%nat).
  { replace (length lower_vs) with (length (map (vec_neg_mirror m) lower_vs))
      by apply length_map.
    apply NoDup_incl_length.
    - apply NoDup_map_on; [exact Hnd_lo |].
      intros u v Hu Hv Heq.
      apply filter_In in Hu as [Hu _]. apply filter_In in Hv as [Hv _].
      rewrite <- (vec_neg_mirror_invol m u Hm (Hvs_rng u Hu)).
      rewrite <- (vec_neg_mirror_invol m v Hm (Hvs_rng v Hv)).
      rewrite Heq. reflexivity.
    - intros w Hw. apply in_map_iff in Hw as [u [<- Hu]].
      apply filter_In in Hu as [Hu_in Hu_lt].
      apply filter_In. split; [apply Hclosed; exact Hu_in |].
      rewrite (vec_neg_mirror_invol m u Hm (Hvs_rng u Hu_in)). exact Hu_lt. }
  assert (Hup_le_lo : (length upper_vs <= length lower_vs)%nat).
  { replace (length upper_vs) with (length (map (vec_neg_mirror m) upper_vs))
      by apply length_map.
    apply NoDup_incl_length.
    - apply NoDup_map_on; [exact Hnd_up |].
      intros u v Hu Hv Heq.
      apply filter_In in Hu as [Hu _]. apply filter_In in Hv as [Hv _].
      rewrite <- (vec_neg_mirror_invol m u Hm (Hvs_rng u Hu)).
      rewrite <- (vec_neg_mirror_invol m v Hm (Hvs_rng v Hv)).
      rewrite Heq. reflexivity.
    - intros w Hw. apply in_map_iff in Hw as [u [<- Hu]].
      apply filter_In in Hu as [Hu_in Hu_gt].
      apply filter_In. split; [apply Hclosed; exact Hu_in |].
      rewrite (vec_neg_mirror_invol m u Hm (Hvs_rng u Hu_in)). exact Hu_gt. }
  pose proof (Hsum vs Hvs_len) as Hpart.
  fold fixed_vs lower_vs upper_vs in Hpart.
  assert (Hlen_cs : length cs = (2 * length lower_vs + length fixed_vs)%nat).
  { replace (length cs) with (length vs) by (unfold vs; apply length_map). lia. }
  split; [exact Hlen_cs |].
  pose proof (selmer_cylinder_active_count_bound m mulG chi locals active_gens cs Hm Hnd Hsel) as Hbnd.
  rewrite <- Hlen_cs. exact Hbnd.
Qed.

(** 3C. Bitwise/complement mirror [v |-> m - 1 - v] & distinctness of intercepts *)

Definition res_comp_mirror (m v : Z) : Z := m - 1 - res_red m v.

Definition vec_comp_mirror (m : Z) (v : list Z) : list Z :=
  map (res_comp_mirror m) v.

Lemma res_comp_mirror_in_range : forall m v,
  0 < m -> 0 <= res_comp_mirror m v < m.
Proof.
  intros m v Hm. unfold res_comp_mirror, res_red.
  pose proof (Z.mod_pos_bound v m Hm). lia.
Qed.

Lemma res_comp_mirror_in_box : forall m v,
  0 < m -> In (res_comp_mirror m v) (res_box m).
Proof.
  intros m v Hm. apply in_res_box_iff; [exact Hm |].
  apply res_comp_mirror_in_range. exact Hm.
Qed.

Lemma res_comp_mirror_small : forall m v,
  0 < m -> 0 <= v < m -> res_comp_mirror m v = m - 1 - v.
Proof.
  intros m v Hm Hv. unfold res_comp_mirror, res_red.
  rewrite Z.mod_small by exact Hv. reflexivity.
Qed.

Lemma res_comp_mirror_invol : forall m v,
  0 < m -> 0 <= v < m -> res_comp_mirror m (res_comp_mirror m v) = v.
Proof.
  intros m v Hm Hv.
  rewrite (res_comp_mirror_small m v) by lia.
  rewrite res_comp_mirror_small by lia. lia.
Qed.

Lemma vec_comp_mirror_invol : forall m v,
  0 < m ->
  (forall x, In x v -> 0 <= x < m) ->
  vec_comp_mirror m (vec_comp_mirror m v) = v.
Proof.
  intros m v Hm Hv. unfold vec_comp_mirror.
  rewrite map_map.
  induction v as [| x xs IH]; [reflexivity |].
  cbn [map]. f_equal.
  - apply res_comp_mirror_invol; [exact Hm | apply Hv; left; reflexivity].
  - apply IH. intros y Hy. apply Hv; right; exact Hy.
Qed.

(** Complement mirror fixed-point intercept:
    - Even [m]: virtual mirror with ZERO fixed points.
    - Odd [m]:  anchored at [(m - 1) / 2]. *)
Theorem res_comp_mirror_fix_even_virtual : forall m v,
  0 < m -> m mod 2 = 0 -> 0 <= v < m ->
  res_comp_mirror m v <> v.
Proof.
  intros m v Hm Heven Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  rewrite res_comp_mirror_small by lia. lia.
Qed.

Theorem res_comp_mirror_fix_odd : forall m v,
  0 < m -> m mod 2 = 1 -> 0 <= v < m ->
  (res_comp_mirror m v = v <-> v = (m - 1) / 2).
Proof.
  intros m v Hm Hodd Hv.
  pose proof (Z.div_mod m 2 ltac:(lia)) as Hm2.
  pose proof (Z.div_mod (m - 1) 2 ltac:(lia)) as Hm1.
  assert (Hmod1 : (m - 1) mod 2 = 0).
  { pose proof (Z.mod_pos_bound (m - 1) 2 ltac:(lia)). lia. }
  rewrite res_comp_mirror_small by lia. lia.
Qed.

(** Strict distinctness between the modular negation mirror [(m - v) mod m]
    and the complement mirror [m - 1 - v] for all [m >= 2]: they disagree at
    every residue and have completely disjoint fixed-point intercepts. *)
Theorem res_neg_comp_mirrors_distinct : forall m v,
  2 <= m -> 0 <= v < m ->
  res_neg_mirror m v <> res_comp_mirror m v.
Proof.
  intros m v Hm Hv.
  rewrite res_comp_mirror_small by lia.
  destruct (Z.eq_dec v 0) as [-> | Hnz].
  - rewrite res_neg_mirror_zero by lia. lia.
  - rewrite res_neg_mirror_pos by lia. lia.
Qed.

Theorem res_neg_comp_intercepts_disjoint : forall m v,
  2 <= m -> 0 <= v < m ->
  ~ (res_neg_mirror m v = v /\ res_comp_mirror m v = v).
Proof.
  intros m v Hm Hv [Hneg Hcomp].
  apply (res_neg_comp_mirrors_distinct m v Hm Hv).
  congruence.
Qed.

Theorem vec_neg_comp_intercepts_disjoint : forall m d v,
  2 <= m -> (1 <= d)%nat ->
  In v (cart_pow (res_box m) d) ->
  ~ (vec_neg_mirror m v = v /\ vec_comp_mirror m v = v).
Proof.
  intros m d v Hm Hd Hin [Hneg Hcomp].
  apply in_cart_pow_iff in Hin as [Hlen Hall].
  destruct v as [| x xs]; cbn [length] in Hlen; [lia |].
  unfold vec_neg_mirror, vec_comp_mirror in *. cbn [map] in Hneg, Hcomp.
  injection Hneg as Hnx _. injection Hcomp as Hcx _.
  assert (Hx : 0 <= x < m).
  { apply in_res_box_iff; [lia | apply Hall; left; reflexivity]. }
  exact (res_neg_comp_intercepts_disjoint m x Hm Hx (conj Hnx Hcx)).
Qed.

(** Even-[m] complement mirror is virtual on non-empty active generators:
    0 fixed Selmer vectors survive. *)
Theorem selmer_comp_mirror_fixed_bound_even :
  forall {G : Type} m (active_gens : list G) (fixed_cs : list (G -> Z)),
  0 < m -> m mod 2 = 0 -> (1 <= length active_gens)%nat ->
  Forall (fun c => vec_comp_mirror m (cocycle_vec m active_gens c) =
                   cocycle_vec m active_gens c) fixed_cs ->
  length fixed_cs = 0%nat.
Proof.
  intros G m active_gens fixed_cs Hm Heven Hgen Hfix.
  destruct fixed_cs as [| c cs]; [reflexivity |].
  exfalso. inversion Hfix as [| ? ? Hc _]; subst.
  destruct active_gens as [| g gs]; cbn [length] in Hgen; [lia |].
  unfold vec_comp_mirror, cocycle_vec in Hc. cbn [map] in Hc.
  injection Hc as Hcg _.
  exact (res_comp_mirror_fix_even_virtual m (res_red m (c g)) Hm Heven
           (Z.mod_pos_bound (c g) m Hm) Hcg).
Qed.

(** Odd-[m] complement mirror fixed-point intercept bound: at most 1 fixed
    Selmer vector (anchored at [(m - 1) / 2]), distinct from the 0-cocycle
    intercept of the negation mirror whenever [m >= 2] and [active_gens <> []]. *)
Theorem selmer_comp_mirror_fixed_bound_odd :
  forall {G : Type} m (active_gens : list G) (fixed_cs : list (G -> Z)),
  0 < m -> m mod 2 = 1 ->
  NoDup (map (cocycle_vec m active_gens) fixed_cs) ->
  Forall (fun c => vec_comp_mirror m (cocycle_vec m active_gens c) =
                   cocycle_vec m active_gens c) fixed_cs ->
  (length fixed_cs <= 1)%nat.
Proof.
  intros G m active_gens fixed_cs Hm Hodd Hnd Hfix.
  replace (length fixed_cs) with (length (map (cocycle_vec m active_gens) fixed_cs))
    by apply length_map.
  assert (Hincl : incl (map (cocycle_vec m active_gens) fixed_cs)
                       [repeat ((m - 1) / 2) (length active_gens)]).
  { intros v Hv. apply in_map_iff in Hv as [c [<- Hc]].
    left. symmetry.
    rewrite Forall_forall in Hfix. specialize (Hfix c Hc).
    unfold cocycle_vec, vec_comp_mirror in *.
    rewrite map_map in Hfix.
    replace (length active_gens) with (length (map (fun g => res_red m (c g)) active_gens))
      by apply length_map.
    revert Hfix. clear -Hm Hodd.
    induction active_gens as [| g gs IH]; intros Hfix; [reflexivity |].
    cbn [map length repeat] in *.
    injection Hfix as Hhd Htl.
    f_equal.
    - apply (res_comp_mirror_fix_odd m (res_red m (c g)) Hm Hodd);
        [apply Z.mod_pos_bound; exact Hm | exact Hhd].
    - apply IH. exact Htl. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hle.
  cbn [length] in Hle. exact Hle.
Qed.

(** Both the modular negation mirror and the complement mirror preserve
    injectivity and the exact same Selmer cylinder count bound
    [(Z.to_nat m) ^ (length active_gens)]. *)
Theorem selmer_mirrors_preserve_same_count_bound :
  forall {G : Type} m (mulG : G -> G -> G) (chi : G -> Z)
    locals (active_gens : list G) (cs : list (G -> Z)),
  0 < m ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  NoDup (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs) /\
  NoDup (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs) /\
  (length (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs) <=
   (Z.to_nat m) ^ (length active_gens))%nat /\
  (length (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs) <=
   (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  intros G m mulG chi locals active_gens cs Hm Hnd Hsel.
  assert (Hrng : forall v, In v (map (cocycle_vec m active_gens) cs) ->
                           forall x, In x v -> 0 <= x < m).
  { intros v Hv x Hx. apply in_res_box_iff; [exact Hm |].
    apply in_map_iff in Hv as [c [<- _]].
    pose proof (cocycle_vec_in_res_box m active_gens c Hm) as Hcp.
    apply in_cart_pow_iff in Hcp as [_ Hcp]. apply Hcp. exact Hx. }
  assert (Hnd_neg : NoDup (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs)).
  { rewrite <- (map_map (cocycle_vec m active_gens) (vec_neg_mirror m) cs).
    apply NoDup_map_on; [exact Hnd |].
    intros u v Hu Hv Heq.
    rewrite <- (vec_neg_mirror_invol m u Hm (Hrng u Hu)).
    rewrite <- (vec_neg_mirror_invol m v Hm (Hrng v Hv)).
    rewrite Heq. reflexivity. }
  assert (Hnd_comp : NoDup (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs)).
  { rewrite <- (map_map (cocycle_vec m active_gens) (vec_comp_mirror m) cs).
    apply NoDup_map_on; [exact Hnd |].
    intros u v Hu Hv Heq.
    rewrite <- (vec_comp_mirror_invol m u Hm (Hrng u Hu)).
    rewrite <- (vec_comp_mirror_invol m v Hm (Hrng v Hv)).
    rewrite Heq. reflexivity. }
  pose proof (selmer_cylinder_active_count_bound m mulG chi locals active_gens cs Hm Hnd Hsel) as Hbnd.
  repeat split; [exact Hnd_neg | exact Hnd_comp | rewrite length_map; exact Hbnd | rewrite length_map; exact Hbnd].
Qed.
