(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00V_SelmerCylinderCompMirror.v — Complement Mirror & Intercept Distinctness
 *
 *  Part of [P00V_SelmerCylinder]: defines the bitwise/complement mirror
 *  [v |-> m - 1 - v] on residues and coordinate vectors, proves virtual
 *  even-[m] fixed-point vanishing and odd-[m] [(m - 1) / 2] intercepts,
 *  proves strict intercept disjointness from [res_neg_mirror], and shows
 *  both mirrors preserve Selmer injectivity and count bounds.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia.
From SBP Require Import N17_SiegelPigeonholeLine N19_ResidueModLine N20_AffineCocycleLine
                        P00V_SelmerCylinderCore P00V_SelmerCylinderNegMirror.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 3C. BITWISE/COMPLEMENT MIRROR [v |-> m - 1 - v] & INTERCEPT DISTINCTNESS  *)
(** ========================================================================= *)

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
  eapply (selmer_mirror_singleton_fixed_bound m (res_comp_mirror m) ((m - 1) / 2));
    [exact Hm | | exact Hnd | exact Hfix].
  intros v Hv Hfv. apply (res_comp_mirror_fix_odd m v Hm Hodd Hv). exact Hfv.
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
  { intros v Hv x Hx. apply in_map_iff in Hv as [c [<- _]].
    exact (cocycle_vec_entry_range m active_gens c x Hm Hx). }
  assert (Hnd_neg : NoDup (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs)).
  { rewrite <- (map_map (cocycle_vec m active_gens) (vec_neg_mirror m) cs).
    apply (NoDup_map_invol_on_range m (vec_neg_mirror m));
      [intros v Hv; apply vec_neg_mirror_invol; assumption | exact Hnd | exact Hrng]. }
  assert (Hnd_comp : NoDup (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs)).
  { rewrite <- (map_map (cocycle_vec m active_gens) (vec_comp_mirror m) cs).
    apply (NoDup_map_invol_on_range m (vec_comp_mirror m));
      [intros v Hv; apply vec_comp_mirror_invol; assumption | exact Hnd | exact Hrng]. }
  pose proof (selmer_cylinder_active_count_bound m mulG chi locals active_gens cs Hm Hnd Hsel) as Hbnd.
  repeat split; [exact Hnd_neg | exact Hnd_comp | rewrite length_map; exact Hbnd | rewrite length_map; exact Hbnd].
Qed.
