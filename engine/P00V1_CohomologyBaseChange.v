(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00V1_CohomologyBaseChange.v — Cylinder Base Change, Finite Kummer /
 *   Greenberg-Wiles Ratio, and Kunneth / P^1 Leray-Hirsch Formulas
 *   (CNN-placed extension of P00V_SelmerCylinder, P00R_CylinderEquivalence,
 *    and P00S_ProjCylinder).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia List Reals Lra.
From SBP Require Import N17_SiegelPigeonholeLine N19_ResidueModLine
                        N20_AffineCocycleLine N20a_BlochKatoCohomLine
                        P00R_CylinderEquivalence P00S_ProjCylinder
                        P00V_SelmerCylinder.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. CYLINDER BASE-CHANGE EQUIVALENCE (SmoothBaseChange / BaseChange)       *)
(** ========================================================================= *)

Definition pred_ext {G : Type} (L : (G -> Z) -> Prop) : Prop :=
  forall c1 c2 : G -> Z, (forall g, c1 g = c2 g) -> L c1 -> L c2.

Lemma local_kill_ext : forall {G : Type} (m : Z) (g : G),
  pred_ext (local_kill m g).
Proof.
  intros G m g c1 c2 Heq H. unfold local_kill in *. rewrite <- Heq. exact H.
Qed.

Definition pullback_locals {H G : Type} (psi : G -> H)
    (locals : list ((G -> Z) -> Prop)) : list ((H -> Z) -> Prop) :=
  map (fun L cH => L (fun g => cH (psi g))) locals.

Theorem selmer_base_change_pullback :
  forall {H G : Type} m (mulH : H -> H -> H) (mulG : G -> G -> G)
    (phi : H -> G) (psi : G -> H) (chi : G -> Z)
    locals (c : G -> Z),
  (forall x y, phi (mulH x y) = mulG (phi x) (phi y)) ->
  (forall g, phi (psi g) = g) ->
  Forall pred_ext locals ->
  in_selmer_cylinder m mulG chi locals c ->
  in_selmer_cylinder m mulH (fun h => chi (phi h)) (pullback_locals psi locals)
    (fun h => c (phi h)).
Proof.
  intros H G m mulH mulG phi psi chi locals c Hhom Hsec Hext [Hcoc Hloc].
  split.
  - eapply cocycle_pullback; eassumption.
  - unfold pullback_locals. rewrite Forall_map.
    induction locals as [| L ls IH]; constructor;
      inversion Hext as [| ? ? HL_ext Hext_tl]; subst;
      inversion Hloc as [| ? ? HL_c Hloc_tl]; subst.
    + eapply HL_ext; [| exact HL_c]. intros g. rewrite Hsec. reflexivity.
    + apply IH; assumption.
Qed.

Theorem selmer_base_change_trivial_iff :
  forall {H G : Type} m (mulH : H -> H -> H) (mulG : G -> G -> G)
    (phi : H -> G) (psi : G -> H) (chi : G -> Z) locals,
  (forall x y, phi (mulH x y) = mulG (phi x) (phi y)) ->
  (forall g, phi (psi g) = g) ->
  (forall h, psi (phi h) = h) ->
  Forall pred_ext locals ->
  (selmer_trivial m mulG chi locals <->
   selmer_trivial m mulH (fun h => chi (phi h)) (pullback_locals psi locals)).
Proof.
  intros H G m mulH mulG phi psi chi locals Hhom Hsec Hret Hext.
  assert (Hhom_psi : forall x y, psi (mulG x y) = mulH (psi x) (psi y)).
  { intros x y. rewrite <- (Hsec x), <- (Hsec y), <- Hhom, !Hret. reflexivity. }
  split; intros Htriv c Hsel.
  - set (cG := fun g => c (psi g)).
    assert (HselG : in_selmer_cylinder m mulG chi locals cG).
    { destruct Hsel as [Hcoc Hloc]. split.
      - intros x y. unfold cG. rewrite Hhom_psi.
        pose proof (Hcoc (psi x) (psi y)) as Hc. cbn beta in Hc.
        rewrite Hsec in Hc. exact Hc.
      - unfold pullback_locals in Hloc. rewrite Forall_map in Hloc. exact Hloc. }
    destruct (Htriv cG HselG) as [u Hu].
    exists u. intros h.
    pose proof (Hu (phi h)) as Hph.
    unfold cG, coboundary in *. rewrite Hret in Hph. exact Hph.
  - set (cH := fun h => c (phi h)).
    assert (HselH : in_selmer_cylinder m mulH (fun h => chi (phi h))
                       (pullback_locals psi locals) cH).
    { unfold cH. eapply selmer_base_change_pullback; eassumption. }
    destruct (Htriv cH HselH) as [u Hu].
    exists u. intros g.
    pose proof (Hu (psi g)) as Hpg.
    unfold cH, coboundary in Hpg |- *. cbn beta in Hpg.
    rewrite Hsec in Hpg. exact Hpg.
Qed.

Theorem selmer_base_change_count_bound :
  forall {H G : Type} m (mulH : H -> H -> H) (mulG : G -> G -> G)
    (phi : H -> G) (psi : G -> H) (chi : G -> Z)
    locals (gens : list G) (cs : list (G -> Z)),
  0 < m ->
  (forall x y, phi (mulH x y) = mulG (phi x) (phi y)) ->
  (forall g, phi (psi g) = g) ->
  Forall pred_ext locals ->
  NoDup (map (cocycle_vec m (map psi gens)) (map (fun c h => c (phi h)) cs)) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  (length cs <= (Z.to_nat m) ^ (length gens))%nat.
Proof.
  intros H G m mulH mulG phi psi chi locals gens cs Hm Hhom Hsec Hext Hnd Hcs.
  pose proof (selmer_cylinder_count_bound m mulH (fun h => chi (phi h))
                (pullback_locals psi locals) (map psi gens)
                (map (fun c h => c (phi h)) cs) Hm Hnd) as Hle.
  rewrite !length_map in Hle. apply Hle.
  rewrite Forall_map. eapply Forall_impl; [| exact Hcs].
  intros c Hc. eapply selmer_base_change_pullback; eassumption.
Qed.

Theorem cylinder_base_change_height_equiv :
  forall (p : rcyl_cont) (lnB1 lnB2 : R) (H1 : (0 < lnB1)%R) (H2 : (0 < lnB2)%R) (l : list nat),
  cyl_decode (rcyl_to_e (rcyl_transport p lnB1 H1)) = cyl_decode (rcyl_to_e p) /\
  (pc_coord_height lnB2 l = (lnB1 / lnB2) * pc_coord_height lnB1 l)%R.
Proof.
  intros p lnB1 lnB2 H1 H2 l. split.
  - apply rcyl_equiv_iff_decode_eq, rcyl_transport_preserves_cyl.
  - apply pc_coord_height_rebase_scale; lra.
Qed.

(** ========================================================================= *)
(** 2. KUMMER FINITENESS & GREENBERG-WILES EULER RATIO                        *)
(** ========================================================================= *)

Theorem kummer_finiteness_pow_bound :
  forall {G : Type} l (k : nat) (mulG : G -> G -> G) (chi : G -> Z)
    locals1 locals2 (gens : list G) (cs : list (G -> Z)),
  0 < l ->
  NoDup (map (cocycle_vec (l ^ Z.of_nat k) gens) cs) ->
  Forall (in_selmer_cylinder (l ^ Z.of_nat k) mulG chi (locals1 ++ locals2)) cs ->
  (length cs <= (Z.to_nat (l ^ Z.of_nat k)) ^ (length gens))%nat /\
  Forall (in_selmer_cylinder (l ^ Z.of_nat k) mulG chi locals1) cs.
Proof.
  intros G l k mulG chi locals1 locals2 gens cs Hl Hnd Hcs.
  assert (Hlk : 0 < l ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  split.
  - eapply selmer_cylinder_count_bound; eassumption.
  - eapply Forall_impl; [| exact Hcs].
    intros c Hc. destruct (selmer_cylinder_shrink_app _ _ _ _ _ _ Hc) as [H1 _]. exact H1.
Qed.

Fixpoint list_sum_ln (l : list nat) : R :=
  match l with
  | [] => 0%R
  | x :: xs => (ln (INR x) + list_sum_ln xs)%R
  end.

Lemma ln_list_prod_nat : forall l,
  Forall (fun x => (1 <= x)%nat) l ->
  ln (INR (list_prod_nat l)) = list_sum_ln l.
Proof.
  intros l H. induction H as [| x xs Hx Hxs IH]; simpl.
  - exact ln_1.
  - pose proof (list_prod_nat_pos xs Hxs) as Hxp.
    rewrite mult_INR, ln_mult; [rewrite IH; reflexivity | apply lt_0_INR; lia | apply lt_0_INR; lia].
Qed.

Theorem finite_greenberg_wiles_ratio :
  forall (sel_sz sel_dual_sz : nat) (loc_l loc_dual : list nat),
  (1 <= sel_sz)%nat ->
  (1 <= sel_dual_sz)%nat ->
  Forall (fun x => (1 <= x)%nat) loc_l ->
  Forall (fun x => (1 <= x)%nat) loc_dual ->
  (sel_sz * list_prod_nat loc_dual = sel_dual_sz * list_prod_nat loc_l)%nat ->
  (ln (INR sel_sz) - ln (INR sel_dual_sz) =
   list_sum_ln loc_l - list_sum_ln loc_dual)%R.
Proof.
  intros sel_sz sel_dual_sz loc_l loc_dual Hsel Hdu Hl Hld Heq.
  pose proof (list_prod_nat_pos loc_l Hl) as Hlp.
  pose proof (list_prod_nat_pos loc_dual Hld) as Hdp.
  assert (Hln : ln (INR (sel_sz * list_prod_nat loc_dual)) =
                ln (INR (sel_dual_sz * list_prod_nat loc_l)))
    by (rewrite Heq; reflexivity).
  rewrite !mult_INR in Hln.
  rewrite !ln_mult in Hln by (apply lt_0_INR; lia).
  rewrite (ln_list_prod_nat loc_dual Hld), (ln_list_prod_nat loc_l Hl) in Hln.
  lra.
Qed.

(** ========================================================================= *)
(** 3. FINITE KUNNETH, EULER CHARACTERISTIC & P^1 LERAY-HIRSCH FORMULA        *)
(** ========================================================================= *)

Fixpoint total_betti (b : list nat) : nat :=
  match b with
  | [] => 0%nat
  | x :: xs => (x + total_betti xs)%nat
  end.

Fixpoint euler_char (b : list nat) : Z :=
  match b with
  | [] => 0
  | x :: xs => Z.of_nat x - euler_char xs
  end.

Fixpoint betti_add (b1 b2 : list nat) : list nat :=
  match b1, b2 with
  | [], _ => b2
  | _, [] => b1
  | x :: xs, y :: ys => (x + y)%nat :: betti_add xs ys
  end.

Definition betti_scale (k : nat) (b : list nat) : list nat :=
  map (Nat.mul k) b.

Fixpoint kunneth_betti (b1 b2 : list nat) : list nat :=
  match b1 with
  | [] => []
  | x :: xs => betti_add (betti_scale x b2) (0%nat :: kunneth_betti xs b2)
  end.

Lemma total_betti_add : forall b1 b2,
  total_betti (betti_add b1 b2) = (total_betti b1 + total_betti b2)%nat.
Proof.
  induction b1 as [| x xs IH]; destruct b2 as [| y ys]; simpl; try lia.
  rewrite IH. lia.
Qed.

Lemma euler_char_add : forall b1 b2,
  euler_char (betti_add b1 b2) = euler_char b1 + euler_char b2.
Proof.
  induction b1 as [| x xs IH]; destruct b2 as [| y ys]; simpl; try ring.
  rewrite IH, Nat2Z.inj_add. ring.
Qed.

Lemma total_betti_scale : forall k b,
  total_betti (betti_scale k b) = (k * total_betti b)%nat.
Proof.
  intros k b. induction b as [| y ys IH]; simpl; [lia | rewrite IH; lia].
Qed.

Lemma euler_char_scale : forall k b,
  euler_char (betti_scale k b) = Z.of_nat k * euler_char b.
Proof.
  intros k b. induction b as [| y ys IH]; simpl; [ring |].
  rewrite IH, Nat2Z.inj_mul. ring.
Qed.

Lemma betti_add_nth : forall b1 b2 d,
  nth d (betti_add b1 b2) 0%nat = (nth d b1 0%nat + nth d b2 0%nat)%nat.
Proof.
  induction b1 as [| x xs IH]; destruct b2 as [| y ys]; destruct d as [| d'];
    simpl; try lia; apply IH.
Qed.

Lemma betti_scale_nth : forall k b d,
  nth d (betti_scale k b) 0%nat = (k * nth d b 0%nat)%nat.
Proof.
  intros k b. induction b as [| y ys IH]; intros [| d']; simpl; try lia; apply IH.
Qed.

Theorem kunneth_total_betti : forall b1 b2,
  total_betti (kunneth_betti b1 b2) = (total_betti b1 * total_betti b2)%nat.
Proof.
  induction b1 as [| x xs IH]; intros b2; simpl; [lia |].
  rewrite total_betti_add, total_betti_scale. cbn [total_betti].
  rewrite IH. lia.
Qed.

Theorem kunneth_euler_char : forall b1 b2,
  euler_char (kunneth_betti b1 b2) = euler_char b1 * euler_char b2.
Proof.
  induction b1 as [| x xs IH]; intros b2; simpl; [ring |].
  rewrite euler_char_add, euler_char_scale. cbn [euler_char].
  rewrite IH. ring.
Qed.

(** Cohomology of P^1 = [H^0 = 1, H^1 = 0, H^2 = c_1(O(1)) = 1]. *)
Definition p1_betti : list nat := [1%nat; 0%nat; 1%nat].

Lemma p1_invariants :
  total_betti p1_betti = 2%nat /\ euler_char p1_betti = 2.
Proof.
  split; reflexivity.
Qed.

Lemma nth_zero_singleton : forall d,
  nth d [0%nat] 0%nat = 0%nat.
Proof.
  intros [| [| d']]; reflexivity.
Qed.

Theorem leray_hirsch_p1_nth : forall b d,
  nth d (kunneth_betti p1_betti b) 0%nat =
  (nth d b 0%nat + nth d (0%nat :: 0%nat :: b) 0%nat)%nat.
Proof.
  intros b d. unfold p1_betti. cbn [kunneth_betti].
  rewrite betti_add_nth, betti_scale_nth.
  destruct d as [| d1]; cbn [nth]; [lia |].
  rewrite betti_add_nth, betti_scale_nth.
  destruct d1 as [| d2]; cbn [nth]; [lia |].
  rewrite betti_add_nth, betti_scale_nth, nth_zero_singleton.
  lia.
Qed.

Theorem leray_hirsch_p1_invariants : forall b,
  total_betti (kunneth_betti p1_betti b) = (2 * total_betti b)%nat /\
  euler_char (kunneth_betti p1_betti b) = 2 * euler_char b.
Proof.
  intros b.
  rewrite kunneth_total_betti, kunneth_euler_char.
  destruct p1_invariants as [Ht He]. rewrite Ht, He. split; [lia | ring].
Qed.
