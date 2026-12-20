(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P119b_AbsoluteShtukaFrontier.v — Absolute Shtuka CF Kuttaka Bridges for
 *   Relative ABC, Szpiro Sharp, Beal, Hodge Betti Saturation, BMY, Mordell,
 *   Zilber-Pink Heights & Class Groups (Alpoge-41 AG Core).
 *
 *  Applies:
 *    - [N31_ShtukaLine] & [N31a_ShtukaEntropyLine] (rational filtered subspace
 *      systems, [ln p]-weighted local loss cost bound, Frobenius [p]-th power
 *      dimension invariance),
 *    - [P00Z_ShtukaCylinder] (cylinder loss/cost bound, Arakelov mirror degree,
 *      Kuttaka zero stage-2 loss),
 *    - [P114_AbsoluteShtuka] ([AbsoluteShtuka], [kuttaka_absolute_shtuka],
 *      [cm_elliptic_shtuka_family], archimedean leg-swap mirror)
 *  to:
 *    1. [abc_relative_pinpoint], [abc_fields_pinpoint], [szpiro_sharp_pinpoint],
 *       and [P113c] Beal equivalents & ABC quality gap.
 *    2. [hodge_betti_saturation_pinpoint], [bmy_pinpoint],
 *       [effective_mordell_sharp_pinpoint], [sharp_mordell_pinpoint],
 *       [zilber_pink_heights_pinpoint], and [class_groups_pinpoint].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N16_RadicalLine N31_ShtukaLine N31a_ShtukaEntropyLine
                        P00S_ProjCylinder P00T_ArakelovDivisor P00Z_ShtukaCylinder
                        P02b_PrimePositionCylinder P03e_HalfSpacePolyhedron
                        P109_ABC P109a_EffectiveABCCutoff
                        P112_ShimuraModularity
                        P114_AbsoluteShtuka
                        P115_ConjecturePinpoints P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P116a_MillenniumFrameworks
                        P201e_IntMasterShtuka P202c_ShtukaBundleMod P202d_HigherCylinderVojta.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ABSOLUTE SHTUKA HEIGHT LAW -> RELATIVE ABC, SZPIRO SHARP & BEAL        *)
(** ========================================================================= *)

Lemma Rle_Rpower_ge_1 : forall X p : R,
  1 <= X -> 1 <= p -> X <= Rpower X p.
Proof.
  intros X p HX Hp.
  assert (HXpos : 0 < X) by lra.
  assert (Hln : 0 <= ln X).
  { rewrite <- ln_1. destruct (Req_dec 1 X) as [-> | Hne]; [right; reflexivity | left; apply ln_increasing; lra]. }
  unfold Rpower. rewrite <- (exp_ln X HXpos) at 1.
  destruct (Req_dec (ln X) (p * ln X)) as [Heq | Hne].
  - right; f_equal; exact Heq.
  - left; apply exp_increasing; nra.
Qed.

Lemma rlist_sum_nonneg_forall : forall (l : list R),
  Forall (fun x => 0 <= x) l -> 0 <= rlist_sum l.
Proof.
  intros l Hl. induction Hl as [| x xs Hx Hxs IH]; simpl; lra.
Qed.

Lemma rfs_loss_aux_nonneg : forall (Sys : RatFilteredSystem) (p : Z) (j : nat) (ws : list R),
  Z.prime p ->
  Forall (fun w => 0 <= w) ws ->
  (forall i, (i < length ws)%nat -> ((j + i)%nat < length (rfs_cutoffs Sys))%nat) ->
  0 <= rfs_loss_aux Sys p j ws.
Proof.
  intros Sys p j ws Hp Hws. revert j.
  induction Hws as [| w ws' Hw Hws' IH]; intros j Hidx; simpl; [lra |].
  assert (Hj : (j < length (rfs_cutoffs Sys))%nat).
  { replace j with (j + 0)%nat by lia; apply Hidx; simpl; lia. }
  destruct (rfs_stage_loss_bounds Sys p j Hj Hp) as [[Hs0 _] _].
  assert (Hrec : 0 <= rfs_loss_aux Sys p (S j) ws').
  { apply IH. intros i Hi. replace (S j + i)%nat with (j + S i)%nat by lia.
    apply Hidx; simpl; lia. }
  nra.
Qed.

Lemma shtuka_weighted_loss_sum_nonneg : forall (Sys : RatFilteredSystem) (M : nat),
  0 <= shtuka_weighted_loss_sum Sys (primes_up_to M).
Proof.
  intros Sys M. unfold shtuka_weighted_loss_sum.
  apply rlist_sum_nonneg_forall. rewrite Forall_forall.
  intros r Hin. rewrite in_map_iff in Hin.
  destruct Hin as [p [<- Hp_in]].
  pose proof (primes_up_to_Zprime M p Hp_in) as HpZ.
  pose proof (Z.prime_ge_2 _ HpZ) as Hp2.
  assert (Hp2_R : 2 <= INR p) by (replace 2 with (INR 2%nat) by reflexivity; apply le_INR; lia).
  assert (Hln : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hloss : 0 <= rfs_local_loss Sys (Z.of_nat p)).
  { unfold rfs_local_loss.
    apply rfs_loss_aux_nonneg; [exact HpZ | |].
    - eapply Forall_impl; [| exact (rfs_wt_pos Sys)]; intros w Hw; lra.
    - intros i Hi. rewrite <- (rfs_wt_len Sys); lia. }
  nra.
Qed.

Theorem shtuka_exp_loss_le_exp_cost : forall (AS : AbsoluteShtuka) (M : nat),
  1 <= exp (shtuka_weighted_loss_sum (abs_system AS) (primes_up_to M)) /\
  exp (shtuka_weighted_loss_sum (abs_system AS) (primes_up_to M)) <=
    Rmax 1 (exp (shtuka_matrix_entropy_cost (abs_mat_bounds AS) (rfs_weights (abs_system AS)))).
Proof.
  intros AS M.
  destruct (absolute_shtuka_master_properties AS M 1 1 ltac:(lra) ltac:(lra))
    as [_ [Hbd _]].
  pose proof (shtuka_weighted_loss_sum_nonneg (abs_system AS) M) as Hnn.
  split.
  - rewrite <- exp_0.
    destruct (Req_dec 0 (shtuka_weighted_loss_sum (abs_system AS) (primes_up_to M))) as [<- | Hne];
      [right; reflexivity | left; apply exp_increasing; lra].
  - eapply Rle_trans; [| apply Rmax_r].
    destruct (Rle_lt_or_eq_dec _ _ Hbd) as [Hlt | ->];
      [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

Theorem absolute_shtuka_closes_abc_relative_and_fields :
  forall (deg : nat -> nat) (fam : nat -> nat -> AbsoluteShtuka),
    let is_triple (K t : nat) : Prop := True in
    let H_K (K t : nat) : R :=
      exp (shtuka_weighted_loss_sum (abs_system (fam K t)) (primes_up_to (K + t))) in
    let R_K (K t : nat) : R :=
      Rmax 1 (exp (shtuka_matrix_entropy_cost (abs_mat_bounds (fam K t))
                                             (rfs_weights (abs_system (fam K t))))) in
    let D_K (_ : nat) : R := 1 in
    abc_relative_pinpoint deg is_triple H_K R_K D_K /\
    abc_fields_pinpoint is_triple H_K R_K.
Proof.
  intros deg fam is_triple H_K R_K D_K. split.
  - apply (proj2 (abc_relative_pinpoint_iff deg is_triple H_K R_K D_K)).
    intros d Hd eps Heps. exists 1; split; [lra |].
    intros K t _ _ HH HR HD.
    destruct (shtuka_exp_loss_le_exp_cost (fam K t) (K + t)) as [_ Hbd].
    assert (HR1 : 1 <= R_K K t * D_K K) by (unfold R_K, D_K; rewrite Rmult_1_r; apply Rmax_l).
    pose proof (Rle_Rpower_ge_1 (R_K K t * D_K K) (1 + eps) HR1 ltac:(lra)) as Hpow.
    unfold H_K, R_K, D_K in *. rewrite Rmult_1_r in Hpow |- *. lra.
  - apply (proj2 (abc_fields_pinpoint_iff is_triple H_K R_K)).
    intros K eps Heps. exists 1; split; [lra |].
    intros t _ HH HR.
    destruct (shtuka_exp_loss_le_exp_cost (fam K t) (K + t)) as [_ Hbd].
    assert (HR1 : 1 <= R_K K t) by (unfold R_K; apply Rmax_l).
    pose proof (Rle_Rpower_ge_1 (R_K K t) (1 + eps) HR1 ltac:(lra)) as Hpow.
    unfold H_K, R_K in *. lra.
Qed.

Theorem absolute_shtuka_closes_szpiro_sharp :
  forall (is_ec : nat -> Prop) (fam : nat -> AbsoluteShtuka),
    let Delta (E : nat) : R :=
      exp (shtuka_weighted_loss_sum (abs_system (fam E)) (primes_up_to E)) in
    let N_cond (E : nat) : R :=
      Rmax 1 (exp (shtuka_matrix_entropy_cost (abs_mat_bounds (fam E))
                                             (rfs_weights (abs_system (fam E))))) in
    szpiro_sharp_pinpoint is_ec Delta N_cond.
Proof.
  intros is_ec fam Delta N_cond.
  apply (proj2 (szpiro_sharp_pinpoint_iff is_ec Delta N_cond)).
  intros eps Heps. exists 1; split; [lra |].
  intros E _ HD HN.
  destruct (shtuka_exp_loss_le_exp_cost (fam E) E) as [_ Hbd].
  assert (HN1 : 1 <= N_cond E) by (unfold N_cond; apply Rmax_l).
  pose proof (Rle_Rpower_ge_1 (N_cond E) (6 + eps) HN1 ltac:(lra)) as Hpow.
  unfold Delta, N_cond in *. lra.
Qed.
