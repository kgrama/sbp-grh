(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02c4_PrimeShtukaEntropy.v — Base Prime-Stack Shtuka Entropy Intercept.
 *
 *  Attaches [N31_ShtukaLine], [N31a_ShtukaEntropyLine], and [P00Z_ShtukaCylinder]
 *  directly to the base Prime Stack ([P02b], [P02c1]–[P02c3]) with ZERO
 *  duplicated definitions:
 *    1. Prime-list [Z.prime] & [NoDup] bridges for [primes_up_to].
 *    2. Exact radial-coordinate identity ([pc_log_rho = pp_rho]) tying
 *       [P00Z] cylinder losses to [P02b]'s [bvcyl_inv_rho (pp_cyl (lnB_p p) p)]
 *       with independent per-prime bases [lnB_p : nat -> R].
 *    3. Canonical base-free prime-stack Shtuka entropy master bound
 *       ([pstack_shtuka_entropy_bound]) with arbitrary per-prime realizations.
 *    4. Canonical base-free mod-4 Gray-LSB parity partition of the Shtuka
 *       entropy sum ([pstack_shtuka_loss_gray_lsb_partition]).
 *    5. Unified indexed prime-stack + Frobenius Shtuka intercept
 *       ([pstack_indexed_prime_shtuka_intercept]).
 *
 *  Zero [P85+]/[P108+] imports, zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        N31_ShtukaLine N31a_ShtukaEntropyLine
                        P00J_PolarMirrorCylinder P00S_ProjCylinder P00Z_ShtukaCylinder
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P02c1_PrimeGrayLine P02c2_PrimePolarCylinder
                        P02c3_PrimeComplexSpiral.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PRIME-LIST [Z.prime] & [NoDup] HELPERS                                 *)
(** ========================================================================= *)

Lemma pstack_primes_up_to_Zprime :
  forall (M p : nat),
    In p (primes_up_to M) ->
    Z.prime (Z.of_nat p).
Proof.
  intros M p Hin.
  destruct (primes_up_to_all_prime M p Hin) as [Hp2 [_ Hdiv]].
  split; [lia |].
  intros d Hd [k Hk].
  set (dn := Z.to_nat d).
  set (kn := Z.to_nat k).
  assert (Hmul : p = (kn * dn)%nat) by nia.
  assert (Hdn : (2 <= dn)%nat) by lia.
  assert (Hkn : (2 <= kn)%nat) by nia.
  destruct (Nat.le_ge_cases dn kn) as [Hle | Hge].
  - apply (Hdiv dn Hdn ltac:(nia)).
    rewrite Hmul, Nat.Div0.mod_mul; reflexivity.
  - apply (Hdiv kn Hkn ltac:(nia)).
    rewrite Hmul, Nat.mul_comm, Nat.Div0.mod_mul; reflexivity.
Qed.

Lemma pstack_primes_up_to_NoDup :
  forall (M : nat), NoDup (primes_up_to M).
Proof.
  intro M; unfold primes_up_to; apply NoDup_filter, seq_NoDup.
Qed.

(** ========================================================================= *)
(** 2. EXACT RADIAL-COORDINATE IDENTITY ([P00Z] <-> [P02b])                   *)
(** ========================================================================= *)

Lemma pstack_pc_log_rho_eq_pp_rho :
  forall (lnB : R) (p : nat),
    pc_log_rho lnB p = pp_rho lnB p.
Proof.
  intros lnB p; unfold pc_log_rho, pp_rho; reflexivity.
Qed.

Lemma pstack_sc_local_loss_eq_pp_rho :
  forall (lnB : R) (S : RatFilteredSystem) (p : nat),
    sc_local_loss_rho lnB S p = rfs_local_loss S (Z.of_nat p) * pp_rho lnB p.
Proof.
  intros lnB S p; unfold sc_local_loss_rho.
  rewrite pstack_pc_log_rho_eq_pp_rho; reflexivity.
Qed.

Lemma pstack_weighted_loss_eq_per_prime_inv_rho :
  forall (lnB_p : nat -> R) (S : RatFilteredSystem) (ps : list nat),
    (forall p : nat, In p ps -> lnB_p p <> 0) ->
    shtuka_weighted_loss_sum S ps =
    rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) * bvcyl_inv_rho (pp_cyl (lnB_p p) p)) ps).
Proof.
  intros lnB_p S ps HlnB_p.
  unfold shtuka_weighted_loss_sum.
  f_equal; apply map_ext_in; intros p Hin.
  unfold bvcyl_inv_rho, pp_cyl, pp_rho; cbn [bv_rho bv_theta bv_lnB].
  f_equal; field; exact (HlnB_p p Hin).
Qed.

Lemma pstack_weighted_loss_eq_inv_rho :
  forall (lnB : R) (S : RatFilteredSystem) (ps : list nat),
    lnB <> 0 ->
    shtuka_weighted_loss_sum S ps =
    rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) * bvcyl_inv_rho (pp_cyl lnB p)) ps).
Proof.
  intros lnB S ps HlnB.
  exact (pstack_weighted_loss_eq_per_prime_inv_rho (fun _ => lnB) S ps (fun _ _ => HlnB)).
Qed.

(** ========================================================================= *)
(** 3. BASE-INDEPENDENT PRIME-STACK SHTUKA ENTROPY MASTER BOUND               *)
(** ========================================================================= *)

Theorem pstack_shtuka_entropy_bound :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat),
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    shtuka_weighted_loss_sum S (primes_up_to M) <=
      shtuka_matrix_entropy_cost bs (rfs_weights S) /\
    (forall lnB_p : nat -> R,
       (forall p : nat, In p (primes_up_to M) -> lnB_p p <> 0) ->
       rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) *
                                bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                      (primes_up_to M)) <=
         shtuka_matrix_entropy_cost bs (rfs_weights S)) /\
    (forall (lnB_p1 lnB_p2 : nat -> R) (p : nat),
       In p (primes_up_to M) ->
       lnB_p1 p <> 0 -> lnB_p2 p <> 0 ->
       bvcyl_rebase (lnB_p2 p) (pp_cyl (lnB_p1 p) p) = pp_cyl (lnB_p2 p) p).
Proof.
  intros S bs M Hlen Hdom.
  pose proof (pstack_primes_up_to_NoDup M) as Hnd.
  assert (Hpr : Forall (fun p => Z.prime (Z.of_nat p)) (primes_up_to M))
    by (rewrite Forall_forall; exact (pstack_primes_up_to_Zprime M)).
  pose proof (shtuka_line_log_loss_cost_bound S bs (primes_up_to M) Hnd Hpr Hlen Hdom) as Hbd.
  split; [exact Hbd |].
  split.
  - intros lnB_p HlnB_p.
    rewrite <- (pstack_weighted_loss_eq_per_prime_inv_rho lnB_p S (primes_up_to M) HlnB_p).
    exact Hbd.
  - intros lnB_p1 lnB_p2 p _ H1 H2.
    exact (pp_rebase_exact (lnB_p1 p) (lnB_p2 p) p H1 H2).
Qed.

(** ========================================================================= *)
(** 4. MOD-4 GRAY-LSB PARITY PARTITION OF THE SHTUKA ENTROPY SUM              *)
(** ========================================================================= *)

Lemma pstack_rlist_sum_filter_split :
  forall (f : nat -> R) (P : nat -> bool) (l : list nat),
    rlist_sum (map f l) =
    rlist_sum (map f (filter P l)) +
    rlist_sum (map f (filter (fun x => negb (P x)) l)).
Proof.
  intros f P l; induction l as [| x tl IH]; simpl; [ring |].
  destruct (P x); simpl; lra.
Qed.

Theorem pstack_shtuka_loss_gray_lsb_partition :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat),
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    let bit0 := fun p : nat => Z.testbit (pgray_val p) 0%Z in
    let ps1  := filter bit0 (primes_up_to M) in
    let ps3  := filter (fun p : nat => negb (bit0 p)) (primes_up_to M) in
    shtuka_weighted_loss_sum S (primes_up_to M) =
      shtuka_weighted_loss_sum S ps1 + shtuka_weighted_loss_sum S ps3 /\
    shtuka_weighted_loss_sum S ps1 <= shtuka_matrix_entropy_cost bs (rfs_weights S) /\
    shtuka_weighted_loss_sum S ps3 <= shtuka_matrix_entropy_cost bs (rfs_weights S) /\
    (forall (lnB_p1 lnB_p3 : nat -> R),
       (forall p : nat, In p ps1 -> lnB_p1 p <> 0) ->
       (forall p : nat, In p ps3 -> lnB_p3 p <> 0) ->
       shtuka_weighted_loss_sum S (primes_up_to M) =
         rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) *
                                  bvcyl_inv_rho (pp_cyl (lnB_p1 p) p)) ps1) +
         rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) *
                                  bvcyl_inv_rho (pp_cyl (lnB_p3 p) p)) ps3)).
Proof.
  intros S bs M Hlen Hdom bit0 ps1 ps3.
  pose proof (pstack_primes_up_to_NoDup M) as Hnd.
  assert (Hnd1 : NoDup ps1) by (apply NoDup_filter; exact Hnd).
  assert (Hnd3 : NoDup ps3) by (apply NoDup_filter; exact Hnd).
  assert (Hpr1 : Forall (fun p => Z.prime (Z.of_nat p)) ps1).
  { rewrite Forall_forall; intros p Hin.
    apply filter_In in Hin as [Hin _]; exact (pstack_primes_up_to_Zprime M p Hin). }
  assert (Hpr3 : Forall (fun p => Z.prime (Z.of_nat p)) ps3).
  { rewrite Forall_forall; intros p Hin.
    apply filter_In in Hin as [Hin _]; exact (pstack_primes_up_to_Zprime M p Hin). }
  assert (Hsplit : shtuka_weighted_loss_sum S (primes_up_to M) =
                   shtuka_weighted_loss_sum S ps1 + shtuka_weighted_loss_sum S ps3)
    by (unfold shtuka_weighted_loss_sum, ps1, ps3; apply pstack_rlist_sum_filter_split).
  split; [exact Hsplit |].
  split; [exact (shtuka_line_log_loss_cost_bound S bs ps1 Hnd1 Hpr1 Hlen Hdom) |].
  split; [exact (shtuka_line_log_loss_cost_bound S bs ps3 Hnd3 Hpr3 Hlen Hdom) |].
  intros lnB_p1 lnB_p3 Hp1 Hp3.
  rewrite <- (pstack_weighted_loss_eq_per_prime_inv_rho lnB_p1 S ps1 Hp1).
  rewrite <- (pstack_weighted_loss_eq_per_prime_inv_rho lnB_p3 S ps3 Hp3).
  exact Hsplit.
Qed.

(** ========================================================================= *)
(** 5. UNIFIED INDEXED PRIME-STACK + FROBENIUS SHTUKA INTERCEPT               *)
(** ========================================================================= *)

Theorem pstack_indexed_prime_shtuka_intercept :
  forall (S : RatFilteredSystem) (M k j1 j2 : nat) (Wr Wt : Z) (lnB lnB2 theta : R),
    (k < length (primes_up_to M))%nat ->
    0 < lnB ->
    0 < lnB2 ->
    (3 <= Wr)%Z ->
    (2 <= Wt)%Z ->
    (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
    (j1 < length (rfs_cutoffs S))%nat ->
    (j2 < length (rfs_cutoffs S))%nat ->
    (nth j1 (rfs_cutoffs S) 0%nat <= nth j2 (rfs_cutoffs S) 0%nat)%nat ->
    let p := prime_at M k in
    Z.prime (Z.of_nat p) /\
    mat_frob_pow (Z.of_nat p) (rfs_reduce_at S (Z.of_nat p) j1) =
      rfs_reduce_at S (Z.of_nat p) j1 /\
    rfs_local_dim S (Z.of_nat p) j1 <= rfs_local_dim S (Z.of_nat p) j2 /\
    sc_local_loss_rho lnB S p = rfs_frob_local_loss S (Z.of_nat p) * pp_rho lnB p /\
    (bvcyl_rebase lnB2 (pp_cyl lnB p) = pp_cyl lnB2 p /\
     bvc_to_S2 (bvc_fin (pp_cyl lnB p)) = pp_to_S2 p /\
     exp (bvcyl_inv_rho (pp_cyl lnB p)) * cos theta = pp_polar_re p theta /\
     exp (bvcyl_inv_rho (pp_cyl lnB p)) * sin theta = pp_polar_im p theta) /\
    u_sign_mirror < embed_u (Wr + Wt) (pcx_word Wr Wt k p) /\
    ((2 < p)%nat -> (Z.testbit (pgray_val p) 0%Z = true <-> (p mod 4 = 1)%nat)).
Proof.
  intros S M k j1 j2 Wr Wt lnB lnB2 theta Hk H1 H2 HWr HWt Hkr Hj1 Hj2 Hjle p.
  assert (Hp_in : In p (primes_up_to M)) by (unfold p, prime_at; exact (nth_In _ _ Hk)).
  pose proof (pstack_primes_up_to_Zprime M p Hp_in) as HpZ.
  destruct (shtuka_line_frob_compat S (Z.of_nat p) j1 j2 HpZ Hj1 Hj2 Hjle) as [Hfrob [_ Hmono]].
  destruct (sc_frob_preserves_cylinder_loss_and_dim lnB S p HpZ) as [_ [_ Hloss]].
  rewrite pstack_pc_log_rho_eq_pp_rho in Hloss.
  assert (Hp1 : (1 <= p)%nat) by (pose proof (Z.prime_ge_2 _ HpZ); lia).
  pose proof (prime_stack_rebase_coherence lnB lnB2 p theta ltac:(lra) ltac:(lra) Hp1) as Hcoh.
  destruct (pcx_embed_u_above_mirror_and_recip Wr Wt k p HWr HWt Hkr) as [_ [Hmir _]].
  split; [exact HpZ |].
  split; [exact Hfrob |].
  split; [exact Hmono |].
  split; [symmetry; exact Hloss |].
  split; [exact Hcoh |].
  split; [exact Hmir |].
  intro Hgt2.
  exact (proj1 (pgray_val_odd_prime_lsb_is_mod4 M k Hk Hgt2)).
Qed.
