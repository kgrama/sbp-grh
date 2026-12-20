(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Z_ShtukaCylinder.v — Shtuka Cylinder Promotion: Base-Variant Radial
 *   Loss, Arakelov Divisors, SBP Log-Bounds, Concrete Frobenius Compatibility
 *   & Rank-2 / Kuttaka Cylinder Packages.
 *
 *  Built strictly on [P00*] ([P00P_SbpLogHeights], [P00S_ProjCylinder],
 *  [P00T_ArakelovDivisor]) and [N*] ([N12], [N13], [N16], [N17a], [N31])
 *  with ZERO dependency on [P02*]/[P1xx]/[P2xx]:
 *    1. Rebased radial local loss [sc_local_loss_rho], [sc_total_loss_rho],
 *       cost bound [sc_loss_cost_bound_cylinder], and exact rebase scaling
 *       ([sc_rebase_scaling], [sc_loss_cost_ratio_base_invariant]).
 *    2. [P00T] Arakelov divisor promotion ([sc_arakelov_deg_nonpos] & mirror).
 *    3. [P00P] SBP log-bound promotion ([sc_exp_loss_sbp_log_bound]).
 *    4. Frobenius compatibility on cylinder losses ([sc_frob_preserves_cylinder_loss_and_dim]),
 *       rank-2 Hadamard matrix+entropy package, and Kuttaka zero stage-2 loss.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine N15_VonMangoldtLine
                        N16_RadicalLine N17a_LatticeCovolumeLine N31_ShtukaLine
                        N31a_ShtukaEntropyLine P00P_SbpLogHeights
                        P00S_ProjCylinder P00T_ArakelovDivisor.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SHTUKA CYLINDER RADIAL LOSS, COST BOUND & REBASE INVARIANCE            *)
(** ========================================================================= *)

Definition sc_local_loss_rho (lnB : R) (S : RatFilteredSystem) (p : nat) : R :=
  rfs_local_loss S (Z.of_nat p) * pc_log_rho lnB p.

Definition sc_total_loss_rho (lnB : R) (S : RatFilteredSystem) (ps : list nat) : R :=
  rlist_sum (map (sc_local_loss_rho lnB S) ps).

Definition sc_matrix_entropy_cost_rho (lnB : R) (bs qs : list R) : R :=
  shtuka_matrix_entropy_cost bs qs / lnB.

Lemma sc_total_loss_rho_eq : forall lnB S ps,
  sc_total_loss_rho lnB S ps = shtuka_weighted_loss_sum S ps / lnB.
Proof.
  intros lnB S ps; unfold sc_total_loss_rho, shtuka_weighted_loss_sum, sc_local_loss_rho, pc_log_rho.
  induction ps as [| p ps' IH]; simpl; [unfold Rdiv; ring |].
  rewrite IH; unfold Rdiv; ring.
Qed.

Theorem sc_loss_cost_bound_cylinder : forall lnB S bs ps,
  0 < lnB ->
  NoDup ps ->
  Forall (fun p => Z.prime (Z.of_nat p)) ps ->
  length bs = length (rfs_cutoffs S) ->
  Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
  sc_total_loss_rho lnB S ps <= sc_matrix_entropy_cost_rho lnB bs (rfs_weights S).
Proof.
  intros lnB S bs ps HlnB Hnd Hpr Hblen Hdom.
  rewrite sc_total_loss_rho_eq; unfold sc_matrix_entropy_cost_rho.
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HlnB |].
  exact (shtuka_line_log_loss_cost_bound S bs ps Hnd Hpr Hblen Hdom).
Qed.

Theorem sc_rebase_scaling : forall lnB1 lnB2 S ps,
  lnB1 <> 0 -> lnB2 <> 0 ->
  sc_total_loss_rho lnB2 S ps = (lnB1 / lnB2) * sc_total_loss_rho lnB1 S ps.
Proof.
  intros lnB1 lnB2 S ps H1 H2.
  rewrite !sc_total_loss_rho_eq; field; split; assumption.
Qed.

Theorem sc_loss_cost_ratio_base_invariant : forall lnB1 lnB2 S bs ps,
  0 < lnB1 -> 0 < lnB2 ->
  shtuka_matrix_entropy_cost bs (rfs_weights S) <> 0 ->
  sc_total_loss_rho lnB1 S ps / sc_matrix_entropy_cost_rho lnB1 bs (rfs_weights S) =
  sc_total_loss_rho lnB2 S ps / sc_matrix_entropy_cost_rho lnB2 bs (rfs_weights S).
Proof.
  intros lnB1 lnB2 S bs ps H1 H2 Hnz.
  rewrite !sc_total_loss_rho_eq; unfold sc_matrix_entropy_cost_rho.
  field; repeat split; lra.
Qed.

(** ========================================================================= *)
(** 2. ARAKELOV DIVISOR PROMOTION ([P00T_ArakelovDivisor]) & MIRROR           *)
(** ========================================================================= *)

Definition sc_stage_arakelov_div (lnB : R) (ps : list nat) (N : nat) (b : R) : ArakelovDivisor :=
  mk_arakelov_div
    (map (fun p => (p, 1%Z)) (filter (fun p => Nat.eqb (N mod p) 0) ps))
    (- (ln b / lnB)).

Lemma sc_ad_finite_deg_filter_eq : forall lnB (P : nat -> bool) (ps : list nat),
  ad_finite_deg lnB (map (fun p => (p, 1%Z)) (filter P ps)) =
  rlist_sum (map (fun p => (if P p then 1 else 0) * ln (INR p)) ps) / lnB.
Proof.
  intros lnB P ps. induction ps as [| p tl IH]; simpl.
  - unfold Rdiv. rewrite Rmult_0_l. reflexivity.
  - destruct (P p); simpl.
    + rewrite IH. unfold pc_log_rho, Rdiv. replace (IZR 1) with 1 by reflexivity.
      rewrite Rmult_plus_distr_r, !Rmult_1_l. reflexivity.
    + rewrite IH. unfold Rdiv. rewrite Rmult_0_l, Rplus_0_l. reflexivity.
Qed.

Theorem sc_arakelov_deg_nonpos : forall lnB ps N b,
  0 < lnB ->
  NoDup ps ->
  Forall (fun p => Z.prime (Z.of_nat p)) ps ->
  (1 <= N)%nat ->
  0 < b ->
  INR N <= b ->
  ad_deg lnB (sc_stage_arakelov_div lnB ps N b) <= 0.
Proof.
  intros lnB ps N b HlnB Hnd Hpr HN Hb HNb.
  unfold ad_deg, sc_stage_arakelov_div; cbn [ad_finite ad_arch].
  set (P := fun p => Nat.eqb (N mod p) 0).
  rewrite (sc_ad_finite_deg_filter_eq lnB P ps).
  assert (Hrad_le : rlist_sum (map (fun p => (if P p then 1 else 0) * ln (INR p)) ps) <= ln (INR (rad N))).
  { apply prime_div_log_sum_le_ln_rad; [exact Hnd | exact Hpr | exact HN |].
    rewrite Forall_forall; intros p Hpin; rewrite Forall_forall in Hpr;
      pose proof (Z.prime_ge_2 _ (Hpr p Hpin)) as Hp2.
    destruct (P p) eqn:Hp; [split; [lra | intro Hndiv] | split; [lra | intro Htmp; reflexivity]].
    exfalso; unfold P in Hp; apply Nat.eqb_eq in Hp; apply Hndiv.
    exists (N / p)%nat; pose proof (Nat.div_mod N p ltac:(lia)); lia. }
  assert (HlnN : ln (INR (rad N)) <= ln b).
  { eapply Rle_trans; [apply ln_rad_le; exact HN | apply ln_le_compat; [apply lt_0_INR; lia | exact HNb]]. }
  assert (Hdiv : rlist_sum (map (fun p => (if P p then 1 else 0) * ln (INR p)) ps) / lnB <= ln b / lnB)
    by (apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HlnB | lra]).
  lra.
Qed.

Theorem sc_arakelov_mirror_nonneg : forall lnB ps N b,
  0 < lnB ->
  NoDup ps ->
  Forall (fun p => Z.prime (Z.of_nat p)) ps ->
  (1 <= N)%nat ->
  0 < b ->
  INR N <= b ->
  0 <= ad_deg lnB (ad_neg (sc_stage_arakelov_div lnB ps N b)).
Proof.
  intros lnB ps N b HlnB Hnd Hpr HN Hb HNb.
  rewrite ad_deg_neg.
  pose proof (sc_arakelov_deg_nonpos lnB ps N b HlnB Hnd Hpr HN Hb HNb); lra.
Qed.

(** ========================================================================= *)
(** 3. SBP LOG-BOUND CALCULUS PROMOTION ([P00P_SbpLogHeights])                *)
(** ========================================================================= *)

Theorem sc_exp_loss_sbp_log_bound : forall S bs ps,
  NoDup ps ->
  Forall (fun p => Z.prime (Z.of_nat p)) ps ->
  length bs = length (rfs_cutoffs S) ->
  Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
  sbp_log_bound true (exp (shtuka_weighted_loss_sum S ps))
                     (shtuka_matrix_entropy_cost bs (rfs_weights S)) /\
  0 < exp (shtuka_weighted_loss_sum S ps).
Proof.
  intros S bs ps Hnd Hpr Hblen Hdom.
  pose proof (shtuka_line_log_loss_cost_bound S bs ps Hnd Hpr Hblen Hdom) as Hle.
  pose proof (exp_pos (shtuka_weighted_loss_sum S ps)) as Hpos.
  split; [| exact Hpos].
  unfold sbp_log_bound; rewrite cval_exp_0_1, Rabs_pos_eq by lra.
  destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** ========================================================================= *)
(** 4. FROBENIUS COMPATIBILITY & CONCRETE RANK-2 / KUTTAKA PACKAGES           *)
(** ========================================================================= *)

Definition rfs_frob_stage_loss (S : RatFilteredSystem) (p : Z) (j : nat) : R :=
  let r := nth j (rfs_cutoffs S) 0%nat in
  match r with
  | O => 0
  | _ => (INR r - mat_fp_im_dim p (rfs_amb_dim S) (mat_frob_pow p (rfs_reduce_at S p j))) / INR r
  end.

Fixpoint rfs_frob_loss_aux (Sys : RatFilteredSystem) (p : Z) (j : nat) (ws : list R) : R :=
  match ws with
  | [] => 0
  | w :: tl => w * rfs_frob_stage_loss Sys p j + rfs_frob_loss_aux Sys p (S j) tl
  end.

Definition rfs_frob_local_loss (S : RatFilteredSystem) (p : Z) : R :=
  rfs_frob_loss_aux S p 0%nat (rfs_weights S).

Theorem sc_frob_preserves_cylinder_loss_and_dim : forall lnB S p,
  Z.prime (Z.of_nat p) ->
  (forall j, (j < length (rfs_cutoffs S))%nat ->
     mat_frob_pow (Z.of_nat p) (rfs_reduce_at S (Z.of_nat p) j) = rfs_reduce_at S (Z.of_nat p) j /\
     mat_fp_im_dim (Z.of_nat p) (rfs_amb_dim S)
                   (mat_frob_pow (Z.of_nat p) (rfs_reduce_at S (Z.of_nat p) j)) =
     rfs_local_dim S (Z.of_nat p) j) /\
  rfs_frob_local_loss S (Z.of_nat p) = rfs_local_loss S (Z.of_nat p) /\
  rfs_frob_local_loss S (Z.of_nat p) * pc_log_rho lnB p = sc_local_loss_rho lnB S p.
Proof.
  intros lnB S p Hp.
  assert (Hstage : forall j, rfs_frob_stage_loss S (Z.of_nat p) j = rfs_stage_loss S (Z.of_nat p) j).
  { intro j; unfold rfs_frob_stage_loss, rfs_stage_loss, rfs_local_dim.
    destruct (mat_frob_preserves_im_dim (Z.of_nat p) (rfs_amb_dim S)
                (firstn (nth j (rfs_cutoffs S) 0%nat) (rfs_mat S)) Hp) as [_ [_ [_ Hd]]].
    change (mat_red (Z.of_nat p) (firstn (nth j (rfs_cutoffs S) 0%nat) (rfs_mat S)))
      with (rfs_reduce_at S (Z.of_nat p) j) in Hd.
    rewrite Hd; reflexivity. }
  assert (Hloss : rfs_frob_local_loss S (Z.of_nat p) = rfs_local_loss S (Z.of_nat p)).
  { unfold rfs_frob_local_loss, rfs_local_loss.
    assert (Hgen : forall j ws, rfs_frob_loss_aux S (Z.of_nat p) j ws = rfs_loss_aux S (Z.of_nat p) j ws).
    { intros j ws; revert j; induction ws as [| w tl IH]; intro j; simpl;
        [reflexivity | rewrite Hstage, IH; reflexivity]. }
    apply Hgen. }
  split; [| split; [exact Hloss | unfold sc_local_loss_rho; rewrite Hloss; reflexivity]].
  intros j _; destruct (mat_frob_preserves_im_dim (Z.of_nat p) (rfs_amb_dim S)
                          (firstn (nth j (rfs_cutoffs S) 0%nat) (rfs_mat S)) Hp) as [Hm [_ [_ Hd]]].
  change (mat_red (Z.of_nat p) (firstn (nth j (rfs_cutoffs S) 0%nat) (rfs_mat S)))
    with (rfs_reduce_at S (Z.of_nat p) j) in Hm, Hd.
  split; assumption.
Qed.

Lemma Z_abs_le_sq : forall x : Z, (Z.abs x <= x * x)%Z.
Proof.
  intro x; nia.
Qed.

Theorem sc_rank2_shtuka_cylinder_package :
  forall (lnB : R) (A : mat2) (Hdet : mat2_det A <> 0%Z) (D : Z) (HD : (0 < D)%Z)
         (w1 w2 : R) (Hw1 : 0 < w1) (Hw2 : 0 < w2) (Hsum : w1 + w2 = 1) (ps : list nat),
    0 < lnB -> NoDup ps -> Forall (fun p => Z.prime (Z.of_nat p)) ps ->
    let S := mk_rank2_shtuka_system A Hdet D HD w1 w2 Hw1 Hw2 Hsum in
    let bs := [INR (Z.to_nat (mat2_frob_norm_sq A)); INR (Z.to_nat (mat2_frob_norm_sq A)) / 2] in
    Forall2 (fun b D0 => IZR (Z.abs D0) <= b) bs (rfs_minors S) /\
    sc_total_loss_rho lnB S ps <= sc_matrix_entropy_cost_rho lnB bs (rfs_weights S).
Proof.
  intros lnB A Hdet D HD w1 w2 Hw1 Hw2 Hsum ps HlnB Hnd Hpr S bs.
  assert (Hfn : (0 <= mat2_frob_norm_sq A)%Z)
    by (unfold mat2_frob_norm_sq; nia).
  assert (Hfa2 : Forall2 (fun b D0 => IZR (Z.abs D0) <= b) bs (rfs_minors S)).
  { unfold bs, S, mk_rank2_shtuka_system; cbn [rfs_minors]; constructor.
    - rewrite INR_IZR_INZ, Z2Nat.id by exact Hfn; apply IZR_le.
      destruct (Z.eq_dec (m11 A) 0); unfold mat2_frob_norm_sq;
        [pose proof (Z_abs_le_sq (m12 A)) | pose proof (Z_abs_le_sq (m11 A))]; nia.
    - constructor; [| constructor].
      rewrite INR_IZR_INZ, Z2Nat.id by exact Hfn.
      pose proof (mat2_hadamard_det_bound A) as Hhad.
      apply IZR_le in Hhad; rewrite mult_IZR in Hhad; replace (IZR 2) with 2 in Hhad by reflexivity; lra. }
  split; [exact Hfa2 | apply sc_loss_cost_bound_cylinder; try assumption; reflexivity].
Qed.

Corollary sc_kuttaka_zero_stage2_loss :
  forall (q D : Z) (HD : (0 < D)%Z) (w1 w2 : R) (Hw1 : 0 < w1) (Hw2 : 0 < w2) (Hsum : w1 + w2 = 1) (p : nat),
    Z.prime (Z.of_nat p) ->
    let S := mk_rank2_shtuka_system (kuttaka_mat q)
               (ltac:(rewrite kuttaka_mat_det; lia)) D HD w1 w2 Hw1 Hw2 Hsum in
    mat_fp_image_size (Z.of_nat p) 2 (rfs_reduce_at S (Z.of_nat p) 1%nat) = (p ^ 2)%nat /\
    rfs_local_dim S (Z.of_nat p) 1%nat = 2 /\
    rfs_stage_loss S (Z.of_nat p) 1%nat = 0.
Proof.
  intros q D HD w1 w2 Hw1 Hw2 Hsum p Hp S.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hdet_mod : (mat2_det (kuttaka_mat q) mod Z.of_nat p <> 0)%Z).
  { rewrite kuttaka_mat_det; intro Hm; apply Z.mod_divide in Hm;
      [destruct Hm as [k Hk]; assert (k = 0 \/ 1 <= k \/ k <= -1)%Z as [Hk0 | [Hk1 | Hkm1]] by lia; nia | lia]. }
  destruct (mat2_det_coprime_full_im_dim (Z.of_nat p) (kuttaka_mat q) Hp Hdet_mod) as [Hsz Hdim].
  unfold S, rfs_stage_loss, rfs_local_dim, rfs_reduce_at, mk_rank2_shtuka_system;
    cbn [rfs_cutoffs nth rfs_mat rfs_amb_dim].
  change (firstn 2 (mat2_to_matZ (kuttaka_mat q))) with (mat2_to_matZ (kuttaka_mat q)).
  rewrite Nat2Z.id in Hsz; rewrite Hsz, Hdim.
  repeat split; try reflexivity; replace (INR 2) with 2 by (cbn [INR]; ring); unfold Rdiv; ring.
Qed.
