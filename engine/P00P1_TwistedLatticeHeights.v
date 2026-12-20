(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00P1_TwistedLatticeHeights.v — Twisted Lattice Heights, Log-Discriminants,
 *   Corank Defects, Unbounded Integral Rebase Transport & Finite Lattice Bounds
 *   (CNN-placed extension of P00P_SbpLogHeights + N06/N27/P00M2 + N17a).
 *
 *  Ports `New/Reduction/Lattices/{Heights,TwistedLattice}`,
 *  `New/Spanning/RemainingTerms/LatticesOfCorank`,
 *  `New/UpperBound/ElementaryDivisors/DefectCount`, and
 *  `Lib/Weil/Periods/LatticeBounds` / `Lib/CM/FiniteLattices` over SBP's
 *  unbounded integral rebase mechanics:
 *    1. Real log-covolume `lat_log_covol`, log-discriminant `lat_log_disc`,
 *       corank defect `lat_corank_defect`, and elementary divisor log sum.
 *    2. Twisted lattice covolume `calpha * |det A|` with exact `N27` rebase
 *       Jacobian transport `rebase_jac` into `P00P.sbp_log_bound`.
 *    3. Adelic lattice-family height multiplicativity via `P00P.sbp_height_mul`.
 *    4. Constructive finite lattice-box Northcott bound `(2*R + 1)^4`.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia List Reals Lra.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N05_ContinuousLine N06_RebaseLine N13_SignedCFLine
                        N17_SiegelPigeonholeLine N17a_LatticeCovolumeLine
                        N27_RebaseIntegralLine P00M2_RebaseSphereClosure
                        P00P_SbpLogHeights.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. REAL LOG-COVOLUME, LOG-DISCRIMINANT & CORANK DEFECT                    *)
(** ========================================================================= *)

Definition lat_log_covol (A : mat2) : R :=
  ln (IZR (lat_covol A)).

Definition lat_log_disc (A : mat2) : R :=
  ln (IZR (mat2_det (mat2_gram A))).

Definition twisted_lat_covol (Qb lnBb Mb b : R) (A : mat2) : R :=
  calpha Qb lnBb Mb b * IZR (lat_covol A).

Definition lat_corank_defect (A B : mat2) : R :=
  lat_log_covol A - lat_log_covol B.

Definition mat2_to_list (A : mat2) : list Z :=
  [m11 A; m12 A; m21 A; m22 A].

Theorem lat_log_covol_nonneg : forall A,
  (0 < lat_covol A)%Z ->
  0 <= lat_log_covol A.
Proof.
  intros A Hpos. unfold lat_log_covol.
  assert (Hge1 : (1 <= lat_covol A)%Z) by lia.
  apply IZR_le in Hge1. cbn [IZR] in Hge1.
  rewrite <- ln_1.
  destruct Hge1 as [Hlt | ->]; [left; apply ln_increasing; [lra | exact Hlt] | right; reflexivity].
Qed.

Theorem lat_log_covol_mul : forall A B,
  (0 < lat_covol A)%Z ->
  (0 < lat_covol B)%Z ->
  lat_log_covol (mat2_mul A B) = lat_log_covol A + lat_log_covol B.
Proof.
  intros A B HA HB. unfold lat_log_covol.
  rewrite lat_covol_mul, mult_IZR, ln_mult; try (apply IZR_lt; assumption); reflexivity.
Qed.

Theorem lat_log_covol_equiv : forall A B,
  lat_equiv A B ->
  lat_log_covol A = lat_log_covol B.
Proof.
  intros A B Heq. unfold lat_log_covol.
  rewrite (lat_covol_equiv A B Heq). reflexivity.
Qed.

Lemma lat_covol_sq_eq_det_sq : forall A,
  (lat_covol A * lat_covol A = mat2_det A * mat2_det A)%Z.
Proof.
  intro A. unfold lat_covol.
  destruct (Z.le_gt_cases 0 (mat2_det A)) as [Hnn | Hneg].
  - rewrite Z.abs_eq by lia. ring.
  - rewrite Z.abs_neq by lia. ring.
Qed.

Theorem lat_log_disc_eq_twice_covol : forall A,
  (0 < lat_covol A)%Z ->
  lat_log_disc A = 2 * lat_log_covol A.
Proof.
  intros A Hpos. unfold lat_log_disc, lat_log_covol.
  rewrite lat_gram_det_sq, <- lat_covol_sq_eq_det_sq.
  rewrite mult_IZR, ln_mult by (apply IZR_lt; exact Hpos).
  ring.
Qed.

Theorem lat_sublattice_defect_nonneg : forall A B,
  (0 < lat_covol A)%Z ->
  lat_sublattice A B ->
  0 <= lat_corank_defect A B /\
  (exists C, A = mat2_mul B C /\ lat_corank_defect A B = lat_log_covol C).
Proof.
  intros A B HA [C HC].
  assert (Hcov : lat_covol A = (lat_covol B * lat_covol C)%Z)
    by (rewrite HC, lat_covol_mul; reflexivity).
  pose proof (lat_covol_nonneg B) as HnnB.
  pose proof (lat_covol_nonneg C) as HnnC.
  assert (HB : (0 < lat_covol B)%Z) by nia.
  assert (HC_pos : (0 < lat_covol C)%Z) by nia.
  assert (Hlog : lat_log_covol A = lat_log_covol B + lat_log_covol C).
  { rewrite HC. apply lat_log_covol_mul; assumption. }
  unfold lat_corank_defect.
  split.
  - pose proof (lat_log_covol_nonneg C HC_pos). lra.
  - exists C. split; [exact HC | lra].
Qed.

Theorem lat_elem_div_log_covol : forall A d1 d2,
  (0 < d1)%Z ->
  (0 < d2)%Z ->
  lat_elem_div A d1 d2 ->
  lat_log_covol A = ln (IZR d1) + ln (IZR d2).
Proof.
  intros A d1 d2 Hd1 Hd2 Hdiv.
  unfold lat_log_covol. rewrite (lat_elem_div_covol A d1 d2 Hdiv).
  rewrite mult_IZR, ln_mult; try (apply IZR_lt; assumption); reflexivity.
Qed.

(** ========================================================================= *)
(** 2. TWISTED LATTICE COVOLUME & REBASE JACOBIAN TRANSPORT                   *)
(** ========================================================================= *)

Theorem twisted_lat_covol_pos : forall Qb lnBb Mb b A,
  (0 < lat_covol A)%Z ->
  0 < twisted_lat_covol Qb lnBb Mb b A.
Proof.
  intros Qb lnBb Mb b A HA. unfold twisted_lat_covol.
  apply Rmult_lt_0_compat; [apply calpha_pos | apply IZR_lt; exact HA].
Qed.

Theorem twisted_lat_covol_rebase_transport : forall Qb lnBb Mb b1 b2 A,
  0 < Qb ->
  twisted_lat_covol Qb lnBb Mb b1 A =
  rebase_jac Qb lnBb Mb b1 b2 * twisted_lat_covol Qb lnBb Mb b2 A.
Proof.
  intros Qb lnBb Mb b1 b2 A _.
  unfold twisted_lat_covol, rebase_jac.
  pose proof (calpha_pos Qb lnBb Mb b2) as Hpos.
  field. lra.
Qed.

Theorem twisted_lat_log_covol_formula : forall Qb lnBb Mb b A,
  0 < Qb ->
  (0 < lat_covol A)%Z ->
  ln (twisted_lat_covol Qb lnBb Mb b A) =
  lnBb * (b - Mb) / Qb + lat_log_covol A.
Proof.
  intros Qb lnBb Mb b A _ HA.
  unfold twisted_lat_covol.
  rewrite ln_mult; [| apply calpha_pos | apply IZR_lt; exact HA].
  unfold calpha, P00F_TwoReadings.geo. rewrite ln_exp.
  unfold lat_log_covol. reflexivity.
Qed.

Theorem twisted_lat_height_log_bound : forall Qb lnBb Mb b A l,
  0 < Qb ->
  (0 < lat_covol A)%Z ->
  lnBb * (b - Mb) / Qb + lat_log_covol A <= l ->
  sbp_log_bound true (twisted_lat_covol Qb lnBb Mb b A) l.
Proof.
  intros Qb lnBb Mb b A l HQ HA Hle.
  unfold sbp_log_bound. rewrite cval_exp_0_1.
  pose proof (twisted_lat_covol_pos Qb lnBb Mb b A HA) as Hpos.
  rewrite Rabs_pos_eq by lra.
  rewrite <- (exp_ln (twisted_lat_covol Qb lnBb Mb b A)) by exact Hpos.
  rewrite (twisted_lat_log_covol_formula Qb lnBb Mb b A HQ HA).
  destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** ========================================================================= *)
(** 3. ADELIC LATTICE-FAMILY HEIGHT MULTIPLICATIVITY & FINITE NORTHCOTT COUNT *)
(** ========================================================================= *)

Section AdelicLatticeHeights.

  Variable Place : Type.
  Variable pbase : Place -> R.
  Hypothesis Hpbase : forall p, 1 < pbase p.

  Variable arch_norm : R -> R.
  Variable pnorm : Place -> R -> R.

  Hypothesis Harch_pos : forall H, H <> 0 -> 0 < arch_norm H.
  Hypothesis Harch_mul : forall a b, arch_norm (a * b) = arch_norm a * arch_norm b.
  Hypothesis Hpnorm_nonneg : forall p x, 0 <= pnorm p x.
  Hypothesis Hpnorm_mul : forall p a b, pnorm p (a * b) = pnorm p a * pnorm p b.

  Theorem adelic_lattice_family_height_mul :
    forall c1 c2 (L1 L2 : Place -> mat2),
      sbp_height_le Place pbase arch_norm pnorm c1 (fun p => IZR (lat_covol (L1 p))) ->
      sbp_height_le Place pbase arch_norm pnorm c2 (fun p => IZR (lat_covol (L2 p))) ->
      sbp_height_le Place pbase arch_norm pnorm
        (cline_add 0 c1 c2) (fun p => IZR (lat_covol (mat2_mul (L1 p) (L2 p)))).
  Proof.
    intros c1 c2 L1 L2 H1 H2.
    pose proof (sbp_height_mul Place pbase arch_norm pnorm
                  Harch_pos Harch_mul Hpnorm_nonneg Hpnorm_mul c1 c2 _ _ H1 H2) as Hmul.
    eapply (sbp_height_mono Place pbase arch_norm pnorm Hpnorm_nonneg Hpnorm_mul); [exact Hmul | lra |].
    intro p. rewrite lat_covol_mul, mult_IZR. apply Rle_refl.
  Qed.

End AdelicLatticeHeights.

Theorem finite_lattice_box_count :
  forall (Rad : nat) (mats : list mat2),
    NoDup mats ->
    (forall A, In A mats ->
       (Z.abs (m11 A) <= Z.of_nat Rad /\
        Z.abs (m12 A) <= Z.of_nat Rad /\
        Z.abs (m21 A) <= Z.of_nat Rad /\
        Z.abs (m22 A) <= Z.of_nat Rad)%Z) ->
    (length mats <= (2 * Rad + 1) ^ 4)%nat.
Proof.
  intros Rad mats Hnd Hbound.
  set (zvecs := map mat2_to_list mats).
  assert (Hinj : forall A B, mat2_to_list A = mat2_to_list B -> A = B).
  { intros [a1 a2 a3 a4] [b1 b2 b3 b4] Heq.
    unfold mat2_to_list in Heq; cbn [m11 m12 m21 m22] in Heq.
    inversion Heq. reflexivity. }
  assert (Hnd_z : NoDup zvecs) by (apply NoDup_map_inj; assumption).
  destruct (sym_box_1d_spec Rad) as [Hsym_len Hsym_in].
  assert (Hincl : incl zvecs (cart_pow (sym_box_1d Rad) 4%nat)).
  { intros v Hv. unfold zvecs in Hv. apply in_map_iff in Hv as [A [<- HA]].
    destruct (Hbound A HA) as [H1 [H2 [H3 H4]]].
    apply in_cart_pow_iff. split; [reflexivity |].
    intros x [<- | [<- | [<- | [<- | []]]]];
      apply Hsym_in; lia. }
  pose proof (NoDup_incl_length Hnd_z Hincl) as Hle.
  unfold zvecs in Hle. rewrite length_map, cart_pow_length, Hsym_len in Hle.
  exact Hle.
Qed.
