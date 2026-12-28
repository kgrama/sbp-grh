(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Y_AlphaFoldCylinder.v — SBP AlphaFold Cylinder.
 *
 *  Intercepts the continuous 1D SBP-word distogram histogram line and the
 *  modular polar torsion angle lines from [N34_AlphaFoldLine] into one unified
 *  AlphaFold Cylinder:
 *    - Continuous radial distance [rho] + rebase scale [beta]
 *    - Modular backbone torsion angles [(phi, psi, omega)] on [Z mod N]
 *    - Continuous distogram log-score histogram [hist_logp : list R]
 *
 *  Pure [P00*] cylinder layer (zero [Admitted], zero custom [Axiom], zero
 *  [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
Import ListNotations.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        P00G_ReadingDomains N34_AlphaFoldLine.

Open Scope R_scope.

Section AlphaFoldCylinder.

  Variable N : Z.
  Hypothesis HN : (0 < N)%Z.

  Record AlphaFoldCyl : Type := mk_af_cyl {
    afc_rho : R;
    afc_beta : R;
    afc_angles : BackboneAngles;
    afc_hist_logp : list R
  }.

  (** Intercept constructor combining the continuous distance line, rebase scale,
      polar backbone angle triple, and continuous 1D histogram log-scores. *)
  Definition af_cyl_intercept (rho beta : R) (angles : BackboneAngles) (logp : list R)
    : AlphaFoldCyl :=
    mk_af_cyl rho beta (af_angles_norm N angles) logp.

  (** Physical decoded distance, normalized angles, and continuous distogram probs. *)
  Definition af_cyl_dist (c : AlphaFoldCyl) : R :=
    exp (afc_rho c + afc_beta c).

  Definition af_cyl_angles (c : AlphaFoldCyl) : BackboneAngles :=
    af_angles_norm N (afc_angles c).

  Definition af_cyl_probs (c : AlphaFoldCyl) : list R :=
    af_hist_norm (afc_hist_logp c).

  (** Torsion rotation on the cylinder preserves physical distance and distogram. *)
  Definition af_cyl_rotate (dphi dpsi domega : Z) (c : AlphaFoldCyl) : AlphaFoldCyl :=
    mk_af_cyl (afc_rho c) (afc_beta c)
              (af_angles_rotate N dphi dpsi domega (afc_angles c))
              (afc_hist_logp c).

  (** Rebase on the cylinder: shift (rho, beta) by (+b, -b) and shift logp by m. *)
  Definition af_cyl_rebase (b m : R) (c : AlphaFoldCyl) : AlphaFoldCyl :=
    mk_af_cyl (afc_rho c + b) (afc_beta c - b)
              (afc_angles c)
              (af_hist_shift m (afc_hist_logp c)).

  (** Cylinder observational equivalence. *)
  Definition af_cyl_equiv (c1 c2 : AlphaFoldCyl) : Prop :=
    af_cyl_dist c1 = af_cyl_dist c2 /\
    af_cyl_angles c1 = af_cyl_angles c2 /\
    af_cyl_probs c1 = af_cyl_probs c2.

  Lemma af_cyl_dist_pos : forall c, 0 < af_cyl_dist c.
  Proof. intros c. unfold af_cyl_dist. apply exp_pos. Qed.

  Theorem af_cyl_rotate_preserves_dist : forall dphi dpsi domega c,
    af_cyl_dist (af_cyl_rotate dphi dpsi domega c) = af_cyl_dist c.
  Proof. intros. reflexivity. Qed.

  Theorem af_cyl_rotate_preserves_probs : forall dphi dpsi domega c,
    af_cyl_probs (af_cyl_rotate dphi dpsi domega c) = af_cyl_probs c.
  Proof. intros. reflexivity. Qed.

  Theorem af_cyl_rebase_preserves_dist : forall b m c,
    af_cyl_dist (af_cyl_rebase b m c) = af_cyl_dist c.
  Proof.
    intros b m c. unfold af_cyl_dist, af_cyl_rebase. cbn.
    f_equal. ring.
  Qed.

  Theorem af_cyl_rebase_preserves_angles : forall b m c,
    af_cyl_angles (af_cyl_rebase b m c) = af_cyl_angles c.
  Proof. intros. reflexivity. Qed.

  Theorem af_cyl_rebase_preserves_probs : forall b m c,
    af_cyl_probs (af_cyl_rebase b m c) = af_cyl_probs c.
  Proof.
    intros b m c. unfold af_cyl_probs, af_cyl_rebase. cbn.
    apply af_hist_norm_shift_invariant.
  Qed.

  Theorem af_cyl_rebase_equiv : forall b m c,
    af_cyl_equiv (af_cyl_rebase b m c) c.
  Proof.
    intros b m c. unfold af_cyl_equiv. split; [apply af_cyl_rebase_preserves_dist | split; [apply af_cyl_rebase_preserves_angles | apply af_cyl_rebase_preserves_probs]].
  Qed.

  Theorem af_cyl_intercept_dist : forall rho beta angles logp,
    af_cyl_dist (af_cyl_intercept rho beta angles logp) = exp (rho + beta).
  Proof. intros. reflexivity. Qed.

  Theorem af_cyl_intercept_probs_sum_one : forall rho beta angles s rest,
    rlist_sum (af_cyl_probs (af_cyl_intercept rho beta angles (s :: rest))) = 1.
  Proof.
    intros rho beta angles s rest. unfold af_cyl_probs, af_cyl_intercept. cbn.
    apply af_hist_norm_sum_one.
  Qed.

End AlphaFoldCylinder.

(** ========================================================================= *)
(** 2. PACKED SBP16 + POLAR16(8:8) ALPHAFOLD CYLINDER (EXTRACTS TO PURE INT)  *)
(** ========================================================================= *)

Section AlphaFoldWordCylinder.

  Local Open Scope Z_scope.

  Record AlphaFoldWordCyl : Type := mk_af_word_cyl {
    afw_dist_sbp16 : Z;        (* packed SBP16 distance word *)
    afw_beta : Z;              (* rebase exponent counter *)
    afw_phi_p16 : Z;           (* packed Polar16 (8:8) phi bond+angle *)
    afw_psi_p16 : Z;           (* packed Polar16 (8:8) psi bond+angle *)
    afw_omega_p16 : Z;         (* packed Polar16 (8:8) omega bond+angle *)
    afw_hist_sbp16 : list Z    (* continuous 1D distogram histogram in SBP16 *)
  }.

  Definition af_word_cyl_intercept (dist_w beta phi_p16 psi_p16 omega_p16 : Z)
                                   (hist : list Z) : AlphaFoldWordCyl :=
    mk_af_word_cyl (dist_w mod 65536) beta
                   (phi_p16 mod 65536) (psi_p16 mod 65536) (omega_p16 mod 65536)
                   hist.

  (** Rotate Polar16 torsion angles via Polar16 unit-circle multiply (0-LSB rho drift). *)
  Definition af_word_cyl_rotate (dphi dpsi domega : Z) (c : AlphaFoldWordCyl)
    : AlphaFoldWordCyl :=
    let rphi := fst (af_p16_mul (afw_phi_p16 c) (af_p16_pack p16_r_mid dphi)) in
    let rpsi := fst (af_p16_mul (afw_psi_p16 c) (af_p16_pack p16_r_mid dpsi)) in
    let rom  := fst (af_p16_mul (afw_omega_p16 c) (af_p16_pack p16_r_mid domega)) in
    mk_af_word_cyl (afw_dist_sbp16 c) (afw_beta c) rphi rpsi rom (afw_hist_sbp16 c).

  (** Rebase SBP16 distance word and shift SBP16 histogram log-scores. *)
  Definition af_word_cyl_rebase (scale_sbp16 m_sbp16 : Z) (c : AlphaFoldWordCyl)
    : AlphaFoldWordCyl :=
    let '(dw, db) := af_sbp16_mul (afw_dist_sbp16 c) scale_sbp16 in
    mk_af_word_cyl dw (afw_beta c + db)
                   (afw_phi_p16 c) (afw_psi_p16 c) (afw_omega_p16 c)
                   (af_word_hist_shift m_sbp16 (afw_hist_sbp16 c)).

  Theorem af_word_cyl_rotate_preserves_dist : forall dphi dpsi domega c,
    afw_dist_sbp16 (af_word_cyl_rotate dphi dpsi domega c) = afw_dist_sbp16 c.
  Proof. intros. reflexivity. Qed.

End AlphaFoldWordCylinder.

(** ========================================================================= *)
(** 3. GENERAL P00E NUMBER-LINE ALPHAFOLD CYLINDER (NO HARDCODED BIT WIDTHS)  *)
(** ========================================================================= *)

Section AlphaFoldLineCylinder.

  Local Open Scope Z_scope.

  Variable M : Z.   (* reference mirror: msb for linear, one for geometric *)
  Variable N : Z.   (* angular modulus *)
  Hypothesis HN : 0 < N.

  Record AlphaFoldLineCyl : Type := mk_af_line_cyl {
    afl_dist  : Z;
    afl_beta  : Z;
    afl_phi   : Z;
    afl_psi   : Z;
    afl_omega : Z
  }.

  Definition af_line_cyl_rotate (dphi dpsi domega : Z) (c : AlphaFoldLineCyl)
    : AlphaFoldLineCyl :=
    mk_af_line_cyl (afl_dist c) (afl_beta c)
                   (line_add_mod 0 N (afl_phi c) dphi)
                   (line_add_mod 0 N (afl_psi c) dpsi)
                   (line_add_mod 0 N (afl_omega c) domega).

  Definition af_line_cyl_rebase (b : Z) (c : AlphaFoldLineCyl) : AlphaFoldLineCyl :=
    mk_af_line_cyl (line_add M (afl_dist c) (M + b)) (afl_beta c - b)
                   (afl_phi c) (afl_psi c) (afl_omega c).

  Theorem af_line_cyl_rebase_preserves_dist : forall b c,
    afl_dist (af_line_cyl_rebase b c) + afl_beta (af_line_cyl_rebase b c) =
    afl_dist c + afl_beta c.
  Proof.
    intros b c. unfold af_line_cyl_rebase, line_add, P00_NumberLine.omul_raw. cbn. lia.
  Qed.

  Theorem af_line_cyl_rotate_preserves_dist : forall dphi dpsi domega c,
    afl_dist (af_line_cyl_rotate dphi dpsi domega c) = afl_dist c.
  Proof. intros. reflexivity. Qed.

  Theorem af_line_cyl_rotate_cancel_phi : forall dphi dpsi domega c,
    0 <= afl_phi c < N ->
    afl_phi (af_line_cyl_rotate (- dphi) (- dpsi) (- domega)
                                (af_line_cyl_rotate dphi dpsi domega c)) = afl_phi c.
  Proof.
    intros dphi dpsi domega c H.
    unfold af_line_cyl_rotate. cbn.
    rewrite !line_add_mod_zero.
    rewrite Zplus_mod_idemp_l.
    replace (afl_phi c + dphi + - dphi) with (afl_phi c) by lia.
    apply Z.mod_small. exact H.
  Qed.

End AlphaFoldLineCylinder.
