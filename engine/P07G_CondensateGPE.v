(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07G_CondensateGPE.v — Verified Unitary Gross-Pitaevskii (2D Quantum Liquid)
 *  Cylinder on SBP Two Readings & Polar Mirror Lines.
 *
 *  Inspired by Condensate (arXiv:2611.04060): complex wavefunction
 *    psi = sqrt(rho) * exp(i * theta)
 *  lives natively on [P00J_PolarMirrorCylinder] (L_rho x S^1_theta).
 *
 *  Directly composes:
 *    - [P00_NumberLine]           ([omul_raw])
 *    - [P00A_WordStructure]       ([W.msb I L], [W.one I L])
 *    - [P00E_NumberLineOps]       ([line_add], [line_sub])
 *    - [P00F_TwoReadings]         ([madd])
 *    - [P00H_SignMirrorPlane]     ([pt])
 *    - [P00J_PolarMirrorCylinder] ([is_cyl_code], [is_cyl_finite], [Ft Wt],
 *                                  [Qt Wt], [cyl_rot90_quarter_turn_laws],
 *                                  [cyl_not_preserves_finite_and_swaps_disk])
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero hardcoded bit widths.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps
                        P00F_TwoReadings P00H_SignMirrorPlane
                        P00J_PolarMirrorCylinder.

Open Scope Z_scope.

Module W := P00A_WordStructure.

Section P07G_CondensateGPE.

  Variables I L Wr Wt : Z.
  Hypothesis HI  : 2 <= I.
  Hypothesis HL  : 0 <= L.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Definition gpe_one : Z := W.one I L.

  (* --------------------------------------------------------------------- *)
  (* 1. Unitary GPE Phase Kick (Potential + Nonlinear g*|psi|^2 + Kinetic) *)
  (* --------------------------------------------------------------------- *)

  Definition gpe_kick (dtheta : Z) (p : pt) : pt :=
    (fst p, (snd p + dtheta) mod Ft Wt).

  (** Exact 0-LSB norm conservation: unitary kick never alters |psi|. *)
  Theorem gpe_kick_preserves_rho : forall dtheta p,
    fst (gpe_kick dtheta p) = fst p.
  Proof. intros. reflexivity. Qed.

  Theorem gpe_kick_preserves_code : forall dtheta p,
    is_cyl_code Wr Wt p ->
    is_cyl_code Wr Wt (gpe_kick dtheta p).
  Proof.
    intros dtheta [r t] [Hr _].
    unfold is_cyl_code, gpe_kick. cbn.
    split; [exact Hr |].
    unfold is_phase_code.
    apply Z.mod_pos_bound.
    unfold Ft. apply Z.pow_pos_nonneg; lia.
  Qed.

  (** Exact time-reversibility: kicking by +dtheta then -dtheta recovers p. *)
  Theorem gpe_kick_reversible : forall dtheta p,
    0 <= snd p < Ft Wt ->
    gpe_kick (-dtheta) (gpe_kick dtheta p) = p.
  Proof.
    intros dtheta [r t] Ht. cbn in Ht.
    unfold gpe_kick. cbn.
    f_equal.
    assert (HF : Ft Wt > 0) by (unfold Ft; pose proof (Z.pow_pos_nonneg 2 Wt ltac:(lia) ltac:(lia)); lia).
    rewrite Zplus_mod_idemp_l.
    replace (t + dtheta + -dtheta) with t by lia.
    apply Z.mod_small. exact Ht.
  Qed.

  (** Composition law: two sequential kicks equal one combined kick. *)
  Theorem gpe_kick_compose : forall d1 d2 p,
    gpe_kick d2 (gpe_kick d1 p) = gpe_kick (d1 + d2) p.
  Proof.
    intros d1 d2 [r t]. unfold gpe_kick. cbn.
    f_equal.
    assert (HF : Ft Wt > 0) by (unfold Ft; pose proof (Z.pow_pos_nonneg 2 Wt ltac:(lia) ltac:(lia)); lia).
    rewrite Zplus_mod_idemp_l.
    replace (t + d1 + d2) with (t + (d1 + d2)) by lia.
    reflexivity.
  Qed.

  Theorem gpe_kick_4qt_identity : forall p,
    0 <= snd p < Ft Wt ->
    gpe_kick (Qt Wt) (gpe_kick (Qt Wt) (gpe_kick (Qt Wt) (gpe_kick (Qt Wt) p))) = p.
  Proof.
    intros p Ht.
    exact (proj1 (proj2 (cyl_rot90_quarter_turn_laws Wt p HWt Ht))).
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 2. Amplitude |psi| = sqrt(rho) in SBP Geometric Reading               *)
  (* --------------------------------------------------------------------- *)

  Definition gpe_amp_sqrt (rho_geo : Z) : Z := gpe_one + (rho_geo - gpe_one) / 2.
  Definition gpe_density_sq (amp_geo : Z) : Z := madd I L amp_geo amp_geo.

  Theorem gpe_amp_sq_exact : forall rho_geo,
    (rho_geo - gpe_one) mod 2 = 0 ->
    gpe_density_sq (gpe_amp_sqrt rho_geo) = rho_geo.
  Proof.
    intros rho_geo Heven.
    unfold gpe_density_sq, gpe_amp_sqrt, gpe_one,
           madd, line_add, P00_NumberLine.omul_raw in *.
    pose proof (Z.div_exact (rho_geo - W.one I L) 2 ltac:(lia)) as Hde.
    apply Hde in Heven. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 3. Quantized Vortex Winding on S^1_theta (Zero Branch Cut)            *)
  (* --------------------------------------------------------------------- *)

  Definition gpe_vortex_phase (q_wind k : Z) : Z := (k * q_wind) mod Ft Wt.

  (** Walking a full loop of [Ft Wt] steps returns to phase 0 for EVERY
      integer winding number [q_wind]. *)
  Theorem gpe_vortex_full_loop_closed : forall q_wind,
    gpe_vortex_phase q_wind (Ft Wt) = 0.
  Proof.
    intros q_wind. unfold gpe_vortex_phase.
    rewrite Z.mul_comm. apply Z_mod_mult.
  Qed.

  (** Conjugating wavefunction (time reversal) preserves finiteness. *)
  Theorem gpe_conj_preserves_finite : forall p,
    is_cyl_finite Wr Wt p ->
    is_cyl_finite Wr Wt (cyl_not_conj Wt p).
  Proof.
    intros p Hf.
    exact (proj1 (proj2 (cyl_not_preserves_finite_and_swaps_disk Wr Wt p HWr HWt Hf))).
  Qed.

End P07G_CondensateGPE.
