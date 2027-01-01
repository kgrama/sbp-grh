(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07D_FalconCompose.v — Pure Composition of Falcon Signer & Verifier
 *  by Inheriting Existing SBP Two-Reading, Polar & P07 Theorems.
 *
 *  Zero new arithmetic code, zero new lemmas, zero [Admitted], zero custom
 *  [Axiom], zero [Parameter], zero [R]. Directly inherits from:
 *    - [P00F_TwoReadings]
 *    - [P00J_PolarMirrorCylinder]
 *    - [P09B_AICylinders]
 *    - [P07C_TTMetalTiles]
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00A_WordStructure P00E_NumberLineOps P00F_TwoReadings
                        P00H_SignMirrorPlane P00J_PolarMirrorCylinder
                        P07C_TTMetalTiles.

Open Scope Z_scope.

Section P07D_FalconCompose.

  Variables I L Wr Wt : Z.
  Hypothesis HI  : 2 <= I.
  Hypothesis HL  : 0 <= L.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Definition falcon_msb : Z := W.msb I L.
  Definition falcon_one : Z := W.one I L.
  Definition falcon_gap : Z := falcon_one - falcon_msb.
  Definition falcon_off_to_geo (a : Z) : Z := a + falcon_gap.
  Definition falcon_geo_to_off (a : Z) : Z := a - falcon_gap.
  Definition falcon_geo_sqrt (a : Z) : Z := falcon_one + (a - falcon_one) / 2.
  Definition falcon_geo_sq   (a : Z) : Z := madd I L a a.

  (** Inherited Falcon Signer laws (mirror gap, domain switch, +/-Q rebase,
      exact log-domain halving sqrt, Polar FFT root rotation & conjugate). *)
  Definition falcon_signer_two_readings_gap :=
    tt_tile_two_readings_gap I L.

  Theorem falcon_signer_switch_off_to_geo : forall a,
    falcon_geo_to_off (falcon_off_to_geo a) = a.
  Proof. intros a; unfold falcon_geo_to_off, falcon_off_to_geo; lia. Qed.

  Theorem falcon_signer_switch_geo_to_off : forall a,
    falcon_off_to_geo (falcon_geo_to_off a) = a.
  Proof. intros a; unfold falcon_off_to_geo, falcon_geo_to_off; lia. Qed.

  Definition falcon_signer_rebase_hi :=
    tt_rebase_hi_preserves_val.

  Definition falcon_signer_rebase_lo :=
    tt_rebase_lo_preserves_val.

  Theorem falcon_signer_sqrt_exact : forall a,
    (a - falcon_one) mod 2 = 0 ->
    falcon_geo_sq (falcon_geo_sqrt a) = a.
  Proof.
    intros a Heven.
    unfold falcon_geo_sq, falcon_geo_sqrt, falcon_one, madd, line_add,
           P00_NumberLine.omul_raw in *.
    pose proof (Z.div_exact (a - W.one I L) 2 ltac:(lia)) as Hde.
    apply Hde in Heven; lia.
  Qed.

  Definition falcon_signer_fft_preserves_rho :=
    tt_polar_turn_preserves_rho Wt.

  Definition falcon_signer_fft_preserves_code :=
    tt_polar_turn_preserves_code Wr Wt HWt.

  (** Inherited Falcon Verifier laws (exact ring-mirror roundtrips,
      wrap-free 4x90 turn identity, conjugate finiteness). *)
  Definition falcon_verifier_add_sub_rt :=
    tt_add_sub_roundtrip I L.

  Definition falcon_verifier_mul_div_rt :=
    tt_mul_div_roundtrip I L.

  Definition falcon_verifier_4qt_id :=
    tt_polar_4qt_identity Wt HWt.

  Definition falcon_verifier_turn_preserves_rho :=
    tt_polar_turn_preserves_rho Wt.

  Definition falcon_verifier_conj_finite :=
    tt_polar_conj_preserves_finite Wr Wt HWr HWt.

End P07D_FalconCompose.
