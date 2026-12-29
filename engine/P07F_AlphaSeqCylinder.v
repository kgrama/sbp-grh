(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07F_AlphaSeqCylinder.v — Verified AlphaSeq (PPI log K_D) + AlphaFold
 *  Joint Cylinder on SBP Two Readings & Polar Mirror Lines.
 *
 *  Directly composes:
 *    - [P00_NumberLine]           ([omul_raw])
 *    - [P00A_WordStructure]       ([W.msb I L], [W.one I L])
 *    - [P00E_NumberLineOps]       ([line_add], [line_sub], [line_reflect])
 *    - [P00F_TwoReadings]         ([sadd], [ssub], [madd], [msub],
 *                                  [the_two_adds_differ_by_the_mirror_gap])
 *    - [P00H_SignMirrorPlane]     ([pt])
 *    - [P00J_PolarMirrorCylinder] ([is_cyl_code], [Ft Wt], [Qt Wt],
 *                                  [cyl_rot90_quarter_turn_laws])
 *
 *  Models:
 *    1. Quantitative binding affinity K_D = k_off / k_on and K_A = k_on / k_off
 *       spanning pM..mM natively in SBP geometric reading (zero log/exp).
 *    2. High-throughput barcode-fusion count calibration against an internal
 *       control (exact cancellation of shared control bias).
 *    3. Exact rank duality: tighter binder (smaller K_D) <-> larger K_A.
 *    4. Mirror-safe joint AlphaFold (structure score + Polar16 angle) x
 *       AlphaSeq (log K_D) scoring with explicit ONE -> MSB switch.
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

Section P07F_AlphaSeqCylinder.

  Variables I L Wr Wt : Z.
  Hypothesis HI  : 2 <= I.
  Hypothesis HL  : 0 <= L.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Definition as_msb : Z := W.msb I L.
  Definition as_one : Z := W.one I L.
  Definition as_gap : Z := as_one - as_msb.

  Definition as_lin_add (a b : Z) : Z := sadd as_msb a b.
  Definition as_geo_mul (a b : Z) : Z := madd I L a b.
  Definition as_geo_div (a b : Z) : Z := msub I L a b.
  Definition as_geo_to_off (a : Z) : Z := a - as_gap.

  (* --------------------------------------------------------------------- *)
  (* 1. Dissociation (K_D = k_off / k_on) & Association (K_A = k_on/k_off) *)
  (* --------------------------------------------------------------------- *)

  Definition as_kd (k_off k_on : Z) : Z := as_geo_div k_off k_on.
  Definition as_ka (k_on k_off : Z) : Z := as_geo_div k_on k_off.

  Theorem as_kd_equal_rates_is_one : forall k,
    as_kd k k = as_one.
  Proof.
    intros k. unfold as_kd, as_geo_div, msub, line_sub, as_one. lia.
  Qed.

  (** Exact thermodynamic inverse: K_D * K_A = 1 (in SBP geometric reading). *)
  Theorem as_kd_ka_inverse : forall k_off k_on,
    as_geo_mul (as_kd k_off k_on) (as_ka k_on k_off) = as_one.
  Proof.
    intros k_off k_on.
    unfold as_geo_mul, as_kd, as_ka, as_geo_div,
           madd, msub, line_add, line_sub, P00_NumberLine.omul_raw, as_one.
    lia.
  Qed.

  (** Rank duality: smaller K_D (tighter binding) iff larger K_A. *)
  Theorem as_tighter_iff_larger_ka : forall off1 on1 off2 on2,
    as_kd off1 on1 < as_kd off2 on2 <->
    as_ka on2 off2 < as_ka on1 off1.
  Proof.
    intros off1 on1 off2 on2.
    unfold as_kd, as_ka, as_geo_div, msub, line_sub. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 2. Barcode-Pair Fusion Calibration vs. Internal Control               *)
  (* --------------------------------------------------------------------- *)

  Definition as_calibrate (sample_geo ctrl_geo : Z) : Z :=
    as_geo_div sample_geo ctrl_geo.

  Theorem as_calibrate_ctrl_is_one : forall ctrl_geo,
    as_calibrate ctrl_geo ctrl_geo = as_one.
  Proof.
    intros ctrl_geo. unfold as_calibrate, as_geo_div, msub, line_sub, as_one. lia.
  Qed.

  (** Shared internal control cancels identically when comparing two binders. *)
  Theorem as_calibrate_cancels_control : forall a b ctrl_geo,
    as_calibrate a ctrl_geo - as_calibrate b ctrl_geo = a - b.
  Proof.
    intros a b ctrl_geo. unfold as_calibrate, as_geo_div, msub, line_sub. lia.
  Qed.

  Theorem as_calibrate_preserves_order : forall a b ctrl_geo,
    a < b <-> as_calibrate a ctrl_geo < as_calibrate b ctrl_geo.
  Proof.
    intros a b ctrl_geo. unfold as_calibrate, as_geo_div, msub, line_sub. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 3. Mirror-Safe Joint AlphaFold x AlphaSeq Score                       *)
  (* --------------------------------------------------------------------- *)

  (** Combines an offset-domain structure/contact score around [as_msb] with
      a geometric [log K_D] word around [as_one] via explicit switch. *)
  Definition as_joint_score (contact_off kd_geo : Z) : Z :=
    as_lin_add contact_off (as_geo_to_off kd_geo).

  Theorem as_joint_score_no_mirror_mix : forall contact_off kd_geo,
    as_joint_score contact_off kd_geo - as_msb =
    (contact_off - as_msb) + (kd_geo - as_one).
  Proof.
    intros contact_off kd_geo.
    unfold as_joint_score, as_lin_add, as_geo_to_off, as_gap,
           as_one, as_msb, sadd, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  Theorem as_joint_score_neutral_kd : forall contact_off,
    as_joint_score contact_off as_one = contact_off.
  Proof.
    intros contact_off.
    pose proof (as_joint_score_no_mirror_mix contact_off as_one) as H.
    lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 4. Polar16 Backbone Angle Preservation (AlphaFold Integration)        *)
  (* --------------------------------------------------------------------- *)

  Definition as_backbone_turn (dtheta : Z) (p : pt) : pt :=
    (fst p, (snd p + dtheta) mod Ft Wt).

  Theorem as_backbone_turn_preserves_rho : forall dtheta p,
    fst (as_backbone_turn dtheta p) = fst p.
  Proof. intros. reflexivity. Qed.

  Theorem as_backbone_turn_preserves_code : forall dtheta p,
    is_cyl_code Wr Wt p ->
    is_cyl_code Wr Wt (as_backbone_turn dtheta p).
  Proof.
    intros dtheta [r t] [Hr _].
    unfold is_cyl_code, as_backbone_turn. cbn.
    split; [exact Hr |].
    unfold is_phase_code.
    apply Z.mod_pos_bound.
    unfold Ft. apply Z.pow_pos_nonneg; lia.
  Qed.

  Theorem as_backbone_4qt_identity : forall p,
    0 <= snd p < Ft Wt ->
    as_backbone_turn (Qt Wt) (as_backbone_turn (Qt Wt) (as_backbone_turn (Qt Wt) (as_backbone_turn (Qt Wt) p))) = p.
  Proof.
    intros p Ht.
    exact (proj1 (proj2 (cyl_rot90_quarter_turn_laws Wt p HWt Ht))).
  Qed.

End P07F_AlphaSeqCylinder.
