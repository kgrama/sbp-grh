(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P102a_ScaleFilterCoreScales.v — Scale Bounds, Error, Monotonicity,
    Threshold Filtering, Zoom Modes, and SBP16 CSD Ladder Bounds.

    Part 1 of [P102a_ScaleFilterCore]:
      1. Coarse Zooming (Dynamic Range Expansion):
         Rebasing from Base Silver to a coarse base compresses displacement
         magnitudes without overflow.
      2. Fine Zooming (Precision Refinement):
         Rebasing to a fine base expands linear fraction resolution, with
         width-relative error <= 5/4 codes.
      3. Monotonicity & Bucket Order Preservation.
      4. Zero-Overhead Threshold Filtering via 0-ULP Absorption.
      5. Zoom Scales, Modes ([zoom], [zoom_chain]), and SBP16 Ladder
         [within_one] Verification.

    Verified with Coq / Rocq Prover 9.1.1. Zero Admitted, zero custom Axiom,
    zero Parameter, zero Conjecture, zero vm_compute. *)

From Stdlib Require Import ZArith Lia Bool List Reals Lra.
Import ListNotations.
From SBP Require Import P04_Layout P06_ScaleNumerators P07_CsdLadder
                        P07A_CsdLadderBound P08_CsdLadderTable.

Open Scope Z_scope.

Section DynamicRebaseScaleScales.

  (** ========================================================================= *)
  (** 1. COARSE ZOOMING: DYNAMIC RANGE EXPANSION BOUNDS                        *)
  (** ========================================================================= *)

  (** Under fixed-point scaling factor S and denominator Q = 2^m:
      When S <= Q (coarse base rebase, ratio c = S/Q <= 1), the rebased
      displacement magnitude is strictly non-expanding. *)

  Definition rebase_scale (S Q d : Z) : Z := (d * S) / Q.

  Lemma rebase_scale_nonneg : forall S Q d,
    0 <= S -> 0 < Q -> 0 <= d ->
    0 <= rebase_scale S Q d.
  Proof.
    intros S Q d HS HQ Hd.
    unfold rebase_scale.
    apply Z.div_pos; [|lia].
    apply Z.mul_nonneg_nonneg; lia.
  Qed.

  Theorem coarse_zoom_magnitude_bounded : forall S Q d,
    0 <= S <= Q -> 0 < Q -> 0 <= d ->
    rebase_scale S Q d <= d.
  Proof.
    intros S Q d [HS1 HS2] HQ Hd.
    unfold rebase_scale.
    assert (Hmul : d * S <= d * Q).
    { apply Z.mul_le_mono_nonneg_l; lia. }
    assert (Hdiv : (d * Q) / Q = d) by (apply Z.div_mul; lia).
    assert (Hmono : (d * S) / Q <= (d * Q) / Q).
    { apply Z.div_le_mono; lia. }
    lia.
  Qed.

  (** ** The scale denominator is relative to the format width.

      A layout of width W carries its rebase scales over Q = 2^W
      (P04_Layout.v p_width). A finite displacement is at most quarter * 2^L
      = 2^(W-2) codes (P00A_WordStructure.v disp_largest_pos), so a scale
      numerator floored over 2^W is off by under one part in 2^W and moves
      the rebased displacement by under 1/4 code (rebase_error_width_relative):
      with the floor of the product, at most 5/4 codes at every width.

      The numerators are P06_ScaleNumerators.v's floor(c * 2^128) of the
      exact ratios (S2I and I2S are the t128_ targets the CSD ladders recode),
      narrowed to the width by P06 scale_at. At width 16 S2I and S2LMS reproduce the earlier Q16 constants
      11739 and 4580; I2S is 365852 (was 365851) and LMS2S 937700 (was
      937698). *)

  Definition q_scale (p : SbpParams) : Z := p_q p.

  Definition S2I_SCALE (p : SbpParams) : Z := scale_at t128_s2i p.
  Definition I2S_SCALE (p : SbpParams) : Z := scale_at t128_i2s p.
  Definition S2LMS_SCALE (p : SbpParams) : Z := scale_at s128_silver_to_light_ms p.
  Definition LMS2S_SCALE (p : SbpParams) : Z := scale_at s128_light_ms_to_silver p.

  Theorem scales_at_width_16 :
    S2I_SCALE sbp16 = 11739 /\ S2LMS_SCALE sbp16 = 4580 /\
    I2S_SCALE sbp16 = 365852 /\ LMS2S_SCALE sbp16 = 937700 /\
    q_scale sbp16 = 65536.
  Proof. repeat split; reflexivity. Qed.

  Theorem scales_at_width_32 :
    S2I_SCALE sbp32 = 769366518 /\ S2LMS_SCALE sbp32 = 300175802 /\
    I2S_SCALE sbp32 = 23976536074 /\ LMS2S_SCALE sbp32 = 61453134841.
  Proof. repeat split; reflexivity. Qed.

  Ltac over_layouts :=
    intros p Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin];
            [rewrite <- Heq; split; cbv; discriminate |]);
    contradiction.

  Ltac over_layouts_fine :=
    intros p Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin];
            [rewrite <- Heq; split; [reflexivity | cbv; discriminate] |]);
    contradiction.

  Theorem i2s_scale_finer : forall p, In p named_layouts ->
    0 < q_scale p <= I2S_SCALE p.
  Proof. over_layouts_fine. Qed.

  (** S2I (silver -> 1/alpha, ratio 0.1791) and S2LMS (silver -> light-ms,
      ratio 0.06989) are coarse at every named width: they compress. *)
  Theorem s2i_scale_coarser : forall p, In p named_layouts ->
    0 <= S2I_SCALE p <= q_scale p.
  Proof. over_layouts. Qed.

  Theorem s2lms_scale_coarser : forall p, In p named_layouts ->
    0 <= S2LMS_SCALE p <= q_scale p.
  Proof. over_layouts. Qed.

  Theorem s2i_displacement_compressed : forall p d,
    In p named_layouts -> 0 <= d ->
    rebase_scale (S2I_SCALE p) (q_scale p) d <= d.
  Proof.
    intros p d Hin Hd.
    apply coarse_zoom_magnitude_bounded;
      [apply s2i_scale_coarser; exact Hin | apply (proj1 (i2s_scale_finer p Hin)) | exact Hd].
  Qed.

  Theorem s2lms_displacement_compressed : forall p d,
    In p named_layouts -> 0 <= d ->
    rebase_scale (S2LMS_SCALE p) (q_scale p) d <= d.
  Proof.
    intros p d Hin Hd.
    apply coarse_zoom_magnitude_bounded;
      [apply s2lms_scale_coarser; exact Hin | apply (proj1 (i2s_scale_finer p Hin)) | exact Hd].
  Qed.

  (** ========================================================================= *)
  (** 2. FINE ZOOMING: PRECISION RESOLUTION EXPANSION                         *)
  (** ========================================================================= *)

  (** I2S (1/alpha -> silver, ratio 5.58) and LMS2S (light-ms -> silver, ratio
      14.31) are fine at every named width: they expand. *)
  Theorem fine_zoom_expands : forall S Q d,
    0 < Q <= S -> 0 <= d -> d <= rebase_scale S Q d.
  Proof.
    intros S Q d HSQ Hd. unfold rebase_scale.
    assert (Hmul : d * Q <= d * S) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (Hdiv : (d * Q) / Q = d) by (apply Z.div_mul; lia).
    assert (Hmono : (d * Q) / Q <= (d * S) / Q) by (apply Z.div_le_mono; lia).
    lia.
  Qed.

  Theorem lms2s_scale_finer : forall p, In p named_layouts ->
    0 < q_scale p <= LMS2S_SCALE p.
  Proof. over_layouts_fine. Qed.

  Theorem fine_zoom_resolution_expanded : forall p d,
    In p named_layouts -> 0 <= d ->
    d <= rebase_scale (I2S_SCALE p) (q_scale p) d.
  Proof. intros p d Hin Hd. apply fine_zoom_expands; [apply i2s_scale_finer |]; assumption. Qed.

  Theorem lms_zoom_resolution_expanded : forall p d,
    In p named_layouts -> 0 <= d ->
    d <= rebase_scale (LMS2S_SCALE p) (q_scale p) d.
  Proof. intros p d Hin Hd. apply fine_zoom_expands; [apply lms2s_scale_finer |]; assumption. Qed.

  (** ** The rebase error at a width-relative scale.

      For any real ratio c and its numerator S floored over Q, and any
      displacement |d| <= Q / 4, the integer rebase (d * S) / Q is within
      5/4 of the exact d * c. At Q = 2^W this covers every finite displacement
      of a width-W word. *)
  Theorem rebase_error_width_relative : forall (S Q d : Z) (c : R),
    (0 < Q)%Z ->
    (IZR S <= c * IZR Q < IZR S + 1)%R ->
    (4 * Z.abs d <= Q)%Z ->
    (Rabs (IZR (rebase_scale S Q d) - IZR d * c) <= 5 / 4)%R.
  Proof.
    intros S Q d c HQ [Hc1 Hc2] Hd.
    unfold rebase_scale.
    assert (HQR : (0 < IZR Q)%R) by (apply IZR_lt; exact HQ).
    pose proof (Z.div_mod (d * S) Q ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (d * S) Q HQ) as Hm.
    set (q := (d * S) / Q) in *. set (m := (d * S) mod Q) in *.
    assert (Hq : (IZR q * IZR Q = IZR d * IZR S - IZR m)%R).
    { rewrite <- !mult_IZR, <- minus_IZR. f_equal. lia. }
    assert (Hm' : (0 <= IZR m < IZR Q)%R)
      by (split; [apply IZR_le | apply IZR_lt]; lia).
    assert (Hdq : (4 * Rabs (IZR d) <= IZR Q)%R).
    { rewrite Rabs_Zabs. rewrite <- mult_IZR. apply IZR_le. lia. }
    (* IZR q - d c = (d S - m)/Q - d c = d (S - c Q)/Q - m/Q *)
    assert (E : (IZR q - IZR d * c = IZR d * ((IZR S - c * IZR Q) / IZR Q)
                                     - IZR m / IZR Q)%R).
    { assert (Hq' : (IZR q = (IZR d * IZR S - IZR m) / IZR Q)%R).
      { apply Rmult_eq_reg_r with (IZR Q); [| lra].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
      rewrite Hq'. field. lra. }
    rewrite E.
    assert (Hf : (Rabs ((IZR S - c * IZR Q) / IZR Q) <= / IZR Q)%R).
    { unfold Rdiv. rewrite Rabs_mult, (Rabs_right (/ IZR Q))
        by (apply Rle_ge; left; apply Rinv_0_lt_compat; lra).
      rewrite <- (Rmult_1_l (/ IZR Q)) at 2.
      apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra |].
      apply Rabs_le; lra. }
    assert (Hmq : (0 <= IZR m / IZR Q < 1)%R).
    { split.
      - apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
      - apply Rmult_lt_reg_r with (IZR Q); [lra |].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
    assert (Ht : (Rabs (IZR d * ((IZR S - c * IZR Q) / IZR Q)) <= 1 / 4)%R).
    { rewrite Rabs_mult.
      apply Rle_trans with ((Rabs (IZR d) * / IZR Q)%R).
      - apply Rmult_le_compat_l; [apply Rabs_pos | exact Hf].
      - apply Rmult_le_reg_r with (IZR Q); [lra |].
        rewrite Rmult_assoc, Rinv_l by lra. lra. }
    set (A := (IZR d * ((IZR S - c * IZR Q) / IZR Q))%R) in *.
    set (B := (IZR m / IZR Q)%R) in *.
    pose proof (Rabs_triang A (- B)) as Htr.
    rewrite Rabs_Ropp in Htr.
    rewrite (Rabs_right B) in Htr by lra.
    unfold Rminus. lra.
  Qed.

  (** ========================================================================= *)
  (** 3. MONOTONICITY & BUCKET ORDER PRESERVATION                             *)
  (** ========================================================================= *)

  (** Rebase scaling preserves operand ordering:
      d1 <= d2 -> rebase_scale S Q d1 <= rebase_scale S Q d2.
      This guarantees that integer index slicing in the rebased domain
      is an order-preserving bucket-sort. *)

  Theorem rebase_scale_monotonic : forall S Q d1 d2,
    0 <= S -> 0 < Q -> d1 <= d2 ->
    rebase_scale S Q d1 <= rebase_scale S Q d2.
  Proof.
    intros S Q d1 d2 HS HQ Hle.
    unfold rebase_scale.
    apply Z.div_le_mono; [lia |].
    apply Z.mul_le_mono_nonneg_r; lia.
  Qed.

  (** ========================================================================= *)
  (** 4. ZERO-OVERHEAD THRESHOLD FILTERING VIA 0-ULP ABSORPTION               *)
  (** ========================================================================= *)

  (** A threshold on the gap is one integer compare. Past the cut the
      correction of P94_RebaseDominantAddSub.v is zero and the result is the
      dominant word (P94 zero_correction_returns_the_dominant). *)

  Definition filter_threshold (idx_dom : Z) (cutoff : Z) : Z :=
    idx_dom - cutoff.

  Theorem rebase_threshold_filter_exact_absorption : forall idx_dom idx_sub cutoff,
    idx_sub <= filter_threshold idx_dom cutoff ->
    idx_dom - idx_sub >= cutoff.
  Proof.
    intros idx_dom idx_sub cutoff Hcut.
    unfold filter_threshold in Hcut.
    lia.
  Qed.

  (** ========================================================================= *)
  (** 5. ZOOM SCALES, MODES, AND SBP16 CSD LADDER BOUNDS                        *)
  (** ========================================================================= *)

  (** Sections 1-4 are stated on rebase_scale, the floor of d * S / Q. The
      implementation does not multiply: it walks a CSD ladder with 13 guard bits
      and rounds to nearest (P07 csd_rebase, sbp_rebase.py rebase_linear and
      build_rebase_comb). *)

  (** The phi and Avogadro scales, beside S2I / I2S / S2LMS / LMS2S. *)
  Definition S2PHI_SCALE (p : SbpParams) : Z := scale_at t128_silver2phi p.
  Definition PHI2S_SCALE (p : SbpParams) : Z := scale_at t128_phi2silver p.
  Definition S2A_SCALE (p : SbpParams) : Z := scale_at t128_silver_to_avogadro p.
  Definition A2S_SCALE (p : SbpParams) : Z := scale_at t128_avogadro_to_silver p.

  Theorem zoom_scales_at_width_16 :
    S2PHI_SCALE sbp16 = 120033 /\ PHI2S_SCALE sbp16 = 35781 /\
    S2A_SCALE sbp16 = 1054 /\ A2S_SCALE sbp16 = 4071391.
  Proof. repeat split; reflexivity. Qed.

  (** Silver -> Avogadro and phi -> silver compress; their inverses expand. *)
  Theorem s2a_scale_coarser : forall p, In p named_layouts ->
    0 <= S2A_SCALE p <= q_scale p.
  Proof. over_layouts. Qed.

  Theorem phi2s_scale_coarser : forall p, In p named_layouts ->
    0 <= PHI2S_SCALE p <= q_scale p.
  Proof. over_layouts. Qed.

  Theorem s2phi_scale_finer : forall p, In p named_layouts ->
    0 < q_scale p <= S2PHI_SCALE p.
  Proof. over_layouts_fine. Qed.

  Theorem a2s_scale_finer : forall p, In p named_layouts ->
    0 < q_scale p <= A2S_SCALE p.
  Proof. over_layouts_fine. Qed.

  (** ** The modes: sbp_dynamic_rebase_filter.py get_zoom_ladders *)

  Inductive zoom := ZIdentity | ZCoarse | ZMacro | ZFine | ZLightMs.

  (** inverse = false is FORWARD_ZOOM (silver -> target), true is INVERSE_ZOOM. *)
  Definition zoom_chain (z : zoom) (inverse : bool) : csd_chain :=
    match z, inverse with
    | ZIdentity, _ => []
    | ZCoarse, false => [s2i_taps]
    | ZCoarse, true => [i2s_taps]
    | ZMacro, false => [silver_to_avogadro_taps]
    | ZMacro, true => [avogadro_to_silver_taps]
    | ZFine, false => [silver2phi_taps]
    | ZFine, true => [phi2silver_taps]
    | ZLightMs, false => [silver_to_lightms_taps]
    | ZLightMs, true => [lightms_to_silver_taps]
    end.

  (** ** The ladder against the scale, at SBP16

      Over every displacement 0 .. 2^14 (the finite span of a 16-bit word), the
      guarded ladder is the floor scale or one code above it. *)

  Definition disps14 : list Z := map Z.of_nat (seq 0 16385).

  Definition within_one (ts : list tap) (S : Z) : bool :=
    forallb (fun d => let e := csd_rebase [ts] d - rebase_scale S 65536 d in
                      (0 <=? e) && (e <=? 1)) disps14.

  (** A single ladder list within one code of its floor scale, by the P07A bound. *)
  Lemma within_one_of_bound : forall ts N, in_range csd_m ts -> num csd_m ts = N ->
    Z.of_nat (length ts) < 2048 -> within_one ts (N / 2 ^ 112) = true.
  Proof.
    intros ts N Hr HN HK. unfold within_one. rewrite forallb_forall.
    intros d Hd. unfold disps14 in Hd. apply in_map_iff in Hd.
    destruct Hd as [k [<- Hk]]. rewrite in_seq in Hk.
    assert (Hk16 : (k <= 16384)%nat) by (destruct Hk as [_ Hk]; apply Nat.lt_succ_r; exact Hk).
    assert (Hk16Z : Z.of_nat k <= 16384) by (apply Nat2Z.inj_le in Hk16; exact Hk16).
    pose proof (csd_single_within_one ts N (Z.of_nat k) Hr HN HK
      (Nat2Z.is_nonneg k) Hk16Z) as Hb.
    unfold rebase_scale. cbv beta zeta.
    apply Bool.andb_true_iff. split; rewrite ?Z.leb_le; lia.
  Qed.

  Lemma scale16_112 : forall n, scale_at n sbp16 = n / 2 ^ 112.
  Proof.
    intro n. unfold scale_at.
    replace (SCALE_BITS - p_width sbp16) with 112 by reflexivity. reflexivity.
  Qed.

  Lemma within_one_at : forall ts T S, in_range csd_m ts -> num csd_m ts = T ->
    (length ts <= 2000)%nat -> S = T / 2 ^ 112 -> within_one ts S = true.
  Proof.
    intros ts T S Hr HT Hl HS. subst S.
    apply within_one_of_bound; [exact Hr | exact HT | lia].
  Qed.

  Theorem ladder_within_one_code_of_the_scale_16 :
    within_one s2i_taps (S2I_SCALE sbp16) = true /\
    within_one i2s_taps (I2S_SCALE sbp16) = true /\
    within_one silver_to_avogadro_taps (S2A_SCALE sbp16) = true /\
    within_one avogadro_to_silver_taps (A2S_SCALE sbp16) = true /\
    within_one silver2phi_taps (S2PHI_SCALE sbp16) = true /\
    within_one phi2silver_taps (PHI2S_SCALE sbp16) = true /\
    within_one silver_to_lightms_taps (S2LMS_SCALE sbp16) = true /\
    within_one lightms_to_silver_taps (LMS2S_SCALE sbp16) = true.
  Proof.
    destruct table_is_in_range as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10
      & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18).
    exact (conj (within_one_at _ _ _ A12 s2i_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_s2i))
      (conj (within_one_at _ _ _ A7 i2s_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_i2s))
      (conj (within_one_at _ _ _ A14 silver_to_avogadro_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_silver_to_avogadro))
      (conj (within_one_at _ _ _ A2 avogadro_to_silver_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_avogadro_to_silver))
      (conj (within_one_at _ _ _ A13 silver2phi_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_silver2phi))
      (conj (within_one_at _ _ _ A9 phi2silver_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_phi2silver))
      (conj (within_one_at _ _ _ A16 silver_to_lightms_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_silver_to_lightms))
      (within_one_at _ _ _ A8 lightms_to_silver_numerator ltac:(apply Nat.leb_le; reflexivity) (scale16_112 t128_lightms_to_silver))))))))).
  Qed.

End DynamicRebaseScaleScales.
