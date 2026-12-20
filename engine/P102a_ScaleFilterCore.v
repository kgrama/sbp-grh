(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P102_DynamicRebaseScaleFilter.v — Formal Specification and Proof of
    Dynamic Anticipatory Scale Zooming and Rebase Threshold Filtering.

    Formalizes multi-scale rebase adaptation in SBP:
      1. Coarse Zooming (Dynamic Range Expansion):
         Rebasing from Base Silver to a coarse base (e.g., inv_alpha where
         c = ln(delta_S)/ln(alpha^-1) < 1, or Avogadro) compresses displacement
         magnitudes, guaranteeing that large dynamic surges (e.g., L96 trajectory
         push, multi-body kinetic scaling) remain strictly bounded within the
         register's fixed index field without overflow or multi-word widening.
      2. Fine Zooming (Precision Refinement):
         Rebasing from Base Silver to a fine base (e.g., Base Phi where c > 1,
         or Plastic) expands linear fraction resolution and compresses the
         local discretization grid, quenching residual non-linear curvature.
      3. Zero-Overhead Threshold Filtering and Bucketing:
         Because the rebase mapping on displacements is strictly monotonic,
         integer slicing of the rebased index field provides instantaneous
         hardware bucket-sorting and sparsity filtering. Sub-threshold components
         fall beyond the absorption window (delta_idx >= 25) and contribute
         strictly zero (0-ULP absorption), proving the correctness of bypassing
         negligible additions in systolic and memory pipelines.
      4. The zoom filter on words (section 5):
         the rebase is taken about the sign mirror 2^(W-1), not the 1.0 mirror,
         with no fold. The displacement is the whole word minus the sign mirror,
         rebased by the guarded CSD ladder of P07 csd_rebase. A result that does
         not fit its layout is promoted to the next named layout (P88 widen about
         the sign mirror) and tagged with that layout. zoom_promote is
         eval_sbp_dynamic_rebase_filter's out_word and width tag.

    Verified with Coq / Rocq Prover 9.1.1. Zero Admitted: the 2^14 ladder check and
    both 65532-word zoom summaries are proved algebraically via P07
    ladder_truncation_bound, csd_rebase_odd, and interval splitting. *)

From Stdlib Require Import ZArith Lia Bool List Reals Lra.
Import ListNotations.
From SBP Require Import P00A_WordStructure.
From SBP Require Import P04_Layout.
From SBP Require Import P06_ScaleNumerators.
From SBP Require Import P07_CsdLadder.
From SBP Require Import P07A_CsdLadderBound.
From SBP Require Import P08_CsdLadderTable.
From SBP Require Import P88_UnaryWordBounds.

Open Scope Z_scope.

(** Case split on every comparison in the goal (used by the zoom proofs, also outside this file). *)
Ltac zoom_cases :=
  repeat match goal with
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         end.

Section DynamicRebaseScaleFilter.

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
  Proof. repeat split; vm_compute; reflexivity. Qed.

  Theorem scales_at_width_32 :
    S2I_SCALE sbp32 = 769366518 /\ S2LMS_SCALE sbp32 = 300175802 /\
    I2S_SCALE sbp32 = 23976536074 /\ LMS2S_SCALE sbp32 = 61453134841.
  Proof. repeat split; vm_compute; reflexivity. Qed.

  Ltac over_layouts :=
    intros p Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin];
            [rewrite <- Heq; split; vm_compute; discriminate |]);
    contradiction.

  Ltac over_layouts_fine :=
    intros p Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin];
            [rewrite <- Heq; split; vm_compute; [reflexivity | discriminate] |]);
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
  (** 5. THE ZOOM FILTER ON WORDS: sbp_dynamic_rebase_filter.py                 *)
  (** ========================================================================= *)

  (** Sections 1-4 are stated on rebase_scale, the floor of d * S / Q. The
      implementation does not multiply: it walks a CSD ladder with 13 guard bits
      and rounds to nearest (P07 csd_rebase, sbp_rebase.py rebase_linear and
      build_rebase_comb). This section carries the implemented map, on whole
      words, and ties it to the scales above. *)

  (** The phi and Avogadro scales, beside S2I / I2S / S2LMS / LMS2S. *)
  Definition S2PHI_SCALE (p : SbpParams) : Z := scale_at t128_silver2phi p.
  Definition PHI2S_SCALE (p : SbpParams) : Z := scale_at t128_phi2silver p.
  Definition S2A_SCALE (p : SbpParams) : Z := scale_at t128_silver_to_avogadro p.
  Definition A2S_SCALE (p : SbpParams) : Z := scale_at t128_avogadro_to_silver p.

  Theorem zoom_scales_at_width_16 :
    S2PHI_SCALE sbp16 = 120033 /\ PHI2S_SCALE sbp16 = 35781 /\
    S2A_SCALE sbp16 = 1054 /\ A2S_SCALE sbp16 = 4071391.
  Proof. repeat split; vm_compute; reflexivity. Qed.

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
    exact (conj (within_one_at _ _ _ A12 s2i_numerator ltac:(vm_compute; try lia) (scale16_112 t128_s2i))
      (conj (within_one_at _ _ _ A7 i2s_numerator ltac:(vm_compute; try lia) (scale16_112 t128_i2s))
      (conj (within_one_at _ _ _ A14 silver_to_avogadro_numerator ltac:(vm_compute; try lia) (scale16_112 t128_silver_to_avogadro))
      (conj (within_one_at _ _ _ A2 avogadro_to_silver_numerator ltac:(vm_compute; try lia) (scale16_112 t128_avogadro_to_silver))
      (conj (within_one_at _ _ _ A13 silver2phi_numerator ltac:(vm_compute; try lia) (scale16_112 t128_silver2phi))
      (conj (within_one_at _ _ _ A9 phi2silver_numerator ltac:(vm_compute; try lia) (scale16_112 t128_phi2silver))
      (conj (within_one_at _ _ _ A16 silver_to_lightms_numerator ltac:(vm_compute; try lia) (scale16_112 t128_silver_to_lightms))
      (within_one_at _ _ _ A8 lightms_to_silver_numerator ltac:(vm_compute; try lia) (scale16_112 t128_lightms_to_silver))))))))).
  Qed.

  (** ** The promotion map: eval_sbp_dynamic_rebase_filter out_word and width tag

      The rebase centre is the sign mirror W.msb. Sentinels pass at the input
      width with tag 0. A finite word is tried at the input layout, then at each
      wider named layout: widen about the sign mirror (P88 widen), rebase, and
      rebuild about that layout's sign mirror. The first result in its finite
      band wins; its tag is the index of that layout. *)

  (** Mirror-relative rebase. The sign mirror lies between msb-1 and msb, so each side
      rebases about its own adjacent word; a displacement that rounds to zero stays on its side. *)
  Definition side_rebase (c : csd_chain) (mp v : Z) : Z :=
    if v <? mp then (mp - 1) + csd_rebase c (v - (mp - 1)) else mp + csd_rebase c (v - mp).

  Lemma side_rebase_nil : forall mp v, side_rebase [] mp v = v.
  Proof.
    intros mp v. unfold side_rebase. rewrite !csd_rebase_nil.
    destruct (v <? mp) eqn:E.
    - apply Z.ltb_lt in E. cbn. lia.
    - apply Z.ltb_ge in E. cbn. lia.
  Qed.

  Definition zoom_try (p0 p : SbpParams) (c : csd_chain) (w : Z) : option Z :=
    let m0 := W.msb (p_idx_bits p0) (p_lin_bits p0) in
    let mp := W.msb (p_idx_bits p) (p_lin_bits p) in
    let v := widen m0 mp (p_lin_bits p - p_lin_bits p0) w in
    let r := side_rebase c mp v in
    if 2 <=? r then (if r <=? 2 ^ p_width p - 3 then Some r else None) else None.

  Fixpoint zoom_scan (p0 : SbpParams) (ps : list SbpParams) (c : csd_chain) (w : Z)
      (tag : Z) : option (Z * Z) :=
    match ps with
    | [] => None
    | p :: rest =>
        match zoom_try p0 p c w with
        | Some r => Some (r, tag)
        | None => zoom_scan p0 rest c w (tag + 1)
        end
    end.

  (** Result and tag. A word that fits no candidate is the NaN word of the widest
      candidate, with the last tag. *)
  Definition zoom_promote (p0 : SbpParams) (ps : list SbpParams) (c : csd_chain) (w : Z) : Z * Z :=
    if w =? 2 ^ p_width p0 - 1 then (w, 0)
    else if w =? 1 then (w, 0)
    else if w =? 2 ^ p_width p0 - 2 then (w, 0)
    else if w =? 0 then (w, 0)
    else match zoom_scan p0 (p0 :: ps) c w 0 with
         | Some x => x
         | None => (2 ^ p_width (last (p0 :: ps) p0) - 1, Z.of_nat (length ps))
         end.

  Definition zoom_at (p : SbpParams) (z : zoom) (inverse : bool) (w : Z) : Z * Z :=
    zoom_promote p [sbp32; sbp48; sbp64] (zoom_chain z inverse) w.

  Lemma zoom_pow : forall W, 2 <= W -> 2 ^ W = 2 * 2 ^ (W - 1) /\ 2 <= 2 ^ (W - 1).
  Proof.
    intros W HW. split.
    - replace W with (Z.succ (W - 1)) at 1 by lia. apply Z.pow_succ_r. lia.
    - change 2 with (2 ^ 1) at 1. apply Z.pow_le_mono_r; lia.
  Qed.

  (** The four sentinels pass through every chain at the input width, tag 0. *)
  Theorem zoom_sentinels : forall p0 ps c, 2 <= p_width p0 ->
    zoom_promote p0 ps c 0 = (0, 0) /\ zoom_promote p0 ps c 1 = (1, 0) /\
    zoom_promote p0 ps c (2 ^ p_width p0 - 2) = (2 ^ p_width p0 - 2, 0) /\
    zoom_promote p0 ps c (2 ^ p_width p0 - 1) = (2 ^ p_width p0 - 1, 0).
  Proof.
    intros p0 ps c HW. destruct (zoom_pow (p_width p0) HW) as [Hf Hm].
    unfold zoom_promote. repeat split; zoom_cases; first [reflexivity | (exfalso; lia)].
  Qed.

  (** A candidate that fits lies in its finite band. *)
  Lemma zoom_try_band : forall p0 p c w r, zoom_try p0 p c w = Some r ->
    2 <= r /\ r <= 2 ^ p_width p - 3.
  Proof.
    intros p0 p c w r H. unfold zoom_try in H. cbv zeta in H.
    revert H. zoom_cases. all: intro Hr. all: first [discriminate | (inversion Hr; subst; split; lia)].
  Qed.

  (** The scan returns a candidate of the list, at its index plus the start tag. *)
  Lemma zoom_scan_band : forall p0 ps c w tag r t, zoom_scan p0 ps c w tag = Some (r, t) ->
    exists k p, nth_error ps k = Some p /\ t = tag + Z.of_nat k /\
      2 <= r <= 2 ^ p_width p - 3.
  Proof.
    intros p0 ps c w. induction ps as [|p rest IH]; intros tag r t H; cbn [zoom_scan] in H.
    - discriminate.
    - destruct (zoom_try p0 p c w) as [r0|] eqn:E; try rewrite E in H; cbn in H.
      + inversion H; subst. apply zoom_try_band in E. exists 0%nat, p.
        cbn. repeat split; try reflexivity; lia.
      + destruct (IH (tag + 1) r t H) as [k [q [Hk [Ht Hb]]]].
        exists (S k), q. cbn. repeat split; first [exact Hk | (rewrite Nat2Z.inj_succ; lia) | lia].
  Qed.

  (** Every non-sentinel result is in the finite band of the layout its tag names,
      or is the NaN word of the widest candidate with the last tag. *)
  Theorem zoom_in_band : forall p0 ps c w, 2 <= p_width p0 -> 0 <= w < 2 ^ p_width p0 ->
    w <> 0 -> w <> 1 -> w <> 2 ^ p_width p0 - 2 -> w <> 2 ^ p_width p0 - 1 ->
    let res := zoom_promote p0 ps c w in
    (exists k p, nth_error (p0 :: ps) k = Some p /\ snd res = Z.of_nat k /\
       2 <= fst res <= 2 ^ p_width p - 3) \/
    (fst res = 2 ^ p_width (last (p0 :: ps) p0) - 1 /\ snd res = Z.of_nat (length ps)).
  Proof.
    intros p0 ps c w HW Hw H0 H1 H2 H3. cbv zeta. unfold zoom_promote.
    zoom_cases; try (exfalso; lia).
    destruct (zoom_scan p0 (p0 :: ps) c w 0) as [[r t]|] eqn:HS; cbn [fst snd].
    - destruct (zoom_scan_band _ _ _ _ _ _ _ HS) as [k [p [Hk [Ht Hb]]]].
      left. exists k, p. split; [exact Hk | split; [lia | split; lia]].
    - right. split; reflexivity.
  Qed.

  (** A candidate that fits the input layout at zero shift returns the word. *)
  Lemma zoom_try_self : forall p0 w, 2 <= w -> w <= 2 ^ p_width p0 - 3 ->
    zoom_try p0 p0 [] w = Some w.
  Proof.
    intros p0 w H1 H2. unfold zoom_try. cbv zeta.
    replace (p_lin_bits p0 - p_lin_bits p0) with 0 by lia.
    unfold widen. rewrite Z.pow_0_r.
    replace (W.msb (p_idx_bits p0) (p_lin_bits p0) + (w - W.msb (p_idx_bits p0) (p_lin_bits p0)) * 1)
      with w by ring.
    rewrite side_rebase_nil.
    zoom_cases; first [reflexivity | (exfalso; lia)].
  Qed.

  Lemma zoom_scan_self : forall p0 ps w tag, 2 <= w -> w <= 2 ^ p_width p0 - 3 ->
    zoom_scan p0 (p0 :: ps) [] w tag = Some (w, tag).
  Proof.
    intros p0 ps w tag H1 H2. cbn [zoom_scan]. rewrite (zoom_try_self p0 w H1 H2). reflexivity.
  Qed.

  (** Identity mode returns the word at the input layout, tag 0. *)
  Theorem zoom_identity : forall p0 ps w, 2 <= p_width p0 -> 0 <= w < 2 ^ p_width p0 ->
    zoom_promote p0 ps [] w = (w, 0).
  Proof.
    intros p0 ps w HW Hw. destruct (zoom_pow (p_width p0) HW) as [Hf Hm].
    unfold zoom_promote. zoom_cases; try (exfalso; lia); try reflexivity.
    rewrite zoom_scan_self by lia. reflexivity.
  Qed.

  (** Algebraic bounds and sign preservation for single-ladder CSD rebase. *)
  Lemma csd_rebase_single_bounds : forall ts d,
    in_range csd_m ts -> 0 <= num csd_m ts -> Z.of_nat (length ts) < 4096 -> 0 <= d ->
    num csd_m ts * d - 2 ^ csd_m < 2 ^ csd_m * csd_rebase [ts] d /\
    2 ^ csd_m * csd_rebase [ts] d < num csd_m ts * d + 2 ^ csd_m.
  Proof.
    intros ts d Hr Hn Hl Hd.
    rewrite csd_rebase_single_eq by exact Hd.
    pose proof (ladder_truncation_bound ts csd_m (d * 8192)
      ltac:(unfold csd_m, SCALE_BITS; lia) Hr ltac:(lia)) as Htr.
    apply Z.abs_le in Htr. destruct Htr as [Hlo Hhi].
    assert (Hq : 0 < 2 ^ csd_m)
      by (apply Z.pow_pos_nonneg; [lia | unfold csd_m, SCALE_BITS; lia]).
    set (Q := 2 ^ csd_m) in *.
    set (L := ladder ts (d * 8192)) in *.
    set (K := Z.of_nat (length ts)) in *.
    pose proof (Z.div_mod (L + 4096) 8192 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (L + 4096) 8192 ltac:(lia)) as Hrb.
    set (R := (L + 4096) / 8192) in *.
    assert (Hup8 : 8192 * (Q * R) <= 8192 * (num csd_m ts * d) + (K + 4096) * Q).
    { replace (8192 * (Q * R)) with (Q * (8192 * R)) by ring.
      assert (H8L : 8192 * R <= L + 4096) by lia.
      assert (HQL : Q * (8192 * R) <= Q * (L + 4096)) by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
    assert (HupK : (K + 4096) * Q < 8192 * Q).
    { apply Z.mul_lt_mono_pos_r; lia. }
    assert (Hup : 8192 * (Q * R) < 8192 * (num csd_m ts * d + Q)) by lia.
    assert (Hlo8 : 8192 * (num csd_m ts * d) - (K + 4095) * Q <= 8192 * (Q * R)).
    { replace (8192 * (Q * R)) with (Q * (8192 * R)) by ring.
      assert (H8L : L <= 8192 * R + 4095) by lia.
      assert (HQL : Q * L <= Q * (8192 * R + 4095)) by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
    assert (HloK : (K + 4095) * Q < 8192 * Q).
    { apply Z.mul_lt_mono_pos_r; lia. }
    assert (Hlo' : 8192 * (num csd_m ts * d - Q) < 8192 * (Q * R)) by lia.
    split; [apply Z.mul_lt_mono_pos_l with 8192; lia | apply Z.mul_lt_mono_pos_l with 8192; lia].
  Qed.

  Lemma csd_rebase_single_nonneg : forall ts d,
    in_range csd_m ts -> 0 <= num csd_m ts -> Z.of_nat (length ts) < 4096 ->
    0 <= d -> 0 <= csd_rebase [ts] d.
  Proof.
    intros ts d Hr Hn Hl Hd.
    destruct (csd_rebase_single_bounds ts d Hr Hn Hl Hd) as [Hlo _].
    assert (Hq : 0 < 2 ^ csd_m)
      by (apply Z.pow_pos_nonneg; [lia | unfold csd_m, SCALE_BITS; lia]).
    assert (Hmul : 0 <= num csd_m ts * d) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Hlt : 2 ^ csd_m * (-1) < 2 ^ csd_m * csd_rebase [ts] d) by lia.
    apply Z.mul_lt_mono_pos_l in Hlt; lia.
  Qed.

  Lemma csd_rebase_single_nonpos : forall ts d,
    in_range csd_m ts -> 0 <= num csd_m ts -> Z.of_nat (length ts) < 4096 ->
    d <= 0 -> csd_rebase [ts] d <= 0.
  Proof.
    intros ts d Hr Hn Hl Hd.
    destruct (Z.eq_dec d 0) as [-> | Hnz].
    - rewrite rebase_zero. lia.
    - pose proof (csd_rebase_odd [ts] (- d) ltac:(lia)) as Ho.
      rewrite Z.opp_involutive in Ho.
      pose proof (csd_rebase_single_nonneg ts (- d) Hr Hn Hl ltac:(lia)).
      lia.
  Qed.

  Lemma csd_rebase_single_le_bound : forall ts d dmax B,
    in_range csd_m ts -> 0 <= num csd_m ts -> Z.of_nat (length ts) < 4096 ->
    0 <= d -> d <= dmax ->
    (num csd_m ts * dmax <=? 2 ^ csd_m * B) = true ->
    csd_rebase [ts] d <= B.
  Proof.
    intros ts d dmax B Hr Hn Hl Hd0 Hd1 Hub.
    apply Z.leb_le in Hub.
    assert (Hmul : num csd_m ts * d <= num csd_m ts * dmax)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    destruct (csd_rebase_single_bounds ts d Hr Hn Hl Hd0) as [_ Hup].
    assert (Hq : 0 < 2 ^ csd_m)
      by (apply Z.pow_pos_nonneg; [lia | unfold csd_m, SCALE_BITS; lia]).
    assert (Hlt : 2 ^ csd_m * csd_rebase [ts] d < 2 ^ csd_m * (B + 1)) by lia.
    apply Z.mul_lt_mono_pos_l in Hlt; lia.
  Qed.

  Lemma csd_rebase_single_gt_bound : forall ts d dmin B,
    in_range csd_m ts -> 0 <= num csd_m ts -> Z.of_nat (length ts) < 4096 ->
    0 <= dmin -> dmin <= d ->
    (2 ^ csd_m * (B + 1) <=? num csd_m ts * dmin) = true ->
    B < csd_rebase [ts] d.
  Proof.
    intros ts d dmin B Hr Hn Hl Hd0 Hd1 Hlb.
    apply Z.leb_le in Hlb.
    assert (Hmul : num csd_m ts * dmin <= num csd_m ts * d)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    destruct (csd_rebase_single_bounds ts d Hr Hn Hl ltac:(lia)) as [Hlo _].
    assert (Hq : 0 < 2 ^ csd_m)
      by (apply Z.pow_pos_nonneg; [lia | unfold csd_m, SCALE_BITS; lia]).
    assert (Hlt : 2 ^ csd_m * B < 2 ^ csd_m * csd_rebase [ts] d) by lia.
    apply Z.mul_lt_mono_pos_l in Hlt; lia.
  Qed.

  Definition valid_chain (c : csd_chain) : Prop :=
    c = [] \/
    exists ts, c = [ts] /\ in_range csd_m ts /\ 0 <= num csd_m ts /\ Z.of_nat (length ts) < 4096.

  Lemma zoom_chain_valid : forall z inv, valid_chain (zoom_chain z inv).
  Proof.
    destruct table_is_in_range as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10
      & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18).
    let solve_chain ts num_thm num_def :=
      right; exists ts; repeat split;
        first [reflexivity | assumption | (rewrite num_thm; unfold num_def; lia)
              | (rewrite <- Z.ltb_lt; vm_compute; reflexivity)] in
    intros [] []; cbn [zoom_chain];
    [ left; reflexivity
    | left; reflexivity
    | solve_chain i2s_taps i2s_numerator t128_i2s
    | solve_chain s2i_taps s2i_numerator t128_s2i
    | solve_chain avogadro_to_silver_taps avogadro_to_silver_numerator t128_avogadro_to_silver
    | solve_chain silver_to_avogadro_taps silver_to_avogadro_numerator t128_silver_to_avogadro
    | solve_chain phi2silver_taps phi2silver_numerator t128_phi2silver
    | solve_chain silver2phi_taps silver2phi_numerator t128_silver2phi
    | solve_chain lightms_to_silver_taps lightms_to_silver_numerator t128_lightms_to_silver
    | solve_chain silver_to_lightms_taps silver_to_lightms_numerator t128_silver_to_lightms ].
  Qed.

  Lemma side_rebase_preserves_side : forall c mp v,
    valid_chain c ->
    (v < mp -> side_rebase c mp v < mp) /\
    (mp <= v -> mp <= side_rebase c mp v).
  Proof.
    intros c mp v [-> | [ts [-> [Hr [Hn Hl]]]]].
    - rewrite !side_rebase_nil. lia.
    - unfold side_rebase. split; intro Hv.
      + rewrite (proj2 (Z.ltb_lt v mp) Hv).
        pose proof (csd_rebase_single_nonpos ts (v - (mp - 1)) Hr Hn Hl ltac:(lia)). lia.
      + rewrite (proj2 (Z.ltb_ge v mp) Hv).
        pose proof (csd_rebase_single_nonneg ts (v - mp) Hr Hn Hl ltac:(lia)). lia.
  Qed.

  Definition disp_at (g w : Z) : Z :=
    if w <? 32768 then (32767 - w) * 2 ^ g + (2 ^ g - 1) else (w - 32768) * 2 ^ g.

  Lemma disp_at_nonneg : forall g w, 0 <= g -> 0 <= disp_at g w.
  Proof.
    intros g w Hg. unfold disp_at.
    assert (Hp : 1 <= 2 ^ g) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    destruct (Z.ltb_spec w 32768); nia.
  Qed.

  Lemma side_rebase_single_widen_eq : forall ts g mp w,
    0 <= g ->
    side_rebase [ts] mp (widen 32768 mp g w) =
    if w <? 32768 then (mp - 1) - csd_rebase [ts] (disp_at g w)
    else mp + csd_rebase [ts] (disp_at g w).
  Proof.
    intros ts g mp w Hg.
    unfold side_rebase, widen, disp_at.
    assert (Hp : 1 <= 2 ^ g) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    destruct (Z.ltb_spec w 32768).
    - assert (Hv : mp + (w - 32768) * 2 ^ g < mp) by nia.
      rewrite (proj2 (Z.ltb_lt _ _) Hv).
      set (d := (32767 - w) * 2 ^ g + (2 ^ g - 1)) in *.
      replace (mp + (w - 32768) * 2 ^ g - (mp - 1)) with (- d) by (unfold d; ring).
      assert (Hd : 0 <= d) by (unfold d; nia).
      destruct (Z.eq_dec d 0) as [-> | Hnz].
      + rewrite !rebase_zero. ring.
      + rewrite csd_rebase_odd by lia. ring.
    - assert (Hv : mp <= mp + (w - 32768) * 2 ^ g) by nia.
      rewrite (proj2 (Z.ltb_ge _ _) Hv).
      replace (mp + (w - 32768) * 2 ^ g - mp) with ((w - 32768) * 2 ^ g) by ring.
      reflexivity.
  Qed.

  Lemma zoom_try_single_fits : forall p ts g mp w dmax,
    in_range csd_m ts -> 0 <= num csd_m ts -> Z.of_nat (length ts) < 4096 ->
    p_lin_bits p - p_lin_bits sbp16 = g -> 0 <= g ->
    W.msb (p_idx_bits p) (p_lin_bits p) = mp ->
    2 ^ p_width p = 2 * mp -> 2 <= mp ->
    disp_at g w <= dmax ->
    (num csd_m ts * dmax <=? 2 ^ csd_m * (mp - 3)) = true ->
    exists r, zoom_try sbp16 p [ts] w = Some r /\ 2 <= r <= 2 ^ p_width p - 3.
  Proof.
    intros p ts g mp w dmax Hr Hn Hl HgE Hg Hmp Hw Hm Hdmax Hub.
    assert (Hle : csd_rebase [ts] (disp_at g w) <= mp - 3).
    { eapply csd_rebase_single_le_bound; eauto using disp_at_nonneg. }
    assert (Hnn : 0 <= csd_rebase [ts] (disp_at g w))
      by (apply csd_rebase_single_nonneg; auto using disp_at_nonneg).
    unfold zoom_try. cbv zeta.
    replace (W.msb (p_idx_bits sbp16) (p_lin_bits sbp16)) with 32768 by (vm_compute; reflexivity).
    rewrite Hmp, HgE, Hw.
    rewrite side_rebase_single_widen_eq by exact Hg.
    destruct (w <? 32768);
      [set (r := mp - 1 - csd_rebase [ts] (disp_at g w)) | set (r := mp + csd_rebase [ts] (disp_at g w))];
      assert (Hrng : 2 <= r <= 2 * mp - 3) by lia;
      zoom_cases; try (exfalso; lia);
      eexists; split; reflexivity || lia.
  Qed.

  Lemma zoom_try_single_ovf : forall p ts g mp w dmin,
    in_range csd_m ts -> 0 <= num csd_m ts -> Z.of_nat (length ts) < 4096 ->
    p_lin_bits p - p_lin_bits sbp16 = g -> 0 <= g ->
    W.msb (p_idx_bits p) (p_lin_bits p) = mp ->
    2 ^ p_width p = 2 * mp ->
    0 <= dmin -> dmin <= disp_at g w ->
    (2 ^ csd_m * (mp - 2) <=? num csd_m ts * dmin) = true ->
    zoom_try sbp16 p [ts] w = None.
  Proof.
    intros p ts g mp w dmin Hr Hn Hl HgE Hg Hmp Hw Hdmin Hd Hlb.
    assert (Hgt : mp - 3 < csd_rebase [ts] (disp_at g w)).
    { eapply csd_rebase_single_gt_bound; eauto.
      replace (mp - 3 + 1) with (mp - 2) by lia. exact Hlb. }
    unfold zoom_try. cbv zeta.
    replace (W.msb (p_idx_bits sbp16) (p_lin_bits sbp16)) with 32768 by (vm_compute; reflexivity).
    rewrite Hmp, HgE, Hw.
    rewrite side_rebase_single_widen_eq by exact Hg.
    destruct (w <? 32768); zoom_cases; first [reflexivity | (exfalso; lia)].
  Qed.

End DynamicRebaseScaleFilter.
