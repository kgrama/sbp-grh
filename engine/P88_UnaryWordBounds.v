(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P88_UnaryWordBounds.v — accuracy bounds for the unary word maps:
    guarded widen/narrow, the log<->linear mode map, relu/sign, the finite band.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Reals Lra.
From SBP Require Import P00_NumberLine.
From SBP Require Import P00A_WordStructure.
From SBP Require Import P00E_NumberLineOps.
From SBP Require Import P00F_TwoReadings.
From SBP Require Import P04_Layout.
From SBP Require P79_LogToDecimal.
Local Notation pow2_pos := P79_LogToDecimal.pow2_pos.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. GUARDED WIDEN / NARROW: THE DEMOTION RESIDUE                           *)
(** ========================================================================= *)

Section Guarded.
  Variable ms md g : Z.
  Hypothesis Hg : 0 <= g.

  Definition widen  (w : Z) : Z := md + (w - ms) * 2 ^ g.
  Definition narrow (v : Z) : Z := ms + (v - md) / 2 ^ g.

  Theorem widen_maps_mirror : widen ms = md.
  Proof. unfold widen. rewrite Z.sub_diag. ring. Qed.

  Theorem widen_strict_monotone : forall w1 w2,
    w1 < w2 -> widen w1 < widen w2.
  Proof.
    intros w1 w2 Hlt. unfold widen.
    pose proof (pow2_pos g Hg).
    apply Z.add_lt_mono_l, Z.mul_lt_mono_pos_r; lia.
  Qed.

  Theorem narrow_widen_exact : forall w, narrow (widen w) = w.
  Proof.
    intros w. unfold narrow, widen.
    replace (md + (w - ms) * 2 ^ g - md) with ((w - ms) * 2 ^ g) by ring.
    pose proof (pow2_pos g Hg).
    rewrite Z.div_mul by lia. ring.
  Qed.

  Definition residue (v : Z) : Z := (v - md) mod 2 ^ g.

  Theorem residue_bound : forall v, 0 <= residue v < 2 ^ g.
  Proof.
    intros v. unfold residue.
    apply Z.mod_pos_bound, pow2_pos, Hg.
  Qed.

  Theorem widen_narrow_residue : forall v,
    widen (narrow v) = v - residue v.
  Proof.
    intros v. unfold widen, narrow, residue.
    pose proof (pow2_pos g Hg) as Hp.
    replace (ms + (v - md) / 2 ^ g - ms) with ((v - md) / 2 ^ g) by ring.
    pose proof (Z.div_mod (v - md) (2 ^ g)) as Hdm.
    assert (H : 2 ^ g <> 0) by lia.
    specialize (Hdm H).
    rewrite Z.mul_comm. lia.
  Qed.

  Corollary widen_narrow_exact_on_grid : forall v,
    residue v = 0 -> widen (narrow v) = v.
  Proof.
    intros v Hr. rewrite widen_narrow_residue, Hr. ring.
  Qed.

  Theorem narrow_monotone : forall v1 v2,
    v1 <= v2 -> narrow v1 <= narrow v2.
  Proof.
    intros v1 v2 Hle. unfold narrow.
    apply Z.add_le_mono_l, Z.div_le_mono; [apply pow2_pos, Hg | lia].
  Qed.

  Theorem narrow_absorbs_sub_ulp : forall w eps,
    0 <= eps < 2 ^ g -> narrow (widen w + eps) = w.
  Proof.
    intros w eps Heps. unfold narrow, widen.
    pose proof (pow2_pos g Hg).
    replace (md + (w - ms) * 2 ^ g + eps - md)
      with ((w - ms) * 2 ^ g + eps) by ring.
    rewrite Z.div_add_l by lia.
    rewrite (Z.div_small eps (2 ^ g)) by lia. ring.
  Qed.

End Guarded.

(** ========================================================================= *)
(** 2. THE MODE MAP: EXACT IN A SLOT, ONE UNIT AT AN INDEX MULTIPLE           *)
(** ========================================================================= *)

Section ModeMap.
  Variable L : Z.
  Hypothesis HL : 0 <= L.

  Definition to_lin (d : Z) : Z := d - d / 2 ^ L.
  Definition to_log (x : Z) : Z := x + x / 2 ^ L + x / (2 ^ L * 2 ^ L).

  Theorem to_lin_within_slot : forall d,
    0 <= d < 2 ^ L -> to_lin d = d.
  Proof.
    intros d Hd. unfold to_lin.
    rewrite Z.div_small by lia. ring.
  Qed.

  Theorem mode_roundtrip_exact_within_slot : forall d,
    0 <= d < 2 ^ L -> to_log (to_lin d) = d.
  Proof.
    intros d Hd. rewrite to_lin_within_slot by exact Hd.
    unfold to_log. pose proof (pow2_pos L HL) as Hp.
    rewrite (Z.div_small d (2 ^ L)) by lia.
    rewrite (Z.div_small d (2 ^ L * 2 ^ L)) by nia.
    ring.
  Qed.

  Theorem to_lin_at_index_exact : forall k,
    to_lin (k * 2 ^ L) = k * (2 ^ L - 1).
  Proof.
    intros k. unfold to_lin. pose proof (pow2_pos L HL).
    rewrite Z.div_mul by lia. ring.
  Qed.

  Theorem mode_roundtrip_one_unit_at_index : forall k,
    1 <= k < 2 ^ L ->
    to_log (to_lin (k * 2 ^ L)) = k * 2 ^ L - 1.
  Proof.
    intros k Hk. rewrite to_lin_at_index_exact.
    pose proof (pow2_pos L HL) as Hp.
    unfold to_log.
    set (q := 2 ^ L) in *.
    assert (Hx : k * (q - 1) = (k - 1) * q + (q - k)) by ring.
    assert (Hd1 : (k * (q - 1)) / q = k - 1).
    { rewrite Hx, Z.div_add_l by lia.
      rewrite (Z.div_small (q - k) q) by lia. ring. }
    assert (Hd2 : (k * (q - 1)) / (q * q) = 0).
    { apply Z.div_small. split; [nia | nia]. }
    rewrite Hd1, Hd2. ring.
  Qed.

  Corollary mode_roundtrip_deficit_at_index : forall k,
    1 <= k < 2 ^ L ->
    k * 2 ^ L - to_log (to_lin (k * 2 ^ L)) = 1.
  Proof.
    intros k Hk. rewrite mode_roundtrip_one_unit_at_index by exact Hk. ring.
  Qed.

  Theorem mode_roundtrip_general : forall d,
    0 <= d < 2 ^ L * 2 ^ L ->
    d - to_log (to_lin d) =
      (if (d mod 2 ^ L) <? (d / 2 ^ L) then 1 else 0).
  Proof.
    intros d Hd. pose proof (pow2_pos L HL) as Hp.
    set (q := 2 ^ L) in *.
    set (k := d / q). set (f := d mod q).
    assert (Hqn : q <> 0) by lia.
    assert (Hf : 0 <= f < q) by (unfold f; apply Z.mod_pos_bound; lia).
    assert (Hdk : d = k * q + f) by (unfold k, f; rewrite Z.mul_comm; apply Z.div_mod; lia).
    assert (Hk : 0 <= k < q).
    { split.
      - apply Z.div_pos; lia.
      - apply Z.div_lt_upper_bound; lia. }
    (* to_lin d = d - k, and the fraction decides whether dividing it by q
       borrows an index step. *)
    assert (Hx : to_lin d = k * q + f - k).
    { unfold to_lin. fold q. fold k. lia. }
    unfold to_log. rewrite Hx. change (2 ^ L) with q.
    assert (Hkge : k <= k * q).
    { replace k with (k * 1) at 1 by ring.
      apply Z.mul_le_mono_nonneg_l; lia. }
    assert (Hkle : k * q <= q * q - q).
    { replace (q * q - q) with ((q - 1) * q) by ring.
      apply Z.mul_le_mono_nonneg_r; lia. }
    assert (Hlow : (k * q + f - k) / (q * q) = 0).
    { apply Z.div_small. lia. }
    rewrite Hlow.
    destruct (f <? k) eqn:Ecmp.
    - apply Z.ltb_lt in Ecmp.
      assert (Hdiv : (k * q + f - k) / q = k - 1).
      { replace (k * q + f - k) with ((k - 1) * q + (q + f - k)) by ring.
        rewrite Z.div_add_l by lia.
        rewrite (Z.div_small (q + f - k) q) by lia. ring. }
      rewrite Hdiv. lia.
    - apply Z.ltb_ge in Ecmp.
      assert (Hdiv : (k * q + f - k) / q = k).
      { replace (k * q + f - k) with (k * q + (f - k)) by ring.
        rewrite Z.div_add_l by lia.
        rewrite (Z.div_small (f - k) q) by lia. ring. }
      rewrite Hdiv. lia.
  Qed.

  Corollary mode_roundtrip_bounded : forall d,
    0 <= d < 2 ^ L * 2 ^ L ->
    0 <= d - to_log (to_lin d) <= 1.
  Proof.
    intros d Hd. rewrite mode_roundtrip_general by exact Hd.
    destruct ((d mod 2 ^ L) <? (d / 2 ^ L)); lia.
  Qed.

End ModeMap.

(** ========================================================================= *)
(** 2b. ONE PLUS ONE IN THE LINEAR OVERLAY                                    *)
(** ========================================================================= *)

Section OnePlusOne.
  Variable M L : Z.
  Hypothesis HL : 0 <= L.

  Definition unit_word : Z := M + (2 ^ L - 1).
  Definition lin_val (p : Z) : Z := p - M.
  Definition omul (pa pb : Z) : Z := pa + pb - M.

  Theorem lin_unit_is_one_step : lin_val unit_word = 2 ^ L - 1.
  Proof. unfold lin_val, unit_word. ring. Qed.

  Theorem one_plus_one_is_two :
    lin_val (omul unit_word unit_word) = 2 * (2 ^ L - 1).
  Proof. unfold lin_val, omul, unit_word. ring. Qed.

  Theorem one_plus_one_word :
    omul unit_word unit_word = M + 2 * (2 ^ L - 1).
  Proof. unfold omul, unit_word. ring. Qed.

  Theorem units_add_exactly : forall j k,
    lin_val (omul (M + j * (2 ^ L - 1)) (M + k * (2 ^ L - 1)))
      = (j + k) * (2 ^ L - 1).
  Proof. intros j k. unfold lin_val, omul. ring. Qed.

End OnePlusOne.

(** ========================================================================= *)
(** 3. RELU AND SIGN: THE CLAMP DISPLACEMENT, EXACTLY                         *)
(** ========================================================================= *)

Section Activation.
  Variable M : Z.

  Definition relu (a : Z) : Z := if a <? M then M else a.
  Definition sgn  (a : Z) : Z := if a <? M then M - 1 else M + 1.

  Theorem relu_exact_above : forall a, M <= a -> relu a = a.
  Proof.
    intros a Ha. unfold relu.
    destruct (a <? M) eqn:E; [apply Z.ltb_lt in E; lia | reflexivity].
  Qed.

  Theorem relu_clamp_displacement : forall a, a < M -> relu a - a = M - a.
  Proof.
    intros a Ha. unfold relu.
    destruct (a <? M) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
  Qed.

  Theorem relu_lower_bound : forall a, M <= relu a.
  Proof.
    intros a. unfold relu.
    destruct (a <? M) eqn:E; [lia | apply Z.ltb_ge in E; lia].
  Qed.

  Theorem relu_idempotent : forall a, relu (relu a) = relu a.
  Proof.
    intros a. apply relu_exact_above, relu_lower_bound.
  Qed.

  Theorem relu_monotone : forall a b, a <= b -> relu a <= relu b.
  Proof.
    intros a b Hle. unfold relu.
    destruct (a <? M) eqn:Ea; destruct (b <? M) eqn:Eb;
      try (apply Z.ltb_lt in Ea); try (apply Z.ltb_ge in Ea);
      try (apply Z.ltb_lt in Eb); try (apply Z.ltb_ge in Eb); lia.
  Qed.

  Theorem sign_two_valued : forall a, sgn a = M - 1 \/ sgn a = M + 1.
  Proof.
    intros a. unfold sgn. destruct (a <? M); [left | right]; reflexivity.
  Qed.

  Theorem sign_step_is_one : forall a, Z.abs (sgn a - M) = 1.
  Proof.
    intros a. unfold sgn. destruct (a <? M).
    - replace (M - 1 - M) with (-1) by ring. reflexivity.
    - replace (M + 1 - M) with 1 by ring. reflexivity.
  Qed.

End Activation.

(** ========================================================================= *)
(** 4. THE FINITE BAND: A TOTAL IDX CLASSIFICATION                            *)
(** ========================================================================= *)

Section Band.
  Variable idx_bits lin_bits : Z.
  Hypothesis Hidx : 1 <= idx_bits.
  Hypothesis Hlin : 0 <= lin_bits.

  Definition span : Z := 2 ^ idx_bits.
  Definition rdx  : Z := 2 ^ lin_bits.

  Definition is_finite_idx (i : Z) : bool := (0 <? i) && (i <? span - 1).

  Theorem zero_group_not_finite : is_finite_idx 0 = false.
  Proof. unfold is_finite_idx. reflexivity. Qed.

  Theorem top_group_not_finite : is_finite_idx (span - 1) = false.
  Proof.
    unfold is_finite_idx.
    rewrite Z.ltb_irrefl, Bool.andb_false_r. reflexivity.
  Qed.

  Theorem band_total : forall i,
    0 <= i < span ->
    i = 0 \/ i = span - 1 \/ is_finite_idx i = true.
  Proof.
    intros i Hi. unfold is_finite_idx.
    destruct (Z.eq_dec i 0) as [|Hne0]; [left; assumption | right].
    destruct (Z.eq_dec i (span - 1)) as [|Hnet]; [left; assumption | right].
    apply Bool.andb_true_iff. split; [apply Z.ltb_lt | apply Z.ltb_lt]; lia.
  Qed.

  Theorem finite_idx_interval : forall i,
    is_finite_idx i = true <-> 1 <= i <= span - 2.
  Proof.
    intros i. unfold is_finite_idx. split.
    - intros H. apply Bool.andb_true_iff in H as [H0 Ht].
      apply Z.ltb_lt in H0. apply Z.ltb_lt in Ht. lia.
    - intros H. apply Bool.andb_true_iff.
      split; apply Z.ltb_lt; lia.
  Qed.

  Theorem finite_word_range : forall i l,
    is_finite_idx i = true -> 0 <= l < rdx ->
    rdx <= i * rdx + l < (span - 1) * rdx.
  Proof.
    intros i l Hf Hl. unfold is_finite_idx in Hf.
    apply Bool.andb_true_iff in Hf as [H0 Ht].
    apply Z.ltb_lt in H0. apply Z.ltb_lt in Ht.
    assert (Hr : 0 < rdx) by (unfold rdx; apply pow2_pos; lia).
    split; nia.
  Qed.

End Band.

(** ========================================================================= *)
(** 5. AT THE LAYOUTS: THE MAPS ABOUT P04's MIRRORS                           *)
(** ========================================================================= *)

(** The band is P00_NumberLine.v's idx:lin split: span and rdx are its
    idx_span and radix. *)
Theorem band_is_the_lines_split : forall idx_bits lin_bits,
  span idx_bits = idx_span idx_bits /\ rdx lin_bits = radix lin_bits.
Proof. intros. split; reflexivity. Qed.

(** 1.0 (P00A_WordStructure.v W.idx_one) sits in the finite band at every
    split with at least 3 idx bits. *)
Theorem one_is_in_the_finite_band : forall I,
  (3 <= I)%Z -> is_finite_idx I (W.idx_one I) = true.
Proof.
  intros I HI. apply finite_idx_interval.
  pose proof (W.half_split I ltac:(lia)) as Hh.
  assert (Hq : (2 <= W.quarter I)%Z).
  { unfold W.quarter. replace 2%Z with (2 ^ 1)%Z at 1 by reflexivity.
    apply Z.pow_le_mono_r; lia. }
  assert (Hs : span I = (2 * W.half I)%Z).
  { unfold span, W.half. replace I with ((I - 1) + 1)%Z at 1 by lia.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring. }
  unfold W.idx_one. rewrite Hs, Hh. lia.
Qed.

(** Guarded widen/narrow from SBP32 to SBP48 about the two layouts' mirrors,
    with the 13 guard bits that separate their lin fields. *)
Definition g32_48 : Z := (p_lin_bits sbp48 - p_lin_bits sbp32)%Z.

Theorem widen_32_48_maps_one :
  widen (p_mirror sbp32) (p_mirror sbp48) g32_48 (p_mirror sbp32) = p_mirror sbp48.
Proof. apply widen_maps_mirror. Qed.

Theorem narrow_widen_32_48_exact : forall w,
  narrow (p_mirror sbp32) (p_mirror sbp48) g32_48
    (widen (p_mirror sbp32) (p_mirror sbp48) g32_48 w) = w.
Proof. apply narrow_widen_exact. unfold g32_48. rewrite headroom_48_over_32. lia. Qed.

Theorem narrow_32_48_absorbs_sub_ulp : forall w eps,
  (0 <= eps < 2 ^ 13)%Z ->
  narrow (p_mirror sbp32) (p_mirror sbp48) g32_48
    (widen (p_mirror sbp32) (p_mirror sbp48) g32_48 w + eps) = w.
Proof.
  intros w eps He. apply narrow_absorbs_sub_ulp; unfold g32_48; rewrite headroom_48_over_32; lia.
Qed.

(** The mode map at the SBP48 lin field. *)
Theorem mode_roundtrip_at_sbp48 : forall d,
  (0 <= d < 2 ^ p_lin_bits sbp48 * 2 ^ p_lin_bits sbp48)%Z ->
  (0 <= d - to_log (p_lin_bits sbp48) (to_lin (p_lin_bits sbp48) d) <= 1)%Z.
Proof.
  intros d Hd. apply mode_roundtrip_bounded; [vm_compute; discriminate | exact Hd].
Qed.

(** relu and sign about the SBP32 mirror, read through P00A's values: relu
    never returns a value below 1.0, and sign returns the two codes one lin
    step either side of 1.0. *)
Open Scope R_scope.

Theorem relu_value_at_least_one : forall a,
  1 <= W.val 9 23 (relu (p_mirror sbp32) a).
Proof.
  intros a.
  assert (Hm : p_mirror sbp32 = W.one 9 23) by (vm_compute; reflexivity).
  rewrite Hm.
  pose proof (relu_lower_bound (W.one 9 23) a) as Hr.
  rewrite <- (W.val_one 9 23).
  destruct (Z.eq_dec (relu (W.one 9 23) a) (W.one 9 23)) as [He | Hne].
  - rewrite He. right. reflexivity.
  - left. apply W.val_strict_mono; lia.
Qed.

Theorem sign_values : forall a,
  W.val 9 23 (sgn (p_mirror sbp32) a) = exp (- / IZR (2 ^ 23)) \/
  W.val 9 23 (sgn (p_mirror sbp32) a) = exp (/ IZR (2 ^ 23)).
Proof.
  intros a.
  assert (Hm : p_mirror sbp32 = W.one 9 23) by (vm_compute; reflexivity).
  assert (Hr : W.rdx 23 = (2 ^ 23)%Z) by reflexivity.
  assert (HR : 0 < IZR (2 ^ 23)) by (apply IZR_lt; reflexivity).
  destruct (sign_two_valued (p_mirror sbp32) a) as [H | H]; rewrite H, Hm;
    unfold W.val; rewrite Hr; [left | right]; f_equal.
  - replace (W.one 9 23 - 1 - W.one 9 23)%Z with (-1)%Z by ring.
    field. lra.
  - replace (W.one 9 23 + 1 - W.one 9 23)%Z with 1%Z by ring.
    field. lra.
Qed.


(** ========================================================================= *)
(** 6. SIGN-MIRROR MODE-MAP CONVERSION (BRIDGING P00E AND P88)                *)
(** ========================================================================= *)

Section SignMirrorModeMap.
  Local Open Scope Z_scope.
  Variables I L : Z.

  Definition log_to_sign_pos (w : Z) : Z :=
    line_remap (mp_pos I L) (to_lin L) w.

  Definition sign_to_log_pos (w : Z) : Z :=
    line_remap (mp_pos I L) (to_log L) w.

  Lemma log_to_sign_sdisp : forall w : Z,
    sdisp (mp_pos I L) (log_to_sign_pos w) = to_lin L (sdisp (mp_pos I L) w).
  Proof.
    intros w. unfold sdisp, log_to_sign_pos, line_remap. ring.
  Qed.

  Lemma sign_to_log_sdisp : forall w : Z,
    sdisp (mp_pos I L) (sign_to_log_pos w) = to_log L (sdisp (mp_pos I L) w).
  Proof.
    intros w. unfold sdisp, sign_to_log_pos, line_remap. ring.
  Qed.

  Theorem mode_map_sign_mirror_within_slot : forall w : Z,
    (0 <= L)%Z ->
    (0 <= sdisp (mp_pos I L) w < 2 ^ L)%Z ->
    sign_to_log_pos (log_to_sign_pos w) = w.
  Proof.
    intros w HL Hd.
    unfold sign_to_log_pos, log_to_sign_pos, line_remap, sdisp in *.
    replace (mp_pos I L + to_lin L (w - mp_pos I L) - mp_pos I L)%Z
      with (to_lin L (w - mp_pos I L)) by ring.
    rewrite (mode_roundtrip_exact_within_slot L HL (w - mp_pos I L) Hd).
    ring.
  Qed.

  Theorem mode_map_sign_mirror_roundtrip_bounded : forall w : Z,
    (0 <= L)%Z ->
    (0 <= sdisp (mp_pos I L) w < 2 ^ L * 2 ^ L)%Z ->
    (0 <= w - sign_to_log_pos (log_to_sign_pos w) <= 1)%Z.
  Proof.
    intros w HL Hd.
    unfold sign_to_log_pos, log_to_sign_pos, line_remap, sdisp in *.
    replace (mp_pos I L + to_lin L (w - mp_pos I L) - mp_pos I L)%Z
      with (to_lin L (w - mp_pos I L)) by ring.
    replace (w - (mp_pos I L + to_log L (to_lin L (w - mp_pos I L))))%Z
      with ((w - mp_pos I L) - to_log L (to_lin L (w - mp_pos I L)))%Z by ring.
    apply (mode_roundtrip_bounded L HL (w - mp_pos I L) Hd).
  Qed.

  Theorem mode_map_sign_mirror_index_add : forall j k : Z,
    (0 <= L)%Z ->
    (1 <= j + k < 2 ^ L)%Z ->
    let wa := (mp_pos I L + j * 2 ^ L)%Z in
    let wb := (mp_pos I L + k * 2 ^ L)%Z in
    let w_lin := sadd (mp_pos I L) (log_to_sign_pos wa) (log_to_sign_pos wb) in
    sdisp (mp_pos I L) w_lin = ((j + k) * (2 ^ L - 1))%Z /\
    sign_to_log_pos w_lin = (mp_pos I L + (j + k) * 2 ^ L - 1)%Z.
  Proof.
    intros j k HL Hjk wa wb w_lin.
    unfold w_lin, wa, wb, sadd, line_add, P00_NumberLine.omul_raw, sdisp, log_to_sign_pos, sign_to_log_pos, line_remap.
    replace (mp_pos I L + j * 2 ^ L - mp_pos I L)%Z with (j * 2 ^ L)%Z by ring.
    replace (mp_pos I L + k * 2 ^ L - mp_pos I L)%Z with (k * 2 ^ L)%Z by ring.
    rewrite (to_lin_at_index_exact L HL j).
    rewrite (to_lin_at_index_exact L HL k).
    replace (mp_pos I L + j * (2 ^ L - 1) + (mp_pos I L + k * (2 ^ L - 1)) - mp_pos I L - mp_pos I L)%Z
      with ((j + k) * (2 ^ L - 1))%Z by ring.
    split; [reflexivity |].
    rewrite <- (to_lin_at_index_exact L HL (j + k)).
    rewrite (mode_roundtrip_one_unit_at_index L HL (j + k) Hjk).
    ring.
  Qed.

End SignMirrorModeMap.
