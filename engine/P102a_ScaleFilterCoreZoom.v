(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P102a_ScaleFilterCoreZoom.v — Mirror-Relative Word Promotion and
    Algebraic Single-Ladder CSD Rebase Bounds.

    Part 2 of [P102a_ScaleFilterCore]:
      - [zoom_cases] tactic for comparison case-splitting.
      - Promotion map on whole words ([side_rebase], [zoom_try], [zoom_scan],
        [zoom_promote], [zoom_at]), sentinel preservation, finite-band
        inclusion, and identity mode.
      - Algebraic bounds, sign preservation, and single-ladder widening/overflow
        lemmas via P07 [ladder_truncation_bound] and [csd_rebase_odd].

    Verified with Coq / Rocq Prover 9.1.1. Zero Admitted, zero custom Axiom,
    zero Parameter, zero Conjecture, zero vm_compute. *)

From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From SBP Require Import P00A_WordStructure P04_Layout P06_ScaleNumerators
                        P07_CsdLadder P07A_CsdLadderBound P08_CsdLadderTable
                        P88_UnaryWordBounds.
From SBP Require Import P102a_ScaleFilterCoreScales.

Open Scope Z_scope.

(** Case split on every comparison in the goal (used by the zoom proofs, also outside this file). *)
Ltac zoom_cases :=
  repeat match goal with
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         end.

Section DynamicRebaseScaleZoom.

  (** ========================================================================= *)
  (** 1. THE PROMOTION MAP: eval_sbp_dynamic_rebase_filter out_word & width tag *)
  (** ========================================================================= *)

  (** The rebase centre is the sign mirror W.msb. Sentinels pass at the input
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

  (** ========================================================================= *)
  (** 2. ALGEBRAIC SINGLE-LADDER BOUNDS & WIDENING                              *)
  (** ========================================================================= *)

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
              | (rewrite <- Z.ltb_lt; reflexivity)] in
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
    replace (W.msb (p_idx_bits sbp16) (p_lin_bits sbp16)) with 32768 by reflexivity.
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
    replace (W.msb (p_idx_bits sbp16) (p_lin_bits sbp16)) with 32768 by reflexivity.
    rewrite Hmp, HgE, Hw.
    rewrite side_rebase_single_widen_eq by exact Hg.
    destruct (w <? 32768); zoom_cases; first [reflexivity | (exfalso; lia)].
  Qed.

End DynamicRebaseScaleZoom.
