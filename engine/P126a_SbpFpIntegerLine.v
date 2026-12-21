(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126a_SbpFpIntegerLine.v — SBP XOR+CLZ Word Matching, Signed Integer
 *   Line Translation, and Balanced Odd-Prime Field Encoding.
 *
 *  Uses [P96d_CFChainSelect.clz_aux] and [P85s_HeterodyneSum.xor_prefix_gap]
 *  directly for word matching (no ad-hoc matching helpers).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Lia.
From SBP Require Import P00_NumberLine P00C_Integers
                        N01_SignMirrorLine N04_GrayLine N07_ComplexLine
                        N13_SignedCFLine N13a_KuttakaSolverLine
                        N19_ResidueModLine
                        P85s_HeterodyneSum P96d_CFChainSelect.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1A. SBP XOR + CLZ MATCHING BRIDGE (P85s_HeterodyneSum, P96d_CFChainSelect)*)
(** ========================================================================= *)

Lemma clz_aux_0 : forall W : nat,
  clz_aux W 0 = Z.of_nat W.
Proof.
  induction W as [| W' IH]; [reflexivity |].
  change (clz_aux (S W') 0)
    with (if Z.testbit 0 (Z.of_nat W') then 0 else 1 + clz_aux W' 0).
  rewrite Z.testbit_0_l, IH, Nat2Z.inj_succ. lia.
Qed.

Theorem sbp_xor_clz_match_iff : forall (W : nat) a b,
  0 <= a < 2 ^ Z.of_nat W ->
  0 <= b < 2 ^ Z.of_nat W ->
  (clz_aux W (Z.lxor a b) = Z.of_nat W <-> a = b).
Proof.
  intros W a b Ha Hb.
  split.
  - intro Hclz.
    destruct (Z.eq_dec (Z.lxor a b) 0) as [Hz | Hnz].
    + apply (proj1 (Z.lxor_eq_0_iff a b)). exact Hz.
    + exfalso.
      assert (Hxrng : 0 <= Z.lxor a b < 2 ^ Z.of_nat W)
        by (apply lxor_lt_pow2; lia).
      assert (Hpos : 0 < Z.lxor a b) by lia.
      rewrite (clz_aux_spec W (Z.lxor a b) (conj Hpos (proj2 Hxrng))) in Hclz.
      pose proof (Z.log2_nonneg (Z.lxor a b)). lia.
  - intro Heq. subst b. rewrite Z.lxor_nilpotent. apply clz_aux_0.
Qed.

Theorem sbp_xor_clz_match_bool : forall (W : nat) a b,
  0 <= a < 2 ^ Z.of_nat W ->
  0 <= b < 2 ^ Z.of_nat W ->
  (clz_aux W (Z.lxor a b) =? Z.of_nat W) = (a =? b).
Proof.
  intros W a b Ha Hb.
  destruct (Z.eqb_spec (clz_aux W (Z.lxor a b)) (Z.of_nat W)) as [Hc | Hc];
  destruct (Z.eqb_spec a b) as [He | He]; try reflexivity.
  - exfalso. apply He. apply (proj1 (sbp_xor_clz_match_iff W a b Ha Hb) Hc).
  - exfalso. apply Hc. apply (proj2 (sbp_xor_clz_match_iff W a b Ha Hb) He).
Qed.

Theorem sbp_xor_clz_neg_antimatch : forall (W : nat) c,
  (3 <= W)%nat ->
  let half := 2 ^ (Z.of_nat W - 1) in
  (is_finite_neg half c \/ is_finite_pos half c) ->
  Z.lxor c (sbp_neg half c) = Z.ones (Z.of_nat W) /\
  clz_aux W (Z.lxor c (sbp_neg half c)) = 0.
Proof.
  intros W c HW half Hfin.
  assert (Hfull : full half = 2 ^ Z.of_nat W).
  { unfold full, half.
    replace (Z.of_nat W) with (Z.succ (Z.of_nat W - 1)) at 2 by lia.
    rewrite Z.pow_succ_r by lia. ring. }
  assert (Hrng : 0 <= c < full half)
    by (destruct Hfin as [Hn | Hp]; unfold is_finite_neg, is_finite_pos, full in *; lia).
  assert (Hc0 : c <> c_zero)
    by (destruct Hfin as [Hn | Hp]; unfold is_finite_neg, is_finite_pos, c_zero, full in *; lia).
  assert (Hcn : c <> c_nan half)
    by (destruct Hfin as [Hn | Hp]; unfold is_finite_neg, is_finite_pos, c_nan, full in *; lia).
  assert (Hxor : Z.lxor c (sbp_neg half c) = Z.ones (Z.of_nat W)).
  { rewrite (sbp_neg_is_guarded_not (Z.of_nat W) half c ltac:(lia) eq_refl Hrng Hc0 Hcn).
    unfold sbp_not.
    rewrite (Z.lxor_comm (Z.ones (Z.of_nat W)) c), <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
    reflexivity. }
  split; [exact Hxor |].
  rewrite Hxor.
  destruct W as [| W']; [lia |].
  change (clz_aux (S W') (Z.ones (Z.of_nat (S W'))))
    with (if Z.testbit (Z.ones (Z.of_nat (S W'))) (Z.of_nat W')
          then 0 else 1 + clz_aux W' (Z.ones (Z.of_nat (S W')))).
  rewrite Z.ones_spec_low by lia. reflexivity.
Qed.

Theorem sbp_xor_clz_prefix_gap : forall (W : nat) a b k,
  0 <= a < 2 ^ Z.of_nat W ->
  0 <= b < 2 ^ Z.of_nat W ->
  0 <= k <= Z.of_nat W ->
  Z.of_nat W - k <= clz_aux W (Z.lxor a b) ->
  Z.abs (a - b) < 2 ^ k.
Proof.
  intros W a b k Ha Hb Hk Hclz.
  apply (xor_prefix_gap a b k (proj1 Ha) (proj1 Hb) (proj1 Hk)).
  destruct (Z.eq_dec (Z.lxor a b) 0) as [Hz | Hnz].
  - rewrite Hz. apply Z.shiftr_0_l.
  - assert (Hxrng : 0 <= Z.lxor a b < 2 ^ Z.of_nat W)
      by (apply lxor_lt_pow2; lia).
    assert (Hpos : 0 < Z.lxor a b) by lia.
    rewrite (clz_aux_spec W (Z.lxor a b) (conj Hpos (proj2 Hxrng))) in Hclz.
    assert (Hlt : Z.lxor a b < 2 ^ k).
    { apply Z.log2_lt_pow2; [exact Hpos | lia]. }
    rewrite Z.shiftr_div_pow2 by lia.
    apply Z.div_small; lia.
Qed.

(** ========================================================================= *)
(** 1B. SBP SIGNED INTEGER LINE TRANSLATION                                   *)
(** ========================================================================= *)

Lemma sbp_half_ge4 : forall W : nat,
  (3 <= W)%nat -> 4 <= 2 ^ (Z.of_nat W - 1).
Proof.
  intros W HW. change 4 with (2 ^ 2). apply Z.pow_le_mono_r; lia.
Qed.

Lemma sbp_full_pow2 : forall W : nat,
  (3 <= W)%nat -> full (2 ^ (Z.of_nat W - 1)) = 2 ^ Z.of_nat W.
Proof.
  intros W HW. unfold full.
  replace (Z.of_nat W) with (Z.succ (Z.of_nat W - 1)) at 2 by lia.
  rewrite Z.pow_succ_r by lia. ring.
Qed.

(** Direct translation between signed integers [|k| <= half - 2] and SBP
    integer-line codes: [0] sits at sentinel [c_zero] (matched via SBP XOR +
    [P96d_CFChainSelect.clz_aux]), and every nonzero integer uses
    [P00C_Integers.of_signed_int] / [signed_int]. *)
Definition sbp_z_to_code (W : nat) (k : Z) : Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  if k =? 0 then c_zero else of_signed_int h k.

Definition sbp_code_to_z (W : nat) (c : Z) : Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  if clz_aux W (Z.lxor c c_zero) =? Z.of_nat W then 0 else signed_int h c.

Definition sbp_z_code_valid (W : nat) (c : Z) : Prop :=
  let h := 2 ^ (Z.of_nat W - 1) in
  c = c_zero \/ is_finite_neg h c \/ is_finite_pos h c.

Lemma sbp_sent_range : forall W : nat,
  (3 <= W)%nat ->
  let h := 2 ^ (Z.of_nat W - 1) in
  0 <= c_zero < 2 ^ Z.of_nat W /\
  0 <= c_pos_inf h < 2 ^ Z.of_nat W /\
  0 <= c_nan h < 2 ^ Z.of_nat W.
Proof.
  intros W HW h.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_full_pow2 W HW) as Hf. fold h in Hf.
  unfold c_zero, c_pos_inf, c_nan, full in *; lia.
Qed.

Lemma sbp_z_code_range : forall W c,
  (3 <= W)%nat -> sbp_z_code_valid W c ->
  0 <= c < 2 ^ Z.of_nat W.
Proof.
  intros W c HW Hv.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_full_pow2 W HW) as Hf.
  destruct Hv as [-> | [Hn | Hp]];
    unfold is_finite_neg, is_finite_pos, c_zero, full in *; lia.
Qed.

Theorem sbp_z_roundtrip : forall (W : nat) k,
  (3 <= W)%nat -> Z.abs k <= 2 ^ (Z.of_nat W - 1) - 2 ->
  sbp_z_code_valid W (sbp_z_to_code W k) /\
  sbp_code_to_z W (sbp_z_to_code W k) = k.
Proof.
  intros W k HW Hk.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_sent_range W HW) as [Hz_rng _]. fold h in Hz_rng.
  unfold sbp_z_to_code, sbp_code_to_z, sbp_z_code_valid. fold h.
  destruct (Z.eqb_spec k 0) as [-> | Hnz].
  - rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz_rng Hz_rng), Z.eqb_refl.
    split; [left; reflexivity | reflexivity].
  - destruct (Z.lt_ge_cases k 0) as [Hneg | Hpos].
    + destruct (signed_int_roundtrip_neg h k ltac:(lia)) as [Hfin Hrt].
      assert (Hc_rng : 0 <= of_signed_int h k < 2 ^ Z.of_nat W)
        by (pose proof (sbp_full_pow2 W HW) as Hf; unfold is_finite_neg, full in *; lia).
      assert (Hc_nz : of_signed_int h k <> c_zero)
        by (unfold is_finite_neg, c_zero in *; lia).
      rewrite (sbp_xor_clz_match_bool W _ c_zero Hc_rng Hz_rng),
              (proj2 (Z.eqb_neq _ _) Hc_nz).
      split; [right; left; exact Hfin | exact Hrt].
    + destruct (signed_int_roundtrip_pos h k ltac:(lia)) as [Hfin Hrt].
      assert (Hc_rng : 0 <= of_signed_int h k < 2 ^ Z.of_nat W)
        by (pose proof (sbp_full_pow2 W HW) as Hf; unfold is_finite_pos, full in *; lia).
      assert (Hc_nz : of_signed_int h k <> c_zero)
        by (unfold is_finite_pos, c_zero in *; lia).
      rewrite (sbp_xor_clz_match_bool W _ c_zero Hc_rng Hz_rng),
              (proj2 (Z.eqb_neq _ _) Hc_nz).
      split; [right; right; exact Hfin | exact Hrt].
Qed.

Theorem sbp_z_code_roundtrip : forall (W : nat) c,
  (3 <= W)%nat -> sbp_z_code_valid W c ->
  sbp_z_to_code W (sbp_code_to_z W c) = c /\
  Z.abs (sbp_code_to_z W c) <= 2 ^ (Z.of_nat W - 1) - 2.
Proof.
  intros W c HW Hv.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_sent_range W HW) as [Hz_rng _]. fold h in Hz_rng.
  pose proof (sbp_z_code_range W c HW Hv) as Hc_rng.
  unfold sbp_z_to_code, sbp_code_to_z. fold h.
  rewrite (sbp_xor_clz_match_bool W c c_zero Hc_rng Hz_rng).
  destruct Hv as [-> | [Hneg | Hpos]].
  - rewrite !Z.eqb_refl. split; [reflexivity | lia].
  - assert (Hc_nz : c <> c_zero) by (unfold is_finite_neg, c_zero in *; lia).
    rewrite (proj2 (Z.eqb_neq _ _) Hc_nz).
    pose proof (proj1 (finite_neg_signed_range h c) Hneg) as Hrng.
    assert (Hs_nz : signed_int h c <> 0) by lia.
    rewrite (proj2 (Z.eqb_neq _ _) Hs_nz).
    split; [unfold of_signed_int, signed_int, is_finite_neg in *; destruct (Z.ltb_spec c h);
            destruct (Z.ltb_spec (c - h) 0); lia | lia].
  - assert (Hc_nz : c <> c_zero) by (unfold is_finite_pos, c_zero in *; lia).
    rewrite (proj2 (Z.eqb_neq _ _) Hc_nz).
    pose proof (proj1 (finite_pos_signed_range h c) Hpos) as Hrng.
    assert (Hs_nz : signed_int h c <> 0) by lia.
    rewrite (proj2 (Z.eqb_neq _ _) Hs_nz).
    split; [unfold of_signed_int, signed_int, is_finite_pos, full in *; destruct (Z.ltb_spec c h);
            destruct (Z.ltb_spec (c - h + 1) 0); lia | lia].
Qed.

Theorem sbp_z_valid_no_inf_nan : forall (W : nat) c,
  (3 <= W)%nat -> sbp_z_code_valid W c ->
  let h := 2 ^ (Z.of_nat W - 1) in
  c <> c_neg_inf /\ c <> c_pos_inf h /\ c <> c_nan h.
Proof.
  intros W c HW [-> | [Hneg | Hpos]] h;
    pose proof (sbp_half_ge4 W HW);
    unfold is_finite_neg, is_finite_pos, c_zero, c_neg_inf, c_pos_inf, c_nan, full in *;
    lia.
Qed.

Theorem sbp_z_neg_exact : forall (W : nat) k,
  (3 <= W)%nat -> Z.abs k <= 2 ^ (Z.of_nat W - 1) - 2 ->
  sbp_neg (2 ^ (Z.of_nat W - 1)) (sbp_z_to_code W k) = sbp_z_to_code W (- k).
Proof.
  intros W k HW Hk.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_sent_range W HW) as [Hz_rng _]. fold h in Hz_rng.
  destruct (sbp_z_roundtrip W k HW Hk) as [Hv1 Hrt1].
  destruct (sbp_z_roundtrip W (- k) HW ltac:(lia)) as [Hv2 Hrt2].
  unfold sbp_z_to_code. fold h.
  destruct (Z.eqb_spec k 0) as [-> | Hnz].
  - cbn [Z.opp]. rewrite Z.eqb_refl. apply neg_zero_noop.
  - assert (Hnnz : - k <> 0) by lia.
    rewrite (proj2 (Z.eqb_neq _ _) Hnnz).
    unfold sbp_z_to_code in Hv1. fold h in Hv1. rewrite (proj2 (Z.eqb_neq _ _) Hnz) in Hv1.
    destruct Hv1 as [Hc0 | Hfin].
    + exfalso.
      destruct (Z.lt_ge_cases k 0);
        unfold of_signed_int, c_zero in Hc0;
        destruct (Z.ltb_spec k 0); lia.
    + assert (Hfin_neg : is_finite_neg h (sbp_neg h (of_signed_int h k)) \/
                         is_finite_pos h (sbp_neg h (of_signed_int h k))).
      { destruct Hfin as [Hn | Hp].
        - right. apply neg_maps_neg_to_pos; assumption.
        - left. apply neg_maps_pos_to_neg; assumption. }
      assert (Hc_rng : 0 <= of_signed_int h k < 2 ^ Z.of_nat W)
        by (pose proof (sbp_full_pow2 W HW) as Hf; fold h in Hf;
            destruct Hfin as [Hn | Hp]; unfold is_finite_neg, is_finite_pos, full in *; lia).
      assert (Hval : signed_int h (sbp_neg h (of_signed_int h k)) = - k).
      { rewrite signed_int_neg by assumption.
        unfold sbp_z_to_code, sbp_code_to_z in Hrt1. fold h in Hrt1.
        rewrite (proj2 (Z.eqb_neq _ _) Hnz) in Hrt1.
        rewrite (sbp_xor_clz_match_bool W _ c_zero Hc_rng Hz_rng) in Hrt1.
        destruct Hfin as [Hn | Hp].
        - assert (Hc_nz : of_signed_int h k <> c_zero) by (unfold is_finite_neg, c_zero in *; lia).
          rewrite (proj2 (Z.eqb_neq _ _) Hc_nz) in Hrt1. rewrite Hrt1. reflexivity.
        - assert (Hc_nz : of_signed_int h k <> c_zero) by (unfold is_finite_pos, c_zero in *; lia).
          rewrite (proj2 (Z.eqb_neq _ _) Hc_nz) in Hrt1. rewrite Hrt1. reflexivity. }
      assert (Hrt_back := proj1 (sbp_z_code_roundtrip W (sbp_neg h (of_signed_int h k))
                                 HW (or_intror Hfin_neg))).
      assert (Hs_rng : 0 <= sbp_neg h (of_signed_int h k) < 2 ^ Z.of_nat W)
        by (apply sbp_z_code_range; [exact HW | right; exact Hfin_neg]).
      unfold sbp_z_to_code, sbp_code_to_z in Hrt_back. fold h in Hrt_back.
      rewrite (sbp_xor_clz_match_bool W _ c_zero Hs_rng Hz_rng) in Hrt_back.
      assert (Hs_nz : sbp_neg h (of_signed_int h k) <> c_zero)
        by (destruct Hfin_neg as [Hn | Hp]; unfold is_finite_neg, is_finite_pos, c_zero in *; lia).
      rewrite (proj2 (Z.eqb_neq _ _) Hs_nz) in Hrt_back.
      rewrite Hval in Hrt_back.
      rewrite (proj2 (Z.eqb_neq _ _) Hnnz) in Hrt_back.
      symmetry; exact Hrt_back.
Qed.

(** On every nonzero integer fitting on the W-bit SBP integer line,
    negation is carry-free bitwise NOT ([not_sign (Z.of_nat W)]) and a single
    1-bit MSB flip in Gray code ([N04_GrayLine.gray_not_sign_is_msb_flip]). *)
Theorem sbp_z_not_sign_and_gray_1bit : forall (W : nat) k,
  (3 <= W)%nat ->
  k <> 0 -> Z.abs k <= 2 ^ (Z.of_nat W - 1) - 2 ->
  not_sign (Z.of_nat W) (sbp_z_to_code W k) = sbp_z_to_code W (- k) /\
  gray_encode (sbp_z_to_code W (- k)) = not_msb (Z.of_nat W) (gray_encode (sbp_z_to_code W k)).
Proof.
  intros W k HW Hnz Hk.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_full_pow2 W HW) as Hfull. fold h in Hfull.
  destruct (sbp_z_roundtrip W k HW Hk) as [Hv _].
  pose proof (sbp_z_valid_no_inf_nan W (sbp_z_to_code W k) HW Hv) as [_ [_ Hna]].
  fold h in Hna.
  assert (Hc_nz : sbp_z_to_code W k <> c_zero).
  { unfold sbp_z_to_code. fold h. rewrite (proj2 (Z.eqb_neq _ _) Hnz).
    destruct (Z.lt_ge_cases k 0); unfold of_signed_int, c_zero;
      destruct (Z.ltb_spec k 0); lia. }
  assert (Hrng : 0 <= sbp_z_to_code W k < full h).
  { rewrite Hfull. apply sbp_z_code_range; assumption. }
  assert (Hnot : not_sign (Z.of_nat W) (sbp_z_to_code W k) = sbp_z_to_code W (- k)).
  { unfold not_sign.
    rewrite <- (sbp_neg_is_guarded_not (Z.of_nat W) h (sbp_z_to_code W k) ltac:(lia) eq_refl Hrng Hc_nz Hna).
    apply sbp_z_neg_exact; assumption. }
  split; [exact Hnot |].
  rewrite <- Hnot.
  apply gray_not_sign_is_msb_flip; lia.
Qed.

(** Balanced least-absolute-remainder lemmas for odd prime fields [F_p]
    via [N13_SignedCFLine.srem_z]. *)
Lemma srem_z_odd_strict : forall p a,
  Z.prime p -> 2 < p ->
  2 * Z.abs (srem_z a p) < p.
Proof.
  intros p a Hp Hp2.
  pose proof (srem_z_abs_half a p ltac:(lia)) as Hle.
  assert (Hodd : Z.odd p = true).
  { destruct (Z.odd p) eqn:Hodd; [reflexivity |].
    exfalso.
    assert (Hev : Z.even p = true) by (rewrite <- Z.negb_odd, Hodd; reflexivity).
    apply Z.even_spec in Hev as [q Hq].
    destruct Hp as [_ Hrel].
    apply (Hrel 2 ltac:(lia)). exists q. lia. }
  apply Z.odd_spec in Hodd as [m Hm].
  assert (Hne : 2 * Z.abs (srem_z a p) <> p) by lia.
  lia.
Qed.

Lemma srem_z_res_eq : forall p a,
  0 < p -> res_eq p (srem_z a p) a.
Proof.
  intros p a Hp.
  apply res_eq_iff_divide; [exact Hp |].
  exists (- sdiv_z a p). unfold srem_z. ring.
Qed.

Lemma srem_z_small : forall p a,
  0 < p -> 2 * Z.abs a < p ->
  srem_z a p = a.
Proof.
  intros p a Hp Ha.
  pose proof (sdiv_srem_z_eq a p) as Heq.
  pose proof (srem_z_abs_half a p ltac:(lia)) as Hle.
  assert (Hq : sdiv_z a p * p = a - srem_z a p) by lia.
  assert (Hbd : Z.abs (sdiv_z a p * p) < p) by lia.
  rewrite Z.abs_mul, (Z.abs_eq p ltac:(lia)) in Hbd.
  assert (Hq0 : sdiv_z a p = 0) by (clear - Hp Hbd; nia).
  lia.
Qed.

Lemma srem_z_unique_odd : forall p a b,
  Z.prime p -> 2 < p ->
  res_eq p a b ->
  2 * Z.abs a < p -> 2 * Z.abs b < p ->
  a = b.
Proof.
  intros p a b Hp Hp2 Hab Ha Hb.
  apply res_eq_iff_divide in Hab; [| lia].
  destruct Hab as [k Hk].
  assert (Hk0 : k = 0) by (clear - Hp2 Ha Hb Hk; nia).
  lia.
Qed.

Lemma srem_z_eq_of_res_eq : forall p a b,
  Z.prime p -> 2 < p ->
  res_eq p a b ->
  srem_z a p = srem_z b p.
Proof.
  intros p a b Hp Hp2 Hab.
  apply (srem_z_unique_odd p _ _ Hp Hp2).
  - eapply res_eq_trans; [apply srem_z_res_eq; lia |].
    eapply res_eq_trans; [exact Hab |].
    apply res_eq_sym, srem_z_res_eq; lia.
  - apply srem_z_odd_strict; assumption.
  - apply srem_z_odd_strict; assumption.
Qed.

Lemma srem_z_opp_odd : forall p a,
  Z.prime p -> 2 < p ->
  srem_z (- a) p = - srem_z a p.
Proof.
  intros p a Hp Hp2.
  apply (srem_z_unique_odd p _ _ Hp Hp2).
  - eapply res_eq_trans; [apply srem_z_res_eq; lia |].
    apply res_eq_iff_divide; [lia |].
    pose proof (srem_z_res_eq p a ltac:(lia)) as Hr.
    apply res_eq_iff_divide in Hr; [| lia].
    destruct Hr as [k Hk]. exists k. lia.
  - apply srem_z_odd_strict; assumption.
  - pose proof (srem_z_odd_strict p a Hp Hp2). lia.
Qed.

(** SBP field-element representation on the W-bit signed integer line:
    every residue mod odd prime [p <= 2^W - 3] encodes as [srem_z a p]
    with zero overflow and zero sentinel collision. *)
Definition sbp_fp_of_Z (W : nat) (p a : Z) : Z :=
  sbp_z_to_code W (srem_z a p).

Definition sbp_fp_code_valid (W : nat) (p c : Z) : Prop :=
  sbp_z_code_valid W c /\ 2 * Z.abs (sbp_code_to_z W c) < p.

Lemma sbp_fp_fits_half : forall (W : nat) p a,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  Z.abs (srem_z a p) <= 2 ^ (Z.of_nat W - 1) - 2.
Proof.
  intros W p a HW Hp Hp2 Hfit.
  pose proof (srem_z_odd_strict p a Hp Hp2) as Hlt.
  pose proof (sbp_full_pow2 W HW) as Hf.
  unfold full in Hf. lia.
Qed.

Theorem sbp_fp_of_Z_valid : forall (W : nat) p a,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p (sbp_fp_of_Z W p a) /\
  res_eq p (sbp_code_to_z W (sbp_fp_of_Z W p a)) a.
Proof.
  intros W p a HW Hp Hp2 Hfit.
  pose proof (sbp_fp_fits_half W p a HW Hp Hp2 Hfit) as Hfits.
  destruct (sbp_z_roundtrip W (srem_z a p) HW Hfits) as [Hv Hrt].
  unfold sbp_fp_of_Z, sbp_fp_code_valid.
  split.
  - split; [exact Hv | rewrite Hrt; apply srem_z_odd_strict; assumption].
  - rewrite Hrt. apply srem_z_res_eq; lia.
Qed.

Theorem sbp_fp_of_Z_neg : forall (W : nat) p a,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_neg (2 ^ (Z.of_nat W - 1)) (sbp_fp_of_Z W p a) = sbp_fp_of_Z W p (- a).
Proof.
  intros W p a HW Hp Hp2 Hfit.
  unfold sbp_fp_of_Z.
  rewrite sbp_z_neg_exact by (assumption || apply sbp_fp_fits_half; assumption).
  rewrite <- srem_z_opp_odd by assumption. reflexivity.
Qed.

Lemma sbp_fp_of_Z_eq_of_res_eq : forall (W : nat) p a b,
  Z.prime p -> 2 < p -> res_eq p a b ->
  sbp_fp_of_Z W p a = sbp_fp_of_Z W p b.
Proof.
  intros W p a b Hp Hp2 Hab.
  unfold sbp_fp_of_Z.
  rewrite (srem_z_eq_of_res_eq p a b Hp Hp2 Hab). reflexivity.
Qed.

Lemma sbp_fp_code_inj : forall (W : nat) p c1 c2,
  (3 <= W)%nat -> Z.prime p -> 2 < p ->
  sbp_fp_code_valid W p c1 -> sbp_fp_code_valid W p c2 ->
  res_eq p (sbp_code_to_z W c1) (sbp_code_to_z W c2) ->
  c1 = c2.
Proof.
  intros W p c1 c2 HW Hp Hp2 [Hv1 Hb1] [Hv2 Hb2] Hres.
  pose proof (srem_z_unique_odd p _ _ Hp Hp2 Hres Hb1 Hb2) as Hz.
  rewrite <- (proj1 (sbp_z_code_roundtrip W c1 HW Hv1)).
  rewrite <- (proj1 (sbp_z_code_roundtrip W c2 HW Hv2)).
  rewrite Hz. reflexivity.
Qed.

Lemma sbp_fp_code_valid_neg : forall (W : nat) p c,
  (3 <= W)%nat -> sbp_fp_code_valid W p c ->
  sbp_fp_code_valid W p (sbp_neg (2 ^ (Z.of_nat W - 1)) c).
Proof.
  intros W p c HW [Hv Hb].
  pose proof (sbp_z_code_roundtrip W c HW Hv) as [Hrt Hbd].
  assert (Hneg_eq : sbp_neg (2 ^ (Z.of_nat W - 1)) c = sbp_z_to_code W (- sbp_code_to_z W c)).
  { rewrite <- Hrt at 1. apply sbp_z_neg_exact; assumption. }
  rewrite Hneg_eq.
  destruct (sbp_z_roundtrip W (- sbp_code_to_z W c) HW ltac:(lia)) as [Hv' Hrt'].
  split; [exact Hv' | rewrite Hrt'; lia].
Qed.

(** Additive-inverse match on SBP field codes: [cy2 = sbp_neg h cy1] holds
    iff [y1 + y2 = 0 (mod p)], so EC point-addition tests negation with a
    single SBP XOR + [clz_aux] instead of modular addition. *)
Lemma sbp_fp_neg_match_iff : forall (W : nat) p cy1 cy2,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cy1 -> sbp_fp_code_valid W p cy2 ->
  (cy2 = sbp_neg (2 ^ (Z.of_nat W - 1)) cy1 <->
   (sbp_code_to_z W cy1 + sbp_code_to_z W cy2) mod p = 0).
Proof.
  intros W p cy1 cy2 HW Hp Hp2 Hfit [Hv1 Hb1] [Hv2 Hb2].
  set (h := 2 ^ (Z.of_nat W - 1)).
  assert (Hcy1 : cy1 = sbp_fp_of_Z W p (sbp_code_to_z W cy1)).
  { unfold sbp_fp_of_Z. rewrite srem_z_small by lia.
    symmetry; exact (proj1 (sbp_z_code_roundtrip W cy1 HW Hv1)). }
  assert (Hneg1 : sbp_neg h cy1 = sbp_fp_of_Z W p (- sbp_code_to_z W cy1)).
  { rewrite Hcy1 at 1. apply sbp_fp_of_Z_neg; assumption. }
  destruct (sbp_fp_of_Z_valid W p (- sbp_code_to_z W cy1) HW Hp Hp2 Hfit)
    as [Hvn Hrn].
  split.
  - intro Heq. rewrite Heq, Hneg1.
    unfold res_eq, res_red in Hrn.
    rewrite <- Zplus_mod_idemp_r, Hrn, Zplus_mod_idemp_r.
    replace (sbp_code_to_z W cy1 + - sbp_code_to_z W cy1) with 0 by ring.
    apply Zmod_0_l.
  - intro Hsum0. rewrite Hneg1.
    apply (sbp_fp_code_inj W p cy2 _ HW Hp Hp2 (conj Hv2 Hb2) Hvn).
    eapply res_eq_trans; [| apply res_eq_sym; exact Hrn].
    apply res_eq_iff_divide; [lia |].
    apply Z.mod_divide in Hsum0; [| lia].
    replace (sbp_code_to_z W cy2 - - sbp_code_to_z W cy1)
      with (sbp_code_to_z W cy1 + sbp_code_to_z W cy2) by ring.
    exact Hsum0.
Qed.

(** ========================================================================= *)
(** 1C. PRIME-FIELD MODULAR INVERSE HELPERS ([kuttaka_mod_inv])               *)
(** ========================================================================= *)

Lemma prime_mod_mul_zero : forall p a b,
  Z.prime p -> (a * b) mod p = 0 -> a mod p = 0 \/ b mod p = 0.
Proof.
  intros p a b Hp Hab.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  apply Z.mod_divide in Hab; [| lia].
  destruct (proj1 (Z.divide_prime_mul a b p Hp) Hab) as [Ha | Hb].
  - left. apply Z.mod_divide; [lia | exact Ha].
  - right. apply Z.mod_divide; [lia | exact Hb].
Qed.

Lemma prime_mod_cancel_l : forall p a x y,
  Z.prime p -> a mod p <> 0 ->
  res_eq p (a * x) (a * y) ->
  res_eq p x y.
Proof.
  intros p a x y Hp Ha Hxy.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  apply res_eq_iff_divide in Hxy; [| lia].
  apply res_eq_iff_divide; [lia |].
  replace (a * x - a * y) with (a * (x - y)) in Hxy by ring.
  destruct (proj1 (Z.divide_prime_mul a (x - y) p Hp) Hxy) as [Hda | Hdxy].
  - exfalso. apply Ha. apply Z.mod_divide; [lia | exact Hda].
  - exact Hdxy.
Qed.

Lemma res_neg_compat : forall m a b,
  0 < m -> res_eq m a b -> res_eq m (- a) (- b).
Proof.
  intros m a b Hm Hab.
  apply res_eq_iff_divide in Hab; [| exact Hm].
  apply res_eq_iff_divide; [exact Hm |].
  destruct Hab as [k Hk]. exists (- k). lia.
Qed.

Lemma res_eq_zero_iff_mod : forall p a,
  res_eq p a 0 <-> a mod p = 0.
Proof.
  intros p a. unfold res_eq, res_red. rewrite Zmod_0_l. tauto.
Qed.
