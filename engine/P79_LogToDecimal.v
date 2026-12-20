(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P79_LogToDecimal.v — Log-to-decimal scaling over the SBP width ladder.

    The SBP width ladder is every even width 6, 8, 10, ..., 24, ..., 256, ..., 1024.
    Each width splits as WIDTH = IDX + LIN (P74_Widths.v:51-67). This development
    gives IDX in closed form, proves LIN is monotone non-decreasing along the
    whole ladder, and studies the log-to-decimal map on the signed displacement
    (w - MIRROR): scaling by 2^(LIN' - LIN), the ratio of the two fixed-point
    denominators.

    This is the rebaser / log-to-decimal scale change of P36_LogBase.v:58-60
    (rebase_delta S d = S * d), instantiated at powers of two, not SBP width
    promotion. It is exact, order preserving and composes along the ladder, with
    no range hypothesis: a displacement that leaves the narrow fixed-point range
    is an ordinary value at the wider denominator.

    Section 7 separates it from the same-width log <-> linear mode map
    (LinearSbp48AsImplemented.v:183-189), whose index
    stride is 2^LIN - 1 rather than 2^LIN.
*)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P74_Widths.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. THE WIDTH LADDER IN CLOSED FORM                                        *)
(** ========================================================================= *)

(** Index field width. Narrow widths carry one index bit above WIDTH/4
    (the SBP32 ratio 9/32, P74_Widths.v:8); from SBP48 up the index is WIDTH/4. *)
Definition sbp_idx (w : Z) : Z :=
  if w <=? 32 then w / 4 + 1 else w / 4.

(** Fraction (lin) field width. *)
Definition sbp_lin (w : Z) : Z := w - sbp_idx w.

(** The closed form reproduces every width constant in the repository. *)

Example idx_4  : sbp_idx 4  = SBP4_IDX.  Proof. reflexivity. Qed.
Example idx_6  : sbp_idx 6  = SBP6_IDX.  Proof. reflexivity. Qed.
Example idx_8  : sbp_idx 8  = SBP8_IDX.  Proof. reflexivity. Qed.
Example idx_16 : sbp_idx 16 = SBP16_IDX. Proof. reflexivity. Qed.
Example idx_32 : sbp_idx 32 = SBP32_IDX. Proof. reflexivity. Qed.
Example idx_48 : sbp_idx 48 = SBP48_IDX. Proof. reflexivity. Qed.

Example lin_4  : sbp_lin 4  = SBP4_LIN.  Proof. reflexivity. Qed.
Example lin_6  : sbp_lin 6  = SBP6_LIN.  Proof. reflexivity. Qed.
Example lin_8  : sbp_lin 8  = SBP8_LIN.  Proof. reflexivity. Qed.
Example lin_16 : sbp_lin 16 = SBP16_LIN. Proof. reflexivity. Qed.
Example lin_32 : sbp_lin 32 = SBP32_LIN. Proof. reflexivity. Qed.
Example lin_48 : sbp_lin 48 = SBP48_LIN. Proof. reflexivity. Qed.

(** SBP64 is 16:48 (P68_SBP64Theorems.v:13-14). *)
Example idx_64 : sbp_idx 64 = 16. Proof. reflexivity. Qed.
Example lin_64 : sbp_lin 64 = 48. Proof. reflexivity. Qed.

(** The partition holds at every width by construction. *)
Theorem sbp_partition : forall w, sbp_idx w + sbp_lin w = w.
Proof. intros w. unfold sbp_lin. ring. Qed.

(** ========================================================================= *)
(** 2. LIN IS MONOTONE ALONG THE LADDER                                       *)
(** ========================================================================= *)

(** One ladder step moves the quotient by at most one. *)
Lemma div4_step : forall w, 0 <= w -> w / 4 <= (w + 2) / 4 <= w / 4 + 1.
Proof.
  intros w Hw. split.
  - apply Z.div_le_mono; lia.
  - replace (w / 4 + 1) with ((w + 1 * 4) / 4) by (rewrite Z.div_add; lia).
    apply Z.div_le_mono; lia.
Qed.

(** LIN never shrinks when the width grows by one ladder step. *)
Theorem sbp_lin_step_monotone : forall w,
  0 <= w -> sbp_lin w <= sbp_lin (w + 2).
Proof.
  intros w Hw.
  pose proof (div4_step w Hw) as Hd.
  unfold sbp_lin, sbp_idx.
  destruct (w <=? 32) eqn:E1; destruct (w + 2 <=? 32) eqn:E2;
    try (apply Z.leb_le in E1); try (apply Z.leb_gt in E1);
    try (apply Z.leb_le in E2); try (apply Z.leb_gt in E2); lia.
Qed.

(** The ladder: width 6 + 2k, i.e. 6, 8, 10, 12, ... *)
Definition ladder (k : nat) : Z := 6 + 2 * Z.of_nat k.

Lemma ladder_nonneg : forall k, 0 <= ladder k.
Proof. intros k. unfold ladder. lia. Qed.

Lemma ladder_succ : forall k, ladder (S k) = ladder k + 2.
Proof. intros k. unfold ladder. rewrite Nat2Z.inj_succ. lia. Qed.

(** LIN is monotone non-decreasing over the whole ladder. *)
Theorem sbp_lin_ladder_monotone : forall n j,
  sbp_lin (ladder j) <= sbp_lin (ladder (j + n)).
Proof.
  intros n. induction n as [| m IH]; intros j.
  - rewrite Nat.add_0_r. lia.
  - replace (j + S m)%nat with (S (j + m))%nat by lia.
    rewrite ladder_succ.
    pose proof (IH j) as H1.
    pose proof (sbp_lin_step_monotone (ladder (j + m)) (ladder_nonneg (j + m))) as H2.
    lia.
Qed.

(** The log-to-decimal scale exponent between two ladder entries. *)
Definition ladder_shift (j k : nat) : Z := sbp_lin (ladder k) - sbp_lin (ladder j).

Theorem ladder_shift_nonneg : forall j n, 0 <= ladder_shift j (j + n).
Proof.
  intros j n. unfold ladder_shift.
  pose proof (sbp_lin_ladder_monotone n j). lia.
Qed.

(** ========================================================================= *)
(** 3. LOG-TO-DECIMAL SCALING ON DISPLACEMENTS                                *)
(** ========================================================================= *)

(** Scaling the displacement by the LIN difference is a left shift; the inverse
    is the matching right shift. Same expression as the shift at
    LinearSbp48AsImplemented.v:408-413 and P83_MixedBaseErrorBounds.v
    (sbp32_to_sbp48_promotion_is_exact), and the
    rebaser rebase_delta of P36_LogBase.v:58 at S = 2^sh. *)
Definition log_to_dec (d sh : Z) : Z := d * 2 ^ sh.
Definition dec_to_log  (d sh : Z) : Z := d / 2 ^ sh.

Lemma pow2_pos : forall sh, 0 <= sh -> 0 < 2 ^ sh.
Proof. intros sh Hsh. apply Z.pow_pos_nonneg; lia. Qed.

(** Exact round trip for every displacement, with no range hypothesis: an
    over- or underflowing narrow displacement is an ordinary wide one. *)
Theorem log_to_dec_roundtrip : forall d sh,
  0 <= sh -> dec_to_log (log_to_dec d sh) sh = d.
Proof.
  intros d sh Hsh. unfold dec_to_log, log_to_dec.
  pose proof (pow2_pos sh Hsh).
  apply Z.div_mul. lia.
Qed.

(** The scaling is strictly order preserving, hence injective. *)
Theorem log_to_dec_strict_monotone : forall d1 d2 sh,
  0 <= sh -> d1 < d2 -> log_to_dec d1 sh < log_to_dec d2 sh.
Proof.
  intros d1 d2 sh Hsh Hlt. unfold log_to_dec.
  apply Z.mul_lt_mono_pos_r; [apply pow2_pos; lia | lia].
Qed.

Theorem log_to_dec_monotone : forall d1 d2 sh,
  0 <= sh -> d1 <= d2 -> log_to_dec d1 sh <= log_to_dec d2 sh.
Proof.
  intros d1 d2 sh Hsh Hle. unfold log_to_dec.
  apply Z.mul_le_mono_nonneg_r; [pose proof (pow2_pos sh Hsh); lia | lia].
Qed.

Theorem log_to_dec_injective : forall d1 d2 sh,
  0 <= sh -> log_to_dec d1 sh = log_to_dec d2 sh -> d1 = d2.
Proof.
  intros d1 d2 sh Hsh Heq.
  rewrite <- (log_to_dec_roundtrip d1 sh Hsh).
  rewrite <- (log_to_dec_roundtrip d2 sh Hsh).
  rewrite Heq. reflexivity.
Qed.

(** Demotion is monotone non-decreasing (floor division). *)
Theorem dec_to_log_monotone : forall d1 d2 sh,
  0 <= sh -> d1 <= d2 -> dec_to_log d1 sh <= dec_to_log d2 sh.
Proof.
  intros d1 d2 sh Hsh Hle. unfold dec_to_log.
  apply Z.div_le_mono; [apply pow2_pos; lia | lia].
Qed.

(** Zero and sign survive the scaling. *)
Theorem log_to_dec_zero : forall sh, log_to_dec 0 sh = 0.
Proof. intros sh. unfold log_to_dec. ring. Qed.

Theorem log_to_dec_sign : forall d sh,
  0 <= sh -> (0 < d <-> 0 < log_to_dec d sh).
Proof.
  intros d sh Hsh. pose proof (pow2_pos sh Hsh) as Hp. unfold log_to_dec.
  split; intros H; [apply Z.mul_pos_pos; lia | nia].
Qed.

(** The scaling is additive, so a linear-overlay sum survives it
    (compare lin_add_exact, LinearSbp48AsImplemented.v:93, and
    P36_rebase_multiplication_isomorphism, P36_LogBase.v:63). *)
Theorem log_to_dec_additive : forall d1 d2 sh,
  log_to_dec (d1 + d2) sh = log_to_dec d1 sh + log_to_dec d2 sh.
Proof. intros d1 d2 sh. unfold log_to_dec. ring. Qed.

(** Two scalings compose into one. *)
Theorem log_to_dec_compose : forall d s1 s2,
  0 <= s1 -> 0 <= s2 -> log_to_dec (log_to_dec d s1) s2 = log_to_dec d (s1 + s2).
Proof.
  intros d s1 s2 H1 H2. unfold log_to_dec.
  rewrite Z.pow_add_r by lia. ring.
Qed.

(** Sub-ULP absorption at any shift (generalizes LinearSbp48AsImplemented.v:457). *)
Theorem log_to_dec_absorbs_sub_ulp : forall d sh eps,
  0 <= sh -> 0 <= eps < 2 ^ sh ->
  dec_to_log (log_to_dec d sh + eps) sh = d.
Proof.
  intros d sh eps Hsh Heps. unfold dec_to_log, log_to_dec.
  pose proof (pow2_pos sh Hsh).
  rewrite Z.div_add_l by lia.
  rewrite (Z.div_small eps (2 ^ sh)) by lia.
  ring.
Qed.

(** ========================================================================= *)
(** 4. STEP-BY-STEP SCALING UP THE LADDER                                      *)
(** ========================================================================= *)

(** Scaling one ladder step at a time from entry j, n steps. *)
Fixpoint log_to_dec_chain (j n : nat) (d : Z) : Z :=
  match n with
  | O => d
  | S m => log_to_dec (log_to_dec_chain j m d)
                   (ladder_shift (j + m) (j + S m))
  end.

(** The chain equals a single scaling by the total LIN difference:
    6 -> 8 -> 10 -> ... -> 1024 is the same word as 6 -> 1024. *)
Theorem log_to_dec_chain_is_single : forall n j d,
  log_to_dec_chain j n d = log_to_dec d (ladder_shift j (j + n)).
Proof.
  intros n. induction n as [| m IH]; intros j d.
  - simpl. unfold log_to_dec, ladder_shift.
    rewrite Nat.add_0_r, Z.sub_diag. simpl. ring.
  - simpl. rewrite IH.
    pose proof (ladder_shift_nonneg j m) as Hjm.
    assert (Hstep : 0 <= ladder_shift (j + m) (j + S m)).
    { unfold ladder_shift.
      replace (j + S m)%nat with (S (j + m))%nat by lia.
      rewrite ladder_succ.
      pose proof (sbp_lin_step_monotone (ladder (j + m)) (ladder_nonneg (j + m))). lia. }
    rewrite log_to_dec_compose by lia.
    unfold ladder_shift. f_equal. lia.
Qed.

(** Every intermediate shift in the chain is non-negative, so no step saturates. *)
Theorem ladder_step_shift_nonneg : forall j,
  0 <= ladder_shift j (S j).
Proof.
  intros j. unfold ladder_shift. rewrite ladder_succ.
  pose proof (sbp_lin_step_monotone (ladder j) (ladder_nonneg j)). lia.
Qed.

(** Demoting by the total difference recovers the original displacement exactly,
    for every displacement, however far it overflowed the starting width. *)
Theorem log_to_dec_chain_roundtrip : forall n j d,
  dec_to_log (log_to_dec_chain j n d) (ladder_shift j (j + n)) = d.
Proof.
  intros n j d. rewrite log_to_dec_chain_is_single.
  apply log_to_dec_roundtrip. apply ladder_shift_nonneg.
Qed.

(** The chain is order preserving end to end. *)
Theorem log_to_dec_chain_strict_monotone : forall n j d1 d2,
  d1 < d2 -> log_to_dec_chain j n d1 < log_to_dec_chain j n d2.
Proof.
  intros n j d1 d2 Hlt.
  rewrite !log_to_dec_chain_is_single.
  apply log_to_dec_strict_monotone; [apply ladder_shift_nonneg | exact Hlt].
Qed.

(** ========================================================================= *)
(** 5. WORD DOMAIN: SCALING ABOUT EACH WIDTH'S OWN MIRROR                      *)
(** ========================================================================= *)

(** A word is rescaled by rebasing its displacement about the target mirror
    (LinearSbp48AsImplemented.v:409). mirror_src and mirror_dst are the two
    widths' zero words. *)
Definition log_to_dec_word (mirror_src mirror_dst sh w : Z) : Z :=
  mirror_dst + log_to_dec (w - mirror_src) sh.

Definition dec_to_log_word (mirror_src mirror_dst sh w : Z) : Z :=
  mirror_src + dec_to_log (w - mirror_dst) sh.

Theorem log_to_dec_word_roundtrip : forall ms md sh w,
  0 <= sh -> dec_to_log_word ms md sh (log_to_dec_word ms md sh w) = w.
Proof.
  intros ms md sh w Hsh. unfold dec_to_log_word, log_to_dec_word.
  replace (md + log_to_dec (w - ms) sh - md) with (log_to_dec (w - ms) sh) by ring.
  rewrite log_to_dec_roundtrip by lia. ring.
Qed.

Theorem log_to_dec_word_maps_zero : forall ms md sh,
  log_to_dec_word ms md sh ms = md.
Proof.
  intros ms md sh. unfold log_to_dec_word.
  rewrite Z.sub_diag, log_to_dec_zero. ring.
Qed.

Theorem log_to_dec_word_strict_monotone : forall ms md sh w1 w2,
  0 <= sh -> w1 < w2 -> log_to_dec_word ms md sh w1 < log_to_dec_word ms md sh w2.
Proof.
  intros ms md sh w1 w2 Hsh Hlt. unfold log_to_dec_word.
  apply Z.add_lt_mono_l, log_to_dec_strict_monotone; lia.
Qed.

Theorem log_to_dec_word_absorbs_sub_ulp : forall ms md sh w eps,
  0 <= sh -> 0 <= eps < 2 ^ sh ->
  dec_to_log_word ms md sh (log_to_dec_word ms md sh w + eps) = w.
Proof.
  intros ms md sh w eps Hsh Heps. unfold dec_to_log_word, log_to_dec_word.
  replace (md + log_to_dec (w - ms) sh + eps - md) with (log_to_dec (w - ms) sh + eps) by ring.
  rewrite log_to_dec_absorbs_sub_ulp by lia. ring.
Qed.

(** ========================================================================= *)
(** 6. CONCRETE LADDER ENTRIES                                                *)
(** ========================================================================= *)

(** 6, 8, 10, ..., 24 *)
Example lin_10 : sbp_lin 10 = 7.  Proof. reflexivity. Qed.
Example lin_12 : sbp_lin 12 = 8.  Proof. reflexivity. Qed.
Example lin_14 : sbp_lin 14 = 10. Proof. reflexivity. Qed.
Example lin_18 : sbp_lin 18 = 13. Proof. reflexivity. Qed.
Example lin_20 : sbp_lin 20 = 14. Proof. reflexivity. Qed.
Example lin_22 : sbp_lin 22 = 16. Proof. reflexivity. Qed.
Example lin_24 : sbp_lin 24 = 17. Proof. reflexivity. Qed.
Example lin_26 : sbp_lin 26 = 19. Proof. reflexivity. Qed.

(** ... and on up *)
Example lin_128  : sbp_lin 128  = 96.  Proof. reflexivity. Qed.
Example lin_256  : sbp_lin 256  = 192. Proof. reflexivity. Qed.
Example lin_512  : sbp_lin 512  = 384. Proof. reflexivity. Qed.
Example lin_1024 : sbp_lin 1024 = 768. Proof. reflexivity. Qed.

(** Shifts that appear in the existing developments. *)

(** SH = HB48 - HB32 = 13 (LinearSbp48AsImplemented.v:398, P04_Layout.v
    headroom_48_over_32). *)
Example shift_32_48 : sbp_lin 48 - sbp_lin 32 = 13. Proof. reflexivity. Qed.

(** SBP16 over SBP8 headroom = 6 (P74_Widths.v:113). *)
Example shift_8_16 : sbp_lin 16 - sbp_lin 8 = 6. Proof. reflexivity. Qed.

(** SBP32 over SBP16 headroom = 12 (P74_Widths.v:110). *)
Example shift_16_32 : sbp_lin 32 - sbp_lin 16 = 12. Proof. reflexivity. Qed.

(** SBP48 over SBP32 headroom = 13 (P74_Widths.v:107). *)
Example shift_sbp48_headroom : SBP48_LIN - SBP32_LIN = 13. Proof. reflexivity. Qed.

(** SBP24, the LLaMA accumulator width, is 7:17; SBP8 into it scales by 12
    and demoting it to SBP16 shifts 6. *)
Example idx_24 : sbp_idx 24 = 7. Proof. reflexivity. Qed.
Example shift_8_24  : sbp_lin 24 - sbp_lin 8  = 12. Proof. reflexivity. Qed.
Example shift_16_24 : sbp_lin 24 - sbp_lin 16 = 6.  Proof. reflexivity. Qed.

(** The ladder reaches 24 at index 9 and 1024 at index 509. *)
Example ladder_9   : ladder 9   = 24.   Proof. reflexivity. Qed.
Example ladder_509 : ladder 509 = 1024. Proof. reflexivity. Qed.

(** 6 -> 1024 in one scaling is an exponent of 764. *)
Example shift_6_1024 : ladder_shift 0 509 = 764. Proof. reflexivity. Qed.

(** ========================================================================= *)
(** 7. THE SCALING VS THE SAME-WIDTH LOG <-> LIN MODE MAP                      *)
(** ========================================================================= *)

(** Two separate operations, on the same displacement (w - MIRROR):

    - THE SCALING, sections 3-6: W -> W' at a fixed mode. One index step is
      2^LIN fraction units, so the stride ratio between widths is exactly
      2^(LIN' - LIN) and the map is a shift. This is the shift in
      LinearSbp48AsImplemented.v:409 and P83_MixedBaseErrorBounds.v.

    - THE MODE MAP, here: log <-> linear at ONE width. The log line advances by
      SCALE = 2^LIN per index, the linear line by LIN_MAX = 2^LIN - 1
      (LinearSbp48AsImplemented.v:172-178), so the map reindexes by the stride
      ratio (2^LIN - 1)/2^LIN, i.e. delta - delta / 2^LIN. Both sides keep the
      same width. *)

Definition to_lin (w delta : Z) : Z := delta - delta / 2 ^ sbp_lin w.

Definition to_log (w delta : Z) : Z :=
  delta + delta / 2 ^ sbp_lin w + delta / (2 ^ sbp_lin w * 2 ^ sbp_lin w).

(** The mode map fixes zero at every width (generalizes log_to_lin_mirror,
    LinearSbp48AsImplemented.v:192). *)
Theorem to_lin_zero : forall w, 0 <= sbp_lin w -> to_lin w 0 = 0.
Proof.
  intros w Hw. unfold to_lin.
  rewrite Z.div_0_l by (pose proof (pow2_pos _ Hw); lia). ring.
Qed.

Theorem to_log_zero : forall w, 0 <= sbp_lin w -> to_log w 0 = 0.
Proof.
  intros w Hw. unfold to_log. pose proof (pow2_pos _ Hw) as Hp.
  rewrite !Z.div_0_l by lia. ring.
Qed.

(** At index multiples the map scales the index stride from 2^LIN to 2^LIN - 1
    exactly (generalizes log_to_lin_at_index_exact, :208). *)
Theorem to_lin_at_index_exact : forall w k,
  0 <= sbp_lin w ->
  to_lin w (k * 2 ^ sbp_lin w) = k * (2 ^ sbp_lin w - 1).
Proof.
  intros w k Hw. pose proof (pow2_pos _ Hw) as Hp.
  unfold to_lin. rewrite Z.div_mul by lia. ring.
Qed.

(** Inside one index slot the map is the identity: nothing below the index
    stride is reindexed. *)
Theorem to_lin_within_slot : forall w delta,
  0 <= sbp_lin w -> 0 <= delta < 2 ^ sbp_lin w ->
  to_lin w delta = delta.
Proof.
  intros w delta Hw Hd. unfold to_lin.
  rewrite Z.div_small by lia. ring.
Qed.

(** The scaling and the mode map do not commute: converting at the narrow width
    and then scaling differs from scaling and then converting at the wide
    width by the index displacement times (2^SH - 1). They agree exactly when
    the displacement stays inside one index slot. *)
Theorem log_to_dec_mode_order : forall w w' delta,
  0 <= sbp_lin w -> sbp_lin w <= sbp_lin w' ->
  let sh := sbp_lin w' - sbp_lin w in
  to_lin w' (log_to_dec delta sh) - log_to_dec (to_lin w delta) sh =
  (delta / 2 ^ sbp_lin w) * (2 ^ sh - 1).
Proof.
  intros w w' delta Hw Hle sh.
  assert (Hsh : 0 <= sh) by (unfold sh; lia).
  pose proof (pow2_pos _ Hw) as Hp.
  pose proof (pow2_pos sh Hsh) as Hps.
  assert (Hsplit : 2 ^ sbp_lin w' = 2 ^ sbp_lin w * 2 ^ sh).
  { rewrite <- Z.pow_add_r by lia. f_equal. unfold sh. lia. }
  unfold to_lin, log_to_dec. rewrite Hsplit.
  rewrite (Z.mul_comm (2 ^ sbp_lin w) (2 ^ sh)).
  rewrite <- Z.div_div by lia.
  rewrite Z.div_mul by lia.
  ring.
Qed.

Corollary log_to_dec_mode_commutes_within_slot : forall w w' delta,
  0 <= sbp_lin w -> sbp_lin w <= sbp_lin w' ->
  0 <= delta < 2 ^ sbp_lin w ->
  to_lin w' (log_to_dec delta (sbp_lin w' - sbp_lin w)) =
  log_to_dec (to_lin w delta) (sbp_lin w' - sbp_lin w).
Proof.
  intros w w' delta Hw Hle Hd.
  pose proof (log_to_dec_mode_order w w' delta Hw Hle) as H. simpl in H.
  rewrite (Z.div_small delta (2 ^ sbp_lin w)) in H by lia.
  lia.
Qed.

(** The two strides at one width, SBP48: 2^36 log, 2^36 - 1 linear
    (LinearSbp48AsImplemented.v:36-37). *)
Example stride_48_log : 2 ^ sbp_lin 48 = 68719476736.
Proof. reflexivity. Qed.

Example stride_48_lin : 2 ^ sbp_lin 48 - 1 = 68719476735.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** 8. INDEX FIELD ALONG THE LADDER                                           *)
(** ========================================================================= *)

(** The index field is where an over- or underflowing index displacement goes.
    It is not monotone over the extrapolated ladder: the closed form drops one
    index bit at 32 -> 34, the single place where the two branches of sbp_idx
    meet. The repo pins only widths 4, 6, 8, 16, 32 (P74_Widths.v:10-33),
    48 (:36) and 64 (P68_SBP64Theorems.v:13); widths 34..46 are extrapolation. *)

Example idx_30 : sbp_idx 30 = 8. Proof. reflexivity. Qed.
Example idx_32_is_9 : sbp_idx 32 = 9. Proof. reflexivity. Qed.
Example idx_34 : sbp_idx 34 = 8. Proof. reflexivity. Qed.
Example idx_36 : sbp_idx 36 = 9. Proof. reflexivity. Qed.

(** Index slots at the widths the repo pins. *)
Example idx_slots_8  : 2 ^ sbp_idx 8  = 8.    Proof. reflexivity. Qed.
Example idx_slots_16 : 2 ^ sbp_idx 16 = 32.   Proof. reflexivity. Qed.
Example idx_slots_24 : 2 ^ sbp_idx 24 = 128.  Proof. reflexivity. Qed.
Example idx_slots_32 : 2 ^ sbp_idx 32 = 512.  Proof. reflexivity. Qed.
Example idx_slots_48 : 2 ^ sbp_idx 48 = 4096. Proof. reflexivity. Qed.
