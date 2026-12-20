(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07A_CsdLadderBound.v — the guarded CSD rebase of one ladder: magnitude and sign.

    For a single tap list ts in range at csd_m with numerator N = num csd_m ts, the
    guarded rebase csd_rebase [ts] d (P07, 13 guard bits, round to nearest) is
    compressive when 5 N <= 2^csd_m: it keeps the sign of d, and five times its
    magnitude is at most |d| + 5. Stated on Z only; the proofs use
    ladder_truncation_bound (P07) and lia/nia. *)

From Stdlib Require Import ZArith List Lia.
From SBP Require Import P06_ScaleNumerators P07_CsdLadder.

Import ListNotations.
Open Scope Z_scope.

(** A single-list chain rebases to the rounded guarded ladder value. *)
Lemma csd_rebase_single_eq : forall ts d, 0 <= d ->
  csd_rebase [ts] d = (ladder ts (d * 8192) + 4096) / 8192.
Proof.
  intros ts d Hd. unfold csd_rebase, csd_walk, csd_guard.
  cbn [fold_left].
  rewrite Z.abs_eq by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite (proj2 (Z.ltb_ge d 0)) by lia.
  change (2 ^ 13) with 8192. change (2 ^ (13 - 1)) with 4096.
  reflexivity.
Qed.

(** Within one code of the floor scale, for d in 0 .. 2^14. *)
Theorem csd_single_within_one : forall ts N d,
  in_range csd_m ts -> num csd_m ts = N -> Z.of_nat (length ts) < 2048 ->
  0 <= d -> d <= 16384 ->
  0 <= csd_rebase [ts] d - (d * (N / 2 ^ 112)) / 65536 <= 1.
Proof.
  intros ts N d Hr HN HK Hd0 Hd1.
  rewrite csd_rebase_single_eq by lia.
  pose proof (ladder_truncation_bound ts csd_m (d * 8192)
    ltac:(unfold csd_m, SCALE_BITS; lia) Hr ltac:(nia)) as Htr.
  rewrite HN in Htr.
  unfold csd_m, SCALE_BITS in Htr.
  apply Z.abs_le in Htr. destruct Htr as [Hlo Hhi].
  pose proof (Z.div_mod N (2 ^ 112) ltac:(lia)) as HNm.
  pose proof (Z.mod_pos_bound N (2 ^ 112) ltac:(lia)) as HNb.
  pose proof (Z.div_mod (d * (N / 2 ^ 112)) 65536 ltac:(lia)) as Hqm.
  pose proof (Z.mod_pos_bound (d * (N / 2 ^ 112)) 65536 ltac:(lia)) as Hqb.
  set (S := N / 2 ^ 112) in *.
  set (t := N mod 2 ^ 112) in *.
  set (q := (d * S) / 65536) in *.
  set (u := (d * S) mod 65536) in *.
  set (L := ladder ts (d * 8192)) in *.
  set (K := Z.of_nat (length ts)) in *.
  assert (Hdn : N * d = 2 ^ 112 * (d * S) + d * t) by (rewrite HNm; ring).
  rewrite Hqm in Hdn.
  assert (Hdt : d * t <= d * 2 ^ 112) by nia.
  assert (Hlow : 2 ^ 128 * q <= N * d) by nia.
  assert (Hup : N * d < 2 ^ 128 * q + 81920 * 2 ^ 112) by nia.
  assert (HL1 : 8192 * q - K <= L) by nia.
  assert (HL2 : L < 8192 * q + 10240 + K) by nia.
  pose proof (Z.div_mod (L + 4096) 8192 ltac:(lia)) as Hrm.
  pose proof (Z.mod_pos_bound (L + 4096) 8192 ltac:(lia)) as Hrb.
  split; lia.
Qed.

(** Sign and magnitude of the rebase on a non-negative displacement. *)
Lemma rebase_pos_mag : forall ts d, in_range csd_m ts -> 0 <= num csd_m ts ->
  5 * num csd_m ts <= 2 ^ csd_m -> Z.of_nat (length ts) < 4096 -> 0 <= d ->
  0 <= csd_rebase [ts] d /\ 5 * csd_rebase [ts] d <= d + 5.
Proof.
  intros ts d Hr Hn Hc Hl Hd.
  rewrite csd_rebase_single_eq by lia.
  pose proof (ladder_truncation_bound ts csd_m (d * 8192)
    ltac:(unfold csd_m, SCALE_BITS; lia) Hr ltac:(nia)) as Htr.
  apply Z.abs_le in Htr. destruct Htr as [Hlo Hhi].
  assert (Hq : 0 < 2 ^ csd_m) by (apply Z.pow_pos_nonneg; [lia | unfold csd_m, SCALE_BITS; lia]).
  set (Q := 2 ^ csd_m) in *.
  set (L := ladder ts (d * 8192)) in *.
  set (K := Z.of_nat (length ts)) in *.
  pose proof (Z.div_mod (L + 4096) 8192 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (L + 4096) 8192 ltac:(lia)) as Hrb.
  set (R := (L + 4096) / 8192) in *.
  set (rm := (L + 4096) mod 8192) in *.
  assert (HL : - K <= L) by nia.
  assert (HQ : Q * (5 * (8192 * R)) <= Q * (8192 * d + 5 * (K + 4096))) by nia.
  assert (HU : 5 * (8192 * R) <= 8192 * d + 5 * (K + 4096)) by nia.
  split; lia.
Qed.

(** Sign and magnitude of the rebase on a non-positive displacement (odd symmetry). *)
Lemma rebase_zero : forall ts, csd_rebase [ts] 0 = 0.
Proof.
  intro ts. unfold csd_rebase, csd_walk. cbn [fold_left].
  rewrite Z.abs_0, Z.shiftl_0_l, ladder_zero. reflexivity.
Qed.

Lemma rebase_neg_mag : forall ts d, in_range csd_m ts -> 0 <= num csd_m ts ->
  5 * num csd_m ts <= 2 ^ csd_m -> Z.of_nat (length ts) < 4096 -> d <= 0 ->
  csd_rebase [ts] d <= 0 /\ 5 * (- csd_rebase [ts] d) <= - d + 5.
Proof.
  intros ts d Hr Hn Hc Hl Hd.
  destruct (Z.eq_dec d 0) as [E|E].
  - subst d. rewrite rebase_zero. lia.
  - pose proof (csd_rebase_odd [ts] (- d) ltac:(lia)) as Ho.
    rewrite Z.opp_involutive in Ho.
    pose proof (rebase_pos_mag ts (- d) Hr Hn Hc Hl ltac:(lia)) as [H1 H2].
    lia.
Qed.
