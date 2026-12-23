(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02c1_PrimeGrayLine.v — Prime Number Line & Prime Gray Line.
 *
 *  Lifts [N01_SignMirrorLine], [N04_GrayLine], and [P00C_Integers] directly
 *  onto prime numbers from [P02b_PrimePositionCylinder]:
 *    1. Indexed prime access [prime_at], primality, oddness for [p > 2],
 *       and strict monotonicity along [primes_up_to X].
 *    2. Prime index Gray line ([pgray_idx], [pgray_idx_mirror]): exact
 *       decode/encode roundtrip, 1-bit Gray step across consecutive primes,
 *       and MSB-flip mirror involution intertwining [not_sign].
 *    3. Prime value Gray code ([pgray_val]) and the mod-4 quadratic-character
 *       LSB theorem ([pgray_val_odd_prime_lsb_is_mod4]):
 *         - bit 0 of [gray_encode p] is [true]  <-> [p mod 4 = 1]
 *         - bit 0 of [gray_encode p] is [false] <-> [p mod 4 = 3].
 *
 *  Zero [P85+]/[P108+] imports, zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        N01_SignMirrorLine N04_GrayLine
                        P02b_PrimePositionCylinder.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. INDEXED PRIME ACCESS, ODDNESS & STRICT ORDER                           *)
(** ========================================================================= *)

Definition prime_at (X k : nat) : nat :=
  nth k (primes_up_to X) 2%nat.

Theorem prime_at_is_prime :
  forall (X k : nat),
    (k < length (primes_up_to X))%nat ->
    (2 <= prime_at X k <= X)%nat /\ is_prime_b (prime_at X k) = true.
Proof.
  intros X k Hk.
  unfold prime_at.
  destruct (primes_up_to_all_prime X (nth k (primes_up_to X) 2%nat) (nth_In _ _ Hk))
    as [Hb [Hp _]].
  exact (conj Hb Hp).
Qed.

Theorem prime_at_odd_of_gt2 :
  forall (X k : nat),
    (k < length (primes_up_to X))%nat ->
    (2 < prime_at X k)%nat ->
    Z.odd (Z.of_nat (prime_at X k)) = true.
Proof.
  intros X k Hk Hgt2.
  destruct (Nat.eq_dec (prime_at X k) 3) as [Heq3 | Hne3].
  - rewrite Heq3; reflexivity.
  - destruct (prime_at_is_prime X k Hk) as [_ Hpr].
    destruct (is_prime_b_sound (prime_at X k) Hpr) as [_ Hndiv].
    pose proof (Hndiv 2%nat ltac:(lia) ltac:(lia)) as Hmod2.
    assert (Hdm : (prime_at X k = 2 * (prime_at X k / 2) + prime_at X k mod 2)%nat)
      by (apply Nat.div_mod; lia).
    assert (Hmb : (prime_at X k mod 2 < 2)%nat)
      by (apply Nat.mod_upper_bound; lia).
    assert (Hm1 : (prime_at X k mod 2 = 1)%nat) by lia.
    replace (Z.of_nat (prime_at X k)) with (2 * Z.of_nat (prime_at X k / 2) + 1) by lia.
    rewrite Z.odd_add, Z.odd_mul. reflexivity.
Qed.

Lemma strict_inc_adj :
  forall (l : list nat) (k : nat),
    list_strict_inc l = true ->
    (S k < length l)%nat ->
    (nth k l 2%nat < nth (S k) l 2%nat)%nat.
Proof.
  induction l as [| a tl IH]; intros k Hinc Hlen.
  - cbn [length] in Hlen; lia.
  - destruct tl as [| b tl'].
    + cbn [length] in Hlen; lia.
    + cbn [list_strict_inc] in Hinc.
      apply andb_prop in Hinc as [Hab Htl].
      destruct k as [| k'].
      * cbn [nth]; apply Nat.ltb_lt; exact Hab.
      * cbn [length] in Hlen.
        exact (IH k' Htl ltac:(cbn [length]; lia)).
Qed.

Theorem prime_at_strict_inc_step :
  forall (X k : nat),
    (S k < length (primes_up_to X))%nat ->
    (prime_at X k < prime_at X (S k))%nat.
Proof.
  intros X k Hk.
  unfold prime_at.
  exact (strict_inc_adj (primes_up_to X) k (primes_up_to_strict_inc X) Hk).
Qed.

(** ========================================================================= *)
(** 2. PRIME INDEX GRAY LINE (1-BIT STEP & MSB-FLIP MIRROR)                   *)
(** ========================================================================= *)

Definition pgray_idx (k : nat) : Z :=
  gray_encode (Z.of_nat k).

Definition pgray_idx_mirror (W : Z) (k : nat) : Z :=
  not_msb W (pgray_idx k).

Theorem pgray_idx_roundtrip :
  forall (W_n k : nat),
    0 <= Z.of_nat k < 2 ^ Z.of_nat W_n ->
    gray_decode W_n (pgray_idx k) = Z.of_nat k.
Proof.
  intros W_n k Hk.
  unfold pgray_idx.
  exact (gray_decode_encode W_n (Z.of_nat k) Hk).
Qed.

Theorem pgray_idx_step_1bit :
  forall (k : nat),
    let d := Z.lxor (pgray_idx k) (pgray_idx (S k)) in
    d <> 0 /\ Z.land d (d - 1) = 0.
Proof.
  intros k d.
  unfold d, pgray_idx.
  rewrite Nat2Z.inj_succ.
  replace (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1) by lia.
  exact (gray_encode_1bit_step (Z.of_nat k) ltac:(lia)).
Qed.

Theorem pgray_idx_mirror_laws :
  forall (W : Z) (k : nat),
    1 <= W ->
    0 <= Z.of_nat k < 2 ^ W ->
    pgray_idx_mirror W k = gray_encode (not_sign W (Z.of_nat k)) /\
    Z.lxor (pgray_idx k) (pgray_idx_mirror W k) = 2 ^ (W - 1) /\
    not_msb W (pgray_idx_mirror W k) = pgray_idx k.
Proof.
  intros W k HW Hk.
  split.
  - unfold pgray_idx_mirror, pgray_idx.
    symmetry; exact (gray_not_sign_is_msb_flip W (Z.of_nat k) HW Hk).
  - split.
    + unfold pgray_idx_mirror, not_msb.
      rewrite (Z.lxor_comm (2 ^ (W - 1)) (pgray_idx k)),
              <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
      reflexivity.
    + unfold pgray_idx_mirror, not_msb.
      rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
      reflexivity.
Qed.

(** ========================================================================= *)
(** 3. PRIME VALUE GRAY CODE & MOD-4 QUADRATIC-CHARACTER LSB                  *)
(** ========================================================================= *)

Definition pgray_val (p : nat) : Z :=
  gray_encode (Z.of_nat p).

Theorem pgray_val_roundtrip :
  forall (W_n p : nat),
    0 <= Z.of_nat p < 2 ^ Z.of_nat W_n ->
    gray_decode W_n (pgray_val p) = Z.of_nat p.
Proof.
  intros W_n p Hp.
  unfold pgray_val.
  exact (gray_decode_encode W_n (Z.of_nat p) Hp).
Qed.

Lemma gray_lsb_of_mod4 :
  forall (p : nat),
    Z.odd (Z.of_nat p) = true ->
    (Z.testbit (pgray_val p) 0 = true  <-> (p mod 4 = 1)%nat) /\
    (Z.testbit (pgray_val p) 0 = false <-> (p mod 4 = 3)%nat).
Proof.
  intros p Hodd.
  assert (Hdm : (p = 4 * (p / 4) + p mod 4)%nat) by (apply Nat.div_mod; lia).
  assert (Hmb : (p mod 4 < 4)%nat) by (apply Nat.mod_upper_bound; lia).
  set (q := Z.of_nat (p / 4)).
  assert (Hzp : Z.of_nat p = 4 * q + Z.of_nat (p mod 4)) by (unfold q; lia).
  assert (Hbit : Z.testbit (pgray_val p) 0 =
                 xorb (Z.testbit (Z.of_nat p) 0) (Z.testbit (Z.of_nat p) 1)).
  { unfold pgray_val, gray_encode.
    rewrite Z.lxor_spec, Z.shiftr_spec by lia. reflexivity. }
  rewrite Hbit, Hzp.
  assert (Hcase : (p mod 4 = 0 \/ p mod 4 = 1 \/ p mod 4 = 2 \/ p mod 4 = 3)%nat) by lia.
  destruct Hcase as [H0 | [H1 | [H2 | H3]]].
  - exfalso. rewrite Hzp, H0 in Hodd.
    replace (4 * q + Z.of_nat 0) with (2 * (2 * q)) in Hodd by lia.
    rewrite Z.odd_mul in Hodd; discriminate.
  - rewrite H1.
    assert (Hb0 : Z.testbit (4 * q + 1) 0 = true).
    { rewrite Z.bit0_odd.
      replace (4 * q + 1) with (2 * (2 * q) + 1) by lia.
      rewrite Z.odd_add, Z.odd_mul; reflexivity. }
    assert (Hb1 : Z.testbit (4 * q + 1) 1 = false).
    { replace (4 * q + 1) with (2 * (2 * q) + Z.b2z true) by (cbn [Z.b2z]; lia).
      replace 1 with (Z.succ 0) by lia.
      rewrite Z.testbit_succ_r by lia.
      rewrite Z.bit0_odd, Z.odd_mul; reflexivity. }
    replace (Z.of_nat 1) with 1 by reflexivity; rewrite Hb0, Hb1; simpl; split; split; intro; try reflexivity; lia.
  - exfalso. rewrite Hzp, H2 in Hodd.
    replace (4 * q + Z.of_nat 2) with (2 * (2 * q + 1)) in Hodd by lia.
    rewrite Z.odd_mul in Hodd; discriminate.
  - rewrite H3.
    assert (Hb0 : Z.testbit (4 * q + 3) 0 = true).
    { rewrite Z.bit0_odd.
      replace (4 * q + 3) with (2 * (2 * q + 1) + 1) by lia.
      rewrite Z.odd_add, Z.odd_mul; reflexivity. }
    assert (Hb1 : Z.testbit (4 * q + 3) 1 = true).
    { replace (4 * q + 3) with (2 * (2 * q + 1) + Z.b2z true) by (cbn [Z.b2z]; lia).
      replace 1 with (Z.succ 0) by lia.
      rewrite Z.testbit_succ_r by lia.
      rewrite Z.bit0_odd, Z.odd_add, Z.odd_mul; reflexivity. }
    replace (Z.of_nat 3) with 3 by reflexivity; rewrite Hb0, Hb1; simpl; split; split; intro; try discriminate; try reflexivity; lia.
Qed.

Theorem pgray_val_odd_prime_lsb_is_mod4 :
  forall (X k : nat),
    (k < length (primes_up_to X))%nat ->
    (2 < prime_at X k)%nat ->
    (Z.testbit (pgray_val (prime_at X k)) 0 = true  <-> (prime_at X k mod 4 = 1)%nat) /\
    (Z.testbit (pgray_val (prime_at X k)) 0 = false <-> (prime_at X k mod 4 = 3)%nat).
Proof.
  intros X k Hk Hgt2.
  exact (gray_lsb_of_mod4 (prime_at X k) (prime_at_odd_of_gt2 X k Hk Hgt2)).
Qed.
