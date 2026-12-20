(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00D_GrayAdder.v — Specification and soundness of the SBP Gray adder.

    Defines:
      1. Prefix-XOR Gray decoder `gray_decode W g` and round-trip theorem
         `gray_decode_encode`.
      2. Unsigned Gray adder `gray_adder_raw` and correctness `gray_adder_raw_correct`.
      3. Signed SBP Gray decoder/encoder across the virtual sign mirror
         (`gray_sbp_decode`, `gray_sbp_encode`) and signed Gray adder
         `gray_adder_sbp`, with same-side addition, mirror-complement
         cancellation, and commutativity theorems.
*)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00C_Integers.

Open Scope Z_scope.

(** Prefix-XOR Gray decoder over W bit positions. *)
Fixpoint gray_decode (W : nat) (g : Z) : Z :=
  match W with
  | O => 0
  | S k => Z.lxor g (gray_decode k (Z.shiftr g 1))
  end.

Lemma gray_decode_encode_shiftr : forall W n,
  0 <= n ->
  gray_decode W (gray_encode n) = Z.lxor n (Z.shiftr n (Z.of_nat W)).
Proof.
  induction W as [| k IH]; intros n Hn.
  - change (Z.of_nat 0) with 0. rewrite Z.shiftr_0_r, Z.lxor_nilpotent. reflexivity.
  - cbn [gray_decode].
    assert (Hshr : Z.shiftr (gray_encode n) 1 = gray_encode (Z.shiftr n 1)).
    { unfold gray_encode. apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite !Z.shiftr_spec, !Z.lxor_spec, !Z.shiftr_spec by lia.
      reflexivity. }
    rewrite Hshr, IH by (apply Z.shiftr_nonneg; exact Hn).
    unfold gray_encode.
    apply Z.bits_inj. intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite !Z.lxor_spec, !Z.shiftr_spec by lia.
    rewrite Nat2Z.inj_succ.
    replace (i + 1 + Z.of_nat k) with (i + Z.of_nat k + 1) by lia.
    replace (i + Z.succ (Z.of_nat k)) with (i + Z.of_nat k + 1) by lia.
    destruct (Z.testbit n i), (Z.testbit n (i + 1)),
             (Z.testbit n (i + Z.of_nat k + 1)); reflexivity.
Qed.

Theorem gray_decode_encode : forall W n,
  0 <= n < 2 ^ Z.of_nat W ->
  gray_decode W (gray_encode n) = n.
Proof.
  intros W n [Hn0 Hnw].
  rewrite gray_decode_encode_shiftr by exact Hn0.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.div_small by lia.
  apply Z.lxor_0_r.
Qed.

(** Unsigned Gray adder: decodes two W-bit Gray words, adds, and re-encodes. *)
Definition gray_adder_raw (W : nat) (ga gb : Z) : Z :=
  gray_encode (gray_decode W ga + gray_decode W gb).

Theorem gray_adder_raw_correct : forall W a b,
  0 <= a < 2 ^ Z.of_nat W ->
  0 <= b < 2 ^ Z.of_nat W ->
  gray_adder_raw W (gray_encode a) (gray_encode b) = gray_encode (a + b).
Proof.
  intros W a b Ha Hb. unfold gray_adder_raw.
  rewrite !gray_decode_encode by assumption.
  reflexivity.
Qed.

Section SignedGrayAdder.

  Variable half : Z.

  (** Signed SBP Gray decoder and encoder across the virtual mirror. *)
  Definition gray_sbp_decode (W : nat) (g : Z) : Z :=
    if g <? half
    then - (gray_decode W (half - 1 - g) + 1)
    else gray_decode W (g - half) + 1.

  Definition gray_sbp_encode (k : Z) : Z :=
    if k <? 0 then gray_neg half (- k - 1) else gray_pos half (k - 1).

  (** Signed SBP Gray adder. *)
  Definition gray_adder_sbp (W : nat) (ga gb : Z) : Z :=
    gray_sbp_encode (gray_sbp_decode W ga + gray_sbp_decode W gb).

  Theorem gray_sbp_decode_pos : forall W n,
    (1 <= W)%nat ->
    half = 2 ^ Z.of_nat W ->
    0 <= n < half ->
    gray_sbp_decode W (gray_pos half n) = n + 1.
  Proof.
    intros W n HW Hhalf Hn. unfold gray_sbp_decode, gray_pos.
    assert (Hb : 0 <= gray_encode n < half)
      by (rewrite Hhalf in *; apply gray_encode_bound; lia).
    destruct (Z.ltb_spec (half + gray_encode n) half); [lia |].
    replace (half + gray_encode n - half) with (gray_encode n) by ring.
    rewrite gray_decode_encode by (rewrite <- Hhalf; exact Hn).
    reflexivity.
  Qed.

  Theorem gray_sbp_decode_neg : forall W n,
    (1 <= W)%nat ->
    half = 2 ^ Z.of_nat W ->
    0 <= n < half ->
    gray_sbp_decode W (gray_neg half n) = - (n + 1).
  Proof.
    intros W n HW Hhalf Hn. unfold gray_sbp_decode, gray_neg.
    assert (Hb : 0 <= gray_encode n < half)
      by (rewrite Hhalf in *; apply gray_encode_bound; lia).
    destruct (Z.ltb_spec (half - 1 - gray_encode n) half); [| lia].
    replace (half - 1 - (half - 1 - gray_encode n)) with (gray_encode n) by ring.
    rewrite gray_decode_encode by (rewrite <- Hhalf; exact Hn).
    reflexivity.
  Qed.

  Theorem gray_adder_sbp_pos_pos : forall W a b,
    (1 <= W)%nat ->
    half = 2 ^ Z.of_nat W ->
    0 <= a < half ->
    0 <= b < half ->
    gray_adder_sbp W (gray_pos half a) (gray_pos half b) = gray_pos half (a + b + 1).
  Proof.
    intros W a b HW Hhalf Ha Hb. unfold gray_adder_sbp, gray_sbp_encode.
    rewrite !gray_sbp_decode_pos by assumption.
    destruct (Z.ltb_spec (a + 1 + (b + 1)) 0); [lia |].
    f_equal. ring.
  Qed.

  Theorem gray_adder_sbp_neg_neg : forall W a b,
    (1 <= W)%nat ->
    half = 2 ^ Z.of_nat W ->
    0 <= a < half ->
    0 <= b < half ->
    gray_adder_sbp W (gray_neg half a) (gray_neg half b) = gray_neg half (a + b + 1).
  Proof.
    intros W a b HW Hhalf Ha Hb. unfold gray_adder_sbp, gray_sbp_encode.
    rewrite !gray_sbp_decode_neg by assumption.
    destruct (Z.ltb_spec (- (a + 1) + - (b + 1)) 0); [| lia].
    f_equal. ring.
  Qed.

  Theorem gray_adder_sbp_complement_cancels : forall W n,
    (1 <= W)%nat ->
    half = 2 ^ Z.of_nat W ->
    0 <= n < half ->
    gray_sbp_decode W (gray_pos half n) + gray_sbp_decode W (gray_neg half n) = 0.
  Proof.
    intros W n HW Hhalf Hn.
    rewrite gray_sbp_decode_pos, gray_sbp_decode_neg by assumption.
    ring.
  Qed.

  Theorem gray_adder_sbp_comm : forall W ga gb,
    gray_adder_sbp W ga gb = gray_adder_sbp W gb ga.
  Proof.
    intros W ga gb. unfold gray_adder_sbp.
    rewrite Z.add_comm. reflexivity.
  Qed.

End SignedGrayAdder.
