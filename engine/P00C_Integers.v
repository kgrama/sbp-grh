(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00C_Integers.v — The SBP number line as a signed integer line.

    For a W-bit word with half = 2^(W-1) and full = 2^W, the codes in
    unsigned order form the signed integer line:

      0            c_zero     (unsigned zero sentinel)
      1            c_neg_inf  (-inf)
      2 .. half-1  -(half-2) .. -1   (finite negatives, strictly increasing)
      --           virtual sign mirror (no code sits at 0 here)
      half .. full-3  1 .. (half-2)  (finite positives, strictly increasing)
      full-2       c_pos_inf  (+inf)
      full-1       c_nan      (NaN)

    With signed_int c := if c <? half then c - half else c - half + 1:
      1. No code maps to 0 (the sign mirror is virtual).
      2. Finite negatives map bijectively onto [-(half - 2), -1].
      3. Finite positives map bijectively onto [1, half - 2].
      4. Strict monotonicity: c1 < c2 -> signed_int c1 < signed_int c2.
      5. Exact negation: signed_int (sbp_neg half c) = - signed_int c.
*)

From Stdlib Require Import ZArith Lia List.
From SBP Require Import P00_NumberLine.
Import ListNotations.

Open Scope Z_scope.

Section SignedIntegerLine.

  Variable half : Z.
  Hypothesis half_big : 4 <= half.

  (** Signed integer value of a finite code across the virtual sign mirror. *)
  Definition signed_int (c : Z) : Z :=
    if c <? half then c - half else c - half + 1.

  (** No code maps to 0: the sign mirror is virtual. *)
  Theorem signed_int_never_zero : forall c,
    signed_int c <> 0.
  Proof.
    intros c. unfold signed_int.
    destruct (Z.ltb_spec c half); lia.
  Qed.

  (** The two codes flanking the virtual sign mirror are -1 and +1. *)
  Theorem signed_int_flanking_mirror :
    signed_int (c_smallest_neg half) = -1 /\
    signed_int (c_smallest_pos half) = 1.
  Proof.
    unfold signed_int, c_smallest_neg, c_smallest_pos.
    split; [destruct (Z.ltb_spec (half - 1) half) | destruct (Z.ltb_spec half half)]; lia.
  Qed.

  (** Finite negative codes cover [-(half - 2), -1] bijectively. *)
  Theorem finite_neg_signed_range : forall c,
    is_finite_neg half c <-> -(half - 2) <= signed_int c <= -1.
  Proof.
    intros c. unfold is_finite_neg, signed_int.
    destruct (Z.ltb_spec c half); lia.
  Qed.

  (** Finite positive codes cover [1, half - 2] bijectively. *)
  Theorem finite_pos_signed_range : forall c,
    is_finite_pos half c <-> 1 <= signed_int c <= half - 2.
  Proof.
    intros c. unfold is_finite_pos, signed_int, full.
    destruct (Z.ltb_spec c half); lia.
  Qed.

  (** Inverse map from a nonzero signed integer in [-(half - 2), half - 2]
      back to its SBP code. *)
  Definition of_signed_int (k : Z) : Z :=
    if k <? 0 then k + half else k + half - 1.

  Theorem signed_int_roundtrip_neg : forall k,
    -(half - 2) <= k <= -1 ->
    is_finite_neg half (of_signed_int k) /\ signed_int (of_signed_int k) = k.
  Proof.
    intros k Hk. unfold of_signed_int, is_finite_neg, signed_int.
    destruct (Z.ltb_spec k 0); [| lia].
    destruct (Z.ltb_spec (k + half) half); lia.
  Qed.

  Theorem signed_int_roundtrip_pos : forall k,
    1 <= k <= half - 2 ->
    is_finite_pos half (of_signed_int k) /\ signed_int (of_signed_int k) = k.
  Proof.
    intros k Hk. unfold of_signed_int, is_finite_pos, signed_int, full.
    destruct (Z.ltb_spec k 0); [lia |].
    destruct (Z.ltb_spec (k + half - 1) half); lia.
  Qed.

  (** Total order of the full SBP line:
      0 (zero) < 1 (-inf) < finite negatives < finite positives
      < full - 2 (+inf) < full - 1 (NaN). *)
  Theorem sbp_line_full_order : forall cn cp,
    is_finite_neg half cn ->
    is_finite_pos half cp ->
    c_zero < c_neg_inf < cn /\
    cn <= c_smallest_neg half /\
    c_smallest_neg half < c_smallest_pos half /\
    c_smallest_pos half <= cp /\
    cp < c_pos_inf half < c_nan half.
  Proof.
    intros cn cp Hn Hp.
    unfold is_finite_neg, is_finite_pos, c_zero, c_neg_inf,
      c_smallest_neg, c_smallest_pos, c_pos_inf, c_nan, full in *.
    lia.
  Qed.

  (** One's-complement negation flips the signed integer exactly. *)
  Theorem signed_int_neg : forall c,
    is_finite_neg half c \/ is_finite_pos half c ->
    signed_int (sbp_neg half c) = - signed_int c.
  Proof.
    intros c [Hn | Hp].
    - assert (Hp' : is_finite_pos half (sbp_neg half c))
        by (apply neg_maps_neg_to_pos; assumption).
      pose proof (neg_off_sentinels half c) as Hoff.
      unfold is_finite_neg, is_finite_pos, c_zero, c_nan, full in *.
      rewrite Hoff by lia.
      unfold signed_int, full.
      destruct (Z.ltb_spec (2 * half - 1 - c) half);
      destruct (Z.ltb_spec c half); lia.
    - assert (Hn' : is_finite_neg half (sbp_neg half c))
        by (apply neg_maps_pos_to_neg; assumption).
      pose proof (neg_off_sentinels half c) as Hoff.
      unfold is_finite_neg, is_finite_pos, c_zero, c_nan, full in *.
      rewrite Hoff by lia.
      unfold signed_int, full.
      destruct (Z.ltb_spec (2 * half - 1 - c) half);
      destruct (Z.ltb_spec c half); lia.
  Qed.

  (** ======================================================================= *)
  (** 2. SORT: UNSIGNED CODE ORDER IS SIGNED INTEGER ORDER                    *)
  (** ======================================================================= *)

  Theorem signed_int_lt_iff : forall c1 c2,
    c1 < c2 <-> signed_int c1 < signed_int c2.
  Proof.
    intros c1 c2. unfold signed_int.
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half); lia.
  Qed.

  Theorem signed_int_le_iff : forall c1 c2,
    c1 <= c2 <-> signed_int c1 <= signed_int c2.
  Proof.
    intros c1 c2. unfold signed_int.
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half); lia.
  Qed.

  Theorem signed_int_min : forall c1 c2,
    signed_int (Z.min c1 c2) = Z.min (signed_int c1) (signed_int c2).
  Proof.
    intros c1 c2. unfold signed_int.
    destruct (Z.min_spec c1 c2) as [[Hlt ->] | [Hle ->]];
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half); lia.
  Qed.

  Theorem signed_int_max : forall c1 c2,
    signed_int (Z.max c1 c2) = Z.max (signed_int c1) (signed_int c2).
  Proof.
    intros c1 c2. unfold signed_int.
    destruct (Z.max_spec c1 c2) as [[Hlt ->] | [Hle ->]];
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half); lia.
  Qed.

  Fixpoint sorted_Z (l : list Z) : Prop :=
    match l with
    | [] => True
    | [_] => True
    | x :: (y :: _) as t => x <= y /\ sorted_Z t
    end.

  Theorem sorted_codes_iff_sorted_signed : forall l,
    sorted_Z l <-> sorted_Z (List.map signed_int l).
  Proof.
    induction l as [| x [| y t] IH]; simpl in *; try tauto.
    rewrite <- signed_int_le_iff, IH. tauto.
  Qed.

  (** ======================================================================= *)
  (** 3. SEARCH: INJECTIVITY AND BINARY SEARCH SOUNDNESS                      *)
  (** ======================================================================= *)

  Theorem signed_int_eq_iff : forall c1 c2,
    c1 = c2 <-> signed_int c1 = signed_int c2.
  Proof.
    intros c1 c2. unfold signed_int.
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half); lia.
  Qed.

  Theorem midpoint_preserves_signed_order : forall lo hi,
    lo <= hi ->
    let mid := (lo + hi) / 2 in
    lo <= mid <= hi /\
    signed_int lo <= signed_int mid <= signed_int hi.
  Proof.
    intros lo hi Hle mid.
    assert (Hmid : lo <= mid <= hi) by
      (unfold mid;
       pose proof (Z.div_mod (lo + hi) 2 ltac:(lia));
       pose proof (Z.mod_pos_bound (lo + hi) 2 ltac:(lia));
       lia).
    split; [exact Hmid |].
    rewrite <- !signed_int_le_iff; exact Hmid.
  Qed.

  Theorem bsearch_partition_sound : forall target mid,
    (target <=? mid) = true <-> signed_int target <= signed_int mid.
  Proof.
    intros target mid.
    rewrite Z.leb_le. apply signed_int_le_iff.
  Qed.

  (** ======================================================================= *)
  (** 4. ARITHMETIC: DIRECT INTEGER DIFFERENCES AND BIASED ADDITION           *)
  (** ======================================================================= *)

  (** On the same side of the virtual mirror, raw difference is exact signed
      integer difference with no bias adjustment. *)
  Theorem signed_int_diff_same_side : forall c1 c2,
    ((c1 < half /\ c2 < half) \/ (half <= c1 /\ half <= c2)) ->
    c1 - c2 = signed_int c1 - signed_int c2.
  Proof.
    intros c1 c2 [[H1 H2] | [H1 H2]]; unfold signed_int;
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half); lia.
  Qed.

  (** Crossing the mirror adds a 1-code gap for the virtual 0. *)
  Theorem signed_int_diff_cross_side : forall cn cp,
    cn < half -> half <= cp ->
    signed_int cp - signed_int cn = cp - cn + 1.
  Proof.
    intros cn cp Hn Hp. unfold signed_int.
    destruct (Z.ltb_spec cn half), (Z.ltb_spec cp half); lia.
  Qed.

  (** Addition on the negative side (flank half): exact sum. *)
  Theorem signed_int_add_neg_side : forall c1 c2,
    c1 < half -> c2 < half -> c1 + c2 - half < half ->
    signed_int (c1 + c2 - half) = signed_int c1 + signed_int c2.
  Proof.
    intros c1 c2 H1 H2 Hsum. unfold signed_int.
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half),
             (Z.ltb_spec (c1 + c2 - half) half); lia.
  Qed.

  (** Addition on the positive side (flank half - 1): exact sum. *)
  Theorem signed_int_add_pos_side : forall c1 c2,
    half <= c1 -> half <= c2 -> half <= c1 + c2 - (half - 1) ->
    signed_int (c1 + c2 - (half - 1)) = signed_int c1 + signed_int c2.
  Proof.
    intros c1 c2 H1 H2 Hsum. unfold signed_int.
    destruct (Z.ltb_spec c1 half), (Z.ltb_spec c2 half),
             (Z.ltb_spec (c1 + c2 - (half - 1)) half); lia.
  Qed.

  (** Successor step: +1 in code is +1 in signed_int everywhere except at the
      virtual mirror (-1 -> +1). *)
  Theorem signed_int_succ_same_side : forall c,
    c <> c_smallest_neg half ->
    signed_int (c + 1) = signed_int c + 1.
  Proof.
    intros c Hne. unfold c_smallest_neg, signed_int in *.
    destruct (Z.ltb_spec c half), (Z.ltb_spec (c + 1) half); lia.
  Qed.

  Theorem signed_int_succ_across_mirror :
    signed_int (c_smallest_neg half + 1) = signed_int (c_smallest_pos half) /\
    signed_int (c_smallest_neg half) = -1 /\
    signed_int (c_smallest_pos half) = 1.
  Proof.
    unfold c_smallest_neg, c_smallest_pos, signed_int.
    destruct (Z.ltb_spec (half - 1 + 1) half),
             (Z.ltb_spec (half - 1) half),
             (Z.ltb_spec half half); lia.
  Qed.

  (** ======================================================================= *)
  (** 5. REVERSE BINARY GRAY CODE AT INTEGER POSITIONS                        *)
  (** ======================================================================= *)

  Definition gray_encode (n : Z) : Z :=
    Z.lxor n (Z.shiftr n 1).

  (** Positive-side Gray code at integer position +(n + 1) and negative-side
      reverse binary Gray code at integer position -(n + 1). *)
  Definition gray_pos (n : Z) : Z := half + gray_encode n.
  Definition gray_neg (n : Z) : Z := (half - 1) - gray_encode n.

  (** Reverse binary Gray code on the negative half is the exact complement
      reflection of the positive-side Gray code across the virtual mirror. *)
  Theorem gray_neg_is_complement_of_pos : forall n,
    full half - 1 - gray_pos n = gray_neg n.
  Proof.
    intros n. unfold gray_pos, gray_neg, full. ring.
  Qed.

  (** At the virtual mirror (n = 0), gray_neg 0 and gray_pos 0 flank it as
      -1 and +1. *)
  Theorem gray_flanking_mirror :
    gray_neg 0 = c_smallest_neg half /\
    gray_pos 0 = c_smallest_pos half /\
    signed_int (gray_neg 0) = -1 /\
    signed_int (gray_pos 0) = 1.
  Proof.
    unfold gray_neg, gray_pos, gray_encode, c_smallest_neg, c_smallest_pos.
    change (Z.lxor 0 (Z.shiftr 0 1)) with 0.
    pose proof signed_int_flanking_mirror as [Hneg Hpos].
    unfold c_smallest_neg, c_smallest_pos in Hneg, Hpos.
    repeat split; try lia; [|].
    - replace (half - 1 - 0) with (half - 1) by lia. exact Hneg.
    - replace (half + 0) with half by lia. exact Hpos.
  Qed.

  (** Helper: gray_encode n < 2^k whenever 0 <= n < 2^k. *)
  Lemma gray_encode_bound : forall k n,
    0 <= k -> 0 <= n < 2 ^ k ->
    0 <= gray_encode n < 2 ^ k.
  Proof.
    intros k n Hk [Hn0 Hnk]. unfold gray_encode.
    assert (Hshr : 0 <= Z.shiftr n 1 < 2 ^ k).
    { split; [apply Z.shiftr_nonneg; exact Hn0 |].
      rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 1) with 2.
      pose proof (Z.div_mod n 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound n 2 ltac:(lia)). lia. }
    split.
    - rewrite Z.lxor_nonneg. split; intros _; lia.
    - destruct (Z.eq_dec (Z.lxor n (Z.shiftr n 1)) 0) as [Hz | Hnz].
      + rewrite Hz. apply Z.pow_pos_nonneg; lia.
      + assert (Hk1 : 1 <= k) by (destruct (Z.eq_dec k 0); [subst; change (2 ^ 0) with 1 in Hnk; assert (n = 0) by lia; subst; contradiction | lia]).
        apply Z.log2_lt_cancel.
        eapply Z.le_lt_trans; [apply Z.log2_lxor; lia |].
        rewrite Z.log2_pow2 by lia.
        apply Z.max_lub_lt.
        * destruct (Z.eq_dec n 0); [subst; simpl; lia | apply Z.log2_lt_pow2; lia].
        * destruct (Z.eq_dec (Z.shiftr n 1) 0) as [Hs0 | Hs0];
            [rewrite Hs0; simpl; lia | apply Z.log2_lt_pow2; lia].
  Qed.

  (** For W-bit words (half = 2^(W-1)), gray_pos n and gray_neg n stay in their
      respective halves for 0 <= n < half. *)
  Theorem gray_pos_neg_in_halves : forall W n,
    2 <= W ->
    half = 2 ^ (W - 1) ->
    0 <= n < half ->
    half <= gray_pos n < full half /\
    0 <= gray_neg n < half.
  Proof.
    intros W n HW Hhalf Hn.
    assert (Hb : 0 <= gray_encode n < half).
    { rewrite Hhalf in *. apply gray_encode_bound; [lia | exact Hn]. }
    unfold gray_pos, gray_neg, full. lia.
  Qed.

  (** Key 1-bit adjacency theorem for binary Gray code:
      for every n >= 0, gray_encode n and gray_encode (n + 1) differ in
      exactly one bit (their XOR is a power of 2, i.e., d <> 0 and d & (d-1) = 0). *)
  Theorem gray_encode_1bit_step : forall n,
    0 <= n ->
    let d := Z.lxor (gray_encode n) (gray_encode (n + 1)) in
    d <> 0 /\ Z.land d (d - 1) = 0.
  Proof.
    intros n Hn.
    assert (Hpow : forall m, 0 <= m ->
      exists k, 0 <= k /\ Z.lxor (gray_encode m) (gray_encode (m + 1)) = 2 ^ k).
    { intro m. induction m using (well_founded_induction (Z.lt_wf 0)).
      intros Hm.
      destruct (Z.even m) eqn:Hev.
      - (* m = 2*q: m+1 = 2*q + 1, so shiftr m 1 = shiftr (m+1) 1, XOR = 1 = 2^0 *)
        exists 0. split; [lia |].
        apply Z.bits_inj. intro i.
        destruct (Z.ltb_spec i 0) as [Hi | Hi].
        + rewrite !Z.testbit_neg_r by lia. reflexivity.
        + unfold gray_encode.
          rewrite !Z.lxor_spec, !Z.shiftr_spec by lia.
          rewrite (Z.even_spec) in Hev. destruct Hev as [q Hq]. subst m.
          destruct (Z.eq_dec i 0) as [-> | Hi0].
          * change (Z.testbit (2 ^ 0) 0) with true.
            rewrite !Z.add_0_l.
            rewrite Z.testbit_odd_0, Z.testbit_even_0.
            replace (Z.testbit (2 * q) 1) with (Z.testbit ((2 * q) / 2) 0)
              by (rewrite Z.div2_bits by lia; reflexivity).
            replace (Z.testbit (2 * q + 1) 1) with (Z.testbit ((2 * q + 1) / 2) 0)
              by (rewrite Z.div2_bits by lia; reflexivity).
            replace ((2 * q) / 2) with q by (rewrite Z.mul_comm, Z.div_mul; lia).
            replace ((2 * q + 1) / 2) with q
              by (rewrite Z.add_comm, Z.mul_comm, Z.div_add; [| lia]; simpl; lia).
            destruct (Z.testbit q 0); reflexivity.
          * rewrite Z.pow2_bits_false by lia.
            assert (Heq_m : Z.testbit (2 * q) i = Z.testbit (2 * q + 1) i).
            { replace i with (Z.succ (i - 1)) by lia.
              rewrite <- !Z.div2_bits by lia.
              replace ((2 * q) / 2) with q by (rewrite Z.mul_comm, Z.div_mul; lia).
              replace ((2 * q + 1) / 2) with q
                by (rewrite Z.add_comm, Z.mul_comm, Z.div_add; [| lia]; simpl; lia).
              reflexivity. }
            assert (Heq_s : Z.testbit (2 * q) (i + 1) = Z.testbit (2 * q + 1) (i + 1)).
            { replace (i + 1) with (Z.succ i) by lia.
              rewrite <- !Z.div2_bits by lia.
              replace ((2 * q) / 2) with q by (rewrite Z.mul_comm, Z.div_mul; lia).
              replace ((2 * q + 1) / 2) with q
                by (rewrite Z.add_comm, Z.mul_comm, Z.div_add; [| lia]; simpl; lia).
              reflexivity. }
            rewrite Heq_m, Heq_s.
            destruct (Z.testbit (2 * q + 1) i), (Z.testbit (2 * q + 1) (i + 1)); reflexivity.
      - (* m = 2*q + 1: step reduces to q -> q + 1 shifted left by 1 *)
        assert (Hodd : Z.odd m = true) by (rewrite <- Z.negb_even, Hev; reflexivity).
        apply Z.odd_spec in Hodd. destruct Hodd as [q Hq]. subst m.
        assert (Hq0 : 0 <= q) by lia.
        destruct (H q ltac:(lia) Hq0) as [k [Hk Hrec]].
        exists (k + 1). split; [lia |].
        apply Z.bits_inj. intro i.
        destruct (Z.ltb_spec i 0) as [Hi | Hi].
        + rewrite !Z.testbit_neg_r by lia. reflexivity.
        + destruct (Z.eq_dec i 0) as [-> | Hi0].
          * unfold gray_encode.
            rewrite !Z.lxor_spec, !Z.shiftr_spec by lia.
            change (0 + 1) with 1.
            replace (2 * q + 1 + 1) with (2 * (q + 1)) by lia.
            rewrite Z.testbit_odd_0, Z.testbit_even_0.
            replace (Z.testbit (2 * q + 1) 1) with (Z.testbit ((2 * q + 1) / 2) 0)
              by (rewrite Z.div2_bits by lia; reflexivity).
            replace (Z.testbit (2 * (q + 1)) 1) with (Z.testbit ((2 * (q + 1)) / 2) 0)
              by (rewrite Z.div2_bits by lia; reflexivity).
            replace ((2 * q + 1) / 2) with q
              by (rewrite Z.add_comm, Z.mul_comm, Z.div_add; [| lia]; simpl; lia).
            replace ((2 * (q + 1)) / 2) with (q + 1)
              by (rewrite Z.mul_comm, Z.div_mul; lia).
            rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
            rewrite (Z.mul_comm (2 ^ k) 2), Z.testbit_even_0.
            assert (Hbq : Z.testbit (q + 1) 0 = negb (Z.testbit q 0)).
            { rewrite !Z.bit0_odd, Z.odd_add, Z.odd_1.
              destruct (Z.odd q); reflexivity. }
            rewrite Hbq. destruct (Z.testbit q 0); reflexivity.
          * unfold gray_encode.
            rewrite !Z.lxor_spec, !Z.shiftr_spec by lia.
            assert (Hm1 : Z.testbit (2 * q + 1) i = Z.testbit q (i - 1)).
            { replace (Z.testbit (2 * q + 1) i) with (Z.testbit (2 * q + 1) (Z.succ (i - 1)))
                by (f_equal; lia).
              rewrite <- Z.div2_bits by lia.
              replace ((2 * q + 1) / 2) with q
                by (rewrite Z.add_comm, Z.mul_comm, Z.div_add; [| lia]; simpl; lia).
              reflexivity. }
            assert (Hm2 : Z.testbit (2 * q + 1 + 1) i = Z.testbit (q + 1) (i - 1)).
            { replace (2 * q + 1 + 1) with (2 * (q + 1)) by lia.
              replace (Z.testbit (2 * (q + 1)) i) with (Z.testbit (2 * (q + 1)) (Z.succ (i - 1)))
                by (f_equal; lia).
              rewrite <- Z.div2_bits by lia.
              replace ((2 * (q + 1)) / 2) with (q + 1)
                by (rewrite Z.mul_comm, Z.div_mul; lia).
              reflexivity. }
            assert (Hs1 : Z.testbit (2 * q + 1) (i + 1) = Z.testbit q i).
            { replace (i + 1) with (Z.succ i) by lia.
              rewrite <- Z.div2_bits by lia.
              replace ((2 * q + 1) / 2) with q
                by (rewrite Z.add_comm, Z.mul_comm, Z.div_add; [| lia]; simpl; lia).
              reflexivity. }
            assert (Hs2 : Z.testbit (2 * q + 1 + 1) (i + 1) = Z.testbit (q + 1) i).
            { replace (2 * q + 1 + 1) with (2 * (q + 1)) by lia.
              replace (i + 1) with (Z.succ i) by lia.
              rewrite <- Z.div2_bits by lia.
              replace ((2 * (q + 1)) / 2) with (q + 1)
                by (rewrite Z.mul_comm, Z.div_mul; lia).
              reflexivity. }
            rewrite Hm1, Hm2, Hs1, Hs2.
            assert (Hbit : Z.testbit (Z.lxor (gray_encode q) (gray_encode (q + 1))) (i - 1)
                         = Z.testbit (2 ^ k) (i - 1))
              by (rewrite Hrec; reflexivity).
            unfold gray_encode in Hbit.
            rewrite !Z.lxor_spec, !Z.shiftr_spec in Hbit by lia.
            replace (i - 1 + 1) with i in Hbit by lia.
            rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
            replace (Z.testbit (2 ^ k * 2) i) with (Z.testbit (2 ^ k * 2) (Z.succ (i - 1)))
              by (f_equal; lia).
            rewrite <- Z.div2_bits by lia.
            replace ((2 ^ k * 2) / 2) with (2 ^ k)
              by (rewrite Z.div_mul; lia).
            rewrite <- Hbit.
            destruct (Z.testbit q (i - 1)), (Z.testbit q i),
                     (Z.testbit (q + 1) (i - 1)), (Z.testbit (q + 1) i); reflexivity.
    }
    destruct (Hpow n Hn) as [k [Hk Heq]].
    intro d. unfold d. rewrite Heq.
    split.
    - pose proof (Z.pow_pos_nonneg 2 k ltac:(lia)). lia.
    - replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; reflexivity).
      apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi].
      + rewrite !Z.testbit_neg_r by lia. reflexivity.
      + rewrite Z.land_spec, Z.testbit_0_l.
        destruct (Z.ltb_spec i k) as [Hik | Hik].
        * rewrite Z.pow2_bits_false; [reflexivity | lia].
        * rewrite Z.ones_spec_high by lia. destruct (Z.testbit (2 ^ k) i); reflexivity.
  Qed.

  Lemma add_pow2_is_lxor : forall k x,
    0 <= k -> 0 <= x < 2 ^ k ->
    2 ^ k + x = Z.lxor (2 ^ k) x.
  Proof.
    intros k x Hk [Hx0 Hxk].
    apply Z.add_nocarry_lxor.
    apply Z.bits_inj. intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.land_spec, Z.testbit_0_l.
    destruct (Z.eq_dec i k) as [-> | Hik].
    - assert (Z.testbit x k = false).
      { destruct (Z.eq_dec x 0); [subst; apply Z.testbit_0_l |].
        apply Z.bits_above_log2; [lia | apply Z.log2_lt_pow2; lia]. }
      rewrite H. destruct (Z.testbit (2 ^ k) k); reflexivity.
    - rewrite Z.pow2_bits_false by lia. reflexivity.
  Qed.

  Lemma ones_sub_is_lxor : forall k x,
    0 <= k -> 0 <= x < 2 ^ k ->
    (2 ^ k - 1) - x = Z.lxor (2 ^ k - 1) x.
  Proof.
    intros k x Hk [Hx0 Hxk].
    replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; reflexivity).
    assert (Hnc : Z.land (Z.lxor (Z.ones k) x) x = 0).
    { apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, Z.lxor_spec, Z.testbit_0_l.
      destruct (Z.ltb_spec i k) as [Hik | Hik].
      - rewrite Z.ones_spec_low by lia. destruct (Z.testbit x i); reflexivity.
      - assert (Hxhi : Z.testbit x i = false).
        { destruct (Z.eq_dec x 0); [subst; apply Z.testbit_0_l |].
          apply Z.bits_above_log2; [lia |].
          apply Z.lt_le_trans with k; [apply Z.log2_lt_pow2; lia | lia]. }
        rewrite Hxhi. destruct (Z.testbit (Z.ones k) i); reflexivity. }
    pose proof (Z.add_nocarry_lxor (Z.lxor (Z.ones k) x) x Hnc) as Hadd.
    rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r in Hadd.
    lia.
  Qed.

  (** Positive-side Gray code changes 1 bit per integer step. *)
  Theorem gray_pos_1bit_step : forall W n,
    2 <= W ->
    half = 2 ^ (W - 1) ->
    0 <= n -> n + 1 < half ->
    let d := Z.lxor (gray_pos n) (gray_pos (n + 1)) in
    d <> 0 /\ Z.land d (d - 1) = 0.
  Proof.
    intros W n HW Hhalf Hn Hn1.
    assert (Hb0 : 0 <= gray_encode n < half)
      by (rewrite Hhalf in *; apply gray_encode_bound; lia).
    assert (Hb1 : 0 <= gray_encode (n + 1) < half)
      by (rewrite Hhalf in *; apply gray_encode_bound; lia).
    intro d. unfold d, gray_pos.
    rewrite Hhalf in *.
    rewrite !add_pow2_is_lxor by lia.
    replace (Z.lxor (Z.lxor (2 ^ (W - 1)) (gray_encode n))
                    (Z.lxor (2 ^ (W - 1)) (gray_encode (n + 1))))
      with (Z.lxor (gray_encode n) (gray_encode (n + 1)))
      by (apply Z.bits_inj; intro i; rewrite !Z.lxor_spec;
          destruct (Z.testbit (2 ^ (W - 1)) i),
                   (Z.testbit (gray_encode n) i),
                   (Z.testbit (gray_encode (n + 1)) i); reflexivity).
    apply gray_encode_1bit_step; exact Hn.
  Qed.

  (** Reverse binary Gray code on the negative half changes 1 bit per integer
      step, mirroring the positive half exactly. *)
  Theorem gray_neg_1bit_step : forall W n,
    2 <= W ->
    half = 2 ^ (W - 1) ->
    0 <= n -> n + 1 < half ->
    let d := Z.lxor (gray_neg n) (gray_neg (n + 1)) in
    d <> 0 /\ Z.land d (d - 1) = 0.
  Proof.
    intros W n HW Hhalf Hn Hn1.
    assert (Hb0 : 0 <= gray_encode n < half)
      by (rewrite Hhalf in *; apply gray_encode_bound; lia).
    assert (Hb1 : 0 <= gray_encode (n + 1) < half)
      by (rewrite Hhalf in *; apply gray_encode_bound; lia).
    intro d. unfold d, gray_neg.
    rewrite Hhalf in *.
    rewrite !ones_sub_is_lxor by lia.
    replace (Z.lxor (Z.lxor (2 ^ (W - 1) - 1) (gray_encode n))
                    (Z.lxor (2 ^ (W - 1) - 1) (gray_encode (n + 1))))
      with (Z.lxor (gray_encode n) (gray_encode (n + 1)))
      by (apply Z.bits_inj; intro i; rewrite !Z.lxor_spec;
          destruct (Z.testbit (2 ^ (W - 1) - 1) i),
                   (Z.testbit (gray_encode n) i),
                   (Z.testbit (gray_encode (n + 1)) i); reflexivity).
    apply gray_encode_1bit_step; exact Hn.
  Qed.

End SignedIntegerLine.
