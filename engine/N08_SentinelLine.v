(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N08_SentinelLine.v — The 1D Sentinel-Only SBP Number Line L_sent.
    The minimal 2-bit SBP number line (W = 2, half = 2, full = 4) containing
    ZERO finite codes and 100% pure sentinels:

      0  (00)  s_zero     unsigned zero sentinel
      1  (01)  s_neg_inf  negative infinity (-inf)
      --       virtual mirror at 1.5 (MSB flip)
      2  (10)  s_pos_inf  positive infinity (+inf)
      3  (11)  s_nan      unsigned NaN sentinel

    Completes the N01–N08 family of individual 1D SBP number lines by giving
    the 4 reserved boundary sentinels their own standalone algebraic line:

      1. 2-Bit Sentinel-Only Topology & Virtual Mirror (Section 1):
         - Exact state accounting: 4 sentinels + 0 finite negatives + 0 finite positives = 4.
         - Virtual mirror at 3/2: `disp2 2 s` is always odd (`-3, -1, +1, +3`).
         - Klein four-group (`not_sign 2`, `not_mult 2`, `not_msb 2`) acts
           simply transitively on `{0, -inf, +inf, NaN}`:
             * `not_sign 2`: `0 <-> NaN`, `-inf <-> +inf`
             * `not_mult 2`: `0 <-> -inf`, `+inf <-> NaN`
             * `not_msb  2`: `0 <-> +inf`, `-inf <-> NaN`

      2. Complete Sentinel Arithmetic Algebra (Section 2):
         - Guarded negation `sent_neg`: fixes `0` and `NaN`, swaps `-inf <-> +inf`.
         - Sentinel addition `sent_add`: commutative AND associative on all 64
           triples, `0` is identity on `{0, -inf, +inf}`, `NaN` absorbs,
           `+inf + -inf = NaN`, and `sent_neg` is an additive automorphism!
         - Sentinel multiplication `sent_mul`: commutative AND associative on
           all 64 triples, `0 * (±inf) = NaN`, `(±inf) * (±inf)` obeys sign-XOR,
           `NaN` absorbs, and `sent_neg (sent_mul a b) = sent_mul (sent_neg a) b`!
         - Sentinel reciprocal `sent_recip`: `0 |-> +inf`, `±inf |-> 0`, `NaN |-> NaN`.

      3. Universal Width Embedding & Projection (Section 3):
         - `sent_embed H` / `sent_project H` form an exact order-preserving
           bijection between `L_sent` (`0..3`) and the 4 sentinels of ANY
           W-bit SBP line (`W >= 3`, `H = 2^(W-1)`), intertwining BOTH guarded
           `sbp_neg H` and pure bitwise `sbp_not W`!

      4. 2-Bit Gray Sentinel Line & Continuous Embedding (Section 4):
         - Gray codes `{00, 01, 11, 10}` have 1-bit cyclic adjacency around all
           4 sentinels (`gray_circle_1bit_step`), and `not_sign 2` is a 1-bit MSB flip.
         - `embed_u 2` embeds `{0, -inf, +inf, NaN}` symmetrically at `{1/8, 3/8, 5/8, 7/8}`
           in `(0, 1)`, intertwining `not_sign 2` with `u_not_sign`.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        N01_SignMirrorLine N04_GrayLine N05_ContinuousLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. THE 2-BIT SENTINEL-ONLY NUMBER LINE (W = 2, HALF = 2, FULL = 4)        *)
(** ========================================================================= *)

Definition W_sent    : Z := 2.
Definition H_sent    : Z := 2.
Definition F_sent    : Z := 4.

Definition s_zero    : Z := 0.
Definition s_neg_inf : Z := 1.
Definition s_pos_inf : Z := 2.
Definition s_nan     : Z := 3.

Definition is_sent_code (s : Z) : Prop := 0 <= s < F_sent.

Theorem sent_line_all_sentinels : forall s,
  is_sent_code s <->
  (s = s_zero \/ s = s_neg_inf \/ s = s_pos_inf \/ s = s_nan).
Proof.
  intros s. unfold is_sent_code, F_sent, s_zero, s_neg_inf, s_pos_inf, s_nan. lia.
Qed.

Theorem sent_line_zero_finite_states :
  let finite_neg := (H_sent - 1) - 2 + 1 in
  let finite_pos := (F_sent - 3) - H_sent + 1 in
  finite_neg = 0 /\ finite_pos = 0 /\ 4 + finite_neg + finite_pos = F_sent.
Proof. unfold H_sent, F_sent. repeat split; lia. Qed.

Theorem sent_line_mirror_virtual : forall s,
  disp2 H_sent s <> 0 /\
  Z.odd (disp2 H_sent s) = true /\
  disp2 H_sent s_zero = -3 /\
  disp2 H_sent s_neg_inf = -1 /\
  disp2 H_sent s_pos_inf = 1 /\
  disp2 H_sent s_nan = 3.
Proof.
  intros s. unfold disp2, full, H_sent, s_zero, s_neg_inf, s_pos_inf, s_nan.
  assert (Es : 2 * s - (2 * 2 - 1) = 2 * (s - 2) + 1) by ring.
  repeat split; try lia.
  rewrite Es, Z.odd_add, Z.odd_mul. reflexivity.
Qed.

(** Klein Four-Group (`not_sign 2`, `not_mult 2`, `not_msb 2`) on the 4 sentinels: *)
Theorem sent_klein_four_action :
  (not_sign 2 s_zero = s_nan /\ not_sign 2 s_neg_inf = s_pos_inf /\
   not_sign 2 s_pos_inf = s_neg_inf /\ not_sign 2 s_nan = s_zero) /\
  (not_mult 2 s_zero = s_neg_inf /\ not_mult 2 s_neg_inf = s_zero /\
   not_mult 2 s_pos_inf = s_nan /\ not_mult 2 s_nan = s_pos_inf) /\
  (not_msb 2 s_zero = s_pos_inf /\ not_msb 2 s_neg_inf = s_nan /\
   not_msb 2 s_pos_inf = s_zero /\ not_msb 2 s_nan = s_neg_inf).
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem sent_klein_four_transitive : forall s t,
  is_sent_code s -> is_sent_code t ->
  exists m1 m0 : bool, line_not_group 2 m1 m0 s = t.
Proof.
  intros s t Hs Ht.
  apply sent_line_all_sentinels in Hs.
  apply sent_line_all_sentinels in Ht.
  destruct Hs as [-> | [-> | [-> | ->]]];
  destruct Ht as [-> | [-> | [-> | ->]]].
  all: first [ exists false, false; vm_compute; reflexivity
             | exists false, true;  vm_compute; reflexivity
             | exists true,  false; vm_compute; reflexivity
             | exists true,  true;  vm_compute; reflexivity ].
Qed.

(** ========================================================================= *)
(** 2. COMPLETE SENTINEL ARITHMETIC ALGEBRA (NEG, ADD, MUL, RECIP)            *)
(** ========================================================================= *)

Definition sent_neg (s : Z) : Z :=
  if s =? s_neg_inf then s_pos_inf
  else if s =? s_pos_inf then s_neg_inf
  else s.

Definition sent_add (a b : Z) : Z :=
  if (a =? s_nan) || (b =? s_nan) then s_nan
  else if a =? s_zero then b
  else if b =? s_zero then a
  else if a =? b then a
  else s_nan.

Definition sent_mul (a b : Z) : Z :=
  if (a =? s_nan) || (b =? s_nan) then s_nan
  else if (a =? s_zero) && (b =? s_zero) then s_zero
  else if (a =? s_zero) || (b =? s_zero) then s_nan
  else if a =? b then s_pos_inf
  else s_neg_inf.

Definition sent_recip (s : Z) : Z :=
  if s =? s_zero then s_pos_inf
  else if (s =? s_neg_inf) || (s =? s_pos_inf) then s_zero
  else s_nan.

Ltac destruct_sent s H :=
  apply sent_line_all_sentinels in H;
  destruct H as [-> | [-> | [-> | ->]]].

Theorem sent_neg_laws : forall s,
  is_sent_code s ->
  is_sent_code (sent_neg s) /\
  sent_neg (sent_neg s) = s /\
  sent_neg s_zero = s_zero /\
  sent_neg s_nan = s_nan /\
  sent_neg s_neg_inf = s_pos_inf /\
  sent_neg s_pos_inf = s_neg_inf.
Proof.
  intros s Hs. destruct_sent s Hs; unfold is_sent_code, F_sent; repeat split; vm_compute; first [reflexivity | discriminate].
Qed.

(** Sentinel Addition: commutative, associative, 0-identity, NaN-absorbing,
    indeterminate `+inf + -inf = NaN`, and `sent_neg` is an automorphism! *)
Theorem sent_add_algebra : forall a b c,
  is_sent_code a -> is_sent_code b -> is_sent_code c ->
  is_sent_code (sent_add a b) /\
  sent_add a b = sent_add b a /\
  sent_add (sent_add a b) c = sent_add a (sent_add b c) /\
  sent_add s_zero a = a /\
  sent_add s_nan a = s_nan /\
  sent_add s_pos_inf s_neg_inf = s_nan /\
  sent_neg (sent_add a b) = sent_add (sent_neg a) (sent_neg b).
Proof.
  intros a b c Ha Hb Hc.
  destruct_sent a Ha; destruct_sent b Hb; destruct_sent c Hc;
  unfold is_sent_code, F_sent; repeat split; vm_compute; first [reflexivity | discriminate].
Qed.

(** Sentinel Multiplication: commutative, associative, `0 * (±inf) = NaN`,
    `NaN`-absorbing, sign-XOR on infinities, and `sent_neg` homogeneity! *)
Theorem sent_mul_algebra : forall a b c,
  is_sent_code a -> is_sent_code b -> is_sent_code c ->
  is_sent_code (sent_mul a b) /\
  sent_mul a b = sent_mul b a /\
  sent_mul (sent_mul a b) c = sent_mul a (sent_mul b c) /\
  sent_mul s_nan a = s_nan /\
  sent_mul s_zero s_pos_inf = s_nan /\
  sent_mul s_zero s_neg_inf = s_nan /\
  sent_mul s_pos_inf s_pos_inf = s_pos_inf /\
  sent_mul s_neg_inf s_neg_inf = s_pos_inf /\
  sent_mul s_pos_inf s_neg_inf = s_neg_inf /\
  sent_neg (sent_mul a b) = sent_mul (sent_neg a) b.
Proof.
  intros a b c Ha Hb Hc.
  destruct_sent a Ha; destruct_sent b Hb; destruct_sent c Hc;
  unfold is_sent_code, F_sent; repeat split; vm_compute; first [reflexivity | discriminate].
Qed.

Theorem sent_recip_laws : forall s,
  is_sent_code s ->
  is_sent_code (sent_recip s) /\
  sent_recip s_zero = s_pos_inf /\
  sent_recip s_pos_inf = s_zero /\
  sent_recip s_neg_inf = s_zero /\
  sent_recip s_nan = s_nan.
Proof.
  intros s Hs. destruct_sent s Hs; unfold is_sent_code, F_sent; repeat split; vm_compute; first [reflexivity | discriminate].
Qed.

(** ========================================================================= *)
(** 3. UNIVERSAL WIDTH EMBEDDING & PROJECTION TO ANY W-BIT SBP NUMBER LINE    *)
(** ========================================================================= *)

Section SentinelEmbedding.

  Variables W H : Z.
  Hypothesis HW : 3 <= W.
  Hypothesis HH : H = 2 ^ (W - 1).

  Lemma H_ge_4_sent : 4 <= H.
  Proof using HW HH.
    rewrite HH. change 4 with (2 ^ 2). apply Z.pow_le_mono_r; lia.
  Qed.

  Lemma full_H_is_pow2_sent : full H = 2 ^ W.
  Proof using HW HH.
    unfold full. rewrite HH.
    replace W with (Z.succ (W - 1)) at 2 by lia.
    rewrite Z.pow_succ_r by lia. ring.
  Qed.

  Definition sent_embed (s : Z) : Z :=
    if s =? s_zero then c_zero
    else if s =? s_neg_inf then c_neg_inf
    else if s =? s_pos_inf then c_pos_inf H
    else c_nan H.

  Definition sent_project (c : Z) : option Z :=
    if c =? c_zero then Some s_zero
    else if c =? c_neg_inf then Some s_neg_inf
    else if c =? c_pos_inf H then Some s_pos_inf
    else if c =? c_nan H then Some s_nan
    else None.

  (** Exact bijection between `L_sent` and the 4 sentinels of any W-bit line! *)
  Theorem sent_embed_project_bijection : forall s c,
    is_sent_code s ->
    is_sentinel H (sent_embed s) /\
    sent_project (sent_embed s) = Some s /\
    (is_sentinel H c -> exists s0, is_sent_code s0 /\ sent_project c = Some s0 /\ sent_embed s0 = c) /\
    (is_finite_line H c -> sent_project c = None).
  Proof.
    intros s c Hs.
    pose proof H_ge_4_sent as H4.
    repeat split.
    - destruct_sent s Hs; unfold sent_embed, is_sentinel; simpl; tauto.
    - destruct_sent s Hs;
      unfold sent_embed, s_zero, s_neg_inf, s_pos_inf, s_nan; cbn [Z.eqb Pos.eqb];
      unfold sent_project, s_zero, s_neg_inf, s_pos_inf, s_nan,
             c_zero, c_neg_inf, c_pos_inf, c_nan, full;
      repeat match goal with
      | |- context [?x =? ?y] => destruct (Z.eqb_spec x y); try lia
      end; reflexivity.
    - intros [-> | [-> | [-> | ->]]];
      [ exists s_zero | exists s_neg_inf | exists s_pos_inf | exists s_nan ];
      unfold is_sent_code, F_sent, sent_project, sent_embed,
             s_zero, s_neg_inf, s_pos_inf, s_nan,
             c_zero, c_neg_inf, c_pos_inf, c_nan, full;
      repeat split; try lia;
      repeat match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y); try lia end; reflexivity.
    - intros Hfin. apply (proj1 (is_finite_line_bounds H c H4)) in Hfin.
      unfold sent_project, c_zero, c_neg_inf, c_pos_inf, c_nan, full in *.
      repeat match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y); try lia end; reflexivity.
  Qed.

  (** Order preservation & exact intertwining with BOTH `sbp_neg` and `sbp_not`! *)
  Theorem sent_embed_order_and_symmetries : forall s1 s2,
    is_sent_code s1 -> is_sent_code s2 ->
    (s1 < s2 -> sent_embed s1 < sent_embed s2) /\
    sbp_neg H (sent_embed s1) = sent_embed (sent_neg s1) /\
    sbp_not W (sent_embed s1) = sent_embed (not_sign 2 s1).
  Proof.
    intros s1 s2 Hs1 Hs2.
    pose proof H_ge_4_sent as H4.
    pose proof full_H_is_pow2_sent as Hfull.
    repeat split.
    - intros Hlt.
      destruct_sent s1 Hs1; destruct_sent s2 Hs2;
      unfold sent_embed, s_zero, s_neg_inf, s_pos_inf, s_nan in *;
      cbn [Z.eqb Pos.eqb] in *;
      unfold c_zero, c_neg_inf, c_pos_inf, c_nan, full in *; lia.
    - destruct_sent s1 Hs1; unfold sent_embed, sent_neg, s_zero, s_neg_inf, s_pos_inf, s_nan;
      cbn [Z.eqb Pos.eqb].
      + apply neg_zero_noop.
      + apply neg_inf_pairs; exact H4.
      + apply neg_pos_inf_pairs; exact H4.
      + apply neg_nan_noop; exact H4.
    - destruct_sent s1 Hs1; unfold sent_embed, s_zero, s_neg_inf, s_pos_inf, s_nan;
      change (not_sign 2 0) with 3;
      change (not_sign 2 1) with 2;
      change (not_sign 2 2) with 1;
      change (not_sign 2 3) with 0;
      cbn [Z.eqb Pos.eqb];
      rewrite sbp_not_is_complement by (unfold c_zero, c_neg_inf, c_pos_inf, c_nan, full in *; lia);
      unfold c_zero, c_neg_inf, c_pos_inf, c_nan, full in *; lia.
  Qed.

End SentinelEmbedding.

(** ========================================================================= *)
(** 4. 2-BIT GRAY SENTINEL LINE & CONTINUOUS (0, 1) EMBEDDING                 *)
(** ========================================================================= *)

Theorem sent_gray_cyclic_1bit_and_msb_not : forall s,
  is_sent_code s ->
  gray_decode 2%nat (gray_encode s) = s /\
  gray_encode (not_sign 2 s) = not_msb 2 (gray_encode s) /\
  (let d := Z.lxor (gray_encode s) (gray_encode ((s + 1) mod 4)) in
   d <> 0 /\ Z.land d (d - 1) = 0).
Proof.
  intros s Hs. unfold is_sent_code, F_sent in Hs.
  split; [apply gray_decode_encode; exact Hs |].
  split; [apply gray_not_sign_is_msb_flip; lia |].
  apply (gray_circle_1bit_step 2 s ltac:(lia) Hs).
Qed.

Section ContinuousSentinelLine.
  Local Open Scope R_scope.

  Theorem sent_embed_u_symmetric : forall s,
    is_sent_code s ->
    in_unit_open (embed_u 2 s) /\
    embed_u 2 s <> u_sign_mirror /\
    embed_u 2 (not_sign 2 s) = u_not_sign (embed_u 2 s).
  Proof.
    intros s Hs. unfold is_sent_code, F_sent in Hs.
    split; [apply embed_u_in_open; lia |].
    split; [apply embed_u_avoids_sign_mirror; lia |].
    apply embed_u_intertwines_not_sign; lia.
  Qed.

  Example sent_embed_u_values :
    embed_u 2 s_zero = 1 / 8 /\
    embed_u 2 s_neg_inf = 3 / 8 /\
    embed_u 2 s_pos_inf = 5 / 8 /\
    embed_u 2 s_nan = 7 / 8.
  Proof.
    unfold embed_u, s_zero, s_neg_inf, s_pos_inf, s_nan.
    change (2 ^ 2)%Z with 4%Z. repeat split; field.
  Qed.

End ContinuousSentinelLine.

(** ========================================================================= *)
(** 5. SENTINEL IDEAL CLOSURE: "ONLY SENTINELS GENERATE SENTINELS"            *)
(** ========================================================================= *)

(** On any W-bit SBP line (W >= 3, H = 2^(W-1)), both `sbp_neg H` and `sbp_not W`
    satisfy the exact iff: output is a sentinel IFF input is a sentinel! *)
Theorem sbp_line_only_sentinels_generate_sentinels : forall W H c,
  3 <= W -> H = 2 ^ (W - 1) -> is_code H c ->
  (is_sentinel H (sbp_neg H c) <-> is_sentinel H c) /\
  (is_sentinel H (sbp_not W c) <-> is_sentinel H c).
Proof.
  intros W H c HW HH Hc.
  pose proof (H_ge_4_sent W H HW HH) as H4.
  pose proof (full_H_is_pow2_sent W H HW HH) as Hfull.
  unfold is_code in Hc.
  assert (Hnot_eq : sbp_not W c = full H - 1 - c)
    by (rewrite sbp_not_is_complement by lia; lia).
  split.
  - split; intros Hs.
    + destruct (line_partition H c Hc) as [Hsc | [Hn | Hp]]; [exact Hsc | |].
      * exfalso. apply (finite_not_sentinel H H4 (sbp_neg H c)).
        right. apply neg_maps_neg_to_pos; assumption. exact Hs.
      * exfalso. apply (finite_not_sentinel H H4 (sbp_neg H c)).
        left. apply neg_maps_pos_to_neg; assumption. exact Hs.
    + destruct Hs as [-> | [-> | [-> | ->]]].
      * rewrite neg_zero_noop. left; reflexivity.
      * rewrite neg_inf_pairs by exact H4. right; right; left; reflexivity.
      * rewrite neg_pos_inf_pairs by exact H4. right; left; reflexivity.
      * rewrite neg_nan_noop by exact H4. right; right; right; reflexivity.
  - unfold is_sentinel, c_zero, c_neg_inf, c_pos_inf, c_nan, full in *.
    rewrite Hnot_eq. unfold full. split; lia.
Qed.

(** Universal Lifted Algebra `ext_val A`:
    Couples ANY finite algebraic domain `(A, fin_op, fin_neg)` (from P00O) with
    the 2-bit sentinel line `L_sent` (`sent_op`, `sent_neg`).
    Sentinels form a PRIME ABSORBING IDEAL:
      - Finite x Finite -> Finite   (finite values NEVER generate sentinels!)
      - Sentinel in either operand  -> Sentinel (closed on `L_sent`!)
      - Therefore: output is a sentinel IFF at least one input is a sentinel! *)
Section SentinelPrimeIdeal.

  Variable A : Type.
  Variable fin_op  : A -> A -> A.
  Variable fin_neg : A -> A.
  Variable sent_op : Z -> Z -> Z.
  Hypothesis Hsent_closed : forall s1 s2,
    is_sent_code s1 -> is_sent_code s2 -> is_sent_code (sent_op s1 s2).
  Variable sent_absorb : Z -> Z.
  Hypothesis Habsorb_closed : forall s,
    is_sent_code s -> is_sent_code (sent_absorb s).

  Inductive ext_val : Type :=
  | ExtFin  (x : A)
  | ExtSent (s : Z).

  Definition is_ext_sent (v : ext_val) : Prop :=
    match v with
    | ExtFin _  => False
    | ExtSent s => is_sent_code s
    end.

  Definition is_ext_fin (v : ext_val) : Prop :=
    match v with
    | ExtFin _  => True
    | ExtSent _ => False
    end.

  Definition ext_valid (v : ext_val) : Prop :=
    is_ext_fin v \/ is_ext_sent v.

  Definition ext_neg (v : ext_val) : ext_val :=
    match v with
    | ExtFin x  => ExtFin (fin_neg x)
    | ExtSent s => ExtSent (sent_neg s)
    end.

  Definition ext_op (u v : ext_val) : ext_val :=
    match u, v with
    | ExtFin x,  ExtFin y  => ExtFin (fin_op x y)
    | ExtSent s, ExtFin _  => ExtSent (sent_absorb s)
    | ExtFin _,  ExtSent s => ExtSent (sent_absorb s)
    | ExtSent a, ExtSent b => ExtSent (sent_op a b)
    end.

  (** ONLY SENTINELS GENERATE SENTINELS (Prime Ideal Theorem):
      For every valid `u, v`, `ext_neg u` is a sentinel IFF `u` is a sentinel,
      and `ext_op u v` is a sentinel IFF `u` or `v` is a sentinel! *)
  Theorem only_sentinels_generate_sentinels : forall u v,
    ext_valid u -> ext_valid v ->
    (is_ext_sent (ext_neg u) <-> is_ext_sent u) /\
    (is_ext_sent (ext_op u v) <-> is_ext_sent u \/ is_ext_sent v) /\
    (is_ext_fin u -> is_ext_fin v -> is_ext_fin (ext_op u v)).
  Proof.
    intros u v Hu Hv.
    destruct u as [x | s1], v as [y | s2]; simpl in *.
    - repeat split; tauto.
    - destruct Hv as [[] | Hs2].
      split; [tauto | split; [split; [intros _; right; exact Hs2 | intros _; apply Habsorb_closed; exact Hs2] | tauto]].
    - destruct Hu as [[] | Hs1].
      split; [split; [intros _; exact Hs1 | intros _; apply (proj1 (sent_neg_laws s1 Hs1))]
             | split; [split; [intros _; left; exact Hs1 | intros _; apply Habsorb_closed; exact Hs1] | tauto]].
    - destruct Hu as [[] | Hs1], Hv as [[] | Hs2].
      split; [split; [intros _; exact Hs1 | intros _; apply (proj1 (sent_neg_laws s1 Hs1))]
             | split; [split; [intros _; left; exact Hs1 | intros _; apply Hsent_closed; assumption] | tauto]].
  Qed.

End SentinelPrimeIdeal.

(** Concrete instantiations for `sent_add` and `sent_mul`:
    both satisfy `only_sentinels_generate_sentinels` unconditionally! *)
Theorem sent_add_and_mul_prime_ideal :
  (forall A (fop : A -> A -> A) (fneg : A -> A) u v,
     ext_valid A u -> ext_valid A v ->
     is_ext_sent A (ext_op A fop sent_add (fun s => s) u v) <->
     is_ext_sent A u \/ is_ext_sent A v) /\
  (forall A (fop : A -> A -> A) (fneg : A -> A) u v,
     ext_valid A u -> ext_valid A v ->
     is_ext_sent A (ext_op A fop sent_mul (fun s => s) u v) <->
     is_ext_sent A u \/ is_ext_sent A v).
Proof.
  split; intros A fop fneg u v Hu Hv.
  - apply (proj1 (proj2 (only_sentinels_generate_sentinels A fop fneg sent_add
             (fun a b Ha Hb => proj1 (sent_add_algebra a b 0 Ha Hb ltac:(unfold is_sent_code, F_sent; lia)))
             (fun s => s) (fun s Hs => Hs) u v Hu Hv))).
  - apply (proj1 (proj2 (only_sentinels_generate_sentinels A fop fneg sent_mul
             (fun a b Ha Hb => proj1 (sent_mul_algebra a b 0 Ha Hb ltac:(unfold is_sent_code, F_sent; lia)))
             (fun s => s) (fun s Hs => Hs) u v Hu Hv))).
Qed.

(** ========================================================================= *)
(** 6. MIRROR INVARIANCE OF THE SENTINEL BAND & FINITE INTERIOR               *)
(** ========================================================================= *)

Section DiscreteSentinelMirrorInvariance.

  Variable W : Z.
  Hypothesis HW : 3 <= W.

  Let H : Z := 2 ^ (W - 1).
  Let F : Z := 2 ^ W.

  Lemma H_ge_4_mir : 4 <= H.
  Proof using HW.
    unfold H. replace 4 with (2 ^ 2) by reflexivity.
    apply Z.pow_le_mono_r; lia.
  Qed.

  Lemma F_eq_full_H_mir : F = full H.
  Proof using HW.
    unfold F, H, full.
    replace W with (Z.succ (W - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. ring.
  Qed.

  (** On any W-bit line (W >= 3), the mirror `sbp_not W` preserves the
      4-code sentinel band `{0, 1, F-2, F-1}` and the finite interior
      `[2, F-3]`, with no discrete fixed point. *)
  Theorem sentinel_band_mirror_invariant : forall c,
    0 <= c < F ->
    (is_sentinel H c <-> is_sentinel H (sbp_not W c)) /\
    (is_finite_line H c <-> is_finite_line H (sbp_not W c)) /\
    sbp_not W c <> c.
  Proof.
    intros c Hc.
    pose proof H_ge_4_mir as H4.
    pose proof F_eq_full_H_mir as HF.
    rewrite sbp_not_is_complement by (unfold F in Hc; lia).
    repeat split.
    - intros [-> | [-> | [-> | ->]]];
      unfold is_sentinel, c_zero, c_neg_inf, c_pos_inf, c_nan, full in *; lia.
    - intros [H0 | [H1 | [H2 | H3]]];
      unfold is_sentinel, c_zero, c_neg_inf, c_pos_inf, c_nan, full in *; lia.
    - intros Hfin. apply (proj1 (is_finite_line_bounds H c H4)) in Hfin.
      apply (proj2 (is_finite_line_bounds H _ H4)). lia.
    - intros Hfin. apply (proj1 (is_finite_line_bounds H _ H4)) in Hfin.
      apply (proj2 (is_finite_line_bounds H c H4)). lia.
    - unfold full in HF. lia.
  Qed.

End DiscreteSentinelMirrorInvariance.

(** Continuous limit on `(0, 1)` (`N05_ContinuousLine.u_not_sign u = 1 - u`):
    the sentinel boundary `{0, 1}` and the open finite interior `(0, 1)` are
    both invariant under `u_not_sign`, with unique fixed point `u_sign_mirror = 1/2`. *)
Theorem continuous_sentinel_mirror_invariant : forall u : R,
  ((u = 0 \/ u = 1)%R <-> (u_not_sign u = 0 \/ u_not_sign u = 1)%R) /\
  ((0 < u < 1)%R <-> (0 < u_not_sign u < 1)%R) /\
  ((u_not_sign u = u)%R <-> (u = u_sign_mirror)%R).
Proof.
  intros u. unfold u_not_sign, u_sign_mirror. repeat split; lra.
Qed.
