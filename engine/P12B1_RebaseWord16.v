(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12B1_RebaseWord16.v — SBP16 values: multiply, negate and add on words.

    A value on the line is an SBP16 code and its base. Its sign is the side of
    the sign mirror the code is on; nothing else stores it. Zero, the
    infinities and NaN are sentinels: bare codes off the line, with no base.
      wneg  NOT of the code
      wmul  the displacements from 1.0 add; equal sides give the positive
            side, unequal sides the negative one
      wadd  the word farther from the sign mirror, moved by a correction of
            the gap: ln(1 + e^-g) from the same side, ln(1 - e^-g) from
            opposite sides, the zero sentinel when opposite words meet
      wput  a displacement past the code's range raises the base

    Displacements count SBP16 codes, 2^11 per neper. The corrections are the
    P96c continued fractions at 16 bits: operands are 16-bit words and
    products of two of them.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P12A_RebaseAccWord P12B_RebaseGemmWord P96c_CFChain.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The corrections at 16 bits *)

(** Codes per neper, and the 16-bit fraction the fractions run in. *)
Definition Q11 : Z := 2048.
Definition Q15 : Z := 32768.

(** ln((1 + u) / (1 - u)), u in Q15, result in codes. *)
Definition ln_u (u : Z) : Z :=
  let v := kdiv (u * u) Q15 in
  let h3 := 7 * Q15 - kdiv (16 * v) 9 in
  let h2 := 5 * Q15 - kdiv (9 * v * Q15) h3 in
  let h1 := 3 * Q15 - kdiv (4 * v * Q15) h2 in
  let h0 := Q15 - kdiv (v * Q15) h1 in
  kdiv (2 * u * Q11) h0.

(** The exponential's denominator: e^-x = 1 - 2 x / den x, x in Q15. *)
Definition den (x : Z) : Z :=
  let y := kdiv (x * x) Q15 in
  let h := 10 * Q15 + kdiv y 14 in
  let h := 6 * Q15 + kdiv (y * Q15) h in
  2 * Q15 + x + kdiv (y * Q15) h.

(** The step that halves e^-x: ln 2 in Q15. *)
Definition HALVING : Z := 22713.

(** e^-g in Q15, g in codes: the fraction at what is left of g after whole
    halvings, then the halvings. Past 16 of them nothing is left. *)
Definition exp16 (g : Z) : Z :=
  let n := 16 * g / HALVING in let x := (16 * g) mod HALVING in
  if 16 <? n then 0 else kdiv (Q15 - kdiv (2 * x * Q15) (den x)) (2 ^ n).

(** ln (g / 2^11) in codes, g > 0: g as a 16-bit word against sqrt 2. *)
Definition ln16 (g : Z) : Z :=
  let k := Z.log2 g - 15 in
  let m := if 0 <=? k then Z.shiftr g k else Z.shiftl g (- k) in
  ln_u (kdiv ((m - 46341) * Q15) (m + 46341)) + kdiv ((2 * k + 9) * 45426) 64.

Definition sum16 (g : Z) : Z :=
  let t := exp16 g in ln_u (kdiv (t * Q15) (2 * Q15 + t)).

(** Below two nepers 1 - e^-x is the quotient 2 x / den x itself. *)
Definition dif16 (g : Z) : Z :=
  if g <? 2 * Q11 then ln16 (2 * (16 * g)) - ln16 (den (16 * g))
  else let t := exp16 g in - ln_u (kdiv (t * Q15) (2 * Q15 - t)).

(** ** 2. Words *)

(** SBP16 words of P12A: a sentinel without a base, or a code in its base. *)
Definition code (a : word) : Z := match a with Sent c => c | On c _ => c end.

(** The positive side of the sign mirror. *)
Definition up16 (c : Z) : bool := up sbp16 c.
Definition flip (c : Z) : Z := 2 * fmsb sbp16 - 1 - c.

(** Displacement from 1.0 in codes, from either side of the sign mirror. *)
Definition disp16 (c b : Z) : Z := disp sbp16 c b.

(** Codes from 1.0 to the nearer end of the finite positive codes. *)
Definition room : Z := k_hi sbp16.

(** The word at displacement p on a side, in base e or the smallest base that
    reaches p. *)
Definition wput (side : bool) (p : Z) : word :=
  let b := if Z.abs p <=? room then frdx sbp16
           else cdiv (Z.abs p * frdx sbp16) room in
  let c := fone sbp16 + rdiv (p * frdx sbp16) b in
  On (if side then c else flip c) b.

Definition wneg (a : word) : word :=
  match a with On c b => On (flip c) b | Sent c => if c =? 0 then a else (nan sbp16) end.

(** Zero times a word on the line is zero; any other sentinel gives NaN. *)
Definition wmul (x y : word) : word :=
  match x, y with
  | On c b, On d e => wput (eqb (up16 c) (up16 d)) (disp16 c b + disp16 d e)
  | On _ _, Sent s | Sent s, On _ _ => if s =? 0 then zero else (nan sbp16)
  | Sent s, Sent t => if (s =? 0) && (t =? 0) then zero else (nan sbp16)
  end.

(** Zero leaves the other word as it is. *)
Definition wadd (x y : word) : word :=
  match x, y with
  | On c b, On d e =>
      let p := disp16 c b in let q := disp16 d e in let g := Z.abs (p - q) in
      let side := up16 (if q <=? p then c else d) in
      if eqb (up16 c) (up16 d) then wput side (Z.max p q + sum16 g)
      else if g =? 0 then zero else wput side (Z.max p q + dif16 g)
  | On _ _, Sent s => if s =? 0 then x else (nan sbp16)
  | Sent s, _ => if s =? 0 then y else (nan sbp16)
  end.

(** ** 3. The words are finite and the sides are right *)

(** Zero, or a finite code on the line. *)
Definition fin (a : word) : Prop :=
  match a with Sent c => c = 0 | On c _ => 2 <= c <= 65533 end.

Lemma facts16 : fmsb sbp16 = 32768 /\ fone sbp16 = 49152 /\ frdx sbp16 = 2048 /\ room = 16381.
Proof. repeat split; reflexivity. Qed.

Theorem wput_spec : forall s p, exists c b, wput s p = On c b /\
  2 <= c <= 65533 /\ up16 c = s /\ 0 < b.
Proof.
  intros s p. destruct facts16 as [F1 [F2 [F3 F4]]]. unfold wput. rewrite F2, F3, F4.
  set (b := if _ <=? _ then _ else _).
  assert (H : 0 < b /\ - 16382 <= rdiv (p * 2048) b <= 16381).
  { subst b. destruct (Z.leb_spec (Z.abs p) 16381) as [L | L].
    - split; [lia |]. pose proof (rdiv_bounds (p * 2048) 2048 ltac:(lia)). lia.
    - pose proof (cdiv_spec (Z.abs p * 2048) 16381 ltac:(lia)) as C.
      set (b := cdiv _ _) in *. assert (B : 0 < b) by lia. split; [exact B |].
      pose proof (rdiv_bounds (p * 2048) b B) as R. set (k := rdiv _ _) in *.
      assert (K : - (16382 * b) < k * b < 16382 * b) by lia. destruct K as [K1 K2].
      split; [apply Z.lt_le_incl, Z.mul_lt_mono_pos_r with b; lia |].
      apply Z.lt_succ_r, Z.mul_lt_mono_pos_r with b; lia. }
  destruct H as [B K]. cbv zeta. eexists _, b. split; [reflexivity |].
  unfold up16, up, flip. rewrite F1. set (k := rdiv _ _) in *. split; [destruct s; lia |].
  split; [| exact B]. destruct s; [apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.

Lemma wput_fin : forall s p, fin (wput s p).
Proof. intros s p. destruct (wput_spec s p) as [c [b [-> [H _]]]]. exact H. Qed.

(** NOT crosses the sign mirror and keeps the distance from 1.0. *)
Theorem wneg_mirror : forall c b, 2 <= c <= 65533 ->
  wneg (On c b) = On (flip c) b /\ up16 (flip c) = negb (up16 c) /\
  disp16 (flip c) b = disp16 c b /\ flip (flip c) = c.
Proof.
  intros c b H. destruct facts16 as [F1 _]. split; [reflexivity |].
  assert (I : flip (flip c) = c) by (unfold flip; lia).
  assert (U : up16 (flip c) = negb (up16 c)).
  { unfold up16, up, flip. rewrite F1.
    destruct (Z.leb_spec 32768 c), (Z.leb_spec 32768 (2 * 32768 - 1 - c));
      try reflexivity; lia. }
  split; [exact U |]. split; [| exact I]. unfold disp16, disp, code_mag.
  change (fmsb sbp16 <=? flip c) with (up16 (flip c)).
  change (fmsb sbp16 <=? c) with (up16 c).
  change (2 * fmsb sbp16 - 1 - flip c) with (flip (flip c)). rewrite U, I.
  destruct (up16 c); reflexivity.
Qed.

Theorem wneg_fin : forall a, fin a -> fin (wneg a).
Proof.
  intros [c | c b] H; cbn [fin wneg] in *; [subst c; reflexivity |].
  destruct facts16 as [F1 _]. unfold flip. rewrite F1. lia.
Qed.

Theorem wmul_fin : forall x y, fin x -> fin y -> fin (wmul x y).
Proof.
  intros [s | c b] [t | d e] X Y; cbn [fin] in X, Y; subst; try reflexivity. apply wput_fin.
Qed.

Theorem wadd_fin : forall x y, fin x -> fin y -> fin (wadd x y).
Proof.
  intros [s | c b] [t | d e] X Y; cbn [fin] in X, Y; subst; try reflexivity;
    try assumption. cbn [wadd]. cbv zeta.
  destruct (eqb _ _); [apply wput_fin |]. destruct (_ =? 0); [reflexivity | apply wput_fin].
Qed.

(** Zero is the identity of add, whatever the other word's base. *)
Theorem wadd_zero : forall a, wadd zero a = a /\ (fin a -> wadd a zero = a).
Proof.
  intros a. split; [reflexivity |]. destruct a as [c | c b]; cbn [fin]; intros H;
    [subst c |]; reflexivity.
Qed.

(** Equal sides multiply to the positive side, unequal to the negative. *)
Theorem wmul_side : forall c b d e, up16 (code (wmul (On c b) (On d e))) = eqb (up16 c) (up16 d).
Proof.
  intros c b d e. cbn [wmul].
  destruct (wput_spec (eqb (up16 c) (up16 d)) (disp16 c b + disp16 d e)) as [k [r [-> [_ [U _]]]]].
  exact U.
Qed.

(** A word and its NOT leave the line: the sum is the zero sentinel. *)
Theorem wadd_neg : forall a, fin a -> wadd a (wneg a) = zero.
Proof.
  intros [c | c b] H; cbn [fin] in H; [subst c; reflexivity |].
  destruct (wneg_mirror c b H) as [-> [U [D _]]]. cbn [wadd]. cbv zeta.
  rewrite U, D, Z.sub_diag. destruct (up16 c); reflexivity.
Qed.

(** fin is the P12A test for a finite word. *)
Lemma fin_bad : forall a, fin a <-> bad sbp16 a = false.
Proof.
  intros [c | c b]; cbn [fin bad].
  - rewrite negb_false_iff, Z.eqb_eq. reflexivity.
  - rewrite good_range. change (2 * fmsb sbp16 - 3) with 65533. reflexivity.
Qed.
