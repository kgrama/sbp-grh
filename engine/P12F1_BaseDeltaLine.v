(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12F1_BaseDeltaLine.v — the base line and the delta line, two halves of
    one rebase.

    A base is a code beta of the rebase line (N06). It stands at
    t = beta - Hb + 1/2 from the mirror where the scale is 1; no code is on
    that mirror. Its scale alpha multiplies every distance from a mirror.

      base line    gives the position t. Bases compose by adding positions and
                   NOT is the inverse base
      delta line   gives what t lacks of the scale: delta = geo - 1 - off, the
                   gap between the two readings (P00F)
      together     G + G off t + G delta t = G alpha, base_is_switch

    The same switch takes a product to the sum's line (P12I): there t is the
    product's position. Both are computed, with no table. The switch past the
    gap is h n = n + delta n, and h (2 n) = 2 h n + h n ^ 2 / G (the law of a
    product with both factors equal). n is halved six times, h starts at
    n + n ^ 2 / 2 G, and six doublings bring it back.

    Proved (real): the switch is exact; delta is never negative, 0 only at the
    mirror and so above 0 at every base code; its law for a product, a doubling
    and the two sides of the mirror; the ratio of two bases is read at the
    difference of their codes. Proved (codes): NOT takes a base's position to
    its negative; below the mirror delta n is between 0 and n.
    The rounding of the doublings in Z is measured, not proved.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra ZArith Lia.
From SBP Require Import N01_SignMirrorLine N06_RebaseLine P00F_TwoReadings
                        P12A_RebaseAccWord P12B_RebaseGemmWord.

(** ** 1. Delta on the continuous line *)

Open Scope R_scope.

Section Line.
Variables Q lnB : R.
Hypothesis HQ : 0 < Q.
Hypothesis HB : 0 < lnB.
Let g := geo Q lnB.
Let o := off Q lnB.

Definition rdelta (d : R) : R := geo Q lnB d - 1 - off Q lnB d.

(** The code as it stands, moved by delta, is the value. *)
Theorem delta_switch : forall G d, G + G * o d + G * rdelta d = G * g d.
Proof. intros. unfold rdelta, g, o. ring. Qed.

Theorem delta_nonneg : forall d, 0 <= rdelta d.
Proof. intros d. unfold rdelta. pose proof (reading_gap_nonneg Q lnB d). lra. Qed.

Theorem delta_zero_iff : forall d, rdelta d = 0 <-> d = 0.
Proof.
  intros d. unfold rdelta. split; intros H.
  - destruct (Req_dec d 0) as [E | E]; [exact E |].
    pose proof (readings_agree_only_at_mirror Q lnB HQ HB d E). lra.
  - subst d. pose proof (readings_agree_at_mirror Q lnB HQ). lra.
Qed.

(** A product adds positions; its delta is the two deltas and the product of
    the two switches. *)
Theorem delta_mul : forall a b,
  rdelta (a + b) = rdelta a + rdelta b + (g a - 1) * (g b - 1).
Proof.
  intros a b. unfold rdelta, g. rewrite geo_add_is_product by exact HQ.
  rewrite off_add_is_sum by exact HQ. ring.
Qed.

(** One position twice: the switch past the gap, G (geo d - 1), doubles and
    adds its square over the gap. *)
Theorem delta_double : forall G d, 0 < G ->
  let h x := G * o x + G * rdelta x in h (2 * d) = 2 * h d + h d * h d / G.
Proof.
  intros G d HG. cbv zeta. unfold rdelta, o. replace (2 * d) with (d + d) by ring.
  rewrite geo_add_is_product by exact HQ. field. lra.
Qed.

(** h codes that read 2: h codes down is half the distance. *)
Theorem halving : forall h d, g h = 2 -> g (d - h) = g d / 2.
Proof. intros h d H. unfold g in *. rewrite geo_sub_is_quotient, H by exact HQ. reflexivity. Qed.
(** The two sides of the mirror. *)
Theorem delta_sides : forall d, rdelta d + rdelta (- d) = (g d - 1) * (1 - g (- d)).
Proof.
  intros d. pose proof (delta_mul d (- d)) as M. replace (d + - d) with 0 in M by ring.
  rewrite (proj2 (delta_zero_iff 0) eq_refl) in M. lra.
Qed.
End Line.

(** A base of the rebase line: its position, and delta there, is its scale. *)
Section Base.
Variables Qb lnBb : R.
Hypothesis HQ : 0 < Qb.
Hypothesis HB : 0 < lnBb.
Variable Wb : Z.

Definition base_at (beta : Z) : R := IZR (beta - Hb Wb) + / 2.

Theorem base_is_switch : forall G beta,
  G + G * off Qb lnBb (base_at beta) + G * rdelta Qb lnBb (base_at beta)
  = G * rebase_alpha Qb lnBb Wb beta.
Proof. intros. apply delta_switch. Qed.

(** No base code is on the mirror, so none has delta 0. *)
Theorem base_delta_pos : forall beta, 0 < rdelta Qb lnBb (base_at beta).
Proof.
  intros beta. pose proof (delta_nonneg Qb lnBb (base_at beta)) as N.
  destruct (Rle_lt_or_eq_dec _ _ N) as [L | E]; [exact L |]. symmetry in E.
  apply (proj1 (delta_zero_iff Qb lnBb HQ HB _)) in E. unfold base_at in E. exfalso.
  generalize dependent (beta - Hb Wb)%Z. intros z E.
  assert (H : IZR (2 * z + 1) = IZR 0).
  { rewrite plus_IZR, mult_IZR. replace (IZR z) with (- / 2) by lra. field. }
  apply eq_IZR in H. lia.
Qed.

(** From one base to another the distances scale by the reading at the
    difference of the codes. *)
Theorem base_ratio : forall b1 b2,
  rebase_alpha Qb lnBb Wb b1 / rebase_alpha Qb lnBb Wb b2 = geo Qb lnBb (IZR (b1 - b2)).
Proof.
  intros b1 b2. unfold rebase_alpha. rewrite <- geo_sub_is_quotient by exact HQ.
  f_equal. rewrite !minus_IZR. ring.
Qed.
End Base.

(** ** 2. The line in codes of SBP16 *)

Open Scope Z_scope.

(** From the sign mirror to the multiplicative mirror. *)
Definition GAP : Z := fone sbp16 - fmsb sbp16.
(** Parts of a code the doublings keep. *)
Definition PART : Z := 4096.

(** n + delta n at a 64th of n, in parts: 64 parts to a code of n. *)
Definition seed (n : Z) : Z := 64 * n + 64 * n * (64 * n) / (2 * GAP * PART).
(** The same at twice the position. *)
Definition grow (h : Z) : Z := 2 * h + h * h / (GAP * PART).
Definition grow3 (h : Z) : Z := grow (grow (grow h)).

(** The displacement at n codes from the multiplicative mirror, GAP codes to
    a neper. *)
Definition delta (n : Z) : Z := rdiv (grow3 (grow3 (seed n))) PART - n.

Lemma grow_dn : forall h, - (GAP * PART) <= h <= 0 -> - (GAP * PART) <= grow h <= 0 /\ 2 * h <= grow h.
Proof.
  intros h H. unfold grow. assert (P : GAP * PART = 67108864) by reflexivity. rewrite P in *.
  pose proof (Z.div_mod (h * h) 67108864 ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (h * h) 67108864 ltac:(lia)) as M.
  set (q := h * h / 67108864) in *. set (r := (h * h) mod 67108864) in *.
  assert (0 <= (h + 67108864) * (h + 67108864)) by apply Z.square_nonneg.
  assert (0 <= h * h) by apply Z.square_nonneg. assert (0 <= - h * (h + 67108864)) by nia.
  split; [split |]; nia.
Qed.

(** Below the multiplicative mirror delta is at most the codes of n. *)
Theorem delta_dn_bound : forall n, 0 < n <= GAP -> 0 <= delta (- n) <= n.
Proof.
  intros n H. assert (G : GAP = 16384) by reflexivity. assert (Q : PART = 4096) by reflexivity.
  assert (S : 64 * - n <= seed (- n) <= 0).
  { unfold seed. rewrite G, Q in *. change (2 * 16384 * 4096) with 134217728.
    pose proof (Z.div_mod (64 * - n * (64 * - n)) 134217728 ltac:(lia)).
    pose proof (Z.mod_pos_bound (64 * - n * (64 * - n)) 134217728 ltac:(lia)). nia. }
  unfold delta, grow3. set (h0 := seed (- n)) in *.
  assert (B : - (GAP * PART) <= h0 <= 0) by (rewrite G, Q in *; lia).
  destruct (grow_dn h0 B) as [B1 L1]. destruct (grow_dn _ B1) as [B2 L2].
  destruct (grow_dn _ B2) as [B3 L3]. destruct (grow_dn _ B3) as [B4 L4].
  destruct (grow_dn _ B4) as [B5 L5]. destruct (grow_dn _ B5) as [B6 L6].
  set (h := grow (grow (grow (grow (grow (grow h0)))))) in *.
  assert (L : - n * 4096 <= h) by lia. unfold rdiv. rewrite Q.
  split.
  - assert (- n <= (2 * h + 4096) / (2 * 4096)); [| lia]. apply Z.div_le_lower_bound; lia.
  - assert ((2 * h + 4096) / (2 * 4096) < 1); [| lia]. apply Z.div_lt_upper_bound; lia.
Qed.

(** ** 3. A position as a scale *)

(** ln 2 in 1 / 65536 of a neper, 32 to a code of disp16 (the constant of ln16). *)
Definition LN2 : Z := 45426.

(** Halving the distance moves the position by ln 2. *)
Definition halvings (d : Z) : Z := rdiv (- 32 * d) LN2.
(** What is left of d, GAP codes to a neper. *)
Definition near (d : Z) : Z := rdiv (32 * d + halvings d * LN2) 4.
(** The distance at d, before its halvings: the gap, the position and delta. *)
Definition swell (d : Z) : Z := let n := near d in GAP + n + delta n.

(** m after e halvings; past 40 of them nothing is left of a code. *)
Definition fall (m e : Z) : Z :=
  if 40 <? e then 0 else if 0 <=? e then rdiv m (2 ^ e) else m * 2 ^ (- e).
(** The distance from the sign mirror of a position d from 1.0, GAP at 1.0. *)
Definition span (d : Z) : Z := fall (swell d) (halvings d).

(** ** 4. The base of a block, a code of an SBP8 rebase line *)

(** Its position, 2048 codes to a neper as disp16. *)
Definition bpos (beta : Z) : Z := 32 * (2 * beta - 255).
(** Its scale, 2048 to the scale 1, where the block's step is one of base e. *)
Definition bscale (beta : Z) : Z :=
  let d := bpos beta in fall (swell d) (halvings d + 3).

Theorem bpos_at : forall beta, (IZR (bpos beta) = 2048 / 32 * base_at 8 beta)%R.
Proof.
  intros beta. unfold bpos, base_at. change (Hb 8) with 128.
  rewrite mult_IZR, !minus_IZR, mult_IZR. lra.
Qed.

(** NOT is the inverse base. *)
Theorem bpos_not : forall beta, 0 <= beta < 256 -> bpos (not_rebase 8 beta) = - bpos beta.
Proof.
  intros beta H. unfold bpos, not_rebase, not_sign.
  rewrite sbp_not_is_complement by (change (2 ^ 8) with 256; lia).
  change (2 ^ 8) with 256. lia.
Qed.
