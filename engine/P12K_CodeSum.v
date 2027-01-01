(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12K_CodeSum.v — SBP4 rows times a vector, no weight decoded.

    A block of SBP4 lies on the line 1 > w > -1 (P12G near_open), so a
    product is never farther from the sign mirror than its x. The two
    readings of a word (P00F) then part:
      sign offset   x is its distance from the sign mirror, read once for
                    every row; the distances of the entries that share a code
                    add, and the side of the code gives the side of x
      geometric     one code further down the line is one rebase by the
                    block's step, for the whole sum of a code at once
    The code of a weight says which sum its x joins. It is not turned into a
    position or a distance.

      far       a distance from the sign mirror, 2 ^ 20 at 1.0
      pick      the sum of the x whose weight has a code, or its NOT
      blk_sum   from the mirror outwards: rebase by a step, add the next code;
                the last code is half a step from the end, where 1.0 is
      csum      the blocks of a row, each moved from its own end to the row's

    Proved: adding by code gives the same sum as adding by entry, whatever
    distance the codes stand for (by_code); every csum is finite.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P12A_RebaseAccWord P12B_RebaseGemmWord P12B1_RebaseWord16
                        P12F1_BaseDeltaLine P12G_RebaseInfer P12I_DeltaLine.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Distances of x *)

(** The distance at position d from 1.0, 64 to one of span. *)
Definition far (d : Z) : Z := fall (swell d) (halvings d - 6).
(** A distance rebased by r, a distance itself. *)
Definition rated (u r : Z) : Z := rdiv (u * r) 1048576.

(** The position of a block's top code of SBP8. *)
Definition x_top (q : qblk) : Z := top_of sbp8 (q_shift q) (q_scale q).
(** An entry's distance, its block's top code at 1.0, on its own side. *)
Definition x_far (b c : Z) : Z :=
  if c =? 0 then 0
  else let m := far (disp sbp8 c b - top_of sbp8 0 b) in if up sbp8 c then m else - m.

(** ** 2. One block *)

Definition sided (c x : Z) : Z := if up sbp4 c then x else - x.

Definition pick (q : Z) (l : list (Z * Z)) : Z :=
  fold_right (fun p a => (if code_mag sbp4 (fst p) =? q then sided (fst p) (snd p) else 0) + a) 0 l.

Definition blk_sum (b : Z) (l : list (Z * Z)) : Z :=
  let step := far (rdiv (- b) 4) in
  let u := fold_left (fun u q => rated u step + pick q l) [8; 9; 10; 11; 12; 13] 0 in
  rated u (far (rdiv (- b) 8)) + pick 14 l.

(** ** 3. A row *)

Definition cterm (s : Z) (p : qblk * qblk) : Z :=
  let (w, x) := p in
  let d := q_shift w + x_top x - s in
  fall (blk_sum (q_scale w) (combine (q_codes w) (map (x_far (q_scale x)) (q_codes x))) * swell d)
       (halvings d).

Definition csum (ws xs : list qblk) (a0 : word) : word :=
  let s := row_top sbp4 ws xs a0 in
  let n := fold_left (fun a p => a + cterm s p) (combine ws xs) (anum sbp16 (switch s a0)) in
  switch_back s (if n =? 0 then zero else store sbp16 n 1).

(** ** 4. Proofs *)

Definition by_entry (g : Z -> Z) (l : list (Z * Z)) : Z :=
  fold_right (fun p a => (if fst p =? 0 then 0
                          else g (code_mag sbp4 (fst p)) * sided (fst p) (snd p)) + a) 0 l.

Lemma pick_cons : forall q c x l,
  pick q ((c, x) :: l) = (if code_mag sbp4 c =? q then sided c x else 0) + pick q l.
Proof. reflexivity. Qed.

(** Whatever distance g the codes stand for, the sum over the entries is the
    sum over the seven codes of a side. *)
Theorem by_code : forall g l, Forall (fun p => 0 <= fst p <= rim sbp4) l ->
  by_entry g l = fold_right (fun q a => g q * pick q l + a) 0 [8; 9; 10; 11; 12; 13; 14].
Proof.
  intros g l H. induction H as [| [c x] l R H IH]; [cbn; lia |].
  change (by_entry g ((c, x) :: l)) with
    ((if c =? 0 then 0 else g (code_mag sbp4 c) * sided c x) + by_entry g l).
  rewrite IH. cbn [fold_right]. rewrite !pick_cons. cbn [fst] in R. change (rim sbp4) with 14 in R.
  generalize (pick 8 l) (pick 9 l) (pick 10 l) (pick 11 l) (pick 12 l) (pick 13 l) (pick 14 l).
  clear IH H. intros p8 p9 p10 p11 p12 p13 p14. generalize (sided c x). intros y.
  assert (C : (c = 0 /\ code_mag sbp4 c = 15) \/ (c <> 0 /\ 8 <= code_mag sbp4 c <= 14)).
  { unfold code_mag. change (fmsb sbp4) with 8. destruct (Z.leb_spec 8 c); lia. }
  destruct C as [[-> ->] | [N M]]; [cbn [Z.eqb Pos.eqb]; ring |].
  destruct (Z.eqb_spec c 0) as [E | _]; [contradiction |].
  generalize dependent (code_mag sbp4 c). intros m M.
  assert (D : m = 8 \/ m = 9 \/ m = 10 \/ m = 11 \/ m = 12 \/ m = 13 \/ m = 14) by lia.
  repeat (destruct D as [-> | D]); [.. | subst m]; cbn [Z.eqb Pos.eqb]; ring.
Qed.

Theorem csum_fin : forall ws xs a0, fin (csum ws xs a0).
Proof.
  intros ws xs a0. unfold csum. cbv zeta. apply switch_back_fin.
  destruct (_ =? 0); [reflexivity |]. apply ok_fin, store_spec; [exact ok16 | lia].
Qed.
