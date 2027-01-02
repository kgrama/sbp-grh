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
      x_far     the same as a distance of SBP16, XTOP at the block's top
      blk_for   how many weights share a base: 64 where rows of them divide
                into 64 without a rest, and else 32
      pick      the sum of the x whose weight has a code, or its NOT
      blk_sum   from the mirror outwards: rebase by a step, add the next code;
                the last code is half a step from the end, where 1.0 is
      acc_in    the row's sum is an SBP16 word about the sign mirror: a block
                adds to its distance, and a sum past the line's codes doubles
                its base
      csum      the blocks of a row, each moved from its own end to the row's

    Proved: adding by code gives the same sum as adding by entry, whatever
    distance the codes stand for (by_code); no sum of a block is past the codes
    of SBP16, whatever its length (blk_fits); blocks of 64 are taken just where
    they leave no rest (blk_for_widest); every sum of a row is a finite word of SBP16
    (acc_in_ok), and every csum is finite.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P12A_RebaseAccWord P12B_RebaseGemmWord P12B1_RebaseWord16
                        P12F1_BaseDeltaLine P12G_RebaseInfer P12I_DeltaLine.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Distances of x *)

(** The distance at position d from 1.0, 64 to one of span. *)
Definition far (d : Z) : Z := fall (swell d) (halvings d - 6).
(** A distance rebased by r, 32768 to one. *)
Definition rated (u r : Z) : Z := rdiv (u * r) 32768.
(** The ratio of two distances d apart, as r. *)
Definition ratio (d : Z) : Z := Z.max 0 (Z.min 32767 (rdiv (far d) 32)).

(** Entries of a block, for a row of cols. *)
Definition blk_for (cols : Z) : Z := if cols mod 64 =? 0 then 64 else 32.
(** x's distance at the top of a block of n: n of them are a code of SBP16. *)
Definition XTOP (n : Z) : Z := 32768 / n - 1.
(** What a step of these distances is, 2 ^ 20 to the top. *)
Definition GRAIN (n : Z) : Z := 32 * n.
(** The position of a block's top code of SBP8. *)
Definition x_top (q : qblk) : Z := top_of sbp8 (q_shift q) (q_scale q).
(** An entry's distance, its block's top code at 1.0, on its own side. *)
Definition x_far (n b c : Z) : Z :=
  if c =? 0 then 0
  else let m := Z.max 0 (Z.min (XTOP n) (rdiv (far (disp sbp8 c b - top_of sbp8 0 b)) (GRAIN n))) in
       if up sbp8 c then m else - m.

(** ** 2. One block *)

Definition sided (c x : Z) : Z := if up sbp4 c then x else - x.

Definition pick (q : Z) (l : list (Z * Z)) : Z :=
  fold_right (fun p a => (if code_mag sbp4 (fst p) =? q then sided (fst p) (snd p) else 0) + a) 0 l.

Definition blk_sum (b : Z) (l : list (Z * Z)) : Z :=
  let step := ratio (rdiv (- b) 4) in
  let u := fold_left (fun u q => rated u step + pick q l) [8; 9; 10; 11; 12; 13] 0 in
  rated u (ratio (rdiv (- b) 8)) + pick 14 l.

(** ** 3. A row *)

(** Doubles the base until n is a distance on the line. *)
Fixpoint rise (i : nat) (n b : Z) : Z :=
  match i with
  | O => b
  | S i' => if Z.abs (rdiv n b) <=? dmax sbp16 then b else rise i' n (2 * b)
  end.

(** v more on the row's sum, in steps of g; its lowest base is g. *)
Definition acc_in (g : Z) (a : word) (v : Z) : word :=
  let m := anum sbp16 a + g * v in
  store sbp16 m (rise 64 m (match a with Sent _ => g | On _ b => b end)).

(** A move by d, read as an offset about 1.0: the add alone, no delta line. *)
Definition offs (d : Z) : Z := GAP + near d.

Definition cterm (n s : Z) (p : qblk * qblk) : Z :=
  let (w, x) := p in
  let d := q_shift w + x_top x - s in
  fall (blk_sum (q_scale w) (combine (q_codes w) (map (x_far n (q_scale x)) (q_codes x))) * offs d)
       (halvings d).

(** The starting word as the row's first sum. *)
Definition lead (n s : Z) (a0 : word) : word :=
  match a0 with
  | Sent _ => a0
  | On c b => let d := disp16 c b - s in
              let m := fall (XTOP n * offs d) (halvings d) in
              acc_in (GRAIN n) zero (if up16 c then m else - m)
  end.

(** The blocks are of n. The n / 16 codes are 2048 ln ((XTOP + 1) / XTOP). *)
Definition csum (n : Z) (ws xs : list qblk) (a0 : word) : word :=
  let s := row_top sbp4 ws xs a0 in
  switch_back (s + n / 16)
    (fold_left (fun a p => acc_in (GRAIN n) a (cterm n s p)) (combine ws xs) (lead n s a0)).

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

(** *** A block's sums stay on the line *)

Definition weight (l : list (Z * Z)) : Z := fold_right (fun p a => Z.abs (snd p) + a) 0 l.

Lemma rated_le : forall u r, 0 <= r <= 32768 -> Z.abs (rated u r) <= Z.abs u.
Proof.
  intros u r H. unfold rated, rdiv.
  assert (P : - (Z.abs u * 32768) <= u * r <= Z.abs u * 32768) by nia.
  generalize dependent (u * r). intros p P.
  pose proof (Z.div_mod (2 * p + 32768) (2 * 32768) ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (2 * p + 32768) (2 * 32768) ltac:(lia)) as B. lia.
Qed.

Lemma ratio_range : forall d, 0 <= ratio d <= 32768.
Proof. intros d. unfold ratio. lia. Qed.

Lemma sided_abs : forall c x, Z.abs (sided c x) = Z.abs x.
Proof. intros c x. unfold sided. destruct (up sbp4 c); lia. Qed.

Lemma picks_le : forall l,
  Z.abs (pick 8 l) + Z.abs (pick 9 l) + Z.abs (pick 10 l) + Z.abs (pick 11 l)
  + Z.abs (pick 12 l) + Z.abs (pick 13 l) + Z.abs (pick 14 l) <= weight l.
Proof.
  induction l as [| [c x] l IH]; [cbn; lia |].
  change (weight ((c, x) :: l)) with (Z.abs x + weight l). rewrite !pick_cons.
  pose proof (sided_abs c x) as S. revert IH S.
  generalize (pick 8 l) (pick 9 l) (pick 10 l) (pick 11 l) (pick 12 l) (pick 13 l) (pick 14 l).
  generalize (sided c x) (code_mag sbp4 c). intros y m p8 p9 p10 p11 p12 p13 p14 IH S.
  assert (T : forall q p, Z.abs ((if m =? q then y else 0) + p) <= (if m =? q then Z.abs y else 0) + Z.abs p)
    by (intros q p; destruct (m =? q); lia).
  pose proof (T 8 p8). pose proof (T 9 p9). pose proof (T 10 p10). pose proof (T 11 p11).
  pose proof (T 12 p12). pose proof (T 13 p13). pose proof (T 14 p14). clear T.
  assert (O : (if m =? 8 then Z.abs y else 0) + (if m =? 9 then Z.abs y else 0)
              + (if m =? 10 then Z.abs y else 0) + (if m =? 11 then Z.abs y else 0)
              + (if m =? 12 then Z.abs y else 0) + (if m =? 13 then Z.abs y else 0)
              + (if m =? 14 then Z.abs y else 0) <= Z.abs y).
  { pose proof (Z.abs_nonneg y) as N. revert N. generalize (Z.abs y). intros a N.
    destruct (Z.eqb_spec m 8); [subst m; cbn; lia |]. destruct (Z.eqb_spec m 9); [subst m; cbn; lia |].
    destruct (Z.eqb_spec m 10); [subst m; cbn; lia |]. destruct (Z.eqb_spec m 11); [subst m; cbn; lia |].
    destruct (Z.eqb_spec m 12); [subst m; cbn; lia |]. destruct (Z.eqb_spec m 13); [subst m; cbn; lia |].
    destruct (m =? 14); lia. }
  repeat match goal with H : Z.abs ?a <= _ |- _ => revert H; generalize (Z.abs a); intros ? H end.
  lia.
Qed.

Lemma one_step : forall u r p m, 0 <= r <= 32768 -> Z.abs u <= m ->
  Z.abs (rated u r + p) <= m + Z.abs p.
Proof. intros u r p m R H. pose proof (rated_le u r R). lia. Qed.

Lemma blk_le : forall b l, Z.abs (blk_sum b l) <= weight l.
Proof.
  intros b l. eapply Z.le_trans; [| apply picks_le]. unfold blk_sum. cbv zeta. cbn [fold_left].
  apply one_step; [apply ratio_range |]. do 5 (apply one_step; [apply ratio_range |]).
  pose proof (one_step 0 (ratio (rdiv (- b) 4)) (pick 8 l) 0 (ratio_range _) (Z.le_refl 0)). lia.
Qed.

Lemma x_far_le : forall n b c, 0 < n <= 32768 -> Z.abs (x_far n b c) <= XTOP n.
Proof.
  intros n b c N.
  assert (P : 0 <= XTOP n).
  { unfold XTOP. pose proof (Z.div_le_lower_bound 32768 n 1 ltac:(lia) ltac:(lia)). lia. }
  unfold x_far. destruct (c =? 0); [lia |]. cbv zeta. destruct (up sbp8 c); lia.
Qed.

(** Every sum within a block is at most weight, which n entries keep on the
    line of SBP16. *)
Theorem blk_fits : forall n b bx cs xs, 3 <= n <= 32768 -> Z.of_nat (length xs) <= n ->
  Z.abs (blk_sum b (combine cs (map (x_far n bx) xs))) <= dmax sbp16.
Proof.
  intros n b bx cs xs N L. eapply Z.le_trans; [apply blk_le |].
  assert (P : 0 <= XTOP n) by (eapply Z.le_trans; [apply Z.abs_nonneg | apply (x_far_le n bx 1); lia]).
  assert (W : weight (combine cs (map (x_far n bx) xs)) <= XTOP n * Z.of_nat (length xs)).
  { clear L. revert cs. induction xs as [| x xs IH]; intros cs.
    - destruct cs; cbn; lia.
    - change (length (x :: xs)) with (S (length xs)). rewrite Nat2Z.inj_succ.
      destruct cs as [| c cs]; [cbn [combine weight fold_right]; nia |].
      cbn [map combine]. change (weight ((c, x_far n bx x) :: combine cs (map (x_far n bx) xs)))
        with (Z.abs (x_far n bx x) + weight (combine cs (map (x_far n bx) xs))).
      pose proof (x_far_le n bx x ltac:(lia)) as F. specialize (IH cs). lia. }
  change (dmax sbp16) with 32765.
  assert (M : XTOP n * Z.of_nat (length xs) <= XTOP n * n) by (apply Z.mul_le_mono_nonneg_l; assumption).
  assert (D : XTOP n * n <= 32768 - n)
    by (unfold XTOP; pose proof (Z.mul_div_le 32768 n ltac:(lia)); lia).
  lia.
Qed.

(** Blocks of 64 wherever they fill a row, and nowhere else. *)
Theorem blk_for_widest : forall cols, blk_for cols = 64 <-> (64 | cols).
Proof.
  intros cols. unfold blk_for. rewrite <- Z.mod_divide by lia.
  destruct (Z.eqb_spec (cols mod 64) 0) as [E | E]; split; intros H; try reflexivity; try assumption;
    [discriminate | contradiction].
Qed.

(** *** A row's sum is a word *)

Lemma rise_pos : forall i n b, 0 < b -> 0 < rise i n b.
Proof.
  induction i as [| i IH]; intros n b H; cbn [rise]; [exact H |].
  destruct (_ <=? _); [exact H | apply IH; lia].
Qed.

Lemma acc_in_ok : forall g a v, 0 < g -> acc_ok sbp16 a -> acc_ok sbp16 (acc_in g a v).
Proof.
  intros g a v G H. unfold acc_in. cbv zeta. apply store_spec; [exact ok16 |]. apply rise_pos.
  destruct a as [c | c b]; [exact G | destruct H; assumption].
Qed.

Theorem csum_fin : forall n ws xs a0, 0 < n -> fin a0 -> fin (csum n ws xs a0).
Proof.
  intros n ws xs a0 N H. assert (G : 0 < GRAIN n) by (unfold GRAIN; lia). unfold csum. cbv zeta. apply switch_back_fin, ok_fin.
  set (s := row_top _ _ _ _).
  assert (L : acc_ok sbp16 (lead n s a0)).
  { destruct a0 as [c | c b]; [exact H |]. unfold lead. cbv zeta. apply acc_in_ok; [exact G | reflexivity]. }
  revert L. generalize (lead n s a0) as a. generalize (combine ws xs) as l.
  induction l as [| p l IH]; intros a A; [exact A |]. cbn [fold_left]. apply IH, acc_in_ok; [exact G | exact A].
Qed.
