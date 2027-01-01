(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12I_DeltaLine.v — the sum about the sign mirror over the delta line.

    A product's position is read from the multiplicative mirror and a sum's
    from the sign mirror, G codes below it. A position n codes from the
    multiplicative mirror is G + n codes from the sign mirror. Moved by
    delta n more it is G geo n (P12F1): its distance from the sign mirror is
    the value, and a sum is then a plain add.

      halving      a position moved by ln 2 has half the distance: the sum's
                   base halves and the same stretch of the line serves
      mdot         products about the multiplicative mirror, each switched by
                   its delta, sums about the sign mirror (P12A acc_add), and the
                   finished sum moved back by the same delta

    Proved: every mdot of finite words is finite.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P12A_RebaseAccWord P12B_RebaseGemmWord P12B1_RebaseWord16
                        P12F1_BaseDeltaLine P12G_RebaseInfer.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The switch and its return *)

(** Halvings the sum's base has room for. *)
Definition DEPTH : Z := 20.
(** The codes of the line that are used, on each side of the mirror. *)
Definition REACH : Z := 6700.

(** Distance m after k halvings: each one halves the base. *)
Definition mput (side : bool) (k m : Z) : word :=
  if DEPTH <? k then zero
  else let b := 2 ^ (DEPTH - k) in store sbp16 ((if side then m else - m) * b) b.

(** A word on the sum's line, its position taken from s. *)
Definition switch (s : Z) (w : word) : word :=
  match w with
  | Sent _ => w
  | On c b => let d := disp16 c b - s in mput (up16 c) (halvings d) (swell d)
  end.

(** The position whose distance is m: m less the gap and the delta there. *)
Fixpoint settle (i : nat) (m n : Z) : Z :=
  match i with
  | O => n
  | S i' => settle i' m (Z.max (- REACH) (Z.min REACH (m - GAP - delta n)))
  end.

(** Doublings that bring the sum between 2/3 and 4/3 of the gap. *)
Definition doublings (n : Z) : Z := Z.log2 (3 * n) - 15.
Definition brought (n j : Z) : Z := if 0 <=? j then rdiv n (2 ^ j) else n * 2 ^ (- j).
Definition back_pos (s n j : Z) : Z := s + rdiv (4 * n + (j - DEPTH) * LN2) 32.

Definition switch_back (s : Z) (a : word) : word :=
  match a with
  | Sent _ => a
  | On c _ => let n := Z.abs (anum sbp16 a) in let j := doublings n in
              if n =? 0 then zero
              else wput (up16 c) (back_pos s (settle 16 (brought n j) 0) j)
  end.

(** ** 2. The dot product *)

Definition live (q : qblk) : bool := existsb (fun c => negb (c =? 0)) (q_codes q).
(** The position of a block's top code, its base's scale b. *)
Definition top_of (f : fmt) (shift b : Z) : Z :=
  if rimmed f then shift else shift + rdiv (k_hi f * b) (frdx f).

Definition higher (a : option Z) (t : Z) : option Z :=
  Some (match a with None => t | Some u => Z.max u t end).

(** No product of the row, and not a0, is above this position. *)
Definition row_top (f : fmt) (ws xs : list qblk) (a0 : word) : Z :=
  let t0 := match a0 with Sent _ => None | On c b => Some (disp16 c b) end in
  match fold_left (fun a p =>
          if live (fst p) && live (snd p)
          then higher a (top_of f (q_shift (fst p)) (q_scale (fst p))
                         + top_of sbp8 (q_shift (snd p)) (q_scale (snd p)))
          else a) (combine ws xs) t0 with
  | None => 0 | Some t => t
  end.

Definition mterm (f : fmt) (s : Z) (w x : qblk) (p : Z * Z) : word :=
  switch (s - (q_shift w + q_shift x))
         (wmul (lift f (q_scale w) (fst p)) (lift sbp8 (q_scale x) (snd p))).

Definition mblk (f : fmt) (s : Z) (a : word) (q : qblk * qblk) : word :=
  fold_left (fun a p => acc_add sbp16 a (mterm f s (fst q) (snd q) p))
            (combine (q_codes (fst q)) (q_codes (snd q))) a.

Definition mdot (f : fmt) (ws xs : list qblk) (a0 : word) : word :=
  let s := row_top f ws xs a0 in
  switch_back s (fold_left (mblk f s) (combine ws xs) (switch s a0)).

(** ** 3. Everything stays finite *)

Lemma ok16 : fmt_ok sbp16.
Proof. split; cbn; lia. Qed.

Lemma ok_fin : forall a, acc_ok sbp16 a -> fin a.
Proof. intros a H. apply fin_bad. apply ok_good. exact H. Qed.

Lemma mput_ok : forall side k m, acc_ok sbp16 (mput side k m).
Proof.
  intros side k m. unfold mput. destruct (Z.ltb_spec DEPTH k) as [L | L]; [reflexivity |].
  cbv zeta. apply store_spec; [exact ok16 |]. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma switch_ok : forall s w, fin w -> acc_ok sbp16 (switch s w).
Proof. intros s [c | c b] H; [exact H | apply mput_ok]. Qed.

Lemma mblk_ok : forall f s q a, acc_ok sbp16 a -> acc_ok sbp16 (mblk f s a q).
Proof.
  intros f s q. unfold mblk. generalize (combine (q_codes (fst q)) (q_codes (snd q))) as l.
  induction l as [| p l IH]; intros a H; [exact H |]. cbn [fold_left]. apply IH.
  apply acc_add_spec; [exact ok16 | exact H |]. apply switch_ok, wmul_fin; apply lift_fin.
Qed.

Theorem switch_back_fin : forall s a, fin a -> fin (switch_back s a).
Proof.
  intros s [c | c b] H; [exact H |]. unfold switch_back. cbv zeta.
  destruct (_ =? 0); [reflexivity | apply wput_fin].
Qed.

Theorem mdot_fin : forall f ws xs a0, fin a0 -> fin (mdot f ws xs a0).
Proof.
  intros f ws xs a0 H. unfold mdot. cbv zeta. apply switch_back_fin, ok_fin.
  set (s := row_top _ _ _ _). generalize (switch_ok s a0 H). generalize (switch s a0) as a.
  generalize (combine ws xs) as l. induction l as [| q l IH]; intros a A; [exact A |].
  cbn [fold_left]. apply IH, mblk_ok, A.
Qed.
