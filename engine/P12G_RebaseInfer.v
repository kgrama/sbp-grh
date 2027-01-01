(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12G_RebaseInfer.v — the operations a stored model runs on.

    A model file holds IEEE numbers. Each becomes an SBP16 word, and a block
    of words becomes codes of SBP4 or SBP8 with one base and one shift:
      of_bin   m * 2^e as a word: its log is its displacement from 1.0
      qblk     the block: a position all its entries share, a base, and codes.
               The base is spent on the spread of the block and not on its
               distance from 1.0. It is a code of the rebase line (P12F1), on
               the fine or the coarse side of its mirror.
                 quant       the largest entry is on the top code, and the
                             base is the lowest that holds every entry (SBP8)
                 quant_near  every entry is divided by the largest, a position
                             subtract, so the line is 1 > entry > -1. The
                             finite codes are all inside it, half a step and
                             more from its ends, and only the largest is on
                             an end: code 14 is 1, code 1 is -1. Then
                             the base with the least squared error of the
                             entries' distances from the sign mirror, so a
                             large entry counts by its size; an entry nearer
                             to the mirror than to its code is zero (SBP4)
      keep_row a row of blocks as it is kept: each shift is an SBP16 word, all
               of them in the lowest base that holds every one
      dot      a block's products add as SBP16 words (P12B1 wadd), and the
               shifts of the two blocks are added to the position of the sum
               (the sum about the sign mirror is P12I mdot)
      wnorm    RMSNorm of words: the log of the root mean square subtracts
      wsoft    softmax of words (P12C)
      wsilu    x * sigmoid x of a word

    Proved: finite words in, finite words out, for each of them; every code
    of a block is on the line, and its base is finite; quant's base holds the block and
    the one below it does not (seek_fits, seek_low); no base has a smaller
    error than quant_near's (near_least), the largest entry is on the end of
    its side in every base (near_top), and every other entry is zero or a
    finite code on its own side (near_open).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P96c_CFChain P12A_RebaseAccWord P12B_RebaseGemmWord
                        P12B1_RebaseWord16 P12C_RebaseSoftmax P12D_RebaseNonlin
                        P12E_RebaseTransformer P12F_RebaseDiffusion
                        P12F1_BaseDeltaLine.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Words from a file *)

(** m * 2^e, m > 0. ln 2 is 45426 / 32 codes, the constant of ln16. *)
Definition bin_pos (m e : Z) : Z := ln16 m + kdiv ((e + 11) * 45426) 32.
Definition of_bin (side : bool) (m e : Z) : word :=
  if m =? 0 then zero else wput side (bin_pos m e).

(** ** 2. Blocks *)

Record qblk : Type := mk_qblk { q_shift : Z; q_base : Z; q_codes : list Z }.

(** The scale of the block's base; b below is always a scale. *)
Definition q_scale (q : qblk) : Z := bscale (q_base q).

(** The shift that puts position t on the top code at scale b. *)
Definition shift_of (f : fmt) (b t : Z) : Z := t - rdiv (k_hi f * b) (frdx f).

Definition pos_of (w : word) : Z := match w with Sent _ => 0 | On c b => disp16 c b end.

Fixpoint top_pos (ws : list word) : option Z :=
  match ws with
  | [] => None
  | Sent _ :: r => top_pos r
  | On c b :: r => let p := disp16 c b in
                   match top_pos r with None => Some p | Some t => Some (Z.max p t) end
  end.

(** Entries no code at scale b reaches once the block is shifted. *)
Definition misses (f : fmt) (b s : Z) (w : word) : bool :=
  match w with Sent _ => false | On c e => outside f b (disp16 c e - s) end.

(** Every entry of the block is inside the codes of base beta. *)
Definition holds (f : fmt) (t : Z) (ws : list word) (beta : Z) : bool :=
  let b := bscale beta in negb (existsb (misses f b (shift_of f b t)) ws).

(** Up the rebase line from a, by 2 ^ (k - 1), ..., 2, 1, past the bases that
    do not fit. The finite codes are 2 to 253. *)
Fixpoint seek (fit : Z -> bool) (k : nat) (a : Z) : Z :=
  match k with
  | O => a + 1
  | S j => let m := a + 2 ^ Z.of_nat j in
           seek fit j (if (m <=? 252) && negb (fit m) then m else a)
  end.

(** Zero, or a word that is not finite, has code 0. *)
Definition qcode (f : fmt) (b s : Z) (w : word) : Z :=
  match w with
  | Sent _ => 0
  | On c e => enc_code f b (up16 c) (disp16 c e - s)
  end.

(** A block with nothing in it has the base next to the mirror. *)
Definition quant (f : fmt) (ws : list word) : qblk :=
  match top_pos ws with
  | None => mk_qblk 0 128 (map (fun _ => 0) ws)
  | Some t => let beta := seek (holds f t ws) 8 1 in
              let s := shift_of f (bscale beta) t in
              mk_qblk s beta (map (qcode f (bscale beta) s) ws)
  end.

(** An entry at p divided by the largest, at t: the largest is at 1.0. *)
Definition divide (t p : Z) : Z := p - t.

(** The end of the positive side, after the last finite code. Its NOT is the
    end of the negative side. *)
Definition rim (f : fmt) : Z := 2 * fmsb f - 2.

(** A code's position below the end, where 1.0 is: the last finite code is
    half a step below, and the next ones a step each. *)
Definition rim_disp (f : fmt) (c b : Z) : Z :=
  let k := code_mag f c - rim f in
  if k =? 0 then 0 else rdiv ((2 * k + 1) * b) (2 * frdx f).

(** The code of a divided entry: 1.0 itself is the end, the rest are finite. *)
Definition rim_code (f : fmt) (b : Z) (side : bool) (d : Z) : Z :=
  let k := if d =? 0 then 0
           else Z.max (2 - fmsb f) (Z.min (-1) (rdiv (2 * d * frdx f - b) (2 * b))) in
  if side then rim f + k else 2 * fmsb f - 1 - (rim f + k).

(** A block of SBP4 is on the line between its ends, the others are about 1.0. *)
Definition rimmed (f : fmt) : bool := f_l f =? 2.
Definition line_disp (f : fmt) (c b : Z) : Z :=
  if rimmed f then rim_disp f c b else disp f c b.

(** The distance a code stands for. *)
Definition code_span (f : fmt) (b q : Z) : Z := if q =? 0 then 0 else span (rim_disp f q b).

(** The code of a divided entry, or zero if the sign mirror is nearer. *)
Definition near_code (f : fmt) (b : Z) (side : bool) (d : Z) : Z :=
  let q := rim_code f b side d in if 2 * span d <? code_span f b q then 0 else q.

Definition ncode (f : fmt) (b t : Z) (w : word) : Z :=
  match w with Sent _ => 0 | On c e => near_code f b (up16 c) (divide t (disp16 c e)) end.

Definition near_err (f : fmt) (t : Z) (ws : list word) (beta : Z) : Z :=
  let b := bscale beta in
  fold_left (fun a w => match w with
                        | Sent _ => a
                        | On c e => let d := divide t (disp16 c e) in
                                    let r := span d - code_span f b (near_code f b (up16 c) d) in
                                    a + r * r
                        end) ws 0.

(** The first of b and l where g is smallest; e is g b. *)
Fixpoint least (g : Z -> Z) (l : list Z) (b e : Z) : Z :=
  match l with
  | [] => b
  | x :: r => let y := g x in if y <? e then least g r x y else least g r b e
  end.

(** The finite codes of the rebase line after the first. *)
Definition bases : list Z := map Z.of_nat (seq 3 251).

Definition quant_near (f : fmt) (ws : list word) : qblk :=
  match top_pos ws with
  | None => mk_qblk 0 128 (map (fun _ => 0) ws)
  | Some t => let g := near_err f t ws in let beta := least g bases 2 (g 2) in
              mk_qblk t beta (map (ncode f (bscale beta) t) ws)
  end.

(** The shifts of a row as SBP16 words above the mirror, in one base. *)
Definition shift_code (b s : Z) : Z := enc_code sbp16 b true s.
Definition shift_at (b c : Z) : Z := disp sbp16 c b.
Definition shifts_fit (qs : list qblk) (beta : Z) : bool :=
  negb (existsb (fun q => outside sbp16 (bscale beta) (q_shift q)) qs).
Definition row_base (qs : list qblk) : Z := seek (shifts_fit qs) 8 1.
Definition keep_row (qs : list qblk) : list qblk :=
  let b := bscale (row_base qs) in
  map (fun q => mk_qblk (shift_at b (shift_code b (q_shift q))) (q_base q) (q_codes q)) qs.

(** The word a code stands for, before the block's shift and after it. *)
Definition lift (f : fmt) (b c : Z) : word :=
  if c =? 0 then zero else wput (up f c) (line_disp f c b).
Definition lift_at (f : fmt) (s b c : Z) : word :=
  if c =? 0 then zero else wput (up f c) (line_disp f c b + s).
Definition unquant (f : fmt) (q : qblk) : list word :=
  map (lift_at f (q_shift q) (q_scale q)) (q_codes q).

(** ** 3. Dots *)

(** A position added to a word. *)
Definition wshift (s : Z) (a : word) : word :=
  match a with Sent _ => a | On c b => wput (up16 c) (disp16 c b + s) end.

Definition blk_dot (f : fmt) (w x : qblk) : word :=
  fold_left (fun a p => wadd a (wmul (lift f (q_scale w) (fst p)) (lift sbp8 (q_scale x) (snd p))))
            (combine (q_codes w) (q_codes x)) zero.

Definition dot (f : fmt) (ws xs : list qblk) (a0 : word) : word :=
  fold_left (fun a p => wadd a (wshift (q_shift (fst p) + q_shift (snd p))
                                       (blk_dot f (fst p) (snd p))))
            (combine ws xs) a0.

(** A dot of plain words: the values of a head under its probabilities. *)
Definition wdot (ps vs : list word) : word :=
  fold_left (fun a p => wadd a (wmul (fst p) (snd p))) (combine ps vs) zero.

(** ** 4. Nonlinears on words *)

(** The word as a linear number, 2^11 to a unit. *)
Definition wnum (w : word) : Z :=
  match w with Sent _ => 0 | On c b => let u := unlog (disp16 c b) in
                                       if up16 c then u else - u end.

Definition dbl (ws : list word) : list Z :=
  flat_map (fun w => match w with Sent _ => [] | On c b => [2 * disp16 c b] end) ws.

(** The log of the root mean square; l2 is the sum's position. *)
Definition rms_pos (l2 n : Z) : Z := rdiv (l2 - ln16 (n * Q11)) 2.
Definition wnorm (ws : list word) : list word :=
  match dbl ws with
  | [] => map (fun _ => zero) ws
  | l => let h := rms_pos (total sum16 l) (Z.of_nat (length ws)) in map (wshift (- h)) ws
  end.

(** g is the temperature as a word. *)
Definition wsoft (g : word) (ws : list word) : list word :=
  map (wput true) (logp sum16 1 1 (map (fun w => wnum (wmul g w)) ws)).

Definition wsilu (w : word) : word :=
  match w with Sent _ => w
             | On c b => wput (up16 c) (disp16 c b + logsig sum16 (wnum w)) end.

(** ** 5. Everything stays finite *)

Lemma of_bin_fin : forall s m e, fin (of_bin s m e).
Proof. intros. unfold of_bin. destruct (m =? 0); [reflexivity | apply wput_fin]. Qed.

Lemma lift_fin : forall f b c, fin (lift f b c).
Proof. intros. unfold lift. destruct (c =? 0); [reflexivity | apply wput_fin]. Qed.

Lemma lift_at_fin : forall f s b c, fin (lift_at f s b c).
Proof. intros. unfold lift_at. destruct (c =? 0); [reflexivity | apply wput_fin]. Qed.

Lemma wshift_fin : forall s a, fin a -> fin (wshift s a).
Proof. intros s [c | c b] H; [exact H | apply wput_fin]. Qed.

(** Every code is 0 or a finite code of f. *)
Theorem quant_codes : forall f ws, fmt_ok f ->
  Forall (fun c => c = 0 \/ 2 <= c <= 2 * fmsb f - 3) (q_codes (quant f ws)).
Proof.
  intros f ws Hf. unfold quant.
  destruct (top_pos ws); cbv zeta; cbn [q_codes]; apply Forall_map, Forall_forall.
  - intros [c | c e] _; [left; reflexivity | right; apply enc_code_range; exact Hf].
  - intros w _. left. reflexivity.
Qed.

Lemma seek_spec : forall fit k a, 1 <= a <= 252 -> (a = 1 \/ fit a = false) ->
  252 < a + 2 ^ Z.of_nat k \/ fit (a + 2 ^ Z.of_nat k) = true ->
  let b := seek fit k a in
  2 <= b <= 253 /\ (b = 253 \/ fit b = true) /\ (b = 2 \/ fit (b - 1) = false).
Proof.
  intros fit k. induction k as [| j IH]; intros a A L H.
  - cbn [seek Z.of_nat] in *. change (2 ^ 0) with 1 in H. cbv zeta.
    replace (a + 1 - 1) with a by ring. split; [lia |]. split.
    + destruct H as [H | H]; [left; lia | right; exact H].
    + destruct L as [L | L]; [left; lia | right; exact L].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia. cbn [seek].
    assert (P : 0 < 2 ^ Z.of_nat j) by (apply Z.pow_pos_nonneg; lia).
    set (s := 2 ^ Z.of_nat j) in *. cbv zeta.
    destruct (Z.leb_spec (a + s) 252) as [M | M]; cbn [andb];
      [destruct (fit (a + s)) eqn:F; cbn [negb] |]; apply IH;
      first [ lia | assumption | right; exact F | left; lia
            | replace (a + s + s) with (a + 2 * s) by ring; exact H ].
Qed.

Lemma seek_start : forall fit, let b := seek fit 8 1 in
  2 <= b <= 253 /\ (b = 253 \/ fit b = true) /\ (b = 2 \/ fit (b - 1) = false).
Proof.
  intros fit. apply seek_spec; [lia | left; reflexivity | left].
  change (2 ^ Z.of_nat 8) with 256. lia.
Qed.

(** The base holds the block, or is the last one. *)
Theorem seek_fits : forall fit, seek fit 8 1 = 253 \/ fit (seek fit 8 1) = true.
Proof. intros fit. apply seek_start. Qed.
(** The base below it does not, or it is the first one. *)
Theorem seek_low : forall fit, seek fit 8 1 = 2 \/ fit (seek fit 8 1 - 1) = false.
Proof. intros fit. apply seek_start. Qed.

(** The base is a finite code of the rebase line. *)
Theorem quant_base : forall f ws, 2 <= q_base (quant f ws) <= 253.
Proof.
  intros f ws. unfold quant. destruct (top_pos ws); cbv zeta; cbn [q_base]; [| lia].
  apply seek_start.
Qed.

(** A shift is a finite word above the mirror, and its base is finite. *)
Theorem shift_code_up : forall b s,
  2 <= shift_code b s <= 65533 /\ up16 (shift_code b s) = true.
Proof.
  intros b s. assert (H : fmt_ok sbp16) by (split; cbn; lia).
  destruct facts16 as [F _]. unfold shift_code, up16.
  pose proof (enc_code_range sbp16 H b true s) as R. rewrite F in R.
  split; [lia | apply enc_side, H].
Qed.

Theorem row_base_fin : forall qs, 2 <= row_base qs <= 253.
Proof. intros qs. unfold row_base. apply seek_start. Qed.

(** A shift inside the codes reads back within half a code of its base. *)
Theorem shift_near : forall b s, 0 < b -> outside sbp16 b s = false ->
  2 * 2048 * Z.abs (shift_at b (shift_code b s) - s) <= b + 2048.
Proof.
  intros b s Hb Ho. destruct facts16 as [F1 [F2 [F3 F4]]].
  assert (K0 : k_lo sbp16 = -16384) by reflexivity.
  assert (K1 : k_hi sbp16 = 16381) by reflexivity.
  unfold outside in Ho. destruct (Z.eqb_spec b 0); [lia |].
  apply negb_false_iff, andb_true_iff in Ho. destruct Ho as [H1 H2].
  apply Z.leb_le in H1, H2.
  assert (K : k_of sbp16 b s = rdiv (s * 2048) b).
  { unfold k_of. destruct (Z.eqb_spec b 0); [lia |].
    rewrite F3, Z.sgn_pos, Z.abs_eq, Z.mul_1_l by lia. reflexivity. }
  unfold shift_at, disp, shift_code, enc_code. cbv zeta.
  rewrite Z.min_r, Z.max_r by lia. rewrite K0, K1, K in *.
  set (k := rdiv (s * 2048) b) in *.
  assert (M : code_mag sbp16 (fone sbp16 + k) = fone sbp16 + k).
  { unfold code_mag. destruct (Z.leb_spec (fmsb sbp16) (fone sbp16 + k)); lia. }
  rewrite M, F3. replace (fone sbp16 + k - fone sbp16) with k by lia.
  pose proof (rdiv_bounds (s * 2048) b Hb) as R1. fold k in R1.
  pose proof (rdiv_bounds (k * b) 2048 ltac:(lia)) as R2. lia.
Qed.

Lemma rim_code_side : forall f b side d, fmt_ok f ->
  up f (rim_code f b side d) = side /\ fmsb f <= code_mag f (rim_code f b side d) <= rim f /\
  (d <> 0 -> code_mag f (rim_code f b side d) < rim f) /\ 1 <= rim_code f b side d <= rim f.
Proof.
  intros f b side d Hf. destruct (fmt_facts f Hf) as [F1 _].
  unfold rim_code, rim, up, code_mag. cbv zeta.
  destruct (Z.eqb_spec d 0); destruct side;
    repeat match goal with |- context [?a <=? ?c] => destruct (Z.leb_spec a c) end;
    repeat split; intros; try reflexivity; lia.
Qed.

Theorem near_codes : forall f ws, fmt_ok f ->
  Forall (fun c => 0 <= c <= rim f) (q_codes (quant_near f ws)).
Proof.
  intros f ws Hf. unfold quant_near.
  destruct (top_pos ws); cbv zeta; cbn [q_codes]; apply Forall_map, Forall_forall.
  - intros [c | c e] _; unfold ncode, near_code; cbv zeta; [unfold rim; destruct (fmt_facts f Hf); lia |].
    match goal with |- context [rim_code ?g ?b ?s ?d] =>
      destruct (rim_code_side g b s d Hf) as [_ [_ [_ R]]] end.
    destruct (_ <? _); lia.
  - intros w _. unfold rim. destruct (fmt_facts f Hf). lia.
Qed.

Lemma least_spec : forall g l b, let r := least g l b (g b) in
  In r (b :: l) /\ forall x, In x (b :: l) -> g r <= g x.
Proof.
  intros g l. induction l as [| y l IH]; intros b; cbn [least].
  - split; [left; reflexivity |]. intros x [<- | []]. lia.
  - cbv zeta. destruct (Z.ltb_spec (g y) (g b)) as [L | L].
    + destruct (IH y) as [I M]. split; [right; exact I |].
      intros x [<- | X]; [| apply M; exact X]. pose proof (M y (or_introl eq_refl)). lia.
    + destruct (IH b) as [I M]. split.
      * destruct I as [I | I]; [left; exact I | right; right; exact I].
      * intros x [<- | [<- | X]]; [apply M; left; reflexivity | | apply M; right; exact X].
        pose proof (M b (or_introl eq_refl)). lia.
Qed.

Lemma bases_in : forall x, In x (2 :: bases) <-> 2 <= x <= 253.
Proof.
  intros x. unfold bases. cbn [In]. rewrite in_map_iff. split.
  - intros [<- | [n [<- N]]]; [lia |]. apply in_seq in N. lia.
  - intros H. destruct (Z.eq_dec x 2) as [-> | D]; [left; reflexivity | right].
    exists (Z.to_nat x). split; [lia |]. apply in_seq. lia.
Qed.

(** No finite base leaves a smaller error. *)
Theorem near_least : forall f t ws beta, 2 <= beta <= 253 ->
  let g := near_err f t ws in g (least g bases 2 (g 2)) <= g beta.
Proof. intros f t ws beta H g. apply least_spec, bases_in, H. Qed.

Theorem near_base : forall f ws, 2 <= q_base (quant_near f ws) <= 253.
Proof.
  intros f ws. unfold quant_near. destruct (top_pos ws); cbv zeta; cbn [q_base]; [| lia].
  apply bases_in, least_spec.
Qed.

(** The largest entry divided by itself is on the end of its side. *)
Theorem near_top : forall f b t side, fmt_ok f ->
  near_code f b side (divide t t) = (if side then rim f else 2 * fmsb f - 1 - rim f) /\
  rim_disp f (near_code f b side (divide t t)) b = 0.
Proof.
  intros f b t side Hf. destruct (fmt_facts f Hf) as [F1 _].
  unfold divide. rewrite Z.sub_diag.
  assert (E : rim_code f b side 0 = if side then rim f else 2 * fmsb f - 1 - rim f).
  { unfold rim_code. rewrite Z.eqb_refl. cbv zeta. destruct side; lia. }
  assert (M : code_mag f (rim_code f b side 0) = rim f).
  { rewrite E. unfold code_mag, rim. destruct side;
      match goal with |- context [?a <=? ?c] => destruct (Z.leb_spec a c) end; lia. }
  assert (D : rim_disp f (rim_code f b side 0) b = 0).
  { unfold rim_disp. rewrite M, Z.sub_diag. reflexivity. }
  assert (S : span 0 = 16384) by reflexivity.
  assert (N : near_code f b side 0 = rim_code f b side 0).
  { unfold near_code, code_span. cbv zeta. rewrite D, S.
    destruct (_ =? 0); reflexivity. }
  rewrite N. split; [exact E | exact D].
Qed.

(** Any other entry is zero or a finite code on its own side. *)
Theorem near_open : forall f b side d, fmt_ok f -> d <> 0 ->
  let q := near_code f b side d in
  q = 0 \/ (up f q = side /\ 2 <= q <= 2 * fmsb f - 3).
Proof.
  intros f b side d Hf Hd. cbv zeta. unfold near_code. cbv zeta.
  destruct (_ <? _); [left; reflexivity | right].
  destruct (rim_code_side f b side d Hf) as [U [L [T R]]]. specialize (T Hd).
  split; [exact U |]. destruct (fmt_facts f Hf) as [F1 _].
  unfold code_mag, rim in *. destruct (Z.leb_spec (fmsb f) (rim_code f b side d)); lia.
Qed.

Lemma fold_fin : forall (A : Type) (g : A -> word) l a, (forall x, fin (g x)) -> fin a ->
  fin (fold_left (fun a p => wadd a (g p)) l a).
Proof.
  intros A g l. induction l as [| x l IH]; intros a G H; [exact H |].
  cbn [fold_left]. apply IH; [exact G |]. apply wadd_fin; [exact H | apply G].
Qed.

Lemma blk_dot_fin : forall f w x, fin (blk_dot f w x).
Proof.
  intros. apply (fold_fin _ (fun p => wmul (lift f (q_scale w) (fst p)) (lift sbp8 (q_scale x) (snd p))));
    [| reflexivity]. intros p. apply wmul_fin; apply lift_fin.
Qed.

Theorem dot_fin : forall f ws xs a0, fin a0 -> fin (dot f ws xs a0).
Proof.
  intros f ws xs a0 H. apply (fold_fin _ (fun p => wshift (q_shift (fst p) + q_shift (snd p))
                                                     (blk_dot f (fst p) (snd p)))); [| exact H].
  intros p. apply wshift_fin, blk_dot_fin.
Qed.

Theorem wdot_fin : forall ps vs, Forall fin ps -> Forall fin vs -> fin (wdot ps vs).
Proof.
  intros ps vs Hp Hv. unfold wdot. generalize (eq_refl : fin zero). generalize zero as a.
  revert vs Hv. induction Hp as [| p ps P _ IH]; intros vs Hv a A; [exact A |].
  destruct Hv as [| v vs V Hv]; [exact A |]. cbn [combine fold_left fst snd].
  apply IH; [exact Hv |]. apply wadd_fin; [exact A | apply wmul_fin; assumption].
Qed.

Theorem wnorm_fin : forall ws, Forall fin ws -> Forall fin (wnorm ws).
Proof.
  intros ws H. unfold wnorm. destruct (dbl ws); cbv zeta; apply Forall_map.
  - apply Forall_forall. intros w _. reflexivity.
  - eapply Forall_impl; [| exact H]. intros w W. apply wshift_fin. exact W.
Qed.

Theorem wsoft_fin : forall g ws, Forall fin (wsoft g ws).
Proof. intros. apply Forall_map, Forall_forall. intros p _. apply wput_fin. Qed.

Theorem wsilu_fin : forall w, fin w -> fin (wsilu w).
Proof. intros [c | c b] H; [exact H | apply wput_fin]. Qed.
