(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12B_RebaseGemmWord.v — the N36 dot, GEMV and GEMM at the SBP word line,
    and the choice of a block's base.

    sbp_dot, sbp_gemv and sbp_gemm are N36 ldot, lgemv and lgemm applied to
    P12A sbp_line. Nothing is redefined for words.

    The splits are arguments: fl the product word, fb the line the bases are
    read on, fw and fx the operands, fa the sum. gemv_4_8 and gemm_4_8 fix
      SBP4 * SBP8 -> SBP8      SBP8 + SBP8 -> SBP16      bases on SBP16.

    Zero is the P12A sentinel: a zero operand gives a zero product, a zero
    product leaves the sum as it is, and an empty or cancelled sum is zero.

    A block's weights are not divided by a scale. Candidate bases are tried in
    the order given, raised or lowered, until at most `budget` weights fall
    outside the code's range; those take the end code (pick_base, enc).

      pick_base_first   the first candidate within the budget is taken
      enc_err           a weight in range is within half a code of its
                        position, in the chosen base
      sbp_dot_spec      for any number of terms the accumulator is a finite
                        sum, within n codes of the largest base used (peak)
                        of the signed sum of the products' sign-mirror
                        distances
      run_exact         and equal to it while the sum needs no rebase
      wterm_line        a term is within one code of the continuous line's
      sbp_dot_nan       an infinity or NaN operand gives NaN
      sbp_gemv_out, sbp_gemm_out   every output is such a dot product

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N05_ContinuousLine N36_RebaseAccLine P12A_RebaseAccWord.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The algorithms at the word line *)

Definition sbp_dot (fl fb fw fx fa : fmt) := ldot (sbp_line fl fb fw fx fa).
Definition sbp_gemv (fl fb fw fx fa : fmt) := lgemv (sbp_line fl fb fw fx fa).
Definition sbp_gemm (fl fb fw fx fa : fmt) := lgemm (sbp_line fl fb fw fx fa).

Definition sbp4 : fmt := mk_fmt 2 2.
Definition sbp8 : fmt := mk_fmt 3 5.
Definition sbp16 : fmt := mk_fmt 5 11.

Definition mul_4_8 := w_mul sbp8 sbp16 sbp4 sbp8.
Definition add_8_8 := add_wide sbp8 sbp16.
Definition dot_4_8 := sbp_dot sbp8 sbp16 sbp4 sbp8 sbp16.
Definition gemv_4_8 := sbp_gemv sbp8 sbp16 sbp4 sbp8 sbp16.
Definition gemm_4_8 := sbp_gemm sbp8 sbp16 sbp4 sbp8 sbp16.

(** ** 2. A block's base *)

(** A source weight is a word of fs; its base counts codes of the base line.
    Its displacement from 1.0 is the same on either side of the sign mirror. *)
Definition disp (fs : fmt) (c b : Z) : Z :=
  rdiv ((code_mag fs c - fone fs) * b) (frdx fs).

Definition k_lo (f : fmt) : Z := fmsb f - fone f.
Definition k_hi (f : fmt) : Z := fmsb f + dmax f - fone f.

(** The nearest code distance in base b. In base 1 every code sits at 1.0. *)
Definition k_of (f : fmt) (b d : Z) : Z :=
  if b =? 0 then 0 else rdiv (Z.sgn b * d * frdx f) (Z.abs b).

Definition outside (f : fmt) (b d : Z) : bool :=
  if b =? 0 then negb (d =? 0)
  else negb ((k_lo f <=? k_of f b d) && (k_of f b d <=? k_hi f)).

(** Sentinels are off the line, so no base leaves them outside. *)
Fixpoint count_out (fs f : fmt) (b : Z) (ws : list word) : Z :=
  match ws with
  | [] => 0
  | Sent _ :: r => count_out fs f b r
  | On c e :: r => (if outside f b (disp fs c e) then 1 else 0) + count_out fs f b r
  end.

(** The first base that fits the bulk; the last candidate if none does. *)
Fixpoint pick_base (fs f : fmt) (budget : Z) (ws : list word) (b : Z) (cands : list Z) : Z :=
  if count_out fs f b ws <=? budget then b
  else match cands with [] => b | b' :: r => pick_base fs f budget ws b' r end.

(** The code at displacement d in base b, on a side; an outlier takes the
    end code. *)
Definition enc_code (f : fmt) (b : Z) (side : bool) (d : Z) : Z :=
  let c := fone f + Z.max (k_lo f) (Z.min (k_hi f) (k_of f b d)) in
  if side then c else 2 * fmsb f - 1 - c.

Definition enc (fs f : fmt) (b : Z) (w : word) : word :=
  if bad fs w then nan f
  else match w with
       | Sent _ => zero
       | On c e => On (enc_code f b (up fs c) (disp fs c e)) b
       end.

Definition enc_block (fs f : fmt) (budget b : Z) (cands : list Z) (ws : list word)
  : list word :=
  let b' := pick_base fs f budget ws b cands in map (enc fs f b') ws.

Theorem pick_base_first : forall fs f budget ws cands b,
  let r := pick_base fs f budget ws b cands in
  (exists pre post, b :: cands = pre ++ r :: post /\
     forall s, In s pre -> budget < count_out fs f s ws) /\
  (count_out fs f r ws <= budget \/ forall s, In s (b :: cands) -> budget < count_out fs f s ws).
Proof.
  intros fs f budget ws. induction cands as [| b' r IH]; intros b; cbv zeta; simpl.
  - destruct (Z.leb_spec (count_out fs f b ws) budget) as [L | L];
      (split; [exists [], []; split; [reflexivity | intros s []] |]).
    + left. exact L.
    + right. intros s [<- | []]. exact L.
  - destruct (Z.leb_spec (count_out fs f b ws) budget) as [L | L].
    + split; [exists [], (b' :: r); split; [reflexivity | intros s []] | left; exact L].
    + destruct (IH b') as [[pre [post [E H]]] D]. cbv zeta in D. split.
      * exists (b :: pre), post. split; [rewrite E; reflexivity |].
        intros s [<- | Hs]; [exact L | apply H; exact Hs].
      * destruct D as [D | D]; [left; exact D | right].
        intros s [<- | Hs]; [exact L | apply D; exact Hs].
Qed.

Section Encode.
Variable f : fmt.
Hypothesis Hf : fmt_ok f.

Lemma enc_code_range : forall b side d, 2 <= enc_code f b side d <= 2 * fmsb f - 3.
Proof.
  intros b side d. destruct (fmt_facts f Hf) as [F1 [F2 _]].
  unfold enc_code, k_lo, k_hi, dmax. cbv zeta. destruct side; lia.
Qed.

(** Only a bad source gives a bad word, and the side is the source's. *)
Theorem enc_good : forall fs b w, bad fs w = false -> bad f (enc fs f b w) = false.
Proof.
  intros fs b w H. unfold enc. rewrite H. destruct w as [c | c e]; [reflexivity |].
  cbn [bad]. apply good_range. apply enc_code_range.
Qed.

Theorem enc_side : forall b side d, up f (enc_code f b side d) = side.
Proof.
  intros b side d. destruct (fmt_facts f Hf) as [F1 [F2 _]].
  unfold up, enc_code, k_lo, k_hi, dmax. cbv zeta.
  destruct side; [apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.

Theorem enc_err : forall b side d, outside f b d = false ->
  (Rabs (IZR ((code_mag f (enc_code f b side d) - fone f) * b) / IZR (frdx f) - IZR d)
   <= IZR (Z.abs b) / (2 * IZR (frdx f)))%R.
Proof.
  intros b side d0 Ho. destruct (fmt_facts f Hf) as [F1 [F2 F3]].
  assert (HP : (0 < IZR (frdx f))%R) by (apply IZR_lt; lia).
  unfold outside in Ho. destruct (Z.eqb_spec b 0) as [-> | Hb].
  { apply negb_false_iff, Z.eqb_eq in Ho. rewrite Ho, Z.mul_0_r. simpl.
    unfold Rdiv. rewrite !Rmult_0_l, Rminus_0_r, Rabs_R0. lra. }
  apply negb_false_iff, andb_true_iff in Ho. destruct Ho as [H1 H2].
  apply Z.leb_le in H1, H2.
  assert (E : code_mag f (enc_code f b side d0) - fone f = k_of f b d0).
  { unfold enc_code. cbv zeta. rewrite Z.min_r, Z.max_r by lia.
    unfold code_mag, k_lo, k_hi, dmax in *.
    destruct side;
      match goal with |- context [?a <=? ?c] => destruct (Z.leb_spec a c) end; lia. }
  rewrite E. unfold k_of. destruct (Z.eqb_spec b 0); [contradiction |].
  assert (Hab : 0 < Z.abs b) by lia.
  pose proof (rdiv_err (Z.sgn b * d0 * frdx f) (Z.abs b) Hab) as R.
  set (k := rdiv _ _) in *. apply IZR_lt in Hab.
  assert (Sg : (IZR b = IZR (Z.sgn b) * IZR (Z.abs b))%R)
    by (rewrite <- mult_IZR, Z.mul_comm, Z.abs_sgn; reflexivity).
  assert (S1 : (IZR (Z.sgn b) * IZR (Z.sgn b) = 1)%R)
    by (rewrite <- mult_IZR; f_equal; destruct b; [contradiction | |]; reflexivity).
  assert (S2 : (Rabs (IZR (Z.sgn b)) = 1)%R)
    by (rewrite <- abs_IZR; f_equal; destruct b; [contradiction | |]; reflexivity).
  rewrite !mult_IZR in *. rewrite Sg.
  set (s := IZR (Z.sgn b)) in *. set (B := IZR (Z.abs b)) in *.
  set (P := IZR (frdx f)) in *. set (d := IZR d0) in *.
  replace (IZR k * (s * B) / P - d)%R with (s * (IZR k - s * d * P / B) * (B / P))%R.
  2: { transitivity (IZR k * (s * B) / P - s * s * d)%R; [field; lra | rewrite S1; ring]. }
  assert (HQ : (0 < B / P)%R) by (apply Rdiv_lt_0_compat; lra).
  rewrite !Rabs_mult, S2, (Rabs_pos_eq (B / P)) by lra.
  replace (B / (2 * P))%R with (1 / 2 * (B / P))%R by (field; lra).
  rewrite Rmult_1_l. apply Rmult_le_compat_r; [lra | exact R].
Qed.
End Encode.

(** ** 3. Dot product *)

Section Word.

Variables fl fb fw fx fa : fmt.
Hypothesis Hl : fmt_ok fl.
Hypothesis Hbl : fmt_ok fb.
Hypothesis Hw : fmt_ok fw.
Hypothesis Hx : fmt_ok fx.
Hypothesis Ha : fmt_ok fa.
(** The sum's split holds every product word. *)
Hypothesis Hd : dmax fl <= dmax fa.
Hypothesis Hr : (frdx fl | frdx fa).

Definition pair_bad (p : opnd * opnd) : bool := bad fw (fst p) || bad fx (snd p).

(** The product's position on the product line. *)
Definition wpos (c b d e : Z) : Z :=
  line_add (fone fl) (wplace fl fb fw c b) (wplace fl fb fx d e).

(** One term: the product's distance from the sign mirror on its side; none
    when an operand is zero. *)
Definition wterm (p : opnd * opnd) : Z :=
  match p with
  | (On c b, On d e) => code_sg fw c * code_sg fx d * mdist fl (wpos c b d e)
  | _ => 0
  end.

Definition wsum (ps : list (opnd * opnd)) : Z := fold_right (fun p s => wterm p + s) 0 ps.

Lemma sg_abs : forall f c, Z.abs (code_sg f c) = 1.
Proof. intros f c. unfold code_sg. destruct (up f c); reflexivity. Qed.

Lemma w_mul_term : forall c b d e, pair_bad (On c b, On d e) = false ->
  w_mul fl fb fw fx (On c b) (On d e) = store fl (wterm (On c b, On d e) * frdx fl) (frdx fl).
Proof.
  intros c b d e H. unfold pair_bad in H. cbn [fst snd] in H. unfold w_mul. rewrite H.
  cbv zeta. fold (wpos c b d e). cbn [wterm]. unfold code_sg.
  destruct (up fw c), (up fx d); cbn [eqb]; f_equal; lia.
Qed.

Let run := fold_left (lstep (sbp_line fl fb fw fx fa)).

(** The product word as the sum receives it. *)
Definition wide (p : opnd * opnd) : acc :=
  match p with
  | (On _ _, On _ _) => widen fl fa (store fl (wterm p * frdx fl) (frdx fl))
  | _ => zero
  end.

Lemma step_eq : forall a p, pair_bad p = false ->
  lstep (sbp_line fl fb fw fx fa) a p = acc_add fa a (wide p).
Proof.
  intros a [w x] H. unfold lstep, sbp_line. cbn [s_add s_switch s_mul fst snd]. f_equal.
  destruct w as [c | c b]; [| destruct x as [d | d e]].
  - unfold w_mul. unfold pair_bad in H. cbn [fst snd] in H. rewrite H. reflexivity.
  - unfold w_mul. unfold pair_bad in H. cbn [fst snd] in H. rewrite H. reflexivity.
  - rewrite w_mul_term by exact H. reflexivity.
Qed.

(** Within half a code of its base; all the rounding is the product word's. *)
Lemma wide_spec : forall p, acc_ok fa (wide p) /\
  2 * Z.abs (anum fa (wide p) - wterm p * frdx fa) <= wb (wide p).
Proof.
  intros p. destruct (fmt_facts fl Hl) as [_ [_ HR]].
  assert (Z0 : wterm p = 0 -> wide p = zero ->
    acc_ok fa (wide p) /\ 2 * Z.abs (anum fa (wide p) - wterm p * frdx fa) <= wb (wide p)).
  { intros E1 E2. rewrite E1, E2. split; [reflexivity | cbn; lia]. }
  destruct p as [[c | c b] [d | d e]]; try (apply Z0; reflexivity). clear Z0.
  cbn [wide]. set (t := wterm _).
  destruct (store_spec fl Hl (t * frdx fl) (frdx fl) ltac:(lia)) as [T1 [_ T3]].
  destruct (scale_pos fl fa Hl Ha Hr) as [S1 S2].
  destruct (widen_spec fl fa Hl Ha Hd Hr _ T1) as [W1 [W2 W3]].
  split; [exact W1 |]. rewrite W2, W3. set (k := frdx fa / frdx fl) in *. rewrite <- S2 at 1.
  rewrite Z.mul_assoc, <- Z.mul_sub_distr_r, Z.abs_mul, (Z.abs_eq k), Z.mul_assoc by lia.
  apply Z.mul_le_mono_nonneg_r; [lia | exact T3].
Qed.

(** In range the product word is exact. *)
Lemma wide_exact : forall c b d e, let p := (On c b, On d e) in
  Z.abs (wterm p) <= dmax fl -> wide p = On (enc_d fa (wterm p)) (frdx fa).
Proof.
  intros c b d e p H. destruct (fmt_facts fl Hl) as [_ [_ HR]].
  destruct (scale_pos fl fa Hl Ha Hr) as [_ S2]. unfold p in *. cbn [wide].
  set (t := wterm _) in *. rewrite (store_exact fl) by (assumption || lia). unfold widen.
  cbn [bad]. rewrite (P12A_RebaseAccWord.enc_good fl Hl), (dist_enc fl Hl), S2 by exact H.
  reflexivity.
Qed.

(** The largest base of any term or partial sum. *)
Fixpoint peak (l : list (opnd * opnd)) (a : acc) : Z :=
  match l with
  | [] => 0
  | p :: r => let t := wide p in
              let a' := acc_add fa a t in Z.max (Z.max (wb t) (wb a')) (peak r a')
  end.

Lemma run_spec : forall l a, acc_ok fa a -> existsb pair_bad l = false ->
  let r := run l a in
  acc_ok fa r /\
  Z.abs (anum fa r - (anum fa a + wsum l * frdx fa)) <= Z.of_nat (length l) * peak l a.
Proof.
  destruct (fmt_facts fa Ha) as [_ [_ HR]].
  induction l as [| p l IH]; intros a Hg Hb; cbv zeta.
  - simpl. split; [exact Hg |]. lia.
  - cbn [existsb] in Hb. apply orb_false_iff in Hb. destruct Hb as [Hp Hb].
    unfold run in *. cbn [fold_left peak]. cbv zeta. rewrite step_eq by exact Hp.
    destruct (wide_spec p) as [T1 T3]. set (t := wide p) in *.
    destruct (acc_add_spec fa Ha a t Hg T1) as [A1 A2].
    destruct (IH _ A1 Hb) as [R1 R2]. split; [exact R1 |].
    cbn [length wsum fold_right]. fold (wsum l). rewrite Nat2Z.inj_succ.
    set (r := fold_left _ l _) in *. set (a' := acc_add fa a t) in *.
    set (P := Z.max (Z.max (wb t) (wb a')) (peak l a')).
    assert (Z.of_nat (length l) * peak l a' <= Z.of_nat (length l) * P)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    rewrite Z.mul_add_distr_r, Z.mul_succ_l. lia.
Qed.

Theorem sbp_dot_spec : forall ws xs a, acc_ok fa a ->
  existsb pair_bad (combine ws xs) = false ->
  let r := sbp_dot fl fb fw fx fa a ws xs in
  acc_ok fa r /\
  Z.abs (anum fa r - (anum fa a + wsum (combine ws xs) * frdx fa))
  <= Z.of_nat (length (combine ws xs)) * peak (combine ws xs) a.
Proof. intros ws xs a. exact (run_spec (combine ws xs) a). Qed.

(** From the sum d on, every term is on the line and in range, and no partial
    sum leaves the range, cancels or crosses. *)
Fixpoint fits (d : Z) (l : list (opnd * opnd)) : Prop :=
  match l with
  | [] => True
  | p :: r => (exists c b e g, p = (On c b, On e g)) /\
              Z.abs (wterm p) <= dmax fl /\ Z.abs (d + wterm p) <= dmax fa /\
              d + wterm p <> 0 /\ crossed d (d + wterm p) = false /\ fits (d + wterm p) r
  end.

Theorem run_exact : forall l d, Z.abs d <= dmax fa -> existsb pair_bad l = false ->
  fits d l -> run l (On (enc_d fa d) (frdx fa)) = On (enc_d fa (d + wsum l)) (frdx fa).
Proof.
  destruct (fmt_facts fa Ha) as [_ [_ HR]].
  induction l as [| p l IH]; intros d Hd' Hb HF.
  - simpl. rewrite Z.add_0_r. reflexivity.
  - cbn [existsb] in Hb. apply orb_false_iff in Hb. destruct Hb as [Hp Hb].
    destruct HF as [[c [b [e [g ->]]]] [F1 [F2 [F3 [F4 F5]]]]].
    unfold run in *. cbn [fold_left]. rewrite step_eq, wide_exact by assumption.
    rewrite (acc_add_exact fa Ha) by (assumption || lia).
    rewrite IH by assumption. cbn [wsum fold_right]. fold (wsum l).
    rewrite Z.add_assoc. reflexivity.
Qed.

(** The same operands on the N36 continuous line. *)
Definition rterm (c b d e : Z) : R :=
  term (IZR (fone fl)) (IZR (fmsb fl)) (IZR (frdx fw)) (IZR (frdx fx))
       (IZR (fone fw)) (IZR (fone fx)) (dec fl fb fw c b, dec fl fb fx d e).

(** A product not below the smallest positive code. *)
Lemma wterm_line : forall c b d e, fmsb fl <= wpos c b d e ->
  (Rabs (IZR (wterm (On c b, On d e)) - rterm c b d e) <= 1)%R.
Proof.
  intros c b d e H. cbn [wterm]. unfold mdist. rewrite Z.max_r by lia.
  unfold rterm, term, mul_pos, wpos, line_add, omul_raw, cline_add, N05a_ContinuousCore.cline_add.
  cbn [fst snd]. fold (rplace fl fb fw c b) (rplace fl fb fx d e).
  pose proof (place_err fl fb fw c b Hbl Hw) as E1. pose proof (place_err fl fb fx d e Hbl Hx) as E2.
  cbn [dec bo_sg]. rewrite !mult_IZR, !minus_IZR, plus_IZR.
  match goal with |- (Rabs (?s * ?a - ?s * ?b) <= 1)%R =>
    replace (s * a - s * b)%R with (s * (a - b))%R by ring end.
  rewrite Rabs_mult, <- mult_IZR, <- abs_IZR.
  assert (S : (IZR (Z.abs (code_sg fw c * code_sg fx d)) <= 1)%R).
  { apply IZR_le. rewrite Z.abs_mul, !sg_abs. lia. }
  rewrite <- (Rmult_1_r 1).
  apply Rmult_le_compat; [apply IZR_le; lia | apply Rabs_pos | exact S |].
  match goal with |- (Rabs ?y <= 1)%R =>
    replace y with ((IZR (wplace fl fb fw c b) - rplace fl fb fw c b)
                    + (IZR (wplace fl fb fx d e) - rplace fl fb fx d e))%R by ring end.
  eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Lemma run_nan : forall l, run l (nan fa) = nan fa.
Proof.
  induction l as [| p l IH]; [reflexivity |]. unfold run in *. cbn [fold_left].
  replace (lstep (sbp_line fl fb fw fx fa) (nan fa) p) with (nan fa); [exact IH |].
  unfold lstep, sbp_line. cbn [s_add]. unfold acc_add. rewrite (nan_bad fa Ha). reflexivity.
Qed.

Theorem sbp_dot_nan : forall ws xs a, existsb pair_bad (combine ws xs) = true ->
  sbp_dot fl fb fw fx fa a ws xs = nan fa.
Proof.
  intros ws xs. unfold sbp_dot, ldot. generalize (combine ws xs).
  induction l as [| p l IH]; intros a H; [discriminate |].
  cbn [existsb] in H. cbn [fold_left]. destruct (pair_bad p) eqn:E.
  - replace (lstep (sbp_line fl fb fw fx fa) a p) with (nan fa); [apply run_nan |].
    unfold lstep, sbp_line. cbn [s_add s_switch s_mul]. unfold w_mul.
    fold (pair_bad p). rewrite E. unfold widen. rewrite (nan_bad fl Hl).
    unfold acc_add. rewrite (nan_bad fa Ha), orb_true_r. reflexivity.
  - apply IH. exact H.
Qed.

(** ** 4. GEMV and GEMM *)

Lemma nth_combine : forall (S T : Type) (l : list S) (m : list T) i a b,
  nth_error l i = Some a -> nth_error m i = Some b ->
  nth_error (combine l m) i = Some (a, b).
Proof.
  induction l as [| x l IH]; intros [| y m] [| i] a b H1 H2; cbn in *;
    try discriminate; [congruence | apply IH; assumption].
Qed.

Theorem sbp_gemv_out : forall A x y i row a,
  nth_error A i = Some row -> nth_error y i = Some a ->
  nth_error (sbp_gemv fl fb fw fx fa A x y) i = Some (sbp_dot fl fb fw fx fa a row x).
Proof.
  intros A x y i row a H1 H2. unfold sbp_gemv, lgemv.
  rewrite nth_error_map, (nth_combine _ _ _ _ _ _ _ H1 H2). reflexivity.
Qed.

Theorem sbp_gemm_out : forall A N C i j row crow col a,
  nth_error A i = Some row -> nth_error C i = Some crow ->
  nth_error N j = Some col -> nth_error crow j = Some a ->
  exists res, nth_error (sbp_gemm fl fb fw fx fa A N C) i = Some res /\
    nth_error res j = Some (sbp_dot fl fb fw fx fa a row col).
Proof.
  intros A N C i j row crow col a H1 H2 H3 H4. unfold sbp_gemm, lgemm. eexists. split.
  - rewrite nth_error_map, (nth_combine _ _ _ _ _ _ _ H1 H2). reflexivity.
  - cbn [fst snd]. rewrite nth_error_map, (nth_combine _ _ _ _ _ _ _ H3 H4). reflexivity.
Qed.

End Word.

(** ** 5. SBP4 * SBP8 -> SBP8, SBP8 + SBP8 -> SBP16 *)

Lemma ok_4_8 : fmt_ok sbp4 /\ fmt_ok sbp8 /\ fmt_ok sbp16 /\
  dmax sbp8 <= dmax sbp16 /\ (frdx sbp8 | frdx sbp16).
Proof.
  unfold fmt_ok. cbn [f_i f_l sbp4 sbp8 sbp16].
  repeat split; try lia; [discriminate | exists 64; reflexivity].
Qed.

Theorem dot_4_8_spec : forall ws xs a, acc_ok sbp16 a ->
  existsb (pair_bad sbp4 sbp8) (combine ws xs) = false ->
  let r := dot_4_8 a ws xs in let ps := combine ws xs in
  acc_ok sbp16 r /\
  Z.abs (anum sbp16 r - (anum sbp16 a + wsum sbp8 sbp16 sbp4 sbp8 ps * frdx sbp16))
  <= Z.of_nat (length ps) * peak sbp8 sbp16 sbp4 sbp8 sbp16 ps a.
Proof.
  destruct ok_4_8 as [H4 [H8 [H16 [HD HR]]]]. intros ws xs a.
  apply sbp_dot_spec; assumption.
Qed.

(** SBP8 + SBP8 -> SBP16: a finite word within half a code of its base. *)
Theorem add_8_8_spec : forall s t, acc_ok sbp8 s -> acc_ok sbp8 t ->
  let r := add_8_8 s t in acc_ok sbp16 r /\
  2 * Z.abs (anum sbp16 r - (anum sbp8 s + anum sbp8 t) * 64) <= wb r.
Proof.
  destruct ok_4_8 as [_ [H8 [H16 [HD HR]]]]. intros s t Hs Ht. cbv zeta.
  destruct (widen_spec sbp8 sbp16 H8 H16 HD HR s Hs) as [S1 [_ S2]].
  destruct (widen_spec sbp8 sbp16 H8 H16 HD HR t Ht) as [T1 [_ T2]].
  destruct (acc_add_spec sbp16 H16 _ _ S1 T1) as [R1 R2].
  rewrite S2, T2, <- Z.mul_add_distr_r in R2.
  change (frdx sbp16 / frdx sbp8) with 64 in R2. split; [exact R1 | exact R2].
Qed.
