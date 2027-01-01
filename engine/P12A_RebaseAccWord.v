(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12A_RebaseAccWord.v — the N36 line on SBP words.

    sbp_line is the instance of N36 sline that extraction uses. Everything is an
    SBP code of some split I:L (P00A); no exponential and no fixed log base.
      word      On c b is a code c on the line, read in base b; its sign is the
                side of the sign mirror it is on. Sent c is a sentinel (zero,
                an infinity, NaN): off the line, with no base.
      operand   On c b: b is the base's displacement from 1.0, any integer:
                negative below 1, 0 for base 1. It counts codes of the base
                line fb, which may be finer than the product line fl.
      product   each operand's distance from 1.0 is rebased by b and the two
                add about 1.0 (P00F madd). The result is a word of fl,
                On c b: its distance from the sign mirror, position - msb,
                on the side the sign gives. In range the code is the position;
                past the range b rises. A product below the smallest positive
                code is held at the mirror, distance 0.
      switch    the product word widened to the accumulator's split: same
                distance, same base, no rounding.
      sum       On c b: a code on the accumulator's line and its base b > 0,
                worth dist * b / rdx common-line codes. Adds are about the sign
                mirror. A sum past the finite codes raises b to the smallest
                base that holds it. A sum that crosses the sign mirror
                takes the smallest base that holds it. An empty sum, and a sum
                that cancels, is the zero sentinel, and zero adds nothing.
                An infinity or NaN operand gives NaN.

      w_mul_pos         an in-range positive product's code is its position
      widen_spec        widening keeps the value
      place_err         a rebased operand is within half a code
      enc_dist, dist_enc   the accumulator code holds its distance exactly
      store_spec        a stored sum is a finite code within half a code of
                        its base
      store_least       from base 1 it takes the smallest base that holds it
      acc_add_spec      every add is a stored sum: none overflows
      acc_add_cross     past the sign mirror the sum takes the smallest base
                        that holds it, never above the added term's base
      acc_add_exact     one base with the sum in range: no rounding
      acc_add_is_vadd   it is P00F vadd, the four virtual-mirror cases
      mac_is_plane_ms_add   product and sum together are P00I plane_ms_add
      acc_rebase_spec   the sum moved to any base, raised again if it must be

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List Bool.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps
                        P00F_TwoReadings P00I_MirrorIntersections N36_RebaseAccLine.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Words *)

(** An idx:lin split. *)
Record fmt : Type := mk_fmt { f_i : Z; f_l : Z }.

Definition fmsb (f : fmt) : Z := W.msb (f_i f) (f_l f).
Definition fone (f : fmt) : Z := W.one (f_i f) (f_l f).
Definition frdx (f : fmt) : Z := W.rdx (f_l f).
(** Largest distance of a finite code from its sign-mirror flank. *)
Definition dmax (f : fmt) : Z := fmsb f - 3.

(** A sentinel, off the line and without a base, or a code on the line. *)
Inductive word : Type := Sent (c : Z) | On (c b : Z).

Definition opnd : Type := word.
Definition acc : Type := word.

Definition zero : word := Sent 0.

(** Nearest integer to a / b, ties up. *)
Definition rdiv (a b : Z) : Z := (2 * a + b) / (2 * b).

(** Not a finite code of the line. *)
Definition code_bad (f : fmt) (c : Z) : bool :=
  negb ((2 <=? c) && (c <=? 2 * fmsb f - 3)).

(** An infinity, NaN, or a code that is not on the line. Zero is not bad. *)
Definition bad (f : fmt) (w : word) : bool :=
  match w with Sent c => negb (c =? 0) | On c _ => code_bad f c end.

(** The positive side of the sign mirror. *)
Definition up (f : fmt) (c : Z) : bool := fmsb f <=? c.

(** The side as a factor, for the statements. *)
Definition code_sg (f : fmt) (c : Z) : Z := if up f c then 1 else -1.

(** The positive code of the same magnitude. *)
Definition code_mag (f : fmt) (c : Z) : Z :=
  if fmsb f <=? c then c else 2 * fmsb f - 1 - c.

(** The operand's position on the product line, its base read on line fb. *)
Definition wplace (fl fb f : fmt) (c b : Z) : Z :=
  fone fl + rdiv ((code_mag f c - fone f) * b * frdx fl) (frdx f * frdx fb).

(** The product position's distance from the sign mirror, never across it. *)
Definition mdist (fl : fmt) (p : Z) : Z := Z.max 0 (p - fmsb fl).

(** ** 2. The accumulator: a code about the sign mirror *)

Definition c_bad (f : fmt) : Z := 2 * fmsb f - 1.

(** The code at signed distance d: the positive flank is msb, the negative
    flank msb - 1. *)
Definition enc_d (f : fmt) (d : Z) : Z :=
  if d <? 0 then fmsb f - 1 + d else fmsb f + d.

Definition dist (f : fmt) (c : Z) : Z :=
  if fmsb f <=? c then c - fmsb f else c - (fmsb f - 1).

(** dist * b: the sum in units of 1 / rdx of a common-line code. *)
Definition anum (f : fmt) (a : acc) : Z :=
  match a with Sent _ => 0 | On c b => dist f c * b end.

(** Smallest integer not below a / b. *)
Definition cdiv (a b : Z) : Z := - ((- a) / b).

(** Hold the value N in base b, or in the smallest base with room. *)
Definition store (f : fmt) (N b : Z) : acc :=
  if Z.abs (rdiv N b) <=? dmax f then On (enc_d f (rdiv N b)) b
  else let b' := cdiv (Z.abs N) (dmax f) in On (enc_d f (rdiv N b')) b'.

Definition nan (f : fmt) : word := Sent (c_bad f).

(** The product as a word of fl: equal sides give the positive side. *)
Definition w_mul (fl fb fw fx : fmt) (w x : opnd) : acc :=
  if bad fw w || bad fx x then nan fl
  else match w, x with
       | On c b, On d e =>
           let m := mdist fl (line_add (fone fl) (wplace fl fb fw c b) (wplace fl fb fx d e)) in
           store fl ((if eqb (up fw c) (up fx d) then m else - m) * frdx fl) (frdx fl)
       | _, _ => zero
       end.

(** A word of ft as a word of fa: same distance, same base. *)
Definition widen (ft fa : fmt) (t : acc) : acc :=
  if bad ft t then nan fa
  else match t with
       | Sent _ => zero
       | On c b => On (enc_d fa (dist ft c)) (b * (frdx fa / frdx ft))
       end.

(** The sum left a's side of the sign mirror. *)
Definition crossed (A N : Z) : bool := negb (A =? 0) && negb (Z.sgn A =? Z.sgn N).

(** Zero leaves the other word as it is; a cancelled sum is zero. *)
Definition acc_add (f : fmt) (a t : acc) : acc :=
  if bad f a || bad f t then nan f
  else match a, t with
       | Sent _, _ => t
       | _, Sent _ => a
       | On _ b, On _ _ =>
           let N := anum f a + anum f t in
           if N =? 0 then zero else store f N (if crossed (anum f a) N then 1 else b)
       end.

(** Raise or lower the sum's base to b. *)
Definition acc_rebase (f : fmt) (b : Z) (a : acc) : acc :=
  if bad f a then nan f
  else match a with Sent _ => zero | On _ _ => store f (anum f a) b end.

(** Two product words into one sum word. *)
Definition add_wide (ft fa : fmt) (s t : acc) : acc :=
  acc_add fa (widen ft fa s) (widen ft fa t).

Definition sbp_line (fl fb fw fx fa : fmt) : sline opnd opnd acc acc :=
  mk_sline (w_mul fl fb fw fx) (widen fl fa) (acc_add fa).

(** ** 3. Rounding *)

Lemma rdiv_err : forall a b, 0 < b ->
  (Rabs (IZR (rdiv a b) - IZR a / IZR b) <= 1 / 2)%R.
Proof.
  intros a b Hb. unfold rdiv.
  pose proof (Z.div_mod (2 * a + b) (2 * b) ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (2 * a + b) (2 * b) ltac:(lia)) as B.
  set (q := (2 * a + b) / (2 * b)) in *. set (r := (2 * a + b) mod (2 * b)) in *.
  assert (H1 : 2 * b * q <= 2 * a + b) by lia.
  assert (H2 : 2 * a + b <= 2 * b * q + 2 * b) by lia.
  apply IZR_le in H1, H2. rewrite plus_IZR, !mult_IZR in H1.
  rewrite !plus_IZR, !mult_IZR in H2. apply IZR_lt in Hb.
  assert (Ha : (IZR a = IZR a / IZR b * IZR b)%R) by (field; lra).
  set (x := (IZR a / IZR b)%R) in *.
  apply Rabs_le. split; apply (Rmult_le_reg_r (IZR b)); try exact Hb; lra.
Qed.

Definition fmt_ok (f : fmt) : Prop := 2 <= f_i f /\ 2 <= f_l f.

Lemma fmt_facts : forall f, fmt_ok f ->
  8 <= fmsb f /\ fmsb f < fone f < 2 * fmsb f - 2 /\ 4 <= frdx f.
Proof.
  intros f [HI HL]. unfold fmsb, fone, frdx.
  pose proof (W.one_is_a_finite_positive (f_i f) (f_l f) HI HL).
  pose proof (W.full_split (f_i f) (f_l f) HI). pose proof (W.rdx_ge_4 (f_l f) HL).
  pose proof (W.half_split (f_i f) HI). pose proof (W.quarter_ge_1 (f_i f) HI).
  assert (W.one (f_i f) (f_l f) - W.msb (f_i f) (f_l f) = W.quarter (f_i f) * W.rdx (f_l f))
    by (unfold W.one, W.msb, W.word, W.idx_one; ring).
  assert (W.msb (f_i f) (f_l f) = 2 * (W.quarter (f_i f) * W.rdx (f_l f)))
    by (unfold W.msb; rewrite H2; ring).
  nia.
Qed.

(** The operand as a point of the N36 line. *)
Definition dec (fl fb f : fmt) (c b : Z) : bop :=
  mk_bop (IZR (code_sg f c)) (IZR (code_mag f c))
         (IZR (fone fl) + IZR b * IZR (frdx fl) / IZR (frdx fb)).

Definition rplace (fl fb f : fmt) (c b : Z) : R :=
  place (IZR (fone fl)) (IZR (frdx f)) (IZR (fone f)) (dec fl fb f c b).

Theorem place_err : forall fl fb f c b, fmt_ok fb -> fmt_ok f ->
  (Rabs (IZR (wplace fl fb f c b) - rplace fl fb f c b) <= 1 / 2)%R.
Proof.
  intros fl fb f c b Hb Hf. destruct (fmt_facts f Hf) as [_ [_ Hr]].
  destruct (fmt_facts fb Hb) as [_ [_ Hrb]].
  unfold rplace, wplace, place, dec, N05a_ContinuousCore.cline_scale.
  cbn [bo_pos bo_base]. rewrite plus_IZR.
  pose proof (rdiv_err ((code_mag f c - fone f) * b * frdx fl)
                       (frdx f * frdx fb) ltac:(nia)) as H.
  rewrite !mult_IZR, minus_IZR in H.
  assert (HB : (0 < IZR (frdx fb))%R) by (apply IZR_lt; lia).
  assert (HR : (0 < IZR (frdx f))%R) by (apply IZR_lt; lia).
  match type of H with (Rabs ?x <= _)%R => match goal with |- (Rabs ?y <= _)%R =>
    replace y with x by (field; split; lra) end end. exact H.
Qed.

(** ** 4. The accumulator is exact *)

Section Acc.
Variable f : fmt.
Hypothesis Hf : fmt_ok f.

Lemma good_range : forall c, code_bad f c = false <-> 2 <= c <= 2 * fmsb f - 3.
Proof.
  intros c. unfold code_bad. rewrite negb_false_iff, andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Lemma enc_good : forall d, Z.abs d <= dmax f -> code_bad f (enc_d f d) = false.
Proof.
  intros d H. destruct (fmt_facts f Hf) as [F _]. apply good_range.
  unfold enc_d, dmax in *. destruct (Z.ltb_spec d 0); lia.
Qed.

Theorem dist_enc : forall d, Z.abs d <= dmax f -> dist f (enc_d f d) = d.
Proof.
  intros d H. destruct (fmt_facts f Hf) as [F _]. unfold dist, enc_d, dmax in *.
  destruct (Z.ltb_spec d 0);
    match goal with |- context [fmsb f <=? ?c] => destruct (Z.leb_spec (fmsb f) c) end; lia.
Qed.

Lemma nan_bad : bad f (nan f) = true.
Proof.
  destruct (fmt_facts f Hf) as [F _]. unfold bad, nan, c_bad.
  destruct (Z.eqb_spec (2 * fmsb f - 1) 0); [lia | reflexivity].
Qed.

Lemma rdiv_bounds : forall N b, 0 < b -> 2 * Z.abs (rdiv N b * b - N) <= b.
Proof.
  intros N b Hb. unfold rdiv.
  pose proof (Z.div_mod (2 * N + b) (2 * b) ltac:(lia)).
  pose proof (Z.mod_pos_bound (2 * N + b) (2 * b) ltac:(lia)).
  set (q := (2 * N + b) / (2 * b)) in *. set (r := (2 * N + b) mod (2 * b)) in *.
  assert (2 * (q * b) = 2 * N + b - r) by lia. lia.
Qed.

Lemma cdiv_spec : forall a b, 0 < b -> a <= cdiv a b * b < a + b.
Proof.
  intros a b Hb. unfold cdiv. pose proof (Z.div_mod (- a) b ltac:(lia)).
  pose proof (Z.mod_pos_bound (- a) b Hb). lia.
Qed.

(** Zero, or a finite code and a base above 0. *)
Definition acc_ok (a : acc) : Prop :=
  match a with Sent c => c = 0 | On c b => code_bad f c = false /\ 0 < b end.

(** The base; a sentinel has none, counted 0. *)
Definition wb (a : acc) : Z := match a with Sent _ => 0 | On _ b => b end.

Lemma ok_good : forall a, acc_ok a -> bad f a = false.
Proof. intros [c | c b] H; cbn in *; [subst c; reflexivity | apply H]. Qed.

Theorem store_spec : forall N b, 0 < b -> let r := store f N b in
  acc_ok r /\ b <= wb r /\ 2 * Z.abs (anum f r - N) <= wb r.
Proof.
  intros N b Hb. cbv zeta. destruct (fmt_facts f Hf) as [F _].
  assert (HD : 5 <= dmax f) by (unfold dmax; lia). unfold store, acc_ok, anum.
  pose proof (rdiv_bounds N b Hb) as R.
  destruct (Z.leb_spec (Z.abs (rdiv N b)) (dmax f)) as [L | L]; cbn [wb].
  - rewrite (dist_enc _ L). split; [split; [apply enc_good; exact L | exact Hb] |]. lia.
  - pose proof (cdiv_spec (Z.abs N) (dmax f) ltac:(lia)) as C.
    set (b' := cdiv (Z.abs N) (dmax f)) in *.
    assert (HN : dmax f * b < Z.abs N).
    { assert (Z.abs (rdiv N b) * b <= Z.abs N + Z.abs (rdiv N b * b - N))
        by (rewrite <- (Z.abs_eq b) at 2 by lia; rewrite <- Z.abs_mul; lia).
      assert ((dmax f + 1) * b <= Z.abs (rdiv N b) * b)
        by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
    assert (Hb' : b < b').
    { apply Z.mul_lt_mono_pos_r with (dmax f); lia. }
    pose proof (rdiv_bounds N b' ltac:(lia)) as R'.
    assert (L' : Z.abs (rdiv N b') <= dmax f).
    { assert (Z.abs (rdiv N b') * b' <= Z.abs N + Z.abs (rdiv N b' * b' - N))
        by (rewrite <- (Z.abs_eq b') at 2 by lia; rewrite <- Z.abs_mul; lia).
      assert (Z.abs (rdiv N b') * b' < (dmax f + 1) * b') by lia.
      apply Z.mul_lt_mono_pos_r in H0; lia. }
    rewrite (dist_enc _ L'). split; [split; [apply enc_good; exact L' | lia] |]. lia.
Qed.

Theorem store_exact : forall d b, 0 < b -> Z.abs d <= dmax f ->
  store f (d * b) b = On (enc_d f d) b.
Proof.
  intros d b Hb H. pose proof (rdiv_bounds (d * b) b Hb) as R.
  assert (E : rdiv (d * b) b = d).
  { assert (Z.abs (rdiv (d * b) b - d) * b < 1 * b).
    { rewrite <- (Z.abs_eq b) at 3 by lia. rewrite <- Z.abs_mul, Z.mul_sub_distr_r. lia. }
    apply Z.mul_lt_mono_pos_r in H0; lia. }
  unfold store. rewrite E. destruct (Z.leb_spec (Z.abs d) (dmax f)); [reflexivity | lia].
Qed.

(** From base 1 the base is the smallest that holds the value. *)
Theorem store_least : forall N, let r := store f N 1 in
  wb r = 1 \/ dmax f * (wb r - 1) < Z.abs N.
Proof.
  intros N. cbv zeta. destruct (fmt_facts f Hf) as [F _]. unfold store.
  destruct (Z.abs (rdiv N 1) <=? dmax f); cbn [wb]; [left; reflexivity | right].
  pose proof (cdiv_spec (Z.abs N) (dmax f) ltac:(unfold dmax; lia)). lia.
Qed.

(** Zero is the identity, and keeps the other word's base. *)
Theorem acc_add_zero : forall a, acc_ok a -> acc_add f zero a = a /\ acc_add f a zero = a.
Proof.
  intros a H. unfold acc_add. rewrite (ok_good a H). cbn.
  destruct a as [c | c b]; [cbn in H; subst c |]; split; reflexivity.
Qed.

(** Every add of finite sums is a finite sum, whichever base it lands in. *)
Theorem acc_add_spec : forall a t, acc_ok a -> acc_ok t -> let r := acc_add f a t in
  acc_ok r /\ 2 * Z.abs (anum f r - (anum f a + anum f t)) <= wb r.
Proof.
  intros a t A T0. cbv zeta. unfold acc_add. rewrite (ok_good a A), (ok_good t T0). cbn [orb].
  destruct a as [c | c b].
  { split; [exact T0 |]. destruct t as [e | e g]; cbn [anum wb acc_ok] in *; lia. }
  destruct t as [e | e g].
  { split; [exact A |]. cbn [anum wb acc_ok] in *. lia. }
  cbv zeta. set (N := anum f (On c b) + anum f (On e g)).
  destruct (Z.eqb_spec N 0) as [E | E].
  - split; [reflexivity |]. rewrite E. cbn. lia.
  - destruct (store_spec N (if crossed (anum f (On c b)) N then 1 else b)) as [S1 [_ S3]].
    + cbn [acc_ok] in A. destruct (crossed _ _); lia.
    + split; [exact S1 | exact S3].
Qed.

(** A sum that cancels is off the line. *)
Theorem acc_add_cancel : forall a t, acc_ok a -> acc_ok t -> a <> zero ->
  anum f a + anum f t = 0 -> t <> zero -> acc_add f a t = zero.
Proof.
  intros a t A T0 Na E Nt. unfold acc_add. rewrite (ok_good a A), (ok_good t T0). cbn [orb].
  destruct a as [c | c b]; [cbn in A; subst c; contradiction Na; reflexivity |].
  destruct t as [e | e g]; [cbn in T0; subst e; contradiction Nt; reflexivity |].
  cbv zeta. rewrite E. reflexivity.
Qed.

Lemma dist_abs : forall c, code_bad f c = false -> Z.abs (dist f c) <= dmax f.
Proof.
  intros c H. apply good_range in H. unfold dist, dmax.
  destruct (Z.leb_spec (fmsb f) c); lia.
Qed.

(** Crossing takes the smallest base that holds the sum, and that base is no
    larger than the added term's. *)
Theorem acc_add_cross : forall c b e g, acc_ok (On c b) -> acc_ok (On e g) ->
  let N := anum f (On c b) + anum f (On e g) in
  crossed (anum f (On c b)) N = true -> let r := acc_add f (On c b) (On e g) in
  wb r <= g /\ (N = 0 \/ wb r = 1 \/ dmax f * (wb r - 1) < Z.abs N).
Proof.
  intros c b e g A T0 N C. cbv zeta. unfold acc_add. rewrite (ok_good _ A), (ok_good _ T0).
  cbn [orb]. cbv zeta. fold N. rewrite C. destruct T0 as [T1 T2].
  destruct (Z.eqb_spec N 0) as [E | E]; [split; [cbn; lia | left; exact E] |].
  pose proof (store_least N) as L. cbv zeta in L. split; [| right; exact L].
  destruct (fmt_facts f Hf) as [F _]. destruct L as [L | L]; [rewrite L; lia |].
  assert (HT : Z.abs (anum f (On e g)) <= dmax f * g).
  { cbn [anum]. rewrite Z.abs_mul, (Z.abs_eq g) by lia.
    apply Z.mul_le_mono_nonneg_r; [lia | apply dist_abs; exact T1]. }
  assert (HN : Z.abs N <= Z.abs (anum f (On e g))).
  { unfold crossed in C. apply andb_true_iff in C. destruct C as [C1 C2].
    apply negb_true_iff, Z.eqb_neq in C1, C2. unfold N in *. lia. }
  assert (HD : 0 < dmax f) by (unfold dmax; lia).
  assert (wb (store f N 1) - 1 < g) by (apply Z.mul_lt_mono_pos_l with (dmax f); lia). lia.
Qed.

Theorem acc_add_exact : forall d e b, 0 < b -> Z.abs d <= dmax f -> Z.abs e <= dmax f ->
  Z.abs (d + e) <= dmax f -> d + e <> 0 -> crossed d (d + e) = false ->
  acc_add f (On (enc_d f d) b) (On (enc_d f e) b) = On (enc_d f (d + e)) b.
Proof.
  intros d e b Hb D E H Z0 C. unfold acc_add. cbn [bad]. rewrite !enc_good by assumption.
  cbn [orb anum]. rewrite !dist_enc by assumption. cbv zeta. rewrite <- Z.mul_add_distr_r.
  destruct (Z.eqb_spec ((d + e) * b) 0) as [Q | Q]; [apply Z.mul_eq_0 in Q; lia |].
  replace (crossed (d * b) ((d + e) * b)) with false.
  - apply store_exact; assumption.
  - rewrite <- C. unfold crossed. rewrite !Z.sgn_mul, (Z.sgn_pos b), !Z.mul_1_r by lia.
    f_equal. f_equal. destruct (Z.eqb_spec d 0) as [-> | N0]; [reflexivity |].
    symmetry. apply Z.eqb_neq. intros X. apply Z.mul_eq_0 in X. lia.
Qed.

Theorem acc_rebase_spec : forall b a, 0 < b -> acc_ok a -> let r := acc_rebase f b a in
  acc_ok r /\ 2 * Z.abs (anum f r - anum f a) <= wb r.
Proof.
  intros b a Hb A. cbv zeta. unfold acc_rebase. rewrite (ok_good a A).
  destruct a as [c | c e]; [split; [reflexivity | cbn; lia] |].
  destruct (store_spec (anum f (On c e)) b Hb) as [S1 [_ S3]]. split; assumption.
Qed.

(** The code of a sum is P00F vadd of the codes, carry-in by the four cases. *)
Theorem acc_add_is_vadd : forall da db, 0 <= da -> 0 <= db -> da + db <= dmax f ->
  let v := vadd (f_i f) (f_l f) in let p := mp_pos (f_i f) (f_l f) in
  let n := mp_neg (f_i f) (f_l f) in
  enc_d f (da + db) = v (p + da) (p + db) 0 /\
  (0 < da + db -> enc_d f (- (da + db)) = v (n - da) (n - db) 1) /\
  (db <= da -> enc_d f (da - db) = v (p + da) (n - db) 1) /\
  (da < db -> enc_d f (da - db) = v (p + da) (n - db) 0).
Proof.
  intros da db Ha Hb H. cbv zeta. unfold vadd, mp_pos, mp_neg, enc_d, dmax, fmsb in *.
  repeat split; intros;
    repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
Qed.

End Acc.

(** ** 5. Product words and widening *)

Section Widen.
Variables ft fa : fmt.
Hypothesis Ht : fmt_ok ft.
Hypothesis Ha : fmt_ok fa.
Hypothesis Hd : dmax ft <= dmax fa.
Hypothesis Hr : (frdx ft | frdx fa).

Lemma scale_pos : 0 < frdx fa / frdx ft /\ frdx ft * (frdx fa / frdx ft) = frdx fa.
Proof.
  destruct (fmt_facts ft Ht) as [_ [_ R1]]. destruct (fmt_facts fa Ha) as [_ [_ R2]].
  destruct Hr as [k E]. rewrite E, Z.div_mul by lia. split; [| ring].
  apply Z.mul_pos_cancel_r with (frdx ft); lia.
Qed.

Theorem widen_spec : forall t, acc_ok ft t -> let r := widen ft fa t in
  acc_ok fa r /\ wb r = wb t * (frdx fa / frdx ft) /\
  anum fa r = anum ft t * (frdx fa / frdx ft).
Proof.
  intros t A. cbv zeta. destruct scale_pos as [S1 _]. unfold widen.
  rewrite (ok_good ft t A). destruct t as [c | c b]; [repeat split; reflexivity |].
  destruct A as [T1 T2]. pose proof (dist_abs ft _ T1) as D.
  cbn [acc_ok wb anum]. rewrite (dist_enc fa Ha) by lia.
  split; [split; [apply (enc_good fa Ha); lia | apply Z.mul_pos_pos; assumption] |].
  split; ring.
Qed.
End Widen.

(** In range, the product of two codes on one side is its position on fl. *)
Theorem w_mul_pos : forall fl fb fw fx c b d e, fmt_ok fl ->
  let p := line_add (fone fl) (wplace fl fb fw c b) (wplace fl fb fx d e) in
  code_bad fw c = false -> code_bad fx d = false -> up fw c = up fx d ->
  fmsb fl <= p <= fmsb fl + dmax fl -> w_mul fl fb fw fx (On c b) (On d e) = On p (frdx fl).
Proof.
  intros fl fb fw fx c b d e Hl p G1 G2 S H. destruct (fmt_facts fl Hl) as [_ [_ R]].
  unfold w_mul. cbn [bad]. rewrite G1, G2, S, eqb_reflx. cbn [orb]. fold p. unfold mdist.
  rewrite Z.max_r, (store_exact fl) by lia.
  unfold enc_d. destruct (Z.ltb_spec (p - fmsb fl) 0); f_equal; lia.
Qed.

(** One positive term: the product axis and the sum axis of P00I. *)
Theorem mac_is_plane_ms_add : forall fl fa pw px acc,
  let p := line_add (fone fl) pw px in
  plane_ms_add (f_i fl) (f_l fl) (fmsb fa) (pw, acc) (px, fmsb fa + (p - fmsb fl))
  = (p, line_add (fmsb fa) acc (fmsb fa + (p - fmsb fl))) /\
  p - fmsb fl = (p - fone fl) + (fone fl - fmsb fl).
Proof. intros. split; [reflexivity | ring]. Qed.
