(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N22_HadamardLine.v — The 1D Walsh-Hadamard Number Line & Exact Integer FWHT.
 *
 *  The bipolar [{-1, +1}] spectral dual of [N04_GrayLine]:
 *    1. Walsh-Hadamard characters [walsh_char W k x = (-1)^(popcount (k & x))]:
 *       symmetry, character homomorphism under XOR, and exact sign-flip duality
 *       under the [N04_GrayLine] 1-bit MSB mirror [not_sign W].
 *    2. Sequency (Gray-ordered) Walsh coordinates [hadamard_sequency W k x].
 *    3. Exact 2x2 Hadamard butterfly [had2_pair] (H_2^2 = 2 I, Parseval).
 *    4. Exact Sylvester Fast Walsh-Hadamard Transform [fwht W] on length-2^W
 *       integer vectors: [fwht_involutive] (H_{2^W}^2 = 2^W * I) and
 *       [fwht_parseval] (sum_sq (fwht W xs) = 2^W * sum_sq xs).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Bool Lia.
From SBP Require Import P00C_Integers P00D_GrayAdder N01_SignMirrorLine N04_GrayLine.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. WALSH-HADAMARD CHARACTERS & GRAY-MIRROR SIGN DUALITY                   *)
(** ========================================================================= *)

Fixpoint bit_parity (n : nat) (x : Z) : bool :=
  match n with
  | O => false
  | S n' => xorb (Z.testbit x (Z.of_nat n')) (bit_parity n' x)
  end.

Lemma bit_parity_0 : forall n, bit_parity n 0 = false.
Proof.
  induction n as [| n' IH]; simpl; [reflexivity |].
  rewrite Z.testbit_0_l, IH. reflexivity.
Qed.

Lemma bit_parity_lxor : forall n x y,
  bit_parity n (Z.lxor x y) = xorb (bit_parity n x) (bit_parity n y).
Proof.
  induction n as [| n' IH]; intros x y; simpl; [reflexivity |].
  rewrite Z.lxor_spec, IH.
  destruct (Z.testbit x (Z.of_nat n')), (Z.testbit y (Z.of_nat n')),
           (bit_parity n' x), (bit_parity n' y); reflexivity.
Qed.

Lemma bit_parity_pow2_lt : forall n m,
  (m < n)%nat ->
  bit_parity n (2 ^ Z.of_nat m) = true.
Proof.
  induction n as [| n' IH]; intros m Hm; [lia |].
  simpl.
  destruct (Nat.eq_dec m n') as [-> | Hne].
  - rewrite Z.pow2_bits_true by lia.
    assert (Hlo : forall k, (k <= n')%nat -> bit_parity k (2 ^ Z.of_nat n') = false).
    { induction k as [| k' IHk]; intros Hk; simpl; [reflexivity |].
      rewrite Z.pow2_bits_false by lia. rewrite IHk by lia. reflexivity. }
    rewrite Hlo by lia. reflexivity.
  - rewrite Z.pow2_bits_false by lia.
    rewrite IH by lia. reflexivity.
Qed.

Lemma bit_parity_land_pow2 : forall n k m,
  (m < n)%nat ->
  bit_parity n (Z.land k (2 ^ Z.of_nat m)) = Z.testbit k (Z.of_nat m).
Proof.
  intros n k m Hm.
  assert (Hland : Z.land k (2 ^ Z.of_nat m) =
                  if Z.testbit k (Z.of_nat m) then 2 ^ Z.of_nat m else 0).
  { apply Z.bits_inj. intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi].
    - rewrite Z.land_spec, !Z.testbit_neg_r by lia.
      destruct (Z.testbit k (Z.of_nat m)); reflexivity.
    - rewrite Z.land_spec.
      destruct (Z.eq_dec i (Z.of_nat m)) as [-> | Hne].
      + rewrite Z.pow2_bits_true by lia.
        destruct (Z.testbit k (Z.of_nat m));
          [rewrite Z.pow2_bits_true by lia; reflexivity | rewrite Z.testbit_0_l; reflexivity].
      + rewrite Z.pow2_bits_false by lia.
        destruct (Z.testbit k (Z.of_nat m));
          [rewrite Z.pow2_bits_false by lia; apply andb_false_r | rewrite Z.testbit_0_l; apply andb_false_r]. }
  rewrite Hland.
  destruct (Z.testbit k (Z.of_nat m)); [apply bit_parity_pow2_lt; exact Hm | apply bit_parity_0].
Qed.

(** Bipolar Walsh-Hadamard character [w_k(x) = (-1)^(popcount_W (k & x))]. *)
Definition walsh_char (W : nat) (k x : Z) : Z :=
  if bit_parity W (Z.land k x) then - 1 else 1.

Theorem walsh_char_range : forall W k x,
  walsh_char W k x = 1 \/ walsh_char W k x = - 1.
Proof.
  intros W k x. unfold walsh_char.
  destruct (bit_parity W (Z.land k x)); [right | left]; reflexivity.
Qed.

Theorem walsh_char_sym : forall W k x,
  walsh_char W k x = walsh_char W x k.
Proof.
  intros W k x. unfold walsh_char. rewrite Z.land_comm. reflexivity.
Qed.

Theorem walsh_char_0_l : forall W x, walsh_char W 0 x = 1.
Proof.
  intros W x. unfold walsh_char. rewrite Z.land_0_l, bit_parity_0. reflexivity.
Qed.

Theorem walsh_char_0_r : forall W k, walsh_char W k 0 = 1.
Proof.
  intros W k. rewrite walsh_char_sym. apply walsh_char_0_l.
Qed.

(** Exact character homomorphism: XOR on inputs = multiplication of Walsh values. *)
Theorem walsh_char_mul_xor : forall W k x y,
  walsh_char W k (Z.lxor x y) = walsh_char W k x * walsh_char W k y.
Proof.
  intros W k x y. unfold walsh_char.
  assert (Hdistr : Z.land k (Z.lxor x y) = Z.lxor (Z.land k x) (Z.land k y)).
  { apply Z.bits_inj. intro i. rewrite !Z.land_spec, !Z.lxor_spec, !Z.land_spec.
    destruct (Z.testbit k i), (Z.testbit x i), (Z.testbit y i); reflexivity. }
  rewrite Hdistr, bit_parity_lxor.
  destruct (bit_parity W (Z.land k x)), (bit_parity W (Z.land k y)); reflexivity.
Qed.

(** Gray-mirror <-> Hadamard sign-flip duality:
    the [N04_GrayLine] 1-bit MSB mirror [not_sign W] acts on Walsh characters
    purely as a sign flip determined by the MSB of [k]. *)
Theorem walsh_gray_msb_mirror_flip : forall (W : nat) (k x : Z),
  (1 <= W)%nat -> 0 <= x < 2 ^ Z.of_nat W ->
  walsh_char W k (gray_encode (not_sign (Z.of_nat W) x)) =
  (if Z.testbit k (Z.of_nat (W - 1)) then - 1 else 1) *
  walsh_char W k (gray_encode x).
Proof.
  intros W k x HW Hx.
  rewrite (gray_not_sign_is_msb_flip (Z.of_nat W) x ltac:(lia) Hx).
  unfold not_msb.
  replace (Z.of_nat W - 1) with (Z.of_nat (W - 1)) by lia.
  rewrite walsh_char_mul_xor.
  unfold walsh_char at 1.
  rewrite bit_parity_land_pow2 by lia.
  reflexivity.
Qed.

(** Sequency (Gray-ordered) Hadamard coordinate. *)
Definition hadamard_sequency (W : nat) (k x : Z) : Z :=
  walsh_char W (gray_encode k) x.

(** ========================================================================= *)
(** 2. 2x2 HADAMARD BUTTERFLY (H_2^2 = 2 I & EXACT PARSEVAL)                  *)
(** ========================================================================= *)

Definition had2_pair (a b : Z) : Z * Z := (a + b, a - b).

Theorem had2_involutive : forall a b,
  let '(s, d) := had2_pair a b in
  had2_pair s d = (2 * a, 2 * b).
Proof.
  intros a b. unfold had2_pair. f_equal; ring.
Qed.

Theorem had2_parseval : forall a b,
  let '(s, d) := had2_pair a b in
  s * s + d * d = 2 * (a * a + b * b).
Proof.
  intros a b. unfold had2_pair. ring.
Qed.

(** ========================================================================= *)
(** 3. EXACT INTEGER SYLVESTER FWHT (H_{2^W}^2 = 2^W * I & PARSEVAL)          *)
(** ========================================================================= *)

Fixpoint zip_add (xs ys : list Z) : list Z :=
  match xs, ys with
  | x :: xr, y :: yr => (x + y) :: zip_add xr yr
  | _, _ => []
  end.

Fixpoint zip_sub (xs ys : list Z) : list Z :=
  match xs, ys with
  | x :: xr, y :: yr => (x - y) :: zip_sub xr yr
  | _, _ => []
  end.

Fixpoint sum_sq_Z (xs : list Z) : Z :=
  match xs with
  | [] => 0
  | x :: rest => x * x + sum_sq_Z rest
  end.

Lemma zip_add_length : forall xs ys,
  length xs = length ys -> length (zip_add xs ys) = length xs.
Proof.
  induction xs as [| x xr IH]; intros [| y yr] H; simpl in *; try lia; auto.
Qed.

Lemma zip_sub_length : forall xs ys,
  length xs = length ys -> length (zip_sub xs ys) = length xs.
Proof.
  induction xs as [| x xr IH]; intros [| y yr] H; simpl in *; try lia; auto.
Qed.

Lemma sum_sq_Z_app : forall xs ys,
  sum_sq_Z (xs ++ ys) = sum_sq_Z xs + sum_sq_Z ys.
Proof.
  induction xs as [| x xr IH]; intros ys; simpl; [ring | rewrite IH; ring].
Qed.

Lemma zip_butterfly_involutive : forall xs ys,
  length xs = length ys ->
  zip_add (zip_add xs ys) (zip_sub xs ys) = map (Z.mul 2) xs /\
  zip_sub (zip_add xs ys) (zip_sub xs ys) = map (Z.mul 2) ys.
Proof.
  induction xs as [| x xr IH]; intros [| y yr] H; cbn [length zip_add zip_sub map] in *; try lia.
  - split; reflexivity.
  - destruct (IH yr ltac:(lia)) as [H1 H2].
    rewrite H1, H2. split; f_equal; ring.
Qed.

Lemma zip_butterfly_parseval : forall xs ys,
  length xs = length ys ->
  sum_sq_Z (zip_add xs ys) + sum_sq_Z (zip_sub xs ys) =
  2 * (sum_sq_Z xs + sum_sq_Z ys).
Proof.
  induction xs as [| x xr IH]; intros [| y yr] H; cbn [length zip_add zip_sub sum_sq_Z] in *; try lia.
  pose proof (IH yr ltac:(lia)) as Hih.
  replace ((x + y) * (x + y) + sum_sq_Z (zip_add xr yr) +
           ((x - y) * (x - y) + sum_sq_Z (zip_sub xr yr)))
    with (2 * (x * x + y * y) + (sum_sq_Z (zip_add xr yr) + sum_sq_Z (zip_sub xr yr))) by ring.
  rewrite Hih. ring.
Qed.

Lemma zip_add_scale : forall c xs ys,
  zip_add (map (Z.mul c) xs) (map (Z.mul c) ys) = map (Z.mul c) (zip_add xs ys).
Proof.
  intros c. induction xs as [| x xr IH]; intros [| y yr]; simpl; try reflexivity.
  rewrite IH. f_equal; ring.
Qed.

Lemma zip_sub_scale : forall c xs ys,
  zip_sub (map (Z.mul c) xs) (map (Z.mul c) ys) = map (Z.mul c) (zip_sub xs ys).
Proof.
  intros c. induction xs as [| x xr IH]; intros [| y yr]; simpl; try reflexivity.
  rewrite IH. f_equal; ring.
Qed.

(** Recursive Sylvester Fast Walsh-Hadamard Transform of order [W] on length-[2^W] lists. *)
Fixpoint fwht (W : nat) (xs : list Z) : list Z :=
  match W with
  | O => xs
  | S W' =>
      let half := Nat.pow 2 W' in
      let lo := fwht W' (firstn half xs) in
      let hi := fwht W' (skipn half xs) in
      zip_add lo hi ++ zip_sub lo hi
  end.

Theorem fwht_length : forall W xs,
  length xs = Nat.pow 2 W ->
  length (fwht W xs) = Nat.pow 2 W.
Proof.
  induction W as [| W' IH]; intros xs Hlen; simpl in *; [exact Hlen |].
  set (h := Nat.pow 2 W') in *.
  assert (Hlo : length (firstn h xs) = h) by (rewrite length_firstn; lia).
  assert (Hhi : length (skipn h xs) = h) by (rewrite length_skipn; lia).
  pose proof (IH _ Hlo) as H1.
  pose proof (IH _ Hhi) as H2.
  rewrite length_app, zip_add_length, zip_sub_length by lia.
  lia.
Qed.

(** Exact involution: [H_{2^W}^2 = 2^W * I] with zero rounding. *)
Theorem fwht_involutive : forall W xs,
  length xs = Nat.pow 2 W ->
  fwht W (fwht W xs) = map (Z.mul (2 ^ Z.of_nat W)) xs.
Proof.
  induction W as [| W' IH]; intros xs Hlen.
  - cbn [fwht]. replace (2 ^ Z.of_nat 0) with 1 by reflexivity.
    clear Hlen. induction xs as [| x xr IHx]; cbn [map]; [reflexivity | f_equal; [ring | exact IHx]].
  - cbn [fwht].
    set (h := Nat.pow 2 W') in *.
    assert (Hlen' : length xs = (h + h)%nat) by (simpl in Hlen; unfold h; lia).
    assert (Hlo_len : length (firstn h xs) = h) by (rewrite length_firstn; lia).
    assert (Hhi_len : length (skipn h xs) = h) by (rewrite length_skipn; lia).
    set (lo := fwht W' (firstn h xs)).
    set (hi := fwht W' (skipn h xs)).
    assert (Hlo : length lo = h) by (unfold lo; apply fwht_length; exact Hlo_len).
    assert (Hhi : length hi = h) by (unfold hi; apply fwht_length; exact Hhi_len).
    assert (Hza : length (zip_add lo hi) = h) by (rewrite zip_add_length; lia).
    assert (Hzs : length (zip_sub lo hi) = h) by (rewrite zip_sub_length; lia).
    rewrite firstn_app, Hza, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by lia.
    rewrite skipn_app, Hza, Nat.sub_diag, skipn_O, skipn_all2 by lia. cbn [app].
    (* Distribute fwht W' across zip_add / zip_sub via butterfly involution *)
    assert (Hlin_add : forall n a b, length a = Nat.pow 2 n -> length b = Nat.pow 2 n ->
      fwht n (zip_add a b) = zip_add (fwht n a) (fwht n b)).
    { clear. induction n as [| n' IHn]; intros a b Ha Hb; simpl in *; [reflexivity |].
      set (m := Nat.pow 2 n') in *.
      assert (Hfa : firstn m (zip_add a b) = zip_add (firstn m a) (firstn m b)).
      { clear. revert a b. induction m as [| m' IHm]; intros [| x xr] [| y yr]; simpl; try reflexivity.
        rewrite IHm; reflexivity. }
      assert (Hsa : skipn m (zip_add a b) = zip_add (skipn m a) (skipn m b)).
      { clear. revert a b. induction m as [| m' IHm]; intros [| x xr] [| y yr]; simpl;
          try reflexivity; [destruct (skipn m' xr); reflexivity | apply IHm]. }
      rewrite Hfa, Hsa, !IHn by (rewrite ?length_firstn, ?length_skipn; lia).
      assert (Hcomm_add : forall u1 u2 v1 v2,
        zip_add (zip_add u1 v1) (zip_add u2 v2) = zip_add (zip_add u1 u2) (zip_add v1 v2)).
      { clear. induction u1 as [| a1 r1 IH1]; intros [| a2 r2] [| b1 s1] [| b2 s2]; simpl; try reflexivity.
        rewrite IH1. f_equal; ring. }
      assert (Hcomm_sub : forall u1 u2 v1 v2,
        zip_sub (zip_add u1 v1) (zip_add u2 v2) = zip_add (zip_sub u1 u2) (zip_sub v1 v2)).
      { clear. induction u1 as [| a1 r1 IH1]; intros [| a2 r2] [| b1 s1] [| b2 s2]; simpl; try reflexivity.
        rewrite IH1. f_equal; ring. }
      assert (Hza_app : forall p1 p2 q1 q2, length p1 = length q1 ->
        zip_add (p1 ++ p2) (q1 ++ q2) = zip_add p1 q1 ++ zip_add p2 q2).
      { clear. induction p1 as [| x xr IHp]; intros p2 [| y yr] q2 H; simpl in *; try lia; [reflexivity |].
        rewrite IHp by lia; reflexivity. }
      rewrite Hza_app; [| rewrite !zip_add_length by (rewrite !fwht_length by (rewrite ?length_firstn, ?length_skipn; lia); lia);
                          rewrite !fwht_length by (rewrite ?length_firstn, ?length_skipn; lia); lia].
      rewrite Hcomm_add, Hcomm_sub. reflexivity. }
    assert (Hlin_sub : forall n a b, length a = Nat.pow 2 n -> length b = Nat.pow 2 n ->
      fwht n (zip_sub a b) = zip_sub (fwht n a) (fwht n b)).
    { clear. induction n as [| n' IHn]; intros a b Ha Hb; simpl in *; [reflexivity |].
      set (m := Nat.pow 2 n') in *.
      assert (Hfs : firstn m (zip_sub a b) = zip_sub (firstn m a) (firstn m b)).
      { clear. revert a b. induction m as [| m' IHm]; intros [| x xr] [| y yr]; simpl; try reflexivity.
        rewrite IHm; reflexivity. }
      assert (Hss : skipn m (zip_sub a b) = zip_sub (skipn m a) (skipn m b)).
      { clear. revert a b. induction m as [| m' IHm]; intros [| x xr] [| y yr]; simpl;
          try reflexivity; [destruct (skipn m' xr); reflexivity | apply IHm]. }
      rewrite Hfs, Hss, !IHn by (rewrite ?length_firstn, ?length_skipn; lia).
      assert (Hcomm_add : forall u1 u2 v1 v2,
        zip_add (zip_sub u1 v1) (zip_sub u2 v2) = zip_sub (zip_add u1 u2) (zip_add v1 v2)).
      { clear. induction u1 as [| a1 r1 IH1]; intros [| a2 r2] [| b1 s1] [| b2 s2]; simpl; try reflexivity.
        rewrite IH1. f_equal; ring. }
      assert (Hcomm_sub : forall u1 u2 v1 v2,
        zip_sub (zip_sub u1 v1) (zip_sub u2 v2) = zip_sub (zip_sub u1 u2) (zip_sub v1 v2)).
      { clear. induction u1 as [| a1 r1 IH1]; intros [| a2 r2] [| b1 s1] [| b2 s2]; simpl; try reflexivity.
        rewrite IH1. f_equal; ring. }
      assert (Hzs_app : forall p1 p2 q1 q2, length p1 = length q1 ->
        zip_sub (p1 ++ p2) (q1 ++ q2) = zip_sub p1 q1 ++ zip_sub p2 q2).
      { clear. induction p1 as [| x xr IHp]; intros p2 [| y yr] q2 H; simpl in *; try lia; [reflexivity |].
        rewrite IHp by lia; reflexivity. }
      rewrite Hzs_app; [| rewrite !zip_add_length by (rewrite !fwht_length by (rewrite ?length_firstn, ?length_skipn; lia); lia);
                          rewrite !fwht_length by (rewrite ?length_firstn, ?length_skipn; lia); lia].
      rewrite Hcomm_add, Hcomm_sub. reflexivity. }
    rewrite Hlin_add, Hlin_sub by assumption.
    unfold lo, hi. rewrite !IH by assumption.
    rewrite zip_add_scale, zip_sub_scale.
    destruct (zip_butterfly_involutive (firstn h xs) (skipn h xs) ltac:(lia)) as [Hb1 Hb2].
    assert (Hmap_mul : forall a b l, map (Z.mul a) (map (Z.mul b) l) = map (Z.mul (a * b)) l).
    { clear. intros a b. induction l as [| x xr IHl]; simpl; [reflexivity | rewrite IHl; f_equal; ring]. }
    rewrite zip_add_scale, zip_sub_scale.
    rewrite Hb1, Hb2, !Hmap_mul.
    rewrite <- map_app, firstn_skipn.
    replace (Z.of_nat (S W')) with (Z.succ (Z.of_nat W')) by lia.
    rewrite Z.pow_succ_r by lia.
    replace (2 ^ Z.of_nat W' * 2) with (2 * 2 ^ Z.of_nat W') by ring.
    reflexivity.
Qed.

(** Exact integer Parseval identity: [sum_sq (fwht W xs) = 2^W * sum_sq xs]. *)
Theorem fwht_parseval : forall W xs,
  length xs = Nat.pow 2 W ->
  sum_sq_Z (fwht W xs) = (2 ^ Z.of_nat W) * sum_sq_Z xs.
Proof.
  induction W as [| W' IH]; intros xs Hlen.
  - cbn [fwht]. replace (2 ^ Z.of_nat 0) with 1 by reflexivity. ring.
  - cbn [fwht].
    set (h := Nat.pow 2 W') in *.
    assert (Hlo_len : length (firstn h xs) = h) by (rewrite length_firstn; simpl in Hlen; unfold h in *; lia).
    assert (Hhi_len : length (skipn h xs) = h) by (rewrite length_skipn; simpl in Hlen; unfold h in *; lia).
    rewrite sum_sq_Z_app.
    rewrite zip_butterfly_parseval by (rewrite !fwht_length; lia).
    rewrite !IH by assumption.
    replace (Z.of_nat (S W')) with (Z.succ (Z.of_nat W')) by lia.
    rewrite Z.pow_succ_r by lia.
    assert (Hxs : sum_sq_Z xs = sum_sq_Z (firstn h xs) + sum_sq_Z (skipn h xs))
      by (rewrite <- sum_sq_Z_app, firstn_skipn; reflexivity).
    rewrite Hxs. ring.
Qed.

(** ========================================================================= *)
(** 4. HADAMARD-POINCARE REPRODUCING BASIS & ORTHOGONAL GRAM MATRIX           *)
(** ========================================================================= *)

Fixpoint dot_Z (xs ys : list Z) : Z :=
  match xs, ys with
  | x :: xr, y :: yr => x * y + dot_Z xr yr
  | _, _ => 0
  end.

Lemma dot_Z_self_eq_sum_sq : forall xs,
  dot_Z xs xs = sum_sq_Z xs.
Proof.
  induction xs as [| x xr IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma dot_Z_comm : forall xs ys,
  dot_Z xs ys = dot_Z ys xs.
Proof.
  induction xs as [| x xr IH]; intros [| y yr]; simpl; try reflexivity.
  rewrite IH. ring.
Qed.

Lemma dot_Z_app : forall x1 x2 y1 y2,
  length x1 = length y1 ->
  dot_Z (x1 ++ x2) (y1 ++ y2) = dot_Z x1 y1 + dot_Z x2 y2.
Proof.
  induction x1 as [| a ar IH]; intros x2 y1 y2 Hlen; destruct y1 as [| b br];
    cbn [length app dot_Z] in *; try discriminate.
  - ring.
  - rewrite (IH x2 br y2 ltac:(lia)). ring.
Qed.

Lemma dot_Z_map_mul_r : forall c xs ys,
  dot_Z xs (map (Z.mul c) ys) = c * dot_Z xs ys.
Proof.
  intros c. induction xs as [| x xr IH]; intros [| y yr]; simpl; try ring.
  rewrite IH. ring.
Qed.

Lemma dot_Z_repeat0_r : forall xs n,
  dot_Z xs (repeat 0 n) = 0.
Proof.
  induction xs as [| x xr IH]; intros [| n']; simpl; try ring.
  rewrite IH. ring.
Qed.

Lemma zip_butterfly_dot : forall x1 x2 y1 y2,
  length x1 = length x2 -> length y1 = length y2 -> length x1 = length y1 ->
  dot_Z (zip_add x1 x2) (zip_add y1 y2) + dot_Z (zip_sub x1 x2) (zip_sub y1 y2) =
  2 * (dot_Z x1 y1 + dot_Z x2 y2).
Proof.
  induction x1 as [| a1 ar1 IH];
    intros [| a2 ar2] [| b1 br1] [| b2 br2] Hx Hy Hxy;
    cbn [length zip_add zip_sub dot_Z] in *; try discriminate.
  - ring.
  - pose proof (IH ar2 br1 br2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hih.
    replace ((a1 + a2) * (b1 + b2) + dot_Z (zip_add ar1 ar2) (zip_add br1 br2) +
             ((a1 - a2) * (b1 - b2) + dot_Z (zip_sub ar1 ar2) (zip_sub br1 br2)))
      with (2 * (a1 * b1 + a2 * b2) +
            (dot_Z (zip_add ar1 ar2) (zip_add br1 br2) + dot_Z (zip_sub ar1 ar2) (zip_sub br1 br2))) by ring.
    rewrite Hih. ring.
Qed.

(** Full bilinear Plancherel / Parseval identity for [fwht]. *)
Theorem fwht_dot_Z_parseval : forall W xs ys,
  length xs = Nat.pow 2 W ->
  length ys = Nat.pow 2 W ->
  dot_Z (fwht W xs) (fwht W ys) = (2 ^ Z.of_nat W) * dot_Z xs ys.
Proof.
  induction W as [| W' IH]; intros xs ys Hx Hy.
  - cbn [fwht]. replace (2 ^ Z.of_nat 0) with 1 by reflexivity. ring.
  - cbn [fwht].
    set (h := Nat.pow 2 W') in *.
    assert (Hx1 : length (firstn h xs) = h) by (rewrite length_firstn; simpl in Hx; unfold h in *; lia).
    assert (Hx2 : length (skipn h xs) = h) by (rewrite length_skipn; simpl in Hx; unfold h in *; lia).
    assert (Hy1 : length (firstn h ys) = h) by (rewrite length_firstn; simpl in Hy; unfold h in *; lia).
    assert (Hy2 : length (skipn h ys) = h) by (rewrite length_skipn; simpl in Hy; unfold h in *; lia).
    rewrite dot_Z_app by (rewrite !zip_add_length; rewrite !fwht_length; lia).
    rewrite zip_butterfly_dot by (rewrite !fwht_length; lia).
    rewrite !IH by assumption.
    replace (Z.of_nat (S W')) with (Z.succ (Z.of_nat W')) by lia.
    rewrite Z.pow_succ_r by lia.
    assert (Hxy : dot_Z xs ys = dot_Z (firstn h xs) (firstn h ys) + dot_Z (skipn h xs) (skipn h ys)).
    { rewrite <- (firstn_skipn h xs) at 1. rewrite <- (firstn_skipn h ys) at 1.
      rewrite dot_Z_app by lia. reflexivity. }
    rewrite Hxy. ring.
Qed.

Fixpoint std_basis_Z (n m : nat) : list Z :=
  match n with
  | O => []
  | S n' =>
      match m with
      | O => 1 :: repeat 0 n'
      | S m' => 0 :: std_basis_Z n' m'
      end
  end.

Lemma std_basis_Z_length : forall n m,
  length (std_basis_Z n m) = n.
Proof.
  induction n as [| n' IH]; intros [| m']; simpl; [reflexivity | reflexivity | | rewrite IH; reflexivity].
  rewrite repeat_length. reflexivity.
Qed.

Lemma dot_Z_std_basis_r : forall xs m,
  (m < length xs)%nat ->
  dot_Z xs (std_basis_Z (length xs) m) = nth m xs 0.
Proof.
  induction xs as [| x xr IH]; intros [| m'] Hm; simpl in *; try lia.
  - rewrite dot_Z_repeat0_r. ring.
  - rewrite IH by lia. ring.
Qed.

Lemma nth_repeat_0 : forall n k,
  nth k (repeat 0 n) 0 = 0.
Proof.
  induction n as [| n' IH]; intros [| k']; simpl; [reflexivity | reflexivity | reflexivity | apply IH].
Qed.

Lemma nth_std_basis_Z : forall n m k,
  (m < n)%nat -> (k < n)%nat ->
  nth k (std_basis_Z n m) 0 = if Nat.eqb m k then 1 else 0.
Proof.
  induction n as [| n' IH]; intros [| m'] [| k'] Hm Hk; simpl in *; try lia.
  - apply nth_repeat_0.
  - apply IH; lia.
Qed.

Lemma dot_Z_std_basis_r_len : forall xs n m,
  length xs = n -> (m < n)%nat ->
  dot_Z xs (std_basis_Z n m) = nth m xs 0.
Proof.
  intros xs n m <- Hm. apply dot_Z_std_basis_r; exact Hm.
Qed.

Lemma dot_Z_std_basis_orthog : forall n m k,
  (m < n)%nat -> (k < n)%nat ->
  dot_Z (std_basis_Z n m) (std_basis_Z n k) = if Nat.eqb m k then 1 else 0.
Proof.
  intros n m k Hm Hk.
  rewrite (dot_Z_std_basis_r_len (std_basis_Z n m) n k) by (try apply std_basis_Z_length; exact Hk).
  apply nth_std_basis_Z; assumption.
Qed.

(** [hadamard_poincare_row W m] is the discrete Poincare basis vector for frequency [m]:
    taking inner product with it reproduces the [m]-th Walsh-Hadamard transform coefficient. *)
Definition hadamard_poincare_row (W m : nat) : list Z :=
  fwht W (std_basis_Z (Nat.pow 2 W) m).

Theorem hadamard_poincare_row_length : forall W m,
  length (hadamard_poincare_row W m) = Nat.pow 2 W.
Proof.
  intros W m. unfold hadamard_poincare_row.
  apply fwht_length, std_basis_Z_length.
Qed.

(** Reproducing formula: [<xs, P_m> = (fwht W xs)[m]]. *)
Theorem hadamard_poincare_reproducing : forall W xs m,
  length xs = Nat.pow 2 W ->
  (m < Nat.pow 2 W)%nat ->
  dot_Z xs (hadamard_poincare_row W m) = nth m (fwht W xs) 0.
Proof.
  intros W xs m Hlen Hm.
  unfold hadamard_poincare_row.
  set (E := std_basis_Z (Nat.pow 2 W) m).
  assert (HE_len : length E = Nat.pow 2 W) by apply std_basis_Z_length.
  assert (Hpow_pos : (2 ^ Z.of_nat W <> 0)%Z).
  { pose proof (Z.pow_pos_nonneg 2 (Z.of_nat W) ltac:(lia) ltac:(lia)); lia. }
  apply (Z.mul_reg_l _ _ (2 ^ Z.of_nat W) Hpow_pos).
  rewrite <- (fwht_dot_Z_parseval W xs (fwht W E) Hlen (fwht_length W E HE_len)).
  rewrite (fwht_involutive W E HE_len).
  rewrite dot_Z_map_mul_r.
  unfold E.
  rewrite (dot_Z_std_basis_r_len (fwht W xs) (Nat.pow 2 W) m (fwht_length W xs Hlen) Hm).
  reflexivity.
Qed.

(** Exact Gram orthogonality matrix of the discrete Poincare basis:
    [<P_m, P_n> = 2^W * delta_{m, n}]. *)
Theorem hadamard_poincare_gram_orthog : forall W m n,
  (m < Nat.pow 2 W)%nat ->
  (n < Nat.pow 2 W)%nat ->
  dot_Z (hadamard_poincare_row W m) (hadamard_poincare_row W n) =
  if Nat.eqb m n then 2 ^ Z.of_nat W else 0.
Proof.
  intros W m n Hm Hn.
  unfold hadamard_poincare_row.
  rewrite fwht_dot_Z_parseval by apply std_basis_Z_length.
  rewrite dot_Z_std_basis_orthog by assumption.
  destruct (Nat.eqb m n); ring.
Qed.

(** Unified Hadamard-Poincare Basis Package (N22):
    reproducing formula + orthogonal Gram matrix + full spanning involution + Parseval. *)
Theorem hadamard_poincare_full_span_parseval : forall W xs,
  length xs = Nat.pow 2 W ->
  (forall m, (m < Nat.pow 2 W)%nat ->
     dot_Z xs (hadamard_poincare_row W m) = nth m (fwht W xs) 0) /\
  (forall m n, (m < Nat.pow 2 W)%nat -> (n < Nat.pow 2 W)%nat ->
     dot_Z (hadamard_poincare_row W m) (hadamard_poincare_row W n) =
     if Nat.eqb m n then 2 ^ Z.of_nat W else 0) /\
  fwht W (fwht W xs) = map (Z.mul (2 ^ Z.of_nat W)) xs /\
  sum_sq_Z (fwht W xs) = (2 ^ Z.of_nat W) * sum_sq_Z xs.
Proof.
  intros W xs Hlen. repeat split.
  - intros m Hm. apply hadamard_poincare_reproducing; assumption.
  - intros m n Hm Hn. apply hadamard_poincare_gram_orthog; assumption.
  - apply fwht_involutive; exact Hlen.
  - apply fwht_parseval; exact Hlen.
Qed.
