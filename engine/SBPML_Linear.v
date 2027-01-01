(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_Linear.v — Geometric SBP8/SBP4 linear arithmetic and P00F halve-and-square accumulation. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings N06_RebaseLine SBPML_Formats.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Dynamic N06 geometric rebase (keeps positive SBP8 word in [S8_HALF .. S8_TOP]) *)

Definition s8_rebase_geo_step (raw beta : Z) : Z * Z :=
  if S8_TOP <? raw then (raw - S8_Q, beta + 1)
  else if raw <? S8_HALF then (raw + S8_Q, beta - 1)
  else (raw, beta).

Definition s8_rebase_geo (raw beta : Z) : Z * Z :=
  let '(r1, b1) := s8_rebase_geo_step raw beta in
  let '(r2, b2) := s8_rebase_geo_step r1 b1 in
  let '(r3, b3) := s8_rebase_geo_step r2 b2 in s8_rebase_geo_step r3 b3.

(** ** 2. Multiplier-free geometric SBP8 x SBP8 and SBP4 x SBP8 products *)

Definition s8_geo_mul_rebased (a b : Z) : Z * Z :=
  if (a =? 255) || (b =? 255) then (255, 0)
  else if (a =? 0) || (b =? 0) then (0, 0)
  else if (a =? 1) || (a =? 254) || (b =? 1) || (b =? 254) then
    (if Bool.eqb (s8_is_pos a) (s8_is_pos b) then 254 else 1, 0)
  else
    let '(m, db) := s8_rebase_geo (madd S8_I S8_L (s8_abs a) (s8_abs b)) 0 in
    (if Bool.eqb (s8_is_pos a) (s8_is_pos b) then m else s8_neg m, db).

Definition s4_lift_geo_s8 (w4 : Z) : Z :=
  if w4 =? 0 then 0 else if w4 =? 1 then 1
  else if w4 =? 14 then 254 else if w4 =? 15 then 255
  else let m := S8_ONE + Z.shiftl (s4_geo_disp w4) 3 in if s4_is_pos w4 then m else s8_neg m.

Definition s4_s8_mul_rebased (w4 x8 : Z) : Z * Z := s8_geo_mul_rebased (s4_lift_geo_s8 w4) x8.

(** ** 3. Pure geometric 8-bit P00F halve-and-square accumulation *)

Definition s8_geo_halve_k  (a k : Z) : Z := S8_ONE + Z.shiftr (mdisp S8_I S8_L a) k.
Definition s8_geo_square_k (a k : Z) : Z := S8_ONE + Z.shiftl (mdisp S8_I S8_L a) k.

Definition s8_sadd_hs_pos (a b k : Z) : Z * Z :=
  s8_rebase_geo (s8_geo_square_k (madd S8_I S8_L (s8_geo_halve_k a k) (s8_geo_halve_k b k)) k) 0.

Definition s8_sadd_hs (a b k : Z) : Z * Z :=
  if (a =? 255) || (b =? 255) then (255, 0)
  else if a =? 0 then (b, 0) else if b =? 0 then (a, 0)
  else if Bool.eqb (s8_is_pos a) (s8_is_pos b) then
    let '(m, db) := s8_sadd_hs_pos (s8_abs a) (s8_abs b) k in
    (if s8_is_pos a then m else s8_neg m, db)
  else
    let ma := s8_abs a in let mb := s8_abs b in
    if ma =? mb then (0, 0)
    else if mb <? ma then
      let '(m, db) := s8_rebase_geo (msub S8_I S8_L ma mb) 0 in (if s8_is_pos a then m else s8_neg m, db)
    else
      let '(m, db) := s8_rebase_geo (msub S8_I S8_L mb ma) 0 in (if s8_is_pos b then m else s8_neg m, db).

(** ** 4. Rebased accumulator step, 32-elem block dot product, and block vadd *)

Definition s8_acc_step (acc_w acc_b term_w term_b k : Z) : Z * Z :=
  if (acc_w =? 255) || (term_w =? 255) then (255, 0)
  else if term_w =? 0 then (acc_w, acc_b) else if acc_w =? 0 then (term_w, term_b)
  else
    let diff_b := term_b - acc_b in
    if 4 <=? diff_b then (term_w, term_b)
    else if diff_b <=? -4 then (acc_w, acc_b)
    else
      let '(tm, dt) := s8_rebase_geo (s8_abs term_w + Z.shiftl diff_b 5) 0 in
      let tw := if s8_is_pos term_w then tm else s8_neg tm in
      let '(sw, db) := s8_sadd_hs acc_w tw k in
      (sw, rebase_compose 0 (rebase_compose 0 acc_b dt) db).

Fixpoint sbp4_sbp8_dot_loop (ws xs : list Z) (acc_w acc_b k : Z) : Z * Z :=
  match ws, xs with
  | w :: ws', x :: xs' =>
    let '(pw, pb) := s4_s8_mul_rebased w x in
    let '(nw, nb) := s8_acc_step acc_w acc_b pw pb k in sbp4_sbp8_dot_loop ws' xs' nw nb k
  | _, _ => (acc_w, acc_b)
  end.

Definition sbp4_sbp8_blk_dot (wblk : sbp4_blk32) (xblk : sbp8_blk32) (k : Z) : Z * Z :=
  let '(aw, ab) := sbp4_sbp8_dot_loop (s4_qs wblk) (s8_ws xblk) 0 0 k in
  (aw, rebase_compose 0 ab (rebase_compose 0 (s8_beta xblk) (Z.shiftr (hdr_s_off (s4_hdr wblk)) 5))).

Fixpoint sbp8_vadd_list (xs ys : list Z) (k : Z) : list Z :=
  match xs, ys with
  | x :: xs', y :: ys' => fst (s8_sadd_hs x y k) :: sbp8_vadd_list xs' ys' k
  | _, _ => []
  end.

Definition sbp8_vadd_blk (a b : sbp8_blk32) (k : Z) : sbp8_blk32 :=
  mk_sbp8_blk (rebase_compose 0 (s8_beta a) (s8_beta b)) (sbp8_vadd_list (s8_ws a) (s8_ws b) k).

(** ** 5. Verified properties *)

Lemma s8_w_one_eq : P00A_WordStructure.W.one S8_I S8_L = S8_ONE.
Proof. vm_compute; reflexivity. Qed.

Lemma s8_finite_neg_props : forall a, (2 <= a <= 127 \/ 128 <= a <= 253) ->
  s8_neg a = 255 - a /\ s8_is_pos (s8_neg a) = negb (s8_is_pos a) /\
  s8_abs (s8_neg a) = s8_abs a /\ 128 <= s8_abs a <= 253.
Proof.
  intros a Ha; destruct s8_params_values as [_ [_ [HH _]]].
  assert (Hn : forall x, (2 <= x <= 127 \/ 128 <= x <= 253) -> s8_neg x = 255 - x) by
    (intros x Hx; unfold s8_neg, sbp_neg, c_zero, c_nan, full; rewrite HH;
     destruct (Z.eqb_spec x 0); [lia |]; destruct (Z.eqb_spec x (2 * 128 - 1)); lia).
  unfold s8_abs, s8_is_pos, sign_by_position; rewrite HH, Hn, Hn by lia.
  destruct (Z.leb_spec 128 a), (Z.leb_spec 128 (255 - a)); repeat split; lia.
Qed.

Lemma s8_rebase_geo_in_range : forall r b, 64 <= r <= 314 -> 128 <= fst (s8_rebase_geo r b) <= 253.
Proof.
  intros r b Hr; destruct s8_params_values as [_ [_ [HH [_ [_ [HT [_ HQ]]]]]]].
  assert (Hs : forall x y lo hi, 64 <= lo -> hi <= 314 -> lo <= x <= hi ->
    Z.min 128 (lo + 32) <= fst (s8_rebase_geo_step x y) <= Z.max 253 (hi - 32)) by
    (intros x y lo hi _ _ Hx; unfold s8_rebase_geo_step; rewrite HT, HH, HQ;
     destruct (Z.ltb_spec 253 x); [| destruct (Z.ltb_spec x 128)]; simpl; lia).
  unfold s8_rebase_geo;
    destruct (s8_rebase_geo_step r b) as [r1 b1] eqn:E1,
             (s8_rebase_geo_step r1 b1) as [r2 b2] eqn:E2,
             (s8_rebase_geo_step r2 b2) as [r3 b3] eqn:E3.
  pose proof (Hs r b 64 314 ltac:(lia) ltac:(lia) Hr) as H1; rewrite E1 in H1; simpl in H1.
  pose proof (Hs r1 b1 96 282 ltac:(lia) ltac:(lia) ltac:(lia)) as H2; rewrite E2 in H2; simpl in H2.
  pose proof (Hs r2 b2 128 253 ltac:(lia) ltac:(lia) ltac:(lia)) as H3; rewrite E3 in H3; simpl in H3.
  pose proof (Hs r3 b3 128 253 ltac:(lia) ltac:(lia) ltac:(lia)); lia.
Qed.

Theorem s8_rebase_geo_step_conserves : forall r b,
  let '(r', b') := s8_rebase_geo_step r b in r' + Z.shiftl b' 5 = r + Z.shiftl b 5.
Proof.
  intros r b; destruct s8_params_values as [_ [_ [HH [_ [_ [HT [_ HQ]]]]]]].
  unfold s8_rebase_geo_step; rewrite HT, HH, HQ.
  destruct (Z.ltb_spec 253 r); [| destruct (Z.ltb_spec r 128)]; rewrite !Z.shiftl_mul_pow2 by lia; lia.
Qed.

Theorem s8_geo_mul_zero_l : forall b, b <> 255 -> s8_geo_mul_rebased 0 b = (0, 0).
Proof. intros b Hb; unfold s8_geo_mul_rebased; destruct (Z.eqb_spec b 255); [contradiction | reflexivity]. Qed.

Theorem s8_geo_mul_zero_r : forall a, a <> 255 -> s8_geo_mul_rebased a 0 = (0, 0).
Proof. intros a Ha; unfold s8_geo_mul_rebased; destruct (Z.eqb_spec a 255); [contradiction |]; destruct (Z.eqb_spec a 0); reflexivity. Qed.

Theorem s8_geo_mul_one_r : forall a, 128 <= a <= 253 -> s8_geo_mul_rebased a S8_ONE = (a, 0).
Proof.
  intros a Ha; destruct s8_params_values as [_ [_ [HH [HO [_ [HT [_ HQ]]]]]]].
  unfold s8_geo_mul_rebased, s8_abs, s8_is_pos, sign_by_position,
         madd, line_add, omul_raw, s8_rebase_geo, s8_rebase_geo_step; rewrite s8_w_one_eq, HO, HH, HT, HQ.
  repeat match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y); try lia end; simpl.
  destruct (Z.leb_spec 128 a); [simpl | lia]; replace (a + 192 - 192) with a by lia.
  repeat match goal with |- context [?x <? ?y] => destruct (Z.ltb_spec x y); try lia end; reflexivity.
Qed.

Theorem s8_geo_mul_sign_equiv : forall a b,
  (2 <= a <= 127 \/ 128 <= a <= 253) -> (2 <= b <= 127 \/ 128 <= b <= 253) ->
  fst (s8_geo_mul_rebased (s8_neg a) b) = s8_neg (fst (s8_geo_mul_rebased a b)).
Proof.
  intros a b Ha Hb; destruct (s8_finite_neg_props a Ha) as [Hna [Hpa [Haa Hra]]], (s8_finite_neg_props b Hb) as [_ [_ [_ Hrb]]].
  unfold s8_geo_mul_rebased; repeat match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y); try lia end; rewrite Haa, Hpa.
  set (raw := madd S8_I S8_L (s8_abs a) (s8_abs b)); assert (Hraw : 64 <= raw <= 314) by
    (subst raw; unfold madd, line_add, omul_raw; rewrite s8_w_one_eq; destruct s8_params_values as [_ [_ [_ [HO _]]]]; lia).
  pose proof (s8_rebase_geo_in_range raw 0 Hraw) as Hm; destruct (s8_rebase_geo raw 0) as [m db]; simpl in *.
  destruct (s8_is_pos a), (s8_is_pos b); simpl; try reflexivity;
    symmetry; apply s8_neg_involutive; unfold is_code, full; destruct s8_params_values as [_ [_ [HH _]]]; lia.
Qed.

Theorem s8_geo_halve_square_id_k0 : forall a, s8_geo_square_k (s8_geo_halve_k a 0) 0 = a.
Proof. intros a; unfold s8_geo_square_k, s8_geo_halve_k, mdisp; rewrite Z.shiftr_0_r, Z.shiftl_0_r, s8_w_one_eq; lia. Qed.

Theorem s8_sadd_hs_pos_k0_is_madd : forall a b, s8_sadd_hs_pos a b 0 = s8_rebase_geo (madd S8_I S8_L a b) 0.
Proof. intros a b; unfold s8_sadd_hs_pos, s8_geo_halve_k, s8_geo_square_k, mdisp; rewrite !Z.shiftr_0_r, Z.shiftl_0_r, s8_w_one_eq; f_equal; unfold madd, line_add, omul_raw; lia. Qed.

Theorem s8_sadd_hs_cancel : forall a k, (2 <= a <= 127 \/ 128 <= a <= 253) -> s8_sadd_hs a (s8_neg a) k = (0, 0).
Proof.
  intros a k Ha; destruct (s8_finite_neg_props a Ha) as [Hna [Hpa [Haa _]]]; unfold s8_sadd_hs; rewrite Hpa, Haa.
  destruct (Z.eqb_spec a 255); [lia |]; destruct (Z.eqb_spec (s8_neg a) 255); [lia |];
  destruct (Z.eqb_spec a 0); [lia |]; destruct (Z.eqb_spec (s8_neg a) 0); [lia |].
  destruct (s8_is_pos a); simpl; rewrite Z.eqb_refl; reflexivity.
Qed.

Theorem s8_acc_step_zero_term : forall aw ab tb k, aw <> 255 -> s8_acc_step aw ab 0 tb k = (aw, ab).
Proof. intros aw ab tb k H; unfold s8_acc_step; destruct (Z.eqb_spec aw 255); [lia | reflexivity]. Qed.

Theorem s8_acc_step_dominates_hi : forall aw ab tw tb k,
  aw <> 0 -> aw <> 255 -> tw <> 0 -> tw <> 255 -> 4 <= tb - ab ->
  s8_acc_step aw ab tw tb k = (tw, tb).
Proof.
  intros aw ab tw tb k Ha0 HaN Ht0 HtN Hd; unfold s8_acc_step.
  destruct (Z.eqb_spec aw 255); [lia |]; destruct (Z.eqb_spec tw 255); [lia |].
  destruct (Z.eqb_spec tw 0); [lia |]; destruct (Z.eqb_spec aw 0); [lia |].
  destruct (Z.leb_spec 4 (tb - ab)); [reflexivity | lia].
Qed.

Theorem s8_acc_step_dominates_lo : forall aw ab tw tb k,
  aw <> 0 -> aw <> 255 -> tw <> 0 -> tw <> 255 -> tb - ab <= -4 ->
  s8_acc_step aw ab tw tb k = (aw, ab).
Proof.
  intros aw ab tw tb k Ha0 HaN Ht0 HtN Hd; unfold s8_acc_step.
  destruct (Z.eqb_spec aw 255); [lia |]; destruct (Z.eqb_spec tw 255); [lia |].
  destruct (Z.eqb_spec tw 0); [lia |]; destruct (Z.eqb_spec aw 0); [lia |].
  destruct (Z.leb_spec 4 (tb - ab)); [lia |]; destruct (Z.leb_spec (tb - ab) (-4)); [reflexivity | lia].
Qed.
