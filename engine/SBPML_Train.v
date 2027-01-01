(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_Train.v — Unified geometric SBP8 training (SGD, Momentum, AdamW)
    and dynamic SBP8 -> SBP4 block sync, composed strictly from SBP core + Waves 1-2. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N06_RebaseLine SBPML_Formats SBPML_Convert SBPML_Linear.

Open Scope Z_scope.

(** ** 1. Odd-symmetric geometric learning-rate shift *)
Definition s8_geo_lr_shift (g lr_shift : Z) : Z :=
  if s8_is_sentinel g then 0
  else
    let raw := s8_abs g - Z.shiftl lr_shift 3 in
    if raw <? S8_HALF then 0
    else let m := s8_clamp_pos raw in
         if s8_is_pos g then m else s8_neg m.

(** ** 2. Geometric SBP8 SGD, Momentum, and AdamW steps *)
Definition s8_sgd_step (w g lr_sh k : Z) : Z * Z :=
  let step := s8_geo_lr_shift g lr_sh in
  if step =? 0 then (w, 0) else s8_sadd_hs w (s8_neg step) k.

Definition s8_mom_step (w v g beta_sh lr_sh k : Z) : (Z * Z) * Z :=
  let v_dec := s8_geo_lr_shift v beta_sh in
  let '(v_new, _) := s8_sadd_hs v_dec g k in
  let step := s8_geo_lr_shift v_new lr_sh in
  let '(w_new, db) := if step =? 0 then (w, 0) else s8_sadd_hs w (s8_neg step) k in
  ((w_new, v_new), db).

Definition s8_adamw_step (w m v g wd_sh lr_sh k : Z) : (Z * Z * Z) * Z :=
  let m_dec := s8_geo_lr_shift m 1 in
  let '(m_new, _) := s8_sadd_hs m_dec g k in
  let '(g2, _) := s8_geo_mul_rebased g g in
  let v_dec := s8_geo_lr_shift v 1 in
  let '(v_new, _) := s8_sadd_hs v_dec g2 k in
  let denom := if (v_new =? 0) || s8_is_sentinel v_new then S8_ONE else s8_geo_halve_k (s8_abs v_new) 1 in
  let ratio :=
    if (m_new =? 0) || s8_is_sentinel m_new then 0
    else let '(rm, _) := s8_rebase_geo (msub S8_I S8_L (s8_abs m_new) denom) 0 in
         if s8_is_pos m_new then rm else s8_neg rm in
  let wd := s8_geo_lr_shift w wd_sh in
  let '(w_dec, db1) := if wd =? 0 then (w, 0) else s8_sadd_hs w (s8_neg wd) k in
  let step := s8_geo_lr_shift ratio lr_sh in
  let '(w_new, db2) := if step =? 0 then (w_dec, 0) else s8_sadd_hs w_dec (s8_neg step) k in
  ((w_new, m_new, v_new), db1 + db2).

(** ** 3. Dynamic SBP8 -> SBP4 block sync *)
Definition s8_train_sync_blk (b : sbp8_blk32) : sbp4_blk32 := s8_blk_to_s4_blk b.

(** ** 4. Verified properties *)
Local Lemma s8_sentinel_false_finite : forall w,
  (2 <= w <= 127 \/ 128 <= w <= 253) -> s8_is_sentinel w = false.
Proof.
  intros w Hw; unfold s8_is_sentinel, c_zero, c_neg_inf, c_pos_inf, c_nan, full.
  destruct s8_params_values as [_ [_ [HH _]]]; rewrite HH.
  repeat match goal with |- context [w =? ?y] => destruct (Z.eqb_spec w y); [lia |] end; reflexivity.
Qed.

Local Lemma s8_clamp_pos_range : forall r, 128 <= s8_clamp_pos r <= 253.
Proof.
  intro r; unfold s8_clamp_pos; destruct s8_params_values as [_ [_ [HH [_ [_ [HT _]]]]]]; rewrite HH, HT.
  destruct (Z.ltb_spec r 128); [lia |]; destruct (Z.ltb_spec 253 r); lia.
Qed.

Local Lemma s8_rebase_geo_wide : forall r b,
  0 <= r <= 381 -> 128 <= fst (s8_rebase_geo r b) <= 253.
Proof.
  intros r b Hr; destruct s8_params_values as [_ [_ [HH [_ [_ [HT [_ HQ]]]]]]].
  assert (Hs : forall x y lo hi, 0 <= lo -> hi <= 381 -> lo <= x <= hi ->
    Z.min 128 (lo + 32) <= fst (s8_rebase_geo_step x y) <= Z.max 253 (hi - 32)) by
    (intros x y lo hi _ _ Hx; unfold s8_rebase_geo_step; rewrite HT, HH, HQ;
     destruct (Z.ltb_spec 253 x); [| destruct (Z.ltb_spec x 128)]; simpl; lia).
  unfold s8_rebase_geo;
    destruct (s8_rebase_geo_step r b) as [r1 b1] eqn:E1,
             (s8_rebase_geo_step r1 b1) as [r2 b2] eqn:E2,
             (s8_rebase_geo_step r2 b2) as [r3 b3] eqn:E3.
  pose proof (Hs r b 0 381 ltac:(lia) ltac:(lia) Hr) as H1; rewrite E1 in H1; simpl in H1.
  pose proof (Hs r1 b1 32 349 ltac:(lia) ltac:(lia) ltac:(lia)) as H2; rewrite E2 in H2; simpl in H2.
  pose proof (Hs r2 b2 64 317 ltac:(lia) ltac:(lia) ltac:(lia)) as H3; rewrite E3 in H3; simpl in H3.
  pose proof (Hs r3 b3 96 285 ltac:(lia) ltac:(lia) ltac:(lia)); lia.
Qed.

Local Lemma s8_sadd_hs_pos_range : forall ma mb k,
  128 <= ma <= 253 -> 128 <= mb <= 253 -> k <= 6 ->
  128 <= fst (s8_sadd_hs_pos ma mb k) <= 253.
Proof.
  intros ma mb k Hma Hmb Hk; unfold s8_sadd_hs_pos, s8_geo_square_k, s8_geo_halve_k, madd, line_add, omul_raw, mdisp.
  rewrite s8_w_one_eq; destruct s8_params_values as [_ [_ [_ [HO _]]]]; rewrite HO; apply s8_rebase_geo_wide.
  replace (192 + Z.shiftr (ma - 192) k + (192 + Z.shiftr (mb - 192) k) - 192 - 192)
    with (Z.shiftr (ma - 192) k + Z.shiftr (mb - 192) k) by lia.
  destruct (Z_lt_ge_dec k 0).
  - set (n := - k); replace k with (- n) by lia; rewrite Z.shiftl_opp_r, !Z.shiftr_opp_r.
    rewrite Z.shiftr_div_pow2, !Z.shiftl_mul_pow2, <- Z.mul_add_distr_r, Z.div_mul by (try apply Z.pow_nonzero; lia); lia.
  - assert (Hks : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6) by lia.
    assert (Hone : forall k' x, (k' = 0 \/ k' = 1 \/ k' = 2 \/ k' = 3 \/ k' = 4 \/ k' = 5 \/ k' = 6) ->
      -64 <= x <= 61 -> -64 <= (x / 2 ^ k') * 2 ^ k' <= 61).
    { intros k' x Hk' Hx; assert (Hp : 0 < 2 ^ k') by (apply Z.pow_pos_nonneg; lia);
      pose proof (Z.div_mod x (2 ^ k') ltac:(lia)); pose proof (Z.mod_pos_bound x (2 ^ k') Hp);
      destruct Hk' as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; lia. }
    rewrite !Z.shiftr_div_pow2, Z.shiftl_mul_pow2, Z.mul_add_distr_r by lia;
    pose proof (Hone k (ma - 192) Hks ltac:(lia)); pose proof (Hone k (mb - 192) Hks ltac:(lia)); lia.
Qed.

Theorem s8_geo_lr_shift_zero : forall sh, s8_geo_lr_shift 0 sh = 0.
Proof. intro sh; unfold s8_geo_lr_shift; vm_compute; reflexivity. Qed.

Theorem s8_geo_lr_shift_odd : forall g sh,
  (2 <= g <= 127 \/ 128 <= g <= 253) ->
  s8_geo_lr_shift (s8_neg g) sh = s8_neg (s8_geo_lr_shift g sh).
Proof.
  intros g sh Hg; destruct (s8_finite_neg_props g Hg) as [Hng [Hpg [Hag _]]].
  unfold s8_geo_lr_shift; rewrite !s8_sentinel_false_finite by lia; rewrite Hag, Hpg.
  set (raw := s8_abs g - Z.shiftl sh 3); destruct (Z.ltb_spec raw S8_HALF); [vm_compute; reflexivity |].
  pose proof (s8_clamp_pos_range raw) as Hm; destruct (s8_is_pos g); simpl; [reflexivity |].
  symmetry; apply s8_neg_involutive; unfold is_code, full; destruct s8_params_values as [_ [_ [HH _]]]; lia.
Qed.

Theorem s8_sgd_zero_grad_fixed : forall w sh k, s8_sgd_step w 0 sh k = (w, 0).
Proof. intros w sh k; unfold s8_sgd_step; rewrite s8_geo_lr_shift_zero; reflexivity. Qed.

Theorem s8_sgd_finite_closed : forall w g sh k,
  (2 <= w <= 127 \/ 128 <= w <= 253) -> (2 <= g <= 127 \/ 128 <= g <= 253) -> k <= 6 ->
  let w' := fst (s8_sgd_step w g sh k) in w' = 0 \/ 2 <= w' <= 127 \/ 128 <= w' <= 253.
Proof.
  intros w g sh k Hw Hg Hk; unfold s8_sgd_step; set (step := s8_geo_lr_shift g sh).
  assert (Hsign : forall (p : bool) m, 128 <= m <= 253 ->
    let x := if p then m else s8_neg m in x = 0 \/ 2 <= x <= 127 \/ 128 <= x <= 253) by
    (intros p m Hm; destruct p; [right; right; exact Hm |];
     destruct (s8_finite_neg_props m ltac:(right; exact Hm)) as [Hn _]; right; left; lia).
  destruct (Z.eqb_spec step 0); [right; exact Hw |].
  assert (Hstep : 2 <= step <= 127 \/ 128 <= step <= 253).
  { subst step; unfold s8_geo_lr_shift in *; rewrite s8_sentinel_false_finite in * by exact Hg.
    set (raw := s8_abs g - Z.shiftl sh 3) in *; destruct (Z.ltb_spec raw S8_HALF); [lia |].
    destruct (Hsign (s8_is_pos g) (s8_clamp_pos raw) (s8_clamp_pos_range raw)) as [H0 | Hst]; [lia | exact Hst]. }
  destruct (s8_finite_neg_props step Hstep) as [Hns _].
  set (b := s8_neg step); assert (Hb : 2 <= b <= 127 \/ 128 <= b <= 253) by lia.
  destruct (s8_finite_neg_props w Hw) as [_ [_ [_ Hrw]]], (s8_finite_neg_props b Hb) as [_ [_ [_ Hrb]]].
  unfold s8_sadd_hs;
  destruct (Z.eqb_spec w 255); [lia |]; destruct (Z.eqb_spec b 255); [lia |];
  destruct (Z.eqb_spec w 0); [lia |]; destruct (Z.eqb_spec b 0); [lia |]; cbn [orb].
  destruct (Bool.eqb (s8_is_pos w) (s8_is_pos b)).
  - pose proof (s8_sadd_hs_pos_range (s8_abs w) (s8_abs b) k Hrw Hrb Hk) as Hr.
    destruct (s8_sadd_hs_pos (s8_abs w) (s8_abs b) k) as [m db]; cbn [fst] in Hr |- *; apply Hsign, Hr.
  - assert (Hsub : forall x y, 128 <= x <= 253 -> 128 <= y <= 253 -> 0 <= msub S8_I S8_L x y <= 381) by
      (intros x y Hx Hy; unfold msub, line_sub, omul_raw; rewrite s8_w_one_eq;
       destruct s8_params_values as [_ [_ [_ [HO _]]]]; lia).
    destruct (Z.eqb_spec (s8_abs w) (s8_abs b)); [left; reflexivity |].
    destruct (Z.ltb_spec (s8_abs b) (s8_abs w));
      [pose proof (s8_rebase_geo_wide _ 0 (Hsub _ _ Hrw Hrb)) as Hr |
       pose proof (s8_rebase_geo_wide _ 0 (Hsub _ _ Hrb Hrw)) as Hr];
      destruct (s8_rebase_geo _ 0) as [m db]; cbn [fst] in Hr |- *; apply Hsign, Hr.
Qed.

Theorem s8_train_sync_hdr_valid : forall b, 0 <= s4_hdr (s8_train_sync_blk b) < 65536.
Proof. intro b; unfold s8_train_sync_blk, s8_blk_to_s4_blk; cbn [s4_hdr]; apply hdr_pack_range. Qed.
