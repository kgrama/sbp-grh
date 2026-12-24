(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125h1_TensorPowerPreorder.v — Real Part II (§4.1-4.2) of ordinary-rh-v2.pdf:
 *   Bounded-Height Integer Linear Forms, Kronecker Tensor Powers,
 *   Power-Comparison Preorder (eq. 10), and Lemma 11 Vanishing Bound.
 *
 *  Zero higher-P imports (pure Stdlib), zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Reals Lra Lia.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. INTEGER VECTORS, NORMS, PAIRING, AND KRONECKER TENSOR POWERS           *)
(** ========================================================================= *)

Definition ZVec : Type := list Z.

Fixpoint zdot (f v : ZVec) : Z :=
  match f, v with
  | fi :: fr, vi :: vr => fi * vi + zdot fr vr
  | _, _ => 0
  end.

Fixpoint zvec_l1 (v : ZVec) : Z :=
  match v with
  | [] => 0
  | vi :: vr => Z.abs vi + zvec_l1 vr
  end.

Fixpoint zvec_linf (v : ZVec) : Z :=
  match v with
  | [] => 0
  | vi :: vr => Z.max (Z.abs vi) (zvec_linf vr)
  end.

Definition zvec_scale (c : Z) (v : ZVec) : ZVec :=
  map (fun x => c * x) v.

Fixpoint zvec_add (u v : ZVec) : ZVec :=
  match u, v with
  | ui :: ur, vi :: vr => (ui + vi) :: zvec_add ur vr
  | _, _ => []
  end.

Definition zvec_tensor (u v : ZVec) : ZVec :=
  flat_map (fun ui => zvec_scale ui v) u.

Fixpoint zvec_tpow (n : nat) (v : ZVec) : ZVec :=
  match n with
  | O => [1]
  | S n' => zvec_tensor v (zvec_tpow n' v)
  end.

Fixpoint zvec_lincomb (cs : list Z) (Ys : list ZVec) (d : nat) : ZVec :=
  match cs, Ys with
  | c :: cr, Y :: Yr => zvec_add (zvec_scale c Y) (zvec_lincomb cr Yr d)
  | _, _ => repeat 0 d
  end.

(** ========================================================================= *)
(** 2. NORM & PAIRING MULTIPLICATIVITY                                        *)
(** ========================================================================= *)

Lemma zvec_l1_nonneg : forall v, 0 <= zvec_l1 v.
Proof.
  induction v as [| vi vr IH]; cbn [zvec_l1]; [lia |].
  pose proof (Z.abs_nonneg vi); lia.
Qed.

Lemma zvec_linf_nonneg : forall v, 0 <= zvec_linf v.
Proof.
  induction v as [| vi vr IH]; cbn [zvec_linf]; [lia |].
  pose proof (Z.abs_nonneg vi); lia.
Qed.

Lemma zvec_l1_app : forall u v,
  zvec_l1 (u ++ v) = zvec_l1 u + zvec_l1 v.
Proof.
  induction u as [| ui ur IH]; intro v; cbn [app zvec_l1]; [ring | rewrite IH; ring].
Qed.

Lemma zvec_l1_scale : forall c v,
  zvec_l1 (zvec_scale c v) = Z.abs c * zvec_l1 v.
Proof.
  intros c; induction v as [| vi vr IH]; unfold zvec_scale; cbn [map zvec_l1]; [ring |].
  rewrite Z.abs_mul.
  change (map (fun x : Z => c * x) vr) with (zvec_scale c vr).
  rewrite IH; ring.
Qed.

Theorem zvec_l1_tensor : forall u v,
  zvec_l1 (zvec_tensor u v) = zvec_l1 u * zvec_l1 v.
Proof.
  induction u as [| ui ur IH]; intro v; unfold zvec_tensor; cbn [flat_map zvec_l1]; [ring |].
  rewrite zvec_l1_app, zvec_l1_scale.
  change (flat_map (fun ui0 : Z => zvec_scale ui0 v) ur) with (zvec_tensor ur v).
  rewrite IH; ring.
Qed.

Theorem zvec_l1_tpow : forall n v,
  zvec_l1 (zvec_tpow n v) = Z.pow (zvec_l1 v) (Z.of_nat n).
Proof.
  induction n as [| n' IH]; intro v; cbn [zvec_tpow zvec_l1].
  - reflexivity.
  - rewrite zvec_l1_tensor, IH, Nat2Z.inj_succ, Z.pow_succ_r by (apply Nat2Z.is_nonneg).
    ring.
Qed.

Lemma zdot_app : forall f1 f2 u1 u2,
  length f1 = length u1 ->
  zdot (f1 ++ f2) (u1 ++ u2) = zdot f1 u1 + zdot f2 u2.
Proof.
  induction f1 as [| a ar IH]; intros f2 [| b br] u2 Hlen; cbn in Hlen;
    try discriminate; cbn [app zdot]; [ring |].
  rewrite IH by lia; ring.
Qed.

Lemma zdot_scale_l : forall c f v,
  zdot (zvec_scale c f) v = c * zdot f v.
Proof.
  intros c; induction f as [| fi fr IH]; intros [| vi vr]; unfold zvec_scale; cbn [map zdot];
    try ring.
  change (map (fun x : Z => c * x) fr) with (zvec_scale c fr).
  rewrite IH; ring.
Qed.

Lemma zdot_scale_r : forall c f v,
  zdot f (zvec_scale c v) = c * zdot f v.
Proof.
  intros c; induction f as [| fi fr IH]; intros [| vi vr]; unfold zvec_scale; cbn [map zdot];
    try ring.
  change (map (fun x : Z => c * x) vr) with (zvec_scale c vr).
  rewrite IH; ring.
Qed.

Lemma zdot_add_r : forall f u v,
  length u = length v ->
  zdot f (zvec_add u v) = zdot f u + zdot f v.
Proof.
  induction f as [| fi fr IH]; intros [| ui ur] [| vi vr] Hlen; cbn in Hlen;
    try discriminate; cbn [zvec_add zdot]; try ring.
  rewrite IH by lia; ring.
Qed.

Lemma zvec_scale_length : forall c v, length (zvec_scale c v) = length v.
Proof.
  intros c v; unfold zvec_scale; apply length_map.
Qed.

Lemma zvec_add_length : forall u v,
  length u = length v -> length (zvec_add u v) = length u.
Proof.
  induction u as [| ui ur IH]; intros [| vi vr] Hlen; cbn in Hlen; try discriminate;
    cbn [zvec_add length]; [reflexivity | f_equal; exact (IH vr ltac:(lia))].
Qed.

Theorem zdot_tensor : forall f g u v,
  length f = length u ->
  length g = length v ->
  zdot (zvec_tensor f g) (zvec_tensor u v) = zdot f u * zdot g v.
Proof.
  induction f as [| fi fr IH]; intros g [| ui ur] v Hlu Hlv; cbn in Hlu;
    try discriminate; unfold zvec_tensor; cbn [flat_map zdot]; [ring |].
  rewrite zdot_app by (rewrite !zvec_scale_length; exact Hlv).
  rewrite zdot_scale_l, zdot_scale_r.
  change (flat_map (fun ui0 : Z => zvec_scale ui0 g) fr) with (zvec_tensor fr g).
  change (flat_map (fun ui0 : Z => zvec_scale ui0 v) ur) with (zvec_tensor ur v).
  rewrite IH by lia; ring.
Qed.

Theorem zdot_abs_le_linf_l1 : forall f v,
  Z.abs (zdot f v) <= zvec_linf f * zvec_l1 v.
Proof.
  induction f as [| fi fr IH]; intros [| vi vr]; cbn [zdot zvec_linf zvec_l1].
  - rewrite Z.abs_0; lia.
  - rewrite Z.abs_0; pose proof (Z.abs_nonneg vi); pose proof (zvec_l1_nonneg vr); nia.
  - rewrite Z.abs_0; pose proof (Z.abs_nonneg fi); pose proof (zvec_linf_nonneg fr); nia.
  - eapply Z.le_trans; [apply Z.abs_triangle |].
    rewrite Z.abs_mul.
    pose proof (IH vr) as Hih.
    pose proof (Z.le_max_l (Z.abs fi) (zvec_linf fr)) as Hml.
    pose proof (Z.le_max_r (Z.abs fi) (zvec_linf fr)) as Hmr.
    pose proof (Z.abs_nonneg vi); pose proof (zvec_l1_nonneg vr); nia.
Qed.

(** ========================================================================= *)
(** 3. BOUNDED-HEIGHT LINEAR FORMS & POWER-COMPARISON PREORDER (EQ. 10)       *)
(** ========================================================================= *)

Definition passes_height_test (H : Z) (X : ZVec) (Ys : list ZVec) : Prop :=
  forall f : ZVec,
    length f = length X ->
    zvec_linf f <= H ->
    Forall (fun Y => zdot f Y = 0) Ys ->
    zdot f X = 0.

Lemma passes_height_test_mono_height : forall H1 H2 X Ys,
  H1 <= H2 ->
  passes_height_test H2 X Ys ->
  passes_height_test H1 X Ys.
Proof.
  intros H1 H2 X Ys Hle Htest f Hlen Hinf Hall.
  apply Htest; [exact Hlen | lia | exact Hall].
Qed.

Lemma zdot_repeat_0 : forall f d, zdot f (repeat 0 d) = 0.
Proof.
  induction f as [| fi fr IH]; intros [| d']; cbn [repeat zdot]; try ring.
  rewrite IH; ring.
Qed.

Lemma zdot_repeat_0_l : forall d v, zdot (repeat 0 d) v = 0.
Proof.
  induction d as [| d' IH]; intros [| vi vr]; cbn [repeat zdot]; try ring.
  rewrite IH; ring.
Qed.

Lemma zvec_add_repeat_0_l : forall v, zvec_add (repeat 0 (length v)) v = v.
Proof.
  induction v as [| vi vr IH]; cbn [length repeat zvec_add]; [reflexivity |].
  rewrite IH; f_equal; ring.
Qed.

Lemma zvec_add_repeat_0_r : forall v, zvec_add v (repeat 0 (length v)) = v.
Proof.
  induction v as [| vi vr IH]; cbn [length repeat zvec_add]; [reflexivity |].
  rewrite IH; f_equal; ring.
Qed.

Lemma zvec_lincomb_length : forall cs Ys d,
  Forall (fun Y => length Y = d) Ys ->
  length (zvec_lincomb cs Ys d) = d.
Proof.
  induction cs as [| c cr IH]; intros [| Y Yr] d Hall; cbn [zvec_lincomb];
    try apply repeat_length.
  inversion Hall as [| ? ? HY Hr]; subst.
  rewrite zvec_add_length by (rewrite zvec_scale_length, (IH Yr (length Y) Hr); reflexivity).
  rewrite zvec_scale_length; reflexivity.
Qed.

Lemma zdot_lincomb_zero : forall f cs Ys d,
  Forall (fun Y => length Y = d) Ys ->
  Forall (fun Y => zdot f Y = 0) Ys ->
  zdot f (zvec_lincomb cs Ys d) = 0.
Proof.
  intros f; induction cs as [| c cr IH]; intros [| Y Yr] d Hlen Hz; cbn [zvec_lincomb];
    try apply zdot_repeat_0.
  inversion Hlen as [| ? ? HY Hr]; subst.
  inversion Hz as [| ? ? HYz Hrz]; subst.
  rewrite zdot_add_r by (rewrite zvec_scale_length, (zvec_lincomb_length cr Yr (length Y) Hr); reflexivity).
  rewrite zdot_scale_r, HYz, (IH Yr (length Y) Hr Hrz); ring.
Qed.

(** Any integer linear combination of [Ys] passes eq. (10) at EVERY height [H]. *)
Theorem passes_height_test_span : forall H cs Ys d,
  Forall (fun Y => length Y = d) Ys ->
  passes_height_test H (zvec_lincomb cs Ys d) Ys.
Proof.
  intros H cs Ys d Hlen f _ _ Hall.
  exact (zdot_lincomb_zero f cs Ys d Hlen Hall).
Qed.

(** Explicit coordinate form [e_i^*] with entry [1] at [i] and [0] elsewhere. *)
Fixpoint zcoord_form (len i : nat) (c : Z) : ZVec :=
  match len, i with
  | O, _ => []
  | S len', O => c :: repeat 0 len'
  | S len', S i' => 0 :: zcoord_form len' i' c
  end.

Lemma zcoord_form_length : forall len i c,
  length (zcoord_form len i c) = len.
Proof.
  induction len as [| len' IH]; intros [| i'] c; cbn [zcoord_form length];
    [reflexivity | reflexivity | f_equal; apply repeat_length | f_equal; apply IH].
Qed.

Lemma zcoord_form_linf : forall len i c,
  zvec_linf (zcoord_form len i c) <= Z.abs c.
Proof.
  induction len as [| len' IH]; intros [| i'] c; cbn [zcoord_form zvec_linf].
  - apply Z.abs_nonneg.
  - apply Z.abs_nonneg.
  - assert (Hr : forall k, zvec_linf (repeat 0 k) = 0)
      by (induction k as [| k' IHk]; cbn [repeat zvec_linf]; [reflexivity | rewrite IHk; reflexivity]).
    rewrite Hr; apply Z.max_lub; [lia | apply Z.abs_nonneg].
  - rewrite Z.abs_0; apply Z.max_lub; [apply Z.abs_nonneg | exact (IH i' c)].
Qed.

Lemma zdot_coord_form : forall v i c,
  zdot (zcoord_form (length v) i c) v = c * nth i v 0.
Proof.
  induction v as [| vi vr IH]; intros [| i'] c; cbn [length zcoord_form zdot nth].
  - ring.
  - ring.
  - rewrite zdot_repeat_0_l; ring.
  - rewrite IH; ring.
Qed.

Lemma zvec_linf_add_coord_disjoint : forall len i j a b,
  i <> j ->
  zvec_linf (zvec_add (zcoord_form len i a) (zcoord_form len j b)) <= Z.max (Z.abs a) (Z.abs b).
Proof.
  induction len as [| len' IH]; intros [| i'] [| j'] a b Hne; cbn [zcoord_form zvec_add zvec_linf];
    try congruence; try (pose proof (Z.abs_nonneg a); pose proof (Z.abs_nonneg b); lia).
  - assert (Hadd : zvec_add (repeat 0 len') (zcoord_form len' j' b) = zcoord_form len' j' b).
    { pose proof (zvec_add_repeat_0_l (zcoord_form len' j' b)) as H.
      rewrite zcoord_form_length in H; exact H. }
    rewrite Hadd.
    pose proof (zcoord_form_linf len' j' b); rewrite Z.add_0_r; lia.
  - assert (Hadd : zvec_add (zcoord_form len' i' a) (repeat 0 len') = zcoord_form len' i' a).
    { pose proof (zvec_add_repeat_0_r (zcoord_form len' i' a)) as H.
      rewrite zcoord_form_length in H; exact H. }
    rewrite Hadd.
    pose proof (zcoord_form_linf len' i' a); rewrite Z.add_0_l; lia.
  - rewrite Z.add_0_r, Z.abs_0.
    pose proof (IH i' j' a b ltac:(congruence)).
    pose proof (Z.abs_nonneg a); pose proof (Z.abs_nonneg b); lia.
Qed.

(** A nonzero target [X] cannot pass eq. (10) against an empty list (or zero columns) at [H >= 1]. *)
Theorem passes_height_test_zero_det : forall H X Ys,
  1 <= H ->
  (exists i : nat, (i < length X)%nat /\ nth i X 0 <> 0) ->
  Forall (fun Y => forall f, zdot f Y = 0) Ys ->
  ~ passes_height_test H X Ys.
Proof.
  intros H X Ys HH [i [_ Hnz]] Hall Htest.
  set (f := zcoord_form (length X) i 1).
  assert (Hf0 : zdot f X = 0).
  { apply Htest.
    - apply zcoord_form_length.
    - eapply Z.le_trans; [apply zcoord_form_linf | lia].
    - eapply Forall_impl; [| exact Hall]; intros Y HY; exact (HY f). }
  unfold f in Hf0; rewrite zdot_coord_form in Hf0; lia.
Qed.

(** Lemma 11 (p. 17) sole-column proportionality:
    if a single column [Y] passes eq. (10) at height [H >= zvec_linf Y], then
    [Y_j * X_i = Y_i * X_j] for all coordinates [i, j] via [Y_j e_i^* - Y_i e_j^*]. *)
Theorem passes_height_test_sole_col_proportional :
  forall (H : Z) (X Y : ZVec) (i j : nat),
    length Y = length X ->
    zvec_linf Y <= H ->
    i <> j ->
    passes_height_test H X [Y] ->
    nth j Y 0 * nth i X 0 = nth i Y 0 * nth j X 0.
Proof.
  intros H X Y i j Hlen Hinf Hne Htest.
  set (ci := nth j Y 0).
  set (cj := - nth i Y 0).
  set (f := zvec_add (zcoord_form (length X) i ci)
                     (zcoord_form (length X) j cj)).
  assert (Hf_len : length f = length X).
  { unfold f; rewrite zvec_add_length by (rewrite !zcoord_form_length; reflexivity); apply zcoord_form_length. }
  assert (Hlinf_le_nth : forall v k, Z.abs (nth k v 0) <= zvec_linf v).
  { induction v as [| v0 vr IH]; intros [| k']; cbn [nth zvec_linf]; try (rewrite Z.abs_0; lia).
    - lia.
    - pose proof (IH k'); lia. }
  assert (Hf_inf : zvec_linf f <= H).
  { unfold f; eapply Z.le_trans; [apply zvec_linf_add_coord_disjoint; exact Hne |].
    apply Z.max_lub.
    - unfold ci; eapply Z.le_trans; [apply Hlinf_le_nth | exact Hinf].
    - unfold cj; rewrite Z.abs_opp; eapply Z.le_trans; [apply Hlinf_le_nth | exact Hinf]. }
  assert (Hdot_f : forall w, length w = length X ->
    zdot f w = ci * nth i w 0 + cj * nth j w 0).
  { intros w Hw.
    unfold f.
    assert (Hdl : forall u1 u2 w0, length u1 = length u2 ->
      zdot (zvec_add u1 u2) w0 = zdot u1 w0 + zdot u2 w0).
    { induction u1 as [| a ar IH]; intros [| b br] [| w1 wr] Hl; cbn in Hl;
        try discriminate; cbn [zvec_add zdot]; try ring.
      rewrite IH by lia; ring. }
    rewrite Hdl by (rewrite !zcoord_form_length; reflexivity).
    rewrite <- Hw, !zdot_coord_form; reflexivity. }
  assert (HfY : zdot f Y = 0).
  { rewrite (Hdot_f Y Hlen); unfold ci, cj; ring. }
  assert (HfX : zdot f X = 0).
  { apply Htest; [exact Hf_len | exact Hf_inf | constructor; [exact HfY | constructor]]. }
  rewrite (Hdot_f X eq_refl) in HfX; unfold ci, cj in HfX; lia.
Qed.

(** Real Lemma 11 (p. 17) exact exponential norm-killing inequality:
    when [N <= T < r * J] and [|z| <= 2^(c*T + 2*A*(N - J) - r*(c + 2*A + 1)*J)],
    the integer [z] MUST equal [0]. *)
Theorem lemma11_norm_kill_zero :
  forall (A c r T N J : nat) (z : Z),
    (1 <= A)%nat ->
    (1 <= c)%nat ->
    (1 <= r)%nat ->
    (1 <= J)%nat ->
    (J <= N)%nat ->
    (N <= T)%nat ->
    (T < r * J)%nat ->
    Z.abs z * Z.pow 2 (Z.of_nat (r * (c + 2 * A + 1) * J)) <=
      Z.pow 2 (Z.of_nat (c * T + 2 * A * (N - J))) ->
    z = 0.
Proof.
  intros A c r T N J z HA Hc Hr HJ HJN HNT HTr Hbd.
  assert (Hexp_lt : (c * T + 2 * A * (N - J) < r * (c + 2 * A + 1) * J)%nat).
  { assert (H1 : (c * T <= c * (r * J))%nat) by nia.
    assert (H2 : (2 * A * (N - J) <= 2 * A * (r * J))%nat) by nia.
    assert (H3 : (r * (c + 2 * A + 1) * J = c * (r * J) + 2 * A * (r * J) + r * J)%nat) by ring.
    lia. }
  assert (Hpow_lt : Z.pow 2 (Z.of_nat (c * T + 2 * A * (N - J))) <
                    Z.pow 2 (Z.of_nat (r * (c + 2 * A + 1) * J)))
    by (apply Z.pow_lt_mono_r; lia).
  assert (Habs0 : Z.abs z = 0).
  { pose proof (Z.abs_nonneg z).
    assert (Hp_pos : 0 < Z.pow 2 (Z.of_nat (r * (c + 2 * A + 1) * J)))
      by (apply Z.pow_pos_nonneg; lia).
    nia. }
  lia.
Qed.
