(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13e_DTupleKuttakaLineCore.v — Arbitrary-Dimension d-Tuple Signed Kuttaka,
    GL_d(Z) Companion Operators, Degree-d Euler Polynomials, and d=2/3 Bridges.

    Core integer / list-algebra foundation for [N13e_DTupleKuttakaLine]:
      1. Section 1 — Arbitrary-dimension [dtuple] ([d = 2 + length mid >= 2]),
         exact list GCD ([list_gcd]), and inner product [dot_z].
      2. Section 2 — Signed d-tuple Aryabhata Kuttaka reduction ([dkuttaka_iter]):
         [dkuttaka_dim_inv], [dkuttaka_halving], and [dkuttaka_gcd_inv].
      3. Section 3 — Unimodular [GL_d(Z)] companion operators ([dkuttaka_op]),
         chains ([dchain_fwd], [dchain_inv]), determinant sign unit law, exact
         two-sided inverse, extended Bezout/unimodular invariant
         ([dkuttaka_bezout_unimodular_inv]), and degree-d Euler polynomial
         ([dkuttaka_euler_poly]) with [N13]/[N13d] specializations.
      4. Section 4 — Exact [dkuttaka_iter] specializations to [N13] ([d = 2])
         and [N13d] ([d = 3]).

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith List Lia.
From SBP Require Import N01_SignMirrorLine N13_SignedCFLine N13d_CubicKuttakaLine.
Import ListNotations.

Open Scope Z_scope.

(* ============================================================================
 * Section 1: Arbitrary-Dimension dtuple, List GCD, and Inner Product
 * ============================================================================ *)

Record dtuple : Type := mk_dt {
  dt_a : Z;
  dt_mid : list Z;
  dt_c : Z
}.

Definition dt_dim (t : dtuple) : nat := (2 + length (dt_mid t))%nat.

Definition dt_to_list (t : dtuple) : list Z :=
  dt_a t :: dt_mid t ++ [dt_c t].

Fixpoint list_gcd (xs : list Z) : Z :=
  match xs with
  | [] => 0
  | x :: rest => Z.gcd x (list_gcd rest)
  end.

Lemma list_gcd_nonneg : forall xs : list Z, 0 <= list_gcd xs.
Proof.
  induction xs as [| x rest IH]; simpl.
  - lia.
  - apply Z.gcd_nonneg.
Qed.

Lemma list_gcd_divides_In : forall (xs : list Z) (x : Z),
  In x xs -> Z.divide (list_gcd xs) x.
Proof.
  induction xs as [| y rest IH]; intros x HIn; simpl in *.
  - contradiction.
  - destruct HIn as [-> | HIn'].
    + apply Z.gcd_divide_l.
    + eapply Z.divide_trans; [apply Z.gcd_divide_r | exact (IH x HIn')].
Qed.

Lemma list_gcd_greatest : forall (xs : list Z) (g : Z),
  (forall x : Z, In x xs -> Z.divide g x) ->
  Z.divide g (list_gcd xs).
Proof.
  induction xs as [| y rest IH]; intros g Hg; simpl in *.
  - apply Z.divide_0_r.
  - apply Z.gcd_greatest.
    + apply Hg; left; reflexivity.
    + apply IH; intros x HIn; apply Hg; right; exact HIn.
Qed.

Lemma list_gcd_app : forall xs ys : list Z,
  list_gcd (xs ++ ys) = Z.gcd (list_gcd xs) (list_gcd ys).
Proof.
  induction xs as [| x rest IH]; intro ys; simpl.
  - rewrite Z.abs_eq; [reflexivity | apply list_gcd_nonneg].
  - rewrite IH, Z.gcd_assoc; reflexivity.
Qed.

Lemma list_gcd_snoc : forall (xs : list Z) (z : Z),
  list_gcd (xs ++ [z]) = Z.gcd (list_gcd xs) z.
Proof.
  intros xs z; rewrite list_gcd_app; simpl; rewrite Z.gcd_0_r, Z.gcd_abs_r; reflexivity.
Qed.

Fixpoint dot_z (qs xs : list Z) : Z :=
  match qs, xs with
  | q :: qs', x :: xs' => q * x + dot_z qs' xs'
  | _, _ => 0
  end.

Lemma dot_z_divides : forall (g : Z) (qs xs : list Z),
  (forall x : Z, In x xs -> Z.divide g x) ->
  Z.divide g (dot_z qs xs).
Proof.
  intros g qs; induction qs as [| q qs' IH]; intros [| x xs'] Hdiv; simpl.
  - apply Z.divide_0_r.
  - apply Z.divide_0_r.
  - apply Z.divide_0_r.
  - apply Z.divide_add_r.
    + apply Z.divide_mul_r; apply Hdiv; left; reflexivity.
    + apply IH; intros y Hy; apply Hdiv; right; exact Hy.
Qed.

(* ============================================================================
 * Section 2: Signed d-Tuple Aryabhata Kuttaka Reduction
 * ============================================================================ *)

Fixpoint dkuttaka_reduce_mid (rem : Z) (mid : list Z) : list Z * Z :=
  match mid with
  | [] => ([], rem)
  | m :: ms =>
      let q := if Z.eqb m 0 then 0 else sdiv_z rem m in
      let '(qs, r) := dkuttaka_reduce_mid (rem - q * m) ms in
      (q :: qs, r)
  end.

Lemma dkuttaka_reduce_mid_spec : forall (rem : Z) (mid : list Z),
  snd (dkuttaka_reduce_mid rem mid) =
    rem - dot_z (fst (dkuttaka_reduce_mid rem mid)) mid /\
  length (fst (dkuttaka_reduce_mid rem mid)) = length mid.
Proof.
  intros rem mid; revert rem.
  induction mid as [| m ms IH]; intro rem; simpl.
  - split; [ring | reflexivity].
  - set (q := if m =? 0 then 0 else sdiv_z rem m).
    pose proof (IH (rem - q * m)) as [Hrem Hlen].
    destruct (dkuttaka_reduce_mid (rem - q * m) ms) as [qs r]; simpl in *.
    split; [lia | f_equal; exact Hlen].
Qed.

Definition dt_shift (t : dtuple) (r_new : Z) : dtuple :=
  match dt_mid t with
  | [] => mk_dt (dt_c t) [] r_new
  | m :: ms => mk_dt m (ms ++ [dt_c t]) r_new
  end.

Lemma dt_shift_dim : forall (t : dtuple) (r : Z),
  dt_dim (dt_shift t r) = dt_dim t.
Proof.
  intros [a mid c] r; unfold dt_dim, dt_shift; simpl.
  destruct mid as [| m ms]; simpl.
  - reflexivity.
  - rewrite length_app; simpl; lia.
Qed.

Lemma dt_to_list_shift : forall (t : dtuple) (r : Z),
  dt_to_list (dt_shift t r) = dt_mid t ++ [dt_c t; r].
Proof.
  intros [a mid c] r; unfold dt_to_list, dt_shift; simpl.
  destruct mid as [| m ms]; simpl.
  - reflexivity.
  - rewrite <- app_assoc; reflexivity.
Qed.

Definition dkuttaka_step (t : dtuple) : dtuple :=
  if Z.eqb (dt_c t) 0 then t
  else
    let '(_, r_mid) := dkuttaka_reduce_mid (dt_a t) (dt_mid t) in
    dt_shift t (srem_z r_mid (dt_c t)).

Fixpoint dkuttaka_iter (k : nat) (t : dtuple) : dtuple :=
  match k with
  | O => t
  | S k' => dkuttaka_step (dkuttaka_iter k' t)
  end.

Theorem dkuttaka_dim_inv : forall (k : nat) (t : dtuple),
  dt_dim (dkuttaka_iter k t) = dt_dim t.
Proof.
  induction k as [| k' IH]; intro t; cbn [dkuttaka_iter].
  - reflexivity.
  - unfold dkuttaka_step.
    destruct (Z.eqb (dt_c (dkuttaka_iter k' t)) 0); [exact (IH t) |].
    destruct (dkuttaka_reduce_mid (dt_a (dkuttaka_iter k' t)) (dt_mid (dkuttaka_iter k' t))).
    rewrite dt_shift_dim; exact (IH t).
Qed.

Lemma dt_shift_c : forall (t : dtuple) (r : Z),
  dt_c (dt_shift t r) = r.
Proof.
  intros [a [| m ms] c] r; reflexivity.
Qed.

(** Strict exponential halving of the trailing coordinate at every step [k]. *)
Theorem dkuttaka_halving : forall (k : nat) (t : dtuple),
  2 ^ Z.of_nat k * Z.abs (dt_c (dkuttaka_iter k t)) <= Z.abs (dt_c t).
Proof.
  induction k as [| k' IH]; intro t.
  - cbn [dkuttaka_iter Z.of_nat]; rewrite Z.pow_0_r; lia.
  - cbn [dkuttaka_iter]. pose proof (IH t) as Hprev.
    set (u := dkuttaka_iter k' t) in *.
    unfold dkuttaka_step.
    replace (Z.of_nat (S k')) with (1 + Z.of_nat k') by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    destruct (Z.eqb_spec (dt_c u) 0) as [Hz | Hnz].
    + rewrite Hz, Z.abs_0, Z.mul_0_r; apply Z.abs_nonneg.
    + destruct (dkuttaka_reduce_mid (dt_a u) (dt_mid u)) as [qs r_mid].
      rewrite dt_shift_c.
      pose proof (srem_z_abs_half r_mid (dt_c u) Hnz) as Hhalf.
      pose proof (Z.pow_nonneg 2 (Z.of_nat k') ltac:(lia)) as Hpow.
      replace (2 * 2 ^ Z.of_nat k' * Z.abs (srem_z r_mid (dt_c u)))
        with (2 ^ Z.of_nat k' * (2 * Z.abs (srem_z r_mid (dt_c u)))) by ring.
      eapply Z.le_trans; [apply Z.mul_le_mono_nonneg_l; [exact Hpow | exact Hhalf] | exact Hprev].
Qed.

Lemma list_gcd_dt_step : forall (t : dtuple) (qs : list Z) (q_last : Z),
  list_gcd (dt_to_list (dt_shift t (dt_a t - dot_z qs (dt_mid t) - q_last * dt_c t))) =
  list_gcd (dt_to_list t).
Proof.
  intros t qs q_last.
  rewrite dt_to_list_shift.
  set (r_new := dt_a t - dot_z qs (dt_mid t) - q_last * dt_c t).
  set (lhs := list_gcd (dt_mid t ++ [dt_c t; r_new])).
  set (rhs := list_gcd (dt_to_list t)).
  assert (Hlr : Z.divide lhs rhs).
  { unfold rhs; apply list_gcd_greatest; intros x HIn.
    unfold dt_to_list in HIn; simpl in HIn.
    destruct HIn as [<- | HIn'].
    - assert (Hmid : forall m, In m (dt_mid t) -> Z.divide lhs m).
      { intros m Hm; unfold lhs; apply list_gcd_divides_In; apply in_or_app; left; exact Hm. }
      assert (Hc : Z.divide lhs (dt_c t)).
      { unfold lhs; apply list_gcd_divides_In; apply in_or_app; right; left; reflexivity. }
      assert (Hr : Z.divide lhs r_new).
      { unfold lhs; apply list_gcd_divides_In; apply in_or_app; right; right; left; reflexivity. }
      assert (Hdot : Z.divide lhs (dot_z qs (dt_mid t))) by (apply dot_z_divides; exact Hmid).
      destruct Hr as [xr Hxr], Hdot as [xd Hxd], Hc as [xc Hxc].
      exists (xr + xd + q_last * xc); unfold r_new in Hxr; nia.
    - apply in_app_or in HIn'; destruct HIn' as [Hm | Hc].
      + unfold lhs; apply list_gcd_divides_In; apply in_or_app; left; exact Hm.
      + simpl in Hc; destruct Hc as [<- | []].
        unfold lhs; apply list_gcd_divides_In; apply in_or_app; right; left; reflexivity. }
  assert (Hrl : Z.divide rhs lhs).
  { unfold lhs; apply list_gcd_greatest; intros x HIn.
    apply in_app_or in HIn; destruct HIn as [Hm | Htail].
    - unfold rhs; apply list_gcd_divides_In; unfold dt_to_list; right; apply in_or_app; left; exact Hm.
    - simpl in Htail; destruct Htail as [<- | [<- | []]].
      + unfold rhs; apply list_gcd_divides_In; unfold dt_to_list; right; apply in_or_app; right; left; reflexivity.
      + unfold r_new.
        assert (Ha : Z.divide rhs (dt_a t)) by (unfold rhs; apply list_gcd_divides_In; left; reflexivity).
        assert (Hmid : forall m, In m (dt_mid t) -> Z.divide rhs m).
        { intros m Hm; unfold rhs; apply list_gcd_divides_In; right; apply in_or_app; left; exact Hm. }
        assert (Hc : Z.divide rhs (dt_c t)).
        { unfold rhs; apply list_gcd_divides_In; right; apply in_or_app; right; left; reflexivity. }
        apply Z.divide_sub_r.
        * apply Z.divide_sub_r; [exact Ha | apply dot_z_divides; exact Hmid].
        * apply Z.divide_mul_r; exact Hc. }
  apply Z.divide_antisym_nonneg;
    [unfold lhs; apply list_gcd_nonneg | unfold rhs; apply list_gcd_nonneg | exact Hlr | exact Hrl].
Qed.

(** Exact d-tuple GCD invariance at every step [k]. *)
Theorem dkuttaka_gcd_inv : forall (k : nat) (t : dtuple),
  list_gcd (dt_to_list (dkuttaka_iter k t)) = list_gcd (dt_to_list t).
Proof.
  induction k as [| k' IH]; intro t; cbn [dkuttaka_iter].
  - reflexivity.
  - pose proof (IH t) as Hprev.
    set (u := dkuttaka_iter k' t) in *.
    unfold dkuttaka_step.
    destruct (Z.eqb_spec (dt_c u) 0) as [_ | Hnz]; [exact Hprev |].
    pose proof (dkuttaka_reduce_mid_spec (dt_a u) (dt_mid u)) as [Hspec _].
    destruct (dkuttaka_reduce_mid (dt_a u) (dt_mid u)) as [qs r_mid]; simpl in Hspec.
    rewrite Hspec; unfold srem_z.
    rewrite list_gcd_dt_step; exact Hprev.
Qed.

(* ============================================================================
 * Section 3: Unimodular GL_d(Z) Companion Operators & Degree-d Euler Poly
 * ============================================================================ *)

Record dkuttaka_op : Type := mk_dkop {
  op_qmid : list Z;
  op_qlast : Z;
  op_s : Z
}.

Definition dkuttaka_op_fwd (op : dkuttaka_op) (t : dtuple) : dtuple :=
  dt_shift t (op_s op * dt_a t - dot_z (op_qmid op) (dt_mid t) - op_qlast op * dt_c t).

Lemma removelast_snoc : forall (xs : list Z) (c : Z),
  removelast (xs ++ [c]) = xs.
Proof.
  induction xs as [| x xs' IH]; intro c; simpl.
  - reflexivity.
  - destruct xs' as [| y ys]; simpl in *.
    + reflexivity.
    + rewrite IH; reflexivity.
Qed.

Lemma last_snoc : forall (xs : list Z) (c d : Z),
  last (xs ++ [c]) d = c.
Proof.
  induction xs as [| x xs' IH]; intros c d; simpl.
  - reflexivity.
  - destruct xs' as [| y ys]; simpl in *; [reflexivity | apply IH].
Qed.

Lemma app_removelast_last_self : forall (xs : list Z) (d : Z),
  xs <> [] ->
  removelast xs ++ [last xs d] = xs.
Proof.
  induction xs as [| x xs' IH]; intros d Hne; [contradiction |].
  destruct xs' as [| y ys]; simpl in *.
  - reflexivity.
  - f_equal; apply IH; discriminate.
Qed.

Definition dt_unshift (t : dtuple) (a_prev : Z) : dtuple :=
  match dt_mid t with
  | [] => mk_dt a_prev [] (dt_a t)
  | _ :: _ => mk_dt a_prev (dt_a t :: removelast (dt_mid t)) (last (dt_mid t) 0)
  end.

Lemma dt_unshift_shift : forall (t : dtuple) (r a : Z),
  dt_unshift (dt_shift t r) a = mk_dt a (dt_mid t) (dt_c t).
Proof.
  intros [a0 mid c0] r a; unfold dt_unshift, dt_shift; simpl.
  destruct mid as [| m ms]; simpl.
  - reflexivity.
  - rewrite removelast_snoc, last_snoc.
    destruct (ms ++ [c0]) eqn:E; [destruct ms; discriminate | reflexivity].
Qed.

Lemma dt_unshift_shift_self : forall (t : dtuple) (r : Z),
  dt_unshift (dt_shift t r) (dt_a t) = t.
Proof.
  intros [a0 mid c0] r; rewrite dt_unshift_shift; reflexivity.
Qed.

Lemma dt_shift_unshift : forall (t : dtuple) (a : Z),
  dt_shift (dt_unshift t a) (dt_c t) = t.
Proof.
  intros [x mid r] a; unfold dt_shift, dt_unshift; cbn [dt_a dt_mid dt_c].
  destruct mid as [| m ms]; cbn [dt_a dt_mid dt_c].
  - reflexivity.
  - f_equal; apply app_removelast_last_self; discriminate.
Qed.

Definition dkuttaka_op_inv (op : dkuttaka_op) (t : dtuple) : dtuple :=
  let u := dt_unshift t 0 in
  let a_prev := op_s op * (dt_c t + dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u) in
  dt_unshift t a_prev.

Theorem dkuttaka_op_inv_left : forall (op : dkuttaka_op) (t : dtuple),
  op_s op * op_s op = 1 ->
  dkuttaka_op_inv op (dkuttaka_op_fwd op t) = t.
Proof.
  intros op t Hs.
  unfold dkuttaka_op_inv, dkuttaka_op_fwd.
  set (r_fwd := op_s op * dt_a t - dot_z (op_qmid op) (dt_mid t) - op_qlast op * dt_c t).
  rewrite !dt_unshift_shift, dt_shift_c; cbn [dt_mid dt_c].
  replace (op_s op * (r_fwd + dot_z (op_qmid op) (dt_mid t) + op_qlast op * dt_c t))
    with (op_s op * op_s op * dt_a t) by (unfold r_fwd; ring).
  rewrite Hs, Z.mul_1_l.
  destruct t; reflexivity.
Qed.

Theorem dkuttaka_op_inv_right : forall (op : dkuttaka_op) (t : dtuple),
  op_s op * op_s op = 1 ->
  dkuttaka_op_fwd op (dkuttaka_op_inv op t) = t.
Proof.
  intros op t Hs.
  unfold dkuttaka_op_fwd, dkuttaka_op_inv.
  set (u := dt_unshift t 0).
  assert (Hmid : dt_mid (dt_unshift t (op_s op * (dt_c t + dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u))) = dt_mid u).
  { unfold u, dt_unshift; destruct (dt_mid t); reflexivity. }
  assert (Hc : dt_c (dt_unshift t (op_s op * (dt_c t + dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u))) = dt_c u).
  { unfold u, dt_unshift; destruct (dt_mid t); reflexivity. }
  assert (Ha : dt_a (dt_unshift t (op_s op * (dt_c t + dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u))) =
               op_s op * (dt_c t + dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u)).
  { unfold dt_unshift; destruct (dt_mid t); reflexivity. }
  rewrite Hmid, Hc, Ha.
  replace (op_s op * (op_s op * (dt_c t + dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u)) -
           dot_z (op_qmid op) (dt_mid u) - op_qlast op * dt_c u)
    with ((op_s op * op_s op) * dt_c t +
          (op_s op * op_s op - 1) * (dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u)) by ring.
  rewrite Hs; replace ((1 - 1) * (dot_z (op_qmid op) (dt_mid u) + op_qlast op * dt_c u)) with 0 by ring.
  rewrite Z.mul_1_l, Z.add_0_r.
  apply dt_shift_unshift.
Qed.

Fixpoint dchain_fwd (ch : list dkuttaka_op) (t : dtuple) : dtuple :=
  match ch with
  | [] => t
  | op :: rest => dkuttaka_op_fwd op (dchain_fwd rest t)
  end.

Fixpoint dchain_inv (ch : list dkuttaka_op) (t : dtuple) : dtuple :=
  match ch with
  | [] => t
  | op :: rest => dchain_inv rest (dkuttaka_op_inv op t)
  end.

Definition dchain_valid (ch : list dkuttaka_op) : Prop :=
  Forall (fun op => op_s op * op_s op = 1) ch.

Theorem dchain_inv_left : forall (ch : list dkuttaka_op) (t : dtuple),
  dchain_valid ch ->
  dchain_inv ch (dchain_fwd ch t) = t.
Proof.
  induction ch as [| op rest IH]; intros t Hval; simpl.
  - reflexivity.
  - inversion Hval as [| op' rest' Hop Hrest]; subst.
    rewrite dkuttaka_op_inv_left by exact Hop.
    exact (IH t Hrest).
Qed.

Theorem dchain_inv_right : forall (ch : list dkuttaka_op) (t : dtuple),
  dchain_valid ch ->
  dchain_fwd ch (dchain_inv ch t) = t.
Proof.
  induction ch as [| op rest IH]; intros t Hval; simpl.
  - reflexivity.
  - inversion Hval as [| op' rest' Hop Hrest]; subst.
    rewrite IH by exact Hrest.
    exact (dkuttaka_op_inv_right op t Hop).
Qed.

(** Determinant of companion operator [s * e_1 -> last] of dimension [d >= 2]:
    shifting [d - 1] rows contributes [(-1)^(d-1)], giving [s * (-1)^(d-1)]. *)
Definition companion_det_sign (d : nat) (s : Z) : Z :=
  s * (- 1) ^ Z.of_nat (d - 1).

Fixpoint dchain_det (d : nat) (ch : list dkuttaka_op) : Z :=
  match ch with
  | [] => 1
  | op :: rest => companion_det_sign d (op_s op) * dchain_det d rest
  end.

Lemma companion_det_sign_unit : forall (d : nat) (s : Z),
  s * s = 1 ->
  companion_det_sign d s * companion_det_sign d s = 1.
Proof.
  intros d s Hs.
  unfold companion_det_sign.
  replace ((s * (-1) ^ Z.of_nat (d - 1)) * (s * (-1) ^ Z.of_nat (d - 1)))
    with ((s * s) * ((-1) ^ Z.of_nat (d - 1) * (-1) ^ Z.of_nat (d - 1))) by ring.
  rewrite Hs, Z_neg1_pow_sq; ring.
Qed.

Theorem dchain_det_unit : forall (d : nat) (ch : list dkuttaka_op),
  dchain_valid ch ->
  dchain_det d ch * dchain_det d ch = 1.
Proof.
  intros d ch; induction ch as [| op rest IH]; intro Hval; simpl.
  - ring.
  - inversion Hval as [| op' rest' Hop Hrest]; subst.
    replace (companion_det_sign d (op_s op) * dchain_det d rest *
             (companion_det_sign d (op_s op) * dchain_det d rest))
      with ((companion_det_sign d (op_s op) * companion_det_sign d (op_s op)) *
            (dchain_det d rest * dchain_det d rest)) by ring.
    rewrite (companion_det_sign_unit d (op_s op) Hop), (IH Hrest); ring.
Qed.

Record dkuttaka_ext : Type := mk_dkext {
  dke_t : dtuple;
  dke_chain : list dkuttaka_op;
  dke_steps : nat
}.

Definition dkuttaka_ext_step (st : dkuttaka_ext) : dkuttaka_ext :=
  let t := dke_t st in
  if Z.eqb (dt_c t) 0 then st
  else
    let '(qs, r_mid) := dkuttaka_reduce_mid (dt_a t) (dt_mid t) in
    let q_last := sdiv_z r_mid (dt_c t) in
    let op := mk_dkop qs q_last 1 in
    mk_dkext (dt_shift t (srem_z r_mid (dt_c t)))
             (op :: dke_chain st)
             (S (dke_steps st)).

Fixpoint dkuttaka_ext_iter (k : nat) (t : dtuple) : dkuttaka_ext :=
  match k with
  | O => mk_dkext t [] O
  | S k' => dkuttaka_ext_step (dkuttaka_ext_iter k' t)
  end.

Lemma dkuttaka_ext_iter_valid : forall (k : nat) (t : dtuple),
  dchain_valid (dke_chain (dkuttaka_ext_iter k t)).
Proof.
  induction k as [| k' IH]; intro t; cbn [dkuttaka_ext_iter].
  - constructor.
  - unfold dkuttaka_ext_step.
    destruct (Z.eqb (dt_c (dke_t (dkuttaka_ext_iter k' t))) 0); [exact (IH t) |].
    destruct (dkuttaka_reduce_mid (dt_a (dke_t (dkuttaka_ext_iter k' t)))
                                  (dt_mid (dke_t (dkuttaka_ext_iter k' t)))).
    cbn [dke_chain]; constructor; [cbn [op_s]; ring | exact (IH t)].
Qed.

(** Exact extended Bezout & unimodular GL_d(Z) invariant for arbitrary dimension [d]. *)
Theorem dkuttaka_bezout_unimodular_inv : forall (k : nat) (t : dtuple),
  let st := dkuttaka_ext_iter k t in
  dke_t st = dchain_fwd (dke_chain st) t /\
  dchain_inv (dke_chain st) (dke_t st) = t /\
  dchain_det (dt_dim t) (dke_chain st) * dchain_det (dt_dim t) (dke_chain st) = 1.
Proof.
  intros k t; induction k as [| k' IH].
  - simpl; repeat split; reflexivity.
  - cbn [dkuttaka_ext_iter].
    destruct IH as [Hfwd [Hinv Hdet]].
    assert (Hval : dchain_valid (dke_chain (dkuttaka_ext_iter k' t)))
      by apply dkuttaka_ext_iter_valid.
    set (st' := dkuttaka_ext_iter k' t) in *.
    unfold dkuttaka_ext_step.
    destruct (Z.eqb_spec (dt_c (dke_t st')) 0) as [_ | Hnz].
    + exact (conj Hfwd (conj Hinv Hdet)).
    + pose proof (dkuttaka_reduce_mid_spec (dt_a (dke_t st')) (dt_mid (dke_t st'))) as [Hspec _].
      destruct (dkuttaka_reduce_mid (dt_a (dke_t st')) (dt_mid (dke_t st'))) as [qs r_mid];
        simpl in Hspec.
      assert (Hstep_fwd :
        dt_shift (dke_t st') (srem_z r_mid (dt_c (dke_t st'))) =
        dkuttaka_op_fwd (mk_dkop qs (sdiv_z r_mid (dt_c (dke_t st'))) 1) (dke_t st')).
      { unfold dkuttaka_op_fwd; cbn [op_qmid op_qlast op_s].
        unfold srem_z; rewrite Hspec; f_equal; ring. }
      assert (Hval' : dchain_valid (mk_dkop qs (sdiv_z r_mid (dt_c (dke_t st'))) 1 :: dke_chain st')).
      { constructor; [cbn [op_s]; ring | exact Hval]. }
      split.
      * cbn [dke_t dke_chain dchain_fwd]; rewrite Hstep_fwd, <- Hfwd; reflexivity.
      * split.
        -- cbn [dke_t dke_chain dchain_inv]; rewrite Hstep_fwd, dkuttaka_op_inv_left by (cbn [op_s]; ring); exact Hinv.
        -- cbn [dke_chain]; exact (dchain_det_unit (dt_dim t) _ Hval').
Qed.

(** Generalized degree-d Euler polynomial [det(I - z M)] for companion steps. *)
Fixpoint poly_pow_sum (rs : list Z) (zp z : Z) : Z :=
  match rs with
  | [] => 0
  | r :: rest => r * zp + poly_pow_sum rest (zp * z) z
  end.

Definition dkuttaka_euler_poly (qmid : list Z) (qlast s z : Z) : Z :=
  1 + qlast * z + poly_pow_sum (rev qmid) (z * z) z - s * z ^ Z.of_nat (2 + length qmid).

Theorem dkuttaka_euler_d2_eq_N13 : forall (q z : Z),
  dkuttaka_euler_poly [] q 1 z = mat2_euler_poly (kuttaka_mat q) z.
Proof.
  intros q z; unfold dkuttaka_euler_poly; cbn [rev length poly_pow_sum].
  rewrite kuttaka_mat_euler_poly.
  change (Z.of_nat (2 + 0)) with 2; rewrite Z.pow_2_r; ring.
Qed.

Theorem dkuttaka_euler_d3_eq_N13d : forall (q1 q2 z : Z),
  dkuttaka_euler_poly [q2] q1 1 z = mat3_euler_poly (cubic_kuttaka_mat q1 q2) z.
Proof.
  intros q1 q2 z; unfold dkuttaka_euler_poly.
  assert (Hz3 : z ^ Z.of_nat (2 + length [q2]) = z * z * z).
  { replace (Z.of_nat (2 + length [q2])) with (1 + 2) by (cbn; lia).
    rewrite Z.pow_add_r, Z.pow_1_r, Z.pow_2_r by lia; ring. }
  rewrite Hz3; cbn [rev app poly_pow_sum].
  rewrite cubic_kuttaka_mat_euler_poly; ring.
Qed.

Theorem dkuttaka_euler_plastic_eq_N13d : forall (z : Z),
  dkuttaka_euler_poly [-1] 0 1 z = mat3_euler_poly plastic_mat z.
Proof.
  intro z; unfold plastic_mat; apply dkuttaka_euler_d3_eq_N13d.
Qed.

(* ============================================================================
 * Section 4: Exact Specializations to N13 (d = 2) and N13d (d = 3)
 * ============================================================================ *)

Theorem dkuttaka_d2_matches_N13 : forall (k : nat) (a b : Z),
  let t := dkuttaka_iter k (mk_dt a [] b) in
  (dt_a t, dt_c t) = kuttaka_iter k a b /\ dt_mid t = [].
Proof.
  induction k as [| k' IH]; intros a b; cbn [dkuttaka_iter kuttaka_iter].
  - split; reflexivity.
  - destruct (IH a b) as [Hp Hmid].
    destruct (dkuttaka_iter k' (mk_dt a [] b)) as [u mid v]; cbn [dt_a dt_mid dt_c] in *.
    subst mid; rewrite <- Hp.
    unfold dkuttaka_step, kuttaka_step; cbn [dt_a dt_mid dt_c dkuttaka_reduce_mid dt_shift].
    destruct (Z.eqb_spec v 0) as [-> | _]; split; reflexivity.
Qed.

Theorem dkuttaka_d3_matches_N13d : forall (k : nat) (a b c : Z),
  let t := dkuttaka_iter k (mk_dt a [b] c) in
  (dt_a t, hd 0 (dt_mid t), dt_c t) = cubic_kuttaka_iter k a b c /\
  length (dt_mid t) = 1%nat.
Proof.
  induction k as [| k' IH]; intros a b c; cbn [dkuttaka_iter cubic_kuttaka_iter].
  - split; reflexivity.
  - destruct (IH a b c) as [Hp Hlen].
    destruct (dkuttaka_iter k' (mk_dt a [b] c)) as [u mid v]; cbn [dt_a dt_mid dt_c hd length] in *.
    destruct mid as [| m []]; simpl in Hlen; try discriminate; cbn [hd] in Hp.
    rewrite <- Hp.
    unfold dkuttaka_step, cubic_kuttaka_step, cubic_kuttaka_q2;
      cbn [dt_a dt_mid dt_c dkuttaka_reduce_mid dt_shift app hd length].
    destruct (Z.eqb_spec v 0) as [-> | _]; [split; reflexivity |].
    destruct (Z.eqb_spec m 0) as [-> | _]; split; try reflexivity;
      repeat f_equal; ring.
Qed.
