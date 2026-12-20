(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13e_DTupleKuttakaLine.v — Arbitrary-Dimension d-Tuple Signed Kuttaka
    (GL_d(Z) Companion Operators, Exact Integer Inverses, Degree-d Euler
    Polynomials, and Generalized Plastic Equations x^d - x - 1 = 0)
    (N13e pure d-tuple number-line axis).

    Built strictly on [Stdlib] + [N01_SignMirrorLine] + [N13_SignedCFLine] +
    [N13d_CubicKuttakaLine] (ZERO [P*] imports, ZERO [Admitted], ZERO custom
    [Axiom], ZERO [Parameter], ZERO [vm_compute]):

      1. Section 1 — Arbitrary-dimension [dtuple] ([d = 2 + length mid >= 2]),
         exact list GCD ([list_gcd]), and inner product [dot_z].
      2. Section 2 — Signed d-tuple Aryabhata Kuttaka reduction ([dkuttaka_iter]):
           - [dkuttaka_dim_inv]:       exact preservation of dimension [d]
           - [dkuttaka_halving]:       strict exponential halving [2^k * |c_k| <= |c_0|]
           - [dkuttaka_gcd_inv]:       exact d-tuple GCD invariance at every step [k]
      3. Section 3 — Unimodular [GL_d(Z)] companion operators ([dkuttaka_op]),
         chains ([dchain_fwd], [dchain_inv]), determinant sign unit law, exact
         two-sided inverse, extended Bezout/unimodular invariant
         ([dkuttaka_bezout_unimodular_inv]), and degree-d Euler polynomial
         ([dkuttaka_euler_poly]).
      4. Section 4 — Exact specializations to [N13] ([d = 2]) and [N13d] ([d = 3]),
         plus the generalized degree-d plastic equation [1 - x/(x^d - 1) = 0]
         ([x^d - x - 1 = 0]): existence, uniqueness, irrationality for all [d >= 2],
         and uniform real Vandermonde eigen-scaling ([gen_plastic_eigen_iter]).

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith Reals List Lra Lia.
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
 * Section 4: d = 2/3 Equivalences, Generalized Degree-d Plastic Equation
 *            1 - x / (x^d - 1) = 0, Irrationality, & Vandermonde Scaling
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

Open Scope R_scope.

Definition gen_plastic_g (d : nat) (x : R) : R :=
  1 - x / (pow x d - 1).

Definition gen_plastic_poly (d : nat) (x : R) : R :=
  pow x d - x - 1.

Theorem gen_plastic_g_zero_iff :
  forall (d : nat) (x : R),
    pow x d - 1 <> 0 ->
    (gen_plastic_g d x = 0 <-> gen_plastic_poly d x = 0).
Proof.
  intros d x Hne.
  unfold gen_plastic_g, gen_plastic_poly.
  replace (1 - x / (pow x d - 1)) with ((pow x d - x - 1) / (pow x d - 1))
    by (field; exact Hne).
  split; intro H.
  - apply (f_equal (fun u => u * (pow x d - 1))) in H.
    replace ((pow x d - x - 1) / (pow x d - 1) * (pow x d - 1))
      with (pow x d - x - 1) in H by (field; exact Hne).
    lra.
  - rewrite H; unfold Rdiv; ring.
Qed.

Lemma pow_ge_1_R : forall (x : R) (d : nat), 1 <= x -> 1 <= pow x d.
Proof.
  intros x d Hx; induction d as [| d' IH]; cbn [pow]; [lra | nra].
Qed.

Lemma pow_sub_gt_diff_ge_2 :
  forall (d : nat) (x y : R),
    (2 <= d)%nat ->
    1 <= x ->
    x < y ->
    y - x < pow y d - pow x d.
Proof.
  induction d as [| d' IH]; intros x y Hd Hx Hxy; [lia |].
  destruct (Nat.eq_dec d' 1) as [-> | Hne].
  - cbn [pow]; nra.
  - assert (Hd' : (2 <= d')%nat) by lia.
    pose proof (IH x y Hd' Hx Hxy) as Hprev.
    assert (Hy1 : 1 < y) by lra.
    pose proof (pow_ge_1_R x d' Hx) as Hx_pow.
    cbn [pow].
    replace (y * pow y d' - x * pow x d')
      with (y * (pow y d' - pow x d') + (y - x) * pow x d') by ring.
    nra.
Qed.

Theorem gen_plastic_poly_strict_mono_ge_1 :
  forall (d : nat) (x y : R),
    (2 <= d)%nat ->
    1 <= x ->
    x < y ->
    gen_plastic_poly d x < gen_plastic_poly d y.
Proof.
  intros d x y Hd Hx Hxy.
  unfold gen_plastic_poly.
  pose proof (pow_sub_gt_diff_ge_2 d x y Hd Hx Hxy) as Hdiff.
  lra.
Qed.

Lemma gen_plastic_poly_continuous :
  forall d : nat, continuity (gen_plastic_poly d).
Proof.
  intros d x.
  assert (Hid : continuity_pt (fun u : R => u) x).
  { intros eps Heps; exists eps; split; [exact Heps |].
    intros y [_ Hy]; exact Hy. }
  assert (Hpow : continuity_pt (fun u : R => pow u d) x).
  { induction d as [| d' IH]; cbn [pow].
    - apply continuity_pt_const; unfold constant; reflexivity.
    - apply continuity_pt_mult; [exact Hid | exact IH]. }
  unfold gen_plastic_poly.
  apply continuity_pt_minus.
  - apply continuity_pt_minus; [exact Hpow | exact Hid].
  - apply continuity_pt_const; unfold constant; reflexivity.
Qed.

Lemma pow_2_ge_d_add_2 : forall d : nat, (2 <= d)%nat -> INR d + 2 <= pow 2 d.
Proof.
  induction d as [| d' IH]; intro Hd; [lia |].
  destruct (Nat.eq_dec d' 1) as [-> | Hne].
  - cbn [pow INR]; lra.
  - pose proof (IH ltac:(lia)) as Hprev.
    replace (INR (S d')) with (INR d' + 1) by (rewrite S_INR; ring).
    cbn [pow].
    assert (Hd1 : 2 <= INR d') by (replace 2 with (INR 2) by (cbn [INR]; lra); apply le_INR; lia).
    lra.
Qed.

Theorem gen_plastic_root_exists :
  forall d : nat,
    (2 <= d)%nat ->
    exists rho : R,
      1 <= rho <= 2 /\
      1 < rho /\
      gen_plastic_poly d rho = 0 /\
      gen_plastic_g d rho = 0.
Proof.
  intros d Hd.
  assert (Hlt12 : 1 < 2) by lra.
  assert (Hf1 : gen_plastic_poly d 1 < 0).
  { unfold gen_plastic_poly; rewrite pow1; lra. }
  assert (Hf2 : 0 < gen_plastic_poly d 2).
  { unfold gen_plastic_poly; pose proof (pow_2_ge_d_add_2 d Hd) as Hp2.
    assert (Hd2 : 2 <= INR d) by (replace 2 with (INR 2) by (cbn [INR]; lra); apply le_INR; lia).
    lra. }
  destruct (IVT (gen_plastic_poly d) 1 2
                (gen_plastic_poly_continuous d) Hlt12 Hf1 Hf2)
    as [rho [[Hlo Hhi] Hroot]].
  assert (Hgt1 : 1 < rho).
  { destruct (Rle_lt_or_eq_dec 1 rho Hlo) as [Hlt | Heq]; [exact Hlt |].
    exfalso; rewrite <- Heq in Hroot; lra. }
  assert (Hden : pow rho d - 1 <> 0).
  { pose proof (pow_sub_gt_diff_ge_2 d 1 rho Hd ltac:(lra) Hgt1) as Hdiff.
    rewrite pow1 in Hdiff; lra. }
  exists rho; split; [exact (conj Hlo Hhi) | split; [exact Hgt1 | split; [exact Hroot |]]].
  exact (proj2 (gen_plastic_g_zero_iff d rho Hden) Hroot).
Qed.

Theorem gen_plastic_root_unique_ge_1 :
  forall (d : nat) (x y : R),
    (2 <= d)%nat ->
    1 <= x ->
    1 <= y ->
    gen_plastic_poly d x = 0 ->
    gen_plastic_poly d y = 0 ->
    x = y.
Proof.
  intros d x y Hd Hx Hy Hpx Hpy.
  destruct (Rtotal_order x y) as [Hlt | [Heq | Hgt]].
  - pose proof (gen_plastic_poly_strict_mono_ge_1 d x y Hd Hx Hlt); lra.
  - exact Heq.
  - pose proof (gen_plastic_poly_strict_mono_ge_1 d y x Hd Hy Hgt); lra.
Qed.

Lemma Zabs_pow_ge_add_2 : forall (d : nat) (z : Z),
  (2 <= d)%nat ->
  (2 <= Z.abs z)%Z ->
  (Z.abs z + 2 <= (Z.abs z) ^ Z.of_nat d)%Z.
Proof.
  induction d as [| d' IH]; intros z Hd Hz; [lia |].
  destruct (Nat.eq_dec d' 1) as [-> | Hne].
  - change (Z.of_nat 2) with 2%Z; rewrite Z.pow_2_r; nia.
  - pose proof (IH z ltac:(lia) Hz) as Hprev.
    replace (Z.of_nat (S d')) with (1 + Z.of_nat d')%Z by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    nia.
Qed.

Theorem gen_plastic_int_no_root :
  forall (d : nat) (z : Z),
    (2 <= d)%nat ->
    (z ^ Z.of_nat d - z - 1 <> 0)%Z.
Proof.
  intros d z Hd Heq.
  assert (Hz : (z = -1 \/ z = 0 \/ z = 1 \/ 2 <= Z.abs z)%Z) by lia.
  destruct Hz as [-> | [-> | [-> | Hge2]]].
  - assert (Habs : (Z.abs ((-1) ^ Z.of_nat d) = 1)%Z).
    { rewrite Z.abs_pow; replace (Z.abs (-1)) with 1%Z by lia; apply Z.pow_1_l; lia. }
    assert (Hpow : ((-1) ^ Z.of_nat d = 0)%Z) by lia.
    rewrite Hpow in Habs; discriminate.
  - rewrite Z.pow_0_l in Heq by lia; lia.
  - rewrite Z.pow_1_l in Heq by lia; lia.
  - pose proof (Zabs_pow_ge_add_2 d z Hd Hge2) as Hpow.
    rewrite <- Z.abs_pow in Hpow.
    assert (Hzpow : (z ^ Z.of_nat d = z + 1)%Z) by lia.
    rewrite Hzpow in Hpow; lia.
Qed.

Lemma Z_divide_pow_coprime_1 :
  forall (m : nat) (q' p' : Z),
    (1 <= m)%nat ->
    (0 < q')%Z ->
    Z.gcd q' p' = 1%Z ->
    Z.divide q' (p' ^ Z.of_nat m) ->
    q' = 1%Z.
Proof.
  intros m q' p' Hm Hq Hcop Hdiv.
  assert (Hp : Z.divide q' p').
  { induction m as [| m' IH]; [lia |].
    destruct (Nat.eq_dec m' 0) as [-> | Hne].
    - change (Z.of_nat 1) with 1%Z in Hdiv; rewrite Z.pow_1_r in Hdiv; exact Hdiv.
    - replace (Z.of_nat (S m')) with (1 + Z.of_nat m')%Z in Hdiv by lia.
      rewrite Z.pow_add_r, Z.pow_1_r in Hdiv by lia.
      apply Z.gauss in Hdiv; [exact (IH ltac:(lia) Hdiv) | exact Hcop]. }
  assert (Hg : Z.divide q' 1%Z).
  { rewrite <- Hcop; apply Z.gcd_greatest; [apply Z.divide_refl | exact Hp]. }
  apply Z.divide_1_r_nonneg; [lia | exact Hg].
Qed.

Lemma Rinv_pow_eq : forall (x : R) (n : nat), x <> 0 -> pow (/ x) n * pow x n = 1.
Proof.
  intros x n Hx; induction n as [| n' IH]; cbn [pow]; [lra |].
  replace (/ x * pow (/ x) n' * (x * pow x n'))
    with ((/ x * x) * (pow (/ x) n' * pow x n')) by ring.
  rewrite Rinv_l, IH by exact Hx; ring.
Qed.

Theorem gen_plastic_root_irrational :
  forall (d : nat) (rho : R),
    (2 <= d)%nat ->
    gen_plastic_poly d rho = 0 ->
    forall (p : Z) (q : nat),
      (1 <= q)%nat ->
      rho <> IZR p / INR q.
Proof.
  intros d rho Hd Hroot p q Hq Heq.
  rewrite Heq in Hroot; unfold gen_plastic_poly in Hroot.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hpow_pos : 0 < pow (INR q) d) by (apply pow_lt; exact Hq_pos).
  apply (f_equal (fun u => u * pow (INR q) d)) in Hroot.
  rewrite Rmult_0_l in Hroot.
  assert (Hclear : (pow (IZR p / INR q) d - IZR p / INR q - 1) * pow (INR q) d =
                   pow (IZR p) d - IZR p * pow (INR q) (d - 1) - pow (INR q) d).
  { replace ((pow (IZR p / INR q) d - IZR p / INR q - 1) * pow (INR q) d)
      with (pow (IZR p) d * (pow (/ INR q) d * pow (INR q) d)
            - IZR p * (/ INR q * pow (INR q) d) - pow (INR q) d)
      by (unfold Rdiv; rewrite Rpow_mult_distr; ring).
    rewrite (Rinv_pow_eq (INR q) d ltac:(lra)), Rmult_1_r.
    destruct d as [| d']; [lia |].
    replace (S d' - 1)%nat with d' by lia.
    cbn [pow]; field; lra. }
  rewrite Hclear in Hroot.
  rewrite INR_IZR_INZ in Hroot.
  set (qz := Z.of_nat q) in *.
  assert (Hqz : (1 <= qz)%Z) by (unfold qz; lia).
  rewrite !pow_IZR, <- mult_IZR, <- !minus_IZR in Hroot.
  change 0 with (IZR 0) in Hroot.
  apply eq_IZR in Hroot.
  set (g := Z.gcd p qz).
  assert (Hg_pos : (0 < g)%Z).
  { unfold g; pose proof (Z.gcd_nonneg p qz).
    assert (Hnz : Z.gcd p qz <> 0%Z) by (intro Hz; apply Z.gcd_eq_0_r in Hz; lia).
    lia. }
  destruct (Z.gcd_divide_l p qz) as [p' Hp'].
  destruct (Z.gcd_divide_r p qz) as [q' Hq'].
  fold g in Hp', Hq'.
  assert (Hq'_pos : (0 < q')%Z) by nia.
  assert (Hcop : Z.gcd p' q' = 1%Z).
  { assert (Hmul : (Z.gcd p' q' * g = g * 1)%Z).
    { rewrite <- Z.gcd_mul_mono_r_nonneg by lia.
      rewrite <- Hp', <- Hq'; unfold g; lia. }
    nia. }
  set (dz := Z.of_nat d).
  set (d1z := Z.of_nat (d - 1)).
  assert (Hdz : (2 <= dz)%Z) by (unfold dz; lia).
  assert (Hd1z : (1 <= d1z)%Z) by (unfold d1z; lia).
  assert (Hg_d : (0 < g ^ dz)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hz_fact : (g ^ dz * (p' ^ dz - p' * q' ^ d1z - q' ^ dz) = 0)%Z).
  { fold dz d1z in Hroot.
    rewrite Hp', Hq' in Hroot.
    assert (Heq_exp : (dz = 1 + d1z)%Z) by (unfold dz, d1z; lia).
    rewrite !Z.pow_mul_l in Hroot.
    replace (p' * g * (q' ^ d1z * g ^ d1z))%Z
      with ((p' * q' ^ d1z) * (g ^ 1 * g ^ d1z))%Z in Hroot by (rewrite Z.pow_1_r; ring).
    rewrite <- Z.pow_add_r in Hroot by lia.
    rewrite <- Heq_exp in Hroot.
    rewrite <- Hroot; ring. }
  assert (Hred : (p' ^ dz - p' * q' ^ d1z - q' ^ dz = 0)%Z) by nia.
  assert (Hdiv_p : Z.divide q' (p' ^ dz)).
  { exists (p' * q' ^ (d1z - 1) + q' ^ d1z)%Z.
    replace ((p' * q' ^ (d1z - 1) + q' ^ d1z) * q')%Z
      with (p' * (q' ^ 1 * q' ^ (d1z - 1)) + q' ^ 1 * q' ^ d1z)%Z by (rewrite Z.pow_1_r; ring).
    rewrite <- !Z.pow_add_r by lia.
    replace (1 + (d1z - 1))%Z with d1z by lia.
    replace (1 + d1z)%Z with dz by (unfold dz, d1z; lia).
    lia. }
  assert (Hq1 : q' = 1%Z).
  { apply (Z_divide_pow_coprime_1 d q' p' ltac:(lia) Hq'_pos);
      [rewrite Z.gcd_comm; exact Hcop | exact Hdiv_p]. }
  rewrite Hq1 in Hred.
  rewrite !Z.pow_1_l in Hred by lia.
  replace (p' ^ dz - p' * 1 - 1)%Z with (p' ^ dz - p' - 1)%Z in Hred by ring.
  unfold dz in Hred.
  exact (gen_plastic_int_no_root d p' Hd Hred).
Qed.

Record dtuple_R : Type := mk_dtR {
  dtr_a : R;
  dtr_mid : list R;
  dtr_c : R
}.

Fixpoint vandermonde_R (alpha : R) (start len : nat) : list R :=
  match len with
  | O => []
  | S len' => pow alpha start :: vandermonde_R alpha (S start) len'
  end.

Lemma vandermonde_R_snoc : forall (alpha : R) (start len : nat),
  vandermonde_R alpha start len ++ [pow alpha (start + len)] =
  vandermonde_R alpha start (S len).
Proof.
  intros alpha start len; revert start.
  induction len as [| len' IH]; intro start; simpl.
  - rewrite Nat.add_0_r; reflexivity.
  - f_equal.
    replace (start + S len')%nat with (S start + len')%nat by lia.
    exact (IH (S start)).
Qed.

Definition gen_plastic_R_step (v : dtuple_R) : dtuple_R :=
  match dtr_mid v with
  | [] => mk_dtR (dtr_c v) [] (dtr_a v + dtr_c v)
  | m :: ms => mk_dtR m (ms ++ [dtr_c v]) (dtr_a v + m)
  end.

Fixpoint gen_plastic_R_iter (k : nat) (v : dtuple_R) : dtuple_R :=
  match k with
  | O => v
  | S k' => gen_plastic_R_step (gen_plastic_R_iter k' v)
  end.

Theorem gen_plastic_eigen_iter :
  forall (d : nat) (rho : R) (k : nat),
    (2 <= d)%nat ->
    gen_plastic_poly d rho = 0 ->
    gen_plastic_R_iter k (mk_dtR 1 (vandermonde_R rho 1 (d - 2)) (pow rho (d - 1))) =
    mk_dtR (pow rho k) (vandermonde_R rho (S k) (d - 2)) (pow rho (k + d - 1)).
Proof.
  intros d rho k Hd Hroot.
  unfold gen_plastic_poly in Hroot.
  assert (Hpow_d : pow rho d = rho + 1) by lra.
  induction k as [| k' IH].
  - cbn [gen_plastic_R_iter pow]; rewrite Nat.add_0_l; reflexivity.
  - cbn [gen_plastic_R_iter].
    rewrite IH.
    unfold gen_plastic_R_step; cbn [dtr_a dtr_mid dtr_c].
    remember (d - 2)%nat as m eqn:Hm.
    destruct m as [| m']; cbn [vandermonde_R].
    + assert (Hd2 : d = 2%nat) by lia; subst d.
      replace (k' + 2 - 1)%nat with (S k') by lia.
      replace (S k' + 2 - 1)%nat with (S (S k')) by lia.
      cbn [Nat.sub vandermonde_R].
      f_equal.
      cbn [pow] in Hpow_d; cbn [pow].
      replace (rho * (rho * pow rho k')) with ((rho * (rho * 1)) * pow rho k') by ring.
      rewrite Hpow_d; ring.
    + f_equal.
      * replace (k' + d - 1)%nat with (S (S k') + m')%nat by lia.
        apply vandermonde_R_snoc.
      * replace (S k' + d - 1)%nat with (k' + d)%nat by lia.
        rewrite pow_add, Hpow_d.
        change (pow rho (S k')) with (rho * pow rho k').
        ring.
Qed.

Theorem dkuttaka_master :
  (forall (k : nat) (t : dtuple),
    dt_dim (dkuttaka_iter k t) = dt_dim t /\
    (2 ^ Z.of_nat k * Z.abs (dt_c (dkuttaka_iter k t)) <= Z.abs (dt_c t))%Z /\
    list_gcd (dt_to_list (dkuttaka_iter k t)) = list_gcd (dt_to_list t) /\
    dke_t (dkuttaka_ext_iter k t) = dchain_fwd (dke_chain (dkuttaka_ext_iter k t)) t /\
    dchain_inv (dke_chain (dkuttaka_ext_iter k t)) (dke_t (dkuttaka_ext_iter k t)) = t /\
    (dchain_det (dt_dim t) (dke_chain (dkuttaka_ext_iter k t)) *
     dchain_det (dt_dim t) (dke_chain (dkuttaka_ext_iter k t)) = 1)%Z) /\
  (forall d : nat, (2 <= d)%nat ->
    exists rho : R,
      1 <= rho <= 2 /\
      gen_plastic_g d rho = 0 /\
      gen_plastic_poly d rho = 0 /\
      (forall rho' : R, 1 <= rho' -> gen_plastic_poly d rho' = 0 -> rho' = rho) /\
      (forall (p : Z) (q : nat), (1 <= q)%nat -> rho <> IZR p / INR q) /\
      (forall k : nat,
        gen_plastic_R_iter k (mk_dtR 1 (vandermonde_R rho 1 (d - 2)) (pow rho (d - 1))) =
        mk_dtR (pow rho k) (vandermonde_R rho (S k) (d - 2)) (pow rho (k + d - 1)))).
Proof.
  split.
  - intros k t.
    destruct (dkuttaka_bezout_unimodular_inv k t) as [Hf [Hi Hd]].
    exact (conj (dkuttaka_dim_inv k t)
          (conj (dkuttaka_halving k t)
          (conj (dkuttaka_gcd_inv k t)
          (conj Hf (conj Hi Hd))))).
  - intros d Hd.
    destruct (gen_plastic_root_exists d Hd) as [rho [Hband [_ [Hroot Hg]]]].
    exists rho.
    split; [exact Hband |].
    split; [exact Hg |].
    split; [exact Hroot |].
    split; [intros rho' Hge Hrp; exact (gen_plastic_root_unique_ge_1 d rho' rho Hd Hge ltac:(lra) Hrp Hroot) |].
    split; [exact (gen_plastic_root_irrational d rho Hd Hroot) |].
    intro k; exact (gen_plastic_eigen_iter d rho k Hd Hroot).
Qed.
