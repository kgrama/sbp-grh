(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87p_MirrorTwistCancellation.v — Virtual Sign-Mirror Crossing for Odd
    Primes `p = 3 mod 4` (`qleg p (-n) = - qleg p n`), Exact Period Cancellation,
    and Full `Re(s) > 0` Convergence of Quadratic Twist `L(s, qleg_cyl p)`
    (P87 composed analysis series).

    Singular file turning the virtual sign-mirror crossing (`qleg p (-1) = -1`
    for `p mod 4 = 3`, covering all `p mod 8 = 7`) into exact pairwise period
    cancellation and critical-strip convergence:
      1. `qleg_mirror_neg`: `qleg p (p - n) = - qleg p n`.
      2. `qleg_mirror_period_sum_zero`: `Zsum_nat (fun k => qleg p (Z.of_nat (S k))) (Z.to_nat p) = 0`
         (via reversal `S = - S`).
      3. `qleg_cyl_char_sum_zero`: `char_sum (qleg_cyl p) (Z.to_nat p) = c_zero`.
      4. `qleg_mirror_L_converges_re_pos`: full complex convergence of
         `dirichlet_L_partial (qleg_cyl p) s` for ALL `0 < fst s` and ALL `snd s : R`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Lra Lia.
From SBP Require Import N12_QuadraticLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder.

Open Scope Z_scope.

Lemma Zeven_half_p_3mod4 : forall p,
  2 < p -> p mod 4 = 3 -> Z.even ((p - 1) / 2) = false.
Proof.
  intros p Hp H4.
  pose proof (Z.div_mod p 4 ltac:(lia)) as Hdm.
  assert (Hhalf : (p - 1) / 2 = 2 * (p / 4) + 1).
  { replace (p - 1) with (2 * (2 * (p / 4) + 1)) by lia.
    rewrite Z.mul_comm, Z.div_mul by lia; reflexivity. }
  rewrite Hhalf.
  apply Bool.not_true_iff_false. intros H.
  apply Z.even_spec in H. destruct H as [k Hk]; lia.
Qed.

(** 1. Virtual sign-mirror crossing: for `p mod 4 = 3`, `p - n` flips the sign of `qleg p n`. *)
Theorem qleg_mirror_neg : forall p n,
  Z.prime p -> 2 < p -> p mod 4 = 3 ->
  qleg p (p - n) = - qleg p n.
Proof.
  intros p n Hp Hp2 H4.
  replace (p - n) with (- n + p) by ring.
  rewrite qleg_per by lia.
  replace (- n) with (- 1 * n) by ring.
  rewrite qleg_mul, qleg_neg_one, Zeven_half_p_3mod4 by assumption.
  ring.
Qed.

Lemma Zsum_nat_rev : forall f N,
  Zsum_nat f N = Zsum_nat (fun k => f (N - 1 - k)%nat) N.
Proof.
  intros f N.
  assert (Hext : forall g h M, (forall k, (k < M)%nat -> g k = h k) -> Zsum_nat g M = Zsum_nat h M).
  { intros g h; induction M as [| m IH]; intros Hgh; cbn [Zsum_nat]; [reflexivity |].
    rewrite IH by (intros; apply Hgh; lia); rewrite Hgh by lia; reflexivity. }
  assert (Hshift : forall g M, Zsum_nat g (S M) = g O + Zsum_nat (fun k => g (S k)) M).
  { intros g; induction M as [| m IH]; [simpl; ring |].
    change (Zsum_nat g (S (S m))) with (Zsum_nat g (S m) + g (S m)).
    change (Zsum_nat (fun k => g (S k)) (S m)) with (Zsum_nat (fun k => g (S k)) m + g (S m)).
    lia. }
  induction N as [| m IH]; [reflexivity |].
  rewrite Hshift with (g := fun k => f (S m - 1 - k)%nat).
  cbn [Zsum_nat].
  replace (S m - 1 - 0)%nat with m by lia.
  rewrite IH.
  replace (Zsum_nat (fun k => f (S m - 1 - S k)%nat) m)
    with (Zsum_nat (fun k => f (m - 1 - k)%nat) m)
    by (apply Hext; intros k Hk; f_equal; lia).
  ring.
Qed.

(** 2. Exact period-sum cancellation via mirror reversal (`S = - S -> S = 0`). *)
Theorem qleg_mirror_period_sum_zero : forall p,
  Z.prime p -> 2 < p -> p mod 4 = 3 ->
  Zsum_nat (fun k => qleg p (Z.of_nat (S k))) (Z.to_nat p) = 0.
Proof.
  intros p Hp Hp2 H4.
  set (m := Z.to_nat (p - 1)).
  assert (Hpm : Z.to_nat p = S m) by (unfold m; lia).
  rewrite Hpm; cbn [Zsum_nat].
  assert (Hlast : qleg p (Z.of_nat (S m)) = 0).
  { replace (Z.of_nat (S m)) with p by (unfold m; lia).
    rewrite <- qleg_mod, Z.mod_same, qleg_0 by lia; reflexivity. }
  rewrite Hlast, Z.add_0_r.
  set (Sp := Zsum_nat (fun k => qleg p (Z.of_nat (S k))) m).
  assert (Hopp : Sp = - Sp).
  { unfold Sp. rewrite Zsum_nat_rev at 1.
    assert (Hneg_sum : forall f N, Zsum_nat (fun k => - f k) N = - Zsum_nat f N).
    { intros f; induction N as [| k IH]; cbn [Zsum_nat]; [ring | lia]. }
    rewrite <- Hneg_sum.
    assert (Hext : forall g h N, (forall k, (k < N)%nat -> g k = h k) -> Zsum_nat g N = Zsum_nat h N).
    { intros g h; induction N as [| k IH]; intros Hgh; cbn [Zsum_nat]; [reflexivity |].
      rewrite IH by (intros; apply Hgh; lia); rewrite Hgh by lia; reflexivity. }
    apply Hext; intros k Hk.
    replace (Z.of_nat (S (m - 1 - k))) with (p - Z.of_nat (S k)) by (unfold m; lia).
    exact (qleg_mirror_neg p (Z.of_nat (S k)) Hp Hp2 H4). }
  lia.
Qed.

Open Scope R_scope.

(** 3. Complex cylinder period sum vanishes (`char_sum (qleg_cyl p) (Z.to_nat p) = c_zero`). *)
Theorem qleg_cyl_char_sum_zero : forall p,
  Z.prime p -> (2 < p)%Z -> (p mod 4 = 3)%Z ->
  char_sum (qleg_cyl p) (Z.to_nat p) = c_zero.
Proof.
  intros p Hp Hp2 H4.
  assert (Hlift : forall N,
    char_sum (qleg_cyl p) N = (IZR (Zsum_nat (fun k => qleg p (Z.of_nat (S k))) N), 0)).
  { induction N as [| k IH]; [reflexivity |].
    unfold char_sum, c_sum_from1 in *; cbn [c_sum Zsum_nat].
    rewrite IH, plus_IZR.
    unfold qleg_cyl.
    rewrite (quad_val_to_cyl_decode _ (qleg_range p (Z.of_nat (S k)))).
    unfold c_add; cbn [fst snd]; f_equal; ring. }
  rewrite Hlift, (qleg_mirror_period_sum_zero p Hp Hp2 H4); reflexivity.
Qed.

(** 4. Full right half-plane (`0 < Re(s)`) convergence of quadratic twist `L(s, qleg_cyl p)`
       for EVERY sign-mirror-crossing prime `p = 3 mod 4` (including all `p = 7 mod 8`). *)
Theorem qleg_mirror_L_converges_re_pos : forall p s,
  Z.prime p -> (2 < p)%Z -> (p mod 4 = 3)%Z ->
  0 < fst s ->
  exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) s) L.
Proof.
  intros p s Hp Hp2 H4 Hsg.
  exact (dirichlet_L_converges_re_pos (Z.to_nat p) (qleg_cyl p) s
           (qleg_cyl_is_dirichlet p Hp Hp2)
           (qleg_cyl_char_sum_zero p Hp Hp2 H4) Hsg).
Qed.
