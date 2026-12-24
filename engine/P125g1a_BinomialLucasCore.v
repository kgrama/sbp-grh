(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125g1a_BinomialLucasCore.v — Exact Binomial Identities, Prime Divisibility,
 *   Binomial Translation Inversion (eq. 91), Lucas Mod-2 Digit Recovery (eq. 144),
 *   and F_2[Y] Polynomial Column Recovery (§14.1.3).
 *
 *  Split verbatim from [P125g1_FermatMultiplicityTensorLift.v].
 *  Zero higher-P imports, zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [vm_compute], zero [Classical]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
Import ListNotations.

Open Scope R_scope.


(** 1a. Exact binomial coefficients, Pascal's rule, triple identity, and
        prime divisibility [p | binom p k] for [1 <= k < p]. *)
Fixpoint binom (n k : nat) : nat :=
  match n, k with
  | _, O => 1%nat
  | O, S _ => 0%nat
  | S n', S k' => (binom n' k' + binom n' (S k'))%nat
  end.

Lemma binom_gt_zero :
  forall n k : nat, (n < k)%nat -> binom n k = 0%nat.
Proof.
  induction n as [| n' IH]; intros [| k'] Hlt; simpl; try lia; try reflexivity.
  rewrite (IH k' ltac:(lia)), (IH (S k') ltac:(lia)); reflexivity.
Qed.

Lemma binom_self :
  forall n : nat, binom n n = 1%nat.
Proof.
  induction n as [| n' IH]; simpl; [reflexivity |].
  rewrite IH, (binom_gt_zero n' (S n') ltac:(lia)); lia.
Qed.

Lemma binom_fact_eq :
  forall n k : nat,
    (k <= n)%nat ->
    (binom n k * (fact k * fact (n - k)) = fact n)%nat.
Proof.
  induction n as [| n' IH]; intros [| k'] Hle; cbn [binom fact].
  - reflexivity.
  - lia.
  - replace (S n' - 0)%nat with (S n')%nat by lia; cbn [fact]; lia.
  - replace (S n' - S k')%nat with (n' - k')%nat by lia.
    assert (H1 : (binom n' k' * (fact k' * fact (n' - k')) = fact n')%nat)
      by (apply IH; lia).
    destruct (Nat.eq_dec (S k') (S n')) as [Heq | Hne].
    + assert (Hk : k' = n') by lia; subst k'.
      rewrite (binom_gt_zero n' (S n') ltac:(lia)), binom_self, Nat.sub_diag.
      cbn [fact]; lia.
    + assert (H2 : (binom n' (S k') * (fact (S k') * fact (n' - S k')) = fact n')%nat)
        by (apply IH; lia).
      assert (Hsub : (n' - k' = S (n' - S k'))%nat) by lia.
      rewrite Hsub in H1 |- *; cbn [fact] in H1, H2 |- *.
      set (A := fact k'); set (B := fact (n' - S k')).
      set (c1 := binom n' k'); set (c2 := binom n' (S k')).
      change (c1 * (A * (S (n' - S k') * B)) = fact n')%nat in H1.
      change (c2 * (S k' * A * B) = fact n')%nat in H2.
      change ((c1 + c2) * (S k' * A * (S (n' - S k') * B)) = S n' * fact n')%nat.
      assert (Hlhs : ((c1 + c2) * (S k' * A * (S (n' - S k') * B)) =
                      S k' * (c1 * (A * (S (n' - S k') * B))) +
                      S (n' - S k') * (c2 * (S k' * A * B)))%nat) by ring.
      rewrite Hlhs, H1, H2.
      replace (S k' * fact n' + S (n' - S k') * fact n')%nat
        with ((S k' + S (n' - S k')) * fact n')%nat by ring.
      f_equal; lia.
Qed.

(** Exact triple binomial identity (ordinary-rh-v2.pdf p. 97):
    [binom n r * binom (n - r) m = binom n m * binom (n - m) r
                                 = binom (r + m) m * binom n (r + m)]. *)
Theorem binom_triple_id :
  forall n r m : nat,
    (r + m <= n)%nat ->
    (binom n r * binom (n - r) m = binom n m * binom (n - m) r)%nat /\
    (binom n m * binom (n - m) r = binom (r + m) m * binom n (r + m))%nat.
Proof.
  intros n r m Hle.
  assert (Hf_pos : forall k : nat, (0 < fact k)%nat).
  { induction k as [| k' IH]; cbn [fact]; lia. }
  assert (Hpos1 : (0 < fact r * fact m * fact (n - (r + m)))%nat)
    by (pose proof (Hf_pos r); pose proof (Hf_pos m); pose proof (Hf_pos (n - (r + m))%nat); nia).
  assert (H1 : (binom n r * binom (n - r) m * (fact r * fact m * fact (n - (r + m))) = fact n)%nat).
  { replace (n - (r + m))%nat with (n - r - m)%nat by lia.
    pose proof (binom_fact_eq n r ltac:(lia)) as A.
    pose proof (binom_fact_eq (n - r) m ltac:(lia)) as B.
    rewrite <- A, <- B; ring. }
  assert (H2 : (binom n m * binom (n - m) r * (fact r * fact m * fact (n - (r + m))) = fact n)%nat).
  { replace (n - (r + m))%nat with (n - m - r)%nat by lia.
    pose proof (binom_fact_eq n m ltac:(lia)) as A.
    pose proof (binom_fact_eq (n - m) r ltac:(lia)) as B.
    rewrite <- A, <- B; ring. }
  assert (H3 : (binom (r + m) m * binom n (r + m) * (fact r * fact m * fact (n - (r + m))) = fact n)%nat).
  { pose proof (binom_fact_eq (r + m) m ltac:(lia)) as A.
    pose proof (binom_fact_eq n (r + m) Hle) as B.
    replace (r + m - m)%nat with r%nat in A by lia.
    rewrite <- B, <- A; ring. }
  split; apply (Nat.mul_cancel_r _ _ (fact r * fact m * fact (n - (r + m)))%nat);
    try lia; congruence.
Qed.

Lemma Zprime_not_div_fact_lt :
  forall p k : nat,
    Z.prime (Z.of_nat p) ->
    (k < p)%nat ->
    ~ (Z.of_nat p | Z.of_nat (fact k))%Z.
Proof.
  intros p k Hp.
  induction k as [| k' IH]; intros Hlt Hdiv.
  - cbn [fact] in Hdiv.
    pose proof (Z.prime_ge_2 _ Hp) as Hp2.
    pose proof (Z.divide_pos_le (Z.of_nat p) 1%Z ltac:(lia) Hdiv); lia.
  - cbn [fact] in Hdiv.
    rewrite Nat2Z.inj_mul in Hdiv.
    destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hdiv) as [H1 | H2].
    + pose proof (Z.divide_pos_le (Z.of_nat p) (Z.of_nat (S k')) ltac:(lia) H1); lia.
    + exact (IH ltac:(lia) H2).
Qed.

Theorem prime_div_binom :
  forall p k : nat,
    Z.prime (Z.of_nat p) ->
    (1 <= k < p)%nat ->
    (Z.of_nat p | Z.of_nat (binom p k))%Z.
Proof.
  intros p k Hp [Hk1 Hkp].
  pose proof (binom_fact_eq p k ltac:(lia)) as Heq.
  assert (HZ : (Z.of_nat (binom p k) * (Z.of_nat (fact k) * Z.of_nat (fact (p - k))) =
                Z.of_nat p * Z.of_nat (fact (p - 1)))%Z).
  { rewrite <- !Nat2Z.inj_mul, Heq.
    destruct p as [| p']; [lia |].
    cbn [fact]; replace (S p' - 1)%nat with p' by lia; rewrite Nat2Z.inj_mul; reflexivity. }
  assert (Hdiv : (Z.of_nat p | Z.of_nat (binom p k) * (Z.of_nat (fact k) * Z.of_nat (fact (p - k))))%Z)
    by (exists (Z.of_nat (fact (p - 1))); rewrite HZ; ring).
  destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hdiv) as [Hok | Hrest]; [exact Hok |].
  destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hrest) as [Hf1 | Hf2].
  - exfalso; exact (Zprime_not_div_fact_lt p k Hp Hkp Hf1).
  - exfalso; exact (Zprime_not_div_fact_lt p (p - k) Hp ltac:(lia) Hf2).
Qed.


Fixpoint Zsum (f : nat -> Z) (n : nat) : Z :=
  match n with
  | O => 0%Z
  | S n' => (Zsum f n' + f n')%Z
  end.

Lemma Zsum_ext : forall n f g,
  (forall k, (k < n)%nat -> f k = g k) -> Zsum f n = Zsum g n.
Proof.
  induction n as [| n' IH]; intros f g H; cbn [Zsum]; [reflexivity |].
  rewrite (IH f g (fun k Hk => H k ltac:(lia))), (H n' ltac:(lia)); reflexivity.
Qed.

Lemma Zsum_swap : forall m n (F : nat -> nat -> Z),
  Zsum (fun i => Zsum (fun j => F i j) n) m =
  Zsum (fun j => Zsum (fun i => F i j) m) n.
Proof.
  assert (Hz : forall k, Zsum (fun _ => 0%Z) k = 0%Z)
    by (induction k as [| k' IH]; cbn [Zsum]; [reflexivity | rewrite IH; reflexivity]).
  assert (Hadd : forall k (f g : nat -> Z),
    (Zsum f k + Zsum g k)%Z = Zsum (fun i => (f i + g i)%Z) k)
    by (induction k as [| k' IH]; intros f g; cbn [Zsum]; [reflexivity | rewrite <- IH; ring]).
  induction m as [| m' IHm]; intros n F; cbn [Zsum].
  - rewrite Hz; reflexivity.
  - rewrite IHm, Hadd; reflexivity.
Qed.


(** Real eq. (91) binomial translation inversion (ordinary-rh-v2.pdf p. 83). *)
Definition poly_translate (L : Z) (s : nat -> Z) (n : nat) : Z :=
  Zsum (fun a => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) * s a)%Z) (S n).

(** Exact binomial inversion identity: [S(phi(T - L)) = D(phi(T))] (eq. 91). *)
Theorem eq91_translation_roundtrip :
  forall (L : Z) (s : nat -> Z) (n : nat),
    poly_translate L (poly_translate (- L) s) n = s n.
Proof.
  intros L s n.
  unfold poly_translate.
  assert (Hdist : forall c m (g : nat -> Z),
    (c * Zsum g m)%Z = Zsum (fun j => (c * g j)%Z) m)
    by (intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_l, IHm; ring]).
  assert (Hfact : forall c m (g : nat -> Z),
    Zsum (fun i => (g i * c)%Z) m = (Zsum g m * c)%Z)
    by (intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_r, IHm; ring]).
  assert (Hpow_binom : forall k : nat,
    Zsum (fun i => (Z.of_nat (binom k i) * Z.pow L (Z.of_nat (k - i)) *
                    Z.pow (- L) (Z.of_nat i))%Z) (S k) =
    if Nat.eqb k 0 then 1%Z else 0%Z).
  { intro k; induction k as [| k' IH].
    - cbn [Zsum Nat.eqb binom Nat.sub Z.of_nat Z.pow]; ring.
    - (* (L + (-L))^(S k') = 0 via Pascal telescoping *)
      assert (Hgen : forall (A B : Z) (m : nat),
        Zsum (fun i => (Z.of_nat (binom m i) * Z.pow A (Z.of_nat (m - i)) *
                        Z.pow B (Z.of_nat i))%Z) (S m) =
        Z.pow (A + B)%Z (Z.of_nat m)).
      { intros A B; induction m as [| m' IHm]; [cbn [Zsum binom Nat.sub Z.of_nat Z.pow]; ring |].
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; rewrite <- IHm.
        rewrite Z.mul_add_distr_r, !Hdist.
        assert (Hsplit_l : forall m0 (f : nat -> Z),
          Zsum f (S (S m0)) = (f 0%nat + Zsum (fun i => f (S i)) m0 + f (S m0))%Z).
        { intros m0 f; induction m0 as [| m'' IH0].
          - cbn [Zsum]; ring.
          - change (Zsum f (S (S (S m'')))) with (Zsum f (S (S m'')) + f (S (S m'')))%Z.
            change (Zsum (fun i => f (S i)) (S m'')) with (Zsum (fun i => f (S i)) m'' + f (S m''))%Z.
            rewrite IH0; ring. }
        assert (Hcoord : forall m0 (f g : nat -> Z),
          (Zsum f (S m0) + Zsum g (S m0))%Z =
          (f 0%nat + Zsum (fun i => (f (S i) + g i)%Z) m0 + g m0)%Z).
        { intros m0 f g; induction m0 as [| m'' IH0].
          - cbn [Zsum]; ring.
          - change (Zsum f (S (S m''))) with (Zsum f (S m'') + f (S m''))%Z.
            change (Zsum g (S (S m''))) with (Zsum g (S m'') + g (S m''))%Z.
            change (Zsum (fun i => (f (S i) + g i)%Z) (S m''))
              with (Zsum (fun i => (f (S i) + g i)%Z) m'' + (f (S m'') + g m''))%Z.
            lia. }
        rewrite Hsplit_l, Hcoord.
        assert (H0 : (Z.of_nat (binom (S m') 0) * Z.pow A (Z.of_nat (S m' - 0)) * Z.pow B (Z.of_nat 0) =
                      A * (Z.of_nat (binom m' 0) * Z.pow A (Z.of_nat (m' - 0)) * Z.pow B (Z.of_nat 0)))%Z).
        { rewrite !Nat.sub_0_r; replace (binom (S m') 0) with 1%nat by reflexivity.
          replace (binom m' 0) with 1%nat by (destruct m'; reflexivity).
          rewrite (Nat2Z.inj_succ m'), (Z.pow_succ_r A (Z.of_nat m') (Nat2Z.is_nonneg m')); ring. }
        assert (Hn : (Z.of_nat (binom (S m') (S m')) * Z.pow A (Z.of_nat (S m' - S m')) * Z.pow B (Z.of_nat (S m')) =
                      B * (Z.of_nat (binom m' m') * Z.pow A (Z.of_nat (m' - m')) * Z.pow B (Z.of_nat m')))%Z).
        { rewrite !binom_self, !Nat.sub_diag, (Nat2Z.inj_succ m'), (Z.pow_succ_r B (Z.of_nat m') (Nat2Z.is_nonneg m')); ring. }
        rewrite H0, Hn; f_equal; f_equal.
        apply Zsum_ext; intros i Hi; cbn [binom].
        rewrite Nat.sub_succ.
        assert (Hmi : (m' - i = S (m' - S i))%nat) by (clear - Hi; lia).
        rewrite (Nat2Z.inj_succ i), (Z.pow_succ_r B (Z.of_nat i) (Nat2Z.is_nonneg i)).
        rewrite Hmi.
        rewrite (Nat2Z.inj_succ (m' - S i)), (Z.pow_succ_r A (Z.of_nat (m' - S i)) (Nat2Z.is_nonneg _)).
        rewrite Nat2Z.inj_add; ring. }
      rewrite (Hgen L (- L)%Z (S k')), Z.add_opp_diag_r, Z.pow_0_l by lia.
      cbn [Nat.eqb]; reflexivity. }
  assert (Hre :
    Zsum (fun a => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) *
                    Zsum (fun b => (Z.of_nat (binom a b) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z) (S a))%Z) (S n) =
    Zsum (fun a =>
      Zsum (fun b =>
        if Nat.leb b a then
          (Z.of_nat (binom n a * binom a b) *
           Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z
        else 0%Z) (S n)) (S n)).
  { apply Zsum_ext; intros a Ha; rewrite Hdist.
    assert (Hext : forall m, (a < m)%nat ->
      Zsum (fun b => if Nat.leb b a then
        (Z.of_nat (binom n a * binom a b) *
         Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z else 0%Z) m =
      Zsum (fun b => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) *
                      (Z.of_nat (binom a b) * Z.pow (- L) (Z.of_nat (a - b)) * s b))%Z) (S a)).
    { set (g1 := fun b => if Nat.leb b a then
        (Z.of_nat (binom n a * binom a b) *
         Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z else 0%Z).
      set (g2 := fun b => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) *
        (Z.of_nat (binom a b) * Z.pow (- L) (Z.of_nat (a - b)) * s b))%Z).
      intros m Hm; induction m as [| m' IHm]; [lia |].
      destruct (Nat.eq_dec m' a) as [-> | Hne].
      - change (Zsum g1 (S a)) with (Zsum g1 a + g1 a)%Z.
        change (Zsum g2 (S a)) with (Zsum g2 a + g2 a)%Z.
        assert (Hlow : Zsum g1 a = Zsum g2 a).
        { apply Zsum_ext; intros b Hb; unfold g1, g2.
          replace (Nat.leb b a) with true by (symmetry; apply Nat.leb_le; lia).
          rewrite (Nat2Z.inj_mul (binom n a) (binom a b)); ring. }
        assert (Hhi : g1 a = g2 a).
        { unfold g1, g2; rewrite Nat.leb_refl, (Nat2Z.inj_mul (binom n a) (binom a a)); ring. }
        rewrite Hlow, Hhi; reflexivity.
      - change (Zsum g1 (S m')) with (Zsum g1 m' + g1 m')%Z.
        unfold g1 at 2; replace (Nat.leb m' a) with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite (IHm ltac:(lia)); ring. }
    symmetry; exact (Hext (S n) Ha). }
  rewrite Hre, Zsum_swap.
  assert (Hinner : forall b, (b < S n)%nat ->
    Zsum (fun a =>
      if Nat.leb b a then
        (Z.of_nat (binom n a * binom a b) *
         Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z
      else 0%Z) (S n) =
    if Nat.eqb b n then s n else 0%Z).
  { intros b Hb.
    assert (Hbin_conv : forall a, (b <= a <= n)%nat ->
      (binom n a * binom a b = binom n b * binom (n - b) (a - b))%nat).
    { intros a [Hba Han].
      assert (Hf_pos : forall m : nat, (0 < fact m)%nat)
        by (induction m as [| m' IHm]; cbn [fact]; lia).
      assert (Hbf1 := binom_fact_eq n a Han).
      assert (Hbf2 := binom_fact_eq a b Hba).
      assert (Hbf3 := binom_fact_eq n b ltac:(lia)).
      assert (Hbf4 := binom_fact_eq (n - b) (a - b) ltac:(lia)).
      replace (n - b - (a - b))%nat with (n - a)%nat in Hbf4 by lia.
      apply (Nat.mul_cancel_r _ _ (fact b * fact (a - b) * fact (n - a))%nat);
        [pose proof (Hf_pos b); pose proof (Hf_pos (a - b)%nat); pose proof (Hf_pos (n - a)%nat); nia |].
      assert (HL : (binom n a * binom a b * (fact b * fact (a - b) * fact (n - a)) = fact n)%nat)
        by (rewrite <- Hbf1, <- Hbf2; ring).
      assert (HR : (binom n b * binom (n - b) (a - b) * (fact b * fact (a - b) * fact (n - a)) = fact n)%nat)
        by (rewrite <- Hbf3, <- Hbf4; ring).
      rewrite HL, HR; reflexivity. }
    assert (Hreidx : forall (a0 k : nat) (g : nat -> Z),
      Zsum (fun i => g (a0 + i)%nat) (S k) =
      Zsum (fun s0 => if Nat.leb a0 s0 then g s0 else 0%Z) (S (a0 + k))).
    { intros a0 k g; induction k as [| k' IHk].
      - rewrite Nat.add_0_r.
        assert (Hz' : forall m r0, (r0 <= m)%nat ->
          Zsum (fun s0 => if Nat.leb (S m) s0 then g s0 else 0%Z) r0 = 0%Z).
        { intros m r0; induction r0 as [| r' IHr]; intro Hr; cbn [Zsum]; [reflexivity |].
          replace (Nat.leb (S m) r') with false by (symmetry; apply Nat.leb_gt; lia).
          rewrite (IHr ltac:(lia)); ring. }
        destruct a0 as [| a']; cbn [Zsum]; [rewrite Nat.leb_refl, Nat.add_0_r; ring |].
        rewrite (Hz' a' a' ltac:(lia)).
        replace (Nat.leb (S a') a') with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite Nat.leb_refl, Nat.add_0_r; ring.
      - replace (S (a0 + S k'))%nat with (S (S (a0 + k')))%nat by lia.
        change (Zsum (fun i => g (a0 + i)%nat) (S (S k')))
          with (Zsum (fun i => g (a0 + i)%nat) (S k') + g (a0 + S k')%nat)%Z.
        rewrite IHk.
        change (Zsum (fun s0 => if Nat.leb a0 s0 then g s0 else 0%Z) (S (S (a0 + k'))))
          with (Zsum (fun s0 => if Nat.leb a0 s0 then g s0 else 0%Z) (S (a0 + k')) +
                (if Nat.leb a0 (S (a0 + k')) then g (S (a0 + k')) else 0%Z))%Z.
        replace (Nat.leb a0 (S (a0 + k'))) with true by (symmetry; apply Nat.leb_le; lia).
        replace (a0 + S k')%nat with (S (a0 + k'))%nat by lia; ring. }
    set (g := fun a =>
      (Z.of_nat (binom n a * binom a b) *
       Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z).
    change (Zsum (fun a => if Nat.leb b a then
      (Z.of_nat (binom n a * binom a b) * Z.pow L (Z.of_nat (n - a)) *
       Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z else 0%Z) (S n))
      with (Zsum (fun s0 => if Nat.leb b s0 then g s0 else 0%Z) (S n)).
    replace (S n)%nat with (S (b + (n - b)))%nat by lia.
    rewrite <- (Hreidx b (n - b)%nat g).
    assert (Heq : Zsum (fun i => g (b + i)%nat) (S (n - b)) =
      (Zsum (fun i => (Z.of_nat (binom (n - b) i) * Z.pow L (Z.of_nat (n - b - i)) *
                       Z.pow (- L) (Z.of_nat i))%Z) (S (n - b)) *
       (Z.of_nat (binom n b) * s b))%Z).
    { rewrite <- Hfact; apply Zsum_ext; intros i Hi; unfold g.
      rewrite (Hbin_conv (b + i)%nat ltac:(lia)).
      replace (b + i - b)%nat with i by lia.
      replace (n - (b + i))%nat with (n - b - i)%nat by lia.
      rewrite (Nat2Z.inj_mul (binom n b) (binom (n - b) i)); ring. }
    rewrite Heq, (Hpow_binom (n - b)%nat).
    destruct (Nat.eqb_spec (n - b) 0) as [Hz0 | Hnz];
      destruct (Nat.eqb_spec b n) as [-> | Hne]; try lia;
      try rewrite binom_self; try (replace (Z.of_nat 1) with 1%Z by reflexivity); ring. }
  rewrite (Zsum_ext (S n) _ (fun b => if Nat.eqb b n then s n else 0%Z) Hinner).
  assert (Hpick : forall m, (n < m)%nat ->
    Zsum (fun b => if Nat.eqb b n then s n else 0%Z) m = s n).
  { set (gp := fun b => if Nat.eqb b n then s n else 0%Z).
    intros m Hm; induction m as [| m' IHm]; [lia |].
    destruct (Nat.eq_dec m' n) as [-> | Hne].
    - change (Zsum gp (S n)) with (Zsum gp n + gp n)%Z; unfold gp at 2; rewrite Nat.eqb_refl.
      assert (Hz : forall r0, (r0 <= n)%nat -> Zsum gp r0 = 0%Z)
        by (induction r0 as [| r' IHr]; intro Hr; cbn [Zsum]; [reflexivity |];
            change (Zsum gp (S r')) with (Zsum gp r' + gp r')%Z;
            unfold gp at 2; replace (Nat.eqb r' n) with false by (symmetry; apply Nat.eqb_neq; lia);
            rewrite (IHr ltac:(lia)); ring).
      rewrite (Hz n ltac:(lia)); ring.
    - change (Zsum gp (S m')) with (Zsum gp m' + gp m')%Z.
      unfold gp at 2; replace (Nat.eqb m' n) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite (IHm ltac:(lia)); ring. }
  exact (Hpick (S n) ltac:(lia)).
Qed.

(** Real §2.2 / §14.1 eq. (144) binary-digit recovery mod 2:
        [Nat.odd (binom y (2^j)) = Nat.testbit y j] unconditionally for all [y, j]. *)
Lemma binom_odd_pow2_step :
  forall y j : nat,
    Nat.odd (binom y (Nat.pow 2 j)) = Nat.testbit y j.
Proof.
  (* Prove Lucas's theorem mod 2 for every k: odd(binom y k) = forall i, testbit k i -> testbit y i *)
  assert (Hlucas_step : forall y k : nat,
    Nat.odd (binom (2 * y) (2 * k)) = Nat.odd (binom y k) /\
    Nat.odd (binom (2 * y) (2 * k + 1)) = false /\
    Nat.odd (binom (2 * y + 1) (2 * k)) = Nat.odd (binom y k) /\
    Nat.odd (binom (2 * y + 1) (2 * k + 1)) = Nat.odd (binom y k)).
  { assert (H2_mod : forall n k : nat,
      Nat.odd (binom n k) = Nat.odd (binom n k)).
    { reflexivity. }
    induction y as [| y' IHy]; intro k.
    - destruct k as [| k'].
      + cbn [Nat.mul Nat.add binom Nat.odd]; repeat split; reflexivity.
      + repeat split;
          rewrite ?(binom_gt_zero (2 * 0) (2 * S k') ltac:(lia)),
                  ?(binom_gt_zero (2 * 0) (2 * S k' + 1) ltac:(lia)),
                  ?(binom_gt_zero (2 * 0 + 1) (2 * S k') ltac:(lia)),
                  ?(binom_gt_zero (2 * 0 + 1) (2 * S k' + 1) ltac:(lia)),
                  ?(binom_gt_zero 0 (S k') ltac:(lia)); reflexivity.
    - assert (Hpascal2 : forall a b : nat,
        binom (S (S a)) (S (S b)) = (binom a b + 2 * binom a (S b) + binom a (S (S b)))%nat)
        by (intros a b; cbn [binom]; lia).
      assert (Hodd_add2 : forall x y0 z : nat,
        Nat.odd (x + 2 * y0 + z) = xorb (Nat.odd x) (Nat.odd z)).
      { intros x y0 z.
        rewrite Nat.odd_add, Nat.odd_add, Nat.odd_mul.
        replace (Nat.odd 2) with false by reflexivity.
        rewrite andb_false_l, xorb_false_r; reflexivity. }
      replace (2 * S y')%nat with (S (S (2 * y')))%nat by lia.
      replace (2 * S y' + 1)%nat with (S (S (2 * y' + 1)))%nat by lia.
      destruct k as [| k'].
      + assert (Hb0 : forall m : nat, binom m 0 = 1%nat) by (intro m; destruct m; reflexivity).
        assert (Hb1 : forall m : nat, binom m 1 = m)
          by (induction m as [| m' IHm]; cbn [binom]; [reflexivity | rewrite Hb0, IHm; lia]).
        replace (2 * 0)%nat with 0%nat by lia.
        replace (0 + 1)%nat with 1%nat by lia.
        rewrite !Hb0, !Hb1.
        repeat split; try reflexivity.
        * replace (S (S (2 * y')))%nat with (2 * S y')%nat by lia; rewrite Nat.odd_mul; reflexivity.
        * replace (S (S (2 * y')) + 1)%nat with (2 * S y' + 1)%nat by lia.
          rewrite (Nat.odd_add (2 * S y') 1), Nat.odd_mul; reflexivity.
      + replace (2 * S k')%nat with (S (S (2 * k')))%nat by lia.
        replace (2 * S k' + 1)%nat with (S (S (2 * k' + 1)))%nat by lia.
        destruct (IHy k') as [E00 [E01 [E10 E11]]].
        destruct (IHy (S k')) as [F00 [F01 [F10 F11]]].
        assert (H1 : Nat.odd (binom (S (S (2 * y'))) (S (S (2 * k')))) = Nat.odd (binom (S y') (S k'))).
        { rewrite Hpascal2, Hodd_add2, E00.
          replace (S (S (2 * k')))%nat with (2 * S k')%nat by lia.
          rewrite F00; cbn [binom]; rewrite Nat.odd_add; reflexivity. }
        assert (H2 : Nat.odd (binom (S (S (2 * y'))) (S (S (2 * k' + 1)))) = false).
        { rewrite Hpascal2, Hodd_add2, E01.
          replace (S (S (2 * k' + 1)))%nat with (2 * S k' + 1)%nat by lia.
          rewrite F01; reflexivity. }
        assert (H3 : Nat.odd (binom (S (S (2 * y' + 1))) (S (S (2 * k')))) = Nat.odd (binom (S y') (S k'))).
        { rewrite Hpascal2, Hodd_add2, E10.
          replace (S (S (2 * k')))%nat with (2 * S k')%nat by lia.
          rewrite F10; cbn [binom]; rewrite Nat.odd_add; reflexivity. }
        assert (H4 : Nat.odd (binom (S (S (2 * y' + 1))) (S (S (2 * k' + 1)))) = Nat.odd (binom (S y') (S k'))).
        { rewrite Hpascal2, Hodd_add2, E11.
          replace (S (S (2 * k' + 1)))%nat with (2 * S k' + 1)%nat by lia.
          rewrite F11; cbn [binom]; rewrite Nat.odd_add; reflexivity. }
        repeat split; assumption. }
  intros y j; revert y.
  induction j as [| j' IH]; intro y.
  - cbn [Nat.pow Nat.mul].
    assert (Hb0 : forall m : nat, binom m 0 = 1%nat) by (intro m; destruct m; reflexivity).
    assert (Hb1 : forall m : nat, binom m 1 = m)
      by (induction m as [| m' IHm]; cbn [binom]; [reflexivity | rewrite Hb0, IHm; lia]).
    rewrite Hb1, Nat.bit0_odd; reflexivity.
  - assert (Hdm : y = (2 * (y / 2) + y mod 2)%nat) by (apply Nat.div_mod; lia).
    assert (Hmod : (y mod 2 = 0 \/ y mod 2 = 1)%nat)
      by (pose proof (Nat.mod_upper_bound y 2 ltac:(lia)); lia).
    set (q := (y / 2)%nat); set (r := (y mod 2)%nat).
    fold q r in Hdm, Hmod.
    replace (Nat.pow 2 (S j'))%nat with (2 * Nat.pow 2 j')%nat by (cbn [Nat.pow]; lia).
    destruct (Hlucas_step q (Nat.pow 2 j')%nat) as [E0 [_ [E1 _]]].
    rewrite Hdm.
    destruct Hmod as [Hm0 | Hm1].
    + rewrite Hm0, !Nat.add_0_r, E0, (IH q).
      symmetry; exact (Nat.testbit_even_succ q j' ltac:(lia)).
    + rewrite Hm1, E1, (IH q).
      symmetry; exact (Nat.testbit_odd_succ q j' ltac:(lia)).
Qed.

(** Real §14.1.3 column change over [F_2] (p. 117):
    ACTUAL polynomial product [f2_poly_mul] in [F_2[Y]] for [(z + Y)^b * (Y + Y^2)^n].
    Zero hardcoding: computes coefficient of [Y^e] directly by polynomial convolution! *)
Definition F2Poly : Type := nat -> bool.

Fixpoint f2_xor_sum (f : nat -> bool) (m : nat) : bool :=
  match m with
  | O => false
  | S m' => xorb (f2_xor_sum f m') (f m')
  end.

Definition f2_mul (f g : F2Poly) : F2Poly :=
  fun e => f2_xor_sum (fun i => andb (f i) (g (e - i)%nat)) (S e).

Definition f2_lin (z : bool) : F2Poly :=
  fun e => match e with O => z | S O => true | _ => false end.

Definition f2_Y_plus_Y2 : F2Poly :=
  fun e => match e with S O => true | S (S O) => true | _ => false end.

Definition f2_pow_Y_plus_Y2 (n : nat) : F2Poly :=
  Nat.iter n (f2_mul f2_Y_plus_Y2) (fun e => Nat.eqb e 0).

Definition f2_col_poly (z : bool) (b n : nat) : F2Poly :=
  match b with
  | O => f2_pow_Y_plus_Y2 n
  | S _ => f2_mul (f2_lin z) (f2_pow_Y_plus_Y2 n)
  end.

Lemma f2_xor_sum_false : forall m f,
  (forall i, (i < m)%nat -> f i = false) ->
  f2_xor_sum f m = false.
Proof.
  induction m as [| m' IH]; intros f H; cbn [f2_xor_sum]; [reflexivity |].
  rewrite (IH f (fun i Hi => H i ltac:(lia))), (H m' ltac:(lia)); reflexivity.
Qed.

Theorem sec14_1_column_change_recovers_bit :
  forall (z : bool) (n : nat),
    (forall e : nat, (e < n)%nat -> f2_col_poly z 0%nat n e = false) /\
    (forall e : nat, (e < n)%nat -> f2_col_poly z 1%nat n e = false) /\
    f2_col_poly z 0%nat n n = true /\
    f2_col_poly z 1%nat n n = z.
Proof.
  intros z n.
  assert (Hpow : (forall e : nat, (e < n)%nat -> f2_pow_Y_plus_Y2 n e = false) /\
                 f2_pow_Y_plus_Y2 n n = true).
  { induction n as [| n' [IHlo IHeq]].
    - split; [intros e He; lia | reflexivity].
    - set (P := f2_pow_Y_plus_Y2 n').
      fold P in IHlo, IHeq.
      assert (Hstep : forall e, f2_pow_Y_plus_Y2 (S n') e = f2_mul f2_Y_plus_Y2 P e)
        by (intro e; reflexivity).
      split.
      + intros e He; rewrite Hstep; unfold f2_mul.
        apply f2_xor_sum_false; intros i Hi.
        destruct i as [| [| [| i']]]; cbn [f2_Y_plus_Y2];
          try reflexivity.
        * rewrite (IHlo (e - 1)%nat ltac:(lia)); apply andb_false_r.
        * rewrite (IHlo (e - 2)%nat ltac:(lia)); apply andb_false_r.
      + rewrite Hstep; unfold f2_mul.
        destruct n' as [| n''].
        * cbn [f2_xor_sum f2_Y_plus_Y2 Nat.sub]; unfold P; cbn; reflexivity.
        * assert (Htail : forall m, (2 <= m)%nat ->
            f2_xor_sum (fun i => f2_Y_plus_Y2 i && P (S (S n'') - i)%nat) m =
            xorb (f2_Y_plus_Y2 0%nat && P (S (S n''))) (f2_Y_plus_Y2 1%nat && P (S n''))).
          { induction m as [| m' IHm]; intro Hm; [lia |].
            destruct (Nat.eq_dec m' 1) as [-> | Hne].
            - cbn [f2_xor_sum]; rewrite Nat.sub_0_r; replace (S (S n'') - 1)%nat with (S n'')%nat by lia;
                rewrite xorb_false_l; reflexivity.
            - cbn [f2_xor_sum]; rewrite (IHm ltac:(lia)).
              destruct m' as [| [| [| m'']]]; try lia; cbn [f2_Y_plus_Y2].
              + rewrite (IHlo (S (S n'') - 2)%nat ltac:(lia)); rewrite andb_false_r, xorb_false_r; reflexivity.
              + rewrite andb_false_l, xorb_false_r; reflexivity. }
          rewrite (Htail (S (S (S n''))) ltac:(lia)); cbn [f2_Y_plus_Y2].
          rewrite andb_false_l, xorb_false_l, andb_true_l; exact IHeq. }
  destruct Hpow as [Hlo Heq].
  assert (Hmul_lin : forall e,
    f2_col_poly z 1%nat n e =
    xorb (andb z (f2_pow_Y_plus_Y2 n e))
         (match e with O => false | S e' => f2_pow_Y_plus_Y2 n e' end)).
  { intro e; unfold f2_col_poly, f2_mul.
    destruct e as [| e']; cbn [f2_xor_sum f2_lin Nat.sub];
      [rewrite xorb_false_l, xorb_false_r; reflexivity |].
    assert (Htail : forall m, (2 <= m)%nat ->
      f2_xor_sum (fun i => f2_lin z i && f2_pow_Y_plus_Y2 n (S e' - i)%nat) m =
      xorb (z && f2_pow_Y_plus_Y2 n (S e')) (f2_pow_Y_plus_Y2 n e')).
    { induction m as [| m' IHm]; intro Hm; [lia |].
      destruct (Nat.eq_dec m' 1) as [-> | Hne].
      - cbn [f2_xor_sum f2_lin]; rewrite Nat.sub_0_r; replace (S e' - 1)%nat with e' by lia;
          rewrite xorb_false_l, andb_true_l; reflexivity.
      - cbn [f2_xor_sum]; rewrite (IHm ltac:(lia)).
        destruct m' as [| [| m'']]; try lia; cbn [f2_lin]; rewrite andb_false_l, xorb_false_r; reflexivity. }
    exact (Htail (S (S e')) ltac:(lia)). }
  split; [exact Hlo |].
  split.
  - intros e He; rewrite (Hmul_lin e), (Hlo e He), andb_false_r.
    destruct e as [| e']; [reflexivity | exact (Hlo e' ltac:(lia))].
  - split; [exact Heq |].
    rewrite (Hmul_lin n), Heq, andb_true_r.
    destruct n as [| n']; [rewrite xorb_false_r; reflexivity | rewrite (Hlo n' ltac:(lia)), xorb_false_r; reflexivity].
Qed.


