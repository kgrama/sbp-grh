(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N12_QuadraticLine.v — Pure 1D Quadratic Character / Legendre-Sign Number
    Line (N12 pure 1D axis layer).

    Pure 1D quadratic sign axis `qleg p n in {-1, 0, 1}` for any odd prime `p`,
    built strictly on `Stdlib` (`ZArith`, `Znumtheory`) with ZERO `P*` imports:
      1. `Zpow_mod`: computable modular exponentiation with exact product/mod laws.
      2. `fermat_little_Z`: Fermat's Little Theorem via freshman's dream
           `Z.prime p -> a mod p <> 0 -> Zpow_mod a (Z.to_nat (p - 1)) p = 1`.
      3. `euler_dichotomy`: for odd prime `p` and `a mod p <> 0`,
           `Zpow_mod a (Z.to_nat ((p - 1) / 2)) p` is `1` or `p - 1`.
      4. `qleg p n`: 1D quadratic Legendre sign axis (`+1` residue, `-1` non-residue,
         `0` sentinel when `p | n`):
           - `qleg_range`, `qleg_0`, `qleg_1`, `qleg_per`
           - `qleg_mul`: exact multiplicativity `qleg p (a * b) = qleg p a * qleg p b`
           - `qleg_sq_pos`: every nonzero square has `qleg p (a * a) = 1`
           - `qleg_neg_one`: mirror-sign law `qleg p (-1) = +1` (p = 1 mod 4) / `-1` (p = 3 mod 4)

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Znumtheory Lia Bool List.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. COMPUTABLE MODULAR EXPONENTIATION & PRIME DIVISIBILITY                 *)
(** ========================================================================= *)

Fixpoint Zpow_mod (a : Z) (k : nat) (p : Z) : Z :=
  match k with
  | O => 1 mod p
  | S k' => (a * Zpow_mod a k' p) mod p
  end.

Lemma Zpow_mod_range : forall a k p,
  0 < p -> 0 <= Zpow_mod a k p < p.
Proof.
  intros a [| k'] p Hp; simpl; apply Z.mod_pos_bound; exact Hp.
Qed.

Lemma Zpow_mod_mod_l : forall a k p,
  0 < p -> Zpow_mod (a mod p) k p = Zpow_mod a k p.
Proof.
  intros a k p Hp. induction k as [| k' IH]; simpl; [reflexivity |].
  rewrite IH, Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Lemma Zpow_mod_mul : forall a b k p,
  0 < p ->
  Zpow_mod (a * b) k p = (Zpow_mod a k p * Zpow_mod b k p) mod p.
Proof.
  intros a b k p Hp. induction k as [| k' IH]; simpl.
  - rewrite Z.mul_mod_idemp_l, Z.mul_mod_idemp_r, Z.mul_1_r by lia; reflexivity.
  - rewrite IH.
    rewrite Z.mul_mod_idemp_r by lia.
    rewrite Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by lia.
    f_equal; ring.
Qed.

Lemma Zpow_mod_add : forall a m n p,
  0 < p ->
  Zpow_mod a (m + n)%nat p = (Zpow_mod a m p * Zpow_mod a n p) mod p.
Proof.
  intros a m n p Hp. induction m as [| m' IH]; simpl.
  - rewrite Z.mul_mod_idemp_l by lia.
    rewrite Z.mul_1_l, Z.mod_small by (apply Zpow_mod_range; exact Hp); reflexivity.
  - rewrite IH, Z.mul_mod_idemp_r, Z.mul_mod_idemp_l by lia; f_equal; ring.
Qed.

Lemma Zpow_mod_1 : forall k p,
  1 < p -> Zpow_mod 1 k p = 1.
Proof.
  intros k p Hp. induction k as [| k' IH]; simpl.
  - apply Z.mod_small; lia.
  - rewrite IH; apply Z.mod_small; lia.
Qed.

Lemma Zpow_mod_0 : forall k p,
  (1 <= k)%nat -> 0 < p -> Zpow_mod 0 k p = 0.
Proof.
  intros [| k'] p Hk Hp; [lia |]. simpl. rewrite Z.mod_0_l by lia; reflexivity.
Qed.

Lemma Zpow_mod_eq_pow : forall a k p,
  0 < p -> Zpow_mod a k p = (a ^ Z.of_nat k) mod p.
Proof.
  intros a k p Hp. induction k as [| k' IH]; [reflexivity |].
  cbn [Zpow_mod]; rewrite IH, Z.mul_mod_idemp_r by lia.
  replace (Z.of_nat (S k')) with (1 + Z.of_nat k') by lia.
  rewrite Z.pow_add_r, Z.pow_1_r by lia; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. FERMAT'S LITTLE THEOREM & EULER'S DICHOTOMY FOR EVERY ODD PRIME        *)
(** ========================================================================= *)

Fixpoint Zfact (n : nat) : Z :=
  match n with
  | O => 1
  | S k => Z.of_nat (S k) * Zfact k
  end.

Fixpoint Zbinom (n k : nat) : Z :=
  match n, k with
  | _, O => 1
  | O, S _ => 0
  | S n', S k' => Zbinom n' k' + Zbinom n' (S k')
  end.

Lemma Zbinom_diag : forall n, Zbinom n n = 1.
Proof.
  induction n as [| n' IH]; simpl; [reflexivity |].
  assert (Hgt : forall m j, (m < j)%nat -> Zbinom m j = 0).
  { induction m as [| m' IHm]; intros [| j'] Hj; try lia; simpl; [reflexivity |].
    rewrite IHm, IHm by lia; reflexivity. }
  rewrite IH, Hgt by lia; ring.
Qed.

Lemma Zbinom_fact : forall n k,
  (k <= n)%nat ->
  Zbinom n k * (Zfact k * Zfact (n - k)%nat) = Zfact n.
Proof.
  induction n as [| n' IH]; intros k Hk.
  - assert (k = O) by lia; subst; reflexivity.
  - destruct k as [| k'].
    + rewrite Nat.sub_0_r; cbn [Zbinom Zfact]; ring.
    + destruct (Nat.eq_dec (S k') (S n')) as [Heq | Hne].
      * injection Heq as ->. rewrite Zbinom_diag, Nat.sub_diag; cbn [Zfact]; ring.
      * cbn [Zbinom].
        assert (Hk1 : (k' <= n')%nat) by lia.
        assert (Hk2 : (S k' <= n')%nat) by lia.
        pose proof (IH k' Hk1) as H1.
        pose proof (IH (S k') Hk2) as H2.
        replace (S n' - S k')%nat with (n' - k')%nat by lia.
        assert (Hsub : (n' - k')%nat = S (n' - S k')%nat) by lia.
        assert (Hf1 : Zfact (S k') = Z.of_nat (S k') * Zfact k') by reflexivity.
        assert (Hf2 : Zfact (n' - k')%nat = Z.of_nat (n' - k')%nat * Zfact (n' - S k')%nat)
          by (rewrite Hsub at 1; cbn [Zfact]; f_equal; lia).
        assert (Hfn : Zfact (S n') = Z.of_nat (S n') * Zfact n') by reflexivity.
        rewrite Hf1, Hfn.
        replace ((Zbinom n' k' + Zbinom n' (S k')) * (Z.of_nat (S k') * Zfact k' * Zfact (n' - k')%nat))
          with (Z.of_nat (S k') * (Zbinom n' k' * (Zfact k' * Zfact (n' - k')%nat)) +
                Z.of_nat (n' - k')%nat * (Zbinom n' (S k') * (Zfact (S k') * Zfact (n' - S k')%nat)))
          by (rewrite Hf1, Hf2; ring).
        rewrite H1, H2.
        replace (Z.of_nat (S k') * Zfact n' + Z.of_nat (n' - k')%nat * Zfact n')
          with ((Z.of_nat (S k') + Z.of_nat (n' - k')%nat) * Zfact n') by ring.
        f_equal; lia.
Qed.

Lemma Zprime_not_divide_fact : forall p m,
  Z.prime p -> (Z.of_nat m < p) -> ~ (p | Zfact m).
Proof.
  intros p m Hp. induction m as [| k IH]; intros Hlt Hdiv.
  - cbn [Zfact] in Hdiv. pose proof (Z.prime_ge_2 p Hp).
    destruct Hdiv as [q Hq]; assert (Hq3 : q <= -1 \/ q = 0 \/ 1 <= q) by lia; destruct Hq3 as [|[|]]; nia.
  - cbn [Zfact] in Hdiv.
    destruct (proj1 (Z.divide_prime_mul (Z.of_nat (S k)) (Zfact k) p Hp) Hdiv) as [H1 | H2].
    + destruct H1 as [q Hq]. pose proof (Z.prime_ge_2 p Hp).
      assert (Hq3 : q <= -1 \/ q = 0 \/ 1 <= q) by lia; destruct Hq3 as [|[|]]; nia.
    + apply IH; [lia | exact H2].
Qed.

Lemma Zprime_divide_binom : forall p k,
  Z.prime p -> (1 <= k)%nat -> (k < Z.to_nat p)%nat ->
  (p | Zbinom (Z.to_nat p) k).
Proof.
  intros p k Hp Hk1 Hk2.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  pose proof (Zbinom_fact (Z.to_nat p) k ltac:(lia)) as Hf.
  assert (Hdiv_rhs : (p | Zfact (Z.to_nat p))).
  { destruct (Z.to_nat p) as [| m] eqn:Ep; [lia |].
    cbn [Zfact]. exists (Zfact m). replace (Z.of_nat (S m)) with p by lia; ring. }
  rewrite <- Hf in Hdiv_rhs.
  destruct (proj1 (Z.divide_prime_mul _ _ p Hp) Hdiv_rhs) as [H1 | H2]; [exact H1 | exfalso].
  destruct (proj1 (Z.divide_prime_mul _ _ p Hp) H2) as [Ha | Hb].
  - exact (Zprime_not_divide_fact p k Hp ltac:(lia) Ha).
  - exact (Zprime_not_divide_fact p (Z.to_nat p - k)%nat Hp ltac:(lia) Hb).
Qed.

Fixpoint Zsum_nat (f : nat -> Z) (N : nat) : Z :=
  match N with
  | O => 0
  | S k => Zsum_nat f k + f k
  end.

Lemma Zbinom_expansion : forall a b n,
  (a + b) ^ Z.of_nat n =
    Zsum_nat (fun k => Zbinom n k * (a ^ Z.of_nat k * b ^ Z.of_nat (n - k)%nat)) (S n).
Proof.
  intros a b. induction n as [| n' IH].
  - simpl; ring.
  - replace (Z.of_nat (S n')) with (1 + Z.of_nat n') by lia.
    rewrite Z.pow_add_r, Z.pow_1_r, IH by lia.
    assert (Hmul : forall c f N, c * Zsum_nat f N = Zsum_nat (fun k => c * f k) N).
    { intros c f; induction N as [| m IHm]; simpl; [ring | rewrite Z.mul_add_distr_l, IHm; ring]. }
    assert (Hadd : forall f g N, Zsum_nat f N + Zsum_nat g N = Zsum_nat (fun k => f k + g k) N).
    { intros f g; induction N as [| m IHm]; simpl; [ring | lia]. }
    rewrite Z.mul_add_distr_r, !Hmul.
    assert (Hshift : forall f N,
      Zsum_nat f (S N) = f O + Zsum_nat (fun k => f (S k)) N).
    { intros f; induction N as [| m IHm]; [simpl; ring |].
      change (Zsum_nat f (S (S m))) with (Zsum_nat f (S m) + f (S m)).
      change (Zsum_nat (fun k => f (S k)) (S m)) with (Zsum_nat (fun k => f (S k)) m + f (S m)).
      lia. }
    rewrite Hshift with (f := fun k => Zbinom (S n') k * (a ^ Z.of_nat k * b ^ Z.of_nat (S n' - k)%nat)).
    rewrite Hshift with (f := fun k => b * (Zbinom n' k * (a ^ Z.of_nat k * b ^ Z.of_nat (n' - k)%nat))).
    assert (Hlast :
      Zsum_nat (fun k => a * (Zbinom n' k * (a ^ Z.of_nat k * b ^ Z.of_nat (n' - k)%nat))) (S n') =
      Zsum_nat (fun k => a * (Zbinom n' k * (a ^ Z.of_nat k * b ^ Z.of_nat (n' - k)%nat))) n' +
      a * (Zbinom n' n' * (a ^ Z.of_nat n' * b ^ Z.of_nat (n' - n')%nat))) by reflexivity.
    rewrite Hlast.
    assert (Hlast2 :
      Zsum_nat (fun k => Zbinom (S n') (S k) * (a ^ Z.of_nat (S k) * b ^ Z.of_nat (S n' - S k)%nat)) (S n') =
      Zsum_nat (fun k => Zbinom (S n') (S k) * (a ^ Z.of_nat (S k) * b ^ Z.of_nat (S n' - S k)%nat)) n' +
      Zbinom (S n') (S n') * (a ^ Z.of_nat (S n') * b ^ Z.of_nat (S n' - S n')%nat)) by reflexivity.
    rewrite Hlast2.
    assert (Hmid :
      Zsum_nat (fun k => a * (Zbinom n' k * (a ^ Z.of_nat k * b ^ Z.of_nat (n' - k)%nat))) n' +
      Zsum_nat (fun k => b * (Zbinom n' (S k) * (a ^ Z.of_nat (S k) * b ^ Z.of_nat (n' - S k)%nat))) n' =
      Zsum_nat (fun k => Zbinom (S n') (S k) * (a ^ Z.of_nat (S k) * b ^ Z.of_nat (S n' - S k)%nat)) n').
    { rewrite Hadd.
      assert (Hext : forall f g N, (forall k, (k < N)%nat -> f k = g k) -> Zsum_nat f N = Zsum_nat g N).
      { intros f g; induction N as [| m IHm]; intros Hfg; simpl; [reflexivity |].
        rewrite IHm by (intros; apply Hfg; lia); rewrite Hfg by lia; reflexivity. }
      apply Hext; intros k Hk.
      cbn [Zbinom]. replace (S n' - S k)%nat with (n' - k)%nat by lia.
      replace (Z.of_nat (S k)) with (1 + Z.of_nat k) by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia.
      replace (Z.of_nat (n' - k)%nat) with (1 + Z.of_nat (n' - S k)%nat) by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia; ring. }
    assert (Hfirst : b * (Zbinom n' 0 * (a ^ Z.of_nat 0 * b ^ Z.of_nat (n' - 0)%nat)) =
                     Zbinom (S n') 0 * (a ^ Z.of_nat 0 * b ^ Z.of_nat (S n' - 0)%nat)).
    { assert (Hb0 : forall m, Zbinom m 0 = 1) by (intros [| m]; reflexivity).
      rewrite !Hb0, !Nat.sub_0_r.
      replace (Z.of_nat (S n')) with (1 + Z.of_nat n') by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia; ring. }
    assert (Hend : a * (Zbinom n' n' * (a ^ Z.of_nat n' * b ^ Z.of_nat (n' - n')%nat)) =
                   Zbinom (S n') (S n') * (a ^ Z.of_nat (S n') * b ^ Z.of_nat (S n' - S n')%nat)).
    { rewrite !Zbinom_diag, !Nat.sub_diag.
      replace (Z.of_nat (S n')) with (1 + Z.of_nat n') by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia; ring. }
    rewrite <- Hmid, <- Hfirst, <- Hend; ring.
Qed.

Lemma freshman_dream_Z : forall p a,
  Z.prime p -> (a + 1) ^ p mod p = (a ^ p + 1) mod p.
Proof.
  intros p a Hp.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  replace p with (Z.of_nat (Z.to_nat p)) at 1 by lia.
  rewrite Zbinom_expansion.
  assert (Hsplit : forall f N, (1 <= N)%nat ->
    Zsum_nat f (S N) = f O + Zsum_nat (fun k => f (S k)) (N - 1)%nat + f N).
  { intros f [| m] Hm; [lia |].
    replace (S m - 1)%nat with m by lia.
    change (Zsum_nat f (S (S m))) with (Zsum_nat f (S m) + f (S m)).
    f_equal. clear Hm. induction m as [| j IH]; [simpl; ring |].
    change (Zsum_nat f (S (S j))) with (Zsum_nat f (S j) + f (S j)).
    change (Zsum_nat (fun k => f (S k)) (S j)) with (Zsum_nat (fun k => f (S k)) j + f (S j)).
    lia. }
  rewrite Hsplit by lia.
  assert (Hf0 : Zbinom (Z.to_nat p) 0 * (a ^ Z.of_nat 0 * 1 ^ Z.of_nat (Z.to_nat p - 0)%nat) = 1).
  { destruct (Z.to_nat p); cbn [Zbinom Z.of_nat]; rewrite Z.pow_0_r, Z.pow_1_l by lia; ring. }
  assert (Hfn : Zbinom (Z.to_nat p) (Z.to_nat p) * (a ^ Z.of_nat (Z.to_nat p) * 1 ^ Z.of_nat (Z.to_nat p - Z.to_nat p)%nat) = a ^ p).
  { rewrite Zbinom_diag, Nat.sub_diag, Z.pow_0_r, Z2Nat.id by lia; ring. }
  assert (Hmid_div : (p | Zsum_nat (fun k => Zbinom (Z.to_nat p) (S k) *
                                            (a ^ Z.of_nat (S k) * 1 ^ Z.of_nat (Z.to_nat p - S k)%nat))
                                   (Z.to_nat p - 1)%nat)).
  { assert (Hall : forall m, (m <= Z.to_nat p - 1)%nat ->
      (p | Zsum_nat (fun k => Zbinom (Z.to_nat p) (S k) *
                              (a ^ Z.of_nat (S k) * 1 ^ Z.of_nat (Z.to_nat p - S k)%nat)) m)).
    { induction m as [| j IH]; intros Hj; cbn [Zsum_nat].
      - exists 0; ring.
      - apply Z.divide_add_r; [apply IH; lia |].
        apply Z.divide_mul_l. apply Zprime_divide_binom; [exact Hp | lia | lia]. }
    apply Hall; lia. }
  rewrite Hf0, Hfn.
  destruct Hmid_div as [q Hq]; rewrite Hq.
  replace (1 + q * p + a ^ p) with ((a ^ p + 1) + q * p) by ring.
  rewrite Z.mod_add by lia; reflexivity.
Qed.

Lemma fermat_pow_p : forall p a,
  Z.prime p -> a ^ p mod p = a mod p.
Proof.
  intros p a Hp.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  assert (Hnat : forall n : nat, Z.of_nat n ^ p mod p = Z.of_nat n mod p).
  { induction n as [| k IH].
    - cbn [Z.of_nat]; rewrite Z.pow_0_l by lia; reflexivity.
    - replace (Z.of_nat (S k)) with (Z.of_nat k + 1) by lia.
      rewrite freshman_dream_Z by exact Hp.
      rewrite <- Z.add_mod_idemp_l, IH, Z.add_mod_idemp_l by lia; reflexivity. }
  rewrite <- (Z2Nat.id p) at 1 by lia.
  rewrite <- Zpow_mod_eq_pow, <- Zpow_mod_mod_l, Zpow_mod_eq_pow, Z2Nat.id by lia.
  rewrite <- (Z2Nat.id (a mod p)) at 1 by (pose proof (Z.mod_pos_bound a p ltac:(lia)); lia).
  rewrite Hnat, Z2Nat.id by (pose proof (Z.mod_pos_bound a p ltac:(lia)); lia).
  rewrite Z.mod_mod by lia; reflexivity.
Qed.

Theorem fermat_little_Z : forall p a,
  Z.prime p -> a mod p <> 0 ->
  Zpow_mod a (Z.to_nat (p - 1)) p = 1.
Proof.
  intros p a Hp Ha.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  rewrite Zpow_mod_eq_pow by lia.
  rewrite Z2Nat.id by lia.
  assert (Hdiv : (p | a * (a ^ (p - 1) - 1))).
  { replace (a * (a ^ (p - 1) - 1)) with (a ^ p - a)
      by (replace p with (1 + (p - 1)) at 1 by lia; rewrite Z.pow_add_r, Z.pow_1_r by lia; ring).
    apply Z.mod_divide; [lia |].
    rewrite Zminus_mod, fermat_pow_p, Z.sub_diag, Z.mod_0_l by (try exact Hp; lia); reflexivity. }
  destruct (proj1 (Z.divide_prime_mul a (a ^ (p - 1) - 1) p Hp) Hdiv) as [H1 | H2].
  - exfalso; apply Ha; apply Z.mod_divide; [lia | exact H1].
  - destruct H2 as [q Hq].
    replace (a ^ (p - 1)) with (1 + q * p) by lia.
    rewrite Z.mod_add, Z.mod_small by lia; reflexivity.
Qed.

Theorem euler_dichotomy : forall p a,
  Z.prime p -> 2 < p -> a mod p <> 0 ->
  let r := Zpow_mod a (Z.to_nat ((p - 1) / 2)) p in
  r = 1 \/ r = p - 1.
Proof.
  intros p a Hp Hp2 Ha r.
  assert (Hodd : p mod 2 = 1).
  { pose proof (Z.mod_pos_bound p 2 ltac:(lia)).
    destruct (Z.eq_dec (p mod 2) 0) as [H0 | H1]; [| lia].
    exfalso. destruct Hp as [_ Hrel].
    exact (Hrel 2 ltac:(lia) (proj1 (Z.mod_divide p 2 ltac:(lia)) H0)). }
  assert (H2e : (Z.to_nat ((p - 1) / 2) + Z.to_nat ((p - 1) / 2))%nat = Z.to_nat (p - 1)).
  { pose proof (Z.div_mod (p - 1) 2 ltac:(lia)).
    assert (Hm0 : (p - 1) mod 2 = 0) by (rewrite Zminus_mod, Hodd; reflexivity).
    lia. }
  assert (Hr2 : (r * r) mod p = 1).
  { unfold r. rewrite <- Zpow_mod_add, H2e by lia.
    exact (fermat_little_Z p a Hp Ha). }
  assert (Hdiv : (p | (r - 1) * (r + 1))).
  { apply Z.mod_divide; [lia |].
    replace ((r - 1) * (r + 1)) with (r * r - 1) by ring.
    rewrite Zminus_mod, Hr2, (Z.mod_small 1 p ltac:(lia)), Z.sub_diag, Z.mod_0_l by lia; reflexivity. }
  pose proof (Zpow_mod_range a (Z.to_nat ((p - 1) / 2)) p ltac:(lia)) as Hr_rng.
  fold r in Hr_rng.
  destruct (proj1 (Z.divide_prime_mul (r - 1) (r + 1) p Hp) Hdiv) as [[q Hq] | [q Hq]].
  - left. assert (Hq3 : q <= -1 \/ q = 0 \/ 1 <= q) by lia; destruct Hq3 as [|[|]]; nia.
  - right. assert (Hq3 : q <= 0 \/ q = 1 \/ 2 <= q) by lia; destruct Hq3 as [|[|]]; nia.
Qed.

(** ========================================================================= *)
(** 3. PURE 1D QUADRATIC LEGENDRE AXIS `qleg p n in {-1, 0, 1}`               *)
(** ========================================================================= *)

Definition qleg (p n : Z) : Z :=
  let r := Zpow_mod n (Z.to_nat ((p - 1) / 2)) p in
  if Z.eqb (n mod p) 0 then 0
  else if Z.eqb r 1 then 1
  else if Z.eqb r (p - 1) then -1
  else 0.

Theorem qleg_range : forall p n,
  qleg p n = -1 \/ qleg p n = 0 \/ qleg p n = 1.
Proof.
  intros p n. unfold qleg.
  destruct (n mod p =? 0); [right; left; reflexivity |].
  destruct (Zpow_mod n (Z.to_nat ((p - 1) / 2)) p =? 1); [right; right; reflexivity |].
  destruct (Zpow_mod n (Z.to_nat ((p - 1) / 2)) p =? p - 1); [left; reflexivity | right; left; reflexivity].
Qed.

Theorem qleg_0 : forall p, 0 < p -> qleg p 0 = 0.
Proof.
  intros p Hp. unfold qleg. rewrite Z.mod_0_l by lia; reflexivity.
Qed.

Theorem qleg_1 : forall p, 2 < p -> qleg p 1 = 1.
Proof.
  intros p Hp. unfold qleg.
  rewrite Z.mod_small, Zpow_mod_1 by lia; reflexivity.
Qed.

Theorem qleg_mod : forall p n, 0 < p -> qleg p (n mod p) = qleg p n.
Proof.
  intros p n Hp. unfold qleg.
  rewrite Z.mod_mod, Zpow_mod_mod_l by lia; reflexivity.
Qed.

Theorem qleg_per : forall p n, 0 < p -> qleg p (n + p) = qleg p n.
Proof.
  intros p n Hp. rewrite <- (qleg_mod p (n + p) Hp), <- (qleg_mod p n Hp).
  replace (n + p) with (n + 1 * p) by ring.
  rewrite Z.mod_add by lia; reflexivity.
Qed.

Theorem qleg_mul : forall p a b,
  Z.prime p -> 2 < p ->
  qleg p (a * b) = qleg p a * qleg p b.
Proof.
  intros p a b Hp Hp2.
  destruct (Z.eq_dec (a mod p) 0) as [Ha0 | Han].
  - assert (Hab0 : (a * b) mod p = 0) by (rewrite Z.mul_mod, Ha0, Z.mul_0_l, Z.mod_0_l by lia; reflexivity).
    unfold qleg; rewrite Hab0, Ha0; simpl; ring.
  - destruct (Z.eq_dec (b mod p) 0) as [Hb0 | Hbn].
    + assert (Hab0 : (a * b) mod p = 0) by (rewrite Z.mul_mod, Hb0, Z.mul_0_r, Z.mod_0_l by lia; reflexivity).
      unfold qleg; rewrite Hab0, Hb0; simpl; ring.
    + assert (Habn : (a * b) mod p <> 0).
      { intros H0. apply Z.mod_divide in H0; [| lia].
        destruct (proj1 (Z.divide_prime_mul a b p Hp) H0) as [H1 | H2].
        - apply Han; apply Z.mod_divide; [lia | exact H1].
        - apply Hbn; apply Z.mod_divide; [lia | exact H2]. }
      pose proof (euler_dichotomy p a Hp Hp2 Han) as Hda.
      pose proof (euler_dichotomy p b Hp Hp2 Hbn) as Hdb.
      set (ra := Zpow_mod a (Z.to_nat ((p - 1) / 2)) p) in *.
      set (rb := Zpow_mod b (Z.to_nat ((p - 1) / 2)) p) in *.
      unfold qleg.
      rewrite Zpow_mod_mul by lia. fold ra rb.
      destruct (Z.eqb_spec ((a * b) mod p) 0); [contradiction |].
      destruct (Z.eqb_spec (a mod p) 0); [contradiction |].
      destruct (Z.eqb_spec (b mod p) 0); [contradiction |].
      destruct Hda as [Ha1 | Ham], Hdb as [Hb1 | Hbm]; rewrite Ha1, Hb1 || rewrite Ha1, Hbm || rewrite Ham, Hb1 || rewrite Ham, Hbm.
      * rewrite Z.mul_1_r, Z.mod_small by lia.
        rewrite !Z.eqb_refl; reflexivity.
      * rewrite Z.mul_1_l, Z.mod_small by lia.
        destruct (Z.eqb_spec (p - 1) 1); [lia | rewrite !Z.eqb_refl; reflexivity].
      * rewrite Z.mul_1_r, Z.mod_small by lia.
        destruct (Z.eqb_spec (p - 1) 1); [lia | rewrite !Z.eqb_refl; reflexivity].
      * replace ((p - 1) * (p - 1)) with (1 + (p - 2) * p) by ring.
        rewrite Z.mod_add, Z.mod_small by lia.
        destruct (Z.eqb_spec (p - 1) 1); [lia | rewrite !Z.eqb_refl; reflexivity].
Qed.

Theorem qleg_sq_pos : forall p a,
  Z.prime p -> 2 < p -> a mod p <> 0 -> qleg p (a * a) = 1.
Proof.
  intros p a Hp Hp2 Ha.
  rewrite qleg_mul by assumption.
  pose proof (euler_dichotomy p a Hp Hp2 Ha) as Hd.
  unfold qleg.
  destruct (Z.eqb_spec (a mod p) 0); [contradiction |].
  destruct Hd as [-> | ->].
  - rewrite Z.eqb_refl; ring.
  - destruct (Z.eqb_spec (p - 1) 1); [lia | rewrite Z.eqb_refl; ring].
Qed.

(** Sign-mirror law at `-1`: `qleg p (-1) = +1` for `p = 1 mod 4`, `-1` for `p = 3 mod 4`. *)
Theorem qleg_neg_one : forall p,
  Z.prime p -> 2 < p ->
  qleg p (- 1) = if Z.even ((p - 1) / 2) then 1 else - 1.
Proof.
  intros p Hp Hp2.
  assert (Hm1 : (- 1) mod p = p - 1).
  { replace (- 1) with ((p - 1) + (- 1) * p) by ring.
    rewrite Z.mod_add, Z.mod_small by lia; reflexivity. }
  assert (Hpow : forall k, Zpow_mod (- 1) k p = if Nat.even k then 1 else p - 1).
  { induction k as [| k' IH]; [cbn [Zpow_mod Nat.even]; apply Z.mod_small; lia |].
    cbn [Zpow_mod]; rewrite Nat.even_succ, <- Nat.negb_even, IH.
    destruct (Nat.even k'); cbn [negb].
    - rewrite Z.mul_1_r; exact Hm1.
    - replace (- 1 * (p - 1)) with (1 + (- 1) * p) by ring.
      rewrite Z.mod_add, Z.mod_small by lia; reflexivity. }
  unfold qleg. rewrite Hm1, Hpow.
  destruct (Z.eqb_spec (p - 1) 0); [lia |].
  assert (Hev_eq : Nat.even (Z.to_nat ((p - 1) / 2)) = Z.even ((p - 1) / 2)).
  { rewrite <- Z2Nat.id with (n := (p - 1) / 2) at 2 by (apply Z.div_pos; lia).
    destruct (Nat.even (Z.to_nat ((p - 1) / 2))) eqn:E;
      [symmetry; apply Z.even_spec | symmetry; apply Bool.not_true_iff_false; intros H; apply Z.even_spec in H].
    - apply Nat.even_spec in E; destruct E as [k Hk]; exists (Z.of_nat k); lia.
    - destruct H as [k Hk].
      assert (He : Nat.Even (Z.to_nat ((p - 1) / 2))) by (exists (Z.to_nat k); lia).
      apply Nat.even_spec in He. congruence. }
  rewrite Hev_eq. destruct (Z.even ((p - 1) / 2)).
  - rewrite Z.eqb_refl; reflexivity.
  - destruct (Z.eqb_spec (p - 1) 1); [lia | rewrite Z.eqb_refl; reflexivity].
Qed.
