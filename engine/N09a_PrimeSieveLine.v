(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N09a_PrimeSieveLine.v — Pure 1D Decidable Prime Sieve, Euclid Coprimality,
 *   and Radial-Decay Tail Vanishing on [N09_RadialDecayLine].
 *
 *  Built strictly on [Stdlib] + [N09_RadialDecayLine] (ZERO P* imports, zero
 *  [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]):
 *    1. Decidable primality [is_prime_natb], [is_prime_natb_iff_Zprime],
 *       [primes_up_to], [exists_prime_divisor], and [PrimeDescList].
 *    2. Sieve predicate [not_div_by_list] and Euclid's lemma step
 *       [not_div_by_list_mul_prime].
 *    3. Radial-decay tail bound [Rsum_nat_tail_le_limit] & vanishing
 *       [Rsum_nat_tail_cv_0].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Bool List ZArith Znumtheory Lia Reals Lra Rseries SeqProp.
From SBP Require Import N09_RadialDecayLine.

Import ListNotations.

(** ========================================================================= *)
(** 1. DECIDABLE PRIMALITY & `primes_up_to P`                                 *)
(** ========================================================================= *)

Fixpoint has_divisor_below (n d : nat) : bool :=
  match d with
  | O => false
  | S d' =>
      if (2 <=? S d')%nat then
        if ((n mod S d') =? 0)%nat then true
        else has_divisor_below n d'
      else false
  end.

Definition is_prime_natb (n : nat) : bool :=
  (2 <=? n)%nat && negb (has_divisor_below n (n - 1)).

Lemma has_divisor_below_spec : forall n d,
  has_divisor_below n d = true <->
  exists k, (2 <= k <= d)%nat /\ (n mod k = 0)%nat.
Proof.
  intros n. induction d as [| d' IH]; cbn [has_divisor_below].
  - split; [discriminate | intros [k [Hk _]]; lia].
  - destruct (Nat.leb_spec 2 (S d')) as [H2 | H2].
    + destruct (Nat.eqb_spec (n mod S d') 0) as [Hm | Hm].
      * split; [intros _; exists (S d'); split; [lia | exact Hm] | intros _; reflexivity].
      * rewrite IH. split.
        -- intros [k [Hk Hkm]]. exists k; split; [lia | exact Hkm].
        -- intros [k [Hk Hkm]]. exists k.
           assert (k <> S d') by (intros ->; contradiction).
           split; [lia | exact Hkm].
    + split; [discriminate | intros [k [Hk _]]; lia].
Qed.

Lemma has_divisor_below_false_spec : forall n d,
  has_divisor_below n d = false <->
  forall k, (2 <= k <= d)%nat -> (n mod k <> 0)%nat.
Proof.
  intros n d. split.
  - intros Hf k Hk Hm.
    assert (Ht : has_divisor_below n d = true)
      by (apply has_divisor_below_spec; exists k; split; assumption).
    congruence.
  - intros Hall. destruct (has_divisor_below n d) eqn:Heq; [| reflexivity].
    apply has_divisor_below_spec in Heq. destruct Heq as [k [Hk Hm]].
    exfalso. exact (Hall k Hk Hm).
Qed.

Lemma nat_mod_0_iff_Zdivide : forall n k,
  (1 <= k)%nat ->
  ((n mod k = 0)%nat <-> (Z.of_nat k | Z.of_nat n)%Z).
Proof.
  intros n k Hk. split.
  - intros Hm.
    pose proof (Nat.div_mod n k ltac:(lia)) as Hdm.
    rewrite Hm, Nat.add_0_r in Hdm.
    exists (Z.of_nat (n / k)). lia.
  - intros [q Hq].
    assert (Hq0 : (0 <= q)%Z) by nia.
    replace n with (k * Z.to_nat q)%nat by lia.
    rewrite Nat.mul_comm. apply Nat.Div0.mod_mul.
Qed.

Theorem is_prime_natb_iff_Zprime : forall n,
  is_prime_natb n = true <-> Z.prime (Z.of_nat n).
Proof.
  intros n. unfold is_prime_natb. rewrite andb_true_iff, negb_true_iff, Nat.leb_le.
  rewrite has_divisor_below_false_spec. split.
  - intros [Hn Hnd].
    constructor; [lia |].
    intros a [Ha1 Ha2] Hdiv.
    set (k := Z.to_nat a).
    assert (Hk_rng : (2 <= k <= n - 1)%nat) by (unfold k; lia).
    assert (Hk_div : (Z.of_nat k | Z.of_nat n)%Z)
      by (unfold k; rewrite Z2Nat.id by lia; exact Hdiv).
    apply (nat_mod_0_iff_Zdivide n k ltac:(lia)) in Hk_div.
    exact (Hnd k Hk_rng Hk_div).
  - intros Hp.
    pose proof (Z.prime_ge_2 _ Hp) as Hge2.
    split; [lia |].
    intros k Hk Hm.
    apply (nat_mod_0_iff_Zdivide n k ltac:(lia)) in Hm.
    destruct Hp as [_ Hndiv].
    exact (Hndiv (Z.of_nat k) ltac:(lia) Hm).
Qed.

(** Every integer `n >= 2` has a prime divisor `p <= n`. *)
Theorem exists_prime_divisor : forall n,
  (2 <= n)%nat ->
  exists p, is_prime_natb p = true /\ (p <= n)%nat /\ (n mod p = 0)%nat.
Proof.
  intros n. induction n as [n IH] using lt_wf_ind. intros Hn.
  destruct (is_prime_natb n) eqn:Hp.
  - exists n. repeat split; [exact Hp | lia | apply Nat.Div0.mod_same].
  - unfold is_prime_natb in Hp.
    rewrite (proj2 (Nat.leb_le 2 n) Hn) in Hp. cbn [andb] in Hp.
    rewrite negb_false_iff in Hp.
    apply has_divisor_below_spec in Hp. destruct Hp as [k [Hk Hkm]].
    destruct (IH k ltac:(lia) ltac:(lia)) as [p [Hp1 [Hp2 Hpm]]].
    exists p. repeat split; [exact Hp1 | lia |].
    apply (nat_mod_0_iff_Zdivide n p).
    + apply is_prime_natb_iff_Zprime in Hp1. pose proof (Z.prime_ge_2 _ Hp1). lia.
    + apply (nat_mod_0_iff_Zdivide k p) in Hpm;
        [| apply is_prime_natb_iff_Zprime in Hp1; pose proof (Z.prime_ge_2 _ Hp1); lia].
      apply (nat_mod_0_iff_Zdivide n k ltac:(lia)) in Hkm.
      eapply Z.divide_trans; eassumption.
Qed.

(** List of all primes `<= P` in strictly decreasing order. *)
Fixpoint primes_up_to (P : nat) : list nat :=
  match P with
  | O => []
  | S P' =>
      if is_prime_natb (S P') then S P' :: primes_up_to P'
      else primes_up_to P'
  end.

Lemma In_primes_up_to : forall P p,
  In p (primes_up_to P) <-> is_prime_natb p = true /\ (p <= P)%nat.
Proof.
  induction P as [| P' IH]; intros p; simpl.
  - split; [contradiction | intros [Hp Hle]; assert (p = O) by lia; subst; discriminate].
  - destruct (is_prime_natb (S P')) eqn:Hsp; simpl; rewrite IH.
    + split.
      * intros [<- | [Hp Hle]]; [split; [exact Hsp | lia] | split; [exact Hp | lia]].
      * intros [Hp Hle]. destruct (Nat.eq_dec p (S P')) as [-> | Hne];
          [left; reflexivity | right; split; [exact Hp | lia]].
    + split.
      * intros [Hp Hle]; split; [exact Hp | lia].
      * intros [Hp Hle]. split; [exact Hp |].
        assert (p <> S P') by (intros ->; congruence). lia.
Qed.

(** Structural invariant of `primes_up_to P`: every element is prime, and
    every head is strictly greater than every element in its tail. *)
Inductive PrimeDescList : list nat -> Prop :=
| PDL_nil : PrimeDescList []
| PDL_cons : forall p ps,
    is_prime_natb p = true ->
    (forall q, In q ps -> (q < p)%nat) ->
    PrimeDescList ps ->
    PrimeDescList (p :: ps).

Theorem primes_up_to_PrimeDescList : forall P,
  PrimeDescList (primes_up_to P).
Proof.
  induction P as [| P' IH]; simpl.
  - constructor.
  - destruct (is_prime_natb (S P')) eqn:Hsp; [| exact IH].
    constructor; [exact Hsp | | exact IH].
    intros q Hq. apply In_primes_up_to in Hq. lia.
Qed.

(** ========================================================================= *)
(** 2. SIEVE PREDICATE `not_div_by_list` & EUCLID'S LEMMA STEP                *)
(** ========================================================================= *)

Fixpoint not_div_by_list (ps : list nat) (n : nat) : bool :=
  match ps with
  | [] => true
  | p :: rest => negb ((n mod p) =? 0)%nat && not_div_by_list rest n
  end.

Lemma not_div_by_list_true_iff : forall ps n,
  not_div_by_list ps n = true <-> forall p, In p ps -> (n mod p <> 0)%nat.
Proof.
  induction ps as [| p rest IH]; intros n; simpl.
  - split; [intros _ ? [] | intros _; reflexivity].
  - rewrite andb_true_iff, negb_true_iff, Nat.eqb_neq, IH.
    split.
    + intros [Hp Hrest] q [<- | Hq]; [exact Hp | exact (Hrest q Hq)].
    + intros Hall. split; [apply Hall; left; reflexivity | intros q Hq; apply Hall; right; exact Hq].
Qed.

Lemma not_div_by_list_1 : forall ps,
  PrimeDescList ps -> not_div_by_list ps 1 = true.
Proof.
  intros ps Hps. apply not_div_by_list_true_iff.
  induction Hps as [| p rest Hp _ _ IH]; intros q Hq.
  - contradiction.
  - destruct Hq as [<- | Hq].
    + apply is_prime_natb_iff_Zprime in Hp. pose proof (Z.prime_ge_2 _ Hp).
      rewrite Nat.mod_small by lia. lia.
    + exact (IH q Hq).
Qed.

Lemma not_div_by_list_primes_up_to_false : forall P n,
  (2 <= n <= P)%nat -> not_div_by_list (primes_up_to P) n = false.
Proof.
  intros P n Hn.
  destruct (exists_prime_divisor n ltac:(lia)) as [p [Hp1 [Hp2 Hpm]]].
  destruct (not_div_by_list (primes_up_to P) n) eqn:Heq; [| reflexivity].
  pose proof (proj1 (not_div_by_list_true_iff _ _) Heq) as Heq'.
  exfalso. apply (Heq' p); [apply In_primes_up_to; split; [exact Hp1 | lia] | exact Hpm].
Qed.

(** Euclid's lemma step: if `p` is prime and every `q in ps` is a smaller prime
    (`q < p`), then `q | p * m <-> q | m`, so `not_div_by_list ps (p * m) = not_div_by_list ps m`. *)
Theorem not_div_by_list_mul_prime : forall p ps m,
  is_prime_natb p = true ->
  PrimeDescList ps ->
  (forall q, In q ps -> (q < p)%nat) ->
  not_div_by_list ps (p * m) = not_div_by_list ps m.
Proof.
  intros p ps m Hp Hps.
  apply is_prime_natb_iff_Zprime in Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  induction Hps as [| q rest Hq _ _ IH]; intros Hlt; simpl; [reflexivity |].
  rewrite IH by (intros r Hr; apply Hlt; right; exact Hr).
  f_equal. f_equal.
  assert (Hqp : (q < p)%nat) by (apply Hlt; left; reflexivity).
  apply is_prime_natb_iff_Zprime in Hq.
  pose proof (Z.prime_ge_2 _ Hq) as Hq2.
  destruct (Nat.eqb_spec (m mod q) 0) as [Hm0 | Hmn0].
  - apply Nat.eqb_eq.
    apply (nat_mod_0_iff_Zdivide m q ltac:(lia)) in Hm0.
    apply (nat_mod_0_iff_Zdivide (p * m) q ltac:(lia)).
    rewrite Nat2Z.inj_mul. apply Z.divide_mul_r; exact Hm0.
  - apply Nat.eqb_neq. intros Hpm0.
    apply (nat_mod_0_iff_Zdivide (p * m) q ltac:(lia)) in Hpm0.
    rewrite Nat2Z.inj_mul in Hpm0.
    assert (Hgcd : Z.gcd (Z.of_nat q) (Z.of_nat p) = 1%Z).
    { set (g := Z.gcd (Z.of_nat q) (Z.of_nat p)).
      assert (Hg_div_q : (g | Z.of_nat q)%Z) by apply Z.gcd_divide_l.
      assert (Hg_div_p : (g | Z.of_nat p)%Z) by apply Z.gcd_divide_r.
      assert (Hg_pos : (1 <= g)%Z).
      { pose proof (Z.gcd_nonneg (Z.of_nat q) (Z.of_nat p)).
        assert (Hg0 : g <> 0%Z) by (intros H0; apply Z.gcd_eq_0_r in H0; lia).
        lia. }
      assert (Hg_le_q : (g <= Z.of_nat q)%Z) by (apply Z.divide_pos_le; [lia | exact Hg_div_q]).
      destruct (Z.eq_dec g 1%Z) as [Heq | Hne]; [exact Heq |].
      destruct Hp as [_ Hndiv]. exfalso. exact (Hndiv g ltac:(lia) Hg_div_p). }
    pose proof (Z.gauss (Z.of_nat q) (Z.of_nat p) (Z.of_nat m) Hpm0 Hgcd) as Hqm_div.
    apply (nat_mod_0_iff_Zdivide m q ltac:(lia)) in Hqm_div. contradiction.
Qed.

(** ========================================================================= *)
(** 3. RADIAL-DECAY TAIL VANISHING (`1 < sg`)                                 *)
(** ========================================================================= *)

Open Scope R_scope.

Lemma Rsum_nat_tail_le_limit : forall (a : nat -> R) La P N,
  (forall k, 0 <= a k) ->
  Un_cv (Rsum_nat a) La ->
  (P <= N)%nat ->
  Rsum_nat a N - Rsum_nat a P <= La - Rsum_nat a P.
Proof.
  intros a La P N Ha HLa HPN.
  assert (Hle : Rsum_nat a N <= La).
  { destruct (Rle_lt_dec (Rsum_nat a N) La) as [H | Hgt]; [exact H |].
    exfalso.
    set (eps := (Rsum_nat a N - La) / 2).
    assert (Heps : 0 < eps) by (unfold eps; lra).
    destruct (HLa eps Heps) as [M HM].
    set (K := Nat.max N M).
    pose proof (Rsum_nat_mono a N K Ha ltac:(unfold K; lia)) as Hmono.
    pose proof (HM K ltac:(unfold K; lia)) as HK.
    unfold R_dist in HK. apply Rabs_def2 in HK. unfold eps in HK. lra. }
  lra.
Qed.

Lemma Rsum_nat_tail_cv_0 : forall (a : nat -> R) La,
  (forall k, 0 <= a k) ->
  Un_cv (Rsum_nat a) La ->
  Un_cv (fun P => La - Rsum_nat a P) 0.
Proof.
  intros a La Ha HLa eps Heps.
  destruct (HLa eps Heps) as [N HN].
  exists N. intros P HP.
  specialize (HN P HP). unfold R_dist in *.
  rewrite Rminus_0_r, Rabs_minus_sym. exact HN.
Qed.
