(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116o_ClassicalIntegerOpenProblems.v — Six Classical Open Integer Problems:
 *   1. Legendre's Conjecture (prime between n^2 and (n+1)^2) + n = 1..10 & P03e
 *   2. Odd Perfect Numbers (sigma(n) = 2n, Euclid even perfect theorem, no prime perfect)
 *   3. Erdos-Straus Conjecture (4/n = 1/x + 1/y + 1/z, full congruence closure except 1 mod 24)
 *   4. Brocard's Problem (n! + 1 = m^2, Brown witnesses 4, 5, 7 & small exclusions)
 *   5. Mersenne Primes Infinitude (2^p - 1 prime -> p prime, composite 2^11 - 1)
 *   6. Landau's 4th Problem (primes n^2 + 1, even/mod-4/mod-3 laws, P02b cylinder polyhedron)
 *
 *  Composes:
 *    - N14_DivisorConvLine        (`divisors`, `divisors_NoDup`, `in_divisors_iff`,
 *                                  `nat_prime_divide_mul`, `nat_prime_divide_pow`)
 *    - N15_VonMangoldtLine        (`spf`, `spf_spec`)
 *    - P02b_PrimePositionCylinder (`pp_rho`, `pp_mul_is_add`, `pp_strictly_ordered`)
 *    - P03d_PrimeKuttakaCF        (`is_prime_b_Zprime`)
 *    - P03e_HalfSpacePolyhedron   (`HalfSpace`, `mk_halfspace`, `in_polyhedron`)
 *    - P109_ABC                   (`abc_triple`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Permutation Lia Reals Lra.
From SBP Require Import N14_DivisorConvLine N15_VonMangoldtLine
                        P02b_PrimePositionCylinder P03d_PrimeKuttakaCF
                        P03e_HalfSpacePolyhedron P109_ABC.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. LEGENDRE'S CONJECTURE (PRIME BETWEEN n^2 AND (n + 1)^2)                *)
(** ========================================================================= *)

Definition legendre_at (n : nat) : Prop :=
  exists p : nat, (n * n < p /\ p < (n + 1) * (n + 1))%nat /\ Z.prime (Z.of_nat p).

Definition legendre_conjecture : Prop :=
  forall n : nat, (1 <= n)%nat -> legendre_at n.

Theorem legendre_small_cases_to_10 :
  legendre_at 1%nat /\ legendre_at 2%nat /\ legendre_at 3%nat /\
  legendre_at 4%nat /\ legendre_at 5%nat /\ legendre_at 6%nat /\
  legendre_at 7%nat /\ legendre_at 8%nat /\ legendre_at 9%nat /\
  legendre_at 10%nat.
Proof.
  repeat split;
    [ exists 2%nat;   split; [lia | exact (is_prime_b_Zprime 2%nat eq_refl)]
    | exists 5%nat;   split; [lia | exact (is_prime_b_Zprime 5%nat eq_refl)]
    | exists 11%nat;  split; [lia | exact (is_prime_b_Zprime 11%nat eq_refl)]
    | exists 17%nat;  split; [lia | exact (is_prime_b_Zprime 17%nat eq_refl)]
    | exists 29%nat;  split; [lia | exact (is_prime_b_Zprime 29%nat eq_refl)]
    | exists 37%nat;  split; [lia | exact (is_prime_b_Zprime 37%nat eq_refl)]
    | exists 53%nat;  split; [lia | exact (is_prime_b_Zprime 53%nat eq_refl)]
    | exists 67%nat;  split; [lia | exact (is_prime_b_Zprime 67%nat eq_refl)]
    | exists 83%nat;  split; [lia | exact (is_prime_b_Zprime 83%nat eq_refl)]
    | exists 101%nat; split; [lia | exact (is_prime_b_Zprime 101%nat eq_refl)] ].
Qed.

Theorem legendre_interval_width : forall n : nat,
  ((n + 1) * (n + 1) - n * n = 2 * n + 1)%nat.
Proof.
  intros n. lia.
Qed.

Theorem legendre_implies_bertrand_square :
  legendre_conjecture ->
  forall n : nat, (1 <= n)%nat ->
    exists p : nat, (n * n < p /\ p < 4 * n * n)%nat /\ Z.prime (Z.of_nat p).
Proof.
  intros Hleg n Hn.
  destruct (Hleg n Hn) as [p [[Hlo Hhi] Hp]].
  exists p. split; [| exact Hp].
  split; [exact Hlo | nia].
Qed.

Definition legendre_gap_polyhedron (n p : nat) : list HalfSpace :=
  [ mk_halfspace [-1] (- INR p);
    mk_halfspace [1] (INR p);
    mk_halfspace [-1] (- INR (n * n));
    mk_halfspace [1] (INR ((n + 1) * (n + 1))) ].

Theorem legendre_gap_polyhedron_feasible_iff : forall n p : nat,
  (exists u : R, in_polyhedron (legendre_gap_polyhedron n p) [u]) <->
  (INR (n * n) <= INR p /\ INR p <= INR ((n + 1) * (n + 1))).
Proof.
  intros n p. unfold legendre_gap_polyhedron, in_polyhedron. split.
  - intros [u Hp].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros [Hlo Hhi]. exists (INR p).
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.

(** ========================================================================= *)
(** 2. ODD PERFECT NUMBERS & EUCLID'S EVEN PERFECT THEOREM                    *)
(** ========================================================================= *)

Definition sigma_sum (n : nat) : nat :=
  fold_right Nat.add 0%nat (divisors n).

Definition is_perfect (n : nat) : Prop :=
  (1 <= n)%nat /\ sigma_sum n = (2 * n)%nat.

Definition no_odd_perfect_conjecture : Prop :=
  forall n : nat, is_perfect n -> Nat.even n = true.

Theorem even_perfect_6_and_28 :
  is_perfect 6%nat /\ is_perfect 28%nat.
Proof.
  unfold is_perfect, sigma_sum. split; split; try lia; reflexivity.
Qed.

Lemma nat_sum_app : forall l1 l2 : list nat,
  fold_right Nat.add 0%nat (l1 ++ l2) =
  (fold_right Nat.add 0%nat l1 + fold_right Nat.add 0%nat l2)%nat.
Proof.
  induction l1 as [| x xs IH]; intros l2; cbn [app fold_right]; [lia | rewrite IH; lia].
Qed.

Lemma nat_sum_perm : forall l1 l2 : list nat,
  Permutation l1 l2 ->
  fold_right Nat.add 0%nat l1 = fold_right Nat.add 0%nat l2.
Proof.
  intros l1 l2 H. induction H; cbn [fold_right]; lia.
Qed.

Theorem sigma_prime_eq : forall p : nat,
  Z.prime (Z.of_nat p) -> sigma_sum p = (p + 1)%nat.
Proof.
  intros p Hp. pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hperm : Permutation (divisors p) [1%nat; p]).
  { apply NoDup_Permutation; [apply divisors_NoDup | |].
    - constructor; [intros Hin; cbn [In] in Hin; destruct Hin as [Hp1 | []]; lia | constructor; [intros [] | constructor]].
    - intros d. rewrite (in_divisors_iff p d ltac:(lia)). cbn [In]. split.
      + intros [Hd Hdiv].
        assert (Hz : (1 <= Z.of_nat d < Z.of_nat p \/ Z.of_nat d = Z.of_nat p)%Z)
          by (pose proof (Nat.divide_pos_le d p ltac:(lia) Hdiv); lia).
        destruct Hz as [Hlt | Heq]; [| right; lia].
        destruct (Nat.eq_dec d 1) as [-> | Hne1]; [left; reflexivity |].
        exfalso. destruct Hdiv as [q Hq].
        destruct Hp as [_ Hndiv]. apply (Hndiv (Z.of_nat d) ltac:(lia)).
        exists (Z.of_nat q). nia.
      + intros [<- | [<- | []]]; [split; [lia | apply Nat.divide_1_l] | split; [lia | apply Nat.divide_refl]]. }
  unfold sigma_sum. rewrite (nat_sum_perm _ _ Hperm). cbn [fold_right]. lia.
Qed.

Theorem prime_not_perfect : forall p : nat,
  Z.prime (Z.of_nat p) -> ~ is_perfect p.
Proof.
  intros p Hp [_ Hsig]. rewrite (sigma_prime_eq p Hp) in Hsig.
  pose proof (Z.prime_ge_2 _ Hp). lia.
Qed.

Lemma pow2_seq_sum : forall k : nat,
  fold_right Nat.add 0%nat (map (Nat.pow 2) (seq 0%nat (S k))) = (2 ^ S k - 1)%nat.
Proof.
  induction k as [| k' IH].
  - reflexivity.
  - replace (S (S k')) with (S k' + 1)%nat by lia.
    rewrite seq_app, map_app, nat_sum_app, IH.
    cbn [seq map fold_right]. rewrite Nat.add_0_r, Nat.add_0_l.
    replace (S k' + 1)%nat with (S (S k')) by lia. cbn [Nat.pow].
    assert (Hp1 : (1 <= 2 ^ S k')%nat) by (pose proof (Nat.pow_nonzero 2 (S k') ltac:(lia)); lia).
    lia.
Qed.

Lemma NoDup_map_inj_o : forall {A B : Type} (f : A -> B) (l : list A),
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hinj Hnd. induction Hnd as [| x xs Hnin _ IH]; cbn [map]; [constructor |].
  constructor; [| exact IH].
  intros Hin. apply in_map_iff in Hin as [y [Hyx Hys]]. apply Hinj in Hyx. subst. exact (Hnin Hys).
Qed.

Theorem euclid_even_perfect : forall k : nat,
  (1 <= k)%nat ->
  Z.prime (Z.of_nat (2 ^ S k - 1)%nat) ->
  is_perfect (2 ^ k * (2 ^ S k - 1)%nat)%nat.
Proof.
  intros k Hk Hq.
  set (q := (2 ^ S k - 1)%nat). fold q in Hq.
  pose proof (Z.prime_ge_2 _ Hq) as Hq2.
  assert (Hq_ge3 : (3 <= q)%nat) by (unfold q; destruct k as [| k']; [lia | cbn [Nat.pow]; pose proof (Nat.pow_nonzero 2 k' ltac:(lia)); nia]).
  assert (H2p : Z.prime (Z.of_nat 2)) by (exact (is_prime_b_Zprime 2%nat eq_refl)).
  assert (Hpow2_pos : (1 <= 2 ^ k)%nat) by (pose proof (Nat.pow_nonzero 2 k ltac:(lia)); lia).
  assert (Hn_pos : (1 <= 2 ^ k * q)%nat) by nia.
  set (l1 := map (Nat.pow 2) (seq 0%nat (S k))).
  set (l2 := map (fun j => (2 ^ j * q)%nat) (seq 0%nat (S k))).
  assert (Hpow2_inj : forall x y, (2 ^ x = 2 ^ y -> x = y)%nat).
  { intros x y Hxy. destruct (Nat.lt_total x y) as [Hlt | [-> | Hgt]]; [| reflexivity |].
    - pose proof (Nat.pow_lt_mono_r 2 x y ltac:(lia) Hlt). lia.
    - pose proof (Nat.pow_lt_mono_r 2 y x ltac:(lia) Hgt). lia. }
  assert (Hnd1 : NoDup l1) by (apply NoDup_map_inj_o; [exact Hpow2_inj | apply seq_NoDup]).
  assert (Hnd2 : NoDup l2) by (apply NoDup_map_inj_o; [intros x y Hxy; apply Hpow2_inj; nia | apply seq_NoDup]).
  assert (Hq_ndiv_pow2 : forall j, ~ Nat.divide q (2 ^ j)%nat).
  { intros j Hdiv.
    destruct (nat_prime_divide_pow 2 j q H2p ltac:(lia) Hdiv) as [m [_ Hm]].
    destruct m as [| m']; cbn [Nat.pow] in Hm; [lia |].
    destruct Hq as [_ Hndiv]. apply (Hndiv 2%Z ltac:(lia)).
    exists (Z.of_nat (2 ^ m')). rewrite Hm. nia. }
  assert (Hdisj : forall x, In x l1 -> ~ In x l2).
  { intros x Hx1 Hx2.
    apply in_map_iff in Hx1 as [j1 [<- _]].
    apply in_map_iff in Hx2 as [j2 [Heq _]].
    apply (Hq_ndiv_pow2 j1). exists (2 ^ j2)%nat. lia. }
  assert (Hnd_app : NoDup (l1 ++ l2)).
  { apply NoDup_app; [exact Hnd1 | exact Hnd2 | exact Hdisj]. }
  assert (Hperm : Permutation (divisors (2 ^ k * q)%nat) (l1 ++ l2)).
  { apply NoDup_Permutation; [apply divisors_NoDup | exact Hnd_app |].
    intros d. rewrite (in_divisors_iff _ d Hn_pos), in_app_iff. split.
    - intros [Hd1 Hdiv].
      destruct (Nat.eq_dec (d mod q) 0) as [Hmod0 | Hmodn].
      + right. apply (Nat.Lcm0.mod_divide d q) in Hmod0 as [c Hc].
        assert (Hc1 : (1 <= c)%nat) by nia.
        assert (Hc_div : Nat.divide c (2 ^ k)%nat).
        { destruct Hdiv as [m Hm]. exists m. rewrite Hc in Hm. nia. }
        destruct (nat_prime_divide_pow 2 k c H2p Hc1 Hc_div) as [j [Hjk ->]].
        apply in_map_iff. exists j. split; [lia | apply in_seq; lia].
      + left.
        assert (Hndiv_qd : ~ Nat.divide q d)
          by (intro Hqdiv; apply Hmodn; apply (Nat.Lcm0.mod_divide d q); exact Hqdiv).
        assert (Hcop : Nat.gcd d q = 1%nat).
        { apply Nat.divide_1_r. set (g := Nat.gcd d q).
          assert (Hgpos : (1 <= g)%nat).
          { destruct (Nat.eq_dec g 0) as [Hg0 |]; [| lia].
            pose proof (Nat.gcd_divide_r d q) as [m Hm]. fold g in Hm. rewrite Hg0 in Hm. lia. }
          destruct (Nat.eq_dec g 1) as [-> | Hgne]; [apply Nat.divide_refl |].
          exfalso. pose proof (Nat.gcd_divide_r d q) as [m Hm]. fold g in Hm.
          pose proof (Nat.divide_pos_le g q ltac:(lia) (Nat.gcd_divide_r d q)) as Hgle. fold g in Hgle.
          destruct (Nat.eq_dec g q) as [Hgq | Hglt].
          - apply Hndiv_qd. rewrite <- Hgq. apply Nat.gcd_divide_l.
          - destruct Hq as [_ Hndiv]. apply (Hndiv (Z.of_nat g) ltac:(lia)).
            exists (Z.of_nat m). nia. }
        assert (Hd_div : Nat.divide d (2 ^ k)%nat)
          by (apply (Nat.gauss d q (2 ^ k)%nat); [rewrite Nat.mul_comm; exact Hdiv | exact Hcop]).
        destruct (nat_prime_divide_pow 2 k d H2p Hd1 Hd_div) as [j [Hjk ->]].
        apply in_map_iff. exists j. split; [reflexivity | apply in_seq; lia].
    - intros [Hin | Hin]; apply in_map_iff in Hin as [j [<- Hj]]; apply in_seq in Hj.
      + split; [pose proof (Nat.pow_nonzero 2 j ltac:(lia)); lia |].
        replace k with (j + (k - j))%nat by lia.
        rewrite Nat.pow_add_r. exists (2 ^ (k - j) * q)%nat. ring.
      + split; [pose proof (Nat.pow_nonzero 2 j ltac:(lia)); nia |].
        replace k with (j + (k - j))%nat by lia.
        rewrite Nat.pow_add_r. exists (2 ^ (k - j))%nat. ring. }
  split; [exact Hn_pos |].
  unfold sigma_sum. rewrite (nat_sum_perm _ _ Hperm), nat_sum_app.
  assert (Hl1_sum : fold_right Nat.add 0%nat l1 = q) by (unfold l1, q; apply pow2_seq_sum).
  assert (Hl2_sum : fold_right Nat.add 0%nat l2 = (q * q)%nat).
  { unfold l2.
    assert (Hmap_q : forall l,
      fold_right Nat.add 0%nat (map (fun j => (2 ^ j * q)%nat) l) =
      (q * fold_right Nat.add 0%nat (map (Nat.pow 2) l))%nat).
    { induction l as [| x xs IHl]; cbn [map fold_right]; [lia | rewrite IHl; lia]. }
    rewrite Hmap_q, pow2_seq_sum. fold q. lia. }
  rewrite Hl1_sum, Hl2_sum.
  replace (q + q * q)%nat with (q * (q + 1))%nat by ring.
  unfold q at 2. rewrite Nat.sub_add by (cbn [Nat.pow]; pose proof (Nat.pow_nonzero 2 k ltac:(lia)); lia).
  cbn [Nat.pow]. ring.
Qed.

Definition perfect_ratio_polyhedron (s n : R) : list HalfSpace :=
  [ mk_halfspace [-1; 0] (- s);
    mk_halfspace [1; 0] s;
    mk_halfspace [0; -1] (- n);
    mk_halfspace [0; 1] n;
    mk_halfspace [1; -2] 0;
    mk_halfspace [-1; 2] 0 ].

Theorem perfect_ratio_polyhedron_feasible_iff : forall s n : R,
  (exists us un : R, in_polyhedron (perfect_ratio_polyhedron s n) [us; un]) <->
  s = 2 * n.
Proof.
  intros s n. unfold perfect_ratio_polyhedron, in_polyhedron. split.
  - intros [us [un Hp]].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros ->. exists (2 * n), n.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.

(** ========================================================================= *)
(** 3. ERDOS-STRAUS CONJECTURE (4/n = 1/x + 1/y + 1/z)                        *)
(** ========================================================================= *)

Definition erdos_straus_at (n : nat) : Prop :=
  exists x y z : nat,
    (1 <= x /\ 1 <= y /\ 1 <= z /\ 4 * x * y * z = n * (y * z + x * z + x * y))%nat.

Definition erdos_straus_conjecture : Prop :=
  forall n : nat, (2 <= n)%nat -> erdos_straus_at n.

Theorem erdos_straus_mul_closed : forall d n : nat,
  (1 <= d)%nat -> erdos_straus_at n -> erdos_straus_at (d * n)%nat.
Proof.
  intros d n Hd [x [y [z [Hx [Hy [Hz Heq]]]]]].
  exists (d * x)%nat, (d * y)%nat, (d * z)%nat.
  repeat split; try nia.
Qed.

Theorem erdos_straus_even : forall k : nat,
  (1 <= k)%nat -> erdos_straus_at (2 * k)%nat.
Proof.
  intros k Hk. exists k, (2 * k)%nat, (2 * k)%nat. repeat split; nia.
Qed.

Theorem erdos_straus_mod_4_eq_3 : forall k : nat,
  erdos_straus_at (4 * k + 3)%nat.
Proof.
  intros k. exists (k + 1)%nat, (2 * (k + 1) * (4 * k + 3))%nat, (2 * (k + 1) * (4 * k + 3))%nat.
  repeat split; nia.
Qed.

Theorem erdos_straus_mod_3_eq_0 : forall k : nat,
  (1 <= k)%nat -> erdos_straus_at (3 * k)%nat.
Proof.
  intros k Hk. exists k, (6 * k)%nat, (6 * k)%nat. repeat split; nia.
Qed.

Theorem erdos_straus_mod_3_eq_2 : forall k : nat,
  erdos_straus_at (3 * k + 2)%nat.
Proof.
  intros k. exists (k + 1)%nat, (3 * k + 2)%nat, ((k + 1) * (3 * k + 2))%nat.
  repeat split; nia.
Qed.

Theorem erdos_straus_mod_8_eq_5 : forall k : nat,
  erdos_straus_at (8 * k + 5)%nat.
Proof.
  intros k. exists (2 * k + 2)%nat, ((k + 1) * (8 * k + 5))%nat, (2 * (k + 1) * (8 * k + 5))%nat.
  repeat split; nia.
Qed.

Theorem erdos_straus_all_except_1_mod_24 : forall n : nat,
  (2 <= n)%nat -> (n mod 24 <> 1)%nat -> erdos_straus_at n.
Proof.
  intros n Hn Hmod.
  set (q := (n / 24)%nat). set (r := (n mod 24)%nat).
  assert (Hr : (r < 24)%nat) by (unfold r; apply Nat.mod_upper_bound; lia).
  assert (Hdm : n = (24 * q + r)%nat) by (unfold q, r; apply Nat.Div0.div_mod).
  fold r in Hmod. rewrite Hdm.
  do 24 (destruct r as [| r]; [
    try contradiction;
    try (replace (24 * q + 0)%nat with (2 * (12 * q))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 2)%nat with (2 * (12 * q + 1))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 3)%nat with (4 * (6 * q) + 3)%nat by lia; apply erdos_straus_mod_4_eq_3);
    try (replace (24 * q + 4)%nat with (2 * (12 * q + 2))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 5)%nat with (8 * (3 * q) + 5)%nat by lia; apply erdos_straus_mod_8_eq_5);
    try (replace (24 * q + 6)%nat with (2 * (12 * q + 3))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 7)%nat with (4 * (6 * q + 1) + 3)%nat by lia; apply erdos_straus_mod_4_eq_3);
    try (replace (24 * q + 8)%nat with (2 * (12 * q + 4))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 9)%nat with (3 * (8 * q + 3))%nat by lia; apply erdos_straus_mod_3_eq_0; lia);
    try (replace (24 * q + 10)%nat with (2 * (12 * q + 5))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 11)%nat with (4 * (6 * q + 2) + 3)%nat by lia; apply erdos_straus_mod_4_eq_3);
    try (replace (24 * q + 12)%nat with (2 * (12 * q + 6))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 13)%nat with (8 * (3 * q + 1) + 5)%nat by lia; apply erdos_straus_mod_8_eq_5);
    try (replace (24 * q + 14)%nat with (2 * (12 * q + 7))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 15)%nat with (4 * (6 * q + 3) + 3)%nat by lia; apply erdos_straus_mod_4_eq_3);
    try (replace (24 * q + 16)%nat with (2 * (12 * q + 8))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 17)%nat with (3 * (8 * q + 5) + 2)%nat by lia; apply erdos_straus_mod_3_eq_2);
    try (replace (24 * q + 18)%nat with (2 * (12 * q + 9))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 19)%nat with (4 * (6 * q + 4) + 3)%nat by lia; apply erdos_straus_mod_4_eq_3);
    try (replace (24 * q + 20)%nat with (2 * (12 * q + 10))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 21)%nat with (8 * (3 * q + 2) + 5)%nat by lia; apply erdos_straus_mod_8_eq_5);
    try (replace (24 * q + 22)%nat with (2 * (12 * q + 11))%nat by lia; apply erdos_straus_even; lia);
    try (replace (24 * q + 23)%nat with (4 * (6 * q + 5) + 3)%nat by lia; apply erdos_straus_mod_4_eq_3)
  |]); lia.
Qed.

Theorem erdos_straus_25 : erdos_straus_at 25%nat.
Proof.
  replace 25%nat with (5 * (3 * 1 + 2))%nat by reflexivity.
  apply erdos_straus_mul_closed; [lia | apply erdos_straus_mod_3_eq_2].
Qed.

(** ========================================================================= *)
(** 4. BROCARD'S PROBLEM (n! + 1 = m^2)                                       *)
(** ========================================================================= *)

Definition brocard_solution (n m : nat) : Prop :=
  (1 <= n)%nat /\ (fact n + 1 = m * m)%nat.

Definition brocard_conjecture : Prop :=
  forall n m : nat, brocard_solution n m -> n = 4%nat \/ n = 5%nat \/ n = 7%nat.

Theorem brown_numbers_witnesses :
  brocard_solution 4%nat 5%nat /\
  brocard_solution 5%nat 11%nat /\
  brocard_solution 7%nat 71%nat.
Proof.
  unfold brocard_solution. repeat split; try lia; reflexivity.
Qed.

Theorem brocard_small_exclusion : forall n m : nat,
  (n <= 7)%nat -> brocard_solution n m -> n = 4%nat \/ n = 5%nat \/ n = 7%nat.
Proof.
  intros n m Hn [Hn1 Heq].
  destruct n as [| [| [| [| [| [| [| [| n']]]]]]]]; cbn [fact] in *;
    [ lia
    | exfalso; destruct (Nat.le_gt_cases m 1); nia
    | exfalso; destruct (Nat.le_gt_cases m 1); nia
    | exfalso; destruct (Nat.le_gt_cases m 2); nia
    | left; reflexivity
    | right; left; reflexivity
    | exfalso; destruct (Nat.le_gt_cases m 26); nia
    | right; right; reflexivity
    | lia ].
Qed.

Theorem brocard_implies_abc_triple : forall n m : nat,
  brocard_solution n m -> abc_triple (fact n) 1%nat (m * m)%nat.
Proof.
  intros n m [Hn Heq].
  assert (Hf : (1 <= fact n)%nat) by (clear; induction n; cbn [fact]; nia).
  unfold abc_triple. repeat split; try lia. apply Nat.divide_1_r, Nat.gcd_divide_r.
Qed.

Theorem brocard_m_odd : forall n m : nat,
  (2 <= n)%nat -> brocard_solution n m -> Nat.odd m = true.
Proof.
  intros n m Hn [_ Heq].
  assert (Hev : exists q, fact n = (2 * q)%nat).
  { clear -Hn. induction n as [| n' IH]; [lia |].
    destruct (Nat.eq_dec n' 1) as [-> | Hne1];
      [exists 1%nat; reflexivity | destruct (IH ltac:(lia)) as [q Hq]; cbn [fact]; rewrite Hq; exists (S n' * q)%nat; ring]. }
  destruct Hev as [q Hq].
  destruct (Nat.even m) eqn:Hm.
  - exfalso. apply (proj1 (Nat.even_spec m)) in Hm as [k Hk].
    rewrite Hk, Hq in Heq. lia.
  - rewrite <- Nat.negb_even, Hm. reflexivity.
Qed.

(** ========================================================================= *)
(** 5. MERSENNE PRIMES INFINITUDE (2^p - 1)                                   *)
(** ========================================================================= *)

Definition mersenne (n : nat) : nat := (2 ^ n - 1)%nat.

Definition is_mersenne_prime (p : nat) : Prop :=
  Z.prime (Z.of_nat (mersenne p)).

Definition mersenne_infinitely_many_conjecture : Prop :=
  forall N : nat, exists p : nat, (N <= p)%nat /\ is_mersenne_prime p.

Theorem mersenne_small_primes :
  is_mersenne_prime 2%nat /\ is_mersenne_prime 3%nat /\
  is_mersenne_prime 5%nat /\ is_mersenne_prime 7%nat.
Proof.
  unfold is_mersenne_prime, mersenne.
  split; [ exact (is_prime_b_Zprime 3%nat eq_refl)
  | split; [ exact (is_prime_b_Zprime 7%nat eq_refl)
  | split; [ exact (is_prime_b_Zprime 31%nat eq_refl)
  | exact (is_prime_b_Zprime 127%nat eq_refl) ]]].
Qed.

Lemma mersenne_div_factor : forall a b : nat,
  (1 <= a)%nat -> (1 <= b)%nat ->
  Nat.divide (2 ^ a - 1)%nat (2 ^ (a * b) - 1)%nat.
Proof.
  intros a b Ha Hb. induction b as [| b' IH]; [lia |].
  destruct (Nat.eq_dec b' 0) as [-> | Hnz].
  - rewrite Nat.mul_1_r. apply Nat.divide_refl.
  - destruct (IH ltac:(lia)) as [k Hk].
    assert (Hpow_a : (1 <= 2 ^ a)%nat) by (pose proof (Nat.pow_nonzero 2 a ltac:(lia)); lia).
    assert (Hpow_ab : (1 <= 2 ^ (a * b'))%nat) by (pose proof (Nat.pow_nonzero 2 (a * b') ltac:(lia)); lia).
    assert (Heq : (2 ^ (a * S b') - 1 = (2 ^ a - 1) * 2 ^ (a * b') + (2 ^ (a * b') - 1))%nat).
    { replace (a * S b')%nat with (a + a * b')%nat by lia.
      rewrite Nat.pow_add_r. nia. }
    rewrite Heq, Hk. exists (2 ^ (a * b') + k)%nat. ring.
Qed.

Theorem mersenne_prime_forces_prime_exp : forall n : nat,
  is_mersenne_prime n -> Z.prime (Z.of_nat n).
Proof.
  intros n Hmp. unfold is_mersenne_prime, mersenne in Hmp.
  pose proof (Z.prime_ge_2 _ Hmp) as Hmp2.
  assert (Hn2 : (2 <= n)%nat).
  { destruct n as [| [| n']]; cbn [Nat.pow] in Hmp2; lia. }
  destruct (spf_spec n Hn2) as [[Hs2 Hsn] [Hs_pr [[q Hq] _]]].
  set (p0 := spf n) in *.
  destruct (Nat.eq_dec p0 n) as [Heq | Hne]; [rewrite <- Heq; exact Hs_pr |].
  exfalso.
  assert (Hq2 : (2 <= q)%nat) by nia.
  assert (Hdiv : Nat.divide (2 ^ p0 - 1)%nat (2 ^ n - 1)%nat).
  { rewrite Hq, Nat.mul_comm. apply mersenne_div_factor; lia. }
  assert (Hlo : (3 <= 2 ^ p0 - 1)%nat).
  { assert (H2_le : (4 <= 2 ^ p0)%nat).
    { replace 4%nat with (2 ^ 2)%nat by reflexivity. apply Nat.pow_le_mono_r; lia. }
    lia. }
  assert (Hhi : (2 ^ p0 - 1 < 2 ^ n - 1)%nat).
  { assert (Hpow_lt : (2 ^ p0 < 2 ^ n)%nat) by (apply Nat.pow_lt_mono_r; lia).
    lia. }
  destruct Hdiv as [m Hm]. destruct Hmp as [_ Hndiv].
  apply (Hndiv (Z.of_nat (2 ^ p0 - 1)) ltac:(lia)).
  exists (Z.of_nat m). nia.
Qed.

Theorem mersenne_11_composite : ~ is_mersenne_prime 11%nat.
Proof.
  intros [_ Hndiv].
  apply (Hndiv 23%Z).
  - unfold mersenne. change (Z.of_nat (2 ^ 11 - 1)%nat) with 2047%Z. lia.
  - exists 89%Z. reflexivity.
Qed.

(** ========================================================================= *)
(** 6. LANDAU'S 4TH PROBLEM (PRIMES OF THE FORM n^2 + 1)                      *)
(** ========================================================================= *)

Definition landau4_pinpoint : Prop :=
  forall N : nat, exists n : nat, (N <= n)%nat /\ Z.prime (Z.of_nat (n * n + 1)).

Theorem landau4_small_witnesses :
  Z.prime (Z.of_nat (1 * 1 + 1)) /\
  Z.prime (Z.of_nat (2 * 2 + 1)) /\
  Z.prime (Z.of_nat (4 * 4 + 1)) /\
  Z.prime (Z.of_nat (6 * 6 + 1)) /\
  Z.prime (Z.of_nat (10 * 10 + 1)).
Proof.
  split; [ exact (is_prime_b_Zprime 2%nat eq_refl)
  | split; [ exact (is_prime_b_Zprime 5%nat eq_refl)
  | split; [ exact (is_prime_b_Zprime 17%nat eq_refl)
  | split; [ exact (is_prime_b_Zprime 37%nat eq_refl)
  | exact (is_prime_b_Zprime 101%nat eq_refl) ]]]].
Qed.

Theorem landau4_gt_1_forces_even : forall n : nat,
  (2 <= n)%nat -> Z.prime (Z.of_nat (n * n + 1)) -> Nat.even n = true.
Proof.
  intros n Hn Hp. destruct (Nat.even n) eqn:He; [reflexivity |].
  exfalso.
  assert (Hodd : exists k, n = (2 * k + 1)%nat).
  { pose proof (Nat.even_spec n) as Hspec.
    destruct (Nat.Even_or_Odd n) as [Hev | [k Hk]]; [| exists k; lia].
    apply (proj2 Hspec) in Hev. congruence. }
  destruct Hodd as [k Hk].
  destruct Hp as [_ Hndiv].
  apply (Hndiv 2%Z ltac:(nia)).
  exists (Z.of_nat (2 * k * k + 2 * k + 1)). nia.
Qed.

Theorem landau4_prime_mod_4 : forall n : nat,
  (2 <= n)%nat -> Z.prime (Z.of_nat (n * n + 1)) -> ((n * n + 1) mod 4 = 1)%nat.
Proof.
  intros n Hn Hp.
  pose proof (landau4_gt_1_forces_even n Hn Hp) as Hev.
  apply (proj1 (Nat.even_spec n)) in Hev as [k Hk].
  rewrite Hk.
  replace ((2 * k) * (2 * k) + 1)%nat with (4 * (k * k) + 1)%nat by ring.
  symmetry. apply Nat.mod_unique with (k * k)%nat; lia.
Qed.

Theorem landau4_not_div_by_3 : forall n : nat,
  ~ Nat.divide 3%nat (n * n + 1)%nat.
Proof.
  intros n [k Hk].
  set (q := (n / 3)%nat). set (r := (n mod 3)%nat).
  assert (Hr : (r < 3)%nat) by (unfold r; apply Nat.mod_upper_bound; lia).
  assert (Hn : n = (3 * q + r)%nat) by (unfold q, r; apply Nat.Div0.div_mod).
  rewrite Hn in Hk.
  destruct r as [| [| [| r']]]; lia.
Qed.

Definition landau4_cylinder_polyhedron (lnB : R) (n : nat) : list HalfSpace :=
  [ mk_halfspace [-1; 0] (- pp_rho lnB (n * n + 1)%nat);
    mk_halfspace [1; 0] (pp_rho lnB (n * n + 1)%nat);
    mk_halfspace [0; -1] (- pp_rho lnB n);
    mk_halfspace [0; 1] (pp_rho lnB n);
    mk_halfspace [-1; 2] 0 ].

Theorem landau4_cylinder_polyhedron_feasible_iff : forall (lnB : R) (n : nat),
  0 < lnB -> (1 <= n)%nat ->
  exists u1 u2 : R, in_polyhedron (landau4_cylinder_polyhedron lnB n) [u1; u2].
Proof.
  intros lnB n HlnB Hn.
  exists (pp_rho lnB (n * n + 1)%nat), (pp_rho lnB n).
  assert (Hle : 2 * pp_rho lnB n <= pp_rho lnB (n * n + 1)%nat).
  { replace (2 * pp_rho lnB n) with (pp_rho lnB n + pp_rho lnB n) by ring.
    rewrite <- (pp_mul_is_add lnB n n ltac:(lra) Hn Hn).
    left. apply pp_strictly_ordered; [exact HlnB | nia | lia]. }
  unfold landau4_cylinder_polyhedron, in_polyhedron.
  repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
  apply Forall_nil.
Qed.
