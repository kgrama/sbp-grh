(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N16_RadicalLine.v — Pure 1D Radical & Prime-Basis Collapse Number Line.
 *
 *  Pure 1D arithmetic/log layer (zero P* imports, builds directly on
 *  N14_DivisorConvLine and N15_VonMangoldtLine):
 *    - Reuses `N14_DivisorConvLine`: `divisors`, `in_divisors_iff`,
 *      `divisors_NoDup`, `NoDup_filter_l`, `nat_prime_divide_mul`,
 *      `nat_prime_divide_pow`, `exists_prime_factor`
 *    - Reuses `N15_VonMangoldtLine`: `spf`, `spf_spec`, `Rsum_l`, `ln_le_compat`
 *
 *  Proved universally for all `n, a, b, p, k : nat`:
 *    1. `is_prime_spf_iff_Zprime` : computable primality via `spf n = n`
 *    2. `prime_factors_NoDup` & `in_prime_factors_iff`
 *    3. `rad_pos`, `rad_1`, `rad_divides`, `rad_le`, `rad_ge_2`
 *    4. `rad_coprime_mul` (`gcd a b = 1 -> rad (a * b) = rad a * rad b`)
 *    5. `rad_prime_pow` (`Z.prime (Z.of_nat p) -> 1 <= k -> rad (p ^ k) = p`)
 *    6. 1D log-line identities: `ln_rad_eq_sum_primes`, `ln_rad_le`,
 *       `ln_rad_ge_ln2`, `ln_rad_coprime_add`.
 *
 *  Zero `vm_compute`, zero `Admitted`, zero custom `Axiom`.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Permutation Lia Reals Lra.
From SBP Require Import N14_DivisorConvLine N15_VonMangoldtLine.

Import ListNotations.
Open Scope nat_scope.

(** ========================================================================= *)
(** 1. COMPUTABLE PRIMALITY VIA N15.spf, PRIME FACTORS & RADICAL              *)
(** ========================================================================= *)

Definition is_prime_spf (n : nat) : bool :=
  Nat.leb 2 n && Nat.eqb (spf n) n.

Theorem is_prime_spf_iff_Zprime : forall p,
  is_prime_spf p = true <-> Z.prime (Z.of_nat p).
Proof.
  intros p. unfold is_prime_spf. rewrite andb_true_iff, Nat.leb_le, Nat.eqb_eq. split.
  - intros [Hp2 Hspf].
    destruct (spf_spec p Hp2) as [_ [Hpr _]]. rewrite Hspf in Hpr. exact Hpr.
  - intros Hpr. pose proof (Z.prime_ge_2 _ Hpr) as Hp2.
    split; [lia |].
    destruct (spf_spec p ltac:(lia)) as [[Hlo Hhi] [_ [Hdiv _]]].
    destruct (Nat.eq_dec (spf p) p) as [Heq | Hne]; [exact Heq |].
    exfalso. destruct Hpr as [_ Hndiv]. destruct Hdiv as [q Hq].
    apply (Hndiv (Z.of_nat (spf p)) ltac:(lia)). exists (Z.of_nat q). nia.
Qed.

Definition prime_factors (n : nat) : list nat :=
  filter is_prime_spf (divisors n).

Definition nat_prod (l : list nat) : nat :=
  fold_right Nat.mul 1 l.

Definition rad (n : nat) : nat :=
  nat_prod (prime_factors n).

Theorem prime_factors_NoDup : forall n, NoDup (prime_factors n).
Proof.
  intros n. unfold prime_factors. apply NoDup_filter_l, divisors_NoDup.
Qed.

Theorem in_prime_factors_iff : forall n p,
  1 <= n ->
  (In p (prime_factors n) <-> (1 <= p /\ Nat.divide p n /\ Z.prime (Z.of_nat p))).
Proof.
  intros n p Hn. unfold prime_factors.
  rewrite filter_In, (in_divisors_iff n p Hn), is_prime_spf_iff_Zprime. tauto.
Qed.

Lemma nat_prod_app : forall l1 l2,
  nat_prod (l1 ++ l2) = nat_prod l1 * nat_prod l2.
Proof.
  unfold nat_prod.
  induction l1 as [| x xs IH]; intros l2; cbn [app fold_right]; [lia |].
  rewrite IH. ring.
Qed.

Lemma nat_prod_perm : forall l1 l2,
  Permutation l1 l2 -> nat_prod l1 = nat_prod l2.
Proof.
  unfold nat_prod.
  intros l1 l2 H. induction H; cbn [fold_right]; nia.
Qed.

Lemma nat_prod_pos : forall l,
  (forall x, In x l -> 1 <= x) -> 1 <= nat_prod l.
Proof.
  induction l as [| x xs IH]; intros H; cbn [nat_prod fold_right]; [lia |].
  assert (Hx : 1 <= x) by (apply H; left; reflexivity).
  assert (Hxs : 1 <= nat_prod xs) by (apply IH; intros y Hy; apply H; right; exact Hy).
  unfold nat_prod in Hxs. nia.
Qed.

Lemma nat_prod_ge_elem : forall l x,
  (forall y, In y l -> 1 <= y) ->
  In x l -> x <= nat_prod l.
Proof.
  induction l as [| a xs IH]; intros x Hge Hin; [destruct Hin |].
  cbn [nat_prod fold_right].
  assert (Ha : 1 <= a) by (apply Hge; left; reflexivity).
  assert (Hxs : 1 <= nat_prod xs) by (apply nat_prod_pos; intros y Hy; apply Hge; right; exact Hy).
  unfold nat_prod in Hxs.
  destruct Hin as [<- | Hinx]; [nia |].
  specialize (IH x ltac:(intros y Hy; apply Hge; right; exact Hy) Hinx).
  unfold nat_prod in IH. nia.
Qed.

Theorem rad_pos : forall n, 1 <= rad n.
Proof.
  intros n. unfold rad. apply nat_prod_pos.
  intros x Hx. unfold prime_factors in Hx.
  apply filter_In in Hx as [_ Hpr].
  apply is_prime_spf_iff_Zprime in Hpr. pose proof (Z.prime_ge_2 _ Hpr). lia.
Qed.

Theorem rad_1 : rad 1 = 1.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** 2. DIVISIBILITY, RADICAL BOUNDS, COPRIME MULTIPLICATIVITY & PRIME POWERS  *)
(** ========================================================================= *)

Lemma Zprime_gcd_prod_1 : forall p l,
  Z.prime (Z.of_nat p) ->
  (forall q, In q l -> Z.prime (Z.of_nat q) /\ q <> p) ->
  Nat.gcd p (nat_prod l) = 1.
Proof.
  intros p l Hp. induction l as [| q qs IH]; intros Hall; cbn [nat_prod fold_right].
  - apply Nat.divide_1_r, Nat.gcd_divide_r.
  - destruct (Hall q ltac:(left; reflexivity)) as [Hq Hqp].
    assert (Hrec : Nat.gcd p (nat_prod qs) = 1)
      by (apply IH; intros r Hr; apply Hall; right; exact Hr).
    assert (Hp2 : 2 <= p) by (pose proof (Z.prime_ge_2 _ Hp); lia).
    assert (Hq2 : 2 <= q) by (pose proof (Z.prime_ge_2 _ Hq); lia).
    set (g := Nat.gcd p (q * fold_right Nat.mul 1 qs)).
    destruct (Nat.eq_dec g 1) as [Hg1 | Hgne1]; [exact Hg1 |].
    exfalso.
    assert (Hgp : Nat.divide g p) by apply Nat.gcd_divide_l.
    assert (Hgpos : 1 <= g).
    { destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz]; [| lia].
      apply Nat.gcd_eq_0_l in Hg0. lia. }
    assert (Hgp_eq : g = p).
    { destruct (nat_prime_divide_pow p 1 g Hp Hgpos ltac:(cbn [Nat.pow]; rewrite Nat.mul_1_r; exact Hgp))
        as [j [Hj Hgj]].
      destruct j as [| [| j']]; cbn [Nat.pow] in Hgj; lia. }
    pose proof (Nat.gcd_divide_r p (q * fold_right Nat.mul 1 qs)) as Hdr.
    fold g in Hdr. rewrite Hgp_eq in Hdr.
    destruct (nat_prime_divide_mul p q (nat_prod qs) Hp Hdr) as [Hpq | Hps].
    + destruct (nat_prime_divide_pow q 1 p Hq ltac:(lia) ltac:(cbn [Nat.pow]; rewrite Nat.mul_1_r; exact Hpq))
        as [j [Hj Hjp]].
      destruct j as [| [| j']]; cbn [Nat.pow] in Hjp; lia.
    + assert (Hg : Nat.gcd p (nat_prod qs) = p).
      { apply Nat.divide_antisym; [apply Nat.gcd_divide_l | apply Nat.gcd_greatest; [apply Nat.divide_refl | exact Hps]]. }
      lia.
Qed.

Lemma prod_distinct_primes_divides : forall n l,
  NoDup l ->
  (forall p, In p l -> Z.prime (Z.of_nat p) /\ Nat.divide p n) ->
  Nat.divide (nat_prod l) n.
Proof.
  intros n l Hnd. induction Hnd as [| p ps Hnin Hnd IH]; intros Hall; cbn [nat_prod fold_right].
  - apply Nat.divide_1_l.
  - destruct (Hall p ltac:(left; reflexivity)) as [Hp Hpn].
    assert (Hpsn : Nat.divide (nat_prod ps) n) by (apply IH; intros q Hq; apply Hall; right; exact Hq).
    assert (Hcop : Nat.gcd p (nat_prod ps) = 1).
    { apply Zprime_gcd_prod_1; [exact Hp |].
      intros q Hq. destruct (Hall q ltac:(right; exact Hq)) as [Hqpr _].
      split; [exact Hqpr | intros ->; exact (Hnin Hq)]. }
    destruct Hpn as [k1 Hk1]. rewrite Hk1 in Hpsn.
    assert (Hpsk1 : Nat.divide (nat_prod ps) k1).
    { apply (Nat.gauss (nat_prod ps) p k1); [rewrite Nat.mul_comm; exact Hpsn | rewrite Nat.gcd_comm; exact Hcop]. }
    destruct Hpsk1 as [k2 Hk2]. exists k2. unfold nat_prod in Hk2. rewrite Hk1, Hk2. ring.
Qed.

Theorem rad_divides : forall n, 1 <= n -> Nat.divide (rad n) n.
Proof.
  intros n Hn. unfold rad. apply prod_distinct_primes_divides; [apply prime_factors_NoDup |].
  intros p Hp. apply (proj1 (in_prime_factors_iff n p Hn)) in Hp as [_ [Hdiv Hpr]].
  split; assumption.
Qed.

Theorem rad_le : forall n, 1 <= n -> rad n <= n.
Proof.
  intros n Hn. apply Nat.divide_pos_le; [lia | apply rad_divides; exact Hn].
Qed.

Lemma nat_prod_incl_le : forall l1 l2,
  NoDup l1 ->
  (forall x, In x l2 -> 1 <= x) ->
  incl l1 l2 ->
  nat_prod l1 <= nat_prod l2.
Proof.
  intros l1 l2 Hnd. revert l2.
  induction Hnd as [| a xs Hnin Hnd IH]; intros l2 Hl2 Hincl; cbn [nat_prod fold_right].
  - apply nat_prod_pos; exact Hl2.
  - assert (Ha : In a l2) by (apply Hincl; left; reflexivity).
    destruct (in_split a l2 Ha) as [l2a [l2b ->]].
    assert (Hperm : Permutation (l2a ++ a :: l2b) (a :: (l2a ++ l2b))) by (apply Permutation_sym, Permutation_middle).
    rewrite (nat_prod_perm _ _ Hperm). cbn [nat_prod fold_right].
    assert (Hxs : incl xs (l2a ++ l2b)).
    { intros y Hy. assert (Hy2 : In y (l2a ++ a :: l2b)) by (apply Hincl; right; exact Hy).
      rewrite in_app_iff in Hy2 |- *. destruct Hy2 as [H1 | [<- | H2]]; [left; exact H1 | contradiction | right; exact H2]. }
    assert (Hl2' : forall x, In x (l2a ++ l2b) -> 1 <= x).
    { intros x Hx. apply Hl2. rewrite in_app_iff in Hx |- *. destruct Hx; [left; assumption | right; right; assumption]. }
    specialize (IH (l2a ++ l2b) Hl2' Hxs). unfold nat_prod in IH. nia.
Qed.

Theorem rad_div_le : forall a b,
  1 <= a -> 1 <= b -> Nat.divide a b -> rad a <= rad b.
Proof.
  intros a b Ha Hb Hdiv. unfold rad.
  apply nat_prod_incl_le; [apply prime_factors_NoDup | |].
  - intros x Hx. apply (proj1 (in_prime_factors_iff b x Hb)) in Hx as [Hx1 _]. exact Hx1.
  - intros p Hp. apply (proj1 (in_prime_factors_iff a p Ha)) in Hp as [Hp1 [Hpa Hpr]].
    apply (proj2 (in_prime_factors_iff b p Hb)).
    split; [exact Hp1 | split; [apply (Nat.divide_trans p a b Hpa Hdiv) | exact Hpr]].
Qed.

Theorem rad_mul_le : forall a b,
  1 <= a -> 1 <= b -> rad (a * b) <= rad a * rad b.
Proof.
  intros a b Ha Hb. unfold rad. rewrite <- nat_prod_app.
  apply nat_prod_incl_le; [apply prime_factors_NoDup | |].
  - intros x Hx. apply in_app_iff in Hx as [Hx | Hx];
      [apply (proj1 (in_prime_factors_iff a x Ha)) in Hx as [Hx1 _]; exact Hx1
      | apply (proj1 (in_prime_factors_iff b x Hb)) in Hx as [Hx1 _]; exact Hx1].
  - intros p Hp. apply (proj1 (in_prime_factors_iff (a * b) p ltac:(nia))) in Hp as [Hp1 [Hdiv Hpr]].
    apply in_app_iff. destruct (nat_prime_divide_mul p a b Hpr Hdiv) as [Hda | Hdb].
    + left. apply (proj2 (in_prime_factors_iff a p Ha)). split; [exact Hp1 | split; assumption].
    + right. apply (proj2 (in_prime_factors_iff b p Hb)). split; [exact Hp1 | split; assumption].
Qed.

Theorem rad_pow_le_rad : forall a k,
  1 <= a -> 1 <= k -> rad (a ^ k) <= rad a.
Proof.
  intros a k Ha Hk.
  unfold rad. apply nat_prod_incl_le; [apply prime_factors_NoDup | |].
  - intros x Hx. apply (proj1 (in_prime_factors_iff a x Ha)) in Hx as [Hx1 _]. exact Hx1.
  - intros p Hp.
    assert (Hak : 1 <= a ^ k) by (pose proof (Nat.pow_nonzero a k ltac:(lia)); lia).
    apply (proj1 (in_prime_factors_iff (a ^ k) p Hak)) in Hp as [Hp1 [Hdiv Hpr]].
    apply (proj2 (in_prime_factors_iff a p Ha)).
    split; [exact Hp1 | split; [| exact Hpr]].
    clear Hk Hak. induction k as [| k' IH]; cbn [Nat.pow] in Hdiv.
    + apply Nat.divide_1_r in Hdiv. pose proof (Z.prime_ge_2 _ Hpr). lia.
    + destruct (nat_prime_divide_mul p a (a ^ k') Hpr Hdiv) as [Hpa | Hpk]; [exact Hpa | exact (IH Hpk)].
Qed.

Theorem rad_pow_le : forall a k,
  1 <= a -> 1 <= k -> rad (a ^ k) <= a.
Proof.
  intros a k Ha Hk.
  pose proof (rad_pow_le_rad a k Ha Hk). pose proof (rad_le a Ha). lia.
Qed.

Theorem rad_ge_2 : forall n, 2 <= n -> 2 <= rad n.
Proof.
  intros n Hn.
  destruct (exists_prime_factor n Hn) as [p [Hp Hdiv]].
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hin : In p (prime_factors n)).
  { apply (proj2 (in_prime_factors_iff n p ltac:(lia))).
    split; [lia | split; [exact Hdiv | exact Hp]]. }
  unfold rad.
  pose proof (nat_prod_ge_elem (prime_factors n) p) as Hle.
  assert (Hall : forall y, In y (prime_factors n) -> 1 <= y).
  { intros y Hy. apply (proj1 (in_prime_factors_iff n y ltac:(lia))) in Hy as [Hy1 _]. exact Hy1. }
  specialize (Hle Hall Hin). lia.
Qed.

Theorem rad_coprime_mul : forall a b,
  1 <= a -> 1 <= b -> Nat.gcd a b = 1 ->
  rad (a * b) = rad a * rad b.
Proof.
  intros a b Ha Hb Hcop.
  assert (Hab : 1 <= a * b) by nia.
  unfold rad. rewrite <- nat_prod_app.
  apply nat_prod_perm, NoDup_Permutation.
  - apply prime_factors_NoDup.
  - apply NoDup_app; [apply prime_factors_NoDup | apply prime_factors_NoDup |].
    intros p Hpa Hpb.
    apply (proj1 (in_prime_factors_iff a p Ha)) in Hpa as [_ [Hda Hpr]].
    apply (proj1 (in_prime_factors_iff b p Hb)) in Hpb as [_ [Hdb _]].
    assert (Hpg : Nat.divide p (Nat.gcd a b)) by (apply Nat.gcd_greatest; assumption).
    rewrite Hcop in Hpg. apply Nat.divide_1_r in Hpg.
    pose proof (Z.prime_ge_2 _ Hpr). lia.
  - intros p. rewrite in_app_iff, !(in_prime_factors_iff _ p) by assumption. split.
    + intros [Hp1 [Hdiv Hpr]].
      destruct (nat_prime_divide_mul p a b Hpr Hdiv) as [Hda | Hdb].
      * left; split; [exact Hp1 | split; assumption].
      * right; split; [exact Hp1 | split; assumption].
    + intros [[Hp1 [Hda Hpr]] | [Hp1 [Hdb Hpr]]].
      * split; [exact Hp1 | split; [apply Nat.divide_mul_l; exact Hda | exact Hpr]].
      * split; [exact Hp1 | split; [apply Nat.divide_mul_r; exact Hdb | exact Hpr]].
Qed.

Theorem rad_prime_pow : forall p k,
  Z.prime (Z.of_nat p) -> 1 <= k ->
  rad (p ^ k) = p.
Proof.
  intros p k Hpz Hk.
  pose proof (Z.prime_ge_2 _ Hpz) as Hp2.
  assert (Hpk : 1 <= p ^ k) by (pose proof (Nat.pow_nonzero p k ltac:(lia)); lia).
  assert (Hperm : Permutation (prime_factors (p ^ k)) [p]).
  { apply NoDup_Permutation; [apply prime_factors_NoDup | repeat constructor; auto |].
    intros q. rewrite (in_prime_factors_iff (p ^ k) q Hpk). cbn [In]. split.
    - intros [Hq1 [Hdiv Hqz]]. left.
      destruct (nat_prime_divide_pow p k q Hpz Hq1 Hdiv) as [j [_ Hqj]].
      pose proof (Z.prime_ge_2 _ Hqz) as Hq2.
      destruct j as [| [| j']]; cbn [Nat.pow] in Hqj; [lia | lia |].
      exfalso.
      assert (Hdivp : Nat.divide p q) by (exists (p * p ^ j'); nia).
      destruct (nat_prime_divide_pow q 1 p Hqz ltac:(lia)
                  ltac:(cbn [Nat.pow]; rewrite Nat.mul_1_r; exact Hdivp)) as [i [Hi Hpi]].
      destruct i as [| [| i']]; cbn [Nat.pow] in Hpi; [lia | | lia].
      assert (Hle : 1 <= p ^ j') by (pose proof (Nat.pow_nonzero p j' ltac:(lia)); lia).
      rewrite Hqj in Hpi. nia.
    - intros [<- | []].
      assert (Hdiv : Nat.divide p (p ^ k)).
      { destruct k as [| k']; [lia |]. cbn [Nat.pow]. apply Nat.divide_mul_l, Nat.divide_refl. }
      split; [lia | split; [exact Hdiv | exact Hpz]]. }
  unfold rad. rewrite (nat_prod_perm _ _ Hperm). cbn [nat_prod fold_right]. lia.
Qed.

Lemma k_divides_fact : forall k n : nat,
  1 <= k <= n -> Nat.divide k (fact n).
Proof.
  intros k n Hkn.
  induction n as [| n IH]; [lia |].
  cbn [fact].
  destruct (Nat.eq_dec k (S n)) as [-> | Hne].
  - exists (fact n); ring.
  - apply Nat.divide_mul_r, IH; lia.
Qed.

(** ========================================================================= *)
(** 3. 1D LOG-LINE IDENTITIES & BOUNDS                                        *)
(** ========================================================================= *)

Open Scope R_scope.

Lemma ln_nat_prod : forall l,
  (forall x, In x l -> (1 <= x)%nat) ->
  ln (INR (nat_prod l)) = Rsum_l (map (fun x => ln (INR x)) l).
Proof.
  induction l as [| x xs IH]; intros Hge; cbn [nat_prod fold_right map Rsum_l].
  - cbn [INR]. rewrite ln_1. reflexivity.
  - assert (Hx : (1 <= x)%nat) by (apply Hge; left; reflexivity).
    assert (Hxs : (1 <= nat_prod xs)%nat) by (apply nat_prod_pos; intros y Hy; apply Hge; right; exact Hy).
    change (fold_right Nat.mul 1%nat xs) with (nat_prod xs).
    rewrite mult_INR, ln_mult by (apply lt_0_INR; lia).
    rewrite IH; [reflexivity | intros y Hy; apply Hge; right; exact Hy].
Qed.

Theorem ln_rad_eq_sum_primes : forall n,
  ln (INR (rad n)) = Rsum_l (map (fun p => ln (INR p)) (prime_factors n)).
Proof.
  intros n. unfold rad. apply ln_nat_prod.
  intros x Hx. unfold prime_factors in Hx.
  apply filter_In in Hx as [_ Hpr].
  apply is_prime_spf_iff_Zprime in Hpr. pose proof (Z.prime_ge_2 _ Hpr). lia.
Qed.

Theorem ln_rad_le : forall n,
  (1 <= n)%nat -> ln (INR (rad n)) <= ln (INR n).
Proof.
  intros n Hn.
  apply ln_le_compat; [apply lt_0_INR; pose proof (rad_pos n); lia | apply le_INR, rad_le; exact Hn].
Qed.

Theorem ln_rad_ge_ln2 : forall n,
  (2 <= n)%nat -> ln 2 <= ln (INR (rad n)).
Proof.
  intros n Hn.
  replace 2 with (INR 2) by reflexivity.
  apply ln_le_compat; [apply lt_0_INR; lia | apply le_INR, rad_ge_2; exact Hn].
Qed.

Theorem ln_rad_coprime_add : forall a b,
  (1 <= a)%nat -> (1 <= b)%nat -> Nat.gcd a b = 1%nat ->
  ln (INR (rad (a * b)%nat)) = ln (INR (rad a)) + ln (INR (rad b)).
Proof.
  intros a b Ha Hb Hcop.
  rewrite (rad_coprime_mul a b Ha Hb Hcop), mult_INR, ln_mult;
    [reflexivity | apply lt_0_INR; pose proof (rad_pos a); lia | apply lt_0_INR; pose proof (rad_pos b); lia].
Qed.
