(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N15_VonMangoldtLineCore.v — Pure 1D Von Mangoldt & Divisor-Log Core.

    Core arithmetic/log layer (zero P* imports, builds directly on
    N14_DivisorConvLine):
      1. Computable smallest prime factor `spf n` and prime-power stripper
         `strip_factor q fuel n`.
      2. Von Mangoldt function `von_mangoldt n : R` (= `ln q` if `n = q^k` with
         `q` prime, `k >= 1`; else `0`).
      3. Bounds: `0 <= von_mangoldt n <= ln (INR n)`.
      4. Prime-power evaluation & coprime vanishing:
         - `von_mangoldt_prime_pow : Z.prime (Z.of_nat q) -> 1 <= k -> von_mangoldt (q^k) = ln (INR q)`
         - `von_mangoldt_zero_of_coprime : 2 <= a -> 2 <= b -> gcd a b = 1 -> von_mangoldt (a * b) = 0`.
      5. Fundamental domain-switch identity (multiplicative divisors <-> additive log):
         - `sum_div_von_mangoldt : 1 <= n -> Rsum_l (map von_mangoldt (divisors n)) = ln (INR n)`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia Reals Lra List.
Import ListNotations.
From SBP Require Import N14_DivisorConvLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. REAL LIST SUMS & COMPUTABLE SMALLEST PRIME FACTOR                      *)
(** ========================================================================= *)

Fixpoint Rsum_l (l : list R) : R :=
  match l with
  | [] => 0
  | x :: rest => x + Rsum_l rest
  end.

Lemma Rsum_l_app : forall l1 l2,
  Rsum_l (l1 ++ l2) = Rsum_l l1 + Rsum_l l2.
Proof.
  induction l1 as [| a l1' IH]; intros l2; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_l_perm_eq : forall {A : Type} (f : A -> R) (l1 l2 : list A),
  NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 <-> In x l2) ->
  Rsum_l (map f l1) = Rsum_l (map f l2).
Proof.
  intros A f l1. induction l1 as [| a l1' IH]; intros l2 Hnd1 Hnd2 Hiff.
  - destruct l2 as [| b l2']; [reflexivity | exfalso; apply (proj2 (Hiff b) (or_introl eq_refl))].
  - assert (Ha : In a l2) by (apply (proj1 (Hiff a)); left; reflexivity).
    destruct (in_split a l2 Ha) as [l2a [l2b ->]].
    rewrite map_app, Rsum_l_app; cbn [map Rsum_l].
    inversion Hnd1 as [| ? ? Hni1 Hnd1']; subst.
    pose proof (NoDup_remove_1 l2a l2b a Hnd2) as Hnd2'.
    pose proof (NoDup_remove_2 l2a l2b a Hnd2) as Hni2.
    assert (Hiff' : forall x, In x l1' <-> In x (l2a ++ l2b)).
    { intros x; split; intros Hx.
      - assert (Hne : x <> a) by (intros ->; contradiction).
        pose proof (proj1 (Hiff x) (or_intror Hx)) as Hin2.
        rewrite in_app_iff in *; destruct Hin2 as [H | [<- | H]]; [left; exact H | contradiction | right; exact H].
      - assert (Hne : x <> a) by (intros ->; contradiction).
        assert (Hin2 : In x (l2a ++ a :: l2b))
          by (rewrite in_app_iff in *; destruct Hx; [left; assumption | right; right; assumption]).
        destruct (proj2 (Hiff x) Hin2) as [-> | H]; [contradiction | exact H]. }
    rewrite (IH (l2a ++ l2b) Hnd1' Hnd2' Hiff'), map_app, Rsum_l_app; ring.
Qed.

Definition spf (n : nat) : nat :=
  match find (fun d => Nat.eqb (n mod d) 0) (seq 2 (n - 1)) with
  | Some q => q
  | None => n
  end.

Lemma find_seq_first : forall (P : nat -> bool) a len q,
  find P (seq a len) = Some q ->
  (a <= q < a + len)%nat /\ P q = true /\
  forall d, (a <= d < q)%nat -> P d = false.
Proof.
  intros P a len; revert a; induction len as [| l IH]; intros a q Hf; [discriminate |].
  cbn [seq find] in Hf.
  destruct (P a) eqn:Hpa.
  - injection Hf as <-; repeat split; try lia; assumption.
  - destruct (IH (S a) q Hf) as [Hr [Hq Hmin]].
    repeat split; try lia; [exact Hq |].
    intros d Hd; destruct (Nat.eq_dec d a) as [-> | Hne]; [exact Hpa | apply Hmin; lia].
Qed.

Lemma spf_spec : forall n,
  (2 <= n)%nat ->
  (2 <= spf n <= n)%nat /\
  Z.prime (Z.of_nat (spf n)) /\
  Nat.divide (spf n) n /\
  (forall d, (2 <= d < spf n)%nat -> ~ Nat.divide d n).
Proof.
  intros n Hn.
  unfold spf.
  destruct (find (fun d => Nat.eqb (n mod d) 0) (seq 2 (n - 1))) as [q |] eqn:Ef.
  - destruct (find_seq_first _ 2 (n - 1) q Ef) as [Hr [Hmod Hmin]].
    apply Nat.eqb_eq in Hmod.
    assert (Hqdiv : Nat.divide q n) by (apply nat_mod_0_iff_divide; [lia | exact Hmod]).
    assert (Hmin' : forall d, (2 <= d < q)%nat -> ~ Nat.divide d n).
    { intros d Hd Hdiv.
      pose proof (Hmin d ltac:(lia)) as Hf.
      apply Nat.eqb_neq in Hf; apply Hf, nat_mod_0_iff_divide; [lia | exact Hdiv]. }
    split; [lia | split; [| split; [exact Hqdiv | exact Hmin']]].
    constructor; [lia |].
    intros d Hd [k Hk].
    apply (Hmin' (Z.to_nat d) ltac:(lia)).
    assert (Hk0 : (0 <= k)%Z) by (destruct (Z_le_gt_dec 0 k); [assumption | nia]).
    apply (Nat.divide_trans (Z.to_nat d) q n); [| exact Hqdiv].
    exists (Z.to_nat k); apply Nat2Z.inj; rewrite Nat2Z.inj_mul, !Z2Nat.id by lia; exact Hk.
  - exfalso.
    assert (Hin : In n (seq 2 (n - 1))) by (apply in_seq; lia).
    pose proof (find_none _ _ Ef n Hin) as Hfn.
    apply Nat.eqb_neq in Hfn; apply Hfn, nat_mod_0_iff_divide; [lia | apply Nat.divide_refl].
Qed.

Fixpoint strip_factor (q fuel n : nat) : nat :=
  match fuel with
  | 0%nat => n
  | S f' => if Nat.eqb (n mod q) 0 then strip_factor q f' (n / q) else n
  end.

Lemma strip_factor_pow : forall q k fuel,
  (2 <= q)%nat -> (k <= fuel)%nat ->
  strip_factor q fuel (q ^ k) = 1%nat.
Proof.
  intros q k; induction k as [| k' IH]; intros fuel Hq Hkf.
  - destruct fuel as [| f']; [reflexivity |].
    cbn [Nat.pow strip_factor].
    rewrite (proj2 (Nat.eqb_neq _ _)); [reflexivity | rewrite Nat.mod_small by lia; lia].
  - destruct fuel as [| f']; [lia |].
    cbn [Nat.pow strip_factor].
    assert (Hmod : ((q * q ^ k') mod q = 0)%nat)
      by (rewrite Nat.mul_comm, Nat.Div0.mod_mul; reflexivity).
    rewrite Hmod, Nat.eqb_refl.
    assert (Hdiv : ((q * q ^ k') / q = q ^ k')%nat)
      by (rewrite Nat.mul_comm, Nat.div_mul by lia; reflexivity).
    rewrite Hdiv; apply IH; lia.
Qed.

Lemma strip_factor_mul_coprime : forall q k m fuel,
  (2 <= q)%nat -> ~ Nat.divide q m -> (k <= fuel)%nat ->
  strip_factor q fuel (q ^ k * m) = m.
Proof.
  intros q k; induction k as [| k' IH]; intros m fuel Hq Hnd Hkf.
  - cbn [Nat.pow]; rewrite Nat.mul_1_l.
    destruct fuel as [| f']; [reflexivity |].
    cbn [strip_factor].
    rewrite (proj2 (Nat.eqb_neq _ _)); [reflexivity |].
    intros H0; apply Hnd, nat_mod_0_iff_divide; [lia | exact H0].
  - destruct fuel as [| f']; [lia |].
    cbn [Nat.pow strip_factor].
    replace (q * q ^ k' * m)%nat with ((q ^ k' * m) * q)%nat by ring.
    rewrite Nat.Div0.mod_mul, Nat.eqb_refl, Nat.div_mul by lia.
    apply IH; [exact Hq | exact Hnd | lia].
Qed.

(** ========================================================================= *)
(** 2. VON MANGOLDT FUNCTION & PROPERTIES                                     *)
(** ========================================================================= *)

Definition von_mangoldt (n : nat) : R :=
  if Nat.ltb n 2 then 0
  else if Nat.eqb (strip_factor (spf n) n n) 1 then ln (INR (spf n))
  else 0.

Lemma von_mangoldt_0 : von_mangoldt 0 = 0.
Proof. reflexivity. Qed.

Lemma von_mangoldt_1 : von_mangoldt 1 = 0.
Proof. reflexivity. Qed.

Lemma ln_le_compat : forall x y, 0 < x -> x <= y -> ln x <= ln y.
Proof. intros x y Hx [Hlt | ->]; [left; apply ln_increasing; assumption | lra]. Qed.

Lemma von_mangoldt_nonneg : forall n, 0 <= von_mangoldt n.
Proof.
  intros n; unfold von_mangoldt.
  destruct (Nat.ltb_spec n 2) as [Hlt | Hge]; [lra |].
  destruct (Nat.eqb (strip_factor (spf n) n n) 1); [| lra].
  pose proof (proj1 (spf_spec n Hge)) as [H2 _].
  rewrite <- ln_1; apply ln_le_compat; [lra | replace 1 with (INR 1) by reflexivity; apply le_INR; lia].
Qed.

Lemma von_mangoldt_le_ln : forall n,
  (1 <= n)%nat -> von_mangoldt n <= ln (INR n).
Proof.
  intros n Hn; unfold von_mangoldt.
  destruct (Nat.ltb_spec n 2) as [Hlt | Hge].
  - assert (n = 1%nat) by lia; subst; replace (INR 1) with 1 by reflexivity; rewrite ln_1; lra.
  - pose proof (proj1 (spf_spec n Hge)) as [H2 Hle].
    destruct (Nat.eqb (strip_factor (spf n) n n) 1).
    + apply ln_le_compat; [apply lt_0_INR; lia | apply le_INR; lia].
    + rewrite <- ln_1; apply ln_le_compat; [lra | replace 1 with (INR 1) by reflexivity; apply le_INR; lia].
Qed.

Lemma spf_prime_pow : forall q k,
  Z.prime (Z.of_nat q) -> (1 <= k)%nat ->
  spf (q ^ k) = q.
Proof.
  intros q k Hq Hk.
  assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
  assert (Hqk : (2 <= q ^ k)%nat) by (destruct k; [lia | cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q k ltac:(lia)); nia]).
  destruct (spf_spec (q ^ k) Hqk) as [Hr [Hp [Hdiv Hmin]]].
  destruct (nat_prime_divide_pow q k (spf (q ^ k)) Hq ltac:(lia) Hdiv) as [j [Hj Heq]].
  destruct j as [| j']; [cbn [Nat.pow] in Heq; lia |].
  destruct (Nat.eq_dec (spf (q ^ k)) q) as [Hok | Hne]; [exact Hok | exfalso].
  assert (Hgt : (q < spf (q ^ k))%nat).
  { rewrite Heq; destruct j' as [| j'']; [cbn [Nat.pow] in Heq; lia |].
    cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q j'' ltac:(lia)); nia. }
  apply (Hmin q ltac:(lia)).
  destruct k as [| k']; [lia | exists (q ^ k')%nat; cbn [Nat.pow]; ring].
Qed.

Theorem von_mangoldt_prime_pow : forall q k,
  Z.prime (Z.of_nat q) -> (1 <= k)%nat ->
  von_mangoldt (q ^ k) = ln (INR q).
Proof.
  intros q k Hq Hk.
  assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
  assert (Hqk : (2 <= q ^ k)%nat) by (destruct k; [lia | cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q k ltac:(lia)); nia]).
  unfold von_mangoldt.
  rewrite (proj2 (Nat.ltb_ge _ _) Hqk).
  rewrite (spf_prime_pow q k Hq Hk).
  assert (Hk_le : (k <= q ^ k)%nat).
  { clear Hk Hqk; induction k as [| k' IH]; [lia |].
    cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q k' ltac:(lia)); nia. }
  rewrite (strip_factor_pow q k (q ^ k) Hqp Hk_le), Nat.eqb_refl; reflexivity.
Qed.

Theorem von_mangoldt_zero_of_coprime : forall a b,
  (2 <= a)%nat -> (2 <= b)%nat -> Nat.gcd a b = 1%nat ->
  von_mangoldt (a * b) = 0.
Proof.
  intros a b Ha Hb Hab.
  assert (H2 : (2 <= a * b)%nat) by nia.
  unfold von_mangoldt; rewrite (proj2 (Nat.ltb_ge _ _) H2).
  set (q := spf (a * b)).
  destruct (spf_spec (a * b) H2) as [Hqr [Hq [Hqdiv _]]].
  destruct (strip_prime_power q (a * b) ltac:(lia) ltac:(lia)) as [k [m [Hm1 [Hnd Heq]]]].
  assert (Hm2 : (2 <= m)%nat).
  { destruct (Nat.eq_dec m 1) as [Hm_is_1 | Hne]; [exfalso | lia].
    rewrite Hm_is_1, Nat.mul_1_r in Heq.
    assert (Hda : Nat.divide a (q ^ k)) by (exists b; rewrite <- Heq; ring).
    assert (Hdb : Nat.divide b (q ^ k)) by (exists a; rewrite <- Heq; ring).
    destruct (nat_prime_divide_pow q k a Hq ltac:(lia) Hda) as [ja [_ Hja]].
    destruct (nat_prime_divide_pow q k b Hq ltac:(lia) Hdb) as [jb [_ Hjb]].
    destruct ja as [| ja']; [cbn [Nat.pow] in Hja; lia |].
    destruct jb as [| jb']; [cbn [Nat.pow] in Hjb; lia |].
    assert (Hqa : Nat.divide q a) by (exists (q ^ ja')%nat; rewrite Hja; cbn [Nat.pow]; ring).
    assert (Hqb : Nat.divide q b) by (exists (q ^ jb')%nat; rewrite Hjb; cbn [Nat.pow]; ring).
    assert (Hq1 : Nat.divide q 1) by (rewrite <- Hab; apply Nat.gcd_greatest; assumption).
    apply Nat.divide_1_r in Hq1; lia. }
  assert (Hk_le : (k <= a * b)%nat).
  { assert (H1 : (k <= q ^ k)%nat).
    { clear - Hqr; induction k as [| k' IH]; [lia |].
      cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q k' ltac:(lia)); nia. }
    nia. }
  rewrite Heq at 2.
  rewrite (strip_factor_mul_coprime q k m (a * b) ltac:(lia) Hnd Hk_le).
  rewrite (proj2 (Nat.eqb_neq _ _)) by lia; reflexivity.
Qed.

(** ========================================================================= *)
(** 3. FUNDAMENTAL DOMAIN-SWITCH IDENTITY: sum_{d | n} Lambda(d) = ln n       *)
(** ========================================================================= *)

Lemma sum_von_mangoldt_prime_pow : forall q k,
  Z.prime (Z.of_nat q) ->
  Rsum_l (map von_mangoldt (divisors (q ^ k))) = ln (INR (q ^ k)).
Proof.
  intros q k Hq.
  assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
  assert (Hqk : (1 <= q ^ k)%nat) by (apply Nat.pow_lower_bound; lia).
  set (pows := map (fun j => (q ^ j)%nat) (seq 0 (S k))).
  assert (Hnd_pows : NoDup pows).
  { unfold pows.
    assert (Hinj : forall x y, (q ^ x)%nat = (q ^ y)%nat -> x = y).
    { intros x y Hxy; destruct (Nat.lt_trichotomy x y) as [Hlt | [Heq | Hgt]]; [| exact Heq |].
      - pose proof (pow_strict_mono q x y Hqp Hlt); lia.
      - pose proof (pow_strict_mono q y x Hqp Hgt); lia. }
    pose proof (seq_NoDup (S k) 0) as Hs.
    clear - Hs Hinj; induction Hs as [| a l Hni _ IH]; simpl; [constructor |].
    constructor; [| exact IH].
    intros Hin; apply in_map_iff in Hin; destruct Hin as [b [Heq Hb]]; apply Hinj in Heq; subst; contradiction. }
  assert (Hiff : forall d, In d (divisors (q ^ k)) <-> In d pows).
  { intros d; rewrite in_divisors_iff by exact Hqk; unfold pows; rewrite in_map_iff; split.
    - intros [Hd Hdiv]; destruct (nat_prime_divide_pow q k d Hq Hd Hdiv) as [j [Hj ->]].
      exists j; split; [reflexivity | apply in_seq; lia].
    - intros [j [<- Hj]]; apply in_seq in Hj; split; [apply Nat.pow_lower_bound; lia |].
      exists (q ^ (k - j))%nat; rewrite <- Nat.pow_add_r; f_equal; lia. }
  rewrite (Rsum_l_perm_eq von_mangoldt (divisors (q ^ k)) pows (divisors_NoDup _) Hnd_pows Hiff).
  unfold pows; rewrite map_map.
  clear Hqk Hnd_pows Hiff pows; induction k as [| k' IH].
  - cbn [seq map Rsum_l Nat.pow]; rewrite von_mangoldt_1; replace (INR 1) with 1 by reflexivity; rewrite ln_1; ring.
  - rewrite seq_S, map_app, Rsum_l_app, IH; cbn [map Rsum_l Nat.add].
    rewrite von_mangoldt_prime_pow by (assumption || lia).
    cbn [Nat.pow]; rewrite mult_INR, ln_mult by (apply lt_0_INR; (lia || (pose proof (Nat.pow_lower_bound q k' ltac:(lia)); lia))); ring.
Qed.

Theorem sum_div_von_mangoldt : forall n,
  (1 <= n)%nat ->
  Rsum_l (map von_mangoldt (divisors n)) = ln (INR n).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind; intros Hn.
  destruct (Nat.eq_dec n 1) as [-> | Hne1].
  - unfold divisors; simpl; rewrite von_mangoldt_1, ln_1; ring.
  - destruct (exists_prime_factor n ltac:(lia)) as [q [Hq Hqn]].
    assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
    destruct (strip_prime_power q n Hqp Hn) as [k [m [Hm1 [Hnd Heq]]]].
    assert (Hk1 : (1 <= k)%nat)
      by (destruct k; [cbn [Nat.pow] in Heq; rewrite Nat.mul_1_l in Heq; subst; contradiction | lia]).
    assert (Hmlt : (m < n)%nat)
      by (assert (2 <= q ^ k)%nat by (destruct k; [lia | cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q k ltac:(lia)); nia]); nia).
    assert (Hcop : Nat.gcd (q ^ k) m = 1%nat) by (apply coprime_prime_pow; assumption).
    assert (Ha : (1 <= q ^ k)%nat) by (apply Nat.pow_lower_bound; lia).
    set (a := (q ^ k)%nat).
    set (prod_list := flat_map (fun d1 => map (fun d2 => (d1 * d2)%nat) (divisors m)) (divisors a)).
    assert (Hnd_prod : NoDup prod_list).
    { unfold prod_list; pose proof (divisors_NoDup a) as Hnda; pose proof (divisors_NoDup m) as Hndm.
      assert (Hsub : forall d1, In d1 (divisors a) -> (1 <= d1)%nat /\ Nat.divide d1 a)
        by (intros d1 H; apply in_divisors_iff in H; [exact H | exact Ha]).
      clear - Hnda Hndm Hsub Hcop Hm1.
      induction (divisors a) as [| d1 l IHl]; simpl; [constructor |].
      inversion Hnda as [| ? ? Hni Hnda']; subst.
      assert (Hd1 : (1 <= d1)%nat /\ Nat.divide d1 a) by (apply Hsub; left; reflexivity).
      assert (Hnd_map : NoDup (map (fun d2 => (d1 * d2)%nat) (divisors m))).
      { clear - Hndm Hd1; induction Hndm as [| x l' Hnix _ IHm]; simpl; [constructor |].
        constructor; [| exact IHm].
        intros Hin; apply in_map_iff in Hin; destruct Hin as [y [Heq Hy]]; assert (y = x) by nia; subst; contradiction. }
      assert (Hdisj : forall x, In x (map (fun d2 => (d1 * d2)%nat) (divisors m)) ->
                                ~ In x (flat_map (fun u => map (fun d2 => (u * d2)%nat) (divisors m)) l)).
      { intros x Hx1 Hx2.
        apply in_map_iff in Hx1; destruct Hx1 as [d2 [<- Hd2]].
        apply in_flat_map in Hx2; destruct Hx2 as [u [Hu Hx2]].
        apply in_map_iff in Hx2; destruct Hx2 as [d2' [Heq' Hd2']].
        apply in_divisors_iff in Hd2; [| exact Hm1]; apply in_divisors_iff in Hd2'; [| exact Hm1].
        assert (Hu_div : (1 <= u)%nat /\ Nat.divide u a) by (apply Hsub; right; exact Hu).
        assert (Hg1 : Nat.gcd (d1 * d2) a = d1)
          by (apply gcd_mul_coprime_l; [apply (gcd_divide_coprime m a d2); [rewrite Nat.gcd_comm; exact Hcop | exact (proj2 Hd2)] | exact (proj2 Hd1)]).
        assert (Hg2 : Nat.gcd (u * d2') a = u)
          by (apply gcd_mul_coprime_l; [apply (gcd_divide_coprime m a d2'); [rewrite Nat.gcd_comm; exact Hcop | exact (proj2 Hd2')] | exact (proj2 Hu_div)]).
        rewrite <- Heq' in Hg1; rewrite Hg1 in Hg2; rewrite <- Hg2 in Hu; exact (Hni Hu). }
      assert (Hnd_tail : NoDup (flat_map (fun u => map (fun d2 => (u * d2)%nat) (divisors m)) l))
        by (apply IHl; [exact Hnda' | intros u Hu; apply Hsub; right; exact Hu]).
      clear - Hnd_map Hdisj Hnd_tail; induction Hnd_map as [| x l' Hnix _ IH']; simpl; [exact Hnd_tail |].
      constructor; [rewrite in_app_iff; intros [H1 | H2]; [contradiction | apply (Hdisj x (or_introl eq_refl) H2)] |
                    apply IH'; intros y Hy; apply Hdisj; right; exact Hy]. }
    assert (Hiff : forall d, In d (divisors (a * m)) <-> In d prod_list).
    { intros d; rewrite in_divisors_iff by nia; unfold prod_list; rewrite in_flat_map; split.
      - intros [Hd Hdiv]; pose proof (coprime_div_decomp a m d Hcop Hdiv) as Hdec.
        exists (Nat.gcd d a); split.
        + apply in_divisors_iff; [exact Ha | split; [destruct (Nat.gcd d a) eqn:Eg; [nia | lia] | apply Nat.gcd_divide_r]].
        + apply in_map_iff; exists (Nat.gcd d m); split; [symmetry; exact Hdec |].
          apply in_divisors_iff; [exact Hm1 | split; [destruct (Nat.gcd d m) eqn:Eg; [nia | lia] | apply Nat.gcd_divide_r]].
      - intros [d1 [Hd1 Hx]]; apply in_map_iff in Hx; destruct Hx as [d2 [<- Hd2]].
        apply in_divisors_iff in Hd1; [| exact Ha]; apply in_divisors_iff in Hd2; [| exact Hm1].
        split; [nia | destruct (proj2 Hd1) as [q1 Hq1]; destruct (proj2 Hd2) as [q2 Hq2];
                exists (q1 * q2)%nat; rewrite Hq1, Hq2; ring]. }
    rewrite Heq; fold a.
    rewrite (Rsum_l_perm_eq von_mangoldt (divisors (a * m)) prod_list (divisors_NoDup _) Hnd_prod Hiff).
    (* Evaluate flat_map: d1 = 1 gives sum over divisors m; d1 >= 2 gives von_mangoldt d1 (only d2 = 1 survives) *)
    assert (H1_in_m : In 1%nat (divisors m)) by (apply in_divisors_iff; [exact Hm1 | split; [lia | apply Nat.divide_1_l]]).
    assert (H1_in_a : In 1%nat (divisors a)) by (apply in_divisors_iff; [exact Ha | split; [lia | apply Nat.divide_1_l]]).
    assert (Hrow : forall d1, In d1 (divisors a) ->
      Rsum_l (map von_mangoldt (map (fun d2 => (d1 * d2)%nat) (divisors m))) =
      if Nat.eqb d1 1 then Rsum_l (map von_mangoldt (divisors m)) else von_mangoldt d1).
    { intros d1 Hd1; rewrite map_map.
      destruct (Nat.eqb_spec d1 1) as [-> | Hne].
      - f_equal; apply map_ext; intros d2; rewrite Nat.mul_1_l; reflexivity.
      - apply in_divisors_iff in Hd1; [| exact Ha].
        assert (Hd1_2 : (2 <= d1)%nat) by lia.
        destruct (in_split 1%nat (divisors m) H1_in_m) as [m1 [m2 Hm_eq]].
        pose proof (divisors_NoDup m) as Hndm; rewrite Hm_eq in Hndm.
        pose proof (NoDup_remove_2 m1 m2 1%nat Hndm) as Hni1.
        rewrite Hm_eq, map_app, Rsum_l_app; cbn [map Rsum_l]; rewrite Nat.mul_1_r.
        assert (Hzero : forall l, (forall d2, In d2 l -> In d2 (divisors m) /\ d2 <> 1%nat) ->
                  Rsum_l (map (fun x => von_mangoldt (d1 * x)) l) = 0).
        { intros l Hl; induction l as [| d2 l' IHl]; simpl; [ring |].
          destruct (Hl d2 (or_introl eq_refl)) as [Hd2 Hne2].
          apply in_divisors_iff in Hd2; [| exact Hm1].
          assert (Hcop12 : Nat.gcd d1 d2 = 1%nat).
          { apply (gcd_divide_coprime a d2 d1); [| exact (proj2 Hd1)].
            rewrite Nat.gcd_comm; apply (gcd_divide_coprime m a d2); [rewrite Nat.gcd_comm; exact Hcop | exact (proj2 Hd2)]. }
          rewrite (von_mangoldt_zero_of_coprime d1 d2 Hd1_2 ltac:(lia) Hcop12), IHl; [ring |].
          intros y Hy; apply Hl; right; exact Hy. }
        rewrite (Hzero m1), (Hzero m2); [ring | |].
        + intros y Hy; split; [rewrite Hm_eq, in_app_iff; right; right; exact Hy | intros ->; apply Hni1, in_app_iff; right; exact Hy].
        + intros y Hy; split; [rewrite Hm_eq, in_app_iff; left; exact Hy | intros ->; apply Hni1, in_app_iff; left; exact Hy]. }
    assert (Hflat : forall l, (forall d1, In d1 l -> In d1 (divisors a)) ->
      Rsum_l (map von_mangoldt (flat_map (fun d1 => map (fun d2 => (d1 * d2)%nat) (divisors m)) l)) =
      Rsum_l (map (fun d1 => if Nat.eqb d1 1 then Rsum_l (map von_mangoldt (divisors m)) else von_mangoldt d1) l)).
    { intros l Hl; induction l as [| d1 l' IHl]; simpl; [ring |].
      rewrite map_app, Rsum_l_app, (Hrow d1 (Hl d1 (or_introl eq_refl))), IHl; [ring |].
      intros y Hy; apply Hl; right; exact Hy. }
    unfold prod_list; rewrite (Hflat (divisors a) (fun _ H => H)).
    destruct (in_split 1%nat (divisors a) H1_in_a) as [a1 [a2 Ha_eq]].
    pose proof (divisors_NoDup a) as Hnda; rewrite Ha_eq in Hnda.
    pose proof (NoDup_remove_2 a1 a2 1%nat Hnda) as Hni1a.
    rewrite Ha_eq, !map_app, !Rsum_l_app; cbn [map Rsum_l Nat.eqb].
    assert (Hstrip1 : forall l, ~ In 1%nat l ->
      Rsum_l (map (fun d1 => if Nat.eqb d1 1 then Rsum_l (map von_mangoldt (divisors m)) else von_mangoldt d1) l) =
      Rsum_l (map von_mangoldt l)).
    { intros l Hni; induction l as [| x l' IHl]; simpl; [ring |].
      rewrite (proj2 (Nat.eqb_neq x 1)) by (intros ->; apply Hni; left; reflexivity).
      rewrite IHl by (intros H; apply Hni; right; exact H); ring. }
    rewrite (Hstrip1 a1), (Hstrip1 a2).
    + assert (Ha_sum : Rsum_l (map von_mangoldt a1) + Rsum_l (map von_mangoldt a2) = ln (INR a)).
      { pose proof (sum_von_mangoldt_prime_pow q k Hq) as Hpp; fold a in Hpp.
        rewrite Ha_eq, map_app, Rsum_l_app in Hpp; cbn [map Rsum_l] in Hpp; rewrite von_mangoldt_1 in Hpp; lra. }
      rewrite (IH m Hmlt Hm1), mult_INR, ln_mult by (apply lt_0_INR; lia); lra.
    + intros H; apply Hni1a, in_app_iff; right; exact H.
    + intros H; apply Hni1a, in_app_iff; left; exact H.
Qed.
