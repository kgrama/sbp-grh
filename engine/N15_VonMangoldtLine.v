(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N15_VonMangoldtLine.v — Pure 1D Von Mangoldt & Divisor-Log Domain-Switch Axis.

    Pure 1D arithmetic/log layer (zero P* imports, builds directly on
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

(** ========================================================================= *)
(** 5. CHEBYSHEV'S SHARP LINEAR UPPER BOUND: psi(X) <= (2 * ln 2) * X         *)
(** ========================================================================= *)

Definition chebyshev_psi (X : nat) : R :=
  Rsum_l (map von_mangoldt (seq 1 X)).

Definition chebyshev_T (X : nat) : R :=
  Rsum_l (map (fun n => ln (INR n)) (seq 1 X)).

Lemma seq_S_end : forall start len : nat,
  seq start (S len) = seq start len ++ [start + len]%nat.
Proof.
  intros start len. replace (S len) with (len + 1)%nat by lia.
  rewrite seq_app. reflexivity.
Qed.

Lemma chebyshev_T_eq_ln_fact : forall X : nat,
  chebyshev_T X = ln (INR (fact X)).
Proof.
  induction X as [| X' IH].
  - unfold chebyshev_T; simpl; rewrite ln_1; reflexivity.
  - unfold chebyshev_T in *.
    rewrite seq_S_end, !map_app, !Rsum_l_app; cbn [map Rsum_l].
    replace (1 + X')%nat with (S X') by lia.
    rewrite IH. change (fact (S X')) with (S X' * fact X')%nat.
    rewrite mult_INR, ln_mult; [ring | apply lt_0_INR; lia | apply lt_0_INR, lt_O_fact].
Qed.

Lemma div_S_indicator : forall X d : nat,
  (1 <= d)%nat ->
  ((S X) / d = X / d + if Nat.eqb ((S X) mod d) 0 then 1 else 0)%nat.
Proof.
  intros X d Hd.
  pose proof (Nat.div_mod X d ltac:(lia)) as HmX.
  pose proof (Nat.mod_upper_bound X d ltac:(lia)) as HrX.
  pose proof (Nat.div_mod (S X) d ltac:(lia)) as HmSX.
  pose proof (Nat.mod_upper_bound (S X) d ltac:(lia)) as HrSX.
  destruct (Nat.eqb_spec (S X mod d) 0) as [H0 | Hnz]; nia.
Qed.

Lemma Rsum_l_map_ext : forall (A : Type) (f g : A -> R) (l : list A),
  (forall x, In x l -> f x = g x) ->
  Rsum_l (map f l) = Rsum_l (map g l).
Proof.
  intros A f g l Hfg. induction l as [| a rest IH]; simpl; [reflexivity |].
  rewrite Hfg by (left; reflexivity).
  rewrite IH by (intros x Hx; apply Hfg; right; exact Hx).
  reflexivity.
Qed.

Lemma Rsum_l_map_add : forall (A : Type) (f g : A -> R) (l : list A),
  Rsum_l (map (fun x => f x + g x) l) = Rsum_l (map f l) + Rsum_l (map g l).
Proof.
  intros A f g l. induction l as [| a rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_l_map_sub : forall (A : Type) (f g : A -> R) (l : list A),
  Rsum_l (map (fun x => f x - g x) l) = Rsum_l (map f l) - Rsum_l (map g l).
Proof.
  intros A f g l. induction l as [| a rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_l_map_scale : forall {A : Type} (c : R) (g : A -> R) (l : list A),
  Rsum_l (map (fun x => c * g x) l) = c * Rsum_l (map g l).
Proof.
  intros A c g l. induction l as [| a rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_l_map_filter_indicator : forall (f : nat -> R) (p : nat -> bool) (l : list nat),
  Rsum_l (map (fun d => (if p d then 1 else 0) * f d) l) =
  Rsum_l (map f (filter p l)).
Proof.
  intros f p l. induction l as [| a rest IH]; simpl; [reflexivity |].
  destruct (p a); simpl; rewrite IH; ring.
Qed.

Lemma chebyshev_T_eq_div_sum : forall X : nat,
  chebyshev_T X = Rsum_l (map (fun d => INR (X / d) * von_mangoldt d) (seq 1 X)).
Proof.
  induction X as [| X' IH].
  - unfold chebyshev_T; simpl; reflexivity.
  - unfold chebyshev_T in *.
    rewrite seq_S_end, !map_app, !Rsum_l_app; cbn [map Rsum_l].
    replace (1 + X')%nat with (S X') by lia.
    rewrite IH, <- (sum_div_von_mangoldt (S X') ltac:(lia)).
    rewrite Nat.div_same by lia; simpl (INR 1).
    assert (Hsplit :
      Rsum_l (map (fun d => INR (S X' / d) * von_mangoldt d) (seq 1 X')) =
      Rsum_l (map (fun d => INR (X' / d) * von_mangoldt d) (seq 1 X')) +
      Rsum_l (map (fun d => (if Nat.eqb (S X' mod d) 0 then 1 else 0) * von_mangoldt d) (seq 1 X'))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_ext.
      intros d Hd. apply in_seq in Hd.
      rewrite (div_S_indicator X' d ltac:(lia)), plus_INR.
      destruct (Nat.eqb (S X' mod d) 0); simpl; ring. }
    rewrite Hsplit.
    assert (Hfilt :
      Rsum_l (map (fun d => (if Nat.eqb (S X' mod d) 0 then 1 else 0) * von_mangoldt d) (seq 1 X')) +
      1 * von_mangoldt (S X') =
      Rsum_l (map von_mangoldt (divisors (S X')))).
    { rewrite Rsum_l_map_filter_indicator.
      unfold divisors.
      rewrite (seq_S_end 1 X'), filter_app; cbn [filter].
      replace (1 + X')%nat with (S X') by lia.
      rewrite Nat.Div0.mod_same, Nat.eqb_refl, map_app, Rsum_l_app; cbn [map Rsum_l].
      ring. }
    lra.
Qed.

Lemma central_fact_le_pow4 : forall m : nat,
  (fact (2 * m) <= Nat.pow 4 m * (fact m * fact m))%nat /\
  (fact (2 * m + 1) <= Nat.pow 4 m * (fact m * fact (S m)))%nat.
Proof.
  induction m as [| m' [IH1 IH2]].
  - simpl; lia.
  - split.
    + replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
      change (fact (S (S (2 * m')))) with (S (S (2 * m')) * (S (2 * m') * fact (2 * m')))%nat.
      change (Nat.pow 4 (S m')) with (4 * Nat.pow 4 m')%nat.
      change (fact (S m')) with (S m' * fact m')%nat.
      assert (Hmul : (S (S (2 * m')) * S (2 * m') <= 4 * (S m' * S m'))%nat) by nia.
      nia.
    + replace (2 * S m' + 1)%nat with (S (S (2 * m' + 1)))%nat by lia.
      change (fact (S (S (2 * m' + 1)))) with (S (S (2 * m' + 1)) * (S (2 * m' + 1) * fact (2 * m' + 1)))%nat.
      change (Nat.pow 4 (S m')) with (4 * Nat.pow 4 m')%nat.
      change (fact (S (S m'))) with (S (S m') * fact (S m'))%nat.
      change (fact (S m')) with (S m' * fact m')%nat at 1.
      assert (Hmul : (S (S (2 * m' + 1)) * S (2 * m' + 1) <= 4 * (S m' * S (S m')))%nat) by nia.
      nia.
Qed.

Lemma ln_INR_pow4 : forall m : nat,
  ln (INR (Nat.pow 4 m)) = (2 * ln 2) * INR m.
Proof.
  induction m as [| m' IH].
  - cbn [Nat.pow INR]; rewrite ln_1; ring.
  - cbn [Nat.pow]. rewrite mult_INR, ln_mult.
    + rewrite IH.
      assert (H4 : ln (INR 4) = 2 * ln 2).
      { replace (INR 4) with (2 * 2) by (simpl; ring).
        rewrite ln_mult by lra; ring. }
      rewrite H4, S_INR; ring.
    + replace (INR 4) with 4 by (simpl; ring); lra.
    + apply lt_0_INR; clear; induction m'; simpl; lia.
Qed.

Lemma chebyshev_T_even_diff : forall m : nat,
  chebyshev_T (2 * m) - 2 * chebyshev_T m <= (2 * ln 2) * INR m.
Proof.
  intro m. rewrite !chebyshev_T_eq_ln_fact.
  pose proof (proj1 (central_fact_le_pow4 m)) as Hle.
  assert (Hpos1 : 0 < INR (fact (2 * m))) by (apply lt_0_INR, lt_O_fact).
  assert (Hposm : 0 < INR (fact m)) by (apply lt_0_INR, lt_O_fact).
  assert (Hpos4 : 0 < INR (Nat.pow 4 m)) by (apply lt_0_INR; clear; induction m; simpl; lia).
  assert (Hln : ln (INR (fact (2 * m))) <= ln (INR (Nat.pow 4 m * (fact m * fact m)))).
  { apply ln_le_compat; [exact Hpos1 | apply le_INR; exact Hle]. }
  rewrite !mult_INR, !ln_mult in Hln by nra.
  rewrite ln_INR_pow4 in Hln. lra.
Qed.

Lemma chebyshev_T_odd_diff : forall m : nat,
  chebyshev_T (2 * m + 1) - chebyshev_T m - chebyshev_T (S m) <= (2 * ln 2) * INR m.
Proof.
  intro m. rewrite !chebyshev_T_eq_ln_fact.
  pose proof (proj2 (central_fact_le_pow4 m)) as Hle.
  assert (Hpos1 : 0 < INR (fact (2 * m + 1))) by (apply lt_0_INR, lt_O_fact).
  assert (Hposm : 0 < INR (fact m)) by (apply lt_0_INR, lt_O_fact).
  assert (Hpossm : 0 < INR (fact (S m))) by (apply lt_0_INR, lt_O_fact).
  assert (Hpos4 : 0 < INR (Nat.pow 4 m)) by (apply lt_0_INR; clear; induction m; simpl; lia).
  assert (Hln : ln (INR (fact (2 * m + 1))) <= ln (INR (Nat.pow 4 m * (fact m * fact (S m))))).
  { apply ln_le_compat; [exact Hpos1 | apply le_INR; exact Hle]. }
  rewrite !mult_INR, !ln_mult in Hln by nra.
  rewrite ln_INR_pow4 in Hln. lra.
Qed.

Lemma Rsum_l_map_le : forall (A : Type) (f g : A -> R) (l : list A),
  (forall x, In x l -> f x <= g x) ->
  Rsum_l (map f l) <= Rsum_l (map g l).
Proof.
  intros A f g l Hfg. induction l as [| a rest IH]; simpl; [lra |].
  pose proof (Hfg a (or_introl eq_refl)).
  pose proof (IH (fun x Hx => Hfg x (or_intror Hx))). lra.
Qed.

Lemma chebyshev_psi_even_step : forall m : nat,
  chebyshev_psi (2 * m) - chebyshev_psi m <= chebyshev_T (2 * m) - 2 * chebyshev_T m.
Proof.
  intro m. rewrite !chebyshev_T_eq_div_sum. unfold chebyshev_psi.
  replace (2 * m)%nat with (m + m)%nat by lia.
  rewrite (seq_app m m 1), !map_app, !Rsum_l_app.
  replace (1 + m)%nat with (S m) by lia.
  assert (Hlo :
    0 <= Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m)) -
         2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m))).
  { assert (H2 : 2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) =
                 Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m))).
    { clear. induction (seq 1 m) as [| a rest IH]; simpl; [ring | rewrite <- IH; ring]. }
    rewrite H2.
    assert (Hle : Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m)) <=
                  Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m))).
    { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      assert (Hdiv : (2 * (m / d) <= (m + m) / d)%nat).
      { pose proof (Nat.div_mod m d ltac:(lia)) as Hm.
        pose proof (Nat.div_mod (m + m) d ltac:(lia)) as H2m.
        pose proof (Nat.mod_upper_bound (m + m) d ltac:(lia)) as Hr. nia. }
      replace (2 * INR (m / d)) with (INR (2 * (m / d))) by (rewrite mult_INR; simpl; ring).
      apply le_INR; exact Hdiv. }
    lra. }
  assert (Hhi :
    Rsum_l (map von_mangoldt (seq (S m) m)) <=
    Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq (S m) m))).
  { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    assert (Hdiv1 : (1 <= (m + m) / d)%nat).
    { pose proof (Nat.div_mod (m + m) d ltac:(lia)).
      pose proof (Nat.mod_upper_bound (m + m) d ltac:(lia)). nia. }
    pose proof (von_mangoldt_nonneg d).
    assert (H1 : 1 <= INR ((m + m) / d))
      by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hdiv1).
    nra. }
  lra.
Qed.

Lemma chebyshev_psi_odd_step : forall m : nat,
  chebyshev_psi (2 * m + 1) - chebyshev_psi (S m) <=
  chebyshev_T (2 * m + 1) - chebyshev_T m - chebyshev_T (S m).
Proof.
  intro m. rewrite !chebyshev_T_eq_div_sum. unfold chebyshev_psi.
  replace (2 * m + 1)%nat with (S m + m)%nat by lia.
  rewrite (seq_app (S m) m 1), !map_app, !Rsum_l_app.
  replace (1 + S m)%nat with (S (S m)) by lia.
  assert (Hsm_extend :
    Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) =
    Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 (S m)))).
  { rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + m)%nat with (S m) by lia.
    rewrite Nat.div_small by lia; simpl (INR 0); ring. }
  rewrite Hsm_extend.
  assert (Hlo :
    0 <= Rsum_l (map (fun d => INR ((S m + m) / d) * von_mangoldt d) (seq 1 (S m))) -
         Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 (S m))) -
         Rsum_l (map (fun d => INR (S m / d) * von_mangoldt d) (seq 1 (S m)))).
  { assert (Hsum :
      Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 (S m))) +
      Rsum_l (map (fun d => INR (S m / d) * von_mangoldt d) (seq 1 (S m))) =
      Rsum_l (map (fun d => (INR (m / d) + INR (S m / d)) * von_mangoldt d) (seq 1 (S m)))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_ext. intros d _; ring. }
    assert (Hle :
      Rsum_l (map (fun d => (INR (m / d) + INR (S m / d)) * von_mangoldt d) (seq 1 (S m))) <=
      Rsum_l (map (fun d => INR ((S m + m) / d) * von_mangoldt d) (seq 1 (S m)))).
    { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      rewrite <- plus_INR. apply le_INR.
      pose proof (Nat.div_mod m d ltac:(lia)).
      pose proof (Nat.div_mod (S m) d ltac:(lia)).
      pose proof (Nat.div_mod (S m + m) d ltac:(lia)).
      pose proof (Nat.mod_upper_bound (S m + m) d ltac:(lia)). nia. }
    lra. }
  assert (Hhi :
    Rsum_l (map von_mangoldt (seq (S (S m)) m)) <=
    Rsum_l (map (fun d => INR ((S m + m) / d) * von_mangoldt d) (seq (S (S m)) m))).
  { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    assert (Hdiv1 : (1 <= (S m + m) / d)%nat).
    { pose proof (Nat.div_mod (S m + m) d ltac:(lia)).
      pose proof (Nat.mod_upper_bound (S m + m) d ltac:(lia)). nia. }
    pose proof (von_mangoldt_nonneg d).
    assert (H1 : 1 <= INR ((S m + m) / d))
      by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hdiv1).
    nra. }
  lra.
Qed.

(** CHEBYSHEV'S SHARP LINEAR UPPER BOUND (1852):
      [chebyshev_psi X <= (2 * ln 2) * INR X] for ALL [X : nat]! *)
Theorem chebyshev_psi_upper : forall X : nat,
  chebyshev_psi X <= (2 * ln 2) * INR X.
Proof.
  intro X. induction X as [X IH] using lt_wf_ind.
  destruct X as [| X1].
  - unfold chebyshev_psi; simpl; lra.
  - destruct X1 as [| X2].
    + unfold chebyshev_psi; cbn [seq map Rsum_l INR]; rewrite von_mangoldt_1.
      assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra). lra.
    + set (N := S (S X2)).
      destruct (Nat.even N) eqn:Hev.
      * assert (Hm : (N = 2 * (N / 2))%nat).
        { apply Nat.even_spec in Hev. destruct Hev as [k Hk].
          rewrite Hk, Nat.mul_comm, Nat.div_mul by lia. ring. }
        set (m := (N / 2)%nat) in *.
        assert (Hmlt : (m < N)%nat) by lia.
        pose proof (IH m Hmlt) as IHm.
        pose proof (chebyshev_psi_even_step m) as Hstep.
        pose proof (chebyshev_T_even_diff m) as HT.
        rewrite Hm, mult_INR; simpl (INR 2). lra.
      * assert (Hm : (N = 2 * (N / 2) + 1)%nat).
        { pose proof (Nat.div_mod N 2 ltac:(lia)).
          destruct (Nat.odd N) eqn:Hod.
          - apply Nat.odd_spec in Hod. destruct Hod as [k Hk].
            assert (Hdiv : (N / 2 = k)%nat).
            { rewrite Hk. replace (2 * k + 1)%nat with (1 + k * 2)%nat by lia.
              rewrite Nat.div_add by lia. simpl; lia. }
            lia.
          - rewrite <- Nat.negb_even, Hev in Hod; discriminate. }
        set (m := (N / 2)%nat) in *.
        assert (Hmlt : (S m < N)%nat) by lia.
        pose proof (IH (S m) Hmlt) as IHsm.
        pose proof (chebyshev_psi_odd_step m) as Hstep.
        pose proof (chebyshev_T_odd_diff m) as HT.
        rewrite Hm, plus_INR, mult_INR, S_INR in *; simpl (INR 2) in *; simpl (INR 1) in *.
        lra.
Qed.

(** ========================================================================= *)
(** 6. CHEBYSHEV'S LINEAR LOWER BOUND: psi(X) >= (ln 2 / 3) * X (X >= 2)      *)
(**    AND MERTENS' FIRST THEOREM: |sum_{d<=X} Lambda(d)/d - ln X| <= 2 ln 2  *)
(** ========================================================================= *)

Lemma central_fact_ge_pow2 : forall m : nat,
  (Nat.pow 2 m * (fact m * fact m) <= fact (2 * m))%nat.
Proof.
  induction m as [| m' IH].
  - simpl; lia.
  - replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
    change (fact (S (S (2 * m')))) with (S (S (2 * m')) * (S (2 * m') * fact (2 * m')))%nat.
    change (Nat.pow 2 (S m')) with (2 * Nat.pow 2 m')%nat.
    change (fact (S m')) with (S m' * fact m')%nat.
    assert (Hmul : (2 * (S m' * S m') <= S (S (2 * m')) * S (2 * m'))%nat) by nia.
    nia.
Qed.

Lemma ln_INR_pow2 : forall m : nat,
  ln (INR (Nat.pow 2 m)) = ln 2 * INR m.
Proof.
  induction m as [| m' IH].
  - cbn [Nat.pow INR]; rewrite ln_1; ring.
  - cbn [Nat.pow]. rewrite mult_INR, ln_mult.
    + replace (INR 2) with 2 by (simpl; lra); rewrite IH, S_INR; ring.
    + replace (INR 2) with 2 by (simpl; lra); lra.
    + apply lt_0_INR; clear; induction m'; simpl; lia.
Qed.

Lemma chebyshev_T_even_diff_lower : forall m : nat,
  ln 2 * INR m <= chebyshev_T (2 * m) - 2 * chebyshev_T m.
Proof.
  intro m. rewrite !chebyshev_T_eq_ln_fact.
  pose proof (central_fact_ge_pow2 m) as Hge.
  assert (Hpos1 : 0 < INR (fact (2 * m))) by (apply lt_0_INR, lt_O_fact).
  assert (Hposm : 0 < INR (fact m)) by (apply lt_0_INR, lt_O_fact).
  assert (Hpos2 : 0 < INR (Nat.pow 2 m)) by (apply lt_0_INR; clear; induction m; simpl; lia).
  assert (Hln : ln (INR (Nat.pow 2 m * (fact m * fact m))) <= ln (INR (fact (2 * m)))).
  { apply ln_le_compat; [rewrite !mult_INR; apply Rmult_lt_0_compat; [exact Hpos2 | nra] | apply le_INR; exact Hge]. }
  rewrite !mult_INR, !ln_mult in Hln by nra.
  rewrite ln_INR_pow2 in Hln. lra.
Qed.

Lemma chebyshev_T_even_diff_le_psi : forall m : nat,
  chebyshev_T (2 * m) - 2 * chebyshev_T m <= chebyshev_psi (2 * m).
Proof.
  intro m. rewrite !chebyshev_T_eq_div_sum. unfold chebyshev_psi.
  replace (2 * m)%nat with (m + m)%nat by lia.
  rewrite (seq_app m m 1), !map_app, !Rsum_l_app.
  replace (1 + m)%nat with (S m) by lia.
  assert (Hlo :
    Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m)) -
    2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) <=
    Rsum_l (map von_mangoldt (seq 1 m))).
  { assert (H2 : 2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) =
                 Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m))).
    { clear. induction (seq 1 m) as [| a rest IH]; simpl; [ring | rewrite <- IH; ring]. }
    rewrite H2.
    assert (Hle :
      Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m)) <=
      Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m)) +
      Rsum_l (map von_mangoldt (seq 1 m))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      replace ((2 * INR (m / d)) * von_mangoldt d + von_mangoldt d)
        with ((2 * INR (m / d) + 1) * von_mangoldt d) by ring.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      assert (Hdiv : ((m + m) / d <= 2 * (m / d) + 1)%nat).
      { pose proof (Nat.div_mod m d ltac:(lia)) as Hm.
        pose proof (Nat.mod_upper_bound m d ltac:(lia)) as Hrm.
        pose proof (Nat.div_mod (m + m) d ltac:(lia)) as H2m. nia. }
      replace (2 * INR (m / d) + 1) with (INR (2 * (m / d) + 1))
        by (rewrite plus_INR, mult_INR; simpl; ring).
      apply le_INR; exact Hdiv. }
    lra. }
  assert (Hhi :
    Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq (S m) m)) <=
    Rsum_l (map von_mangoldt (seq (S m) m))).
  { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    assert (Hdiv1 : ((m + m) / d <= 1)%nat).
    { pose proof (Nat.div_mod (m + m) d ltac:(lia)). nia. }
    pose proof (von_mangoldt_nonneg d).
    assert (H1 : INR ((m + m) / d) <= 1)
      by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hdiv1).
    nra. }
  lra.
Qed.

Lemma chebyshev_psi_mono : forall a b : nat,
  (a <= b)%nat -> chebyshev_psi a <= chebyshev_psi b.
Proof.
  intros a b Hab. unfold chebyshev_psi.
  replace b with (a + (b - a))%nat by lia.
  rewrite seq_app, map_app, Rsum_l_app.
  assert (Hnn : 0 <= Rsum_l (map von_mangoldt (seq (1 + a) (b - a)))).
  { clear. induction (seq (1 + a) (b - a)) as [| x rest IH]; simpl; [lra |].
    pose proof (von_mangoldt_nonneg x); lra. }
  lra.
Qed.

(** CHEBYSHEV'S LINEAR LOWER BOUND (1852):
    For all even [2 * m], [psi(2 * m) >= ln 2 * m = (ln 2 / 2) * (2 * m)];
    and for ALL [X >= 2], [psi(X) >= (ln 2 / 3) * X]! *)
Theorem chebyshev_psi_lower_even : forall m : nat,
  ln 2 * INR m <= chebyshev_psi (2 * m).
Proof.
  intro m.
  eapply Rle_trans; [apply chebyshev_T_even_diff_lower | apply chebyshev_T_even_diff_le_psi].
Qed.

Theorem chebyshev_psi_lower : forall X : nat,
  (2 <= X)%nat ->
  (ln 2 / 3) * INR X <= chebyshev_psi X.
Proof.
  intros X HX.
  set (m := (X / 2)%nat).
  assert (Hm1 : (1 <= m)%nat)
    by (unfold m; pose proof (Nat.div_mod X 2 ltac:(lia)); pose proof (Nat.mod_upper_bound X 2 ltac:(lia)); lia).
  assert (H2m_le : (2 * m <= X)%nat) by (unfold m; pose proof (Nat.div_mod X 2 ltac:(lia)); lia).
  assert (HX_le : (X <= 3 * m)%nat)
    by (unfold m; pose proof (Nat.div_mod X 2 ltac:(lia)); pose proof (Nat.mod_upper_bound X 2 ltac:(lia)); lia).
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hm_real : INR X <= 3 * INR m)
    by (replace (3 * INR m) with (INR (3 * m)) by (rewrite mult_INR; simpl; ring); apply le_INR; exact HX_le).
  eapply Rle_trans; [| apply chebyshev_psi_mono; exact H2m_le].
  eapply Rle_trans; [| apply chebyshev_psi_lower_even].
  nra.
Qed.

(** Two-sided Chebyshev Theta(X) sandwich for all [X >= 2]. *)
Theorem chebyshev_psi_theta_sandwich : forall X : nat,
  (2 <= X)%nat ->
  (ln 2 / 3) * INR X <= chebyshev_psi X /\ chebyshev_psi X <= (2 * ln 2) * INR X.
Proof.
  intros X HX; split; [apply chebyshev_psi_lower; exact HX | apply chebyshev_psi_upper].
Qed.

(** MERTENS' FIRST THEOREM (1874):
      [mertens_sum X := sum_{d=1}^{X} Lambda(d) / d]
    satisfies [ln X - 1 <= mertens_sum X <= ln X + 2 * ln 2] for ALL [X >= 1]. *)
Definition mertens_sum (X : nat) : R :=
  Rsum_l (map (fun d => von_mangoldt d / INR d) (seq 1 X)).

Lemma ln_1_plus_le : forall u : R,
  0 <= u -> ln (1 + u) <= u.
Proof.
  intros u Hu.
  rewrite <- (ln_exp u) at 2.
  apply ln_le_compat; [lra |].
  apply exp_ineq1_le.
Qed.

Lemma chebyshev_T_upper_XlnX : forall X : nat,
  (1 <= X)%nat -> chebyshev_T X <= INR X * ln (INR X).
Proof.
  intros X HX. unfold chebyshev_T.
  assert (Hconst : INR X * ln (INR X) = Rsum_l (map (fun _ => ln (INR X)) (seq 1 X))).
  { clear. induction X as [| k IH]; [simpl; ring |].
    rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    assert (Hlen : forall l c, Rsum_l (map (fun _ : nat => c) l) = INR (length l) * c).
    { intros l c; induction l as [| a r IHr]; simpl; [ring | rewrite IHr; destruct (length r); simpl; ring]. }
    rewrite Hlen, length_seq, S_INR; ring. }
  rewrite Hconst. apply Rsum_l_map_le. intros k Hk. apply in_seq in Hk.
  apply ln_le_compat; [apply lt_0_INR; lia | apply le_INR; lia].
Qed.

Lemma chebyshev_T_lower_XlnX : forall X : nat,
  (1 <= X)%nat -> INR X * ln (INR X) - INR X <= chebyshev_T X.
Proof.
  intros X HX. induction X as [| k IH]; [lia |].
  destruct k as [| k'].
  - unfold chebyshev_T; cbn [seq map Rsum_l INR]; rewrite ln_1; lra.
  - set (n := S k') in *.
    assert (Hn : (1 <= n)%nat) by (unfold n; lia).
    pose proof (IH Hn) as IHn.
    unfold chebyshev_T in *.
    rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + n)%nat with (S n) by lia.
    assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
    assert (HsnR : 0 < INR (S n)) by (apply lt_0_INR; lia).
    assert (Hstep : INR n * (ln (INR (S n)) - ln (INR n)) <= 1).
    { assert (Hdiff : ln (INR (S n)) - ln (INR n) = ln (1 + / INR n)).
      { replace (1 + / INR n) with (INR (S n) * / INR n) by (rewrite S_INR; field; lra).
        rewrite ln_mult, ln_Rinv by (try assumption; apply Rinv_0_lt_compat; exact HnR). ring. }
      rewrite Hdiff.
      assert (Hinv : 0 <= / INR n) by (left; apply Rinv_0_lt_compat; exact HnR).
      pose proof (ln_1_plus_le (/ INR n) Hinv) as Hle.
      assert (Hmul : INR n * ln (1 + / INR n) <= INR n * / INR n) by nra.
      replace (INR n * / INR n) with 1 in Hmul by (field; lra).
      exact Hmul. }
    replace (INR (S n) * ln (INR (S n)) - INR (S n))
      with ((INR n * ln (INR n) - INR n) + INR n * (ln (INR (S n)) - ln (INR n)) - 1 + ln (INR (S n)))
      by (set (Lsn := ln (INR (S n))); rewrite S_INR; ring).
    lra.
Qed.

Lemma chebyshev_T_mertens_sandwich : forall X : nat,
  (1 <= X)%nat ->
  INR X * mertens_sum X - chebyshev_psi X <= chebyshev_T X /\
  chebyshev_T X <= INR X * mertens_sum X.
Proof.
  intros X HX. rewrite chebyshev_T_eq_div_sum. unfold mertens_sum, chebyshev_psi.
  assert (Hsc : INR X * Rsum_l (map (fun d => von_mangoldt d / INR d) (seq 1 X)) =
                Rsum_l (map (fun d => (INR X / INR d) * von_mangoldt d) (seq 1 X))).
  { clear. induction (seq 1 X) as [| a rest IH]; simpl; [ring | rewrite Rmult_plus_distr_l, IH; unfold Rdiv; ring]. }
  rewrite Hsc. split.
  - assert (Hle :
      Rsum_l (map (fun d => (INR X / INR d) * von_mangoldt d) (seq 1 X)) <=
      Rsum_l (map (fun d => INR (X / d) * von_mangoldt d) (seq 1 X)) +
      Rsum_l (map von_mangoldt (seq 1 X))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      replace (INR (X / d) * von_mangoldt d + von_mangoldt d)
        with ((INR (X / d) + 1) * von_mangoldt d) by ring.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      assert (HdR : 0 < INR d) by (apply lt_0_INR; lia).
      assert (Hdm : (X < d * (X / d + 1))%nat).
      { pose proof (Nat.div_mod X d ltac:(lia)).
        pose proof (Nat.mod_upper_bound X d ltac:(lia)). nia. }
      assert (Hreal : INR X <= INR d * (INR (X / d) + 1)).
      { replace (INR d * (INR (X / d) + 1)) with (INR (d * (X / d + 1)))
          by (rewrite mult_INR, plus_INR; simpl; ring).
        left; apply lt_INR; exact Hdm. }
      apply (Rmult_le_reg_r (INR d)); [exact HdR |].
      replace (INR X / INR d * INR d) with (INR X) by (field; lra). lra. }
    lra.
  - apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
    assert (HdR : 0 < INR d) by (apply lt_0_INR; lia).
    assert (Hdm : (d * (X / d) <= X)%nat) by (pose proof (Nat.div_mod X d ltac:(lia)); nia).
    assert (Hreal : INR d * INR (X / d) <= INR X)
      by (rewrite <- mult_INR; apply le_INR; exact Hdm).
    apply (Rmult_le_reg_r (INR d)); [exact HdR |].
    replace (INR X / INR d * INR d) with (INR X) by (field; lra). lra.
Qed.

Theorem mertens_first_theorem : forall X : nat,
  (1 <= X)%nat ->
  ln (INR X) - 1 <= mertens_sum X /\
  mertens_sum X <= ln (INR X) + 2 * ln 2.
Proof.
  intros X HX.
  assert (HXR : 0 < INR X) by (apply lt_0_INR; lia).
  destruct (chebyshev_T_mertens_sandwich X HX) as [Hlo Hhi].
  pose proof (chebyshev_T_lower_XlnX X HX) as HTlo.
  pose proof (chebyshev_T_upper_XlnX X HX) as HThi.
  pose proof (chebyshev_psi_upper X) as Hpsi.
  split.
  - apply (Rmult_le_reg_l (INR X)); [exact HXR |].
    replace (INR X * (ln (INR X) - 1)) with (INR X * ln (INR X) - INR X) by ring. lra.
  - apply (Rmult_le_reg_l (INR X)); [exact HXR |].
    replace (INR X * (ln (INR X) + 2 * ln 2)) with (INR X * ln (INR X) + (2 * ln 2) * INR X) by ring. lra.
Qed.

Theorem mertens_first_abs_bound : forall X : nat,
  (1 <= X)%nat ->
  Rabs (mertens_sum X - ln (INR X)) <= 2 * ln 2.
Proof.
  intros X HX.
  destruct (mertens_first_theorem X HX) as [Hlo Hhi].
  assert (H1_lt : 1 <= 2 * ln 2).
  { assert (He_le_4 : exp 1 <= 4).
    { (* exp 1 < 3 <= 4, or simply ln 4 = 2 * ln 2 >= 1 since exp 1 <= 4 *)
      assert (Hhalf : 1 + (- / 2) <= exp (- / 2)).
      { apply exp_ineq1_le. }
      assert (He12 : exp (/ 2) <= 2).
      { rewrite exp_Ropp in Hhalf.
        assert (Hep : 0 < exp (/ 2)) by apply exp_pos.
        apply (Rmult_le_reg_r (/ exp (/ 2))); [apply Rinv_0_lt_compat; exact Hep |].
        replace (exp (/ 2) * / exp (/ 2)) with 1 by (field; lra). lra. }
      replace 1 with (/ 2 + / 2) by lra. rewrite exp_plus. pose proof (exp_pos (/ 2)); nra. }
    assert (Hln : ln (exp 1) <= ln 4) by (apply ln_le_compat; [apply exp_pos | exact He_le_4]).
    rewrite ln_exp in Hln.
    replace 4 with (2 * 2) in Hln by ring. rewrite ln_mult in Hln by lra. lra. }
  unfold Rabs; destruct Rcase_abs; lra.
Qed.
