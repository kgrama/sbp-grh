(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N14_DivisorConvLine.v — Pure 1D Divisor Convolution Axis for Quadratic Legendre
    Characters (1 * qleg_p)(n) = sum_{d | n} qleg p d.

    Pure 1D arithmetic layer (zero P* imports, builds directly on N12_QuadraticLine):
      1. `divisors n` and `div_conv_qleg p n := sum_{d | n} qleg p d`.
      2. Coprime divisor bijection `d <-> (gcd d a, gcd d b)` and multiplicativity
         `div_conv_qleg_mul : gcd a b = 1 -> a(m*n) = a(m) * a(n)`.
      3. Prime-power exact evaluation `div_conv_qleg p (q^k) = sum_{j=0}^k qleg(q)^j`,
         yielding `>= 0` for all `k` and `>= 1` for even `k`.
      4. Strong-induction factoring into prime powers:
         - `div_conv_qleg_nonneg : 1 <= n -> 0 <= div_conv_qleg p n`
         - `div_conv_qleg_sq_ge_1 : 1 <= m -> 1 <= div_conv_qleg p (m * m)`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms (Closed under
    the global context). *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia List.
Import ListNotations.
From SBP Require Import N12_QuadraticLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. LIST SUMS & DIVISOR CONVOLUTION DEFINITION                             *)
(** ========================================================================= *)

Fixpoint Zsum_l (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: rest => x + Zsum_l rest
  end.

Lemma Zsum_l_app : forall l1 l2,
  Zsum_l (l1 ++ l2) = Zsum_l l1 + Zsum_l l2.
Proof.
  induction l1 as [| a l1' IH]; intros l2; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Zsum_l_scale : forall c l,
  Zsum_l (map (fun x => c * x) l) = c * Zsum_l l.
Proof.
  intros c l; induction l as [| a l' IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Zsum_l_perm_eq : forall {A : Type} (f : A -> Z) (l1 l2 : list A),
  NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 <-> In x l2) ->
  Zsum_l (map f l1) = Zsum_l (map f l2).
Proof.
  intros A f l1. induction l1 as [| a l1' IH]; intros l2 Hnd1 Hnd2 Hiff.
  - destruct l2 as [| b l2']; [reflexivity | exfalso; apply (proj2 (Hiff b) (or_introl eq_refl))].
  - assert (Ha : In a l2) by (apply (proj1 (Hiff a)); left; reflexivity).
    destruct (in_split a l2 Ha) as [l2a [l2b ->]].
    rewrite map_app, Zsum_l_app; cbn [map Zsum_l].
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
    rewrite (IH (l2a ++ l2b) Hnd1' Hnd2' Hiff'), map_app, Zsum_l_app; ring.
Qed.

Lemma NoDup_filter_l : forall {A : Type} (f : A -> bool) (l : list A),
  NoDup l -> NoDup (filter f l).
Proof.
  intros A f l Hnd; induction Hnd as [| a l' Hni _ IH]; simpl; [constructor |].
  destruct (f a); [constructor; [intros Hin; apply filter_In in Hin; exact (Hni (proj1 Hin)) | exact IH] | exact IH].
Qed.

Definition divisors (n : nat) : list nat :=
  filter (fun d => Nat.eqb (n mod d) 0) (seq 1 n).

Definition div_conv_qleg (p : Z) (n : nat) : Z :=
  Zsum_l (map (fun d => qleg p (Z.of_nat d)) (divisors n)).

Lemma divisors_NoDup : forall n, NoDup (divisors n).
Proof.
  intros n; apply NoDup_filter_l, seq_NoDup.
Qed.

Lemma nat_mod_0_iff_divide : forall n d : nat,
  (1 <= d)%nat -> ((n mod d)%nat = 0%nat <-> Nat.divide d n).
Proof.
  intros n d Hd; split.
  - intros H0; exists (n / d)%nat; pose proof (Nat.div_mod n d ltac:(lia)); lia.
  - intros [k ->]; rewrite Nat.Div0.mod_mul; reflexivity.
Qed.

Lemma in_divisors_iff : forall n d,
  (1 <= n)%nat ->
  In d (divisors n) <-> ((1 <= d)%nat /\ Nat.divide d n).
Proof.
  intros n d Hn; unfold divisors; rewrite filter_In, in_seq, Nat.eqb_eq; split.
  - intros [Hr Hmod].
    split; [lia | apply nat_mod_0_iff_divide; [lia | exact Hmod]].
  - intros [Hd Hdiv].
    assert (Hle : (d <= n)%nat) by (apply Nat.divide_pos_le; [lia | exact Hdiv]).
    split; [lia | apply nat_mod_0_iff_divide; [lia | exact Hdiv]].
Qed.

Lemma div_conv_qleg_1 : forall p,
  Z.prime p -> 2 < p -> div_conv_qleg p 1 = 1.
Proof.
  intros p Hp Hp2; unfold div_conv_qleg, divisors; simpl.
  rewrite qleg_1 by assumption; ring.
Qed.

(** ========================================================================= *)
(** 2. COPRIME DIVISOR BIJECTION & MULTIPLICATIVITY                           *)
(** ========================================================================= *)

Lemma gcd_divide_coprime : forall a b d,
  Nat.gcd a b = 1%nat -> Nat.divide d a -> Nat.gcd d b = 1%nat.
Proof.
  intros a b d Hab Hda.
  apply Nat.divide_1_r.
  rewrite <- Hab.
  apply Nat.gcd_greatest; [eapply Nat.divide_trans; [apply Nat.gcd_divide_l | exact Hda] | apply Nat.gcd_divide_r].
Qed.

Lemma gcd_mul_coprime_l : forall d1 d2 a,
  Nat.gcd d2 a = 1%nat -> Nat.divide d1 a ->
  Nat.gcd (d1 * d2) a = d1.
Proof.
  intros d1 d2 a Hd2a Hd1a.
  destruct Hd1a as [q ->].
  rewrite Nat.mul_comm with (n := q) (m := d1), Nat.gcd_mul_mono_l.
  assert (Hq : Nat.gcd d2 q = 1%nat).
  { rewrite Nat.gcd_comm; apply (gcd_divide_coprime (q * d1) d2 q); [rewrite Nat.gcd_comm; exact Hd2a | exists d1; ring]. }
  rewrite Hq; ring.
Qed.

Lemma coprime_div_decomp : forall a b d,
  Nat.gcd a b = 1%nat -> Nat.divide d (a * b) ->
  d = (Nat.gcd d a * Nat.gcd d b)%nat.
Proof.
  intros a b d Hab Hdiv.
  set (d1 := Nat.gcd d a); set (d2 := Nat.gcd d b).
  assert (Hcop : Nat.gcd d1 d2 = 1%nat).
  { apply (gcd_divide_coprime a d2 d1).
    - rewrite Nat.gcd_comm; apply (gcd_divide_coprime b a d2); [rewrite Nat.gcd_comm; exact Hab | apply Nat.gcd_divide_r].
    - apply Nat.gcd_divide_r. }
  assert (H1 : Nat.divide (d1 * d2) d).
  { destruct (Nat.gcd_divide_l d a) as [k Hk].
    fold d1 in Hk.
    assert (Hd2k : Nat.divide d2 k).
    { apply (Nat.gauss d2 d1 k); [rewrite Nat.mul_comm, <- Hk; apply Nat.gcd_divide_l | rewrite Nat.gcd_comm; exact Hcop]. }
    destruct Hd2k as [m Hm]; exists m; rewrite Hk, Hm; ring. }
  assert (H2 : Nat.divide d (d1 * d2)).
  { assert (Hdd2 : Nat.divide d (d * d2)).
    { unfold d2; rewrite <- Nat.gcd_mul_mono_l.
      apply Nat.gcd_greatest; [exists d; ring | exists b; ring]. }
    assert (Had2 : Nat.divide d (a * d2)).
    { unfold d2; rewrite <- Nat.gcd_mul_mono_l.
      apply Nat.gcd_greatest; [exists a; ring | exact Hdiv]. }
    unfold d1; rewrite <- Nat.gcd_mul_mono_r.
    apply Nat.gcd_greatest; [exact Hdd2 | exact Had2]. }
  apply Nat.divide_antisym; [exact H2 | exact H1].
Qed.

Theorem div_conv_qleg_mul : forall p a b,
  Z.prime p -> 2 < p ->
  (1 <= a)%nat -> (1 <= b)%nat -> Nat.gcd a b = 1%nat ->
  div_conv_qleg p (a * b) = div_conv_qleg p a * div_conv_qleg p b.
Proof.
  intros p a b Hp Hp2 Ha Hb Hab.
  set (prod_list := flat_map (fun d1 => map (fun d2 => (d1 * d2)%nat) (divisors b)) (divisors a)).
  assert (Hnd_prod : NoDup prod_list).
  { unfold prod_list.
    pose proof (divisors_NoDup a) as Hnda.
    pose proof (divisors_NoDup b) as Hndb.
    assert (Hsub : forall d1, In d1 (divisors a) -> (1 <= d1)%nat /\ Nat.divide d1 a)
      by (intros d1 H; apply in_divisors_iff in H; [exact H | exact Ha]).
    clear - Hnda Hndb Hsub Hab Hb.
    induction (divisors a) as [| d1 l IH]; simpl; [constructor |].
    inversion Hnda as [| ? ? Hni Hnda']; subst.
    assert (Hd1 : (1 <= d1)%nat /\ Nat.divide d1 a) by (apply Hsub; left; reflexivity).
    assert (Hnd_map : NoDup (map (fun d2 => (d1 * d2)%nat) (divisors b))).
    { clear - Hndb Hd1; induction Hndb as [| x l' Hnix _ IHb]; simpl; [constructor |].
      constructor; [| exact IHb].
      intros Hin; apply in_map_iff in Hin; destruct Hin as [y [Heq Hy]].
      assert (y = x) by nia; subst; contradiction. }
    assert (Hdisj : forall x, In x (map (fun d2 => (d1 * d2)%nat) (divisors b)) ->
                              ~ In x (flat_map (fun u => map (fun d2 => (u * d2)%nat) (divisors b)) l)).
    { intros x Hx1 Hx2.
      apply in_map_iff in Hx1; destruct Hx1 as [d2 [<- Hd2]].
      apply in_flat_map in Hx2; destruct Hx2 as [u [Hu Hx2]].
      apply in_map_iff in Hx2; destruct Hx2 as [d2' [Heq Hd2']].
      apply in_divisors_iff in Hd2; [| exact Hb].
      apply in_divisors_iff in Hd2'; [| exact Hb].
      assert (Hu_div : (1 <= u)%nat /\ Nat.divide u a) by (apply Hsub; right; exact Hu).
      assert (Hg1 : Nat.gcd (d1 * d2) a = d1)
        by (apply gcd_mul_coprime_l; [apply (gcd_divide_coprime b a d2); [rewrite Nat.gcd_comm; exact Hab | exact (proj2 Hd2)] | exact (proj2 Hd1)]).
      assert (Hg2 : Nat.gcd (u * d2') a = u)
        by (apply gcd_mul_coprime_l; [apply (gcd_divide_coprime b a d2'); [rewrite Nat.gcd_comm; exact Hab | exact (proj2 Hd2')] | exact (proj2 Hu_div)]).
      rewrite <- Heq in Hg1; rewrite Hg1 in Hg2; rewrite <- Hg2 in Hu; exact (Hni Hu). }
    clear - Hnd_map Hdisj IH Hnda' Hsub.
    assert (Hnd_tail : NoDup (flat_map (fun u => map (fun d2 => (u * d2)%nat) (divisors b)) l))
      by (apply IH; [exact Hnda' | intros u Hu; apply Hsub; right; exact Hu]).
    induction Hnd_map as [| x m Hnix _ IHm]; simpl; [exact Hnd_tail |].
    constructor.
    - rewrite in_app_iff; intros [H1 | H2]; [contradiction | apply (Hdisj x (or_introl eq_refl) H2)].
    - apply IHm; intros y Hy; apply Hdisj; right; exact Hy. }
  assert (Hiff : forall d, In d (divisors (a * b)) <-> In d prod_list).
  { intros d; rewrite in_divisors_iff by nia; unfold prod_list; rewrite in_flat_map; split.
    - intros [Hd Hdiv].
      pose proof (coprime_div_decomp a b d Hab Hdiv) as Hdec.
      exists (Nat.gcd d a); split.
      + apply in_divisors_iff; [exact Ha | split; [destruct (Nat.gcd d a) eqn:Eg; [nia | lia] | apply Nat.gcd_divide_r]].
      + apply in_map_iff; exists (Nat.gcd d b); split; [symmetry; exact Hdec |].
        apply in_divisors_iff; [exact Hb | split; [destruct (Nat.gcd d b) eqn:Eg; [nia | lia] | apply Nat.gcd_divide_r]].
    - intros [d1 [Hd1 Hx]].
      apply in_map_iff in Hx; destruct Hx as [d2 [<- Hd2]].
      apply in_divisors_iff in Hd1; [| exact Ha].
      apply in_divisors_iff in Hd2; [| exact Hb].
      split; [nia | destruct (proj2 Hd1) as [q1 Hq1]; destruct (proj2 Hd2) as [q2 Hq2]; exists (q1 * q2)%nat; rewrite Hq1, Hq2; ring]. }
  unfold div_conv_qleg.
  rewrite (Zsum_l_perm_eq (fun d => qleg p (Z.of_nat d)) (divisors (a * b)) prod_list (divisors_NoDup _) Hnd_prod Hiff).
  unfold prod_list.
  clear - Hp Hp2.
  induction (divisors a) as [| d1 l IH]; simpl; [ring |].
  rewrite map_app, Zsum_l_app, IH, map_map.
  assert (Hrow : Zsum_l (map (fun x => qleg p (Z.of_nat (d1 * x))) (divisors b)) =
                 qleg p (Z.of_nat d1) * Zsum_l (map (fun d => qleg p (Z.of_nat d)) (divisors b))).
  { rewrite <- Zsum_l_scale, map_map.
    f_equal; apply map_ext; intros d2.
    rewrite Nat2Z.inj_mul, (qleg_mul p (Z.of_nat d1) (Z.of_nat d2) Hp Hp2); reflexivity. }
  rewrite Hrow; ring.
Qed.

(** ========================================================================= *)
(** 3. PRIME-POWER EVALUATION                                                 *)
(** ========================================================================= *)

Lemma nat_prime_divide_mul : forall q a b,
  Z.prime (Z.of_nat q) -> Nat.divide q (a * b) ->
  Nat.divide q a \/ Nat.divide q b.
Proof.
  intros q a b Hq [k Hk].
  assert (Hz : (Z.of_nat q | Z.of_nat a * Z.of_nat b)).
  { exists (Z.of_nat k); rewrite <- !Nat2Z.inj_mul, Hk; ring. }
  destruct (proj1 (Z.divide_prime_mul (Z.of_nat a) (Z.of_nat b) (Z.of_nat q) Hq) Hz) as [[m Hm] | [m Hm]].
  - left; exists (Z.to_nat m); nia.
  - right; exists (Z.to_nat m); nia.
Qed.

Lemma nat_prime_divide_pow : forall q k d,
  Z.prime (Z.of_nat q) -> (1 <= d)%nat -> Nat.divide d (q ^ k) ->
  exists j, (j <= k)%nat /\ d = (q ^ j)%nat.
Proof.
  intros q k. induction k as [| k' IH]; intros d Hq Hd Hdiv.
  - cbn [Nat.pow] in Hdiv; apply Nat.divide_1_r in Hdiv; exists 0%nat; split; [lia | exact Hdiv].
  - destruct (Nat.eq_dec d 1) as [-> | Hne1].
    + exists 0%nat; split; [lia | reflexivity].
    + assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
      assert (Hqd : Nat.divide q d).
      { destruct Hdiv as [m Hm].
        assert (Hdiv' : Nat.divide q (m * d)) by (exists (q ^ k')%nat; rewrite <- Hm; cbn [Nat.pow]; ring).
        destruct (nat_prime_divide_mul q m d Hq Hdiv') as [[m' Hm'] | Hqd]; [| exact Hqd].
        assert (Hdk' : Nat.divide d (q ^ k')).
        { exists m'; cbn [Nat.pow] in Hm; nia. }
        destruct (IH d Hq Hd Hdk') as [j [Hj ->]].
        destruct j as [| j']; [contradiction | exists (q ^ j')%nat; cbn [Nat.pow]; ring]. }
      destruct Hqd as [d' ->].
      assert (Hd'1 : (1 <= d')%nat) by nia.
      assert (Hdiv' : Nat.divide d' (q ^ k')).
      { destruct Hdiv as [m Hm]; exists m; cbn [Nat.pow] in Hm; nia. }
      destruct (IH d' Hq Hd'1 Hdiv') as [j [Hj ->]].
      exists (S j); split; [lia | cbn [Nat.pow]; ring].
Qed.

Lemma pow_strict_mono : forall q a b,
  (2 <= q)%nat -> (a < b)%nat -> (q ^ a < q ^ b)%nat.
Proof.
  intros q a b Hq Hab.
  induction Hab as [| b' _ IH]; cbn [Nat.pow].
  - assert (1 <= q ^ a)%nat by (apply Nat.pow_lower_bound; lia); nia.
  - nia.
Qed.

Lemma div_conv_qleg_prime_pow : forall p q k,
  Z.prime p -> 2 < p -> Z.prime (Z.of_nat q) ->
  0 <= div_conv_qleg p (q ^ k) /\
  (Nat.Even k -> 1 <= div_conv_qleg p (q ^ k)).
Proof.
  intros p q k Hp Hp2 Hq.
  assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
  assert (Hqk : (1 <= q ^ k)%nat) by (apply Nat.pow_lower_bound; lia).
  set (pows := map (fun j => (q ^ j)%nat) (seq 0 (S k))).
  assert (Hnd_pows : NoDup pows).
  { unfold pows.
    assert (Hinj : forall x y, (q ^ x)%nat = (q ^ y)%nat -> x = y).
    { intros x y Hxy.
      destruct (Nat.lt_trichotomy x y) as [Hlt | [Heq | Hgt]]; [| exact Heq |].
      - pose proof (pow_strict_mono q x y Hqp Hlt); lia.
      - pose proof (pow_strict_mono q y x Hqp Hgt); lia. }
    pose proof (seq_NoDup (S k) 0) as Hs.
    clear - Hs Hinj; induction Hs as [| a l Hni _ IH]; simpl; [constructor |].
    constructor; [| exact IH].
    intros Hin; apply in_map_iff in Hin; destruct Hin as [b [Heq Hb]].
    apply Hinj in Heq; subst; contradiction. }
  assert (Hiff : forall d, In d (divisors (q ^ k)) <-> In d pows).
  { intros d; rewrite in_divisors_iff by exact Hqk; unfold pows; rewrite in_map_iff; split.
    - intros [Hd Hdiv].
      destruct (nat_prime_divide_pow q k d Hq Hd Hdiv) as [j [Hj ->]].
      exists j; split; [reflexivity | apply in_seq; lia].
    - intros [j [<- Hj]]; apply in_seq in Hj.
      split; [apply Nat.pow_lower_bound; lia |].
      exists (q ^ (k - j))%nat; rewrite <- Nat.pow_add_r; f_equal; lia. }
  unfold div_conv_qleg.
  rewrite (Zsum_l_perm_eq (fun d => qleg p (Z.of_nat d)) (divisors (q ^ k)) pows (divisors_NoDup _) Hnd_pows Hiff).
  unfold pows; rewrite map_map.
  set (v := qleg p (Z.of_nat q)).
  assert (Hpow_qleg : forall j, qleg p (Z.of_nat (q ^ j)) = v ^ Z.of_nat j).
  { induction j as [| j' IH].
    - cbn [Nat.pow Z.of_nat]; rewrite Z.pow_0_r, qleg_1 by assumption; reflexivity.
    - cbn [Nat.pow]; rewrite Nat2Z.inj_mul, (qleg_mul p _ _ Hp Hp2), IH.
      replace (Z.of_nat (S j')) with (1 + Z.of_nat j') by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia; reflexivity. }
  assert (Hsum_v : forall m, Zsum_l (map (fun j => qleg p (Z.of_nat (q ^ j))) (seq 0 (S m))) =
                             Zsum_l (map (fun j => v ^ Z.of_nat j) (seq 0 (S m)))).
  { intros m; f_equal; apply map_ext; exact Hpow_qleg. }
  rewrite Hsum_v.
  assert (Hstep : forall m,
    Zsum_l (map (fun j => v ^ Z.of_nat j) (seq 0 (S (S m)))) =
    Zsum_l (map (fun j => v ^ Z.of_nat j) (seq 0 (S m))) + v ^ Z.of_nat (S m)).
  { intros m; rewrite seq_S, map_app, Zsum_l_app; cbn [map Zsum_l Nat.add]; ring. }
  destruct (qleg_range p (Z.of_nat q)) as [Hv | [Hv | Hv]]; fold v in Hv.
  - (* v = -1 *)
    assert (Halt : forall m,
      Zsum_l (map (fun j => v ^ Z.of_nat j) (seq 0 (S m))) = if Nat.even m then 1 else 0).
    { induction m as [| m' IH].
      - cbn [seq map Zsum_l Z.of_nat Nat.even]; rewrite Z.pow_0_r; ring.
      - rewrite Hstep, IH, Hv, Nat.even_succ.
        replace (Z.of_nat (S m')) with (1 + Z.of_nat m') by lia.
        assert (Hpar : (- 1) ^ (1 + Z.of_nat m') = if Nat.even m' then - 1 else 1).
        { clear - m'; induction m' as [| r IHr]; [reflexivity |].
          replace (1 + Z.of_nat (S r)) with (1 + (1 + Z.of_nat r)) by lia.
          rewrite Z.pow_add_r, Z.pow_1_r, IHr, Nat.even_succ, <- Nat.negb_even by lia.
          destruct (Nat.even r); simpl; ring. }
        rewrite Hpar, <- Nat.negb_even; destruct (Nat.even m'); simpl; ring. }
    rewrite Halt; split.
    + destruct (Nat.even k); lia.
    + intros Hev; apply Nat.even_spec in Hev; rewrite Hev; lia.
  - (* v = 0 *)
    assert (Hz : forall m, Zsum_l (map (fun j => v ^ Z.of_nat j) (seq 0 (S m))) = 1).
    { induction m as [| m' IH]; [cbn; ring |].
      rewrite Hstep, IH, Hv, Z.pow_0_l by lia; ring. }
    rewrite Hz; split; lia.
  - (* v = 1 *)
    assert (H1 : forall m, Zsum_l (map (fun j => v ^ Z.of_nat j) (seq 0 (S m))) = Z.of_nat (S m)).
    { induction m as [| m' IH]; [cbn; ring |].
      rewrite Hstep, IH, Hv, Z.pow_1_l by lia; lia. }
    rewrite H1; split; lia.
Qed.

(** ========================================================================= *)
(** 4. SMALLEST PRIME FACTOR & MAIN NON-NEGATIVITY / SQUARE THEOREMS          *)
(** ========================================================================= *)

Lemma exists_prime_factor : forall n,
  (2 <= n)%nat -> exists q, Z.prime (Z.of_nat q) /\ Nat.divide q n.
Proof.
  intros n Hn.
  assert (Hmin : forall k, (2 <= k)%nat ->
    exists q, (2 <= q <= k)%nat /\ Nat.divide q k /\
              (forall d, (2 <= d < q)%nat -> ~ Nat.divide d k)).
  { intros k Hk.
    assert (Haux : forall m, (m <= k)%nat ->
      (exists q, (2 <= q <= m)%nat /\ Nat.divide q k) ->
      exists q, (2 <= q <= m)%nat /\ Nat.divide q k /\
                (forall d, (2 <= d < q)%nat -> ~ Nat.divide d k)).
    { induction m as [| m' IH]; intros Hmk [q [Hqr Hqd]]; [lia |].
      destruct (Nat.eq_dec m' 0) as [-> | Hm0]; [lia |].
      destruct (Nat.eq_dec m' 1) as [-> | Hm1].
      - exists 2%nat; repeat split; try lia; [replace 2%nat with q by lia; exact Hqd].
      - assert (Hdec : (exists q', (2 <= q' <= m')%nat /\ Nat.divide q' k) \/
                       (forall d, (2 <= d <= m')%nat -> ~ Nat.divide d k)).
        { clear - k m'. induction m' as [| r IHr]; [right; intros; lia |].
          destruct (Nat.eq_dec r 0) as [-> | Hr0]; [right; intros; lia |].
          destruct (Nat.eq_dec (k mod (S r)) 0) as [H0 | Hnz].
          - left; exists (S r); split; [lia | apply nat_mod_0_iff_divide; [lia | exact H0]].
          - destruct IHr as [[q' [Hq' Hdiv]] | Hnone].
            + left; exists q'; split; [lia | exact Hdiv].
            + right; intros d Hd Hdiv.
              destruct (Nat.eq_dec d (S r)) as [-> | Hne].
              * apply Hnz, nat_mod_0_iff_divide; [lia | exact Hdiv].
              * apply (Hnone d); [lia | exact Hdiv]. }
        destruct Hdec as [Hex | Hnone].
        + destruct (IH ltac:(lia) Hex) as [q' [Hq1 [Hq2 Hq3]]].
          exists q'; repeat split; try lia; assumption.
        + exists (S m'); repeat split; try lia.
          * assert (q = S m') by (destruct (Nat.eq_dec q (S m')); [assumption | exfalso; apply (Hnone q); [lia | exact Hqd]]).
            subst; exact Hqd.
          * intros d Hd; apply Hnone; lia. }
    apply (Haux k (Nat.le_refl k)); exists k; split; [lia | apply Nat.divide_refl]. }
  destruct (Hmin n Hn) as [q [Hqr [Hqdiv Hqmin]]].
  exists q; split; [| exact Hqdiv].
  constructor; [lia |].
  intros d Hd [k Hk].
  apply (Hqmin (Z.to_nat d) ltac:(lia)).
  assert (Hk0 : 0 <= k) by (destruct (Z_le_gt_dec 0 k); [assumption | nia]).
  apply (Nat.divide_trans (Z.to_nat d) q n); [| exact Hqdiv].
  exists (Z.to_nat k); apply Nat2Z.inj; rewrite Nat2Z.inj_mul, !Z2Nat.id by lia; exact Hk.
Qed.

Lemma strip_prime_power : forall q n,
  (2 <= q)%nat -> (1 <= n)%nat ->
  exists k m, (1 <= m)%nat /\ ~ Nat.divide q m /\ n = (q ^ k * m)%nat.
Proof.
  intros q n Hq.
  induction n as [n IH] using lt_wf_ind; intros Hn.
  destruct (Nat.eq_dec (n mod q) 0) as [H0 | Hnz].
  - assert (Hdiv : Nat.divide q n) by (apply nat_mod_0_iff_divide; [lia | exact H0]).
    destruct Hdiv as [n' Hn'].
    assert (Hn'lt : (n' < n)%nat) by nia.
    assert (Hn'1 : (1 <= n')%nat) by nia.
    destruct (IH n' Hn'lt Hn'1) as [k [m [Hm1 [Hndiv Heq]]]].
    exists (S k), m; repeat split; [exact Hm1 | exact Hndiv |].
    cbn [Nat.pow]; rewrite Hn', Heq; ring.
  - exists 0%nat, n; repeat split; [exact Hn | | cbn [Nat.pow]; ring].
    intros Hdiv; apply Hnz, nat_mod_0_iff_divide; [lia | exact Hdiv].
Qed.

Lemma coprime_prime_pow : forall q k m,
  Z.prime (Z.of_nat q) -> ~ Nat.divide q m ->
  Nat.gcd (q ^ k) m = 1%nat.
Proof.
  intros q k m Hq Hnd.
  induction k as [| k' IH]; [cbn [Nat.pow]; apply Nat.divide_1_r, Nat.gcd_divide_l |].
  cbn [Nat.pow].
  assert (Hqm : Nat.gcd q m = 1%nat).
  { set (g := Nat.gcd q m).
    destruct (Nat.eq_dec g 1) as [Hg1 | Hgne]; [exact Hg1 |].
    exfalso; pose proof (Nat.gcd_divide_l q m) as Hgq; fold g in Hgq.
    pose proof (Nat.gcd_divide_r q m) as Hgm; fold g in Hgm.
    assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
    assert (Hg1 : (1 <= g)%nat) by (destruct g; [destruct Hgq; lia | lia]).
    destruct (nat_prime_divide_pow q 1 g Hq Hg1 ltac:(cbn [Nat.pow]; rewrite Nat.mul_1_r; exact Hgq)) as [j [Hj ->]].
    destruct j as [| [| j']]; [cbn [Nat.pow] in Hgne; contradiction | | lia].
    cbn [Nat.pow] in Hgm; rewrite Nat.mul_1_r in Hgm; contradiction. }
  apply Nat.divide_1_r.
  set (g := Nat.gcd (q * q ^ k') m).
  assert (Hgm : Nat.divide g m) by apply Nat.gcd_divide_r.
  assert (Hgq : Nat.gcd g q = 1%nat)
    by (apply (gcd_divide_coprime m q g); [rewrite Nat.gcd_comm; exact Hqm | exact Hgm]).
  assert (Hgk : Nat.divide g (q ^ k')).
  { apply (Nat.gauss g q (q ^ k')); [apply Nat.gcd_divide_l | exact Hgq]. }
  rewrite <- IH; apply Nat.gcd_greatest; [exact Hgk | exact Hgm].
Qed.

Theorem div_conv_qleg_nonneg : forall p n,
  Z.prime p -> 2 < p -> (1 <= n)%nat ->
  0 <= div_conv_qleg p n.
Proof.
  intros p n Hp Hp2.
  induction n as [n IH] using lt_wf_ind; intros Hn.
  destruct (Nat.eq_dec n 1) as [-> | Hne1].
  - rewrite div_conv_qleg_1 by assumption; lia.
  - destruct (exists_prime_factor n ltac:(lia)) as [q [Hq Hqn]].
    assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
    destruct (strip_prime_power q n Hqp Hn) as [k [m [Hm1 [Hnd Heq]]]].
    assert (Hk1 : (1 <= k)%nat).
    { destruct k; [cbn [Nat.pow] in Heq; rewrite Nat.mul_1_l in Heq; subst; contradiction | lia]. }
    assert (Hmlt : (m < n)%nat).
    { assert (2 <= q ^ k)%nat by (destruct k; [lia | cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q k ltac:(lia)); nia]); nia. }
    rewrite Heq, div_conv_qleg_mul; try assumption; try (apply Nat.pow_lower_bound; lia).
    + pose proof (proj1 (div_conv_qleg_prime_pow p q k Hp Hp2 Hq)) as H1.
      pose proof (IH m Hmlt Hm1) as H2; nia.
    + apply coprime_prime_pow; assumption.
Qed.

Theorem div_conv_qleg_sq_ge_1 : forall p m,
  Z.prime p -> 2 < p -> (1 <= m)%nat ->
  1 <= div_conv_qleg p (m * m).
Proof.
  intros p m Hp Hp2.
  induction m as [m IH] using lt_wf_ind; intros Hm.
  destruct (Nat.eq_dec m 1) as [-> | Hne1].
  - cbn [Nat.mul]; rewrite div_conv_qleg_1 by assumption; lia.
  - destruct (exists_prime_factor m ltac:(lia)) as [q [Hq Hqm]].
    assert (Hqp : (2 <= q)%nat) by (pose proof (Z.prime_ge_2 _ Hq); lia).
    destruct (strip_prime_power q m Hqp Hm) as [k [r [Hr1 [Hnd Heq]]]].
    assert (Hk1 : (1 <= k)%nat).
    { destruct k; [cbn [Nat.pow] in Heq; rewrite Nat.mul_1_l in Heq; subst; contradiction | lia]. }
    assert (Hrlt : (r < m)%nat).
    { assert (2 <= q ^ k)%nat by (destruct k; [lia | cbn [Nat.pow]; pose proof (Nat.pow_lower_bound q k ltac:(lia)); nia]); nia. }
    replace (m * m)%nat with (q ^ (2 * k) * (r * r))%nat
      by (rewrite Heq; replace (2 * k)%nat with (k + k)%nat by lia; rewrite Nat.pow_add_r; ring).
    rewrite div_conv_qleg_mul; try assumption; try (apply Nat.pow_lower_bound; lia); try nia.
    + assert (Hev : Nat.Even (2 * k)) by (exists k; reflexivity).
      pose proof (proj2 (div_conv_qleg_prime_pow p q (2 * k) Hp Hp2 Hq) Hev) as H1.
      pose proof (IH r Hrlt Hr1) as H2; nia.
    + apply coprime_prime_pow; [exact Hq |].
      intros Hdiv; destruct (nat_prime_divide_mul q r r Hq Hdiv); contradiction.
Qed.
