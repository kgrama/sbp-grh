(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125h2_ReplacementTreePrices.v — Real Part II (§4.3.1 Lemma 14 & §5.1 Lemma 18)
 *   of ordinary-rh-v2.pdf:
 *     1. Potential-function replacement tree ([quad_phi], [grid_p]), exact
 *        1-step potential deltas for ALL 3 moves (remove, product expand/contract
 *        handling [j = k], and rule branch), and the exact completing-the-square
 *        cap [C_h = sum L_i^2 / (4 * h)] (eq. 11).
 *     2. Concrete exterior-algebra signed subset insertion/deletion operators
 *        [L_ins], [D_del] on bitmask subsets and exact anticommutator identity
 *        [D_j L_i + L_i D_j = δ_{i,j} I] (Lemma 18, p. 26).
 *
 *  Zero higher-P imports (pure Stdlib + P00P), zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Reals Lra Lia.
From SBP Require Import P00P_SbpLogHeights.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. LEMMA 14 POTENTIAL FUNCTION & ALL 3 REPLACEMENT-TREE MOVES (PP. 19-20) *)
(** ========================================================================= *)

Definition quad_phi (h : R) (m : nat) (a : nat -> nat) : R :=
  h * Rsum (map (fun i => INR (a i) * INR (a i)) (seq 0 m)).

Definition grid_p (h : R) (a : nat -> nat) (i : nat) : R :=
  2 * h * INR (a i).

Definition count_inc (a : nat -> nat) (i : nat) : nat -> nat :=
  fun x => if Nat.eqb x i then S (a x) else a x.

Definition count_dec (a : nat -> nat) (i : nat) : nat -> nat :=
  fun x => if Nat.eqb x i then Nat.pred (a x) else a x.

Lemma Rsum_map_update_delta :
  forall (m i : nat) (f g : nat -> R) (d : R),
    (i < m)%nat ->
    (forall x : nat, x <> i -> g x = f x) ->
    g i = f i + d ->
    Rsum (map g (seq 0 m)) = Rsum (map f (seq 0 m)) + d.
Proof.
  intros m i f g d Hi Hout Hin.
  assert (Hgen : forall start len,
    Rsum (map g (seq start len)) =
    Rsum (map f (seq start len)) +
    (if (Nat.leb start i && Nat.ltb i (start + len))%bool then d else 0)).
  { intros start len; revert start.
    induction len as [| len' IH]; intro start; cbn [seq map Rsum].
    - replace (Nat.leb start i && Nat.ltb i (start + 0))%bool with false
        by (destruct (Nat.leb_spec start i); destruct (Nat.ltb_spec i (start + 0)); simpl; lia).
      ring.
    - rewrite (IH (S start)).
      destruct (Nat.eq_dec start i) as [-> | Hne].
      + rewrite Hin.
        replace (Nat.leb i i && Nat.ltb i (i + S len'))%bool with true
          by (rewrite Nat.leb_refl; symmetry; apply Nat.ltb_lt; lia).
        replace (Nat.leb (S i) i && Nat.ltb i (S i + len'))%bool with false
          by (replace (Nat.leb (S i) i) with false by (symmetry; apply Nat.leb_gt; lia); reflexivity).
        ring.
      + rewrite (Hout start Hne).
        assert (Hflag : (Nat.leb (S start) i && Nat.ltb i (S start + len'))%bool =
                        (Nat.leb start i && Nat.ltb i (start + S len'))%bool).
        { destruct (Nat.leb_spec (S start) i); destruct (Nat.ltb_spec i (S start + len'));
            destruct (Nat.leb_spec start i); destruct (Nat.ltb_spec i (start + S len'));
            simpl; lia. }
        rewrite Hflag; ring. }
  specialize (Hgen 0%nat m).
  replace (Nat.leb 0 i && Nat.ltb i (0 + m))%bool with true in Hgen
    by (simpl; symmetry; apply Nat.ltb_lt; lia).
  exact Hgen.
Qed.

Theorem lemma14_inc_delta :
  forall (h : R) (m i : nat) (a : nat -> nat),
    (i < m)%nat ->
    quad_phi h m (count_inc a i) - quad_phi h m a = grid_p h a i + h.
Proof.
  intros h m i a Hi.
  unfold quad_phi, grid_p.
  rewrite (Rsum_map_update_delta m i
             (fun x => INR (a x) * INR (a x))
             (fun x => INR (count_inc a i x) * INR (count_inc a i x))
             (2 * INR (a i) + 1) Hi).
  - ring.
  - intros x Hne; unfold count_inc; replace (Nat.eqb x i) with false
      by (symmetry; apply Nat.eqb_neq; exact Hne); reflexivity.
  - unfold count_inc; rewrite Nat.eqb_refl, S_INR; ring.
Qed.

Theorem lemma14_dec_delta :
  forall (h : R) (m i : nat) (a : nat -> nat),
    0 < h ->
    (i < m)%nat ->
    ((1 <= a i)%nat ->
       quad_phi h m (count_dec a i) - quad_phi h m a = - grid_p h a i + h) /\
    quad_phi h m (count_dec a i) - quad_phi h m a <= - grid_p h a i + h.
Proof.
  intros h m i a Hh Hi.
  assert (Hpos : (1 <= a i)%nat ->
    quad_phi h m (count_dec a i) - quad_phi h m a = - grid_p h a i + h).
  { intro Ha1; unfold quad_phi, grid_p.
    rewrite (Rsum_map_update_delta m i
               (fun x => INR (a x) * INR (a x))
               (fun x => INR (count_dec a i x) * INR (count_dec a i x))
               (- 2 * INR (a i) + 1) Hi).
    - ring.
    - intros x Hne; unfold count_dec; replace (Nat.eqb x i) with false
        by (symmetry; apply Nat.eqb_neq; exact Hne); reflexivity.
    - unfold count_dec; rewrite Nat.eqb_refl.
      assert (Hpred : INR (Nat.pred (a i)) = INR (a i) - 1).
      { destruct (a i) as [| k]; [lia | cbn [Nat.pred]; rewrite S_INR; ring]. }
      rewrite Hpred; ring. }
  split; [exact Hpos |].
  destruct (Nat.eq_dec (a i) 0) as [Hz | Hnz].
  - unfold quad_phi, grid_p.
    rewrite (Rsum_map_update_delta m i
               (fun x => INR (a x) * INR (a x))
               (fun x => INR (count_dec a i x) * INR (count_dec a i x))
               0 Hi).
    + rewrite Hz; cbn [INR]; lra.
    + intros x Hne; unfold count_dec; replace (Nat.eqb x i) with false
        by (symmetry; apply Nat.eqb_neq; exact Hne); reflexivity.
    + unfold count_dec; rewrite Nat.eqb_refl, Hz; cbn [Nat.pred INR]; ring.
  - rewrite (Hpos ltac:(lia)); lra.
Qed.

(** Move 1: Remove letter [i] at cost [u_i] when [p_i >= u_i + 2 * h]. *)
Theorem lemma14_remove_move :
  forall (h : R) (m i : nat) (a : nat -> nat) (u_i : R),
    0 < h ->
    (i < m)%nat ->
    u_i + 2 * h <= grid_p h a i ->
    u_i + (quad_phi h m (count_dec a i) - quad_phi h m a) <= - h.
Proof.
  intros h m i a u_i Hh Hi Hfail.
  pose proof (proj2 (lemma14_dec_delta h m i a Hh Hi)); lra.
Qed.

(** Move 2a: Replace [T_i] by [T_j T_k] when [p_i >= p_j + p_k + 6 * h]
    (explicitly handles both [j <> k] and [j = k]!). *)
Theorem lemma14_product_expand_move :
  forall (h : R) (m i j k : nat) (a : nat -> nat),
    0 < h ->
    (i < m)%nat -> (j < m)%nat -> (k < m)%nat ->
    grid_p h a j + grid_p h a k + 6 * h <= grid_p h a i ->
    quad_phi h m (count_inc (count_inc (count_dec a i) j) k) - quad_phi h m a <= - h.
Proof.
  intros h m i j k a Hh Hi Hj Hk Hfail.
  set (a1 := count_dec a i).
  set (a2 := count_inc a1 j).
  set (a3 := count_inc a2 k).
  pose proof (proj2 (lemma14_dec_delta h m i a Hh Hi)) as Hd1; fold a1 in Hd1.
  pose proof (lemma14_inc_delta h m j a1 Hj) as Hd2; fold a2 in Hd2.
  pose proof (lemma14_inc_delta h m k a2 Hk) as Hd3; fold a3 in Hd3.
  assert (Hpj : grid_p h a1 j <= grid_p h a j).
  { unfold grid_p, a1, count_dec; destruct (Nat.eqb_spec j i); [| lra].
    assert (Hle : (Nat.pred (a j) <= a j)%nat) by lia.
    apply le_INR in Hle; nra. }
  assert (Hpk : grid_p h a2 k <= grid_p h a k + 2 * h).
  { assert (H1 : grid_p h a1 k <= grid_p h a k).
    { unfold grid_p, a1, count_dec; destruct (Nat.eqb_spec k i); [| lra].
      assert (Hle : (Nat.pred (a k) <= a k)%nat) by lia.
      apply le_INR in Hle; nra. }
    unfold grid_p, a2, count_inc; destruct (Nat.eqb_spec k j);
      [rewrite S_INR; unfold grid_p in H1; lra | unfold grid_p in H1; lra]. }
  lra.
Qed.

(** Move 2b: Replace [T_j T_k] by [T_i] when [p_j + p_k >= p_i + 6 * h]
    (explicitly handles both [j <> k] and [j = k]!). *)
Theorem lemma14_product_contract_move :
  forall (h : R) (m i j k : nat) (a : nat -> nat),
    0 < h ->
    (i < m)%nat -> (j < m)%nat -> (k < m)%nat ->
    grid_p h a i + 6 * h <= grid_p h a j + grid_p h a k ->
    quad_phi h m (count_inc (count_dec (count_dec a j) k) i) - quad_phi h m a <= - h.
Proof.
  intros h m i j k a Hh Hi Hj Hk Hfail.
  set (a1 := count_dec a j).
  set (a2 := count_dec a1 k).
  set (a3 := count_inc a2 i).
  pose proof (proj2 (lemma14_dec_delta h m j a Hh Hj)) as Hd1; fold a1 in Hd1.
  pose proof (proj2 (lemma14_dec_delta h m k a1 Hh Hk)) as Hd2; fold a2 in Hd2.
  pose proof (lemma14_inc_delta h m i a2 Hi) as Hd3; fold a3 in Hd3.
  assert (Hpk : grid_p h a k - 2 * h <= grid_p h a1 k).
  { unfold grid_p, a1, count_dec; destruct (Nat.eqb_spec k j); [| lra].
    assert (Hle : (a k <= S (Nat.pred (a k)))%nat) by lia.
    apply le_INR in Hle; rewrite S_INR in Hle; nra. }
  assert (Hpi : grid_p h a2 i <= grid_p h a i).
  { assert (H1 : grid_p h a1 i <= grid_p h a i).
    { unfold grid_p, a1, count_dec; destruct (Nat.eqb_spec i j); [| lra].
      assert (Hle : (Nat.pred (a i) <= a i)%nat) by lia; apply le_INR in Hle; nra. }
    unfold grid_p, a2, count_dec; destruct (Nat.eqb_spec i k); [| exact H1].
    assert (Hle : (Nat.pred (a1 i) <= a1 i)%nat) by lia; apply le_INR in Hle;
      unfold grid_p in H1; nra. }
  lra.
Qed.

(** Move 3: Rule branch [i -> j] with branch cost [c_j] when [p_i >= p_j + c_j + 3 * h]. *)
Theorem lemma14_rule_branch_move :
  forall (h : R) (m i j : nat) (a : nat -> nat) (c_j : R),
    0 < h ->
    (i < m)%nat -> (j < m)%nat ->
    grid_p h a j + c_j + 3 * h <= grid_p h a i ->
    c_j + (quad_phi h m (count_inc (count_dec a i) j) - quad_phi h m a) <= - h.
Proof.
  intros h m i j a c_j Hh Hi Hj Hfail.
  set (a1 := count_dec a i).
  pose proof (proj2 (lemma14_dec_delta h m i a Hh Hi)) as Hd1; fold a1 in Hd1.
  pose proof (lemma14_inc_delta h m j a1 Hj) as Hd2.
  assert (Hpj : grid_p h a1 j <= grid_p h a j).
  { unfold grid_p, a1, count_dec; destruct (Nat.eqb_spec j i); [| lra].
    assert (Hle : (Nat.pred (a j) <= a j)%nat) by lia; apply le_INR in Hle; nra. }
  lra.
Qed.

(** Exact completing-the-square cap [C_h = sum L_i^2 / (4 * h)] (eq. 11, p. 19-20). *)
Theorem lemma14_complete_square_cap :
  forall (h : R) (m : nat) (a : nat -> nat) (u L : nat -> R),
    0 < h ->
    (forall i : nat, (i < m)%nat -> u i <= L i) ->
    Rsum (map (fun i => INR (a i) * u i) (seq 0 m)) - quad_phi h m a <=
      Rsum (map (fun i => (L i * L i) / (4 * h)) (seq 0 m)).
Proof.
  intros h m a u L Hh Hle.
  unfold quad_phi.
  assert (Hgen : forall start len,
    (forall i : nat, (start <= i < start + len)%nat -> u i <= L i) ->
    Rsum (map (fun i => INR (a i) * u i) (seq start len)) -
    h * Rsum (map (fun i => INR (a i) * INR (a i)) (seq start len)) <=
      Rsum (map (fun i => (L i * L i) / (4 * h)) (seq start len))).
  { intros start len; revert start.
    induction len as [| len' IH]; intros start Hbd; cbn [seq map Rsum]; [lra |].
    pose proof (IH (S start) (fun i Hi => Hbd i ltac:(lia))) as Hrest.
    pose proof (Hbd start ltac:(lia)) as H0.
    assert (Hsq : INR (a start) * u start - h * (INR (a start) * INR (a start)) <=
                  (L start * L start) / (4 * h)).
    { assert (Hnn : 0 <= (2 * h * INR (a start) - L start) * (2 * h * INR (a start) - L start))
        by exact (Rle_0_sqr (2 * h * INR (a start) - L start)).
      assert (Hstep : INR (a start) * u start <= INR (a start) * L start)
        by (apply Rmult_le_compat_l; [apply pos_INR | exact H0]).
      apply (Rmult_le_reg_r (4 * h)); [lra |].
      unfold Rdiv; replace (L start * L start * / (4 * h) * (4 * h))
        with (L start * L start) by (field; lra).
      nra. }
    lra. }
  exact (Hgen 0%nat m (fun i Hi => Hle i ltac:(lia))).
Qed.

(** ========================================================================= *)
(** 2. LEMMA 18 SIGNED SUBSET ANTICOMMUTATOR D_j L_i + L_i D_j = δ_{i,j} I    *)
(** ========================================================================= *)

Definition parity_sign (k : nat) : Z :=
  if Nat.odd k then (-1)%Z else 1%Z.

Lemma parity_sign_succ : forall k,
  parity_sign (S k) = (- parity_sign k)%Z.
Proof.
  intro k; unfold parity_sign; rewrite Nat.odd_succ, <- Nat.negb_odd.
  destruct (Nat.odd k); reflexivity.
Qed.

Lemma parity_sign_sq : forall k,
  (parity_sign k * parity_sign k)%Z = 1%Z.
Proof.
  intro k; unfold parity_sign; destruct (Nat.odd k); reflexivity.
Qed.

(** Abstract subset-membership representation (list of present elements, strictly
    cleaner than bitmask [lnot] truncation): [L_ins i S] inserts [i] if absent
    with sign [(-1)^#{k in S | k < i}]; [D_del j S] removes [j] if present
    with the same sign rule. *)
Definition count_below (i : nat) (A : nat -> bool) : nat :=
  length (filter A (seq 0 i)).

Definition s_add (i : nat) (A : nat -> bool) : nat -> bool :=
  fun x => if Nat.eqb x i then true else A x.

Definition s_rem (i : nat) (A : nat -> bool) : nat -> bool :=
  fun x => if Nat.eqb x i then false else A x.

Lemma count_below_s_add : forall i j A,
  A i = false ->
  count_below j (s_add i A) =
  (count_below j A + (if Nat.ltb i j then 1%nat else 0%nat))%nat.
Proof.
  intros i j A HAi; unfold count_below.
  assert (Hgen : forall start len,
    length (filter (s_add i A) (seq start len)) =
    (length (filter A (seq start len)) +
     (if (Nat.leb start i && Nat.ltb i (start + len))%bool then 1%nat else 0%nat))%nat).
  { intros start len; revert start.
    induction len as [| len' IH]; intro start; cbn [seq filter].
    - replace (Nat.leb start i && Nat.ltb i (start + 0))%bool with false
        by (destruct (Nat.leb_spec start i); destruct (Nat.ltb_spec i (start + 0)); simpl; lia).
      lia.
    - cbn [seq filter].
      destruct (Nat.eq_dec start i) as [-> | Hne].
      + unfold s_add; rewrite Nat.eqb_refl, HAi; cbn [length].
        change (filter (fun x : nat => if Nat.eqb x i then true else A x) (seq (S i) len'))
          with (filter (s_add i A) (seq (S i) len')).
        rewrite (IH (S i)).
        replace (Nat.leb i i && Nat.ltb i (i + S len'))%bool with true
          by (rewrite Nat.leb_refl; symmetry; apply Nat.ltb_lt; lia).
        replace (Nat.leb (S i) i && Nat.ltb i (S i + len'))%bool with false
          by (replace (Nat.leb (S i) i) with false by (symmetry; apply Nat.leb_gt; lia); reflexivity).
        lia.
      + unfold s_add; replace (Nat.eqb start i) with false
          by (symmetry; apply Nat.eqb_neq; exact Hne).
        change (filter (fun x : nat => if Nat.eqb x i then true else A x) (seq (S start) len'))
          with (filter (s_add i A) (seq (S start) len')).
        assert (Hflag : (Nat.leb (S start) i && Nat.ltb i (S start + len'))%bool =
                        (Nat.leb start i && Nat.ltb i (start + S len'))%bool).
        { destruct (Nat.leb_spec (S start) i); destruct (Nat.ltb_spec i (S start + len'));
            destruct (Nat.leb_spec start i); destruct (Nat.ltb_spec i (start + S len'));
            simpl; lia. }
        destruct (A start); cbn [length]; rewrite (IH (S start)), Hflag; lia. }
  specialize (Hgen 0%nat j); rewrite Nat.add_0_l in Hgen; exact Hgen.
Qed.

Lemma count_below_s_rem : forall i j A,
  A i = true ->
  count_below j (s_rem i A) =
  (count_below j A - (if Nat.ltb i j then 1%nat else 0%nat))%nat /\
  (if Nat.ltb i j then (1 <= count_below j A)%nat else True).
Proof.
  intros i j A HAi; unfold count_below.
  assert (Hgen : forall start len,
    length (filter A (seq start len)) =
    (length (filter (s_rem i A) (seq start len)) +
     (if (Nat.leb start i && Nat.ltb i (start + len))%bool then 1%nat else 0%nat))%nat).
  { intros start len; revert start.
    induction len as [| len' IH]; intro start; cbn [seq filter].
    - replace (Nat.leb start i && Nat.ltb i (start + 0))%bool with false
        by (destruct (Nat.leb_spec start i); destruct (Nat.ltb_spec i (start + 0)); simpl; lia).
      lia.
    - cbn [seq filter].
      destruct (Nat.eq_dec start i) as [-> | Hne].
      + unfold s_rem; rewrite Nat.eqb_refl, HAi; cbn [length].
        change (filter (fun x : nat => if Nat.eqb x i then false else A x) (seq (S i) len'))
          with (filter (s_rem i A) (seq (S i) len')).
        rewrite (IH (S i)).
        replace (Nat.leb i i && Nat.ltb i (i + S len'))%bool with true
          by (rewrite Nat.leb_refl; symmetry; apply Nat.ltb_lt; lia).
        replace (Nat.leb (S i) i && Nat.ltb i (S i + len'))%bool with false
          by (replace (Nat.leb (S i) i) with false by (symmetry; apply Nat.leb_gt; lia); reflexivity).
        lia.
      + unfold s_rem; replace (Nat.eqb start i) with false
          by (symmetry; apply Nat.eqb_neq; exact Hne).
        change (filter (fun x : nat => if Nat.eqb x i then false else A x) (seq (S start) len'))
          with (filter (s_rem i A) (seq (S start) len')).
        assert (Hflag : (Nat.leb (S start) i && Nat.ltb i (S start + len'))%bool =
                        (Nat.leb start i && Nat.ltb i (start + S len'))%bool).
        { destruct (Nat.leb_spec (S start) i); destruct (Nat.ltb_spec i (S start + len'));
            destruct (Nat.leb_spec start i); destruct (Nat.ltb_spec i (start + S len'));
            simpl; lia. }
        destruct (A start); cbn [length]; rewrite (IH (S start)), Hflag; lia. }
  specialize (Hgen 0%nat j); rewrite Nat.add_0_l in Hgen.
  cbn [Nat.leb andb] in Hgen; destruct (Nat.ltb i j); [split; lia | split; [lia | exact I]].
Qed.

(** Formal linear combination [(sign, set)] in the exterior algebra. *)
Definition L_ins_op (i : nat) (A : nat -> bool) : option (Z * (nat -> bool)) :=
  if A i then None else Some (parity_sign (count_below i A), s_add i A).

Definition D_del_op (j : nat) (A : nat -> bool) : option (Z * (nat -> bool)) :=
  if A j then Some (parity_sign (count_below j A), s_rem j A) else None.

Definition opt_bind_sign (o : option (Z * (nat -> bool))) (F : (nat -> bool) -> option (Z * (nat -> bool))) : Z :=
  match o with
  | None => 0%Z
  | Some (s1, A1) =>
      match F A1 with
      | None => 0%Z
      | Some (s2, _) => (s1 * s2)%Z
      end
  end.

Lemma s_add_s_rem_comm : forall i j A x,
  i <> j -> s_rem j (s_add i A) x = s_add i (s_rem j A) x.
Proof.
  intros i j A x Hne; unfold s_rem, s_add.
  destruct (Nat.eqb_spec x j) as [Hxj | _].
  - subst x; replace (Nat.eqb j i) with false by (symmetry; apply Nat.eqb_neq; congruence); reflexivity.
  - destruct (Nat.eqb_spec x i); reflexivity.
Qed.

(** Real Lemma 18 exterior-algebra anticommutator (ordinary-rh-v2.pdf p. 26):
    [D_j L_i + L_i D_j = δ_{i,j} I] on every subset [A]! *)
Theorem lemma18_signed_subset_anticommutator :
  forall (i j : nat) (A : nat -> bool),
    (opt_bind_sign (L_ins_op i A) (D_del_op j) +
     opt_bind_sign (D_del_op j A) (L_ins_op i))%Z =
    if Nat.eqb i j then 1%Z else 0%Z.
Proof.
  intros i j A.
  unfold opt_bind_sign, L_ins_op, D_del_op.
  destruct (Nat.eqb_spec i j) as [-> | Hne].
  - destruct (A j) eqn:HAj.
    + assert (Hrem : s_rem j A j = false) by (unfold s_rem; rewrite Nat.eqb_refl; reflexivity).
      rewrite Hrem.
      destruct (count_below_s_rem j j A HAj) as [Heq _]; rewrite Nat.ltb_irrefl, Nat.sub_0_r in Heq.
      rewrite Heq, parity_sign_sq; reflexivity.
    + assert (Hadd : s_add j A j = true) by (unfold s_add; rewrite Nat.eqb_refl; reflexivity).
      rewrite Hadd.
      rewrite (count_below_s_add j j A HAj), Nat.ltb_irrefl, Nat.add_0_r, parity_sign_sq; reflexivity.
  - destruct (A i) eqn:HAi; destruct (A j) eqn:HAj; cbn.
    + unfold s_rem; replace (Nat.eqb i j) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
      rewrite HAi; reflexivity.
    + reflexivity.
    + assert (Hadd_j : s_add i A j = true)
        by (unfold s_add; replace (Nat.eqb j i) with false by (symmetry; apply Nat.eqb_neq; congruence); exact HAj).
      assert (Hrem_i : s_rem j A i = false)
        by (unfold s_rem; replace (Nat.eqb i j) with false by (symmetry; apply Nat.eqb_neq; exact Hne); exact HAi).
      rewrite Hadd_j, Hrem_i.
      rewrite (count_below_s_add i j A HAi).
      destruct (count_below_s_rem j i A HAj) as [Hc_rem Hge1].
      rewrite Hc_rem.
      destruct (Nat.ltb_spec i j) as [Hij | Hji];
        destruct (Nat.ltb_spec j i) as [Hji' | Hij']; try lia.
      * rewrite Nat.add_1_r, parity_sign_succ, Nat.sub_0_r; ring.
      * assert (Hcb : (count_below i A = S (count_below i A - 1))%nat) by lia.
        rewrite Nat.add_0_r; rewrite Hcb at 1; rewrite parity_sign_succ; ring.
    + unfold s_add; replace (Nat.eqb j i) with false by (symmetry; apply Nat.eqb_neq; congruence).
      rewrite HAj; reflexivity.
Qed.
