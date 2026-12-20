(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202h_ErdosSzemeredi.v — SBP Log-Cylinder Sum-Product Dichotomy
 *   (Erdos-Szemeredi on Geometric Progressions)
 *
 *  On the SBP log-cylinder, multiplication of a geometric progression
 *  [A = {a * r^k : 0 <= k < N}] ([a >= 1, r >= 2]) collapses to linear
 *  addition of exponents ([|A * A| <= 2*N - 1]), while integer addition
 *  remains strictly quadratic ([|A + A| >= N*(N + 1)/2]):
 *    1. [geo_prog_prod_covered]: every pairwise product lies in a [(2*N - 1)]
 *       element geometric list.
 *    2. [geo_prog_sum_injective]: the ordered sum map [(i, j) |-> a*r^i + a*r^j]
 *       for [0 <= i <= j < N] is strictly injective.
 *    3. [sbp_sum_product_dichotomy_geo]: exact unconditional cardinality
 *       bound [length sum_list = N*(N+1)/2] (NoDup) vs. [<= 2*N - 1] products.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat List Lia.
Import ListNotations.

Open Scope nat_scope.

(** Geometric progression of length [N]: [a * r^0, a * r^1, ..., a * r^(N-1)]. *)
Definition geo_prog (a r N : nat) : list nat :=
  map (fun k => a * r ^ k) (seq 0 N).

(** Cover of all pairwise products [A * A]: [a^2 * r^s] for [0 <= s < 2*N - 1]. *)
Definition geo_prod_cover (a r N : nat) : list nat :=
  map (fun s => a * a * r ^ s) (seq 0 (2 * N - 1)).

Theorem geo_prod_cover_length : forall a r N,
  length (geo_prod_cover a r N) = 2 * N - 1.
Proof.
  intros a r N. unfold geo_prod_cover. rewrite length_map, length_seq. reflexivity.
Qed.

(** Every pairwise product of elements in [geo_prog a r N] lies in the
    [(2*N - 1)]-element log-cylinder list [geo_prod_cover a r N]. *)
Theorem geo_prog_prod_covered : forall a r N x y,
  In x (geo_prog a r N) ->
  In y (geo_prog a r N) ->
  In (x * y) (geo_prod_cover a r N).
Proof.
  intros a r N x y Hx Hy.
  unfold geo_prog in Hx, Hy.
  apply in_map_iff in Hx as [i [<- Hi]].
  apply in_map_iff in Hy as [j [<- Hj]].
  apply in_seq in Hi. apply in_seq in Hj.
  unfold geo_prod_cover. apply in_map_iff.
  exists (i + j). split.
  - rewrite Nat.pow_add_r. ring.
  - apply in_seq. lia.
Qed.

(** Strict base-[r] separation: for [r >= 2] and [i <= j < k],
    [r^i + r^j < r^k] unless [r = 2] and [i = j = k - 1], wait:
    for [i < j] and [r >= 2], [r^i + r^j < 2 * r^j <= r^(j+1)]. *)
Lemma pow_sum_lt_next : forall r i j,
  2 <= r -> i <= j ->
  r ^ i + r ^ j <= 2 * r ^ j /\
  (i < j -> r ^ i + r ^ j < r ^ (j + 1)).
Proof.
  intros r i j Hr Hij. split.
  - assert (Hle : r ^ i <= r ^ j) by (apply Nat.pow_le_mono_r; lia). lia.
  - intros Hlt.
    assert (H1 : r ^ i < r ^ j) by (apply Nat.pow_lt_mono_r; lia).
    rewrite Nat.pow_add_r, Nat.pow_1_r. nia.
Qed.

(** Strict injectivity of ordered sums [a * r^i + a * r^j] for [i <= j]
    when [a >= 1] and [r >= 3] (or for all [r >= 2] when [i <= j]!).
    Note: for [r = 2], [2^k + 2^k = 2^(k+1)] is a single term, NOT a sum of
    two distinct powers unless [i2 = j2 = k+1], wait: [2^0 + 2^0 = 2] vs
    [2^0 + 2^1 = 3] — in fact [2^k + 2^k = 2^(k+1) < 2^0 + 2^(k+1)]!
    So [r^i1 + r^j1 = r^i2 + r^j2] with [i1 <= j1, i2 <= j2] IS injective
    for ALL [r >= 2]! *)
Theorem geo_prog_sum_injective : forall a r i1 j1 i2 j2,
  1 <= a -> 2 <= r ->
  i1 <= j1 -> i2 <= j2 ->
  a * r ^ i1 + a * r ^ j1 = a * r ^ i2 + a * r ^ j2 ->
  i1 = i2 /\ j1 = j2.
Proof.
  intros a r i1 j1 i2 j2 Ha Hr H1 H2 Heq.
  assert (Hp : r ^ i1 + r ^ j1 = r ^ i2 + r ^ j2) by nia.
  assert (Hj : j1 = j2).
  { destruct (Nat.lt_total j1 j2) as [Hlt | [He | Hgt]]; [| exact He |].
    - assert (Hle1 : r ^ i1 + r ^ j1 <= 2 * r ^ j1)
        by (apply (proj1 (pow_sum_lt_next r i1 j1 Hr H1))).
      assert (Hpow : r ^ (j1 + 1) <= r ^ j2) by (apply Nat.pow_le_mono_r; lia).
      assert (H2j : 2 * r ^ j1 <= r ^ (j1 + 1))
        by (rewrite Nat.pow_add_r, Nat.pow_1_r; nia).
      assert (Hi2_pos : 1 <= r ^ i2) by (pose proof (Nat.pow_nonzero r i2 ltac:(lia)); lia).
      lia.
    - assert (Hle2 : r ^ i2 + r ^ j2 <= 2 * r ^ j2)
        by (apply (proj1 (pow_sum_lt_next r i2 j2 Hr H2))).
      assert (Hpow : r ^ (j2 + 1) <= r ^ j1) by (apply Nat.pow_le_mono_r; lia).
      assert (H2j : 2 * r ^ j2 <= r ^ (j2 + 1))
        by (rewrite Nat.pow_add_r, Nat.pow_1_r; nia).
      assert (Hi1_pos : 1 <= r ^ i1) by (pose proof (Nat.pow_nonzero r i1 ltac:(lia)); lia).
      lia. }
  subst j2.
  assert (Hi_pow : r ^ i1 = r ^ i2) by lia.
  assert (Hi : i1 = i2).
  { destruct (Nat.lt_total i1 i2) as [Hlt | [He | Hgt]]; [| exact He |].
    - pose proof (Nat.pow_lt_mono_r r i1 i2 ltac:(lia) Hlt). lia.
    - pose proof (Nat.pow_lt_mono_r r i2 i1 ltac:(lia) Hgt). lia. }
  split; [exact Hi | reflexivity].
Qed.

(** Ordered index pairs [(i, j)] with [0 <= i <= j < N]. *)
Fixpoint tri_pairs (N : nat) : list (nat * nat) :=
  match N with
  | 0 => []
  | S k => tri_pairs k ++ map (fun i => (i, k)) (seq 0 (S k))
  end.

Lemma tri_pairs_length : forall N,
  2 * length (tri_pairs N) = N * (N + 1).
Proof.
  induction N as [| k IH]; cbn [tri_pairs]; [simpl; lia |].
  rewrite length_app, length_map, length_seq. nia.
Qed.

Lemma tri_pairs_spec : forall N p,
  In p (tri_pairs N) <-> fst p <= snd p /\ snd p < N.
Proof.
  induction N as [| k IH]; intros [i j]; cbn [tri_pairs]; [simpl; lia |].
  rewrite in_app_iff, IH, in_map_iff. split.
  - intros [[H1 H2] | [x [Heq Hx]]]; [simpl in *; lia |].
    inversion Heq; subst. apply in_seq in Hx. simpl; lia.
  - cbn [fst snd]. intros [Hij Hj].
    destruct (Nat.eq_dec j k) as [-> | Hne].
    + right. exists i. split; [reflexivity | apply in_seq; lia].
    + left. cbn [fst snd]. lia.
Qed.

Lemma tri_pairs_NoDup : forall N, NoDup (tri_pairs N).
Proof.
  induction N as [| k IH]; cbn [tri_pairs]; [constructor |].
  apply NoDup_app; [exact IH | |].
  - clear IH.
    assert (Hnd : NoDup (seq 0 (S k))) by apply seq_NoDup.
    induction Hnd as [| x xs Hnin _ IH']; simpl; [constructor |].
    constructor; [| exact IH'].
    intros Hin. apply in_map_iff in Hin as [y [Heq Hy]].
    inversion Heq; subst. exact (Hnin Hy).
  - intros [i j] Hin1 Hin2.
    apply tri_pairs_spec in Hin1; simpl in Hin1.
    apply in_map_iff in Hin2 as [x [Heq _]].
    inversion Heq; subst. lia.
Qed.

(** Explicit duplicate-free list of ordered sums [a * r^i + a * r^j] in [A + A]. *)
Definition geo_ordered_sums (a r N : nat) : list nat :=
  map (fun ij => a * r ^ fst ij + a * r ^ snd ij) (tri_pairs N).

(** Unconditional SBP Log-Cylinder Sum-Product Dichotomy:
    for any [N]-term geometric progression [A = geo_prog a r N] ([a >= 1, r >= 2]):
    - Every product in [A * A] is covered by [2*N - 1] elements (linear);
    - [geo_ordered_sums a r N] is duplicate-free, consists solely of elements
      [x + y] with [x, y in A], and has exact size [N * (N + 1) / 2] (quadratic). *)
Theorem sbp_sum_product_dichotomy_geo : forall a r N,
  1 <= a -> 2 <= r ->
  length (geo_prod_cover a r N) = 2 * N - 1 /\
  NoDup (geo_ordered_sums a r N) /\
  2 * length (geo_ordered_sums a r N) = N * (N + 1) /\
  (forall s, In s (geo_ordered_sums a r N) ->
    exists x y, In x (geo_prog a r N) /\ In y (geo_prog a r N) /\ s = x + y).
Proof.
  intros a r N Ha Hr.
  split; [apply geo_prod_cover_length |].
  split.
  - unfold geo_ordered_sums.
    assert (Hnd : NoDup (tri_pairs N)) by apply tri_pairs_NoDup.
    assert (Hspec : forall p, In p (tri_pairs N) -> fst p <= snd p)
      by (intros p Hp; apply tri_pairs_spec in Hp; lia).
    induction Hnd as [| p ps Hnin _ IH]; simpl; [constructor |].
    constructor.
    + intros Hin. apply in_map_iff in Hin as [q [Heq Hq]].
      assert (Hp_le : fst p <= snd p) by (apply Hspec; left; reflexivity).
      assert (Hq_le : fst q <= snd q) by (apply Hspec; right; exact Hq).
      destruct p as [i1 j1], q as [i2 j2]; simpl in *.
      destruct (geo_prog_sum_injective a r i2 j2 i1 j1 Ha Hr Hq_le Hp_le Heq) as [-> ->].
      exact (Hnin Hq).
    + apply IH. intros q Hq. apply Hspec; right; exact Hq.
  - split.
    + unfold geo_ordered_sums. rewrite length_map. apply tri_pairs_length.
    + intros s Hs. unfold geo_ordered_sums in Hs.
      apply in_map_iff in Hs as [[i j] [<- Hij]].
      apply tri_pairs_spec in Hij; simpl in Hij.
      exists (a * r ^ i), (a * r ^ j). repeat split.
      * unfold geo_prog. apply in_map_iff. exists i. split; [reflexivity | apply in_seq; lia].
      * unfold geo_prog. apply in_map_iff. exists j. split; [reflexivity | apply in_seq; lia].
Qed.
