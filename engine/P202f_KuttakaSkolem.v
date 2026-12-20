(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202f_KuttakaSkolem.v — Rank-2 Skolem Positivity & Mod-p Zero-Set
 *   Periodicity via *Kuttaka* Matrices ([N13_SignedCFLine] + [P02d_IntegerMaster])
 *
 *  Every unimodular rank-2 linear recurrence [u_{n+2} = q * u_{n+1} + u_n] is
 *  exact iteration of [kuttaka_mat (-q)] ([N13_SignedCFLine]):
 *    1. Unconditional Positivity & Zero-Freeness over [Z]:
 *         For [q >= 0] and [0 < u0, 0 < u1], [0 < kuttaka_rec q u0 u1 n] for
 *         all [n] (and strictly increasing for [q >= 1, u0 <= u1]).
 *    2. Exact Mod-p Reversibility:
 *         [kuttaka_rec_step_mod p q] is inverted by [kuttaka_rec_step_inv_mod p q]
 *         (zero division, from [det (kuttaka_mat (-q)) = -1]).
 *    3. Pure Periodicity & Periodic Mod-p Zero Set (Skolem-Mahler-Lech mod p):
 *         Via [N17_SiegelPigeonholeLine.pigeonhole_list] on [{0..p-1}^2] +
 *         reversibility, there exists [1 <= T <= p^2] such that
 *         [kuttaka_rec q u0 u1 (n + T) mod p = kuttaka_rec q u0 u1 n mod p]
 *         for all [n], lifted directly onto [int_master].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia.
Import ListNotations.
From SBP Require Import N13_SignedCFLine N17_SiegelPigeonholeLine
                        P02d_IntegerMaster.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. RANK-2 KUTTAKA RECURRENCE & UNCONDITIONAL Z-POSITIVITY                 *)
(** ========================================================================= *)

Definition kuttaka_rec_step (q : Z) (st : Z * Z) : Z * Z :=
  (snd st, q * snd st + fst st).

Definition kuttaka_rec (q u0 u1 : Z) (n : nat) : Z :=
  fst (Nat.iter n (kuttaka_rec_step q) (u0, u1)).

(** Exact identification with [N13_SignedCFLine.kuttaka_mat (-q)]. *)
Theorem kuttaka_rec_step_is_mat : forall q a b,
  kuttaka_rec_step q (a, b) =
  (m11 (kuttaka_mat (- q)) * a + m12 (kuttaka_mat (- q)) * b,
   m21 (kuttaka_mat (- q)) * a + m22 (kuttaka_mat (- q)) * b).
Proof.
  intros q a b.
  unfold kuttaka_rec_step, kuttaka_mat; cbn [m11 m12 m21 m22 fst snd].
  f_equal; ring.
Qed.

Lemma kuttaka_rec_step_pos : forall q n u0 u1,
  0 <= q -> 0 < u0 -> 0 < u1 ->
  0 < fst (Nat.iter n (kuttaka_rec_step q) (u0, u1)) /\
  0 < snd (Nat.iter n (kuttaka_rec_step q) (u0, u1)).
Proof.
  intros q n u0 u1 Hq Hu0 Hu1.
  induction n as [| n [Ha Hb]]; simpl; [split; assumption |].
  set (st := Nat.iter n (kuttaka_rec_step q) (u0, u1)) in *.
  unfold kuttaka_rec_step; simpl. split; [exact Hb | nia].
Qed.

(** Unconditional rank-2 Skolem positivity & zero-freeness over [Z]. *)
Theorem kuttaka_skolem_positivity : forall q u0 u1 n,
  0 <= q -> 0 < u0 -> 0 < u1 ->
  0 < kuttaka_rec q u0 u1 n /\ kuttaka_rec q u0 u1 n <> 0.
Proof.
  intros q u0 u1 n Hq Hu0 Hu1.
  destruct (kuttaka_rec_step_pos q n u0 u1 Hq Hu0 Hu1) as [Ha _].
  unfold kuttaka_rec. lia.
Qed.

(** Strict monotonicity for [q >= 1] and [0 < u0 <= u1]. *)
Theorem kuttaka_skolem_strict_inc : forall q u0 u1 n,
  1 <= q -> 0 < u0 -> u0 <= u1 ->
  kuttaka_rec q u0 u1 (S n) < kuttaka_rec q u0 u1 (S (S n)).
Proof.
  intros q u0 u1 n Hq Hu0 Hle.
  unfold kuttaka_rec.
  destruct (kuttaka_rec_step_pos q n u0 u1 ltac:(lia) Hu0 ltac:(lia)) as [Ha Hb].
  simpl. set (st := Nat.iter n (kuttaka_rec_step q) (u0, u1)) in *.
  unfold kuttaka_rec_step; simpl. nia.
Qed.

(** ========================================================================= *)
(** 2. EXACT MOD-p REVERSIBILITY & PURE PERIODICITY (PIGEONHOLE)              *)
(** ========================================================================= *)

Definition kuttaka_rec_step_mod (p q : Z) (st : Z * Z) : Z * Z :=
  (snd st mod p, (q * snd st + fst st) mod p).

Definition kuttaka_rec_step_inv_mod (p q : Z) (st : Z * Z) : Z * Z :=
  ((snd st - q * fst st) mod p, fst st mod p).

Lemma kuttaka_rec_mod_roundtrip : forall p q a b,
  0 < p ->
  kuttaka_rec_step_inv_mod p q (kuttaka_rec_step_mod p q (a, b)) =
  (a mod p, b mod p).
Proof.
  intros p q a b Hp.
  unfold kuttaka_rec_step_inv_mod, kuttaka_rec_step_mod; simpl.
  f_equal.
  - rewrite Zminus_mod, Zmod_mod, Zmult_mod, Zmod_mod, <- Zmult_mod, <- Zminus_mod.
    replace (q * b + a - q * b) with a by ring. reflexivity.
  - apply Zmod_mod.
Qed.

Lemma kuttaka_rec_iter_mod_compat : forall p q n u0 u1,
  0 < p ->
  Nat.iter n (kuttaka_rec_step_mod p q) (u0 mod p, u1 mod p) =
  (fst (Nat.iter n (kuttaka_rec_step q) (u0, u1)) mod p,
   snd (Nat.iter n (kuttaka_rec_step q) (u0, u1)) mod p).
Proof.
  intros p q n u0 u1 Hp.
  induction n as [| n IH]; simpl; [reflexivity |].
  rewrite IH.
  unfold kuttaka_rec_step_mod, kuttaka_rec_step; simpl.
  f_equal; [apply Zmod_mod |].
  rewrite Zplus_mod, Zmult_mod, Zmod_mod, <- Zmult_mod, Zmod_mod, <- Zplus_mod.
  reflexivity.
Qed.

Lemma kuttaka_rec_iter_range : forall p q n u0 u1,
  0 < p ->
  let st := Nat.iter n (kuttaka_rec_step_mod p q) (u0 mod p, u1 mod p) in
  0 <= fst st < p /\ 0 <= snd st < p.
Proof.
  intros p q n u0 u1 Hp.
  rewrite kuttaka_rec_iter_mod_compat by exact Hp; simpl.
  split; apply Z.mod_pos_bound; exact Hp.
Qed.

Lemma iter_add : forall {A : Type} (f : A -> A) (m n : nat) (x : A),
  Nat.iter (m + n) f x = Nat.iter m f (Nat.iter n f x).
Proof.
  intros A f m n x. induction m as [| m IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma kuttaka_rec_mod_cancel_step : forall p q s1 s2,
  0 < p ->
  0 <= fst s1 < p -> 0 <= snd s1 < p ->
  0 <= fst s2 < p -> 0 <= snd s2 < p ->
  kuttaka_rec_step_mod p q s1 = kuttaka_rec_step_mod p q s2 ->
  s1 = s2.
Proof.
  intros p q [a1 b1] [a2 b2] Hp Ha1 Hb1 Ha2 Hb2 Heq. simpl in *.
  assert (Hinv : kuttaka_rec_step_inv_mod p q (kuttaka_rec_step_mod p q (a1, b1)) =
                 kuttaka_rec_step_inv_mod p q (kuttaka_rec_step_mod p q (a2, b2)))
    by (f_equal; exact Heq).
  rewrite !kuttaka_rec_mod_roundtrip in Hinv by exact Hp.
  rewrite !Z.mod_small in Hinv by assumption.
  exact Hinv.
Qed.

Lemma kuttaka_rec_mod_cancel_iter : forall p q u0 u1 i j,
  0 < p ->
  Nat.iter i (kuttaka_rec_step_mod p q) (u0 mod p, u1 mod p) =
  Nat.iter (i + j) (kuttaka_rec_step_mod p q) (u0 mod p, u1 mod p) ->
  (u0 mod p, u1 mod p) =
  Nat.iter j (kuttaka_rec_step_mod p q) (u0 mod p, u1 mod p).
Proof.
  intros p q u0 u1 i j Hp.
  induction i as [| i IH]; simpl; [intro H; exact H |].
  intros Heq. apply IH.
  eapply kuttaka_rec_mod_cancel_step; [exact Hp | | | | | exact Heq];
    try (destruct (kuttaka_rec_iter_range p q i u0 u1 Hp); assumption);
    destruct (kuttaka_rec_iter_range p q (i + j) u0 u1 Hp); assumption.
Qed.

(** Encode a pair in [{0..p-1}^2] injectively into [{0..p^2-1}]. *)
Definition pair_code (p : nat) (st : Z * Z) : nat :=
  (Z.to_nat (fst st) * p + Z.to_nat (snd st))%nat.

Lemma pair_code_bound : forall p st,
  0 < p -> 0 <= fst st < p -> 0 <= snd st < p ->
  (pair_code (Z.to_nat p) st < Z.to_nat p * Z.to_nat p)%nat.
Proof.
  intros p [a b] Hp Ha Hb. unfold pair_code; simpl in *. nia.
Qed.

Lemma pair_code_inj : forall p s1 s2,
  0 < p ->
  0 <= fst s1 < p -> 0 <= snd s1 < p ->
  0 <= fst s2 < p -> 0 <= snd s2 < p ->
  pair_code (Z.to_nat p) s1 = pair_code (Z.to_nat p) s2 ->
  s1 = s2.
Proof.
  intros p [a1 b1] [a2 b2] Hp Ha1 Hb1 Ha2 Hb2 Heq.
  unfold pair_code in Heq; simpl in *.
  assert (Hb1n : (Z.to_nat b1 < Z.to_nat p)%nat) by lia.
  assert (Hb2n : (Z.to_nat b2 < Z.to_nat p)%nat) by lia.
  assert (Hp_nat : (0 < Z.to_nat p)%nat) by lia.
  assert (Hdiv : (Z.to_nat a1 = Z.to_nat a2 /\ Z.to_nat b1 = Z.to_nat b2)%nat).
  { split.
    - pose proof (Nat.div_unique (Z.to_nat a1 * Z.to_nat p + Z.to_nat b1) (Z.to_nat p) (Z.to_nat a1) (Z.to_nat b1) Hb1n ltac:(nia)) as H1.
      pose proof (Nat.div_unique (Z.to_nat a2 * Z.to_nat p + Z.to_nat b2) (Z.to_nat p) (Z.to_nat a2) (Z.to_nat b2) Hb2n ltac:(nia)) as H2.
      rewrite Heq in H1. lia.
    - pose proof (Nat.mod_unique (Z.to_nat a1 * Z.to_nat p + Z.to_nat b1) (Z.to_nat p) (Z.to_nat a1) (Z.to_nat b1) Hb1n ltac:(nia)) as H1.
      pose proof (Nat.mod_unique (Z.to_nat a2 * Z.to_nat p + Z.to_nat b2) (Z.to_nat p) (Z.to_nat a2) (Z.to_nat b2) Hb2n ltac:(nia)) as H2.
      rewrite Heq in H1. lia. }
  f_equal; lia.
Qed.

(** Pure periodicity of every rank-2 *kuttaka* recurrence modulo any [p >= 1],
    with explicit period bound [1 <= T <= p^2], and periodic mod-p zero set. *)
Theorem kuttaka_skolem_mod_p_periodic : forall p q u0 u1,
  1 <= p ->
  exists T : nat,
    (1 <= T <= Z.to_nat p * Z.to_nat p)%nat /\
    (forall n : nat, kuttaka_rec q u0 u1 (n + T) mod p = kuttaka_rec q u0 u1 n mod p) /\
    (forall n : nat, kuttaka_rec q u0 u1 (n + T) mod p = 0 <-> kuttaka_rec q u0 u1 n mod p = 0).
Proof.
  intros p q u0 u1 Hp1.
  assert (Hp : 0 < p) by lia.
  set (pn := Z.to_nat p).
  set (N := (pn * pn)%nat).
  set (s0 := (u0 mod p, u1 mod p)).
  set (f := fun i : nat => pair_code pn (Nat.iter i (kuttaka_rec_step_mod p q) s0)).
  destruct (pigeonhole_list Nat.eq_dec Nat.eq_dec f (seq 0 (N + 1)) (seq 0 N))
    as [i1 [i2 [Hi1 [Hi2 [Hne Hfeq]]]]].
  - apply seq_NoDup.
  - intros i Hi. apply in_seq. split; [lia |].
    unfold f, N, pn.
    destruct (kuttaka_rec_iter_range p q i u0 u1 Hp) as [Ha Hb].
    apply pair_code_bound; assumption.
  - rewrite !length_seq. lia.
  - apply in_seq in Hi1. apply in_seq in Hi2.
    assert (Hst_eq :
      Nat.iter i1 (kuttaka_rec_step_mod p q) s0 =
      Nat.iter i2 (kuttaka_rec_step_mod p q) s0).
    { apply (pair_code_inj p); [exact Hp | | | | | exact Hfeq];
      try (destruct (kuttaka_rec_iter_range p q i1 u0 u1 Hp); assumption);
      destruct (kuttaka_rec_iter_range p q i2 u0 u1 Hp); assumption. }
    assert (Hperiod : exists T : nat,
      (1 <= T <= N)%nat /\
      s0 = Nat.iter T (kuttaka_rec_step_mod p q) s0).
    { destruct (Nat.lt_total i1 i2) as [Hlt | [Heq | Hgt]]; [| contradiction |].
      - exists (i2 - i1)%nat. split; [lia |].
        apply (kuttaka_rec_mod_cancel_iter p q u0 u1 i1 (i2 - i1) Hp).
        replace (i1 + (i2 - i1))%nat with i2 by lia. exact Hst_eq.
      - exists (i1 - i2)%nat. split; [lia |].
        apply (kuttaka_rec_mod_cancel_iter p q u0 u1 i2 (i1 - i2) Hp).
        replace (i2 + (i1 - i2))%nat with i1 by lia. symmetry. exact Hst_eq. }
    destruct Hperiod as [T [HT Hper]].
    exists T. split; [exact HT |].
    assert (Hrec_per : forall n : nat,
      kuttaka_rec q u0 u1 (n + T) mod p = kuttaka_rec q u0 u1 n mod p).
    { intros n. unfold kuttaka_rec.
      pose proof (kuttaka_rec_iter_mod_compat p q (n + T) u0 u1 Hp) as H1.
      pose proof (kuttaka_rec_iter_mod_compat p q n u0 u1 Hp) as H2.
      fold s0 in H1, H2.
      rewrite iter_add, <- Hper in H1.
      rewrite H2 in H1. inversion H1. reflexivity. }
    split; [exact Hrec_per |].
    intros n. rewrite Hrec_per. tauto.
Qed.

(** Lifted directly onto [int_master]: for any [int_master] state [m] with
    [im_p m >= 1], the *kuttaka* recurrence generated by [im_w m] with initial
    state [(1, im_signed m)] (sentinel-free!) is purely periodic mod [im_p m]
    with period [1 <= T <= (im_p m)^2]. *)
Corollary im_kuttaka_skolem_periodic : forall m : int_master,
  1 <= im_p m ->
  exists T : nat,
    (1 <= T <= Z.to_nat (im_p m) * Z.to_nat (im_p m))%nat /\
    (forall n : nat,
      kuttaka_rec (im_w m) 1 (im_signed m) (n + T) mod (im_p m) =
      kuttaka_rec (im_w m) 1 (im_signed m) n mod (im_p m)) /\
    (forall n : nat,
      kuttaka_rec (im_w m) 1 (im_signed m) (n + T) mod (im_p m) = 0 <->
      kuttaka_rec (im_w m) 1 (im_signed m) n mod (im_p m) = 0).
Proof.
  intros m Hp.
  apply kuttaka_skolem_mod_p_periodic. exact Hp.
Qed.
