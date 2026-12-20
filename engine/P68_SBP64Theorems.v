(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P68_SBP64Theorems.v — Formal Coq Proofs for SBP64, SBP96 Overlay & Algebraic Log-Phi Base.
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import Logic.ProofIrrelevance.
From SBP Require Import P04_Layout.

Open Scope Z_scope.

(** ── 1. SBP64 Format Definitions & Constants ── *)

Definition SBP64_IDX_BITS : Z := 16.
Definition SBP64_LIN_BITS : Z := 48.
Definition SBP64_IDX_MAX  : Z := 65535.              (* 2^16 - 1 *)
Definition SBP64_LIN_SCALE: Z := 281474976710656.     (* 2^48 *)
Definition SBP64_LIN_MAX  : Z := 281474976710655.     (* 2^48 - 1 *)
Definition SBP64_MIRROR   : Z := p_mirror sbp64.
(* 0xC000_0000_0000_0000 = 49152 * 2^48: 1.0 in the middle of the positive
   half, idx 3/4 of span with lin 0, as at every width (P04_Layout.v). *)

Definition SBP96_GUARD_BITS : Z := 32.
Definition SBP96_LIN_BITS   : Z := 80.               (* 48 + 32 *)
Definition SBP96_LIN_SCALE  : Z := 1208925819614629174706176. (* 2^80 *)
Definition SBP96_MIRROR     : Z := SBP64_MIRROR * (2 ^ SBP96_GUARD_BITS).

Record Sbp64Word := {
  idx64 : Z;
  lin64 : Z;
  idx64_bound : 0 <= idx64 < 65536;
  lin64_bound : 0 <= lin64 < SBP64_LIN_SCALE
}.

Definition sbp64_to_word (w : Sbp64Word) : Z :=
  (idx64 w) * SBP64_LIN_SCALE + (lin64 w).

Definition sbp64_is_pos (w : Sbp64Word) : bool :=
  32768 <=? idx64 w.

Definition sbp64_is_zero (w : Sbp64Word) : bool :=
  (idx64 w =? 0) && (lin64 w =? 0).

(** Negation with ZERO and NAN sentinel NOOP: zero remains zero, NAN remains NAN; non-zero flips index *)
Definition sbp64_neg_idx (i : Z) : Z :=
  if i =? 0 then 0
  else if i =? 65535 then 65535
  else 65535 - i.

Lemma sbp64_neg_idx_bound : forall i,
  0 <= i < 65536 -> 0 <= sbp64_neg_idx i < 65536.
Proof.
  intros i H. unfold sbp64_neg_idx.
  destruct (i =? 0); try lia.
  destruct (i =? 65535); lia.
Qed.

Definition sbp64_neg (w : Sbp64Word) : Sbp64Word :=
  if sbp64_is_zero w then w
  else {| idx64 := sbp64_neg_idx (idx64 w);
          lin64 := lin64 w;
          idx64_bound := sbp64_neg_idx_bound (idx64 w) (idx64_bound w);
          lin64_bound := lin64_bound w |}.

(** ── 2. SBP64 Word Equality & Involution Theorems ── *)

Lemma sbp64_eq : forall (w1 w2 : Sbp64Word),
  idx64 w1 = idx64 w2 -> lin64 w1 = lin64 w2 -> w1 = w2.
Proof.
  intros [i1 l1 p1 q1] [i2 l2 p2 q2] Hi Hl.
  simpl in *. subst.
  assert (p1 = p2) by apply proof_irrelevance.
  assert (q1 = q2) by apply proof_irrelevance.
  subst. reflexivity.
Qed.

Lemma sbp64_neg_idx_involutive : forall i,
  0 <= i < 65536 ->
  sbp64_neg_idx (sbp64_neg_idx i) = i.
Proof.
  intros i Hi. unfold sbp64_neg_idx.
  destruct (i =? 0) eqn:E1.
  - apply Z.eqb_eq in E1. subst. simpl. reflexivity.
  - apply Z.eqb_neq in E1.
    destruct (i =? 65535) eqn:E2.
    + apply Z.eqb_eq in E2. subst. simpl. reflexivity.
    + apply Z.eqb_neq in E2.
      destruct (65535 - i =? 0) eqn:E3.
      * apply Z.eqb_eq in E3. lia.
      * destruct (65535 - i =? 65535) eqn:E4.
        { apply Z.eqb_eq in E4. lia. }
        { lia. }
Qed.

(** Theorem: ZERO is a strict sentinel NOOP under negation (NO signed zero) *)
Theorem sbp64_neg_zero_noop : forall (w : Sbp64Word),
  sbp64_is_zero w = true -> sbp64_neg w = w.
Proof.
  intros w Hz. unfold sbp64_neg. rewrite Hz. reflexivity.
Qed.

(** Theorem 1: SBP64 Negation is an Exact Strict Involution *)
Theorem sbp64_neg_involution : forall (w : Sbp64Word),
  sbp64_neg (sbp64_neg w) = w.
Proof.
  intros [i l Hi Hl].
  unfold sbp64_neg at 2.
  unfold sbp64_is_zero at 1.
  cbn [idx64 lin64].
  destruct ((i =? 0) && (l =? 0)) eqn:Hz.
  - unfold sbp64_neg, sbp64_is_zero.
    cbn [idx64 lin64]. rewrite Hz. reflexivity.
  - unfold sbp64_neg, sbp64_is_zero.
    cbn [idx64 lin64].
    assert (Hnot : (sbp64_neg_idx i =? 0) && (l =? 0) = false).
    { apply andb_false_iff. apply andb_false_iff in Hz.
      destruct Hz as [Hzi | Hzl].
      - left. apply Z.eqb_neq. apply Z.eqb_neq in Hzi.
        unfold sbp64_neg_idx.
        destruct (i =? 0) eqn:Ei.
        + apply Z.eqb_eq in Ei. contradiction.
        + destruct (i =? 65535) eqn:Ei2; lia.
      - right. exact Hzl. }
    rewrite Hnot.
    apply sbp64_eq; cbn.
    + apply sbp64_neg_idx_involutive; auto.
    + reflexivity.
Qed.

(** Theorem 2: Sign-By-Position Reflection Bijectivity *)
Theorem sbp64_sign_reflection_bijective : forall (w : Sbp64Word),
  sbp64_is_zero w = false ->
  0 < idx64 w < 65535 ->
  sbp64_is_pos w = true <-> sbp64_is_pos (sbp64_neg w) = false.
Proof.
  intros [i l Hi Hl] Hz Hmid.
  cbn [idx64] in Hmid.
  unfold sbp64_is_pos, sbp64_neg.
  cbn [idx64].
  rewrite Hz. cbn [idx64].
  unfold sbp64_neg_idx.
  destruct (i =? 0) eqn:Ez.
  - apply Z.eqb_eq in Ez. lia.
  - destruct (i =? 65535) eqn:Ez2.
    + apply Z.eqb_eq in Ez2. lia.
    + destruct (32768 <=? i) eqn:E1.
      * apply Z.leb_le in E1.
        assert (E2 : (32768 <=? 65535 - i) = false).
        { apply Z.leb_gt. lia. }
        rewrite E2. tauto.
      * apply Z.leb_gt in E1.
        assert (E2 : (32768 <=? 65535 - i) = true).
        { apply Z.leb_le. lia. }
        rewrite E2. split; intros H; inversion H.
Qed.

(** Theorem 3: Injectivity & Zero Redundancy in 64-bit State Space *)
Theorem sbp64_word_injective : forall (w1 w2 : Sbp64Word),
  sbp64_to_word w1 = sbp64_to_word w2 ->
  idx64 w1 = idx64 w2 /\ lin64 w1 = lin64 w2.
Proof.
  intros [i1 l1 Hi1 Hl1] [i2 l2 Hi2 Hl2] Heq.
  unfold sbp64_to_word in Heq. simpl in *.
  assert (Hdiv : (i1 * SBP64_LIN_SCALE + l1) / SBP64_LIN_SCALE = (i2 * SBP64_LIN_SCALE + l2) / SBP64_LIN_SCALE) by congruence.
  rewrite Z.div_add_l in Hdiv by lia.
  rewrite Z.div_add_l in Hdiv by lia.
  rewrite (Z.div_small l1 SBP64_LIN_SCALE) in Hdiv by lia.
  rewrite (Z.div_small l2 SBP64_LIN_SCALE) in Hdiv by lia.
  rewrite !Z.add_0_r in Hdiv.
  subst i2.
  split; auto.
  lia.
Qed.

(** ── 3. SBP96 Wide Overlay & Exact Wireline Arithmetic ── *)

Definition widen_64_to_96 (w64 : Z) : Z :=
  SBP96_MIRROR + ((w64 - SBP64_MIRROR) * (2 ^ SBP96_GUARD_BITS)).

Definition narrow_96_to_64 (w96 : Z) : Z :=
  SBP64_MIRROR + ((w96 - SBP96_MIRROR) / (2 ^ SBP96_GUARD_BITS)).

(** Theorem 4: SBP64 -> SBP96 -> SBP64 Roundtrip is an Exact Identity *)
Theorem sbp96_widen_narrow_identity : forall (w64 : Z),
  narrow_96_to_64 (widen_64_to_96 w64) = w64.
Proof.
  intros w.
  unfold widen_64_to_96, narrow_96_to_64.
  replace (SBP96_MIRROR + (w - SBP64_MIRROR) * 2 ^ SBP96_GUARD_BITS - SBP96_MIRROR)
    with ((w - SBP64_MIRROR) * 2 ^ SBP96_GUARD_BITS) by ring.
  assert (Hneq: 2 ^ SBP96_GUARD_BITS <> 0) by (compute; lia).
  rewrite Z.div_mul by exact Hneq.
  ring.
Qed.

Definition omul96 (pa pb : Z) : Z := pa + pb - SBP96_MIRROR.
Definition odiv96 (pa pb : Z) : Z := pa - pb + SBP96_MIRROR.
Definition oneg96 (pa : Z) : Z := 2 * SBP96_MIRROR - pa.

Definition lin96_val (p : Z) : Z := p - SBP96_MIRROR.

(** Theorem 5: OMUL96 is Exact Signed Linear Addition in 96-bit Domain *)
Theorem sbp96_omul_exact : forall pa pb,
  lin96_val (omul96 pa pb) = lin96_val pa + lin96_val pb.
Proof.
  intros pa pb. unfold lin96_val, omul96. ring.
Qed.

(** Theorem 6: ODIV96 is Exact Signed Linear Subtraction in 96-bit Domain *)
Theorem sbp96_odiv_exact : forall pa pb,
  lin96_val (odiv96 pa pb) = lin96_val pa - lin96_val pb.
Proof.
  intros pa pb. unfold lin96_val, odiv96. ring.
Qed.

(** Theorem 7: ONEG96 is Exact Signed Negation Involutive Reflection *)
Theorem sbp96_oneg_exact : forall pa,
  lin96_val (oneg96 pa) = - (lin96_val pa) /\
  oneg96 (oneg96 pa) = pa.
Proof.
  intros pa. unfold lin96_val, oneg96. split; ring.
Qed.

(** ── 4. Algebraic Log-Phi Base & Fibonacci Recurrence ── *)

(** Fibonacci step in the algebraic basis (a, b) = a*phi + b *)
Definition fib_step (ab : Z * Z) : Z * Z :=
  let (a, b) := ab in (b, a + b).

Fixpoint fib_pow (n : nat) (ab : Z * Z) : Z * Z :=
  match n with
  | O => ab
  | S n' => fib_pow n' (fib_step ab)
  end.

Fixpoint fib (n : nat) : Z :=
  match n with
  | O => 0
  | S O => 1
  | S (S n' as p) => fib p + fib n'
  end.

Lemma fib_pow_step_comm : forall n ab,
  fib_pow n (fib_step ab) = fib_step (fib_pow n ab).
Proof.
  induction n; intros ab.
  - reflexivity.
  - simpl. rewrite IHn. reflexivity.
Qed.

(** Theorem 9: n-Step Fibonacci Exponentiation Evaluates Linear Phi Powers *)
Theorem fib_pow_fibonacci : forall n,
  fib_pow n (0, 1) = (fib n, fib (S n)).
Proof.
  induction n.
  - simpl. reflexivity.
  - replace (fib_pow (S n) (0, 1)) with (fib_pow n (fib_step (0, 1))) by reflexivity.
    rewrite fib_pow_step_comm.
    rewrite IHn.
    simpl.
    f_equal.
    ring.
Qed.
