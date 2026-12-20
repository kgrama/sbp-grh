(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13a_KuttakaSolverLine.v — Pure Constructive Kuttaka Solver & SL_2(Z) /
 *   Euler-Wallis Transfer-Matrix Line.
 *
 *  Built strictly on [Stdlib] + [N13_SignedCFLine] (ZERO P* imports, zero
 *  [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]):
 *    1. Guaranteed halving termination [kuttaka_terminates] in [<= |b|] steps
 *       and constructive Bezout identity [kuttaka_bezout_gcd].
 *    2. General constructive modular inverse [kuttaka_mod_inv] / [kuttaka_mod_inv_spec]
 *       for any modulus [0 < q] with [Z.gcd a q = 1], plus prime specialization
 *       [kuttaka_mod_inv_prime_spec].
 *    3. [SL_2(Z)] Kuttaka step inverse [kuttaka_mat_inv], right-product
 *       [kuttaka_mat_chain], left-fold convergent chain [kuttaka_chain],
 *       exact cross-determinant [conv_pair_cross_det], convergent gap
 *       [kuttaka_convergent_gap_exact], and Mobius map [mat2_mobius].
 *    4. Real 2x2 Euler-Wallis step matrix [ew_step_mat] and exact match
 *       [ew_step_mat_is_kuttaka] with [kuttaka_mat q].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N13_SignedCFLine.
Import ListNotations.

(** ========================================================================= *)
(** 1. TERMINATION & CONSTRUCTIVE BEZOUT VIA SIGNED KUTTAKA                    *)
(** ========================================================================= *)

Section KuttakaBezout.
  Local Open Scope Z_scope.

  Lemma Z_lt_pow2 : forall n : nat, Z.of_nat n < 2 ^ Z.of_nat n.
  Proof.
    induction n as [| k IH].
    - cbn [Z.of_nat]; rewrite Z.pow_0_r; lia.
    - replace (Z.of_nat (S k)) with (1 + Z.of_nat k) by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia.
      pose proof (Z.pow_nonneg 2 (Z.of_nat k) ltac:(lia)); lia.
  Qed.

  Lemma kuttaka_ext_sync : forall k a b,
    ke_a (kuttaka_ext_iter k a b) = fst (kuttaka_iter k a b) /\
    ke_b (kuttaka_ext_iter k a b) = snd (kuttaka_iter k a b).
  Proof.
    induction k as [| k' IH]; intros a b; [split; reflexivity |].
    cbn [kuttaka_ext_iter kuttaka_iter].
    destruct (IH a b) as [Ha Hb].
    destruct (kuttaka_ext_iter k' a b) as [u v M fl], (kuttaka_iter k' a b) as [u' v'];
      cbn [ke_a ke_b fst snd] in *.
    subst u' v'. unfold kuttaka_ext_step, kuttaka_step; cbn [ke_a ke_b].
    destruct (Z.eqb_spec v 0) as [-> | _]; split; reflexivity.
  Qed.

  Theorem kuttaka_terminates : forall a b,
    snd (kuttaka_iter (Z.to_nat (Z.abs b)) a b) = 0.
  Proof.
    intros a b.
    pose proof (kuttaka_halving (Z.to_nat (Z.abs b)) a b) as Hh.
    pose proof (Z_lt_pow2 (Z.to_nat (Z.abs b))) as Hlt.
    rewrite Z2Nat.id in Hlt at 1 by apply Z.abs_nonneg.
    set (r := snd (kuttaka_iter (Z.to_nat (Z.abs b)) a b)) in *.
    assert (Hr0 : Z.abs r = 0).
    { destruct (Z.eq_dec (Z.abs r) 0) as [H0 | Hnz]; [exact H0 | exfalso].
      assert (Hge1 : 1 <= Z.abs r) by lia.
      assert (Hp : 2 ^ Z.of_nat (Z.to_nat (Z.abs b)) <= 2 ^ Z.of_nat (Z.to_nat (Z.abs b)) * Z.abs r)
        by (pose proof (Z.pow_nonneg 2 (Z.of_nat (Z.to_nat (Z.abs b))) ltac:(lia)); nia).
      lia. }
    lia.
  Qed.

  Theorem kuttaka_bezout_gcd : forall a b,
    let st := kuttaka_ext_iter (Z.to_nat (Z.abs b)) a b in
    ke_b st = 0 /\
    Z.abs (ke_a st) = Z.gcd a b /\
    ke_a st = m11 (ke_M st) * a + m12 (ke_M st) * b.
  Proof.
    intros a b st.
    destruct (kuttaka_ext_sync (Z.to_nat (Z.abs b)) a b) as [Ha Hb].
    pose proof (kuttaka_terminates a b) as Hterm.
    pose proof (kuttaka_gcd_inv (Z.to_nat (Z.abs b)) a b) as Hgcd.
    destruct (kuttaka_bezout_mirror_inv (Z.to_nat (Z.abs b)) a b) as [Hlin _].
    fold st in Ha, Hb, Hlin.
    rewrite Hterm in Hb, Hgcd.
    rewrite Z.gcd_0_r in Hgcd.
    rewrite <- Ha in Hgcd.
    repeat split; assumption.
  Qed.

  Definition kuttaka_gcd_z (a b : Z) : Z :=
    Z.abs (ke_a (kuttaka_ext_iter (Z.to_nat (Z.abs b)) a b)).

  Lemma kuttaka_gcd_z_eq : forall a b : Z,
    kuttaka_gcd_z a b = Z.gcd a b.
  Proof.
    intros a b. unfold kuttaka_gcd_z.
    exact (proj1 (proj2 (kuttaka_bezout_gcd a b))).
  Qed.

  Lemma kuttaka_bezout_coprime_z : forall a b : Z,
    kuttaka_gcd_z a b = 1%Z ->
    exists u v : Z, (u * a + v * b = 1)%Z.
  Proof.
    intros a b Hc.
    destruct (kuttaka_bezout_gcd a b) as [_ [_ Hlin]].
    unfold kuttaka_gcd_z in Hc.
    set (st := kuttaka_ext_iter (Z.to_nat (Z.abs b)) a b) in *.
    destruct (Z.le_gt_cases 0%Z (ke_a st)) as [Hpos | Hneg].
    - exists (m11 (ke_M st)), (m12 (ke_M st)). lia.
    - exists (- m11 (ke_M st))%Z, (- m12 (ke_M st))%Z. lia.
  Qed.

(** ========================================================================= *)
(** 2. GENERAL CONSTRUCTIVE MODULAR INVERSION                                 *)
(** ========================================================================= *)

  Definition kuttaka_mod_inv (q a : Z) : Z :=
    let st := kuttaka_ext_iter (Z.to_nat (Z.abs q)) a q in
    let x := m11 (ke_M st) in
    (if Z.ltb (ke_a st) 0 then - x else x) mod q.

  Theorem kuttaka_mod_inv_spec : forall q a,
    0 < q -> Z.gcd a q = 1 ->
    (a * kuttaka_mod_inv q a) mod q = 1 mod q.
  Proof.
    intros q a Hq Hcop.
    destruct (kuttaka_bezout_gcd a q) as [_ [Hgcd Hlin]].
    set (st := kuttaka_ext_iter (Z.to_nat (Z.abs q)) a q) in *.
    rewrite Hcop in Hgcd.
    unfold kuttaka_mod_inv; fold st.
    rewrite Z.mul_mod_idemp_r by lia.
    destruct (Z.ltb_spec (ke_a st) 0) as [Hneg | Hpos].
    - assert (Hka : ke_a st = - 1) by lia.
      replace (a * - m11 (ke_M st)) with (1 + m12 (ke_M st) * q) by lia.
      rewrite Z.mod_add by lia; reflexivity.
    - assert (Hka : ke_a st = 1) by lia.
      replace (a * m11 (ke_M st)) with (1 + (- m12 (ke_M st)) * q) by lia.
      rewrite Z.mod_add by lia; reflexivity.
  Qed.

  Theorem kuttaka_mod_inv_prime_spec : forall p a,
    Z.prime p -> a mod p <> 0 ->
    (a * kuttaka_mod_inv p a) mod p = 1.
  Proof.
    intros p a Hp Ha.
    pose proof (Z.prime_ge_2 p Hp) as Hp2.
    assert (Hcop : Z.gcd a p = 1).
    { apply Z.divide_antisym_nonneg; [apply Z.gcd_nonneg | lia | | apply Z.divide_1_l].
      destruct (Z.eq_dec (Z.gcd a p) p) as [Heq | Hne].
      - exfalso. apply Ha. apply Z.mod_divide; [lia |].
        rewrite <- Heq; apply Z.gcd_divide_l.
      - pose proof (Z.gcd_divide_r a p) as Hd.
        pose proof (Z.gcd_nonneg a p) as Hnn.
        assert (Hle : Z.gcd a p <= p) by (apply Z.divide_pos_le; [lia | exact Hd]).
        destruct (Z.eq_dec (Z.gcd a p) 0) as [H0 | Hnz];
          [rewrite H0 in Hd; destruct Hd as [q Hq]; lia |].
        destruct (Z.eq_dec (Z.gcd a p) 1) as [-> | Hn1]; [apply Z.divide_refl | exfalso].
        destruct Hp as [_ Hrel].
        exact (Hrel (Z.gcd a p) ltac:(lia) Hd). }
    rewrite kuttaka_mod_inv_spec by (lia || exact Hcop).
    apply Z.mod_small; lia.
  Qed.

(** ========================================================================= *)
(** 3. SL_2(Z) MATRIX ALGEBRA, INVERSE & CONVERGENT CHAINS                    *)
(** ========================================================================= *)

  Definition mat2_apply_z (M : mat2) (st : Z * Z) : Z * Z :=
    (m11 M * fst st + m12 M * snd st, m21 M * fst st + m22 M * snd st).

  Definition kuttaka_mat_inv (q : Z) : mat2 :=
    mk_mat2 q 1 1 0.

  Lemma mat2_eq : forall a1 a2 a3 a4 b1 b2 b3 b4 : Z,
    a1 = b1 -> a2 = b2 -> a3 = b3 -> a4 = b4 ->
    mk_mat2 a1 a2 a3 a4 = mk_mat2 b1 b2 b3 b4.
  Proof. intros; subst; reflexivity. Qed.

  Lemma mat2_mul_assoc : forall A B C : mat2,
    mat2_mul A (mat2_mul B C) = mat2_mul (mat2_mul A B) C.
  Proof. intros [? ? ? ?] [? ? ? ?] [? ? ? ?]; unfold mat2_mul; simpl; apply mat2_eq; ring. Qed.

  Lemma mat2_mul_id_r : forall A : mat2, mat2_mul A mat2_id = A.
  Proof. intros [? ? ? ?]; unfold mat2_mul, mat2_id; simpl; apply mat2_eq; ring. Qed.

  Lemma mat2_apply_z_id : forall st, mat2_apply_z mat2_id st = st.
  Proof. intros [a b]; unfold mat2_apply_z, mat2_id; simpl; destruct a, b; reflexivity. Qed.

  Lemma mat2_apply_z_mul : forall A B st,
    mat2_apply_z (mat2_mul A B) st = mat2_apply_z A (mat2_apply_z B st).
  Proof.
    intros [? ? ? ?] [? ? ? ?] [? ?]; unfold mat2_apply_z, mat2_mul;
      apply injective_projections; simpl; ring.
  Qed.

  Lemma kuttaka_mat_mul_inv : forall q,
    mat2_mul (kuttaka_mat_inv q) (kuttaka_mat q) = mat2_id /\
    mat2_mul (kuttaka_mat q) (kuttaka_mat_inv q) = mat2_id.
  Proof.
    intros q; unfold mat2_mul, mat2_id;
      change (m11 (kuttaka_mat_inv q)) with q; change (m12 (kuttaka_mat_inv q)) with 1;
      change (m21 (kuttaka_mat_inv q)) with 1; change (m22 (kuttaka_mat_inv q)) with 0;
      change (m11 (kuttaka_mat q)) with 0; change (m12 (kuttaka_mat q)) with 1;
      change (m21 (kuttaka_mat q)) with 1; change (m22 (kuttaka_mat q)) with (- q);
      split; apply mat2_eq; ring.
  Qed.

  Lemma Z_abs_neg1_pow : forall n : nat,
    Z.abs ((- 1) ^ Z.of_nat n) = 1.
  Proof.
    induction n as [| n' IH]; [reflexivity |].
    replace (Z.of_nat (S n')) with (1 + Z.of_nat n') by lia.
    rewrite Z.pow_add_r, Z.pow_1_r, Z.abs_mul by lia.
    rewrite IH. lia.
  Qed.

  Fixpoint kuttaka_mat_chain (qs : list Z) : mat2 :=
    match qs with
    | [] => mat2_id
    | q :: rest => mat2_mul (kuttaka_mat q) (kuttaka_mat_chain rest)
    end.

  Theorem kuttaka_mat_chain_det : forall qs,
    mat2_det (kuttaka_mat_chain qs) = (- 1) ^ Z.of_nat (length qs).
  Proof.
    induction qs as [| q rest IH]; cbn [kuttaka_mat_chain length].
    - unfold mat2_id, mat2_det; cbn [m11 m12 m21 m22 Z.of_nat Z.pow]. ring.
    - rewrite mat2_det_mul, kuttaka_mat_det, IH.
      replace (Z.of_nat (S (length rest))) with (1 + Z.of_nat (length rest)) by lia.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
  Qed.

  Definition kuttaka_chain (qs : list Z) : mat2 :=
    fold_left (fun M q => mat2_mul M (kuttaka_mat q)) qs mat2_id.

  Lemma kuttaka_chain_det_aux : forall qs M,
    mat2_det (fold_left (fun A q => mat2_mul A (kuttaka_mat q)) qs M) =
      mat2_det M * (- 1) ^ Z.of_nat (length qs).
  Proof.
    induction qs as [| q rest IH]; intros M; cbn [fold_left length];
      [rewrite Z.pow_0_r; ring
      | rewrite IH, mat2_det_mul, kuttaka_mat_det, Nat2Z.inj_succ, Z.pow_succ_r by lia; ring].
  Qed.

  Theorem kuttaka_chain_det : forall qs,
    mat2_det (kuttaka_chain qs) = (- 1) ^ Z.of_nat (length qs).
  Proof.
    intro qs; unfold kuttaka_chain; rewrite kuttaka_chain_det_aux;
      unfold mat2_id, mat2_det; cbn [m11 m12 m21 m22]; ring.
  Qed.

  Theorem kuttaka_chain_det_abs_1 : forall qs,
    Z.abs (mat2_det (kuttaka_chain qs)) = 1.
  Proof. intro qs; rewrite kuttaka_chain_det; apply Z_abs_neg1_pow. Qed.

  Definition conv_num1 (M : mat2) : Z := if m21 M <? 0 then - m11 M else m11 M.
  Definition conv_den1 (M : mat2) : Z := Z.abs (m21 M).
  Definition conv_num2 (M : mat2) : Z := if m22 M <? 0 then - m12 M else m12 M.
  Definition conv_den2 (M : mat2) : Z := Z.abs (m22 M).

  Lemma conv_pair_cross_det : forall M,
    Z.abs (conv_num1 M * conv_den2 M - conv_num2 M * conv_den1 M) = Z.abs (mat2_det M).
  Proof.
    intros [a b c d]; unfold conv_num1, conv_den1, conv_num2, conv_den2, mat2_det;
      cbn [m11 m12 m21 m22].
    destruct (Z.ltb_spec c 0), (Z.ltb_spec d 0);
      rewrite ?(Z.abs_eq c), ?(Z.abs_neq c), ?(Z.abs_eq d), ?(Z.abs_neq d) by lia;
      try replace (- a * - d - - b * - c) with (a * d - b * c) by ring;
      try replace (- a * d - b * - c) with (- (a * d - b * c)) by ring;
      try replace (a * - d - - b * c) with (- (a * d - b * c)) by ring;
      rewrite ?Z.abs_opp; reflexivity.
  Qed.
End KuttakaBezout.

(** ========================================================================= *)
(** 4. CONVERGENT GAP, MOBIUS ACTION & REAL 2x2 EULER-WALLIS STEP MATRICES    *)
(** ========================================================================= *)

Section KuttakaRealStep.
  Local Open Scope R_scope.

  Theorem kuttaka_convergent_gap_exact : forall qs,
    let M := kuttaka_chain qs in let p1 := conv_num1 M in let q1 := conv_den1 M in
    let p2 := conv_num2 M in let q2 := conv_den2 M in
    (0 < q1)%Z -> (0 < q2)%Z ->
    Rabs (IZR p1 / IZR q1 - IZR p2 / IZR q2) = 1 / (IZR q1 * IZR q2).
  Proof.
    intros qs M p1 q1 p2 q2 Hq1 Hq2.
    assert (Hq1R : 0 < IZR q1) by (apply IZR_lt; exact Hq1).
    assert (Hq2R : 0 < IZR q2) by (apply IZR_lt; exact Hq2).
    replace (IZR p1 / IZR q1 - IZR p2 / IZR q2)
      with (IZR (p1 * q2 - p2 * q1) / (IZR q1 * IZR q2))
      by (rewrite minus_IZR, !mult_IZR; field; lra).
    unfold Rdiv; rewrite Rabs_mult, <- abs_IZR;
      replace (Z.abs (p1 * q2 - p2 * q1)) with 1%Z
      by (unfold p1, q1, p2, q2, M; rewrite conv_pair_cross_det, kuttaka_chain_det_abs_1; reflexivity).
    rewrite Rabs_pos_eq by (left; apply Rinv_0_lt_compat; nra); simpl IZR; lra.
  Qed.

  Definition mat2_mobius (M : mat2) (t : R) : R :=
    (IZR (m11 M) * t + IZR (m12 M)) / (IZR (m21 M) * t + IZR (m22 M)).

  Record rmat2 : Type := mk_rmat2 {
    rm11 : R; rm12 : R;
    rm21 : R; rm22 : R
  }.

  Definition rmat2_id : rmat2 := mk_rmat2 1 0 0 1.

  Definition rmat2_mul (A B : rmat2) : rmat2 :=
    mk_rmat2
      (rm11 A * rm11 B + rm12 A * rm21 B)
      (rm11 A * rm12 B + rm12 A * rm22 B)
      (rm21 A * rm11 B + rm22 A * rm21 B)
      (rm21 A * rm12 B + rm22 A * rm22 B).

  Definition rmat2_det (A : rmat2) : R :=
    rm11 A * rm22 A - rm12 A * rm21 A.

  Lemma rmat2_det_mul : forall A B,
    rmat2_det (rmat2_mul A B) = rmat2_det A * rmat2_det B.
  Proof.
    intros [a11 a12 a21 a22] [b11 b12 b21 b22].
    unfold rmat2_det, rmat2_mul; cbn [rm11 rm12 rm21 rm22]. ring.
  Qed.

  Definition kuttaka_mat_to_R (M : mat2) : rmat2 :=
    mk_rmat2 (IZR (m11 M)) (IZR (m12 M)) (IZR (m21 M)) (IZR (m22 M)).

  (** Generalized Kuttaka / Euler-Wallis step matrix [mk_rmat2 0 a 1 b]. *)
  Definition ew_step_mat (a b : R) : rmat2 :=
    mk_rmat2 0 a 1 b.

  Lemma ew_step_mat_det : forall a b,
    rmat2_det (ew_step_mat a b) = - a.
  Proof.
    intros a b. unfold rmat2_det, ew_step_mat; cbn [rm11 rm12 rm21 rm22]. ring.
  Qed.

  Theorem ew_step_mat_is_kuttaka : forall q : Z,
    ew_step_mat 1 (- IZR q) = kuttaka_mat_to_R (kuttaka_mat q).
  Proof.
    intros q. unfold ew_step_mat, kuttaka_mat_to_R, kuttaka_mat; cbn [m11 m12 m21 m22].
    rewrite opp_IZR. reflexivity.
  Qed.
End KuttakaRealStep.
