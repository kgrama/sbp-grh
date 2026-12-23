(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116q_MatrixMultOpenProblemsRectangular.v — Rectangular Matrix
 *   Multiplication Exponent alpha (cyclic rank invariance
 *   R(<n,m,p>) = R(<m,p,n>), lower bound R(<n,m,p>) >= n*m, dual exponent
 *   alpha <= 1, conjectural alpha = 1).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Rpower Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P116n_MatrixMultiplication
                        P116q_MatrixMultOpenProblemsLaderman.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 2. RECTANGULAR MATRIX MULTIPLICATION EXPONENT alpha & CYCLIC INVARIANCE   *)
(** ========================================================================= *)

Definition rect_mat_mul (n m p : nat) (A B : nat -> nat -> R) (i j : nat) : R :=
  sum_fin m (fun k => A i k * B k j).

Definition rect_bilinear_eval (n m p r : nat) (alg : BilinearMM)
    (A B : nat -> nat -> R) (i j : nat) : R :=
  sum_fin r (fun t =>
    bm_W alg t i j *
    sum_fin n (fun a => sum_fin m (fun b => bm_U alg t a b * A a b)) *
    sum_fin m (fun b => sum_fin p (fun c => bm_V alg t b c * B b c))).

Definition rect_bilinear_mm_valid (n m p r : nat) (alg : BilinearMM) : Prop :=
  forall (A B : nat -> nat -> R) (i j : nat),
    (i < n)%nat -> (j < p)%nat ->
    rect_bilinear_eval n m p r alg A B i j = rect_mat_mul n m p A B i j.

Definition rect_mm_rank_le (n m p r : nat) : Prop :=
  exists alg : BilinearMM, rect_bilinear_mm_valid n m p r alg.

Definition rect_naive_alg (m p : nat) : BilinearMM :=
  mk_bilinear_mm
    (fun t a b =>
       let ij := (t / m)%nat in
       let k0 := (t mod m)%nat in
       let i0 := (ij / p)%nat in
       if (Nat.eqb a i0 && Nat.eqb b k0)%bool then 1 else 0)
    (fun t b c =>
       let ij := (t / m)%nat in
       let k0 := (t mod m)%nat in
       let j0 := (ij mod p)%nat in
       if (Nat.eqb b k0 && Nat.eqb c j0)%bool then 1 else 0)
    (fun t i j =>
       let ij := (t / m)%nat in
       let i0 := (ij / p)%nat in
       let j0 := (ij mod p)%nat in
       if (Nat.eqb i i0 && Nat.eqb j j0)%bool then 1 else 0).

Theorem rect_mm_naive_rank_le : forall n m p : nat,
  rect_mm_rank_le n m p (n * m * p)%nat.
Proof.
  intros n m p. exists (rect_naive_alg m p). intros A B i j Hi Hj.
  unfold rect_bilinear_eval, rect_mat_mul.
  replace (n * m * p)%nat with ((n * p) * m)%nat by lia.
  rewrite sum_fin_prod.
  rewrite (sum_fin_ext (n * p)%nat _ (fun ij =>
    sum_fin m (fun k0 =>
      (if (Nat.eqb i (ij / p)%nat && Nat.eqb j (ij mod p)%nat)%bool then 1 else 0) *
      (A (ij / p)%nat k0) * (B k0 (ij mod p)%nat)))).
  - rewrite sum_fin_prod, sum_fin_single with (a := i).
    + rewrite sum_fin_single with (a := j).
      * destruct (div_mod_pair p p i j Hj) as [Hd Hm].
        rewrite Hd, Hm, !Nat.eqb_refl. cbn [andb].
        apply sum_fin_ext. intros k _. ring.
      * exact Hj.
      * intros j' Hj' Hne.
        destruct (div_mod_pair p p i j' Hj') as [Hd Hm].
        rewrite Hd, Hm, Nat.eqb_refl.
        replace (Nat.eqb j j') with false by (symmetry; apply Nat.eqb_neq; lia).
        cbn [andb].
        rewrite (sum_fin_ext m _ (fun _ => 0)) by (intros; ring).
        apply sum_fin_0.
    + exact Hi.
    + intros i' Hi' Hne.
      rewrite (sum_fin_ext p _ (fun _ => 0)).
      * apply sum_fin_0.
      * intros j' Hj'.
        destruct (div_mod_pair p p i' j' Hj') as [Hd Hm].
        rewrite Hd.
        replace (Nat.eqb i i') with false by (symmetry; apply Nat.eqb_neq; lia).
        cbn [andb].
        rewrite (sum_fin_ext m _ (fun _ => 0)) by (intros; ring).
        apply sum_fin_0.
  - intros ij Hij. apply sum_fin_ext. intros k0 Hk0.
    destruct (div_mod_pair m m ij k0 Hk0) as [Hd Hm].
    unfold rect_naive_alg; cbn [bm_U bm_V bm_W]. rewrite Hd, Hm.
    set (i0 := (ij / p)%nat). set (j0 := (ij mod p)%nat).
    assert (Hppos : (p <> 0)%nat) by lia.
    assert (Hi0 : (i0 < n)%nat) by (unfold i0; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hj0 : (j0 < p)%nat) by (unfold j0; apply Nat.mod_upper_bound; exact Hppos).
    assert (HU : sum_fin n (fun a => sum_fin m (fun b =>
                   (if (Nat.eqb a i0 && Nat.eqb b k0)%bool then 1 else 0) * A a b)) = A i0 k0).
    { rewrite (sum_fin_single n i0 _ Hi0).
      - rewrite (sum_fin_single m k0 _ Hk0).
        + rewrite !Nat.eqb_refl. cbn [andb]. ring.
        + intros b' _ Hne. rewrite Nat.eqb_refl.
          replace (Nat.eqb b' k0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring.
      - intros a' _ Hne. rewrite (sum_fin_ext m _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros b' _. replace (Nat.eqb a' i0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring. }
    assert (HV : sum_fin m (fun b => sum_fin p (fun c =>
                   (if (Nat.eqb b k0 && Nat.eqb c j0)%bool then 1 else 0) * B b c)) = B k0 j0).
    { rewrite (sum_fin_single m k0 _ Hk0).
      - rewrite (sum_fin_single p j0 _ Hj0).
        + rewrite !Nat.eqb_refl. cbn [andb]. ring.
        + intros c' _ Hne. rewrite Nat.eqb_refl.
          replace (Nat.eqb c' j0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring.
      - intros b' _ Hne. rewrite (sum_fin_ext p _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros c' _. replace (Nat.eqb b' k0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring. }
    rewrite HU, HV. ring.
Qed.

Lemma rect_tensor_delta : forall n m p r alg a' b' a b c' c,
  rect_bilinear_mm_valid n m p r alg ->
  (a' < n)%nat -> (b' < m)%nat ->
  (a < n)%nat -> (b < m)%nat ->
  (c' < p)%nat -> (c < p)%nat ->
  sum_fin r (fun t => bm_W alg t a' c' * bm_U alg t a b * bm_V alg t b' c) =
  (if (Nat.eqb a' a && Nat.eqb c' c && Nat.eqb b b')%bool then 1 else 0).
Proof.
  intros n m p r alg a' b' a b c' c Hval Ha' Hb' Ha Hb Hc' Hc.
  set (E1 := fun x y : nat => if (Nat.eqb x a && Nat.eqb y b)%bool then 1 else 0).
  set (E2 := fun x y : nat => if (Nat.eqb x b' && Nat.eqb y c)%bool then 1 else 0).
  pose proof (Hval E1 E2 a' c' Ha' Hc') as Hev.
  assert (HU : forall t,
    sum_fin n (fun x => sum_fin m (fun y => bm_U alg t x y * E1 x y)) = bm_U alg t a b).
  { intros t. rewrite (sum_fin_single n a _ Ha).
    - rewrite (sum_fin_single m b _ Hb).
      + unfold E1. rewrite !Nat.eqb_refl. cbn [andb]. ring.
      + intros y _ Hne. unfold E1. rewrite Nat.eqb_refl.
        replace (Nat.eqb y b) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring.
    - intros x _ Hne. rewrite (sum_fin_ext m _ (fun _ => 0)).
      + apply sum_fin_0.
      + intros y _. unfold E1.
        replace (Nat.eqb x a) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring. }
  assert (HV : forall t,
    sum_fin m (fun x => sum_fin p (fun y => bm_V alg t x y * E2 x y)) = bm_V alg t b' c).
  { intros t. rewrite (sum_fin_single m b' _ Hb').
    - rewrite (sum_fin_single p c _ Hc).
      + unfold E2. rewrite !Nat.eqb_refl. cbn [andb]. ring.
      + intros y _ Hne. unfold E2. rewrite Nat.eqb_refl.
        replace (Nat.eqb y c) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring.
    - intros x _ Hne. rewrite (sum_fin_ext p _ (fun _ => 0)).
      + apply sum_fin_0.
      + intros y _. unfold E2.
        replace (Nat.eqb x b') with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring. }
  unfold rect_bilinear_eval in Hev.
  rewrite (sum_fin_ext r _ (fun t => bm_W alg t a' c' * bm_U alg t a b * bm_V alg t b' c))
    in Hev by (intros t _; rewrite HU, HV; reflexivity).
  rewrite Hev. unfold rect_mat_mul, E1, E2.
  rewrite (sum_fin_single m b _ Hb).
  - rewrite Nat.eqb_refl.
    destruct (Nat.eqb b b') eqn:Ebb, (Nat.eqb a' a) eqn:Eaa, (Nat.eqb c' c) eqn:Ecc;
      cbn [andb]; ring.
  - intros k _ Hne.
    replace (Nat.eqb k b) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
    rewrite (andb_false_r (Nat.eqb a' a)). ring.
Qed.

(** Cyclic symmetry of rectangular matrix multiplication rank:
    R(<n, m, p>) = R(<m, p, n>) via cycling tensor factors (U, V, W) -> (V, W, U). *)
Theorem rect_mm_rank_cyclic : forall n m p r : nat,
  rect_mm_rank_le n m p r -> rect_mm_rank_le m p n r.
Proof.
  intros n m p r [alg Hval].
  exists (mk_bilinear_mm
            (fun t b c => bm_V alg t b c)
            (fun t c a => bm_W alg t a c)
            (fun t b a => bm_U alg t a b)).
  intros A B i j Hi Hj.
  unfold rect_bilinear_eval, rect_mat_mul; cbn [bm_U bm_V bm_W].
  rewrite (sum_fin_ext r _ (fun t =>
    sum_fin m (fun x => sum_fin p (fun y =>
      sum_fin p (fun z => sum_fin n (fun w =>
        (bm_W alg t w z * bm_U alg t j i * bm_V alg t x y) * (A x y * B z w))))))).
  - rewrite sum_fin_swap. rewrite (sum_fin_ext m _ (fun x =>
      sum_fin p (fun y => sum_fin p (fun z => sum_fin n (fun w =>
        sum_fin r (fun t =>
          (bm_W alg t w z * bm_U alg t j i * bm_V alg t x y) * (A x y * B z w))))))).
    + rewrite (sum_fin_single m i _ Hi).
      * rewrite (sum_fin_ext p _ (fun y => sum_fin p (fun z => sum_fin n (fun w =>
          sum_fin r (fun t => bm_W alg t w z * bm_U alg t j i * bm_V alg t i y) * (A i y * B z w))))).
        -- apply sum_fin_ext. intros y Hy.
           rewrite (sum_fin_single p y _ Hy).
           ++ rewrite (sum_fin_single n j _ Hj).
              ** rewrite (rect_tensor_delta n m p r alg j i j i y y Hval Hj Hi Hj Hi Hy Hy).
                 rewrite !Nat.eqb_refl. cbn [andb]. ring.
              ** intros w Hw Hne.
                 rewrite (rect_tensor_delta n m p r alg w i j i y y Hval Hw Hi Hj Hi Hy Hy).
                 replace (Nat.eqb w j) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
                 cbn [andb]. ring.
           ++ intros z Hz Hne. rewrite (sum_fin_ext n _ (fun _ => 0)).
              ** apply sum_fin_0.
              ** intros w Hw.
                 rewrite (rect_tensor_delta n m p r alg w i j i z y Hval Hw Hi Hj Hi Hz Hy).
                 replace (Nat.eqb z y) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
                 rewrite Bool.andb_false_r. cbn [andb]. ring.
        -- intros y Hy. apply sum_fin_ext. intros z Hz. apply sum_fin_ext. intros w Hw.
           rewrite <- sum_fin_scale_r. reflexivity.
      * intros x Hx Hne.
        rewrite (sum_fin_ext p _ (fun _ => 0)); [apply sum_fin_0 |].
        intros y Hy. rewrite (sum_fin_ext p _ (fun _ => 0)); [apply sum_fin_0 |].
        intros z Hz. rewrite (sum_fin_ext n _ (fun _ => 0)); [apply sum_fin_0 |].
        intros w Hw.
        rewrite sum_fin_scale_r.
        rewrite (rect_tensor_delta n m p r alg w x j i z y Hval Hw Hx Hj Hi Hz Hy).
        replace (Nat.eqb i x) with false by (symmetry; apply Nat.eqb_neq; lia).
        rewrite Bool.andb_false_r. ring.
    + intros x _. rewrite sum_fin_swap. apply sum_fin_ext. intros y _.
      rewrite sum_fin_swap. apply sum_fin_ext. intros z _.
      rewrite sum_fin_swap. reflexivity.
  - intros t _.
    rewrite <- (sum_fin_scale_l m (bm_U alg t j i)), <- sum_fin_scale_r.
    apply sum_fin_ext. intros x _.
    rewrite <- (sum_fin_scale_l p (bm_U alg t j i)), <- sum_fin_scale_r.
    apply sum_fin_ext. intros y _.
    rewrite <- (sum_fin_scale_l p (bm_U alg t j i * (bm_V alg t x y * A x y))).
    apply sum_fin_ext. intros z _.
    rewrite <- (sum_fin_scale_l n (bm_U alg t j i * (bm_V alg t x y * A x y))).
    apply sum_fin_ext. intros w _. ring.
Qed.

Theorem rect_mm_rank_lower_bound_nm : forall n m p r : nat,
  (1 <= p)%nat -> rect_mm_rank_le n m p r -> (n * m <= r)%nat.
Proof.
  intros n m p r Hp [alg Hval].
  destruct (Nat.le_gt_cases (n * m) r) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  assert (Hm_pos : (1 <= m)%nat) by (destruct m; [lia | lia]).
  destruct (lin_dep_gt_dim r (n * m)%nat (fun t col => bm_U alg t (col / m)%nat (col mod m)%nat) Hgt)
    as [c [[col0 [Hcol0 Hc0]] Horth]].
  set (A := fun a b => c (a * m + b)%nat).
  set (i0 := (col0 / m)%nat).
  set (k0 := (col0 mod m)%nat).
  set (B := fun k j : nat => if (Nat.eqb k k0 && Nat.eqb j 0)%bool then 1 else 0).
  assert (Hi0 : (i0 < n)%nat) by (unfold i0; apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hk0 : (k0 < m)%nat) by (unfold k0; apply Nat.mod_upper_bound; lia).
  assert (Hev0 : rect_bilinear_eval n m p r alg A B i0 0%nat = 0).
  { unfold rect_bilinear_eval.
    rewrite (sum_fin_ext r _ (fun _ => 0)); [apply sum_fin_0 |].
    intros t Ht. specialize (Horth t Ht).
    rewrite sum_fin_prod in Horth.
    assert (HA : sum_fin n (fun a => sum_fin m (fun b => bm_U alg t a b * A a b)) = 0).
    { rewrite <- Horth. apply sum_fin_ext. intros a Ha. apply sum_fin_ext. intros b Hb.
      destruct (div_mod_pair m m a b Hb) as [Hda Hmb]. rewrite Hda, Hmb. unfold A. ring. }
    rewrite HA. ring. }
  pose proof (Hval A B i0 0%nat Hi0 ltac:(lia)) as Heq.
  rewrite Hev0 in Heq.
  unfold rect_mat_mul, B in Heq.
  rewrite (sum_fin_single m k0 _ Hk0) in Heq;
    [| intros k _ Hne; replace (Nat.eqb k k0) with false by (symmetry; apply Nat.eqb_neq; exact Hne); cbn [andb]; ring].
  rewrite !Nat.eqb_refl in Heq. cbn [andb] in Heq.
  unfold A, i0, k0 in Heq.
  rewrite (Nat.mul_comm (col0 / m)%nat m), <- Nat.Div0.div_mod in Heq by lia.
  lra.
Qed.

(** Dual matrix multiplication exponent alpha:
    M(n, floor(n^alpha), n) can be computed in O(n^{2 + eps}) operations. *)
Definition dual_mm_exponent_ge (alpha : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall n m : nat, (1 <= n)%nat -> (1 <= m)%nat ->
        INR m <= Rpower (INR n) alpha ->
        exists r : nat, rect_mm_rank_le n m n r /\ INR r <= C * Rpower (INR n) (2 + eps).

Definition dual_mm_exponent_eq_1_conjecture : Prop :=
  dual_mm_exponent_ge 1.

Theorem alpha_upper_bound_1 : forall alpha : R,
  dual_mm_exponent_ge alpha -> alpha <= 1.
Proof.
  intros alpha Hdual.
  destruct (Rle_lt_dec alpha 1) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  set (eps := (alpha - 1) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (Hdual eps Heps) as [C [HC Hbd]].
  set (X := Rmax 2 (exp (ln (2 * C + 2) / eps))).
  destruct (archimed X) as [HX _].
  assert (HX2 : 2 <= X) by (unfold X; apply Rmax_l).
  set (n := (Z.to_nat (up X) + 1)%nat).
  assert (Hn1 : (1 <= n)%nat) by lia.
  assert (Hn_gt : X < INR n).
  { unfold n. rewrite plus_INR, INR_IZR_INZ, Z2Nat.id by (assert (0 < IZR (up X)) by lra; apply le_IZR; cbn [IZR]; lra).
    cbn [INR]. lra. }
  assert (Hn2 : 2 < INR n) by lra.
  set (Y := Rpower (INR n) alpha).
  assert (HY2 : 2 < Y).
  { unfold Y. apply Rlt_trans with (INR n); [exact Hn2 |].
    unfold Rpower.
    assert (Hln : 0 < ln (INR n)) by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite <- (exp_ln (INR n) ltac:(lra)) at 1.
    apply exp_increasing. nra. }
  destruct (archimed Y) as [HY_lt HY_le].
  set (zm := (up Y - 1)%Z).
  assert (Hzm_pos : (1 <= zm)%Z).
  { apply le_IZR. unfold zm. rewrite minus_IZR. cbn [IZR]. lra. }
  set (m := Z.to_nat zm).
  assert (Hm1 : (1 <= m)%nat).
  { unfold m. apply Z2Nat.inj_le with (n := 1%Z) (m := zm); lia. }
  assert (Hm_val : INR m = IZR (up Y) - 1).
  { unfold m. rewrite INR_IZR_INZ, Z2Nat.id by lia. unfold zm. rewrite minus_IZR. reflexivity. }
  assert (Hm_le_Y : INR m <= Y) by lra.
  assert (Hm_gt_halfY : Y / 2 < INR m) by lra.
  destruct (Hbd n m Hn1 Hm1 Hm_le_Y) as [r [Hrk Hle]].
  pose proof (rect_mm_rank_lower_bound_nm n m n r Hn1 Hrk) as Hnm.
  assert (Hr_ge : INR n * INR m <= INR r) by (rewrite <- mult_INR; apply le_INR; exact Hnm).
  assert (Hpow_split : INR n * Y = Rpower (INR n) (2 + eps) * Rpower (INR n) eps).
  { unfold Y, Rpower. rewrite <- exp_plus, <- (exp_ln (INR n) ltac:(lra)) at 1.
    rewrite <- exp_plus. f_equal. unfold eps. field. }
  assert (Heps_big : 2 * C + 2 <= Rpower (INR n) eps).
  { assert (Hln_pow : exp (ln (2 * C + 2) / eps) <= INR n)
      by (unfold X in Hn_gt; pose proof (Rmax_r 2 (exp (ln (2 * C + 2) / eps))); lra).
    assert (Hln_ge : ln (2 * C + 2) / eps <= ln (INR n)).
    { rewrite <- (ln_exp (ln (2 * C + 2) / eps)).
      destruct Hln_pow as [Hlt | ->]; [left; apply ln_increasing; [apply exp_pos | exact Hlt] | right; reflexivity]. }
    assert (Hm_le : ln (2 * C + 2) <= eps * ln (INR n)).
    { replace (ln (2 * C + 2)) with (eps * (ln (2 * C + 2) / eps)) by (field; lra).
      nra. }
    rewrite <- (exp_ln (2 * C + 2) ltac:(lra)).
    unfold Rpower.
    destruct Hm_le as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hpow2 : 0 < Rpower (INR n) (2 + eps)) by (unfold Rpower; apply exp_pos).
  assert (Hlt_contr : C * Rpower (INR n) (2 + eps) < INR n * INR m).
  { apply Rlt_trans with (INR n * (Y / 2)); [| nra].
    replace (INR n * (Y / 2)) with ((INR n * Y) / 2) by field.
    rewrite Hpow_split. nra. }
  lra.
Qed.

Definition dual_exponent_polyhedron (alpha : R) : list HalfSpace :=
  bounded_val_polyhedron 0 1 alpha.

Theorem dual_exponent_polyhedron_feasible_iff : forall alpha : R,
  (exists u : R, in_polyhedron (dual_exponent_polyhedron alpha) [u]) <->
  (0 <= alpha /\ alpha <= 1).
Proof. intros alpha. apply bounded_val_polyhedron_feasible_iff. Qed.
