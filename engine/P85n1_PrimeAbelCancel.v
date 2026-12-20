(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85n1_PrimeAbelCancel.v — Prime Progression Abel Summation, Non-Negative
 *   Landau Tail, Exact Main/Twist Cancellation, and Two-Rail Differential Pair
 *
 *  Decomposed core of [P85n_PrimeRemainderAbel] (zero P87+ imports, zero
 *  [vm_compute], zero [Admitted], zero custom [Axiom]).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N12_QuadraticLine N15_VonMangoldtLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. STEP 1: PRIME PROGRESSION COEFFICIENTS, CESARO DIFFERENCE & ABEL SUM   *)
(** ========================================================================= *)

Definition prime_prog_coeff (d : Z) (q n : nat) : R :=
  if Nat.eqb (n mod q) 1%nat
  then von_mangoldt n * (1 - IZR (qleg d (Z.of_nat n)))
  else 0.

Definition prime_prog_cum (d : Z) (q X : nat) : R :=
  Rsum_l (map (prime_prog_coeff d q) (seq 1 X)).

Definition prime_prog_term (d : Z) (q X n : nat) : R :=
  if Nat.eqb (n mod q) 1%nat
  then von_mangoldt n * (1 - IZR (qleg d (Z.of_nat n))) * (/ INR n - / INR X)
  else 0.

Definition prime_prog_sum (d : Z) (q X : nat) : R :=
  Rsum_l (map (prime_prog_term d q X) (seq 1 X)).

Definition prime_remainder (d : Z) (q X : nat) (phi_q c_q : R) : R :=
  prime_prog_sum d q X - ln (INR X) / phi_q - c_q.

Lemma prime_prog_coeff_nonneg : forall d q n,
  0 <= prime_prog_coeff d q n.
Proof.
  intros d q n. unfold prime_prog_coeff.
  destruct (Nat.eqb (n mod q) 1%nat); [| lra].
  assert (Hvm : 0 <= von_mangoldt n) by apply von_mangoldt_nonneg.
  assert (Hq : 0 <= 1 - IZR (qleg d (Z.of_nat n))).
  { destruct (qleg_range d (Z.of_nat n)) as [H | [H | H]]; rewrite H; simpl; lra. }
  apply Rmult_le_pos; assumption.
Qed.

Lemma prime_prog_coeff_le_2_vm : forall d q n,
  prime_prog_coeff d q n <= 2 * von_mangoldt n.
Proof.
  intros d q n. unfold prime_prog_coeff.
  pose proof (von_mangoldt_nonneg n) as Hvm.
  destruct (Nat.eqb (n mod q) 1%nat); [| lra].
  destruct (qleg_range d (Z.of_nat n)) as [H | [H | H]]; rewrite H; simpl; lra.
Qed.

Lemma prime_prog_term_eq : forall d q X n,
  prime_prog_term d q X n = prime_prog_coeff d q n * (/ INR n - / INR X).
Proof.
  intros d q X n. unfold prime_prog_term, prime_prog_coeff.
  destruct (Nat.eqb (n mod q) 1%nat); ring.
Qed.

Lemma prime_prog_term_nonneg : forall d q X n,
  (1 <= n)%nat -> (n <= X)%nat ->
  0 <= prime_prog_term d q X n.
Proof.
  intros d q X n Hn Hle. rewrite prime_prog_term_eq.
  apply Rmult_le_pos; [apply prime_prog_coeff_nonneg |].
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (HleR : INR n <= INR X) by (apply le_INR; exact Hle).
  pose proof (Rinv_le_contravar (INR n) (INR X) HnR HleR). lra.
Qed.

Theorem prime_prog_sum_nonneg : forall d q X,
  0 <= prime_prog_sum d q X.
Proof.
  intros d q X. unfold prime_prog_sum.
  assert (Hall : forall l, (forall n, In n l -> (1 <= n <= X)%nat) ->
                           0 <= Rsum_l (map (prime_prog_term d q X) l)).
  { intros l. induction l as [| a rest IH]; intros Hin; simpl; [lra |].
    assert (Ha : (1 <= a <= X)%nat) by (apply Hin; left; reflexivity).
    pose proof (prime_prog_term_nonneg d q X a (proj1 Ha) (proj2 Ha)).
    assert (Hr : 0 <= Rsum_l (map (prime_prog_term d q X) rest))
      by (apply IH; intros n Hn; apply Hin; right; exact Hn).
    lra. }
  apply Hall. intros n Hn. apply in_seq in Hn. lia.
Qed.

Lemma Rsum_l_sub_map : forall (f g : nat -> R) (l : list nat),
  Rsum_l (map f l) - Rsum_l (map g l) = Rsum_l (map (fun n => f n - g n) l).
Proof.
  intros f g l. induction l as [| a rest IH]; simpl; [ring | lra].
Qed.

Lemma Rsum_l_scale_map : forall (c : R) (f : nat -> R) (l : list nat),
  Rsum_l (map (fun n => f n * c) l) = c * Rsum_l (map f l).
Proof.
  intros c f l. induction l as [| a rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

(** Exact discrete Cesaro / Abel difference of [prime_prog_sum]:
    advancing [X -> S X] adds [(/ X - / (X+1)) * sum_{n=1}^X a(n)]. *)
Theorem prime_prog_sum_step : forall d q X,
  prime_prog_sum d q (S X) - prime_prog_sum d q X =
  (/ INR X - / INR (S X)) * prime_prog_cum d q X.
Proof.
  intros d q X. unfold prime_prog_sum, prime_prog_cum.
  rewrite seq_S, map_app, Rsum_l_app.
  cbn [map Rsum_l].
  replace (prime_prog_term d q (S X) (1 + X)%nat) with 0.
  - rewrite Rplus_0_r, Rplus_0_r, Rsum_l_sub_map.
    rewrite <- Rsum_l_scale_map.
    f_equal. apply map_ext. intros n.
    rewrite !prime_prog_term_eq. ring.
  - rewrite prime_prog_term_eq.
    replace (1 + X)%nat with (S X) by lia. ring.
Qed.

(** Exact finite complex Abel summation-by-parts:
      sum_{n=1}^{S N} (b n, 0) * w n =
        (B (S N), 0) * w (S N) + sum_{n=1}^N (B n, 0) * (w n - w (S n)). *)
Fixpoint Rsum_from1 (b : nat -> R) (N : nat) : R :=
  match N with
  | 0%nat => 0
  | S k => Rsum_from1 b k + b (S k)
  end.

Theorem abel_summation_by_parts : forall (b : nat -> R) (w : nat -> C) (N : nat),
  c_sum_from1 (fun n => c_mul (b n, 0) (w n)) (S N) =
  c_add (c_mul (Rsum_from1 b (S N), 0) (w (S N)))
        (c_sum_from1 (fun n => c_mul (Rsum_from1 b n, 0) (c_sub (w n) (w (S n)))) N).
Proof.
  intros b w N. induction N as [| k IH].
  - unfold c_sum_from1; cbn [c_sum Rsum_from1].
    destruct (w 1%nat) as [x y].
    unfold c_add, c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring.
  - unfold c_sum_from1 in *.
    change (c_sum (fun k0 => c_mul (b (S k0), 0) (w (S k0))) (S (S k)))
      with (c_add (c_sum (fun k0 => c_mul (b (S k0), 0) (w (S k0))) (S k))
                  (c_mul (b (S (S k)), 0) (w (S (S k))))).
    rewrite IH.
    change (c_sum (fun k0 => c_mul (Rsum_from1 b (S k0), 0) (c_sub (w (S k0)) (w (S (S k0))))) (S k))
      with (c_add (c_sum (fun k0 => c_mul (Rsum_from1 b (S k0), 0) (c_sub (w (S k0)) (w (S (S k0))))) k)
                  (c_mul (Rsum_from1 b (S k), 0) (c_sub (w (S k)) (w (S (S k)))))).
    change (Rsum_from1 b (S (S k))) with (Rsum_from1 b (S k) + b (S (S k))).
    destruct (w (S k)) as [x1 y1], (w (S (S k))) as [x2 y2],
             (c_sum (fun k0 => c_mul (Rsum_from1 b (S k0), 0) (c_sub (w (S k0)) (w (S (S k0))))) k) as [sx sy].
    unfold c_add, c_sub, c_mul; apply injective_projections; cbn [fst snd]; ring.
Qed.

(** ========================================================================= *)
(** 2. STEP 2: NON-NEGATIVE LANDAU TAIL & ZERO-PHASE RAY DOMINANCE            *)
(** ========================================================================= *)

Definition prime_remainder_tail (d : Z) (q : nat) (phi_q c_q C eps : R) (X : nat) : R :=
  C * exp ((eps - 1 / 2) * ln (INR X)) - prime_remainder d q X phi_q c_q.

Lemma prime_remainder_tail_nonneg : forall d q phi_q c_q C eps X,
  prime_remainder d q X phi_q c_q <= C * exp ((eps - 1 / 2) * ln (INR X)) ->
  0 <= prime_remainder_tail d q phi_q c_q C eps X.
Proof.
  intros d q phi_q c_q C eps X H. unfold prime_remainder_tail. lra.
Qed.

Lemma nonneg_dirichlet_term_ray_dom : forall a sg theta n,
  0 <= a ->
  c_abs (c_mul (a, 0) (nat_cpow_neg n (sg, theta))) = a * exp (- sg * ln (INR n)) /\
  fst (c_mul (a, 0) (nat_cpow_neg n (sg, 0))) = a * exp (- sg * ln (INR n)).
Proof.
  intros a sg theta n Ha. split.
  - rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
    unfold c_abs, c_norm2; cbn [fst snd].
    rewrite Rmult_0_r, Rplus_0_r, sqrt_square by exact Ha. reflexivity.
  - unfold c_mul, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
    destruct (ccx_0_1_eval (- sg * ln (INR n)) (- 0 * ln (INR n))) as [Hre Him].
    rewrite Hre, Him. replace (- 0 * ln (INR n)) with 0 by ring.
    rewrite cos_0, sin_0. ring.
Qed.

Corollary prime_remainder_tail_ray_dom : forall d q phi_q c_q C eps sg theta X,
  prime_remainder d q X phi_q c_q <= C * exp ((eps - 1 / 2) * ln (INR X)) ->
  let F := prime_remainder_tail d q phi_q c_q C eps X in
  0 <= F /\
  c_abs (c_mul (F, 0) (nat_cpow_neg X (sg, theta))) =
    fst (c_mul (F, 0) (nat_cpow_neg X (sg, 0))).
Proof.
  intros d q phi_q c_q C eps sg theta X H F.
  assert (HF : 0 <= F) by (apply prime_remainder_tail_nonneg; exact H).
  split; [exact HF |].
  destruct (nonneg_dirichlet_term_ray_dom F sg theta X HF) as [H1 H2].
  rewrite H1, H2; reflexivity.
Qed.

(** ========================================================================= *)
(** 3. STEP 3: DIRICHLET CONVERGENCE ON Re(s) > 1 & LANDAU HALF-PLANE BOUND   *)
(** ========================================================================= *)

Definition prime_prog_dirichlet (d : Z) (q : nat) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (prime_prog_coeff d q n, 0)) s N.

Lemma ln_le_exp_div_p85n : forall eps x,
  0 < eps -> 1 <= x ->
  0 <= ln x /\ ln x <= exp (eps * ln x) / eps.
Proof.
  intros eps x Heps Hx.
  assert (Hln : 0 <= ln x).
  { rewrite <- ln_1.
    destruct Hx as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  split; [exact Hln |].
  assert (Hexp : eps * ln x <= exp (eps * ln x)).
  { destruct (Req_dec (eps * ln x) 0) as [H0 | Hnz].
    - rewrite H0, exp_0; lra.
    - pose proof (exp_ineq1 (eps * ln x) Hnz); lra. }
  apply Rmult_le_reg_r with (r := eps); [exact Heps |].
  unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra.
Qed.

Lemma dirichlet_real_shift_p85n : forall (f : nat -> R) sg t eps N,
  dirichlet_partial (fun n => (f n, 0)) (sg, t) N =
  dirichlet_partial (fun n => (f n * exp (- eps * ln (INR n)), 0)) (sg - eps, t) N.
Proof.
  intros f sg t eps N. induction N as [| k IH]; [reflexivity |].
  unfold dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
  rewrite IH; f_equal.
  unfold nat_cpow_neg, c_exp_cyl, cyl_decode, c_mul; cbn [fst snd].
  destruct (ccx_0_1_eval (- sg * ln (INR (S k))) (- t * ln (INR (S k)))) as [Hr1 Hi1].
  destruct (ccx_0_1_eval (- (sg - eps) * ln (INR (S k))) (- t * ln (INR (S k)))) as [Hr2 Hi2].
  rewrite Hr1, Hi1, Hr2, Hi2.
  replace (- sg * ln (INR (S k)))
    with (- eps * ln (INR (S k)) + - (sg - eps) * ln (INR (S k))) by ring.
  rewrite exp_plus; apply injective_projections; cbn [fst snd]; ring.
Qed.

Theorem prime_prog_dirichlet_converges_re_gt_1 : forall d q s,
  1 < fst s ->
  exists L : C, c_lim (prime_prog_dirichlet d q s) L.
Proof.
  intros d q [sg t] Hsg; cbn [fst] in Hsg.
  set (eps := (sg - 1) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  assert (Hsh : 1 < fst (sg - eps, t)) by (cbn [fst]; unfold eps; lra).
  assert (Hbd : forall n, (1 <= n)%nat ->
    c_abs (prime_prog_coeff d q n * exp (- eps * ln (INR n)), 0) <= 2 / eps).
  { intros n Hn.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    destruct (ln_le_exp_div_p85n eps (INR n) Heps Hn1) as [Hln0 Hln_le].
    pose proof (prime_prog_coeff_nonneg d q n) as Ha0.
    pose proof (prime_prog_coeff_le_2_vm d q n) as Ha2.
    pose proof (von_mangoldt_le_ln n Hn) as Hvm_le.
    unfold c_abs, c_norm2; cbn [fst snd].
    rewrite Rmult_0_l, Rplus_0_r, sqrt_square
      by (apply Rmult_le_pos; [exact Ha0 | left; apply exp_pos]).
    assert (Hprod : prime_prog_coeff d q n * exp (- eps * ln (INR n)) <=
                    (2 * (exp (eps * ln (INR n)) / eps)) * exp (- eps * ln (INR n)))
      by (apply Rmult_le_compat_r; [left; apply exp_pos | lra]).
    eapply Rle_trans; [exact Hprod |].
    unfold Rdiv.
    replace (2 * (exp (eps * ln (INR n)) * / eps) * exp (- eps * ln (INR n)))
      with (2 * / eps * (exp (eps * ln (INR n)) * exp (- eps * ln (INR n)))) by ring.
    rewrite <- exp_plus.
    replace (eps * ln (INR n) + - eps * ln (INR n)) with 0 by ring.
    rewrite exp_0. lra. }
  destruct (dirichlet_converges_re_gt_1
              (fun n => (prime_prog_coeff d q n * exp (- eps * ln (INR n)), 0))
              (2 / eps) (sg - eps, t)
              ltac:(unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact Heps])
              Hbd Hsh) as [L [HL _]].
  exists L; unfold prime_prog_dirichlet.
  destruct HL as [Hre Him]; split; intros e He.
  - destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_real_shift_p85n (prime_prog_coeff d q) sg t eps n); exact (HN n Hn).
  - destruct (Him e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_real_shift_p85n (prime_prog_coeff d q) sg t eps n); exact (HN n Hn).
Qed.

(** Half-plane partial-sum domination for the non-negative Landau tail:
    if real-ray partial sums at [sg0] are bounded by [M], then ALL complex
    partial sums on [sg0 <= sg] have modulus [<= M]. *)
Theorem prime_remainder_tail_dirichlet_partial_dom :
  forall d q phi_q c_q C eps sg0 M sg theta N,
  (forall n, (1 <= n)%nat -> prime_remainder d q n phi_q c_q <= C * exp ((eps - 1 / 2) * ln (INR n))) ->
  (forall K, fst (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C eps n, 0)) (sg0, 0) K) <= M) ->
  sg0 <= sg ->
  c_abs (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C eps n, 0)) (sg, theta) N) <= M.
Proof.
  intros d q phi_q c_q C eps sg0 M sg theta N Hrem Hbd Hsg.
  set (F := prime_remainder_tail d q phi_q c_q C eps).
  assert (Hstep : forall K,
    c_abs (dirichlet_partial (fun n => (F n, 0)) (sg, theta) K) <=
    fst (dirichlet_partial (fun n => (F n, 0)) (sg0, 0) K)).
  { induction K as [| k IH].
    - unfold dirichlet_partial, c_sum_from1; cbn [c_sum].
      unfold c_abs, c_norm2, c_zero; cbn [fst snd].
      replace (0 * 0 + 0 * 0) with 0 by ring. rewrite sqrt_0. lra.
    - unfold dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
      eapply Rle_trans; [apply c_abs_triang |].
      unfold c_add; cbn [fst].
      assert (HFk : 0 <= F (S k)) by (apply prime_remainder_tail_nonneg, Hrem; lia).
      destruct (nonneg_dirichlet_term_ray_dom (F (S k)) sg theta (S k) HFk) as [Habs _].
      destruct (nonneg_dirichlet_term_ray_dom (F (S k)) sg0 0 (S k) HFk) as [_ Hray].
      rewrite Habs, Hray.
      assert (Hln : 0 <= ln (INR (S k))).
      { rewrite <- ln_1.
        assert (Hge1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        destruct Hge1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
      assert (Hexp : exp (- sg * ln (INR (S k))) <= exp (- sg0 * ln (INR (S k)))).
      { assert (Hle : - sg * ln (INR (S k)) <= - sg0 * ln (INR (S k))) by nra.
        destruct Hle as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
      nra. }
  eapply Rle_trans; [apply Hstep | apply Hbd].
Qed.


(** ========================================================================= *)
(** 6. EXACT MAIN / OSCILLATORY-TWIST CANCELLATION SPLIT ON prime_prog_sum    *)
(** ========================================================================= *)

Definition prime_main_coeff (q n : nat) : R :=
  if Nat.eqb (n mod q) 1%nat then von_mangoldt n else 0.

Definition prime_twist_coeff (d : Z) (q n : nat) : R :=
  if Nat.eqb (n mod q) 1%nat then IZR (qleg d (Z.of_nat n)) * von_mangoldt n else 0.

Definition prime_main_cum (q X : nat) : R :=
  Rsum_l (map (prime_main_coeff q) (seq 1 X)).

Definition prime_twist_cum (d : Z) (q X : nat) : R :=
  Rsum_l (map (prime_twist_coeff d q) (seq 1 X)).

Definition prime_main_sum (q X : nat) : R :=
  Rsum_l (map (fun n => prime_main_coeff q n * (/ INR n - / INR X)) (seq 1 X)).

Definition prime_twist_sum (d : Z) (q X : nat) : R :=
  Rsum_l (map (fun n => prime_twist_coeff d q n * (/ INR n - / INR X)) (seq 1 X)).

(** Exact bottom-level cancellation split:
      [prime_prog_sum d q X = prime_main_sum q X - prime_twist_sum d q X]
      [prime_remainder d q X phi_q c_q = (prime_main_sum q X - ln X / phi_q - c_q) - prime_twist_sum d q X]. *)
Theorem prime_prog_sum_cancel_split : forall d q X,
  prime_prog_sum d q X = prime_main_sum q X - prime_twist_sum d q X.
Proof.
  intros d q X. unfold prime_prog_sum, prime_main_sum, prime_twist_sum.
  rewrite Rsum_l_sub_map. f_equal. apply map_ext. intros n.
  rewrite prime_prog_term_eq.
  unfold prime_prog_coeff, prime_main_coeff, prime_twist_coeff.
  destruct (Nat.eqb (n mod q) 1%nat); ring.
Qed.

Theorem prime_remainder_cancel_split : forall d q X phi_q c_q,
  prime_remainder d q X phi_q c_q =
  (prime_main_sum q X - ln (INR X) / phi_q - c_q) - prime_twist_sum d q X.
Proof.
  intros d q X phi_q c_q. unfold prime_remainder.
  rewrite prime_prog_sum_cancel_split. ring.
Qed.

(** Exact discrete Abel step for the oscillatory [qleg]-twisted sum:
    [prime_twist_sum d q (S X) - prime_twist_sum d q X = (/ X - / (S X)) * prime_twist_cum d q X]. *)
Theorem prime_twist_sum_step : forall d q X,
  prime_twist_sum d q (S X) - prime_twist_sum d q X =
  (/ INR X - / INR (S X)) * prime_twist_cum d q X.
Proof.
  intros d q X. unfold prime_twist_sum, prime_twist_cum.
  rewrite seq_S, map_app, Rsum_l_app; cbn [map Rsum_l].
  replace (prime_twist_coeff d q (1 + X)%nat * (/ INR (1 + X)%nat - / INR (S X))) with 0
    by (replace (1 + X)%nat with (S X) by lia; ring).
  rewrite Rplus_0_r, Rplus_0_r, Rsum_l_sub_map, <- Rsum_l_scale_map.
  f_equal. apply map_ext. intros n. ring.
Qed.

(** Exact telescoping representation of [prime_twist_sum d q X] purely in terms
    of the cumulative oscillatory sums [prime_twist_cum d q k] (zero loss,
    cancelling [qleg] signs BEFORE taking absolute values!). *)
Theorem prime_twist_sum_exact_abel : forall d q X,
  (1 <= X)%nat ->
  prime_twist_sum d q X =
  Rsum_l (map (fun k => (/ INR k - / INR (S k)) * prime_twist_cum d q k) (seq 1 (X - 1))).
Proof.
  intros d q X HX. induction X as [| k IH]; [lia |].
  destruct k as [| k'].
  - unfold prime_twist_sum; cbn [seq map Rsum_l Nat.sub].
    ring.
  - assert (Hk : (1 <= S k')%nat) by lia.
    pose proof (IH Hk) as Hih.
    pose proof (prime_twist_sum_step d q (S k')) as Hst.
    replace (S (S k') - 1)%nat with (S k') by lia.
    replace (S k' - 1)%nat with k' in Hih by lia.
    rewrite seq_S, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + k')%nat with (S k') by lia.
    lra.
Qed.

(** Exact discrete Abel step for the main prime-progression sum. *)
Theorem prime_main_sum_step : forall q X,
  prime_main_sum q (S X) - prime_main_sum q X =
  (/ INR X - / INR (S X)) * prime_main_cum q X.
Proof.
  intros q X. unfold prime_main_sum, prime_main_cum.
  rewrite seq_S, map_app, Rsum_l_app; cbn [map Rsum_l].
  replace (prime_main_coeff q (1 + X)%nat * (/ INR (1 + X)%nat - / INR (S X))) with 0
    by (replace (1 + X)%nat with (S X) by lia; ring).
  rewrite Rplus_0_r, Rplus_0_r, Rsum_l_sub_map, <- Rsum_l_scale_map.
  f_equal. apply map_ext. intros n. ring.
Qed.

Theorem prime_main_sum_exact_abel : forall q X,
  (1 <= X)%nat ->
  prime_main_sum q X =
  Rsum_l (map (fun k => (/ INR k - / INR (S k)) * prime_main_cum q k) (seq 1 (X - 1))).
Proof.
  intros q X HX. induction X as [| k IH]; [lia |].
  destruct k as [| k'].
  - unfold prime_main_sum; cbn [seq map Rsum_l Nat.sub]; ring.
  - assert (Hk : (1 <= S k')%nat) by lia.
    pose proof (IH Hk) as Hih.
    pose proof (prime_main_sum_step q (S k')) as Hst.
    replace (S (S k') - 1)%nat with (S k') by lia.
    replace (S k' - 1)%nat with k' in Hih by lia.
    rewrite seq_S, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + k')%nat with (S k') by lia.
    lra.
Qed.

(** ========================================================================= *)
(** 7. TWO-RAIL NON-NEGATIVE DIFFERENTIAL PAIR (S_+ AND S_-)                  *)
(** ========================================================================= *)

Definition prime_rail_plus_term (d : Z) (q X n : nat) : R :=
  if Nat.eqb (n mod q) 1%nat
  then von_mangoldt n * (1 + IZR (qleg d (Z.of_nat n))) * (/ INR n - / INR X)
  else 0.

Definition prime_rail_plus_sum (d : Z) (q X : nat) : R :=
  Rsum_l (map (prime_rail_plus_term d q X) (seq 1 X)).

Lemma prime_rail_plus_term_nonneg : forall d q X n,
  (1 <= n)%nat -> (n <= X)%nat ->
  0 <= prime_rail_plus_term d q X n.
Proof.
  intros d q X n Hn Hle. unfold prime_rail_plus_term.
  destruct (Nat.eqb (n mod q) 1%nat); [| lra].
  assert (Hvm : 0 <= von_mangoldt n) by apply von_mangoldt_nonneg.
  assert (Hq : 0 <= 1 + IZR (qleg d (Z.of_nat n))).
  { destruct (qleg_range d (Z.of_nat n)) as [H | [H | H]]; rewrite H; simpl; lra. }
  assert (Hinv : 0 <= / INR n - / INR X).
  { assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
    assert (HleR : INR n <= INR X) by (apply le_INR; exact Hle).
    pose proof (Rinv_le_contravar (INR n) (INR X) HnR HleR). lra. }
  apply Rmult_le_pos; [apply Rmult_le_pos; [exact Hvm | exact Hq] | exact Hinv].
Qed.

Theorem prime_rail_plus_sum_nonneg : forall d q X,
  0 <= prime_rail_plus_sum d q X.
Proof.
  intros d q X. unfold prime_rail_plus_sum.
  assert (Hall : forall l, (forall n, In n l -> (1 <= n <= X)%nat) ->
                           0 <= Rsum_l (map (prime_rail_plus_term d q X) l)).
  { intros l. induction l as [| a rest IH]; intros Hin; simpl; [lra |].
    assert (Ha : (1 <= a <= X)%nat) by (apply Hin; left; reflexivity).
    pose proof (prime_rail_plus_term_nonneg d q X a (proj1 Ha) (proj2 Ha)).
    assert (Hr : 0 <= Rsum_l (map (prime_rail_plus_term d q X) rest))
      by (apply IH; intros n Hn; apply Hin; right; exact Hn).
    lra. }
  apply Hall. intros n Hn. apply in_seq in Hn. lia.
Qed.

Lemma Rsum_l_add_map : forall (f g : nat -> R) (l : list nat),
  Rsum_l (map f l) + Rsum_l (map g l) = Rsum_l (map (fun n => f n + g n) l).
Proof.
  intros f g l. induction l as [| a rest IH]; simpl; [ring | lra].
Qed.

(** Common-mode extraction: [(S_+ + S_-) / 2 = prime_main_sum q X] (kills [chi_d]). *)
Theorem prime_two_rail_common_mode : forall d q X,
  (prime_rail_plus_sum d q X + prime_prog_sum d q X) / 2 = prime_main_sum q X.
Proof.
  intros d q X. unfold prime_rail_plus_sum, prime_prog_sum, prime_main_sum.
  rewrite Rsum_l_add_map.
  assert (Heq : Rsum_l (map (fun n => prime_rail_plus_term d q X n + prime_prog_term d q X n) (seq 1 X)) =
                2 * Rsum_l (map (fun n => prime_main_coeff q n * (/ INR n - / INR X)) (seq 1 X))).
  { rewrite <- Rsum_l_scale_map. f_equal. apply map_ext. intros n.
    unfold prime_rail_plus_term, prime_prog_term, prime_main_coeff.
    destruct (Nat.eqb (n mod q) 1%nat); ring. }
  rewrite Heq. field.
Qed.

(** Differential-mode extraction: [(S_+ - S_-) / 2 = prime_twist_sum d q X]
    (kills the common-mode [L(s, psi)] and its [ln X / phi_q] pole, leaving only [chi_d]). *)
Theorem prime_two_rail_diff_mode : forall d q X,
  (prime_rail_plus_sum d q X - prime_prog_sum d q X) / 2 = prime_twist_sum d q X.
Proof.
  intros d q X. unfold prime_rail_plus_sum, prime_prog_sum, prime_twist_sum.
  rewrite Rsum_l_sub_map.
  assert (Heq : Rsum_l (map (fun n => prime_rail_plus_term d q X n - prime_prog_term d q X n) (seq 1 X)) =
                2 * Rsum_l (map (fun n => prime_twist_coeff d q n * (/ INR n - / INR X)) (seq 1 X))).
  { rewrite <- Rsum_l_scale_map. f_equal. apply map_ext. intros n.
    unfold prime_rail_plus_term, prime_prog_term, prime_twist_coeff.
    destruct (Nat.eqb (n mod q) 1%nat); ring. }
  rewrite Heq. field.
Qed.

(** Two-rail non-negativity sandwich: since both [S_+ >= 0] and [S_- >= 0],
    [|prime_twist_sum d q X| <= prime_main_sum q X]. *)
Theorem prime_two_rail_twist_sandwich : forall d q X,
  Rabs (prime_twist_sum d q X) <= prime_main_sum q X.
Proof.
  intros d q X.
  pose proof (prime_rail_plus_sum_nonneg d q X) as Hp.
  pose proof (prime_prog_sum_nonneg d q X) as Hm.
  rewrite <- (prime_two_rail_common_mode d q X).
  rewrite <- (prime_two_rail_diff_mode d q X).
  unfold Rabs; destruct (Rcase_abs _); lra.
Qed.
