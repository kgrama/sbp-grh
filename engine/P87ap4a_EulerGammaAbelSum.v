(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap4a_EulerGammaAbelSum.v — Constructive Euler-Mascheroni
    Constant [euler_gamma], Progression Coefficient Simplification at [d = 1],
    Centered 2nd-Order Abel Summation, and Sub-Power Growth of [B_tilde].

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108* imports. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N12_QuadraticLine N15_VonMangoldtLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup P87ap2a_HolomorphicBoxCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONSTRUCTIVE EULER-MASCHERONI CONSTANT & HARMONIC ESTIMATES            *)
(** ========================================================================= *)

Definition harmonic (N : nat) : R :=
  Rsum_nat (fun k => / INR (S k)) N.

Definition euler_seq (N : nat) : R :=
  match N with
  | O => 1
  | S _ => harmonic N - ln (INR N)
  end.

Lemma ln_le_sub1_p4a : forall y, 0 < y -> ln y <= y - 1.
Proof.
  intros y Hy. pose proof (exp_ineq1_le (y - 1)) as H.
  replace (1 + (y - 1)) with y in H by ring.
  rewrite <- (ln_exp (y - 1)). apply ln_le_compat; assumption.
Qed.

Lemma ln_succ_diff_le : forall n, (1 <= n)%nat -> ln (INR (S n)) - ln (INR n) <= / INR n.
Proof.
  intros n Hn. assert (H0 : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hi : 0 < / INR n) by (apply Rinv_0_lt_compat; exact H0).
  replace (INR (S n)) with (INR n * (1 + / INR n)) by (rewrite S_INR; field; lra).
  rewrite ln_mult by lra.
  pose proof (ln_le_sub1_p4a (1 + / INR n) ltac:(lra)). lra.
Qed.

Lemma ln_succ_diff_ge : forall n, (1 <= n)%nat -> / INR (S n) <= ln (INR (S n)) - ln (INR n).
Proof.
  intros n Hn. assert (H0 : 0 < INR n) by (apply lt_0_INR; lia).
  assert (H1 : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (Hi : 0 < / INR (S n)) by (apply Rinv_0_lt_compat; exact H1).
  assert (Hprod : INR (S n) * (1 - / INR (S n)) = INR n) by (rewrite S_INR in *; field; lra).
  assert (Hy : 0 < 1 - / INR (S n)).
  { apply (Rmult_lt_reg_l (INR (S n))); [exact H1 | rewrite Rmult_0_r, Hprod; exact H0]. }
  assert (E : ln (INR n) = ln (INR (S n)) + ln (1 - / INR (S n)))
    by (rewrite <- ln_mult by lra; rewrite Hprod; reflexivity).
  pose proof (ln_le_sub1_p4a _ Hy). lra.
Qed.

Lemma harmonic_S : forall N, harmonic (S N) = harmonic N + / INR (S N).
Proof. reflexivity. Qed.

Lemma euler_seq_S : forall k, euler_seq (S k) = harmonic (S k) - ln (INR (S k)).
Proof. reflexivity. Qed.

Lemma harmonic_ge_ln : forall N, ln (INR (S N)) <= harmonic N.
Proof.
  induction N as [| N IH].
  - unfold harmonic; cbn [Rsum_nat]. replace (INR 1) with 1 by reflexivity. rewrite ln_1; lra.
  - rewrite harmonic_S. pose proof (ln_succ_diff_le (S N) ltac:(lia)). lra.
Qed.

Lemma ln_INR_succ_le : forall n, (1 <= n)%nat -> ln (INR n) <= ln (INR (S n)).
Proof.
  intros n Hn; apply ln_le_compat; [apply lt_0_INR; lia | apply le_INR; lia].
Qed.

Lemma euler_seq_decreasing : Un_decreasing euler_seq.
Proof.
  intro n. destruct n as [| k].
  - rewrite euler_seq_S, harmonic_S. unfold harmonic; cbn [Rsum_nat euler_seq].
    replace (INR 1) with 1 by reflexivity. rewrite ln_1, Rinv_1; lra.
  - rewrite !euler_seq_S, (harmonic_S (S k)).
    pose proof (ln_succ_diff_ge (S k) ltac:(lia)); lra.
Qed.

Lemma euler_seq_nonneg : forall n, 0 <= euler_seq n.
Proof.
  intros [| k]; [cbn [euler_seq]; lra |].
  rewrite euler_seq_S. pose proof (harmonic_ge_ln (S k)).
  pose proof (ln_INR_succ_le (S k) ltac:(lia)). lra.
Qed.

Lemma euler_gamma_cauchy : Cauchy_crit euler_seq.
Proof.
  assert (Hlb : has_lb euler_seq).
  { exists 0. intros x [i ->]. unfold opp_seq. pose proof (euler_seq_nonneg i); lra. }
  destruct (decreasing_cv euler_seq euler_seq_decreasing Hlb) as [l Hl].
  apply CV_Cauchy; exists l; exact Hl.
Qed.

Definition euler_gamma : R :=
  proj1_sig (R_complete euler_seq euler_gamma_cauchy).

Theorem euler_gamma_bounds : forall X : nat,
  (1 <= X)%nat ->
  0 <= harmonic X - ln (INR X) - euler_gamma <= / INR X.
Proof.
  intros X HX. unfold euler_gamma.
  destruct (R_complete euler_seq euler_gamma_cauchy) as [g Hg]; cbn [proj1_sig].
  destruct X as [| k]; [lia |].
  pose proof (decreasing_ineq euler_seq g euler_seq_decreasing Hg (S k)) as Hlow.
  rewrite euler_seq_S in Hlow.
  assert (Hup : harmonic (S k) - ln (INR (S (S k))) <= g).
  { assert (Hmono : forall n, (S k <= n)%nat ->
      harmonic (S k) - ln (INR (S (S k))) <= harmonic n - ln (INR (S n))).
    { intros n Hn; induction Hn as [| n Hn IH]; [lra |].
      rewrite (harmonic_S n). pose proof (ln_succ_diff_le (S n) ltac:(lia)). lra. }
    destruct (Rle_or_lt (harmonic (S k) - ln (INR (S (S k)))) g) as [H | H]; [exact H | exfalso].
    destruct (Hg (harmonic (S k) - ln (INR (S (S k))) - g) ltac:(lra)) as [N HN].
    pose proof (Nat.le_max_l N (S k)) as Hm1; pose proof (Nat.le_max_r N (S k)) as Hm2.
    remember (Nat.max N (S k)) as n eqn:Heqn; clear Heqn.
    pose proof (HN n Hm1) as Hd; unfold R_dist in Hd.
    pose proof (Hmono n Hm2) as Hm.
    assert (Hen : harmonic n - ln (INR (S n)) <= euler_seq n).
    { destruct n as [| j]; [lia |]. rewrite euler_seq_S.
      pose proof (ln_INR_succ_le (S j) ltac:(lia)). lra. }
    apply Rabs_def2 in Hd. lra. }
  pose proof (ln_succ_diff_le (S k) ltac:(lia)). lra.
Qed.

(** ========================================================================= *)
(** 2. PROGRESSION COEFFICIENTS AT [d = 1] & CENTERED 2ND-ORDER ABEL SUM      *)
(** ========================================================================= *)

Lemma qleg_one_zero : forall n : Z, qleg 1%Z n = 0%Z.
Proof. intro n; unfold qleg; cbv zeta; rewrite Z.mod_1_r; reflexivity. Qed.

Lemma prime_prog_coeff_d1 : forall q n : nat,
  prime_prog_coeff 1%Z q n =
  if Nat.eqb (n mod q) 1%nat then von_mangoldt n else 0.
Proof.
  intros q n; unfold prime_prog_coeff; rewrite qleg_one_zero.
  destruct (Nat.eqb (n mod q) 1); [ring | reflexivity].
Qed.

Definition C_const (phi_q c_q : R) : R :=
  c_q - (euler_gamma - 1) / phi_q.

Definition d_tilde (q_n : nat) (phi_q c_q : R) (n : nat) : R :=
  prime_prog_coeff 1%Z q_n n - / phi_q -
  (if Nat.eqb n 1%nat then C_const phi_q c_q else 0).

Definition A_tilde (q_n : nat) (phi_q c_q : R) (N : nat) : R :=
  Rsum_from1 (fun n => d_tilde q_n phi_q c_q n / INR n) N.

Definition B_tilde (q_n : nat) (phi_q c_q : R) (X : nat) : R :=
  match X with
  | O => 0
  | S _ => INR X * Rsum_from1 (fun n => d_tilde q_n phi_q c_q n * (/ INR n - / INR X)) X
  end.

Lemma B_tilde_0 : forall q_n phi_q c_q, B_tilde q_n phi_q c_q O = 0.
Proof. reflexivity. Qed.

Lemma B_tilde_1 : forall q_n phi_q c_q, B_tilde q_n phi_q c_q 1%nat = 0.
Proof. intros; unfold B_tilde; cbn [Rsum_from1]; ring. Qed.

Lemma Rsum_from1_shift_weight : forall (d : nat -> R) c N,
  Rsum_from1 (fun n => d n * (/ INR n - c)) N =
  Rsum_from1 (fun n => d n / INR n) N - c * Rsum_from1 d N.
Proof.
  intros d c N; induction N as [| N IH]; cbn [Rsum_from1]; [ring | rewrite IH; unfold Rdiv; ring].
Qed.

Lemma B_tilde_alt : forall q_n phi_q c_q X, (1 <= X)%nat ->
  B_tilde q_n phi_q c_q X =
  INR X * A_tilde q_n phi_q c_q X - Rsum_from1 (d_tilde q_n phi_q c_q) X.
Proof.
  intros q_n phi_q c_q X HX; destruct X as [| k]; [lia |].
  unfold B_tilde, A_tilde. rewrite Rsum_from1_shift_weight. field. apply not_0_INR; lia.
Qed.

Lemma B_tilde_step : forall q_n phi_q c_q X,
  (1 <= X)%nat ->
  B_tilde q_n phi_q c_q (S X) - B_tilde q_n phi_q c_q X = A_tilde q_n phi_q c_q X.
Proof.
  intros q_n phi_q c_q X HX.
  rewrite (B_tilde_alt _ _ _ (S X)) by lia. rewrite (B_tilde_alt _ _ _ X HX).
  unfold A_tilde; cbn [Rsum_from1]. rewrite (S_INR X). field. pose proof (pos_INR X); lra.
Qed.

Lemma A_tilde_step : forall q_n phi_q c_q N,
  (1 <= N)%nat ->
  A_tilde q_n phi_q c_q N - A_tilde q_n phi_q c_q (N - 1)%nat =
  d_tilde q_n phi_q c_q N / INR N.
Proof.
  intros q_n phi_q c_q N HN; destruct N as [| k]; [lia |].
  replace (S k - 1)%nat with k by lia. unfold A_tilde; cbn [Rsum_from1]; ring.
Qed.

Definition w_weight (s : C) (n : nat) : C :=
  c_scale (INR n) (nat_cpow_neg n s).

Definition dw_weight (s : C) (n : nat) : C :=
  c_sub (w_weight s n) (w_weight s (S n)).

Definition d2w_weight (s : C) (n : nat) : C :=
  c_sub (dw_weight s n) (dw_weight s (S n)).

Lemma c_sum_from1_S_p4a : forall (f : nat -> C) N,
  c_sum_from1 f (S N) = c_add (c_sum_from1 f N) (f (S N)).
Proof. reflexivity. Qed.

Theorem second_order_abel_sum : forall q_n phi_q c_q s N,
  (2 <= N)%nat ->
  c_sum_from1 (fun n => c_scale (d_tilde q_n phi_q c_q n) (nat_cpow_neg n s)) N =
  c_add (c_scale (A_tilde q_n phi_q c_q N) (w_weight s N))
        (c_add (c_scale (B_tilde q_n phi_q c_q N) (dw_weight s (N - 1)%nat))
               (c_sum_from1 (fun n => c_scale (B_tilde q_n phi_q c_q (S n))
                                              (d2w_weight s n)) (N - 2)%nat)).
Proof.
  intros q_n phi_q c_q s N HN.
  destruct N as [| [| k]]; [lia | lia |]. clear HN.
  replace (S (S k) - 1)%nat with (S k) by lia. replace (S (S k) - 2)%nat with k by lia.
  induction k as [| k IH].
  - assert (HB2 : B_tilde q_n phi_q c_q 2 = A_tilde q_n phi_q c_q 1).
    { pose proof (B_tilde_step q_n phi_q c_q 1 ltac:(lia)) as H. rewrite B_tilde_1 in H. lra. }
    rewrite HB2. unfold A_tilde, c_sum_from1, dw_weight, w_weight; cbn [c_sum Rsum_from1].
    unfold c_add, c_sub, c_scale, c_zero; cbn [fst snd]; f_equal; field;
      split; apply not_0_INR; lia.
  - rewrite c_sum_from1_S_p4a, IH. rewrite (c_sum_from1_S_p4a _ k).
    pose proof (B_tilde_step q_n phi_q c_q (S (S k)) ltac:(lia)) as HB.
    assert (HA : A_tilde q_n phi_q c_q (S (S (S k))) =
                 A_tilde q_n phi_q c_q (S (S k)) +
                 d_tilde q_n phi_q c_q (S (S (S k))) / INR (S (S (S k)))) by reflexivity.
    assert (HB' : B_tilde q_n phi_q c_q (S (S (S k))) =
                  B_tilde q_n phi_q c_q (S (S k)) + A_tilde q_n phi_q c_q (S (S k))) by lra.
    rewrite HB', HA.
    unfold d2w_weight, dw_weight, w_weight.
    unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; field; apply not_0_INR; lia.
Qed.

Lemma Rsum_from1_split3 : forall (p e k : nat -> R) c N,
  Rsum_from1 (fun n => (p n - c - e n) * k n) N =
  Rsum_from1 (fun n => p n * k n) N - c * Rsum_from1 k N - Rsum_from1 (fun n => e n * k n) N.
Proof. intros p e k c N; induction N as [| N IH]; cbn [Rsum_from1]; [ring | rewrite IH; ring]. Qed.

Lemma Rsum_from1_inv_shift : forall c N,
  Rsum_from1 (fun n => / INR n - c) N = harmonic N - c * INR N.
Proof.
  intros c N; induction N as [| N IH];
    [unfold harmonic; cbn [Rsum_from1 Rsum_nat INR]; ring |].
  cbn [Rsum_from1]. rewrite IH, harmonic_S, (S_INR N). ring.
Qed.

Lemma Rsum_from1_delta1 : forall (C0 : R) (k : nat -> R) N, (1 <= N)%nat ->
  Rsum_from1 (fun n => (if Nat.eqb n 1 then C0 else 0) * k n) N = C0 * k 1%nat.
Proof.
  intros C0 k N HN; induction HN as [| N HN IH]; cbn [Rsum_from1];
    [rewrite Nat.eqb_refl; ring |].
  rewrite IH. replace (Nat.eqb (S N) 1) with false by (symmetry; apply Nat.eqb_neq; lia). ring.
Qed.

Lemma Rsum_from1_ext_all : forall (f g : nat -> R) N,
  (forall n, f n = g n) -> Rsum_from1 f N = Rsum_from1 g N.
Proof.
  intros f g N H; induction N as [| N IH]; cbn [Rsum_from1]; [reflexivity | rewrite IH, H; reflexivity].
Qed.

Lemma Rsum_l_seq1_eq_Rsum_from1 : forall (f : nat -> R) N,
  Rsum_l (map f (seq 1 N)) = Rsum_from1 f N.
Proof.
  intros f N; induction N as [| N IH]; [reflexivity |].
  rewrite seq_S, map_app; cbn [Rsum_from1 map]. rewrite <- IH.
  change (1 + N)%nat with (S N).
  generalize (map f (seq 1 N)); intro l; induction l as [| x l IHl]; cbn [app Rsum_l];
    [ring | rewrite IHl; ring].
Qed.

Lemma Rabs_triang3_p4a : forall a b c, Rabs (a - b + c) <= Rabs a + Rabs b + Rabs c.
Proof.
  intros a b c; unfold Rabs.
  destruct (Rcase_abs (a - b + c)), (Rcase_abs a), (Rcase_abs b), (Rcase_abs c); lra.
Qed.

Lemma B_tilde_remainder_form : forall q_n phi_q c_q X,
  0 < phi_q -> (1 <= X)%nat ->
  B_tilde q_n phi_q c_q X =
  INR X * prime_remainder 1%Z q_n X phi_q c_q -
  INR X * (harmonic X - ln (INR X) - euler_gamma) / phi_q + C_const phi_q c_q.
Proof.
  intros q_n phi_q c_q X Hphi HX.
  assert (HX0 : 0 < INR X) by (apply lt_0_INR; lia).
  destruct X as [| k]; [lia |]. unfold B_tilde.
  set (X := S k) in *.
  unfold d_tilde.
  rewrite (Rsum_from1_split3 (prime_prog_coeff 1%Z q_n)
             (fun n => if Nat.eqb n 1 then C_const phi_q c_q else 0)
             (fun n => / INR n - / INR X) (/ phi_q) X).
  rewrite Rsum_from1_inv_shift,
          (Rsum_from1_delta1 (C_const phi_q c_q) (fun n => / INR n - / INR X) X HX).
  assert (Hpp : Rsum_from1 (fun n => prime_prog_coeff 1%Z q_n n * (/ INR n - / INR X)) X =
                prime_prog_sum 1%Z q_n X).
  { unfold prime_prog_sum. rewrite Rsum_l_seq1_eq_Rsum_from1.
    apply Rsum_from1_ext_all; intro n; symmetry; apply prime_prog_term_eq. }
  rewrite Hpp.
  assert (Hps : prime_prog_sum 1%Z q_n X =
                prime_remainder 1%Z q_n X phi_q c_q + ln (INR X) / phi_q + c_q)
    by (unfold prime_remainder; ring).
  rewrite Hps. unfold C_const. replace (INR 1) with 1 by reflexivity. field. split; lra.
Qed.

Theorem B_tilde_growth_bound : forall q_n phi_q c_q,
  0 < phi_q ->
  (forall eps, 0 < eps ->
     exists C0, 0 <= C0 /\
       forall X, (1 <= X)%nat ->
         Rabs (prime_remainder 1%Z q_n X phi_q c_q) <=
         C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
  forall eps, 0 < eps ->
    exists C1, 0 <= C1 /\
      forall X, (1 <= X)%nat ->
        Rabs (B_tilde q_n phi_q c_q X) <= C1 * exp ((1 / 2 + eps) * ln (INR X)).
Proof.
  intros q_n phi_q c_q Hphi Hrem eps Heps.
  destruct (Hrem eps Heps) as [C0 [HC0 Hbd]].
  exists (C0 + / phi_q + Rabs (C_const phi_q c_q)).
  assert (Hiphi : 0 < / phi_q) by (apply Rinv_0_lt_compat; exact Hphi).
  split; [pose proof (Rabs_pos (C_const phi_q c_q)); lra |].
  intros X HX.
  assert (HX0 : 0 < INR X) by (apply lt_0_INR; lia).
  rewrite (B_tilde_remainder_form q_n phi_q c_q X Hphi HX).
  pose proof (euler_gamma_bounds X HX) as [Hg0 Hg1].
  pose proof (Hbd X HX) as HR.
  set (Rm := prime_remainder 1%Z q_n X phi_q c_q) in *.
  set (g := harmonic X - ln (INR X) - euler_gamma) in *.
  set (Cc := C_const phi_q c_q) in *.
  assert (Hpow : INR X * exp ((eps - 1 / 2) * ln (INR X)) = exp ((1 / 2 + eps) * ln (INR X))).
  { transitivity (exp (ln (INR X)) * exp ((eps - 1 / 2) * ln (INR X)));
      [rewrite exp_ln by exact HX0; reflexivity | rewrite <- exp_plus; f_equal; lra]. }
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. apply ln_le_compat; [lra |].
    replace 1 with (INR 1) by reflexivity. apply le_INR; lia. }
  assert (Hge1 : 1 <= exp ((1 / 2 + eps) * ln (INR X))).
  { pose proof (exp_ineq1_le ((1 / 2 + eps) * ln (INR X))) as Hexp.
    assert (0 <= (1 / 2 + eps) * ln (INR X)) by nra. lra. }
  assert (Hgx : 0 <= INR X * g <= 1).
  { split; [apply Rmult_le_pos; lra |].
    apply (Rmult_le_reg_l (/ INR X)); [apply Rinv_0_lt_compat; exact HX0 |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l, Rmult_1_r by lra. exact Hg1. }
  set (E := exp ((1 / 2 + eps) * ln (INR X))) in *.
  assert (H1 : Rabs (INR X * Rm) <= C0 * E).
  { rewrite Rabs_mult, (Rabs_pos_eq (INR X)) by lra. rewrite <- Hpow.
    replace (C0 * (INR X * exp ((eps - 1 / 2) * ln (INR X))))
      with (INR X * (C0 * exp ((eps - 1 / 2) * ln (INR X)))) by ring.
    apply Rmult_le_compat_l; [lra | exact HR]. }
  assert (H2 : Rabs (INR X * g / phi_q) <= / phi_q).
  { unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ phi_q)) by lra.
    rewrite Rabs_pos_eq by lra.
    rewrite <- (Rmult_1_l (/ phi_q)) at 2. apply Rmult_le_compat_r; lra. }
  pose proof (Rabs_triang3_p4a (INR X * Rm) (INR X * g / phi_q) Cc) as H3.
  pose proof (Rabs_pos Cc) as HCc.
  nra.
Qed.
