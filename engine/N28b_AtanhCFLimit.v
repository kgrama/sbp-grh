(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N28b_AtanhCFLimit.v — Convergence of the Ramanujan ln/atanh continued fraction.
 *
 *  Imports [N13b_RamanujanCFLine] (gcf_p, gcf_q, ram_ln_a, ram_ln_b), [N28a_AtanhPadeRemainder]
 *  (Pade integrals J_k), [N27_RebaseIntegralLine] (log integral, rebase_cayley_u) and
 *  [N28_HyperbolicLine] (sbp_artanh, hyp_rapidity_rebase_integral_bridge).
 *
 *  Main results (0 < |u| < 1):
 *    [ramanujan_atanh_cf_rate]  |q_n/p_n - artanh(u)/u| <= |u|^(n+1)/(1-|u|);
 *    [ramanujan_atanh_cf_limit] p_n/q_n -> u / artanh(u);
 *    [ramanujan_ln_ratio_cf]    for 0 < a < b: ln b - ln a = 2 u / L, u = rebase_cayley_u a b.
 *  Rocq Prover 9.1.1. No admits and no project axioms; only Stdlib
 *  classical real-number axioms and functional extensionality are used. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp RiemannInt Rderiv
  Logic.FunctionalExtensionality.
From SBP Require Import N09b_RiemannCalculusLine N13b_RamanujanCFLine
                        N27_RebaseIntegralLine N28_HyperbolicLine N28a_AtanhPadeRemainder.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GEOMETRIC DECAY                                                        *)
(** ========================================================================= *)

Lemma geom_bound : forall r : R, 0 <= r -> r < 1 -> forall n : nat,
  r ^ n * (1 + INR n * (1 - r)) <= 1.
Proof.
  intros r Hr0 Hr1 n. induction n as [| n IH].
  - cbn [pow]. rewrite INR_0. lra.
  - assert (Hp : 0 <= r ^ n) by (apply pow_le; exact Hr0).
    assert (H1 : r * (1 + INR (S n) * (1 - r)) <= 1 + INR n * (1 - r)).
    { rewrite S_INR. pose proof (pos_INR n) as Hn.
      pose proof (Rle_0_sqr (1 - r)) as Hs. unfold Rsqr in Hs. nra. }
    change (r ^ S n) with (r * r ^ n).
    replace (r * r ^ n * (1 + INR (S n) * (1 - r)))
      with (r ^ n * (r * (1 + INR (S n) * (1 - r)))) by ring.
    assert (H2 : r ^ n * (r * (1 + INR (S n) * (1 - r))) <= r ^ n * (1 + INR n * (1 - r)))
      by (apply Rmult_le_compat_l; lra).
    lra.
Qed.

Lemma geom_small : forall r eps : R, 0 <= r -> r < 1 -> 0 < eps ->
  exists N : nat, forall k : nat, (N <= k)%nat -> r ^ k < eps.
Proof.
  intros r eps Hr0 Hr1 Heps.
  assert (Hd : 0 < 1 - r) by lra.
  destruct (archimed_cor1 (eps * (1 - r)) (Rmult_lt_0_compat eps (1 - r) Heps Hd))
    as [N [HN HNpos]].
  exists N. intros k Hk.
  assert (Hk' : INR N <= INR k) by (apply le_INR; exact Hk).
  assert (HNp : 0 < INR N) by (apply lt_0_INR; exact HNpos).
  assert (HinvN : INR N * / INR N = 1) by (apply Rinv_r; lra).
  pose proof (geom_bound r Hr0 Hr1 k) as Hg.
  assert (Hp : 0 <= r ^ k) by (apply pow_le; exact Hr0).
  assert (Hdk : INR N * (eps * (1 - r)) > 1) by nra.
  assert (Hkd : INR N * (eps * (1 - r)) <= INR k * (eps * (1 - r)))
    by (apply Rmult_le_compat_r; [nra | exact Hk']).
  nra.
Qed.

(** ========================================================================= *)
(** 2. THE R_k SEQUENCE                                                       *)
(** ========================================================================= *)

Definition rk (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1) (k : nat) : R :=
  INR (fact k) / pow 2 (S k) * pow (u * u) k * pade_J u Hu0 Hu1 k.

Lemma fact_pos_R : forall k, 0 < INR (fact k).
Proof.
  induction k as [| k IH].
  - cbn [fact]. rewrite INR_1. lra.
  - rewrite fact_simpl, mult_INR, S_INR. pose proof (pos_INR k). nra.
Qed.

Lemma fact_R : forall k, INR (fact (S k)) = (INR k + 1) * INR (fact k).
Proof. intro k. rewrite fact_simpl, mult_INR, S_INR. ring. Qed.

Lemma rk_bounds : forall (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1) (k : nat),
  0 <= rk u Hu0 Hu1 k /\ rk u Hu0 Hu1 k <= INR (fact k) * pow (u * u) k / (1 - u).
Proof.
  intros u Hu0 Hu1 k. unfold rk.
  destruct (pade_J_bounds u Hu0 Hu1 k) as [HJ0 HJ1].
  assert (Hpow2 : 0 < pow 2 k) by (apply pow_lt; lra).
  assert (Hfac : 0 < INR (fact k)) by (apply fact_pos_R).
  assert (Hq0 : 0 <= pow (u * u) k) by (apply pow_le; nra).
  assert (Hpne : pow 2 k <> 0) by lra.
  assert (Hune : 1 - u <> 0) by lra.
  assert (Hc0 : 0 <= INR (fact k) / pow 2 (S k) * pow (u * u) k).
  { apply Rmult_le_pos; [| exact Hq0].
    unfold Rdiv. apply Rmult_le_pos; [lra |].
    left. apply Rinv_0_lt_compat. cbn [pow]. lra. }
  split.
  - apply Rmult_le_pos; [exact Hc0 | exact HJ0].
  - eapply Rle_trans; [apply Rmult_le_compat_l; [exact Hc0 | exact HJ1] |].
    right. cbn [pow]. field.
    all: try ring.
    all: try (split; assumption).
    all: try assumption.
Qed.

(** R_(m+2) = (2m+3) R_(m+1) - (m+1)^2 u^2 R_m, from the integral recurrence. *)
Lemma rk_rec : forall (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1), 0 < u -> forall m : nat,
  rk u Hu0 Hu1 (S (S m)) = (2 * INR m + 3) * rk u Hu0 Hu1 (S m)
                          - (INR m + 1) * (INR m + 1) * (u * u) * rk u Hu0 Hu1 m.
Proof.
  intros u Hu0 Hu1 Hup m.
  pose proof (pade_J_rec u m Hu0 Hu1) as Hj.
  assert (hJ2 : pade_J u Hu0 Hu1 (S (S m)) * ((INR m + 2) * (u * u))
                = 2 * (2 * INR m + 3) * pade_J u Hu0 Hu1 (S m)
                  - 4 * (INR m + 1) * pade_J u Hu0 Hu1 m) by lra.
  assert (Hm2 : INR m + 2 <> 0) by (pose proof (pos_INR m); intro; lra).
  assert (Hune : u * u <> 0) by (intro; nra).
  assert (Hu_ne : u <> 0) by (intro; lra).
  assert (Hp : pow 2 m <> 0) by (apply pow_nonzero; lra).
  assert (hD : (INR m + 2) * (u * u) <> 0) by (intro H; nra).
  assert (hJ2' : pade_J u Hu0 Hu1 (S (S m))
                 = (2 * (2 * INR m + 3) * pade_J u Hu0 Hu1 (S m)
                    - 4 * (INR m + 1) * pade_J u Hu0 Hu1 m) / ((INR m + 2) * (u * u))).
  { rewrite <- hJ2. unfold Rdiv. rewrite Rmult_assoc, (Rinv_r _ hD). ring. }
  unfold rk.
  rewrite hJ2'.
  rewrite !fact_R, !S_INR.
  cbn [pow].
  field.
  all: repeat split.
  all: try assumption.
  all: try ring.
Qed.

Lemma rk0 : forall (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1), 0 < u ->
  rk u Hu0 Hu1 0 = sbp_artanh u / u.
Proof.
  intros u Hu0 Hu1 Hup. unfold rk.
  rewrite (pade_J0 u Hu0 Hu1 Hup).
  cbn [fact pow]. rewrite INR_1. field. lra.
Qed.

Lemma rk1 : forall (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1), 0 < u ->
  rk u Hu0 Hu1 1 = sbp_artanh u / u - 1.
Proof.
  intros u Hu0 Hu1 Hup.
  assert (Hrel := pade_J1_rel u Hu0 Hu1).
  assert (Hj0 := pade_J0 u Hu0 Hu1 Hup).
  rewrite Hj0 in Hrel.
  unfold rk.
  cbn [fact pow].
  rewrite Nat.mul_1_r, INR_1.
  lra.
Qed.

(** ========================================================================= *)
(** 3. p_n, q_n AND THE CONTINUED-FRACTION REMAINDER IDENTITY                 *)
(** ========================================================================= *)

Definition ramp (u : R) (n : nat) : R := gcf_p (ram_ln_a u) ram_ln_b n.
Definition ramq (u : R) (n : nat) : R := gcf_q (ram_ln_a u) ram_ln_b n.

Lemma ramp_rec : forall u n, ramp u (S (S n))
  = (2 * INR n + 5) * ramp u (S n) - (INR n + 2) * (INR n + 2) * (u * u) * ramp u n.
Proof.
  intros u n. unfold ramp. cbn [gcf_p]. unfold ram_ln_a, ram_ln_b.
  rewrite !S_INR. ring.
Qed.

Lemma ramq_rec : forall u n, ramq u (S (S n))
  = (2 * INR n + 5) * ramq u (S n) - (INR n + 2) * (INR n + 2) * (u * u) * ramq u n.
Proof.
  intros u n. unfold ramq. cbn [gcf_q]. unfold ram_ln_a, ram_ln_b.
  rewrite !S_INR. ring.
Qed.

Lemma ramp_0 : forall u, ramp u 0 = 1.
Proof. intro u. unfold ramp. cbn [gcf_p]. unfold ram_ln_b. rewrite INR_0. ring. Qed.

Lemma ramq_0 : forall u, ramq u 0 = 1.
Proof. intro u. reflexivity. Qed.

Lemma ramp_1 : forall u, ramp u 1 = 3 - u * u.
Proof.
  intro u. unfold ramp. cbn [gcf_p]. unfold ram_ln_a, ram_ln_b.
  rewrite INR_1, INR_0. ring.
Qed.

Lemma ramq_1 : forall u, ramq u 1 = 3.
Proof.
  intro u. unfold ramq. cbn [gcf_q]. unfold ram_ln_b. rewrite INR_1. ring.
Qed.

(** p_n T - q_n = R_(n+1) with T = artanh(u)/u, by two-step induction. *)
Lemma pq_remainder : forall (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1), 0 < u -> forall n : nat,
  ramp u n * (sbp_artanh u / u) - ramq u n = rk u Hu0 Hu1 (S n) /\
  ramp u (S n) * (sbp_artanh u / u) - ramq u (S n) = rk u Hu0 Hu1 (S (S n)).
Proof.
  intros u Hu0 Hu1 Hup n. induction n as [| n [IH1 IH2]].
  - split.
    + rewrite ramp_0, ramq_0, (rk1 u Hu0 Hu1 Hup). ring.
    + rewrite ramp_1, ramq_1. rewrite (rk_rec u Hu0 Hu1 Hup 0).
      rewrite (rk0 u Hu0 Hu1 Hup), (rk1 u Hu0 Hu1 Hup). rewrite INR_0. ring.
  - split; [exact IH2 |].
    assert (E : ramp u (S (S n)) * (sbp_artanh u / u) - ramq u (S (S n))
                = (2 * INR n + 5) * (ramp u (S n) * (sbp_artanh u / u) - ramq u (S n))
                  - (INR n + 2) * (INR n + 2) * (u * u)
                    * (ramp u n * (sbp_artanh u / u) - ramq u n)).
    { rewrite ramp_rec, ramq_rec. ring. }
    rewrite E, IH1, IH2, (rk_rec u Hu0 Hu1 Hup (S n)).
    rewrite S_INR. ring.
Qed.

(** ========================================================================= *)
(** 4. LOWER BOUND p_n >= (n+1)! u^(n+1)                                      *)
(** ========================================================================= *)

Lemma ramp_inv : forall (u : R), 0 <= u -> u < 1 -> forall n : nat,
  0 <= ramp u n /\ (INR n + 2) * u * ramp u n <= ramp u (S n).
Proof.
  intros u Hu0 Hu1 n. induction n as [| n [Hp Hs]].
  - rewrite ramp_0, ramp_1, INR_0. split; [lra | nra].
  - pose proof (pos_INR n) as Hn.
    assert (Hcu : 0 <= (INR n + 2) * u) by (apply Rmult_le_pos; lra).
    pose proof (Rmult_le_pos _ _ Hcu Hp) as HP1.
    split.
    + lra.
    + rewrite ramp_rec, S_INR.
      pose proof (Rmult_le_compat_l _ _ _ Hcu Hs) as HA.
      assert (HB : 0 <= ramp u (S n)) by lra.
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (ltac:(lra) : 0 <= 2 * INR n + 5) (ltac:(lra) : 0 <= 1 - u)) HB) as HC.
      nra.
Qed.

Lemma ramp_lower : forall (u : R), 0 <= u -> u < 1 -> forall n : nat,
  INR (fact (S n)) * u ^ S n <= ramp u n.
Proof.
  intros u Hu0 Hu1 n. induction n as [| n IH].
  - assert (E : INR (fact (S 0)) = 1) by (change (INR 1 = 1); apply INR_1).
    rewrite E, ramp_0. cbn [pow]. lra.
  - destruct (ramp_inv u Hu0 Hu1 n) as [_ Hs].
    rewrite fact_R. change (u ^ S (S n)) with (u * u ^ S n).
    assert (Hc : 0 <= (INR n + 2) * u) by (pose proof (pos_INR n); nra).
    assert (Hm : (INR n + 2) * u * (INR (fact (S n)) * u ^ S n)
                 <= (INR n + 2) * u * ramp u n)
      by (apply Rmult_le_compat_l; [exact Hc | exact IH]).
    rewrite S_INR.
    replace ((INR n + 1 + 1) * INR (fact (S n)) * (u * u ^ S n))
      with ((INR n + 2) * u * (INR (fact (S n)) * u ^ S n)) by ring.
    lra.
Qed.

Lemma ramp_pos : forall (u : R), 0 <= u -> u < 1 -> 0 < u -> forall n : nat, 0 < ramp u n.
Proof.
  intros u Hu0 Hu1 Hup n.
  pose proof (ramp_lower u Hu0 Hu1 n) as Hl.
  assert (0 < INR (fact (S n)) * u ^ S n) by (apply Rmult_lt_0_compat; [apply fact_pos_R | apply pow_lt; exact Hup]).
  lra.
Qed.

(** ========================================================================= *)
(** 5. RATE: |q_n/p_n - artanh(u)/u| <= u^(n+1)/(1-u)                          *)
(** ========================================================================= *)

Theorem ramanujan_atanh_cf_rate : forall (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1), 0 < u ->
  forall n : nat,
  Rabs (ramq u n / ramp u n - sbp_artanh u / u) <= u ^ S n / (1 - u).
Proof.
  intros u Hu0 Hu1 Hup n.
  pose proof (pq_remainder u Hu0 Hu1 Hup n) as [Hrem _].
  pose proof (ramp_lower u Hu0 Hu1 n) as Hlow.
  pose proof (rk_bounds u Hu0 Hu1 (S n)) as [Hr0 Hr1].
  assert (Hpos : 0 < ramp u n) by (apply ramp_pos; assumption).
  assert (Hune : 1 - u <> 0) by (intro; lra).
  set (T := sbp_artanh u / u) in *.
  set (R := rk u Hu0 Hu1 (S n)) in *.
  set (p := ramp u n) in *.
  set (q := ramq u n) in *.
  assert (HX : q / p - T = - (R / p)).
  { assert (Hq : q = p * T - R) by lra. rewrite Hq. field. lra. }
  assert (Hfac : 0 < INR (fact (S n))) by (apply fact_pos_R).
  set (U := u ^ S n) in *.
  assert (HU : 0 < U) by (apply pow_lt; exact Hup).
  assert (Hpow : pow (u * u) (S n) = U * U) by (unfold U; apply pow_mul_R).
  rewrite Hpow in Hr1.
  set (B := INR (fact (S n)) * U).
  assert (HB : 0 < B) by (unfold B; apply Rmult_lt_0_compat; lra).
  assert (HBp : B <= p) by (unfold B; exact Hlow).
  assert (Hdiv1 : R / p <= R / B).
  { unfold Rdiv. apply Rmult_le_compat_l; [exact Hr0 |].
    apply Rinv_le_contravar; lra. }
  assert (Hdiv2 : R / B <= INR (fact (S n)) * (U * U) / (1 - u) / B).
  { unfold Rdiv. apply Rmult_le_compat_r; [| exact Hr1]. left. apply Rinv_0_lt_compat. exact HB. }
  assert (Hfn : INR (fact (S n)) <> 0) by lra.
  assert (HUn : U <> 0) by lra.
  assert (Hdiv3 : INR (fact (S n)) * (U * U) / (1 - u) / B = U / (1 - u)).
  { unfold B. field.
    all: repeat split.
    all: try assumption.
    all: try ring. }
  assert (Hbound : R / p <= U / (1 - u)) by lra.
  assert (Hnn : 0 <= R / p).
  { unfold Rdiv. apply Rmult_le_pos; [exact Hr0 | left; apply Rinv_0_lt_compat; exact Hpos]. }
  rewrite HX, Rabs_Ropp, Rabs_pos_eq by exact Hnn.
  lra.
Qed.

(** ========================================================================= *)
(** 6. CONVERGENCE OF q_n/p_n AND INVERSION                                    *)
(** ========================================================================= *)

Lemma ramq_div_cv_pos : forall (u : R), 0 < u -> u < 1 ->
  Un_cv (fun n => ramq u n / ramp u n) (sbp_artanh u / u).
Proof.
  intros u Hup Hu1 eps Heps.
  assert (Hu0 : 0 <= u) by lra.
  destruct (geom_small u (eps * (1 - u)) Hu0 Hu1 (Rmult_lt_0_compat eps (1 - u) Heps ltac:(lra)))
    as [N HN].
  exists N. intros n Hn. unfold R_dist.
  pose proof (HN (S n) ltac:(lia)) as Hsm.
  pose proof (ramanujan_atanh_cf_rate u Hu0 Hu1 Hup n) as Hr.
  assert (Hune : 1 - u <> 0) by lra.
  assert (Hinv : 0 < / (1 - u)) by (apply Rinv_0_lt_compat; lra).
  assert (Hf : (1 - u) * / (1 - u) = 1) by (apply Rinv_r; exact Hune).
  assert (Hf2 : eps * (1 - u) * / (1 - u) = eps) by (rewrite Rmult_assoc, Hf; ring).
  eapply Rle_lt_trans; [exact Hr |].
  unfold Rdiv.
  nra.
Qed.

(** Inversion of a convergent sequence with positive limit. *)
Lemma inv_cv_pos : forall (x : nat -> R) (T : R), 0 < T -> Un_cv x T ->
  Un_cv (fun n => / x n) (/ T).
Proof.
  intros x T HT Hx eps Heps.
  destruct (Hx (T / 2) ltac:(lra)) as [N1 H1].
  assert (Hq : 0 < eps * T * T / 2).
  { unfold Rdiv. apply Rmult_lt_0_compat;
      [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact Heps | exact HT] | exact HT]
      | apply Rinv_0_lt_compat; lra]. }
  destruct (Hx (eps * T * T / 2) Hq) as [N2 H2].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (Nat.le_max_l N1 N2) as HM1.
  pose proof (Nat.le_max_r N1 N2) as HM2.
  pose proof (H1 n ltac:(lia)) as G1. pose proof (H2 n ltac:(lia)) as G2.
  unfold Rdist in G1, G2 |- *.
  pose proof (Rabs_def2 (x n - T) (T / 2) G1) as Hlo.
  assert (Hxp : T / 2 < x n) by lra.
  assert (Hxn0 : x n <> 0) by lra.
  assert (HT0 : T <> 0) by lra.
  assert (Hden : 0 < T / 2 * T) by nra.
  assert (Hle : T / 2 * T <= x n * T) by nra.
  pose proof (Rinv_le_contravar _ _ Hden Hle) as Hi.
  assert (Ex : / x n - / T = (T - x n) * / (x n * T)).
  { field. split; assumption. }
  rewrite Ex, Rabs_mult, Rabs_minus_sym.
  rewrite (Rabs_pos_eq (/ (x n * T))) by (left; apply Rinv_0_lt_compat; nra).
  pose proof (Rmult_le_compat_l (Rabs (x n - T)) _ _ (Rabs_pos _) Hi) as F1.
  assert (F2 : Rabs (x n - T) * / (T / 2 * T) < eps * T * T / 2 * / (T / 2 * T)).
  { apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact Hden | exact G2]. }
  assert (F3 : eps * T * T / 2 * / (T / 2 * T) = eps).
  { field. exact HT0. }
  nra.
Qed.

(** ========================================================================= *)
(** 7. SIGN AND PARITY OF artanh(u)/u, LIMIT THEOREM                           *)
(** ========================================================================= *)

Lemma sbp_artanh_pos : forall u : R, 0 < u -> u < 1 -> 0 < sbp_artanh u.
Proof.
  intros u Hu0 Hu1.
  assert (Hune : 1 - u <> 0) by lra.
  assert (Hinv : 0 < / (1 - u)) by (apply Rinv_0_lt_compat; lra).
  assert (Hf : (1 - u) * / (1 - u) = 1) by (apply Rinv_r; exact Hune).
  assert (H1 : 1 < (1 + u) * / (1 - u)) by nra.
  pose proof (ln_increasing 1 ((1 + u) / (1 - u)) ltac:(lra) ltac:(unfold Rdiv; exact H1)) as Hl.
  rewrite ln_1 in Hl.
  unfold sbp_artanh.
  apply Rmult_lt_0_compat; [lra | exact Hl].
Qed.

Lemma sbp_artanh_odd : forall u : R, 0 < u -> u < 1 -> sbp_artanh (- u) = - sbp_artanh u.
Proof.
  intros u Hu0 Hu1.
  unfold sbp_artanh.
  replace ((1 + - u) / (1 - - u)) with (/ ((1 + u) / (1 - u))).
  - rewrite (ln_Rinv ((1 + u) / (1 - u)) (Rdiv_lt_0_compat (1 + u) (1 - u) ltac:(lra) ltac:(lra))).
    ring.
  - rewrite Rinv_div. replace (1 - - u) with (1 + u) by ring.
    replace (1 + - u) with (1 - u) by ring. reflexivity.
Qed.

Lemma log_inv_pr : forall a b : R, a <= b -> 0 < a -> Riemann_integrable (fun x => / x) a b.
Proof.
  intros a b Hab Ha.
  apply continuity_implies_RiemannInt; [exact Hab |].
  intros c Hc.
  exact (continuity_pt_inv id c (derivable_continuous_pt id c (derivable_pt_id c))
           ltac:(unfold id; lra)).
Qed.

Lemma ramanujan_atanh_cf_pos : forall u : R, 0 < u -> u < 1 ->
  Un_cv (fun n => gcf_p (ram_ln_a u) ram_ln_b n / gcf_q (ram_ln_a u) ram_ln_b n)
        (u / sbp_artanh u).
Proof.
  intros u Hu0 Hu1.
  pose proof (sbp_artanh_pos u Hu0 Hu1) as Hs.
  assert (HT : 0 < sbp_artanh u / u) by (apply Rdiv_lt_0_compat; lra).
  pose proof (inv_cv_pos (fun n => ramq u n / ramp u n) (sbp_artanh u / u) HT
                (ramq_div_cv_pos u Hu0 Hu1)) as Hc.
  assert (Hfun : (fun n => gcf_p (ram_ln_a u) ram_ln_b n / gcf_q (ram_ln_a u) ram_ln_b n)
                 = (fun n => / (ramq u n / ramp u n))).
  { apply functional_extensionality. intro n. rewrite Rinv_div. reflexivity. }
  rewrite Hfun.
  replace (u / sbp_artanh u) with (/ (sbp_artanh u / u)) by (rewrite Rinv_div; reflexivity).
  exact Hc.
Qed.

Theorem ramanujan_atanh_cf_limit : forall u : R, u <> 0 -> Rabs u < 1 ->
  Un_cv (fun n => gcf_p (ram_ln_a u) ram_ln_b n / gcf_q (ram_ln_a u) ram_ln_b n)
        (u / sbp_artanh u).
Proof.
  intros u Hne Habs.
  destruct (Rtotal_order 0 u) as [Hp | [Heq | Hn]].
  - assert (Hu1 : u < 1) by (rewrite Rabs_pos_eq in Habs by lra; exact Habs).
    exact (ramanujan_atanh_cf_pos u Hp Hu1).
  - exfalso. apply Hne. symmetry. exact Heq.
  - rewrite Rabs_left in Habs by lra.
    assert (Hv := ramanujan_atanh_cf_pos (- u) ltac:(lra) ltac:(lra)).
    assert (Hodd := sbp_artanh_odd (- u) ltac:(lra) ltac:(lra)).
    rewrite Ropp_involutive in Hodd.
    assert (Hs : 0 < sbp_artanh (- u)) by (apply sbp_artanh_pos; lra).
    assert (Hval : - u / sbp_artanh (- u) = u / sbp_artanh u).
    { rewrite Hodd. unfold Rdiv. rewrite Rinv_opp. ring. }
    assert (HA : ram_ln_a (- u) = ram_ln_a u).
    { apply functional_extensionality. intro j. unfold ram_ln_a. ring. }
    rewrite HA in Hv.
    rewrite <- Hval.
    exact Hv.
Qed.

(** Two-sided rate: |q_n/p_n - artanh(u)/u| <= |u|^(n+1)/(1-|u|) for 0 < |u| < 1. *)
Theorem ramanujan_atanh_cf_rate_abs : forall u : R, u <> 0 -> Rabs u < 1 -> forall n : nat,
  Rabs (gcf_q (ram_ln_a u) ram_ln_b n / gcf_p (ram_ln_a u) ram_ln_b n - sbp_artanh u / u)
  <= Rabs u ^ S n / (1 - Rabs u).
Proof.
  intros u Hne Habs n.
  destruct (Rtotal_order 0 u) as [Hp | [Heq | Hn]].
  - assert (Hu1 : u < 1) by (rewrite Rabs_pos_eq in Habs by lra; exact Habs).
    rewrite (Rabs_pos_eq u) by lra.
    exact (ramanujan_atanh_cf_rate u ltac:(lra) Hu1 Hp n).
  - exfalso. apply Hne. symmetry. exact Heq.
  - rewrite Rabs_left in Habs by lra.
    rewrite (Rabs_left u) by lra.
    assert (HA : ram_ln_a (- u) = ram_ln_a u).
    { apply functional_extensionality. intro j. unfold ram_ln_a. ring. }
    assert (Hr := ramanujan_atanh_cf_rate (- u) ltac:(lra) ltac:(lra) ltac:(lra) n).
    unfold ramp, ramq in Hr. rewrite HA in Hr.
    assert (Hodd := sbp_artanh_odd (- u) ltac:(lra) ltac:(lra)).
    rewrite Ropp_involutive in Hodd.
    rewrite Hodd.
    assert (E : - sbp_artanh (- u) / u = sbp_artanh (- u) / (- u)).
    { unfold Rdiv. rewrite Rinv_opp. ring. }
    rewrite E.
    exact Hr.
Qed.

(** ========================================================================= *)
(** 8. N27 COROLLARY: ln b - ln a = 2u/L                                       *)
(** ========================================================================= *)

Theorem ramanujan_ln_ratio_cf : forall a b : R, 0 < a -> a < b ->
  exists L : R, 0 < L /\
    Un_cv (fun k => gcf_p (ram_ln_a (rebase_cayley_u a b)) ram_ln_b k
                    / gcf_q (ram_ln_a (rebase_cayley_u a b)) ram_ln_b k) L /\
    ln b - ln a = 2 * rebase_cayley_u a b / L.
Proof.
  intros a b Ha Hab.
  pose proof (rebase_cayley_u_bound a b Ha (Rlt_le _ _ Hab)) as [Hu0 Hu1].
  assert (Hu0' : 0 < rebase_cayley_u a b).
  { unfold rebase_cayley_u. apply Rdiv_lt_0_compat; lra. }
  pose proof (sbp_artanh_pos _ Hu0' Hu1) as Hs.
  pose proof (log_inv_pr a b (Rlt_le _ _ Hab) Ha) as pr.
  pose proof (hyp_rapidity_rebase_integral_bridge a b pr Ha (Rlt_le _ _ Hab)) as Hb.
  pose proof (rebase_log_integral_exact a b pr Ha (Rlt_le _ _ Hab)) as Hl.
  exists (rebase_cayley_u a b / sbp_artanh (rebase_cayley_u a b)).
  split; [apply Rdiv_lt_0_compat; lra |].
  split; [exact (ramanujan_atanh_cf_pos _ Hu0' Hu1) |].
  assert (Hne : rebase_cayley_u a b <> 0) by lra.
  assert (Hsne : sbp_artanh (rebase_cayley_u a b) <> 0) by lra.
  assert (E : 2 * rebase_cayley_u a b / (rebase_cayley_u a b / sbp_artanh (rebase_cayley_u a b))
              = 2 * sbp_artanh (rebase_cayley_u a b)).
  { field. split; assumption. }
  rewrite E, Hb, Hl. lra.
Qed.
