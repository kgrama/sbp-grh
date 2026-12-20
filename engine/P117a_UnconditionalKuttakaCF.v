(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P117a_UnconditionalKuttakaCF.v — Unconditional SBP Continued-Fraction &
 *   *Kuttaka* Bridge (`SL_2(Z)` Chain, Non-Railing Fibonacci Growth,
 *   Sharp Roth Exponent-2 Witness & `sqrt 2` Pell Tower)
 *
 *  Composes SBP *kuttaka*, CF, polyhedron, and Roth layers (`N13`, `N15`,
 *  `P00U`, `P03d`, `P03e`, `P68`, `P87s`, `P87t`, `P87ac`, `P110`) with ZERO
 *  `Admitted`, ZERO `Axiom`/`Parameter`, ZERO `vm_compute`, ZERO higher-P imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Reals Rpower Lra Lia List.
From SBP Require Import N13_SignedCFLine N15_VonMangoldtLine P00U_KuttakaNumberField
                        P03d_PrimeKuttakaCF P03e_HalfSpacePolyhedron P68_SBP64Theorems
                        P87s_KuttakaModularInversion P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF P110_Roth.
From SBP Require Export N13a_KuttakaSolverLine.
Import ListNotations.
Open Scope Z_scope.

(** 1. KUTTAKA SL_2(Z) CONVERGENT CHAIN & EXACT DETERMINANT +-1 *)
Lemma kuttaka_chain_prime_line : forall ps : list nat,
  prime_line_kuttaka_prod ps = kuttaka_chain (map Z.of_nat ps).
Proof. intro ps; unfold prime_line_kuttaka_prod, kuttaka_chain; generalize mat2_id; induction ps as [| p rest IH]; intros M; simpl; [reflexivity | apply IH]. Qed.

Open Scope R_scope.

Definition kuttaka_roth_upper_poly (q1 : Z) : list HalfSpace :=
  [ mk_halfspace [- 1; 2] 0; mk_halfspace [0; - 1] (- ln (IZR q1)) ].

Theorem kuttaka_roth_exponent_2_sharp : forall qs,
  let M := kuttaka_chain qs in let p1 := conv_num1 M in let q1 := conv_den1 M in
  let p2 := conv_num2 M in let q2 := conv_den2 M in
  (0 < q1)%Z -> (q1 <= q2)%Z -> let gap := Rabs (IZR p1 / IZR q1 - IZR p2 / IZR q2) in
  gap <= 1 / (IZR q1 * IZR q1) /\ in_polyhedron (kuttaka_roth_upper_poly q1) [ln (/ gap); ln (IZR q1)] /\
  ((q1 < q2)%Z -> ~ (exists u_err u_q, in_polyhedron (roth_polyhedron_2 (IZR p2 / IZR q2) p1 (Z.to_nat q1) 1 0) [u_err; u_q])).
Proof.
  intros qs M p1 q1 p2 q2 Hq1 Hle gap; assert (Hq2 : (0 < q2)%Z) by lia.
  assert (Hq1R : 0 < IZR q1) by (apply IZR_lt; exact Hq1); assert (Hq2R : 0 < IZR q2) by (apply IZR_lt; exact Hq2).
  assert (HleR : IZR q1 <= IZR q2) by (apply IZR_le; exact Hle); assert (Hgap : gap = 1 / (IZR q1 * IZR q2)) by (apply kuttaka_convergent_gap_exact; assumption).
  assert (Hgap_pos : 0 < gap) by (rewrite Hgap; apply Rdiv_lt_0_compat; nra).
  split; [rewrite Hgap; unfold Rdiv; apply Rmult_le_compat_l; [lra | apply Rinv_le_contravar; nra] | split].
  - unfold in_polyhedron, kuttaka_roth_upper_poly; assert (Hln : 2 * ln (IZR q1) <= ln (/ gap))
      by (replace (2 * ln (IZR q1)) with (ln (IZR q1 * IZR q1)) by (rewrite ln_mult by lra; ring);
          apply ln_le_compat; [nra | rewrite Hgap; replace (/ (1 / (IZR q1 * IZR q2))) with (IZR q1 * IZR q2) by (field; lra); nra]).
    constructor; [| constructor; [| constructor]]; unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra.
  - intros Hlt [u_err [u_q Hp]].
    assert (Hex : exists u1 u2, in_polyhedron (roth_polyhedron_2 (IZR p2 / IZR q2) p1 (Z.to_nat q1) 1 0) [u1; u2]) by (exists u_err, u_q; exact Hp).
    apply roth_polyhedron_2_feasible_iff in Hex; [| lra].
    assert (Hqnat : INR (Z.to_nat q1) = IZR q1) by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
    rewrite Hqnat, ln_1 in Hex; replace (Rabs (IZR p2 / IZR q2 - IZR p1 / IZR q1)) with gap in Hex by (unfold gap; rewrite <- Rabs_Ropp; f_equal; ring).
    rewrite Hgap in Hex; replace (/ (1 / (IZR q1 * IZR q2))) with (IZR q1 * IZR q2) in Hex by (field; lra).
    rewrite ln_mult in Hex by assumption; pose proof (ln_increasing _ _ Hq1R (IZR_lt _ _ Hlt)); lra.
Qed.

(** 2. NON-RAILING & EXPONENTIAL FIBONACCI GROWTH OF KUTTAKA DENOMINATORS *)
Open Scope Z_scope.

Lemma fib_nonneg : forall n : nat, 0 <= fib n.
Proof.
  intro n; assert (0 <= fib n /\ 0 <= fib (S n))
    by (induction n as [| k [H0 H1]]; [cbn [fib]; lia | split; [exact H1 | change (fib (S (S k))) with (fib (S k) + fib k); lia]]); tauto.
Qed.

Lemma fib_mono : forall m n : nat, (m <= n)%nat -> fib m <= fib n.
Proof.
  intros m n Hmn; induction Hmn as [| n' _ IH]; [lia | apply Z.le_trans with (fib n'); [exact IH |]].
  destruct n' as [| k]; [cbn [fib]; lia | change (fib (S (S k))) with (fib (S k) + fib k); pose proof (fib_nonneg k); lia].
Qed.

Lemma fib_exp_lower : forall k : nat, 2 ^ Z.of_nat k <= fib (2 * k + 1)%nat.
Proof.
  induction k as [| k' IH]; [cbn [Z.of_nat Z.pow Nat.mul Nat.add fib]; lia |].
  replace (2 * S k' + 1)%nat with (S (S (S (2 * k')))) by lia.
  change (fib (S (S (S (2 * k'))))) with (fib (S (S (2 * k'))) + fib (S (2 * k'))).
  change (fib (S (S (2 * k')))) with (fib (S (2 * k')) + fib (2 * k')).
  replace (S (2 * k')) with (2 * k' + 1)%nat in * by lia; pose proof (fib_nonneg (2 * k')%nat); rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia.
Qed.

Lemma kuttaka_chain_denom_acc_inv : forall qs M0 k,
  Forall (fun a => 1 <= a) qs -> m21 M0 * m22 M0 <= 0 -> fib k <= Z.abs (m21 M0) -> fib (S k) <= Z.abs (m22 M0) -> 1 <= Z.abs (m22 M0) ->
  let M := fold_left (fun M q => mat2_mul M (kuttaka_mat q)) qs M0 in
  m21 M * m22 M <= 0 /\ fib (k + length qs)%nat <= Z.abs (m21 M) /\ fib (S (k + length qs))%nat <= Z.abs (m22 M) /\ 1 <= Z.abs (m22 M).
Proof.
  induction qs as [| q rest IH]; intros M0 k Hfa Hopp Hf1 Hf2 Hge1; cbn [fold_left length]; [rewrite Nat.add_0_r; repeat split; assumption |].
  inversion Hfa as [| ? ? Hq Hrest]; subst; set (M1 := mat2_mul M0 (kuttaka_mat q)).
  assert (Hm21 : m21 M1 = m22 M0) by (unfold M1, mat2_mul, kuttaka_mat; cbn [m11 m12 m21 m22]; ring).
  assert (Hm22 : m22 M1 = m21 M0 - q * m22 M0) by (unfold M1, mat2_mul, kuttaka_mat; cbn [m11 m12 m21 m22]; ring).
  assert (Habs22 : Z.abs (m22 M1) = q * Z.abs (m22 M0) + Z.abs (m21 M0)) by (rewrite Hm22; destruct (Z.le_gt_cases (m22 M0) 0), (Z.le_gt_cases (m21 M0) 0); nia).
  replace (k + S (length rest))%nat with (S k + length rest)%nat by lia; apply IH; try assumption;
    [rewrite Hm21, Hm22; nia | rewrite Hm21; exact Hf2 | change (fib (S (S k))) with (fib (S k) + fib k); rewrite Habs22; nia | rewrite Habs22; nia].
Qed.

Theorem kuttaka_chain_fib_growth_and_non_railing : forall qs,
  Forall (fun a => 1 <= a) qs ->
  let M := kuttaka_chain qs in
  fib (length qs) <= conv_den1 M /\ fib (S (length qs)) <= conv_den2 M /\ 1 <= conv_den2 M /\ m22 M <> 0 /\
  (qs <> [] -> 1 <= conv_den1 M /\ conv_den1 M <= conv_den2 M /\ m21 M <> 0) /\
  (forall m : nat, (2 * m <= length qs)%nat -> 2 ^ Z.of_nat m <= conv_den2 M).
Proof.
  intros qs Hfa M.
  assert (Hinv : m21 M * m22 M <= 0 /\ fib (0 + length qs)%nat <= Z.abs (m21 M) /\ fib (S (0 + length qs))%nat <= Z.abs (m22 M) /\ 1 <= Z.abs (m22 M))
    by (unfold M, kuttaka_chain; apply kuttaka_chain_denom_acc_inv; [exact Hfa | | | |]; unfold mat2_id; cbn [m21 m22 fib]; lia).
  destruct Hinv as [_ [Hf1 [Hf2 Hge1]]]; change (0 + length qs)%nat with (length qs) in Hf1, Hf2; unfold conv_den1, conv_den2.
  split; [exact Hf1 | split; [exact Hf2 | split; [exact Hge1 | split; [lia | split]]]].
  - intros Hne; destruct qs as [| q0 rest]; [contradiction |].
    assert (Hden1 : 1 <= Z.abs (m21 M)) by (replace 1 with (fib 1) by reflexivity; pose proof (fib_mono 1 (length (q0 :: rest)) ltac:(simpl; lia)); lia).
    assert (Hlast : forall l M0, Forall (fun a => 1 <= a) l -> m21 M0 * m22 M0 <= 0 -> 1 <= Z.abs (m22 M0) -> Z.abs (m21 M0) <= Z.abs (m22 M0) ->
      let R := fold_left (fun A q => mat2_mul A (kuttaka_mat q)) l M0 in Z.abs (m21 R) <= Z.abs (m22 R))
      by (induction l as [| x xs IHl]; intros M0 Hfx Ho Hg Hle; cbn [fold_left]; [exact Hle |
          inversion Hfx as [| ? ? Hx Hxs]; subst; apply IHl; [exact Hxs | | |]; unfold mat2_mul, kuttaka_mat; cbn [m11 m12 m21 m22]; nia]).
    split; [exact Hden1 | split; [| lia]]; unfold M, kuttaka_chain; apply Hlast; [exact Hfa | | |]; unfold mat2_id; cbn [m21 m22]; lia.
  - intros m Hm; apply Z.le_trans with (fib (2 * m + 1)%nat); [apply fib_exp_lower | apply Z.le_trans with (fib (S (length qs))); [apply fib_mono; lia | exact Hf2]].
Qed.

Theorem kuttaka_cf_never_rails_with_het_exp : forall qs psi k,
  Forall (fun a => 1 <= a) qs -> (psi <> 0)%R -> m22 (kuttaka_chain qs) <> 0 /\ (gcf_q (ram_exp_a psi) ram_exp_b k <> 0)%R.
Proof.
  intros qs psi k Hfa Hpsi; destruct (kuttaka_chain_fib_growth_and_non_railing qs Hfa) as [_ [_ [_ [Hk _]]]].
  destruct (het_exp_cf_never_rails psi k Hpsi) as [_ [_ [Hhet _]]]; split; assumption.
Qed.

(** 3. KUTTAKA PELL UNIT TOWER FOR sqrt 2 (`x_k^2 - 2 * y_k^2 = (-1)^k`) *)
Definition kuttaka_sqrt2_mat (k : nat) : mat2 := kuttaka_chain (0 :: 1 :: repeat 2 (S k)).
Definition kuttaka_pell_x (k : nat) : Z := Z.abs (m12 (kuttaka_sqrt2_mat k)).
Definition kuttaka_pell_y (k : nat) : Z := Z.abs (m22 (kuttaka_sqrt2_mat k)).

Lemma kuttaka_chain_repeat2_step : forall n : nat,
  kuttaka_chain (0 :: 1 :: repeat 2 (S n)) = mat2_mul (kuttaka_chain (0 :: 1 :: repeat 2 n)) (kuttaka_mat 2).
Proof.
  intro n; unfold kuttaka_chain.
  assert (Hrep : 2 :: repeat 2 n = repeat 2 n ++ [2]) by (clear; induction n as [| n' IH]; simpl; [reflexivity | rewrite <- IH; reflexivity]).
  replace (0 :: 1 :: repeat 2 (S n)) with ((0 :: 1 :: repeat 2 n) ++ [2]) by (cbn [repeat]; rewrite Hrep; reflexivity); rewrite fold_left_app; reflexivity.
Qed.

Lemma kuttaka_sqrt2_tower_inv : forall n : nat,
  let M := kuttaka_chain (0 :: 1 :: repeat 2 n) in
  m11 M * m11 M - 2 * m21 M * m21 M = (- 1) ^ Z.of_nat n /\ m12 M * m12 M - 2 * m22 M * m22 M = (- 1) ^ Z.of_nat (S n) /\
  m11 M * m12 M - 2 * m21 M * m22 M = (- 1) ^ Z.of_nat (S n) /\ m21 M * m22 M <= 0 /\ 2 ^ Z.of_nat n <= Z.abs (m22 M).
Proof.
  induction n as [| n' IH]; [cbn [repeat kuttaka_chain fold_left Z.of_nat]; unfold mat2_id, mat2_mul, kuttaka_mat; cbn [m11 m12 m21 m22 Z.pow]; repeat split; lia |].
  rewrite kuttaka_chain_repeat2_step; set (M := kuttaka_chain (0 :: 1 :: repeat 2 n')) in *.
  destruct IH as [Hn1 [Hn2 [Hx [Hopp Hy]]]]; unfold mat2_mul, kuttaka_mat; cbn [m11 m12 m21 m22].
  rewrite (Nat2Z.inj_succ (S n')), (Nat2Z.inj_succ n'), !Z.pow_succ_r in * by lia; repeat split; [nia | | | nia |].
  - assert ((m11 M * 1 + m12 M * -2) * (m11 M * 1 + m12 M * -2) - 2 * (m21 M * 1 + m22 M * -2) * (m21 M * 1 + m22 M * -2) =
      (m11 M * m11 M - 2 * m21 M * m21 M) - 4 * (m11 M * m12 M - 2 * m21 M * m22 M) + 4 * (m12 M * m12 M - 2 * m22 M * m22 M)) by ring; lia.
  - assert ((m11 M * 0 + m12 M * 1) * (m11 M * 1 + m12 M * -2) - 2 * (m21 M * 0 + m22 M * 1) * (m21 M * 1 + m22 M * -2) =
      (m11 M * m12 M - 2 * m21 M * m22 M) - 2 * (m12 M * m12 M - 2 * m22 M * m22 M)) by ring; lia.
  - assert (Z.abs (m21 M * 1 + m22 M * (-2)) = 2 * Z.abs (m22 M) + Z.abs (m21 M)) by nia; nia.
Qed.

Lemma pow2_ge_1 : forall k : nat, 1 <= 2 ^ Z.of_nat k.
Proof. induction k as [| k' IH]; [cbn [Z.of_nat Z.pow]; lia | rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia]. Qed.

Theorem kuttaka_pell_sqrt2_norm : forall k : nat,
  kuttaka_pell_x k * kuttaka_pell_x k - 2 * kuttaka_pell_y k * kuttaka_pell_y k = (- 1) ^ Z.of_nat k /\
  is_pell_unit 2 (kuttaka_pell_x k, kuttaka_pell_y k) /\
  2 ^ Z.of_nat (S k) <= kuttaka_pell_y k /\ 2 <= kuttaka_pell_y k /\ kuttaka_pell_y k <= kuttaka_pell_x k.
Proof.
  intro k; destruct (kuttaka_sqrt2_tower_inv (S k)) as [_ [Hnorm [_ [_ Hy]]]].
  unfold kuttaka_pell_x, kuttaka_pell_y, kuttaka_sqrt2_mat; set (M := kuttaka_chain (0 :: 1 :: repeat 2 (S k))) in *.
  replace ((- 1) ^ Z.of_nat (S (S k))) with ((- 1) ^ Z.of_nat k) in Hnorm by (rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia; ring).
  assert (Hnorm_abs : Z.abs (m12 M) * Z.abs (m12 M) - 2 * Z.abs (m22 M) * Z.abs (m22 M) = (- 1) ^ Z.of_nat k) by nia.
  assert (Hy2 : 2 <= Z.abs (m22 M)) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy by lia; pose proof (pow2_ge_1 k); lia).
  pose proof (Z_abs_neg1_pow k); repeat split; [exact Hnorm_abs | unfold is_pell_unit, qi_norm; cbn [fst snd]; rewrite Hnorm_abs; lia | exact Hy | exact Hy2 | nia].
Qed.

Open Scope R_scope.

Theorem kuttaka_pell_sqrt2_approx : forall k : nat,
  Rabs (sqrt 2 - IZR (kuttaka_pell_x k) / IZR (kuttaka_pell_y k)) <= 1 / (2 * IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k)).
Proof.
  intro k; destruct (kuttaka_pell_sqrt2_norm k) as [Hnorm [_ [_ [Hy2 Hxy]]]]; set (x := kuttaka_pell_x k) in *; set (y := kuttaka_pell_y k) in *.
  assert (HyR : 2 <= IZR y) by (replace 2 with (IZR 2) by reflexivity; apply IZR_le; exact Hy2).
  assert (HxR : IZR y <= IZR x) by (apply IZR_le; exact Hxy); assert (Hsqrt1 : 1 < sqrt 2) by (rewrite <- sqrt_1; apply sqrt_lt_1; lra).
  assert (Hsum : 2 < IZR x / IZR y + sqrt 2)
    by (assert (1 <= IZR x / IZR y) by (apply Rmult_le_reg_r with (IZR y); [lra | replace (IZR x / IZR y * IZR y) with (IZR x) by (field; lra); lra]); lra).
  assert (Hsq : (IZR x / IZR y - sqrt 2) * (IZR x / IZR y + sqrt 2) = IZR ((- 1) ^ Z.of_nat k) / (IZR y * IZR y))
    by (replace ((IZR x / IZR y - sqrt 2) * (IZR x / IZR y + sqrt 2)) with ((IZR x * IZR x - (sqrt 2 * sqrt 2) * IZR y * IZR y) / (IZR y * IZR y)) by (field; lra);
        rewrite sqrt_sqrt, <- !mult_IZR, <- minus_IZR, Hnorm by lra; reflexivity).
  replace (sqrt 2 - IZR x / IZR y) with (- (IZR x / IZR y - sqrt 2)) by ring; rewrite Rabs_Ropp.
  replace (IZR x / IZR y - sqrt 2) with (IZR ((- 1) ^ Z.of_nat k) / (IZR y * IZR y * (IZR x / IZR y + sqrt 2)))
    by (apply Rmult_eq_reg_r with (IZR x / IZR y + sqrt 2); [rewrite Hsq; field; repeat split; nra | lra]).
  unfold Rdiv in *; rewrite Rabs_mult, <- abs_IZR, Z_abs_neg1_pow; simpl IZR; rewrite Rmult_1_l.
  rewrite Rabs_pos_eq by (left; apply Rinv_0_lt_compat; nra); rewrite Rmult_1_l; apply Rinv_le_contravar; nra.
Qed.

Theorem kuttaka_pell_sqrt2_roth_pairing : forall eps : R, 0 < eps ->
  exists C : R, 0 < C /\ forall k : nat,
    C / Rpower (IZR (kuttaka_pell_y k)) (2 + eps) <= Rabs (sqrt 2 - IZR (kuttaka_pell_x k) / IZR (kuttaka_pell_y k)) /\
    Rabs (sqrt 2 - IZR (kuttaka_pell_x k) / IZR (kuttaka_pell_y k)) <= 1 / (2 * IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k)).
Proof.
  intros eps Heps; destruct (effective_roth_sqrt2 eps Heps) as [C [HC Hroth]]; exists C; split; [exact HC |].
  intro k; split; [| apply kuttaka_pell_sqrt2_approx]; destruct (kuttaka_pell_sqrt2_norm k) as [Hnorm [_ [_ [Hy2 _]]]].
  assert (Hqnat : INR (Z.to_nat (kuttaka_pell_y k)) = IZR (kuttaka_pell_y k)) by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
  rewrite <- Hqnat; apply Hroth; [lia | intro Heq]; assert (HyR : IZR (kuttaka_pell_y k) <> 0) by (apply not_0_IZR; lia).
  assert (H0 : (kuttaka_pell_x k * kuttaka_pell_x k - 2 * kuttaka_pell_y k * kuttaka_pell_y k = 0)%Z)
    by (apply eq_IZR; rewrite minus_IZR, !mult_IZR;
        assert (2 = IZR (kuttaka_pell_x k) * IZR (kuttaka_pell_x k) / (IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k)))
          by (rewrite <- (sqrt_sqrt 2), Heq, Hqnat by lra; field; exact HyR);
        replace (IZR (kuttaka_pell_x k) * IZR (kuttaka_pell_x k)) with (2 * (IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k)))
          by (rewrite H; field; exact HyR); simpl; ring).
  pose proof (Z_abs_neg1_pow k); lia.
Qed.

Theorem kuttaka_pell_sqrt2_exponent_2_lower_barrier : forall eps C : R, 0 < eps -> 0 < C ->
  exists k : nat, Rabs (sqrt 2 - IZR (kuttaka_pell_x k) / IZR (kuttaka_pell_y k)) < C / Rpower (IZR (kuttaka_pell_y k)) (2 - eps).
Proof.
  intros eps C Heps HC; assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  set (r := / (2 * C * eps * ln 2)); destruct (archimed r) as [Hr _]; set (k := Z.to_nat (Z.max 1 (up r))); exists k.
  destruct (kuttaka_pell_sqrt2_norm k) as [_ [_ [Hy_pow [Hy2 _]]]].
  assert (HyR : 2 <= IZR (kuttaka_pell_y k)) by (replace 2 with (IZR 2) by reflexivity; apply IZR_le; exact Hy2).
  assert (Hpow_y : exp (INR k * ln 2) <= IZR (kuttaka_pell_y k)).
  { assert (H2pow : forall m : nat, exp (INR m * ln 2) = IZR (2 ^ Z.of_nat m))
      by (induction m as [| m IH]; [simpl; rewrite Rmult_0_l, exp_0; reflexivity |
          rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, exp_plus, IH, exp_ln, Nat2Z.inj_succ, Z.pow_succ_r, mult_IZR by lia + lra; simpl IZR; ring]).
    rewrite H2pow; apply IZR_le; rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy_pow by lia; pose proof (pow2_ge_1 k); lia. }
  assert (Hexp_eps : / 2 < C * Rpower (IZR (kuttaka_pell_y k)) eps).
  { apply Rlt_le_trans with (C * exp (eps * (INR k * ln 2))).
    - assert (Hk_bound : r < INR k) by (unfold k; rewrite INR_IZR_INZ, Z2Nat.id by lia; apply Rlt_le_trans with (IZR (up r)); [exact Hr | apply IZR_le; lia]).
      assert (H1 : / (2 * C) < eps * (INR k * ln 2)) by (apply Rmult_lt_reg_r with (/ (eps * ln 2)); [apply Rinv_0_lt_compat; nra |
          replace (/ (2 * C) * / (eps * ln 2)) with r by (unfold r; field; lra); replace (eps * (INR k * ln 2) * / (eps * ln 2)) with (INR k) by (field; lra); exact Hk_bound]).
      pose proof (exp_ineq1_le (eps * (INR k * ln 2))); apply Rmult_lt_reg_l with (/ C); [apply Rinv_0_lt_compat; exact HC |
        replace (/ C * / 2) with (/ (2 * C)) by (field; lra); replace (/ C * (C * exp (eps * (INR k * ln 2)))) with (exp (eps * (INR k * ln 2))) by (field; lra); lra].
    - apply Rmult_le_compat_l; [lra | unfold Rpower; assert (Hle_ln : eps * (INR k * ln 2) <= eps * ln (IZR (kuttaka_pell_y k)))
        by (apply Rmult_le_compat_l; [lra | rewrite <- (ln_exp (INR k * ln 2)); apply ln_le_compat; [apply exp_pos | exact Hpow_y]]);
        destruct (Rle_lt_or_eq_dec _ _ Hle_ln) as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]]. }
  assert (Hsplit : Rpower (IZR (kuttaka_pell_y k)) (2 - eps) * Rpower (IZR (kuttaka_pell_y k)) eps = IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k))
    by (rewrite <- Rpower_plus; replace (2 - eps + eps) with 2 by ring; unfold Rpower; replace (2 * ln (IZR (kuttaka_pell_y k))) with (ln (IZR (kuttaka_pell_y k)) + ln (IZR (kuttaka_pell_y k))) by ring; rewrite exp_plus, exp_ln by lra; reflexivity).
  apply Rle_lt_trans with ((/ 2) / (IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k))); [pose proof (kuttaka_pell_sqrt2_approx k); replace ((/ 2) / (IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k))) with (1 / (2 * IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k))) by (field; lra); assumption |].
  replace (C / Rpower (IZR (kuttaka_pell_y k)) (2 - eps)) with ((C * Rpower (IZR (kuttaka_pell_y k)) eps) / (IZR (kuttaka_pell_y k) * IZR (kuttaka_pell_y k)))
    by (rewrite <- Hsplit; unfold Rpower; pose proof (exp_pos ((2 - eps) * ln (IZR (kuttaka_pell_y k)))); pose proof (exp_pos (eps * ln (IZR (kuttaka_pell_y k)))); field; split; lra).
  unfold Rdiv; apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; nra | exact Hexp_eps].
Qed.
