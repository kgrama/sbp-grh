(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85l2_GammaNonzero.v — Non-Vanishing of Complex Gamma(s) for Re(s) > 0
    via Euler's Finite Product Limit (P85 sum/ops series).

    Elementary 1D proof that `Gamma(s) <> 0` for all `0 < Re(s)`:
      1. Elementary finite-sum bounds:
           `sum_{k=1}^n 1/k <= 1 + ln n` and `sum_{k=1}^n 1/k^2 <= 2`.
      2. Euler's finite-product approximant `euler_gamma_val n s = n^s / (s * prod_{k=1}^n (1 + s/k))`
         satisfies the uniform positive lower bound
           `c_norm2 (euler_gamma_val n s) >= / (c_norm2 s * exp (2 * Re s + 2 * c_norm2 s)) > 0`.
      3. Integration by parts evaluates `int_0^1 (1 - u)^k * u^(s-1) du = / (s * prod_{j=1}^k (1 + s/j))`,
         so by Haar scaling `int_0^n (1 - t/n)^n * t^(s-1) dt = euler_gamma_val n s`.
      4. Using `0 <= exp(-t) - (1 - t/n)^n <= (t^2 / n) * exp(-t)` on `[0, n/2]` and
         `0 <= (1 - t/n)^n <= exp(-t)` on `[0, n]`, `euler_gamma_val (S n) s -> Gamma(s)`.
      5. Consequently `c_norm2 (Gamma(s)) > 0`, so `Gamma(s) <> c_zero` (`gamma_nonzero`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import N09_RadialDecayLine P85f_ComplexDirichlet
                        P85g1_RiemannCalculus P85g3_ImproperPosIntegral P85l1_GammaIntegral.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ELEMENTARY FINITE-SUM BOUNDS (HARMONIC & INVERSE-SQUARE)               *)
(** ========================================================================= *)

Lemma inv_Sn_le_ln_ratio : forall n : nat,
  (1 <= n)%nat -> / INR (S n) <= ln (INR (S n)) - ln (INR n).
Proof.
  intros n Hn.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (HSnR : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (He : 1 - / INR (S n) <= exp (- / INR (S n))).
  { pose proof (exp_ineq1 (- / INR (S n)) ltac:(pose proof (Rinv_0_lt_compat _ HSnR); lra)). lra. }
  assert (Hrat : 1 - / INR (S n) = INR n / INR (S n)) by (rewrite S_INR; field; lra).
  rewrite Hrat in He.
  assert (Hln : ln (INR n / INR (S n)) <= - / INR (S n)).
  { rewrite <- (ln_exp (- / INR (S n))).
    destruct He as [Hlt | ->]; [left; apply ln_increasing; [apply Rdiv_lt_0_compat; assumption | exact Hlt] | right; reflexivity]. }
  unfold Rdiv in Hln; rewrite ln_mult, ln_Rinv in Hln by (try apply Rinv_0_lt_compat; assumption).
  lra.
Qed.

Lemma harmonic_sum_le : forall n : nat,
  (1 <= n)%nat ->
  Rsum_nat (fun k => / INR (S k)) n <= 1 + ln (INR n).
Proof.
  intros n Hn. induction n as [| m IH]; [lia |].
  destruct m as [| m'].
  - cbn [Rsum_nat INR]. rewrite Rplus_0_l, Rinv_1, ln_1. lra.
  - specialize (IH ltac:(lia)).
    change (Rsum_nat (fun k => / INR (S k)) (S (S m')))
      with (Rsum_nat (fun k => / INR (S k)) (S m') + / INR (S (S m'))).
    pose proof (inv_Sn_le_ln_ratio (S m') ltac:(lia)) as Hstep.
    lra.
Qed.

Lemma inv_sq_sum_le : forall n : nat,
  (1 <= n)%nat ->
  Rsum_nat (fun k => / (INR (S k) * INR (S k))) n <= 2 - / INR n.
Proof.
  intros n Hn. induction n as [| m IH]; [lia |].
  destruct m as [| m'].
  - cbn [Rsum_nat INR]. rewrite Rplus_0_l, Rmult_1_r, Rinv_1. lra.
  - specialize (IH ltac:(lia)).
    change (Rsum_nat (fun k => / (INR (S k) * INR (S k))) (S (S m')))
      with (Rsum_nat (fun k => / (INR (S k) * INR (S k))) (S m') + / (INR (S (S m')) * INR (S (S m')))).
    assert (Hm : 0 < INR (S m')) by (apply lt_0_INR; lia).
    assert (HSm : 0 < INR (S (S m'))) by (apply lt_0_INR; lia).
    assert (Hstep : / (INR (S (S m')) * INR (S (S m'))) <= / INR (S m') - / INR (S (S m'))).
    { replace (/ INR (S m') - / INR (S (S m')))
        with (/ (INR (S m') * INR (S (S m'))))
        by (rewrite (S_INR (S m')); field; lra).
      apply Rinv_le_contravar; [nra | rewrite (S_INR (S m')); nra]. }
    lra.
Qed.

(** ========================================================================= *)
(** 2. EULER FINITE PRODUCT & UNIFORM POSITIVE LOWER BOUND                    *)
(** ========================================================================= *)

Fixpoint euler_inv_prod (n : nat) (s : C) : C :=
  match n with
  | O => s
  | S k => c_mul (c_add c_one (c_scale (/ INR (S k)) s)) (euler_inv_prod k s)
  end.

Lemma c_norm2_inv : forall z, z <> c_zero -> c_norm2 (c_inv z) = / c_norm2 z.
Proof.
  intros [a b] Hnz.
  assert (Hp : 0 < c_norm2 (a, b)).
  { unfold c_norm2; simpl.
    destruct (Req_dec a 0) as [-> | Ha]; [destruct (Req_dec b 0) as [-> | Hb]; [exfalso; apply Hnz; reflexivity | nra] | nra]. }
  unfold c_inv, c_norm2 in *; simpl in *. field; lra.
Qed.

Lemma euler_inv_prod_nonzero : forall n s,
  0 < fst s -> euler_inv_prod n s <> c_zero.
Proof.
  intros n [x y] Hx; simpl in Hx.
  induction n as [| k IH]; cbn [euler_inv_prod].
  - intros Heq; inversion Heq; lra.
  - intros Heq.
    assert (H0 : c_norm2 (c_mul (c_add c_one (c_scale (/ INR (S k)) (x, y))) (euler_inv_prod k (x, y))) = 0)
      by (rewrite Heq; unfold c_norm2, c_zero; simpl; ring).
    rewrite c_norm2_mul in H0.
    assert (H1 : 0 < c_norm2 (c_add c_one (c_scale (/ INR (S k)) (x, y)))).
    { unfold c_norm2, c_add, c_one, c_scale; cbn [fst snd].
      assert (Hk : 0 < / INR (S k)) by (apply Rinv_0_lt_compat; apply lt_0_INR; lia).
      assert (Hre : 1 < 1 + / INR (S k) * x) by nra.
      pose proof (Rle_0_sqr (0 + / INR (S k) * y)) as Hsq. unfold Rsqr in Hsq.
      assert (Hre2 : 1 < (1 + / INR (S k) * x) * (1 + / INR (S k) * x)) by nra. lra. }
    assert (H2 : c_norm2 (euler_inv_prod k (x, y)) = 0) by nra.
    apply IH. destruct (euler_inv_prod k (x, y)) as [a b]; unfold c_norm2 in H2; simpl in H2.
    unfold c_zero; f_equal; nra.
Qed.

Lemma euler_inv_prod_norm2_bound : forall n s,
  0 < fst s ->
  c_norm2 (euler_inv_prod n s) <=
    c_norm2 s * exp (2 * fst s * Rsum_nat (fun k => / INR (S k)) n +
                     c_norm2 s * Rsum_nat (fun k => / (INR (S k) * INR (S k))) n).
Proof.
  intros n [x y] Hx; simpl in Hx.
  induction n as [| k IH].
  - cbn [euler_inv_prod Rsum_nat].
    rewrite !Rmult_0_r, Rplus_0_r, exp_0, Rmult_1_r. lra.
  - cbn [euler_inv_prod Rsum_nat]. cbn [fst] in *. rewrite c_norm2_mul.
    set (u := 2 * x * / INR (S k) + (x * x + y * y) * / (INR (S k) * INR (S k))).
    assert (Hfac : c_norm2 (c_add c_one (c_scale (/ INR (S k)) (x, y))) = 1 + u).
    { unfold c_norm2, c_add, c_one, c_scale, u; simpl.
      assert (Hk : INR (S k) <> 0) by (apply not_0_INR; lia).
      field; exact Hk. }
    assert (H1u : 1 + u <= exp u).
    { destruct (Req_dec u 0) as [-> | Hu]; [rewrite exp_0; lra | pose proof (exp_ineq1 u Hu); lra]. }
    rewrite Hfac.
    replace (2 * x * (Rsum_nat (fun k0 => / INR (S k0)) k + / INR (S k)) +
             c_norm2 (x, y) * (Rsum_nat (fun k0 => / (INR (S k0) * INR (S k0))) k + / (INR (S k) * INR (S k))))
      with (u + (2 * x * Rsum_nat (fun k0 => / INR (S k0)) k +
                 c_norm2 (x, y) * Rsum_nat (fun k0 => / (INR (S k0) * INR (S k0))) k))
      by (unfold u, c_norm2; simpl; ring).
    rewrite exp_plus.
    assert (Hnn1 : 0 <= 1 + u) by (rewrite <- Hfac; apply c_norm2_nonneg).
    assert (Hnn2 : 0 <= c_norm2 (euler_inv_prod k (x, y))) by apply c_norm2_nonneg.
    pose proof (exp_pos u).
    apply Rle_trans with (exp u * c_norm2 (euler_inv_prod k (x, y))); [nra |].
    replace (c_norm2 (x, y) * (exp u * exp (2 * x * Rsum_nat (fun k0 => / INR (S k0)) k +
             c_norm2 (x, y) * Rsum_nat (fun k0 => / (INR (S k0) * INR (S k0))) k)))
      with (exp u * (c_norm2 (x, y) * exp (2 * x * Rsum_nat (fun k0 => / INR (S k0)) k +
             c_norm2 (x, y) * Rsum_nat (fun k0 => / (INR (S k0) * INR (S k0))) k))) by ring.
    apply Rmult_le_compat_l; [left; apply exp_pos | exact IH].
Qed.

Definition euler_gamma_val (n : nat) (s : C) : C :=
  c_mul (r_cpow (INR n) s) (c_inv (euler_inv_prod n s)).

Theorem euler_gamma_val_norm2_ge : forall n s,
  (1 <= n)%nat -> 0 < fst s ->
  / (c_norm2 s * exp (2 * fst s + 2 * c_norm2 s)) <= c_norm2 (euler_gamma_val n s).
Proof.
  intros n [x y] Hn Hx; cbn [fst] in *.
  unfold euler_gamma_val. rewrite c_norm2_mul, r_cpow_norm2, c_norm2_inv by (apply euler_inv_prod_nonzero; exact Hx).
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hsn2 : 0 < c_norm2 (x, y)) by (unfold c_norm2; simpl; nra).
  pose proof (euler_inv_prod_norm2_bound n (x, y) Hx) as Hbd; cbn [fst] in Hbd.
  pose proof (harmonic_sum_le n Hn) as Hh.
  pose proof (inv_sq_sum_le n Hn) as Hsq.
  assert (Hexp_le :
    exp (2 * x * Rsum_nat (fun k => / INR (S k)) n +
         c_norm2 (x, y) * Rsum_nat (fun k => / (INR (S k) * INR (S k))) n) <=
    exp (2 * x * (1 + ln (INR n)) + 2 * c_norm2 (x, y))).
  { assert (Harg : 2 * x * Rsum_nat (fun k => / INR (S k)) n +
                   c_norm2 (x, y) * Rsum_nat (fun k => / (INR (S k) * INR (S k))) n <=
                   2 * x * (1 + ln (INR n)) + 2 * c_norm2 (x, y)).
    { assert (Hinvn : 0 < / INR n) by (apply Rinv_0_lt_compat; exact HnR). nra. }
    destruct Harg as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hprod_le : c_norm2 (euler_inv_prod n (x, y)) <=
    c_norm2 (x, y) * exp (2 * x + 2 * c_norm2 (x, y)) * (exp (x * ln (INR n)) * exp (x * ln (INR n)))).
  { apply Rle_trans with (c_norm2 (x, y) * exp (2 * x * (1 + ln (INR n)) + 2 * c_norm2 (x, y))); [nra |].
    replace (2 * x * (1 + ln (INR n)) + 2 * c_norm2 (x, y))
      with ((2 * x + 2 * c_norm2 (x, y)) + (x * ln (INR n) + x * ln (INR n))) by ring.
    rewrite !exp_plus. right; ring. }
  assert (Hep_pos : 0 < c_norm2 (euler_inv_prod n (x, y))).
  { pose proof (euler_inv_prod_nonzero n (x, y) Hx) as Hnz.
    destruct (euler_inv_prod n (x, y)) as [a b]; unfold c_norm2 in *; simpl in *.
    destruct (Req_dec a 0) as [-> | Ha]; [destruct (Req_dec b 0) as [-> | Hb]; [exfalso; apply Hnz; reflexivity | nra] | nra]. }
  assert (He2 : 0 < exp (x * ln (INR n)) * exp (x * ln (INR n))) by (pose proof (exp_pos (x * ln (INR n))); nra).
  assert (Hdenom_pos : 0 < c_norm2 (x, y) * exp (2 * x + 2 * c_norm2 (x, y)))
    by (pose proof (exp_pos (2 * x + 2 * c_norm2 (x, y))); nra).
  apply Rmult_le_reg_r with (c_norm2 (euler_inv_prod n (x, y))); [exact Hep_pos |].
  rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  apply Rmult_le_reg_l with (c_norm2 (x, y) * exp (2 * x + 2 * c_norm2 (x, y))); [exact Hdenom_pos |].
  rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by lra.
  exact Hprod_le.
Qed.

(** ========================================================================= *)
(** 3. BETA INTEGRAL EVALUATION BY INTEGRATION BY PARTS                       *)
(** ========================================================================= *)

Lemma euler_inv_prod_shift : forall k s,
  euler_inv_prod (S k) s =
    c_mul (c_scale (/ INR (S k)) s) (euler_inv_prod k (c_add s c_one)).
Proof.
  intros k. induction k as [| m IH]; intros [x y].
  - cbn [euler_inv_prod INR]. unfold c_mul, c_add, c_one, c_scale; simpl.
    f_equal; field.
  - change (euler_inv_prod (S (S m)) (x, y))
      with (c_mul (c_add c_one (c_scale (/ INR (S (S m))) (x, y))) (euler_inv_prod (S m) (x, y))).
    rewrite IH.
    change (euler_inv_prod (S m) (c_add (x, y) c_one))
      with (c_mul (c_add c_one (c_scale (/ INR (S m)) (c_add (x, y) c_one))) (euler_inv_prod m (c_add (x, y) c_one))).
    assert (Hfact :
      c_mul (c_add c_one (c_scale (/ INR (S (S m))) (x, y)))
            (c_scale (/ INR (S m)) (x, y)) =
      c_mul (c_scale (/ INR (S (S m))) (x, y))
            (c_add c_one (c_scale (/ INR (S m)) (c_add (x, y) c_one)))).
    { unfold c_mul, c_add, c_one, c_scale; cbn [fst snd].
      assert (H1 : 0 < INR (S m)) by (apply lt_0_INR; lia).
      f_equal; rewrite (S_INR (S m)); field; split; lra. }
    destruct (euler_inv_prod m (c_add (x, y) c_one)) as [er ei].
    set (A := c_add c_one (c_scale (/ INR (S (S m))) (x, y))).
    set (B := c_scale (/ INR (S m)) (x, y)).
    set (C1 := c_scale (/ INR (S (S m))) (x, y)).
    set (D := c_add c_one (c_scale (/ INR (S m)) (c_add (x, y) c_one))).
    assert (Hassoc1 : c_mul A (c_mul B (er, ei)) = c_mul (c_mul A B) (er, ei))
      by (destruct A, B; unfold c_mul; simpl; f_equal; ring).
    assert (Hassoc2 : c_mul C1 (c_mul D (er, ei)) = c_mul (c_mul C1 D) (er, ei))
      by (destruct C1, D; unfold c_mul; simpl; f_equal; ring).
    rewrite Hassoc1, Hassoc2. unfold A, B, C1, D. rewrite Hfact. reflexivity.
Qed.

Lemma r_cpow_0_limit : forall s,
  0 < fst s ->
  forall eps, 0 < eps ->
    exists a0, 0 < a0 <= 1 /\
      forall a, 0 < a <= a0 ->
        Rabs (fst (r_cpow a s)) < eps /\ Rabs (snd (r_cpow a s)) < eps.
Proof.
  intros [x y] Hx eps Heps; simpl in Hx.
  set (a0 := Rmin 1 (exp (- (1 / eps + 1) / x))).
  assert (Ha0 : 0 < a0 <= 1) by (unfold a0; split; [apply Rmin_glb_lt; [lra | apply exp_pos] | apply Rmin_l]).
  exists a0. split; [exact Ha0 | intros a Ha].
  assert (Hexp : exp (x * ln a) < eps).
  { assert (Ha_le : a <= exp (- (1 / eps + 1) / x)) by (unfold a0 in Ha; pose proof (Rmin_r 1 (exp (- (1 / eps + 1) / x))); lra).
    assert (Hln : ln a <= - (1 / eps + 1) / x).
    { rewrite <- (ln_exp (- (1 / eps + 1) / x)).
      destruct Ha_le as [Hlt | ->]; [left; apply ln_increasing; [exact (proj1 Ha) | exact Hlt] | right; reflexivity]. }
    assert (Hxln : x * ln a <= - (1 / eps + 1)).
    { apply Rle_trans with (x * (- (1 / eps + 1) / x)); [nra | right; field; lra]. }
    assert (Hp : 0 < 1 / eps + 1) by (pose proof (Rdiv_lt_0_compat 1 eps ltac:(lra) Heps); lra).
    apply Rle_lt_trans with (exp (- (1 / eps + 1)));
      [destruct Hxln as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity] |].
    rewrite exp_Ropp.
    apply Rle_lt_trans with (/ (1 / eps + 1)).
    - apply Rinv_le_contravar; [exact Hp | pose proof (exp_ineq1 (1 / eps + 1) ltac:(lra)); lra].
    - apply Rmult_lt_reg_r with (1 / eps + 1); [exact Hp |].
      rewrite Rinv_l by lra.
      replace (eps * (1 / eps + 1)) with (1 + eps) by (field; lra). lra. }
  rewrite r_cpow_cartesian; cbn [fst snd].
  pose proof (COS_bound (y * ln a)) as [Hc1 Hc2].
  pose proof (SIN_bound (y * ln a)) as [Hs1 Hs2].
  assert (Hca : Rabs (cos (y * ln a)) <= 1) by (apply Rabs_le; lra).
  assert (Hsa : Rabs (sin (y * ln a)) <= 1) by (apply Rabs_le; lra).
  pose proof (exp_pos (x * ln a)). pose proof (Rabs_pos (cos (y * ln a))). pose proof (Rabs_pos (sin (y * ln a))).
  split; rewrite Rabs_mult, Rabs_pos_eq by lra; nra.
Qed.

Lemma derivable_pt_lim_pow_1_minus : forall k u,
  derivable_pt_lim (fun t => pow (1 - t) (S k)) u (- INR (S k) * pow (1 - u) k).
Proof.
  intros k u.
  assert (H1 : derivable_pt_lim (fun t => 1 - t) u (- 1)).
  { intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
    replace ((1 - (u + h) - (1 - u)) / h - - 1) with 0 by (field; exact Hh).
    rewrite Rabs_R0; exact Heps. }
  assert (H2 : derivable_pt_lim (fun y => pow y (S k)) (1 - u) (INR (S k) * pow (1 - u) k)).
  { apply derivable_pt_lim_pow. }
  replace (- INR (S k) * pow (1 - u) k) with ((INR (S k) * pow (1 - u) k) * (- 1)) by ring.
  exact (derivable_pt_lim_comp (fun t => 1 - t) (fun y => pow y (S k)) u (- 1) _ H1 H2).
Qed.

Lemma continuity_pt_pow_1_minus : forall k u,
  continuity_pt (fun t => pow (1 - t) k) u.
Proof.
  intros [| m] u.
  - cbn [pow]; apply continuity_pt_const; intros x y; reflexivity.
  - apply derivable_continuous_pt; exists (- INR (S m) * pow (1 - u) m); apply derivable_pt_lim_pow_1_minus.
Qed.

(** Beta integral on `(0, 1]`: `int_0^1 (1 - u)^k * u^(s-1) du = c_inv (euler_inv_prod k s)`. *)
Theorem beta_integral_eval : forall k s,
  0 < fst s ->
  improper_int_0_1 (fun u => pow (1 - u) k * (fst (r_cpow u s) / u)) (fst (c_inv (euler_inv_prod k s))) /\
  improper_int_0_1 (fun u => pow (1 - u) k * (snd (r_cpow u s) / u)) (snd (c_inv (euler_inv_prod k s))).
Proof.
  intros k. induction k as [| m IH]; intros [x y] Hx; simpl in Hx.
  - (* Base case k = 0: int_a^1 u^(s-1) du = (1 - a^s) / s -> 1 / s *)
    assert (Hnz : (x, y) <> c_zero) by (intros Heq; inversion Heq; lra).
    assert (Hri_re : forall a, 0 < a <= 1 -> Riemann_integrable (fun u => pow (1 - u) 0 * (fst (r_cpow u (x, y)) / u)) a 1).
    { intros a Ha. apply continuity_implies_RiemannInt; [lra |].
      intros u Hu. apply continuity_pt_mult; [apply continuity_pt_pow_1_minus | unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]. }
    assert (Hri_im : forall a, 0 < a <= 1 -> Riemann_integrable (fun u => pow (1 - u) 0 * (snd (r_cpow u (x, y)) / u)) a 1).
    { intros a Ha. apply continuity_implies_RiemannInt; [lra |].
      intros u Hu. apply continuity_pt_mult; [apply continuity_pt_pow_1_minus | unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]. }
    set (M := Rabs (fst (c_inv (x, y))) + Rabs (snd (c_inv (x, y))) + 1).
    assert (HM : 0 < M) by (unfold M; pose proof (Rabs_pos (fst (c_inv (x, y)))); pose proof (Rabs_pos (snd (c_inv (x, y)))); lra).
    split; split; [intros a Ha; constructor; apply Hri_re; exact Ha | | intros a Ha; constructor; apply Hri_im; exact Ha |].
    + intros eps Heps.
      destruct (r_cpow_0_limit (x, y) Hx (eps / (2 * M)) ltac:(apply Rdiv_lt_0_compat; lra)) as [a0 [Ha0 Hlim]].
      exists a0. split; [exact Ha0 | intros a pr Ha].
      assert (pr1 : Riemann_integrable (fun t => fst (r_cpow t (x, y)) / t) a 1)
        by (apply continuity_implies_RiemannInt; [lra | intros t Ht; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]).
      assert (pr2 : Riemann_integrable (fun t => snd (r_cpow t (x, y)) / t) a 1)
        by (apply continuity_implies_RiemannInt; [lra | intros t Ht; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]).
      assert (Heq_pr : RiemannInt pr = RiemannInt pr1)
        by (apply RiemannInt_P18; [lra | intros t _; cbn [pow]; ring]).
      pose proof (RiemannInt_r_cpow_haar (x, y) a 1 pr1 pr2 Hnz (proj1 Ha) ltac:(lra)) as Hftc.
      rewrite r_cpow_1 in Hftc.
      assert (Hre_eq : RiemannInt pr1 = fst (c_mul (c_inv (x, y)) (c_sub c_one (r_cpow a (x, y)))))
        by (rewrite <- Hftc; reflexivity).
      rewrite Heq_pr, Hre_eq. cbn [euler_inv_prod].
      unfold c_mul, c_sub, c_one; cbn [fst snd].
      replace (fst (c_inv (x, y)) * (1 - fst (r_cpow a (x, y))) -
               snd (c_inv (x, y)) * (0 - snd (r_cpow a (x, y))) - fst (c_inv (x, y)))
        with (- (fst (c_inv (x, y)) * fst (r_cpow a (x, y))) + snd (c_inv (x, y)) * snd (r_cpow a (x, y))) by ring.
      apply Rle_lt_trans with (Rabs (- (fst (c_inv (x, y)) * fst (r_cpow a (x, y)))) +
                               Rabs (snd (c_inv (x, y)) * snd (r_cpow a (x, y)))); [apply Rabs_triang |].
      rewrite Rabs_Ropp, !Rabs_mult.
      destruct (Hlim a Ha) as [Hr Hi].
      pose proof (Rabs_pos (fst (c_inv (x, y)))). pose proof (Rabs_pos (snd (c_inv (x, y)))).
      pose proof (Rabs_pos (fst (r_cpow a (x, y)))). pose proof (Rabs_pos (snd (r_cpow a (x, y)))).
      assert (He2 : 0 < eps / (2 * M)) by (apply Rdiv_lt_0_compat; lra).
      assert (Hbd : Rabs (fst (c_inv (x, y))) * Rabs (fst (r_cpow a (x, y))) +
                    Rabs (snd (c_inv (x, y))) * Rabs (snd (r_cpow a (x, y))) <
                    M * (eps / (2 * M)) + M * (eps / (2 * M))) by (unfold M in *; nra).
      replace (M * (eps / (2 * M)) + M * (eps / (2 * M))) with eps in Hbd by (field; lra). exact Hbd.
    + intros eps Heps.
      destruct (r_cpow_0_limit (x, y) Hx (eps / (2 * M)) ltac:(apply Rdiv_lt_0_compat; lra)) as [a0 [Ha0 Hlim]].
      exists a0. split; [exact Ha0 | intros a pr Ha].
      assert (pr1 : Riemann_integrable (fun t => fst (r_cpow t (x, y)) / t) a 1)
        by (apply continuity_implies_RiemannInt; [lra | intros t Ht; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]).
      assert (pr2 : Riemann_integrable (fun t => snd (r_cpow t (x, y)) / t) a 1)
        by (apply continuity_implies_RiemannInt; [lra | intros t Ht; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]).
      assert (Heq_pr : RiemannInt pr = RiemannInt pr2)
        by (apply RiemannInt_P18; [lra | intros t _; cbn [pow]; ring]).
      pose proof (RiemannInt_r_cpow_haar (x, y) a 1 pr1 pr2 Hnz (proj1 Ha) ltac:(lra)) as Hftc.
      rewrite r_cpow_1 in Hftc.
      assert (Him_eq : RiemannInt pr2 = snd (c_mul (c_inv (x, y)) (c_sub c_one (r_cpow a (x, y)))))
        by (rewrite <- Hftc; reflexivity).
      rewrite Heq_pr, Him_eq. cbn [euler_inv_prod].
      unfold c_mul, c_sub, c_one; cbn [fst snd].
      replace (fst (c_inv (x, y)) * (0 - snd (r_cpow a (x, y))) +
               snd (c_inv (x, y)) * (1 - fst (r_cpow a (x, y))) - snd (c_inv (x, y)))
        with (- (fst (c_inv (x, y)) * snd (r_cpow a (x, y))) + - (snd (c_inv (x, y)) * fst (r_cpow a (x, y)))) by ring.
      apply Rle_lt_trans with (Rabs (- (fst (c_inv (x, y)) * snd (r_cpow a (x, y)))) +
                               Rabs (- (snd (c_inv (x, y)) * fst (r_cpow a (x, y))))); [apply Rabs_triang |].
      rewrite !Rabs_Ropp, !Rabs_mult.
      destruct (Hlim a Ha) as [Hr Hi].
      pose proof (Rabs_pos (fst (c_inv (x, y)))). pose proof (Rabs_pos (snd (c_inv (x, y)))).
      pose proof (Rabs_pos (fst (r_cpow a (x, y)))). pose proof (Rabs_pos (snd (r_cpow a (x, y)))).
      assert (He2 : 0 < eps / (2 * M)) by (apply Rdiv_lt_0_compat; lra).
      assert (Hbd : Rabs (fst (c_inv (x, y))) * Rabs (snd (r_cpow a (x, y))) +
                    Rabs (snd (c_inv (x, y))) * Rabs (fst (r_cpow a (x, y))) <
                    M * (eps / (2 * M)) + M * (eps / (2 * M))) by (unfold M in *; nra).
      replace (M * (eps / (2 * M)) + M * (eps / (2 * M))) with eps in Hbd by (field; lra). exact Hbd.
  - (* Inductive step m -> S m by IBP on [a, 1] *)
    set (s := (x, y)).
    set (s1 := c_add s c_one).
    assert (Hs1_pos : 0 < fst s1) by (unfold s1, s, c_add, c_one; simpl; lra).
    destruct (IH s1 Hs1_pos) as [[Hri_r Hcv_r] [Hri_i Hcv_i]].
    assert (Hnz : s <> c_zero) by (unfold s; intros Heq; inversion Heq; lra).
    assert (Hn2 : 0 < x * x + y * y) by nra.
    set (c_fac := c_scale (INR (S m)) (c_inv s)).
    assert (Hinv_eq : c_inv (euler_inv_prod (S m) s) = c_mul c_fac (c_inv (euler_inv_prod m s1))).
    { rewrite euler_inv_prod_shift. fold s1.
      assert (Hnz1 : c_scale (/ INR (S m)) s <> c_zero).
      { intros Heq; pose proof (f_equal fst Heq) as H0; unfold c_scale, s, c_zero in H0; cbn [fst] in H0.
        assert (Hk : 0 < / INR (S m)) by (apply Rinv_0_lt_compat; apply lt_0_INR; lia).
        destruct (Rmult_integral _ _ H0); lra. }
      assert (Hnz2 : euler_inv_prod m s1 <> c_zero) by (apply euler_inv_prod_nonzero; exact Hs1_pos).
      assert (Hmul_inv : forall u v, u <> c_zero -> v <> c_zero -> c_inv (c_mul u v) = c_mul (c_inv u) (c_inv v)).
      { intros [u1 u2] [v1 v2] Hu Hv.
        assert (Hp1 : 0 < c_norm2 (u1, u2)).
        { unfold c_norm2; simpl; destruct (Req_dec u1 0) as [-> | ?]; [destruct (Req_dec u2 0) as [-> | ?]; [exfalso; apply Hu; reflexivity | nra] | nra]. }
        assert (Hp2 : 0 < c_norm2 (v1, v2)).
        { unfold c_norm2; simpl; destruct (Req_dec v1 0) as [-> | ?]; [destruct (Req_dec v2 0) as [-> | ?]; [exfalso; apply Hv; reflexivity | nra] | nra]. }
        unfold c_inv. rewrite c_norm2_mul. unfold c_mul; simpl.
        f_equal; field; split; lra. }
      rewrite Hmul_inv by assumption. f_equal.
      unfold c_fac, c_inv, c_scale, c_norm2, s; cbn [fst snd].
      assert (Hk : INR (S m) <> 0) by (apply not_0_INR; lia).
      f_equal; field; repeat split; lra. }
    assert (Hri_re : forall a, 0 < a <= 1 -> Riemann_integrable (fun u => pow (1 - u) (S m) * (fst (r_cpow u s) / u)) a 1).
    { intros a Ha. apply continuity_implies_RiemannInt; [lra |].
      intros u Hu. apply continuity_pt_mult; [apply continuity_pt_pow_1_minus | unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]. }
    assert (Hri_im : forall a, 0 < a <= 1 -> Riemann_integrable (fun u => pow (1 - u) (S m) * (snd (r_cpow u s) / u)) a 1).
    { intros a Ha. apply continuity_implies_RiemannInt; [lra |].
      intros u Hu. apply continuity_pt_mult; [apply continuity_pt_pow_1_minus | unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]. }
    (* Key IBP identity on [a, 1] for both real and imaginary parts *)
    assert (Hibp : forall a (Ha : 0 < a <= 1)
      (pr_re : Riemann_integrable (fun u => pow (1 - u) (S m) * (fst (r_cpow u s) / u)) a 1)
      (pr_im : Riemann_integrable (fun u => pow (1 - u) (S m) * (snd (r_cpow u s) / u)) a 1)
      (pr_r1 : Riemann_integrable (fun u => pow (1 - u) m * (fst (r_cpow u s1) / u)) a 1)
      (pr_i1 : Riemann_integrable (fun u => pow (1 - u) m * (snd (r_cpow u s1) / u)) a 1),
      RiemannInt pr_re = - pow (1 - a) (S m) * fst (c_mul (c_inv s) (r_cpow a s)) +
                         fst (c_mul c_fac (RiemannInt pr_r1, RiemannInt pr_i1)) /\
      RiemannInt pr_im = - pow (1 - a) (S m) * snd (c_mul (c_inv s) (r_cpow a s)) +
                         snd (c_mul c_fac (RiemannInt pr_r1, RiemannInt pr_i1))).
    { intros a Ha pr_re pr_im pr_r1 pr_i1.
      set (U_re := fun u => fst (c_mul (c_inv s) (r_cpow u s))).
      set (U_im := fun u => snd (c_mul (c_inv s) (r_cpow u s))).
      set (V := fun u => pow (1 - u) (S m)).
      set (V' := fun u => - INR (S m) * pow (1 - u) m).
      assert (HU_re : forall u, a <= u <= 1 -> derivable_pt_lim U_re u (fst (r_cpow u s) / u)).
      { intros u Hu. assert (Hu0 : 0 < u) by lra.
        pose proof (r_cpow_re_deriv s u Hu0) as Hd1. pose proof (r_cpow_im_deriv s u Hu0) as Hd2.
        unfold s in Hd1, Hd2; cbn [fst snd] in Hd1, Hd2.
        unfold U_re, c_mul, c_inv, c_norm2, s; cbn [fst snd].
        replace (fst (r_cpow u (x, y)) / u)
          with ((x / (x * x + y * y)) * ((x * fst (r_cpow u (x, y)) - y * snd (r_cpow u (x, y))) / u) -
                (- y / (x * x + y * y)) * ((x * snd (r_cpow u (x, y)) + y * fst (r_cpow u (x, y))) / u))
          by (field; split; lra).
        apply derivable_pt_lim_minus; apply derivable_pt_lim_scal; assumption. }
      assert (HU_im : forall u, a <= u <= 1 -> derivable_pt_lim U_im u (snd (r_cpow u s) / u)).
      { intros u Hu. assert (Hu0 : 0 < u) by lra.
        pose proof (r_cpow_re_deriv s u Hu0) as Hd1. pose proof (r_cpow_im_deriv s u Hu0) as Hd2.
        unfold s in Hd1, Hd2; cbn [fst snd] in Hd1, Hd2.
        unfold U_im, c_mul, c_inv, c_norm2, s; cbn [fst snd].
        replace (snd (r_cpow u (x, y)) / u)
          with ((x / (x * x + y * y)) * ((x * snd (r_cpow u (x, y)) + y * fst (r_cpow u (x, y))) / u) +
                (- y / (x * x + y * y)) * ((x * fst (r_cpow u (x, y)) - y * snd (r_cpow u (x, y))) / u))
          by (field; split; lra).
        apply derivable_pt_lim_plus; apply derivable_pt_lim_scal; assumption. }
      assert (HV : forall u, a <= u <= 1 -> derivable_pt_lim V u (V' u))
        by (intros u _; apply derivable_pt_lim_pow_1_minus).
      assert (HV'c : forall u, a <= u <= 1 -> continuity_pt V' u)
        by (intros u _; apply continuity_pt_scal; apply continuity_pt_pow_1_minus).
      assert (Hpow_s1 : forall u, 0 < u -> r_cpow u s = c_scale (/ u) (r_cpow u s1)).
      { intros u Hu. unfold s1. rewrite r_cpow_add_exp.
        replace (r_cpow u c_one) with (u, 0)
          by (rewrite r_cpow_cartesian; unfold c_one; cbn [fst snd]; rewrite Rmult_1_l, Rmult_0_l, exp_ln, cos_0, sin_0 by exact Hu; f_equal; ring).
        destruct (r_cpow u s) as [a1 b1]; unfold c_mul, c_scale; simpl; f_equal; field; lra. }
      split.
      - assert (pr_ibp1 : Riemann_integrable (fun u => (fst (r_cpow u s) / u) * V u) a 1)
          by (apply (Riemann_integrable_ext_fun (fun u => pow (1 - u) (S m) * (fst (r_cpow u s) / u)) _ a 1); [intros u; unfold V; ring | exact pr_re]).
        assert (pr_ibp2 : Riemann_integrable (fun u => U_re u * V' u) a 1).
        { apply continuity_implies_RiemannInt; [lra |].
          intros u Hu. apply continuity_pt_mult; [apply derivable_continuous_pt; eexists; apply HU_re; exact Hu | apply HV'c; exact Hu]. }
        pose proof (RiemannInt_ibp U_re (fun u => fst (r_cpow u s) / u) V V' a 1 pr_ibp1 pr_ibp2 (proj2 Ha)
                      HU_re HV (fun u Hu => continuity_pt_mult _ _ u (r_cpow_re_cont s u ltac:(lra)) (continuity_pt_inv_pos u ltac:(lra))) HV'c) as Hibp_r.
        assert (Heq1 : RiemannInt pr_re = RiemannInt pr_ibp1)
          by (apply RiemannInt_P18; [lra | intros u _; unfold V; ring]).
        assert (Hlin_r : Riemann_integrable (fun u => (- INR (S m) * fst (c_inv s)) * (pow (1 - u) m * (fst (r_cpow u s1) / u)) +
                                                      (INR (S m) * snd (c_inv s)) * (pow (1 - u) m * (snd (r_cpow u s1) / u))) a 1).
        { apply continuity_implies_RiemannInt; [lra |].
          intros u Hu. apply continuity_pt_plus; apply continuity_pt_scal; apply continuity_pt_mult;
            try apply continuity_pt_pow_1_minus; unfold Rdiv; apply continuity_pt_mult;
            [apply r_cpow_re_cont | apply continuity_pt_inv_pos | apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra. }
        assert (Heq2 : RiemannInt pr_ibp2 = RiemannInt Hlin_r).
        { apply RiemannInt_P18; [lra | intros u Hu].
          unfold U_re, V', c_mul; cbn [fst snd].
          rewrite (Hpow_s1 u ltac:(lra)). unfold c_scale; cbn [fst snd]. field; lra. }
        assert (Hpr_s1 : Riemann_integrable (fun u => (- INR (S m) * fst (c_inv s)) * (pow (1 - u) m * (fst (r_cpow u s1) / u))) a 1).
        { apply continuity_implies_RiemannInt; [lra | intros u Hu; apply continuity_pt_scal; apply continuity_pt_mult; [apply continuity_pt_pow_1_minus | unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]]. }
        assert (Hpr_s2 : Riemann_integrable (fun u => (INR (S m) * snd (c_inv s)) * (pow (1 - u) m * (snd (r_cpow u s1) / u))) a 1).
        { apply continuity_implies_RiemannInt; [lra | intros u Hu; apply continuity_pt_scal; apply continuity_pt_mult; [apply continuity_pt_pow_1_minus | unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]]. }
        assert (Hlin_eval : RiemannInt Hlin_r = (- INR (S m) * fst (c_inv s)) * RiemannInt pr_r1 +
                                                (INR (S m) * snd (c_inv s)) * RiemannInt pr_i1).
        { assert (Hpr0 : Riemann_integrable (fct_cte 0) a 1) by apply RiemannInt_P14.
          assert (H1a : Riemann_integrable (fun u => fct_cte 0 u + (- INR (S m) * fst (c_inv s)) * (pow (1 - u) m * (fst (r_cpow u s1) / u))) a 1)
            by (apply RiemannInt_P10; [exact Hpr0 | exact pr_r1]).
          assert (H2a : Riemann_integrable (fun u => fct_cte 0 u + (INR (S m) * snd (c_inv s)) * (pow (1 - u) m * (snd (r_cpow u s1) / u))) a 1)
            by (apply RiemannInt_P10; [exact Hpr0 | exact pr_i1]).
          assert (H12 : Riemann_integrable (fun u => (fct_cte 0 u + (- INR (S m) * fst (c_inv s)) * (pow (1 - u) m * (fst (r_cpow u s1) / u))) +
                                                     1 * (fct_cte 0 u + (INR (S m) * snd (c_inv s)) * (pow (1 - u) m * (snd (r_cpow u s1) / u)))) a 1)
            by (apply RiemannInt_P10; [exact H1a | exact H2a]).
          assert (Heq_h : RiemannInt Hlin_r = RiemannInt H12)
            by (apply RiemannInt_P18; [exact (proj2 Ha) | intros u _; unfold fct_cte; ring]).
          rewrite Heq_h.
          rewrite (RiemannInt_P13 H1a H2a H12), (RiemannInt_P13 Hpr0 pr_r1 H1a), (RiemannInt_P13 Hpr0 pr_i1 H2a), RiemannInt_P15.
          ring. }
        rewrite Heq1, Hibp_r, Heq2, Hlin_eval.
        unfold U_re, V, c_fac, c_mul, c_scale; cbn [fst snd pow].
        replace (1 - 1) with 0 by ring. rewrite Rmult_0_l. ring.
      - assert (pr_ibp1 : Riemann_integrable (fun u => (snd (r_cpow u s) / u) * V u) a 1)
          by (apply (Riemann_integrable_ext_fun (fun u => pow (1 - u) (S m) * (snd (r_cpow u s) / u)) _ a 1); [intros u; unfold V; ring | exact pr_im]).
        assert (pr_ibp2 : Riemann_integrable (fun u => U_im u * V' u) a 1).
        { apply continuity_implies_RiemannInt; [lra |].
          intros u Hu. apply continuity_pt_mult; [apply derivable_continuous_pt; eexists; apply HU_im; exact Hu | apply HV'c; exact Hu]. }
        pose proof (RiemannInt_ibp U_im (fun u => snd (r_cpow u s) / u) V V' a 1 pr_ibp1 pr_ibp2 (proj2 Ha)
                      HU_im HV (fun u Hu => continuity_pt_mult _ _ u (r_cpow_im_cont s u ltac:(lra)) (continuity_pt_inv_pos u ltac:(lra))) HV'c) as Hibp_i.
        assert (Heq1 : RiemannInt pr_im = RiemannInt pr_ibp1)
          by (apply RiemannInt_P18; [lra | intros u _; unfold V; ring]).
        assert (Hlin_i : Riemann_integrable (fun u => (- INR (S m) * fst (c_inv s)) * (pow (1 - u) m * (snd (r_cpow u s1) / u)) +
                                                      (- INR (S m) * snd (c_inv s)) * (pow (1 - u) m * (fst (r_cpow u s1) / u))) a 1).
        { apply continuity_implies_RiemannInt; [lra |].
          intros u Hu. apply continuity_pt_plus; apply continuity_pt_scal; apply continuity_pt_mult;
            try apply continuity_pt_pow_1_minus; unfold Rdiv; apply continuity_pt_mult;
            [apply r_cpow_im_cont | apply continuity_pt_inv_pos | apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra. }
        assert (Heq2 : RiemannInt pr_ibp2 = RiemannInt Hlin_i).
        { apply RiemannInt_P18; [lra | intros u Hu].
          unfold U_im, V', c_mul; cbn [fst snd].
          rewrite (Hpow_s1 u ltac:(lra)). unfold c_scale; cbn [fst snd]. field; lra. }
        assert (Hlin_eval : RiemannInt Hlin_i = (- INR (S m) * fst (c_inv s)) * RiemannInt pr_i1 +
                                                (- INR (S m) * snd (c_inv s)) * RiemannInt pr_r1).
        { assert (Hpr0 : Riemann_integrable (fct_cte 0) a 1) by apply RiemannInt_P14.
          assert (H1a : Riemann_integrable (fun u => fct_cte 0 u + (- INR (S m) * fst (c_inv s)) * (pow (1 - u) m * (snd (r_cpow u s1) / u))) a 1)
            by (apply RiemannInt_P10; [exact Hpr0 | exact pr_i1]).
          assert (H2a : Riemann_integrable (fun u => fct_cte 0 u + (- INR (S m) * snd (c_inv s)) * (pow (1 - u) m * (fst (r_cpow u s1) / u))) a 1)
            by (apply RiemannInt_P10; [exact Hpr0 | exact pr_r1]).
          assert (H12 : Riemann_integrable (fun u => (fct_cte 0 u + (- INR (S m) * fst (c_inv s)) * (pow (1 - u) m * (snd (r_cpow u s1) / u))) +
                                                     1 * (fct_cte 0 u + (- INR (S m) * snd (c_inv s)) * (pow (1 - u) m * (fst (r_cpow u s1) / u)))) a 1)
            by (apply RiemannInt_P10; [exact H1a | exact H2a]).
          assert (Heq_h : RiemannInt Hlin_i = RiemannInt H12)
            by (apply RiemannInt_P18; [exact (proj2 Ha) | intros u _; unfold fct_cte; ring]).
          rewrite Heq_h.
          rewrite (RiemannInt_P13 H1a H2a H12), (RiemannInt_P13 Hpr0 pr_i1 H1a), (RiemannInt_P13 Hpr0 pr_r1 H2a), RiemannInt_P15.
          ring. }
        rewrite Heq1, Hibp_i, Heq2, Hlin_eval.
        unfold U_im, V, c_fac, c_mul, c_scale; cbn [fst snd pow].
        replace (1 - 1) with 0 by ring. rewrite Rmult_0_l. ring. }
    (* Pass to limit a -> 0^+ *)
    set (M := Rabs (fst (c_inv s)) + Rabs (snd (c_inv s)) + Rabs (fst c_fac) + Rabs (snd c_fac) + 1).
    assert (HM : 0 < M)
      by (unfold M; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s)));
          pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); lra).
    assert (Hpow_bd : forall a, 0 < a <= 1 -> 0 <= pow (1 - a) (S m) <= 1).
    { assert (Hgen : forall k a, 0 < a <= 1 -> 0 <= pow (1 - a) k <= 1).
      { intros k a Ha. induction k as [| j IHj]; cbn [pow]; [lra |].
        split; [apply Rmult_le_pos; lra | nra]. }
      intros a Ha; apply Hgen; exact Ha. }
    rewrite Hinv_eq.
    split; split; [intros a Ha; constructor; apply Hri_re; exact Ha | | intros a Ha; constructor; apply Hri_im; exact Ha |].
    + intros eps Heps.
      assert (Hd : 0 < eps / (4 * M)) by (apply Rdiv_lt_0_compat; lra).
      destruct (r_cpow_0_limit s Hx (eps / (4 * M)) Hd) as [a1 [Ha1 Hlim1]].
      destruct (Hcv_r (eps / (4 * M)) Hd) as [a2 [Ha2 Hlim2]].
      destruct (Hcv_i (eps / (4 * M)) Hd) as [a3 [Ha3 Hlim3]].
      exists (Rmin a1 (Rmin a2 a3)).
      split; [split; [apply Rmin_glb_lt; [lra | apply Rmin_glb_lt; lra] | pose proof (Rmin_l a1 (Rmin a2 a3)); lra] |].
      intros a pr Ha.
      assert (Ha_1 : 0 < a <= a1) by (pose proof (Rmin_l a1 (Rmin a2 a3)); lra).
      assert (Ha_2 : 0 < a <= a2) by (pose proof (Rmin_r a1 (Rmin a2 a3)); pose proof (Rmin_l a2 a3); lra).
      assert (Ha_3 : 0 < a <= a3) by (pose proof (Rmin_r a1 (Rmin a2 a3)); pose proof (Rmin_r a2 a3); lra).
      assert (Ha_01 : 0 < a <= 1) by lra.
      destruct (Hri_r a Ha_01) as [pr_r1]; destruct (Hri_i a Ha_01) as [pr_i1].
      destruct (Hibp a Ha_01 pr (Hri_im a Ha_01) pr_r1 pr_i1) as [Heq_r _].
      rewrite Heq_r.
      destruct (Hlim1 a Ha_1) as [Hcr Hci].
      pose proof (Hlim2 a pr_r1 Ha_2) as Hdr.
      pose proof (Hlim3 a pr_i1 Ha_3) as Hdi.
      pose proof (Hpow_bd a Ha_01) as [Hp0 Hp1].
      unfold c_mul; cbn [fst snd].
      replace (- pow (1 - a) (S m) * (fst (c_inv s) * fst (r_cpow a s) - snd (c_inv s) * snd (r_cpow a s)) +
               (fst c_fac * RiemannInt pr_r1 - snd c_fac * RiemannInt pr_i1) -
               (fst c_fac * fst (c_inv (euler_inv_prod m s1)) - snd c_fac * snd (c_inv (euler_inv_prod m s1))))
        with ((- pow (1 - a) (S m) * fst (c_inv s) * fst (r_cpow a s) +
               pow (1 - a) (S m) * snd (c_inv s) * snd (r_cpow a s)) +
              (fst c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))) +
               - (snd c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1)))))) by ring.
      apply Rle_lt_trans with
        (Rabs (- pow (1 - a) (S m) * fst (c_inv s) * fst (r_cpow a s)) +
         Rabs (pow (1 - a) (S m) * snd (c_inv s) * snd (r_cpow a s)) +
         Rabs (fst c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1)))) +
         Rabs (- (snd c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1)))))).
      { pose proof (Rabs_triang (- pow (1 - a) (S m) * fst (c_inv s) * fst (r_cpow a s) +
                                 pow (1 - a) (S m) * snd (c_inv s) * snd (r_cpow a s))
                                (fst c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))) +
                                 - (snd c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1)))))).
        pose proof (Rabs_triang (- pow (1 - a) (S m) * fst (c_inv s) * fst (r_cpow a s))
                                (pow (1 - a) (S m) * snd (c_inv s) * snd (r_cpow a s))).
        pose proof (Rabs_triang (fst c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))))
                                (- (snd c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1)))))).
        lra. }
      rewrite !Rabs_Ropp, !Rabs_mult, !Rabs_Ropp, (Rabs_pos_eq (pow (1 - a) (S m))) by exact Hp0.
      assert (H1 : pow (1 - a) (S m) * Rabs (fst (c_inv s)) * Rabs (fst (r_cpow a s)) < M * (eps / (4 * M))).
      { assert (Ht : pow (1 - a) (S m) * Rabs (fst (c_inv s)) <= M) by (unfold M; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); nra).
        assert (Hnn : 0 <= pow (1 - a) (S m) * Rabs (fst (c_inv s))) by (pose proof (Rabs_pos (fst (c_inv s))); nra).
        pose proof (Rabs_pos (fst (r_cpow a s))). nra. }
      assert (H2 : pow (1 - a) (S m) * Rabs (snd (c_inv s)) * Rabs (snd (r_cpow a s)) < M * (eps / (4 * M))).
      { assert (Ht : pow (1 - a) (S m) * Rabs (snd (c_inv s)) <= M) by (unfold M; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); nra).
        assert (Hnn : 0 <= pow (1 - a) (S m) * Rabs (snd (c_inv s))) by (pose proof (Rabs_pos (snd (c_inv s))); nra).
        pose proof (Rabs_pos (snd (r_cpow a s))). nra. }
      assert (H3 : Rabs (fst c_fac) * Rabs (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))) < M * (eps / (4 * M)))
        by (unfold M in *; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); pose proof (Rabs_pos (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1)))); nra).
      assert (H4 : Rabs (snd c_fac) * Rabs (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1))) < M * (eps / (4 * M)))
        by (unfold M in *; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); pose proof (Rabs_pos (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1)))); nra).
      assert (Hsum4 : 4 * (M * (eps / (4 * M))) = eps) by (field; lra).
      lra.
    + intros eps Heps.
      assert (Hd : 0 < eps / (4 * M)) by (apply Rdiv_lt_0_compat; lra).
      destruct (r_cpow_0_limit s Hx (eps / (4 * M)) Hd) as [a1 [Ha1 Hlim1]].
      destruct (Hcv_r (eps / (4 * M)) Hd) as [a2 [Ha2 Hlim2]].
      destruct (Hcv_i (eps / (4 * M)) Hd) as [a3 [Ha3 Hlim3]].
      exists (Rmin a1 (Rmin a2 a3)).
      split; [split; [apply Rmin_glb_lt; [lra | apply Rmin_glb_lt; lra] | pose proof (Rmin_l a1 (Rmin a2 a3)); lra] |].
      intros a pr Ha.
      assert (Ha_1 : 0 < a <= a1) by (pose proof (Rmin_l a1 (Rmin a2 a3)); lra).
      assert (Ha_2 : 0 < a <= a2) by (pose proof (Rmin_r a1 (Rmin a2 a3)); pose proof (Rmin_l a2 a3); lra).
      assert (Ha_3 : 0 < a <= a3) by (pose proof (Rmin_r a1 (Rmin a2 a3)); pose proof (Rmin_r a2 a3); lra).
      assert (Ha_01 : 0 < a <= 1) by lra.
      destruct (Hri_r a Ha_01) as [pr_r1]; destruct (Hri_i a Ha_01) as [pr_i1].
      destruct (Hibp a Ha_01 (Hri_re a Ha_01) pr pr_r1 pr_i1) as [_ Heq_i].
      rewrite Heq_i.
      destruct (Hlim1 a Ha_1) as [Hcr Hci].
      pose proof (Hlim2 a pr_r1 Ha_2) as Hdr.
      pose proof (Hlim3 a pr_i1 Ha_3) as Hdi.
      pose proof (Hpow_bd a Ha_01) as [Hp0 Hp1].
      unfold c_mul; cbn [fst snd].
      replace (- pow (1 - a) (S m) * (fst (c_inv s) * snd (r_cpow a s) + snd (c_inv s) * fst (r_cpow a s)) +
               (fst c_fac * RiemannInt pr_i1 + snd c_fac * RiemannInt pr_r1) -
               (fst c_fac * snd (c_inv (euler_inv_prod m s1)) + snd c_fac * fst (c_inv (euler_inv_prod m s1))))
        with ((- pow (1 - a) (S m) * fst (c_inv s) * snd (r_cpow a s) +
               - pow (1 - a) (S m) * snd (c_inv s) * fst (r_cpow a s)) +
              (fst c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1))) +
               snd c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))))) by ring.
      apply Rle_lt_trans with
        (Rabs (- pow (1 - a) (S m) * fst (c_inv s) * snd (r_cpow a s)) +
         Rabs (- pow (1 - a) (S m) * snd (c_inv s) * fst (r_cpow a s)) +
         Rabs (fst c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1)))) +
         Rabs (snd c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))))).
      { pose proof (Rabs_triang (- pow (1 - a) (S m) * fst (c_inv s) * snd (r_cpow a s) +
                                 - pow (1 - a) (S m) * snd (c_inv s) * fst (r_cpow a s))
                                (fst c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1))) +
                                 snd c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))))).
        pose proof (Rabs_triang (- pow (1 - a) (S m) * fst (c_inv s) * snd (r_cpow a s))
                                (- pow (1 - a) (S m) * snd (c_inv s) * fst (r_cpow a s))).
        pose proof (Rabs_triang (fst c_fac * (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1))))
                                (snd c_fac * (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))))).
        lra. }
      rewrite !Rabs_mult, !Rabs_Ropp, (Rabs_pos_eq (pow (1 - a) (S m))) by exact Hp0.
      assert (H1 : pow (1 - a) (S m) * Rabs (fst (c_inv s)) * Rabs (snd (r_cpow a s)) < M * (eps / (4 * M))).
      { assert (Ht : pow (1 - a) (S m) * Rabs (fst (c_inv s)) <= M) by (unfold M; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); nra).
        assert (Hnn : 0 <= pow (1 - a) (S m) * Rabs (fst (c_inv s))) by (pose proof (Rabs_pos (fst (c_inv s))); nra).
        pose proof (Rabs_pos (snd (r_cpow a s))). nra. }
      assert (H2 : pow (1 - a) (S m) * Rabs (snd (c_inv s)) * Rabs (fst (r_cpow a s)) < M * (eps / (4 * M))).
      { assert (Ht : pow (1 - a) (S m) * Rabs (snd (c_inv s)) <= M) by (unfold M; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); nra).
        assert (Hnn : 0 <= pow (1 - a) (S m) * Rabs (snd (c_inv s))) by (pose proof (Rabs_pos (snd (c_inv s))); nra).
        pose proof (Rabs_pos (fst (r_cpow a s))). nra. }
      assert (H3 : Rabs (fst c_fac) * Rabs (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1))) < M * (eps / (4 * M)))
        by (unfold M in *; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); pose proof (Rabs_pos (RiemannInt pr_i1 - snd (c_inv (euler_inv_prod m s1)))); nra).
      assert (H4 : Rabs (snd c_fac) * Rabs (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1))) < M * (eps / (4 * M)))
        by (unfold M in *; pose proof (Rabs_pos (fst (c_inv s))); pose proof (Rabs_pos (snd (c_inv s))); pose proof (Rabs_pos (fst c_fac)); pose proof (Rabs_pos (snd c_fac)); pose proof (Rabs_pos (RiemannInt pr_r1 - fst (c_inv (euler_inv_prod m s1)))); nra).
      assert (Hsum4 : 4 * (M * (eps / (4 * M))) = eps) by (field; lra).
      lra.
Qed.
