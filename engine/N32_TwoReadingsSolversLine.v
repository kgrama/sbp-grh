(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N32_TwoReadingsSolversLine.v — Linear & Non-Linear Dual-Reading Solvers
 *   on the SBP Number Line.
 *
 *  Unifies:
 *    1. Linear Solver (Stueckelberg + Cutkosky + CF) on the offset/linear reading [off]:
 *       gauge-invariant Stueckelberg resolvent, Cutkosky optical positivity,
 *       Stieltjes/Jacobi CF positive-denominator resolvent ([gcf_q], [gcf_det_identity]),
 *       gauge-covariant iteration converging at exact geometric rate [mu^2] per step.
 *    2. Non-Linear Solver (Rebase Integral + Cutkosky + CF) on the geometric reading [geo]:
 *       exact [log(1 + exp u)] Riemann-integral identity via [rebase_log_integral_exact],
 *       Cutkosky two-branch splitting, scale-covariant fixed-point solver solving the
 *       Riccati equation [X * (1 + X / C) = B], and unconditional global [1/2]-contraction
 *       proved via [MVT_cor2].
 *    3. Unified Two-Readings Solver Duality theorem on the SBP number line.
 *
 *  Pure 1D N-series layer (ZERO [P00H+]/[P01+]/[P1xx]/[P2xx] imports,
 *  zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]). Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Lra Lia MVT RiemannInt.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        N01_SignMirrorLine N05a_ContinuousCore N06_RebaseLine
                        N09b_RiemannCalculusLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine N27_RebaseIntegralLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. LINEAR SOLVER: STUECKELBERG + CUTKOSKY + CF ON THE OFFSET READING      *)
(** ========================================================================= *)

Definition stueckelberg_inv_field (x phi m : R) : R := x - phi / m.

Theorem stueckelberg_gauge_invariant : forall x phi m lam,
  m <> 0 ->
  stueckelberg_inv_field (x + lam) (phi + m * lam) m = stueckelberg_inv_field x phi m.
Proof.
  intros x phi m lam Hm. unfold stueckelberg_inv_field. field. exact Hm.
Qed.

Definition stueckelberg_resolvent (s m2 xi : R) : R :=
  / (s - m2) - / (s - xi * m2).

Theorem stueckelberg_resolvent_uv_cancel : forall s m2 xi,
  s - m2 <> 0 -> s - xi * m2 <> 0 ->
  stueckelberg_resolvent s m2 xi = (1 - xi) * m2 / ((s - m2) * (s - xi * m2)).
Proof.
  intros s m2 xi H1 H2. unfold stueckelberg_resolvent. field. split; assumption.
Qed.

Definition cutkosky_disc (s m2 gamma : R) : R :=
  2 * gamma / ((s - m2) * (s - m2) + gamma * gamma).

Theorem cutkosky_optical_unitarity : forall s m2 gamma,
  0 < gamma ->
  0 < cutkosky_disc s m2 gamma /\
  cutkosky_disc s m2 gamma = 2 * gamma * (/ ((s - m2) * (s - m2) + gamma * gamma)).
Proof.
  intros s m2 gamma Hg. unfold cutkosky_disc.
  assert (Hden : 0 < (s - m2) * (s - m2) + gamma * gamma)
    by (change ((s - m2) * (s - m2)) with (Rsqr (s - m2));
        apply Rplus_le_lt_0_compat; [apply Rle_0_sqr | apply Rmult_lt_0_compat; exact Hg]).
  split; [apply Rdiv_lt_0_compat; lra | unfold Rdiv; reflexivity].
Qed.

Definition cutkosky_threshold (s sth gamma : R) : R :=
  if Rle_dec sth s then cutkosky_disc s sth gamma else 0.

Theorem cutkosky_threshold_nonneg : forall s sth gamma,
  0 < gamma -> 0 <= cutkosky_threshold s sth gamma.
Proof.
  intros s sth gamma Hg. unfold cutkosky_threshold.
  destruct (Rle_dec sth s); [left; exact (proj1 (cutkosky_optical_unitarity s sth gamma Hg)) | lra].
Qed.

Theorem stueckelberg_cutkosky_cf_pos_denom : forall (a b : nat -> R) (k : nat),
  (forall j, (1 <= j)%nat -> 0 < a j) ->
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  0 < gcf_q a b k /\
  gcf_p a b (S k) * gcf_q a b k - gcf_p a b k * gcf_q a b (S k) =
    pow (- 1) k * Rprod_from1 a (S k).
Proof.
  intros a b k Ha Hb. split; [| apply gcf_det_identity].
  assert (Hpair : forall m, 0 < gcf_q a b m /\ 0 < gcf_q a b (S m)).
  { induction m as [| m IH].
    - cbn [gcf_q]. split; [lra | apply Hb; lia].
    - destruct IH as [Hm HSm]. split; [exact HSm |].
      change (gcf_q a b (S (S m))) with (b (S (S m)) * gcf_q a b (S m) + a (S (S m)) * gcf_q a b m).
      pose proof (Ha (S (S m)) ltac:(lia)); pose proof (Hb (S (S m)) ltac:(lia)); nra. }
  exact (proj1 (Hpair k)).
Qed.

Definition lin_solver_exact (mu m0 b : R) : R := (b + mu * m0) / (1 + mu).

Definition lin_solver_step (mu m0 b x : R) : R :=
  x + (1 - mu) * ((b - x) - mu * (x - m0)).

Fixpoint lin_solver_iter (k : nat) (mu m0 b x : R) : R :=
  match k with
  | O => x
  | S k' => lin_solver_iter k' mu m0 b (lin_solver_step mu m0 b x)
  end.

Theorem lin_solver_stueckelberg_decomp : forall mu m0 b,
  1 + mu <> 0 ->
  lin_solver_exact mu m0 b = m0 + (b - m0) / (1 + mu).
Proof.
  intros mu m0 b Hmu. unfold lin_solver_exact. field. exact Hmu.
Qed.

Theorem lin_solver_fixed_point : forall mu m0 b,
  1 + mu <> 0 ->
  lin_solver_step mu m0 b (lin_solver_exact mu m0 b) = lin_solver_exact mu m0 b.
Proof.
  intros mu m0 b Hmu. unfold lin_solver_step, lin_solver_exact. field. exact Hmu.
Qed.

Theorem lin_solver_gauge_covariant : forall mu m0 b x lam,
  lin_solver_step mu (m0 + lam) (b + lam) (x + lam) = lin_solver_step mu m0 b x + lam.
Proof.
  intros mu m0 b x lam. unfold lin_solver_step. ring.
Qed.

Theorem lin_solver_step_error : forall mu m0 b x,
  1 + mu <> 0 ->
  lin_solver_step mu m0 b x - lin_solver_exact mu m0 b =
    (mu * mu) * (x - lin_solver_exact mu m0 b).
Proof.
  intros mu m0 b x Hmu. unfold lin_solver_step, lin_solver_exact. field. exact Hmu.
Qed.

Theorem lin_solver_iter_error : forall k mu m0 b x0,
  1 + mu <> 0 ->
  lin_solver_iter k mu m0 b x0 - lin_solver_exact mu m0 b =
    (mu * mu) ^ k * (x0 - lin_solver_exact mu m0 b).
Proof.
  intros k mu m0 b x0 Hmu. revert x0. induction k as [| k' IH]; intro x0; simpl; [ring |].
  rewrite IH, lin_solver_step_error by exact Hmu. ring.
Qed.

Theorem lin_solver_off_reading : forall Q lnB mu m0 b x,
  0 < Q ->
  off Q lnB (lin_solver_step mu m0 b x) =
    lin_solver_step mu (off Q lnB m0) (off Q lnB b) (off Q lnB x).
Proof.
  intros Q lnB mu m0 b x HQ. unfold off, lin_solver_step. field. lra.
Qed.

(** ========================================================================= *)
(** 2. NON-LINEAR SOLVER: REBASE INTEGRAL + CUTKOSKY + CF ON GEOMETRIC READING*)
(** ========================================================================= *)

Definition nl_riccati_root (B C : R) : R :=
  (- 1 + sqrt (1 + 4 * B / C)) * C / 2.

Theorem nl_riccati_root_solves : forall B C,
  0 < B -> 0 < C ->
  let X := nl_riccati_root B C in
  0 < X /\ X * (1 + X / C) = B /\ X = B / (1 + X / C).
Proof.
  intros B C HB HC X.
  assert (H4BC : 0 < 4 * B / C) by (apply Rdiv_lt_0_compat; lra).
  assert (Hpos_s : 0 <= sqrt (1 + 4 * B / C)) by apply sqrt_pos.
  assert (Hsq : sqrt (1 + 4 * B / C) * sqrt (1 + 4 * B / C) = 1 + 4 * B / C)
    by (apply sqrt_sqrt; lra).
  assert (Hs1 : 1 < sqrt (1 + 4 * B / C)) by nra.
  assert (Hpos : 0 < X).
  { unfold X, nl_riccati_root. apply Rdiv_lt_0_compat; [nra | lra]. }
  assert (Heq : X * (1 + X / C) = B).
  { replace (X * (1 + X / C))
      with ((sqrt (1 + 4 * B / C) * sqrt (1 + 4 * B / C) - 1) * C / 4)
      by (unfold X, nl_riccati_root; field; lra).
    rewrite Hsq. field. lra. }
  split; [exact Hpos | split; [exact Heq |]].
  assert (HXC : 0 < X / C) by (apply Rdiv_lt_0_compat; lra).
  rewrite <- Heq. field. split; lra.
Qed.

Theorem nl_rebase_log1p_is_integral : forall u
  (pr : Riemann_integrable (fun t => / t) 1 (1 + exp u)),
  RiemannInt pr = ln (1 + exp u).
Proof.
  intros u pr. pose proof (exp_pos u) as He.
  rewrite (rebase_log_integral_exact 1 (1 + exp u) pr ltac:(lra) ltac:(lra)), ln_1. lra.
Qed.

Theorem nl_cutkosky_branch_split : forall g,
  ln (1 + exp (- g)) =
    if Rle_dec 0 g then ln (1 + exp (- g)) else (- g) + ln (1 + exp g).
Proof.
  intro g. destruct (Rle_dec 0 g); [reflexivity |].
  assert (Hex : 1 + exp (- g) = exp (- g) * (1 + exp g)).
  { rewrite Rmult_plus_distr_l, Rmult_1_r, <- exp_plus.
    replace (- g + g) with 0 by ring. rewrite exp_0. ring. }
  rewrite Hex, ln_mult, ln_exp; [reflexivity | apply exp_pos |].
  pose proof (exp_pos g); lra.
Qed.

Definition nl_solver_step (c b x : R) : R :=
  x + (b - ln (1 + exp (x - c)) - x) / 2.

Fixpoint nl_solver_iter (k : nat) (c b x : R) : R :=
  match k with
  | O => x
  | S k' => nl_solver_iter k' c b (nl_solver_step c b x)
  end.

Definition nl_solver_exact (c b : R) : R :=
  ln (nl_riccati_root (exp b) (exp c)).

Theorem nl_solver_fixed_point : forall c b,
  nl_solver_step c b (nl_solver_exact c b) = nl_solver_exact c b.
Proof.
  intros c b. unfold nl_solver_step, nl_solver_exact.
  set (X := nl_riccati_root (exp b) (exp c)).
  destruct (nl_riccati_root_solves (exp b) (exp c) (exp_pos b) (exp_pos c)) as [HX [Hric _]].
  fold X in HX, Hric.
  replace (exp (ln X - c)) with (X / exp c).
  - assert (Hsum : ln (1 + X / exp c) + ln X = b).
    { rewrite <- ln_mult by (pose proof (Rdiv_lt_0_compat X (exp c) HX (exp_pos c)); lra).
      rewrite Rmult_comm, Hric, ln_exp. reflexivity. }
    lra.
  - unfold Rminus. rewrite exp_plus, exp_Ropp, exp_ln by exact HX. reflexivity.
Qed.

Theorem nl_solver_rebase_covariant : forall c b x delta,
  nl_solver_step (c + delta) (b + delta) (x + delta) = nl_solver_step c b x + delta.
Proof.
  intros c b x delta. unfold nl_solver_step.
  replace (x + delta - (c + delta)) with (x - c) by ring. field.
Qed.

Lemma nl_solver_deriv : forall c b x,
  derivable_pt_lim (nl_solver_step c b) x (/ (2 * (1 + exp (x - c)))).
Proof.
  intros c b x.
  assert (He : 0 < exp (x - c)) by apply exp_pos.
  assert (Hlin : derivable_pt_lim (fun u => 1 * u + (- c)) x 1) by apply derivable_pt_lim_affine.
  assert (Hexp0 : derivable_pt_lim (fun u => exp (1 * u + (- c))) x (exp (1 * x + (- c)) * 1)).
  { apply (derivable_pt_lim_comp (fun u => 1 * u + (- c)) exp x 1 (exp (1 * x + (- c))));
      [exact Hlin | apply derivable_pt_lim_exp]. }
  assert (Hexp : derivable_pt_lim (fun u => exp (u - c)) x (exp (x - c))).
  { apply (derivable_pt_lim_ext_eq (fun u => exp (1 * u + (- c))) (fun u => exp (u - c)));
      [intro u; f_equal; ring |].
    replace (exp (1 * x + - c) * 1) with (exp (x - c)) in Hexp0
      by (replace (1 * x + - c) with (x - c) by ring; ring).
    exact Hexp0. }
  assert (H1p : derivable_pt_lim (fun u => 1 + exp (u - c)) x (0 + exp (x - c)))
    by (apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | exact Hexp]).
  assert (Hln : derivable_pt_lim (fun u => ln (1 + exp (u - c))) x
                                 ((/ (1 + exp (x - c))) * (0 + exp (x - c)))).
  { apply (derivable_pt_lim_comp (fun u => 1 + exp (u - c)) ln x (0 + exp (x - c)) (/ (1 + exp (x - c))));
      [exact H1p | apply derivable_pt_lim_ln; lra]. }
  assert (Hnum : derivable_pt_lim (fun u => b - ln (1 + exp (u - c)) - u) x
                                  (0 - (/ (1 + exp (x - c))) * (0 + exp (x - c)) - 1)).
  { apply derivable_pt_lim_minus; [apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | exact Hln]
                                  | apply derivable_pt_lim_id]. }
  assert (Hhalf : derivable_pt_lim (fun u => / 2 * (b - ln (1 + exp (u - c)) - u)) x
                                   (/ 2 * (0 - (/ (1 + exp (x - c))) * (0 + exp (x - c)) - 1)))
    by (apply derivable_pt_lim_scal; exact Hnum).
  assert (Hfull : derivable_pt_lim (fun u => u + / 2 * (b - ln (1 + exp (u - c)) - u)) x
                                   (1 + / 2 * (0 - (/ (1 + exp (x - c))) * (0 + exp (x - c)) - 1)))
    by (apply derivable_pt_lim_plus; [apply derivable_pt_lim_id | exact Hhalf]).
  apply (derivable_pt_lim_ext_eq (fun u => u + / 2 * (b - ln (1 + exp (u - c)) - u)) (nl_solver_step c b));
    [intro u; unfold nl_solver_step; field |].
  replace (1 + / 2 * (0 - / (1 + exp (x - c)) * (0 + exp (x - c)) - 1))
    with (/ (2 * (1 + exp (x - c)))) in Hfull by (field; lra).
  exact Hfull.
Qed.

Theorem nl_solver_global_contraction : forall c b x y,
  Rabs (nl_solver_step c b x - nl_solver_step c b y) <= (/ 2) * Rabs (x - y).
Proof.
  intros c b x y.
  assert (Hmvt : forall u v, u < v ->
    Rabs (nl_solver_step c b v - nl_solver_step c b u) <= (/ 2) * Rabs (v - u)).
  { intros u v Huv.
    destruct (MVT_cor2 (nl_solver_step c b) (fun z => / (2 * (1 + exp (z - c)))) u v Huv)
      as [z [Hz _]]; [intros z _; apply nl_solver_deriv |].
    rewrite Hz, Rabs_mult.
    assert (He : 0 < exp (z - c)) by apply exp_pos.
    assert (Hpos : 0 < / (2 * (1 + exp (z - c)))) by (apply Rinv_0_lt_compat; lra).
    assert (Hle : / (2 * (1 + exp (z - c))) <= / 2).
    { apply Rinv_le_contravar; lra. }
    rewrite Rabs_pos_eq by lra.
    apply Rmult_le_compat_r; [apply Rabs_pos | exact Hle]. }
  destruct (Rtotal_order x y) as [Hlt | [Heq | Hgt]].
  - rewrite Rabs_minus_sym, (Rabs_minus_sym x y). apply Hmvt; exact Hlt.
  - subst y. rewrite !Rminus_diag, !Rabs_R0. lra.
  - apply Hmvt; exact Hgt.
Qed.

Theorem nl_solver_iter_contract : forall k c b x0,
  Rabs (nl_solver_iter k c b x0 - nl_solver_exact c b) <=
    (/ 2) ^ k * Rabs (x0 - nl_solver_exact c b).
Proof.
  intros k c b x0. revert x0. induction k as [| k' IH]; intro x0; simpl; [lra |].
  eapply Rle_trans; [apply IH |].
  change ((/ 2) ^ S k') with (/ 2 * (/ 2) ^ k').
  rewrite <- (nl_solver_fixed_point c b) at 1.
  eapply Rle_trans.
  - apply Rmult_le_compat_l; [apply pow_le; lra | apply nl_solver_global_contraction].
  - right; ring.
Qed.

Lemma inv_pow2_lt_eps : forall eps, 0 < eps ->
  exists N : nat, forall k, (N <= k)%nat -> (/ 2) ^ k < eps.
Proof.
  intros eps Heps.
  assert (Hpow : forall n : nat, 1 + INR n <= 2 ^ n).
  { induction n as [| n' IH]; [simpl; lra |].
    change (2 ^ S n') with (2 * 2 ^ n'). rewrite S_INR.
    pose proof (pos_INR n'). lra. }
  assert (Hinv2 : forall n : nat, (/ 2) ^ n * 2 ^ n = 1).
  { induction n as [| n' IH]; simpl; [lra |].
    replace (/ 2 * (/ 2) ^ n' * (2 * 2 ^ n'))
      with ((/ 2 * 2) * ((/ 2) ^ n' * 2 ^ n')) by ring.
    rewrite IH; lra. }
  destruct (archimed (/ eps)) as [HN _].
  assert (Hpos_up : (0 <= up (/ eps))%Z).
  { apply le_IZR. assert (0 < / eps) by (apply Rinv_0_lt_compat; lra). lra. }
  exists (Z.to_nat (up (/ eps))). intros k Hk.
  assert (H2k : / eps < 2 ^ k).
  { pose proof (le_INR _ _ Hk) as Hle.
    rewrite INR_IZR_INZ, (Z2Nat.id _ Hpos_up) in Hle.
    specialize (Hpow k). lra. }
  assert (Hpos2 : 0 < 2 ^ k) by (apply pow_lt; lra).
  specialize (Hinv2 k).
  rewrite <- (Rmult_1_r ((/ 2) ^ k)), <- (Rinv_r (2 ^ k)) by lra.
  rewrite <- Rmult_assoc, Hinv2, Rmult_1_l.
  rewrite <- (Rinv_inv eps).
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat |]; lra | exact H2k].
Qed.

Theorem nl_solver_un_cv : forall c b x0,
  Un_cv (fun k => nl_solver_iter k c b x0) (nl_solver_exact c b).
Proof.
  intros c b x0 eps Heps.
  set (d := Rabs (x0 - nl_solver_exact c b)).
  assert (Hd : 0 <= d) by apply Rabs_pos.
  destruct (inv_pow2_lt_eps (eps / (1 + d))) as [N HN]; [apply Rdiv_lt_0_compat; lra |].
  exists N. intros k Hk. unfold R_dist.
  eapply Rle_lt_trans; [apply nl_solver_iter_contract |].
  fold d. specialize (HN k Hk).
  assert (Hmult : (/ 2) ^ k * d <= (eps / (1 + d)) * d)
    by (apply Rmult_le_compat_r; lra).
  assert (Hstrict : (eps / (1 + d)) * d < (eps / (1 + d)) * (1 + d))
    by (apply Rmult_lt_compat_l; [apply Rdiv_lt_0_compat |]; lra).
  replace ((eps / (1 + d)) * (1 + d)) with eps in Hstrict by (field; lra).
  lra.
Qed.

Theorem nl_solver_geo_reading : forall Q lnB c b,
  0 < Q -> 0 < lnB ->
  let X := geo Q lnB (Q / lnB * nl_solver_exact (off Q lnB c) (off Q lnB b)) in
  0 < X /\ X * (1 + X / geo Q lnB c) = geo Q lnB b.
Proof.
  intros Q lnB c b HQ HB X.
  assert (HXeq : X = nl_riccati_root (geo Q lnB b) (geo Q lnB c)).
  { unfold X, nl_solver_exact, geo, off.
    replace (lnB * (Q / lnB * ln (nl_riccati_root (exp (lnB * b / Q)) (exp (lnB * c / Q)))) / Q)
      with (ln (nl_riccati_root (exp (lnB * b / Q)) (exp (lnB * c / Q))))
      by (field; split; lra).
    apply exp_ln, (proj1 (nl_riccati_root_solves _ _ (exp_pos _) (exp_pos _))). }
  rewrite HXeq.
  destruct (nl_riccati_root_solves (geo Q lnB b) (geo Q lnB c) (exp_pos _) (exp_pos _)) as [H1 [H2 _]].
  split; assumption.
Qed.

(** ========================================================================= *)
(** 3. UNIFIED TWO-READINGS SOLVER DUALITY ON THE SBP NUMBER LINE             *)
(** ========================================================================= *)

Theorem two_readings_solvers_duality : forall Q lnB mu m0 b x0 c k gamma s sth,
  0 < Q -> 0 < lnB -> 1 + mu <> 0 -> 0 < gamma ->
  (* 1. Shared SBP number-line duality *)
  (forall da db, geo Q lnB (da + db) = geo Q lnB da * geo Q lnB db /\
                 off Q lnB (da + db) = off Q lnB da + off Q lnB db) /\
  1 + off Q lnB 0 = geo Q lnB 0 /\
  (forall d, 1 + off Q lnB d <= geo Q lnB d) /\
  (* 2. Linear Stueckelberg+Cutkosky+CF solver on offset reading *)
  off Q lnB (lin_solver_step mu m0 b x0) =
    lin_solver_step mu (off Q lnB m0) (off Q lnB b) (off Q lnB x0) /\
  lin_solver_iter k mu m0 b x0 - lin_solver_exact mu m0 b =
    (mu * mu) ^ k * (x0 - lin_solver_exact mu m0 b) /\
  0 <= cutkosky_threshold s sth gamma /\
  (* 3. Non-linear Rebase-Integral+Cutkosky+CF solver on geometric reading *)
  Rabs (nl_solver_iter k c b x0 - nl_solver_exact c b) <=
    (/ 2) ^ k * Rabs (x0 - nl_solver_exact c b) /\
  let X := geo Q lnB (Q / lnB * nl_solver_exact (off Q lnB c) (off Q lnB b)) in
  X * (1 + X / geo Q lnB c) = geo Q lnB b.
Proof.
  intros Q lnB mu m0 b x0 c k gamma s sth HQ HB Hmu Hg.
  split; [exact (one_op_two_readings Q lnB HQ) |].
  split; [exact (readings_agree_at_mirror Q lnB HQ) |].
  split; [exact (reading_gap_nonneg Q lnB) |].
  split; [exact (lin_solver_off_reading Q lnB mu m0 b x0 HQ) |].
  split; [exact (lin_solver_iter_error k mu m0 b x0 Hmu) |].
  split; [exact (cutkosky_threshold_nonneg s sth gamma Hg) |].
  split; [exact (nl_solver_iter_contract k c b x0) |].
  exact (proj2 (nl_solver_geo_reading Q lnB c b HQ HB)).
Qed.

(** 4. SELF-SWITCHING EULER-WALLIS / MOBIUS 2x2 MATRIX DFF                    *)

Definition rmat2_mobius (M : rmat2) (x : R) : R :=
  (rm11 M * x + rm12 M) / (rm21 M * x + rm22 M).

Theorem rmat2_mobius_mul : forall A B x,
  rm21 B * x + rm22 B <> 0 -> rm21 A * rmat2_mobius B x + rm22 A <> 0 ->
  rm21 (rmat2_mul A B) * x + rm22 (rmat2_mul A B) <> 0 ->
  rmat2_mobius A (rmat2_mobius B x) = rmat2_mobius (rmat2_mul A B) x.
Proof.
  intros [a11 a12 a21 a22] [b11 b12 b21 b22] x HB HA HAB.
  unfold rmat2_mobius, rmat2_mul in *; cbn [rm11 rm12 rm21 rm22] in *.
  field; repeat split; assumption.
Qed.

Definition mat2_lin_step (mu m0 b : R) : rmat2 :=
  mk_rmat2 (mu * mu) ((1 - mu) * (b + mu * m0)) 0 1.

Lemma mat2_lin_step_upper : forall mu m0 b, rm21 (mat2_lin_step mu m0 b) = 0.
Proof. reflexivity. Qed.

Lemma mat2_lin_step_mobius : forall mu m0 b x,
  rmat2_mobius (mat2_lin_step mu m0 b) x = lin_solver_step mu m0 b x.
Proof.
  intros mu m0 b x; unfold rmat2_mobius, mat2_lin_step, lin_solver_step;
    cbn [rm11 rm12 rm21 rm22]; field.
Qed.

Theorem rmat2_upper_closed : forall A B,
  rm21 A = 0 -> rm21 B = 0 -> rm21 (rmat2_mul A B) = 0.
Proof.
  intros [a11 a12 a21 a22] [b11 b12 b21 b22] HA HB;
    unfold rmat2_mul; cbn [rm21 rm22] in *; rewrite HA, HB; ring.
Qed.

Definition mat2_nl_step (B C : R) : rmat2 := mk_rmat2 0 B (/ C) 1.

Lemma mat2_nl_step_m21_pos : forall B C, 0 < C -> 0 < rm21 (mat2_nl_step B C).
Proof. intros B C HC. cbn [rm21 mat2_nl_step]. apply Rinv_0_lt_compat; exact HC. Qed.

Lemma mat2_nl_step_det : forall B C, rmat2_det (mat2_nl_step B C) = - B / C.
Proof. intros B C; unfold rmat2_det, mat2_nl_step, Rdiv; cbn [rm11 rm12 rm21 rm22]; ring. Qed.

Lemma mat2_nl_step_mobius : forall B C x,
  C <> 0 -> 1 + x / C <> 0 -> rmat2_mobius (mat2_nl_step B C) x = B / (1 + x / C).
Proof.
  intros B C x HC Hden; unfold rmat2_mobius, mat2_nl_step; cbn [rm11 rm12 rm21 rm22].
  field; split; [exact HC |]; intro H; apply Hden;
    replace (1 + x / C) with ((C + x) / C) by (field; exact HC);
    rewrite H; unfold Rdiv; rewrite Rmult_0_l; reflexivity.
Qed.

Theorem mat2_nl_step_fixed_point : forall B C,
  0 < B -> 0 < C ->
  rmat2_mobius (mat2_nl_step B C) (nl_riccati_root B C) = nl_riccati_root B C.
Proof.
  intros B C HB HC; destruct (nl_riccati_root_solves B C HB HC) as [Hp [_ Hfix]].
  assert (0 < 1 + nl_riccati_root B C / C) by (apply Rplus_lt_0_compat; [lra | apply Rdiv_lt_0_compat; lra]).
  rewrite mat2_nl_step_mobius by lra; symmetry; exact Hfix.
Qed.

Definition mat2_dff_step_mat (s sth mu m0 b B C : R) : rmat2 :=
  if Rle_dec sth s then mat2_nl_step B C else mat2_lin_step mu m0 b.

Theorem mat2_dff_self_switch : forall Q lnB s sth mu m0 b B C x,
  0 < Q -> 0 < B -> 0 < C -> 0 <= x ->
  let M := mat2_dff_step_mat s sth mu m0 b B C in
  (s < sth ->
    rm21 M = 0 /\
    off Q lnB (rmat2_mobius M x) =
      lin_solver_step mu (off Q lnB m0) (off Q lnB b) (off Q lnB x)) /\
  (sth <= s ->
    0 < rm21 M /\
    rmat2_mobius M x = B / (1 + x / C) /\
    rmat2_mobius M (nl_riccati_root B C) = nl_riccati_root B C).
Proof.
  intros Q lnB s sth mu m0 b B C x HQ HB HC Hx M; split; intro Hs.
  - unfold M, mat2_dff_step_mat; destruct (Rle_dec sth s); [lra |].
    split; [apply mat2_lin_step_upper | rewrite mat2_lin_step_mobius; apply lin_solver_off_reading; exact HQ].
  - unfold M, mat2_dff_step_mat; destruct (Rle_dec sth s); [| lra].
    assert (0 <= x * / C) by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
    assert (0 < 1 + x / C) by (unfold Rdiv; lra).
    split; [apply mat2_nl_step_m21_pos; exact HC | split; [apply mat2_nl_step_mobius; lra | apply mat2_nl_step_fixed_point; assumption]].
Qed.
