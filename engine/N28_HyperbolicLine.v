(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N28_HyperbolicLine.v — Pure 1D SBP Hyperbolic Line.
 *
 *  Extends [N06_RebaseLine] + [N27_RebaseIntegralLine] + [N13a/b/c] with:
 *    1. Hyperbolic functions ([sbp_cosh], [sbp_sinh], [sbp_tanh], [sbp_artanh])
 *       and exact rebase mirror symmetry ([rebase_cosh], [rebase_sinh], [rebase_tanh]).
 *    2. Hyperbolic Lorentz boost group SO+(1,1) via [rmat2].
 *    3. Hyperbolic calculus, [artanh] integral [/ (1 - t^2)], and Cayley rapidity.
 *    4. Lambert [tanh] continued fraction convergence from [N13c.ram_exp_mobius],
 *       Euler-Wallis determinant, and Pell hyperbola Kuttaka coprimality.
 *
 *  Strictly 1D N-series layer (ZERO P00H+ / P01+ / P85+ / P87+ / P108+ / P200+ imports,
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import P00_NumberLine P00F_TwoReadings
                        N05a_ContinuousCore N06_RebaseLine
                        N09b_RiemannCalculusLine
                        N13_SignedCFLine N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine N13c_RamanujanExpPadeLine
                        N27_RebaseIntegralLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. HYPERBOLIC FUNCTIONS & REBASE MIRROR BRIDGE                            *)
(** ========================================================================= *)

Definition sbp_cosh (x : R) : R := (exp x + exp (- x)) / 2.
Definition sbp_sinh (x : R) : R := (exp x - exp (- x)) / 2.
Definition sbp_tanh (x : R) : R := sbp_sinh x / sbp_cosh x.
Definition sbp_artanh (u : R) : R := / 2 * ln ((1 + u) / (1 - u)).

Lemma exp_neg_inv : forall x, exp (- x) = / exp x.
Proof. intro x. apply exp_Ropp. Qed.

Lemma sbp_cosh_pos : forall x, 1 <= sbp_cosh x.
Proof.
  intro x. unfold sbp_cosh.
  pose proof (exp_pos x) as Hex.
  rewrite exp_Ropp.
  apply (Rmult_le_reg_r (2 * exp x)); [lra |].
  replace ((exp x + / exp x) / 2 * (2 * exp x)) with (exp x * exp x + 1)
    by (field; lra).
  pose proof (Rle_0_sqr (exp x - 1)) as Hsq. unfold Rsqr in Hsq.
  lra.
Qed.

Theorem sbp_hyperbola_id : forall x,
  sbp_cosh x * sbp_cosh x - sbp_sinh x * sbp_sinh x = 1.
Proof.
  intro x. unfold sbp_cosh, sbp_sinh.
  replace (((exp x + exp (- x)) / 2) * ((exp x + exp (- x)) / 2) -
           ((exp x - exp (- x)) / 2) * ((exp x - exp (- x)) / 2))
    with (exp x * exp (- x)) by field.
  rewrite <- exp_plus. replace (x + - x) with 0 by ring. apply exp_0.
Qed.

Lemma sbp_cosh_opp : forall x, sbp_cosh (- x) = sbp_cosh x.
Proof.
  intro x. unfold sbp_cosh. rewrite Ropp_involutive. field.
Qed.

Lemma sbp_sinh_opp : forall x, sbp_sinh (- x) = - sbp_sinh x.
Proof.
  intro x. unfold sbp_sinh. rewrite Ropp_involutive. field.
Qed.

Lemma sbp_tanh_opp : forall x, sbp_tanh (- x) = - sbp_tanh x.
Proof.
  intro x. unfold sbp_tanh. rewrite sbp_sinh_opp, sbp_cosh_opp.
  pose proof (sbp_cosh_pos x); field; lra.
Qed.

Lemma sbp_tanh_bounds : forall x, -1 < sbp_tanh x /\ sbp_tanh x < 1.
Proof.
  intro x. unfold sbp_tanh.
  pose proof (sbp_cosh_pos x) as Hc.
  assert (Hp : 0 < sbp_cosh x + sbp_sinh x).
  { unfold sbp_cosh, sbp_sinh. replace ((exp x + exp (- x)) / 2 + (exp x - exp (- x)) / 2)
      with (exp x) by field. apply exp_pos. }
  assert (Hm : 0 < sbp_cosh x - sbp_sinh x).
  { unfold sbp_cosh, sbp_sinh. replace ((exp x + exp (- x)) / 2 - (exp x - exp (- x)) / 2)
      with (exp (- x)) by field. apply exp_pos. }
  split.
  - apply (Rmult_lt_reg_r (sbp_cosh x)); [lra |].
    replace (sbp_sinh x / sbp_cosh x * sbp_cosh x) with (sbp_sinh x) by (field; lra). lra.
  - apply (Rmult_lt_reg_r (sbp_cosh x)); [lra |].
    replace (sbp_sinh x / sbp_cosh x * sbp_cosh x) with (sbp_sinh x) by (field; lra). lra.
Qed.

Theorem sbp_cosh_add : forall x y,
  sbp_cosh (x + y) = sbp_cosh x * sbp_cosh y + sbp_sinh x * sbp_sinh y.
Proof.
  intros x y. unfold sbp_cosh, sbp_sinh.
  rewrite exp_plus. replace (- (x + y)) with (- x + - y) by ring.
  rewrite exp_plus. field.
Qed.

Theorem sbp_sinh_add : forall x y,
  sbp_sinh (x + y) = sbp_sinh x * sbp_cosh y + sbp_cosh x * sbp_sinh y.
Proof.
  intros x y. unfold sbp_cosh, sbp_sinh.
  rewrite exp_plus. replace (- (x + y)) with (- x + - y) by ring.
  rewrite exp_plus. field.
Qed.

Theorem sbp_tanh_add : forall x y,
  sbp_tanh (x + y) = (sbp_tanh x + sbp_tanh y) / (1 + sbp_tanh x * sbp_tanh y).
Proof.
  intros x y. unfold sbp_tanh.
  rewrite sbp_sinh_add, sbp_cosh_add.
  pose proof (sbp_cosh_pos x) as Hcx.
  pose proof (sbp_cosh_pos y) as Hcy.
  assert (Hcxy : 0 < sbp_cosh x * sbp_cosh y + sbp_sinh x * sbp_sinh y)
    by (rewrite <- sbp_cosh_add; pose proof (sbp_cosh_pos (x + y)); lra).
  assert (Hden : 0 < 1 + (sbp_sinh x / sbp_cosh x) * (sbp_sinh y / sbp_cosh y)).
  { replace (1 + (sbp_sinh x / sbp_cosh x) * (sbp_sinh y / sbp_cosh y))
      with ((sbp_cosh x * sbp_cosh y + sbp_sinh x * sbp_sinh y) / (sbp_cosh x * sbp_cosh y))
      by (field; lra).
    apply Rdiv_lt_0_compat; nra. }
  field; repeat split; lra.
Qed.

Lemma sbp_tanh_as_exp2 : forall x,
  sbp_tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1).
Proof.
  intro x. unfold sbp_tanh, sbp_sinh, sbp_cosh.
  pose proof (exp_pos x) as Hex.
  pose proof (exp_pos (2 * x)) as Hex2.
  rewrite exp_Ropp.
  replace (2 * x) with (x + x) by ring.
  rewrite exp_plus.
  field; split; nra.
Qed.

Theorem sbp_artanh_tanh : forall x,
  sbp_artanh (sbp_tanh x) = x.
Proof.
  intro x. unfold sbp_artanh. rewrite sbp_tanh_as_exp2.
  pose proof (exp_pos (2 * x)).
  replace ((1 + (exp (2 * x) - 1) / (exp (2 * x) + 1)) /
           (1 - (exp (2 * x) - 1) / (exp (2 * x) + 1)))
    with (exp (2 * x)) by (field; split; lra).
  rewrite ln_exp. field.
Qed.

Theorem sbp_tanh_artanh : forall u,
  -1 < u -> u < 1 ->
  sbp_tanh (sbp_artanh u) = u.
Proof.
  intros u Hu1 Hu2. unfold sbp_artanh.
  rewrite sbp_tanh_as_exp2.
  replace (2 * (/ 2 * ln ((1 + u) / (1 - u)))) with (ln ((1 + u) / (1 - u))) by field.
  rewrite exp_ln by (apply Rdiv_lt_0_compat; lra).
  field; lra.
Qed.

Definition rebase_cosh (Qb lnBb Mb b : R) : R :=
  (calpha Qb lnBb Mb b + calpha Qb lnBb Mb (cline_reflect Mb b)) / 2.

Definition rebase_sinh (Qb lnBb Mb b : R) : R :=
  (calpha Qb lnBb Mb b - calpha Qb lnBb Mb (cline_reflect Mb b)) / 2.

Definition rebase_tanh (Qb lnBb Mb b : R) : R :=
  rebase_sinh Qb lnBb Mb b / rebase_cosh Qb lnBb Mb b.

Theorem rebase_cosh_eq : forall Qb lnBb Mb b,
  0 < Qb -> rebase_cosh Qb lnBb Mb b = sbp_cosh (lnBb * (b - Mb) / Qb).
Proof.
  intros Qb lnBb Mb b HQ.
  unfold rebase_cosh, sbp_cosh, calpha, P00F_TwoReadings.geo, cline_reflect.
  replace (lnBb * (2 * Mb - b - Mb) / Qb) with (- (lnBb * (b - Mb) / Qb)) by (field; lra).
  reflexivity.
Qed.

Theorem rebase_sinh_eq : forall Qb lnBb Mb b,
  0 < Qb -> rebase_sinh Qb lnBb Mb b = sbp_sinh (lnBb * (b - Mb) / Qb).
Proof.
  intros Qb lnBb Mb b HQ.
  unfold rebase_sinh, sbp_sinh, calpha, P00F_TwoReadings.geo, cline_reflect.
  replace (lnBb * (2 * Mb - b - Mb) / Qb) with (- (lnBb * (b - Mb) / Qb)) by (field; lra).
  reflexivity.
Qed.

Theorem rebase_tanh_eq : forall Qb lnBb Mb b,
  0 < Qb -> rebase_tanh Qb lnBb Mb b = sbp_tanh (lnBb * (b - Mb) / Qb).
Proof.
  intros Qb lnBb Mb b HQ.
  unfold rebase_tanh, sbp_tanh.
  rewrite rebase_sinh_eq, rebase_cosh_eq by exact HQ. reflexivity.
Qed.

Theorem rebase_hyperbola_mirror_id : forall Qb lnBb Mb b,
  0 < Qb ->
  rebase_cosh Qb lnBb Mb b * rebase_cosh Qb lnBb Mb b -
  rebase_sinh Qb lnBb Mb b * rebase_sinh Qb lnBb Mb b = 1.
Proof.
  intros Qb lnBb Mb b HQ.
  rewrite rebase_cosh_eq, rebase_sinh_eq by exact HQ.
  apply sbp_hyperbola_id.
Qed.

(** ========================================================================= *)
(** 2. HYPERBOLIC LORENTZ BOOST GROUP SO+(1,1) VIA rmat2                      *)
(** ========================================================================= *)

Definition hyp_boost_mat (x : R) : rmat2 :=
  mk_rmat2 (sbp_cosh x) (sbp_sinh x)
           (sbp_sinh x) (sbp_cosh x).

Theorem hyp_boost_det : forall x,
  rmat2_det (hyp_boost_mat x) = 1.
Proof.
  intro x. unfold rmat2_det, hyp_boost_mat; cbn [rm11 rm12 rm21 rm22].
  apply sbp_hyperbola_id.
Qed.

Theorem hyp_boost_mul : forall x y,
  rmat2_mul (hyp_boost_mat x) (hyp_boost_mat y) = hyp_boost_mat (x + y).
Proof.
  intros x y. unfold rmat2_mul, hyp_boost_mat; cbn [rm11 rm12 rm21 rm22].
  rewrite sbp_cosh_add, sbp_sinh_add. f_equal; ring.
Qed.

Theorem hyp_boost_inv : forall x,
  rmat2_mul (hyp_boost_mat x) (hyp_boost_mat (- x)) = rmat2_id.
Proof.
  intro x. rewrite hyp_boost_mul.
  replace (x + - x) with 0 by ring.
  unfold hyp_boost_mat, rmat2_id, sbp_cosh, sbp_sinh.
  replace (- 0) with 0 by ring. rewrite exp_0.
  f_equal; lra.
Qed.

(** ========================================================================= *)
(** 3. HYPERBOLIC CALCULUS & RAPIDITY INTEGRALS                               *)
(** ========================================================================= *)

Lemma sbp_cosh_deriv : forall x,
  derivable_pt_lim sbp_cosh x (sbp_sinh x).
Proof.
  intro x.
  assert (Hopp : derivable_pt_lim (fun t => exp (- t)) x (- exp (- x))).
  { pose proof (derivable_pt_lim_comp Ropp exp x (- 1) (exp (- x))
                  ltac:(replace (- 1) with (- 1) by ring;
                        intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _;
                        replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh);
                        rewrite Rabs_R0; exact Heps)
                  (derivable_pt_lim_exp (- x))) as Hc.
    replace (exp (- x) * - 1) with (- exp (- x)) in Hc by ring. exact Hc. }
  pose proof (derivable_pt_lim_plus exp (fun t => exp (- t)) x (exp x) (- exp (- x))
                (derivable_pt_lim_exp x) Hopp) as Hsum.
  pose proof (derivable_pt_lim_scal (fun t => exp t + exp (- t)) (/ 2) x
                (exp x + - exp (- x)) Hsum) as Hsc.
  apply (derivable_pt_lim_ext_eq (fun t => / 2 * (exp t + exp (- t))) sbp_cosh).
  - intro t; unfold sbp_cosh; field.
  - replace (/ 2 * (exp x + - exp (- x))) with (sbp_sinh x) in Hsc
      by (unfold sbp_sinh; field).
    exact Hsc.
Qed.

Lemma sbp_sinh_deriv : forall x,
  derivable_pt_lim sbp_sinh x (sbp_cosh x).
Proof.
  intro x.
  assert (Hopp : derivable_pt_lim (fun t => exp (- t)) x (- exp (- x))).
  { pose proof (derivable_pt_lim_comp Ropp exp x (- 1) (exp (- x))
                  ltac:(intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _;
                        replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh);
                        rewrite Rabs_R0; exact Heps)
                  (derivable_pt_lim_exp (- x))) as Hc.
    replace (exp (- x) * - 1) with (- exp (- x)) in Hc by ring. exact Hc. }
  pose proof (derivable_pt_lim_minus exp (fun t => exp (- t)) x (exp x) (- exp (- x))
                (derivable_pt_lim_exp x) Hopp) as Hdiff.
  pose proof (derivable_pt_lim_scal (fun t => exp t - exp (- t)) (/ 2) x
                (exp x - - exp (- x)) Hdiff) as Hsc.
  apply (derivable_pt_lim_ext_eq (fun t => / 2 * (exp t - exp (- t))) sbp_sinh).
  - intro t; unfold sbp_sinh; field.
  - replace (/ 2 * (exp x - - exp (- x))) with (sbp_cosh x) in Hsc
      by (unfold sbp_cosh; field).
    exact Hsc.
Qed.

Lemma sbp_tanh_deriv : forall x,
  derivable_pt_lim sbp_tanh x (/ (sbp_cosh x * sbp_cosh x)).
Proof.
  intro x.
  pose proof (sbp_cosh_pos x) as Hcx.
  pose proof (derivable_pt_lim_div sbp_sinh sbp_cosh x (sbp_cosh x) (sbp_sinh x)
                (sbp_sinh_deriv x) (sbp_cosh_deriv x) ltac:(lra)) as Hq.
  unfold Rsqr in Hq.
  rewrite sbp_hyperbola_id in Hq.
  replace (1 / (sbp_cosh x * sbp_cosh x)) with (/ (sbp_cosh x * sbp_cosh x)) in Hq
    by (field; lra).
  apply (derivable_pt_lim_ext_eq (sbp_sinh / sbp_cosh)%F sbp_tanh);
    [intro; reflexivity | exact Hq].
Qed.

Lemma sbp_artanh_deriv : forall u,
  -1 < u -> u < 1 ->
  derivable_pt_lim sbp_artanh u (/ (1 - u * u)).
Proof.
  intros u Hu1 Hu2.
  assert (Hlin1 : derivable_pt_lim (fun t => 1 + t) u 1)
    by (apply (derivable_pt_lim_ext_eq (fun t => 1 * t + 1)); [intro; ring | apply derivable_pt_lim_affine]).
  assert (Hlin2 : derivable_pt_lim (fun t => 1 - t) u (- 1))
    by (apply (derivable_pt_lim_ext_eq (fun t => - 1 * t + 1)); [intro; ring | apply derivable_pt_lim_affine]).
  pose proof (derivable_pt_lim_div (fun t => 1 + t) (fun t => 1 - t) u 1 (- 1)
                Hlin1 Hlin2 ltac:(lra)) as Hq.
  unfold Rsqr in Hq.
  assert (Hq' : derivable_pt_lim (fun t => (1 + t) / (1 - t)) u
                  ((1 * (1 - u) - - 1 * (1 + u)) / ((1 - u) * (1 - u)))).
  { apply (derivable_pt_lim_ext_eq (div_fct (fun t => 1 + t) (fun t => 1 - t))
             (fun t => (1 + t) / (1 - t))); [intro; reflexivity | exact Hq]. }
  assert (Hqr_pos : 0 < (1 + u) / (1 - u)) by (apply Rdiv_lt_0_compat; lra).
  pose proof (derivable_pt_lim_comp (fun t => (1 + t) / (1 - t)) ln u
                ((1 * (1 - u) - - 1 * (1 + u)) / ((1 - u) * (1 - u)))
                (/ ((1 + u) / (1 - u))) Hq' (derivable_pt_lim_ln _ Hqr_pos)) as Hcomp.
  pose proof (derivable_pt_lim_scal (fun t => ln ((1 + t) / (1 - t))) (/ 2) u
                (/ ((1 + u) / (1 - u)) * ((1 * (1 - u) - - 1 * (1 + u)) / ((1 - u) * (1 - u))))
                Hcomp) as Hsc.
  replace (/ 2 * (/ ((1 + u) / (1 - u)) * ((1 * (1 - u) - - 1 * (1 + u)) / ((1 - u) * (1 - u)))))
    with (/ (1 - u * u)) in Hsc
    by (field; repeat split; nra).
  apply (derivable_pt_lim_ext_eq (fun t => / 2 * ln ((1 + t) / (1 - t))) sbp_artanh);
    [intro; reflexivity | exact Hsc].
Qed.

Theorem hyp_artanh_integral_exact : forall u
  (pr : Riemann_integrable (fun t => / (1 - t * t)) 0 u),
  0 <= u -> u < 1 ->
  RiemannInt pr = sbp_artanh u.
Proof.
  intros u pr Hu0 Hu1.
  assert (Hcont : forall t, 0 <= t <= u -> continuity_pt (fun y => / (1 - y * y)) t).
  { intros t Ht. apply continuity_pt_inv; [| nra].
    apply continuity_pt_minus.
    - apply continuity_pt_const; intro; reflexivity.
    - apply continuity_pt_mult; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id. }
  assert (HF : forall t, 0 <= t <= u -> derivable_pt_lim sbp_artanh t (/ (1 - t * t))).
  { intros t Ht. apply sbp_artanh_deriv; lra. }
  rewrite (RiemannInt_ftc _ sbp_artanh 0 u pr Hu0 Hcont HF).
  unfold sbp_artanh.
  replace ((1 + 0) / (1 - 0)) with 1 by (field; lra).
  rewrite ln_1. field.
Qed.

Theorem hyp_rapidity_rebase_integral_bridge : forall a b
  (pr_log : Riemann_integrable (fun x => / x) a b),
  0 < a -> a <= b ->
  sbp_artanh (rebase_cayley_u a b) = / 2 * RiemannInt pr_log.
Proof.
  intros a b pr_log Ha Hab.
  rewrite (rebase_log_integral_exact a b pr_log Ha Hab).
  unfold sbp_artanh, rebase_cayley_u.
  replace ((1 + (b - a) / (b + a)) / (1 - (b - a) / (b + a))) with (b / a)
    by (field; split; lra).
  unfold Rdiv. rewrite ln_mult by (try apply Rinv_0_lt_compat; lra).
  rewrite ln_Rinv by exact Ha. ring.
Qed.

(** ========================================================================= *)
(** 4. LAMBERT TANH CONTINUED FRACTION & PELL KUTTAKA HYPERBOLA               *)
(** ========================================================================= *)

Theorem sbp_tanh_ram_mobius_cv : forall x,
  Un_cv (fun k => (ram_exp_mobius (2 * x) k - 1) / (ram_exp_mobius (2 * x) k + 1))
        (sbp_tanh x).
Proof.
  intro x.
  rewrite sbp_tanh_as_exp2.
  apply Un_cv_cayley_quot; [apply exp_pos | apply ram_exp_mobius_cv_exp].
Qed.

Definition lambert_tanh_a (x : R) (_ : nat) : R := x * x.
Definition lambert_tanh_b (j : nat) : R := 2 * INR j + 1.

Definition lambert_tanh_cf (x : R) (k : nat) : R :=
  x * gcf_q (lambert_tanh_a x) lambert_tanh_b k /
      gcf_p (lambert_tanh_a x) lambert_tanh_b k.

Lemma lambert_tanh_ram_scale_pair : forall x k,
  (gcf_p (fun _ => (2 * x) * (2 * x)) (fun j => 4 * INR j + 2) k =
     pow 2 (S k) * gcf_p (lambert_tanh_a x) lambert_tanh_b k /\
   gcf_q (fun _ => (2 * x) * (2 * x)) (fun j => 4 * INR j + 2) k =
     pow 2 k * gcf_q (lambert_tanh_a x) lambert_tanh_b k) /\
  (gcf_p (fun _ => (2 * x) * (2 * x)) (fun j => 4 * INR j + 2) (S k) =
     pow 2 (S (S k)) * gcf_p (lambert_tanh_a x) lambert_tanh_b (S k) /\
   gcf_q (fun _ => (2 * x) * (2 * x)) (fun j => 4 * INR j + 2) (S k) =
     pow 2 (S k) * gcf_q (lambert_tanh_a x) lambert_tanh_b (S k)).
Proof.
  intros x k. induction k as [| m [[Hpm Hqm] [HpS HqS]]].
  - cbn [gcf_p gcf_q pow INR]. unfold lambert_tanh_a, lambert_tanh_b; cbn [INR].
    repeat split; ring.
  - split; [split; assumption |].
    set (ap := fun _ : nat => (2 * x) * (2 * x)).
    set (bp := fun j : nat => 4 * INR j + 2).
    set (al := lambert_tanh_a x).
    set (bl := lambert_tanh_b).
    change (gcf_p ap bp (S (S m)))
      with (bp (S (S m)) * gcf_p ap bp (S m) + ap (S (S m)) * gcf_p ap bp m).
    change (gcf_q ap bp (S (S m)))
      with (bp (S (S m)) * gcf_q ap bp (S m) + ap (S (S m)) * gcf_q ap bp m).
    change (gcf_p al bl (S (S m)))
      with (bl (S (S m)) * gcf_p al bl (S m) + al (S (S m)) * gcf_p al bl m).
    change (gcf_q al bl (S (S m)))
      with (bl (S (S m)) * gcf_q al bl (S m) + al (S (S m)) * gcf_q al bl m).
    fold ap bp al bl in HpS, HqS, Hpm, Hqm.
    rewrite HpS, Hpm, HqS, Hqm.
    assert (Hb_eq : bp (S (S m)) = 2 * bl (S (S m))) by (unfold bp, bl, lambert_tanh_b; ring).
    assert (Ha_eq : ap (S (S m)) = 4 * al (S (S m))) by (unfold ap, al, lambert_tanh_a; ring).
    rewrite Hb_eq, Ha_eq.
    change (pow 2 (S (S (S m)))) with (2 * pow 2 (S (S m))).
    change (pow 2 (S (S m))) with (2 * pow 2 (S m)).
    change (pow 2 (S m)) with (2 * pow 2 m).
    split; ring.
Qed.

Lemma lambert_tanh_ram_scale : forall x k,
  gcf_p (fun _ => (2 * x) * (2 * x)) (fun j => 4 * INR j + 2) k =
    pow 2 (S k) * gcf_p (lambert_tanh_a x) lambert_tanh_b k /\
  gcf_q (fun _ => (2 * x) * (2 * x)) (fun j => 4 * INR j + 2) k =
    pow 2 k * gcf_q (lambert_tanh_a x) lambert_tanh_b k.
Proof.
  intros x k. exact (proj1 (lambert_tanh_ram_scale_pair x k)).
Qed.

Lemma lambert_tanh_pq_pos : forall x k,
  0 < gcf_p (lambert_tanh_a x) lambert_tanh_b k /\
  0 < gcf_q (lambert_tanh_a x) lambert_tanh_b k.
Proof.
  intros x k.
  assert (Hpair :
    (0 < gcf_p (lambert_tanh_a x) lambert_tanh_b k /\
     0 < gcf_q (lambert_tanh_a x) lambert_tanh_b k) /\
    (0 < gcf_p (lambert_tanh_a x) lambert_tanh_b (S k) /\
     0 < gcf_q (lambert_tanh_a x) lambert_tanh_b (S k))).
  { induction k as [| m [[Hpm Hqm] [HpS HqS]]].
    - cbn [gcf_p gcf_q]. unfold lambert_tanh_a, lambert_tanh_b; cbn [INR].
      repeat split; nra.
    - split; [split; assumption |].
      change (gcf_p (lambert_tanh_a x) lambert_tanh_b (S (S m)))
        with (lambert_tanh_b (S (S m)) * gcf_p (lambert_tanh_a x) lambert_tanh_b (S m) +
              lambert_tanh_a x (S (S m)) * gcf_p (lambert_tanh_a x) lambert_tanh_b m).
      change (gcf_q (lambert_tanh_a x) lambert_tanh_b (S (S m)))
        with (lambert_tanh_b (S (S m)) * gcf_q (lambert_tanh_a x) lambert_tanh_b (S m) +
              lambert_tanh_a x (S (S m)) * gcf_q (lambert_tanh_a x) lambert_tanh_b m).
      change (lambert_tanh_b (S (S m))) with (2 * INR (S (S m)) + 1).
      change (lambert_tanh_a x (S (S m))) with (x * x).
      pose proof (pos_INR (S (S m))).
      pose proof (Rle_0_sqr x) as Hx2. unfold Rsqr in Hx2.
      split; nra. }
  exact (proj1 Hpair).
Qed.

Theorem lambert_tanh_cf_converges : forall x,
  Un_cv (lambert_tanh_cf x) (sbp_tanh x).
Proof.
  intro x.
  pose proof (sbp_tanh_ram_mobius_cv x) as Hcv.
  pose proof (ram_exp_mobius_cv_exp (2 * x)) as Hexp.
  assert (He2 : 0 < exp (2 * x)) by apply exp_pos.
  destruct (Hexp (exp (2 * x) / 2) ltac:(lra)) as [N0 HN0].
  intros eps Heps.
  destruct (Hcv eps Heps) as [N1 HN1].
  exists (Nat.max N0 N1). intros k Hk.
  assert (Heq : lambert_tanh_cf x k =
                (ram_exp_mobius (2 * x) k - 1) / (ram_exp_mobius (2 * x) k + 1)).
  { unfold lambert_tanh_cf, ram_exp_mobius.
    set (ap := fun _ : nat => (2 * x) * (2 * x)).
    set (bp := fun j : nat => 4 * INR j + 2).
    set (pk := gcf_p ap bp k).
    set (qk := gcf_q ap bp k).
    set (C := pk / qk).
    destruct (lambert_tanh_ram_scale x k) as [Hps Hqs].
    destruct (lambert_tanh_pq_pos x k) as [Hpl Hql].
    assert (H2k : 0 < pow 2 k) by (apply pow_lt; lra).
    assert (Hq_pos : 0 < qk) by (unfold qk, ap, bp; rewrite Hqs; nra).
    assert (Hp_pos : 0 < pk) by (unfold pk, ap, bp; rewrite Hps; change (pow 2 (S k)) with (2 * pow 2 k); nra).
    assert (HC_pos : 0 < C) by (unfold C; apply Rdiv_lt_0_compat; assumption).
    assert (Hdiff_nz : C - 2 * x <> 0).
    { intro Hz.
      pose proof (HN0 k ltac:(lia)) as Hd.
      unfold R_dist, ram_exp_mobius in Hd.
      fold ap bp in Hd. fold pk qk C in Hd.
      replace ((C + 2 * x) / (C - 2 * x)) with 0 in Hd
        by (rewrite Hz; unfold Rdiv; rewrite Rinv_0; ring).
      apply Rabs_def2 in Hd. lra. }
    assert (HC2_nz : 2 * C / (C - 2 * x) <> 0).
    { unfold Rdiv. apply Rmult_integral_contrapositive_currified; [lra |].
      apply Rinv_neq_0_compat; exact Hdiff_nz. }
    replace ((C + 2 * x) / (C - 2 * x) + 1) with (2 * C / (C - 2 * x))
      by (field; exact Hdiff_nz).
    replace (((C + 2 * x) / (C - 2 * x) - 1) / (2 * C / (C - 2 * x)))
      with (2 * x / C)
      by (field; repeat split; [exact Hdiff_nz | lra]).
    replace (2 * x / C) with (2 * x * qk / pk)
      by (unfold C; field; repeat split; lra).
    unfold pk, qk, ap, bp. rewrite Hps, Hqs.
    change (pow 2 (S k)) with (2 * pow 2 k).
    field; repeat split; lra. }
  rewrite Heq. apply HN1; lia.
Qed.

Theorem lambert_tanh_ew_det : forall x k,
  rmat2_det (ew_chain (lambert_tanh_a x) lambert_tanh_b k) =
    pow (- 1) k * Rprod_from1 (lambert_tanh_a x) k.
Proof.
  intros x k. apply ew_chain_det_exact.
Qed.

Section PellKuttaka.
  Local Open Scope Z_scope.

  Definition pell_norm (D p q : Z) : Z := p * p - D * q * q.

  Definition pell_mul (D p1 q1 p2 q2 : Z) : Z * Z :=
    (p1 * p2 + D * q1 * q2, p1 * q2 + p2 * q1).

  Theorem pell_norm_mul : forall D p1 q1 p2 q2,
    pell_norm D (fst (pell_mul D p1 q1 p2 q2)) (snd (pell_mul D p1 q1 p2 q2)) =
      pell_norm D p1 q1 * pell_norm D p2 q2.
  Proof.
    intros D p1 q1 p2 q2. unfold pell_norm, pell_mul; cbn [fst snd]. ring.
  Qed.

  Theorem pell_unit_kuttaka_coprime : forall D p q,
    0 < q -> pell_norm D p q = 1 ->
    Z.gcd p q = 1 /\
    let st := kuttaka_ext_iter (Z.to_nat (Z.abs q)) p q in
    Z.abs (ke_a st) = 1 /\
    ke_a st = m11 (ke_M st) * p + m12 (ke_M st) * q.
  Proof.
    intros D p q Hq Hnorm.
    assert (Hgcd : Z.gcd p q = 1).
    { pose proof (Z.gcd_divide_l p q) as Hdl.
      pose proof (Z.gcd_divide_r p q) as Hdr.
      pose proof (Z.gcd_nonneg p q) as Hg0.
      remember (Z.gcd p q) as g eqn:Hg.
      destruct Hdl as [u Hu]. destruct Hdr as [v Hv].
      assert (Hdiv1 : (g | 1)).
      { exists (u * u * g - D * v * v * g).
        rewrite <- Hnorm. unfold pell_norm.
        rewrite Hu, Hv. ring. }
      apply Z.divide_1_r in Hdiv1. lia. }
    split; [exact Hgcd |].
    intro st.
    destruct (kuttaka_bezout_gcd p q) as [_ [Habs Hlin]].
    fold st in Habs, Hlin. rewrite Hgcd in Habs.
    split; assumption.
  Qed.
End PellKuttaka.
