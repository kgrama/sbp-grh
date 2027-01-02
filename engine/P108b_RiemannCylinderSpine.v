(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108b_RiemannCylinderSpine.v — Polar Mirror Confinement, Analytic Spine,
 *   Prime-Position Rebase, and Davenport-Heilbronn Negative Test
 *
 *  Decomposed cylinder spine of [P108_Riemann] (imports [P108a_RiemannStripEta]):
 *    - [eta_zero_mirror_symmetric], [riemann_iff_cyl_zero_on_mirror],
 *      [riemann_of_cyl_right_half_nonvanishing], [riemann_of_cyl_quadrant_nonvanishing],
 *      [riemann_of_xi_quadrant_nonvanishing], [no_eta_zero_low_height],
 *      [riemann_of_cyl_high_quadrant_nonvanishing]
 *    - [riemann_zeta_341_ge_1], [discrete_word_eta_strip_and_mirror],
 *      [boundary_eta_nonzero], [cylinder_analytic_spine]
 *    - Prime-position cylinder rebase & [davenport_heilbronn_cylinder_negative_test].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Znumtheory Lia Reals Lra Rseries SeqProp List.
From SBP Require Import N05_ContinuousLine N06a_RimDeltaLine N07_ComplexLine N08_SentinelLine
                        N12_QuadraticLine
                        N23_IdeleNormLine N24_ExplicitSpectralLine
                        P00R_CylinderEquivalence P00R1_StarHeightSandwich
                        P01_BaseVariantCylinder P01a_EulerBaseStep
                        P02b_PrimePositionCylinder
                        P03f_ClosedSurfaceConsolidation
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P87c_PsiEtaModular P87d_EtaZeroMirror
                        P87e_CylinderEta P87f_MirrorShellAsymmetry
                        P87g_LowHeightZeroFree P87h_EulerPhasePositivity
                        P87i_DiscreteCylinderBridge P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87l_LandauCylinderCriterion
                        P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder
                        P87p_MirrorTwistCancellation P87q_PolarLogDerivPole
                        P87r_PolarWindowIntercepts P87u_AllOddPrimePeriodZero
                        P87v_QuadraticL1NonZero P87w_EulerLogDeriv
                        P87x_DavenportHeilbronnOp
                        P108a_RiemannStripEta.

Open Scope R_scope.

(** Pure composition of `P87d_EtaZeroMirror` Row 3:
    mirror symmetry of `eta_zero` across the critical line `Re(s) = u_sign_mirror = 1/2`. *)
Theorem eta_zero_mirror_symmetric : forall s,
  in_critical_strip s ->
  (eta_zero s <-> eta_zero (u_not_sign (fst s), snd s)).
Proof.
  intros [sg t] Hs.
  exact (eta_zero_mirror_iff sg t Hs).
Qed.

(** Pure composition of `P87e_CylinderEta`:
    RH holds iff every critical-strip `.zero` sentinel on the SBP polar cylinder
    lies on the virtual mirror ring `rho = 0`. *)
Theorem riemann_iff_cyl_zero_on_mirror :
  riemann_hypothesis <->
    (forall rho theta, - (1 / 2) < rho < 1 / 2 ->
      cyl_eta_has_val rho theta cyl_zero -> rho = 0).
Proof.
  unfold riemann_hypothesis. split.
  - intros HRH rho theta Hrho Hz.
    pose proof (HRH (cyl_to_strip rho theta) (proj1 (cyl_in_strip_iff rho theta) Hrho)
                  (proj1 (cyl_eta_zero_iff rho theta) Hz)) as Hm.
    unfold cyl_to_strip in Hm; cbn [fst] in Hm; lra.
  - intros Hcyl [sg t] Hs Hz.
    set (rho := sg - u_sign_mirror).
    assert (Hstrip : cyl_to_strip rho t = (sg, t))
      by (unfold cyl_to_strip, rho; f_equal; ring).
    assert (Hrho : - (1 / 2) < rho < 1 / 2)
      by (apply (proj2 (cyl_in_strip_iff rho t)); rewrite Hstrip; exact Hs).
    assert (Hzc : cyl_eta_has_val rho t cyl_zero)
      by (apply (proj2 (cyl_eta_zero_iff rho t)); rewrite Hstrip; exact Hz).
    pose proof (Hcyl rho t Hrho Hzc) as H0.
    unfold rho in H0; cbn [fst]; lra.
Qed.

(** Cylinder radial coordinate [rho = sg - 1/2] is exact half of the 1D rim
    coordinate [strip_rim_coord]; RH holds iff no cylinder zero lies on
    [in_rim_open (2 * rho)] ([1 > 2 * rho > -1 /\ 2 * rho <> 0]). *)
Theorem cyl_rho_is_half_rim : forall rho theta,
  strip_rim_coord (cyl_to_strip rho theta) = 2 * rho.
Proof.
  intros rho theta. unfold strip_rim_coord, cyl_to_strip, unit_to_rim, u_sign_mirror.
  cbn [fst]. lra.
Qed.

Theorem riemann_iff_cyl_rim_open_zero_free :
  riemann_hypothesis <->
    (forall rho theta, in_rim_open (2 * rho) -> ~ cyl_eta_has_val rho theta cyl_zero).
Proof.
  rewrite riemann_iff_cyl_zero_on_mirror. unfold in_rim_open. split.
  - intros H rho theta [Hr Hne] Hz. apply Hne.
    pose proof (H rho theta ltac:(lra) Hz). lra.
  - intros H rho theta Hr Hz.
    destruct (Req_dec rho 0) as [-> | Hne]; [reflexivity |].
    exfalso. apply (H rho theta); [split; [lra | intro H0; apply Hne; lra] | exact Hz].
Qed.

(** Pure composition of `P87e_CylinderEta.cyl_mirror_confinement`:
    right-half non-vanishing on the cylinder exterior `0 < rho < 1/2` implies RH. *)
Theorem riemann_of_cyl_right_half_nonvanishing :
  (forall rho theta, 0 < rho < 1 / 2 -> ~ cyl_eta_has_val rho theta cyl_zero) ->
  riemann_hypothesis.
Proof.
  intros Hno_right.
  apply (proj2 riemann_iff_cyl_zero_on_mirror).
  exact (cyl_mirror_confinement Hno_right).
Qed.

(** Pure composition of `P87f_MirrorShellAsymmetry.cyl_quadrant_confinement`:
    non-vanishing on the single open positive quadrant `0 < rho < 1/2, 0 < theta`
    implies RH. *)
Theorem riemann_of_cyl_quadrant_nonvanishing :
  (forall rho theta, 0 < rho < 1 / 2 -> 0 < theta ->
     ~ cyl_eta_has_val rho theta cyl_zero) ->
  riemann_hypothesis.
Proof.
  intros Hquad.
  apply (proj2 riemann_iff_cyl_zero_on_mirror).
  exact (cyl_quadrant_confinement Hquad).
Qed.

(** Pure composition of `P87f_MirrorShellAsymmetry.xi_quadrant_nonvanishing_implies_mirror`:
    non-vanishing of `xi` on the single open positive quadrant `0 < rho < 1/2, 0 < theta`
    implies RH. *)
Theorem riemann_of_xi_quadrant_nonvanishing :
  (forall rho theta X, 0 < rho < 1 / 2 -> 0 < theta ->
     xi_spec (cyl_to_strip rho theta) X -> ~ c_is_zero X) ->
  riemann_hypothesis.
Proof.
  intros Hxi.
  apply (proj2 riemann_iff_cyl_zero_on_mirror).
  exact (xi_quadrant_nonvanishing_implies_mirror Hxi).
Qed.

(** Pure composition of `P87g_LowHeightZeroFree`:
    no `eta` zero anywhere in the critical strip for `|Im(s)| <= 3`,
    reducing RH to the high-height positive quadrant `0 < rho < 1/2, 3 < theta`. *)
Theorem no_eta_zero_low_height : forall s,
  in_critical_strip s -> Rabs (snd s) <= 3 -> ~ eta_zero s.
Proof.
  intros [sg t] Hs Ht Hz. cbn [snd] in Ht.
  apply (cyl_eta_nonzero_low_height (sg - u_sign_mirror) t
           (proj2 (cyl_in_strip_iff (sg - u_sign_mirror) t)
                  ltac:(unfold cyl_to_strip; replace (sg - u_sign_mirror + u_sign_mirror) with sg by ring; exact Hs))
           Ht).
  apply (proj2 (cyl_eta_zero_iff (sg - u_sign_mirror) t)).
  unfold cyl_to_strip; replace (sg - u_sign_mirror + u_sign_mirror) with sg by ring.
  exact Hz.
Qed.

Theorem riemann_of_cyl_high_quadrant_nonvanishing :
  (forall rho theta, 0 < rho < 1 / 2 -> 3 < theta ->
     ~ cyl_eta_has_val rho theta cyl_zero) ->
  riemann_hypothesis.
Proof.
  intros Hhigh.
  apply riemann_of_cyl_quadrant_nonvanishing.
  intros rho theta Hrho Ht.
  destruct (Rle_lt_dec theta 3) as [Hle | Hgt].
  - apply cyl_eta_nonzero_low_height; [lra | rewrite Rabs_pos_eq by lra; exact Hle].
  - exact (Hhigh rho theta Hrho Hgt).
Qed.

(** Pure composition of `P87h_EulerPhasePositivity`:
    Hadamard-de la Vallee Poussin 3-4-1 Euler-product positivity on `Re(s) > 1`. *)
Theorem riemann_zeta_341_ge_1 : forall sg theta Z0 Z1 Z2,
  1 < sg ->
  c_lim (zeta_partial (sg, 0)) Z0 ->
  c_lim (zeta_partial (sg, theta)) Z1 ->
  c_lim (zeta_partial (sg, 2 * theta)) Z2 ->
  1 <= pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2.
Proof.
  exact zeta_341_ge_1.
Qed.

(** Pure composition of `P87i_DiscreteCylinderBridge` (Row 7):
    every W-bit discrete cylinder word `w = cx_word Wt (cx_rho Wt w) (cx_theta Wt w)`
    in the critical strip inherits `eta_partial` convergence and mirror symmetry. *)
Theorem discrete_word_eta_strip_and_mirror : forall Q lnB Wr Wt w,
  - (1 / 2) < cx_rho_cont Q lnB Wr Wt w < 1 / 2 ->
  (exists E : C, c_lim (eta_partial (cx_word_to_strip Q lnB Wr Wt w)) E) /\
  (cyl_eta_has_val (cx_rho_cont Q lnB Wr Wt w) (cx_ang Wt w) cyl_zero <->
   cyl_eta_has_val (- cx_rho_cont Q lnB Wr Wt w) (cx_ang Wt w) cyl_zero).
Proof.
  intros Q lnB Wr Wt w Hrho. split.
  - exact (cx_word_eta_exists_in_strip Q lnB Wr Wt w Hrho).
  - exact (cx_word_eta_zero_mirror_sym Q lnB Wr Wt w Hrho).
Qed.

(** Pure composition of `P87j_BoundaryNonVanishing` (Hadamard-de la Vallee Poussin):
    on the right boundary shell `rho = 1/2` (`Re(s) = 1`), no non-spurious zero
    exists for any `theta <> 0`. *)
Theorem boundary_eta_nonzero : forall theta,
  theta <> 0 ->
  eta_factor (1, theta) <> c_zero ->
  ~ eta_zero (1, theta).
Proof.
  exact eta_nonzero_on_boundary.
Qed.

(** Pure composition of `P87k`–`P87m` (Cylinder-Native Analytic Spine):
    Dirichlet `L(s, chi)` convergence on `Re(s) > 1`, Landau half-plane
    convergence from zero-phase ray bounds, and `star_inequality` radial-shell
    height cancellation. *)
Theorem cylinder_analytic_spine :
  (forall M chi s, is_dirichlet_cyl M chi -> 1 < fst s ->
     exists L : C, c_lim (dirichlet_L_partial chi s) L) /\
  (forall M chi s, is_dirichlet_cyl M chi -> char_sum chi M = c_zero -> 0 < fst s ->
     exists L : C, c_lim (dirichlet_L_partial chi s) L) /\
  (forall p s, Z.prime p -> (2 < p)%Z -> 0 < fst s ->
     exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) s) L) /\
  (forall p, Z.prime p -> (2 < p)%Z ->
     exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L /\ 0 < fst L /\ snd L = 0) /\
  (forall s Z V D, 1 < fst s ->
     c_lim (zeta_partial s) Z ->
     c_lim (von_mangoldt_partial s) V ->
     c_lim (neg_zeta_deriv_partial s) D ->
     V = c_mul D (c_inv Z)) /\
  (forall sg theta V0 V1 V2, 1 < sg ->
     c_lim (von_mangoldt_partial (sg, 0)) V0 ->
     c_lim (von_mangoldt_partial (sg, theta)) V1 ->
     c_lim (von_mangoldt_partial (sg, 2 * theta)) V2 ->
     0 <= 3 * fst V0 + 4 * fst V1 + fst V2) /\
  (forall a sg0 M sg theta,
     (forall n, (1 <= n)%nat -> 0 <= a n) ->
     (forall N, fst (dirichlet_partial (fun n => (a n, 0)) (sg0, 0) N) <= M) ->
     sg0 <= sg ->
     exists L : C, c_lim (dirichlet_partial (fun n => (a n, 0)) (sg, theta)) L /\ c_abs L <= M) /\
  (forall h_main V delta rowDim m remainder err_lo err_hi,
     0 < m ->
     h_main <= (V + 2 * delta) / rowDim + err_lo ->
     (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
     remainder <= (err_lo + err_hi) / m) /\
  (forall r t dr dt,
     let z := cyl_decode (cyl_finite r t) in
     c_mul (c_mul (dr, dt) z) (c_inv z) = (dr, dt)) /\
  (forall (w F : R -> R) a b R0 B eps I_L I_R I_F I_eps,
     0 < a -> a < b -> 2 <= R0 -> 0 <= B ->
     (forall u, 0 < u -> 0 <= w u) ->
     (forall u, 0 < u -> - B * exp u <= F u - eps) ->
     improper_int_pos (fun v => w v * (B * exp ((R0 - 2) * a) * exp (- R0 * v) +
                                       B * exp (- b) * exp (- v) +
                                       exp (- 3 * v) * (F v - eps)))
                      (I_L + I_R + I_F - I_eps) ->
     I_L + I_R + I_F < I_eps ->
     exists u, a <= u <= b /\ F u <= eps).
Proof.
  split; [exact dirichlet_L_converges_re_gt_1
        | split; [exact dirichlet_L_converges_re_pos
                 | split; [exact qleg_all_odd_prime_L_converges_re_pos
                          | split; [exact qleg_L1_exists_pos
                                   | split; [exact von_mangoldt_eq_neg_log_deriv
                                            | split; [exact von_mangoldt_341_nonneg
                                                     | split; [exact landau_nonneg_converges_of_real_bound
                                                              | split; [exact star_inequality_cyl
                                                                       | split; [exact polar_log_deriv_exact
                                                                                | exact two_intercept_window_exists]]]]]]]]].
Qed.

(** Pure composition of `P01`, `P01a`, `P02b`, and `P87x`:
    1. Prime-position cylinder bridge (`P02b_PrimePositionCylinder`):
       - `line_of_nat n` equals `bvcyl_inv_rho (pp_cyl lnB n)` in every base `lnB <> 0`.
       - Prime powers `p^k` scale both `term_rho` and `term_theta` by exact `INR k`.
       - Prime gaps `p -> p + d` satisfy the exact hyperbolic radial drop sandwich.
       - Arbitrary-M prime-cylinder rebase preserves `term_rho` and `term_theta` at 0 ULP. *)

Theorem line_of_nat_eq_pp_inv_rho : forall lnB n,
  lnB <> 0 -> line_of_nat n = bvcyl_inv_rho (pp_cyl lnB n).
Proof.
  intros lnB n HlnB. rewrite pp_inv_rho_eq_ln by exact HlnB.
  unfold line_of_nat, cenc_exp; ring.
Qed.

Theorem term_prime_pow_scale : forall s p k,
  (1 <= p)%nat ->
  term_rho s (p ^ k)%nat = INR k * term_rho s p /\
  term_theta s (p ^ k)%nat = INR k * term_theta s p.
Proof.
  intros [sg t] p k Hp.
  pose proof (pp_prime_pow_is_scale 1 p k ltac:(lra) Hp) as Hsc.
  unfold pp_rho, pp_cyl in Hsc; cbn [bv_rho] in Hsc.
  replace (ln (INR (p ^ k)%nat) / 1) with (ln (INR (p ^ k)%nat)) in Hsc by lra.
  replace (ln (INR p) / 1) with (ln (INR p)) in Hsc by lra.
  unfold term_rho, term_theta, cline_scale, line_of_nat, cenc_exp; cbn [fst snd].
  rewrite Hsc. split; ring.
Qed.

Theorem term_prime_gap_rho_bounds : forall sg t p d,
  0 < sg -> (2 <= p)%nat -> (1 <= d)%nat ->
  sg * (INR d / (INR p + INR d)) <= term_rho (sg, t) p - term_rho (sg, t) (p + d)%nat /\
  term_rho (sg, t) p - term_rho (sg, t) (p + d)%nat <= sg * (INR d / INR p).
Proof.
  intros sg t p d Hsg Hp Hd.
  destruct (pp_general_gap_bounds 1 p d ltac:(lra) Hp Hd) as [Hlo Hhi].
  unfold pp_rho, pp_cyl in Hlo, Hhi; cbn [bv_rho] in Hlo, Hhi.
  unfold term_rho, cline_scale, line_of_nat, cenc_exp; cbn [fst].
  replace (0 + - sg * (0 + 1 * ln (INR p) - 0) -
           (0 + - sg * (0 + 1 * ln (INR (p + d)%nat) - 0)))
    with (sg * (ln (INR (p + d)%nat) / 1 - ln (INR p) / 1)) by lra.
  replace ((INR p + INR d) * 1) with (INR p + INR d) in Hlo by ring.
  replace (INR p * 1) with (INR p) in Hhi by ring.
  split; apply Rmult_le_compat_l; lra.
Qed.

Theorem prime_cylinder_rebase_preserves_terms : forall lnB1 lnB2 M,
  lnB1 <> 0 -> lnB2 <> 0 ->
  map (bvcyl_rebase lnB2) (map (pp_cyl lnB1) (prime_seq_up_to M)) =
  map (pp_cyl lnB2) (prime_seq_up_to M) /\
  (forall s n,
     term_rho s n = - fst s * bvcyl_inv_rho (bvcyl_rebase lnB2 (pp_cyl lnB1 n)) /\
     term_theta s n = - snd s * bvcyl_inv_rho (bvcyl_rebase lnB2 (pp_cyl lnB1 n))).
Proof.
  intros lnB1 lnB2 M H1 H2.
  split; [apply primes_up_to_rebase_exact; assumption |].
  intros [sg t] n.
  rewrite (pp_rebase_exact lnB1 lnB2 n H1 H2), (pp_inv_rho_eq_ln lnB2 n H2).
  unfold term_rho, term_theta, cline_scale, line_of_nat, cenc_exp; cbn [fst snd].
  split; ring.
Qed.

(** Sharpened RH Negative Test (Davenport-Heilbronn vs. Prime-Position Cylinder):
    Davenport-Heilbronn shares:
      (a) exact period-5 cancellation & bounded partial sums,
      (b) 0-ULP rebase invariance of both `dirichlet_L_partial` and the entire
          `P02b` prime-position cylinder `prime_seq_up_to M` for ALL `M`,
      (c) exact prime-power ray scaling `pp_rho lnB (2^2) = 2 * pp_rho lnB 2`
          and `bvcyl_euler_base_step` on the cylinder;
    YET breaks prime-power multiplicativity at the very first prime square `2^2 = 4`
    (`dh_coeff (2^2) <> dh_coeff 2 * dh_coeff 2`), in sharp contrast to every
    odd-prime Legendre character `qleg p` (`qleg p (2*2) = qleg p 2 * qleg p 2`). *)
Theorem davenport_heilbronn_cylinder_negative_test :
  char_sum dh_cyl_val 5 = c_zero /\
  (forall N, Rabs (Rsum1 dh_coeff N) <= 2) /\
  (forall lnB2 p N, lnB2 <> 0 ->
     dirichlet_L_partial dh_cyl_val (bvcyl_strip_sigma (bvcyl_rebase lnB2 p),
                                     bvcyl_inv_theta (bvcyl_rebase lnB2 p)) N =
     dirichlet_L_partial dh_cyl_val (bvcyl_strip_sigma p, bvcyl_inv_theta p) N) /\
  (forall lnB1 lnB2 M, lnB1 <> 0 -> lnB2 <> 0 ->
     map (bvcyl_rebase lnB2) (map (pp_cyl lnB1) (prime_seq_up_to M)) =
     map (pp_cyl lnB2) (prime_seq_up_to M)) /\
  (forall s p q, (1 <= p)%nat -> (1 <= q)%nat ->
     c_mul (bvcyl_decode (bvcyl_nat_base s p))
           (bvcyl_decode (bvcyl_nat_base s q)) =
     bvcyl_decode (mk_bvcyl (- fst s) (- snd s) (ln (INR p) + ln (INR q)))) /\
  (forall lnB, lnB <> 0 -> pp_rho lnB (2 ^ 2)%nat = 2 * pp_rho lnB 2%nat) /\
  (forall p, Z.prime p -> (2 < p)%Z -> qleg p (2 * 2) = (qleg p 2 * qleg p 2)%Z) /\
  dh_coeff (2 ^ 2)%nat <> dh_coeff 2 * dh_coeff 2.
Proof.
  split; [exact dh_char_sum_5_zero
        | split; [exact dh_Rsum1_bounded
                 | split; [exact dh_partial_bvcyl_rebase_inv
                          | split; [intros lnB1 lnB2 M H1 H2; exact (primes_up_to_rebase_exact lnB1 lnB2 M H1 H2)
                                   | split; [intros s p q Hp Hq; exact (proj1 (bvcyl_euler_base_step s p q Hp Hq))
                                            | split; [intros lnB HlnB;
                                                      pose proof (pp_prime_pow_is_scale lnB 2%nat 2%nat HlnB ltac:(lia)) as Hsc;
                                                      cbn [INR] in Hsc; replace (1 + 1) with 2 in Hsc by ring; exact Hsc
                                                     | split; [intros p Hp Hp2; apply qleg_mul; assumption
                                                              | exact dh_not_multiplicative]]]]]]].
Qed.

(** ========================================================================= *)
(** N23 / N24 / P03f CLOSED-SURFACE & 1D SPECTRAL REAL-LINE SPINE BRIDGE      *)
(** ========================================================================= *)

(** Pairs [riemann_iff_cyl_zero_on_mirror] directly with:
    - [N24_ExplicitSpectralLine.spec_on_real_line_iff]:
      [cyl_to_strip rho theta] sits on [spec_on_real_line] iff [rho = 0], so
      [riemann_hypothesis] holds iff every critical-strip [cyl_zero] sentinel
      of [eta] collapses onto the [N24] 1D real spectral line;
    - [P03f_ClosedSurfaceConsolidation.s2_unified_cylinder_closure] &
      [closed_strip_and_circle_mirror_trichotomy]: compact [S^2] cylinder
      closure, 0-ULP rebase invariance, northern-hemisphere prime spiral, and
      [S^1] strip-endpoint / sign-mirror antipode closure;
    - [N23_IdeleNormLine.idele_principal_collapses_to_intercept]. *)
Theorem riemann_cylinder_spine_closed_spectral_bridge :
  (forall rho theta,
     spec_on_real_line
       (spec_coord (fst (cyl_to_strip rho theta)) (snd (cyl_to_strip rho theta))) <->
     rho = 0) /\
  (riemann_hypothesis <->
     (forall rho theta, - (1 / 2) < rho < 1 / 2 ->
        cyl_eta_has_val rho theta cyl_zero ->
        spec_on_real_line
          (spec_coord (fst (cyl_to_strip rho theta)) (snd (cyl_to_strip rho theta))))) /\
  (forall v : cyl_sphere_val,
     let '(X, Y, Z) := cs_to_S2 v in X * X + Y * Y + Z * Z = 1) /\
  (forall lnB2 (v : bvcyl_ext),
     lnB2 <> 0 ->
     bvc_to_S2 (bvc_rebase_ext lnB2 v) = bvc_to_S2 v) /\
  (pp_to_S2 1%nat = (1, 0, 0) /\
   (forall p, (2 <= p)%nat ->
      let '(_, _, Z) := pp_to_S2 p in 0 < Z /\ Z < 1)) /\
  (u_closed_to_S1 0 = (1, 0) /\
   u_closed_to_S1 1 = (1, 0) /\
   u_closed_to_S1 u_sign_mirror = (-1, 0)) /\
  (forall xs : list (nat * Z),
     idele_log_norm (idele_principal xs) = 0 /\
     idele_norm (idele_principal xs) = 1).
Proof.
  assert (Hspec_cyl : forall rho theta,
    spec_on_real_line
      (spec_coord (fst (cyl_to_strip rho theta)) (snd (cyl_to_strip rho theta))) <->
    rho = 0).
  { intros rho theta.
    rewrite (proj1 (spec_on_real_line_iff
                      (fst (cyl_to_strip rho theta))
                      (snd (cyl_to_strip rho theta))
                      (0, 0))).
    unfold cyl_to_strip; cbn [fst]; lra. }
  destruct s2_unified_cylinder_closure as [Hcs [Hbvc [_ [Hpp _]]]].
  destruct closed_strip_and_circle_mirror_trichotomy as [HS1 _].
  destruct idele_and_spectral_collapse_consolidation as [Hprin _].
  split; [exact Hspec_cyl |].
  split.
  - rewrite riemann_iff_cyl_zero_on_mirror.
    split; intros H rho theta Hrho Hz.
    + apply (proj2 (Hspec_cyl rho theta)). exact (H rho theta Hrho Hz).
    + apply (proj1 (Hspec_cyl rho theta)). exact (H rho theta Hrho Hz).
  - split; [exact Hcs |].
    split; [exact Hbvc |].
    split; [exact Hpp |].
    split; [exact HS1 | exact Hprin].
Qed.

