(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108e1_GrhLayerCore.v — Typed Layer 1–4 GRH Contracts & SBP Witnesses
 *
 *  Core definitions and unconditional partial witnesses factored out of
 *  [P108e_GrhLayerContracts]:
 *    - Section 0: [riemann_hypothesis_mathlib_form] and equivalence to strip RH.
 *    - Sections 1–4: [Layer1_LandauDirichletContract], [Layer2_ModularPoincareContract],
 *      [Layer3_ChainedThetaLiftContract], [Layer4_TwistDeterminantContract].
 *    - Section 5: [layers_1_to_4_imply_grh_collision] end-to-end composition.
 *    - Section 6: Already-covered SBP Layer 1/2/3/4 witnesses.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia Ranalysis1.
From SBP Require Import N05_ContinuousLine N11_GaussianLine N13_SignedCFLine
                        N15_VonMangoldtLine N21_EisensteinLine N25_LogDerivRayLine
                        P00P_SbpLogHeights P00R_CylinderEquivalence P00R1_StarHeightSandwich
                        P00T_ArakelovDivisor P00V_SelmerCylinder
                        P00W_HeterodyneSeesaw P01_BaseVariantCylinder
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P03e_HalfSpacePolyhedron
                        P85f_ComplexDirichlet P85n_PrimeRemainderAbel
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87l_LandauCylinderCriterion
                        P87o_QuadraticDirichletCylinder
                        P87t_RamanujanCFError P87u_AllOddPrimePeriodZero
                        P87ab1_QuadLogDerivLandau P87ab2_RealPoleCFBridge
                        P87ac_VonMangoldtHetCF
                        P87ad1_GraySpectralPinpoint P87ad2_PolyhedronRelaxFejer
                        P87ae_EulerRamanujanKuttaka P87am_DirichletRamanujanKuttaka
                        P108a_RiemannStripEta P108c_GrhGapContract
                        P108d_GrhPolyhedronHetCF.
From SBP Require P102a_ScaleFilterCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 0. FULL-PLANE MATHLIB-EQUIVALENT RIEMANN HYPOTHESIS PREDICATE             *)
(** ========================================================================= *)

(** Critical-strip + off-strip characterization mirroring Mathlib's
    [Mathlib.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis]:
    every non-trivial zero of the completed/continued zeta function has
    [fst s = 1 / 2]. *)
Definition riemann_hypothesis_mathlib_form (zeta_full : C -> C) : Prop :=
  forall s : C,
    c_is_zero (zeta_full s) ->
    (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
    s <> (1, 0) ->
    fst s = 1 / 2.

(** Unconditional bridge: if a full-plane continuation [zeta_full] agrees with
    [eta_zero] inside [in_critical_strip] and has no non-trivial zeros outside
    [0 < fst s < 1], then [riemann_hypothesis_mathlib_form zeta_full] is
    equivalent to [P108a_RiemannStripEta.riemann_hypothesis]. *)
Theorem riemann_hypothesis_mathlib_iff_strip :
  forall zeta_full : C -> C,
    (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
    (forall s, ~ in_critical_strip s ->
       (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
       s <> (1, 0) ->
       ~ c_is_zero (zeta_full s)) ->
    (riemann_hypothesis_mathlib_form zeta_full <-> riemann_hypothesis).
Proof.
  intros zeta_full Hin Hout. split.
  - intros Hmath s Hstrip Heta.
    assert (Hz : c_is_zero (zeta_full s)) by (apply (proj2 (Hin s Hstrip)); exact Heta).
    assert (Hnt : ~ exists n : nat, s = (- 2 * INR (S n), 0)).
    { intros [n Heq]. destruct Hstrip as [Hgt0 _].
      rewrite Heq in Hgt0; cbn [fst] in Hgt0.
      pose proof (pos_INR n); rewrite S_INR in Hgt0; lra. }
    assert (Hn1 : s <> (1, 0)).
    { intros Heq. destruct Hstrip as [_ Hlt1].
      rewrite Heq in Hlt1; cbn [fst] in Hlt1; lra. }
    pose proof (Hmath s Hz Hnt Hn1) as Heqhalf.
    unfold u_sign_mirror; exact Heqhalf.
  - intros Hrh s Hz Hnt Hn1.
    destruct (Rlt_dec 0 (fst s)) as [Hgt0 | Hle0];
      [destruct (Rlt_dec (fst s) 1) as [Hlt1 | Hge1] |].
    + assert (Hstrip : in_critical_strip s) by (unfold in_critical_strip, in_unit_open; split; assumption).
      assert (Heta : eta_zero s) by (apply (proj1 (Hin s Hstrip)); exact Hz).
      exact (Hrh s Hstrip Heta).
    + exfalso. apply (Hout s); [unfold in_critical_strip, in_unit_open; lra | exact Hnt | exact Hn1 | exact Hz].
    + exfalso. apply (Hout s); [unfold in_critical_strip, in_unit_open; lra | exact Hnt | exact Hn1 | exact Hz].
Qed.

(** ========================================================================= *)
(** 1. LAYER 1 PLACEHOLDER: GENERAL DIRICHLET L(s, chi) & LANDAU CLOSURE      *)
(** ========================================================================= *)

Record Layer1_LandauDirichletContract
    (M : nat) (chi : nat -> cyl_val) (d : Z) (q : nat) (phi_q c_q : R) : Prop :=
  mk_layer1_landau_dirichlet {
    l1_is_char        : is_dirichlet_cyl M chi;
    l1_strip_conv     : forall s, 0 < fst s ->
                          exists L : C, c_lim (dirichlet_L_partial chi s) L;
    l1_landau_implies_zero_free :
      (forall eps, 0 < eps ->
         exists C0, 0 <= C0 /\
           forall X, (1 <= X)%nat ->
             prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
      (forall s L, 1 / 2 < fst s ->
         c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
      riemann_hypothesis
  }.

(** ========================================================================= *)
(** 2. LAYER 2 PLACEHOLDER: MODULAR CURVES, CUSP FORMS & POINCARE SERIES      *)
(** ========================================================================= *)

Record Layer2_ModularPoincareContract
    (Form : Type) (base : list R)
    (gamma_step : mat2 -> Prop) (eval : Form -> R -> R) : Prop :=
  mk_layer2_modular_poincare {
    l2_unimodular     : forall g, gamma_step g -> mat2_det g = 1%Z;
    l2_eisenstein_inv : forall s x y m n,
      0 < y -> (m <> 0%Z \/ n <> 0%Z) ->
      eisenstein_term s (x + 1) y m n = eisenstein_term s x y m (m + n)%Z /\
      eisenstein_term s (- x / (x * x + y * y)) (y / (x * x + y * y)) m n =
        eisenstein_term s x y n (- m)%Z;
    l2_inner_nonneg   : forall f, 0 <= inner_sum base (eval f) (eval f);
    l2_poincare_span  : forall (f : Form) diag off_diag,
      0 < diag -> Rabs off_diag <= diag / 2 ->
      0 < diag / 2 /\ diag / 2 <= diag + off_diag
  }.

(** ========================================================================= *)
(** 3. LAYER 3 PLACEHOLDER: CHAINED THETA LIFTS (THEOREM A -> P03b)           *)
(** ========================================================================= *)

Record Layer3_ChainedThetaLiftContract
    (A B C_sp : Type)
    (xs : list A) (ys : list B) (zs : list C_sp)
    (K1 : A -> B -> R) (K2 : B -> C_sp -> R)
    (d : Z) (q : nat) (phi_q c_q eps C0 : R) : Prop :=
  mk_layer3_chained_theta_lift {
    l3_seesaw_adj : forall f g,
      inner_sum ys (het_lift xs K1 f) g = inner_sum xs f (het_lift_adj ys K1 g);
    l3_chain_comp : forall f z,
      het_lift ys K2 (het_lift xs K1 f) z =
      het_lift xs (het_kernel_comp ys K1 K2) f z;
    l3_theorem_A_petersson :
      forall X, (1 <= X)%nat ->
      exists m h_main V delta rowDim err_hi diag off_diag,
        exp (ln (INR X) / 2) <= m /\
        PeterssonUpperCyl h_main V delta rowDim m
          (prime_remainder d q X phi_q c_q) err_hi diag off_diag
  }.

(** ========================================================================= *)
(** 4. LAYER 4 PLACEHOLDER: REGULAR TWISTS & DETERMINANT LOWER BOUND (B + C)  *)
(** ========================================================================= *)

Record Layer4_TwistDeterminantContract
    (Place : Type) (pbase : Place -> R)
    (arch_norm : R -> R) (pnorm : Place -> R -> R)
    (d : Z) (q : nat) (phi_q c_q eps C0 : R) : Prop :=
  mk_layer4_twist_determinant {
    l4_C0_nonneg : 0 <= C0;
    l4_theorems_BC_collision_ready :
      forall X, (1 <= X)%nat ->
      exists m h_main V delta rowDim err_lo err_hi diag off_diag,
        exp (ln (INR X) / 2) <= m /\
        err_lo + err_hi <= C0 * exp (eps * ln (INR X)) /\
        SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo /\
        PeterssonUpperCyl h_main V delta rowDim m
          (prime_remainder d q X phi_q c_q) err_hi diag off_diag
  }.

(** ========================================================================= *)
(** 5. END-TO-END COMPOSITION: LAYERS 1–4 -> GrhGlobalGaps -> RH / GRH        *)
(** ========================================================================= *)

Theorem layers_1_to_4_imply_grh_collision :
  forall (M : nat) (chi : nat -> cyl_val)
         (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (d : Z) (q : nat) (phi_q c_q : R),
    Layer1_LandauDirichletContract M chi d q phi_q c_q ->
    (forall eps, 0 < eps ->
       exists C0, Layer4_TwistDeterminantContract Place pbase arch_norm pnorm d q phi_q c_q eps C0) ->
    (forall eps, 0 < eps ->
       exists C0, 0 <= C0 /\
         forall X, (1 <= X)%nat ->
           exists m h_main V delta rowDim err_lo err_hi diag off_diag,
             GrhGlobalGaps Place pbase arch_norm pnorm
               (INR X) eps C0 m h_main V delta rowDim
               (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag /\
             prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
    riemann_hypothesis.
Proof.
  intros M chi Place pbase arch_norm pnorm d q phi_q c_q L1 HL4.
  assert (Hdecay : forall eps, 0 < eps ->
    exists C0, 0 <= C0 /\
      forall X, (1 <= X)%nat ->
        exists m h_main V delta rowDim err_lo err_hi diag off_diag,
          GrhGlobalGaps Place pbase arch_norm pnorm
            (INR X) eps C0 m h_main V delta rowDim
            (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag /\
          prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))).
  { intros eps Heps.
    destruct (HL4 eps Heps) as [C0 L4].
    exists C0. split; [exact (l4_C0_nonneg _ _ _ _ _ _ _ _ _ _ L4) |].
    intros X HX.
    destruct (l4_theorems_BC_collision_ready _ _ _ _ _ _ _ _ _ _ L4 X HX)
      as (m & h_main & V & delta & rowDim & err_lo & err_hi & diag & off_diag & Hm & Hbud & HS & HP).
    assert (HXpos : 0 < INR X) by (apply lt_0_INR; lia).
    assert (HG : GrhGlobalGaps Place pbase arch_norm pnorm
                   (INR X) eps C0 m h_main V delta rowDim
                   (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag).
    { apply mk_grh_global_gaps; try assumption.
      exact (l4_C0_nonneg _ _ _ _ _ _ _ _ _ _ L4). }
    exists m, h_main, V, delta, rowDim, err_lo, err_hi, diag, off_diag.
    split; [exact HG |].
    exact (grh_gaps_imply_prime_remainder_decay
             Place pbase arch_norm pnorm d q X phi_q c_q eps C0
             m h_main V delta rowDim err_lo err_hi diag off_diag HG). }
  assert (Hdecay_simple : forall eps, 0 < eps ->
    exists C0, 0 <= C0 /\
      forall X, (1 <= X)%nat ->
        prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))).
  { intros eps Heps. destruct (Hdecay eps Heps) as [C0 [HC0 HX]].
    exists C0. split; [exact HC0 |].
    intros X HXg.
    destruct (HX X HXg) as (m & h_main & V & delta & rowDim & err_lo & err_hi & diag & off_diag & _ & Hle).
    exact Hle. }
  destruct (l1_landau_implies_zero_free _ _ _ _ _ _ L1 Hdecay_simple) as [HLnz Hrh].
  split; [exact Hdecay | split; [exact HLnz | exact Hrh]].
Qed.

(** ========================================================================= *)
(** 6. ALREADY-COVERED SBP WITNESSES (SURFACED BY MEMRISTOR-CNN MATCHER)      *)
(** ========================================================================= *)

(** Layer 2 witness: unconditionally constructs a concrete
    [Layer2_ModularPoincareContract] instance using [N13_SignedCFLine]
    unimodular Kuttaka matrices, [N21_EisensteinLine] [T]/[S] invariance,
    [P03a_SiegelBoundCylinder.het_lift_norm_sq_nonneg], and
    [P03b_PeterssonBoundCylinder.petersson_second_moment_pos]. *)
Theorem layer2_modular_poincare_discharged :
  forall (A : Type) (xs : list A) (ys : list R) (K : A -> R -> R),
    Layer2_ModularPoincareContract
      (A -> R) ys
      (fun g => g = mat2_id \/ g = mat2_mul (kuttaka_mat (- 2)%Z) (kuttaka_mat 0%Z))
      (fun f => het_lift xs K f).
Proof.
  intros A xs ys K.
  apply mk_layer2_modular_poincare.
  - intros g [-> | ->].
    + unfold mat2_id, mat2_det; cbn [m11 m12 m21 m22]; ring.
    + rewrite mat2_det_mul, !kuttaka_mat_det. reflexivity.
  - intros s x y m n Hy Hmn. split.
    + apply eisenstein_term_T_invar.
    + apply eisenstein_term_S_invar; assumption.
  - intros f. apply het_lift_norm_sq_nonneg.
  - intros _ diag off_diag Hdiag Hoff.
    exact (petersson_second_moment_pos diag off_diag Hdiag Hoff).
Qed.

(** Layer 3 partial witness: unconditionally discharges [l3_seesaw_adj] and
    [l3_chain_comp] for arbitrary spaces and kernels via [P00W_HeterodyneSeesaw]. *)
Theorem layer3_seesaw_and_chain_discharged :
  forall (A B C_sp : Type)
         (xs : list A) (ys : list B)
         (K1 : A -> B -> R) (K2 : B -> C_sp -> R),
    (forall f g,
       inner_sum ys (het_lift xs K1 f) g = inner_sum xs f (het_lift_adj ys K1 g)) /\
    (forall f z,
       het_lift ys K2 (het_lift xs K1 f) z =
       het_lift xs (het_kernel_comp ys K1 K2) f z).
Proof.
  intros A B C_sp xs ys K1 K2. split.
  - intros f g. apply heterodyne_seesaw_exact.
  - intros f z. apply heterodyne_lift_chain_exact.
Qed.

(** Layer 1 partial witness: unconditionally discharges [l1_is_char] ([P87o]),
    full [Re(s) > 0] convergence [l1_strip_conv] ([P87u]), height-CF
    [Un_cv] convergence ([P87am3]), and the all-t critical-strip zero-free
    collar ([P87am4]) for every odd prime quadratic character [qleg_cyl p]. *)
Theorem layer1_odd_prime_char_and_strip_discharged :
  forall p : Z, Z.prime p -> (2 < p)%Z ->
    is_dirichlet_cyl (Z.to_nat p) (qleg_cyl p) /\
    (forall s, 0 < fst s -> exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) s) L) /\
    (forall t, exists L : R,
       0 <= L /\
       Un_cv (fun k => gcf_p (ram_ln_a (dirichlet_height_cf_u p t)) ram_ln_b k /
                       gcf_q (ram_ln_a (dirichlet_height_cf_u p t)) ram_ln_b k) L) /\
    (exists B0_p B1_p : R,
       8 <= B0_p /\ 0 < B1_p /\
       forall t : R,
         let u := dirichlet_height_cf_u p t in
         let D_chi := B0_p + B1_p * pow (ln ((1 + u) / (1 - u))) 9 in
         let C_chi := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D_chi) 1 in
         let delta_chi := rm12 C_chi / rm22 C_chi in
         (0 < rm22 C_chi /\ rmat2_det C_chi = - 1) /\
         (0 < delta_chi /\ delta_chi <= 1 / 8 /\
          (/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs t + 3))) 9 <= delta_chi) /\
         (forall sg, 1 - delta_chi < sg <= 1 ->
            ~ (exists L, c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L /\ c_is_zero L))).
Proof.
  intros p Hp Hp2.
  split; [exact (qleg_cyl_is_dirichlet p Hp Hp2) |].
  split; [intros s Hs; exact (qleg_all_odd_prime_L_converges_re_pos p s Hp Hp2 Hs) |].
  split; [intros t; exact (dirichlet_height_cf_ram_ln_converges p t Hp2) |].
  exact (qleg_dirichlet_unconditional_zero_free_collar_cf p Hp Hp2).
Qed.

(** Layer 4 partial witness at Chebyshev O(X) scale ([m = 1]): unconditionally
    discharges the two-sided [SiegelLowerCyl] + [PeterssonUpperCyl] collision
    and blind Fejer projection at budget [B = (4 * ln 2 + 1) * INR X + 1].
    (The remaining open mathematical gap is tightening [m = 1, B = O(X)] to
    [exp (ln X / 2) <= m, B = C0 * exp (eps * ln X)] in [l4_theorems_BC_collision_ready]
    together with [l1_landau_implies_zero_free].) *)
Theorem layer4_chebyshev_scale_witness :
  forall d q X, (1 <= q)%nat -> (1 <= X)%nat ->
    let B := (4 * ln 2 + 1) * INR X + 1 in
    Rabs (chebyshev_prog_remainder d q X) <= (4 * ln 2 + 1) * INR X /\
    exists h_main V_norm err_lo err_hi,
      in_polyhedron (grh_force_polyhedron_2sided B 1 1 (chebyshev_prog_remainder d q X))
                    [h_main; V_norm; err_lo; err_hi] /\
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     h_main V_norm 0 1 err_lo /\
      PeterssonUpperCyl h_main V_norm 0 1 1 (Rabs (chebyshev_prog_remainder d q X)) err_hi 1 0 /\
      Rabs (chebyshev_prog_remainder d q X) <= (B - 1) / 1.
Proof.
  intros d q X Hq HX B.
  pose proof (chebyshev_prog_remainder_O_X d q X Hq HX) as Hbd.
  split; [exact Hbd |].
  assert (Hfeas : 1 * Rabs (chebyshev_prog_remainder d q X) + 1 <= B) by (unfold B; lra).
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff B 1 1
                     (chebyshev_prog_remainder d q X) ltac:(lra)) Hfeas)
    as [h_main [V_norm [err_lo [err_hi Hp]]]].
  assert (Hoff0 : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
  destruct (grh_force_polyhedron_2sided_to_seesaw_cylinders
              B 1 1 0 (chebyshev_prog_remainder d q X)
              h_main V_norm err_lo err_hi ltac:(lra) ltac:(lra) Hoff0 Hp)
    as [_ [HS [HP Hrem]]].
  exists h_main, V_norm, err_lo, err_hi.
  split; [exact Hp | split; [exact HS | split; [exact HP | exact Hrem]]].
Qed.
