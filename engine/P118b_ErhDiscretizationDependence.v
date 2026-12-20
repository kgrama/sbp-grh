(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P118b_ErhDiscretizationDependence.v — ERH Twin of P116f:
 *   ERH Solution / Regularity Depends Directly on How Discretized
 *
 *  Constructs the exact ERH counterpart to
 *  [P116f_NDNavierStokesKuttakaCF.ns_blowup_depends_on_how_solved] on the
 *  SAME primitive quadratic character [chi_5 = qleg 5]:
 *    1. Additive N=3 Dirichlet truncation:
 *         [dirichlet_L_partial (qleg_cyl 5) (sg_star, 0) 3 = (0, 0)] at an
 *         exact off-line real zero [1/2 < sg_star < 1] inside the critical strip.
 *    2. Multiplicative finite Euler sieve discretization ([euler_sieve_denom]):
 *         Unconditionally zero-free on the entire half-plane [0 < Re(s)] for
 *         every finite prime list [PrimeDescList ps], including the exact same
 *         primes [[3; 2]] at [sg_star].
 *    3. Hermitian Gray-mirror Kuttaka spectral discretization ([cf_kuttaka_op]):
 *         Every nonzero eigenmode has purely real eigenvalue [snd lam = 0],
 *         locks [fst s = 1/2], antipode [u_closed_to_S1 (1/2) = (-1, 0)], and
 *         Cayley circle image [c_norm2 (cayley_S1 ...) = 1].
 *    4. Projective Kuttaka rebase vs Signed/Stieltjes CF on the [chi_5] prime
 *         fluctuation field [prime_compact_field_eps 5 c_q eps]:
 *         Signed affine CF poles at [Q_2 = 0], Stieltjes CF keeps [0 < Q_k],
 *         and projective Kuttaka rebasing is globally bounded by 1 for all [eps].
 *    5. Self-contained pure-math discretization dependence on [chi_5] without
 *       hardware or CNN bridge axioms.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine
                        N05b_ContinuousCircle N09a_PrimeSieveLine N12_QuadraticLine
                        N13_SignedCFLine N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax
                        P85e_EulerSieve P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P87ad1_GraySpectralPinpoint P87an1_ComplexPrimitiveCylCore
                        P87d_EtaZeroMirror
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P108a_RiemannStripEta P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108n_HilbertPolyaCircleClosure P108s_FiniteConductorIdealChar
                        P108t1_CoprimeEulerSieveL P108t_PrimitiveConductorGrhDescent
                        P108u1_EisensteinChi3Core P108u_EisensteinDedekindZetaErh
                        P108v1_QuadraticDedekindCore P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh P116a_MillenniumFrameworks
                        P116d_MillenniumStructuralClosure P116f_NDNavierStokesKuttakaCF.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ADDITIVE TRUNCATION OF PRIMITIVE CHI_5 FAILS ERH INSIDE (1/2, 1)       *)
(** ========================================================================= *)

Lemma Zprime_5 : Z.prime 5%Z.
Proof.
  exact (proj1 (is_prime_natb_iff_Zprime 5%nat) eq_refl).
Qed.

Lemma qleg_5_123 :
  qleg 5%Z 1%Z = 1%Z /\ qleg 5%Z 2%Z = (-1)%Z /\ qleg 5%Z 3%Z = (-1)%Z.
Proof.
  repeat split; reflexivity.
Qed.

Lemma qleg_cyl_5_decode_123 :
  cyl_decode (qleg_cyl 5%Z 1%nat) = (1, 0) /\
  cyl_decode (qleg_cyl 5%Z 2%nat) = (-1, 0) /\
  cyl_decode (qleg_cyl 5%Z 3%nat) = (-1, 0).
Proof.
  destruct qleg_5_123 as [H1 [H2 H3]].
  repeat split; unfold qleg_cyl; rewrite (quad_val_to_cyl_decode _ (qleg_range 5%Z _));
    [change (Z.of_nat 1) with 1%Z; rewrite H1
    | change (Z.of_nat 2) with 2%Z; rewrite H2
    | change (Z.of_nat 3) with 3%Z; rewrite H3]; reflexivity.
Qed.

Definition chi5_add3_real (sg : R) : R :=
  1 - exp (- sg * ln 2) - exp (- sg * ln 3).

Lemma dirichlet_L_partial_chi5_3_real : forall sg : R,
  dirichlet_L_partial (qleg_cyl 5%Z) (sg, 0) 3%nat = (chi5_add3_real sg, 0).
Proof.
  intro sg.
  destruct qleg_cyl_5_decode_123 as [Hd1 [Hd2 Hd3]].
  unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
  rewrite Hd1, Hd2, Hd3, nat_cpow_neg_one.
  unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
  replace (INR 2) with 2 by (cbn [INR]; ring).
  replace (INR 3) with 3 by (cbn [INR]; ring).
  destruct (ccx_0_1_eval (- sg * ln 2) (- 0 * ln 2)) as [Hr2 Hi2].
  destruct (ccx_0_1_eval (- sg * ln 3) (- 0 * ln 3)) as [Hr3 Hi3].
  rewrite Hr2, Hi2, Hr3, Hi3.
  replace (- 0 * ln 2) with 0 by ring.
  replace (- 0 * ln 3) with 0 by ring.
  rewrite cos_0, sin_0.
  unfold c_zero, c_one, c_add, c_mul, chi5_add3_real; cbn [fst snd].
  apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma chi5_add3_real_continuous : continuity chi5_add3_real.
Proof.
  intro x; unfold chi5_add3_real.
  assert (Hid : continuity_pt (fun u : R => u) x).
  { intros eps Heps; exists eps; split; [exact Heps |]; intros y [_ Hy]; exact Hy. }
  apply continuity_pt_minus.
  - apply continuity_pt_minus; [apply continuity_pt_const; unfold constant; reflexivity |].
    apply (continuity_pt_comp (fun y => - y * ln 2) exp).
    + apply continuity_pt_mult;
        [apply continuity_pt_opp; exact Hid | apply continuity_pt_const; unfold constant; reflexivity].
    + apply derivable_continuous_pt, derivable_pt_exp.
  - apply (continuity_pt_comp (fun y => - y * ln 3) exp).
    + apply continuity_pt_mult;
        [apply continuity_pt_opp; exact Hid | apply continuity_pt_const; unfold constant; reflexivity].
    + apply derivable_continuous_pt, derivable_pt_exp.
Qed.

Lemma chi5_add3_real_half_neg : chi5_add3_real (1 / 2) < 0.
Proof.
  unfold chi5_add3_real.
  set (u := exp (- (1 / 2) * ln 2)).
  set (v := exp (- (1 / 2) * ln 3)).
  assert (Hu_pos : 0 < u) by (unfold u; apply exp_pos).
  assert (Hv_pos : 0 < v) by (unfold v; apply exp_pos).
  assert (Hu_sq : u * u = 1 / 2).
  { unfold u; rewrite <- exp_plus.
    replace (- (1 / 2) * ln 2 + - (1 / 2) * ln 2) with (- ln 2) by field.
    rewrite exp_Ropp, exp_ln; lra. }
  assert (Hv_sq : v * v = 1 / 3).
  { unfold v; rewrite <- exp_plus.
    replace (- (1 / 2) * ln 3 + - (1 / 2) * ln 3) with (- ln 3) by field.
    rewrite exp_Ropp, exp_ln; lra. }
  assert (Hu_gt : 7 / 10 < u) by nra.
  assert (Hv_gt : 1 / 2 < v) by nra.
  lra.
Qed.

Lemma chi5_add3_real_one_pos : 0 < chi5_add3_real 1.
Proof.
  unfold chi5_add3_real.
  assert (H2 : exp (Ropp 1 * ln 2) = / 2)
    by (replace (Ropp 1 * ln 2) with (- ln 2) by ring; rewrite exp_Ropp, exp_ln; lra).
  assert (H3 : exp (Ropp 1 * ln 3) = / 3)
    by (replace (Ropp 1 * ln 3) with (- ln 3) by ring; rewrite exp_Ropp, exp_ln; lra).
  rewrite H2, H3; lra.
Qed.

Theorem additive_chi5_N3_has_exact_offline_strip_zero :
  exists sg_star : R,
    1 / 2 < sg_star < 1 /\
    in_critical_strip (sg_star, 0) /\
    sg_star <> 1 / 2 /\
    c_is_zero (dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat) /\
    c_is_zero (dirichlet_L_partial (phase_char_cyl 5%Z (qphase 5%Z)) (sg_star, 0) 3%nat).
Proof.
  assert (Hlt : (1 / 2 < 1)%R) by lra.
  destruct (IVT chi5_add3_real (1 / 2) 1 chi5_add3_real_continuous Hlt
              chi5_add3_real_half_neg chi5_add3_real_one_pos) as [sg_star [[Hlo Hhi] Hzero]].
  assert (Hgt_half : 1 / 2 < sg_star).
  { destruct (Req_dec sg_star (1 / 2)) as [Heq | Hne]; [| lra].
    rewrite Heq in Hzero; pose proof chi5_add3_real_half_neg; lra. }
  assert (Hlt_one : sg_star < 1).
  { destruct (Req_dec sg_star 1) as [Heq | Hne]; [| lra].
    rewrite Heq in Hzero; pose proof chi5_add3_real_one_pos; lra. }
  destruct (qphase_is_primitive_and_eq 5%Z Zprime_5 ltac:(lia)) as [_ [_ Hpart]].
  exists sg_star; split; [lra |]; split; [unfold in_critical_strip, in_unit_open; cbn [fst]; lra |]; split; [lra |]; split.
  - unfold c_is_zero; rewrite dirichlet_L_partial_chi5_3_real, Hzero; reflexivity.
  - rewrite Hpart; unfold c_is_zero; rewrite dirichlet_L_partial_chi5_3_real, Hzero; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. MULTIPLICATIVE FINITE EULER DISCRETIZATION IS ZERO-FREE ON Re(s) > 0   *)
(** ========================================================================= *)

Lemma primes_3_2_PrimeDescList : PrimeDescList [3%nat; 2%nat].
Proof.
  apply PDL_cons; [reflexivity | intros q [<- | []]; lia |].
  apply PDL_cons; [reflexivity | intros q [] |].
  apply PDL_nil.
Qed.

Theorem multiplicative_euler_discretization_zero_free :
  forall (ps : list nat) (f : nat) (phi : nat -> cyl_val) (s : C),
    PrimeDescList ps ->
    (1 <= f)%nat ->
    is_dirichlet_cyl f phi ->
    0 < fst s ->
    ~ c_is_zero (euler_sieve_denom ps phi s).
Proof.
  intros ps f phi s Hps Hf Hphi Hsg.
  induction Hps as [| p rest Hp _ Hrest IH].
  - cbn [euler_sieve_denom]; unfold c_is_zero, c_one, c_zero.
    intro Heq; inversion Heq; lra.
  - cbn [euler_sieve_denom].
    assert (HpZ : Z.prime (Z.of_nat p)) by (exact (proj1 (is_prime_natb_iff_Zprime p) Hp)).
    pose proof (Z.prime_ge_2 _ HpZ) as Hp2Z.
    assert (Hfac_nz : c_sub c_one (c_mul (cyl_decode (sieve_cyl rest phi p)) (nat_cpow_neg p s)) <> c_zero)
      by (apply euler_factor_cyl_nonzero_re_pos;
          [lia | apply sieve_cyl_unit_or_zero, (dchi_unit f phi Hphi) | exact Hsg]).
    intro Hz; unfold c_is_zero in Hz.
    apply (proj1 (P87d_EtaZeroMirror.c_mul_zero_iff _ _)) in Hz as [Hz1 | Hz2];
      [exact (Hfac_nz Hz1) | exact (IH Hz2)].
Qed.

(** ========================================================================= *)
(** 3. HERMITIAN GRAY-MIRROR KUTTAKA DISCRETIZATION LOCKS Re(s) = 1/2         *)
(** ========================================================================= *)

Theorem hermitian_gray_kuttaka_discretization_locks_critical_line :
  forall (W_op : Z) (gs : list Z) (alpha : R) (V : Z -> R) (f : Z -> C) (lam : C),
    (1 <= W_op)%Z ->
    gs <> [] ->
    (forall g : Z, cf_kuttaka_op W_op alpha V f g = c_mul lam (f g)) ->
    0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) ->
    let s : C := (u_sign_mirror, fst lam) in
    is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V) /\
    snd lam = 0 /\
    fst s = 1 / 2 /\
    u_closed_to_S1 (fst s) = (-1, 0) /\
    c_norm2 (cayley_S1 lam) = 1 /\
    c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1.
Proof.
  intros W_op gs alpha V f lam HW Hgs Heig Hnorm s.
  pose proof (cf_kuttaka_op_hermitian W_op gs alpha V) as Hherm.
  destruct (hilbert_polya_self_adj_eigenvalue_real
              (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V) f lam Hherm Heig Hnorm)
    as [Hreal _].
  destruct (hermitian_eigenvalue_on_cayley_S1
              (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V) f lam Hherm Heig Hnorm)
    as [_ Hcay_lam].
  assert (Hden_s : 0 < c_norm2 (cayley_S1_den (snd s, u_sign_mirror - fst s))).
  { unfold cayley_S1_den, P108n_HilbertPolyaCircleClosure.c_norm2, s; cbn [fst snd].
    replace (u_sign_mirror - u_sign_mirror) with 0 by ring; nra. }
  assert (Hs_real : snd (snd s, u_sign_mirror - fst s) = 0)
    by (unfold s; cbn [fst snd]; ring).
  split; [exact Hherm |]; split; [exact Hreal |]; split; [reflexivity |]; split.
  - unfold s, u_sign_mirror; cbn [fst]; exact u_closed_to_S1_sign_mirror_antipode.
  - split; [exact Hcay_lam |].
    exact (proj2 (cayley_S1_unit_circle_iff_real _ Hden_s) Hs_real).
Qed.

(** ========================================================================= *)
(** 4. MASTER DISCRETIZATION-DEPENDENCE THEOREM FOR ERH                       *)
(** ========================================================================= *)

Theorem erh_solution_depends_on_how_discretized :
  forall (c_q : R) (W_op : Z) (gs : list Z) (alpha v0 nu : R),
    (1 <= W_op)%Z -> gs <> [] -> 0 < nu ->
    (* 1. Same primitive character chi_5 = (./5) on both cylinder and phase line *)
    (is_primitive_mod 5%nat (qleg_cyl 5%Z) /\
     is_primitive_phase_char 5%Z (qphase 5%Z)) /\
    (* 2. Additive N=3 discretization vanishes off-line inside (1/2, 1), while
          multiplicative Euler discretization on the same primes [3; 2] stays nonzero *)
    (exists sg_star : R,
       1 / 2 < sg_star < 1 /\
       in_critical_strip (sg_star, 0) /\
       sg_star <> 1 / 2 /\
       c_is_zero (dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat) /\
       ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl 5%Z) (sg_star, 0))) /\
    (* 3. Finite multiplicative Euler discretization is zero-free on all Re(s) > 0 *)
    (forall (ps : list nat) (s : C),
       PrimeDescList ps -> 0 < fst s -> ~ c_is_zero (euler_sieve_denom ps (qleg_cyl 5%Z) s)) /\
    (* 4. Hermitian Gray-mirror Kuttaka spectral discretization locks all eigenmodes to Re(s) = 1/2 *)
    ((forall (V : Z -> R) (f : Z -> C) (lam : C),
        (forall g : Z, cf_kuttaka_op W_op alpha V f g = c_mul lam (f g)) ->
        0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) ->
        snd lam = 0 /\
        fst (u_sign_mirror, fst lam) = 1 / 2 /\
        u_closed_to_S1 (fst (u_sign_mirror, fst lam)) = (-1, 0) /\
        c_norm2 (cayley_S1 lam) = 1) /\
     (let H := cf_kuttaka_op W_op alpha (fun _ => v0) in
      let f_plus : Z -> C := fun _ => (1, 0) in
      let f_minus : Z -> C := fun g => (if Z.ltb g (not_msb W_op g) then 1 else -1, 0) in
      is_hermitian (gray_mirror_grid W_op gs) H /\
      (forall g, H f_plus g = c_mul (v0 + alpha, 0) (f_plus g)) /\
      0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f_plus f_plus) /\
      (forall g, H f_minus g = c_mul (v0 - alpha, 0) (f_minus g)) /\
      0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f_minus f_minus))) /\
    (* 5. Projective Kuttaka rebase vs signed/Stieltjes CF on the chi_5 prime field *)
    ((forall eps : R,
        ~ ns_blowup_dual_pinpoint (fun t => Rabs (kuttaka_rebase_val (prime_compact_field_eps 5%Z c_q eps t) 1))) /\
     (let b_const := nu * (ns_shell_k 0 * ns_shell_k 0) in
      let b_seq (_ : nat) := b_const in
      let a_neg (_ : nat) := - (b_const * b_const) in
      let a_pos (_ : nat) := b_const * b_const in
      kcf_Q a_neg b_seq 2%nat = 0 /\ kcf_P a_neg b_seq 2%nat <> 0 /\
      (forall k : nat, pow b_const k <= kcf_Q a_pos b_seq k /\ 0 < kcf_Q a_pos b_seq k))).
Proof.
  intros c_q W_op gs alpha v0 nu HW Hgs Hnu.
  pose proof (qleg_cyl_is_primitive_mod 5%Z Zprime_5 ltac:(lia)) as Hprim5.
  destruct (qphase_is_primitive_and_eq 5%Z Zprime_5 ltac:(lia)) as [Hph5 _].
  pose proof (qleg_cyl_is_dirichlet 5%Z Zprime_5 ltac:(lia)) as Hdchi5.
  split; [exact (conj Hprim5 Hph5) |].
  split.
  - destruct additive_chi5_N3_has_exact_offline_strip_zero as [sg_star [Hrng [Hstr [Hne [Hz _]]]]].
    exists sg_star; split; [exact Hrng |]; split; [exact Hstr |]; split; [exact Hne |]; split; [exact Hz |].
    apply (multiplicative_euler_discretization_zero_free [3%nat; 2%nat] 5%nat (qleg_cyl 5%Z) (sg_star, 0)
             primes_3_2_PrimeDescList ltac:(lia) Hdchi5).
    cbn [fst]; lra.
  - split.
    + intros ps s Hps Hs.
      exact (multiplicative_euler_discretization_zero_free ps 5%nat (qleg_cyl 5%Z) s Hps ltac:(lia) Hdchi5 Hs).
    + split.
      * split.
        -- intros V f lam Heig Hnorm.
           destruct (hermitian_gray_kuttaka_discretization_locks_critical_line W_op gs alpha V f lam HW Hgs Heig Hnorm)
             as [_ [Hrl [Hfs [Hs1 [Hc _]]]]].
           exact (conj Hrl (conj Hfs (conj Hs1 Hc))).
        -- exact (cf_kuttaka_const_eigenmodes W_op gs v0 alpha HW Hgs).
      * split.
        -- intro eps; intros [T [_ Hreb]].
           destruct (Hreb 1) as [t [_ Ht1]].
           assert (Hnz : ~ (prime_compact_field_eps 5%Z c_q eps t = 0 /\ 1 = 0)) by lra.
           pose proof (proj1 (kuttaka_rebase_globally_bounded _ _ Hnz)); lra.
        -- destruct (ns_blowup_depends_on_how_solved nu Hnu) as [HQ2 [HP2 [_ [_ [_ [_ Hst]]]]]].
           exact (conj HQ2 (conj HP2 Hst)).
Qed.
