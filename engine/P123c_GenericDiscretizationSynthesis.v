(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P123c_GenericDiscretizationSynthesis.v — Generic Discretization Theorems,
 *   Non-Vacuous Conformal L-Metric Equivalents of RH, and Ancillary Spectral Model.
 *
 *  Contents:
 *    1. Generic input-discretization separation:
 *       - Arbitrary real Dirichlet polynomial IVT off-line zero theorem.
 *       - Generic 3-term character (phi(1)=1, phi(2)=phi(3)=-1) vs. arbitrary
 *         finite multiplicative Euler sieve on Re(s) > 0, with concrete Appendix
 *         instantiations at p = 5, 19, 29 (family p == 5, 19 mod 24).
 *    2. Ancillary finite spectral discretization model (Hilbert-Polya map
 *       s(lam) = 1/2 + i*lam = (1/2 - Im(lam), Re(lam))):
 *       - Hermitian Gray-mirror Kuttaka operator => Im(lam) = 0 => Re(s(lam)) = 1/2
 *         (proved from Hermiticity, NOT set by definition).
 *       - Non-Hermitian complex-potential contrast => Re(s(lam)) = 1/2 + delta in (1/2, 1).
 *       - No correspondence with zeros of any L-function is claimed here.
 *    3. Generic Selberg-class obstructions:
 *       - Half-integer non-integrality & density saturation for all m + 1/2 > 3.
 *       - Strict prime-sum non-orthogonality over arbitrary nonempty prime lists (d >= 5).
 *    4. Generic two-sided conformal L-metric compact-ray equivalence & RH equivalents:
 *       - Explicit proof that eta_factor(1, 2*pi*k / ln 2) = 0 for all k in Z,
 *         explaining why an [a, 2] eta-ray connection bound fails for all t.
 *       - Generic iff between non-vanishing on [a, b] and a one-sided radial
 *         Christoffel bound Gamma^0_{00} <= M (compactness <-> N25 Gronwall).
 *       - Non-vacuous RH equivalent for zeta on t <> 0 (avoiding 1 - 2^(1-s) zeros).
 *       - Non-vacuous right-half zero-free iff for quadratic L(s, chi_p) on all t in R.
 *       - Bundled machine-checked RH equivalents (conformal zeta metric, mirror fixpoint,
 *         2^(-s) term norm, polar cylinder ring, Cayley S^1 unit circle).
 *       - Generic 4-part discretization synthesis (pairing P125 3-regime stability).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Ranalysis1 Rtopology Rtrigo1 Lra.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine N08_SentinelLine
                        N09a_PrimeSieveLine N12_QuadraticLine
                        N25_LogDerivRayLine N33_TensorGeometryLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta P87am2_DirichletEuler341
                        P87ad1_GraySpectralPinpoint
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P108a_RiemannStripEta P108b_RiemannCylinderSpine
                        P108h_CfKuttakaSpectralOp P108n_HilbertPolyaCircleClosure
                        P108t1_CoprimeEulerSieveL
                        P116j_UnforcedNsErhEmbodiment
                        P118b_ErhDiscretizationDependence
                        P120_UniversalSolverWitness
                        P121_TensorGeometryGrh
                        P122_SelbergClassCounterexamples
                        P125_DiscretizationStabilityClosures.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERIC INPUT-DISCRETIZATION SEPARATION                                *)
(** ========================================================================= *)

Fixpoint real_dirichlet_poly (a : nat -> R) (N : nat) (sg : R) : R :=
  match N with
  | O => 0
  | S k => real_dirichlet_poly a k sg + a (S k) * exp (- sg * ln (INR (S k)))
  end.

Lemma continuity_pt_id_local : forall x : R, continuity_pt (fun u : R => u) x.
Proof.
  intros x eps Heps; exists eps; split; [exact Heps |]; intros y [_ Hy]; exact Hy.
Qed.

Lemma real_dirichlet_poly_continuous : forall a N,
  continuity (real_dirichlet_poly a N).
Proof.
  intros a N; induction N as [| k IH]; intro x; cbn [real_dirichlet_poly].
  - apply continuity_pt_const; unfold constant; reflexivity.
  - apply continuity_pt_plus; [exact (IH x) |].
    apply continuity_pt_mult; [apply continuity_pt_const; unfold constant; reflexivity |].
    apply (continuity_pt_comp (fun y => - y * ln (INR (S k))) exp).
    + apply continuity_pt_mult;
        [apply continuity_pt_opp, continuity_pt_id_local
        | apply continuity_pt_const; unfold constant; reflexivity].
    + apply derivable_continuous_pt, derivable_pt_exp.
Qed.

Theorem generic_real_dirichlet_poly_offline_zero : forall (a : nat -> R) (N : nat),
  real_dirichlet_poly a N (1 / 2) < 0 ->
  0 < real_dirichlet_poly a N 1 ->
  exists sg_star : R,
    1 / 2 < sg_star < 1 /\
    in_critical_strip (sg_star, 0) /\
    real_dirichlet_poly a N sg_star = 0.
Proof.
  intros a N Hneg Hpos.
  destruct (IVT (real_dirichlet_poly a N) (1 / 2) 1
              (real_dirichlet_poly_continuous a N) ltac:(lra) Hneg Hpos)
    as [sg_star [[Hlo Hhi] Hz]].
  assert (Hgt : 1 / 2 < sg_star).
  { destruct (Req_dec sg_star (1 / 2)) as [-> | ?]; lra. }
  assert (Hlt : sg_star < 1).
  { destruct (Req_dec sg_star 1) as [-> | ?]; lra. }
  exists sg_star; split; [lra | split; [unfold in_critical_strip, in_unit_open; cbn [fst]; lra | exact Hz]].
Qed.

Lemma dirichlet_L_partial_3_real_of_123 : forall (phi : nat -> cyl_val) (sg : R),
  cyl_decode (phi 1%nat) = (1, 0) ->
  cyl_decode (phi 2%nat) = (-1, 0) ->
  cyl_decode (phi 3%nat) = (-1, 0) ->
  dirichlet_L_partial phi (sg, 0) 3%nat = (chi5_add3_real sg, 0).
Proof.
  intros phi sg Hd1 Hd2 Hd3.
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

Theorem generic_3term_char_offline_zero_vs_euler_sieve :
  forall (f : nat) (phi : nat -> cyl_val),
    (1 <= f)%nat ->
    is_dirichlet_cyl f phi ->
    cyl_decode (phi 1%nat) = (1, 0) ->
    cyl_decode (phi 2%nat) = (-1, 0) ->
    cyl_decode (phi 3%nat) = (-1, 0) ->
    exists sg_star : R,
      1 / 2 < sg_star < 1 /\
      in_critical_strip (sg_star, 0) /\
      dirichlet_L_partial phi (sg_star, 0) 3%nat = (0, 0) /\
      (forall ps : list nat,
         PrimeDescList ps ->
         ~ c_is_zero (euler_sieve_denom ps phi (sg_star, 0))).
Proof.
  intros f phi Hf Hdir Hd1 Hd2 Hd3.
  destruct (IVT chi5_add3_real (1 / 2) 1 chi5_add3_real_continuous ltac:(lra)
              chi5_add3_real_half_neg chi5_add3_real_one_pos) as [sg_star [[Hlo Hhi] Hz]].
  assert (Hgt : 1 / 2 < sg_star).
  { destruct (Req_dec sg_star (1 / 2)) as [Heq | ?];
      [rewrite Heq in Hz; pose proof chi5_add3_real_half_neg; lra | lra]. }
  assert (Hlt : sg_star < 1).
  { destruct (Req_dec sg_star 1) as [Heq | ?];
      [rewrite Heq in Hz; pose proof chi5_add3_real_one_pos; lra | lra]. }
  exists sg_star; split; [lra | split; [unfold in_critical_strip, in_unit_open; cbn [fst]; lra | split]].
  - rewrite (dirichlet_L_partial_3_real_of_123 phi sg_star Hd1 Hd2 Hd3), Hz; reflexivity.
  - intros ps Hps.
    apply (multiplicative_euler_discretization_zero_free ps f phi (sg_star, 0) Hps Hf Hdir).
    cbn [fst]; lra.
Qed.

Lemma qleg_cyl_offline_zero_of_123 : forall (p : Z),
  Z.prime p -> (2 < p)%Z ->
  qleg p 1%Z = 1%Z -> qleg p 2%Z = (-1)%Z -> qleg p 3%Z = (-1)%Z ->
  exists sg_star : R,
    1 / 2 < sg_star < 1 /\
    in_critical_strip (sg_star, 0) /\
    dirichlet_L_partial (qleg_cyl p) (sg_star, 0) 3%nat = (0, 0) /\
    (forall ps : list nat, PrimeDescList ps -> ~ c_is_zero (euler_sieve_denom ps (qleg_cyl p) (sg_star, 0))).
Proof.
  intros p Hp Hp2 H1 H2 H3.
  assert (Hf : (1 <= Z.to_nat p)%nat) by lia.
  apply (generic_3term_char_offline_zero_vs_euler_sieve (Z.to_nat p) (qleg_cyl p) Hf
           (qleg_cyl_is_dirichlet p Hp Hp2));
    unfold qleg_cyl; rewrite (quad_val_to_cyl_decode _ (qleg_range p _));
    [change (Z.of_nat 1) with 1%Z; rewrite H1
    | change (Z.of_nat 2) with 2%Z; rewrite H2
    | change (Z.of_nat 3) with 3%Z; rewrite H3]; reflexivity.
Qed.

Theorem appendix_chi5_chi19_chi29_instances :
  forall p : Z, (p = 5%Z \/ p = 19%Z \/ p = 29%Z) ->
  exists sg_star : R,
    1 / 2 < sg_star < 1 /\
    dirichlet_L_partial (qleg_cyl p) (sg_star, 0) 3%nat = (0, 0) /\
    ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl p) (sg_star, 0)).
Proof.
  intros p [-> | [-> | ->]].
  - destruct (qleg_cyl_offline_zero_of_123 5%Z Zprime_5 ltac:(lia) eq_refl eq_refl eq_refl)
      as [sg [H12 [_ [Hz Hnz]]]].
    exists sg; exact (conj H12 (conj Hz (Hnz [3%nat; 2%nat] primes_3_2_PrimeDescList))).
  - assert (Hp19 : Z.prime 19%Z) by exact (proj1 (is_prime_natb_iff_Zprime 19%nat) eq_refl).
    destruct (qleg_cyl_offline_zero_of_123 19%Z Hp19 ltac:(lia) eq_refl eq_refl eq_refl)
      as [sg [H12 [_ [Hz Hnz]]]].
    exists sg; exact (conj H12 (conj Hz (Hnz [3%nat; 2%nat] primes_3_2_PrimeDescList))).
  - assert (Hp29 : Z.prime 29%Z) by exact (proj1 (is_prime_natb_iff_Zprime 29%nat) eq_refl).
    destruct (qleg_cyl_offline_zero_of_123 29%Z Hp29 ltac:(lia) eq_refl eq_refl eq_refl)
      as [sg [H12 [_ [Hz Hnz]]]].
    exists sg; exact (conj H12 (conj Hz (Hnz [3%nat; 2%nat] primes_3_2_PrimeDescList))).
Qed.

(** ========================================================================= *)
(** 2. ANCILLARY SPECTRAL DISCRETIZATION MODEL (GENUINE HILBERT-POLYA MAP)    *)
(** ========================================================================= *)

(** Spectral map s(lam) = 1/2 + i*lam = (1/2 - Im(lam), Re(lam)).
    Unlike a hardcoded (1/2, Re(lam)), Re(s(lam)) = 1/2 holds ONLY when Im(lam) = 0. *)
Definition hp_spectral_s (lam : C) : C :=
  (1 / 2 - snd lam, fst lam).

Definition cf_kuttaka_op_C (W : Z) (alpha : R) (V : Z -> C) (f : Z -> C) (g : Z) : C :=
  c_add (c_mul (V g) (f g)) (c_scale alpha (f (not_msb W g))).

Theorem hermitian_kuttaka_hp_map_on_critical_line :
  forall (W : Z) (gs : list Z) (alpha : R) (V : Z -> R) (f : Z -> C) (lam : C),
    (1 <= W)%Z -> gs <> [] ->
    (forall g : Z, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) ->
    0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) ->
    snd lam = 0 /\
    fst (hp_spectral_s lam) = 1 / 2 /\
    c_norm2 (cayley_S1 lam) = 1.
Proof.
  intros W gs alpha V f lam HW Hgs Heig Hpos.
  destruct (hermitian_gray_kuttaka_discretization_locks_critical_line W gs alpha V f lam HW Hgs Heig Hpos)
    as [_ [Him [_ Hcay]]].
  split; [exact Him | split].
  - unfold hp_spectral_s; cbn [fst]; lra.
  - assert (Hden : 0 < c_norm2 (cayley_S1_den lam)).
    { unfold c_norm2, cayley_S1_den; cbn [fst snd]; rewrite Him; nra. }
    exact (proj2 (cayley_S1_unit_circle_iff_real lam Hden) Him).
Qed.

Theorem nonhermitian_kuttaka_hp_map_off_critical_line :
  forall (W : Z) (gs : list Z) (alpha v0 delta : R),
    (1 <= W)%Z -> gs <> [] -> 0 < delta < 1 / 2 ->
    let V_C : Z -> C := fun _ => (v0, - delta) in
    let f_plus : Z -> C := fun _ => (1, 0) in
    let lam : C := (v0 + alpha, - delta) in
    (forall g : Z, cf_kuttaka_op_C W alpha V_C f_plus g = c_mul lam (f_plus g)) /\
    0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
    hp_spectral_s lam = (1 / 2 + delta, v0 + alpha) /\
    1 / 2 < fst (hp_spectral_s lam) < 1 /\
    fst (hp_spectral_s lam) <> 1 / 2.
Proof.
  intros W gs alpha v0 delta HW Hgs [Hd0 Hd1] V_C f_plus lam.
  destruct (cf_kuttaka_const_eigenmodes W gs v0 alpha HW Hgs) as [_ [_ [Hnorm _]]].
  assert (Heig : forall g : Z, cf_kuttaka_op_C W alpha V_C f_plus g = c_mul lam (f_plus g)).
  { intro g; unfold cf_kuttaka_op_C, V_C, f_plus, lam, c_add, c_mul, c_scale;
      apply injective_projections; cbn [fst snd]; ring. }
  assert (Hs : hp_spectral_s lam = (1 / 2 + delta, v0 + alpha)).
  { unfold hp_spectral_s, lam; apply injective_projections; cbn [fst snd]; ring. }
  split; [exact Heig | split; [exact Hnorm | split; [exact Hs | rewrite Hs; cbn [fst]; lra]]].
Qed.

(** ========================================================================= *)
(** 3. GENERIC SELBERG-CLASS OBSTRUCTIONS                                     *)
(** ========================================================================= *)

Theorem half_integer_family_nonintegral_density : forall m : nat,
  (3 <= m)%nat ->
  let d := INR m + 1 / 2 in
  3 < d /\
  (forall n : nat, INR n <> d) /\
  1 / 2 < 1 - 1 / d < 1 /\
  selberg_zero_density_exp d (1 - 1 / d) = 1.
Proof.
  intros m Hm d.
  assert (HmR : 3 <= INR m) by (replace 3 with (INR 3%nat) by (cbn [INR]; ring); apply le_INR; exact Hm).
  assert (Hd3 : 3 < d) by (unfold d; lra).
  assert (Hni : forall n : nat, INR n <> d).
  { intros n Heq.
    assert (Heq2 : INR (2 * n)%nat = INR (2 * m + 1)%nat).
    { rewrite mult_INR, plus_INR, mult_INR. cbn [INR]. unfold d in Heq. lra. }
    apply INR_eq in Heq2. lia. }
  destruct (zenodo_25395862_real_deg_gt_3_density d Hd3) as [[Hsig1 Hsig2] [_ Hsat]].
  split; [exact Hd3 | split; [exact Hni | split; [exact (conj Hsig1 Hsig2) | exact Hsat]]].
Qed.

Theorem prime_sum_inner_pos_of_nonempty : forall (d : nat) (ps : list nat),
  (5 <= d)%nat ->
  ps <> [] ->
  Forall (fun p => (2 <= p)%nat) ps ->
  0 < prime_sum_inner (selberg_coeff_a d) (selberg_coeff_b d) ps /\
  prime_sum_inner (fun _ => 1) (fun _ => 1) ps <
    prime_sum_inner (selberg_coeff_a d) (selberg_coeff_a d) ps.
Proof.
  intros d ps Hd Hne Hall.
  induction ps as [| p rest IH]; [contradiction |].
  inversion Hall as [| ? ? Hp2 Hrest]; subst.
  destruct (zenodo_25395862_deg_ge_5_prime_sum_violation d Hd p Hp2) as [_ [_ [Hmix1 Hdiag1]]].
  cbn [prime_sum_inner] in Hmix1, Hdiag1 |- *.
  rewrite Rplus_0_r in Hmix1, Hdiag1.
  destruct rest as [| q rest'].
  - cbn [prime_sum_inner]; lra.
  - destruct (IH ltac:(discriminate) Hrest) as [Hmix_r Hdiag_r].
    lra.
Qed.

(** ========================================================================= *)
(** 4. GENERIC CONFORMAL L-METRIC COMPACT-RAY EQUIVALENCE & RH EQUIVALENTS    *)
(** ========================================================================= *)

(** Explicit proof that the eta conversion factor (1 - 2^(1-s)) vanishes at
    s_k = 1 + i * 2*pi*k / ln 2 for every integer k in Z. *)
Theorem eta_factor_vanishes_on_line_one : forall k : Z,
  let t_k := 2 * PI * IZR k / ln 2 in
  eta_factor (1, t_k) = c_zero.
Proof.
  intros k t_k.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Harg : - t_k * ln 2 = - (2 * IZR k * PI)).
  { unfold t_k; field; lra. }
  assert (Htrig : forall m : nat,
    cos (2 * INR m * PI) = 1 /\ sin (2 * INR m * PI) = 0).
  { intro m.
    pose proof (cos_period 0 m) as Hc.
    pose proof (sin_period 0 m) as Hs.
    rewrite Rplus_0_l, cos_0 in Hc; rewrite Rplus_0_l, sin_0 in Hs; exact (conj Hc Hs). }
  assert (Hztrig : cos (- (2 * IZR k * PI)) = 1 /\ sin (- (2 * IZR k * PI)) = 0).
  { rewrite cos_neg, sin_neg.
    destruct k as [| p | p].
    - cbn [IZR]; replace (2 * 0 * PI) with 0 by ring; rewrite cos_0, sin_0; lra.
    - assert (Hp : IZR (Z.pos p) = INR (Pos.to_nat p)) by (rewrite INR_IZR_INZ, positive_nat_Z; reflexivity).
      rewrite Hp. destruct (Htrig (Pos.to_nat p)) as [Hc Hs]; rewrite Hc, Hs; lra.
    - assert (Hp : IZR (Z.pos p) = INR (Pos.to_nat p)) by (rewrite INR_IZR_INZ, positive_nat_Z; reflexivity).
      rewrite IZR_NEG, Hp.
      replace (2 * - INR (Pos.to_nat p) * PI) with (- (2 * INR (Pos.to_nat p) * PI)) by ring.
      rewrite cos_neg, sin_neg. destruct (Htrig (Pos.to_nat p)) as [Hc Hs]; rewrite Hc, Hs; lra. }
  unfold eta_factor, nat_cpow_neg, c_exp_cyl, cyl_decode, c_sub, c_one, c_scale, c_zero.
  cbn [fst snd].
  rewrite (proj1 (ccx_0_1_eval _ _)), (proj2 (ccx_0_1_eval _ _)).
  replace (INR 2) with 2 by (cbn [INR]; ring).
  rewrite Harg.
  destruct Hztrig as [Hc Hs]; rewrite Hc, Hs.
  apply injective_projections; cbn [fst snd]; try ring.
  match goal with
  | |- context [exp ?x] => replace x with (- ln 2) by ring
  end.
  rewrite exp_Ropp, exp_ln by lra; field.
Qed.

Lemma continuity_pt_ray_norm2 : forall Lr Li u,
  continuity_pt Lr u -> continuity_pt Li u ->
  continuity_pt (ray_norm2 Lr Li) u.
Proof.
  intros Lr Li u Hcr Hci; unfold ray_norm2.
  apply continuity_pt_plus; apply continuity_pt_mult; assumption.
Qed.

(** Generic two-sided compact-ray equivalence: for any C^1 complex function
    L = (Lr, Li) on [a, b] with L(b) <> 0, non-vanishing on [a, b] holds iff
    there exists a logarithmic-derivative field V = (Vr, Vi) with L' = -V L
    and a one-sided radial Christoffel upper bound Gamma^0_{00} <= M on [a, b]. *)
Theorem generic_ray_nonvanishing_iff_christoffel_bound :
  forall (Lr Li Lr' Li' : R -> R) (t a b : R),
    a <= b ->
    0 < ray_norm2 Lr Li b ->
    (forall u, a <= u <= b -> derivable_pt_lim Lr u (Lr' u) /\ derivable_pt_lim Li u (Li' u)) ->
    (forall u, a <= u <= b ->
       continuity_pt Lr u /\ continuity_pt Li u /\ continuity_pt Lr' u /\ continuity_pt Li' u) ->
    ((forall u, a <= u <= b -> Lr u <> 0 \/ Li u <> 0) <->
     (exists (Vr Vi : R -> R) (M : R),
        (forall u, a <= u <= b ->
           Lr' u = - (Vr u * Lr u - Vi u * Li u) /\
           Li' u = - (Vr u * Li u + Vi u * Lr u)) /\
        (forall u, a <= u <= b ->
           forall phi Vr_s Vi_s,
             christoffel2
               (cf_metric_field (l_conf_field phi (fun w _ => Vr w) (fun w _ => Vi w) Vr_s Vi_s))
               u t i0 i0 i0 <= M))).
Proof.
  intros Lr Li Lr' Li' t a b Hab Hb Hder Hcont.
  split.
  - intro Hnz.
    assert (Hcn : forall u, a <= u <= b -> continuity_pt (ray_norm2 Lr Li) u).
    { intros u Hu; destruct (Hcont u Hu) as [H1 [H2 _]]; exact (continuity_pt_ray_norm2 Lr Li u H1 H2). }
    destruct (continuity_ab_min (ray_norm2 Lr Li) a b Hab Hcn) as [umin [Hmin Humin]].
    set (m := ray_norm2 Lr Li umin).
    assert (Hm_pos : 0 < m).
    { unfold m, ray_norm2.
      destruct (Hnz umin Humin) as [Hr | Hi]; nra. }
    set (num := fun u => Lr u * Lr' u + Li u * Li' u).
    assert (Hcnum : forall u, a <= u <= b -> continuity_pt (fun x => Rabs (num x)) u).
    { intros u Hu; destruct (Hcont u Hu) as [H1 [H2 [H3 H4]]].
      apply continuity_pt_comp with (f1 := num) (f2 := Rabs);
        [unfold num; apply continuity_pt_plus; apply continuity_pt_mult; assumption
        | intros eps Heps; exists eps; split; [exact Heps |];
          intros y [_ Hy]; unfold R_dist in *;
          eapply Rle_lt_trans; [apply Rabs_triang_inv2 | exact Hy]]. }
    destruct (continuity_ab_maj (fun x => Rabs (num x)) a b Hab Hcnum) as [umax [Hmax Humax]].
    set (C := Rabs (num umax)).
    set (Vr := fun u => - num u / ray_norm2 Lr Li u).
    set (Vi := fun u => - (Lr u * Li' u - Li u * Lr' u) / ray_norm2 Lr Li u).
    exists Vr, Vi, (C / m); split.
    + intros u Hu.
      assert (Hnu_pos : 0 < ray_norm2 Lr Li u) by (pose proof (Hmin u Hu); unfold m in Hm_pos; lra).
      unfold Vr, Vi, num, ray_norm2 in *.
      split; field; lra.
    + intros u Hu phi Vr_s Vi_s.
      rewrite l_metric_radial_christoffel.
      assert (Hnu_pos : 0 < ray_norm2 Lr Li u) by (pose proof (Hmin u Hu); unfold m in Hm_pos; lra).
      assert (Hm_le : m <= ray_norm2 Lr Li u) by exact (Hmin u Hu).
      assert (Hnum_le : num u <= C).
      { eapply Rle_trans; [apply Rle_abs | exact (Hmax u Hu)]. }
      assert (HC_nn : 0 <= C) by (unfold C; apply Rabs_pos).
      unfold Vr; replace (- (- num u / ray_norm2 Lr Li u)) with (num u / ray_norm2 Lr Li u) by (field; lra).
      apply Rle_trans with (C / ray_norm2 Lr Li u).
      * unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hnu_pos | exact Hnum_le].
      * unfold Rdiv; apply Rmult_le_compat_l; [exact HC_nn | apply Rinv_le_contravar; [exact Hm_pos | exact Hm_le]].
  - intros [Vr [Vi [M [Hode Hgam]]]] u Hu.
    apply (proj2 (l_metric_nondegenerate_on_ray Lr Li Lr' Li'
                    (fun _ _ => 0) (fun w _ => Vr w) (fun w _ => Vi w)
                    (fun _ _ => 0) (fun _ _ => 0) t a b M Hab Hb Hder Hode
                    (fun w Hw => Hgam w Hw (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)) u Hu)).
Qed.

(** Non-vacuous conformal zeta-metric ray equivalence for RH: restricts to
    t <> 0 (since t = 0 is already proved zero-free in P108a), avoiding the
    1 - 2^(1-s) zeros of eta on Re(s) = 1. *)
Theorem zeta_ray_christoffel_iff_rh :
  forall (Z Z' : R -> R -> C),
    (forall t a, t <> 0 -> 1 / 2 < a < 1 ->
       (forall u, a <= u <= 2 ->
          derivable_pt_lim (fun x => fst (Z x t)) u (fst (Z' u t)) /\
          derivable_pt_lim (fun x => snd (Z x t)) u (snd (Z' u t))) /\
       (forall u, a <= u <= 2 ->
          continuity_pt (fun x => fst (Z x t)) u /\
          continuity_pt (fun x => snd (Z x t)) u /\
          continuity_pt (fun x => fst (Z' x t)) u /\
          continuity_pt (fun x => snd (Z' x t)) u)) ->
    (forall sg t, 1 / 2 < sg < 1 -> t <> 0 ->
       c_lim (eta_partial (sg, t)) (c_mul (eta_factor (sg, t)) (Z sg t))) ->
    (forall u t, 1 <= u <= 2 -> t <> 0 -> Z u t <> c_zero) ->
    (riemann_hypothesis <->
     (forall t a, t <> 0 -> 1 / 2 < a < 1 ->
        exists (Vr Vi : R -> R) (M : R),
          (forall u, a <= u <= 2 ->
             fst (Z' u t) = - (Vr u * fst (Z u t) - Vi u * snd (Z u t)) /\
             snd (Z' u t) = - (Vr u * snd (Z u t) + Vi u * fst (Z u t))) /\
          (forall u, a <= u <= 2 ->
             forall phi Vr_s Vi_s,
               christoffel2
                 (cf_metric_field (l_conf_field phi (fun w _ => Vr w) (fun w _ => Vi w) Vr_s Vi_s))
                 u t i0 i0 i0 <= M))).
Proof.
  intros Z Z' Hreg Hlim Hbd12.
  assert (Hnz_to_norm : forall u t, Z u t <> c_zero -> 0 < ray_norm2 (fun x => fst (Z x t)) (fun x => snd (Z x t)) u).
  { intros u t Hnz; unfold ray_norm2.
    destruct (Req_dec (fst (Z u t)) 0) as [Hr | Hr].
    - destruct (Req_dec (snd (Z u t)) 0) as [Hi | Hi];
        [exfalso; apply Hnz; apply injective_projections; assumption | nra].
    - nra. }
  split.
  - intros Hrh t a Ht Ha.
    destruct (Hreg t a Ht Ha) as [Hder Hcont].
    apply (proj1 (generic_ray_nonvanishing_iff_christoffel_bound
                    (fun x => fst (Z x t)) (fun x => snd (Z x t))
                    (fun x => fst (Z' x t)) (fun x => snd (Z' x t))
                    t a 2 ltac:(lra) (Hnz_to_norm 2 t (Hbd12 2 t ltac:(lra) Ht)) Hder Hcont)).
    intros u Hu.
    assert (Hunz : Z u t <> c_zero).
    { destruct (Rlt_le_dec u 1) as [Hlt1 | Hge1].
      - intro Hz.
        assert (Heta_z : eta_zero (u, t)).
        { exists (c_mul (eta_factor (u, t)) (Z u t)); split.
          - exact (Hlim u t ltac:(lra) Ht).
          - unfold c_is_zero; rewrite Hz. unfold c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring. }
        pose proof (Hrh (u, t) ltac:(unfold in_critical_strip, in_unit_open; cbn [fst]; lra) Heta_z) as Heq.
        unfold u_sign_mirror in Heq; cbn [fst] in Heq; lra.
      - exact (Hbd12 u t (conj Hge1 (proj2 Hu)) Ht). }
    destruct (Req_dec (fst (Z u t)) 0) as [Hr | Hr]; [right | left; exact Hr].
    intro Hi; apply Hunz; apply injective_projections; assumption.
  - intros Hray.
    apply riemann_of_right_half_strip_zero_free.
    intros sg t Hsg [E [HE Hz]].
    destruct (Req_dec t 0) as [-> | Ht].
    + exact (no_eta_zero_on_real_segment sg ltac:(unfold in_critical_strip, in_unit_open; cbn [fst]; lra)
               (ex_intro _ E (conj HE Hz))).
    + destruct (Hreg t sg Ht Hsg) as [Hder Hcont].
      assert (Hsg_le2 : sg <= 2) by lra.
      assert (H2_in : 1 <= 2 <= 2) by lra.
      pose proof (proj2 (generic_ray_nonvanishing_iff_christoffel_bound
                           (fun x => fst (Z x t)) (fun x => snd (Z x t))
                           (fun x => fst (Z' x t)) (fun x => snd (Z' x t))
                           t sg 2 Hsg_le2 (Hnz_to_norm 2 t (Hbd12 2 t H2_in Ht)) Hder Hcont)
                    (Hray t sg Ht Hsg) sg (conj (Rle_refl sg) Hsg_le2)) as Hnz.
      pose proof (c_lim_unique _ _ _ HE (Hlim sg t Hsg Ht)) as HEeq.
      unfold c_is_zero in Hz; rewrite HEeq in Hz.
      destruct (proj1 (c_mul_zero_iff (eta_factor (sg, t)) (Z sg t)) Hz) as [Hfz | Hzz].
      * exact (eta_factor_nonzero_strip (sg, t) ltac:(cbn [fst]; lra) Hfz).
      * destruct Hnz as [Hr | Hi]; [apply Hr; rewrite Hzz; reflexivity | apply Hi; rewrite Hzz; reflexivity].
Qed.

(** Clean non-vacuous right-half zero-free equivalence for every odd-prime
    quadratic Dirichlet L(s, chi_p) on ALL t in R (no 1 - 2^(1-s) factor). *)
Theorem qleg_L_ray_christoffel_iff_right_half_zero_free :
  forall (p : Z) (L L' : R -> R -> C),
    Z.prime p -> (2 < p)%Z ->
    (forall sg t, 0 < sg -> c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) (L sg t)) ->
    (forall t a, 1 / 2 < a <= 2 ->
       (forall u, a <= u <= 2 ->
          derivable_pt_lim (fun x => fst (L x t)) u (fst (L' u t)) /\
          derivable_pt_lim (fun x => snd (L x t)) u (snd (L' u t))) /\
       (forall u, a <= u <= 2 ->
          continuity_pt (fun x => fst (L x t)) u /\
          continuity_pt (fun x => snd (L x t)) u /\
          continuity_pt (fun x => fst (L' x t)) u /\
          continuity_pt (fun x => snd (L' x t)) u)) ->
    ((forall s L0, 1 / 2 < fst s ->
        c_lim (dirichlet_L_partial (qleg_cyl p) s) L0 -> ~ c_is_zero L0) <->
     (forall t a, 1 / 2 < a <= 2 ->
        exists (Vr Vi : R -> R) (M : R),
          (forall u, a <= u <= 2 ->
             fst (L' u t) = - (Vr u * fst (L u t) - Vi u * snd (L u t)) /\
             snd (L' u t) = - (Vr u * snd (L u t) + Vi u * fst (L u t))) /\
          (forall u, a <= u <= 2 ->
             forall phi Vr_s Vi_s,
               christoffel2
                 (cf_metric_field (l_conf_field phi (fun w _ => Vr w) (fun w _ => Vi w) Vr_s Vi_s))
                 u t i0 i0 i0 <= M))).
Proof.
  intros p L L' Hp Hp2 HL Hreg.
  assert (Hnz2 : forall t, 0 < ray_norm2 (fun x => fst (L x t)) (fun x => snd (L x t)) 2).
  { intro t.
    pose proof (qleg_L_nonzero_re_gt_1 p (2, t) (L 2 t) Hp Hp2 ltac:(cbn [fst]; lra) (HL 2 t ltac:(lra))) as Hnz.
    unfold ray_norm2.
    destruct (Req_dec (fst (L 2 t)) 0) as [Hr | Hr];
      [destruct (Req_dec (snd (L 2 t)) 0) as [Hi | Hi];
         [exfalso; apply Hnz; apply injective_projections; assumption | nra] | nra]. }
  split.
  - intros Hzf t a Ha.
    destruct (Hreg t a Ha) as [Hder Hcont].
    apply (proj1 (generic_ray_nonvanishing_iff_christoffel_bound
                    (fun x => fst (L x t)) (fun x => snd (L x t))
                    (fun x => fst (L' x t)) (fun x => snd (L' x t))
                    t a 2 (proj2 Ha) (Hnz2 t) Hder Hcont)).
    intros u Hu.
    pose proof (Hzf (u, t) (L u t) ltac:(cbn [fst]; lra) (HL u t ltac:(lra))) as Hnz.
    destruct (Req_dec (fst (L u t)) 0) as [Hr | Hr]; [right | left; exact Hr].
    intro Hi; apply Hnz; apply injective_projections; assumption.
  - intros Hray [sg t] L0 Hsg HL0 Hz0. cbn [fst] in Hsg.
    destruct (Rle_lt_dec sg 2) as [Hle2 | Hgt2].
    + destruct (Hreg t sg (conj Hsg Hle2)) as [Hder Hcont].
      pose proof (proj2 (generic_ray_nonvanishing_iff_christoffel_bound
                           (fun x => fst (L x t)) (fun x => snd (L x t))
                           (fun x => fst (L' x t)) (fun x => snd (L' x t))
                           t sg 2 Hle2 (Hnz2 t) Hder Hcont)
                    (Hray t sg (conj Hsg Hle2)) sg (conj (Rle_refl sg) Hle2)) as Hnz.
      pose proof (c_lim_unique _ _ _ HL0 (HL sg t ltac:(lra))) as Heq.
      unfold c_is_zero in Hz0; rewrite Heq in Hz0.
      destruct Hnz as [Hr | Hi]; [apply Hr; rewrite Hz0; reflexivity | apply Hi; rewrite Hz0; reflexivity].
    + exact (qleg_L_nonzero_re_gt_1 p (sg, t) L0 Hp Hp2 ltac:(cbn [fst]; lra) HL0 Hz0).
Qed.

(** Two-sided compact-interval reciprocal enstrophy ray equivalence:
    compactness forward <-> backward Gronwall in reverse. *)
Theorem reciprocal_ns_no_blowup_iff_ray_bound :
  forall (r r' : R -> R) (T : R),
    0 <= T -> r T <> 0 ->
    (forall u, 0 <= u <= T -> derivable_pt_lim r u (r' u)) ->
    (forall u, 0 <= u <= T -> continuity_pt r u /\ continuity_pt r' u) ->
    ((forall u, 0 <= u <= T -> r u <> 0) <->
     (exists (Vr : R -> R) (M : R),
        (forall u, 0 <= u <= T -> r' u = - (Vr u * r u)) /\
        (forall u, 0 <= u <= T -> - M <= Vr u) /\
        (forall u, 0 <= u <= T ->
           / (r u * r u) <= / (r T * r T) * exp (2 * M * (T - u))))).
Proof.
  intros r r' T HT HrT Hder Hcont.
  split.
  - intro Hnz.
    assert (Hc0 : forall u, continuity_pt (fun _ : R => 0) u)
      by (intro u; apply continuity_pt_const; unfold constant; reflexivity).
    assert (Hder2 : forall u, 0 <= u <= T ->
      derivable_pt_lim r u (r' u) /\ derivable_pt_lim (fun _ => 0) u 0)
      by (intros u Hu; split; [exact (Hder u Hu) | apply derivable_pt_lim_const]).
    assert (Hcont2 : forall u, 0 <= u <= T ->
      continuity_pt r u /\ continuity_pt (fun _ => 0) u /\
      continuity_pt r' u /\ continuity_pt (fun _ => 0) u)
      by (intros u Hu; destruct (Hcont u Hu); repeat split; assumption || apply Hc0).
    destruct (proj1 (generic_ray_nonvanishing_iff_christoffel_bound
                       r (fun _ => 0) r' (fun _ => 0) 0 0 T HT
                       (ltac:(unfold ray_norm2; nra)) Hder2 Hcont2)
                (fun u Hu => or_introl (Hnz u Hu)))
      as [Vr [Vi [M [Hode Hgam]]]].
    assert (Hode1 : forall u, 0 <= u <= T -> r' u = - (Vr u * r u))
      by (intros u Hu; pose proof (proj1 (Hode u Hu)); lra).
    assert (HV : forall u, 0 <= u <= T -> - M <= Vr u).
    { intros u Hu.
      pose proof (Hgam u Hu (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)) as Hgu.
      rewrite l_metric_radial_christoffel in Hgu; lra. }
    exists Vr, M; split; [exact Hode1 | split; [exact HV |]].
    intros u Hu.
    exact (proj2 (proj2 (proj2 (proj1 (n25_ray_ode_reciprocal_ns_no_blowup r r' Vr T M HT HrT Hder Hode1 HV) u Hu)))).
  - intros [Vr [M [Hode1 [HV _]]]] u Hu.
    exact (proj1 (proj2 (proj2 (proj1 (n25_ray_ode_reciprocal_ns_no_blowup r r' Vr T M HT HrT Hder Hode1 HV) u Hu)))).
Qed.

(** Bundle of exact machine-checked equivalents of RH (zero vacuities). *)
Theorem rh_machine_checked_equivalents_bundle :
  (riemann_hypothesis <-> zero_fixed_by_mirror) /\
  (riemann_hypothesis <-> zero_term_fixed_by_mirror) /\
  (riemann_hypothesis <->
     (forall rho theta, - (1 / 2) < rho < 1 / 2 ->
        cyl_eta_has_val rho theta cyl_zero -> rho = 0)) /\
  (riemann_hypothesis <->
     (forall s : C, in_critical_strip s -> eta_zero s ->
        u_closed_to_S1 (fst s) = (-1, 0))) /\
  (riemann_hypothesis <->
     (forall s : C, in_critical_strip s -> eta_zero s ->
        c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1)).
Proof.
  destruct (hilbert_polya_circle_four_way_iff_rh 1%Z [0%Z] 0 ltac:(lia) ltac:(discriminate))
    as [HS1 [Hcay _]].
  repeat split.
  - exact (proj1 riemann_iff_zero_fixed_by_mirror).
  - exact (proj2 riemann_iff_zero_fixed_by_mirror).
  - exact (proj1 riemann_iff_zero_term_fixed).
  - exact (proj2 riemann_iff_zero_term_fixed).
  - exact (proj1 riemann_iff_cyl_zero_on_mirror).
  - exact (proj2 riemann_iff_cyl_zero_on_mirror).
  - exact (proj1 HS1).
  - exact (proj2 HS1).
  - intro Hrh; intros s Hs Hz; exact (proj1 Hcay (proj1 HS1 Hrh) s Hs Hz).
  - intro Hc; exact (proj2 HS1 (proj2 Hcay Hc)).
Qed.

(** Generic 4-part master synthesis (without claiming an unproved global
    necessity theorem). *)
Theorem generic_discretization_synthesis :
  (* (1) Generic 3-term character vs. arbitrary finite multiplicative Euler sieve *)
  (forall (f : nat) (phi : nat -> cyl_val),
     (1 <= f)%nat -> is_dirichlet_cyl f phi ->
     cyl_decode (phi 1%nat) = (1, 0) ->
     cyl_decode (phi 2%nat) = (-1, 0) ->
     cyl_decode (phi 3%nat) = (-1, 0) ->
     exists sg_star : R, 1 / 2 < sg_star < 1 /\
       dirichlet_L_partial phi (sg_star, 0) 3%nat = (0, 0) /\
       (forall ps : list nat, PrimeDescList ps ->
          ~ c_is_zero (euler_sieve_denom ps phi (sg_star, 0)))) /\
  (* (2) Generic Selberg local non-vanishing, nonempty prime-sum failure, half-integer family *)
  ((forall d j p s, (2 <= p)%nat -> 0 < fst s -> ~ c_is_zero (selberg_local_factor d j p s)) /\
   (forall d ps, (5 <= d)%nat -> ps <> [] -> Forall (fun p => (2 <= p)%nat) ps ->
      0 < prime_sum_inner (selberg_coeff_a d) (selberg_coeff_b d) ps) /\
   (forall m, (3 <= m)%nat -> let d := INR m + 1 / 2 in
      3 < d /\ (forall n : nat, INR n <> d) /\ selberg_zero_density_exp d (1 - 1 / d) = 1)) /\
  (* (3) Generic two-sided compact-ray conformal L-metric equivalence *)
  (forall (Lr Li Lr' Li' : R -> R) (t a b : R),
     a <= b -> 0 < ray_norm2 Lr Li b ->
     (forall u, a <= u <= b -> derivable_pt_lim Lr u (Lr' u) /\ derivable_pt_lim Li u (Li' u)) ->
     (forall u, a <= u <= b ->
        continuity_pt Lr u /\ continuity_pt Li u /\ continuity_pt Lr' u /\ continuity_pt Li' u) ->
     ((forall u, a <= u <= b -> Lr u <> 0 \/ Li u <> 0) <->
      (exists (Vr Vi : R -> R) (M : R),
         (forall u, a <= u <= b ->
            Lr' u = - (Vr u * Lr u - Vi u * Li u) /\
            Li' u = - (Vr u * Li u + Vi u * Lr u)) /\
         (forall u, a <= u <= b ->
            forall phi Vr_s Vi_s,
              christoffel2
                (cf_metric_field (l_conf_field phi (fun w _ => Vr w) (fun w _ => Vi w) Vr_s Vi_s))
                u t i0 i0 i0 <= M)))) /\
  (* (4) Generic finite Euler-product ray ceiling (P125) *)
  (forall (ps : list nat) (alpha : nat -> R) (a : R) (phi Vi Vr_s Vi_s : R -> R -> R),
     Forall (fun p => (2 <= p)%nat) ps -> 0 < a ->
     eta_connection_bounded_on_rays phi (fun u t => (euler_prod_Vr ps alpha u t, Vi u t)) Vr_s Vi_s).
Proof.
  split; [| split; [| split]].
  - intros f phi Hf Hdir H1 H2 H3.
    destruct (generic_3term_char_offline_zero_vs_euler_sieve f phi Hf Hdir H1 H2 H3)
      as [sg [H12 [_ [Hz Hnz]]]].
    exists sg; exact (conj H12 (conj Hz Hnz)).
  - split; [| split].
    + exact selberg_local_factor_nonzero.
    + intros d ps Hd Hne Hall; exact (proj1 (prime_sum_inner_pos_of_nonempty d ps Hd Hne Hall)).
    + intros m Hm; destruct (half_integer_family_nonintegral_density m Hm) as [H1 [H2 [_ H4]]].
      exact (conj H1 (conj H2 H4)).
  - intros Lr Li Lr' Li' t a b Hab Hb Hder Hcont.
    exact (generic_ray_nonvanishing_iff_christoffel_bound Lr Li Lr' Li' t a b Hab Hb Hder Hcont).
  - intros ps alpha a phi Vi Vr_s Vi_s Hps Ha.
    exact (proj2 (euler_finite_product_connection_bounded ps alpha a phi Vi Vr_s Vi_s Hps Ha)).
Qed.
