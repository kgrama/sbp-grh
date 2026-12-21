(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P123d_DiscreteSpectralObstruction.v — Discrete Spectral Obstruction
 *   (Fermat Curves, Frey Radical Collapse, Selmer Shrinkage & Level-2 Emptiness).
 *
 *  Pure composition over existing SBP numberlines, P00 cylinders, and
 *  P111/P112/P123c modules (zero duplicated lower-layer proofs):
 *    1. Continuum solvability on R_{>0} vs. lattice genus wall
 *       ([N29_CurveLine], [P00S_ProjCylinder]).
 *    2. Frey discriminant & radical collapse, projective cylinder counting,
 *       log-bound comparison, and elliptic j-invariant rebase invariance
 *       ([N16_RadicalLine], [N30_EllipticLine], [P00P_SbpLogHeights],
 *        [P00S_ProjCylinder], [P112_ShimuraModularity]).
 *    3. Modular cusp reduction & Selmer cylinder collapse
 *       ([N21_EisensteinLine], [P00V_SelmerCylinder]).
 *    4. Discrete level-2 spectral emptiness + conditional Wiles/Ribet bridge
 *       and 5-case discretization synthesis
 *       ([P112_ShimuraModularity], [P123c_GenericDiscretizationSynthesis]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Ranalysis1 Rpower Lra.
From SBP Require Import N09a_PrimeSieveLine N12_QuadraticLine N13_SignedCFLine
                        N14_DivisorConvLine N16_RadicalLine N17_SiegelPigeonholeLine
                        N19_ResidueModLine N20_AffineCocycleLine N21_EisensteinLine
                        N25_LogDerivRayLine N29_CurveLine N30_EllipticLine
                        N33_TensorGeometryLine
                        P00P_SbpLogHeights P00R_CylinderEquivalence
                        P00S_ProjCylinder P00V_SelmerCylinder
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P108t1_CoprimeEulerSieveL P111_MordellShafarevich
                        P112_ShimuraModularity P121_TensorGeometryGrh
                        P122_SelbergClassCounterexamples
                        P125_DiscretizationStabilityClosures
                        P123c_GenericDiscretizationSynthesis.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONTINUUM SOLVABILITY VS. LATTICE GENUS WALL                           *)
(** ========================================================================= *)

Theorem continuum_fermat_solvable_all_n :
  forall (n : nat) (a b : R),
    (1 <= n)%nat -> (0 < a)%R -> (0 < b)%R ->
    exists c : R, (0 < c)%R /\ (a ^ n + b ^ n = c ^ n)%R.
Proof.
  intros n a b Hn Ha Hb.
  assert (Hsum_pos : (0 < a ^ n + b ^ n)%R).
  { apply Rplus_lt_0_compat; apply pow_lt; assumption. }
  assert (Hn_nz : INR n <> 0%R) by (apply not_0_INR; lia).
  set (c := Rpower (a ^ n + b ^ n) (/ INR n)).
  assert (Hc_pos : (0 < c)%R) by (unfold c, Rpower; apply exp_pos).
  exists c; split; [exact Hc_pos |].
  rewrite <- (Rpower_pow n c Hc_pos).
  unfold c.
  rewrite Rpower_mult.
  replace (/ INR n * INR n)%R with 1%R by (field; exact Hn_nz).
  symmetry; exact (Rpower_1 (a ^ n + b ^ n) Hsum_pos).
Qed.

Definition fermat_genus_wall_prop : Prop :=
  (forall (n : nat) (a b : R),
     (1 <= n)%nat -> (0 < a)%R -> (0 < b)%R ->
     exists c : R, (0 < c)%R /\ (a ^ n + b ^ n = c ^ n)%R) /\
  (curve_genus 2%nat = 0%nat /\
   curve_genus 3%nat = 1%nat /\
   (forall d : nat, (4 <= d)%nat -> (3 <= curve_genus d)%nat)) /\
  (forall d : nat, is_general_type_hypersurface d 2%nat <-> (4 <= d)%nat) /\
  (forall p : Z * Z,
     (fst p <> 0 \/ snd p <> 0)%Z ->
     let '(X, Y) := pc_to_S1 p in (X * X + Y * Y = 1)%R) /\
  (forall m n : Z,
     (0 < n)%Z -> (n < m)%Z -> Z.gcd m n = 1%Z -> ((m - n) mod 2 = 1)%Z ->
     let '(a, b, c) := pythag_kuttaka_triple m n in
     (a * a + b * b = c * c)%Z /\ Z.gcd a b = 1%Z /\ Z.gcd a c = 1%Z).

Theorem fermat_input_discretization_genus_wall : fermat_genus_wall_prop.
Proof.
  unfold fermat_genus_wall_prop.
  split; [exact continuum_fermat_solvable_all_n |].
  split; [exact (conj (curve_genus_deg_le2_zero 2%nat (le_n 2%nat))
                      (conj curve_genus_deg3_one curve_genus_deg_ge4_ge3)) |].
  split; [intro d; exact (general_type_iff_deg_ge d 2%nat) |].
  split; [exact pc_to_S1_on_circle |].
  intros m n Hn Hm Hg Hodd.
  pose proof (pythag_triple_id m n) as Hid.
  pose proof (pythag_kuttaka_coprime m n Hn Hm Hg Hodd) as Hcop.
  destruct (pythag_kuttaka_triple m n) as [[a b] c].
  destruct Hcop as [Hab [Hac _]].
  exact (conj Hid (conj Hab Hac)).
Qed.

(** ========================================================================= *)
(** 2. FREY RADICAL COLLAPSE, PROJECTIVE CYLINDER COUNTING & j-INVARIANCE     *)
(** ========================================================================= *)

Definition frey_cylinder_prop : Prop :=
  (forall a b c n : nat,
     (1 <= n)%nat -> fermat_solution a b c n ->
     cubic_disc 0%Z (Z.of_nat (a ^ n)) (- Z.of_nat (b ^ n)) =
       Z.of_nat (16 * (a * b * c) ^ (2 * n)) /\
     (rad (16 * (a * b * c) ^ (2 * n)) <= 2 * rad a * rad b * rad c)%nat /\
     (2 * rad a * rad b * rad c <= 2 * a * b * c)%nat) /\
  (forall lnB max_n res,
     (0 < lnB)%R -> (1 <= res)%nat ->
     (cyl_proximity lnB max_n res + cyl_counting lnB res = pc_log_rho lnB max_n)%R /\
     (pc_log_rho lnB (rad res) <= cyl_counting lnB res)%R) /\
  (forall F G lF lG,
     sbp_log_bound true F lF -> sbp_log_bound false G lG ->
     (lF <= lG)%R -> (F <= G)%R) /\
  (forall (E : EllipticCurveR) (u : R) (Hu : u <> 0%R),
     ec_j_inv (ec_rebase E u Hu) = ec_j_inv E).

Theorem frey_cylinder_radical_and_j_invariance : frey_cylinder_prop.
Proof.
  unfold frey_cylinder_prop.
  split.
  - intros a b c n Hn Hsol.
    destruct Hsol as [Ha [Hb [Hc [Hn3 Heq]]]].
    assert (Hsol' : fermat_solution a b c n) by (repeat split; assumption).
    pose proof (frey_disc_exact a b c n Heq) as Hdisc.
    destruct (frey_rad_collapse a b c n Hn Hsol') as [Hr1 Hr2].
    exact (conj Hdisc (conj Hr1 Hr2)).
  - split.
    + intros lnB max_n res HlnB Hres.
      exact (conj (cyl_first_main_theorem lnB max_n res)
                  (cyl_truncated_counting_le lnB res HlnB Hres)).
    + split; [exact sbp_log_bound_le | exact ec_rebase_j_invariant].
Qed.

(** ========================================================================= *)
(** 3. MODULAR CUSP REDUCTION & SELMER CYLINDER COLLAPSE                      *)
(** ========================================================================= *)

Definition modular_cusp_selmer_prop : Prop :=
  ((forall z, uhp_valid z -> uhp_eq (uhp_S (uhp_S z)) z) /\
   (forall p q, q <> 0%Z -> uhp_mod_orbit (uhp_cusp p q) uhp_inf)) /\
  (forall (G : Type) m (mulG : G -> G -> G) (chi : G -> Z) L locals c,
     in_selmer_cylinder m mulG chi (L :: locals) c ->
     in_selmer_cylinder m mulG chi locals c) /\
  (forall (G : Type) m (mulG : G -> G -> G) (chi : G -> Z)
          locals (active_gens : list G) (cs : list (G -> Z)),
     (0 < m)%Z ->
     NoDup (map (cocycle_vec m active_gens) cs) ->
     Forall (in_selmer_cylinder m mulG chi locals) cs ->
     (length cs <= (Z.to_nat m) ^ (length active_gens))%nat) /\
  (forall (G : Type) m (mulG : G -> G -> G) (chi : G -> Z)
          locals (cs : list (G -> Z)),
     (0 < m)%Z ->
     NoDup (map (cocycle_vec m []) cs) ->
     Forall (in_selmer_cylinder m mulG chi locals) cs ->
     (length cs <= 1)%nat) /\
  (forall (G : Type) m (mulG : G -> G -> G) (chi : G -> Z) locals,
     (0 < m)%Z ->
     (forall c, in_selmer_cylinder m mulG chi locals c -> forall g, res_eq m (c g) 0%Z) ->
     selmer_trivial m mulG chi locals).

Theorem modular_cusp_and_selmer_cylinder_collapse : modular_cusp_selmer_prop.
Proof.
  unfold modular_cusp_selmer_prop.
  split; [exact (conj uhp_S_involutive uhp_cusp_reduces_to_inf) |].
  split; [exact (@selmer_cylinder_shrink_cons) |].
  split; [exact (@selmer_cylinder_active_count_bound) |].
  split; [exact (@selmer_zero_active_unique) | exact (@selmer_all_killed_trivial)].
Qed.

(** ========================================================================= *)
(** 4. DISCRETE SPECTRAL EMPTINESS & 5-CASE DISCRETIZATION SYNTHESIS          *)
(** ========================================================================= *)

Definition level2_spectral_emptiness_prop : Prop :=
  (genus_X0 2%nat = 0%nat /\ genus_X0 11%nat = 1%nat) /\
  ((Weight2CuspForm 2%nat -> False) /\ (forall A B : Z, ~ is_modular_ec A B 2%nat)) /\
  ((forall a b c p : nat,
      Z.prime (Z.of_nat p) -> (5 <= p)%nat -> fermat_solution a b c p ->
      exists N : nat, is_modular_frey a b p N) ->
   (forall a b c p N : nat,
      Z.prime (Z.of_nat p) -> (5 <= p)%nat -> fermat_solution a b c p ->
      is_modular_frey a b p N -> frey_level2_descent a b c p) ->
   forall a b c p : nat,
     Z.prime (Z.of_nat p) -> (5 <= p)%nat -> ~ fermat_solution a b c p).

Definition discrete_spectral_obstruction_prop : Prop :=
  fermat_genus_wall_prop /\
  frey_cylinder_prop /\
  modular_cusp_selmer_prop /\
  level2_spectral_emptiness_prop.

Theorem discrete_spectral_obstruction_case : discrete_spectral_obstruction_prop.
Proof.
  unfold discrete_spectral_obstruction_prop, level2_spectral_emptiness_prop.
  split; [exact fermat_input_discretization_genus_wall |].
  split; [exact frey_cylinder_radical_and_j_invariance |].
  split; [exact modular_cusp_and_selmer_cylinder_collapse |].
  split; [exact (conj genus_X0_2 genus_X0_11) |].
  split; [exact (conj no_weight2_cusp_form_level_2 not_modular_ec_level_2) |].
  exact modularity_and_ribet_implies_flt.
Qed.

Theorem discretization_five_case_synthesis :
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
     eta_connection_bounded_on_rays phi (fun u t => (euler_prod_Vr ps alpha u t, Vi u t)) Vr_s Vi_s) /\
  (* (5) Discrete spectral obstruction (Fermat/Frey/Selmer/level-2 emptiness) *)
  discrete_spectral_obstruction_prop.
Proof.
  destruct generic_discretization_synthesis as [H1 [H2 [H3 H4]]].
  exact (conj H1 (conj H2 (conj H3 (conj H4 discrete_spectral_obstruction_case)))).
Qed.
