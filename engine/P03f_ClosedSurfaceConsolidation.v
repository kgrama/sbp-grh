(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03f_ClosedSurfaceConsolidation.v — Unified Base-Tier Consolidation of
 *   Mirror-Intercept Bounds and Topological Surface Closures (N05–P03e)
 *
 *  Consolidates the 6 cross-layer structural relationships proved across the
 *  base SBP lines and cylinders (zero higher-P imports, zero [vm_compute],
 *  zero [Admitted], zero custom [Axiom], zero [Parameter]):
 *
 *    1. `s2_unified_cylinder_closure`: unifies `P00R` (`cs_to_S2`), `P01`
 *       (`bvc_to_S2`), `P02` (`mc_to_S2`), `P02b` (`pp_to_S2`), and `P00N`
 *       (`hpt_to_S1_S2`) onto the compact sphere `S^2` (and `S^1 x S^2`) with
 *       0-ULP rebase invariance, shared equatorial mirror `Z = 0`, equatorial
 *       reflection `Z -> -Z`, and the northern-hemisphere prime spiral.
 *    2. `seesaw_siegel_petersson_closed_time_bridge`: unifies `N11`
 *       (`gauss_time_ext`), `P00W` (`gauss_het_seesaw_ext_self_adj`), `N21`
 *       (`uhp_cusp_reduces_to_inf`), `P03a` (`siegel_cyl_of_arakelov_seesaw_ext`,
 *       `eisenstein_cusp_orbit_to_inf`), and `P03b`
 *       (`petersson_siegel_collision_ext`) across `[0, +inf]` and `H_bar`.
 *    3. `mirror_asymmetry_invariant_bound_law`: unifies the universal
 *       mirror-asymmetry <= invariant height/norm/cardinality law across
 *       `P00S` (projective log-ratio), `P00T` (Arakelov degree-0 intercept),
 *       `P00V` (Selmer even/odd orbit partition), and `P03c` (Kisin jump
 *       asymmetry & `kuttaka_mat 0` swap mirror).
 *    4. `closed_strip_and_circle_mirror_trichotomy`: unifies `N05` (`[0, 1]` &
 *       `S^1`), `P00Q` (closed critical strip `[0, 1]` boundary envelope &
 *       mirror product), and `N21` (modular `S`-mirror at `z = i` & cusp
 *       reduction to `uhp_inf`).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia.
Import ListNotations.
From SBP Require Import N05_ContinuousLine
                        N11_GaussianLine
                        N13_SignedCFLine
                        N21_EisensteinLine
                        N23_IdeleNormLine
                        N24_ExplicitSpectralLine
                        P00I_MirrorIntersections
                        P00J_PolarMirrorCylinder
                        P00K_GrayPolarCylinder
                        P00M_RebaseCylinder
                        P00N_CompositeHyperplane
                        P00Q_DecayOscillationCylinder
                        P00R_CylinderEquivalence
                        P00S_ProjCylinder
                        P00T_ArakelovDivisor
                        P00U_KuttakaNumberField
                        P00V_SelmerCylinder
                        P00W_HeterodyneSeesaw
                        P01_BaseVariantCylinder
                        P02_MasterCylinder
                        P02b_PrimePositionCylinder
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P03c_KisinJumpFrame
                        P03d_PrimeKuttakaCF.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNIFIED S^2 / S^1 x S^2 CYLINDER CLOSURE & PRIME SPIRAL                *)
(** ========================================================================= *)

Theorem s2_unified_cylinder_closure :
  (* P00R: compact polar cylinder on S^2 *)
  (forall v : cyl_sphere_val,
     let '(X, Y, Z) := cs_to_S2 v in X * X + Y * Y + Z * Z = 1) /\
  (* P01: 3D base-variant cylinder 0-ULP rebase invariance on S^2 *)
  (forall lnB2 (v : bvcyl_ext),
     lnB2 <> 0 ->
     bvc_to_S2 (bvc_rebase_ext lnB2 v) = bvc_to_S2 v) /\
  (* P02: consolidated master cylinder on S^2 with equatorial mirror flip *)
  (forall v : mc_ext,
     let '(X, Y, Z) := mc_to_S2 v in
     X * X + Y * Y + Z * Z = 1 /\
     mc_to_S2 (mc_mirror_ext v) = (X, Y, - Z)) /\
  (* P02b: prime-position spiral on S^2 (equator at 1, northern hemisphere for p >= 2) *)
  (forall lnB, lnB <> 0 ->
     pp_to_S2 lnB 1%nat = (1, 0, 0) /\
     (forall p, (2 <= p)%nat ->
        let '(_, _, Z) := pp_to_S2 lnB p in 0 < Z /\ Z < 1)) /\
  (* P00N: composite hyperplane closed on S^1 x S^2 with rebase invariance *)
  (forall (p : hpt_closed_R) lnB2 (Hln2 : lnB2 <> 0),
     let '((X1, Y1), (X2, Y2, Z2)) := hpt_to_S1_S2 p in
     X1 * X1 + Y1 * Y1 = 1 /\
     X2 * X2 + Y2 * Y2 + Z2 * Z2 = 1 /\
     hpt_to_S1_S2 (hp_closed_rebase p lnB2 Hln2) = hpt_to_S1_S2 p).
Proof.
  split; [exact cs_to_S2_unit_sphere |].
  split; [intros lnB2 v Hln2; exact (proj2 (bvc_rebase_ext_preserves_sphere lnB2 v Hln2)) |].
  split; [intros v; pose proof (mc_to_S2_unit_sphere v) as Hu;
          pose proof (mc_to_S2_mirror_flips_Z v) as Hf;
          destruct (mc_to_S2 v) as [[X Y] Z]; split; assumption |].
  split; [intros lnB HlnB; split;
          [exact (pp_to_S2_unit_at_equator lnB HlnB)
          | intros p Hp; exact (pp_to_S2_prime_northern_hemisphere lnB p HlnB Hp)] |].
  intros p lnB2 Hln2.
  pose proof (hpt_to_S1_S2_on_product p) as Hprod.
  pose proof (hpt_closed_rebase_invar p lnB2 Hln2) as Hreb.
  destruct (hpt_to_S1_S2 p) as [[X1 Y1] [[X2 Y2] Z2]].
  destruct Hprod as [H1 H2].
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 2. CLOSED SEESAW–SIEGEL–PETERSSON BRIDGE OVER [0, +inf] AND H_bar         *)
(** ========================================================================= *)

Theorem seesaw_siegel_petersson_closed_time_bridge :
  (* N11: radial time mirror swaps 0 <-> +inf with unique fixed point t = 1 *)
  (gt_radial_mirror gt_zero = gt_inf /\
   gt_radial_mirror gt_inf = gt_zero /\
   (forall t, 0 < t -> (gt_radial_mirror (gt_pos t) = gt_pos t <-> t = 1))) /\
  (* P00W: closed Gaussian seesaw self-adjointness on [0, +inf] *)
  (forall tau xs ys f g,
     gt_valid tau ->
     inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f) g =
     inner_sum xs f (het_lift ys (gauss_het_kernel_ext tau) g)) /\
  (* P03a + N21: cusp-closed Eisenstein non-negativity & Kuttaka cusp reduction *)
  (forall s z pairs,
     uhp_valid z ->
     Forall (fun p => fst p <> 0%Z \/ snd p <> 0%Z) pairs ->
     0 <= eisenstein_sum_ext s z pairs) /\
  (forall p q, q <> 0%Z -> uhp_mod_orbit (uhp_cusp p q) uhp_inf) /\
  (* P03b + P03a: uniform closed Petersson-Siegel collision over [0, +inf] *)
  (forall (tau : gauss_time_ext) (xs ys : list R) (f : R -> R)
          (facs : list (nat * nat))
          (h_main V delta rowDim m remainder err_lo err_hi diag off_diag : R),
     gt_valid tau ->
     Forall (fun pe => (1 <= fst pe)%nat) facs ->
     inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f)
                  (het_lift xs (gauss_het_kernel_ext tau) f) +
       ad_deg 1 (ad_principal_list 1 facs) <=
       (V + 2 * delta) / rowDim - h_main + err_lo ->
     PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag ->
     remainder <= (err_lo + err_hi) / m).
Proof.
  split; [destruct gt_radial_mirror_swaps_endpoints as [H0 H1];
          split; [exact H0 | split; [exact H1 | exact gt_radial_mirror_unique_fixpoint]] |].
  split; [exact gauss_het_seesaw_ext_self_adj |].
  split; [exact eisenstein_sum_ext_nonneg |].
  split; [exact uhp_cusp_reduces_to_inf |].
  exact petersson_siegel_collision_ext.
Qed.

(** ========================================================================= *)
(** 3. UNIVERSAL MIRROR-ASYMMETRY <= INVARIANT HEIGHT/NORM/CARDINALITY LAW    *)
(** ========================================================================= *)

Theorem mirror_asymmetry_invariant_bound_law :
  (* P00S: projective log-ratio bounded by projective height *)
  (forall lnB g x y,
     0 < lnB -> (1 <= x)%nat -> (1 <= y)%nat ->
     (1 <= g)%nat -> (g <= Nat.min x y)%nat ->
     0 <= Rabs (pc_log_ratio lnB x y) /\
     Rabs (pc_log_ratio lnB x y) <= pc_coord_proj_height lnB g [x; y]) /\
  (* P00T: Arakelov degree bounded by total norm; principal divisors on 0-intercept *)
  (forall lnB D,
     - ad_total_norm lnB D <= ad_deg lnB D /\
     ad_deg lnB D <= ad_total_norm lnB D /\
     ad_total_norm lnB (ad_neg D) = ad_total_norm lnB D) /\
  (forall lnB xs,
     lnB <> 0 -> Forall (fun p => (1 <= fst p)%nat) xs ->
     ad_deg lnB (ad_principal_list lnB xs) = 0) /\
  (* P03c: Kisin jump asymmetry bounded by log |det A|, preserved by swap mirror *)
  (forall p j1 j2 A,
     (2 <= p)%Z -> is_kisin_jump_frame p j1 j2 A ->
     is_kisin_jump_frame p j2 j1 A /\
     Rabs (INR j1 - INR j2) * ln (IZR p) <= ln (IZR (Z.abs (mat2_det A)))).
Proof.
  split; [intros lnB g x y Hln Hx Hy Hg Hmin;
          destruct (pc_log_ratio_proj_height_bounds lnB g x y Hln Hg ltac:(lia) ltac:(lia))
            as [_ [[H0 H1] _]]; split; assumption |].
  split; [intros lnB D; destruct (ad_deg_norm_bounds lnB D) as [H1 H2];
          repeat split; [exact H1 | exact H2 | apply ad_neg_preserves_norm] |].
  split; [intros lnB xs Hln Hxs;
          exact (proj1 (ad_principal_on_mirror_intercept lnB xs Hln Hxs)) |].
  intros p j1 j2 A Hp Hk.
  split; [exact (kisin_jump_swap_mirror p j1 j2 A Hk) |].
  destruct (kisin_jump_asymmetry_bounds p j1 j2 A Hp Hk) as [_ [_ [_ Hbd]]].
  exact Hbd.
Qed.

(** ========================================================================= *)
(** 4. CLOSED STRIP [0, 1], S^1 CIRCLE CLOSURE & MODULAR S-MIRROR             *)
(** ========================================================================= *)

Theorem closed_strip_and_circle_mirror_trichotomy :
  (* N05: [0, 1] -> S^1 circle closure gluing 0, 1 -> (1, 0), sign mirror at (-1, 0) *)
  (u_closed_to_S1 0 = (1, 0) /\
   u_closed_to_S1 1 = (1, 0) /\
   u_closed_to_S1 u_sign_mirror = (-1, 0)) /\
  (* P00Q: closed critical strip [0, 1] envelope & exact boundary mirror product *)
  (forall lnB sg t k,
     lnB <> 0 -> in_unit_closed sg ->
     let p := dcyl_point lnB sg t k in
     let q := dcyl_point lnB (u_not_sign sg) t k in
     let mp := sqrt (fst p * fst p + snd p * snd p) in
     let mq := sqrt (fst q * fst q + snd q * snd q) in
     / INR (S k) <= mp /\ mp <= 1 /\ mp * mq = / INR (S k)) /\
  (* N21: modular S-mirror involution on H_bar with unique interior fixed point z = i *)
  (forall x y, 0 < y -> (uhp_S (uhp_int x y) = uhp_int x y <-> x = 0 /\ y = 1)).
Proof.
  split; [destruct u_closed_to_S1_glues_endpoints as [H0 H1];
          repeat split; [exact H0 | exact H1 | exact u_closed_to_S1_sign_mirror_antipode] |].
  split; [intros lnB sg t k Hln Hsg p q mp mq;
          destruct (dcyl_point_closed_strip_bounds lnB Hln sg t k Hsg) as [[Hlo Hhi] _];
          destruct (dcyl_closed_strip_mirror_product lnB Hln sg t k Hsg) as [_ Hprod];
          fold p q mp mq in Hlo, Hhi, Hprod;
          repeat split; assumption |].
  exact uhp_S_unique_int_fixpoint.
Qed.

(** ========================================================================= *)
(** 5. IDELE NORM QUOTIENT & EXPLICIT SPECTRAL COLLAPSE CONSOLIDATION         *)
(** ========================================================================= *)

Theorem idele_and_spectral_collapse_consolidation :
  (* N23: principal idele collapse, quotient invariance, and exponential norm sandwich *)
  (forall xs : list (nat * Z),
     idele_log_norm (idele_principal xs) = 0 /\
     idele_norm (idele_principal xs) = 1) /\
  (forall (a : finite_idele) (xs : list (nat * Z)),
     idele_quot_eq (idele_mul a (idele_principal xs)) a) /\
  (forall a : finite_idele,
     exp (- idele_total_norm a) <= idele_norm a <= exp (idele_total_norm a)) /\
  (* N24: real spectral line characterization, Weil prime sum symmetry/bound, positivity *)
  (forall (sg t : R) (z : R * R),
     (spec_on_real_line (spec_coord sg t) <-> sg = u_sign_mirror) /\
     (spec_mirror z = z <-> spec_on_real_line z)) /\
  (forall (f : R -> R) (X : nat),
     weil_prime_sum (fun x => f (- x)) X = weil_prime_sum f X) /\
  (forall (f : R -> R) (M : R) (X : nat),
     0 <= M ->
     (forall x, Rabs (f x) <= M) ->
     Rabs (weil_prime_sum f X) <= 2 * M * weil_prime_weight_sum X) /\
  (forall cs : list R,
     0 <= spec_quad_sum cs) /\
  (* P00I: coupled idele-spectral joint mirror intercept & two-axis intercept bounds *)
  (forall p : finite_idele * (R * R),
     idele_log_norm (fst (is_idele_mirror p)) = idele_log_norm (fst p) /\
     snd (is_spec_mirror p) = snd p <->
     idele_log_norm (fst p) = 0 /\ spec_on_real_line (snd p)) /\
  (forall (a : finite_idele) (sg t : R),
     in_unit_closed sg ->
     (- idele_total_norm a <= idele_log_norm a <= idele_total_norm a) /\
     (0 <= Rabs (snd (spec_coord sg t)) <= 1 / 2)).
Proof.
  split; [exact idele_principal_collapses_to_intercept |].
  split; [exact idele_mul_principal_quot_eq |].
  split; [exact idele_norm_sandwich |].
  split; [exact spec_on_real_line_iff |].
  split; [exact weil_prime_sum_even_sym |].
  split; [exact weil_prime_sum_abs_bound |].
  split; [exact spec_quad_sum_nonneg |].
  split; [exact is_joint_intercept_iff |].
  exact is_plane_intercept_bounds.
Qed.

(** ========================================================================= *)
(** 6. COMPLETE REMAINING-SURFACE CLOSURE CONSOLIDATION (P00M, P00S, P00U,    *)
(**    P03d) — ALL BASE SURFACES CLOSED OUTSIDE THE 3 BOUNDARY SURFACES       *)
(** ========================================================================= *)

Theorem remaining_base_surfaces_closed :
  (* P00M: continuous rebase cylinder closed on S^2 with 0-ULP rebase & Z-mirror *)
  (forall Qr lnB0 Qb lnBb Mr Mb,
     0 < Qr -> 0 < lnB0 ->
     (forall v : rcyl_ext,
        let '(X, Y, Z) := rcyl_ext_to_S2 Qr lnB0 Qb lnBb Mr Mb v in
        X * X + Y * Y + Z * Z = 1 /\
        rcyl_ext_to_S2 Qr lnB0 Qb lnBb Mr Mb (rcyl_ext_mirror Mr v) = (X, Y, - Z)) /\
     (forall b2 (v : rcyl_ext),
        rcyl_ext_to_S2 Qr lnB0 Qb lnBb Mr Mb (rcyl_ext_rebase Qb lnBb Mr Mb b2 v) =
        rcyl_ext_to_S2 Qr lnB0 Qb lnBb Mr Mb v)) /\
  (* P00S: projective cylinder closed on RP^1 ~= S^1 with exact scale invariance *)
  (forall (p : Z * Z) (k : Z),
     (fst p <> 0 \/ snd p <> 0)%Z -> (k <> 0)%Z ->
     (let '(X, Y) := pc_to_S1 p in X * X + Y * Y = 1) /\
     pc_to_S1 ((k * fst p)%Z, (k * snd p)%Z) = pc_to_S1 p) /\
  (* P00U: quadratic Pell hyperbola closed on S^1 with Galois mirror reflection *)
  (forall (D : Z) (x : QuadInt),
     (0 < D)%Z -> (fst x <> 0 \/ snd x <> 0)%Z ->
     let '(X, Y) := qi_pell_to_S1 D x in
     X * X + Y * Y = 1 /\
     qi_pell_to_S1 D (qi_conj x) = (X, - Y)) /\
  (* P03d: prime Kuttaka unimodular chain closed faithfully on RP^1 ~= S^1 *)
  (forall (ps : list nat) (p : Z * Z) (k : Z),
     (fst p <> 0 \/ snd p <> 0)%Z -> (k <> 0)%Z ->
     let M := prime_line_kuttaka_prod ps in
     let q := mat2_apply_Z M p in
     (fst q <> 0 \/ snd q <> 0)%Z /\
     (let '(X, Y) := pc_to_S1 q in X * X + Y * Y = 1) /\
     pc_to_S1 (mat2_apply_Z M ((k * fst p)%Z, (k * snd p)%Z)) = pc_to_S1 q).
Proof.
  split; [| split; [| split]].
  - intros Qr lnB0 Qb lnBb Mr Mb HQr HlnB0. split.
    + intros v.
      pose proof (rcyl_ext_to_S2_unit_sphere Qr lnB0 Qb lnBb Mr Mb v) as Hu.
      pose proof (rcyl_ext_mirror_flips_Z Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 v) as Hm.
      destruct (rcyl_ext_to_S2 Qr lnB0 Qb lnBb Mr Mb v) as [[X Y] Z].
      split; assumption.
    + intros b2 v.
      exact (rcyl_ext_rebase_preserves_S2 Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 b2 v).
  - intros p k Hnz Hk.
    split; [apply pc_to_S1_on_circle; exact Hnz | apply pc_to_S1_scale_invariant; assumption].
  - intros D x HD Hnz.
    pose proof (qi_pell_to_S1_closure D x HD Hnz) as Hc.
    destruct (qi_pell_to_S1 D x) as [X Y].
    destruct Hc as [Hu [_ [Hm _]]]. split; assumption.
  - exact prime_line_kuttaka_RP1_closure.
Qed.
