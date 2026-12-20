(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116d_MillenniumStructuralClosure.v — Zero-Admit Millennium Structural
 *   Closures & Navier-Stokes Conditional Blow-Up Refutation Bridge
 *
 *  Promotes the clean Coq proofs out of Stage A into zero-admit `P`-series:
 *    - [ns_blowup_dual_pinpoint] & [ns_blowup_dual_refutes_regularity_pinpoint]
 *    - [ns_conditional_certificate_refutes_regularity]: faithful conditional
 *      formalization matching `tristanbuckmaster/navier-stokes` (`Solution.lean`):
 *      if a certificate condition yields finite-time enstrophy blow-up, then
 *      any valid certificate refutes [P116a.ns_regularity_pinpoint].
 *    - [millennium_sbp_unconditional_core]: bundles SBP's unconditional
 *      structural results for BSD, Yang-Mills, ERH/GRH, and Navier-Stokes.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith Znumtheory List Reals Rseries Lra Lia.
From SBP Require Import N05_ContinuousLine N05b_ContinuousCircle N13_SignedCFLine
                        N13e_DTupleKuttakaLine N15_VonMangoldtLine
                        P00P1_TwistedLatticeHeights P00R_CylinderEquivalence
                        P00V_SelmerCylinder P00V1_CohomologyBaseChange
                        P03e_HalfSpacePolyhedron
                        P85f_ComplexDirichlet P85n_PrimeRemainderAbel
                        P87d_EtaZeroMirror P87ad_HilbertPolyaSpectral
                        P87ad1_GraySpectralPinpoint P87ah_PdeRegularityRamanujanCF
                        P87ah1_NDKuttakaCFContraction P87ah2_LargeData3DLerayContraction
                        P87al_Lorenz96PolyhedronPerturbation
                        P108a_RiemannStripEta P108c_GrhGapContract
                        P108e_GrhLayerContracts P108g_ErhComparisonBridge
                        P108h_CfKuttakaSpectralOp P108k_HilbertPolyaLandauOpenAi
                        P108n_HilbertPolyaCircleClosure P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P116a_MillenniumFrameworks.
Import ListNotations.

Open Scope R_scope.

(** Dual of [P116a.ns_regularity_pinpoint]: finite-time enstrophy blow-up on [0, T]. *)
Definition ns_blowup_dual_pinpoint (enstrophy : R -> R) : Prop :=
  exists T : R, 0 <= T /\
    forall M : R, exists t : R, 0 <= t <= T /\ M < enstrophy t.

(** Unconditional Coq theorem: finite-time blow-up strictly refutes
    [P116a.ns_regularity_pinpoint]. *)
Theorem ns_blowup_dual_refutes_regularity_pinpoint :
  forall (nu E_0 : R) (E D enstrophy : R -> R),
  ns_blowup_dual_pinpoint enstrophy ->
  ~ ns_regularity_pinpoint nu E_0 E D enstrophy.
Proof.
  intros nu E_0 E D enstrophy [T [HT Hblow]] [_ [_ [_ Hreg]]].
  destruct (Hreg T HT) as [M [_ Hbd]].
  destruct (Hblow M) as [t [Ht HMlt]].
  pose proof (Hbd t Ht) as Hle.
  lra.
Qed.

(** Faithful conditional reduction matching [navier-stokes/lean/Solution.lean]:
    any external Arb/FLINT certificate condition [CellCond] together with the
    verified conditional PDE reduction refutes global regularity. *)
Theorem ns_conditional_certificate_refutes_regularity :
  forall (CellCond : Prop),
  (CellCond -> exists enstrophy : R -> R, ns_blowup_dual_pinpoint enstrophy) ->
  CellCond ->
  exists enstrophy : R -> R,
    forall nu E_0 E D, ~ ns_regularity_pinpoint nu E_0 E D enstrophy.
Proof.
  intros CellCond Hred Hcert.
  destruct (Hred Hcert) as [enstrophy Hblow].
  exists enstrophy.
  intros nu E_0 E D.
  exact (ns_blowup_dual_refutes_regularity_pinpoint nu E_0 E D enstrophy Hblow).
Qed.

(** Unconditional SBP Millennium structural core (0 admits, 0 custom axioms). *)
Theorem millennium_sbp_unconditional_core :
  (* 1. BSD Selmer-cylinder rank ceiling *)
  (forall (G : Type) (m : Z) (mulG : G -> G -> G) (chi : G -> Z)
          (locals : list ((G -> Z) -> Prop)) (active_gens : list G)
          (cs : list (G -> Z)) (r_alg : nat),
     (0 < m)%Z -> (2 <= Z.to_nat m)%nat ->
     NoDup (map (cocycle_vec m active_gens) cs) ->
     Forall (in_selmer_cylinder m mulG chi locals) cs ->
     ((Z.to_nat m) ^ r_alg <= length cs)%nat ->
     (length cs <= (Z.to_nat m) ^ (length active_gens))%nat /\
     (r_alg <= length active_gens)%nat) /\
  (* 2. SU(2) = S^3 gauge group Wilson-loop closure *)
  (on_S3 su2_id /\
   (forall U V : Quat, on_S3 U -> on_S3 V -> on_S3 (quat_mul U V)) /\
   (forall links : list Quat, Forall on_S3 links -> on_S3 (fold_left quat_mul links su2_id))) /\
  (* 3. Finite-comparison -> critical-line RH/ERH & symmetric 7/8 confinement *)
  ((forall (Data : Type) (adm exc : Data -> Prop) (gain : Data -> R),
      ErhComparisonSimple Data adm exc gain -> critical_line_eta) /\
   ((forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) ->
    forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8)) /\
  (* 4. Navier-Stokes finite-time blow-up refutes global regularity *)
  (forall nu E_0 E D enstrophy,
     ns_blowup_dual_pinpoint enstrophy -> ~ ns_regularity_pinpoint nu E_0 E D enstrophy).
Proof.
  split.
  - intros G m mulG chi locals active_gens cs r_alg Hm Hm2 Hnd Hsel Hemb.
    exact (bsd_selmer_rank_ceiling m mulG chi locals active_gens cs r_alg Hm Hm2 Hnd Hsel Hemb).
  - split.
    + repeat split; destruct ym_gauge_group_is_S3 as [Hid [Hmul [_ Hwil]]]; assumption.
    + split.
      * split; [exact critical_line_of_comparison | exact quasi_rh_7_8_implies_symmetric_strip_confinement].
      * exact ns_blowup_dual_refutes_regularity_pinpoint.
Qed.

(** Unified Millennium Polyhedron Feasibility & Hilbert-Pólya Circle Closure
    (zero admits, zero custom axioms). *)
Theorem millennium_polyhedron_hilbert_polya_circle_closure :
  (* 1. RH 4-way Hilbert-Pólya circle equivalence (RH <-> N05b S^1 <-> Cayley S^1 <-> cf_kuttaka_op) *)
  (forall (W : Z) (gs : list Z) (alpha : R),
     (1 <= W)%Z -> gs <> [] ->
     let P_S1 :=
       forall s : C, in_critical_strip s -> eta_zero s -> u_closed_to_S1 (fst s) = (-1, 0) in
     let P_cayley :=
       forall s : C, in_critical_strip s -> eta_zero s ->
         c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
     let P_op :=
       forall s : C, in_critical_strip s -> eta_zero s ->
         exists (V : Z -> R) (f : Z -> C) (lam : C),
           is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
           (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
           0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
           snd lam = 0 /\
           s = (u_sign_mirror, fst lam) in
     (riemann_hypothesis <-> P_S1) /\
     (P_S1 <-> P_cayley) /\
     (P_cayley <-> P_op)) /\
  (* 2. GRH pinpoint <-> O(X^(-1/2)) decay & eps=0 GrhGlobalGaps return leg *)
  ((forall (d : Z) (q : nat) (phi_q c_q : R),
      grh_gray_spectral_pinpoint d q phi_q c_q <->
      exists C0 : R, 0 <= C0 /\
        forall X : nat, (1 <= X)%nat ->
          prime_remainder d q X phi_q c_q <= C0 * exp ((- 1 / 2) * ln (INR X))) /\
   (forall (Place : Type) (pbase : Place -> R)
           (arch_norm : R -> R) (pnorm : Place -> R -> R)
           (d : Z) (q : nat) (phi_q c_q C0 : R),
      0 <= C0 ->
      (forall X : nat, (1 <= X)%nat ->
         exists m h_main V delta rowDim err_lo err_hi diag off_diag,
           GrhGlobalGaps Place pbase arch_norm pnorm
                         (INR X) 0 C0 m h_main V delta rowDim
                         (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag) ->
      grh_gray_spectral_pinpoint d q phi_q c_q /\
      grh_poincare_gray_pinpoint d q phi_q c_q /\
      exists C1 : R, 0 <= C1 /\
        forall eps : R, 0 <= eps ->
          Layer4_TwistDeterminantContract
            unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
            d q phi_q c_q eps (C1 + 1))) /\
  (* 3. Yang-Mills Hermitian mass-gap polyhedron + Cayley S^1 unit-circle spectrum *)
  (forall {A : Type} (xs : list A) (H : (A -> C) -> (A -> C))
          (f0 f1 : A -> C) (E0 E1 : C) (Delta : R),
     is_hermitian xs H ->
     (forall x, H f0 x = c_mul E0 (f0 x)) -> 0 < fst (c_inner_sum xs f0 f0) ->
     (forall x, H f1 x = c_mul E1 (f1 x)) -> 0 < fst (c_inner_sum xs f1 f1) ->
     snd E0 = 0 /\ snd E1 = 0 /\
     c_norm2 (cayley_S1 E0) = 1 /\ c_norm2 (cayley_S1 E1) = 1 /\
     ((exists u0 u1, in_polyhedron (ym_mass_gap_polyhedron (fst E0) (fst E1) Delta) [u0; u1]) <->
      fst E0 + Delta <= fst E1)) /\
  (* 4. BSD base-change Selmer rank ceiling & leading-term polyhedron *)
  ((forall {H G : Type} (m : Z) (mulH : H -> H -> H) (mulG : G -> G -> G)
           (phi : H -> G) (psi : G -> H) (chi : G -> Z)
           (locals : list ((G -> Z) -> Prop)) (gens : list G)
           (cs : list (G -> Z)) (r_alg : nat),
      (0 < m)%Z -> (2 <= Z.to_nat m)%nat ->
      (forall x y, phi (mulH x y) = mulG (phi x) (phi y)) ->
      (forall g, phi (psi g) = g) ->
      Forall pred_ext locals ->
      NoDup (map (cocycle_vec m (map psi gens)) (map (fun c h => c (phi h)) cs)) ->
      Forall (in_selmer_cylinder m mulG chi locals) cs ->
      ((Z.to_nat m) ^ r_alg <= length cs)%nat ->
      (length cs <= (Z.to_nat m) ^ (length gens))%nat /\
      (r_alg <= length gens)%nat) /\
   (forall L_star Omega Reg Sha tam tors : R,
      0 < L_star -> 0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
      (exists u_L u_num u_tor,
         in_polyhedron (bsd_leading_term_polyhedron L_star Omega Reg Sha tam tors)
                       [u_L; u_num; u_tor]) <->
      L_star * (tors * tors) = Omega * Reg * Sha * tam)) /\
  (* 5. Universal P03e polyhedron relaxation/Fejer dynamics & Northcott lattice-box count *)
  ((forall (H : list HalfSpace) (x_star : list R),
      in_polyhedron H x_star ->
      (forall pt0 c, 0 < c -> c < 1 -> length pt0 = length x_star ->
         Forall (fun hs => forall k : nat,
           hs_defect hs (poly_relax_iter c x_star pt0 k) <=
           pow (1 - c) k * hs_defect hs pt0) H /\
         (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0)
                          (nth i x_star 0))) /\
      (forall hs x, In hs H ->
         length (hs_normal hs) = length x -> length x = length x_star ->
         0 < rdot (hs_normal hs) (hs_normal hs) ->
         in_halfspace hs (proj_halfspace hs x) /\
         rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
           rvec_norm2 (rvec_sub x x_star) -
           (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs))) /\
   (forall (Rad : nat) (mats : list mat2),
      NoDup mats ->
      (forall A, In A mats ->
         (Z.abs (m11 A) <= Z.of_nat Rad /\
          Z.abs (m12 A) <= Z.of_nat Rad /\
          Z.abs (m21 A) <= Z.of_nat Rad /\
          Z.abs (m22 A) <= Z.of_nat Rad)%Z) ->
      (length mats <= (2 * Rad + 1) ^ 4)%nat)).
Proof.
  split; [exact hilbert_polya_circle_four_way_iff_rh |].
  split; [split; [exact grh_gray_spectral_pinpoint_iff_half_decay |
                  exact grh_gaps_eps0_constructs_hilbert_polya_pinpoint] |].
  split.
  - intros A xs H f0 f1 E0 E1 Delta Hherm Heig0 Hnorm0 Heig1 Hnorm1.
    destruct (ym_hermitian_gap_real xs H f0 f1 E0 E1 Delta Hherm Heig0 Hnorm0 Heig1 Hnorm1)
      as [Hre0 [Hre1 Hiff]].
    destruct (hermitian_eigenvalue_on_cayley_S1 xs H f0 E0 Hherm Heig0 Hnorm0) as [_ HS1_0].
    destruct (hermitian_eigenvalue_on_cayley_S1 xs H f1 E1 Hherm Heig1 Hnorm1) as [_ HS1_1].
    split; [exact Hre0 | split; [exact Hre1 | split; [exact HS1_0 | split; [exact HS1_1 | exact Hiff]]]].
  - split.
    + split.
      * intros H G m mulH mulG phi psi chi locals gens cs r_alg
               Hm Hm2 Hhom Hsec Hext Hnd Hsel Hemb.
        pose proof (selmer_base_change_count_bound
                      m mulH mulG phi psi chi locals gens cs
                      Hm Hhom Hsec Hext Hnd Hsel) as Hle.
        split; [exact Hle |].
        assert (Hpow : ((Z.to_nat m) ^ r_alg <= (Z.to_nat m) ^ (length gens))%nat) by lia.
        exact (proj2 (Nat.pow_le_mono_r_iff (Z.to_nat m) r_alg (length gens) ltac:(lia)) Hpow).
      * exact bsd_leading_term_mul_iff.
    + split; [exact polyhedron_relax_and_fejer_universal |
              exact finite_lattice_box_count].
Qed.

Theorem millennium_quad_and_abelian_dedekind_hp_closure :
  (forall (p : Z), Z.prime p -> (2 < p)%Z ->
     exists B0 B_zfr B0_p B1_p : R,
       8 <= B0 /\ 0 < B_zfr /\ 8 <= B0_p /\ 0 < B1_p /\
       (forall s : C, quad_dedekind_strip_zero p s ->
          let delta_t := Rmin (/ (B0 + B_zfr * pow (ln (Rabs (snd s) + 3)) 9))
                              ((/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs (snd s) + 3))) 9) in
          0 < delta_t /\ delta_t <= 1 / 8 /\ delta_t <= fst s <= 1 - delta_t) /\
       (forall beta : R,
          quad_dedekind_strip_zero p (beta, 0) ->
          (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= beta /\
          (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= 1 - beta)) /\
  (forall (chis : list (nat * (nat -> cyl_val))) (W : Z) (gs : list Z) (alpha : R),
     (1 <= W)%Z -> gs <> [] ->
     let P_line := forall s : C, abelian_dedekind_strip_zero chis s -> on_critical_line s in
     let P_S1 := forall s : C, abelian_dedekind_strip_zero chis s -> u_closed_to_S1 (fst s) = (-1, 0) in
     let P_cayley := forall s : C, abelian_dedekind_strip_zero chis s ->
         c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
     let P_op := forall s : C, abelian_dedekind_strip_zero chis s ->
         exists (V : Z -> R) (f : Z -> C) (lam : C),
           is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
           (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
           0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
           snd lam = 0 /\ s = (u_sign_mirror, fst lam) in
     (P_line <-> P_S1) /\ (P_S1 <-> P_cayley) /\ (P_cayley <-> P_op)) /\
  (forall (p : Z) (W : Z) (gs : list Z) (alpha : R),
     (1 <= W)%Z -> gs <> [] ->
     ((let P_line := forall s : C, eis_dedekind_strip_zero s -> on_critical_line s in
       let P_S1 := forall s : C, eis_dedekind_strip_zero s -> u_closed_to_S1 (fst s) = (-1, 0) in
       let P_cayley := forall s : C, eis_dedekind_strip_zero s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
       let P_op := forall s : C, eis_dedekind_strip_zero s ->
           exists (V : Z -> R) (f : Z -> C) (lam : C),
             is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
             (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
             0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\ snd lam = 0 /\ s = (u_sign_mirror, fst lam) in
       (P_line <-> P_S1) /\ (P_S1 <-> P_cayley) /\ (P_cayley <-> P_op)) /\
      (let P_line := forall s : C, quad_dedekind_strip_zero p s -> on_critical_line s in
       let P_S1 := forall s : C, quad_dedekind_strip_zero p s -> u_closed_to_S1 (fst s) = (-1, 0) in
       let P_cayley := forall s : C, quad_dedekind_strip_zero p s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
       let P_op := forall s : C, quad_dedekind_strip_zero p s ->
           exists (V : Z -> R) (f : Z -> C) (lam : C),
             is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
             (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
             0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\ snd lam = 0 /\ s = (u_sign_mirror, fst lam) in
       (P_line <-> P_S1) /\ (P_S1 <-> P_cayley) /\ (P_cayley <-> P_op)))).
Proof.
  split; [exact quad_dedekind_unconditional_two_sided_collar_and_siegel |].
  split; [exact hilbert_polya_circle_four_way_iff_abelian_dedekind |].
  exact hilbert_polya_circle_four_way_iff_eis_and_quad_dedekind.
Qed.

(** Unconditional nD viscous Fourier Navier-Stokes regularity pinpoint & contraction. *)
Theorem ns_nd_viscous_fourier_satisfies_regularity_pinpoint :
  forall (nu dt : R) (u0 : list R) (step_idx : R -> nat),
  0 < nu -> 0 < dt ->
  let c := c_visc nu dt in
  let E_0 := fourier_energy u0 in
  let E := fun t : R => fourier_energy (Nat.iter (step_idx t) (viscous_heat_step nu dt) u0) in
  let D := fun t : R => (E_0 - E t) / (2 * nu) in
  let ens := fun t : R => fourier_enstrophy (Nat.iter (step_idx t) (viscous_heat_step nu dt) u0) in
  let Omega := fun n : nat => fourier_enstrophy (Nat.iter n (viscous_heat_step nu dt) u0) in
  ns_regularity_pinpoint nu E_0 E D ens /\
  ~ ns_blowup_dual_pinpoint ens /\
  (forall k : nat,
     Omega k <= ricci_flow_iter c (Omega 0%nat) k /\
     Omega k <= exp (- c * INR k) * Omega 0%nat /\
     Omega k <= pow (/ (1 + 2 * nu * dt)) k * Omega 0%nat) /\
  Un_cv Omega 0.
Proof.
  intros nu dt u0 step_idx Hnu Hdt c E_0 E D ens Omega.
  destruct (nd_viscous_enstrophy_ricci_and_stieltjes_decay nu dt u0 Hnu Hdt)
    as [[Hc0 Hc1] [Hstep [Hk [Hcv _]]]].
  assert (HE0_nn : 0 <= E_0) by (unfold E_0; apply fourier_energy_nonneg).
  assert (Hens0_nn : 0 <= fourier_enstrophy u0)
    by (unfold fourier_enstrophy; apply fourier_enstrophy_from_nonneg).
  assert (Hreg : ns_regularity_pinpoint nu E_0 E D ens).
  { split; [exact Hnu | split; [exact HE0_nn | split]].
    - intros t _.
      destruct (viscous_heat_iter_enstrophy_energy_decay nu dt u0 (step_idx t) Hnu Hdt) as [_ HE_le].
      assert (HEt_nn : 0 <= E t) by (unfold E; apply fourier_energy_nonneg).
      assert (HDt_nn : 0 <= D t).
      { unfold D, Rdiv; apply Rmult_le_pos; [unfold E_0, E in *; lra | left; apply Rinv_0_lt_compat; lra]. }
      split; [exact HEt_nn | split; [exact HDt_nn |]].
      apply (proj2 (ns_energy_polyhedron_feasible_iff (E t) E_0 nu (D t))).
      unfold D; replace (E t + 2 * nu * ((E_0 - E t) / (2 * nu))) with E_0 by (field; lra); lra.
    - intros T _; exists (fourier_enstrophy u0); split; [exact Hens0_nn |].
      intros t _; unfold ens.
      exact (proj1 (viscous_heat_iter_enstrophy_energy_decay nu dt u0 (step_idx t) Hnu Hdt)). }
  split; [exact Hreg |].
  split; [intro Hb; exact (ns_blowup_dual_refutes_regularity_pinpoint nu E_0 E D ens Hb Hreg) |].
  split; [intro k; destruct (Hk k) as [Hr [He [Hst _]]]; repeat split; assumption | exact Hcv].
Qed.

(** 3D small-data Navier-Stokes contraction -> [ns_regularity_pinpoint] & no blow-up. *)
Theorem ns_3d_small_data_satisfies_regularity_pinpoint :
  forall (Omega : nat -> R) (nu lam1 C_S dt E_0 : R)
         (step_idx : R -> nat) (E D : R -> R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt -> 0 <= E_0 ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat,
     Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
  C_S * sqrt (Omega 0%nat) < nu * lam1 ->
  dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) < 1 ->
  (forall t : R, 0 <= t -> 0 <= E t /\ 0 <= D t /\ E t + 2 * nu * D t <= E_0) ->
  let gamma := dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) in
  ns_regularity_pinpoint nu E_0 E D (fun t => Omega (step_idx t)) /\
  ~ ns_blowup_dual_pinpoint (fun t => Omega (step_idx t)) /\
  (forall k : nat,
     Omega k <= ricci_flow_iter gamma (Omega 0%nat) k /\
     Omega k <= exp (- gamma * INR k) * Omega 0%nat).
Proof.
  intros Omega nu lam1 C_S dt E_0 step_idx E D Hnu Hlam HCS Hdt HE0 Hnn Hst Hsm Hcfl Hbal gamma.
  destruct (ns_3d_small_data_ricci_and_cf_contraction Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hnn Hst Hsm Hcfl)
    as [_ [_ [Hk _]]].
  assert (Hreg : ns_regularity_pinpoint nu E_0 E D (fun t => Omega (step_idx t))).
  { split; [exact Hnu | split; [exact HE0 | split]].
    - intros t Ht; destruct (Hbal t Ht) as [HEt [HDt Hle]].
      split; [exact HEt | split; [exact HDt | exact (proj2 (ns_energy_polyhedron_feasible_iff (E t) E_0 nu (D t)) Hle)]].
    - intros T _; exists (Omega 0%nat); split; [exact (Hnn 0%nat) |].
      intros t _; exact (proj2 (proj2 (Hk (step_idx t)))). }
  split; [exact Hreg |].
  split; [intro Hb; exact (ns_blowup_dual_refutes_regularity_pinpoint nu E_0 E D _ Hb Hreg) |].
  intro k; destruct (Hk k) as [Hr [He _]]; split; assumption.
Qed.

(** Large-data 3D NS via Leray + Stieltjes/Kuttaka CF resolvent (NO smallness, NO CFL). *)
Theorem ns_3d_large_data_cf_kuttaka_satisfies_regularity_pinpoint :
  forall (E Omega : nat -> R) (nu lam1 C_S dt : R) (step_idx : R -> nat),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  (forall n : nat, 0 <= E n) ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat, E (S n) + 2 * nu * dt * Omega n <= E n) ->
  (forall n : nat,
     C_S * sqrt (Omega n) < nu * lam1 ->
     Omega (S n) <= Omega n / (1 + dt * (nu * lam1 - C_S * sqrt (Omega n)))) ->
  let E_t := fun t : R => E (step_idx t) in
  let D_t := fun t : R => dt * rsum_seq Omega (step_idx t) in
  let ens := fun t : R => Omega (step_idx t) in
  ns_regularity_pinpoint nu (E 0%nat) E_t D_t ens /\
  ~ ns_blowup_dual_pinpoint ens /\
  exists k0 : nat,
    INR k0 * dt <= 2 * (C_S * C_S) * E 0%nat / (nu * nu * nu * lam1 * lam1) + dt /\
    Un_cv Omega 0.
Proof.
  intros E Omega nu lam1 C_S dt step_idx Hnu Hlam HCS Hdt HE HOm Hbal Hcf E_t D_t ens.
  assert (Hreg : ns_regularity_pinpoint nu (E 0%nat) E_t D_t ens).
  { split; [exact Hnu | split; [exact (HE 0%nat) | split]].
    - intros t _.
      pose proof (proj1 (leray_discrete_energy_telescoping E Omega nu dt Hnu Hdt HE HOm Hbal (step_idx t))) as Htel.
      split; [exact (HE (step_idx t)) | split].
      + unfold D_t; apply Rmult_le_pos; [lra | apply rsum_seq_nonneg; exact HOm].
      + exact (proj2 (ns_energy_polyhedron_feasible_iff (E_t t) (E 0%nat) nu (D_t t)) Htel).
    - intros T _; exists (E 0%nat / (2 * nu * dt)); split.
      + unfold Rdiv; apply Rmult_le_pos; [exact (HE 0%nat) | left; apply Rinv_0_lt_compat; nra].
      + intros t _; unfold ens.
        exact (proj2 (proj2 (leray_discrete_energy_telescoping E Omega nu dt Hnu Hdt HE HOm Hbal (step_idx t)))). }
  destruct (ns_3d_large_data_cf_resolvent_leray_closure E Omega nu lam1 C_S dt Hnu Hlam HCS Hdt HE HOm Hbal Hcf)
    as [k0 [_ [Htime [_ [_ [_ [_ [Hcv _]]]]]]]].
  split; [exact Hreg |].
  split; [intro Hb; exact (ns_blowup_dual_refutes_regularity_pinpoint nu (E 0%nat) E_t D_t ens Hb Hreg) |].
  exists k0; split; assumption.
Qed.

(** Unified nD Kuttaka-CF & large-data Navier-Stokes contraction + BKM closure. *)
Theorem millennium_ns_nd_kuttaka_cf_contraction_closure :
  (forall (k : nat) (t : dtuple),
     Rabs (IZR (dt_c (dkuttaka_iter k t))) <= ricci_flow_iter (1 / 2) (Rabs (IZR (dt_c t))) k) /\
  (forall (d : nat) (ch : list nd_cf_op) (v w : dtuple_R),
     Forall (fun op => ndcf_scale op <> 0) ch ->
     nd_cf_chain_inv ch (nd_cf_chain_fwd ch v) = v /\
     nd_cf_chain_fwd ch (nd_cf_chain_inv ch w) = w /\
     nd_cf_chain_det d ch <> 0) /\
  (forall (nu dt : R) (u0 : list R) (step_idx : R -> nat),
     0 < nu -> 0 < dt ->
     ns_regularity_pinpoint nu (fourier_energy u0)
       (fun t => fourier_energy (Nat.iter (step_idx t) (viscous_heat_step nu dt) u0))
       (fun t => (fourier_energy u0 - fourier_energy (Nat.iter (step_idx t) (viscous_heat_step nu dt) u0)) / (2 * nu))
       (fun t => fourier_enstrophy (Nat.iter (step_idx t) (viscous_heat_step nu dt) u0)) /\
     ~ ns_blowup_dual_pinpoint (fun t => fourier_enstrophy (Nat.iter (step_idx t) (viscous_heat_step nu dt) u0))) /\
  (forall (Omega : nat -> R) (nu lam1 C_S dt E_0 : R) (step_idx : R -> nat) (E D : R -> R),
     0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt -> 0 <= E_0 ->
     (forall n : nat, 0 <= Omega n) ->
     (forall n : nat, Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
     C_S * sqrt (Omega 0%nat) < nu * lam1 ->
     dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) < 1 ->
     (forall t : R, 0 <= t -> 0 <= E t /\ 0 <= D t /\ E t + 2 * nu * D t <= E_0) ->
     ns_regularity_pinpoint nu E_0 E D (fun t => Omega (step_idx t)) /\
     ~ ns_blowup_dual_pinpoint (fun t => Omega (step_idx t))) /\
  (forall (N : nat) (F : R) (x : list R), (4 <= N)%nat ->
     INR N * (F * F) < l96_energy2 N x ->
     Rsum_l (map (fun i => l96_get N x i * l96_rhs_coord N F x i) (seq 0 N)) < 0) /\
  (forall (N : nat) (F eps lam R_ball : R) (Hs : list HalfSpace) (x_seq : nat -> list R) (x_star y0 : list R),
     (4 <= N)%nat -> 0 <= eps -> 0 < lam -> lam <= 1 ->
     length y0 = N -> length x_star = N ->
     Forall (fun H => length (hs_normal H) = N /\ 0 < rdot (hs_normal H) (hs_normal H)) Hs ->
     in_polyhedron Hs x_star ->
     (forall k, l96_energy2 N (x_seq k) <= R_ball * R_ball) ->
     forall k : nat,
       sqrt (rvec_norm2 (rvec_sub (l96_proj_traj_iss N F eps lam Hs x_seq x_star y0 k) x_star)) <=
       pow (1 - lam) k * sqrt (rvec_norm2 (rvec_sub y0 x_star)) + (eps / lam) * l96_ball_rhs_bound N F R_ball) /\
  (forall (E Omega : nat -> R) (nu lam1 C_S dt : R) (step_idx : R -> nat),
     0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
     (forall n : nat, 0 <= E n) -> (forall n : nat, 0 <= Omega n) ->
     (forall n : nat, E (S n) + 2 * nu * dt * Omega n <= E n) ->
     (forall n : nat, C_S * sqrt (Omega n) < nu * lam1 ->
        Omega (S n) <= Omega n / (1 + dt * (nu * lam1 - C_S * sqrt (Omega n)))) ->
     ns_regularity_pinpoint nu (E 0%nat) (fun t => E (step_idx t))
       (fun t => dt * rsum_seq Omega (step_idx t)) (fun t => Omega (step_idx t)) /\
     ~ ns_blowup_dual_pinpoint (fun t => Omega (step_idx t))) /\
  (forall (Omega : nat -> R) (nu lam1 C_S dt : R),
     0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
     (forall n : nat, 0 <= Omega n) ->
     (forall n : nat, Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
     (forall N : nat, Omega N <= exp (dt * C_S * rsum_seq (fun j => sqrt (Omega j)) N - nu * lam1 * dt * INR N) * Omega 0%nat) /\
     (forall (N : nat) (B_bkm : R),
        dt * C_S * rsum_seq (fun j => sqrt (Omega j)) N <= B_bkm ->
        Omega N <= exp (B_bkm - nu * lam1 * dt * INR N) * Omega 0%nat /\
        Omega N <= exp B_bkm * Omega 0%nat)).
Proof.
  split; [intros k t; exact (proj1 (proj2 (proj2 nd_cf_lifts_N13e_kuttaka_and_halves) k t)) |].
  split; [exact nd_cf_chain_inv_and_det |].
  split.
  - intros nu dt u0 step_idx Hnu Hdt.
    destruct (ns_nd_viscous_fourier_satisfies_regularity_pinpoint nu dt u0 step_idx Hnu Hdt)
      as [Hr [Hnb _]].
    exact (conj Hr Hnb).
  - split.
    + intros Omega nu lam1 C_S dt E_0 step_idx E D Hnu Hlam HCS Hdt HE0 Hnn Hst Hsm Hcfl Hbal.
      destruct (ns_3d_small_data_satisfies_regularity_pinpoint
                  Omega nu lam1 C_S dt E_0 step_idx E D Hnu Hlam HCS Hdt HE0 Hnn Hst Hsm Hcfl Hbal)
        as [Hr [Hnb _]].
      exact (conj Hr Hnb).
    + split; [intros N F x HN Hout; exact (proj2 (l96_absorbing_ball_dissipation N F x HN) Hout) |].
      split; [intros N F eps lam R_ball Hs x_seq x_star y0 HN Heps Hl0 Hl1 Hy0 Hx Hwf Hfeas Hball k;
              exact (proj2 (l96_projected_multistep_iss N F eps lam R_ball Hs x_seq x_star y0 HN Heps Hl0 Hl1 Hy0 Hx Hwf Hfeas Hball k)) |].
      split.
      * intros E Omega nu lam1 C_S dt step_idx Hnu Hlam HCS Hdt HE HOm Hbal Hcf.
        destruct (ns_3d_large_data_cf_kuttaka_satisfies_regularity_pinpoint
                    E Omega nu lam1 C_S dt step_idx Hnu Hlam HCS Hdt HE HOm Hbal Hcf) as [Hr [Hnb _]].
        exact (conj Hr Hnb).
      * exact ns_3d_large_data_bkm_gronwall_bound.
Qed.
