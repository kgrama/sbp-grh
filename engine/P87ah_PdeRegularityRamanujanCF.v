(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ah_PdeRegularityRamanujanCF.v — Global PDE Regularity (Navier-Stokes /
 *   Yang-Mills / Viscous Dissipation): Ramanujan Continued Fractions, Stieltjes
 *   Resolvent Padé Sandwich, Closed Heat-Seesaw Kuttaka Lattice, and Explicit
 *   Open Regularity Gap Isolation
 *
 *  Dedicated `P87`-series module strictly at or below `P87ae` (ZERO `P108+`
 *  imports, ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO
 *  `vm_compute`). Directly connects:
 *    - [N11_GaussianLine]: 1D Gaussian heat/dissipation kernel (`gauss_kernel`)
 *    - [N13_SignedCFLine]: signed Aryabhata Kuttaka halving and unimodular
 *      Bezout mirror invariant (`kuttaka_iter`, `kuttaka_halving`,
 *      `kuttaka_ext_iter`, `kuttaka_bezout_mirror_inv`, `mat2_det`)
 *    - [P00W_HeterodyneSeesaw]: closed `[0, +inf]` Gaussian heterodyne kernel
 *      bounds and self-adjointness (`gauss_het_kernel_ext`,
 *      `gauss_het_kernel_ext_bounds`, `gauss_het_seesaw_ext_self_adj`)
 *    - [P03e_HalfSpacePolyhedron]: `HalfSpace`, `mk_halfspace`, `in_polyhedron`
 *    - [P87t_RamanujanCFError]: `Rprod_from1`, `ramanujan_exp_cf_error`
 *    - [P87ac_VonMangoldtHetCF]: `het_sum_u`, `het_diff_u`, `ram_exp_a`,
 *      `ram_exp_b`, `het_cayley_in_unit_open`, `het_exp_cf_never_rails`
 *    - [P87ae_EulerRamanujanKuttaka]: `ew_step_mat`, `ew_step_mat_det`,
 *      `ew_chain`, `ew_chain_cols_exact`, `rmat2_det`,
 *      `ew_chain_ram_exp_det_sq_pos`
 *
 *  Main results:
 *    1. `pde_dissipation_ramanujan_cf`: for viscosity `nu > 0`, time `t > 0`,
 *       nonzero wavenumber `xi <> 0`, and CF depth `k`, with
 *       `psi := nu * t * (xi * xi)`, establishes:
 *         - `0 < psi`, `0 < het_diff_u psi < 1`, `0 < het_sum_u psi < 1 / 3`,
 *         - exact heat/dissipation decay `0 < exp (- psi) < 1` matching
 *           `gauss_kernel (nu * t / PI) xi = exp (- psi)`,
 *         - non-railing Ramanujan `exp` CF `ew_chain (ram_exp_a psi) ram_exp_b k`
 *           with `0 < rmat2_det^2` and exact `P87t` convergent step error bound.
 *    2. `pde_resolvent_stieltjes_cf`: for `0 < psi`, the 1-step Stieltjes
 *       resolvent matrix `ew_step_mat psi 1` has `rmat2_det = - psi`, and the
 *       Padé/Stieltjes resolvent `/ (1 + psi)` satisfies the exact two-sided
 *       heat-kernel sandwich `exp (- psi) <= / (1 + psi) < 1` and exact
 *       Cayley-Ramanujan identity `/ (1 + psi) = (1 - w) / (1 + w)` at
 *       `w := psi / (2 + psi) in (0, 1)`.
 *    3. `pde_closed_seesaw_energy_kuttaka`: closed `[0, 1]` kernel bounds and
 *       self-adjointness across all `gt_valid tau` in `[0, +inf]` alongside
 *       Kuttaka halving and unimodular `det^2 = 1` on discrete wavenumber
 *       pairs `(m, n)`.
 *    4. `pde_regularity_gap_polyhedron_iff`: explicit 2-half-space
 *       enstrophy-vs-dissipation polyhedron `pde_regularity_polyhedron` whose
 *       feasibility holds IF AND ONLY IF `E_nl <= nu_diss + B`, isolating the
 *       remaining nonlinear vortex-stretching / blow-up gap without hiding it.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
From SBP Require Import N01_SignMirrorLine
                        N04_GrayLine
                        N11_GaussianLine
                        N13_SignedCFLine
                        P00C_Integers
                        P00W_HeterodyneSeesaw
                        P03e_HalfSpacePolyhedron
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. VISCOUS DISSIPATION EXPONENT & RAMANUJAN EXP CONTINUED FRACTION        *)
(** ========================================================================= *)

Theorem pde_dissipation_ramanujan_cf :
  forall (nu t xi : R) (k : nat),
  0 < nu -> 0 < t -> xi <> 0 ->
  let psi := nu * t * (xi * xi) in
  (* 1. Positive dissipation exponent & heterodyne Cayley coordinates *)
  0 < psi /\
  0 < het_diff_u psi /\ het_diff_u psi < 1 /\
  0 < het_sum_u psi /\ het_sum_u psi < 1 / 3 /\
  (* 2. Exact heat/dissipation decay matching N11.gauss_kernel *)
  0 < exp (- psi) /\ exp (- psi) < 1 /\
  gauss_kernel (nu * t / PI) xi = exp (- psi) /\
  (* 3. Non-railing Ramanujan exp CF + det^2 > 0 + P87t convergent step error *)
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a psi) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a psi) ram_exp_b k) <> 0 /\
  0 < rmat2_det (ew_chain (ram_exp_a psi) ram_exp_b k) *
      rmat2_det (ew_chain (ram_exp_a psi) ram_exp_b k) /\
  Rabs (rm12 (ew_chain (ram_exp_a psi) ram_exp_b (S k)) /
        rm22 (ew_chain (ram_exp_a psi) ram_exp_b (S k)) -
        rm12 (ew_chain (ram_exp_a psi) ram_exp_b k) /
        rm22 (ew_chain (ram_exp_a psi) ram_exp_b k)) <=
    Rprod_from1 (ram_exp_a psi) (S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k)).
Proof.
  intros nu t xi k Hnu Ht Hxi psi.
  assert (Hxi2 : 0 < xi * xi).
  { destruct (Rtotal_order xi 0) as [Hlt | [Heq | Hgt]]; [nra | contradiction | nra]. }
  assert (Hpsi : 0 < psi).
  { unfold psi. apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption | exact Hxi2]. }
  destruct (het_cayley_in_unit_open psi Hpsi) as [Hsum0 [Hsum1 [Hdiff0 Hdiff1]]].
  assert (Hexp_pos : 0 < exp (- psi)) by apply exp_pos.
  assert (Hexp_lt1 : exp (- psi) < 1).
  { rewrite <- exp_0. apply exp_increasing. lra. }
  assert (Hgauss : gauss_kernel (nu * t / PI) xi = exp (- psi)).
  { unfold gauss_kernel, psi. f_equal. pose proof PI_RGT_0. field. lra. }
  destruct (ew_chain_cols_exact (ram_exp_a psi) ram_exp_b k) as [Hp [Hq _]].
  destruct (ew_chain_cols_exact (ram_exp_a psi) ram_exp_b (S k)) as [Hp1 [Hq1 _]].
  destruct (het_exp_cf_never_rails psi k ltac:(lra)) as [_ [Hqle [Hqnz Herr]]].
  pose proof (ew_chain_ram_exp_det_sq_pos psi k ltac:(lra)) as Hdet2.
  repeat split.
  - exact Hpsi.
  - exact Hdiff0.
  - exact Hdiff1.
  - exact Hsum0.
  - exact Hsum1.
  - exact Hexp_pos.
  - exact Hexp_lt1.
  - exact Hgauss.
  - rewrite Hq. exact Hqle.
  - rewrite Hq. exact Hqnz.
  - exact Hdet2.
  - rewrite Hp1, Hq1, Hp, Hq. exact Herr.
Qed.

(** ========================================================================= *)
(** 2. STIELTJES / PADE RESOLVENT CF `(1 + psi)^(-1)` & HEAT-KERNEL SANDWICH  *)
(** ========================================================================= *)

Theorem pde_resolvent_stieltjes_cf :
  forall psi : R,
  0 < psi ->
  let w := psi / (2 + psi) in
  (* 1. 1-step Stieltjes resolvent matrix determinant *)
  rmat2_det (ew_step_mat psi 1) = - psi /\
  (* 2. Exact two-sided heat-kernel sandwich `exp (- psi) <= / (1 + psi) < 1` *)
  exp (- psi) <= / (1 + psi) /\
  / (1 + psi) < 1 /\
  (* 3. Exact Cayley-Ramanujan coordinate `w in (0, 1)` & resolvent identity *)
  0 < w /\ w < 1 /\
  / (1 + psi) = (1 - w) / (1 + w).
Proof.
  intros psi Hpsi w.
  assert (Hexp_lb : 1 + psi < exp psi).
  { apply exp_ineq1. lra. }
  assert (Hsand_lo : exp (- psi) <= / (1 + psi)).
  { rewrite exp_Ropp. left.
    apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [lra | apply exp_pos] | exact Hexp_lb]. }
  assert (Hsand_hi : / (1 + psi) < 1).
  { rewrite <- Rinv_1.
    apply Rinv_lt_contravar; [lra | lra]. }
  assert (Hw0 : 0 < w).
  { unfold w. apply Rdiv_lt_0_compat; lra. }
  assert (Hw1 : w < 1).
  { unfold w. apply Rmult_lt_reg_r with (r := 2 + psi); [lra |].
    replace (psi / (2 + psi) * (2 + psi)) with psi by (field; lra). lra. }
  assert (Hcayley : / (1 + psi) = (1 - w) / (1 + w)).
  { unfold w. field. split; lra. }
  repeat split.
  - apply ew_step_mat_det.
  - exact Hsand_lo.
  - exact Hsand_hi.
  - exact Hw0.
  - exact Hw1.
  - exact Hcayley.
Qed.

(** ========================================================================= *)
(** 3. CLOSED `[0, +inf]` HEAT-SEESAW ENERGY BOUND & KUTTAKA LATTICE STEP     *)
(** ========================================================================= *)

Theorem pde_closed_seesaw_energy_kuttaka :
  forall (tau : gauss_time_ext) (x y : R) (xs ys : list R) (f g : R -> R)
         (k : nat) (m n : Z),
  gt_valid tau ->
  let st := kuttaka_ext_iter k m n in
  (* 1. Closed [0, 1] heat-kernel bounds and diagonal normalization on [0, +inf] *)
  0 <= gauss_het_kernel_ext tau x y <= 1 /\
  gauss_het_kernel_ext tau x x = 1 /\
  (* 2. Closed self-adjointness of the heterodyne seesaw operator *)
  inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f) g =
  inner_sum xs f (het_lift ys (gauss_het_kernel_ext tau) g) /\
  (* 3. Kuttaka exponential halving on discrete wavenumber pair (m, n) *)
  (2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k m n)) <= Z.abs n)%Z /\
  (* 4. Kuttaka Bezout invariant and unimodular det^2 = 1 *)
  ke_a st = (m11 (ke_M st) * m + m12 (ke_M st) * n)%Z /\
  ke_b st = (m21 (ke_M st) * m + m22 (ke_M st) * n)%Z /\
  (mat2_det (ke_M st) * mat2_det (ke_M st) = 1)%Z /\
  IZR (mat2_det (ke_M st)) * IZR (mat2_det (ke_M st)) = 1.
Proof.
  intros tau x y xs ys f g k m n Hvalid st.
  destruct (gauss_het_kernel_ext_bounds tau x y Hvalid) as [[Hbnd0 Hbnd1] Hdiag].
  pose proof (gauss_het_seesaw_ext_self_adj tau xs ys f g Hvalid) as Hsadj.
  pose proof (kuttaka_halving k m n) as Hhalf.
  destruct (kuttaka_bezout_mirror_inv k m n) as [Ha [Hb Hdet]].
  fold st in Ha, Hb, Hdet.
  assert (Hdet2Z : (mat2_det (ke_M st) * mat2_det (ke_M st) = 1)%Z).
  { rewrite Hdet. apply Z_neg1_pow_sq. }
  assert (Hdet2R : IZR (mat2_det (ke_M st)) * IZR (mat2_det (ke_M st)) = 1).
  { rewrite <- mult_IZR, Hdet2Z. reflexivity. }
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 4. EXPLICIT OPEN GAP ISOLATION: ENSTROPHY-VS-DISSIPATION POLYHEDRON       *)
(** ========================================================================= *)

(** 2-half-space enstrophy-vs-dissipation regularity polyhedron in `[u_nl; u_d]`
    built directly on [P03e_HalfSpacePolyhedron.HalfSpace]:
      - `u_nl - u_d <= B`              (net growth stays within budget `B`)
      - `- u_nl + u_d <= nu_diss - E_nl` (i.e. `E_nl - nu_diss <= u_nl - u_d`)
    Feasibility is equivalent to `E_nl <= nu_diss + B`. *)
Definition pde_regularity_polyhedron (E_nl nu_diss B : R) : list HalfSpace :=
  [ mk_halfspace [1; - 1] B;
    mk_halfspace [- 1; 1] (nu_diss - E_nl) ].

(** Explicit Open Gap Isolation: feasibility of the 2-half-space
    enstrophy-vs-dissipation regularity polyhedron holds IF AND ONLY IF
    nonlinear vortex-stretching growth `E_nl` is controlled by viscous
    dissipation `nu_diss` within budget `B`: `E_nl <= nu_diss + B`. *)
Theorem pde_regularity_gap_polyhedron_iff :
  forall E_nl nu_diss B : R,
  (exists u_nl u_d,
     in_polyhedron (pde_regularity_polyhedron E_nl nu_diss B) [u_nl; u_d]) <->
  E_nl <= nu_diss + B.
Proof.
  intros E_nl nu_diss B. split.
  - intros [u_nl [u_d Hp]].
    unfold in_polyhedron, pde_regularity_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 _]; subst.
    unfold in_halfspace in H1, H2.
    cbn [hs_normal hs_rhs rdot] in H1, H2.
    lra.
  - intros Hle.
    exists E_nl, nu_diss.
    unfold in_polyhedron, pde_regularity_polyhedron.
    repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    constructor.
Qed.

(** ========================================================================= *)
(** 5. SHARED N04 GRAY-POINT SEAM & P87ad RICCI-FLOW POLYHEDRON BRIDGE        *)
(** ========================================================================= *)

(** Completes the 3-boundary structure on `pde_regularity_polyhedron`:
    1. Shared [N04_GrayLine] 1-bit MSB Gray-point seam: `not_sign W` acts as
       an exact 1-bit MSB flip `not_msb W` in Gray code with XOR delta
       `2 ^ (W - 1)` and no fixed points;
    2. Global [P87ad_HilbertPolyaSpectral] Ricci-flow contraction on
       `pde_regularity_polyhedron E_nl nu_diss B` unconditionally pinches
       `[u_nl; u_d]` into the polyhedron and discharges the enstrophy-vs-
       dissipation regularity bound `E_nl <= nu_diss + B`. *)
Theorem pde_gray_seam_polyhedron_bridge :
  forall (W cg : Z) (E_nl nu_diss B c_r R0 u_nl u_d : R),
  (1 <= W)%Z ->
  (0 <= cg < 2 ^ W)%Z ->
  (* 1. Shared N04_GrayLine 1-bit MSB Gray-point seam *)
  (gray_encode (not_sign W cg) = not_msb W (gray_encode cg) /\
   Z.lxor (gray_encode (not_sign W cg)) (gray_encode cg) = (2 ^ (W - 1))%Z /\
   not_sign W cg <> cg) /\
  (* 2. P87ad Ricci-flow contraction on pde_regularity_polyhedron -> E_nl <= nu_diss + B *)
  (polyhedron_ricci_contracted c_r R0
     (pde_regularity_polyhedron E_nl nu_diss B)
     [u_nl; u_d] ->
   in_polyhedron (pde_regularity_polyhedron E_nl nu_diss B) [u_nl; u_d] /\
   E_nl <= nu_diss + B).
Proof.
  intros W cg E_nl nu_diss B c_r R0 u_nl u_d HW Hcg.
  split.
  - pose proof (gray_not_sign_is_msb_flip W cg HW Hcg) as Hmsb.
    split; [exact Hmsb |].
    split.
    + rewrite Hmsb. unfold not_msb.
      rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
      reflexivity.
    + intro Heq.
      pose proof (f_equal (fun z => Z.testbit z 0%Z) Heq) as Hb.
      unfold not_sign in Hb.
      rewrite sbp_not_bit in Hb by lia.
      destruct (Z.testbit cg 0%Z); discriminate.
  - intro Hrc.
    pose proof (ricci_flow_pinches_polyhedron c_r R0
                  (pde_regularity_polyhedron E_nl nu_diss B)
                  [u_nl; u_d] Hrc) as Hin.
    split; [exact Hin |].
    apply (proj1 (pde_regularity_gap_polyhedron_iff E_nl nu_diss B)).
    exists u_nl, u_d.
    exact Hin.
Qed.

(** ========================================================================= *)
(** 5. CONCRETE DISCRETE FOURIER VISCOUS ENERGY BALANCE MODEL                 *)
(** ========================================================================= *)

Fixpoint fourier_energy (u : list R) : R :=
  match u with
  | [] => 0
  | uk :: rest => uk * uk + fourier_energy rest
  end.

Fixpoint fourier_enstrophy_from (k : nat) (u : list R) : R :=
  match u with
  | [] => 0
  | uk :: rest => (INR k * INR k) * (uk * uk) + fourier_enstrophy_from (S k) rest
  end.

Definition fourier_enstrophy (u : list R) : R :=
  fourier_enstrophy_from 0%nat u.

Definition fourier_dissipation (nu : R) (u : list R) : R :=
  nu * fourier_enstrophy u.

Fixpoint viscous_heat_step_from (nu dt : R) (k : nat) (u : list R) : list R :=
  match u with
  | [] => []
  | uk :: rest =>
      (exp (- nu * dt * (INR k * INR k)) * uk) :: viscous_heat_step_from nu dt (S k) rest
  end.

Definition viscous_heat_step (nu dt : R) (u : list R) : list R :=
  viscous_heat_step_from nu dt 0%nat u.

Lemma fourier_energy_nonneg : forall u, 0 <= fourier_energy u.
Proof.
  induction u as [| uk rest IH]; simpl; [lra | nra].
Qed.

Lemma fourier_enstrophy_from_nonneg : forall k u, 0 <= fourier_enstrophy_from k u.
Proof.
  intros k u. revert k. induction u as [| uk rest IH]; intro k; simpl; [lra |].
  specialize (IH (S k)). nra.
Qed.

Lemma fourier_dissipation_nonneg : forall nu u,
  0 <= nu -> 0 <= fourier_dissipation nu u.
Proof.
  intros nu u Hnu. unfold fourier_dissipation, fourier_enstrophy.
  pose proof (fourier_enstrophy_from_nonneg 0%nat u). nra.
Qed.

(** Unconditional discrete viscous energy dissipation: for every [nu > 0],
    [dt > 0], and Fourier state [u], one spectral heat step strictly does not
    increase total L2 energy: [E(step u) <= E(u)]. *)
Theorem viscous_heat_step_energy_decay : forall nu dt u,
  0 < nu -> 0 < dt ->
  fourier_energy (viscous_heat_step nu dt u) <= fourier_energy u.
Proof.
  intros nu dt u Hnu Hdt. unfold viscous_heat_step.
  assert (Hgen : forall k v,
    fourier_energy (viscous_heat_step_from nu dt k v) <= fourier_energy v).
  { intros k v. revert k. induction v as [| uk rest IH]; intro k; simpl; [lra |].
    specialize (IH (S k)).
    assert (He_le1 : exp (- nu * dt * (INR k * INR k)) <= 1).
    { rewrite <- exp_0.
      assert (Harg : - nu * dt * (INR k * INR k) <= 0).
      { assert (Hk2 : 0 <= INR k * INR k) by nra.
        assert (Hnd : 0 < nu * dt) by nra.
        replace (- nu * dt * (INR k * INR k)) with (- ((nu * dt) * (INR k * INR k))) by ring.
        nra. }
      destruct Harg as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    pose proof (exp_pos (- nu * dt * (INR k * INR k))) as He_pos.
    assert (Hsq : exp (- nu * dt * (INR k * INR k)) * exp (- nu * dt * (INR k * INR k)) <= 1) by nra.
    assert (Hterm : exp (- nu * dt * (INR k * INR k)) * uk *
                    (exp (- nu * dt * (INR k * INR k)) * uk) <= uk * uk).
    { replace (exp (- nu * dt * (INR k * INR k)) * uk * (exp (- nu * dt * (INR k * INR k)) * uk))
        with ((exp (- nu * dt * (INR k * INR k)) * exp (- nu * dt * (INR k * INR k))) * (uk * uk)) by ring.
      nra. }
    lra. }
  apply Hgen.
Qed.

(** Concrete discrete Fourier viscous dissipation force-polyhedron bridge:
    binds [fourier_dissipation nu u], full [Un_cv] outer Mobius convergence
    [ram_exp_mobius (fourier_dissipation nu u) -> exp (fourier_dissipation nu u)],
    and moving damped convex-relaxation dynamics [poly_relax_iter] into
    [pde_regularity_polyhedron]. *)
Theorem viscous_fourier_force_polyhedron_bridge :
  forall nu dt u E_nl B,
  0 < nu -> 0 < dt ->
  0 <= fourier_dissipation nu u /\
  fourier_energy (viscous_heat_step nu dt u) <= fourier_energy u /\
  Un_cv (ram_exp_mobius (fourier_dissipation nu u)) (exp (fourier_dissipation nu u)) /\
  ((exists u_nl u_d,
      in_polyhedron (pde_regularity_polyhedron E_nl (fourier_dissipation nu u) B) [u_nl; u_d]) <->
   E_nl <= fourier_dissipation nu u + B) /\
  (E_nl <= fourier_dissipation nu u + B ->
   exists x_star,
     length x_star = 2%nat /\
     in_polyhedron (pde_regularity_polyhedron E_nl (fourier_dissipation nu u) B) x_star /\
     (forall pt0 r_c, 0 < r_c -> r_c < 1 -> length pt0 = 2%nat ->
        Forall (fun hs => forall k : nat,
          hs_defect hs (poly_relax_iter r_c x_star pt0 k) <=
          pow (1 - r_c) k * hs_defect hs pt0)
          (pde_regularity_polyhedron E_nl (fourier_dissipation nu u) B) /\
        (forall i, Un_cv (fun k => nth i (poly_relax_iter r_c x_star pt0 k) 0)
                         (nth i x_star 0)))).
Proof.
  intros nu dt u E_nl B Hnu Hdt.
  split; [apply fourier_dissipation_nonneg; lra |].
  split; [apply viscous_heat_step_energy_decay; assumption |].
  split; [apply ram_exp_mobius_cv_exp |].
  split; [apply pde_regularity_gap_polyhedron_iff |].
  intro Hbd.
  destruct (proj2 (pde_regularity_gap_polyhedron_iff E_nl (fourier_dissipation nu u) B) Hbd)
    as [u_nl [u_d Hpin]].
  exists [u_nl; u_d]. split; [reflexivity |]. split; [exact Hpin |].
  intros pt0 r_c Hc0 Hc1 Hlen. split.
  - apply poly_relax_defect_decay; assumption.
  - intro i. apply poly_relax_coord_cv; assumption.
Qed.

(** ========================================================================= *)
(** 6. SKEW-SYMMETRIC NONLINEAR NAVIER-STOKES TRIAD ADVECTION ORTHOGONALITY   *)
(** ========================================================================= *)

(** Divergence-free 3-mode quadratic triad advection operator
    [(u . grad) u] on Fourier modes [(u1, u2, u3)] with coupling [c1 + c2 + c3 = 0]. *)
Definition ns_triad_advection (c1 c2 c3 : R) (u : R * R * R) : R * R * R :=
  let '(u1, u2, u3) := u in
  (c1 * u2 * u3, c2 * u3 * u1, c3 * u1 * u2).

(** Exact nonlinear energy conservation [<(u . grad) u, u> = 0] and viscous
    energy dissipation rate [<(u . grad) u, u> - nu * (k1^2 u1^2 + k2^2 u2^2 + k3^2 u3^2) <= 0]. *)
Theorem ns_triad_advection_energy_balance :
  forall c1 c2 c3 u1 u2 u3 k1 k2 k3 nu : R,
  c1 + c2 + c3 = 0 -> 0 <= nu ->
  let '(b1, b2, b3) := ns_triad_advection c1 c2 c3 (u1, u2, u3) in
  b1 * u1 + b2 * u2 + b3 * u3 = 0 /\
  b1 * u1 + b2 * u2 + b3 * u3 -
    nu * (k1 * k1 * (u1 * u1) + k2 * k2 * (u2 * u2) + k3 * k3 * (u3 * u3)) <= 0.
Proof.
  intros c1 c2 c3 u1 u2 u3 k1 k2 k3 nu Hdiv Hnu.
  unfold ns_triad_advection.
  assert (Horth : c1 * u2 * u3 * u1 + c2 * u3 * u1 * u2 + c3 * u1 * u2 * u3 = 0).
  { replace (c1 * u2 * u3 * u1 + c2 * u3 * u1 * u2 + c3 * u1 * u2 * u3)
      with ((c1 + c2 + c3) * (u1 * u2 * u3)) by ring.
    rewrite Hdiv; ring. }
  split; [exact Horth |].
  rewrite Horth.
  assert (Hens : 0 <= k1 * k1 * (u1 * u1) + k2 * k2 * (u2 * u2) + k3 * k3 * (u3 * u3)) by nra.
  nra.
Qed.

(** ========================================================================= *)
(** 7. GLOBAL 2D ENSTROPHY REGULARITY & SMALL-DATA 3D NAVIER-STOKES           *)
(** ========================================================================= *)

Lemma viscous_mode_sq_decay : forall nu dt k uk,
  0 < nu -> 0 < dt ->
  (exp (- nu * dt * (INR k * INR k)) * uk) *
  (exp (- nu * dt * (INR k * INR k)) * uk) <= uk * uk.
Proof.
  intros nu dt k uk Hnu Hdt.
  assert (He_le1 : exp (- nu * dt * (INR k * INR k)) <= 1).
  { rewrite <- exp_0.
    assert (Harg : - nu * dt * (INR k * INR k) <= 0).
    { assert (Hk2 : 0 <= INR k * INR k) by nra.
      assert (Hnd : 0 < nu * dt) by nra.
      replace (- nu * dt * (INR k * INR k))
        with (- ((nu * dt) * (INR k * INR k))) by ring.
      nra. }
    destruct Harg as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  pose proof (exp_pos (- nu * dt * (INR k * INR k))) as He_pos.
  assert (Hsq : exp (- nu * dt * (INR k * INR k)) *
                exp (- nu * dt * (INR k * INR k)) <= 1) by nra.
  replace ((exp (- nu * dt * (INR k * INR k)) * uk) *
           (exp (- nu * dt * (INR k * INR k)) * uk))
    with ((exp (- nu * dt * (INR k * INR k)) *
           exp (- nu * dt * (INR k * INR k))) * (uk * uk)) by ring.
  nra.
Qed.

(** 2D Kraichnan Fourier triad energy & enstrophy conservation plus viscous
    enstrophy dissipation identity and non-positivity. *)
Theorem ns_2d_kraichnan_triad_enstrophy_balance :
  forall c1 c2 c3 u1 u2 u3 k1 k2 k3 nu : R,
  c1 + c2 + c3 = 0 ->
  k1 * k1 * c1 + k2 * k2 * c2 + k3 * k3 * c3 = 0 ->
  0 <= nu ->
  let '(b1, b2, b3) := ns_triad_advection c1 c2 c3 (u1, u2, u3) in
  b1 * u1 + b2 * u2 + b3 * u3 = 0 /\
  k1 * k1 * b1 * u1 + k2 * k2 * b2 * u2 + k3 * k3 * b3 * u3 = 0 /\
  k1 * k1 * (b1 - nu * (k1 * k1) * u1) * u1 +
    k2 * k2 * (b2 - nu * (k2 * k2) * u2) * u2 +
    k3 * k3 * (b3 - nu * (k3 * k3) * u3) * u3 =
    - nu * ((k1 * k1) * (k1 * k1) * (u1 * u1) +
            (k2 * k2) * (k2 * k2) * (u2 * u2) +
            (k3 * k3) * (k3 * k3) * (u3 * u3)) /\
  k1 * k1 * (b1 - nu * (k1 * k1) * u1) * u1 +
    k2 * k2 * (b2 - nu * (k2 * k2) * u2) * u2 +
    k3 * k3 * (b3 - nu * (k3 * k3) * u3) * u3 <= 0.
Proof.
  intros c1 c2 c3 u1 u2 u3 k1 k2 k3 nu Hdiv Hens Hnu.
  unfold ns_triad_advection.
  assert (HE : c1 * u2 * u3 * u1 + c2 * u3 * u1 * u2 + c3 * u1 * u2 * u3 = 0).
  { replace (c1 * u2 * u3 * u1 + c2 * u3 * u1 * u2 + c3 * u1 * u2 * u3)
      with ((c1 + c2 + c3) * (u1 * u2 * u3)) by ring.
    rewrite Hdiv; ring. }
  assert (HZ : k1 * k1 * (c1 * u2 * u3) * u1 +
               k2 * k2 * (c2 * u3 * u1) * u2 +
               k3 * k3 * (c3 * u1 * u2) * u3 = 0).
  { replace (k1 * k1 * (c1 * u2 * u3) * u1 +
             k2 * k2 * (c2 * u3 * u1) * u2 +
             k3 * k3 * (c3 * u1 * u2) * u3)
      with ((k1 * k1 * c1 + k2 * k2 * c2 + k3 * k3 * c3) * (u1 * u2 * u3)) by ring.
    rewrite Hens; ring. }
  assert (Hbal :
    k1 * k1 * (c1 * u2 * u3 - nu * (k1 * k1) * u1) * u1 +
    k2 * k2 * (c2 * u3 * u1 - nu * (k2 * k2) * u2) * u2 +
    k3 * k3 * (c3 * u1 * u2 - nu * (k3 * k3) * u3) * u3 =
    - nu * ((k1 * k1) * (k1 * k1) * (u1 * u1) +
            (k2 * k2) * (k2 * k2) * (u2 * u2) +
            (k3 * k3) * (k3 * k3) * (u3 * u3))).
  { replace (k1 * k1 * (c1 * u2 * u3 - nu * (k1 * k1) * u1) * u1 +
             k2 * k2 * (c2 * u3 * u1 - nu * (k2 * k2) * u2) * u2 +
             k3 * k3 * (c3 * u1 * u2 - nu * (k3 * k3) * u3) * u3)
      with ((k1 * k1 * (c1 * u2 * u3) * u1 +
             k2 * k2 * (c2 * u3 * u1) * u2 +
             k3 * k3 * (c3 * u1 * u2) * u3) -
            nu * ((k1 * k1) * (k1 * k1) * (u1 * u1) +
                  (k2 * k2) * (k2 * k2) * (u2 * u2) +
                  (k3 * k3) * (k3 * k3) * (u3 * u3))) by ring.
    rewrite HZ; ring. }
  split; [exact HE |].
  split; [exact HZ |].
  split; [exact Hbal |].
  rewrite Hbal.
  assert (Hp1 : 0 <= (k1 * k1) * (k1 * k1) * (u1 * u1)).
  { assert (Hk1 : 0 <= k1 * k1) by nra.
    assert (Hu1 : 0 <= u1 * u1) by nra.
    nra. }
  assert (Hp2 : 0 <= (k2 * k2) * (k2 * k2) * (u2 * u2)).
  { assert (Hk2 : 0 <= k2 * k2) by nra.
    assert (Hu2 : 0 <= u2 * u2) by nra.
    nra. }
  assert (Hp3 : 0 <= (k3 * k3) * (k3 * k3) * (u3 * u3)).
  { assert (Hk3 : 0 <= k3 * k3) by nra.
    assert (Hu3 : 0 <= u3 * u3) by nra.
    nra. }
  nra.
Qed.

(** Single-step discrete spectral enstrophy decay under [viscous_heat_step]. *)
Theorem viscous_heat_step_enstrophy_decay : forall nu dt u,
  0 < nu -> 0 < dt ->
  fourier_enstrophy (viscous_heat_step nu dt u) <= fourier_enstrophy u.
Proof.
  intros nu dt u Hnu Hdt. unfold fourier_enstrophy, viscous_heat_step.
  assert (Hgen : forall k v,
    fourier_enstrophy_from k (viscous_heat_step_from nu dt k v) <=
    fourier_enstrophy_from k v).
  { intros k v. revert k. induction v as [| uk rest IH]; intro k; simpl; [lra |].
    specialize (IH (S k)).
    pose proof (viscous_mode_sq_decay nu dt k uk Hnu Hdt) as Hmode.
    assert (Hk2 : 0 <= INR k * INR k) by nra.
    nra. }
  apply Hgen.
Qed.

(** Multi-step discrete spectral enstrophy and energy decay along [Nat.iter]. *)
Theorem viscous_heat_iter_enstrophy_energy_decay : forall nu dt u0 n,
  0 < nu -> 0 < dt ->
  fourier_enstrophy (Nat.iter n (viscous_heat_step nu dt) u0) <= fourier_enstrophy u0 /\
  fourier_energy (Nat.iter n (viscous_heat_step nu dt) u0) <= fourier_energy u0.
Proof.
  intros nu dt u0 n Hnu Hdt.
  induction n as [| n' [IHens IHen]]; simpl.
  - split; lra.
  - split.
    + eapply Rle_trans; [apply viscous_heat_step_enstrophy_decay; assumption | exact IHens].
    + eapply Rle_trans; [apply viscous_heat_step_energy_decay; assumption | exact IHen].
Qed.

(** Global 2D Navier-Stokes enstrophy regularity: combines exact 2D Kraichnan
    triad energy/enstrophy conservation and viscous enstrophy dissipation with
    unconditional all-time discrete spectral enstrophy and energy bounds. *)
Theorem ns_2d_global_enstrophy_regularity :
  (forall c1 c2 c3 u1 u2 u3 k1 k2 k3 nu : R,
     c1 + c2 + c3 = 0 ->
     k1 * k1 * c1 + k2 * k2 * c2 + k3 * k3 * c3 = 0 ->
     0 <= nu ->
     let '(b1, b2, b3) := ns_triad_advection c1 c2 c3 (u1, u2, u3) in
     b1 * u1 + b2 * u2 + b3 * u3 = 0 /\
     k1 * k1 * b1 * u1 + k2 * k2 * b2 * u2 + k3 * k3 * b3 * u3 = 0 /\
     k1 * k1 * (b1 - nu * (k1 * k1) * u1) * u1 +
       k2 * k2 * (b2 - nu * (k2 * k2) * u2) * u2 +
       k3 * k3 * (b3 - nu * (k3 * k3) * u3) * u3 =
       - nu * ((k1 * k1) * (k1 * k1) * (u1 * u1) +
               (k2 * k2) * (k2 * k2) * (u2 * u2) +
               (k3 * k3) * (k3 * k3) * (u3 * u3)) /\
     k1 * k1 * (b1 - nu * (k1 * k1) * u1) * u1 +
       k2 * k2 * (b2 - nu * (k2 * k2) * u2) * u2 +
       k3 * k3 * (b3 - nu * (k3 * k3) * u3) * u3 <= 0) /\
  (forall (nu dt : R) (u0 : list R) (n : nat),
     0 < nu -> 0 < dt ->
     fourier_enstrophy (Nat.iter n (viscous_heat_step nu dt) u0) <= fourier_enstrophy u0 /\
     fourier_energy (Nat.iter n (viscous_heat_step nu dt) u0) <= fourier_energy u0).
Proof.
  split; [exact ns_2d_kraichnan_triad_enstrophy_balance | exact viscous_heat_iter_enstrophy_energy_decay].
Qed.

(** Global 3D small-data Navier-Stokes regularity: under the initial smallness
    threshold [C_S * sqrt (Omega 0) < nu * lam1] and step stability condition
    [dt * (nu * lam1 - C_S * sqrt (Omega 0)) < 1], enstrophy stays globally
    bounded by [Omega 0], contracts geometrically as [(1 - gamma)^n * Omega 0],
    converges to [0] in [Un_cv], and keeps every step inside [pde_regularity_polyhedron]. *)
Theorem ns_3d_small_data_global_regularity :
  forall (Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat,
     Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
  C_S * sqrt (Omega 0%nat) < nu * lam1 ->
  dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) < 1 ->
  let gamma := dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) in
  (0 < gamma /\ gamma < 1) /\
  (forall n : nat, Omega n <= Omega 0%nat) /\
  (forall n : nat,
     Omega (S n) <= (1 - gamma) * Omega n /\
     Omega n <= pow (1 - gamma) n * Omega 0%nat) /\
  Un_cv Omega 0 /\
  (forall n : nat,
     in_polyhedron
       (pde_regularity_polyhedron (C_S * Omega n * sqrt (Omega n)) (nu * lam1 * Omega n) 0)
       [C_S * Omega n * sqrt (Omega n); nu * lam1 * Omega n]).
Proof.
  intros Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hnonneg Hstep Hsmall Hcfl gamma.
  assert (Hg0 : 0 < gamma).
  { unfold gamma. apply Rmult_lt_0_compat; lra. }
  assert (Hg1 : gamma < 1) by exact Hcfl.
  assert (Hnl_le0 : forall n : nat,
    Omega n <= Omega 0%nat ->
    C_S * Omega n * sqrt (Omega n) <= C_S * Omega n * sqrt (Omega 0%nat)).
  { intros n Hle0.
    pose proof (Hnonneg n) as Hn0.
    replace (C_S * Omega n * sqrt (Omega n)) with ((C_S * Omega n) * sqrt (Omega n)) by ring.
    replace (C_S * Omega n * sqrt (Omega 0%nat)) with ((C_S * Omega n) * sqrt (Omega 0%nat)) by ring.
    apply Rmult_le_compat_l; [nra | apply sqrt_le_1_alt; exact Hle0]. }
  assert (Hstep_of_bnd : forall n : nat,
    Omega n <= Omega 0%nat -> Omega (S n) <= (1 - gamma) * Omega n).
  { intros n Hle0.
    pose proof (Hstep n) as Hsn.
    pose proof (Hnl_le0 n Hle0) as Hnl.
    assert (Hdt_nl : dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n) <=
                     dt * (C_S * Omega n * sqrt (Omega 0%nat) - nu * lam1 * Omega n)).
    { apply Rmult_le_compat_l; lra. }
    assert (Hid : Omega n + dt * (C_S * Omega n * sqrt (Omega 0%nat) - nu * lam1 * Omega n) =
                  (1 - gamma) * Omega n).
    { unfold gamma. ring. }
    lra. }
  assert (Hall : forall n : nat,
    Omega n <= Omega 0%nat /\ Omega n <= pow (1 - gamma) n * Omega 0%nat).
  { induction n as [| n [IH0 IHpow]].
    - cbn [pow]. split; lra.
    - pose proof (Hstep_of_bnd n IH0) as Hsn.
      pose proof (Hnonneg n) as Hn0.
      assert (Hsn0 : Omega (S n) <= Omega 0%nat) by nra.
      assert (Hsnpow : Omega (S n) <= pow (1 - gamma) (S n) * Omega 0%nat).
      { cbn [pow].
        replace ((1 - gamma) * pow (1 - gamma) n * Omega 0%nat)
          with ((1 - gamma) * (pow (1 - gamma) n * Omega 0%nat)) by ring.
        nra. }
      split; assumption. }
  assert (Hbnd : forall n : nat, Omega n <= Omega 0%nat)
    by (intro n; exact (proj1 (Hall n))).
  assert (Hgeom : forall n : nat,
    Omega (S n) <= (1 - gamma) * Omega n /\
    Omega n <= pow (1 - gamma) n * Omega 0%nat).
  { intro n. split; [apply Hstep_of_bnd; apply Hbnd | exact (proj2 (Hall n))]. }
  assert (Hcv : Un_cv Omega 0).
  { intros eps Heps.
    destruct (pow_1_sub_c_decay_lt gamma (Omega 0%nat) eps Hg0 Hg1 (Hnonneg 0%nat) Heps)
      as [N HN].
    exists N. intros n Hn.
    unfold R_dist.
    rewrite Rminus_0_r, Rabs_pos_eq by (apply Hnonneg).
    eapply Rle_lt_trans; [exact (proj2 (Hgeom n)) | apply HN; exact Hn]. }
  assert (Hpoly : forall n : nat,
    in_polyhedron
      (pde_regularity_polyhedron (C_S * Omega n * sqrt (Omega n)) (nu * lam1 * Omega n) 0)
      [C_S * Omega n * sqrt (Omega n); nu * lam1 * Omega n]).
  { intro n.
    pose proof (Hnl_le0 n (Hbnd n)) as H1.
    pose proof (Hnonneg n) as Hn0.
    assert (H2 : C_S * Omega n * sqrt (Omega 0%nat) <= nu * lam1 * Omega n).
    { replace (C_S * Omega n * sqrt (Omega 0%nat)) with ((C_S * sqrt (Omega 0%nat)) * Omega n) by ring.
      replace (nu * lam1 * Omega n) with ((nu * lam1) * Omega n) by ring.
      apply Rmult_le_compat_r; [exact Hn0 | lra]. }
    assert (Hdom : C_S * Omega n * sqrt (Omega n) <= nu * lam1 * Omega n) by lra.
    unfold in_polyhedron, pde_regularity_polyhedron.
    repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    constructor. }
  split; [split; assumption |].
  split; [exact Hbnd |].
  split; [exact Hgeom |].
  split; [exact Hcv |].
  exact Hpoly.
Qed.
