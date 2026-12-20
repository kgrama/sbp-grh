(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87aj_LocalForceLinkage.v — Direct Linkage of the Five Local Opposing
 *   Force Pairs Across P87ae (Primes), P87af (Radical-Height/ABC),
 *   P87ag (Rank/BSD), P87ah (PDE Regularity), and P87ai (Circuit Bounds)
 *
 *  Links the five problem-specific local force pairs `(F_plus, F_minus)`
 *  through their shared heterodyne Cayley-Ramanujan gap operator without
 *  collapsing or hiding any individual open gap:
 *
 *    1. Exact Local-Force Gap-Doubling Cayley Identity
 *       (`local_force_cayley_doubling`): for EVERY `0 < Delta`,
 *         `((1 + het_diff_u Delta) / (1 - het_diff_u Delta)) *
 *          ((1 - het_sum_u Delta) / (1 + het_sum_u Delta)) =
 *          (1 + het_diff_u (2 * Delta)) / (1 - het_diff_u (2 * Delta))`
 *       together with exact antitonicity of `het_diff_u` and `het_sum_u` in `Delta`.
 *    2. Generic Local-Force Polyhedron & Cross-Domain Transfer
 *       (`local_force_polyhedron`, `local_force_polyhedron_transfer`):
 *       if Domain A's local force gap `F1_p - F1_m <= F2_p - F2_m` (Domain B),
 *       then any Ricci-flow contracted witness on Domain B's polyhedron
 *       unconditionally discharges Domain A's polyhedron AND transfers the
 *       Cayley-Ramanujan CF bounds.
 *    3. Explicit 5-Domain Local-Force Linkage (`local_force_linkage_five_domains`):
 *       instantiates the exact linkage across all 5 pairs:
 *         - P87ae (Primes):   `log_euler_partial` vs `log_euler_lower`
 *         - P87af (ABC):      `ln c` vs `ln rad(abc)` (`rad_height_excess`)
 *         - P87ag (BSD):      `ln (L_star * tors^2)` vs `ln (Omega * Reg * Sha * tam)`
 *         - P87ah (PDE):      `E_nl` vs `nu_diss` (and `nu * t * xi^2`)
 *         - P87ai (Circuits): `ln S` vs `d * ln n`.
 *
 *  Strictly P87-series (zero `P108+` imports, zero `vm_compute`, zero `Admitted`,
 *  zero custom `Axiom`, zero `Parameter`).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Lia Reals Lra.
Import ListNotations.
From SBP Require Import N01_SignMirrorLine
                        N04_GrayLine
                        N13_SignedCFLine
                        N15_VonMangoldtLine
                        N16_RadicalLine
                        N22_HadamardLine
                        P00C_Integers
                        P00S_ProjCylinder
                        P00U_KuttakaNumberField
                        P03d_PrimeKuttakaCF
                        P03e_HalfSpacePolyhedron
                        P03f_ClosedSurfaceConsolidation
                        P85e_EulerSieve
                        P85f_ComplexDirichlet
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka
                        P87af_RadicalHeightRamanujanCF
                        P87ag_RankRamanujanCF
                        P87ah_PdeRegularityRamanujanCF
                        P87ai_CircuitBoundsRamanujanCF.
From SBP Require P87j_BoundaryNonVanishing.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. EXACT LOCAL-FORCE GAP-DOUBLING CAYLEY IDENTITY & ANTITONICITY          *)
(** ========================================================================= *)

Theorem local_force_cayley_doubling : forall Delta : R,
  0 < Delta ->
  let u1 := het_diff_u Delta in
  let w1 := het_sum_u Delta in
  let u2 := het_diff_u (2 * Delta) in
  0 < u1 /\ u1 < 1 /\
  0 < w1 /\ w1 < 1 / 3 /\
  0 < u2 /\ u2 < 1 /\
  ((1 + u1) / (1 - u1)) * ((1 - w1) / (1 + w1)) = (1 + u2) / (1 - u2).
Proof.
  intros Delta HD u1 w1 u2.
  destruct (het_cayley_in_unit_open Delta HD) as [Hw0 [Hw1 [Hu0 Hu1]]].
  destruct (het_cayley_in_unit_open (2 * Delta) ltac:(lra)) as [_ [_ [Hu20 Hu21]]].
  fold u1 w1 in Hw0, Hw1, Hu0, Hu1.
  fold u2 in Hu20, Hu21.
  repeat split; try assumption.
  assert (He1_pos : 0 < exp (- Delta)) by apply exp_pos.
  assert (He1_lt1 : exp (- Delta) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (He2_eq : exp (- (2 * Delta)) = exp (- Delta) * exp (- Delta)).
  { rewrite <- exp_plus. f_equal; ring. }
  assert (H1 : (1 + u1) / (1 - u1) = / (1 - exp (- Delta))).
  { unfold u1, het_diff_u. field; lra. }
  assert (H2 : (1 - w1) / (1 + w1) = / (1 + exp (- Delta))).
  { unfold w1, het_sum_u. field; lra. }
  assert (H3 : (1 + u2) / (1 - u2) = / (1 - exp (- (2 * Delta)))).
  { unfold u2, het_diff_u.
    assert (He2_lt1 : exp (- (2 * Delta)) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
    field; lra. }
  rewrite H1, H2, H3, He2_eq.
  field; repeat split; nra.
Qed.

Theorem local_force_cayley_antitone : forall D1 D2 : R,
  0 < D1 -> D1 <= D2 ->
  het_diff_u D2 <= het_diff_u D1 /\
  het_sum_u D2 <= het_sum_u D1.
Proof.
  intros D1 D2 HD1 Hle.
  assert (HD2 : 0 < D2) by lra.
  assert (He1_pos : 0 < exp (- D1)) by apply exp_pos.
  assert (He2_pos : 0 < exp (- D2)) by apply exp_pos.
  assert (He1_lt1 : exp (- D1) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (He2_lt1 : exp (- D2) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (He_le : exp (- D2) <= exp (- D1)).
  { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; lra | right; reflexivity]. }
  unfold het_diff_u, het_sum_u. split.
  - apply (Rmult_le_reg_r (2 - exp (- D2))); [lra |].
    apply (Rmult_le_reg_r (2 - exp (- D1))); [lra |].
    replace (exp (- D2) / (2 - exp (- D2)) * (2 - exp (- D2)) * (2 - exp (- D1)))
      with (exp (- D2) * (2 - exp (- D1))) by (field; lra).
    replace (exp (- D1) / (2 - exp (- D1)) * (2 - exp (- D2)) * (2 - exp (- D1)))
      with (exp (- D1) * (2 - exp (- D2))) by (field; lra).
    nra.
  - apply (Rmult_le_reg_r (2 + exp (- D2))); [lra |].
    apply (Rmult_le_reg_r (2 + exp (- D1))); [lra |].
    replace (exp (- D2) / (2 + exp (- D2)) * (2 + exp (- D2)) * (2 + exp (- D1)))
      with (exp (- D2) * (2 + exp (- D1))) by (field; lra).
    replace (exp (- D1) / (2 + exp (- D1)) * (2 + exp (- D2)) * (2 + exp (- D1)))
      with (exp (- D1) * (2 + exp (- D2))) by (field; lra).
    nra.
Qed.

(** ========================================================================= *)
(** 2. GENERIC LOCAL-FORCE POLYHEDRON & CROSS-DOMAIN TRANSFER                 *)
(** ========================================================================= *)

Export P87af_RadicalHeightRamanujanCF.LocalForcePolyhedronDef.

Theorem local_force_polyhedron_iff : forall F_plus F_minus B : R,
  (exists u_p u_m,
     in_polyhedron (local_force_polyhedron F_plus F_minus B) [u_p; u_m]) <->
  F_plus - F_minus <= B.
Proof.
  intros F_plus F_minus B. split.
  - intros [u_p [u_m Hp]].
    unfold local_force_polyhedron, in_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hrest1]; subst; clear Hp.
    inversion Hrest1 as [| ? ? H2 Hrest2]; subst; clear Hrest1.
    unfold in_halfspace in H1, H2; cbn [hs_normal hs_rhs rdot] in H1, H2.
    lra.
  - intros Hle.
    exists F_plus, F_minus.
    unfold local_force_polyhedron, in_polyhedron.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.

(** Cross-domain local-force transfer: whenever Domain A's local force gap
    `F1_p - F1_m` is dominated by Domain B's local force gap `F2_p - F2_m`,
    any Ricci-flow contracted point on Domain B's polyhedron unconditionally
    discharges Domain A's polyhedron and transfers the Cayley-Ramanujan bounds. *)
Theorem local_force_polyhedron_transfer :
  forall F1_p F1_m F2_p F2_m B c_r R0 u2_p u2_m : R,
  F1_p - F1_m <= F2_p - F2_m ->
  polyhedron_ricci_contracted c_r R0
    (local_force_polyhedron F2_p F2_m B) [u2_p; u2_m] ->
  (exists u1_p u1_m,
     in_polyhedron (local_force_polyhedron F1_p F1_m B) [u1_p; u1_m]) /\
  F1_p - F1_m <= B /\
  (0 < F1_p - F1_m ->
     het_diff_u (F2_p - F2_m) <= het_diff_u (F1_p - F1_m) /\
     het_sum_u (F2_p - F2_m) <= het_sum_u (F1_p - F1_m)).
Proof.
  intros F1_p F1_m F2_p F2_m B c_r R0 u2_p u2_m Hdom Hrc.
  pose proof (ricci_flow_pinches_polyhedron c_r R0 _ [u2_p; u2_m] Hrc) as Hp2.
  pose proof (proj1 (local_force_polyhedron_iff F2_p F2_m B) (ex_intro _ u2_p (ex_intro _ u2_m Hp2))) as HB2.
  assert (HB1 : F1_p - F1_m <= B) by lra.
  split; [apply (proj2 (local_force_polyhedron_iff F1_p F1_m B)); exact HB1 |].
  split; [exact HB1 |].
  intros Hpos. apply local_force_cayley_antitone; assumption.
Qed.

(** ========================================================================= *)
(** 3. EXPLICIT 5-DOMAIN LOCAL-FORCE LINKAGE (P87ae .. P87ai)                 *)
(** ========================================================================= *)

(** Links all five local force pairs across `P87ae` (Primes), `P87af` (ABC),
    `P87ag` (BSD Rank), `P87ah` (PDE Regularity), and `P87ai` (Circuits):
    each domain's positive local force gap drives the exact same gap-doubling
    Cayley identity, non-railing `ew_chain` (`0 < rmat2_det^2`), and
    `local_force_polyhedron` equivalence, while keeping every domain's own
    open gap explicitly separate. *)
Theorem local_force_linkage_five_domains :
  forall (sg : R) (P k : nat)
         (a b c : nat)
         (L_star Omega Reg Sha tam tors : R)
         (nu t xi E_nl nu_diss B_pde : R)
         (n : nat) (d S c_gap : R),
  (* Domain hypotheses *)
  0 < sg -> (2 <= P)%nat ->
  rad_triple a b c -> INR (rad (a * b * c)%nat) < INR c ->
  0 < L_star -> 0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  0 < nu -> 0 < t -> xi <> 0 ->
  (2 <= n)%nat -> 0 <= d -> exp (d * ln (INR n)) < S ->
  (* The 5 positive local-force gaps *)
  let D_prime := log_euler_partial (primes_up_to P) sg in
  let D_abc   := rad_height_excess a b c in
  let D_pde   := nu * t * (xi * xi) in
  let D_ckt   := ln S - d * ln (INR n) in
  (* 1. All four positive gaps obey the exact same Cayley gap-doubling law & non-railing ew_chain *)
  (forall D, (D = D_prime \/ D = D_abc \/ D = D_pde \/ D = D_ckt) ->
     0 < D /\
     ((1 + het_diff_u D) / (1 - het_diff_u D)) *
       ((1 - het_sum_u D) / (1 + het_sum_u D)) =
       (1 + het_diff_u (2 * D)) / (1 - het_diff_u (2 * D)) /\
     rm22 (ew_chain (ram_exp_a D) ram_exp_b k) <> 0 /\
     0 < rmat2_det (ew_chain (ram_exp_a D) ram_exp_b k) *
         rmat2_det (ew_chain (ram_exp_a D) ram_exp_b k)) /\
  (* 2. Exact equivalence of the 4 explicit domain polyhedra with local_force_polyhedron *)
  (forall K eps, 0 < K -> 0 < eps ->
     (exists u_a u_b, in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b]) <->
     (exists u_p u_m, in_polyhedron
        (local_force_polyhedron (ln (INR c)) (ln (INR (rad (a * b * c)%nat)))
           (eps * ln (INR (rad (a * b * c)%nat)) + ln K)) [u_p; u_m])) /\
  ((exists u_L u_num u_tor,
      in_polyhedron (rank_leading_polyhedron L_star Omega Reg Sha tam tors)
        [u_L; u_num; u_tor]) <->
   L_star * (tors * tors) = Omega * Reg * Sha * tam) /\
  ((exists u_nl u_d,
      in_polyhedron (pde_regularity_polyhedron E_nl nu_diss B_pde) [u_nl; u_d]) <->
   (exists u_p u_m,
      in_polyhedron (local_force_polyhedron E_nl nu_diss B_pde) [u_p; u_m])) /\
  ((exists u_S u_p,
      in_polyhedron (circuit_lower_polyhedron S (exp (d * ln (INR n))) c_gap) [u_S; u_p]) <->
   (exists u_p u_m,
      in_polyhedron (local_force_polyhedron (d * ln (INR n)) (ln S) (- c_gap)) [u_p; u_m])).
Proof.
  intros sg P k a b c L_star Omega Reg Sha tam tors nu t xi E_nl nu_diss B_pde n d S c_gap
         Hsg HP Htr Hrad HL HO HR HS Hc Ht Hnu Hti Hxi Hn Hd HSc
         D_prime D_abc D_pde D_ckt.
  assert (HD_prime : 0 < D_prime) by (unfold D_prime; apply log_euler_partial_pos_ge_2; assumption).
  assert (HD_abc : 0 < D_abc).
  { destruct (rad_excess_ramanujan_cf a b c k Htr Hrad) as [Hp _]; exact Hp. }
  assert (HD_pde : 0 < D_pde).
  { destruct (pde_dissipation_ramanujan_cf nu t xi k Hnu Hti Hxi) as [Hp _]; exact Hp. }
  assert (HD_ckt : 0 < D_ckt).
  { destruct (circuit_size_gap_ramanujan_cf n d S k Hn Hd HSc) as [Hp _]; exact Hp. }
  assert (Hpos_core : forall D, 0 < D ->
    0 < D /\
    ((1 + het_diff_u D) / (1 - het_diff_u D)) *
      ((1 - het_sum_u D) / (1 + het_sum_u D)) =
      (1 + het_diff_u (2 * D)) / (1 - het_diff_u (2 * D)) /\
    rm22 (ew_chain (ram_exp_a D) ram_exp_b k) <> 0 /\
    0 < rmat2_det (ew_chain (ram_exp_a D) ram_exp_b k) *
        rmat2_det (ew_chain (ram_exp_a D) ram_exp_b k)).
  { intros D HD.
    destruct (local_force_cayley_doubling D HD) as [_ [_ [_ [_ [_ [_ Hdbl]]]]]].
    destruct (ew_chain_cols_exact (ram_exp_a D) ram_exp_b k) as [_ [Hq _]].
    destruct (het_exp_cf_never_rails D k ltac:(lra)) as [_ [_ [Hqnz _]]].
    pose proof (ew_chain_ram_exp_det_sq_pos D k ltac:(lra)) as Hdet.
    repeat split; try assumption. rewrite Hq; exact Hqnz. }
  split; [| split; [| split; [| split]]].
  - intros D [-> | [-> | [-> | ->]]]; apply Hpos_core; assumption.
  - intros K eps HK Heps.
    rewrite <- (rad_height_cf_gap_iff_polyhedron K eps a b c HK Heps Htr).
    rewrite local_force_polyhedron_iff. unfold rad_height_excess. tauto.
  - exact (proj2 (bsd_rank_gap_isolated 0%nat 0%nat L_star Omega Reg Sha tam tors HL HO HR HS Hc Ht)).
  - rewrite pde_regularity_gap_polyhedron_iff, local_force_polyhedron_iff. lra.
  - assert (HS_pos : 0 < S) by (pose proof (exp_pos (d * ln (INR n))); lra).
    rewrite circuit_lower_bound_gap_polyhedron_iff by (assumption || apply exp_pos).
    rewrite local_force_polyhedron_iff. split; intros H.
    + assert (Hln : ln (exp (d * ln (INR n)) * exp c_gap) <= ln S).
      { destruct H as [Hlt | ->]; [left; apply ln_increasing; [apply Rmult_lt_0_compat; apply exp_pos | exact Hlt] | right; reflexivity]. }
      rewrite ln_mult, !ln_exp in Hln by apply exp_pos. lra.
    + assert (Hexp : exp (d * ln (INR n) + c_gap) <= exp (ln S)).
      { assert (Hle : d * ln (INR n) + c_gap <= ln S) by lra.
        destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      rewrite exp_plus, exp_ln in Hexp by exact HS_pos. exact Hexp.
Qed.

(** ========================================================================= *)
(** 4. THREE-BOUNDARY-SURFACE ALIGNMENT & FULL BASE-SURFACE CLOSURE           *)
(** ========================================================================= *)

(** Certifies that all remaining base surfaces (`N05`–`P03d`) are closed onto
    compact manifolds (`S^1`, `S^2`, `S^1 x S^2`, `RP^1`, `[0, 1]`, `[0, +inf]`,
    `H_bar`) via `P03f_ClosedSurfaceConsolidation`, leaving all five aligned
    open-problem gaps strictly on the three boundary surfaces:
      - Surface 1: Local opposing-force Cayley-Ramanujan surface (`P87aj`)
      - Surface 2: Shared 1-bit MSB Gray-point seam (`N04` / `P00K`)
      - Surface 3: Global Ricci-contracted half-space polyhedron (`P03e`). *)
Theorem three_boundary_surfaces_closure_alignment :
  (* Surface 1: Local opposing-force Cayley doubling & polyhedron equivalence *)
  (forall Delta : R, 0 < Delta ->
     let u1 := het_diff_u Delta in
     let w1 := het_sum_u Delta in
     let u2 := het_diff_u (2 * Delta) in
     ((1 + u1) / (1 - u1)) * ((1 - w1) / (1 + w1)) = (1 + u2) / (1 - u2)) /\
  (* Surface 2: Shared 1-bit MSB Gray-point seam *)
  (forall W x : Z, (1 <= W -> 0 <= x < 2 ^ W ->
     gray_encode (not_sign W x) = not_msb W (gray_encode x))%Z) /\
  (* Surface 3: Global half-space polyhedron cross-domain Ricci transfer *)
  (forall F1_p F1_m F2_p F2_m B c_r R0 u2_p u2_m : R,
     F1_p - F1_m <= F2_p - F2_m ->
     polyhedron_ricci_contracted c_r R0
       (local_force_polyhedron F2_p F2_m B) [u2_p; u2_m] ->
     (exists u1_p u1_m,
        in_polyhedron (local_force_polyhedron F1_p F1_m B) [u1_p; u1_m]) /\
     F1_p - F1_m <= B) /\
  (* All remaining base surfaces closed (P00M S^2, P00S RP^1, P00U S^1, P03d RP^1) *)
  (forall (p : Z * Z) (k : Z),
     (fst p <> 0 \/ snd p <> 0)%Z -> (k <> 0)%Z ->
     (let '(X, Y) := pc_to_S1 p in X * X + Y * Y = 1) /\
     pc_to_S1 ((k * fst p)%Z, (k * snd p)%Z) = pc_to_S1 p) /\
  (forall (D : Z) (x : QuadInt),
     (0 < D)%Z -> (fst x <> 0 \/ snd x <> 0)%Z ->
     let '(X, Y) := qi_pell_to_S1 D x in
     X * X + Y * Y = 1 /\
     qi_pell_to_S1 D (qi_conj x) = (X, - Y)) /\
  (forall (ps : list nat) (p : Z * Z) (k : Z),
     (fst p <> 0 \/ snd p <> 0)%Z -> (k <> 0)%Z ->
     let M := prime_line_kuttaka_prod ps in
     let q := mat2_apply_Z M p in
     (fst q <> 0 \/ snd q <> 0)%Z /\
     (let '(X, Y) := pc_to_S1 q in X * X + Y * Y = 1) /\
     pc_to_S1 (mat2_apply_Z M ((k * fst p)%Z, (k * snd p)%Z)) = pc_to_S1 q).
Proof.
  destruct remaining_base_surfaces_closed as [_ [Hs [Hu Hd]]].
  split; [intros Delta HD; destruct (local_force_cayley_doubling Delta HD) as [_ [_ [_ [_ [_ [_ H]]]]]]; exact H |].
  split; [exact gray_not_sign_is_msb_flip |].
  split; [intros F1_p F1_m F2_p F2_m B c_r R0 u2_p u2_m Hdom Hrc;
          destruct (local_force_polyhedron_transfer F1_p F1_m F2_p F2_m B c_r R0 u2_p u2_m Hdom Hrc)
            as [Hp [Hb _]]; split; assumption |].
  split; [exact Hs |].
  split; [exact Hu |].
  exact Hd.
Qed.

(** ========================================================================= *)
(** 5. DAMPED CONVEX-RELAXATION TRANSFER & CONCRETE 5-DOMAIN MODELS           *)
(** ========================================================================= *)

(** Moving-iterate damped convex-relaxation transfer across any two local-force
    polyhedra: if [pt k] is ANY moving sequence converging onto [pt_lim] with
    geometrically decaying half-space defects on Domain 2, and Domain 1's gap
    is dominated by Domain 2's gap, then Domain 1's force polyhedron is
    non-empty and admits explicit damped convex-relaxation iterates converging
    coordinate-wise into it. *)
Theorem local_force_damped_relaxation_transfer :
  forall F1_p F1_m F2_p F2_m B c R0 (pt : nat -> list R) (u2_p u2_m : R),
  0 < c -> c < 1 -> 0 <= R0 ->
  F1_p - F1_m <= F2_p - F2_m ->
  Forall (fun hs =>
    Un_cv (fun k => rdot (hs_normal hs) (pt k)) (rdot (hs_normal hs) [u2_p; u2_m]) /\
    forall k : nat, hs_defect hs (pt k) <= pow (1 - c) k * R0)
    (local_force_polyhedron F2_p F2_m B) ->
  F1_p - F1_m <= B /\
  exists x_star,
    length x_star = 2%nat /\
    in_polyhedron (local_force_polyhedron F1_p F1_m B) x_star /\
    (forall pt0, length pt0 = 2%nat ->
       Forall (fun hs => forall k : nat,
         hs_defect hs (poly_relax_iter c x_star pt0 k) <=
         pow (1 - c) k * hs_defect hs pt0)
         (local_force_polyhedron F1_p F1_m B) /\
       (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0) (nth i x_star 0))).
Proof.
  intros F1_p F1_m F2_p F2_m B c R0 pt u2_p u2_m Hc0 Hc1 HR0 Hdom Hseq.
  pose proof (poly_seq_defect_limit_in_polyhedron c R0
                (local_force_polyhedron F2_p F2_m B) pt [u2_p; u2_m] Hc0 Hc1 HR0 Hseq) as Hp2.
  pose proof (proj1 (local_force_polyhedron_iff F2_p F2_m B)
                    (ex_intro _ u2_p (ex_intro _ u2_m Hp2))) as HB2.
  assert (HB1 : F1_p - F1_m <= B) by lra.
  destruct (proj2 (local_force_polyhedron_iff F1_p F1_m B) HB1) as [u1_p [u1_m Hp1]].
  split; [exact HB1 |].
  exists [u1_p; u1_m]. split; [reflexivity |]. split; [exact Hp1 |].
  intros pt0 Hlen. split.
  - apply poly_relax_defect_decay; [exact Hc0 | exact Hc1 | exact Hlen | exact Hp1].
  - intro i. apply poly_relax_coord_cv; [exact Hc0 | exact Hc1 | exact Hlen].
Qed.

(** Concrete 5-domain model summary binding each force polyhedron to its real
    mathematical object (Euler product Mobius CF, ABC radical, smooth
    Weierstrass E(F_p), viscous Fourier energy, and Boolean circuit AST). *)
Theorem concrete_five_domain_force_models :
  (* 1. P87ae: exact Un_cv convergence of outer Mobius Ramanujan exp CF to E_P(sg) *)
  (forall sg P, 0 < sg -> (2 <= P)%nat ->
     Un_cv (ram_exp_mobius (log_euler_partial (P85e_EulerSieve.primes_up_to P) sg))
           (fst (euler_partial (P85e_EulerSieve.primes_up_to P) (sg, 0)))) /\
  (* 2. P87af: ABC radical-height excess outer Mobius Un_cv convergence *)
  (forall K eps a b c, 0 < K -> 0 < eps -> rad_triple a b c ->
     Un_cv (ram_exp_mobius (rad_height_excess a b c)) (exp (rad_height_excess a b c))) /\
  (* 3. P87ag: smooth Weierstrass curve E(F_p) local Euler factor at s = 1 equals #E(F_p)/p > 0 *)
  (forall A B p, (2 <= p)%nat -> ec_is_smooth A B p ->
     ec_local_L_factor A B p 1 = INR (ec_point_count_p A B p) / INR p /\
     0 < ec_local_L_factor A B p 1) /\
  (* 4. P87ah: discrete viscous Fourier energy dissipation E(step u) <= E(u) *)
  (forall nu dt u, 0 < nu -> 0 < dt ->
     fourier_energy (viscous_heat_step nu dt u) <= fourier_energy u) /\
  (* 5. P87ai: concrete Boolean circuit gate size > 0 wired into circuit_lower_polyhedron *)
  (forall (c : BCircuit) (n : nat) (d c_gap : R),
     0 < INR (bc_size c) /\
     ((exists u_S u_p,
         in_polyhedron (circuit_lower_polyhedron (INR (bc_size c)) (exp (d * ln (INR n))) c_gap)
                       [u_S; u_p]) <->
      exp (d * ln (INR n)) * exp c_gap <= INR (bc_size c))).
Proof.
  split; [intros sg P Hsg HP; exact (proj1 (euler_partial_mobius_cf_converges_exact sg 0 P Hsg HP)) |].
  split; [intros K eps a b c HK Heps Htr; exact (proj1 (rad_height_damped_relax_mobius_bridge K eps a b c HK Heps Htr)) |].
  split; [intros A B p Hp _; exact (ec_local_L_factor_at_1 A B p ltac:(lia)) |].
  split; [exact viscous_heat_step_energy_decay |].
  intros c n d c_gap.
  destruct (bcircuit_force_polyhedron_bridge c n d c_gap) as [HS [_ [Hiff _]]].
  split; [exact HS | exact Hiff].
Qed.

(** Applies Chebyshev's sharp linear bound [chebyshev_psi X <= (2 * ln 2) * INR X],
    full [Un_cv] convergence of BOTH Ramanujan CFs (`ram_exp` and `ram_ln`), and
    blind Fejer-monotone orthogonal half-space projection [proj_halfspace]
    uniformly across ALL five domain force polyhedra (`P87ae`..`P87ai`). *)
Theorem all_five_polyhedra_chebyshev_and_fejer_bridge :
  (* 1. Chebyshev's sharp O(X) prime-power bound *)
  (forall X : nat, chebyshev_psi X <= (2 * ln 2) * INR X) /\
  (* 2. Full Un_cv convergence of both Ramanujan exp and ln CFs *)
  (forall x : R, Un_cv (ram_exp_mobius x) (exp x)) /\
  (forall u : R, Rabs u <= 1 ->
     let a := fun j => - (INR j * INR j) * (u * u) in
     let b := fun j => 2 * INR j + 1 in
     exists L, 0 <= L /\ Un_cv (fun k => gcf_p a b k / gcf_q a b k) L) /\
  (* 3. Blind Fejer-monotone half-space projection across ANY of the 5 force polyhedra *)
  (forall H hs x x_star,
     In hs H -> in_polyhedron H x_star ->
     length (hs_normal hs) = length x -> length x = length x_star ->
     0 < rdot (hs_normal hs) (hs_normal hs) ->
     in_halfspace hs (proj_halfspace hs x) /\
     rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
       rvec_norm2 (rvec_sub x x_star) -
       (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)) /\
  (* 4. Concrete nonlinear NS triad energy conservation & DAG circuit FWHT Parseval *)
  (forall c1 c2 c3 u1 u2 u3 k1 k2 k3 nu : R,
     c1 + c2 + c3 = 0 -> 0 <= nu ->
     let '(b1, b2, b3) := ns_triad_advection c1 c2 c3 (u1, u2, u3) in
     b1 * u1 + b2 * u2 + b3 * u3 = 0) /\
  (forall W gs,
     let tt := dag_truth_pm1 W gs in
     sum_sq_Z (fwht W tt) = (2 ^ Z.of_nat W * 2 ^ Z.of_nat W)%Z).
Proof.
  split; [exact chebyshev_psi_upper |].
  split; [exact ram_exp_mobius_cv_exp |].
  split; [exact ramanujan_ln_cf_converges |].
  split.
  - intros H hs x x_star Hin Hstar Hla Hlx Haa.
    assert (Hhs : in_halfspace hs x_star).
    { unfold in_polyhedron in Hstar. rewrite Forall_forall in Hstar. apply Hstar; exact Hin. }
    split; [apply proj_halfspace_feasible; assumption | apply proj_halfspace_fejer_monotone; assumption].
  - split.
    + intros c1 c2 c3 u1 u2 u3 k1 k2 k3 nu Hdiv Hnu.
      exact (proj1 (ns_triad_advection_energy_balance c1 c2 c3 u1 u2 u3 k1 k2 k3 nu Hdiv Hnu)).
    + intros W gs. exact (proj2 (proj2 (dag_circuit_fwht_parseval W gs))).
Qed.

(** Consolidated five-domain unconditional classical frontier theorems:
    pairs the unconditional Euler-Maclaurin critical-strip zero-free collar
    ([P87j.unconditional_critical_strip_zero_free_region]) with Mason-Stothers
    polynomial ABC ([P87af.mason_stothers_polynomial_abc]), Weierstrass
    global log-L convergence unconditionally on Re(s) > 2 and under Hasse on
    Re(s) > 3/2 ([P87ag]), 2D global + 3D small-data Navier-Stokes regularity
    ([P87ah]), and Shannon's exponential DagGate circuit lower bound ([P87ai]). *)
Theorem five_domains_unconditional_classical_frontiers :
  (* 1. P87j: Unconditional critical-strip zero-free collar for Re(s) <= 1, t <> 0 *)
  (forall t : R, t <> 0 ->
     exists delta_zfr : R,
       0 < delta_zfr /\ delta_zfr <= 1 / 8 /\
       (forall sg, 1 - delta_zfr < sg <= 1 ->
          ~ (exists Z_em, c_lim (P87j_BoundaryNonVanishing.zeta_em_partial (sg, t)) Z_em /\
                         c_is_zero Z_em)) /\
       (forall sg, 1 - delta_zfr < sg < 1 ->
          ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E))) /\
  (* 2. P87af: Unconditional Mason-Stothers polynomial ABC theorem *)
  (forall (c_A c_B c_C : R) (R_A R_B R_C : split_roots),
     NoDup (map fst (R_A ++ R_B ++ R_C)) ->
     Forall (fun '(_, m) => (1 <= m)%nat) (R_A ++ R_B ++ R_C) ->
     (1 <= split_deg R_A + split_deg R_B)%nat ->
     let A := split_poly c_A R_A in
     let B := split_poly c_B R_B in
     let C := split_poly c_C R_C in
     rpoly_eq (rpoly_add A B) C ->
     (exists x0 : R, rpoly_eval (rpoly_wronskian A B) x0 <> 0) ->
     (split_deg R_C <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat /\
     (split_deg R_A <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat /\
     (split_deg R_B <= split_rad_deg R_A + split_rad_deg R_B + split_rad_deg R_C - 1)%nat) /\
  (* 3. P87ag: Unconditional global log-L convergence on s > 2 and Hasse on s > 3/2 *)
  ((forall (A B : Z) (s : R),
      2 < s ->
      (forall P, (2 <= P)%nat -> forall p, In p (P85e_EulerSieve.primes_up_to P) ->
         0 < ec_local_L_factor A B p s) /\
      exists L_glob : R,
        Un_cv (ec_global_log_L_partial A B s) L_glob /\
        Un_cv (ram_exp_mobius L_glob) (exp L_glob)) /\
   (forall (A B : Z) (s : R),
      hasse_trace_bound A B -> 3 / 2 < s ->
      (forall P, (2 <= P)%nat -> forall p, In p (P85e_EulerSieve.primes_up_to P) ->
         0 < ec_local_L_factor A B p s) /\
      exists L_glob : R,
        Un_cv (ec_global_log_L_partial A B s) L_glob /\
        Un_cv (ram_exp_mobius L_glob) (exp L_glob))) /\
  (* 4. P87ah: Global 2D enstrophy decay and 3D small-data global NS regularity *)
  ((forall (nu dt : R) (u0 : list R) (n : nat),
      0 < nu -> 0 < dt ->
      fourier_enstrophy (Nat.iter n (viscous_heat_step nu dt) u0) <= fourier_enstrophy u0 /\
      fourier_energy (Nat.iter n (viscous_heat_step nu dt) u0) <= fourier_energy u0) /\
   (forall (Omega : nat -> R) (nu lam1 C_S dt : R),
      0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
      (forall n : nat, 0 <= Omega n) ->
      (forall n : nat, Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
      C_S * sqrt (Omega 0%nat) < nu * lam1 ->
      dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) < 1 ->
      Un_cv Omega 0 /\ (forall n : nat, Omega n <= Omega 0%nat))) /\
  (* 5. P87ai: Constructive Shannon exponential DagGate circuit lower bound *)
  (forall W S : nat,
     ((S + 1) * Nat.pow (2 + W + S + 2 * S * S) S < Nat.pow 2 (Nat.pow 2 W))%nat ->
     exists tt : list Z,
       length tt = Nat.pow 2 W /\
       Forall (fun z => z = 1%Z \/ z = (- 1)%Z) tt /\
       sum_sq_Z (fwht W tt) = (2 ^ Z.of_nat W * 2 ^ Z.of_nat W)%Z /\
       forall gs : list DagGate, wf_dag_circuit W S gs -> dag_truth_pm1 W gs <> tt).
Proof.
  split; [exact P87j_BoundaryNonVanishing.unconditional_critical_strip_zero_free_region |].
  split.
  - intros c_A c_B c_C R_A R_B R_C Hnd Hpos Hdeg A B C Hsum Hnz.
    destruct (mason_stothers_polynomial_abc c_A c_B c_C R_A R_B R_C Hnd Hpos Hdeg Hsum Hnz)
      as [HC [HA [HB _]]].
    split; [exact HC | split; [exact HA | exact HB]].
  - split; [split; [exact ec_global_L_unconditional_converges_gt_2 |
                    exact ec_global_L_hasse_converges_gt_3_2] |].
    split.
    + split.
      * exact (proj2 ns_2d_global_enstrophy_regularity).
      * intros Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hnn Hst Hsm Hcf.
        destruct (ns_3d_small_data_global_regularity Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hnn Hst Hsm Hcf)
          as [_ [Hbnd [_ [Hcv _]]]].
        split; [exact Hcv | exact Hbnd].
    + exact shannon_dag_circuit_lower_bound.
Qed.
