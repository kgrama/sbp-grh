(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d10_PrimeStackErh.v — Prime Base Stack ([P02c]) Wired Into ERH,
 *   Mod-4 Gray-LSB Prime-Race Identity, and Critical-Strip Mirror Exclusion.
 *
 *  Scope (explicit and mathematically honest):
 *    1. Unconditional ([pgray_chi4_mod4_indicator],
 *       [pgray_chi4_cesaro_exact_and_cyl]): lifts [P02c1_PrimeGrayLine]'s
 *       mod-4 Gray-LSB theorem to the non-principal character [pgray_chi4]
 *       mod 4, proves the exact rebase-invariant Cesàro prime-race identity
 *         [pgray_chi4_cesaro_cyl lnB X = pp_res_cesaro_cyl lnB 4 1 X - pp_res_cesaro_cyl lnB 4 3 X],
 *       bounds it unconditionally by [bvcyl_inv_rho (pp_cyl lnB X) + 1 + 2 * ln 2],
 *       and supplies concrete [SiegelLowerCyl] + [PeterssonUpperCyl] witnesses.
 *    2. Unconditional ([pcx_strip_mirror_cayley_and_idele]): embeds every
 *       prime complex-spiral word from [P02c3_PrimeComplexSpiral] into the
 *       critical strip [(0, 1) x R], proves exact reflection across [1/2]
 *       under 1-bit Gray MSB reciprocal, and connects directly to [P125d5]'s
 *       Cayley circle trichotomy and [N23] idele norm product [= 1].
 *    3. Conditional closure & honest boundary ([prime_stack_erh_closure]):
 *       proves the unconditional [beta = 1] supply, the exact [<->] equivalence
 *       between [pp_gray_discrepancy_bound] and [pp_wedge_hyp] at any
 *       [1/2 <= beta < 1], and under that discrepancy hypothesis derives:
 *         - strip idele defect contraction [|idele_log_norm| <= beta - 1/2],
 *         - exclusion of every prime complex-spiral point with [Re > beta] from
 *           [eta_zero], and
 *         - at [beta = 1/2], full [riemann_hypothesis], Dirichlet [L]
 *           non-vanishing on [Re > 1/2], unit Cayley/idele norms, and exclusion
 *           of ALL prime complex-spiral points from [eta_zero].
 *       Crossing from [beta = 1] to any [beta < 1] (Quasi-ERH / ERH) remains
 *       open.
 *
 *    4. Dishonest / forced boundary contrast (zero axioms, audit-clean):
 *       - 4a ([pp_forced_rem_cyl], [pp_forced_wedge_hyp],
 *         [dishonest_external_forcing_hits_any_beta],
 *         [forced_wedge_zero_forcing_iff_unforced], [forcing_conservation_law]):
 *         proves an external forcing term [F] hits any [beta] unconditionally
 *         (by cancelling [pp_prime_rem_cyl] tautologically), whereas [F = 0]
 *         recovers the exact unforced [pp_wedge_hyp], and any forcing [F]
 *         shifts the open cancellation burden onto [F] itself.
 *       - 4b ([ForcedBetaBoundary], [forced_beta_boundary_discharges_erh],
 *         [honest_vs_forced_boundary_contrast]): packages the explicit
 *         assumed [beta < 1] contract that discharges the full ERH/RH stack,
 *         contrasted side-by-side against the honest unconditional [beta = 1]
 *         boundary and the externally forced boundary.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N15_VonMangoldtLine
                        N23_IdeleNormLine N26_ComplexPrimitiveLine
                        P00C_Integers P00J_PolarMirrorCylinder
                        P01_BaseVariantCylinder
                        P02c_PrimeStack
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap4c_BetaAbelCont P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108c_GrhGapContract
                        P108n_HilbertPolyaCircleClosure
                        P125d5_HilbertPolyaInStrip
                        P125d6_PeterssonSqrtWedge
                        P125d8_PeterssonUpperCylSupply
                        P125d9_GraySpiralPrimeCF.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PRIME-GRAY MOD-4 CHARACTER chi_4 & EXACT CESARO PRIME-RACE IDENTITY    *)
(** ========================================================================= *)

Definition pgray_chi4 (n : nat) : R :=
  if Nat.eqb (n mod 2) 0%nat then 0
  else if Z.testbit (pgray_val n) 0%Z then 1 else - 1.

Definition pgray_chi4_cesaro_cyl (lnB : R) (X : nat) : R :=
  Rsum_l (map (fun n => pp_vm_cyl lnB n * pgray_chi4 n * (/ INR n - / INR X))
              (seq 1 X)).

Lemma pgray_chi4_mod4_indicator :
  forall n : nat,
    pgray_chi4 n =
      (if Nat.eqb (n mod 4) 1%nat then 1 else 0) -
      (if Nat.eqb (n mod 4) 3%nat then 1 else 0).
Proof.
  intro n.
  assert (Hdm : (n = 4 * (n / 4) + n mod 4)%nat) by (apply Nat.div_mod; lia).
  assert (Hmb : (n mod 4 < 4)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hcase : (n mod 4 = 0 \/ n mod 4 = 1 \/ n mod 4 = 2 \/ n mod 4 = 3)%nat) by lia.
  unfold pgray_chi4.
  destruct Hcase as [H0 | [H1 | [H2 | H3]]].
  - assert (Hm2 : (n mod 2 = 0)%nat)
      by (replace n with (2 * (2 * (n / 4)))%nat by lia;
          rewrite Nat.mul_comm; apply Nat.Div0.mod_mul).
    rewrite H0, Hm2; simpl; ring.
  - assert (Hm2 : (n mod 2 = 1)%nat)
      by (replace n with (1 + 2 * (n / 4) * 2)%nat by lia;
          rewrite Nat.Div0.mod_add; reflexivity).
    assert (Hodd : Z.odd (Z.of_nat n) = true)
      by (replace (Z.of_nat n) with (2 * Z.of_nat (2 * (n / 4)) + 1)%Z by lia;
          rewrite Z.odd_add, Z.odd_mul; reflexivity).
    destruct (gray_lsb_of_mod4 n Hodd) as [Hbt _].
    rewrite (proj2 Hbt H1), H1, Hm2; simpl; ring.
  - assert (Hm2 : (n mod 2 = 0)%nat)
      by (replace n with (2 * (2 * (n / 4) + 1))%nat by lia;
          rewrite Nat.mul_comm; apply Nat.Div0.mod_mul).
    rewrite H2, Hm2; simpl; ring.
  - assert (Hm2 : (n mod 2 = 1)%nat)
      by (replace n with (1 + (2 * (n / 4) + 1) * 2)%nat by lia;
          rewrite Nat.Div0.mod_add; reflexivity).
    assert (Hodd : Z.odd (Z.of_nat n) = true)
      by (replace (Z.of_nat n) with (2 * Z.of_nat (2 * (n / 4) + 1) + 1)%Z by lia;
          rewrite Z.odd_add, Z.odd_mul; reflexivity).
    destruct (gray_lsb_of_mod4 n Hodd) as [_ Hbf].
    rewrite (proj2 Hbf H3), H3, Hm2; simpl; ring.
Qed.

Theorem pgray_chi4_cesaro_exact_and_cyl :
  forall (lnB1 lnB2 : R) (X : nat),
    lnB1 <> 0 ->
    lnB2 <> 0 ->
    (1 <= X)%nat ->
    pgray_chi4_cesaro_cyl lnB2 X = pgray_chi4_cesaro_cyl lnB1 X /\
    pgray_chi4_cesaro_cyl lnB1 X =
      pp_res_cesaro_cyl lnB1 4%nat 1%nat X - pp_res_cesaro_cyl lnB1 4%nat 3%nat X /\
    Rabs (pgray_chi4_cesaro_cyl lnB1 X) <=
      bvcyl_inv_rho (pp_cyl lnB1 X) + 1 + 2 * ln 2 /\
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 1
        (Rabs (pgray_chi4_cesaro_cyl lnB1 X))
        (bvcyl_inv_rho (pp_cyl lnB1 X) + 1 + 2 * ln 2) diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros lnB1 lnB2 X H1 H2 HX.
  assert (Hreb : pgray_chi4_cesaro_cyl lnB2 X = pgray_chi4_cesaro_cyl lnB1 X).
  { unfold pgray_chi4_cesaro_cyl.
    apply f_equal, map_ext; intros n.
    rewrite (pp_vm_cyl_eq lnB2 n H2), (pp_vm_cyl_eq lnB1 n H1); reflexivity. }
  assert (Hrace : pgray_chi4_cesaro_cyl lnB1 X =
                  pp_res_cesaro_cyl lnB1 4%nat 1%nat X -
                  pp_res_cesaro_cyl lnB1 4%nat 3%nat X).
  { unfold pgray_chi4_cesaro_cyl, pp_res_cesaro_cyl.
    rewrite Rsum_l_sub_map.
    apply f_equal, map_ext; intros n.
    rewrite pgray_chi4_mod4_indicator.
    destruct (Nat.eqb (n mod 4) 1%nat), (Nat.eqb (n mod 4) 3%nat); ring. }
  assert (Hterm_nn : forall n : nat, In n (seq 1 X) ->
    0 <= pp_vm_cyl lnB1 n * (/ INR n - / INR X)).
  { intros n Hn; apply in_seq in Hn.
    rewrite (pp_vm_cyl_eq lnB1 n H1).
    apply Rmult_le_pos; [apply von_mangoldt_nonneg |].
    pose proof (Rinv_le_contravar (INR n) (INR X) (lt_0_INR n ltac:(lia)) (le_INR n X ltac:(lia))); lra. }
  assert (Hres_nn : forall a : nat, 0 <= pp_res_cesaro_cyl lnB1 4%nat a X).
  { intro a; unfold pp_res_cesaro_cyl.
    apply Rsum_l_map_nonneg; intros n Hn.
    pose proof (Hterm_nn n Hn).
    destruct (Nat.eqb (n mod 4) a); lra. }
  assert (Hsum_13_le : pp_res_cesaro_cyl lnB1 4%nat 1%nat X +
                       pp_res_cesaro_cyl lnB1 4%nat 3%nat X <=
                       pp_mertens_cesaro_cyl lnB1 X).
  { pose proof (proj1 (pp_mertens_cesaro_residue_partition_and_avg lnB1 1%Z 4%nat X H1 ltac:(lia) HX))
      as Hpart.
    rewrite <- Hpart; cbn [seq map Rsum_l].
    pose proof (Hres_nn 0%nat); pose proof (Hres_nn 2%nat); lra. }
  destruct (pp_mertens_cesaro_exact_and_two_sided lnB1 lnB1 X H1 H1 HX)
    as [_ [_ [_ [Hm_abs _]]]].
  assert (Hbd : Rabs (pgray_chi4_cesaro_cyl lnB1 X) <=
                bvcyl_inv_rho (pp_cyl lnB1 X) + 1 + 2 * ln 2).
  { rewrite Hrace.
    replace (pp_res_cesaro_cyl lnB1 4%nat 1%nat X - pp_res_cesaro_cyl lnB1 4%nat 3%nat X)
      with (pp_res_cesaro_cyl lnB1 4%nat 1%nat X + - pp_res_cesaro_cyl lnB1 4%nat 3%nat X) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp, (Rabs_pos_eq _ (Hres_nn 1%nat)), (Rabs_pos_eq _ (Hres_nn 3%nat)).
    unfold Rabs in Hm_abs; destruct (Rcase_abs (pp_mertens_cesaro_cyl lnB1 X - bvcyl_inv_rho (pp_cyl lnB1 X))); lra. }
  split; [exact Hreb |].
  split; [exact Hrace |].
  split; [exact Hbd |].
  apply petersson_siegel_supply_from_bound; lra.
Qed.

(** ========================================================================= *)
(** 2. PRIME COMPLEX SPIRAL CRITICAL-STRIP & MIRROR-RECIPROCAL BRIDGE         *)
(** ========================================================================= *)

Definition pcx_strip_pt (Wr Wt : Z) (k p : nat) (t : R) : C :=
  (embed_u (Wr + Wt) (pcx_word Wr Wt k p), t).

Definition pcx_strip_recip (Wr Wt : Z) (k p : nat) (t : R) : C :=
  (embed_u (Wr + Wt) (cx_recip Wr Wt (pcx_word Wr Wt k p)), t).

Theorem pcx_strip_mirror_cayley_and_idele :
  forall (Wr Wt : Z) (k p : nat) (t : R),
    (3 <= Wr)%Z -> (2 <= Wt)%Z ->
    (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
    let s := pcx_strip_pt Wr Wt k p t in
    let s_rec := pcx_strip_recip Wr Wt k p t in
    in_critical_strip s /\
    in_critical_strip s_rec /\
    s_rec = (1 - fst s, snd s) /\
    1 / 2 < fst s /\
    fst s_rec < 1 / 2 /\
    1 < c_norm2 (cayley_S1 (hp_strip_lam s)) /\
    c_norm2 (cayley_S1 (hp_strip_lam s_rec)) < 1 /\
    c_norm2 (cayley_S1 (hp_strip_lam s_rec)) * c_norm2 (cayley_S1 (hp_strip_lam s)) = 1 /\
    idele_log_norm (strip_idele s) < 0 /\
    0 < idele_log_norm (strip_idele s_rec) /\
    idele_norm (strip_idele s_rec) * idele_norm (strip_idele s) = 1.
Proof.
  intros Wr Wt k p t HWr HWt Hk s s_rec.
  destruct (pcx_embed_u_above_mirror_and_recip Wr Wt k p HWr HWt Hk)
    as [Hopen [Hgt [Hrec Hlt]]].
  assert (Hs_strip : in_critical_strip s).
  { unfold in_critical_strip, s, pcx_strip_pt; exact Hopen. }
  assert (Hsr_eq : s_rec = (1 - fst s, snd s)).
  { unfold s_rec, s, pcx_strip_recip, pcx_strip_pt; cbn [fst snd].
    rewrite Hrec; unfold u_not_sign; reflexivity. }
  assert (Hsr_strip : in_critical_strip s_rec).
  { rewrite Hsr_eq; unfold in_critical_strip, in_unit_open in *; cbn [fst snd]; lra. }
  assert (Hfst_gt : 1 / 2 < fst s)
    by (unfold s, pcx_strip_pt; unfold u_sign_mirror in Hgt; exact Hgt).
  assert (Hfst_lt : fst s_rec < 1 / 2)
    by (unfold s_rec, pcx_strip_recip; unfold u_sign_mirror in Hlt; exact Hlt).
  destruct (cayley_S1_strip_mirror_and_trichotomy s Hs_strip) as [Hcm [_ [_ Hcgt]]].
  destruct (cayley_S1_strip_mirror_and_trichotomy s_rec Hsr_strip) as [_ [Hclt _]].
  destruct (hp_strip_idele_bridge s Hs_strip) as [Hlog_s [_ [Hid_prod _]]].
  destruct (hp_strip_idele_bridge s_rec Hsr_strip) as [Hlog_r _].
  rewrite <- Hsr_eq in Hcm, Hid_prod.
  split; [exact Hs_strip |].
  split; [exact Hsr_strip |].
  split; [exact Hsr_eq |].
  split; [exact Hfst_gt |].
  split; [exact Hfst_lt |].
  split; [exact (proj1 Hcgt Hfst_gt) |].
  split; [exact (proj1 Hclt Hfst_lt) |].
  split; [exact Hcm |].
  split; [rewrite Hlog_s; unfold u_sign_mirror; lra |].
  split; [rewrite Hlog_r; unfold u_sign_mirror; lra |].
  exact Hid_prod.
Qed.

(** ========================================================================= *)
(** 3. PRIME-STACK ERH CLOSURE & HONEST BOUNDARY                              *)
(** ========================================================================= *)

Lemma phi_totient_pos_of_gt1 :
  forall q : Z, (1 < q)%Z -> 0 < INR (phi_totient (Z.to_nat q)).
Proof.
  intros q Hq.
  unfold phi_totient.
  set (qn := Z.to_nat q).
  assert (Hqn : (1 <= qn)%nat) by (unfold qn; lia).
  destruct qn as [| k]; [lia |].
  assert (Hg : (Nat.gcd 1 (S k) = 1)%nat)
    by (apply Nat.divide_1_r, Nat.gcd_divide_l).
  cbn [seq filter]. rewrite Hg; cbn [Nat.eqb length].
  apply lt_0_INR; lia.
Qed.

Theorem prime_stack_erh_closure :
  forall (lnB : R) (q : Z) (phi : Z -> R) (c_q beta C_G : R) (G : nat -> R),
    lnB <> 0 ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * bvcyl_inv_rho (pp_cyl lnB X))) ->
    let phi_q := INR (phi_totient (Z.to_nat q)) in
    let q_n := Z.to_nat q in
    pp_wedge_hyp lnB q_n phi_q c_q 1 /\
    (pp_gray_discrepancy_bound lnB q_n phi_q c_q beta G <->
     pp_wedge_hyp lnB q_n phi_q c_q beta) /\
    (pp_gray_discrepancy_bound lnB q_n phi_q c_q beta G ->
       (forall s : C, in_critical_strip s -> eta_zero s ->
          Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2) /\
       (forall (Wr Wt : Z) (k p : nat) (t : R),
          (3 <= Wr)%Z -> (2 <= Wt)%Z -> (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
          beta < embed_u (Wr + Wt) (pcx_word Wr Wt k p) ->
          ~ eta_zero (pcx_strip_pt Wr Wt k p t)) /\
       (beta = 1 / 2 ->
          (forall s L, 1 / 2 < fst s ->
             c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
          (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
          riemann_hypothesis /\
          (forall s : C, in_critical_strip s -> eta_zero s ->
             idele_norm (strip_idele s) = 1 /\
             c_norm2 (cayley_S1 (hp_strip_lam s)) = 1) /\
          (forall (Wr Wt : Z) (k p : nat) (t : R),
             (3 <= Wr)%Z -> (2 <= Wt)%Z -> (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
             ~ eta_zero (pcx_strip_pt Wr Wt k p t)))).
Proof.
  intros lnB q phi c_q beta C_G G HlnB Hq Hprim Hbeta HCG HG phi_q q_n.
  assert (Hphi_pos : 0 < phi_q) by exact (phi_totient_pos_of_gt1 q Hq).
  assert (Hbase1 : pp_wedge_hyp lnB q_n phi_q c_q 1)
    by exact (pp_wedge_hyp_unconditional_at_beta_1 lnB q_n phi_q c_q HlnB Hphi_pos).
  pose proof (proj1 (gray_spiral_discrepancy_iff_pp_wedge
                       lnB q_n phi_q c_q beta C_G G HlnB HCG HG)) as Hiff.
  split; [exact Hbase1 |].
  split; [exact Hiff |].
  intro Hdisc.
  pose proof (proj1 Hiff Hdisc) as Hwedge.
  destruct (pp_petersson_wedge_closes_rh_and_idele lnB q phi c_q beta HlnB Hq Hprim Hbeta Hwedge)
    as [_ [_ [Hdef Hhalf]]].
  assert (Hexcl : forall (Wr Wt : Z) (k p : nat) (t : R),
    (3 <= Wr)%Z -> (2 <= Wt)%Z -> (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
    beta < embed_u (Wr + Wt) (pcx_word Wr Wt k p) ->
    ~ eta_zero (pcx_strip_pt Wr Wt k p t)).
  { intros Wr Wt k p t HWr HWt Hk Hgt Hz.
    destruct (pcx_strip_mirror_cayley_and_idele Wr Wt k p t HWr HWt Hk) as [Hs_strip _].
    pose proof (Hdef (pcx_strip_pt Wr Wt k p t) Hs_strip Hz) as Hd.
    rewrite (proj1 (hp_strip_idele_bridge (pcx_strip_pt Wr Wt k p t) Hs_strip)) in Hd.
    pose proof (proj2 (hp_strip_substrip_iff_gamma beta (pcx_strip_pt Wr Wt k p t) Hbeta) Hd) as Hsub.
    unfold pcx_strip_pt in Hsub; cbn [fst] in Hsub; lra. }
  split; [exact Hdef |].
  split; [exact Hexcl |].
  intro Hb_half.
  destruct (Hhalf Hb_half) as [HL [Heta [HRH Hunit]]].
  refine (conj HL (conj Heta (conj HRH (conj Hunit _)))).
  intros Wr Wt k p t HWr HWt Hk.
  apply (Hexcl Wr Wt k p t HWr HWt Hk).
  destruct (pcx_embed_u_above_mirror_and_recip Wr Wt k p HWr HWt Hk) as [_ [Hgt _]].
  unfold u_sign_mirror in Hgt; lra.
Qed.

(** ========================================================================= *)
(** 4. DISHONEST / FORCED BOUNDARY CONTRAST (ZERO AXIOMS, AUDIT-CLEAN)        *)
(** ========================================================================= *)

(** 4a. External forcing term [F(X)] contrast *)

Definition pp_forced_rem_cyl
    (lnB : R) (d : Z) (q_n X : nat) (phi_q c_q : R) (F : nat -> R) : R :=
  pp_prime_rem_cyl lnB d q_n X phi_q c_q - F X.

Definition pp_forced_wedge_hyp
    (lnB : R) (q_n : nat) (phi_q c_q beta : R) (F : nat -> R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists (Place : Type) (pbase : Place -> R)
               (arch_norm : R -> R) (pnorm : Place -> R -> R)
               (h_main V delta rowDim err_lo err_hi diag off_diag : R),
          SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo /\
          PeterssonUpperCyl h_main V delta rowDim
            (exp ((1 - beta) * bvcyl_inv_rho (pp_cyl lnB X)))
            (Rabs (pp_forced_rem_cyl lnB 1%Z q_n X phi_q c_q F))
            err_hi diag off_diag /\
          err_lo + err_hi <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X)).

(** Dishonest external forcing: choosing [F := pp_prime_rem_cyl] hits ANY
    [beta] (including [beta = 1/2]) tautologically and unconditionally,
    because the forcing absorbs 100% of the arithmetic prime remainder. *)
Theorem dishonest_external_forcing_hits_any_beta :
  forall (lnB : R) (q_n : nat) (phi_q c_q beta : R),
    let F := fun X : nat => pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q in
    (forall X : nat, pp_forced_rem_cyl lnB 1%Z q_n X phi_q c_q F = 0) /\
    pp_forced_wedge_hyp lnB q_n phi_q c_q beta F.
Proof.
  intros lnB q_n phi_q c_q beta F.
  assert (Hzero : forall X : nat, pp_forced_rem_cyl lnB 1%Z q_n X phi_q c_q F = 0).
  { intro X; unfold pp_forced_rem_cyl, F; ring. }
  split; [exact Hzero |].
  intros eps _.
  exists 0; split; [lra |].
  intros X _.
  set (L := bvcyl_inv_rho (pp_cyl lnB X)).
  assert (Hbd : exp ((1 - beta) * L) *
                Rabs (pp_forced_rem_cyl lnB 1%Z q_n X phi_q c_q F) <=
                0 * exp (eps * L)).
  { rewrite (Hzero X), Rabs_R0; lra. }
  destruct (petersson_siegel_supply_from_bound
              (exp ((1 - beta) * L))
              (Rabs (pp_forced_rem_cyl lnB 1%Z q_n X phi_q c_q F))
              (0 * exp (eps * L))
              (exp_pos _)
              Hbd)
    as [diag [off_diag [HS [HP _]]]].
  exists unit, (fun _ => exp 1), Rabs, (fun _ H => / Rabs H),
         0, 0, 0, 1, 0, (0 * exp (eps * L)), diag, off_diag.
  split; [exact HS | split; [exact HP | lra]].
Qed.

(** Removing the external forcing ([F = 0]) recovers the exact unforced
    [pp_wedge_hyp] with zero loss. *)
Theorem forced_wedge_zero_forcing_iff_unforced :
  forall (lnB : R) (q_n : nat) (phi_q c_q beta : R),
    pp_forced_wedge_hyp lnB q_n phi_q c_q beta (fun _ => 0) <->
    pp_wedge_hyp lnB q_n phi_q c_q beta.
Proof.
  intros lnB q_n phi_q c_q beta.
  assert (Hrem0 : forall X : nat,
    pp_forced_rem_cyl lnB 1%Z q_n X phi_q c_q (fun _ => 0) =
    pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q).
  { intro X; unfold pp_forced_rem_cyl; ring. }
  split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hcol]];
    exists C0; split; [exact HC0 | | exact HC0 |]; intros X HX;
    destruct (Hcol X HX) as [Place [pb [an [pn [hm [V [dl [rd [el [eh [dg [od [HS [HP Herr]]]]]]]]]]]]]];
    [rewrite Hrem0 in HP | rewrite <- Hrem0 in HP];
    exists Place, pb, an, pn, hm, V, dl, rd, el, eh, dg, od;
    exact (conj HS (conj HP Herr)).
Qed.

(** Forcing conservation law: if the forced remainder satisfies
    [pp_forced_wedge_hyp] with forcing [F], then the unforced [pp_wedge_hyp]
    holds if and only if [F] itself obeys the [beta - 1 + eps] decay bound. *)
Theorem forcing_conservation_law :
  forall (lnB : R) (q_n : nat) (phi_q c_q beta : R) (F : nat -> R),
    lnB <> 0 ->
    pp_forced_wedge_hyp lnB q_n phi_q c_q beta F ->
    ((forall eps : R, 0 < eps ->
        exists C_F : R, 0 <= C_F /\
          forall X : nat, (1 <= X)%nat ->
            Rabs (F X) <= C_F * exp ((beta - 1 + eps) * bvcyl_inv_rho (pp_cyl lnB X))) <->
     pp_wedge_hyp lnB q_n phi_q c_q beta).
Proof.
  intros lnB q_n phi_q c_q beta F HlnB Hfw.
  assert (Hfw_bd : forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        Rabs (pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q - F X) <=
          C0 * exp ((beta - 1 + eps) * bvcyl_inv_rho (pp_cyl lnB X))).
  { intros eps Heps.
    destruct (Hfw eps Heps) as [C0 [HC0 Hcol]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hcol X HX) as [Place [pb [an [pn [hm [V [dl [rd [el [eh [dg [od [HS [HP Herr]]]]]]]]]]]]]].
    pose proof (petersson_siegel_collision Place pb an pn hm V dl rd
                  (exp ((1 - beta) * bvcyl_inv_rho (pp_cyl lnB X)))
                  (Rabs (pp_forced_rem_cyl lnB 1%Z q_n X phi_q c_q F))
                  el eh dg od HS HP) as Hc.
    unfold pp_forced_rem_cyl in Hc.
    eapply Rle_trans; [exact Hc |].
    unfold Rdiv; rewrite <- exp_Ropp.
    eapply Rle_trans.
    - apply Rmult_le_compat_r; [left; apply exp_pos | exact Herr].
    - rewrite Rmult_assoc, <- exp_plus; right; f_equal; f_equal; ring. }
  pose proof (pp_wedge_hyp_iff_pp_sum_beta_cancel lnB q_n phi_q c_q beta HlnB) as Hiff.
  split.
  - intro HF; apply (proj2 Hiff).
    intros eps Heps.
    destruct (Hfw_bd eps Heps) as [C0 [HC0 H0]].
    destruct (HF eps Heps) as [CF [HCF H1]].
    exists (C0 + CF); split; [lra |].
    intros X HX.
    set (rem := pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q).
    replace rem with ((rem - F X) + F X) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    pose proof (H0 X HX) as H0X; pose proof (H1 X HX) as H1X; fold rem in H0X; lra.
  - intro Hw.
    pose proof (proj1 Hiff Hw) as Hcan.
    intros eps Heps.
    destruct (Hfw_bd eps Heps) as [C0 [HC0 H0]].
    destruct (Hcan eps Heps) as [CR [HCR H1]].
    exists (C0 + CR); split; [lra |].
    intros X HX.
    set (rem := pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q).
    replace (F X) with (rem + - (rem - F X)) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp.
    pose proof (H0 X HX) as H0X; pose proof (H1 X HX) as H1X; fold rem in H0X, H1X; lra.
Qed.

(** 4b. Explicit [ForcedBetaBoundary] contract & side-by-side contrast *)

Record ForcedBetaBoundary
    (lnB : R) (q : Z) (phi : Z -> R) (c_q beta : R) : Prop :=
  mk_forced_beta_boundary {
    fbb_lnB_nz : lnB <> 0;
    fbb_q_gt1 : (1 < q)%Z;
    fbb_prim : is_primitive_phase_char q phi;
    fbb_beta_range : 1 / 2 <= beta < 1;
    fbb_forced_cancel :
      pp_sum_beta_cancel lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta
  }.

Theorem forced_beta_boundary_discharges_erh :
  forall (lnB : R) (q : Z) (phi : Z -> R) (c_q beta : R),
    ForcedBetaBoundary lnB q phi c_q beta ->
    let q_n := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    pp_wedge_hyp lnB q_n phi_q c_q beta /\
    Hdec_beta_prop q_n phi_q c_q beta /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2) /\
    (forall (Wr Wt : Z) (k p : nat) (t : R),
       (3 <= Wr)%Z -> (2 <= Wt)%Z -> (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
       beta < embed_u (Wr + Wt) (pcx_word Wr Wt k p) ->
       ~ eta_zero (pcx_strip_pt Wr Wt k p t)) /\
    (beta = 1 / 2 ->
       (forall s L, 1 / 2 < fst s ->
          c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
       (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
       riemann_hypothesis /\
       (forall s : C, in_critical_strip s -> eta_zero s ->
          idele_norm (strip_idele s) = 1 /\
          c_norm2 (cayley_S1 (hp_strip_lam s)) = 1) /\
       (forall (Wr Wt : Z) (k p : nat) (t : R),
          (3 <= Wr)%Z -> (2 <= Wt)%Z -> (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
          ~ eta_zero (pcx_strip_pt Wr Wt k p t))).
Proof.
  intros lnB q phi c_q beta FBB q_n phi_q.
  pose proof (fbb_lnB_nz _ _ _ _ _ FBB) as HlnB.
  pose proof (fbb_q_gt1 _ _ _ _ _ FBB) as Hq.
  pose proof (fbb_prim _ _ _ _ _ FBB) as Hprim.
  pose proof (fbb_beta_range _ _ _ _ _ FBB) as Hbeta.
  pose proof (fbb_forced_cancel _ _ _ _ _ FBB) as Hcan.
  assert (Hphi_pos : 0 < phi_q) by exact (phi_totient_pos_of_gt1 q Hq).
  assert (HG0 : forall X : nat, (1 <= X)%nat ->
    Rabs ((fun _ : nat => 0) X) <= 0 * exp ((beta - 1) * bvcyl_inv_rho (pp_cyl lnB X)))
    by (intros X _; rewrite Rabs_R0; lra).
  destruct (prime_stack_erh_closure lnB q phi c_q beta 0 (fun _ => 0)
              HlnB Hq Hprim Hbeta ltac:(lra) HG0)
    as [_ [Hiff Hclose]].
  assert (Hdisc0 : pp_gray_discrepancy_bound lnB q_n phi_q c_q beta (fun _ => 0)).
  { intros eps Heps.
    destruct (Hcan eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX; rewrite Rminus_0_r; exact (Hbd X HX). }
  pose proof (proj1 Hiff Hdisc0) as Hwedge.
  pose proof (proj1 (proj2 (pp_sum_beta_cancel_rebase_and_Hdec lnB lnB q_n phi_q c_q beta
                              HlnB HlnB Hphi_pos ltac:(lra))) Hcan) as Hdec.
  destruct (Hclose Hdisc0) as [Hdef [Hexcl Hhalf]].
  exact (conj Hwedge (conj Hdec (conj Hdef (conj Hexcl Hhalf)))).
Qed.

Theorem honest_vs_forced_boundary_contrast :
  forall (lnB : R) (q : Z) (phi : Z -> R) (c_q beta : R),
    lnB <> 0 ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    let q_n := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    (* 1. Honest unconditional boundary: beta = 1 *)
    pp_wedge_hyp lnB q_n phi_q c_q 1 /\
    (* 2. Dishonest externally forced boundary: hits any beta < 1 via F *)
    (exists F : nat -> R, pp_forced_wedge_hyp lnB q_n phi_q c_q beta F) /\
    (* 3. Exact zero-forcing equivalence: assuming ForcedBetaBoundary = unforced ERH *)
    (ForcedBetaBoundary lnB q phi c_q beta <-> pp_wedge_hyp lnB q_n phi_q c_q beta) /\
    (ForcedBetaBoundary lnB q phi c_q beta <->
     pp_forced_wedge_hyp lnB q_n phi_q c_q beta (fun _ => 0)).
Proof.
  intros lnB q phi c_q beta HlnB Hq Hprim Hbeta q_n phi_q.
  assert (Hphi_pos : 0 < phi_q) by exact (phi_totient_pos_of_gt1 q Hq).
  assert (Hhonest : pp_wedge_hyp lnB q_n phi_q c_q 1)
    by exact (pp_wedge_hyp_unconditional_at_beta_1 lnB q_n phi_q c_q HlnB Hphi_pos).
  assert (Hforced : exists F : nat -> R, pp_forced_wedge_hyp lnB q_n phi_q c_q beta F).
  { exists (fun X : nat => pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q).
    exact (proj2 (dishonest_external_forcing_hits_any_beta lnB q_n phi_q c_q beta)). }
  assert (Hfbb_w : ForcedBetaBoundary lnB q phi c_q beta <-> pp_wedge_hyp lnB q_n phi_q c_q beta).
  { pose proof (pp_wedge_hyp_iff_pp_sum_beta_cancel lnB q_n phi_q c_q beta HlnB) as Hiff.
    split.
    - intro FBB; exact (proj2 Hiff (fbb_forced_cancel _ _ _ _ _ FBB)).
    - intro Hw; exact (mk_forced_beta_boundary _ _ _ _ _ HlnB Hq Hprim Hbeta (proj1 Hiff Hw)). }
  pose proof (forced_wedge_zero_forcing_iff_unforced lnB q_n phi_q c_q beta) as Hz.
  split; [exact Hhonest | split; [exact Hforced | split; [exact Hfbb_w | tauto]]].
Qed.
