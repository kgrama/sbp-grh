(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125g1_FermatMultiplicityTensorLift.v — Form 1 Lift:
 *   Arithmetic Tensor / Fermat-Congruence Multiplicity-[m] Lift into
 *   [opposite_excess_sep_polyhedron] and [OppositeExcessPolyhedronEmpty].
 *
 *  Lean top module re-exporting:
 *    - [P125g1a_BinomialLucasCore]   (binom, eq. 91, Lucas mod 2, F_2[Y] columns)
 *    - [P125g1b_FermatQuotientRing]  (QRing, Lemma 65, J_{n,r} divisibility)
 *    - [P125g1c_Eq119LocalMaps]      (eq. 119 row-0/row-1 maps, Theorem 68 tags)
 *  and proving [d_p] floor bounds, Theorem 67 sector inequality, Theorem 71
 *  convergence bounds, [X = m^2 b^100] perturbation scaling, adelic tag-[m]
 *  combination via [P125e1], and the conditional Farkas-separation lift.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00P_SbpLogHeights
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P03e_HalfSpacePolyhedron
                        P85n1_PrimeAbelCancel
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P125d10_PrimeStackErh
                        P125d12_PrimeStackShtukaGrayClash
                        P125e1_UnifiedSbpSeesawBase
                        P125f_OppositePrimeFreePolyhedron.
From SBP Require Export P125g1a_BinomialLucasCore
                        P125g1b_FermatQuotientRing
                        P125g1c_Eq119LocalMaps.
Import ListNotations.

Open Scope R_scope.

(** Real Theorem 67 sector inequality (ordinary-rh-v2.pdf p. 102):
    per-copy division from the corrected sector [B] with valuation deficit [D_H]. *)
Theorem theorem67_sector_price_ineq :
  forall (Pp_B H_B lam lnp D_H N h p : R),
    0 < N ->
    0 < p ->
    Pp_B + lam * lnp * D_H <= H_B + lam * lnp * N * h * (p - 1) * ((p - 1) / (p * p)) ->
    (Pp_B + lam * lnp * D_H) / N <= H_B / N + lam * lnp * h * (p - 1) * ((p - 1) / (p * p)).
Proof.
  intros Pp_B H_B lam lnp D_H N h p HN Hp Hineq.
  apply (Rmult_le_reg_r N); [exact HN |].
  unfold Rdiv.
  replace ((Pp_B + lam * lnp * D_H) * / N * N) with (Pp_B + lam * lnp * D_H) by (field; lra).
  replace ((H_B * / N + lam * lnp * h * (p - 1) * ((p - 1) * / (p * p))) * N)
    with (H_B + lam * lnp * N * h * (p - 1) * ((p - 1) * / (p * p))) by (field; lra).
  exact Hineq.
Qed.




Definition fermat_dp (p : nat) : R :=
  (INR p - 1) / (INR p * INR p).

Lemma fermat_dp_bounds :
  forall p : nat,
    (2 <= p)%nat ->
    0 < fermat_dp p /\
    INR p * fermat_dp p <= 1 /\
    fermat_dp p = / INR p - / (INR p * INR p).
Proof.
  intros p Hp2.
  assert (HpR : 2 <= INR p) by (change 2 with (INR 2); apply le_INR; exact Hp2).
  assert (Hp_pos : 0 < INR p) by lra.
  assert (Hpp_pos : 0 < INR p * INR p) by nra.
  unfold fermat_dp.
  split.
  - unfold Rdiv; apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; exact Hpp_pos].
  - split.
    + replace (INR p * ((INR p - 1) / (INR p * INR p)))
        with ((INR p - 1) / INR p) by (field; lra).
      apply (Rmult_le_reg_r (INR p)); [exact Hp_pos |].
      unfold Rdiv; replace ((INR p - 1) * / INR p * INR p) with (INR p - 1) by (field; lra).
      lra.
    + field; lra.
Qed.

(** Lemma 65 (eq. 118) from ordinary-rh-v2.pdf:
    [floor(d / p) >= (d - p + 1) * d_p] where [d_p = (p - 1) / p^2]. *)
Theorem fermat_div_floor_ge_dp :
  forall d p : nat,
    (2 <= p)%nat ->
    (INR d - INR p + 1) * fermat_dp p <= INR (d / p)%nat.
Proof.
  intros d p Hp2.
  destruct (fermat_dp_bounds p Hp2) as [Hdp_pos [Hpd_le1 _]].
  assert (Hdm : d = (p * (d / p) + d mod p)%nat) by (apply Nat.div_mod; lia).
  assert (Hmod : (d mod p < p)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hnat : (d + 1 <= p * (d / p) + p)%nat) by lia.
  assert (HR : INR d + 1 <= INR p * INR (d / p)%nat + INR p).
  { apply le_INR in Hnat.
    rewrite plus_INR, plus_INR, mult_INR in Hnat.
    cbn [INR] in Hnat.
    lra. }
  assert (H1 : INR d - INR p + 1 <= INR p * INR (d / p)%nat) by lra.
  assert (H2 : (INR d - INR p + 1) * fermat_dp p <=
               (INR p * INR (d / p)%nat) * fermat_dp p)
    by (apply Rmult_le_compat_r; lra).
  eapply Rle_trans; [exact H2 |].
  replace (INR p * INR (d / p)%nat * fermat_dp p)
    with ((INR p * fermat_dp p) * INR (d / p)%nat) by ring.
  assert (Hq_nn : 0 <= INR (d / p)%nat) by apply pos_INR.
  nra.
Qed.

(** ========================================================================= *)
(** 2. TAG-m MULTIPLICITY SURPLUS & THEOREM 71 WEIGHTED l1 CONVERGENCE        *)
(** ========================================================================= *)

Theorem tag_m_prime_margin_surplus :
  forall (m G_P W0 margin log_y : R),
    0 < m ->
    log_y <= m * ln 2 + W0 ->
    ln 2 + (W0 + margin) / m < G_P ->
    log_y + margin < m * G_P.
Proof.
  intros m G_P W0 margin log_y Hm Hlogy HGP.
  apply Rmult_lt_compat_l with (r := m) in HGP; [| exact Hm].
  replace (m * (ln 2 + (W0 + margin) / m)) with (m * ln 2 + W0 + margin) in HGP
    by (field; lra).
  lra.
Qed.

(** Exact elementary inequality used in Theorem 71 (§13.2.4, p. 113):
    [(1 + rho) * exp (- rho) < 1] for every [rho > 0]. *)
Theorem theorem71_rho_exp_bound :
  forall rho : R,
    0 < rho ->
    (1 + rho) * exp (- rho) < 1.
Proof.
  intros rho Hrho.
  assert (Hex : 1 + rho < exp rho).
  { pose proof (exp_ineq1 rho ltac:(lra)) as H.
    exact H. }
  apply Rmult_lt_compat_r with (r := exp (- rho)) in Hex; [| apply exp_pos].
  rewrite <- exp_plus in Hex.
  replace (rho + - rho) with 0 in Hex by ring.
  rewrite exp_0 in Hex.
  exact Hex.
Qed.

(** Exact finite geometric series bound used in Theorem 71 (p. 108):
    if [0 <= theta < 1], then [sum_{i=0}^D theta^i <= 1 / (1 - theta)]. *)
Fixpoint geom_sum (theta : R) (D : nat) : R :=
  match D with
  | O => 1
  | S d => 1 + theta * geom_sum theta d
  end.

Theorem theorem71_geom_sum_bound :
  forall (theta : R) (D : nat),
    0 <= theta < 1 ->
    geom_sum theta D <= / (1 - theta).
Proof.
  intros theta D [Ht0 Ht1].
  assert (Hid : (1 - theta) * geom_sum theta D = 1 - pow theta (S D)).
  { induction D as [| d IH].
    - cbn [geom_sum pow]; ring.
    - change (geom_sum theta (S d)) with (1 + theta * geom_sum theta d).
      change (pow theta (S (S d))) with (theta * pow theta (S d)).
      replace ((1 - theta) * (1 + theta * geom_sum theta d))
        with ((1 - theta) + theta * ((1 - theta) * geom_sum theta d)) by ring.
      rewrite IH; ring. }
  assert (Hpow_nn : 0 <= pow theta (S D)) by (apply pow_le; exact Ht0).
  apply (Rmult_le_reg_l (1 - theta)); [lra |].
  rewrite Hid.
  replace ((1 - theta) * / (1 - theta)) with 1 by (field; lra).
  lra.
Qed.

(** Exact algebraic identity for the [X = m^2 * b^100] barrier (§13.2.4, p. 114):
    perturbing [N = m * b^2] auxiliary sensors at scale [s_* = 1 / (32 * m * b^3)]
    by short-row shift [d = b / (16 * X)] produces perturbation [40 * m^2 * b^7 / X]. *)
Theorem short_row_perturbation_scaling :
  forall (m b X : R),
    0 < m -> 0 < b -> 0 < X ->
    let P_shift := b / X in
    let s_star  := 1 / (32 * m * b * b * b) in
    (P_shift / 4) * (5 * m * b * b * b / s_star) =
      40 * (m * m) * (b * b * b * b * b * b * b) / X /\
    (80 * (m * m) * (b * b * b * b * b * b * b) <= X ->
     (P_shift / 4) * (5 * m * b * b * b / s_star) <= 1 / 2).
Proof.
  intros m b X Hm Hb HX P_shift s_star.
  assert (Heq : (P_shift / 4) * (5 * m * b * b * b / s_star) =
                40 * (m * m) * (b * b * b * b * b * b * b) / X).
  { unfold P_shift, s_star; field; nra. }
  split; [exact Heq |].
  intro Hdom.
  rewrite Heq.
  apply (Rmult_le_reg_r X); [exact HX |].
  unfold Rdiv.
  replace (40 * (m * m) * (b * b * b * b * b * b * b) * / X * X)
    with (40 * (m * m) * (b * b * b * b * b * b * b)) by (field; lra).
  lra.
Qed.

(** ========================================================================= *)
(** 3. ADELIC COMBINATION OF TAG-m LOCAL PRIME PRICE DROPS (REUSING P125e1)   *)
(** ========================================================================= *)

Theorem fermat_adelic_tag_m_sum_bound :
  forall (Sys : LocalPrimeFiberSystem) (m : R) (lnB_p : nat -> R),
    0 < m ->
    (forall p : nat, In p (lpfs_primes Sys) ->
       lpfs_p_glob Sys - lpfs_pi_loc Sys p = m * fermat_dp p * ln (INR p)) ->
    (forall p : nat, In p (lpfs_primes Sys) -> lnB_p p <> 0) ->
    m * Rsum (map (fun p => fermat_dp p * bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                  (lpfs_primes Sys)) <=
      ln (lpfs_arch_H Sys).
Proof.
  intros Sys m lnB_p Hm Hdrop HlnB.
  destruct (adelic_local_price_defect_bound Sys) as [_ Hbd].
  assert (Hpull :
    m * Rsum (map (fun p => fermat_dp p * bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                  (lpfs_primes Sys)) =
    Rsum (map (fun p => (m * fermat_dp p) * bvcyl_inv_rho (pp_cyl (lnB_p p) p))
              (lpfs_primes Sys))).
  { generalize (lpfs_primes Sys); intro l.
    induction l as [| p ps IH]; cbn [map Rsum]; [ring |].
    rewrite Rmult_plus_distr_l, IH; ring. }
  rewrite Hpull.
  exact (Hbd (fun p => m * fermat_dp p) lnB_p Hdrop HlnB).
Qed.

(** ========================================================================= *)
(** 4. FORM 1 LIFT INTO [opposite_excess_sep_polyhedron] & ERH CLOSURE        *)
(** ========================================================================= *)

(** Concrete Form 1 sector certificate (cf. ordinary-rh-v2.pdf §14.2, eq. 153):
    on ONE shared sector [U], digit recovery gives [Y_U >= Y_star + 13 * n],
    while a failed excess at scale [X] with multiplicity [m = exp((1-beta) ln X)]
    gives a Fermat/adelic upper bound [Y_U <= Y_star + 4 * n]. *)
Record FermatTensorSectorLift (B_eff delta : R) : Type := mk_fermat_sector_lift {
  ft_lanes   : R;
  ft_Y_star  : R;
  ft_Y_U     : R;
  ft_alpha   : R;
  ft_rem_sc  : R;
  ft_lanes_pos : 0 < ft_lanes;
  ft_alpha_nn  : 0 <= ft_alpha;
  ft_trig_ge   : B_eff + delta <= ft_rem_sc;
  ft_digit_lo  : ft_Y_star + 13 * ft_lanes <= ft_Y_U;
  ft_fermat_hi : ft_alpha * ft_rem_sc + ft_Y_U <=
                   ft_alpha * (B_eff + delta) + (ft_Y_star + 4 * ft_lanes)
}.

Theorem fermat_sector_lift_to_sep_and_empty :
  forall (B_eff delta : R) (L : FermatTensorSectorLift B_eff delta),
    in_polyhedron
      (opposite_excess_sep_polyhedron
         B_eff delta (ft_Y_star _ _ L) (13 * ft_lanes _ _ L) (4 * ft_lanes _ _ L) (ft_alpha _ _ L))
      [ft_rem_sc _ _ L; ft_Y_U _ _ L] /\
    False.
Proof.
  intros B_eff delta L.
  assert (Hin : in_polyhedron
    (opposite_excess_sep_polyhedron
       B_eff delta (ft_Y_star _ _ L) (13 * ft_lanes _ _ L) (4 * ft_lanes _ _ L) (ft_alpha _ _ L))
    [ft_rem_sc _ _ L; ft_Y_U _ _ L]).
  { unfold in_polyhedron, opposite_excess_sep_polyhedron.
    pose proof (ft_trig_ge _ _ L).
    pose proof (ft_digit_lo _ _ L).
    pose proof (ft_fermat_hi _ _ L).
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil. }
  split; [exact Hin |].
  pose proof (ft_lanes_pos _ _ L) as Hn.
  exact (opposite_excess_sep_farkas_empty
           B_eff delta (ft_Y_star _ _ L) (13 * ft_lanes _ _ L) (4 * ft_lanes _ _ L) (ft_alpha _ _ L)
           (ft_alpha_nn _ _ L) ltac:(lra)
           (ex_intro _ [ft_rem_sc _ _ L; ft_Y_U _ _ L] (conj eq_refl Hin))).
Qed.

Theorem fermat_tensor_lift_supplies_farkas_sep :
  forall (q : Z) (phi : Z -> R) (c_q beta C_G : R) (G : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * ln (INR X))) ->
    let q_n   := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    (* 1. Conditional Form 1 lift closes OppositeExcessPolyhedronEmpty & ERH *)
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists diag : R,
              0 < diag /\
              (forall delta : R, 0 < delta ->
                 forall x : list R,
                   length x = 2%nat ->
                   in_polyhedron
                     (opposite_excess_point_polyhedron
                        (C0 * exp (eps * ln (INR X)) + diag)
                        (exp ((1 - beta) * ln (INR X)))
                        diag
                        (prime_remainder 1%Z q_n X phi_q c_q)
                        delta)
                     x ->
                   inhabited (FermatTensorSectorLift (C0 * exp (eps * ln (INR X))) delta))) ->
     OppositeExcessPolyhedronEmpty q_n phi_q c_q beta /\
     PrimeStackErhConsequences q phi beta) /\
    (* 2. Honest anti-cheat converse at beta = 1/2 *)
    (beta = 1 / 2 -> ~ riemann_hypothesis ->
       ~ OppositeExcessPolyhedronEmpty q_n phi_q c_q (1 / 2)).
Proof.
  intros q phi c_q beta C_G G Hq Hprim Hbeta HCG HG q_n phi_q.
  destruct (opposite_excess_empty_iff_clash_and_erh q phi c_q beta C_G G Hq Hprim Hbeta HCG HG)
    as [_ [_ [_ [Hsep_close Hanti]]]].
  split.
  - intro Hlift.
    apply Hsep_close.
    intros eps Heps; destruct (Hlift eps Heps) as [C0 [HC0 Hx]].
    exists C0; split; [exact HC0 |].
    intros X HX; destruct (Hx X HX) as [diag [Hdiag Hmk]].
    exists diag, 0, 13, 4, 0.
    split; [exact Hdiag |].
    split; [lra |].
    split; [lra |].
    intros delta Hdel x Hxlen Hxp.
    destruct (Hmk delta Hdel x Hxlen Hxp) as [L].
    destruct (fermat_sector_lift_to_sep_and_empty
                (C0 * exp (eps * ln (INR X))) delta L)
      as [_ Hfalse].
    contradiction.
  - exact Hanti.
Qed.
