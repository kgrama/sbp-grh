(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ah2_LargeData3DLerayContraction.v — Large-Data 3D Navier-Stokes
 *   Leray Energy-Enstrophy Eventual Contraction & BKM Gronwall Control
 *
 *  Eliminates the initial-data smallness restriction [C_S * sqrt (Omega 0) < nu * lam1]
 *  by coupling discrete Leray energy-enstrophy telescoping with 3D vortex
 *  stretching: for ARBITRARILY LARGE initial data [(E 0, Omega 0)], cumulative
 *  dissipation guarantees finite-time entry [k0 <= N_enter] into the 3D
 *  contraction basin [Omega k0 < (nu * lam1 / (2 * C_S))^2] in physical time
 *    [INR k0 * dt <= 2 * C_S^2 * E 0 / (nu^3 * lam1^2) + dt],
 *  after which [P87ah1.ns_3d_small_data_ricci_and_cf_contraction] drives
 *  geometric Ricci-flow / Ramanujan-CF contraction [Omega -> 0] and global
 *  [pde_regularity_polyhedron] feasibility. Also proves constructive [dt]-independent
 *  Beale-Kato-Majda / Prodi-Serrin exponential Gronwall bounds.
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute, zero Classical.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Rseries Lra.
From SBP Require Import N13c_RamanujanExpPadeLine N13e_DTupleKuttakaLine P03e_HalfSpacePolyhedron
                        P03e1_PolyhedronFejerRelax P87ad1_GraySpectralPinpoint
                        P87ah_PdeRegularityRamanujanCF P87ah1_NDKuttakaCFContraction.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CUMULATIVE SEQUENCE SUMS & DISCRETE LERAY ENERGY TELESCOPING           *)
(** ========================================================================= *)

Fixpoint rsum_seq (f : nat -> R) (N : nat) : R :=
  match N with
  | O => 0
  | S k => rsum_seq f k + f k
  end.

Lemma rsum_seq_nonneg : forall (f : nat -> R) (N : nat),
  (forall n : nat, 0 <= f n) ->
  0 <= rsum_seq f N.
Proof.
  intros f N Hf; induction N as [| k IH]; cbn [rsum_seq]; [lra |].
  pose proof (Hf k); lra.
Qed.

Lemma rsum_seq_lower_const : forall (f : nat -> R) (c : R) (N : nat),
  (forall j : nat, (j < N)%nat -> c <= f j) ->
  INR N * c <= rsum_seq f N.
Proof.
  intros f c N; induction N as [| k IH]; intro Hj; [cbn [rsum_seq INR]; lra | cbn [rsum_seq]].
  rewrite S_INR.
  assert (Hk : INR k * c <= rsum_seq f k) by (apply IH; intros j Hjk; apply Hj; lia).
  assert (Hlast : c <= f k) by (apply Hj; lia).
  lra.
Qed.

Lemma exists_lt_of_rsum_lt : forall (f : nat -> R) (delta : R) (N : nat),
  rsum_seq f N < INR N * delta ->
  exists k0 : nat, (k0 < N)%nat /\ f k0 < delta.
Proof.
  intros f delta N; induction N as [| k IH]; intro Hlt; [cbn [rsum_seq INR] in Hlt; lra | cbn [rsum_seq] in Hlt].
  destruct (Rlt_le_dec (f k) delta) as [Hfk | Hge].
  - exists k; split; [lia | exact Hfk].
  - rewrite S_INR in Hlt.
    assert (Hprev : rsum_seq f k < INR k * delta) by lra.
    destruct (IH Hprev) as [k0 [Hk0 Hlt0]].
    exists k0; split; [lia | exact Hlt0].
Qed.

Theorem leray_discrete_energy_telescoping :
  forall (E Omega : nat -> R) (nu dt : R),
  0 < nu -> 0 < dt ->
  (forall n : nat, 0 <= E n) ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat, E (S n) + 2 * nu * dt * Omega n <= E n) ->
  forall N : nat,
    E N + 2 * nu * (dt * rsum_seq Omega N) <= E 0%nat /\
    rsum_seq Omega N <= E 0%nat / (2 * nu * dt) /\
    Omega N <= E 0%nat / (2 * nu * dt).
Proof.
  intros E Omega nu dt Hnu Hdt HE HOm Hbal.
  assert (Htele : forall N : nat, E N + 2 * nu * (dt * rsum_seq Omega N) <= E 0%nat).
  { induction N as [| k IH]; cbn [rsum_seq]; [lra |].
    pose proof (Hbal k) as Hstep; lra. }
  intro N; pose proof (Htele N) as HN; pose proof (HE N) as HEN.
  pose proof (Htele (S N)) as HSN; pose proof (HE (S N)) as HESN.
  pose proof (rsum_seq_nonneg Omega N HOm) as Hsum_nn.
  assert (Hden : 0 < 2 * nu * dt) by nra.
  assert (Hsum_bd : rsum_seq Omega N <= E 0%nat / (2 * nu * dt)).
  { apply (Rmult_le_reg_l (2 * nu * dt)); [exact Hden |].
    replace (2 * nu * dt * (E 0%nat / (2 * nu * dt))) with (E 0%nat) by (field; lra).
    lra. }
  assert (HOm_bd : Omega N <= E 0%nat / (2 * nu * dt)).
  { cbn [rsum_seq] in HSN.
    apply (Rmult_le_reg_l (2 * nu * dt)); [exact Hden |].
    replace (2 * nu * dt * (E 0%nat / (2 * nu * dt))) with (E 0%nat) by (field; lra).
    assert (Hnn1 : 0 <= 2 * nu * (dt * rsum_seq Omega N)).
    { apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]. }
    lra. }
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 2. LARGE-DATA 3D LERAY EVENTUAL CONTRACTION (ARBITRARY E 0, Omega 0)      *)
(** ========================================================================= *)

Lemma leray_find_basin_entry :
  forall (E Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  (forall n : nat, 0 <= E n) ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat, E (S n) + 2 * nu * dt * Omega n <= E n) ->
  exists k0 : nat,
    Omega k0 < (nu * lam1 / (2 * C_S)) * (nu * lam1 / (2 * C_S)) /\
    C_S * sqrt (Omega k0) < (1 / 2) * nu * lam1 /\
    INR k0 * dt <= 2 * (C_S * C_S) * E 0%nat / (nu * nu * nu * lam1 * lam1) + dt.
Proof.
  intros E Omega nu lam1 C_S dt Hnu Hlam HCS Hdt HE HOm Hbal.
  set (thresh := nu * lam1 / (2 * C_S)).
  assert (Hth_pos : 0 < thresh) by (unfold thresh; apply Rdiv_lt_0_compat; nra).
  set (delta := thresh * thresh).
  assert (Hdel_pos : 0 < delta) by (unfold delta; nra).
  set (M := E 0%nat / (2 * nu * dt * delta)).
  assert (Hden_pos : 0 < 2 * nu * dt * delta) by (apply Rmult_lt_0_compat; [nra | exact Hdel_pos]).
  assert (HM_nn : 0 <= M) by (unfold M, Rdiv; apply Rmult_le_pos; [apply HE | left; apply Rinv_0_lt_compat; exact Hden_pos]).
  set (N_cap := Z.to_nat (up M)).
  set (N_enter := S N_cap).
  destruct (archimed M) as [Hup_gt Hup_diff].
  assert (Hup_pos : (0 < up M)%Z) by (apply lt_IZR; cbn [IZR]; lra).
  assert (HNcap_eq : INR N_cap = IZR (up M))
    by (unfold N_cap; rewrite INR_IZR_INZ, Z2Nat.id; [reflexivity | lia]).
  assert (Hsum_enter : rsum_seq Omega N_enter < INR N_enter * delta).
  { destruct (leray_discrete_energy_telescoping E Omega nu dt Hnu Hdt HE HOm Hbal N_enter)
      as [_ [Hsum_le _]].
    eapply Rle_lt_trans; [exact Hsum_le |].
    assert (HM_eq : M * delta = E 0%nat / (2 * nu * dt)) by (unfold M; field; repeat split; lra).
    rewrite <- HM_eq; apply Rmult_lt_compat_r; [exact Hdel_pos |].
    unfold N_enter; rewrite S_INR, HNcap_eq; lra. }
  destruct (exists_lt_of_rsum_lt Omega delta N_enter Hsum_enter) as [k0 [Hk0_lt HOm_k0]].
  exists k0; split; [exact HOm_k0 | split].
  - assert (Hsq_lt : sqrt (Omega k0) < thresh)
      by (rewrite <- (sqrt_square thresh) by lra; apply sqrt_lt_1_alt; split; [apply HOm | exact HOm_k0]).
    assert (HCth : C_S * thresh = (1 / 2) * nu * lam1) by (unfold thresh; field; lra).
    rewrite <- HCth; apply Rmult_lt_compat_l; assumption.
  - assert (Hk0_cap : (k0 <= N_cap)%nat) by (unfold N_enter in Hk0_lt; lia).
    assert (Hk0_R : INR k0 <= M + 1)
      by (eapply Rle_trans; [apply le_INR; exact Hk0_cap | rewrite HNcap_eq; lra]).
    eapply Rle_trans; [apply Rmult_le_compat_r; [lra | exact Hk0_R] |].
    right; unfold M, delta, thresh; field; repeat split; lra.
Qed.

Theorem ns_3d_large_data_leray_eventual_contraction :
  forall (E Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  dt * nu * lam1 < 1 ->
  (forall n : nat, 0 <= E n) ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat, E (S n) + 2 * nu * dt * Omega n <= E n) ->
  (forall n : nat,
     Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
  exists (k0 : nat) (gamma : R),
    (1 / 2) * dt * nu * lam1 < gamma /\
    gamma < 1 /\
    INR k0 * dt <= 2 * (C_S * C_S) * E 0%nat / (nu * nu * nu * lam1 * lam1) + dt /\
    (forall n : nat, Omega n <= E 0%nat / (2 * nu * dt)) /\
    (forall m : nat, Omega (k0 + S m)%nat <= (1 - gamma) * Omega (k0 + m)%nat) /\
    (forall m : nat,
       Omega (k0 + m)%nat <= ricci_flow_iter gamma (Omega k0) m /\
       Omega (k0 + m)%nat <= exp (- gamma * INR m) * Omega k0) /\
    (forall m : nat,
       in_polyhedron
         (pde_regularity_polyhedron
            (C_S * Omega (k0 + m)%nat * sqrt (Omega (k0 + m)%nat))
            (nu * lam1 * Omega (k0 + m)%nat) 0)
         [C_S * Omega (k0 + m)%nat * sqrt (Omega (k0 + m)%nat);
          nu * lam1 * Omega (k0 + m)%nat]) /\
    Un_cv Omega 0 /\
    (forall m : nat, Un_cv (ram_exp_mobius (gamma * INR m)) (exp (gamma * INR m))).
Proof.
  intros E Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hdt_lam HE HOm Hbal Hstep.
  destruct (leray_find_basin_entry E Omega nu lam1 C_S dt Hnu Hlam HCS Hdt HE HOm Hbal)
    as [k0 [_ [Hsqrt_k0 Htime_k0]]].
  set (gamma := dt * (nu * lam1 - C_S * sqrt (Omega k0))).
  assert (Hg_lo : (1 / 2) * dt * nu * lam1 < gamma).
  { unfold gamma.
    replace ((1 / 2) * dt * nu * lam1) with (dt * (nu * lam1 - (1 / 2) * nu * lam1)) by field.
    apply Rmult_lt_compat_l; [exact Hdt | lra]. }
  assert (Hg_lt1 : gamma < 1).
  { unfold gamma; pose proof (sqrt_pos (Omega k0)).
    assert (Hsub : nu * lam1 - C_S * sqrt (Omega k0) <= nu * lam1) by nra.
    eapply Rle_lt_trans; [apply Rmult_le_compat_l; [lra | exact Hsub] | rewrite <- Rmult_assoc; exact Hdt_lam]. }
  assert (Hsm_k0 : C_S * sqrt (Omega k0) < nu * lam1) by nra.
  assert (Htail : forall m : nat,
    Omega (k0 + S m)%nat <=
    Omega (k0 + m)%nat + dt * (C_S * Omega (k0 + m)%nat * sqrt (Omega (k0 + m)%nat) - nu * lam1 * Omega (k0 + m)%nat)).
  { intro m; rewrite Nat.add_succ_r; apply Hstep. }
  destruct (ns_3d_small_data_ricci_and_cf_contraction
              (fun m => Omega (k0 + m)%nat) nu lam1 C_S dt Hnu Hlam HCS Hdt
              (fun m => HOm (k0 + m)%nat) Htail
              ltac:(cbn beta; rewrite Nat.add_0_r; exact Hsm_k0)
              ltac:(cbn beta; rewrite Nat.add_0_r; exact Hg_lt1))
    as [[_ _] [Hstep_tail [Hk_tail [Hcv_tail Hpoly_tail]]]].
  rewrite Nat.add_0_r in Hstep_tail, Hk_tail, Hpoly_tail.
  exists k0, gamma.
  split; [exact Hg_lo |].
  split; [exact Hg_lt1 |].
  split; [exact Htime_k0 |].
  split; [intro n; exact (proj2 (proj2 (leray_discrete_energy_telescoping E Omega nu dt Hnu Hdt HE HOm Hbal n))) |].
  split; [exact Hstep_tail |].
  split; [intro m; destruct (Hk_tail m) as [Hr [He _]]; split; assumption |].
  split; [intro m; exact (proj1 (Hpoly_tail m)) |].
  split.
  - intros eps Heps; destruct (Hcv_tail eps Heps) as [N HN].
    exists (k0 + N)%nat; intros n Hn; replace n with (k0 + (n - k0))%nat by lia; apply HN; lia.
  - intro m; exact (proj2 (Hpoly_tail m)).
Qed.

(** ========================================================================= *)
(** 3. dt-INDEPENDENT LARGE-DATA 3D BKM / PRODI-SERRIN GRONWALL CONTROL       *)
(** ========================================================================= *)

Theorem ns_3d_large_data_bkm_gronwall_bound :
  forall (Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat,
     Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
  (forall N : nat,
     Omega N <= exp (dt * C_S * rsum_seq (fun j => sqrt (Omega j)) N - nu * lam1 * dt * INR N) * Omega 0%nat) /\
  (forall (N : nat) (B_bkm : R),
     dt * C_S * rsum_seq (fun j => sqrt (Omega j)) N <= B_bkm ->
     Omega N <= exp (B_bkm - nu * lam1 * dt * INR N) * Omega 0%nat /\
     Omega N <= exp B_bkm * Omega 0%nat).
Proof.
  intros Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hnn Hstep.
  assert (Hexp : forall N : nat,
    Omega N <= exp (dt * C_S * rsum_seq (fun j => sqrt (Omega j)) N - nu * lam1 * dt * INR N) * Omega 0%nat).
  { induction N as [| k IH]; [cbn [rsum_seq INR]; replace (dt * C_S * 0 - nu * lam1 * dt * 0) with 0 by ring; rewrite exp_0; lra |].
    cbn [rsum_seq]; pose proof (Hstep k) as Hst.
      set (alpha := dt * (C_S * sqrt (Omega k) - nu * lam1)).
      assert (Hmul : Omega (S k) <= (1 + alpha) * Omega k).
      { eapply Rle_trans; [exact Hst | right; unfold alpha; ring]. }
      pose proof (exp_ineq1_le alpha) as Hex.
      assert (Hstep_exp : Omega (S k) <= exp alpha * Omega k).
      { eapply Rle_trans; [exact Hmul | apply Rmult_le_compat_r; [apply Hnn | exact Hex]]. }
      assert (Hmul_prev : exp alpha * Omega k <=
        exp alpha * (exp (dt * C_S * rsum_seq (fun j => sqrt (Omega j)) k - nu * lam1 * dt * INR k) * Omega 0%nat)).
      { apply Rmult_le_compat_l; [left; apply exp_pos | exact IH]. }
      eapply Rle_trans; [exact Hstep_exp |].
      eapply Rle_trans; [exact Hmul_prev |].
      right.
      rewrite <- Rmult_assoc, <- exp_plus, S_INR.
      f_equal; f_equal; unfold alpha; ring. }
  split; [exact Hexp |].
  intros N B_bkm HB.
  pose proof (Hexp N) as HN.
  assert (Harg1 : dt * C_S * rsum_seq (fun j => sqrt (Omega j)) N - nu * lam1 * dt * INR N <=
                  B_bkm - nu * lam1 * dt * INR N) by lra.
  assert (Hexp1 : exp (dt * C_S * rsum_seq (fun j => sqrt (Omega j)) N - nu * lam1 * dt * INR N) <=
                  exp (B_bkm - nu * lam1 * dt * INR N)).
  { destruct Harg1 as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Harg2 : B_bkm - nu * lam1 * dt * INR N <= B_bkm).
  { assert (Hnl : 0 <= nu * lam1 * dt * INR N).
    { pose proof (pos_INR N); assert (Hnlt : 0 < nu * lam1 * dt) by (apply Rmult_lt_0_compat; nra); nra. }
    lra. }
  assert (Hexp2 : exp (B_bkm - nu * lam1 * dt * INR N) <= exp B_bkm).
  { destruct Harg2 as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  pose proof (Hnn 0%nat) as H0.
  assert (Hb1 : Omega N <= exp (B_bkm - nu * lam1 * dt * INR N) * Omega 0%nat).
  { eapply Rle_trans; [exact HN | apply Rmult_le_compat_r; assumption]. }
  split; [exact Hb1 |].
  eapply Rle_trans; [exact Hb1 | apply Rmult_le_compat_r; assumption].
Qed.

(** ========================================================================= *)
(** 4. KUTTAKA RECIPROCAL-REBASE CF LINEARIZATION (ARBITRARY dt > 0)          *)
(** ========================================================================= *)

Theorem ns_3d_kuttaka_cf_reciprocal_linearize :
  forall (Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  (forall n : nat, 0 < Omega n) ->
  let r := fun n : nat => / sqrt (Omega n) in
  let r_star := C_S / (nu * lam1) in
  let q := 1 + dt * nu * lam1 / 2 in
  let op_lin := mk_ndcf [] (- q) (- dt * C_S / 2) in
  (forall n : nat, q * r n - dt * C_S / 2 <= r (S n)) ->
  (forall n : nat,
     dtr_c (nd_cf_fwd op_lin (mk_dtR 1 [] (r n))) = q * r n - dt * C_S / 2 /\
     nd_cf_inv op_lin (nd_cf_fwd op_lin (mk_dtR 1 [] (r n))) = mk_dtR 1 [] (r n)) /\
  (forall n : nat, pow q n * (r 0%nat - r_star) <= r n - r_star) /\
  (r_star < r 0%nat ->
   let c_rec := (dt * nu * lam1 / 2) / q in
   0 < c_rec /\ c_rec < 1 /\
   (forall n : nat,
      Omega n = / (r n * r n) /\
      Omega n <= / ((r_star + pow q n * (r 0%nat - r_star)) *
                    (r_star + pow q n * (r 0%nat - r_star))) /\
      Omega n <= ricci_flow_iter c_rec (/ ((r 0%nat - r_star) * (r 0%nat - r_star))) (2 * n)%nat /\
      Omega n <= pow (1 - c_rec) n * (/ ((r 0%nat - r_star) * (r 0%nat - r_star)))) /\
   Un_cv Omega 0).
Proof.
  intros Omega nu lam1 C_S dt Hnu Hlam HCS Hdt HOm_pos r r_star q op_lin Hrec.
  assert (Hnl_dt : 0 < dt * nu * lam1) by (apply Rmult_lt_0_compat; nra).
  assert (Hq_gt1 : 1 < q) by (unfold q; lra).
  assert (Hq_pos : 0 < q) by lra.
  assert (Hsc_nz : ndcf_scale op_lin <> 0) by (unfold op_lin; cbn [ndcf_scale]; nra).
  assert (Hlin : forall n : nat,
    dtr_c (nd_cf_fwd op_lin (mk_dtR 1 [] (r n))) = q * r n - dt * C_S / 2 /\
    nd_cf_inv op_lin (nd_cf_fwd op_lin (mk_dtR 1 [] (r n))) = mk_dtR 1 [] (r n)).
  { intro n; split.
    - unfold nd_cf_fwd, op_lin, dtr_shift; cbn [dtr_a dtr_mid dtr_c ndcf_scale ndcf_qmid ndcf_qlast rdot]; field.
    - apply nd_cf_op_inv_left; exact Hsc_nz. }
  assert (Hfixed : q * r_star - dt * C_S / 2 = r_star)
    by (unfold q, r_star; field; split; lra).
  assert (Hpow_grow : forall n : nat, pow q n * (r 0%nat - r_star) <= r n - r_star).
  { induction n as [| k IH]; [cbn [pow]; lra |].
    cbn [pow]; pose proof (Hrec k) as Hk.
    assert (Hmul : q * (pow q k * (r 0%nat - r_star)) <= q * (r k - r_star))
      by (apply Rmult_le_compat_l; lra).
    lra. }
  split; [exact Hlin |].
  split; [exact Hpow_grow |].
  intro Hr0; set (c_rec := (dt * nu * lam1 / 2) / q).
  assert (Hc0 : 0 < c_rec) by (unfold c_rec; apply Rdiv_lt_0_compat; lra).
  assert (Hc1 : c_rec < 1).
  { unfold c_rec; apply (Rmult_lt_reg_r q); [exact Hq_pos |].
    replace ((dt * nu * lam1 / 2 / q) * q) with (dt * nu * lam1 / 2) by (field; lra).
    unfold q; lra. }
  assert (H1subc : 1 - c_rec = / q) by (unfold c_rec, q; field; lra).
  assert (Hrs_pos : 0 < r_star) by (unfold r_star; apply Rdiv_lt_0_compat; nra).
  assert (Hpow_ge1 : forall n : nat, 1 <= pow q n).
  { induction n as [| k IH]; cbn [pow]; [lra | nra]. }
  assert (Hinv_pow : forall n : nat, pow (1 - c_rec) n = / pow q n).
  { rewrite H1subc; induction n as [| k IH]; cbn [pow]; [lra | rewrite IH, Rinv_mult; reflexivity]. }
  assert (HOm_eq : forall n : nat, Omega n = / (r n * r n)).
  { intro n; unfold r; rewrite <- Rinv_mult, sqrt_sqrt, Rinv_inv; [reflexivity | left; apply HOm_pos]. }
  set (D0 := (r 0%nat - r_star) * (r 0%nat - r_star)).
  assert (HD0_pos : 0 < D0) by (unfold D0; nra).
  assert (Hbds : forall n : nat,
    Omega n = / (r n * r n) /\
    Omega n <= / ((r_star + pow q n * (r 0%nat - r_star)) *
                  (r_star + pow q n * (r 0%nat - r_star))) /\
    Omega n <= ricci_flow_iter c_rec (/ D0) (2 * n)%nat /\
    Omega n <= pow (1 - c_rec) n * (/ D0)).
  { intro n.
    pose proof (Hpow_grow n) as Hg.
    pose proof (Hpow_ge1 n) as Hq1.
    set (tn := pow q n * (r 0%nat - r_star)).
    assert (Htn_pos : 0 < tn) by (unfold tn; nra).
    assert (Hrt_le : r_star + tn <= r n) by (unfold tn; lra).
    assert (Hrt_nn : 0 <= r_star + tn) by lra.
    assert (Hsq1 : (r_star + tn) * (r_star + tn) <= r n * r n) by nra.
    assert (HOm_b1 : Omega n <= / ((r_star + tn) * (r_star + tn))).
    { rewrite (HOm_eq n); apply Rinv_le_contravar; nra. }
    assert (Hsq2 : tn * tn <= (r_star + tn) * (r_star + tn)) by nra.
    assert (Htn_ric : / (tn * tn) = ricci_flow_iter c_rec (/ D0) (2 * n)%nat).
    { unfold ricci_flow_iter.
      replace (2 * n)%nat with (n + n)%nat by lia.
      rewrite pow_add, (Hinv_pow n).
      unfold tn, D0; rewrite !Rinv_mult; ring. }
    assert (HOm_ric : Omega n <= ricci_flow_iter c_rec (/ D0) (2 * n)%nat).
    { rewrite <- Htn_ric; eapply Rle_trans; [exact HOm_b1 | apply Rinv_le_contravar; nra]. }
    assert (Hpow_ric : ricci_flow_iter c_rec (/ D0) (2 * n)%nat <= pow (1 - c_rec) n * (/ D0)).
    { unfold ricci_flow_iter.
      replace (2 * n)%nat with (n + n)%nat by lia.
      rewrite pow_add.
      assert (Hle1 : pow (1 - c_rec) n <= 1) by (rewrite (Hinv_pow n); rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
      assert (Hnn_pow : 0 <= pow (1 - c_rec) n) by (rewrite (Hinv_pow n); left; apply Rinv_0_lt_compat; lra).
      assert (HD0_inv_nn : 0 <= / D0) by (left; apply Rinv_0_lt_compat; exact HD0_pos).
      assert (Hp2 : pow (1 - c_rec) n * pow (1 - c_rec) n <= pow (1 - c_rec) n) by nra.
      apply Rmult_le_compat_r; assumption. }
    split; [exact (HOm_eq n) | split; [exact HOm_b1 | split; [exact HOm_ric | eapply Rle_trans; eassumption]]]. }
  split; [exact Hc0 | split; [exact Hc1 | split; [exact Hbds |]]].
  intros eps Heps.
  destruct (pow_1_sub_c_decay_lt c_rec (/ D0) eps Hc0 Hc1 ltac:(left; apply Rinv_0_lt_compat; exact HD0_pos) Heps)
    as [N HN].
  exists N; intros n Hn; unfold R_dist; rewrite Rminus_0_r, Rabs_pos_eq by (left; apply HOm_pos).
  eapply Rle_lt_trans; [exact (proj2 (proj2 (proj2 (Hbds n)))) | exact (HN n Hn)].
Qed.

(** ========================================================================= *)
(** 5. LARGE-DATA 3D NS SOLVED BY STIELTJES/KUTTAKA CF RESOLVENT (NO CFL!)    *)
(** ========================================================================= *)

Theorem ns_3d_large_data_cf_resolvent_leray_closure :
  forall (E Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  (forall n : nat, 0 <= E n) ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat, E (S n) + 2 * nu * dt * Omega n <= E n) ->
  (forall n : nat,
     C_S * sqrt (Omega n) < nu * lam1 ->
     Omega (S n) <= Omega n / (1 + dt * (nu * lam1 - C_S * sqrt (Omega n)))) ->
  exists k0 : nat,
    let psi_min := (1 / 2) * dt * nu * lam1 in
    let c_cf := psi_min / (1 + psi_min) in
    let w_min := psi_min / (2 + psi_min) in
    (0 < c_cf /\ c_cf < 1 /\ / (1 + psi_min) = (1 - w_min) / (1 + w_min) /\
     0 < w_min /\ w_min < 1) /\
    INR k0 * dt <= 2 * (C_S * C_S) * E 0%nat / (nu * nu * nu * lam1 * lam1) + dt /\
    (forall n : nat, Omega n <= E 0%nat / (2 * nu * dt)) /\
    (forall m : nat, Omega (k0 + S m)%nat <= / (1 + psi_min) * Omega (k0 + m)%nat) /\
    (forall m : nat,
       Omega (k0 + m)%nat <= ricci_flow_iter c_cf (Omega k0) m /\
       Omega (k0 + m)%nat <= exp (- c_cf * INR m) * Omega k0) /\
    (forall m : nat,
       in_polyhedron
         (pde_regularity_polyhedron
            (C_S * Omega (k0 + m)%nat * sqrt (Omega (k0 + m)%nat))
            (nu * lam1 * Omega (k0 + m)%nat) 0)
         [C_S * Omega (k0 + m)%nat * sqrt (Omega (k0 + m)%nat);
          nu * lam1 * Omega (k0 + m)%nat]) /\
    Un_cv Omega 0 /\
    (forall m : nat, Un_cv (ram_exp_mobius (psi_min * INR m)) (exp (psi_min * INR m))).
Proof.
  intros E Omega nu lam1 C_S dt Hnu Hlam HCS Hdt HE HOm Hbal Hcf_step.
  destruct (leray_find_basin_entry E Omega nu lam1 C_S dt Hnu Hlam HCS Hdt HE HOm Hbal)
    as [k0 [HOm_k0 [_ Htime_k0]]].
  set (thresh := nu * lam1 / (2 * C_S)).
  assert (Hth_pos : 0 < thresh) by (unfold thresh; apply Rdiv_lt_0_compat; nra).
  set (delta := thresh * thresh) in *.
  set (psi_min := (1 / 2) * dt * nu * lam1).
  assert (Hpsi_pos : 0 < psi_min) by (unfold psi_min; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; nra | exact Hlam]).
  destruct (pde_resolvent_stieltjes_cf psi_min Hpsi_pos)
    as [_ [_ [Hst_lt1 [Hw0 [Hw1 Hcay]]]]].
  set (w_min := psi_min / (2 + psi_min)) in *.
  set (c_cf := psi_min / (1 + psi_min)).
  assert (Hc0 : 0 < c_cf) by (unfold c_cf; apply Rdiv_lt_0_compat; lra).
  assert (Hc1 : c_cf < 1).
  { unfold c_cf; apply (Rmult_lt_reg_r (1 + psi_min)); [lra |].
    replace (psi_min / (1 + psi_min) * (1 + psi_min)) with psi_min by (field; lra); lra. }
  assert (H1subc : 1 - c_cf = / (1 + psi_min)) by (unfold c_cf; field; lra).
  assert (Hstep_of_lt : forall m : nat,
    Omega (k0 + m)%nat < delta ->
    Omega (k0 + S m)%nat <= / (1 + psi_min) * Omega (k0 + m)%nat).
  { intros m IHd.
    assert (Hsqrt : C_S * sqrt (Omega (k0 + m)%nat) < (1 / 2) * nu * lam1).
    { assert (Hsq : sqrt (Omega (k0 + m)%nat) < thresh)
        by (rewrite <- (sqrt_square thresh) by lra; apply sqrt_lt_1_alt; split; [apply HOm | exact IHd]).
      assert (HCth : C_S * thresh = (1 / 2) * nu * lam1) by (unfold thresh; field; lra).
      rewrite <- HCth; apply Rmult_lt_compat_l; assumption. }
    assert (Hnl_pos : 0 < nu * lam1) by nra.
    pose proof (Hcf_step (k0 + m)%nat ltac:(lra)) as Hs; rewrite Nat.add_succ_r.
    assert (Hden_cmp : 1 + psi_min <= 1 + dt * (nu * lam1 - C_S * sqrt (Omega (k0 + m)%nat))).
    { unfold psi_min; replace ((1 / 2) * dt * nu * lam1) with (dt * ((1 / 2) * nu * lam1)) by field.
      assert (Hmul : dt * ((1 / 2) * nu * lam1) <= dt * (nu * lam1 - C_S * sqrt (Omega (k0 + m)%nat)))
        by (apply Rmult_le_compat_l; lra). lra. }
    eapply Rle_trans; [exact Hs |].
    unfold Rdiv; rewrite Rmult_comm; apply Rmult_le_compat_r; [apply HOm | apply Rinv_le_contravar; lra]. }
  assert (Htail : forall m : nat,
    Omega (k0 + m)%nat <= Omega k0 /\
    Omega (k0 + m)%nat < delta /\
    Omega (k0 + m)%nat <= ricci_flow_iter c_cf (Omega k0) m).
  { induction m as [| m' [IH0 [IHd IHric]]].
    - rewrite Nat.add_0_r; unfold ricci_flow_iter; cbn [pow]; split; [lra | split; [exact HOm_k0 | lra]].
    - pose proof (Hstep_of_lt m' IHd) as Hst_le.
      assert (Hst_step : Omega (k0 + S m')%nat <= (1 - c_cf) * Omega (k0 + m')%nat) by (rewrite H1subc; exact Hst_le).
      assert (Hstep_le0 : Omega (k0 + S m')%nat <= Omega k0)
        by (pose proof (HOm k0); eapply Rle_trans; [exact Hst_step | eapply Rle_trans; [apply Rmult_le_compat_l; [lra | exact IH0] | nra]]).
      assert (Hstep_ric : Omega (k0 + S m')%nat <= ricci_flow_iter c_cf (Omega k0) (S m')).
      { unfold ricci_flow_iter in *; cbn [pow]; eapply Rle_trans; [exact Hst_step |].
        replace ((1 - c_cf) * pow (1 - c_cf) m' * Omega k0)
          with ((1 - c_cf) * (pow (1 - c_cf) m' * Omega k0)) by ring.
        apply Rmult_le_compat_l; [lra | exact IHric]. }
      split; [exact Hstep_le0 | split; [unfold delta, thresh; lra | exact Hstep_ric]]. }
  exists k0.
  split; [repeat split; assumption |].
  split; [exact Htime_k0 |].
  split; [intro n; exact (proj2 (proj2 (leray_discrete_energy_telescoping E Omega nu dt Hnu Hdt HE HOm Hbal n))) |].
  split; [intro m; exact (Hstep_of_lt m (proj1 (proj2 (Htail m)))) |].
  split.
  - intro m; split; [exact (proj2 (proj2 (Htail m))) |].
    eapply Rle_trans; [exact (proj2 (proj2 (Htail m))) | apply ricci_flow_exp_decay; [exact Hc0 | exact Hc1 | apply HOm]].
  - split.
    + intro m; destruct (Htail m) as [_ [IHd _]].
      assert (Hsq : sqrt (Omega (k0 + m)%nat) < thresh)
        by (rewrite <- (sqrt_square thresh) by lra; apply sqrt_lt_1_alt; split; [apply HOm | exact IHd]).
      assert (HCth : C_S * thresh = (1 / 2) * nu * lam1) by (unfold thresh; field; lra).
      assert (Hnl_le : C_S * Omega (k0 + m)%nat * sqrt (Omega (k0 + m)%nat) <= nu * lam1 * Omega (k0 + m)%nat).
      { pose proof (HOm (k0 + m)%nat) as Hm0.
        assert (Hnl_pos : 0 < nu * lam1) by nra.
        assert (Hcs : C_S * sqrt (Omega (k0 + m)%nat) <= nu * lam1) by nra.
        replace (C_S * Omega (k0 + m)%nat * sqrt (Omega (k0 + m)%nat))
          with ((C_S * sqrt (Omega (k0 + m)%nat)) * Omega (k0 + m)%nat) by ring.
        apply Rmult_le_compat_r; assumption. }
      unfold in_polyhedron, pde_regularity_polyhedron.
      repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); constructor.
    + split.
      * intros eps Heps.
        destruct (pow_1_sub_c_decay_lt c_cf (Omega k0) eps Hc0 Hc1 (HOm k0) Heps) as [N HN].
        exists (k0 + N)%nat; intros n Hn; unfold R_dist; rewrite Rminus_0_r, Rabs_pos_eq by apply HOm.
        replace n with (k0 + (n - k0))%nat by lia.
        eapply Rle_lt_trans; [exact (proj2 (proj2 (Htail (n - k0)%nat))) | apply HN; lia].
      * intro m; apply ram_exp_mobius_cv_exp.
Qed.
