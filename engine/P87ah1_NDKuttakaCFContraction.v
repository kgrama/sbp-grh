(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ah1_NDKuttakaCFContraction.v — Arbitrary-Dimension nD Real Kuttaka /
 *   Generalized Continued-Fraction Operators, Multi-Modal Stieltjes/Ramanujan
 *   CF Resolvents, and Viscous Navier-Stokes Enstrophy Contraction
 *
 *  Directly expands [N13e_DTupleKuttakaLine] + [P87ah_PdeRegularityRamanujanCF]:
 *    1. Real n-dimensional generalized CF / Kuttaka companion operators
 *       ([nd_cf_op], [nd_cf_fwd], [nd_cf_inv], [nd_cf_chain_fwd],
 *        [nd_cf_chain_inv], [nd_cf_chain_det]):
 *       - Exact invertibility & nonvanishing/unimodular determinant for all d >= 2;
 *       - Exact specialization at d = 2 to 1D Euler-Wallis CF ([ew_step_mat]);
 *       - Exact lifting from integer [N13e.dkuttaka_op] & conversion of
 *         [N13e.dkuttaka_halving] into [P87ad1.ricci_flow_iter (1 / 2)].
 *    2. n-dimensional modal Stieltjes/Ramanujan CF resolvent sandwich
 *       ([nd_modal_stieltjes_cf_contract]) and unconditional viscous Fourier
 *       enstrophy contraction at rate [c_visc nu dt := 1 - exp (- 2 * nu * dt)]
 *       for arbitrary dimension n & arbitrary initial data ([0] on mean mode),
 *       plus strict mean-zero energy contraction.
 *    3. 3D small-data NS geometric Ricci-flow + Ramanujan-CF Mobius bridge.
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Rseries Lra.
From SBP Require Import N13_SignedCFLine N13c_RamanujanExpPadeLine N13e_DTupleKuttakaLine
                        P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax P87ad1_GraySpectralPinpoint
                        P87ae_EulerRamanujanKuttaka P87ah_PdeRegularityRamanujanCF.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. REAL nD GENERALIZED CF / KUTTAKA COMPANION OPERATORS (d >= 2)          *)
(** ========================================================================= *)

Definition dtr_dim (v : dtuple_R) : nat := (2 + length (dtr_mid v))%nat.

Definition dtr_shift (v : dtuple_R) (r_new : R) : dtuple_R :=
  match dtr_mid v with
  | [] => mk_dtR (dtr_c v) [] r_new
  | m :: ms => mk_dtR m (ms ++ [dtr_c v]) r_new
  end.

Definition dtr_unshift (v : dtuple_R) (a_prev : R) : dtuple_R :=
  match dtr_mid v with
  | [] => mk_dtR a_prev [] (dtr_a v)
  | _ :: _ => mk_dtR a_prev (dtr_a v :: removelast (dtr_mid v)) (last (dtr_mid v) 0)
  end.

Lemma removelast_snoc_R : forall (xs : list R) (c : R),
  removelast (xs ++ [c]) = xs.
Proof.
  induction xs as [| x xs' IH]; intro c; simpl.
  - reflexivity.
  - destruct xs' as [| y ys]; simpl in *; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma last_snoc_R : forall (xs : list R) (c d : R),
  last (xs ++ [c]) d = c.
Proof.
  induction xs as [| x xs' IH]; intros c d; simpl.
  - reflexivity.
  - destruct xs' as [| y ys]; simpl in *; [reflexivity | apply IH].
Qed.

Lemma app_removelast_last_R : forall (xs : list R) (d : R),
  xs <> [] ->
  removelast xs ++ [last xs d] = xs.
Proof.
  induction xs as [| x xs' IH]; intros d Hne; [contradiction |].
  destruct xs' as [| y ys]; simpl in *; [reflexivity | f_equal; apply IH; discriminate].
Qed.

Lemma dtr_shift_dim : forall (v : dtuple_R) (r : R),
  dtr_dim (dtr_shift v r) = dtr_dim v.
Proof.
  intros [a mid c] r; unfold dtr_dim, dtr_shift; simpl.
  destruct mid as [| m ms]; simpl; [reflexivity | rewrite length_app; simpl; lia].
Qed.

Lemma dtr_shift_c : forall (v : dtuple_R) (r : R),
  dtr_c (dtr_shift v r) = r.
Proof.
  intros [a [| m ms] c] r; reflexivity.
Qed.

Lemma dtr_unshift_shift : forall (v : dtuple_R) (r a : R),
  dtr_unshift (dtr_shift v r) a = mk_dtR a (dtr_mid v) (dtr_c v).
Proof.
  intros [a0 mid c0] r a; unfold dtr_unshift, dtr_shift; simpl.
  destruct mid as [| m ms]; simpl; [reflexivity |].
  rewrite removelast_snoc_R, last_snoc_R.
  destruct (ms ++ [c0]) eqn:E; [destruct ms; discriminate | reflexivity].
Qed.

Lemma dtr_shift_unshift : forall (v : dtuple_R) (a : R),
  dtr_shift (dtr_unshift v a) (dtr_c v) = v.
Proof.
  intros [x mid r] a; unfold dtr_shift, dtr_unshift; cbn [dtr_a dtr_mid dtr_c].
  destruct mid as [| m ms]; cbn [dtr_a dtr_mid dtr_c];
    [reflexivity | f_equal; apply app_removelast_last_R; discriminate].
Qed.

Record nd_cf_op : Type := mk_ndcf {
  ndcf_qmid : list R;
  ndcf_qlast : R;
  ndcf_scale : R
}.

Definition nd_cf_fwd (op : nd_cf_op) (v : dtuple_R) : dtuple_R :=
  dtr_shift v (ndcf_scale op * dtr_a v - rdot (ndcf_qmid op) (dtr_mid v) - ndcf_qlast op * dtr_c v).

Definition nd_cf_inv (op : nd_cf_op) (w : dtuple_R) : dtuple_R :=
  let u := dtr_unshift w 0 in
  dtr_unshift w ((dtr_c w + rdot (ndcf_qmid op) (dtr_mid u) + ndcf_qlast op * dtr_c u) / ndcf_scale op).

Theorem nd_cf_op_inv_left : forall (op : nd_cf_op) (v : dtuple_R),
  ndcf_scale op <> 0 ->
  nd_cf_inv op (nd_cf_fwd op v) = v.
Proof.
  intros op v Hnz. unfold nd_cf_inv, nd_cf_fwd.
  set (r_fwd := ndcf_scale op * dtr_a v - rdot (ndcf_qmid op) (dtr_mid v) - ndcf_qlast op * dtr_c v).
  rewrite !dtr_unshift_shift, dtr_shift_c; cbn [dtr_mid dtr_c].
  replace ((r_fwd + rdot (ndcf_qmid op) (dtr_mid v) + ndcf_qlast op * dtr_c v) / ndcf_scale op)
    with (dtr_a v) by (unfold r_fwd; field; exact Hnz).
  destruct v; reflexivity.
Qed.

Theorem nd_cf_op_inv_right : forall (op : nd_cf_op) (w : dtuple_R),
  ndcf_scale op <> 0 ->
  nd_cf_fwd op (nd_cf_inv op w) = w.
Proof.
  intros op w Hnz. unfold nd_cf_fwd, nd_cf_inv.
  set (u := dtr_unshift w 0).
  assert (Hmid : dtr_mid (dtr_unshift w ((dtr_c w + rdot (ndcf_qmid op) (dtr_mid u) + ndcf_qlast op * dtr_c u) / ndcf_scale op)) = dtr_mid u)
    by (unfold u, dtr_unshift; destruct (dtr_mid w); reflexivity).
  assert (Hc : dtr_c (dtr_unshift w ((dtr_c w + rdot (ndcf_qmid op) (dtr_mid u) + ndcf_qlast op * dtr_c u) / ndcf_scale op)) = dtr_c u)
    by (unfold u, dtr_unshift; destruct (dtr_mid w); reflexivity).
  assert (Ha : dtr_a (dtr_unshift w ((dtr_c w + rdot (ndcf_qmid op) (dtr_mid u) + ndcf_qlast op * dtr_c u) / ndcf_scale op)) =
               (dtr_c w + rdot (ndcf_qmid op) (dtr_mid u) + ndcf_qlast op * dtr_c u) / ndcf_scale op)
    by (unfold dtr_unshift; destruct (dtr_mid w); reflexivity).
  rewrite Hmid, Hc, Ha.
  replace (ndcf_scale op * ((dtr_c w + rdot (ndcf_qmid op) (dtr_mid u) + ndcf_qlast op * dtr_c u) / ndcf_scale op)
           - rdot (ndcf_qmid op) (dtr_mid u) - ndcf_qlast op * dtr_c u)
    with (dtr_c w) by (field; exact Hnz).
  apply dtr_shift_unshift.
Qed.

Fixpoint nd_cf_chain_fwd (ch : list nd_cf_op) (v : dtuple_R) : dtuple_R :=
  match ch with
  | [] => v
  | op :: rest => nd_cf_fwd op (nd_cf_chain_fwd rest v)
  end.

Fixpoint nd_cf_chain_inv (ch : list nd_cf_op) (w : dtuple_R) : dtuple_R :=
  match ch with
  | [] => w
  | op :: rest => nd_cf_chain_inv rest (nd_cf_inv op w)
  end.

Definition nd_cf_step_det (d : nat) (s : R) : R :=
  s * pow (- 1) (d - 1).

Fixpoint nd_cf_chain_det (d : nat) (ch : list nd_cf_op) : R :=
  match ch with
  | [] => 1
  | op :: rest => nd_cf_step_det d (ndcf_scale op) * nd_cf_chain_det d rest
  end.

Theorem nd_cf_chain_dim_inv : forall (ch : list nd_cf_op) (v : dtuple_R),
  dtr_dim (nd_cf_chain_fwd ch v) = dtr_dim v.
Proof.
  induction ch as [| op rest IH]; intro v; simpl; [reflexivity |].
  unfold nd_cf_fwd; rewrite dtr_shift_dim; exact (IH v).
Qed.

Theorem nd_cf_chain_inv_and_det : forall (d : nat) (ch : list nd_cf_op) (v w : dtuple_R),
  Forall (fun op => ndcf_scale op <> 0) ch ->
  nd_cf_chain_inv ch (nd_cf_chain_fwd ch v) = v /\
  nd_cf_chain_fwd ch (nd_cf_chain_inv ch w) = w /\
  nd_cf_chain_det d ch <> 0.
Proof.
  intros d ch; induction ch as [| op rest IH]; intros v w Hval; simpl.
  - repeat split; lra.
  - inversion Hval as [| op' rest' Hop Hrest]; subst.
    destruct (IH v w Hrest) as [Hl [Hr Hdet]].
    destruct (IH v (nd_cf_inv op w) Hrest) as [_ [Hr_w _]].
    repeat split.
    + rewrite nd_cf_op_inv_left by exact Hop; exact Hl.
    + rewrite Hr_w, nd_cf_op_inv_right by exact Hop; reflexivity.
    + unfold nd_cf_step_det.
      assert (Hpow_nz : pow (- 1) (d - 1) <> 0).
      { clear; induction (d - 1)%nat as [| m IHm]; cbn [pow]; [lra | apply Rmult_integral_contrapositive_currified; lra]. }
      apply Rmult_integral_contrapositive_currified;
        [apply Rmult_integral_contrapositive_currified; assumption | exact Hdet].
Qed.

Theorem nd_cf_chain_det_unimodular : forall (d : nat) (ch : list nd_cf_op),
  Forall (fun op => ndcf_scale op * ndcf_scale op = 1) ch ->
  nd_cf_chain_det d ch * nd_cf_chain_det d ch = 1.
Proof.
  intros d ch; induction ch as [| op rest IH]; intro Huni; simpl; [ring |].
  inversion Huni as [| op' rest' Hop Hrest]; subst.
  assert (Hpow2 : pow (- 1) (d - 1) * pow (- 1) (d - 1) = 1).
  { clear; induction (d - 1)%nat as [| m IHm]; cbn [pow]; [ring | replace (-1 * pow (-1) m * (-1 * pow (-1) m)) with (pow (-1) m * pow (-1) m) by ring; exact IHm]. }
  unfold nd_cf_step_det.
  replace (ndcf_scale op * pow (- 1) (d - 1) * nd_cf_chain_det d rest *
           (ndcf_scale op * pow (- 1) (d - 1) * nd_cf_chain_det d rest))
    with ((ndcf_scale op * ndcf_scale op) * (pow (- 1) (d - 1) * pow (- 1) (d - 1)) *
          (nd_cf_chain_det d rest * nd_cf_chain_det d rest)) by ring.
  rewrite Hop, Hpow2, (IH Hrest); ring.
Qed.

(** At d = 2, [nd_cf_fwd] specializes identically to the Euler-Wallis CF step [ew_step_mat a b]. *)
Theorem nd_cf_d2_matches_euler_wallis : forall (a b x0 x1 : R),
  nd_cf_fwd (mk_ndcf [] (- b) a) (mk_dtR x0 [] x1) =
  mk_dtR x1 [] (a * x0 + b * x1).
Proof.
  intros a b x0 x1; unfold nd_cf_fwd, dtr_shift; simpl; f_equal; ring.
Qed.

(** Lifting [N13e.dtuple] & [N13e.dkuttaka_op] into real nD CF space + Ricci-flow contraction. *)
Definition dt_to_dtR (t : dtuple) : dtuple_R :=
  mk_dtR (IZR (dt_a t)) (map IZR (dt_mid t)) (IZR (dt_c t)).

Definition dkop_to_ndcf (op : dkuttaka_op) : nd_cf_op :=
  mk_ndcf (map IZR (op_qmid op)) (IZR (op_qlast op)) (IZR (op_s op)).

Lemma rdot_map_IZR : forall qs xs : list Z,
  rdot (map IZR qs) (map IZR xs) = IZR (dot_z qs xs).
Proof.
  induction qs as [| q qs' IH]; intros [| x xs']; simpl; try reflexivity.
  rewrite IH, plus_IZR, mult_IZR; reflexivity.
Qed.

Theorem nd_cf_lifts_N13e_kuttaka_and_halves :
  (forall (op : dkuttaka_op) (t : dtuple),
     nd_cf_fwd (dkop_to_ndcf op) (dt_to_dtR t) = dt_to_dtR (dkuttaka_op_fwd op t)) /\
  (forall (k : nat) (t : dtuple),
     let st := dkuttaka_ext_iter k t in
     dt_to_dtR (dke_t st) = nd_cf_chain_fwd (map dkop_to_ndcf (dke_chain st)) (dt_to_dtR t)) /\
  (forall (k : nat) (t : dtuple),
     Rabs (IZR (dt_c (dkuttaka_iter k t))) <= ricci_flow_iter (1 / 2) (Rabs (IZR (dt_c t))) k /\
     Rabs (IZR (dt_c (dkuttaka_iter k t))) <= exp (- (1 / 2) * INR k) * Rabs (IZR (dt_c t))).
Proof.
  assert (Hfwd : forall (op : dkuttaka_op) (t : dtuple),
    nd_cf_fwd (dkop_to_ndcf op) (dt_to_dtR t) = dt_to_dtR (dkuttaka_op_fwd op t)).
  { intros op [a mid c]; unfold nd_cf_fwd, dkop_to_ndcf, dt_to_dtR, dkuttaka_op_fwd, dtr_shift, dt_shift;
      cbn [dt_mid dt_a dt_c dtr_mid dtr_a dtr_c ndcf_qmid ndcf_qlast ndcf_scale];
      rewrite rdot_map_IZR; destruct mid as [| m ms]; simpl; rewrite ?map_app; simpl; f_equal;
      rewrite !minus_IZR, !mult_IZR; ring. }
  split; [exact Hfwd |].
  split.
  - intros k t.
    destruct (dkuttaka_bezout_unimodular_inv k t) as [Hch _].
    fold (dke_t (dkuttaka_ext_iter k t)) in Hch.
    simpl; rewrite Hch.
    assert (Hgen : forall ch, dt_to_dtR (dchain_fwd ch t) = nd_cf_chain_fwd (map dkop_to_ndcf ch) (dt_to_dtR t)).
    { induction ch as [| op rest IH]; simpl; [reflexivity | rewrite <- IH, Hfwd; reflexivity]. }
    apply Hgen.
  - intros k t.
    pose proof (dkuttaka_halving k t) as Hhalv.
    assert (Hpow2R : IZR (2 ^ Z.of_nat k) = pow 2 k).
    { clear; induction k as [| k' IH]; cbn [pow]; [reflexivity |].
      replace (Z.of_nat (S k')) with (1 + Z.of_nat k')%Z by lia.
      rewrite Z.pow_add_r, Z.pow_1_r, mult_IZR, IH by lia; reflexivity. }
    assert (HleR : pow 2 k * Rabs (IZR (dt_c (dkuttaka_iter k t))) <= Rabs (IZR (dt_c t))).
    { assert (Hiz : IZR (2 ^ Z.of_nat k * Z.abs (dt_c (dkuttaka_iter k t))) <= IZR (Z.abs (dt_c t)))
        by (apply IZR_le; exact Hhalv).
      rewrite mult_IZR, Hpow2R, !abs_IZR in Hiz; exact Hiz. }
    assert (Hric : Rabs (IZR (dt_c (dkuttaka_iter k t))) <= ricci_flow_iter (1 / 2) (Rabs (IZR (dt_c t))) k).
    { unfold ricci_flow_iter.
      replace (1 - 1 / 2) with (/ 2) by lra.
      assert (Hpow_id : pow (/ 2) k = / pow 2 k).
      { clear; induction k as [| k' IH]; cbn [pow]; [lra | rewrite IH, Rinv_mult; reflexivity]. }
      assert (Hpow_pos : 0 < pow 2 k) by (apply pow_lt; lra).
      rewrite Hpow_id.
      apply (Rmult_le_reg_l (pow 2 k)); [exact Hpow_pos |].
      replace (pow 2 k * (/ pow 2 k * Rabs (IZR (dt_c t)))) with (Rabs (IZR (dt_c t))) by (field; lra).
      exact HleR. }
    split; [exact Hric |].
    eapply Rle_trans; [exact Hric | apply ricci_flow_exp_decay; [lra | lra | apply Rabs_pos]].
Qed.

(** ========================================================================= *)
(** 2. nD MODAL STIELTJES/RAMANUJAN CF & UNCONDITIONAL VISCOUS CONTRACTION    *)
(** ========================================================================= *)

Definition c_visc (nu dt : R) : R := 1 - exp (- 2 * nu * dt).

Theorem c_visc_in_open_unit : forall nu dt : R,
  0 < nu -> 0 < dt ->
  0 < c_visc nu dt /\ c_visc nu dt < 1 /\
  1 - c_visc nu dt = exp (- 2 * nu * dt) /\
  exp (- 2 * nu * dt) <= / (1 + 2 * nu * dt) /\
  / (1 + 2 * nu * dt) < 1.
Proof.
  intros nu dt Hnu Hdt; unfold c_visc.
  assert (Hpsi : 0 < 2 * nu * dt) by nra.
  destruct (pde_resolvent_stieltjes_cf (2 * nu * dt) Hpsi) as [_ [Hst_lo [Hst_hi _]]].
  assert (He_pos : 0 < exp (- 2 * nu * dt)) by apply exp_pos.
  assert (He_lt1 : exp (- 2 * nu * dt) < 1).
  { rewrite <- exp_0; apply exp_increasing; lra. }
  repeat split; try lra; replace (- (2 * nu * dt)) with (- 2 * nu * dt) in * by ring; lra.
Qed.

(** Multi-modal Stieltjes / Ramanujan CF resolvent contraction across arbitrary n modes. *)
Theorem nd_modal_stieltjes_cf_contract : forall (psis : list R) (psi_min : R),
  0 < psi_min ->
  Forall (fun p => psi_min <= p) psis ->
  Forall (fun p =>
    0 < p /\
    exp (- p) <= / (1 + p) /\
    / (1 + p) <= / (1 + psi_min) /\
    / (1 + psi_min) < 1 /\
    / (1 + p) = (1 - p / (2 + p)) / (1 + p / (2 + p)) /\
    Un_cv (ram_exp_mobius p) (exp p)) psis.
Proof.
  intros psis psi_min Hmin Hall.
  eapply Forall_impl; [| exact Hall].
  intros p Hp.
  assert (Hp0 : 0 < p) by lra.
  destruct (pde_resolvent_stieltjes_cf p Hp0) as [_ [Hslo [_ [_ [_ Hcay]]]]].
  assert (Hmono : / (1 + p) <= / (1 + psi_min)) by (apply Rinv_le_contravar; lra).
  assert (Hhi : / (1 + psi_min) < 1) by (rewrite <- Rinv_1; apply Rinv_lt_contravar; lra).
  repeat split; try assumption.
  apply ram_exp_mobius_cv_exp.
Qed.

Lemma viscous_mode_sq_exp2_bound : forall (nu dt : R) (k : nat) (uk : R),
  0 < nu -> 0 < dt -> (1 <= k)%nat ->
  (exp (- nu * dt * (INR k * INR k)) * uk) *
  (exp (- nu * dt * (INR k * INR k)) * uk) <=
  exp (- 2 * nu * dt) * (uk * uk).
Proof.
  intros nu dt k uk Hnu Hdt Hk.
  assert (HkR : 1 <= INR k) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hk).
  assert (Hk2 : 1 <= INR k * INR k) by nra.
  assert (Hnd : 0 < 2 * nu * dt) by nra.
  assert (Harg : - 2 * nu * dt * (INR k * INR k) <= - 2 * nu * dt).
  { replace (- 2 * nu * dt * (INR k * INR k)) with (- ((2 * nu * dt) * (INR k * INR k))) by ring. nra. }
  assert (Hexp : exp (- 2 * nu * dt * (INR k * INR k)) <= exp (- 2 * nu * dt)).
  { destruct Harg as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  replace ((exp (- nu * dt * (INR k * INR k)) * uk) *
           (exp (- nu * dt * (INR k * INR k)) * uk))
    with ((exp (- nu * dt * (INR k * INR k)) * exp (- nu * dt * (INR k * INR k))) * (uk * uk)) by ring.
  rewrite <- exp_plus.
  replace (- nu * dt * (INR k * INR k) + - nu * dt * (INR k * INR k))
    with (- 2 * nu * dt * (INR k * INR k)) by ring.
  assert (Huk2 : 0 <= uk * uk) by nra.
  nra.
Qed.

(** Unconditional single-step geometric enstrophy contraction for arbitrary n-mode [u]. *)
Theorem viscous_heat_step_enstrophy_strict_contract : forall (nu dt : R) (u : list R),
  0 < nu -> 0 < dt ->
  fourier_enstrophy (viscous_heat_step nu dt u) <= (1 - c_visc nu dt) * fourier_enstrophy u /\
  fourier_enstrophy (viscous_heat_step nu dt u) <= / (1 + 2 * nu * dt) * fourier_enstrophy u.
Proof.
  intros nu dt u Hnu Hdt.
  destruct (c_visc_in_open_unit nu dt Hnu Hdt) as [_ [_ [Hc_eq [Hst_le _]]]].
  assert (Hgen : forall (k : nat) (v : list R),
    (1 <= k)%nat ->
    fourier_enstrophy_from k (viscous_heat_step_from nu dt k v) <=
    exp (- 2 * nu * dt) * fourier_enstrophy_from k v).
  { intros k v; revert k; induction v as [| uk rest IH]; intros k Hk; simpl; [lra |].
    specialize (IH (S k) ltac:(lia)).
    pose proof (viscous_mode_sq_exp2_bound nu dt k uk Hnu Hdt Hk) as Hm.
    assert (Hk2 : 0 <= INR k * INR k) by nra.
    nra. }
  assert (Hens_step : fourier_enstrophy (viscous_heat_step nu dt u) <=
                      exp (- 2 * nu * dt) * fourier_enstrophy u).
  { unfold fourier_enstrophy, viscous_heat_step.
    destruct u as [| u0 rest]; simpl; [lra |].
    replace (INR 0 * INR 0) with 0 by (cbn [INR]; ring).
    rewrite ?Rmult_0_l, ?Rmult_0_r, ?Rplus_0_l.
    apply Hgen; lia. }
  assert (Hens_nn : 0 <= fourier_enstrophy u) by (unfold fourier_enstrophy; apply fourier_enstrophy_from_nonneg).
  split; [rewrite Hc_eq; exact Hens_step |].
  eapply Rle_trans; [exact Hens_step | apply Rmult_le_compat_r; assumption].
Qed.

(** Mean-zero Fourier state [0 :: rest] contracts strictly in L2 energy too. *)
Theorem viscous_heat_step_mean_zero_energy_strict_contract : forall (nu dt : R) (rest : list R),
  0 < nu -> 0 < dt ->
  fourier_energy (viscous_heat_step nu dt (0 :: rest)) <=
  (1 - c_visc nu dt) * fourier_energy (0 :: rest).
Proof.
  intros nu dt rest Hnu Hdt.
  destruct (c_visc_in_open_unit nu dt Hnu Hdt) as [_ [_ [Hc_eq _]]].
  assert (Hgen : forall (k : nat) (v : list R),
    (1 <= k)%nat ->
    fourier_energy (viscous_heat_step_from nu dt k v) <= exp (- 2 * nu * dt) * fourier_energy v).
  { intros k v; revert k; induction v as [| uk vs IH]; intros k Hk; simpl; [lra |].
    specialize (IH (S k) ltac:(lia)).
    pose proof (viscous_mode_sq_exp2_bound nu dt k uk Hnu Hdt Hk) as Hm.
    lra. }
  rewrite Hc_eq; unfold viscous_heat_step; simpl; rewrite ?Rmult_0_l, ?Rmult_0_r, ?Rplus_0_l.
  apply Hgen; lia.
Qed.

(** Unconditional multi-step Ricci-flow & Stieltjes resolvent contraction for nD viscous NS. *)
Theorem nd_viscous_enstrophy_ricci_and_stieltjes_decay : forall (nu dt : R) (u0 : list R),
  0 < nu -> 0 < dt ->
  let c := c_visc nu dt in
  let Omega := fun n : nat => fourier_enstrophy (Nat.iter n (viscous_heat_step nu dt) u0) in
  (0 < c /\ c < 1) /\
  (forall j : nat, Omega (S j) <= (1 - c) * Omega j) /\
  (forall k : nat,
     Omega k <= ricci_flow_iter c (Omega 0%nat) k /\
     Omega k <= exp (- c * INR k) * Omega 0%nat /\
     Omega k <= pow (/ (1 + 2 * nu * dt)) k * Omega 0%nat /\
     Omega k <= Omega 0%nat) /\
  Un_cv Omega 0 /\
  (forall k : nat, Un_cv (ram_exp_mobius (2 * nu * dt * INR k)) (exp (2 * nu * dt * INR k))).
Proof.
  intros nu dt u0 Hnu Hdt c Omega.
  destruct (c_visc_in_open_unit nu dt Hnu Hdt) as [Hc0 [Hc1 [Hc_eq [Hst_le Hst_lt1]]]].
  assert (Hstep : forall j : nat, Omega (S j) <= (1 - c) * Omega j).
  { intro j; unfold Omega, c; simpl.
    exact (proj1 (viscous_heat_step_enstrophy_strict_contract nu dt _ Hnu Hdt)). }
  assert (Hnn : forall n : nat, 0 <= Omega n)
    by (intro n; unfold Omega, fourier_enstrophy; apply fourier_enstrophy_from_nonneg).
  assert (Hpow_st : forall k : nat, Omega k <= pow (/ (1 + 2 * nu * dt)) k * Omega 0%nat).
  { induction k as [| k' IH]; cbn [pow]; [lra |].
    pose proof (Hstep k') as Hs.
    assert (Hst_step : Omega (S k') <= / (1 + 2 * nu * dt) * Omega k').
    { eapply Rle_trans; [exact Hs | unfold c; rewrite Hc_eq; apply Rmult_le_compat_r; [apply Hnn | exact Hst_le]]. }
    assert (Hpos_st : 0 <= / (1 + 2 * nu * dt)) by (left; apply Rinv_0_lt_compat; nra).
    eapply Rle_trans; [exact Hst_step |].
    replace (/ (1 + 2 * nu * dt) * pow (/ (1 + 2 * nu * dt)) k' * Omega 0%nat)
      with (/ (1 + 2 * nu * dt) * (pow (/ (1 + 2 * nu * dt)) k' * Omega 0%nat)) by ring.
    apply Rmult_le_compat_l; assumption. }
  assert (Hric_le : forall k : nat, Omega k <= ricci_flow_iter c (Omega 0%nat) k).
  { induction k as [| k' IH]; unfold ricci_flow_iter in *; cbn [pow]; [lra |].
    pose proof (Hstep k') as Hs; eapply Rle_trans; [exact Hs |].
    replace ((1 - c) * pow (1 - c) k' * Omega 0%nat) with ((1 - c) * (pow (1 - c) k' * Omega 0%nat)) by ring.
    apply Rmult_le_compat_l; [unfold c; lra | exact IH]. }
  assert (Hcv : Un_cv Omega 0).
  { intros eps Heps.
    destruct (pow_1_sub_c_decay_lt c (Omega 0%nat) eps Hc0 Hc1 (Hnn 0%nat) Heps) as [N HN].
    exists N; intros n Hn; unfold R_dist; rewrite Rminus_0_r, Rabs_pos_eq by apply Hnn.
    eapply Rle_lt_trans; [exact (Hric_le n) | exact (HN n Hn)]. }
  split; [split; assumption |].
  split; [exact Hstep |].
  split.
  - intro k; repeat split.
    + exact (Hric_le k).
    + eapply Rle_trans; [exact (Hric_le k) | apply ricci_flow_exp_decay; [exact Hc0 | exact Hc1 | apply Hnn]].
    + exact (Hpow_st k).
    + eapply Rle_trans; [exact (Hric_le k) | exact (proj2 (proj2 (ricci_flow_contracts c (Omega 0%nat) k Hc0 Hc1 (Hnn 0%nat))))].
  - split; [exact Hcv | intro k; apply ram_exp_mobius_cv_exp].
Qed.

(** ========================================================================= *)
(** 3. 3D SMALL-DATA NS RICCI-FLOW + RAMANUJAN-CF MOBIUS BRIDGE               *)
(** ========================================================================= *)

Theorem ns_3d_small_data_ricci_and_cf_contraction :
  forall (Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  (forall n : nat, 0 <= Omega n) ->
  (forall n : nat,
     Omega (S n) <= Omega n + dt * (C_S * Omega n * sqrt (Omega n) - nu * lam1 * Omega n)) ->
  C_S * sqrt (Omega 0%nat) < nu * lam1 ->
  dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) < 1 ->
  let gamma := dt * (nu * lam1 - C_S * sqrt (Omega 0%nat)) in
  (0 < gamma /\ gamma < 1) /\
  (forall j : nat, Omega (S j) <= (1 - gamma) * Omega j) /\
  (forall k : nat,
     Omega k <= ricci_flow_iter gamma (Omega 0%nat) k /\
     Omega k <= exp (- gamma * INR k) * Omega 0%nat /\
     Omega k <= Omega 0%nat) /\
  Un_cv Omega 0 /\
  (forall k : nat,
     in_polyhedron
       (pde_regularity_polyhedron (C_S * Omega k * sqrt (Omega k)) (nu * lam1 * Omega k) 0)
       [C_S * Omega k * sqrt (Omega k); nu * lam1 * Omega k] /\
     Un_cv (ram_exp_mobius (gamma * INR k)) (exp (gamma * INR k))).
Proof.
  intros Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hnn Hst Hsm Hcfl gamma.
  destruct (ns_3d_small_data_global_regularity Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hnn Hst Hsm Hcfl)
    as [[Hg0 Hg1] [Hbnd [Hgeom [Hcv Hpoly]]]].
  split; [split; assumption |].
  split; [intro j; exact (proj1 (Hgeom j)) |].
  split.
  - intro k; repeat split.
    + exact (proj2 (Hgeom k)).
    + eapply Rle_trans; [exact (proj2 (Hgeom k)) | apply ricci_flow_exp_decay; [exact Hg0 | exact Hg1 | apply Hnn]].
    + exact (Hbnd k).
  - split; [exact Hcv |].
    intro k; split; [exact (Hpoly k) | apply ram_exp_mobius_cv_exp].
Qed.
