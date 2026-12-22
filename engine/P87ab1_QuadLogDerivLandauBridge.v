(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ab1_QuadLogDerivLandauBridge.v — Landau Half-Plane Polar Zero-Free
 *   Bridge & Polar Radial Log-Derivative Direct Zero-Blocking
 *   (Sections 2–3 of P87ab1_QuadLogDerivLandau)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra RiemannInt.
From SBP Require Import N07_ComplexLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85n_PrimeRemainderAbel P87l_LandauCylinderCriterion
                        P87q_PolarLogDerivPole.

Open Scope R_scope.

(** ========================================================================= *)
(** 2. STEP 5: LANDAU HALF-PLANE CONVERGENCE & POLAR ZERO-FREE BRIDGE         *)
(** ========================================================================= *)

(** Upgrades [P85n_PrimeRemainderAbel.prime_remainder_tail] via
    [P87l_LandauCylinderCriterion.landau_nonneg_converges_of_real_bound] to
    full complex half-plane convergence with uniform modulus bound [<= M]. *)
Theorem prime_remainder_tail_landau_converges :
  forall d q phi_q c_q C0 eps sg0 M sg theta,
  (forall n, (1 <= n)%nat ->
     prime_remainder d q n phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR n))) ->
  (forall K,
     fst (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (sg0, 0) K) <= M) ->
  sg0 <= sg ->
  exists L : C,
    c_lim (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (sg, theta)) L /\
    c_abs L <= M.
Proof.
  intros d q phi_q c_q C0 eps sg0 M sg theta Hrem Hbd Hsg.
  apply (landau_nonneg_converges_of_real_bound
           (prime_remainder_tail d q phi_q c_q C0 eps) sg0 M sg theta).
  - intros n Hn. apply prime_remainder_tail_nonneg, Hrem; exact Hn.
  - exact Hbd.
  - exact Hsg.
Qed.

(** End-to-end Step 4 + Step 5 bridge:
    combining the [P85n] Landau half-plane bound [c_abs L <= M] on [sg0 <= u]
    with [P87q_PolarLogDerivPole] guarantees that any differentiable polar
    path [(rho, theta)] whose real log-derivative [rho'] is bounded by [M]
    on [(a, b]] (with [sg0 <= a < b]) is uniformly bounded away from
    [cyl_zero] and cannot approach a zero as [u -> a+]. *)
Theorem prime_remainder_landau_blocks_polar_zero :
  forall d q phi_q c_q C0 eps sg0 M (rho theta rho' : R -> R) a b,
  (forall n, (1 <= n)%nat ->
     prime_remainder d q n phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR n))) ->
  (forall K,
     fst (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (sg0, 0) K) <= M) ->
  0 <= M -> sg0 <= a -> a < b ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (rho' u)) ->
  (forall u, a < u <= b -> rho' u <= M) ->
  (forall u th, a < u <= b ->
     exists L : C,
       c_lim (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (u, th)) L /\
       c_abs L <= M) /\
  (forall u, a < u <= b ->
     0 < exp (rho b - M * (b - a)) /\
     exp (rho b - M * (b - a)) <= c_abs (cyl_decode (cyl_finite (rho u) (theta u)))) /\
  ~ (forall e, 0 < e -> exists u, a < u <= b /\ c_abs (cyl_decode (cyl_finite (rho u) (theta u))) < e).
Proof.
  intros d q phi_q c_q C0 eps sg0 M rho theta rho' a b Hrem Hbd HM Hsg0 Hab Hder Hrho.
  split.
  - intros u th Hu.
    apply (prime_remainder_tail_landau_converges d q phi_q c_q C0 eps sg0 M u th Hrem Hbd).
    lra.
  - split.
    + intros u Hu.
      exact (polar_bounded_log_deriv_no_zero rho theta rho' a b M Hab HM Hder Hrho u Hu).
    + intros Hto0.
      apply (polar_zero_forces_log_deriv_pole rho theta rho' a b Hab Hder Hto0 M).
      exact Hrho.
Qed.

(** Link 4a End-to-End Mirror-Sentinel Mellin Bound -> Polar Zero-Freeness:
    on any interval [(a, b]] staying strictly to the right of the sentinel [0]
    and the decay pole [eps - 1/2], the explicit pole envelope
      [M_pole := Rabs c_q / a + / (Rabs phi_q * a * a) + Rabs C0 / (a + 1/2 - eps)]
    uniformly bounds [I_sum(u)] for every [u in (a, b]] and directly feeds
    [P87q_PolarLogDerivPole] to block zeros of any polar path with [rho' u <= I_sum u]. *)
Theorem prime_remainder_mellin_mirror_pole_blocks_zero :
  forall (P_sum : R -> R) phi_q c_q C0 eps (I_tail : R -> R)
         (rho theta rho' : R -> R) a b,
  0 < a -> a < b -> eps - 1 / 2 < a -> phi_q <> 0 ->
  let P_tail := fun t => C0 * exp ((eps - 1 / 2) * ln t) - (P_sum t - ln t / phi_q - c_q) in
  (forall t, 1 <= t -> 0 <= P_tail t) ->
  (forall u, a < u <= b ->
     forall B, 1 <= B -> inhabited (Riemann_integrable (fun t => P_sum t * exp ((- u - 1) * ln t)) 1 B)) ->
  (forall u, a < u <= b ->
     improper_int_1_inf (fun t => P_tail t * exp ((- u - 1) * ln t)) (I_tail u)) ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (rho' u)) ->
  (forall u, a < u <= b ->
     rho' u <= c_q / u + / (phi_q * u * u) + C0 / (u + 1 / 2 - eps) - I_tail u) ->
  let M_pole := Rabs c_q / a + / (Rabs phi_q * a * a) + Rabs C0 / (a + 1 / 2 - eps) in
  0 <= M_pole /\
  (forall u, a < u <= b ->
     0 < exp (rho b - M_pole * (b - a)) /\
     exp (rho b - M_pole * (b - a)) <= c_abs (cyl_decode (cyl_finite (rho u) (theta u)))) /\
  ~ (forall e, 0 < e -> exists u, a < u <= b /\ c_abs (cyl_decode (cyl_finite (rho u) (theta u))) < e).
Proof.
  intros P_sum phi_q c_q C0 eps I_tail rho theta rho' a b
         Ha Hab Hmir Hphi P_tail Hnn Hri Hint Hder Hrho M_pole.
  assert (Hphi_pos : 0 < Rabs phi_q) by (apply Rabs_pos_lt; exact Hphi).
  assert (Ha2 : 0 < a * a) by nra.
  assert (Hma : 0 < a + 1 / 2 - eps) by lra.
  assert (HM_nn : 0 <= M_pole).
  { unfold M_pole, Rdiv.
    pose proof (Rabs_pos c_q); pose proof (Rabs_pos C0).
    assert (H1 : 0 <= Rabs c_q * / a) by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact Ha]).
    assert (H2 : 0 <= / (Rabs phi_q * a * a)) by (left; apply Rinv_0_lt_compat; nra).
    assert (H3 : 0 <= Rabs C0 * / (a + 1 / 2 - eps)) by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact Hma]).
    lra. }
  assert (Hrho_bd : forall u, a < u <= b -> rho' u <= M_pole).
  { intros u Hu.
    assert (Hu0 : 0 < u) by lra.
    assert (Hum : eps - 1 / 2 < u) by lra.
    destruct (mellin_prime_remainder_pole_split P_sum phi_q c_q C0 eps u (I_tail u)
                Hu0 Hum Hphi Hnn (Hri u Hu) (Hint u Hu)) as [_ Hsplit].
    pose proof (Hrho u Hu) as Hru.
    assert (H1 : c_q / u <= Rabs c_q / a).
    { unfold Rdiv.
      eapply Rle_trans; [apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hu0 | apply Rle_abs] |].
      apply Rmult_le_compat_l; [apply Rabs_pos | apply Rinv_le_contravar; lra]. }
    assert (H2 : / (phi_q * u * u) <= / (Rabs phi_q * a * a)).
    { eapply Rle_trans; [apply Rle_abs |].
      rewrite Rabs_inv, !Rabs_mult, (Rabs_pos_eq u) by lra.
      assert (Huu : a * a <= u * u) by nra.
      assert (Hle_den : Rabs phi_q * a * a <= Rabs phi_q * u * u) by nra.
      apply Rinv_le_contravar; [nra | exact Hle_den]. }
    assert (H3 : C0 / (u + 1 / 2 - eps) <= Rabs C0 / (a + 1 / 2 - eps)).
    { unfold Rdiv.
      eapply Rle_trans; [apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | apply Rle_abs] |].
      apply Rmult_le_compat_l; [apply Rabs_pos | apply Rinv_le_contravar; lra]. }
    unfold M_pole. lra. }
  split; [exact HM_nn | split].
  - intros u Hu.
    exact (polar_bounded_log_deriv_no_zero rho theta rho' a b M_pole Hab HM_nn Hder Hrho_bd u Hu).
  - intros Hto0.
    apply (polar_zero_forces_log_deriv_pole rho theta rho' a b Hab Hder Hto0 M_pole).
    exact Hrho_bd.
Qed.

(** ========================================================================= *)
(** 3. LINK 4b: POLAR RADIAL LOG-DERIVATIVE [d/du ln|L| = Re(L'/L)] &         *)
(**             DIRECT ZERO-BLOCKING FOR DIRICHLET SERIES (eta / L(s, chi))   *)
(** ========================================================================= *)

Lemma c_norm2_pos_of_neq_zero : forall z : C,
  z <> c_zero -> 0 < c_norm2 z.
Proof.
  intros [x y] Hnz. unfold c_norm2; cbn [fst snd].
  pose proof (Rle_0_sqr x); pose proof (Rle_0_sqr y); unfold Rsqr in *.
  destruct (Req_dec (x * x + y * y) 0) as [Heq0 | Hpos]; [| lra].
  exfalso. apply Hnz. unfold c_zero.
  apply injective_projections; cbn [fst snd]; nra.
Qed.

Lemma ln_c_abs_eq_half_ln_norm2 : forall z : C,
  z <> c_zero ->
  ln (c_abs z) = / 2 * ln (c_norm2 z).
Proof.
  intros z Hnz.
  pose proof (c_norm2_pos_of_neq_zero z Hnz) as Hpos.
  unfold c_abs.
  assert (Hsq : 0 < sqrt (c_norm2 z)) by (apply sqrt_lt_R0; exact Hpos).
  assert (H2 : ln (sqrt (c_norm2 z)) + ln (sqrt (c_norm2 z)) = ln (c_norm2 z)).
  { rewrite <- ln_mult by exact Hsq. rewrite sqrt_sqrt by lra. reflexivity. }
  lra.
Qed.

(** Exact polar radial log-derivative without branch cuts:
    for any differentiable complex path [L : R -> C] with [L u <> c_zero],
      [d/du (ln (c_abs (L u))) = fst (c_mul (L' u) (c_inv (L u))) = Re(L'(u)/L(u))]. *)
Theorem complex_nonzero_polar_rho_deriv :
  forall (L : R -> C) u dL,
  L u <> c_zero ->
  derivable_pt_lim (fun v => fst (L v)) u (fst dL) ->
  derivable_pt_lim (fun v => snd (L v)) u (snd dL) ->
  derivable_pt_lim (fun v => ln (c_abs (L v))) u (fst (c_mul dL (c_inv (L u)))).
Proof.
  intros L u dL Hnz Hdre Hdim.
  pose proof (c_norm2_pos_of_neq_zero (L u) Hnz) as Hn2_pos.
  assert (Hsq_re : derivable_pt_lim (fun v => fst (L v) * fst (L v)) u
                     (fst dL * fst (L u) + fst (L u) * fst dL))
    by (exact (derivable_pt_lim_mult (fun v => fst (L v)) (fun v => fst (L v)) u (fst dL) (fst dL) Hdre Hdre)).
  assert (Hsq_im : derivable_pt_lim (fun v => snd (L v) * snd (L v)) u
                     (snd dL * snd (L u) + snd (L u) * snd dL))
    by (exact (derivable_pt_lim_mult (fun v => snd (L v)) (fun v => snd (L v)) u (snd dL) (snd dL) Hdim Hdim)).
  assert (Hn2_der : derivable_pt_lim (fun v => c_norm2 (L v)) u
                      (2 * (fst dL * fst (L u) + snd dL * snd (L u)))).
  { assert (Hp := derivable_pt_lim_plus _ _ u _ _ Hsq_re Hsq_im).
    intros eps Heps. destruct (Hp eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
    unfold c_norm2.
    replace (2 * (fst dL * fst (L u) + snd dL * snd (L u)))
      with ((fst dL * fst (L u) + fst (L u) * fst dL) + (snd dL * snd (L u) + snd (L u) * snd dL)) by ring.
    apply Hd; assumption. }
  assert (Hln_n2 : derivable_pt_lim (fun v => ln (c_norm2 (L v))) u
                     (/ c_norm2 (L u) * (2 * (fst dL * fst (L u) + snd dL * snd (L u)))))
    by (exact (derivable_pt_lim_comp (fun v => c_norm2 (L v)) ln u
                 (2 * (fst dL * fst (L u) + snd dL * snd (L u))) (/ c_norm2 (L u))
                 Hn2_der (derivable_pt_lim_ln (c_norm2 (L u)) Hn2_pos))).
  assert (Hhalf : derivable_pt_lim (fun v => / 2 * ln (c_norm2 (L v))) u
                    (/ 2 * (/ c_norm2 (L u) * (2 * (fst dL * fst (L u) + snd dL * snd (L u))))))
    by (apply derivable_pt_lim_scal; exact Hln_n2).
  assert (Hval_eq :
    / 2 * (/ c_norm2 (L u) * (2 * (fst dL * fst (L u) + snd dL * snd (L u)))) =
    fst (c_mul dL (c_inv (L u)))).
  { unfold c_norm2 in Hn2_pos. destruct (L u) as [x y], dL as [dx dy];
      unfold c_mul, c_inv, c_norm2; cbn [fst snd] in *.
    field; lra. }
  rewrite Hval_eq in Hhalf.
  (* Continuity of c_norm2 (L v) at u ensures L (u + h) <> c_zero for small h *)
  assert (Hn2_cont : continuity_pt (fun v => c_norm2 (L v)) u).
  { apply derivable_continuous_pt. exists (2 * (fst dL * fst (L u) + snd dL * snd (L u))). exact Hn2_der. }
  intros eps Heps.
  destruct (Hhalf eps Heps) as [[d1 Hd1] Hh1].
  destruct (Hn2_cont (c_norm2 (L u) / 2) ltac:(lra)) as [d2 [Hd2 Hc2]].
  set (d := Rmin d1 d2).
  assert (Hd : 0 < d) by (unfold d; apply Rmin_glb_lt; assumption).
  exists (mkposreal d Hd). intros h Hh Hhd. simpl in Hhd.
  assert (Hhd1 : Rabs h < d1) by (unfold d in Hhd; pose proof (Rmin_l d1 d2); lra).
  assert (Hhd2 : Rabs h < d2) by (unfold d in Hhd; pose proof (Rmin_r d1 d2); lra).
  assert (Hnz_uh : L (u + h) <> c_zero).
  { intros H0.
    assert (Hdist : Rabs (c_norm2 (L (u + h)) - c_norm2 (L u)) < c_norm2 (L u) / 2).
    { apply Hc2. split; [split; [exact I | lra] | simpl; unfold R_dist; replace (u + h - u) with h by ring; exact Hhd2]. }
    rewrite H0 in Hdist.
    replace (c_norm2 c_zero) with 0 in Hdist by (unfold c_norm2, c_zero; cbn [fst snd]; ring).
    replace (0 - c_norm2 (L u)) with (- c_norm2 (L u)) in Hdist by ring.
    rewrite Rabs_Ropp, Rabs_pos_eq in Hdist by lra. lra. }
  rewrite (ln_c_abs_eq_half_ln_norm2 (L (u + h)) Hnz_uh), (ln_c_abs_eq_half_ln_norm2 (L u) Hnz).
  apply Hh1; assumption.
Qed.

(** Link 4b End-to-End Theorem:
    for ANY Dirichlet series [L(u, t)] (such as [eta_partial] or
    [dirichlet_L_partial (qleg_cyl d)]) whose derived series converges uniformly
    on [[a, b']] ([a < b < b']) and which is non-vanishing on [(a, b]] with
    bounded real log-derivative [Re(L'(u)/L(u)) <= M] ([0 <= M]):
      1. [0 < exp (ln (c_abs (L b)) - M * (b - a)) <= c_abs (L u)] for all [u in (a, b]];
      2. If [L] is continuous at [a], then [L a <> c_zero]! *)
Theorem dirichlet_horiz_deriv_blocks_zero :
  forall (a_coeff : nat -> C) (L L' : R -> C) a b b' t M,
  a < b -> b < b' -> 0 <= M ->
  (forall u, a <= u <= b' -> c_lim (dirichlet_partial a_coeff (u, t)) (L u)) ->
  (forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
     forall u, a <= u <= b' ->
       Rabs (fst (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N) - fst (L' u)) < eps /\
       Rabs (snd (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N) - snd (L' u)) < eps) ->
  (forall u, a < u <= b -> continuity_pt (fun v => fst (L' v)) u /\ continuity_pt (fun v => snd (L' v)) u) ->
  (forall u, a < u <= b -> L u <> c_zero) ->
  (forall u, a < u <= b -> fst (c_mul (L' u) (c_inv (L u))) <= M) ->
  (forall u, a < u <= b ->
     0 < exp (ln (c_abs (L b)) - M * (b - a)) /\
     exp (ln (c_abs (L b)) - M * (b - a)) <= c_abs (L u)) /\
  (continuity_pt (fun v => fst (L v)) a ->
   continuity_pt (fun v => snd (L v)) a ->
   L a <> c_zero).
Proof.
  intros a_coeff L L' a b b' t M Hab Hbb' HM Hcv Hucv Hcont' Hnz Hbd.
  set (rho := fun u => ln (c_abs (L u))).
  set (drho := fun u => fst (c_mul (L' u) (c_inv (L u)))).
  assert (Hrho_der : forall u, a < u <= b -> derivable_pt_lim rho u (drho u)).
  { intros u Hu.
    destruct (dirichlet_uniform_horiz_deriv a_coeff L L' a b' u t ltac:(lra) ltac:(lra) Hcv Hucv
                (proj1 (Hcont' u Hu)) (proj2 (Hcont' u Hu))) as [Hre Him].
    exact (complex_nonzero_polar_rho_deriv L u (L' u) (Hnz u Hu) Hre Him). }
  assert (Hlower : forall u, a < u <= b ->
    0 < exp (rho b - M * (b - a)) /\ exp (rho b - M * (b - a)) <= c_abs (L u)).
  { intros u Hu.
    pose proof (polar_bounded_log_deriv_no_zero rho (fun _ => 0) drho a b M Hab HM Hrho_der Hbd u Hu) as [Hpos Hle].
    split; [exact Hpos |].
    change (cyl_decode (cyl_finite (rho u) 0)) with (c_exp_cyl (rho u) 0) in Hle.
    rewrite c_exp_cyl_abs in Hle.
    unfold rho in Hle.
    assert (Habs_pos : 0 < c_abs (L u))
      by (unfold c_abs; apply sqrt_lt_R0, c_norm2_pos_of_neq_zero, Hnz; exact Hu).
    rewrite exp_ln in Hle by exact Habs_pos.
    exact Hle. }
  split; [exact Hlower |].
  intros Hcre Hcim Ha0.
  set (lb := exp (rho b - M * (b - a))).
  assert (Hlb : 0 < lb) by (unfold lb; apply exp_pos).
  destruct (Hcre (lb / 3) ltac:(lra)) as [d1 [Hd1 Hc1]].
  destruct (Hcim (lb / 3) ltac:(lra)) as [d2 [Hd2 Hc2]].
  set (u := a + Rmin (b - a) (Rmin d1 d2 / 2)).
  assert (Hu : a < u <= b).
  { unfold u.
    pose proof (Rmin_l (b - a) (Rmin d1 d2 / 2)).
    pose proof (Rmin_r (b - a) (Rmin d1 d2 / 2)).
    assert (Hpos : 0 < Rmin (b - a) (Rmin d1 d2 / 2))
      by (apply Rmin_glb_lt; [lra | assert (0 < Rmin d1 d2) by (apply Rmin_glb_lt; lra); lra]).
    lra. }
  assert (Hdu1 : Rabs (u - a) < d1).
  { unfold u. replace (a + Rmin (b - a) (Rmin d1 d2 / 2) - a) with (Rmin (b - a) (Rmin d1 d2 / 2)) by ring.
    pose proof (Rmin_r (b - a) (Rmin d1 d2 / 2)).
    pose proof (Rmin_l d1 d2).
    assert (Hpos : 0 < Rmin (b - a) (Rmin d1 d2 / 2))
      by (apply Rmin_glb_lt; [lra | assert (0 < Rmin d1 d2) by (apply Rmin_glb_lt; lra); lra]).
    rewrite Rabs_pos_eq by lra. lra. }
  assert (Hdu2 : Rabs (u - a) < d2).
  { unfold u. replace (a + Rmin (b - a) (Rmin d1 d2 / 2) - a) with (Rmin (b - a) (Rmin d1 d2 / 2)) by ring.
    pose proof (Rmin_r (b - a) (Rmin d1 d2 / 2)).
    pose proof (Rmin_r d1 d2).
    assert (Hpos : 0 < Rmin (b - a) (Rmin d1 d2 / 2))
      by (apply Rmin_glb_lt; [lra | assert (0 < Rmin d1 d2) by (apply Rmin_glb_lt; lra); lra]).
    rewrite Rabs_pos_eq by lra. lra. }
  assert (Hau : a <> u) by lra.
  assert (H1 : Rabs (fst (L u)) < lb / 3).
  { pose proof (Hc1 u (conj (conj I Hau) Hdu1)) as H.
    simpl in H; unfold R_dist in H; rewrite Ha0 in H; unfold c_zero in H; cbn [fst] in H; rewrite Rminus_0_r in H; exact H. }
  assert (H2 : Rabs (snd (L u)) < lb / 3).
  { pose proof (Hc2 u (conj (conj I Hau) Hdu2)) as H.
    simpl in H; unfold R_dist in H; rewrite Ha0 in H; unfold c_zero in H; cbn [snd] in H; rewrite Rminus_0_r in H; exact H. }
  pose proof (c_abs_le_re_im (L u)) as Htri.
  pose proof (proj2 (Hlower u Hu)) as Hge.
  unfold lb in *; lra.
Qed.
