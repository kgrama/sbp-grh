(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85n3_DirichletHorizDeriv.v — Horizontal-Ray Termwise & Uniform
 *   Differentiability of Complex Dirichlet Series (Link 4b of Gap 4)
 *
 *  Decomposed differentiability module of [P85n_PrimeRemainderAbel] (zero P87+
 *  imports, zero [vm_compute], zero [Admitted], zero custom [Axiom]).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp MVT.
From SBP Require Import N05_ContinuousLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet.

Open Scope R_scope.

(** ========================================================================= *)
(** 5. LINK 4b: HORIZONTAL-RAY DIFFERENTIABILITY OF DIRICHLET SERIES          *)
(** ========================================================================= *)

(** Exact horizontal-ray derivative of each Dirichlet term [n^(-(u, t))]:
    [d/du (n^(-(u, t))) = (- ln n) * n^(-(u, t))]. *)
Theorem nat_cpow_neg_horiz_deriv : forall n sg t,
  derivable_pt_lim (fun u => fst (nat_cpow_neg n (u, t))) sg
                   (- ln (INR n) * fst (nat_cpow_neg n (sg, t))) /\
  derivable_pt_lim (fun u => snd (nat_cpow_neg n (u, t))) sg
                   (- ln (INR n) * snd (nat_cpow_neg n (sg, t))).
Proof.
  intros n sg t.
  assert (Hre_eq : forall u, fst (nat_cpow_neg n (u, t)) = exp (- u * ln (INR n)) * cos (- t * ln (INR n))).
  { intros u. unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst].
    exact (proj1 (ccx_0_1_eval (- u * ln (INR n)) (- t * ln (INR n)))). }
  assert (Him_eq : forall u, snd (nat_cpow_neg n (u, t)) = exp (- u * ln (INR n)) * sin (- t * ln (INR n))).
  { intros u. unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [snd].
    exact (proj2 (ccx_0_1_eval (- u * ln (INR n)) (- t * ln (INR n)))). }
  assert (Hlin : derivable_pt_lim (fun u => - u * ln (INR n)) sg (- ln (INR n))).
  { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
    replace ((- (sg + h) * ln (INR n) - - sg * ln (INR n)) / h - - ln (INR n)) with 0 by (field; exact Hh).
    rewrite Rabs_R0; exact Heps. }
  assert (Hexp : derivable_pt_lim (fun u => exp (- u * ln (INR n))) sg
                   (exp (- sg * ln (INR n)) * (- ln (INR n))))
    by (exact (derivable_pt_lim_comp (fun u => - u * ln (INR n)) exp sg
                 (- ln (INR n)) (exp (- sg * ln (INR n))) Hlin (derivable_pt_lim_exp _))).
  split.
  - intros eps Heps.
    assert (Hsc := derivable_pt_lim_scal (fun u => exp (- u * ln (INR n))) (cos (- t * ln (INR n)))
                     sg (exp (- sg * ln (INR n)) * (- ln (INR n))) Hexp).
    destruct (Hsc eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
    rewrite !Hre_eq.
    replace ((exp (- (sg + h) * ln (INR n)) * cos (- t * ln (INR n)) -
              exp (- sg * ln (INR n)) * cos (- t * ln (INR n))) / h -
             - ln (INR n) * (exp (- sg * ln (INR n)) * cos (- t * ln (INR n))))
      with ((cos (- t * ln (INR n)) * exp (- (sg + h) * ln (INR n)) -
             cos (- t * ln (INR n)) * exp (- sg * ln (INR n))) / h -
            cos (- t * ln (INR n)) * (exp (- sg * ln (INR n)) * - ln (INR n)))
      by (field; exact Hh).
    apply Hd; assumption.
  - intros eps Heps.
    assert (Hsc := derivable_pt_lim_scal (fun u => exp (- u * ln (INR n))) (sin (- t * ln (INR n)))
                     sg (exp (- sg * ln (INR n)) * (- ln (INR n))) Hexp).
    destruct (Hsc eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
    rewrite !Him_eq.
    replace ((exp (- (sg + h) * ln (INR n)) * sin (- t * ln (INR n)) -
              exp (- sg * ln (INR n)) * sin (- t * ln (INR n))) / h -
             - ln (INR n) * (exp (- sg * ln (INR n)) * sin (- t * ln (INR n))))
      with ((sin (- t * ln (INR n)) * exp (- (sg + h) * ln (INR n)) -
             sin (- t * ln (INR n)) * exp (- sg * ln (INR n))) / h -
            sin (- t * ln (INR n)) * (exp (- sg * ln (INR n)) * - ln (INR n)))
      by (field; exact Hh).
    apply Hd; assumption.
Qed.

(** Exact horizontal-ray derivative of any finite Dirichlet partial sum. *)
Theorem dirichlet_partial_horiz_deriv : forall (a : nat -> C) sg t N,
  derivable_pt_lim (fun u => fst (dirichlet_partial a (u, t) N)) sg
                   (fst (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a n)) (sg, t) N)) /\
  derivable_pt_lim (fun u => snd (dirichlet_partial a (u, t) N)) sg
                   (snd (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a n)) (sg, t) N)).
Proof.
  intros a sg t N. induction N as [| k [IHre IHim]].
  - unfold dirichlet_partial, c_sum_from1; cbn [c_sum]; unfold c_zero; cbn [fst snd].
    split; apply derivable_pt_lim_const.
  - unfold dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
    destruct (nat_cpow_neg_horiz_deriv (S k) sg t) as [Hdre Hdim].
    destruct (a (S k)) as [ar ai] eqn:Ha.
    assert (Hterm_re :
      derivable_pt_lim (fun u => fst (c_mul (a (S k)) (nat_cpow_neg (S k) (u, t)))) sg
                       (fst (c_mul (c_mul (- ln (INR (S k)), 0) (a (S k))) (nat_cpow_neg (S k) (sg, t))))).
    { rewrite Ha.
      assert (H1 := derivable_pt_lim_scal _ ar sg _ Hdre).
      assert (H2 := derivable_pt_lim_scal _ ai sg _ Hdim).
      assert (Hsub := derivable_pt_lim_minus _ _ sg _ _ H1 H2).
      intros eps Heps. destruct (Hsub eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
      unfold c_mul; cbn [fst snd].
      replace (((ar * fst (nat_cpow_neg (S k) (sg + h, t)) - ai * snd (nat_cpow_neg (S k) (sg + h, t))) -
                (ar * fst (nat_cpow_neg (S k) (sg, t)) - ai * snd (nat_cpow_neg (S k) (sg, t)))) / h -
               ((- ln (INR (S k)) * ar - 0 * ai) * fst (nat_cpow_neg (S k) (sg, t)) -
                (- ln (INR (S k)) * ai + 0 * ar) * snd (nat_cpow_neg (S k) (sg, t))))
        with (((ar * fst (nat_cpow_neg (S k) (sg + h, t)) - ai * snd (nat_cpow_neg (S k) (sg + h, t))) -
               (ar * fst (nat_cpow_neg (S k) (sg, t)) - ai * snd (nat_cpow_neg (S k) (sg, t)))) / h -
              (ar * (- ln (INR (S k)) * fst (nat_cpow_neg (S k) (sg, t))) -
               ai * (- ln (INR (S k)) * snd (nat_cpow_neg (S k) (sg, t)))))
        by (field; exact Hh).
      apply Hd; assumption. }
    assert (Hterm_im :
      derivable_pt_lim (fun u => snd (c_mul (a (S k)) (nat_cpow_neg (S k) (u, t)))) sg
                       (snd (c_mul (c_mul (- ln (INR (S k)), 0) (a (S k))) (nat_cpow_neg (S k) (sg, t))))).
    { rewrite Ha.
      assert (H1 := derivable_pt_lim_scal _ ar sg _ Hdim).
      assert (H2 := derivable_pt_lim_scal _ ai sg _ Hdre).
      assert (Hadd := derivable_pt_lim_plus _ _ sg _ _ H1 H2).
      intros eps Heps. destruct (Hadd eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
      unfold c_mul; cbn [fst snd].
      replace (((ar * snd (nat_cpow_neg (S k) (sg + h, t)) + ai * fst (nat_cpow_neg (S k) (sg + h, t))) -
                (ar * snd (nat_cpow_neg (S k) (sg, t)) + ai * fst (nat_cpow_neg (S k) (sg, t)))) / h -
               ((- ln (INR (S k)) * ar - 0 * ai) * snd (nat_cpow_neg (S k) (sg, t)) +
                (- ln (INR (S k)) * ai + 0 * ar) * fst (nat_cpow_neg (S k) (sg, t))))
        with (((ar * snd (nat_cpow_neg (S k) (sg + h, t)) + ai * fst (nat_cpow_neg (S k) (sg + h, t))) -
               (ar * snd (nat_cpow_neg (S k) (sg, t)) + ai * fst (nat_cpow_neg (S k) (sg, t)))) / h -
              (ar * (- ln (INR (S k)) * snd (nat_cpow_neg (S k) (sg, t))) +
               ai * (- ln (INR (S k)) * fst (nat_cpow_neg (S k) (sg, t)))))
        by (field; exact Hh).
      apply Hd; assumption. }
    split.
    + rewrite <- Ha; unfold c_add; cbn [fst].
      exact (derivable_pt_lim_plus _ _ sg _ _ IHre Hterm_re).
    + rewrite <- Ha; unfold c_add; cbn [snd].
      exact (derivable_pt_lim_plus _ _ sg _ _ IHim Hterm_im).
Qed.

(** Term-by-term differentiation theorem via MVT on [[a, b]]:
    pointwise convergence [fn N u -> f u] + uniform convergence of derivatives
    [gn N u -> g u] on [[a, b]] + continuity of [g] at interior point [x]
    imply [derivable_pt_lim f x (g x)]. *)
Theorem uniform_seq_derivable_pt_lim :
  forall (fn gn : nat -> R -> R) (f g : R -> R) a b x,
  a < x -> x < b ->
  (forall N u, a <= u <= b -> derivable_pt_lim (fn N) u (gn N u)) ->
  (forall u, a <= u <= b -> Un_cv (fun N => fn N u) (f u)) ->
  (forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
     forall u, a <= u <= b -> Rabs (gn N u - g u) < eps) ->
  continuity_pt g x ->
  derivable_pt_lim f x (g x).
Proof.
  intros fn gn f g a b x Hax Hxb Hder Hcv_f Hucv_g Hcont_g eps Heps.
  destruct (Hucv_g (eps / 4) ltac:(lra)) as [N0 HN0].
  destruct (Hcont_g (eps / 4) ltac:(lra)) as [d0 [Hd0 Hg_cont]].
  set (d := Rmin (Rmin (x - a) (b - x)) d0).
  assert (Hd : 0 < d).
  { unfold d. apply Rmin_glb_lt; [apply Rmin_glb_lt; lra | exact Hd0]. }
  exists (mkposreal d Hd). intros h Hh Hhd. simpl in Hhd.
  assert (Hh_ab : a <= x + h <= b).
  { unfold d in Hhd.
    pose proof (Rmin_l (Rmin (x - a) (b - x)) d0).
    pose proof (Rmin_l (x - a) (b - x)).
    pose proof (Rmin_r (x - a) (b - x)).
    destruct (Rabs_def2 _ _ Hhd); lra. }
  assert (Hh_d0 : Rabs h < d0).
  { unfold d in Hhd. pose proof (Rmin_r (Rmin (x - a) (b - x)) d0). lra. }
  (* Step 1: for all N >= N0, |(fn N (x+h) - fn N x)/h - (fn N0 (x+h) - fn N0 x)/h| <= eps / 2 *)
  assert (Hdiff_N : forall N, (N0 <= N)%nat ->
    Rabs ((fn N (x + h) - fn N x) / h - (fn N0 (x + h) - fn N0 x) / h) <= eps / 2).
  { intros N HN.
    assert (Hsub_der : forall u, a <= u <= b ->
      derivable_pt_lim (fun v => fn N v - fn N0 v) u (gn N u - gn N0 u))
      by (intros u Hu; apply derivable_pt_lim_minus; apply Hder; exact Hu).
    destruct (Rtotal_order h 0) as [Hlt | [H0 | Hgt]]; [| contradiction |].
    - destruct (MVT_cor2 (fun v => fn N v - fn N0 v) (fun v => gn N v - gn N0 v) (x + h) x
                  ltac:(lra) (fun c Hc => Hsub_der c ltac:(lra))) as [c [Hmc [Hc1 Hc2]]].
      replace ((fn N (x + h) - fn N x) / h - (fn N0 (x + h) - fn N0 x) / h)
        with (gn N c - gn N0 c).
      + pose proof (HN0 N HN c ltac:(lra)) as H1.
        pose proof (HN0 N0 (le_n N0) c ltac:(lra)) as H2.
        replace (gn N c - gn N0 c) with ((gn N c - g c) + - (gn N0 c - g c)) by ring.
        eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
      + assert (Hmc' : fn N x - fn N0 x - (fn N (x + h) - fn N0 (x + h)) = (gn N c - gn N0 c) * (- h))
          by (replace (x - (x + h)) with (- h) in Hmc by ring; exact Hmc).
        apply Rmult_eq_reg_r with (r := h); [| exact Hh].
        field_simplify; [| exact Hh]. lra.
    - destruct (MVT_cor2 (fun v => fn N v - fn N0 v) (fun v => gn N v - gn N0 v) x (x + h)
                  ltac:(lra) (fun c Hc => Hsub_der c ltac:(lra))) as [c [Hmc [Hc1 Hc2]]].
      replace ((fn N (x + h) - fn N x) / h - (fn N0 (x + h) - fn N0 x) / h)
        with (gn N c - gn N0 c).
      + pose proof (HN0 N HN c ltac:(lra)) as H1.
        pose proof (HN0 N0 (le_n N0) c ltac:(lra)) as H2.
        replace (gn N c - gn N0 c) with ((gn N c - g c) + - (gn N0 c - g c)) by ring.
        eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
      + assert (Hmc' : fn N (x + h) - fn N0 (x + h) - (fn N x - fn N0 x) = (gn N c - gn N0 c) * h)
          by (replace (x + h - x) with h in Hmc by ring; exact Hmc).
        apply Rmult_eq_reg_r with (r := h); [| exact Hh].
        field_simplify; [| exact Hh]. lra. }
  (* Step 2: pass to the limit N -> infty *)
  assert (Hlim_bound : Rabs ((f (x + h) - f x) / h - (fn N0 (x + h) - fn N0 x) / h) <= eps / 2).
  { destruct (Rle_lt_dec (Rabs ((f (x + h) - f x) / h - (fn N0 (x + h) - fn N0 x) / h)) (eps / 2))
      as [Hle | Hgt]; [exact Hle | exfalso].
    set (eta := (Rabs ((f (x + h) - f x) / h - (fn N0 (x + h) - fn N0 x) / h) - eps / 2) / 2).
    assert (Heta : 0 < eta) by (unfold eta; lra).
    assert (Habs_h : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh).
    destruct (Hcv_f (x + h) Hh_ab (eta * Rabs h / 2) ltac:(nra)) as [N1 HN1].
    destruct (Hcv_f x ltac:(lra) (eta * Rabs h / 2) ltac:(nra)) as [N2 HN2].
    set (N := Nat.max N0 (Nat.max N1 N2)).
    pose proof (Hdiff_N N ltac:(unfold N; lia)) as Hdn.
    pose proof (HN1 N ltac:(unfold N; lia)) as H1.
    pose proof (HN2 N ltac:(unfold N; lia)) as H2.
    unfold R_dist in H1, H2.
    assert (Hquot : Rabs ((f (x + h) - f x) / h - (fn N (x + h) - fn N x) / h) < eta).
    { replace ((f (x + h) - f x) / h - (fn N (x + h) - fn N x) / h)
        with (((f (x + h) - fn N (x + h)) + - (f x - fn N x)) / h) by (field; exact Hh).
      unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
      assert (Hnum : Rabs ((f (x + h) - fn N (x + h)) + - (f x - fn N x)) < eta * Rabs h).
      { eapply Rle_lt_trans; [apply Rabs_triang |].
        rewrite Rabs_Ropp, Rabs_minus_sym with (x := f (x + h)), Rabs_minus_sym with (x := f x).
        lra. }
      apply Rmult_lt_reg_r with (r := Rabs h); [exact Habs_h |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; exact Hnum. }
    assert (Htri : Rabs ((f (x + h) - f x) / h - (fn N0 (x + h) - fn N0 x) / h) <=
                   Rabs ((f (x + h) - f x) / h - (fn N (x + h) - fn N x) / h) +
                   Rabs ((fn N (x + h) - fn N x) / h - (fn N0 (x + h) - fn N0 x) / h)).
    { replace ((f (x + h) - f x) / h - (fn N0 (x + h) - fn N0 x) / h)
        with (((f (x + h) - f x) / h - (fn N (x + h) - fn N x) / h) +
              ((fn N (x + h) - fn N x) / h - (fn N0 (x + h) - fn N0 x) / h)) by ring.
      apply Rabs_triang. }
    unfold eta in *; lra. }
  (* Step 3: bound |(fn N0 (x+h) - fn N0 x)/h - g x| < eps / 2 via MVT on fn N0 *)
  assert (HN0_bound : Rabs ((fn N0 (x + h) - fn N0 x) / h - g x) < eps / 2).
  { destruct (Rtotal_order h 0) as [Hlt | [H0 | Hgt]]; [| contradiction |].
    - destruct (MVT_cor2 (fn N0) (gn N0) (x + h) x ltac:(lra) (fun c Hc => Hder N0 c ltac:(lra)))
        as [c [Hmc [Hc1 Hc2]]].
      assert (Heq : (fn N0 (x + h) - fn N0 x) / h = gn N0 c).
      { assert (Hmc' : fn N0 x - fn N0 (x + h) = gn N0 c * (- h))
          by (replace (x - (x + h)) with (- h) in Hmc by ring; exact Hmc).
        apply Rmult_eq_reg_r with (r := h); [| exact Hh].
        field_simplify; [| exact Hh]. lra. }
      rewrite Heq.
      pose proof (HN0 N0 (le_n N0) c ltac:(lra)) as H1.
      assert (Hgc : Rabs (g c - g x) < eps / 4).
      { destruct (Req_dec c x) as [-> | Hcx].
        - unfold Rminus; rewrite Rplus_opp_r, Rabs_R0; lra.
        - apply Hg_cont. split; [split; [exact I | lra] | unfold R_dist; destruct (Rabs_def2 _ _ Hh_d0); apply Rabs_def1; lra]. }
      replace (gn N0 c - g x) with ((gn N0 c - g c) + (g c - g x)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | lra].
    - destruct (MVT_cor2 (fn N0) (gn N0) x (x + h) ltac:(lra) (fun c Hc => Hder N0 c ltac:(lra)))
        as [c [Hmc [Hc1 Hc2]]].
      assert (Heq : (fn N0 (x + h) - fn N0 x) / h = gn N0 c).
      { assert (Hmc' : fn N0 (x + h) - fn N0 x = gn N0 c * h)
          by (replace (x + h - x) with h in Hmc by ring; exact Hmc).
        apply Rmult_eq_reg_r with (r := h); [| exact Hh].
        field_simplify; [| exact Hh]. lra. }
      rewrite Heq.
      pose proof (HN0 N0 (le_n N0) c ltac:(lra)) as H1.
      assert (Hgc : Rabs (g c - g x) < eps / 4).
      { destruct (Req_dec c x) as [-> | Hcx].
        - unfold Rminus; rewrite Rplus_opp_r, Rabs_R0; lra.
        - apply Hg_cont. split; [split; [exact I | lra] | unfold R_dist; destruct (Rabs_def2 _ _ Hh_d0); apply Rabs_def1; lra]. }
      replace (gn N0 c - g x) with ((gn N0 c - g c) + (g c - g x)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | lra]. }
  replace ((f (x + h) - f x) / h - g x)
    with (((f (x + h) - f x) / h - (fn N0 (x + h) - fn N0 x) / h) +
          ((fn N0 (x + h) - fn N0 x) / h - g x)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang | lra].
Qed.

(** Horizontal-ray differentiability of any Dirichlet series [L(u, t)] whose
    derived partial sums converge uniformly on [[a, b]] to a continuous limit
    [L'(u, t)]. *)
Theorem dirichlet_uniform_horiz_deriv :
  forall (a_coeff : nat -> C) (L L' : R -> C) a b x t,
  a < x -> x < b ->
  (forall u, a <= u <= b -> c_lim (dirichlet_partial a_coeff (u, t)) (L u)) ->
  (forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
     forall u, a <= u <= b ->
       Rabs (fst (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N) - fst (L' u)) < eps /\
       Rabs (snd (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N) - snd (L' u)) < eps) ->
  continuity_pt (fun u => fst (L' u)) x ->
  continuity_pt (fun u => snd (L' u)) x ->
  derivable_pt_lim (fun u => fst (L u)) x (fst (L' x)) /\
  derivable_pt_lim (fun u => snd (L u)) x (snd (L' x)).
Proof.
  intros a_coeff L L' a b x t Hax Hxb Hcv Hucv Hcre Hcim.
  split.
  - apply (uniform_seq_derivable_pt_lim
             (fun N u => fst (dirichlet_partial a_coeff (u, t) N))
             (fun N u => fst (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N))
             (fun u => fst (L u)) (fun u => fst (L' u)) a b x Hax Hxb).
    + intros N u _; exact (proj1 (dirichlet_partial_horiz_deriv a_coeff u t N)).
    + intros u Hu; exact (proj1 (Hcv u Hu)).
    + intros eps Heps; destruct (Hucv eps Heps) as [N0 HN0]; exists N0; intros N HN u Hu; exact (proj1 (HN0 N HN u Hu)).
    + exact Hcre.
  - apply (uniform_seq_derivable_pt_lim
             (fun N u => snd (dirichlet_partial a_coeff (u, t) N))
             (fun N u => snd (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N))
             (fun u => snd (L u)) (fun u => snd (L' u)) a b x Hax Hxb).
    + intros N u _; exact (proj2 (dirichlet_partial_horiz_deriv a_coeff u t N)).
    + intros u Hu; exact (proj2 (Hcv u Hu)).
    + intros eps Heps; destruct (Hucv eps Heps) as [N0 HN0]; exists N0; intros N HN u Hu; exact (proj2 (HN0 N HN u Hu)).
    + exact Hcim.
Qed.

