(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N25_LogDerivRayLine.v — Pure 1D Unconditional Abel-Ray & Gronwall Barrier Line.
 *
 *  Unconditional 1D real/complex-ray number line bridging Chebyshev/partial-sum
 *  decay ([N09_RadialDecayLine] + [N15_VonMangoldtLine]) and the 1D virtual mirror
 *  line ([N05_ContinuousLine]) without ANY higher P* imports:
 *    1. Exact 1D Abel summation ([abel_sum_parts_R]) and conditional-free
 *       Abel-ray convergence ([abel_ray_converges_of_partial_decay]) with
 *       explicit modulus ceiling [Rabs L <= C0 * sg * S_p].
 *    2. Unconditional 1D Complex-Ray Gronwall Zero-Barrier
 *       ([ray_gronwall_lower_bound] & [ray_linear_ode_no_zero_from_endpoint]):
 *       propagates non-vanishing from a SINGLE endpoint [b] back across the
 *       entire interval [[a, b]] whenever [Lr' = -(Vr*Lr - Vi*Li)],
 *       [Li' = -(Vr*Li + Vi*Lr)], and [-M <= Vr], removing any prior
 *       non-vanishing assumption on [[a, b)].
 *    3. Unconditional 1D mirror collapse ([ray_mirror_forces_critical_line]).
 *    4. Unconditional Chebyshev-Von Mangoldt Abel ray
 *       ([von_mangoldt_abel_ray_unconditional]) via [N15.chebyshev_psi_upper].
 *
 *  Pure 1D N-series layer: ZERO P* imports, zero [vm_compute], zero [Admitted],
 *  zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N15_VonMangoldtLine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. EXACT 1D ABEL SUMMATION & UNCONDITIONAL RADIAL RAY CONVERGENCE         *)
(** ========================================================================= *)

Theorem abel_sum_parts_R : forall (a w : nat -> R) (N : nat),
  Rsum_nat (fun k => a k * w k) N =
  Rsum_nat a N * w N -
  Rsum_nat (fun k => Rsum_nat a (S k) * (w (S k) - w k)) N.
Proof.
  intros a w. induction N as [| k IH]; cbn [Rsum_nat].
  - ring.
  - rewrite IH. cbn [Rsum_nat]. ring.
Qed.

Lemma radial_decay_diff_bound : forall sg k,
  0 < sg ->
  0 <= radial_decay sg k - radial_decay sg (S k) /\
  radial_decay sg k - radial_decay sg (S k) <= sg * radial_decay (sg + 1) k.
Proof.
  intros sg k Hsg.
  assert (Hk0 : 0 < INR (S k)) by (apply lt_0_INR; lia).
  assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hlt : INR (S k) < INR (S (S k))) by (apply lt_INR; lia).
  assert (Hder : forall x, INR (S k) <= x <= INR (S (S k)) ->
    derivable_pt_lim (fun u => exp (- sg * ln u)) x (exp (- sg * ln x) * (- sg * / x))).
  { intros x Hx.
    apply (derivable_pt_lim_comp (fun u => - sg * ln u) exp x);
      [apply derivable_pt_lim_scal, derivable_pt_lim_ln; lra | apply derivable_pt_lim_exp]. }
  destruct (MVT_cor2 (fun u => exp (- sg * ln u))
              (fun u => exp (- sg * ln u) * (- sg * / u))
              (INR (S k)) (INR (S (S k))) Hlt Hder)
    as [c [Hdiff [Hc1 Hc2]]].
  unfold radial_decay.
  assert (Heq : exp (- sg * ln (INR (S k))) - exp (- sg * ln (INR (S (S k)))) =
                sg * (exp (- sg * ln c) / c)).
  { replace (INR (S (S k)) - INR (S k)) with 1 in Hdiff by (rewrite !S_INR; ring).
    rewrite Rmult_1_r in Hdiff.
    replace (exp (- sg * ln (INR (S k))) - exp (- sg * ln (INR (S (S k)))))
      with (- (exp (- sg * ln (INR (S (S k)))) - exp (- sg * ln (INR (S k))))) by ring.
    rewrite Hdiff. unfold Rdiv. ring. }
  rewrite Heq.
  assert (Hc_pos : 0 < c) by lra.
  assert (Hstep : exp (- sg * ln c) / c <= exp (- (sg + 1) * ln (INR (S k))))
    by (apply radial_decay_step_bound; lra).
  assert (Hq_pos : 0 <= exp (- sg * ln c) / c)
    by (unfold Rdiv; apply Rmult_le_pos; [left; apply exp_pos | left; apply Rinv_0_lt_compat; exact Hc_pos]).
  split; nra.
Qed.

Theorem abel_ray_converges_of_partial_decay : forall (a : nat -> R) C0 alpha sg,
  0 <= C0 -> 0 < sg -> alpha < sg ->
  (forall N, (1 <= N)%nat -> Rabs (Rsum_nat a N) <= C0 * exp (alpha * ln (INR N))) ->
  exists L S_p : R,
    Un_cv (Rsum_nat (fun k => a k * radial_decay sg k)) L /\
    Un_cv (Rsum_nat (radial_decay (1 + sg - alpha))) S_p /\
    Rabs L <= C0 * sg * S_p.
Proof.
  intros a C0 alpha sg HC0 Hsg Hal Ha.
  assert (Hgt1 : 1 < 1 + sg - alpha) by lra.
  destruct (pseries_converges_gt_1 (1 + sg - alpha) Hgt1) as [S_p HS_p].
  set (w := radial_decay sg).
  set (diff_term := fun k => - (Rsum_nat a (S k) * (w (S k) - w k))).
  assert (Hdom : forall k, Rabs (diff_term k) <= (C0 * sg) * radial_decay (1 + sg - alpha) k).
  { intros k. unfold diff_term. rewrite Rabs_Ropp, Rabs_mult.
    pose proof (Ha (S k) ltac:(lia)) as Hak.
    destruct (radial_decay_diff_bound sg k Hsg) as [Hd_nn Hd_le].
    assert (Hdiff_abs : Rabs (w (S k) - w k) <= sg * radial_decay (sg + 1) k).
    { unfold w. rewrite <- Rabs_Ropp.
      replace (- (radial_decay sg (S k) - radial_decay sg k))
        with (radial_decay sg k - radial_decay sg (S k)) by ring.
      rewrite Rabs_pos_eq by exact Hd_nn. exact Hd_le. }
    assert (Hprod_le : Rabs (Rsum_nat a (S k)) * Rabs (w (S k) - w k) <=
                       (C0 * exp (alpha * ln (INR (S k)))) * (sg * radial_decay (sg + 1) k))
      by (apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Hak | exact Hdiff_abs]).
    replace ((C0 * exp (alpha * ln (INR (S k)))) * (sg * radial_decay (sg + 1) k))
      with ((C0 * sg) * radial_decay (1 + sg - alpha) k) in Hprod_le.
    - exact Hprod_le.
    - unfold radial_decay.
      replace ((C0 * sg) * exp (- (1 + sg - alpha) * ln (INR (S k))))
        with ((C0 * sg) * (exp (alpha * ln (INR (S k))) * exp (- (sg + 1) * ln (INR (S k))))).
      + ring.
      + rewrite <- exp_plus. f_equal. f_equal. ring. }
  destruct (Rsum_nat_converges_of_pseries_dom diff_term (C0 * sg) (1 + sg - alpha)
              ltac:(nra) Hgt1 Hdom) as [L HL].
  assert (Hbd_cv : Un_cv (fun N => Rsum_nat a N * w N) 0).
  { pose proof (radial_decay_cv_0 (sg - alpha) ltac:(lra)) as Hrad0.
    intros eps Heps.
    destruct (Hrad0 (eps / (C0 + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N0 HN0].
    exists (S N0). intros [| n] Hn; [lia |].
    unfold R_dist. rewrite Rminus_0_r, Rabs_mult.
    pose proof (Ha (S n) ltac:(lia)) as Han.
    assert (Hw_le : Rabs (w (S n)) <= radial_decay sg n).
    { unfold w, radial_decay. rewrite Rabs_pos_eq by (left; apply exp_pos).
      assert (Hln : ln (INR (S n)) <= ln (INR (S (S n))))
        by (left; apply ln_increasing; [apply lt_0_INR; lia | apply lt_INR; lia]).
      destruct (Rle_lt_or_eq_dec _ _ (ltac:(nra) : - sg * ln (INR (S (S n))) <= - sg * ln (INR (S n))))
        as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    assert (Hmul_le : Rabs (Rsum_nat a (S n)) * Rabs (w (S n)) <=
                      C0 * radial_decay (sg - alpha) n).
    { eapply Rle_trans; [apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Han | exact Hw_le] |].
      unfold radial_decay. rewrite Rmult_assoc, <- exp_plus.
      replace (alpha * ln (INR (S n)) + - sg * ln (INR (S n)))
        with (- (sg - alpha) * ln (INR (S n))) by ring.
      lra. }
    pose proof (HN0 n ltac:(lia)) as Hn0. unfold R_dist in Hn0.
    rewrite Rminus_0_r, Rabs_pos_eq in Hn0 by apply radial_decay_nonneg.
    apply Rle_lt_trans with (C0 * (eps / (C0 + 1))).
    { eapply Rle_trans; [exact Hmul_le |]. apply Rmult_le_compat_l; [exact HC0 | left; exact Hn0]. }
    apply (Rmult_lt_reg_r (C0 + 1)); [lra |].
    replace (C0 * (eps / (C0 + 1)) * (C0 + 1)) with (C0 * eps) by (field; lra).
    nra. }
  assert (Hsum_eq : forall N,
    Rsum_nat (fun k => a k * w k) N = Rsum_nat a N * w N + Rsum_nat diff_term N).
  { intro N. rewrite abel_sum_parts_R.
    assert (Hopp : - Rsum_nat (fun k => Rsum_nat a (S k) * (w (S k) - w k)) N =
                   Rsum_nat diff_term N).
    { induction N as [| k IH].
      - cbn [Rsum_nat]; ring.
      - replace (Rsum_nat (fun k0 => Rsum_nat a (S k0) * (w (S k0) - w k0)) (S k))
          with (Rsum_nat (fun k0 => Rsum_nat a (S k0) * (w (S k0) - w k0)) k +
                Rsum_nat a (S k) * (w (S k) - w k)) by reflexivity.
        replace (Rsum_nat diff_term (S k))
          with (Rsum_nat diff_term k + diff_term k) by reflexivity.
        rewrite <- IH. unfold diff_term. ring. }
    lra. }
  assert (Hmain_cv : Un_cv (Rsum_nat (fun k => a k * w k)) L).
  { intros eps Heps.
    destruct (Hbd_cv (eps / 2) ltac:(lra)) as [N1 HN1].
    destruct (HL (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2). intros n Hn.
    rewrite Hsum_eq.
    unfold R_dist in *.
    pose proof (HN1 n ltac:(lia)) as H1. rewrite Rminus_0_r in H1.
    pose proof (HN2 n ltac:(lia)) as H2.
    replace (Rsum_nat a n * w n + Rsum_nat diff_term n - L)
      with (Rsum_nat a n * w n + (Rsum_nat diff_term n - L)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | lra]. }
  assert (HL_bd : Rabs L <= C0 * sg * S_p).
  { destruct (Rle_lt_dec (Rabs L) (C0 * sg * S_p)) as [Hle | Hgt]; [exact Hle | exfalso].
    set (gap := Rabs L - C0 * sg * S_p).
    assert (Hgap : 0 < gap) by (unfold gap; lra).
    destruct (HL (gap / 2) ltac:(lra)) as [N1 HN1].
    destruct (HS_p (gap / (2 * (C0 * sg + 1)))
                ltac:(apply Rdiv_lt_0_compat; nra)) as [N2 HN2].
    set (n := Nat.max N1 N2).
    pose proof (HN1 n ltac:(unfold n; lia)) as H1.
    pose proof (HN2 n ltac:(unfold n; lia)) as H2.
    unfold R_dist in H1, H2. apply Rabs_def2 in H1; apply Rabs_def2 in H2.
    assert (Htri_all : forall m, Rabs (Rsum_nat diff_term m) <= (C0 * sg) * Rsum_nat (radial_decay (1 + sg - alpha)) m).
    { intro m. induction m as [| k IH]; cbn [Rsum_nat]; [rewrite Rabs_R0; lra |].
      eapply Rle_trans; [apply Rabs_triang | pose proof (Hdom k); lra]. }
    pose proof (Htri_all n) as Htri.
    assert (Habs_diff : Rabs L - Rabs (Rsum_nat diff_term n) <= Rabs (Rsum_nat diff_term n - L)).
    { pose proof (Rabs_triang_inv L (Rsum_nat diff_term n)) as Hti.
      rewrite <- Rabs_Ropp with (x := L - Rsum_nat diff_term n) in Hti.
      replace (- (L - Rsum_nat diff_term n)) with (Rsum_nat diff_term n - L) in Hti by ring; lra. }
    assert (Habs_1 : Rabs (Rsum_nat diff_term n - L) < gap / 2) by (apply Rabs_def1; lra).
    assert (Hsp_mul : (C0 * sg) * (Rsum_nat (radial_decay (1 + sg - alpha)) n - S_p) < gap / 2).
    { assert (Hpos_c : 0 <= C0 * sg) by nra.
      assert (Hlt_r : Rsum_nat (radial_decay (1 + sg - alpha)) n - S_p < gap / (2 * (C0 * sg + 1))) by lra.
      assert (Hm : (C0 * sg) * (Rsum_nat (radial_decay (1 + sg - alpha)) n - S_p) <=
                   (C0 * sg) * (gap / (2 * (C0 * sg + 1)))) by nra.
      assert (Hcmp : (C0 * sg) * (gap / (2 * (C0 * sg + 1))) < gap / 2).
      { apply (Rmult_lt_reg_r (2 * (C0 * sg + 1))); [nra |].
        replace ((C0 * sg) * (gap / (2 * (C0 * sg + 1))) * (2 * (C0 * sg + 1)))
          with ((C0 * sg) * gap) by (field; nra).
        replace (gap / 2 * (2 * (C0 * sg + 1)))
          with ((C0 * sg + 1) * gap) by (field; nra).
        nra. }
      lra. }
    unfold gap in *; lra. }
  exists L, S_p. repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 2. UNCONDITIONAL 1D COMPLEX-RAY GRONWALL ZERO-BARRIER (NO PRIOR NZ HYP)   *)
(** ========================================================================= *)

Definition ray_norm2 (Lr Li : R -> R) (u : R) : R :=
  Lr u * Lr u + Li u * Li u.

Definition ray_energy (Lr Li : R -> R) (M u : R) : R :=
  ray_norm2 Lr Li u * exp (- 2 * M * u).

Lemma ray_energy_deriv : forall Lr Li Lr' Li' M u,
  derivable_pt_lim Lr u (Lr' u) ->
  derivable_pt_lim Li u (Li' u) ->
  derivable_pt_lim (ray_energy Lr Li M) u
    (2 * (Lr u * Lr' u + Li u * Li' u - M * ray_norm2 Lr Li u) * exp (- 2 * M * u)).
Proof.
  intros Lr Li Lr' Li' M u Hdr Hdi.
  assert (Hnr : derivable_pt_lim (fun t => Lr t * Lr t) u (Lr' u * Lr u + Lr u * Lr' u))
    by (apply derivable_pt_lim_mult; assumption).
  assert (Hni : derivable_pt_lim (fun t => Li t * Li t) u (Li' u * Li u + Li u * Li' u))
    by (apply derivable_pt_lim_mult; assumption).
  assert (Hn2 : derivable_pt_lim (ray_norm2 Lr Li) u
                  ((Lr' u * Lr u + Lr u * Lr' u) + (Li' u * Li u + Li u * Li' u)))
    by (unfold ray_norm2; apply derivable_pt_lim_plus; assumption).
  assert (Hlin : derivable_pt_lim (fun t => - 2 * M * id t) u (- 2 * M * 1))
    by (apply derivable_pt_lim_scal, derivable_pt_lim_id).
  assert (Hexp : derivable_pt_lim (fun t => exp (- 2 * M * t)) u (exp (- 2 * M * u) * (- 2 * M * 1)))
    by (apply (derivable_pt_lim_comp (fun t => - 2 * M * id t) exp u);
        [exact Hlin | apply derivable_pt_lim_exp]).
  replace (2 * (Lr u * Lr' u + Li u * Li' u - M * ray_norm2 Lr Li u) * exp (- 2 * M * u))
    with (((Lr' u * Lr u + Lr u * Lr' u) + (Li' u * Li u + Li u * Li' u)) * exp (- 2 * M * u) +
          ray_norm2 Lr Li u * (exp (- 2 * M * u) * (- 2 * M * 1)))
    by (unfold ray_norm2; ring).
  unfold ray_energy.
  exact (derivable_pt_lim_mult (ray_norm2 Lr Li) (fun t => exp (- 2 * M * t)) u _ _ Hn2 Hexp).
Qed.

Theorem ray_gronwall_lower_bound : forall Lr Li Lr' Li' a b M,
  a <= b ->
  (forall u, a <= u <= b -> derivable_pt_lim Lr u (Lr' u) /\ derivable_pt_lim Li u (Li' u)) ->
  (forall u, a <= u <= b -> Lr u * Lr' u + Li u * Li' u <= M * ray_norm2 Lr Li u) ->
  forall u, a <= u <= b ->
    ray_norm2 Lr Li b * exp (- 2 * M * (b - u)) <= ray_norm2 Lr Li u.
Proof.
  intros Lr Li Lr' Li' a b M Hab Hder Hgron u Hu.
  destruct (Rle_lt_or_eq_dec u b (proj2 Hu)) as [Hlt | ->].
  - destruct (MVT_cor2 (ray_energy Lr Li M)
                (fun x => 2 * (Lr x * Lr' x + Li x * Li' x - M * ray_norm2 Lr Li x) * exp (- 2 * M * x))
                u b Hlt
                (fun x Hx => ray_energy_deriv Lr Li Lr' Li' M x
                               (proj1 (Hder x ltac:(lra))) (proj2 (Hder x ltac:(lra)))))
      as [c [Hdiff [Hc1 Hc2]]].
    pose proof (Hgron c ltac:(lra)) as Hgc.
    pose proof (exp_pos (- 2 * M * c)) as Hec.
    assert (Hneg1 : 2 * (Lr c * Lr' c + Li c * Li' c - M * ray_norm2 Lr Li c) * exp (- 2 * M * c) <= 0)
      by (assert (Hle0 : 2 * (Lr c * Lr' c + Li c * Li' c - M * ray_norm2 Lr Li c) <= 0) by lra; nra).
    assert (Hnonpos : ray_energy Lr Li M b - ray_energy Lr Li M u <= 0)
      by (rewrite Hdiff; assert (0 <= b - u) by lra; nra).
    assert (He_le : ray_energy Lr Li M b <= ray_energy Lr Li M u) by lra.
    unfold ray_energy in He_le.
    assert (Hexp_pos : 0 < exp (2 * M * u)) by apply exp_pos.
    assert (Hmul : ray_norm2 Lr Li b * exp (- 2 * M * b) * exp (2 * M * u) <=
                   ray_norm2 Lr Li u * exp (- 2 * M * u) * exp (2 * M * u)) by nra.
    replace (ray_norm2 Lr Li b * exp (- 2 * M * b) * exp (2 * M * u))
      with (ray_norm2 Lr Li b * exp (- 2 * M * (b - u))) in Hmul
      by (rewrite (Rmult_assoc (ray_norm2 Lr Li b)), <- exp_plus; f_equal; f_equal; ring).
    replace (ray_norm2 Lr Li u * exp (- 2 * M * u) * exp (2 * M * u))
      with (ray_norm2 Lr Li u) in Hmul
      by (rewrite (Rmult_assoc (ray_norm2 Lr Li u)), <- exp_plus;
          replace (- 2 * M * u + 2 * M * u) with 0 by ring;
          rewrite exp_0; ring).
    exact Hmul.
  - replace (b - b) with 0 by ring.
    replace (- 2 * M * 0) with 0 by ring.
    rewrite exp_0. lra.
Qed.

(** Zero-free propagation along an entire horizontal ray [[a, b]] from the
    single right endpoint [b] (no prior non-vanishing hypothesis on [[a, b)]!). *)
Theorem ray_linear_ode_no_zero_from_endpoint : forall Lr Li Lr' Li' Vr Vi a b M,
  a <= b ->
  0 < ray_norm2 Lr Li b ->
  (forall u, a <= u <= b -> derivable_pt_lim Lr u (Lr' u) /\ derivable_pt_lim Li u (Li' u)) ->
  (forall u, a <= u <= b -> Lr' u = - (Vr u * Lr u - Vi u * Li u) /\
                            Li' u = - (Vr u * Li u + Vi u * Lr u)) ->
  (forall u, a <= u <= b -> - M <= Vr u) ->
  forall u, a <= u <= b ->
    0 < ray_norm2 Lr Li b * exp (- 2 * M * (b - u)) /\
    ray_norm2 Lr Li b * exp (- 2 * M * (b - u)) <= ray_norm2 Lr Li u /\
    (Lr u <> 0 \/ Li u <> 0).
Proof.
  intros Lr Li Lr' Li' Vr Vi a b M Hab Hb Hder Hode HV u Hu.
  assert (Hgron : forall x, a <= x <= b -> Lr x * Lr' x + Li x * Li' x <= M * ray_norm2 Lr Li x).
  { intros x Hx. destruct (Hode x Hx) as [Hxr Hxi]. rewrite Hxr, Hxi.
    replace (Lr x * - (Vr x * Lr x - Vi x * Li x) + Li x * - (Vr x * Li x + Vi x * Lr x))
      with ((- Vr x) * ray_norm2 Lr Li x) by (unfold ray_norm2; ring).
    pose proof (HV x Hx) as HVx.
    assert (Hnn : 0 <= ray_norm2 Lr Li x) by (unfold ray_norm2; nra).
    nra. }
  pose proof (ray_gronwall_lower_bound Lr Li Lr' Li' a b M Hab Hder Hgron u Hu) as Hlb.
  assert (Hpos : 0 < ray_norm2 Lr Li b * exp (- 2 * M * (b - u)))
    by (apply Rmult_lt_0_compat; [exact Hb | apply exp_pos]).
  repeat split; [exact Hpos | exact Hlb |].
  destruct (Req_dec (Lr u) 0) as [Hzr | Hnzr]; [| left; exact Hnzr].
  destruct (Req_dec (Li u) 0) as [Hzi | Hnzi]; [| right; exact Hnzi].
  exfalso. unfold ray_norm2 in Hpos, Hlb. rewrite Hzr, Hzi in Hlb. lra.
Qed.

Lemma continuity_pt_ray_norm2 : forall Lr Li u,
  continuity_pt Lr u -> continuity_pt Li u ->
  continuity_pt (ray_norm2 Lr Li) u.
Proof.
  intros Lr Li u Hcr Hci; unfold ray_norm2.
  apply continuity_pt_plus; apply continuity_pt_mult; assumption.
Qed.

(** Compact-interval equivalence: non-vanishing of [L = (Lr, Li)] on [[a, b]]
    (with [0 < ray_norm2 Lr Li b]) holds iff there exists a logarithmic-derivative
    field [(Vr, Vi)] with [L' = -(Vr + i Vi) L] and a one-sided ratio lower
    bound [-M <= Vr] (equivalently [Lr Lr' + Li Li' <= M * |L|^2]). *)
Theorem compact_ray_nonvanishing_iff_bounded_ratio :
  forall (Lr Li Lr' Li' : R -> R) (a b : R),
    a <= b ->
    0 < ray_norm2 Lr Li b ->
    (forall u, a <= u <= b -> derivable_pt_lim Lr u (Lr' u) /\ derivable_pt_lim Li u (Li' u)) ->
    (forall u, a <= u <= b ->
       continuity_pt Lr u /\ continuity_pt Li u /\ continuity_pt Lr' u /\ continuity_pt Li' u) ->
    ((forall u, a <= u <= b -> Lr u <> 0 \/ Li u <> 0) <->
     (exists (Vr Vi : R -> R) (M : R),
        (forall u, a <= u <= b ->
           Lr' u = - (Vr u * Lr u - Vi u * Li u) /\
           Li' u = - (Vr u * Li u + Vi u * Lr u)) /\
        (forall u, a <= u <= b -> - M <= Vr u))).
Proof.
  intros Lr Li Lr' Li' a b Hab Hb Hder Hcont.
  split.
  - intro Hnz.
    assert (Hcn : forall u, a <= u <= b -> continuity_pt (ray_norm2 Lr Li) u).
    { intros u Hu; destruct (Hcont u Hu) as [H1 [H2 _]]; exact (continuity_pt_ray_norm2 Lr Li u H1 H2). }
    destruct (continuity_ab_min (ray_norm2 Lr Li) a b Hab Hcn) as [umin [Hmin Humin]].
    set (m := ray_norm2 Lr Li umin).
    assert (Hm_pos : 0 < m).
    { unfold m, ray_norm2; destruct (Hnz umin Humin) as [Hr | Hi]; nra. }
    set (num := fun u => Lr u * Lr' u + Li u * Li' u).
    assert (Hcnum : forall u, a <= u <= b -> continuity_pt (fun x => Rabs (num x)) u).
    { intros u Hu; destruct (Hcont u Hu) as [H1 [H2 [H3 H4]]].
      apply continuity_pt_comp with (f1 := num) (f2 := Rabs);
        [unfold num; apply continuity_pt_plus; apply continuity_pt_mult; assumption
        | intros eps Heps; exists eps; split; [exact Heps |];
          intros y [_ Hy]; unfold R_dist in *;
          eapply Rle_lt_trans; [apply Rabs_triang_inv2 | exact Hy]]. }
    destruct (continuity_ab_maj (fun x => Rabs (num x)) a b Hab Hcnum) as [umax [Hmax Humax]].
    set (C := Rabs (num umax)).
    set (Vr := fun u => - num u / ray_norm2 Lr Li u).
    set (Vi := fun u => - (Lr u * Li' u - Li u * Lr' u) / ray_norm2 Lr Li u).
    exists Vr, Vi, (C / m); split.
    + intros u Hu.
      assert (Hnu_pos : 0 < ray_norm2 Lr Li u) by (pose proof (Hmin u Hu); unfold m in Hm_pos; lra).
      unfold Vr, Vi, num, ray_norm2 in *.
      split; field; lra.
    + intros u Hu.
      assert (Hnu_pos : 0 < ray_norm2 Lr Li u) by (pose proof (Hmin u Hu); unfold m in Hm_pos; lra).
      assert (Hm_le : m <= ray_norm2 Lr Li u) by exact (Hmin u Hu).
      assert (Hnum_le : num u <= C) by (eapply Rle_trans; [apply Rle_abs | exact (Hmax u Hu)]).
      assert (HC_nn : 0 <= C) by (unfold C; apply Rabs_pos).
      assert (Hbound : num u / ray_norm2 Lr Li u <= C / m).
      { apply Rle_trans with (C / ray_norm2 Lr Li u).
        - unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hnu_pos | exact Hnum_le].
        - unfold Rdiv; apply Rmult_le_compat_l; [exact HC_nn | apply Rinv_le_contravar; [exact Hm_pos | exact Hm_le]]. }
      unfold Vr; replace (- num u / ray_norm2 Lr Li u) with (- (num u / ray_norm2 Lr Li u)) by (unfold Rdiv; ring); lra.
  - intros [Vr [Vi [M [Hode HV]]]] u Hu.
    exact (proj2 (proj2 (ray_linear_ode_no_zero_from_endpoint Lr Li Lr' Li' Vr Vi a b M Hab Hb Hder Hode HV u Hu))).
Qed.

(** ========================================================================= *)
(** 3. UNCONDITIONAL 1D MIRROR COLLAPSE ACROSS `u_sign_mirror = 1/2`          *)
(** ========================================================================= *)

Theorem ray_mirror_forces_critical_line : forall (Z_at : R -> Prop),
  (forall u, 0 < u < 1 -> (Z_at u <-> Z_at (u_not_sign u))) ->
  (forall u, 1 / 2 < u < 1 -> ~ Z_at u) ->
  forall u, 0 < u < 1 -> Z_at u -> u = u_sign_mirror.
Proof.
  intros Z_at Hmir Hright u Hu Hzu.
  destruct (Rtotal_order u (1 / 2)) as [Hlt | [Heq | Hgt]].
  - exfalso. apply (Hright (u_not_sign u)); [unfold u_not_sign; lra | exact (proj1 (Hmir u Hu) Hzu)].
  - unfold u_sign_mirror; exact Heq.
  - exfalso. apply (Hright u ltac:(lra)); exact Hzu.
Qed.

(** ========================================================================= *)
(** 4. UNCONDITIONAL CHEBYSHEV-VON MANGOLDT ABEL RAY (N15 + SECTION 1)        *)
(** ========================================================================= *)

Lemma chebyshev_psi_eq_Rsum_nat : forall N,
  chebyshev_psi N = Rsum_nat (fun k => von_mangoldt (S k)) N.
Proof.
  induction N as [| k IH]; [unfold chebyshev_psi; simpl; reflexivity |].
  unfold chebyshev_psi in *.
  rewrite seq_S, map_app, Rsum_l_app; cbn [map Rsum_l Rsum_nat Nat.add].
  rewrite <- IH. ring.
Qed.

Theorem von_mangoldt_abel_ray_unconditional : forall sg,
  1 < sg ->
  exists L S_p : R,
    Un_cv (Rsum_nat (fun k => von_mangoldt (S k) * radial_decay sg k)) L /\
    Un_cv (Rsum_nat (radial_decay sg)) S_p /\
    Rabs L <= (2 * ln 2) * sg * S_p.
Proof.
  intros sg Hsg.
  assert (Hln2 : 0 <= 2 * ln 2).
  { assert (0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra). lra. }
  assert (Hbd : forall N, (1 <= N)%nat ->
    Rabs (Rsum_nat (fun k => von_mangoldt (S k)) N) <= (2 * ln 2) * exp (1 * ln (INR N))).
  { intros N HN.
    assert (Hnn : 0 <= Rsum_nat (fun k => von_mangoldt (S k)) N).
    { clear. induction N as [| k IH]; cbn [Rsum_nat]; [lra | pose proof (von_mangoldt_nonneg (S k)); lra]. }
    rewrite Rabs_pos_eq by exact Hnn.
    rewrite <- chebyshev_psi_eq_Rsum_nat, Rmult_1_l, exp_ln by (apply lt_0_INR; lia).
    apply chebyshev_psi_upper. }
  destruct (abel_ray_converges_of_partial_decay
              (fun k => von_mangoldt (S k)) (2 * ln 2) 1 sg Hln2 ltac:(lra) Hsg Hbd)
    as [L [S_p [HL [HSp Hle]]]].
  replace (1 + sg - 1) with sg in HSp by ring.
  exists L, S_p. repeat split; assumption.
Qed.
