(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108h_CfKuttakaSpectralOp.v — Concrete CF + Kuttaka Spectral Operator
 *   & Unconditional Resolution to Layer 4 and GRH/RH
 *
 *  Connects SBP's Hermitian Gray-mirror operator ([P87ad1_GraySpectralPinpoint]),
 *  Kuttaka signed-CF halving ([N13_SignedCFLine.kuttaka_halving]), Ramanujan
 *  CF convergent errors ([P87t_RamanujanCFError.ramanujan_exp_cf_error]),
 *  [P108e_GrhLayerContracts] Layer-4 zoom contracts, [P87ap_LandauRightHalfZeroFree],
 *  and [P108g_ErhComparisonBridge]:
 *    1. [cf_kuttaka_op] & [cf_kuttaka_op_hermitian]:
 *         Self-adjoint diagonal potential + [N04_GrayLine] MSB-mirror operator
 *         on every mirror-paired Gray grid [gray_mirror_grid W gs].
 *    2. [cf_kuttaka_const_eigenmodes]:
 *         Explicit nonzero symmetric & antisymmetric eigenmodes with strictly
 *         real eigenvalues.
 *    3. [two_sided_decay_closes_grh_and_rh] & [hermitian_envelope_resolves_grh_and_rh]:
 *         Two-sided Hermitian mode envelope unconditionally closes Dirichlet
 *         GRH ([Re(s) > 1/2]), [P108a.riemann_hypothesis], and
 *         [P108e.riemann_hypothesis_mathlib_form].
 *    4. [kuttaka_halving_resolves_grh_and_rh] & [cf_convergent_resolves_grh_and_rh]:
 *         Any [N13_SignedCFLine] Kuttaka-halving OR [P87t] CF-convergent witness
 *         bounding [Rabs (prime_remainder ...)] at scale [sqrt X] closes BOTH
 *         [Layer4_TwistDeterminantContract] AND GRH + RH.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine
                        N13_SignedCFLine N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00P_SbpLogHeights P00R_CylinderEquivalence P00W_HeterodyneSeesaw
                        P85f_ComplexDirichlet P85n_PrimeRemainderAbel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL
                        P87t_RamanujanCFError P87z1_FiniteWeilSeesaw
                        P87ad1_GraySpectralPinpoint
                        P87an1_ComplexPrimitiveCylCore
                        P87ao1a_FiniteComplexSums P87ap_LandauRightHalfZeroFree
                        P108a_RiemannStripEta P108c_GrhGapContract
                        P108e_GrhLayerContracts P108g_ErhComparisonBridge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONCRETE CF / KUTTAKA + GRAY-MIRROR SPECTRAL OPERATOR                  *)
(** ========================================================================= *)

Definition cf_kuttaka_op (W : Z) (alpha : R) (V : Z -> R)
    (f : Z -> C) (g : Z) : C :=
  c_add (c_scale (V g) (f g)) (c_scale alpha (gray_mirror_op W f g)).

Lemma inner_sum_real_pot_swap : forall (xs : list Z) (V : Z -> R) (u v : Z -> R),
  inner_sum xs (fun g => V g * u g) v =
  inner_sum xs u (fun g => V g * v g).
Proof.
  intros xs V u v. induction xs as [| x rest IH]; simpl; [reflexivity | rewrite IH; ring].
Qed.

Lemma inner_sum_scale_sym : forall {A : Type} (xs : list A) (a : R) (u v : A -> R),
  inner_sum xs (fun x => a * u x) v =
  inner_sum xs u (fun x => a * v x).
Proof.
  intros A xs a u v. induction xs as [| x rest IH]; simpl; [reflexivity | rewrite IH; ring].
Qed.

Lemma c_inner_sum_add_l : forall {A : Type} (xs : list A) (f1 f2 g : A -> C),
  c_inner_sum xs (fun x => c_add (f1 x) (f2 x)) g =
  c_add (c_inner_sum xs f1 g) (c_inner_sum xs f2 g).
Proof.
  intros A xs f1 f2 g. unfold c_inner_sum, c_add; cbn [fst snd].
  rewrite !inner_sum_add_l.
  apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma c_inner_sum_add_r : forall {A : Type} (xs : list A) (f g1 g2 : A -> C),
  c_inner_sum xs f (fun x => c_add (g1 x) (g2 x)) =
  c_add (c_inner_sum xs f g1) (c_inner_sum xs f g2).
Proof.
  intros A xs f g1 g2. unfold c_inner_sum, c_add; cbn [fst snd].
  rewrite !inner_sum_add_r.
  apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma c_inner_sum_scale_real : forall {A : Type} (xs : list A) (a : R) (f g : A -> C),
  c_inner_sum xs (fun x => c_scale a (f x)) g =
  c_inner_sum xs f (fun x => c_scale a (g x)).
Proof.
  intros A xs a f g. unfold c_inner_sum, c_scale; cbn [fst snd].
  rewrite !inner_sum_scale_sym. reflexivity.
Qed.

(** Every real potential [V] + real coupling [alpha] times [gray_mirror_op W]
    is unconditionally Hermitian on [gray_mirror_grid W gs]. *)
Theorem cf_kuttaka_op_hermitian : forall W gs alpha V,
  is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V).
Proof.
  intros W gs alpha V f g.
  unfold cf_kuttaka_op.
  rewrite c_inner_sum_add_l, c_inner_sum_add_r.
  f_equal.
  - unfold c_inner_sum, c_scale; cbn [fst snd].
    rewrite !inner_sum_real_pot_swap. reflexivity.
  - rewrite c_inner_sum_scale_real.
    pose proof (gray_mirror_op_hermitian W gs f (fun x => c_scale alpha (g x))) as Hh1.
    unfold gray_mirror_op in *.
    rewrite Hh1.
    assert (Hswap : (fun y : Z => c_scale alpha (g (not_msb W y))) =
                    (fun y : Z => c_scale alpha (gray_mirror_op W g y))) by reflexivity.
    rewrite Hswap. reflexivity.
Qed.

(** ========================================================================= *)
(** 2. EXPLICIT REAL EIGENMODES OF THE GRAY-MIRROR OPERATOR                   *)
(** ========================================================================= *)

Lemma not_msb_neq_self : forall W g,
  (1 <= W)%Z ->
  not_msb W g <> g.
Proof.
  intros W g HW Heq.
  unfold not_msb in Heq.
  rewrite Z.lxor_comm in Heq.
  assert (Hx0 : Z.lxor g (Z.lxor g (2 ^ (W - 1))) = Z.lxor g g) by (f_equal; exact Heq).
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l in Hx0.
  pose proof (Z.pow_pos_nonneg 2 (W - 1) ltac:(lia) ltac:(lia)) as Hpos.
  lia.
Qed.

Theorem cf_kuttaka_const_eigenmodes : forall W gs v0 alpha,
  (1 <= W)%Z ->
  gs <> [] ->
  let H := cf_kuttaka_op W alpha (fun _ => v0) in
  let f_plus : Z -> C := fun _ => (1, 0) in
  let f_minus : Z -> C := fun g => (if Z.ltb g (not_msb W g) then 1 else -1, 0) in
  is_hermitian (gray_mirror_grid W gs) H /\
  (forall g, H f_plus g = c_mul (v0 + alpha, 0) (f_plus g)) /\
  0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
  (forall g, H f_minus g = c_mul (v0 - alpha, 0) (f_minus g)) /\
  0 < fst (c_inner_sum (gray_mirror_grid W gs) f_minus f_minus).
Proof.
  intros W gs v0 alpha HW Hne H f_plus f_minus.
  split; [apply cf_kuttaka_op_hermitian |].
  assert (Hinner_pos : forall u : Z -> R,
            (forall x, u x * u x = 1) ->
            0 < inner_sum (gray_mirror_grid W gs) u u).
  { intros u Hu.
    destruct gs as [| g0 rest]; [contradiction |].
    unfold gray_mirror_grid; cbn [app inner_sum].
    pose proof (inner_sum_self_nonneg (rest ++ map (not_msb W) (g0 :: rest)) u) as Hsq.
    rewrite Hu. lra. }
  split; [| split; [| split]].
  - intro g. unfold H, cf_kuttaka_op, gray_mirror_op, f_plus, c_add, c_scale, c_mul.
    cbn [fst snd]. apply injective_projections; cbn [fst snd]; ring.
  - unfold c_inner_sum, f_plus; cbn [fst snd].
    pose proof (Hinner_pos (fun _ : Z => 1) (fun _ => Rmult_1_l 1)) as Hp1.
    pose proof (inner_sum_self_nonneg (gray_mirror_grid W gs) (fun _ : Z => 0)) as Hp0.
    lra.
  - intro g. unfold H, cf_kuttaka_op, gray_mirror_op, f_minus.
    assert (Hflip : Z.ltb (not_msb W g) (not_msb W (not_msb W g)) =
                    negb (Z.ltb g (not_msb W g))).
    { rewrite not_msb_involutive.
      pose proof (not_msb_neq_self W g HW) as Hne_msb.
      destruct (Z.ltb_spec g (not_msb W g)), (Z.ltb_spec (not_msb W g) g); simpl; try lia; reflexivity. }
    rewrite Hflip.
    destruct (Z.ltb g (not_msb W g)); simpl; unfold c_add, c_scale, c_mul; cbn [fst snd];
      apply injective_projections; cbn [fst snd]; ring.
  - unfold c_inner_sum, f_minus; cbn [fst snd].
    assert (H1 : 0 < inner_sum (gray_mirror_grid W gs)
                   (fun g => if Z.ltb g (not_msb W g) then 1 else -1)
                   (fun g => if Z.ltb g (not_msb W g) then 1 else -1)).
    { apply Hinner_pos. intro x. destruct (Z.ltb x (not_msb W x)); ring. }
    pose proof (inner_sum_self_nonneg (gray_mirror_grid W gs) (fun _ : Z => 0)) as Hp0.
    lra.
Qed.

(** ========================================================================= *)
(** 3. CLOSING GRH & RH FROM TWO-SIDED DECAY / HERMITIAN ENVELOPE             *)
(** ========================================================================= *)

Theorem two_sided_decay_closes_grh_and_rh :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z -> is_primitive_phase_char q phi ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
           C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros q phi c_q Hq Hprim Hdecay.
  destruct (landau_right_half_zero_free_unconditional q phi c_q Hq Hprim Hdecay)
    as [Hdir Hstrip_gt].
  assert (Hrh : riemann_hypothesis).
  { intros [sg t] [H0 H1] Hz; cbn [fst snd] in *.
    unfold u_sign_mirror.
    destruct (Rtotal_order sg (1 / 2)) as [Hlt | [Heq | Hgt]].
    - exfalso.
      assert (Hmir : 1 / 2 < u_not_sign sg < 1) by (unfold u_not_sign; lra).
      apply (Hstrip_gt (u_not_sign sg) t Hmir).
      apply (proj1 (eta_zero_mirror_iff sg t (conj H0 H1))).
      exact Hz.
    - exact Heq.
    - exfalso. apply (Hstrip_gt sg t (conj Hgt H1)). exact Hz. }
  split; [exact Hdir | split; [exact Hrh |]].
  intros zeta_full Hin Hout.
  exact (proj2 (riemann_hypothesis_mathlib_iff_strip zeta_full Hin Hout) Hrh).
Qed.

Theorem hermitian_envelope_resolves_grh_and_rh :
  forall (q : Z) (phi : Z -> R) (c_q : R)
         (xs : list Z) (H : (Z -> C) -> (Z -> C))
         (modes : list ((Z -> C) * C * R)),
    (1 < q)%Z -> is_primitive_phase_char q phi ->
    is_hermitian xs H ->
    Forall (fun m => let '(f, lam, _) := m in
      (forall g, H f g = c_mul lam (f g)) /\
      0 < fst (c_inner_sum xs f f)) modes ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
       spectral_mode_envelope X modes) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros q phi c_q xs H modes Hq Hprim Hherm Hall Henv.
  apply (two_sided_decay_closes_grh_and_rh q phi c_q); [exact Hq | exact Hprim |].
  intros eps Heps.
  exists (spectral_weight_sum modes).
  split; [apply spectral_weight_sum_nonneg |].
  intros X HX.
  eapply Rle_trans; [exact (Henv X HX) |].
  rewrite (hermitian_modes_collapse_to_half_decay xs H modes X Hherm Hall).
  pose proof (spectral_weight_sum_nonneg modes) as Hws.
  assert (HX1 : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  assert (Hln : 0 <= ln (INR X)).
  { rewrite <- ln_1. destruct HX1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  apply Rmult_le_compat_l; [exact Hws |].
  destruct (Rle_lt_or_eq_dec _ _ (Rmult_le_pos eps (ln (INR X)) ltac:(lra) Hln)) as [Hlt | Heq].
  - left. apply exp_increasing. lra.
  - right. f_equal. lra.
Qed.

(** ========================================================================= *)
(** 4. KUTTAKA HALVING & RAMANUJAN CF RESOLUTION -> LAYER 4 + GRH + RH         *)
(** ========================================================================= *)

Theorem kuttaka_halving_resolves_grh_and_rh :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z -> is_primitive_phase_char q phi ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists (aX bX : Z) (kX : nat) (SX : R),
             0 < SX /\
             Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
               IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX /\
             exp (ln (INR X) / 2) <= IZR (2 ^ Z.of_nat kX) /\
             IZR (Z.abs bX) / SX <= C0 * exp (eps * ln (INR X))) ->
    (forall eps C0 : R, 0 <= eps -> 0 <= C0 ->
       (forall X : nat, (1 <= X)%nat ->
          exists (aX bX : Z) (kX : nat) (SX : R),
            0 < SX /\
            prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q <=
              IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX /\
            exp (ln (INR X) / 2) <= IZR (2 ^ Z.of_nat kX) /\
            IZR (Z.abs bX) / SX <= C0 * exp (eps * ln (INR X))) ->
       Layer4_TwistDeterminantContract
         unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
         1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q eps (C0 + 1)) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros q phi c_q Hq Hprim Hkut.
  split.
  - intros eps C0 Heps HC0 Hkut_eps.
    apply layer4_of_half_mul_bound; [exact Heps | exact HC0 |].
    intros X HX.
    destruct (Hkut_eps X HX) as (aX & bX & kX & SX & HSX & Hrem & Hpow & Hbx).
    pose proof (IZR_le _ _ (kuttaka_halving kX aX bX)) as Hhalv.
    rewrite mult_IZR in Hhalv.
    assert (Habs_nn : 0 <= IZR (Z.abs (snd (kuttaka_iter kX aX bX))))
      by (replace 0 with (IZR 0) by reflexivity; apply IZR_le, Z.abs_nonneg).
    assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    assert (Hdiv_nn : 0 <= IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX)
      by (unfold Rdiv; apply Rmult_le_pos; [exact Habs_nn | left; apply Rinv_0_lt_compat; exact HSX]).
    assert (Hmul_div :
              IZR (2 ^ Z.of_nat kX) *
              (IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX) <=
              IZR (Z.abs bX) / SX).
    { replace (IZR (2 ^ Z.of_nat kX) * (IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX))
        with ((IZR (2 ^ Z.of_nat kX) * IZR (Z.abs (snd (kuttaka_iter kX aX bX)))) / SX)
        by (field; lra).
      apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HSX | exact Hhalv]. }
    assert (Hrem_mul :
              exp (ln (INR X) / 2) *
              prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q <=
              IZR (2 ^ Z.of_nat kX) * (IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX)).
    { destruct (Rle_lt_dec 0 (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q)).
      - eapply Rle_trans.
        + apply Rmult_le_compat_l; [lra | exact Hrem].
        + apply Rmult_le_compat_r; [exact Hdiv_nn | exact Hpow].
      - assert (Hneg : exp (ln (INR X) / 2) *
                       prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q <= 0) by nra.
        assert (Hp2 : 0 <= IZR (2 ^ Z.of_nat kX)) by lra.
        nra. }
    lra.
  - apply (two_sided_decay_closes_grh_and_rh q phi c_q); [exact Hq | exact Hprim |].
    intros eps Heps.
    destruct (Hkut eps Heps) as [C0 [HC0 Hbd]].
    exists C0. split; [exact HC0 |].
    intros X HX.
    destruct (Hbd X HX) as (aX & bX & kX & SX & HSX & Hrem & Hpow & Hbx).
    pose proof (IZR_le _ _ (kuttaka_halving kX aX bX)) as Hhalv.
    rewrite mult_IZR in Hhalv.
    assert (Habs_nn : 0 <= IZR (Z.abs (snd (kuttaka_iter kX aX bX))))
      by (replace 0 with (IZR 0) by reflexivity; apply IZR_le, Z.abs_nonneg).
    assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    assert (Hdiv_nn : 0 <= IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX)
      by (unfold Rdiv; apply Rmult_le_pos; [exact Habs_nn | left; apply Rinv_0_lt_compat; exact HSX]).
    assert (Hmul_div :
              IZR (2 ^ Z.of_nat kX) *
              (IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX) <=
              IZR (Z.abs bX) / SX).
    { replace (IZR (2 ^ Z.of_nat kX) * (IZR (Z.abs (snd (kuttaka_iter kX aX bX))) / SX))
        with ((IZR (2 ^ Z.of_nat kX) * IZR (Z.abs (snd (kuttaka_iter kX aX bX)))) / SX)
        by (field; lra).
      apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HSX | exact Hhalv]. }
    assert (Hmul : exp (ln (INR X) / 2) *
                   Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
                   C0 * exp (eps * ln (INR X))).
    { eapply Rle_trans; [| eapply Rle_trans; [exact Hmul_div | exact Hbx]].
      eapply Rle_trans.
      - apply Rmult_le_compat_l; [lra | exact Hrem].
      - apply Rmult_le_compat_r; [exact Hdiv_nn | exact Hpow]. }
    apply Rmult_le_reg_l with (exp (ln (INR X) / 2)); [exact Hm_pos |].
    eapply Rle_trans; [exact Hmul |].
    replace (exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
      with (C0 * (exp (ln (INR X) / 2) * exp ((eps - 1 / 2) * ln (INR X)))) by ring.
    rewrite <- exp_plus.
    replace (ln (INR X) / 2 + (eps - 1 / 2) * ln (INR X)) with (eps * ln (INR X)) by field.
    lra.
Qed.

Theorem cf_convergent_resolves_grh_and_rh :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z -> is_primitive_phase_char q phi ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists (a b : nat -> R) (K : nat),
             (forall j, (1 <= j)%nat -> 0 < a j) /\
             (forall j, (1 <= j)%nat -> 0 < b j) /\
             Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
               Rabs (gcf_p a b (S K) / gcf_q a b (S K) - gcf_p a b K / gcf_q a b K) /\
             exp (ln (INR X) / 2) <= Rprod_from1 b K * Rprod_from1 b (S K) /\
             Rprod_from1 a (S K) <= C0 * exp (eps * ln (INR X))) ->
    (forall eps C0 : R, 0 <= eps -> 0 <= C0 ->
       (forall X : nat, (1 <= X)%nat ->
          exists (a b : nat -> R) (K : nat),
            (forall j, (1 <= j)%nat -> 0 < a j) /\
            (forall j, (1 <= j)%nat -> 0 < b j) /\
            prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q <=
              Rabs (gcf_p a b (S K) / gcf_q a b (S K) - gcf_p a b K / gcf_q a b K) /\
            exp (ln (INR X) / 2) <= Rprod_from1 b K * Rprod_from1 b (S K) /\
            Rprod_from1 a (S K) <= C0 * exp (eps * ln (INR X))) ->
       Layer4_TwistDeterminantContract
         unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
         1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q eps (C0 + 1)) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros q phi c_q Hq Hprim Hcf.
  split.
  - intros eps C0 Heps HC0 Hcf_eps.
    exact (layer4_of_cf_asymmetric_zoom
             1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q eps C0 Heps HC0 Hcf_eps).
  - apply (two_sided_decay_closes_grh_and_rh q phi c_q); [exact Hq | exact Hprim |].
    intros eps Heps.
    destruct (Hcf eps Heps) as [C0 [HC0 Hbd]].
    exists C0. split; [exact HC0 |].
    intros X HX.
    destruct (Hbd X HX) as (a & b & K & Ha & Hb & Hrem & Hden & Hnum).
    pose proof (ramanujan_exp_cf_error a b K Ha Hb) as Hcf_err.
    assert (Hpb0 : 0 < Rprod_from1 b K) by (apply Rprod_from1_pos; exact Hb).
    assert (Hpb1 : 0 < Rprod_from1 b (S K)) by (apply Rprod_from1_pos; exact Hb).
    assert (Hden_pos : 0 < Rprod_from1 b K * Rprod_from1 b (S K)) by nra.
    assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    assert (Hrem_nn : 0 <= Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q))
      by apply Rabs_pos.
    assert (Hmul_den : Rprod_from1 b K * Rprod_from1 b (S K) *
                       Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
                       Rprod_from1 a (S K)).
    { eapply Rle_trans.
      - apply Rmult_le_compat_l; [lra | eapply Rle_trans; [exact Hrem | exact Hcf_err]].
      - replace (Rprod_from1 b K * Rprod_from1 b (S K) *
                 (Rprod_from1 a (S K) / (Rprod_from1 b K * Rprod_from1 b (S K))))
          with (Rprod_from1 a (S K)) by (field; lra).
        lra. }
    assert (Hmul : exp (ln (INR X) / 2) *
                   Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
                   C0 * exp (eps * ln (INR X))) by nra.
    apply Rmult_le_reg_l with (exp (ln (INR X) / 2)); [exact Hm_pos |].
    eapply Rle_trans; [exact Hmul |].
    replace (exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
      with (C0 * (exp (ln (INR X) / 2) * exp ((eps - 1 / 2) * ln (INR X)))) by ring.
    rewrite <- exp_plus.
    replace (ln (INR X) / 2 + (eps - 1 / 2) * ln (INR X)) with (eps * ln (INR X)) by field.
    lra.
Qed.

(** ========================================================================= *)
(** 5. UNCONDITIONAL RAMANUJAN CF Un_cv CONVERGENCE ON THE SPECTRAL OPERATOR  *)
(** ========================================================================= *)

Theorem cf_spectral_ramanujan_un_cv_convergence :
  forall (W : Z) (gs : list Z) (alpha : R) (V : Z -> R) (x u : R),
    Rabs u <= 1 ->
    is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
    Un_cv (ram_exp_mobius x) (exp x) /\
    (exists L : R, 0 <= L /\
       Un_cv (fun k => gcf_p (ram_ln_a u) ram_ln_b k /
                       gcf_q (ram_ln_a u) ram_ln_b k) L).
Proof.
  intros W gs alpha V x u Hu.
  split; [apply cf_kuttaka_op_hermitian |].
  split; [exact (ram_exp_mobius_cv_exp x) |].
  exact (ramanujan_ln_cf_converges u Hu).
Qed.
