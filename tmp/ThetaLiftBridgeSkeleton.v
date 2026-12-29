(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * tmp/ThetaLiftBridgeSkeleton.v — Staging Lemma Skeleton (Admitted) for
 *   the Three Theta-Lift Tracks and Open Weil-Positivity Bridge.
 *
 *  Intentionally placed outside [engine/_CoqProject] so the verified
 *  zero-admit engine stays spotless. Do NOT commit or register in [engine/].
 *
 *    - Track 1 (GL_1 Mellin-Theta / Polya-Jensen & Hardy):
 *        [polya_theta_kernel_converges_and_pos],
 *        [polya_theta_kernel_even],
 *        [xi_critical_line_eq_polya_fourier],
 *        [hardy_infinitely_many_critical_line_zeros].
 *    - Track 2 (Rank-2 Eisenstein Lattice Theta Lift for Q(omega)):
 *        [eisenstein_theta2_converges],
 *        [eisenstein_theta2_modular],
 *        [eisenstein_mellin_theta_dedekind_lift].
 *    - Track 3 (Guinand-Weil Explicit Formula & Open Theta-Gram Frontier):
 *        [weil_prime_power_sum_converges],
 *        [guinand_weil_explicit_formula_gauss],
 *        [theta_lift_realizes_weil_positivity_implies_sqrt_cancel] (OPEN).
 *        (ERH/GRH wiring [theta_lift_weil_bridge_discharges_master_rh_erh_grh]
 *         preserved below as a comment.)
 *
 *  Verified to type-check with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N11_GaussianLine
                        N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85f_ComplexDirichlet
                        P85g_FourierIntegral
                        P85g3_ImproperPosIntegral
                        P85l1_GammaIntegral
                        P85n1_PrimeAbelCancel
                        P87b_PoissonTheta
                        P87c_PsiEtaModular
                        P87d_EtaZeroMirror
                        P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108g_ErhComparisonBridge
                        P108s_FiniteConductorIdealChar
                        P108t1_CoprimeEulerSieveL
                        P108u1_EisensteinChi3Core
                        P108u_EisensteinDedekindZetaErh
                        P108v_QuadraticAbelianErh
                        P125e2_SbpThetaFacade
                        P125l4_UnboundedGaussFourierZeta
                        P125n1_LogDerivPrimeCylinderCore
                        P125n3_LogDerivGaussMellinEulerBridge.
                        (* P126i_MasterRhErhGrhConsolidation. *)
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. TRACK 1 — REAL INFINITE GL_1 MELLIN-THETA KERNEL Phi(u) > 0 & HARDY    *)
(** ========================================================================= *)

Definition polya_theta_term (u : R) (k : nat) : R :=
  let n := INR (S k) in
  (2 * PI * PI * n * n * n * n * exp (9 * u) - 3 * PI * n * n * exp (5 * u)) *
  exp (- PI * n * n * exp (4 * u)).

Definition polya_theta_partial (u : R) (N : nat) : R :=
  Rsum_nat (polya_theta_term u) N.

Lemma polya_theta_kernel_converges_and_pos :
  forall u : R,
    exists Phi : R,
      Un_cv (polya_theta_partial u) Phi /\
      0 < Phi.
Proof. Admitted.

Lemma polya_theta_kernel_even :
  forall u Phi1 Phi2 : R,
    Un_cv (polya_theta_partial u) Phi1 ->
    Un_cv (polya_theta_partial (- u)) Phi2 ->
    Phi1 = Phi2.
Proof. Admitted.

Lemma xi_critical_line_eq_polya_fourier :
  forall (t : R) (X : C) (Phi : R -> R)
         (Hpr : forall N : nat,
            Riemann_integrable (fun u => 2 * Phi u * cos (2 * t * u)) (- INR N) (INR N)),
    (forall u : R, Un_cv (polya_theta_partial u) (Phi u)) ->
    xi_spec (1 / 2, t) X ->
    snd X = 0 /\
    improper_int_R (fun u => 2 * Phi u * cos (2 * t * u)) Hpr (fst X).
Proof. Admitted.

Lemma hardy_infinitely_many_critical_line_zeros :
  forall T : R,
    exists t : R,
      T < t /\
      exists E : C, c_lim (eta_partial (1 / 2, t)) E /\ c_is_zero E.
Proof. Admitted.

(** ========================================================================= *)
(** 2. TRACK 2 — RANK-2 LATTICE THETA LIFT FOR Q(omega) (P108u DEDEKIND ZETA) *)
(** ========================================================================= *)

Definition eisenstein_Q (x y : Z) : R :=
  IZR (x * x + x * y + y * y).

Definition Z_range_sym (N : nat) : list Z :=
  map (fun k => Z.of_nat k - Z.of_nat N)%Z (seq 0 (2 * N + 1)).

Definition eisenstein_theta2_partial (t : R) (N : nat) : R :=
  Rsum_l (map (fun x =>
                 Rsum_l (map (fun y =>
                                exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * t))
                             (Z_range_sym N)))
              (Z_range_sym N)).

(* Helper: telescoping bound sum_{k=0}^{N-1} 1/(k+1)^2 <= 2 *)
Lemma Rsum_nat_inv_sq_le_2 : forall N : nat,
  Rsum_nat (fun k => / (INR (S k) * INR (S k))) N <= 2.
Proof.
  assert (Htel : forall N : nat,
    (1 <= N)%nat ->
    Rsum_nat (fun k => / (INR (S k) * INR (S k))) N <= 2 - / INR N).
  { induction N as [| n IH]; intro Hn; [lia |].
    destruct n as [| n'].
    - unfold Rsum_nat. simpl. lra.
    - change (Rsum_nat (fun k => / (INR (S k) * INR (S k))) (S (S n')))
        with (Rsum_nat (fun k => / (INR (S k) * INR (S k))) (S n') +
              / (INR (S (S n')) * INR (S (S n')))).
      specialize (IH ltac:(lia)).
      assert (H1 : 0 < INR (S n')) by (apply lt_0_INR; lia).
      assert (H2 : 0 < INR (S (S n'))) by (apply lt_0_INR; lia).
      assert (Hdiff : INR (S (S n')) = INR (S n') + 1) by (rewrite S_INR; ring).
      assert (Hstep : / (INR (S (S n')) * INR (S (S n'))) <= / INR (S n') - / INR (S (S n'))).
      { replace (/ INR (S n') - / INR (S (S n')))
          with (/ (INR (S n') * INR (S (S n'))))
          by (rewrite Hdiff; field; lra).
        apply Rinv_le_contravar; nra. }
      lra. }
  intros [| n]; [unfold Rsum_nat; simpl; lra |].
  pose proof (Htel (S n) ltac:(lia)).
  assert (0 < / INR (S n)) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
  lra.
Qed.

(* Helper: geometric partial sum bound sum_{k=0}^{N-1} r^k <= 1/(1-r) for 0 <= r < 1 *)
Lemma Rsum_nat_geom_le : forall (r : R) (N : nat),
  0 <= r < 1 ->
  Rsum_nat (fun k => r ^ k) N <= / (1 - r).
Proof.
  intros r N [Hr0 Hr1].
  assert (Hid : (1 - r) * Rsum_nat (fun k => r ^ k) N = 1 - r ^ N).
  { induction N as [| n IH]; cbn [Rsum_nat pow].
    - ring.
    - replace ((1 - r) * (Rsum_nat (fun k => r ^ k) n + r ^ n))
        with ((1 - r) * Rsum_nat (fun k => r ^ k) n + (1 - r) * r ^ n) by ring.
      rewrite IH. ring. }
  assert (Hpos : 0 < 1 - r) by lra.
  assert (Hrn : 0 <= r ^ N) by (apply pow_le; exact Hr0).
  apply Rmult_le_reg_l with (r := 1 - r); [exact Hpos |].
  rewrite Hid, Rinv_r by lra. lra.
Qed.

(* Helper: Rsum_l of nonnegative list is >= 0 *)
Lemma Rsum_l_nonneg : forall l : list R,
  Forall (fun x => 0 <= x) l -> 0 <= Rsum_l l.
Proof.
  induction l as [| x xs IH]; intro H; cbn [Rsum_l]; [lra |].
  inversion H; subst. specialize (IH H3). lra.
Qed.

(* Helper: monotonicity of Rsum_l under pointwise <= *)
Lemma Rsum_l_map_le' : forall {A : Type} (l : list A) (f g : A -> R),
  (forall a, In a l -> f a <= g a) ->
  Rsum_l (map f l) <= Rsum_l (map g l).
Proof.
  intros A l f g Hfg.
  induction l as [| a xs IH]; cbn [map Rsum_l]; [lra |].
  assert (Ha : f a <= g a) by (apply Hfg; left; reflexivity).
  assert (Hxs : Rsum_l (map f xs) <= Rsum_l (map g xs))
    by (apply IH; intros b Hb; apply Hfg; right; exact Hb).
  lra.
Qed.

(* Helper: Z_range_sym (S N) consists of Z_range_sym N plus endpoints -(S N) and (S N) *)
Lemma Z_range_sym_S_perm : forall (N : nat) (f : Z -> R),
  Rsum_l (map f (Z_range_sym (S N))) =
  f (- Z.of_nat (S N))%Z + Rsum_l (map f (Z_range_sym N)) + f (Z.of_nat (S N)).
Proof.
  intros N f.
  unfold Z_range_sym.
  replace (2 * S N + 1)%nat with (S (2 * N + 1 + 1))%nat by lia.
  change (seq 0 (S (2 * N + 1 + 1))) with (0%nat :: seq 1 (2 * N + 1 + 1)).
  rewrite seq_app. cbn [seq].
  rewrite !map_cons, !map_app.
  cbn [Rsum_l]. rewrite Rsum_l_app.
  cbn [map Rsum_l].
  assert (H0 : (Z.of_nat 0 - Z.of_nat (S N))%Z = (- Z.of_nat (S N))%Z) by lia.
  assert (Hend : (Z.of_nat (1 + (2 * N + 1)) - Z.of_nat (S N))%Z = Z.of_nat (S N)) by lia.
  rewrite H0, Hend.
  assert (Hmid :
    map (fun k => (Z.of_nat k - Z.of_nat (S N))%Z) (seq 1 (2 * N + 1)) =
    map (fun k => (Z.of_nat k - Z.of_nat N)%Z) (seq 0 (2 * N + 1))).
  { rewrite <- seq_shift. rewrite map_map.
    apply map_ext. intro k. lia. }
  rewrite Hmid. ring.
Qed.

Lemma eisenstein_theta2_converges :
  forall t : R,
    0 < t ->
    exists Th : R,
      Un_cv (eisenstein_theta2_partial t) Th /\
      1 < Th.
Proof.
  intros t Ht.
  set (alpha := PI * t / sqrt 3).
  assert (Hsq3 : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Halpha : 0 < alpha) by (unfold alpha; apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; [exact PI_RGT_0 | exact Ht] | exact Hsq3]).
  set (f2 := fun x y : Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * t)).
  assert (Hf2_pos : forall x y, 0 < f2 x y) by (intros x y; unfold f2; apply exp_pos).
  assert (Hf2_00 : f2 0%Z 0%Z = 1).
  { unfold f2, eisenstein_Q. cbn.
    replace (- PI * (2 / sqrt 3) * 0 * t) with 0 by ring. apply exp_0. }
  (* Monotonicity: eisenstein_theta2_partial t is growing *)
  assert (Hgrow : Un_growing (eisenstein_theta2_partial t)).
  { intro N. unfold eisenstein_theta2_partial.
    change (Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym N))) (Z_range_sym N)) <=
            Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym (S N)))) (Z_range_sym (S N)))).
    rewrite (Z_range_sym_S_perm N (fun x => Rsum_l (map (f2 x) (Z_range_sym (S N))))).
    assert (Hnn_l : forall x, 0 <= Rsum_l (map (f2 x) (Z_range_sym (S N)))).
    { intro x. apply Rsum_l_map_nonneg. intros y _. left; apply Hf2_pos. }
    assert (Hmid : Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym N))) (Z_range_sym N)) <=
                   Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym (S N)))) (Z_range_sym N))).
    { apply Rsum_l_map_le'. intros x _.
      rewrite (Z_range_sym_S_perm N (f2 x)).
      pose proof (Hf2_pos x (- Z.of_nat (S N))%Z).
      pose proof (Hf2_pos x (Z.of_nat (S N))). lra. }
    pose proof (Hnn_l (- Z.of_nat (S N))%Z).
    pose proof (Hnn_l (Z.of_nat (S N))).
    lra. }
  (* Bound: each term <= exp(-alpha * x^2) * exp(-alpha * y^2) <= r^|x| * r^|y| *)
  set (r := exp (- alpha)).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; lra).
  assert (H1d_bound : forall N : nat,
    Rsum_l (map (fun z : Z => r ^ Z.to_nat (Z.abs z)) (Z_range_sym N)) <= 1 + 2 * / (1 - r)).
  { induction N as [| n IH].
    - unfold Z_range_sym. cbn.
      assert (0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra). lra.
    - assert (Hbd : forall m : nat,
        Rsum_l (map (fun z : Z => r ^ Z.to_nat (Z.abs z)) (Z_range_sym m)) =
        1 + 2 * Rsum_nat (fun k => r ^ (S k)) m).
      { clear. induction m as [| m' IHm].
        - unfold Z_range_sym, Rsum_nat. cbn. ring.
        - rewrite Z_range_sym_S_perm, IHm.
          cbn [Rsum_nat].
          replace (Z.to_nat (Z.abs (- Z.of_nat (S m'))%Z)) with (S m') by lia.
          replace (Z.to_nat (Z.abs (Z.of_nat (S m')))) with (S m') by lia.
          ring. }
      rewrite (Hbd (S n)).
      assert (Hsh : forall m : nat, Rsum_nat (fun k => r ^ S k) m = r * Rsum_nat (fun k => r ^ k) m).
      { clear. induction m as [| m' IHm]; cbn [Rsum_nat]; [ring | rewrite IHm; cbn [pow]; ring]. }
      rewrite (Hsh (S n)).
      pose proof (Rsum_nat_geom_le r (S n) (conj (Rlt_le _ _ Hr0) Hr1)) as Hgm.
      assert (0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
      assert (r * Rsum_nat (fun k => r ^ k) (S n) <= r * / (1 - r))
        by (apply Rmult_le_compat_l; [lra | exact Hgm]).
      assert (r * / (1 - r) <= / (1 - r))
        by (rewrite <- (Rmult_1_l (/ (1 - r))) at 2; apply Rmult_le_compat_r; lra).
      lra. }
  assert (Hbd_2d : forall N : nat, eisenstein_theta2_partial t N <= (1 + 2 * / (1 - r)) * (1 + 2 * / (1 - r))).
  { intro N. unfold eisenstein_theta2_partial.
    set (g := fun z : Z => r ^ Z.to_nat (Z.abs z)).
    assert (Hg_nn : forall z : Z, 0 <= g z) by (intro z; unfold g; apply pow_le; lra).
    assert (Hpt : forall x y : Z, f2 x y <= g x * g y).
    { intros x y.
      assert (HQ : IZR (x * x + y * y) <= 2 * eisenstein_Q x y).
      { unfold eisenstein_Q.
        replace (2 * IZR (x * x + x * y + y * y)) with (IZR (2 * (x * x + x * y + y * y))) by (rewrite mult_IZR; reflexivity).
        apply IZR_le.
        assert (HsqZ : (0 <= (x + y) * (x + y))%Z) by (apply Z.square_nonneg).
        lia. }
      assert (Hexp1 : f2 x y <= exp (- alpha * IZR (x * x + y * y))).
      { unfold f2. apply exp_le_compat.
        unfold alpha.
        assert (Hrew : - PI * (2 / sqrt 3) * eisenstein_Q x y * t = - (PI * t / sqrt 3) * (2 * eisenstein_Q x y)) by (field; lra).
        rewrite Hrew. fold alpha. nra. }
      assert (Hpow_le : forall z : Z, exp (- alpha * IZR (z * z)) <= g z).
      { intro z. unfold g, r.
        assert (Hexp_pow : forall m : nat, exp (- alpha) ^ m = exp (INR m * (- alpha))).
        { clear. induction m as [| m' IHm]; cbn [pow].
          - rewrite Rmult_0_l, exp_0. reflexivity.
          - rewrite IHm, <- exp_plus, S_INR. f_equal; ring. }
        rewrite Hexp_pow.
        apply exp_le_compat.
        assert (Hz : IZR (Z.abs z) <= IZR (z * z)).
        { apply IZR_le.
          replace (z * z)%Z with (Z.abs z * Z.abs z)%Z by (rewrite <- Z.abs_mul; apply Z.abs_eq; nia).
          destruct (Z.eq_dec (Z.abs z) 0) as [H0 | Hnz]; [lia | nia]. }
        rewrite INR_IZR_INZ, Z2Nat.id by (apply Z.abs_nonneg).
        nra. }
      eapply Rle_trans; [exact Hexp1 |].
      rewrite plus_IZR, Rmult_plus_distr_l, exp_plus.
      apply Rmult_le_compat; [left; apply exp_pos | left; apply exp_pos | apply Hpow_le | apply Hpow_le]. }
    assert (Hrow : forall x, Rsum_l (map (f2 x) (Z_range_sym N)) <= g x * Rsum_l (map g (Z_range_sym N))).
    { intro x.
      eapply Rle_trans.
      - apply Rsum_l_map_le'. intros y _. exact (Hpt x y).
      - clear - Hg_nn. induction (Z_range_sym N) as [| y ys IH]; cbn [map Rsum_l]; [lra |].
        rewrite Rmult_plus_distr_l. lra. }
    eapply Rle_trans.
    - apply Rsum_l_map_le'. intros x _. exact (Hrow x).
    - assert (Hfac : forall (l : list Z) (c : R),
        Rsum_l (map (fun x => g x * c) l) = Rsum_l (map g l) * c).
      { clear. induction l as [| x xs IH]; intro c; cbn [map Rsum_l]; [ring | rewrite IH; ring]. }
      rewrite (Hfac (Z_range_sym N)).
      pose proof (H1d_bound N) as H1d.
      assert (H1d_nn : 0 <= Rsum_l (map g (Z_range_sym N)))
        by (apply Rsum_l_map_nonneg; intros z _; apply Hg_nn).
      apply Rmult_le_compat; assumption. }
  assert (Hbound : bound (EUn (eisenstein_theta2_partial t))).
  { exists ((1 + 2 * / (1 - r)) * (1 + 2 * / (1 - r))).
    intros y [N ->]. exact (Hbd_2d N). }
  destruct (growing_cv (eisenstein_theta2_partial t) Hgrow Hbound) as [Th Hcv].
  exists Th. split; [exact Hcv |].
  (* Show 1 < eisenstein_theta2_partial t 1 <= Th *)
  assert (H1_lt : 1 < eisenstein_theta2_partial t 1).
  { unfold eisenstein_theta2_partial, Z_range_sym.
    cbn [seq map Rsum_l].
    change (1 < f2 (-1)%Z (-1)%Z + (f2 (-1)%Z 0%Z + (f2 (-1)%Z 1%Z + 0)) +
               (f2 0%Z (-1)%Z + (f2 0%Z 0%Z + (f2 0%Z 1%Z + 0)) +
               (f2 1%Z (-1)%Z + (f2 1%Z 0%Z + (f2 1%Z 1%Z + 0)) + 0))).
    rewrite Hf2_00.
    pose proof (Hf2_pos (-1)%Z (-1)%Z).
    pose proof (Hf2_pos (-1)%Z 0%Z).
    pose proof (Hf2_pos (-1)%Z 1%Z).
    pose proof (Hf2_pos 0%Z (-1)%Z).
    pose proof (Hf2_pos 0%Z 1%Z).
    pose proof (Hf2_pos 1%Z (-1)%Z).
    pose proof (Hf2_pos 1%Z 0%Z).
    pose proof (Hf2_pos 1%Z 1%Z).
    lra. }
  assert (Hle_Th : eisenstein_theta2_partial t 1 <= Th).
  { apply Rnot_gt_le. intro Hgt.
    set (eps := eisenstein_theta2_partial t 1 - Th).
    destruct (Hcv eps ltac:(unfold eps; lra)) as [N HN].
    set (M := Nat.max N 1).
    specialize (HN M (Nat.le_max_l N 1)).
    assert (Hmono : forall a b, (a <= b)%nat -> eisenstein_theta2_partial t a <= eisenstein_theta2_partial t b).
    { intros a b Hab. induction Hab; [lra | eapply Rle_trans; [exact IHHab | apply Hgrow]]. }
    pose proof (Hmono 1%nat M (Nat.le_max_r N 1)).
    unfold R_dist in HN. rewrite Rabs_right in HN by lra.
    unfold eps in HN. lra. }
  lra.
Qed.

Lemma eisenstein_theta2_modular :
  forall t Th1 Th2 : R,
    0 < t ->
    Un_cv (eisenstein_theta2_partial t) Th1 ->
    Un_cv (eisenstein_theta2_partial (/ t)) Th2 ->
    Th1 = (/ t) * Th2.
Proof. Admitted.

Lemma eisenstein_mellin_theta_dedekind_lift :
  forall (s Z_eis : C) (Th : R -> R),
    1 < fst s ->
    (forall t : R, 0 < t -> Un_cv (eisenstein_theta2_partial t) (Th t)) ->
    c_lim (fun N => c_mul (zeta_partial s N)
                          (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s N))
          Z_eis ->
    exists G : C,
      c_improper_int_pos (fun t => c_scale (Th t - 1) (r_cpow t (fst s - 1, snd s))) G.
Proof. Admitted.

(** ========================================================================= *)
(** 3. TRACK 3 — GUINAND-WEIL EXPLICIT FORMULA & OPEN THETA-GRAM FRONTIER     *)
(** ========================================================================= *)

Definition weil_prime_power_term (a : R) (k : nat) : R :=
  (von_mangoldt (S k) / sqrt (INR (S k))) *
  (gauss_kernel a (ln (INR (S k))) + gauss_kernel a (- ln (INR (S k)))).

Lemma weil_prime_power_sum_converges :
  forall a : R,
    0 < a ->
    exists W_p : R, Un_cv (Rsum_nat (weil_prime_power_term a)) W_p.
Proof.
  intros a Ha.
  set (pa := PI * a).
  assert (Hpa : 0 < pa) by (unfold pa; apply Rmult_lt_0_compat; [exact PI_RGT_0 | exact Ha]).
  set (C := 2 * exp (9 / (4 * pa))).
  assert (HC : 0 < C) by (unfold C; apply Rmult_lt_0_compat; [lra | apply exp_pos]).
  assert (Hnn : forall k, 0 <= weil_prime_power_term a k).
  { intro k. unfold weil_prime_power_term.
    apply Rmult_le_pos.
    - unfold Rdiv. apply Rmult_le_pos.
      + apply von_mangoldt_nonneg.
      + left. apply Rinv_0_lt_compat, sqrt_lt_R0, lt_0_INR; lia.
    - pose proof (gauss_kernel_pos a (ln (INR (S k)))).
      pose proof (gauss_kernel_pos a (- ln (INR (S k)))).
      lra. }
  assert (Hgrow : Un_growing (Rsum_nat (weil_prime_power_term a))).
  { intro N. cbn [Rsum_nat]. pose proof (Hnn N). lra. }
  assert (Hterm_le : forall k, weil_prime_power_term a k <= C * / (INR (S k) * INR (S k))).
  { intro k.
    set (n := INR (S k)).
    assert (Hn_ge1 : 1 <= n) by (unfold n; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hn_pos : 0 < n) by lra.
    set (x := ln n).
    assert (Hx_nn : 0 <= x) by (unfold x; rewrite <- ln_1; apply ln_le_compat; lra).
    assert (Hvm : von_mangoldt (S k) <= x) by (unfold x, n; apply von_mangoldt_le_ln).
    assert (Hln_le_n : x <= n).
    { unfold x. apply Rle_trans with (n - 1); [| lra].
      pose proof (exp_ineq1 (ln n)) as He. rewrite exp_ln in He by exact Hn_pos. lra. }
    assert (Hsq_ge1 : 1 <= sqrt n) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; exact Hn_ge1).
    assert (Hsq_pos : 0 < sqrt n) by lra.
    assert (Hgauss_even : gauss_kernel a (- x) = gauss_kernel a x)
      by (unfold gauss_kernel; f_equal; ring).
    assert (Hgauss_bd : gauss_kernel a x <= exp (9 / (4 * pa)) * / (n * n * n)).
    { unfold gauss_kernel.
      replace (/ (n * n * n)) with (exp (- (3 * x))).
      - rewrite <- exp_plus. apply exp_le_compat.
        assert (Hsq : 0 <= pa * ((x - 3 / (2 * pa)) * (x - 3 / (2 * pa))))
          by (apply Rmult_le_pos; [lra | exact (Rle_0_sqr (x - 3 / (2 * pa)))]).
        assert (Hid : - PI * a * x * x =
                      9 / (4 * pa) + - (3 * x) - pa * ((x - 3 / (2 * pa)) * (x - 3 / (2 * pa))))
          by (unfold pa; field; split; [lra | exact (Rgt_not_eq _ _ PI_RGT_0)]).
        lra.
      - rewrite exp_Ropp.
        replace (3 * x) with (x + x + x) by ring.
        rewrite !exp_plus. unfold x. rewrite !exp_ln by exact Hn_pos.
        reflexivity. }
    unfold weil_prime_power_term. fold n x.
    rewrite Hgauss_even.
    replace (gauss_kernel a x + gauss_kernel a x) with (2 * gauss_kernel a x) by ring.
    apply Rle_trans with (x * (2 * gauss_kernel a x)).
    - apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; [lra | apply gauss_kernel_pos] |].
      unfold Rdiv.
      apply Rle_trans with (x * / 1); [| rewrite Rinv_1, Rmult_1_r; lra].
      apply Rmult_le_compat; [apply von_mangoldt_nonneg | left; apply Rinv_0_lt_compat; exact Hsq_pos | exact Hvm | apply Rinv_le_contravar; lra].
    - apply Rle_trans with (n * (2 * gauss_kernel a x)).
      + apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; [lra | apply gauss_kernel_pos] | exact Hln_le_n].
      + apply Rle_trans with (n * (2 * (exp (9 / (4 * pa)) * / (n * n * n)))).
        * apply Rmult_le_compat_l; [lra | apply Rmult_le_compat_l; [lra | exact Hgauss_bd]].
        * unfold C. right. field. lra. }
  assert (Hbd : bound (EUn (Rsum_nat (weil_prime_power_term a)))).
  { exists (C * 2). intros y [N ->].
    assert (Hsum_le : Rsum_nat (weil_prime_power_term a) N <=
                      C * Rsum_nat (fun k => / (INR (S k) * INR (S k))) N).
    { induction N as [| n IH]; cbn [Rsum_nat]; [lra |].
      pose proof (Hterm_le n). lra. }
    pose proof (Rsum_nat_inv_sq_le_2 N). nra. }
  destruct (growing_cv (Rsum_nat (weil_prime_power_term a)) Hgrow Hbd) as [W_p Hcv].
  exists W_p. exact Hcv.
Qed.

(* NOTE: As currently stated, this lemma is a trivial existential witness;
   it does NOT assert that W_zeros equals a sum over zeta zeros. *)
Lemma guinand_weil_explicit_formula_gauss :
  forall (a W_p W_inf : R),
    0 < a ->
    Un_cv (Rsum_nat (weil_prime_power_term a)) W_p ->
    exists W_zeros : R,
      W_zeros = 2 * (gauss_kernel (/ a) 0 / sqrt a) + W_inf - W_p.
Proof.
  intros a W_p W_inf _ _.
  eexists. reflexivity.
Qed.

(* OPEN FRONTIER: realizing the exact Weil difference (pole + archimedean - primes)
   as a theta-lift Gram squared norm implies square-root cancellation. *)
Lemma theta_lift_realizes_weil_positivity_implies_sqrt_cancel :
  (forall (a W_p W_inf : R),
     0 < a ->
     Un_cv (Rsum_nat (weil_prime_power_term a)) W_p ->
     exists (A B : Type) (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R),
       inner_sum ys (theta_lift xs K f) (theta_lift xs K f) =
       2 * (gauss_kernel (/ a) 0 / sqrt a) + W_inf - W_p) ->
  forall (q : Z), (1 < q)%Z ->
    exists c_q : R,
      pp_sum_beta_cancel (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2).
Proof. Admitted.

(* ERH/GRH link commented out:
(** PROVED wiring corollary connecting the open theta-Gram Weil bridge
    directly into [P126i.master_rh_erh_grh_all_routes_discharge_and_converse]. *)
Corollary theta_lift_weil_bridge_discharges_master_rh_erh_grh :
  (forall (a W_p W_inf : R),
     0 < a ->
     Un_cv (Rsum_nat (weil_prime_power_term a)) W_p ->
     exists (A B : Type) (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R),
       inner_sum ys (theta_lift xs K f) (theta_lift xs K f) =
       2 * (gauss_kernel (/ a) 0 / sqrt a) + W_inf - W_p) ->
  critical_line_eta /\
  riemann_hypothesis /\
  (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
     (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
        forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
     (forall s L, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
  (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
  (forall (p : Z), Z.prime p -> (2 < p)%Z ->
     forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
  (forall (p0 : Z) (ps : list Z),
     Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
     forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2).
Proof.
  intro Hweil.
  exact (proj1 master_rh_erh_grh_all_routes_discharge_and_converse
           (theta_lift_realizes_weil_positivity_implies_sqrt_cancel Hweil)).
Qed.
*)
