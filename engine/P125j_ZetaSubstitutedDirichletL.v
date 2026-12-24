(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125j_ZetaSubstitutedDirichletL.v — Combined Substitution [L(zeta(s), chi)]
 *   with Prime-Local Phase Absorption [w_p(s) := zeta(s) - i * theta_p / ln p].
 *
 *  Directly reuses [P00R_CylinderEquivalence], [P85f_ComplexDirichlet],
 *  [P87k_DirichletCylinderL], and [P87n_DirichletStripCylinder]:
 *    1. Case 2 (Prime-local exponent substitution):
 *       for every Dirichlet cylinder character [chi] and prime [p],
 *         - if [chi p = cyl_zero], the twisted Euler factor collapses to [1];
 *         - if [chi p = cyl_finite 0 th], [chi(p) * p^(-s) = p^(-s_p)] with
 *           [s_p = (fst s, snd s - th / ln p)], preserving [Re(s_p) = Re(s)],
 *           giving exact geometric convergence and non-vanishing on [Re(s) >= 1].
 *    2. Case 1 + Case 2 combined ([L(zeta(s), chi)]):
 *       universal real coordinate [Re(w_p(s)) = Re(zeta(s))], convergence and
 *       Euler-product non-vanishing on [Re(zeta(s)) > 1], critical-strip
 *       convergence on [Re(zeta(s)) > 0] for non-principal characters, and
 *       concrete real-[sg > 1] instantiation where [Z = zeta(sg) > 1].
 *    3. Honest equivalence & obstruction boundaries:
 *       - [zeta_subst_grh_iff_level_curve]: GRH on [L(w, chi)] pulls back to
 *         [Re(zeta(s)) = 1/2] (exact equivalence under surjectivity on the strip).
 *       - [global_shift_fails_ramified_prime]: no global shift [s + i*dt] matches
 *         a ramified prime [chi(p) = 0].
 *       - [pow3_ne_pow5_exact]: pure [nat] arithmetic obstruction ([3^a <> 5^b]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P87n_DirichletStripCylinder.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CASE 2: PRIME-LOCAL EXPONENT SUBSTITUTION [s_p = s - i*theta_p / ln p] *)
(** ========================================================================= *)

Definition char_phase_shift (chi : nat -> cyl_val) (p : nat) (s : C) : option C :=
  match chi p with
  | cyl_zero => None
  | cyl_finite _ th => Some (fst s, snd s - th / ln (INR p))
  end.

Definition twisted_euler_factor (chi : nat -> cyl_val) (p : nat) (s : C) : C :=
  c_inv (c_sub c_one (c_mul (cyl_decode (chi p)) (nat_cpow_neg p s))).

Definition twisted_euler_partial (chi : nat -> cyl_val) (ps : list nat) (s : C) : C :=
  fold_right (fun p acc => c_mul (twisted_euler_factor chi p s) acc) c_one ps.

Lemma c_inv_one : c_inv c_one = c_one.
Proof.
  unfold c_inv, c_one, c_norm2; cbn [fst snd]; f_equal; field.
Qed.

Theorem char_phase_absorption_exact :
  forall (M : nat) (chi : nat -> cyl_val) (p : nat) (s : C),
    is_dirichlet_cyl M chi ->
    is_prime_nat p ->
    match chi p with
    | cyl_zero =>
        char_phase_shift chi p s = None /\
        c_mul (cyl_decode (chi p)) (nat_cpow_neg p s) = c_zero /\
        twisted_euler_factor chi p s = c_one
    | cyl_finite r th =>
        let sp := (fst s, snd s - th / ln (INR p)) in
        r = 0 /\
        char_phase_shift chi p s = Some sp /\
        fst sp = fst s /\
        c_mul (cyl_decode (chi p)) (nat_cpow_neg p s) = nat_cpow_neg p sp /\
        twisted_euler_factor chi p s = euler_factor p sp /\
        c_abs (nat_cpow_neg p sp) = c_abs (nat_cpow_neg p s)
    end.
Proof.
  intros M chi p [sg t] Hchi Hp.
  pose proof (dchi_unit M chi Hchi p) as Hu.
  pose proof (prime_nat_ge_2 p Hp) as Hp2.
  assert (HpR : 2 <= INR p)
    by (replace 2 with (INR 2) by (cbn [INR]; ring); apply le_INR; exact Hp2).
  assert (Hln_pos : 0 < ln (INR p))
    by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold char_phase_shift, twisted_euler_factor.
  destruct (chi p) as [| r th] eqn:Hcp.
  - split; [reflexivity |].
    assert (Hmul0 : c_mul (cyl_decode cyl_zero) (nat_cpow_neg p (sg, t)) = c_zero).
    { destruct (nat_cpow_neg p (sg, t)) as [a b].
      unfold cyl_decode, c_mul, c_zero; cbn [fst snd]; f_equal; ring. }
    split; [exact Hmul0 |].
    rewrite Hmul0.
    replace (c_sub c_one c_zero) with c_one
      by (unfold c_sub, c_one, c_zero; cbn [fst snd]; f_equal; ring).
    exact c_inv_one.
  - cbn [cyl_is_unit_or_zero] in Hu; subst r.
    set (sp := (sg, t - th / ln (INR p))).
    assert (Hmul : c_mul (cyl_decode (cyl_finite 0 th)) (nat_cpow_neg p (sg, t)) =
                   nat_cpow_neg p sp).
    { unfold nat_cpow_neg, sp; cbn [fst snd].
      change (cyl_decode (cyl_finite 0 th)) with (c_exp_cyl 0 th).
      rewrite <- c_exp_cyl_add.
      unfold cline_add; f_equal; [ring | field; lra]. }
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact Hmul |].
    split; [unfold euler_factor; rewrite Hmul; reflexivity |].
    rewrite !nat_cpow_neg_abs; reflexivity.
Qed.

Theorem twisted_euler_factor_geometric_converges :
  forall (M : nat) (chi : nat -> cyl_val) (p : nat) (s : C),
    is_dirichlet_cyl M chi ->
    is_prime_nat p ->
    1 <= fst s ->
    twisted_euler_factor chi p s <> c_zero /\
    c_lim (fun K => c_sum (c_pow (c_mul (cyl_decode (chi p)) (nat_cpow_neg p s))) K)
          (twisted_euler_factor chi p s).
Proof.
  intros M chi p s Hchi Hp Hsg.
  pose proof (char_phase_absorption_exact M chi p s Hchi Hp) as Habs.
  destruct (chi p) as [| r th] eqn:Hcp.
  - destruct Habs as [_ [Hmul0 Hfac1]].
    rewrite Hmul0, Hfac1.
    split.
    + intro Hz; unfold c_one, c_zero in Hz; inversion Hz; lra.
    + assert (Hsum1 : forall K : nat, c_sum (c_pow c_zero) (S K) = c_one).
      { induction K as [| K' IH].
        - cbn [c_sum c_pow]; unfold c_add, c_zero, c_one; cbn [fst snd]; f_equal; ring.
        - cbn [c_sum c_pow] in *; rewrite IH.
          destruct (c_pow c_zero K') as [a b].
          unfold c_mul, c_add, c_zero, c_one; cbn [fst snd]; f_equal; ring. }
      split; intros eps Heps; exists 1%nat; intros n Hn;
        destruct n as [| n']; [lia | | lia |].
      * rewrite Hsum1; unfold R_dist, c_one; cbn [fst]; replace (1 - 1) with 0 by ring;
          rewrite Rabs_R0; exact Heps.
      * rewrite Hsum1; unfold R_dist, c_one; cbn [snd]; replace (0 - 0) with 0 by ring;
          rewrite Rabs_R0; exact Heps.
  - destruct Habs as [_ [_ [Hfst [Hmul [Hfac _]]]]].
    set (sp := (fst s, snd s - th / ln (INR p))) in *.
    rewrite Hmul, Hfac.
    assert (Hsg' : 1 <= fst sp) by (rewrite Hfst; exact Hsg).
    destruct (euler_factor_geometric_converges p sp Hp Hsg') as [_ [_ [Hnz Hlim]]].
    exact (conj Hnz Hlim).
Qed.

Theorem twisted_euler_partial_nonzero :
  forall (M : nat) (chi : nat -> cyl_val) (ps : list nat) (s : C),
    is_dirichlet_cyl M chi ->
    (forall p : nat, In p ps -> is_prime_nat p) ->
    1 <= fst s ->
    ~ c_is_zero (twisted_euler_partial chi ps s).
Proof.
  intros M chi ps s Hchi.
  induction ps as [| p pr IH]; intros Hps Hsg.
  - unfold twisted_euler_partial; cbn [fold_right]; intro Hz; unfold c_is_zero, c_one, c_zero in Hz; inversion Hz; lra.
  - unfold twisted_euler_partial; cbn [fold_right]; intro Hz.
    change (fold_right (fun p0 acc => c_mul (twisted_euler_factor chi p0 s) acc) c_one pr)
      with (twisted_euler_partial chi pr s) in Hz.
    assert (Hp : is_prime_nat p) by (apply Hps; left; reflexivity).
    assert (Hef : twisted_euler_factor chi p s <> c_zero)
      by exact (proj1 (twisted_euler_factor_geometric_converges M chi p s Hchi Hp Hsg)).
    assert (Hrest : ~ c_is_zero (twisted_euler_partial chi pr s))
      by (apply IH; [intros q Hq; apply Hps; right; exact Hq | exact Hsg]).
    apply Hrest; unfold c_is_zero in *.
    apply (proj2 (proj1 (c_is_zero_iff_norm _))).
    apply (proj1 (proj1 (c_is_zero_iff_norm _))) in Hz.
    rewrite c_norm2_mul in Hz.
    assert (Hef_n : c_norm2 (twisted_euler_factor chi p s) <> 0)
      by (intro Hn; apply Hef; apply (proj2 (proj1 (c_is_zero_iff_norm _))); exact Hn).
    destruct (Rmult_integral _ _ Hz); [contradiction | exact H].
Qed.

(** ========================================================================= *)
(** 2. CASE 1 + CASE 2 COMBINED: [L(zeta(s), chi)] WITH [w_p(s)]              *)
(** ========================================================================= *)

Definition zeta_subst_dirichlet_partial (chi : nat -> cyl_val) (Z : C) (N : nat) : C :=
  dirichlet_L_partial chi Z N.

Definition zeta_subst_euler_partial (chi : nat -> cyl_val) (ps : list nat) (Z : C) : C :=
  twisted_euler_partial chi ps Z.

Theorem zeta_subst_prime_local_real_invariant :
  forall (M : nat) (chi : nat -> cyl_val) (Z : C) (p : nat) (r th : R),
    is_dirichlet_cyl M chi ->
    is_prime_nat p ->
    chi p = cyl_finite r th ->
    let wp := (fst Z, snd Z - th / ln (INR p)) in
    fst wp = fst Z /\
    twisted_euler_factor chi p Z = euler_factor p wp.
Proof.
  intros M chi Z p r th Hchi Hp Hcp wp.
  pose proof (char_phase_absorption_exact M chi p Z Hchi Hp) as Habs.
  rewrite Hcp in Habs.
  destruct Habs as [_ [_ [Hfst [_ [Hfac _]]]]].
  exact (conj Hfst Hfac).
Qed.

Theorem zeta_subst_L_converges_re_zeta_gt_1 :
  forall (M : nat) (chi : nat -> cyl_val) (Z : C),
    is_dirichlet_cyl M chi ->
    1 < fst Z ->
    (exists L : C, c_lim (zeta_subst_dirichlet_partial chi Z) L) /\
    (forall ps : list nat,
       (forall p : nat, In p ps -> is_prime_nat p) ->
       ~ c_is_zero (zeta_subst_euler_partial chi ps Z)).
Proof.
  intros M chi Z Hchi HZ.
  split.
  - exact (dirichlet_L_converges_re_gt_1 M chi Z Hchi HZ).
  - intros ps Hps; exact (twisted_euler_partial_nonzero M chi ps Z Hchi Hps (Rlt_le _ _ HZ)).
Qed.

Theorem zeta_subst_nonprincipal_L_converges_in_zeta_strip :
  forall (M : nat) (chi : nat -> cyl_val) (Z : C),
    is_dirichlet_cyl M chi ->
    char_sum chi M = c_zero ->
    0 < fst Z ->
    exists L : C, c_lim (zeta_subst_dirichlet_partial chi Z) L.
Proof.
  intros M chi Z Hchi Hzero HZ.
  exact (dirichlet_L_converges_re_pos M chi Z Hchi Hzero HZ).
Qed.

(** Concrete real-[sg > 1] instantiation: [Z = zeta(sg) >= 1 + 2^(-sg) > 1],
    so [L(zeta(sg), chi)] converges and every finite twisted Euler product is
    nonzero for ALL Dirichlet cylinder characters [chi] simultaneously. *)
Theorem zeta_subst_real_gt_1_converges :
  forall sg : R,
    1 < sg ->
    exists Z : C,
      c_lim (zeta_partial (sg, 0)) Z /\
      1 < fst Z /\
      snd Z = 0 /\
      forall (M : nat) (chi : nat -> cyl_val),
        is_dirichlet_cyl M chi ->
        (exists L : C, c_lim (zeta_subst_dirichlet_partial chi Z) L) /\
        (forall ps : list nat,
           (forall p : nat, In p ps -> is_prime_nat p) ->
           ~ c_is_zero (zeta_subst_euler_partial chi ps Z)).
Proof.
  intros sg Hsg.
  destruct (zeta_converges_re_gt_1 (sg, 0) Hsg) as [Z [HLr HLi]].
  assert (Hre_ge : forall N : nat, (2 <= N)%nat ->
    1 + exp (- sg * ln 2) <= fst (zeta_partial (sg, 0) N)).
  { induction N as [| k IH]; intro HN; [lia |].
    destruct k as [| k']; [lia |].
    destruct k' as [| k''].
    - unfold zeta_partial, c_sum_from1; cbn [c_sum]; unfold c_add, c_zero, nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re; cbn [fst snd].
      change (INR 1) with 1; replace (INR 2) with 2 by (cbn [INR]; ring).
      rewrite ln_1, !cval_exp_0_1.
      replace (- sg * 0) with 0 by ring; replace (- 0 * 0) with 0 by ring; replace (- 0 * ln 2) with 0 by ring.
      rewrite exp_0, cos_0; lra.
    - pose proof (IH ltac:(lia)) as Hprev.
      unfold zeta_partial, c_sum_from1 in *.
      change (c_sum (fun k0 : nat => nat_cpow_neg (S k0) (sg, 0)) (S (S (S k''))))
        with (c_add (c_sum (fun k0 : nat => nat_cpow_neg (S k0) (sg, 0)) (S (S k'')))
                    (nat_cpow_neg (S (S (S k''))) (sg, 0))).
      unfold c_add; cbn [fst].
      assert (Hterm_nn : 0 <= fst (nat_cpow_neg (S (S (S k''))) (sg, 0))).
      { unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re; cbn [fst snd].
        rewrite cval_exp_0_1.
        replace (- 0 * ln (INR (S (S (S k''))))) with 0 by ring.
        rewrite cos_0, Rmult_1_r; left; apply exp_pos. }
      lra. }
  assert (Him_eq : forall N : nat, snd (zeta_partial (sg, 0) N) = 0).
  { induction N as [| k IH].
    - reflexivity.
    - unfold zeta_partial, c_sum_from1 in *; cbn [c_sum]; unfold c_add; cbn [snd]; rewrite IH.
      unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_im; cbn [fst snd].
      replace (- 0 * ln (INR (S k))) with 0 by ring.
      rewrite sin_0; ring. }
  assert (HZ_gt1 : 1 < fst Z).
  { set (lo := 1 + exp (- sg * ln 2)).
    assert (Hlo_gt1 : 1 < lo) by (unfold lo; pose proof (exp_pos (- sg * ln 2)); lra).
    destruct (Rlt_or_le (fst Z) lo) as [Hlt | Hge]; [| lra].
    exfalso.
    destruct (HLr ((lo - fst Z) / 2) ltac:(lra)) as [N HN].
    specialize (HN (Nat.max N 2%nat) (Nat.le_max_l _ _)).
    pose proof (Hre_ge (Nat.max N 2%nat) (Nat.le_max_r _ _)).
    unfold R_dist in HN.
    assert (fst (zeta_partial (sg, 0) (Nat.max N 2%nat)) - fst Z < (lo - fst Z) / 2)
      by (eapply Rle_lt_trans; [apply Rle_abs | exact HN]).
    unfold lo in *; lra. }
  assert (HZ_im0 : snd Z = 0).
  { destruct (Req_dec (snd Z) 0) as [Heq | Hne]; [exact Heq |].
    exfalso.
    destruct (HLi (Rabs (snd Z) / 2) ltac:(pose proof (Rabs_pos_lt _ Hne); lra)) as [N HN].
    specialize (HN N (le_n N)).
    rewrite Him_eq in HN; unfold R_dist in HN.
    replace (0 - snd Z) with (- snd Z) in HN by ring; rewrite Rabs_Ropp in HN.
    pose proof (Rabs_pos_lt _ Hne); lra. }
  exists Z; split; [exact (conj HLr HLi) | split; [exact HZ_gt1 | split; [exact HZ_im0 |]]].
  intros M chi Hchi.
  exact (zeta_subst_L_converges_re_zeta_gt_1 M chi Z Hchi HZ_gt1).
Qed.

(** ========================================================================= *)
(** 3. EXACT GRH LEVEL-CURVE EQUIVALENCE & GLOBAL-SHIFT OBSTRUCTIONS          *)
(** ========================================================================= *)

Definition GRH_for_L (L_val : C -> C) : Prop :=
  forall w : C, in_critical_strip w -> c_is_zero (L_val w) -> fst w = 1 / 2.

(** Pure logical equivalence (axiom-free, [Closed under the global context]):
    composing [L(zeta(s), chi)] pulls [Re(w) = 1/2] back to [Re(zeta(s)) = 1/2]. *)
Theorem zeta_subst_grh_iff_level_curve :
  forall (zeta_fn L_val : C -> C),
    (GRH_for_L L_val ->
     forall s : C, in_critical_strip (zeta_fn s) ->
       c_is_zero (L_val (zeta_fn s)) -> fst (zeta_fn s) = 1 / 2) /\
    ((forall w : C, in_critical_strip w -> exists s : C, zeta_fn s = w) ->
     ((forall s : C, in_critical_strip (zeta_fn s) ->
         c_is_zero (L_val (zeta_fn s)) -> fst (zeta_fn s) = 1 / 2) <->
      GRH_for_L L_val)).
Proof.
  intros zeta_fn L_val.
  split.
  - intros Hgrh s Hstrip Hz; exact (Hgrh (zeta_fn s) Hstrip Hz).
  - intro Hsurj; split.
    + intros Hcurve w Hstrip Hz.
      destruct (Hsurj w Hstrip) as [s Hs]; rewrite <- Hs in *.
      exact (Hcurve s Hstrip Hz).
    + intros Hgrh s Hstrip Hz; exact (Hgrh (zeta_fn s) Hstrip Hz).
Qed.

(** No single global vertical shift [s |-> s + i*dt] can match a ramified prime. *)
Theorem global_shift_fails_ramified_prime :
  forall (chi : nat -> cyl_val) (p : nat) (s : C) (dt : R),
    chi p = cyl_zero ->
    c_mul (cyl_decode (chi p)) (nat_cpow_neg p s) <> nat_cpow_neg p (fst s, snd s + dt).
Proof.
  intros chi p [sg t] dt Hcp Heq.
  rewrite Hcp in Heq.
  apply (f_equal c_abs) in Heq.
  assert (Hlhs : c_abs (c_mul (cyl_decode cyl_zero) (nat_cpow_neg p (sg, t))) = 0).
  { destruct (nat_cpow_neg p (sg, t)) as [a b].
    unfold cyl_decode, c_mul, c_abs, c_norm2; cbn [fst snd].
    replace ((0 * a - 0 * b) * (0 * a - 0 * b) + (0 * b + 0 * a) * (0 * b + 0 * a)) with 0 by ring.
    apply sqrt_0. }
  rewrite Hlhs, nat_cpow_neg_abs in Heq; cbn [fst] in Heq.
  pose proof (exp_pos (- sg * ln (INR p))); lra.
Qed.

(** Pure arithmetic obstruction ([Closed under the global context]):
    [3^a <> 5^b] for all [a >= 1], explaining why no single shift reproduces
    independent prime phases via [p^(-i*dt)]. *)
Theorem pow3_ne_pow5_exact :
  forall a b : nat, (1 <= a)%nat -> Nat.pow 3 a <> Nat.pow 5 b.
Proof.
  intros a b Ha Heq.
  assert (Hdiv3 : (Nat.pow 3 a mod 3 = 0)%nat).
  { destruct a as [| a']; [lia |].
    cbn [Nat.pow].
    rewrite Nat.mul_comm, Nat.Div0.mod_mul; reflexivity. }
  assert (Hndiv3 : (Nat.pow 5 b mod 3 <> 0)%nat).
  { clear Heq Hdiv3; induction b as [| b' IH].
    - discriminate.
    - cbn [Nat.pow].
      rewrite Nat.Div0.mul_mod.
      destruct (Nat.pow 5 b' mod 3)%nat as [| [| [| r]]] eqn:Hmod; try contradiction; try discriminate.
      assert (Hlt : (Nat.pow 5 b' mod 3 < 3)%nat) by (apply Nat.mod_upper_bound; lia).
      rewrite Hmod in Hlt; lia. }
  rewrite Heq in Hdiv3; exact (Hndiv3 Hdiv3).
Qed.
