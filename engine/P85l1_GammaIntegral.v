(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85l1_GammaIntegral.v — Complex Powers t^s, Complex Gamma Integral,
    and Mellin Scaling Law (P85 sum/ops series).

    Builds on `P85f_ComplexDirichlet` and `P85g3_ImproperPosIntegral`:
      1. Complex power `r_cpow t s := (exp (Re s * ln t) * cos (Im s * ln t),
                                       exp (Re s * ln t) * sin (Im s * ln t))`
         for `t > 0`, with multiplicative/additive laws, continuity, non-vanishing,
         link to `nat_cpow_neg`, and exact complex FTC `RiemannInt_r_cpow_haar`.
      2. Complex improper integral predicate `c_improper_int_pos` with additivity,
         complex scalar multiplication, and Haar scaling.
      3. Constructive complex Gamma function `gamma_val_sig s Hs` for `0 < Re(s)`:
         `Gamma(s) = int_0^infty exp(-t) * t^(s-1) dt`, proved via the elementary
         domination `exp(p * ln t) <= M * exp(t / 2)` on `[1, infty)`.
      4. Mellin scaling law (`gamma_mellin_exp`):
         `int_0^infty exp(-c*t) * t^(s-1) dt = c^(-s) * Gamma(s)` (`c > 0`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        P85f_ComplexDirichlet P85g1_RiemannCalculus P85g3_ImproperPosIntegral.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPLEX POWER t^s ON THE SBP CONTINUOUS CYLINDER (c_exp_cyl)           *)
(** ========================================================================= *)

Definition r_cpow (t : R) (s : C) : C :=
  c_exp_cyl (fst s * ln t) (snd s * ln t).

Lemma r_cpow_cartesian : forall t s,
  r_cpow t s = (exp (fst s * ln t) * cos (snd s * ln t),
                exp (fst s * ln t) * sin (snd s * ln t)).
Proof.
  intros t [x y]. unfold r_cpow, c_exp_cyl, P00R_CylinderEquivalence.cyl_decode, ccx_re, ccx_im, cval_exp; cbn [fst snd].
  replace ((x * ln t - 0) / 1) with (x * ln t) by field. reflexivity.
Qed.

Lemma r_cpow_1 : forall s, r_cpow 1 s = c_one.
Proof.
  intros s. rewrite r_cpow_cartesian. unfold c_one.
  rewrite ln_1, !Rmult_0_r, exp_0, cos_0, sin_0. f_equal; ring.
Qed.

Lemma r_cpow_mul_base : forall a b s,
  0 < a -> 0 < b ->
  r_cpow (a * b) s = c_mul (r_cpow a s) (r_cpow b s).
Proof.
  intros a b [x y] Ha Hb. unfold r_cpow; cbn [fst snd].
  rewrite ln_mult by assumption.
  replace (x * (ln a + ln b)) with (cline_add 0 (x * ln a) (x * ln b)) by (unfold cline_add; ring).
  replace (y * (ln a + ln b)) with (y * ln a + y * ln b) by ring.
  apply c_exp_cyl_add.
Qed.

Lemma r_cpow_inv_base : forall t s,
  0 < t ->
  r_cpow (/ t) s = r_cpow t (- fst s, - snd s).
Proof.
  intros t [x y] Ht. unfold r_cpow; cbn [fst snd].
  rewrite ln_Rinv by exact Ht.
  f_equal; ring.
Qed.

Lemma r_cpow_add_exp : forall t s1 s2,
  r_cpow t (c_add s1 s2) = c_mul (r_cpow t s1) (r_cpow t s2).
Proof.
  intros t [x1 y1] [x2 y2]. unfold r_cpow, c_add; cbn [fst snd].
  replace ((x1 + x2) * ln t) with (cline_add 0 (x1 * ln t) (x2 * ln t)) by (unfold cline_add; ring).
  replace ((y1 + y2) * ln t) with (y1 * ln t + y2 * ln t) by ring.
  apply c_exp_cyl_add.
Qed.

Lemma r_cpow_abs : forall t s,
  c_abs (r_cpow t s) = exp (fst s * ln t).
Proof.
  intros t s. apply c_exp_cyl_abs.
Qed.

Lemma r_cpow_norm2 : forall t s,
  c_norm2 (r_cpow t s) = exp (fst s * ln t) * exp (fst s * ln t).
Proof.
  intros t s. pose proof (r_cpow_abs t s) as Ha. unfold c_abs in Ha.
  rewrite <- (sqrt_sqrt (c_norm2 (r_cpow t s))) by apply c_norm2_nonneg.
  rewrite Ha. reflexivity.
Qed.

Lemma r_cpow_nonzero : forall t s,
  r_cpow t s <> c_zero.
Proof.
  intros t s. apply c_exp_cyl_nonzero.
Qed.

Lemma r_cpow_nat_neg : forall n s,
  (1 <= n)%nat ->
  r_cpow (INR n) (- fst s, - snd s) = nat_cpow_neg n s.
Proof.
  intros n s _. reflexivity.
Qed.

Lemma continuity_pt_ext_fun : forall (f g : R -> R) t,
  (forall u, f u = g u) -> continuity_pt g t -> continuity_pt f t.
Proof.
  intros f g t Hfg Hg eps Heps.
  destruct (Hg eps Heps) as [d [Hd H]]. exists d. split; [exact Hd |].
  intros x Hx. rewrite !Hfg. apply H; exact Hx.
Qed.

Lemma derivable_pt_lim_ext_fun : forall (f g : R -> R) t l,
  (forall u, f u = g u) -> derivable_pt_lim g t l -> derivable_pt_lim f t l.
Proof.
  intros f g t l Hfg Hg eps Heps.
  destruct (Hg eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
  rewrite !Hfg. apply Hd; assumption.
Qed.

Lemma r_cpow_re_cont : forall s t,
  0 < t -> continuity_pt (fun x => fst (r_cpow x s)) t.
Proof.
  intros [x y] t Ht.
  apply (continuity_pt_ext_fun _ (fun u => exp (x * ln u) * cos (y * ln u)) t).
  - intros u. rewrite r_cpow_cartesian. reflexivity.
  - apply continuity_pt_mult.
    + apply (continuity_pt_comp (fun u => x * ln u) exp t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; exact Ht.
      * apply derivable_continuous_pt; exists (exp (x * ln t)); apply derivable_pt_lim_exp.
    + apply (continuity_pt_comp (fun u => y * ln u) cos t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; exact Ht.
      * apply derivable_continuous_pt; exists (- sin (y * ln t)); apply derivable_pt_lim_cos.
Qed.

Lemma r_cpow_im_cont : forall s t,
  0 < t -> continuity_pt (fun x => snd (r_cpow x s)) t.
Proof.
  intros [x y] t Ht.
  apply (continuity_pt_ext_fun _ (fun u => exp (x * ln u) * sin (y * ln u)) t).
  - intros u. rewrite r_cpow_cartesian. reflexivity.
  - apply continuity_pt_mult.
    + apply (continuity_pt_comp (fun u => x * ln u) exp t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; exact Ht.
      * apply derivable_continuous_pt; exists (exp (x * ln t)); apply derivable_pt_lim_exp.
    + apply (continuity_pt_comp (fun u => y * ln u) sin t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; exact Ht.
      * apply derivable_continuous_pt; exists (cos (y * ln t)); apply derivable_pt_lim_sin.
Qed.

Lemma r_cpow_re_deriv : forall s t,
  0 < t ->
  derivable_pt_lim (fun u => fst (r_cpow u s)) t
    ((fst s * fst (r_cpow t s) - snd s * snd (r_cpow t s)) / t).
Proof.
  intros [x y] t Ht.
  apply (derivable_pt_lim_ext_fun _ (fun u => exp (x * ln u) * cos (y * ln u)) t).
  - intros u. rewrite r_cpow_cartesian. reflexivity.
  - rewrite r_cpow_cartesian; cbn [fst snd].
    assert (H1 : derivable_pt_lim (fun u => exp (x * ln u)) t (exp (x * ln t) * (x * / t))).
    { apply (derivable_pt_lim_comp (fun u => x * ln u) exp t (x * / t) (exp (x * ln t))).
      - apply derivable_pt_lim_scal; apply derivable_pt_lim_ln; exact Ht.
      - apply derivable_pt_lim_exp. }
    assert (H2 : derivable_pt_lim (fun u => cos (y * ln u)) t ((- sin (y * ln t)) * (y * / t))).
    { apply (derivable_pt_lim_comp (fun u => y * ln u) cos t (y * / t) (- sin (y * ln t))).
      - apply derivable_pt_lim_scal; apply derivable_pt_lim_ln; exact Ht.
      - apply derivable_pt_lim_cos. }
    replace ((x * (exp (x * ln t) * cos (y * ln t)) - y * (exp (x * ln t) * sin (y * ln t))) / t)
      with (exp (x * ln t) * (x * / t) * cos (y * ln t) +
            exp (x * ln t) * (- sin (y * ln t) * (y * / t))) by (field; lra).
    exact (derivable_pt_lim_mult _ _ t _ _ H1 H2).
Qed.

Lemma r_cpow_im_deriv : forall s t,
  0 < t ->
  derivable_pt_lim (fun u => snd (r_cpow u s)) t
    ((fst s * snd (r_cpow t s) + snd s * fst (r_cpow t s)) / t).
Proof.
  intros [x y] t Ht.
  apply (derivable_pt_lim_ext_fun _ (fun u => exp (x * ln u) * sin (y * ln u)) t).
  - intros u. rewrite r_cpow_cartesian. reflexivity.
  - rewrite r_cpow_cartesian; cbn [fst snd].
    assert (H1 : derivable_pt_lim (fun u => exp (x * ln u)) t (exp (x * ln t) * (x * / t))).
    { apply (derivable_pt_lim_comp (fun u => x * ln u) exp t (x * / t) (exp (x * ln t))).
      - apply derivable_pt_lim_scal; apply derivable_pt_lim_ln; exact Ht.
      - apply derivable_pt_lim_exp. }
    assert (H2 : derivable_pt_lim (fun u => sin (y * ln u)) t (cos (y * ln t) * (y * / t))).
    { apply (derivable_pt_lim_comp (fun u => y * ln u) sin t (y * / t) (cos (y * ln t))).
      - apply derivable_pt_lim_scal; apply derivable_pt_lim_ln; exact Ht.
      - apply derivable_pt_lim_sin. }
    replace ((x * (exp (x * ln t) * sin (y * ln t)) + y * (exp (x * ln t) * cos (y * ln t))) / t)
      with (exp (x * ln t) * (x * / t) * sin (y * ln t) +
            exp (x * ln t) * (cos (y * ln t) * (y * / t))) by (field; lra).
    exact (derivable_pt_lim_mult _ _ t _ _ H1 H2).
Qed.

(** Complex FTC for `int_a^b t^s / t dt = (b^s - a^s) / s` (`s <> 0`, `0 < a <= b`). *)
Theorem RiemannInt_r_cpow_haar : forall s a b
  (pr_re : Riemann_integrable (fun t => fst (r_cpow t s) / t) a b)
  (pr_im : Riemann_integrable (fun t => snd (r_cpow t s) / t) a b),
  s <> c_zero -> 0 < a -> a <= b ->
  (RiemannInt pr_re, RiemannInt pr_im) =
    c_mul (c_inv s) (c_sub (r_cpow b s) (r_cpow a s)).
Proof.
  intros [x y] a b pr_re pr_im Hnz Ha Hab.
  assert (Hn2 : 0 < x * x + y * y).
  { destruct (Req_dec x 0) as [-> | Hx]; [destruct (Req_dec y 0) as [-> | Hy]; [exfalso; apply Hnz; reflexivity | nra] | nra]. }
  assert (Hre_eq : RiemannInt pr_re = fst (c_mul (c_inv (x, y)) (c_sub (r_cpow b (x, y)) (r_cpow a (x, y))))).
  { set (F := fun u => (x * fst (r_cpow u (x, y)) + y * snd (r_cpow u (x, y))) / (x * x + y * y)).
    assert (Hcont : forall t, a <= t <= b -> continuity_pt (fun u => fst (r_cpow u (x, y)) / u) t).
    { intros t Ht. unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra. }
    assert (Hderiv : forall t, a <= t <= b -> derivable_pt_lim F t (fst (r_cpow t (x, y)) / t)).
    { intros t Ht. assert (Ht0 : 0 < t) by lra.
      pose proof (r_cpow_re_deriv (x, y) t Ht0) as Hd1; simpl in Hd1.
      pose proof (r_cpow_im_deriv (x, y) t Ht0) as Hd2; simpl in Hd2.
      assert (Hsum : derivable_pt_lim
        (fun u => / (x * x + y * y) * (x * fst (r_cpow u (x, y)) + y * snd (r_cpow u (x, y)))) t
        (/ (x * x + y * y) * (x * ((x * fst (r_cpow t (x, y)) - y * snd (r_cpow t (x, y))) / t) +
                              y * ((x * snd (r_cpow t (x, y)) + y * fst (r_cpow t (x, y))) / t)))).
      { apply derivable_pt_lim_scal. apply derivable_pt_lim_plus; apply derivable_pt_lim_scal; assumption. }
      replace (/ (x * x + y * y) * (x * ((x * fst (r_cpow t (x, y)) - y * snd (r_cpow t (x, y))) / t) +
                                    y * ((x * snd (r_cpow t (x, y)) + y * fst (r_cpow t (x, y))) / t)))
        with (fst (r_cpow t (x, y)) / t) in Hsum by (field; split; lra).
      intros eps Heps. destruct (Hsum eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
      unfold F.
      replace (((x * fst (r_cpow (t + h) (x, y)) + y * snd (r_cpow (t + h) (x, y))) / (x * x + y * y) -
                (x * fst (r_cpow t (x, y)) + y * snd (r_cpow t (x, y))) / (x * x + y * y)) / h)
        with ((/ (x * x + y * y) * (x * fst (r_cpow (t + h) (x, y)) + y * snd (r_cpow (t + h) (x, y))) -
               / (x * x + y * y) * (x * fst (r_cpow t (x, y)) + y * snd (r_cpow t (x, y)))) / h)
        by (field; split; lra).
      apply Hd; assumption. }
    rewrite (RiemannInt_ftc _ F a b pr_re Hab Hcont Hderiv).
    unfold F, c_mul, c_inv, c_sub, c_norm2; simpl. field; lra. }
  assert (Him_eq : RiemannInt pr_im = snd (c_mul (c_inv (x, y)) (c_sub (r_cpow b (x, y)) (r_cpow a (x, y))))).
  { set (F := fun u => (x * snd (r_cpow u (x, y)) - y * fst (r_cpow u (x, y))) / (x * x + y * y)).
    assert (Hcont : forall t, a <= t <= b -> continuity_pt (fun u => snd (r_cpow u (x, y)) / u) t).
    { intros t Ht. unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra. }
    assert (Hderiv : forall t, a <= t <= b -> derivable_pt_lim F t (snd (r_cpow t (x, y)) / t)).
    { intros t Ht. assert (Ht0 : 0 < t) by lra.
      pose proof (r_cpow_re_deriv (x, y) t Ht0) as Hd1; simpl in Hd1.
      pose proof (r_cpow_im_deriv (x, y) t Ht0) as Hd2; simpl in Hd2.
      assert (Hsum : derivable_pt_lim
        (fun u => / (x * x + y * y) * (x * snd (r_cpow u (x, y)) - y * fst (r_cpow u (x, y)))) t
        (/ (x * x + y * y) * (x * ((x * snd (r_cpow t (x, y)) + y * fst (r_cpow t (x, y))) / t) -
                              y * ((x * fst (r_cpow t (x, y)) - y * snd (r_cpow t (x, y))) / t)))).
      { apply derivable_pt_lim_scal. apply derivable_pt_lim_minus; apply derivable_pt_lim_scal; assumption. }
      replace (/ (x * x + y * y) * (x * ((x * snd (r_cpow t (x, y)) + y * fst (r_cpow t (x, y))) / t) -
                                    y * ((x * fst (r_cpow t (x, y)) - y * snd (r_cpow t (x, y))) / t)))
        with (snd (r_cpow t (x, y)) / t) in Hsum by (field; split; lra).
      intros eps Heps. destruct (Hsum eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
      unfold F.
      replace (((x * snd (r_cpow (t + h) (x, y)) - y * fst (r_cpow (t + h) (x, y))) / (x * x + y * y) -
                (x * snd (r_cpow t (x, y)) - y * fst (r_cpow t (x, y))) / (x * x + y * y)) / h)
        with ((/ (x * x + y * y) * (x * snd (r_cpow (t + h) (x, y)) - y * fst (r_cpow (t + h) (x, y))) -
               / (x * x + y * y) * (x * snd (r_cpow t (x, y)) - y * fst (r_cpow t (x, y)))) / h)
        by (field; split; lra).
      apply Hd; assumption. }
    rewrite (RiemannInt_ftc _ F a b pr_im Hab Hcont Hderiv).
    unfold F, c_mul, c_inv, c_sub, c_norm2; simpl. field; lra. }
  rewrite Hre_eq, Him_eq. destruct (c_mul (c_inv (x, y)) (c_sub (r_cpow b (x, y)) (r_cpow a (x, y)))); reflexivity.
Qed.

(** ========================================================================= *)
(** 2. COMPLEX IMPROPER INTEGRALS ON (0, infty)                               *)
(** ========================================================================= *)

Definition c_improper_int_pos (f : R -> C) (L : C) : Prop :=
  improper_int_pos (fun t => fst (f t)) (fst L) /\
  improper_int_pos (fun t => snd (f t)) (snd L).

Lemma c_improper_int_pos_unique : forall f L1 L2,
  c_improper_int_pos f L1 -> c_improper_int_pos f L2 -> L1 = L2.
Proof.
  intros f [a1 b1] [a2 b2] [Hr1 Hi1] [Hr2 Hi2]; simpl in *.
  f_equal; [exact (improper_int_pos_unique _ _ _ Hr1 Hr2)
           | exact (improper_int_pos_unique _ _ _ Hi1 Hi2)].
Qed.

Lemma c_improper_int_pos_add : forall f g Lf Lg,
  c_improper_int_pos f Lf -> c_improper_int_pos g Lg ->
  c_improper_int_pos (fun t => c_add (f t) (g t)) (c_add Lf Lg).
Proof.
  intros f g [fr fi] [gr gi] [Hfr Hfi] [Hgr Hgi]; unfold c_improper_int_pos, c_add in *; simpl in *.
  split; apply improper_int_pos_add; assumption.
Qed.

Lemma c_improper_int_pos_cmul : forall c f L,
  c_improper_int_pos f L ->
  c_improper_int_pos (fun t => c_mul c (f t)) (c_mul c L).
Proof.
  intros [cr ci] f [Lr Li] [Hr Hi]; unfold c_improper_int_pos, c_mul in *; simpl in *.
  split.
  - replace (cr * Lr - ci * Li) with (cr * Lr + (- ci) * Li) by ring.
    assert (H1 := improper_int_pos_scale cr _ _ Hr).
    assert (H2 := improper_int_pos_scale (- ci) _ _ Hi).
    assert (H3 := improper_int_pos_add _ _ _ _ H1 H2).
    destruct H3 as [a0 [a1 [[Hri0 Hcv0] [[Hri1 Hcv1] Heq]]]].
    exists a0, a1. split; [| split; [| exact Heq]].
    + apply (improper_int_0_1_ext (fun t => cr * fst (f t) + - ci * snd (f t))
               (fun t => cr * fst (f t) - ci * snd (f t)) a0);
        [intros t _; ring | intros a Ha; destruct (Hri0 a Ha) as [pr]; constructor;
         apply (Riemann_integrable_ext_fun (fun t => cr * fst (f t) + - ci * snd (f t)) _ a 1); [intros t; ring | exact pr] | split; assumption].
    + apply (improper_int_1_inf_ext (fun t => cr * fst (f t) + - ci * snd (f t))
               (fun t => cr * fst (f t) - ci * snd (f t)) a1);
        [intros t _; ring | intros B HB; destruct (Hri1 B HB) as [pr]; constructor;
         apply (Riemann_integrable_ext_fun (fun t => cr * fst (f t) + - ci * snd (f t)) _ 1 B); [intros t; ring | exact pr] | split; assumption].
  - apply improper_int_pos_add; apply improper_int_pos_scale; assumption.
Qed.

(** ========================================================================= *)
(** 3. ELEMENTARY POWER-VS-EXPONENTIAL DOMINATION & GAMMA CONVERGENCE         *)
(** ========================================================================= *)

Lemma exp_dom_power : forall p : R,
  exists M : R, 0 < M /\ forall t, 1 <= t -> exp (p * ln t) <= M * exp (t / 2).
Proof.
  intros p. destruct (Rle_lt_dec p 0) as [Hp | Hp].
  - exists 1. split; [lra | intros t Ht].
    rewrite Rmult_1_l.
    assert (Hln : 0 <= ln t) by (rewrite <- ln_1; destruct Ht as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
    destruct (Rle_lt_dec (p * ln t) (t / 2)) as [Hle | Hgt]; [| nra].
    destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
  - exists (exp (p * ln (2 * p))). split; [apply exp_pos | intros t Ht].
    rewrite <- exp_plus.
    assert (Hu : 0 < t / (2 * p)) by (apply Rdiv_lt_0_compat; lra).
    assert (Heu : t / (2 * p) < exp (t / (2 * p)))
      by (pose proof (exp_ineq1 (t / (2 * p)) ltac:(lra)); lra).
    assert (Hlnu : ln (t / (2 * p)) < t / (2 * p)).
    { rewrite <- (ln_exp (t / (2 * p))) at 2. apply ln_increasing; [exact Hu | exact Heu]. }
    unfold Rdiv in Hlnu; rewrite ln_mult, ln_Rinv in Hlnu by (try apply Rinv_0_lt_compat; lra).
    assert (Hmul : p * (ln t + - ln (2 * p)) < p * (t * / (2 * p))) by nra.
    replace (p * (t * / (2 * p))) with (t / 2) in Hmul by (field; lra).
    left; apply exp_increasing. nra.
Qed.

Definition gamma_integrand (s : C) (t : R) : C :=
  c_scale (exp (- t) / t) (r_cpow t s).

Lemma gamma_integrand_cont : forall s t,
  0 < t ->
  continuity_pt (fun u => fst (gamma_integrand s u)) t /\
  continuity_pt (fun u => snd (gamma_integrand s u)) t.
Proof.
  intros s t Ht. unfold gamma_integrand, c_scale; simpl.
  assert (Hc : continuity_pt (fun u => exp (- u) / u) t).
  { unfold Rdiv; apply continuity_pt_mult.
    - apply (continuity_pt_comp Ropp exp t).
      + apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
        intros h Hh _; replace ((- (t + h) - - t) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps.
      + apply derivable_continuous_pt; exists (exp (- t)); apply derivable_pt_lim_exp.
    - apply continuity_pt_inv_pos; exact Ht. }
  split; apply continuity_pt_mult; try exact Hc; [apply r_cpow_re_cont | apply r_cpow_im_cont]; exact Ht.
Qed.

Theorem gamma_val_sig : forall s,
  0 < fst s ->
  {G : C | c_improper_int_pos (gamma_integrand s) G}.
Proof.
  intros [x y] Hx; simpl in Hx.
  assert (Hre_cont : forall t, 0 < t -> continuity_pt (fun u => fst (gamma_integrand (x, y) u)) t)
    by (intros t Ht; exact (proj1 (gamma_integrand_cont (x, y) t Ht))).
  assert (Him_cont : forall t, 0 < t -> continuity_pt (fun u => snd (gamma_integrand (x, y) u)) t)
    by (intros t Ht; exact (proj2 (gamma_integrand_cont (x, y) t Ht))).
  assert (Hdom0_re : forall t, 0 < t <= 1 ->
    Rabs (fst (gamma_integrand (x, y) t)) <= exp ((x - 1) * ln t)).
  { intros t Ht. unfold gamma_integrand, c_scale; rewrite r_cpow_cartesian; cbn [fst snd].
    replace ((exp (- t) / t) * (exp (x * ln t) * cos (y * ln t)))
      with (exp (- t) * exp ((x - 1) * ln t) * cos (y * ln t)).
    - rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t))) by (left; apply exp_pos).
      rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
      assert (He1 : exp (- t) <= 1) by (rewrite <- exp_0; left; apply exp_increasing; lra).
      pose proof (COS_bound (y * ln t)) as [Hc1 Hc2].
      assert (Hca : Rabs (cos (y * ln t)) <= 1) by (apply Rabs_le; lra).
      pose proof (exp_pos (- t)). pose proof (exp_pos ((x - 1) * ln t)).
      pose proof (Rabs_pos (cos (y * ln t))).
      assert (Hpos_e : 0 < exp (- t) * exp ((x - 1) * ln t)) by nra.
      assert (Hp1 : exp (- t) * exp ((x - 1) * ln t) <= exp ((x - 1) * ln t)) by nra.
      assert (Hp2 : exp (- t) * exp ((x - 1) * ln t) * Rabs (cos (y * ln t)) <=
                   exp (- t) * exp ((x - 1) * ln t) * 1) by nra.
      lra.
    - replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring.
      rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra. field; lra. }
  assert (Hdom0_im : forall t, 0 < t <= 1 ->
    Rabs (snd (gamma_integrand (x, y) t)) <= exp ((x - 1) * ln t)).
  { intros t Ht. unfold gamma_integrand, c_scale; rewrite r_cpow_cartesian; cbn [fst snd].
    replace ((exp (- t) / t) * (exp (x * ln t) * sin (y * ln t)))
      with (exp (- t) * exp ((x - 1) * ln t) * sin (y * ln t)).
    - rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t))) by (left; apply exp_pos).
      rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
      assert (He1 : exp (- t) <= 1) by (rewrite <- exp_0; left; apply exp_increasing; lra).
      pose proof (SIN_bound (y * ln t)) as [Hs1 Hs2].
      assert (Hsa : Rabs (sin (y * ln t)) <= 1) by (apply Rabs_le; lra).
      pose proof (exp_pos (- t)). pose proof (exp_pos ((x - 1) * ln t)).
      pose proof (Rabs_pos (sin (y * ln t))).
      assert (Hpos_e : 0 < exp (- t) * exp ((x - 1) * ln t)) by nra.
      assert (Hp1 : exp (- t) * exp ((x - 1) * ln t) <= exp ((x - 1) * ln t)) by nra.
      assert (Hp2 : exp (- t) * exp ((x - 1) * ln t) * Rabs (sin (y * ln t)) <=
                   exp (- t) * exp ((x - 1) * ln t) * 1) by nra.
      lra.
    - replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring.
      rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra. field; lra. }
  assert (Hg0_cont : forall t, 0 < t -> continuity_pt (fun u => exp ((x - 1) * ln u)) t).
  { intros t Ht. apply (continuity_pt_comp (fun u => (x - 1) * ln u) exp t).
    - apply continuity_pt_scal; apply continuity_pt_ln_pos; exact Ht.
    - apply derivable_continuous_pt; exists (exp ((x - 1) * ln t)); apply derivable_pt_lim_exp. }
  destruct (improper_int_0_1_of_dom_sig _ _ (/ x) Hre_cont Hg0_cont Hdom0_re (improper_int_0_1_power x Hx))
    as [Lr0 HLr0].
  destruct (improper_int_0_1_of_dom_sig _ _ (/ x) Him_cont Hg0_cont Hdom0_im (improper_int_0_1_power x Hx))
    as [Li0 HLi0].
  assert (HLr1 : {L : R | improper_int_1_inf (fun u => fst (gamma_integrand (x, y) u)) L}).
  { set (M := if Rle_lt_dec (x - 1) 0 then 1 else exp ((x - 1) * ln (2 * (x - 1)))).
    assert (Hdom1 : forall t, 1 <= t -> Rabs (fst (gamma_integrand (x, y) t)) <= M * exp (- (1 / 2) * t)).
    { intros t Ht. unfold gamma_integrand, c_scale; rewrite r_cpow_cartesian; cbn [fst snd].
      replace ((exp (- t) / t) * (exp (x * ln t) * cos (y * ln t)))
        with (exp (- t) * exp ((x - 1) * ln t) * cos (y * ln t))
        by (replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring;
            rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra; field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t))) by (left; apply exp_pos).
      rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
      pose proof (COS_bound (y * ln t)) as [Hc1 Hc2].
      assert (Hca : Rabs (cos (y * ln t)) <= 1) by (apply Rabs_le; lra).
      assert (Hbt : exp ((x - 1) * ln t) <= M * exp (t / 2)).
      { unfold M. destruct (Rle_lt_dec (x - 1) 0) as [Hp | Hp].
        - rewrite Rmult_1_l.
          assert (Hln : 0 <= ln t) by (rewrite <- ln_1; destruct Ht as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
          left; apply exp_increasing; nra.
        - rewrite <- exp_plus.
          assert (Hu : 0 < t / (2 * (x - 1))) by (apply Rdiv_lt_0_compat; lra).
          assert (Heu : t / (2 * (x - 1)) < exp (t / (2 * (x - 1))))
            by (pose proof (exp_ineq1 (t / (2 * (x - 1))) ltac:(lra)); lra).
          assert (Hlnu : ln (t / (2 * (x - 1))) < t / (2 * (x - 1)))
            by (rewrite <- (ln_exp (t / (2 * (x - 1)))) at 2; apply ln_increasing; [exact Hu | exact Heu]).
          unfold Rdiv in Hlnu; rewrite ln_mult, ln_Rinv in Hlnu by (try apply Rinv_0_lt_compat; lra).
          assert (Hmul : (x - 1) * (ln t + - ln (2 * (x - 1))) < (x - 1) * (t * / (2 * (x - 1)))) by nra.
          replace ((x - 1) * (t * / (2 * (x - 1)))) with (t / 2) in Hmul by (field; lra).
          left; apply exp_increasing; nra. }
      replace (- (1 / 2) * t) with (- t + t / 2) by lra. rewrite exp_plus.
      pose proof (exp_pos (- t)). pose proof (exp_pos ((x - 1) * ln t)).
      pose proof (Rabs_pos (cos (y * ln t))).
      assert (Hpos_e : 0 < exp (- t) * exp ((x - 1) * ln t)) by nra.
      assert (Hp1 : exp (- t) * exp ((x - 1) * ln t) <= exp (- t) * (M * exp (t / 2))) by nra.
      assert (Hp2 : exp (- t) * exp ((x - 1) * ln t) * Rabs (cos (y * ln t)) <=
                    exp (- t) * exp ((x - 1) * ln t) * 1) by nra.
      replace (M * (exp (- t) * exp (t / 2))) with (exp (- t) * (M * exp (t / 2))) by ring.
      lra. }
    exact (improper_int_1_inf_of_dom_sig _ _ (M * (exp (- (1 / 2)) / (1 / 2)))
             (fun t Ht => Hre_cont t ltac:(lra)) Hdom1
             (improper_int_1_inf_scale M _ _ (improper_int_1_inf_exp_decay (1 / 2) ltac:(lra)))). }
  assert (HLi1 : {L : R | improper_int_1_inf (fun u => snd (gamma_integrand (x, y) u)) L}).
  { set (M := if Rle_lt_dec (x - 1) 0 then 1 else exp ((x - 1) * ln (2 * (x - 1)))).
    assert (Hdom1 : forall t, 1 <= t -> Rabs (snd (gamma_integrand (x, y) t)) <= M * exp (- (1 / 2) * t)).
    { intros t Ht. unfold gamma_integrand, c_scale; rewrite r_cpow_cartesian; cbn [fst snd].
      replace ((exp (- t) / t) * (exp (x * ln t) * sin (y * ln t)))
        with (exp (- t) * exp ((x - 1) * ln t) * sin (y * ln t))
        by (replace ((x - 1) * ln t) with (x * ln t + - ln t) by ring;
            rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra; field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq (exp (- t))) by (left; apply exp_pos).
      rewrite (Rabs_pos_eq (exp ((x - 1) * ln t))) by (left; apply exp_pos).
      pose proof (SIN_bound (y * ln t)) as [Hs1 Hs2].
      assert (Hsa : Rabs (sin (y * ln t)) <= 1) by (apply Rabs_le; lra).
      assert (Hbt : exp ((x - 1) * ln t) <= M * exp (t / 2)).
      { unfold M. destruct (Rle_lt_dec (x - 1) 0) as [Hp | Hp].
        - rewrite Rmult_1_l.
          assert (Hln : 0 <= ln t) by (rewrite <- ln_1; destruct Ht as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
          left; apply exp_increasing; nra.
        - rewrite <- exp_plus.
          assert (Hu : 0 < t / (2 * (x - 1))) by (apply Rdiv_lt_0_compat; lra).
          assert (Heu : t / (2 * (x - 1)) < exp (t / (2 * (x - 1))))
            by (pose proof (exp_ineq1 (t / (2 * (x - 1))) ltac:(lra)); lra).
          assert (Hlnu : ln (t / (2 * (x - 1))) < t / (2 * (x - 1)))
            by (rewrite <- (ln_exp (t / (2 * (x - 1)))) at 2; apply ln_increasing; [exact Hu | exact Heu]).
          unfold Rdiv in Hlnu; rewrite ln_mult, ln_Rinv in Hlnu by (try apply Rinv_0_lt_compat; lra).
          assert (Hmul : (x - 1) * (ln t + - ln (2 * (x - 1))) < (x - 1) * (t * / (2 * (x - 1)))) by nra.
          replace ((x - 1) * (t * / (2 * (x - 1)))) with (t / 2) in Hmul by (field; lra).
          left; apply exp_increasing; nra. }
      replace (- (1 / 2) * t) with (- t + t / 2) by lra. rewrite exp_plus.
      pose proof (exp_pos (- t)). pose proof (exp_pos ((x - 1) * ln t)).
      pose proof (Rabs_pos (sin (y * ln t))).
      assert (Hpos_e : 0 < exp (- t) * exp ((x - 1) * ln t)) by nra.
      assert (Hp1 : exp (- t) * exp ((x - 1) * ln t) <= exp (- t) * (M * exp (t / 2))) by nra.
      assert (Hp2 : exp (- t) * exp ((x - 1) * ln t) * Rabs (sin (y * ln t)) <=
                    exp (- t) * exp ((x - 1) * ln t) * 1) by nra.
      replace (M * (exp (- t) * exp (t / 2))) with (exp (- t) * (M * exp (t / 2))) by ring.
      lra. }
    exact (improper_int_1_inf_of_dom_sig _ _ (M * (exp (- (1 / 2)) / (1 / 2)))
             (fun t Ht => Him_cont t ltac:(lra)) Hdom1
             (improper_int_1_inf_scale M _ _ (improper_int_1_inf_exp_decay (1 / 2) ltac:(lra)))). }
  destruct HLr1 as [Lr1 HLr1], HLi1 as [Li1 HLi1].
  exists (Lr0 + Lr1, Li0 + Li1).
  split; simpl;
    [exists Lr0, Lr1; split; [exact HLr0 | split; [exact HLr1 | reflexivity]]
    | exists Li0, Li1; split; [exact HLi0 | split; [exact HLi1 | reflexivity]]].
Qed.

Definition gamma_val (s : C) (Hs : 0 < fst s) : C := proj1_sig (gamma_val_sig s Hs).

Lemma gamma_val_spec : forall s (Hs : 0 < fst s),
  c_improper_int_pos (gamma_integrand s) (gamma_val s Hs).
Proof. intros s Hs. exact (proj2_sig (gamma_val_sig s Hs)). Qed.

(** ========================================================================= *)
(** 4. MELLIN SCALING LAW: int_0^infty exp(-c*t) * t^(s-1) dt = c^(-s)*Gamma  *)
(** ========================================================================= *)

Theorem gamma_mellin_exp : forall c s G,
  0 < c ->
  c_improper_int_pos (gamma_integrand s) G ->
  c_improper_int_pos
    (fun t => c_scale (exp (- c * t) / t) (r_cpow t s))
    (c_mul (r_cpow c (- fst s, - snd s)) G).
Proof.
  intros c s G Hc HG.
  set (w := r_cpow c (- fst s, - snd s)).
  pose proof (c_improper_int_pos_cmul w _ G HG) as HwG.
  destruct HwG as [Hre Him].
  assert (Hre_s : improper_int_pos (fun t => fst (c_mul w (c_scale (exp (- (c * t))) (r_cpow (c * t) s))) / t)
                                   (fst (c_mul w G))).
  { apply improper_int_pos_scale_haar with (f := fun u => fst (c_mul w (c_scale (exp (- u)) (r_cpow u s))));
      [exact Hc | |].
    - intros u Hu. unfold c_mul, c_scale; simpl.
      assert (He : continuity_pt (fun y => exp (- y)) u).
      { apply (continuity_pt_comp Ropp exp u);
          [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
           intros h Hh _; replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
          | apply derivable_continuous_pt; exists (exp (- u)); apply derivable_pt_lim_exp]. }
      apply continuity_pt_minus; apply continuity_pt_scal; apply continuity_pt_mult;
        try exact He; [apply r_cpow_re_cont | apply r_cpow_im_cont]; exact Hu.
    - apply (improper_int_pos_ext (fun u => fst (c_mul w (gamma_integrand s u))) _ (fst (c_mul w G)));
        [intros u Hu; unfold gamma_integrand, c_mul, c_scale; simpl; field; lra | | | exact Hre].
      + intros a Ha. constructor. apply continuity_implies_RiemannInt; [lra |].
        intros u Hu. unfold Rdiv, c_mul, c_scale; simpl.
        apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
        assert (He : continuity_pt (fun y => exp (- y)) u).
        { apply (continuity_pt_comp Ropp exp u);
            [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
             intros h Hh _; replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
            | apply derivable_continuous_pt; exists (exp (- u)); apply derivable_pt_lim_exp]. }
        apply continuity_pt_minus; apply continuity_pt_scal; apply continuity_pt_mult;
          try exact He; [apply r_cpow_re_cont | apply r_cpow_im_cont]; lra.
      + intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
        intros u Hu. unfold Rdiv, c_mul, c_scale; simpl.
        apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
        assert (He : continuity_pt (fun y => exp (- y)) u).
        { apply (continuity_pt_comp Ropp exp u);
            [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
             intros h Hh _; replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
            | apply derivable_continuous_pt; exists (exp (- u)); apply derivable_pt_lim_exp]. }
        apply continuity_pt_minus; apply continuity_pt_scal; apply continuity_pt_mult;
          try exact He; [apply r_cpow_re_cont | apply r_cpow_im_cont]; lra. }
  assert (Him_s : improper_int_pos (fun t => snd (c_mul w (c_scale (exp (- (c * t))) (r_cpow (c * t) s))) / t)
                                   (snd (c_mul w G))).
  { apply improper_int_pos_scale_haar with (f := fun u => snd (c_mul w (c_scale (exp (- u)) (r_cpow u s))));
      [exact Hc | |].
    - intros u Hu. unfold c_mul, c_scale; simpl.
      assert (He : continuity_pt (fun y => exp (- y)) u).
      { apply (continuity_pt_comp Ropp exp u);
          [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
           intros h Hh _; replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
          | apply derivable_continuous_pt; exists (exp (- u)); apply derivable_pt_lim_exp]. }
      apply continuity_pt_plus; apply continuity_pt_scal; apply continuity_pt_mult;
        try exact He; [apply r_cpow_im_cont | apply r_cpow_re_cont]; exact Hu.
    - apply (improper_int_pos_ext (fun u => snd (c_mul w (gamma_integrand s u))) _ (snd (c_mul w G)));
        [intros u Hu; unfold gamma_integrand, c_mul, c_scale; simpl; field; lra | | | exact Him].
      + intros a Ha. constructor. apply continuity_implies_RiemannInt; [lra |].
        intros u Hu. unfold Rdiv, c_mul, c_scale; simpl.
        apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
        assert (He : continuity_pt (fun y => exp (- y)) u).
        { apply (continuity_pt_comp Ropp exp u);
            [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
             intros h Hh _; replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
            | apply derivable_continuous_pt; exists (exp (- u)); apply derivable_pt_lim_exp]. }
        apply continuity_pt_plus; apply continuity_pt_scal; apply continuity_pt_mult;
          try exact He; [apply r_cpow_im_cont | apply r_cpow_re_cont]; lra.
      + intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
        intros u Hu. unfold Rdiv, c_mul, c_scale; simpl.
        apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
        assert (He : continuity_pt (fun y => exp (- y)) u).
        { apply (continuity_pt_comp Ropp exp u);
            [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
             intros h Hh _; replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
            | apply derivable_continuous_pt; exists (exp (- u)); apply derivable_pt_lim_exp]. }
        apply continuity_pt_plus; apply continuity_pt_scal; apply continuity_pt_mult;
          try exact He; [apply r_cpow_im_cont | apply r_cpow_re_cont]; lra. }
  assert (Hcancel : forall t, 0 < t -> c_mul w (r_cpow (c * t) s) = r_cpow t s).
  { intros t Ht. rewrite r_cpow_mul_base by assumption.
    replace (c_mul w (c_mul (r_cpow c s) (r_cpow t s)))
      with (c_mul (c_mul w (r_cpow c s)) (r_cpow t s))
      by (destruct w, (r_cpow c s), (r_cpow t s); unfold c_mul; simpl; f_equal; ring).
    unfold w. rewrite <- r_cpow_add_exp.
    replace (c_add (- fst s, - snd s) s) with c_zero
      by (destruct s; unfold c_add, c_zero; simpl; f_equal; ring).
    replace (r_cpow c c_zero) with c_one
      by (rewrite r_cpow_cartesian; unfold c_zero, c_one; cbn [fst snd]; rewrite !Rmult_0_l, exp_0, cos_0, sin_0; f_equal; ring).
    destruct (r_cpow t s); unfold c_mul, c_one; simpl; f_equal; ring. }
  assert (Hcont_tgt : forall t, 0 < t ->
    continuity_pt (fun u => fst (c_scale (exp (- c * u) / u) (r_cpow u s))) t /\
    continuity_pt (fun u => snd (c_scale (exp (- c * u) / u) (r_cpow u s))) t).
  { intros t Ht. unfold c_scale; simpl.
    assert (He : continuity_pt (fun u => exp (- c * u) / u) t).
    { unfold Rdiv; apply continuity_pt_mult; [| apply continuity_pt_inv_pos; exact Ht].
      apply (continuity_pt_comp (fun u => - c * u) exp t);
        [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id
        | apply derivable_continuous_pt; exists (exp (- c * t)); apply derivable_pt_lim_exp]. }
    split; apply continuity_pt_mult; try exact He; [apply r_cpow_re_cont | apply r_cpow_im_cont]; exact Ht. }
  split.
  - apply (improper_int_pos_ext
             (fun t => fst (c_mul w (c_scale (exp (- (c * t))) (r_cpow (c * t) s))) / t)
             _ (fst (c_mul w G))); [| | | exact Hre_s].
    + intros t Ht.
      assert (Heq : c_mul w (c_scale (exp (- (c * t))) (r_cpow (c * t) s)) =
                    c_scale (exp (- c * t)) (r_cpow t s)).
      { rewrite <- (Hcancel t Ht).
        replace (- (c * t)) with (- c * t) by ring.
        destruct w, (r_cpow (c * t) s); unfold c_mul, c_scale; simpl; f_equal; ring. }
      rewrite Heq. unfold c_scale; simpl; field; lra.
    + intros a Ha. constructor. apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj1 (Hcont_tgt t ltac:(lra)))].
    + intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj1 (Hcont_tgt t ltac:(lra)))].
  - apply (improper_int_pos_ext
             (fun t => snd (c_mul w (c_scale (exp (- (c * t))) (r_cpow (c * t) s))) / t)
             _ (snd (c_mul w G))); [| | | exact Him_s].
    + intros t Ht.
      assert (Heq : c_mul w (c_scale (exp (- (c * t))) (r_cpow (c * t) s)) =
                    c_scale (exp (- c * t)) (r_cpow t s)).
      { rewrite <- (Hcancel t Ht).
        replace (- (c * t)) with (- c * t) by ring.
        destruct w, (r_cpow (c * t) s); unfold c_mul, c_scale; simpl; f_equal; ring. }
      rewrite Heq. unfold c_scale; simpl; field; lra.
    + intros a Ha. constructor. apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj2 (Hcont_tgt t ltac:(lra)))].
    + intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj2 (Hcont_tgt t ltac:(lra)))].
Qed.
