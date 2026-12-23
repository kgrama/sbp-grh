(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2_HolomorphicBoxIdentityCore.v — Complex Powers, Geometric Cauchy
    Expansion, Circle Continuity & Complex Riemann Integral Linearity.

    Provides [c_pow], [c_sum_nat], [c_geom_cauchy_identity],
    [circle_F_cont], [circle_cauchy_coeff_cont], [RiemannInt_c_add_le],
    [RiemannInt_c_mul_const_le], and [RiemannInt_c_sum_nat_scale].
    Zero [Admitted], zero custom [Axiom]/[Parameter], zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp
                           Ranalysis1 RiemannInt RiemannInt_SF MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N09b_RiemannCalculusLine N27_RebaseIntegralLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87ao1a_FiniteComplexSums P87ao2a_TwistedThetaCore.
From SBP Require Export P87ap2c_CauchyDiskFormula.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPLEX POWERS, GEOMETRIC CAUCHY EXPANSION & INTEGRAL LINEARITY        *)
(** ========================================================================= *)

Fixpoint c_pow (z : C) (n : nat) : C :=
  match n with
  | O => c_one
  | S k => c_mul z (c_pow z k)
  end.

Fixpoint c_sum_nat (f : nat -> C) (N : nat) : C :=
  match N with
  | O => c_zero
  | S k => c_add (c_sum_nat f k) (f k)
  end.

Lemma c_abs_mul_p2 : forall x y : C,
  c_abs (c_mul x y) = c_abs x * c_abs y.
Proof.
  intros [x1 x2] [y1 y2].
  unfold c_abs, c_norm2, c_mul; cbn [fst snd].
  pose proof (Rle_0_sqr x1) as Hx1; pose proof (Rle_0_sqr x2) as Hx2.
  pose proof (Rle_0_sqr y1) as Hy1; pose proof (Rle_0_sqr y2) as Hy2.
  unfold Rsqr in *.
  rewrite <- sqrt_mult by nra. f_equal. ring.
Qed.

Lemma c_pow_real_p2 : forall t n,
  c_pow (t, 0) n = (pow t n, 0).
Proof.
  intros t n. induction n as [| k IH]; [reflexivity |].
  cbn [c_pow pow]. rewrite IH. unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_abs_le_sum_p2 : forall z : C,
  c_abs z <= Rabs (fst z) + Rabs (snd z).
Proof.
  intros [x y]. unfold c_abs, c_norm2; cbn [fst snd].
  pose proof (Rabs_pos x) as Hax; pose proof (Rabs_pos y) as Hay.
  rewrite <- (sqrt_square (Rabs x + Rabs y)) by lra.
  apply sqrt_le_1_alt.
  replace (x * x) with (Rabs x * Rabs x) by (rewrite <- Rabs_mult, Rabs_pos_eq; nra).
  replace (y * y) with (Rabs y * Rabs y) by (rewrite <- Rabs_mult, Rabs_pos_eq; nra).
  nra.
Qed.

Lemma c_mul_add_distr_l_p2 : forall x y z : C,
  c_mul x (c_add y z) = c_add (c_mul x y) (c_mul x z).
Proof.
  intros [x1 x2] [y1 y2] [z1 z2]. unfold c_mul, c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_mul_add_distr_r_p2 : forall x y z : C,
  c_mul (c_add x y) z = c_add (c_mul x z) (c_mul y z).
Proof.
  intros [x1 x2] [y1 y2] [z1 z2]. unfold c_mul, c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_add_assoc_p2 : forall x y z : C,
  c_add (c_add x y) z = c_add x (c_add y z).
Proof.
  intros [x1 x2] [y1 y2] [z1 z2]. unfold c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_nat_ext_p2 : forall f g N,
  (forall n, (n < N)%nat -> f n = g n) ->
  c_sum_nat f N = c_sum_nat g N.
Proof.
  intros f g N. induction N as [| k IH]; intro Hfg; [reflexivity |].
  cbn [c_sum_nat]. rewrite IH, Hfg; [reflexivity | lia | intros; apply Hfg; lia].
Qed.

Lemma c_sum_nat_scale_l_p2 : forall A f M,
  c_mul A (c_sum_nat f M) = c_sum_nat (fun n => c_mul A (f n)) M.
Proof.
  intros A f M. induction M as [| m IH].
  - cbn [c_sum_nat]; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - cbn [c_sum_nat]. rewrite c_mul_add_distr_l_p2, IH. reflexivity.
Qed.

Lemma c_sum_nat_scale_r_p2 : forall f w N,
  c_mul (c_sum_nat f N) w = c_sum_nat (fun n => c_mul (f n) w) N.
Proof.
  intros f w N. induction N as [| k IH].
  - cbn [c_sum_nat]; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - cbn [c_sum_nat]. rewrite c_mul_add_distr_r_p2, IH. reflexivity.
Qed.

Lemma c_geom_cauchy_identity : forall d u : C,
  d <> c_zero -> c_sub d u <> c_zero ->
  forall N : nat,
    c_inv (c_sub d u) =
    c_add (c_sum_nat (fun n => c_mul (c_pow u n) (c_pow (c_inv d) (S n))) N)
          (c_mul (c_mul (c_pow u N) (c_pow (c_inv d) N)) (c_inv (c_sub d u))).
Proof.
  intros d u Hd Hdu N.
  induction N as [| k IH].
  - cbn [c_sum_nat c_pow]. rewrite !c_mul_1_l.
    destruct (c_inv (c_sub d u)); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite IH at 1. cbn [c_sum_nat]. rewrite c_add_assoc_p2. f_equal.
    cbn [c_pow].
    set (A := c_mul (c_pow u k) (c_pow (c_inv d) k)).
    assert (Hinv_sub :
      c_mul (c_sub d u) (c_inv d) = c_sub c_one (c_mul u (c_inv d))).
    { rewrite <- c_mul_sub_distr_r, c_mul_inv_cancel_l by exact Hd. reflexivity. }
    assert (H1 : c_mul (c_sub c_one (c_mul u (c_inv d))) (c_inv (c_sub d u)) = c_inv d).
    { rewrite <- Hinv_sub.
      rewrite (c_mul_comm_p2a (c_sub d u) (c_inv d)), c_mul_assoc_p2a.
      rewrite c_mul_inv_cancel_l by exact Hdu. apply c_mul_1_r. }
    replace (c_mul (c_pow u k) (c_mul (c_inv d) (c_pow (c_inv d) k)))
      with (c_mul A (c_inv d))
      by (unfold A; destruct (c_pow u k), (c_inv d), (c_pow (c_inv d) k);
          unfold c_mul; cbn [fst snd]; f_equal; ring).
    replace (c_mul (c_mul (c_mul u (c_pow u k)) (c_mul (c_inv d) (c_pow (c_inv d) k)))
                   (c_inv (c_sub d u)))
      with (c_mul A (c_mul (c_mul u (c_inv d)) (c_inv (c_sub d u))))
      by (unfold A; destruct (c_pow u k), (c_pow (c_inv d) k), (c_inv (c_sub d u)), u, (c_inv d);
          unfold c_mul; cbn [fst snd]; f_equal; ring).
    rewrite <- c_mul_add_distr_l_p2. f_equal.
    rewrite <- H1 at 1.
    destruct (c_mul u (c_inv d)), (c_inv (c_sub d u));
      unfold c_one, c_sub, c_add, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_rot_inv_eq : forall rad th,
  0 < rad ->
  c_inv (rad * cos th, rad * sin th) = (cos th / rad, - sin th / rad).
Proof.
  intros rad th HR. unfold c_inv, c_norm2; cbn [fst snd].
  pose proof (sin2_cos2 th) as Hsc. unfold Rsqr in Hsc.
  replace (rad * cos th * (rad * cos th) + rad * sin th * (rad * sin th))
    with (rad * rad * (sin th * sin th + cos th * cos th)) by ring.
  rewrite Hsc. f_equal; field; lra.
Qed.

Lemma continuity_pt_ext_eq : forall (f g : R -> R) x,
  (forall y, f y = g y) -> continuity_pt f x -> continuity_pt g x.
Proof.
  intros f g x Hfg Hf eps Heps.
  destruct (Hf eps Heps) as [del [Hdel Hbd]].
  exists del; split; [exact Hdel |].
  intros y Hy. rewrite <- !Hfg. apply Hbd; exact Hy.
Qed.

Lemma c_mul_cont : forall (f g : R -> C) th,
  continuity_pt (fun x => fst (f x)) th ->
  continuity_pt (fun x => snd (f x)) th ->
  continuity_pt (fun x => fst (g x)) th ->
  continuity_pt (fun x => snd (g x)) th ->
  continuity_pt (fun x => fst (c_mul (f x) (g x))) th /\
  continuity_pt (fun x => snd (c_mul (f x) (g x))) th.
Proof.
  intros f g th Hf1 Hf2 Hg1 Hg2. split.
  - apply continuity_pt_minus; apply continuity_pt_mult; assumption.
  - apply continuity_pt_plus; apply continuity_pt_mult; assumption.
Qed.

Lemma circle_F_cont : forall F F' sg0 sg1 t0 t1 z0 rad K,
  0 < rad -> 0 <= K ->
  (forall z, c_abs (c_sub z z0) <= rad -> in_box sg0 sg1 t0 t1 z) ->
  (forall z, in_box sg0 sg1 t0 t1 z -> c_abs (F z) <= K /\ c_abs (F' z) <= K) ->
  (forall z h, in_box sg0 sg1 t0 t1 z -> in_box sg0 sg1 t0 t1 (c_add z h) ->
     c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= K * (c_abs h * c_abs h) /\
     c_abs (c_sub (F' (c_add z h)) (F' z)) <= K * c_abs h) ->
  forall th,
    continuity_pt (fun u => fst (F (c_add z0 (rad * cos u, rad * sin u)))) th /\
    continuity_pt (fun u => snd (F (c_add z0 (rad * cos u, rad * sin u)))) th.
Proof.
  intros F F' sg0 sg1 t0 t1 z0 rad K HR HK Hdisk Hbd Hder th.
  assert (Hlip : forall x y,
    th - 1 <= x <= th + 1 -> th - 1 <= y <= th + 1 ->
    Rabs (fst (F (c_add z0 (rad * cos x, rad * sin x))) -
          fst (F (c_add z0 (rad * cos y, rad * sin y)))) <= (4 * K * rad) * Rabs (x - y) /\
    Rabs (snd (F (c_add z0 (rad * cos x, rad * sin x))) -
          snd (F (c_add z0 (rad * cos y, rad * sin y)))) <= (4 * K * rad) * Rabs (x - y)).
  { intros x y _ _.
    set (zx := c_add z0 (rad * cos x, rad * sin x)).
    set (zy := c_add z0 (rad * cos y, rad * sin y)).
    set (dh := c_sub zx zy).
    assert (Hzx_in : in_box sg0 sg1 t0 t1 zx).
    { apply Hdisk. unfold zx.
      replace (c_sub (c_add z0 (rad * cos x, rad * sin x)) z0) with (rad * cos x, rad * sin x)
        by (destruct z0; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_rot_scaled; lra. }
    assert (Hzy_in : in_box sg0 sg1 t0 t1 zy).
    { apply Hdisk. unfold zy.
      replace (c_sub (c_add z0 (rad * cos y, rad * sin y)) z0) with (rad * cos y, rad * sin y)
        by (destruct z0; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_rot_scaled; lra. }
    assert (Hadd_eq : c_add zy dh = zx)
      by (unfold dh; destruct zx, zy; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    pose proof (hol_box_diff_lip F F' sg0 sg1 t0 t1 K HK Hbd Hder zy dh Hzy_in
                  ltac:(rewrite Hadd_eq; exact Hzx_in)) as Hdf.
    rewrite Hadd_eq in Hdf.
    assert (Hdh_bd : c_abs dh <= 2 * rad * Rabs (x - y)).
    { unfold dh, zx, zy.
      replace (c_sub (c_add z0 (rad * cos x, rad * sin x))
                     (c_add z0 (rad * cos y, rad * sin y)))
        with (c_scale rad (cos x - cos y, sin x - sin y))
        by (destruct z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_scale, (Rabs_pos_eq rad) by lra.
      replace (2 * rad * Rabs (x - y)) with (rad * (2 * Rabs (x - y))) by ring.
      apply Rmult_le_compat_l; [lra |].
      destruct (trig_lip x y) as [Hc1 Hs1].
      eapply Rle_trans; [apply c_abs_le_sum_p2 | cbn [fst snd]; lra]. }
    pose proof (c_abs_comp_bounds (c_sub (F zx) (F zy))) as [Hb1 Hb2].
    unfold c_sub in Hb1, Hb2; cbn [fst snd] in Hb1, Hb2.
    split; eapply Rle_trans; try exact Hb1; try exact Hb2;
      eapply Rle_trans; try exact Hdf;
      replace (4 * K * rad * Rabs (x - y)) with ((2 * K) * (2 * rad * Rabs (x - y))) by ring;
      apply Rmult_le_compat_l; lra. }
  split.
  - apply (local_lip_implies_continuous _ th th (4 * K * rad) ltac:(nra));
      [intros x y Hx Hy; exact (proj1 (Hlip x y ltac:(lra) ltac:(lra))) | lra].
  - apply (local_lip_implies_continuous _ th th (4 * K * rad) ltac:(nra));
      [intros x y Hx Hy; exact (proj2 (Hlip x y ltac:(lra) ltac:(lra))) | lra].
Qed.

Lemma circle_cauchy_coeff_cont : forall F F' sg0 sg1 t0 t1 z0 rad K,
  0 < rad -> 0 <= K ->
  (forall z, c_abs (c_sub z z0) <= rad -> in_box sg0 sg1 t0 t1 z) ->
  (forall z, in_box sg0 sg1 t0 t1 z -> c_abs (F z) <= K /\ c_abs (F' z) <= K) ->
  (forall z h, in_box sg0 sg1 t0 t1 z -> in_box sg0 sg1 t0 t1 (c_add z h) ->
     c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= K * (c_abs h * c_abs h) /\
     c_abs (c_sub (F' (c_add z h)) (F' z)) <= K * c_abs h) ->
  forall n th,
    let phi := fun u =>
      c_mul (c_mul (F (c_add z0 (rad * cos u, rad * sin u)))
                   (c_pow (c_inv (rad * cos u, rad * sin u)) (S n)))
            (- rad * sin u, rad * cos u) in
    continuity_pt (fun u => fst (phi u)) th /\
    continuity_pt (fun u => snd (phi u)) th.
Proof.
  intros F F' sg0 sg1 t0 t1 z0 rad K HR HK Hdisk Hbd Hder n th phi.
  assert (Hinv1 : forall x,
    continuity_pt (fun u => fst (c_inv (rad * cos u, rad * sin u))) x /\
    continuity_pt (fun u => snd (c_inv (rad * cos u, rad * sin u))) x).
  { intro x. split.
    - apply (continuity_pt_ext_eq (fun u => cos u / rad)).
      + intro u; rewrite c_rot_inv_eq by exact HR; reflexivity.
      + apply continuity_pt_mult; [apply continuity_cos | apply continuity_pt_const; intro; reflexivity].
    - apply (continuity_pt_ext_eq (fun u => - sin u / rad)).
      + intro u; rewrite c_rot_inv_eq by exact HR; reflexivity.
      + apply continuity_pt_mult; [apply continuity_pt_opp, continuity_sin | apply continuity_pt_const; intro; reflexivity]. }
  assert (Hinv_pow : forall m x,
    continuity_pt (fun u => fst (c_pow (c_inv (rad * cos u, rad * sin u)) m)) x /\
    continuity_pt (fun u => snd (c_pow (c_inv (rad * cos u, rad * sin u)) m)) x).
  { induction m as [| m' IHm]; intro x.
    - split; apply continuity_pt_const; intro; reflexivity.
    - destruct (Hinv1 x) as [Ha Hb], (IHm x) as [Hc Hd].
      exact (c_mul_cont _ _ x Ha Hb Hc Hd). }
  destruct (circle_F_cont F F' sg0 sg1 t0 t1 z0 rad K HR HK Hdisk Hbd Hder th) as [HF1 HF2].
  destruct (Hinv_pow (S n) th) as [HI1 HI2].
  destruct (c_mul_cont (fun u => F (c_add z0 (rad * cos u, rad * sin u)))
                       (fun u => c_pow (c_inv (rad * cos u, rad * sin u)) (S n))
                       th HF1 HF2 HI1 HI2) as [HM1 HM2].
  assert (Hdz1 : continuity_pt (fun u => - rad * sin u) th)
    by (apply continuity_pt_scal, continuity_sin).
  assert (Hdz2 : continuity_pt (fun u => rad * cos u) th)
    by (apply continuity_pt_scal, continuity_cos).
  exact (c_mul_cont _ (fun u => (- rad * sin u, rad * cos u)) th HM1 HM2 Hdz1 Hdz2).
Qed.

Lemma RiemannInt_c_add_le : forall (f g : R -> C) a b
  (pf1 : Riemann_integrable (fun x => fst (f x)) a b)
  (pf2 : Riemann_integrable (fun x => snd (f x)) a b)
  (pg1 : Riemann_integrable (fun x => fst (g x)) a b)
  (pg2 : Riemann_integrable (fun x => snd (g x)) a b)
  (ps1 : Riemann_integrable (fun x => fst (c_add (f x) (g x))) a b)
  (ps2 : Riemann_integrable (fun x => snd (c_add (f x) (g x))) a b),
  a <= b ->
  (RiemannInt ps1, RiemannInt ps2) =
  c_add (RiemannInt pf1, RiemannInt pf2) (RiemannInt pg1, RiemannInt pg2).
Proof.
  intros f g a b pf1 pf2 pg1 pg2 ps1 ps2 Hab.
  assert (Hre : Riemann_integrable (fun x => fst (f x) + 1 * fst (g x)) a b)
    by (apply RiemannInt_P10; [exact pf1 | exact pg1]).
  assert (Him : Riemann_integrable (fun x => snd (f x) + 1 * snd (g x)) a b)
    by (apply RiemannInt_P10; [exact pf2 | exact pg2]).
  unfold c_add; cbn [fst snd]. f_equal.
  - transitivity (RiemannInt Hre).
    + apply RiemannInt_P18; [exact Hab | intros x _; unfold c_add; cbn [fst snd]; ring].
    + rewrite (RiemannInt_P13 pf1 pg1 Hre). ring.
  - transitivity (RiemannInt Him).
    + apply RiemannInt_P18; [exact Hab | intros x _; unfold c_add; cbn [fst snd]; ring].
    + rewrite (RiemannInt_P13 pf2 pg2 Him). ring.
Qed.

Lemma RiemannInt_c_mul_const_le : forall (w : C) (f : R -> C) a b
  (pf1 : Riemann_integrable (fun x => fst (f x)) a b)
  (pf2 : Riemann_integrable (fun x => snd (f x)) a b)
  (pm1 : Riemann_integrable (fun x => fst (c_mul w (f x))) a b)
  (pm2 : Riemann_integrable (fun x => snd (c_mul w (f x))) a b),
  a <= b ->
  (RiemannInt pm1, RiemannInt pm2) = c_mul w (RiemannInt pf1, RiemannInt pf2).
Proof.
  intros [w1 w2] f a b pf1 pf2 pm1 pm2 Hab.
  assert (H0 : Riemann_integrable (fun _ : R => 0) a b) by apply RiemannInt_P14.
  assert (H0_eq : RiemannInt H0 = 0).
  { rewrite (RiemannInt_ftc _ (fun _ => 0) a b H0 Hab
               ltac:(intros x _; apply continuity_pt_const; intro; reflexivity)
               ltac:(intros x _; apply derivable_pt_lim_const)). ring. }
  assert (Hs1 : Riemann_integrable (fun x => 0 + w1 * fst (f x)) a b)
    by (apply RiemannInt_P10; [exact H0 | exact pf1]).
  assert (Hs2 : Riemann_integrable (fun x => 0 + w1 * snd (f x)) a b)
    by (apply RiemannInt_P10; [exact H0 | exact pf2]).
  assert (Hre : Riemann_integrable (fun x => (0 + w1 * fst (f x)) + (- w2) * snd (f x)) a b)
    by (apply RiemannInt_P10; [exact Hs1 | exact pf2]).
  assert (Him : Riemann_integrable (fun x => (0 + w1 * snd (f x)) + w2 * fst (f x)) a b)
    by (apply RiemannInt_P10; [exact Hs2 | exact pf1]).
  unfold c_mul; cbn [fst snd]. f_equal.
  - transitivity (RiemannInt Hre).
    + apply RiemannInt_P18; [exact Hab | intros x _; unfold c_mul; cbn [fst snd]; ring].
    + rewrite (RiemannInt_P13 Hs1 pf2 Hre), (RiemannInt_P13 H0 pf1 Hs1), H0_eq. ring.
  - transitivity (RiemannInt Him).
    + apply RiemannInt_P18; [exact Hab | intros x _; unfold c_mul; cbn [fst snd]; ring].
    + rewrite (RiemannInt_P13 Hs2 pf1 Him), (RiemannInt_P13 H0 pf2 Hs2), H0_eq. ring.
Qed.

Lemma RiemannInt_ext_integrable : forall (f g : R -> R) a b,
  Riemann_integrable f a b ->
  (forall x, Rmin a b <= x <= Rmax a b -> f x = g x) ->
  Riemann_integrable g a b.
Proof.
  intros f g a b Hf Hfg eps.
  destruct (Hf eps) as [phi [psi [Hp Hdiff]]].
  exists phi, psi; split; [| exact Hdiff].
  intros t Ht. rewrite <- Hfg by exact Ht. apply Hp; exact Ht.
Qed.

Lemma RiemannInt_c_sum_nat_scale :
  forall (phi : nat -> R -> C) (a b : R)
    (Hphi1 : forall n, Riemann_integrable (fun th => fst (phi n th)) a b)
    (Hphi2 : forall n, Riemann_integrable (fun th => snd (phi n th)) a b),
    a <= b ->
    forall (c_of : nat -> C) M,
      (Riemann_integrable (fun th => fst (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) M)) a b *
       (Riemann_integrable (fun th => snd (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) M)) a b *
        (forall
          (p1 : Riemann_integrable (fun th => fst (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) M)) a b)
          (p2 : Riemann_integrable (fun th => snd (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) M)) a b),
          (RiemannInt p1, RiemannInt p2) =
          c_sum_nat (fun n => c_mul (c_of n) (RiemannInt (Hphi1 n), RiemannInt (Hphi2 n))) M)))%type.
Proof.
  intros phi a b Hphi1 Hphi2 Hab c_of M.
  induction M as [| m [Ip1 [Ip2 Isum]]].
  - assert (H0 : Riemann_integrable (fun _ : R => 0) a b) by apply RiemannInt_P14.
    split; [exact H0 |]. split; [exact H0 |].
    intros p1 p2. cbn [c_sum_nat]; unfold c_zero; f_equal;
      [transitivity (RiemannInt H0);
       [apply RiemannInt_P18; [exact Hab | intros x _; reflexivity]
       | rewrite (RiemannInt_ftc _ (fun _ => 0) a b H0 Hab
                    ltac:(intros x _; apply continuity_pt_const; intro; reflexivity)
                    ltac:(intros x _; apply derivable_pt_lim_const)); ring]
      | transitivity (RiemannInt H0);
       [apply RiemannInt_P18; [exact Hab | intros x _; reflexivity]
       | rewrite (RiemannInt_ftc _ (fun _ => 0) a b H0 Hab
                    ltac:(intros x _; apply continuity_pt_const; intro; reflexivity)
                    ltac:(intros x _; apply derivable_pt_lim_const)); ring]].
  - assert (Hm1 : Riemann_integrable (fun th => fst (c_mul (c_of m) (phi m th))) a b).
    { apply (RiemannInt_ext_integrable
               (fun th => (0 + fst (c_of m) * fst (phi m th)) + (- snd (c_of m)) * snd (phi m th))).
      - apply RiemannInt_P10;
          [apply RiemannInt_P10; [apply RiemannInt_P14 | exact (Hphi1 m)]
          | exact (Hphi2 m)].
      - intros th _; destruct (c_of m); unfold c_mul; cbn [fst snd]; ring. }
    assert (Hm2 : Riemann_integrable (fun th => snd (c_mul (c_of m) (phi m th))) a b).
    { apply (RiemannInt_ext_integrable
               (fun th => (0 + fst (c_of m) * snd (phi m th)) + snd (c_of m) * fst (phi m th))).
      - apply RiemannInt_P10;
          [apply RiemannInt_P10; [apply RiemannInt_P14 | exact (Hphi2 m)]
          | exact (Hphi1 m)].
      - intros th _; destruct (c_of m); unfold c_mul; cbn [fst snd]; ring. }
    assert (Hs1 : Riemann_integrable (fun th => fst (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) (S m))) a b).
    { apply (RiemannInt_ext_integrable
               (fun th => fst (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) m) +
                          1 * fst (c_mul (c_of m) (phi m th)))).
      - apply RiemannInt_P10; [exact Ip1 | exact Hm1].
      - intros th _; cbn [c_sum_nat]; unfold c_add; cbn [fst snd]; ring. }
    assert (Hs2 : Riemann_integrable (fun th => snd (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) (S m))) a b).
    { apply (RiemannInt_ext_integrable
               (fun th => snd (c_sum_nat (fun n => c_mul (c_of n) (phi n th)) m) +
                          1 * snd (c_mul (c_of m) (phi m th)))).
      - apply RiemannInt_P10; [exact Ip2 | exact Hm2].
      - intros th _; cbn [c_sum_nat]; unfold c_add; cbn [fst snd]; ring. }
    split; [exact Hs1 |]. split; [exact Hs2 |].
    intros p1 p2.
    rewrite (RiemannInt_P5 p1 Hs1), (RiemannInt_P5 p2 Hs2).
    cbn [c_sum_nat].
    rewrite <- (Isum Ip1 Ip2).
    rewrite <- (RiemannInt_c_mul_const_le (c_of m) (phi m) a b (Hphi1 m) (Hphi2 m) Hm1 Hm2 Hab).
    exact (RiemannInt_c_add_le
             (fun th => c_sum_nat (fun n => c_mul (c_of n) (phi n th)) m)
             (fun th => c_mul (c_of m) (phi m th))
             a b Ip1 Ip2 Hm1 Hm2 Hs1 Hs2 Hab).
Qed.
