(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2_HolomorphicBoxIdentity.v — Analytic Continuation / Identity
    Theorem on Right Half-Planes via Cauchy Disk Expansion.

    Promotes [A87ap2_HolomorphicBoxIdentity] with ZERO [Admitted], ZERO custom
    [Axiom]/[Parameter], ZERO [vm_compute], using [N27_RebaseIntegralLine] +
    [P87ap2c_CauchyDiskFormula]. *)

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

(** ========================================================================= *)
(** 2. CAUCHY POWER-SERIES ZERO THEOREM & HALF-PLANE IDENTITY THEOREM         *)
(** ========================================================================= *)

Lemma inv_2_pow_small : forall eps : R,
  0 < eps -> exists N : nat, pow (/ 2) N < eps.
Proof.
  intros eps Heps.
  destruct (archimed (/ eps)) as [HN _].
  exists (Z.to_nat (up (/ eps))).
  assert (Hup_nonneg : (0 <= up (/ eps))%Z).
  { apply le_IZR; simpl IZR. assert (0 < / eps) by (apply Rinv_0_lt_compat; exact Heps). lra. }
  assert (Hlt_pow : / eps < pow 2 (Z.to_nat (up (/ eps)))).
  { eapply Rlt_le_trans; [exact HN |].
    rewrite <- (Z2Nat.id (up (/ eps)) Hup_nonneg) at 1.
    rewrite <- INR_IZR_INZ. left. apply INR_lt_pow2. }
  assert (Hpow_pos : 0 < pow 2 (Z.to_nat (up (/ eps)))) by (apply pow_lt; lra).
  assert (Hpow_inv : forall n, pow (/ 2) n = / pow 2 n)
    by (induction n as [| k IH]; [cbn; field | cbn [pow]; rewrite IH; field; pose proof (pow_lt 2 k ltac:(lra)); lra]).
  rewrite Hpow_inv.
  apply (Rmult_lt_reg_r (pow 2 (Z.to_nat (up (/ eps))))); [exact Hpow_pos |].
  replace (/ pow 2 (Z.to_nat (up (/ eps))) * pow 2 (Z.to_nat (up (/ eps)))) with 1
    by (field; lra).
  apply (Rmult_lt_reg_r (/ eps)); [apply Rinv_0_lt_compat; exact Heps |].
  replace (1 * / eps) with (/ eps) by ring.
  replace (eps * pow 2 (Z.to_nat (up (/ eps))) * / eps)
    with (pow 2 (Z.to_nat (up (/ eps)))) by (field; lra).
  exact Hlt_pow.
Qed.

Lemma hol_box_power_series_zero : forall F F' sg0 sg1 t0 t1 z0 rad del,
  0 < del -> del <= rad / 2 ->
  (forall z, c_abs (c_sub z z0) <= rad -> in_box sg0 sg1 t0 t1 z) ->
  is_hol_box F F' sg0 sg1 t0 t1 ->
  (forall z, c_abs (c_sub z z0) < del -> F z = c_zero) ->
  forall w, c_abs (c_sub w z0) <= rad / 2 -> F w = c_zero.
Proof.
  intros F F' sg0 sg1 t0 t1 z0 rad del Hdel Hdel_rad Hdisk [K [HK [Hbd Hder]]] Hzero w Hw.
  assert (HR : 0 < rad) by lra.
  assert (H2pi : 0 <= 2 * PI) by (pose proof PI_RGT_0; lra).
  set (phi := fun n th =>
    c_mul (c_mul (F (c_add z0 (rad * cos th, rad * sin th)))
                 (c_pow (c_inv (rad * cos th, rad * sin th)) (S n)))
          (- rad * sin th, rad * cos th)).
  assert (Hphi1 : forall n, Riemann_integrable (fun th => fst (phi n th)) 0 (2 * PI)).
  { intro n. apply continuity_implies_RiemannInt; try exact H2pi.
    intros th _; exact (proj1 (circle_cauchy_coeff_cont F F' sg0 sg1 t0 t1 z0 rad K HR HK Hdisk Hbd Hder n th)). }
  assert (Hphi2 : forall n, Riemann_integrable (fun th => snd (phi n th)) 0 (2 * PI)).
  { intro n. apply continuity_implies_RiemannInt; try exact H2pi.
    intros th _; exact (proj2 (circle_cauchy_coeff_cont F F' sg0 sg1 t0 t1 z0 rad K HR HK Hdisk Hbd Hder n th)). }
  set (coeff := fun n : nat => (RiemannInt (Hphi1 n), RiemannInt (Hphi2 n))).
  assert (Hexp_cauchy : forall y : C, c_abs (c_sub y z0) <= rad / 2 -> forall N : nat,
    exists rem : C,
      c_mul (0, 2 * PI) (F y) =
      c_add (c_sum_nat (fun n => c_mul (c_pow (c_sub y z0) n) (coeff n)) N) rem /\
      c_abs rem <= 8 * PI * K * pow (c_abs (c_sub y z0) / rad) N).
  { intros y Hy N.
    destruct (cauchy_circle_formula F F' sg0 sg1 t0 t1 z0 rad y HR Hdisk
                (ex_intro _ K (conj HK (conj Hbd Hder))) Hy)
      as [pry_re [pry_im Hcf]].
    set (u := c_sub y z0) in *.
    set (d_of := fun th => (rad * cos th, rad * sin th)).
    set (dz_of := fun th => (- rad * sin th, rad * cos th)).
    set (ig := fun th => c_mul (c_mul (F (c_add z0 (d_of th))) (c_inv (c_sub (d_of th) u))) (dz_of th)).
    set (sum_fn := fun th => c_sum_nat (fun n => c_mul (c_pow u n) (phi n th)) N).
    set (rem_fn := fun th =>
      c_mul (c_mul (F (c_add z0 (d_of th)))
                   (c_mul (c_mul (c_pow u N) (c_pow (c_inv (d_of th)) N))
                          (c_inv (c_sub (d_of th) u))))
            (dz_of th)).
    assert (Hd_abs : forall th, c_abs (d_of th) = rad)
      by (intro th; unfold d_of; rewrite c_abs_rot_scaled; lra).
    assert (Hd_nz : forall th, d_of th <> c_zero)
      by (intro th; apply c_inv_nz; rewrite Hd_abs; exact HR).
    assert (Hdu_lb : forall th, rad / 2 <= c_abs (c_sub (d_of th) u)).
    { intro th. pose proof (c_abs_sub_lower (c_sub c_zero u) (d_of th)) as Hlo.
      rewrite c_abs_opp, Hd_abs in Hlo.
      replace (c_add (c_sub c_zero u) (d_of th)) with (c_sub (d_of th) u) in Hlo
        by (destruct (d_of th), u; unfold c_add, c_sub, c_zero; cbn [fst snd]; f_equal; ring).
      unfold u in Hlo, Hy |- *; lra. }
    assert (Hdu_nz : forall th, c_sub (d_of th) u <> c_zero)
      by (intro th; apply c_inv_nz; pose proof (Hdu_lb th); lra).
    assert (Hdecomp : forall th, ig th = c_add (sum_fn th) (rem_fn th)).
    { intro th. unfold ig.
      rewrite (c_geom_cauchy_identity (d_of th) u (Hd_nz th) (Hdu_nz th) N) at 1.
      rewrite c_mul_add_distr_l_p2, c_mul_add_distr_r_p2.
      f_equal.
      rewrite c_sum_nat_scale_l_p2, c_sum_nat_scale_r_p2.
      unfold sum_fn. apply c_sum_nat_ext_p2; intros n _.
      unfold phi, d_of, dz_of.
      destruct (F (c_add z0 (rad * cos th, rad * sin th))),
               (c_pow u n),
               (c_pow (c_inv (rad * cos th, rad * sin th)) (S n)),
               (- rad * sin th, rad * cos th);
        unfold c_mul; cbn [fst snd]; f_equal; ring. }
    destruct (RiemannInt_c_sum_nat_scale phi 0 (2 * PI) Hphi1 Hphi2 H2pi (fun n => c_pow u n) N)
      as [Hs1 [Hs2 Hsum_eq]].
    assert (Hsub_eq : forall th, c_sub (d_of th) u = c_sub (c_add z0 (d_of th)) y)
      by (intro th; unfold d_of, u; destruct z0, y; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    assert (Hig1_eq : forall th,
      fst (ig th) = fst (c_mul (c_mul (F (c_add z0 (rad * cos th, rad * sin th)))
                                      (c_inv (c_sub (c_add z0 (rad * cos th, rad * sin th)) y)))
                               (- rad * sin th, rad * cos th)))
      by (intro th; unfold ig; rewrite Hsub_eq; unfold d_of, dz_of; reflexivity).
    assert (Hig2_eq : forall th,
      snd (ig th) = snd (c_mul (c_mul (F (c_add z0 (rad * cos th, rad * sin th)))
                                      (c_inv (c_sub (c_add z0 (rad * cos th, rad * sin th)) y)))
                               (- rad * sin th, rad * cos th)))
      by (intro th; unfold ig; rewrite Hsub_eq; unfold d_of, dz_of; reflexivity).
    assert (Hig1 : Riemann_integrable (fun th => fst (ig th)) 0 (2 * PI))
      by (apply (RiemannInt_ext_integrable _ _ 0 (2 * PI) pry_re); intros th _; symmetry; apply Hig1_eq).
    assert (Hig2 : Riemann_integrable (fun th => snd (ig th)) 0 (2 * PI))
      by (apply (RiemannInt_ext_integrable _ _ 0 (2 * PI) pry_im); intros th _; symmetry; apply Hig2_eq).
    assert (Hrem1 : Riemann_integrable (fun th => fst (rem_fn th)) 0 (2 * PI)).
    { apply (RiemannInt_ext_integrable (fun th => fst (ig th) + (- 1) * fst (sum_fn th)) _ 0 (2 * PI)).
      - apply RiemannInt_P10; [exact Hig1 | exact Hs1].
      - intros th _; rewrite (Hdecomp th); unfold c_add; cbn [fst snd]; ring. }
    assert (Hrem2 : Riemann_integrable (fun th => snd (rem_fn th)) 0 (2 * PI)).
    { apply (RiemannInt_ext_integrable (fun th => snd (ig th) + (- 1) * snd (sum_fn th)) _ 0 (2 * PI)).
      - apply RiemannInt_P10; [exact Hig2 | exact Hs2].
      - intros th _; rewrite (Hdecomp th); unfold c_add; cbn [fst snd]; ring. }
    exists (RiemannInt Hrem1, RiemannInt Hrem2). split.
    - rewrite Hcf.
      assert (Hig_eq : (RiemannInt pry_re, RiemannInt pry_im) = (RiemannInt Hig1, RiemannInt Hig2))
        by (f_equal;
            [apply RiemannInt_P18; [exact H2pi | intros th _; symmetry; apply Hig1_eq]
            | apply RiemannInt_P18; [exact H2pi | intros th _; symmetry; apply Hig2_eq]]).
      rewrite Hig_eq. unfold coeff. fold u.
      rewrite <- (Hsum_eq Hs1 Hs2).
      assert (Hig_decomp : (RiemannInt Hig1, RiemannInt Hig2) =
                           c_add (RiemannInt Hs1, RiemannInt Hs2) (RiemannInt Hrem1, RiemannInt Hrem2)).
      { assert (Hig_re' : Riemann_integrable (fun th => fst (c_add (sum_fn th) (rem_fn th))) 0 (2 * PI))
          by (apply (RiemannInt_ext_integrable _ _ 0 (2 * PI) Hig1); intros th _; rewrite (Hdecomp th); reflexivity).
        assert (Hig_im' : Riemann_integrable (fun th => snd (c_add (sum_fn th) (rem_fn th))) 0 (2 * PI))
          by (apply (RiemannInt_ext_integrable _ _ 0 (2 * PI) Hig2); intros th _; rewrite (Hdecomp th); reflexivity).
        transitivity (RiemannInt Hig_re', RiemannInt Hig_im').
        - f_equal;
            [apply RiemannInt_P18; [exact H2pi | intros th _; rewrite (Hdecomp th); reflexivity]
            | apply RiemannInt_P18; [exact H2pi | intros th _; rewrite (Hdecomp th); reflexivity]].
        - exact (RiemannInt_c_add_le sum_fn rem_fn 0 (2 * PI) Hs1 Hs2 Hrem1 Hrem2 Hig_re' Hig_im' H2pi). }
      exact Hig_decomp.
    - assert (Hrem_pt : forall th, c_abs (rem_fn th) <= 2 * K * pow (c_abs u / rad) N).
      { intro th. unfold rem_fn.
        rewrite !c_abs_mul_p2, !c_abs_pow.
        assert (HF_bd : c_abs (F (c_add z0 (d_of th))) <= K).
        { assert (Hin : in_box sg0 sg1 t0 t1 (c_add z0 (d_of th))).
          { apply Hdisk.
            replace (c_sub (c_add z0 (d_of th)) z0) with (d_of th)
              by (destruct z0; unfold d_of, c_add, c_sub; cbn [fst snd]; f_equal; ring).
            rewrite Hd_abs; lra. }
          exact (proj1 (Hbd _ Hin)). }
        assert (Hinvd : c_abs (c_inv (d_of th)) = / rad)
          by (rewrite c_abs_inv_eq by apply Hd_nz; rewrite Hd_abs; reflexivity).
        assert (Hinvdu : c_abs (c_inv (c_sub (d_of th) u)) <= 2 / rad).
        { rewrite c_abs_inv_eq by apply Hdu_nz.
          replace (2 / rad) with (/ (rad / 2)) by (field; lra).
          apply Rinv_le_contravar; [lra | exact (Hdu_lb th)]. }
        assert (Hdz_abs : c_abs (dz_of th) = rad).
        { unfold dz_of. replace (- rad * sin th, rad * cos th) with (c_mul (0, 1) (rad * cos th, rad * sin th))
            by (unfold c_mul; cbn [fst snd]; f_equal; ring).
          rewrite c_abs_mul_p2, c_abs_0_1, c_abs_rot_scaled; lra. }
        rewrite Hinvd, Hdz_abs.
        replace (pow (c_abs u) N * pow (/ rad) N) with (pow (c_abs u / rad) N)
          by (unfold Rdiv; rewrite Rpow_mult_distr; reflexivity).
        assert (Hpow_nn : 0 <= pow (c_abs u / rad) N)
          by (apply pow_le; unfold Rdiv; apply Rmult_le_pos; [apply c_abs_nonneg' | left; apply Rinv_0_lt_compat; lra]).
        assert (Hm1 : c_abs (F (c_add z0 (d_of th))) * (pow (c_abs u / rad) N * c_abs (c_inv (c_sub (d_of th) u))) * rad <=
                      K * (pow (c_abs u / rad) N * (2 / rad)) * rad).
        { apply Rmult_le_compat_r; [lra |].
          apply Rmult_le_compat; [apply c_abs_nonneg' | apply Rmult_le_pos; [exact Hpow_nn | apply c_abs_nonneg'] | exact HF_bd |].
          apply Rmult_le_compat_l; [exact Hpow_nn | exact Hinvdu]. }
        replace (K * (pow (c_abs u / rad) N * (2 / rad)) * rad)
          with (2 * K * pow (c_abs u / rad) N) in Hm1 by (field; lra).
        exact Hm1. }
      assert (Hb1 : Rabs (RiemannInt Hrem1) <= (2 * K * pow (c_abs u / rad) N) * (2 * PI - 0)).
      { apply RiemannInt_abs_bound; [exact H2pi | intros th _].
        eapply Rle_trans; [exact (proj1 (c_abs_comp_bounds _)) | exact (Hrem_pt th)]. }
      assert (Hb2 : Rabs (RiemannInt Hrem2) <= (2 * K * pow (c_abs u / rad) N) * (2 * PI - 0)).
      { apply RiemannInt_abs_bound; [exact H2pi | intros th _].
        eapply Rle_trans; [exact (proj2 (c_abs_comp_bounds _)) | exact (Hrem_pt th)]. }
      eapply Rle_trans; [apply c_abs_le_sum_p2 |]. cbn [fst snd].
      replace (8 * PI * K * pow (c_abs u / rad) N)
        with ((2 * K * pow (c_abs u / rad) N) * (2 * PI - 0) +
              (2 * K * pow (c_abs u / rad) N) * (2 * PI - 0)) by ring.
      lra. }
  assert (Hcoeff_zero : forall n : nat, coeff n = c_zero).
  { induction n as [n IH] using lt_wf_ind.
    assert (Hc_eps : forall eps : R, 0 < eps -> c_abs (coeff n) < eps).
    { intros eps Heps.
      assert (Hrad_pow : 0 < pow rad (S n)) by (apply pow_lt; exact HR).
      set (t := Rmin (del / 2) (Rmin (rad / 2) (eps * pow rad (S n) / (16 * PI * (K + 1) + 1)))).
      assert (Ht_pos : 0 < t).
      { unfold t; repeat apply Rmin_pos; try lra.
        apply Rdiv_lt_0_compat; [nra | pose proof PI_RGT_0; nra]. }
      assert (Ht_del : t < del)
        by (unfold t; pose proof (Rmin_l (del / 2) (Rmin (rad / 2) (eps * pow rad (S n) / (16 * PI * (K + 1) + 1)))); lra).
      assert (Ht_rad : t <= rad / 2)
        by (unfold t; pose proof (Rmin_r (del / 2) (Rmin (rad / 2) (eps * pow rad (S n) / (16 * PI * (K + 1) + 1))));
            pose proof (Rmin_l (rad / 2) (eps * pow rad (S n) / (16 * PI * (K + 1) + 1))); lra).
      assert (Ht_eps : t <= eps * pow rad (S n) / (16 * PI * (K + 1) + 1))
        by (unfold t; pose proof (Rmin_r (del / 2) (Rmin (rad / 2) (eps * pow rad (S n) / (16 * PI * (K + 1) + 1))));
            pose proof (Rmin_r (rad / 2) (eps * pow rad (S n) / (16 * PI * (K + 1) + 1))); lra).
      set (yt := c_add z0 (t, 0)).
      assert (Hyt_sub : c_sub yt z0 = (t, 0))
        by (unfold yt; destruct z0; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
      assert (Hyt_abs : c_abs (c_sub yt z0) = t).
      { rewrite Hyt_sub. unfold c_abs, c_norm2; cbn [fst snd].
        replace (t * t + 0 * 0) with (t * t) by ring. apply sqrt_square; lra. }
      destruct (Hexp_cauchy yt ltac:(rewrite Hyt_abs; exact Ht_rad) (S n)) as [rem [Heq Hrem_bd]].
      rewrite (Hzero yt ltac:(rewrite Hyt_abs; exact Ht_del)) in Heq.
      replace (c_mul (0, 2 * PI) c_zero) with c_zero in Heq
        by (unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring).
      assert (Hsum_eq :
        c_sum_nat (fun k => c_mul (c_pow (c_sub yt z0) k) (coeff k)) (S n) =
        c_mul (pow t n, 0) (coeff n)).
      { cbn [c_sum_nat].
        replace (c_sum_nat (fun k => c_mul (c_pow (c_sub yt z0) k) (coeff k)) n) with c_zero.
        - rewrite Hyt_sub, c_pow_real_p2.
          destruct (c_mul (pow t n, 0) (coeff n)); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
        - symmetry.
          assert (Hsum_z : forall M : nat, (M <= n)%nat ->
            c_sum_nat (fun k => c_mul (c_pow (c_sub yt z0) k) (coeff k)) M = c_zero).
          { induction M as [| m IHm]; intro Hm; [reflexivity |].
            cbn [c_sum_nat]. rewrite IHm, IH by lia.
            destruct (c_pow (c_sub yt z0) m); unfold c_mul, c_add, c_zero; cbn [fst snd]; f_equal; ring. }
          exact (Hsum_z n (le_n n)). }
      rewrite Hsum_eq in Heq.
      assert (Hcoeff_eq_rem : c_mul (pow t n, 0) (coeff n) = c_sub c_zero rem).
      { destruct (c_mul (pow t n, 0) (coeff n)), rem;
          unfold c_zero, c_add, c_sub in *; cbn [fst snd] in *;
          injection Heq; intros; f_equal; lra. }
      assert (Hpow_pos : 0 < pow t n) by (apply pow_lt; exact Ht_pos).
      assert (Hlhs_abs : c_abs (c_mul (pow t n, 0) (coeff n)) = pow t n * c_abs (coeff n)).
      { rewrite c_abs_mul_p2.
        replace (c_abs (pow t n, 0)) with (pow t n)
          by (unfold c_abs, c_norm2; cbn [fst snd]; replace (pow t n * pow t n + 0 * 0) with (pow t n * pow t n) by ring; symmetry; apply sqrt_square; lra).
        reflexivity. }
      rewrite Hcoeff_eq_rem, c_abs_opp in Hlhs_abs.
      rewrite Hyt_abs in Hrem_bd.
      assert (Hbd_t : pow t n * c_abs (coeff n) <= 8 * PI * K * pow (t / rad) (S n)) by lra.
      replace (pow (t / rad) (S n)) with (pow t n * (t / pow rad (S n))) in Hbd_t
        by (unfold Rdiv; rewrite Rpow_mult_distr, <- pow_inv by lra; cbn [pow]; ring).
      assert (Hc_le : c_abs (coeff n) <= 8 * PI * K * t / pow rad (S n)).
      { apply (Rmult_le_reg_l (pow t n)); [exact Hpow_pos |].
        replace (pow t n * (8 * PI * K * t / pow rad (S n)))
          with (8 * PI * K * (pow t n * (t / pow rad (S n)))) by (field; lra).
        exact Hbd_t. }
      eapply Rle_lt_trans; [exact Hc_le |].
      apply (Rmult_lt_reg_r (pow rad (S n))); [exact Hrad_pow |].
      replace (8 * PI * K * t / pow rad (S n) * pow rad (S n))
        with (8 * PI * K * t) by (field; lra).
      assert (Hmul_eps : 8 * PI * K * t <= 8 * PI * K * (eps * pow rad (S n) / (16 * PI * (K + 1) + 1)))
        by (apply Rmult_le_compat_l; [pose proof PI_RGT_0; nra | exact Ht_eps]).
      eapply Rle_lt_trans; [exact Hmul_eps |].
      apply (Rmult_lt_reg_r (16 * PI * (K + 1) + 1)); [pose proof PI_RGT_0; nra |].
      unfold Rdiv; replace (8 * PI * K * (eps * pow rad (S n) * / (16 * PI * (K + 1) + 1)) * (16 * PI * (K + 1) + 1))
        with (8 * PI * K * (eps * pow rad (S n))) by (field; pose proof PI_RGT_0; nra).
      set (P := eps * pow rad (S n)).
      assert (HP : 0 < P) by (unfold P; nra).
      assert (Hlt_c : 8 * PI * K < 16 * PI * (K + 1) + 1) by (pose proof PI_RGT_0; nra).
      apply Rle_lt_trans with (8 * PI * K * P); [right; unfold P; ring |].
      eapply Rlt_le_trans; [exact (Rmult_lt_compat_r P _ _ HP Hlt_c) | right; unfold P; ring]. }
    assert (Hc0 : c_abs (coeff n) = 0).
    { pose proof (c_abs_nonneg' (coeff n)) as Hnn.
      destruct (Rle_lt_dec (c_abs (coeff n)) 0); [lra |].
      exfalso. exact (Rlt_irrefl _ (Hc_eps (c_abs (coeff n)) ltac:(lra))). }
    unfold c_abs, c_norm2 in Hc0; cbn [fst snd] in Hc0.
    pose proof (Rle_0_sqr (fst (coeff n))) as Hs1; pose proof (Rle_0_sqr (snd (coeff n))) as Hs2.
    unfold Rsqr in *.
    assert (Hsq0 : fst (coeff n) * fst (coeff n) + snd (coeff n) * snd (coeff n) = 0).
    { rewrite <- (sqrt_def (fst (coeff n) * fst (coeff n) + snd (coeff n) * snd (coeff n))) by nra.
      rewrite Hc0; ring. }
    destruct (coeff n) as [cr ci]; cbn [fst snd] in *; unfold c_zero; f_equal; nra. }
  assert (HFw_small : forall eps : R, 0 < eps -> c_abs (c_mul (0, 2 * PI) (F w)) < eps).
  { intros eps Heps.
    destruct (inv_2_pow_small (eps / (8 * PI * (K + 1) + 1))
                ltac:(apply Rdiv_lt_0_compat; [exact Heps | pose proof PI_RGT_0; nra]))
      as [N HN].
    destruct (Hexp_cauchy w Hw N) as [rem [Heq Hrem_bd]].
    replace (c_sum_nat (fun n => c_mul (c_pow (c_sub w z0) n) (coeff n)) N) with c_zero in Heq.
    - assert (HF_rem : c_mul (0, 2 * PI) (F w) = rem)
        by (rewrite Heq; destruct rem; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring).
      rewrite HF_rem. eapply Rle_lt_trans; [exact Hrem_bd |].
      assert (Hpow_le : pow (c_abs (c_sub w z0) / rad) N <= pow (/ 2) N).
      { apply pow_incr; split.
        - unfold Rdiv; apply Rmult_le_pos; [apply c_abs_nonneg' | left; apply Rinv_0_lt_compat; exact HR].
        - apply (Rmult_le_reg_r rad); [exact HR |].
          replace (c_abs (c_sub w z0) / rad * rad) with (c_abs (c_sub w z0)) by (field; lra).
          replace (/ 2 * rad) with (rad / 2) by field. exact Hw. }
      eapply Rle_lt_trans.
      + apply Rmult_le_compat_l; [pose proof PI_RGT_0; nra | exact Hpow_le].
      + assert (H1 : 8 * PI * K * pow (/ 2) N <= 8 * PI * (K + 1) * pow (/ 2) N)
          by (pose proof PI_RGT_0; pose proof (pow_le (/ 2) N ltac:(lra)); nra).
        eapply Rle_lt_trans; [exact H1 |].
        apply (Rmult_lt_reg_r (/ (8 * PI * (K + 1) + 1)));
          [apply Rinv_0_lt_compat; pose proof PI_RGT_0; nra |].
        replace (8 * PI * (K + 1) * pow (/ 2) N * / (8 * PI * (K + 1) + 1))
          with ((8 * PI * (K + 1) / (8 * PI * (K + 1) + 1)) * pow (/ 2) N) by (field; pose proof PI_RGT_0; nra).
        replace (eps * / (8 * PI * (K + 1) + 1)) with (1 * (eps / (8 * PI * (K + 1) + 1))) by (unfold Rdiv; ring).
        assert (Hfrac : 8 * PI * (K + 1) / (8 * PI * (K + 1) + 1) <= 1).
        { apply (Rmult_le_reg_r (8 * PI * (K + 1) + 1)); [pose proof PI_RGT_0; nra |].
          unfold Rdiv; replace (8 * PI * (K + 1) * / (8 * PI * (K + 1) + 1) * (8 * PI * (K + 1) + 1))
            with (8 * PI * (K + 1)) by (field; pose proof PI_RGT_0; nra). lra. }
        pose proof (pow_le (/ 2) N ltac:(lra)).
        assert (Hsc : 8 * PI * (K + 1) / (8 * PI * (K + 1) + 1) * pow (/ 2) N <= 1 * pow (/ 2) N)
          by (apply Rmult_le_compat_r; lra).
        lra.
    - symmetry. clear - Hcoeff_zero. induction N as [| k IH]; [reflexivity |].
      cbn [c_sum_nat]. rewrite IH, Hcoeff_zero.
      destruct (c_pow (c_sub w z0) k); unfold c_mul, c_add, c_zero; cbn [fst snd]; f_equal; ring. }
  assert (Habs0 : c_abs (c_mul (0, 2 * PI) (F w)) = 0).
  { pose proof (c_abs_nonneg' (c_mul (0, 2 * PI) (F w))) as Hnn.
    destruct (Rle_lt_dec (c_abs (c_mul (0, 2 * PI) (F w))) 0) as [Hle | Hgt]; [lra |].
    exfalso. exact (Rlt_irrefl _ (HFw_small _ Hgt)). }
  rewrite c_abs_mul_p2 in Habs0.
  assert (Hpi_abs : c_abs (0, 2 * PI) = 2 * PI).
  { unfold c_abs, c_norm2; cbn [fst snd].
    replace (0 * 0 + 2 * PI * (2 * PI)) with ((2 * PI) * (2 * PI)) by ring.
    apply sqrt_square; pose proof PI_RGT_0; lra. }
  rewrite Hpi_abs in Habs0.
  assert (HFw_abs0 : c_abs (F w) = 0) by (pose proof PI_RGT_0; nra).
  unfold c_abs, c_norm2 in HFw_abs0; cbn [fst snd] in HFw_abs0.
  pose proof (Rle_0_sqr (fst (F w))) as Hs1; pose proof (Rle_0_sqr (snd (F w))) as Hs2.
  unfold Rsqr in *.
  assert (Hsq0 : fst (F w) * fst (F w) + snd (F w) * snd (F w) = 0).
  { rewrite <- (sqrt_def (fst (F w) * fst (F w) + snd (F w) * snd (F w))) by nra.
    rewrite HFw_abs0; ring. }
  destruct (F w) as [fr fi]; cbn [fst snd] in *; unfold c_zero; f_equal; nra.
Qed.

Theorem holomorphic_identity_halfplane :
  forall (sg_min sg_agree : R) (F F' : C -> C),
    sg_min < sg_agree ->
    is_hol_halfplane sg_min F F' ->
    (forall z, sg_agree < fst z -> F z = c_zero) ->
    forall z, sg_min < fst z -> F z = c_zero.
Proof.
  intros sg_min sg_agree F F' Hsg Hhol Hzero [sg t] Hgt.
  cbn [fst] in *.
  destruct (Rlt_le_dec sg_agree sg) as [Hag | Hle].
  - apply Hzero; exact Hag.
  - set (rad := (sg - sg_min) / 2).
    set (step := rad / 4).
    assert (Hrad : 0 < rad) by (unfold rad; lra).
    assert (Hstep : 0 < step) by (unfold step; lra).
    set (sg_box := (sg + sg_min) / 2).
    set (sg_hi := sg_agree + step + 1 + rad).
    set (t_lo := t - (rad + 1)).
    set (t_hi := t + (rad + 1)).
    assert (Hbox : is_hol_box F F' sg_box sg_hi t_lo t_hi)
      by (apply Hhol; unfold sg_box, sg_hi, t_lo, t_hi; lra).
    assert (Hchain : forall (n : nat) (x : R),
      sg_agree + step + 1 - INR n * step <= x ->
      sg <= x -> x <= sg_agree + step + 1 ->
      forall w : C, c_abs (c_sub w (x, t)) < step -> F w = c_zero).
    { induction n as [| m IH]; intros x Hlo Hsg_x Hhi w Hw.
      - cbn [INR] in Hlo. apply Hzero.
        pose proof (proj1 (c_abs_comp_bounds (c_sub w (x, t)))) as Hre.
        assert (Hlt : Rabs (fst (c_sub w (x, t))) < step) by (eapply Rle_lt_trans; [exact Hre | exact Hw]).
        unfold c_sub in Hlt; cbn [fst] in Hlt.
        apply Rabs_def2 in Hlt. lra.
      - destruct (Rle_lt_dec (sg_agree + step + 1 - INR m * step) x) as [Hin | Hleft].
        + apply (IH x Hin Hsg_x Hhi w Hw).
        + set (x_prev := Rmin (sg_agree + step + 1) (x + step)).
          assert (Hxp_lo : sg_agree + step + 1 - INR m * step <= x_prev).
          { unfold x_prev. pose proof (pos_INR m).
            apply Rmin_glb; [nra | rewrite S_INR in Hlo; nra]. }
          assert (Hxp_sg : sg <= x_prev) by (unfold x_prev; apply Rmin_glb; lra).
          assert (Hxp_hi : x_prev <= sg_agree + step + 1) by (unfold x_prev; apply Rmin_l).
          assert (Hxp_diff : 0 < x_prev - x /\ x_prev - x <= step).
          { unfold x_prev; split.
            - pose proof (pos_INR m). apply Rplus_lt_reg_r with x.
              replace (0 + x) with x by ring. replace (Rmin (sg_agree + step + 1) (x + step) - x + x) with (Rmin (sg_agree + step + 1) (x + step)) by ring.
              apply Rmin_glb_lt; nra.
            - pose proof (Rmin_r (sg_agree + step + 1) (x + step)); lra. }
          set (z_mid := ((x + x_prev) / 2, t)).
          set (del := (x_prev - x) / 2).
          assert (Hdel_pos : 0 < del) by (unfold del; lra).
          assert (Hdel_rad : del <= rad / 2) by (unfold del; unfold step in Hxp_diff; lra).
          assert (Hdisk_box : forall u, c_abs (c_sub u z_mid) <= rad ->
                                       in_box sg_box sg_hi t_lo t_hi u).
          { intros [ux uy] Hu.
            pose proof (c_abs_comp_bounds (c_sub (ux, uy) z_mid)) as [Hr Hi].
            assert (Hr' : Rabs (fst (c_sub (ux, uy) z_mid)) <= rad) by (eapply Rle_trans; [exact Hr | exact Hu]).
            assert (Hi' : Rabs (snd (c_sub (ux, uy) z_mid)) <= rad) by (eapply Rle_trans; [exact Hi | exact Hu]).
            unfold c_sub, z_mid in Hr', Hi'; cbn [fst snd] in Hr', Hi'.
            unfold Rabs in Hr', Hi'.
            destruct (Rcase_abs (ux - (x + x_prev) / 2)), (Rcase_abs (uy - t));
              unfold in_box, sg_box, sg_hi, t_lo, t_hi, step, rad in *; cbn [fst snd]; lra. }
          assert (Hzero_mid : forall u, c_abs (c_sub u z_mid) < del -> F u = c_zero).
          { intros u Hu. apply (IH x_prev Hxp_lo Hxp_sg Hxp_hi u).
            replace (c_sub u (x_prev, t)) with (c_add (c_sub u z_mid) (c_sub z_mid (x_prev, t)))
              by (destruct u, z_mid; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
            eapply Rle_lt_trans; [apply c_abs_triang |].
            replace (c_abs (c_sub z_mid (x_prev, t))) with del.
            - unfold del in Hu |- *; lra.
            - unfold z_mid, del, c_sub, c_abs, c_norm2; cbn [fst snd].
              replace (((x + x_prev) / 2 - x_prev) * ((x + x_prev) / 2 - x_prev) + (t - t) * (t - t))
                with (((x_prev - x) / 2) * ((x_prev - x) / 2)) by field.
              symmetry; apply sqrt_square; lra. }
          apply (hol_box_power_series_zero F F' sg_box sg_hi t_lo t_hi z_mid rad del
                   Hdel_pos Hdel_rad Hdisk_box Hbox Hzero_mid w).
          replace (c_sub w z_mid) with (c_add (c_sub w (x, t)) (c_sub (x, t) z_mid))
            by (destruct w, z_mid; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
          eapply Rle_trans; [apply c_abs_triang |].
          replace (c_abs (c_sub (x, t) z_mid)) with del;
            [unfold del; unfold step in Hw, Hxp_diff |- *; lra
            | unfold z_mid, del, c_sub, c_abs, c_norm2; cbn [fst snd];
              replace ((x - (x + x_prev) / 2) * (x - (x + x_prev) / 2) + (t - t) * (t - t))
                with (((x_prev - x) / 2) * ((x_prev - x) / 2)) by field;
              symmetry; apply sqrt_square; lra]. }
    set (gap := (sg_agree + step + 1 - sg) / step).
    destruct (archimed gap) as [HN _].
    assert (Hup_nn : (0 <= up gap)%Z).
    { assert (Hgap_pos : 0 < gap) by (unfold gap; apply Rdiv_lt_0_compat; lra).
      apply le_IZR; simpl IZR; lra. }
    set (N := Z.to_nat (up gap)).
    apply (Hchain N sg).
    + assert (HN_le : gap <= INR N).
      { unfold N. rewrite INR_IZR_INZ, Z2Nat.id by exact Hup_nn. lra. }
      unfold gap in HN_le.
      apply (Rmult_le_compat_r step _ _ ltac:(lra)) in HN_le.
      replace ((sg_agree + step + 1 - sg) / step * step)
        with (sg_agree + step + 1 - sg) in HN_le by (field; lra).
      lra.
    + lra.
    + lra.
    + unfold c_sub, c_abs, c_norm2; cbn [fst snd].
      replace ((sg - sg) * (sg - sg) + (t - t) * (t - t)) with 0 by ring.
      rewrite sqrt_0. exact Hstep.
Qed.

