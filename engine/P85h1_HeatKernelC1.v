(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85h1_HeatKernelC1.v — `C^1` Regularity & Uniform Tail of the Periodized
    Gaussian Heat Kernel `F_heat` on `[0, 1/2]` (P85 series).

    Composes `N09_RadialDecayLine`, `N11_GaussianLine`, `P85g1_RiemannCalculus`,
    and `P85h_PoissonPeriodize`:
      - `F_heat t Ht x`: constructive limit of `gauss_shift_partial t x`
      - `F_heat_spec`, `F_heat_even`, `F_heat_unif_tail`
      - `F_heat_d1 t Ht x`: termwise derivative limit
      - `F_heat_C1_on_half`: `F_heat` is `C^1` on `[0, 1/2]` with continuous,
        uniformly bounded derivative `F_heat_d1`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT.
From SBP Require Import N09_RadialDecayLine N11_GaussianLine
                        P85g1_RiemannCalculus P85h_PoissonPeriodize.

Open Scope R_scope.

Lemma gauss_shift_converges_sig : forall t x,
  0 < t -> {F : R | Un_cv (gauss_shift_partial t x) F}.
Proof.
  intros t x Ht.
  set (r := exp (- PI * t)).
  pose proof PI_RGT_0.
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  set (B := 2 * exp (PI * t * (Rabs x + 1) * (Rabs x + 1))).
  assert (HB : 0 <= B) by (unfold B; pose proof (exp_pos (PI * t * (Rabs x + 1) * (Rabs x + 1))); lra).
  assert (Hterm : forall k,
    Rabs (gauss_kernel t (x + INR (S k)) + gauss_kernel t (x - INR (S k))) <= B * pow r k).
  { intros k.
    rewrite Rabs_pos_eq by (pose proof (gauss_kernel_pos t (x + INR (S k)));
                            pose proof (gauss_kernel_pos t (x - INR (S k))); lra).
    pose proof (gauss_shift_decay_bound t x (Rabs x) (INR (S k)) Ht (Rabs_pos x) (pos_INR (S k)) ltac:(lra)) as H1.
    pose proof (gauss_shift_decay_bound t (- x) (Rabs x) (INR (S k)) Ht (Rabs_pos x) (pos_INR (S k))
                  ltac:(rewrite Rabs_Ropp; lra)) as H2.
    replace (- x + INR (S k)) with (- (x - INR (S k))) in H2 by ring.
    rewrite gauss_kernel_even in H2.
    assert (Hexp_le : exp (- PI * t * INR (S k)) <= pow r k).
    { unfold r. rewrite pow_exp_INR, S_INR. assert (Hpit : 0 < PI * t) by nra. left; apply exp_increasing; nra. }
    pose proof (exp_pos (PI * t * (Rabs x + 1) * (Rabs x + 1))). unfold B. nra. }
  destruct (Rsum_nat_converges_of_geom_dom_sig _ B r HB Hr0 Hr1 Hterm) as [S0 HS0].
  exists (gauss_kernel t x + S0). intros eps Heps.
  destruct (HS0 eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). unfold R_dist, gauss_shift_partial in *.
  replace (gauss_kernel t x + Rsum_nat _ n - (gauss_kernel t x + S0))
    with (Rsum_nat (fun k => gauss_kernel t (x + INR (S k)) + gauss_kernel t (x - INR (S k))) n - S0) by ring.
  exact HN.
Qed.

Definition F_heat (t : R) (Ht : 0 < t) (x : R) : R :=
  proj1_sig (gauss_shift_converges_sig t x Ht).

Lemma F_heat_spec : forall t (Ht : 0 < t) x,
  Un_cv (gauss_shift_partial t x) (F_heat t Ht x).
Proof. intros t Ht x. exact (proj2_sig (gauss_shift_converges_sig t x Ht)). Qed.

Lemma F_heat_even : forall t (Ht : 0 < t) x,
  F_heat t Ht (- x) = F_heat t Ht x.
Proof.
  intros t Ht x.
  pose proof (F_heat_spec t Ht (- x)) as H1.
  pose proof (F_heat_spec t Ht x) as H2.
  assert (H1' : Un_cv (gauss_shift_partial t x) (F_heat t Ht (- x))).
  { intros eps Heps. destruct (H1 eps Heps) as [N HN]. exists N. intros n Hn.
    rewrite <- gauss_shift_even_partial. apply HN; exact Hn. }
  exact (UL_sequence _ _ _ H1' H2).
Qed.

Lemma F_heat_unif_tail : forall t (Ht : 0 < t) x N,
  Rabs x <= 1 ->
  let r := exp (- PI * t) in
  let B := 2 * exp (4 * PI * t) in
  Rabs (F_heat t Ht x - gauss_shift_partial t x N) <= B * pow r N / (1 - r).
Proof.
  intros t Ht x N Hx r B.
  pose proof PI_RGT_0 as Hpi.
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  assert (Hterm : forall k,
    gauss_kernel t (x + INR (S k)) + gauss_kernel t (x - INR (S k)) <= B * pow r k).
  { intros k.
    pose proof (gauss_shift_decay_bound t x 1 (INR (S k)) Ht ltac:(lra) (pos_INR (S k)) Hx) as H1.
    pose proof (gauss_shift_decay_bound t (- x) 1 (INR (S k)) Ht ltac:(lra) (pos_INR (S k))
                  ltac:(rewrite Rabs_Ropp; exact Hx)) as H2.
    replace (- x + INR (S k)) with (- (x - INR (S k))) in H2 by ring.
    rewrite gauss_kernel_even in H2.
    assert (He : exp (- PI * t * INR (S k)) <= pow r k).
    { unfold r. rewrite pow_exp_INR, S_INR. assert (Hpit : 0 < PI * t) by nra. left; apply exp_increasing; nra. }
    replace (PI * t * (1 + 1) * (1 + 1)) with (4 * PI * t) in H1, H2 by ring.
    pose proof (exp_pos (4 * PI * t)). unfold B. nra. }
  assert (Hfin : forall M, (N <= M)%nat ->
    Rabs (gauss_shift_partial t x M - gauss_shift_partial t x N) <= B * pow r N / (1 - r)).
  { intros M HNM.
    assert (Hsum_bd : Rabs (gauss_shift_partial t x M - gauss_shift_partial t x N) <=
                      B * (Rsum_nat (fun k => pow r k) M - Rsum_nat (fun k => pow r k) N)).
    { induction M as [| k IH]; [assert (N = O) by lia; subst; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra |].
      destruct (le_lt_dec N k) as [Hle | Hgt].
      - specialize (IH Hle). unfold gauss_shift_partial in *. cbn [Rsum_nat].
        set (S_k := Rsum_nat (fun j => gauss_kernel t (x + INR (S j)) + gauss_kernel t (x - INR (S j))) k).
        set (S_N := Rsum_nat (fun j => gauss_kernel t (x + INR (S j)) + gauss_kernel t (x - INR (S j))) N).
        set (t_k := gauss_kernel t (x + INR (S k)) + gauss_kernel t (x - INR (S k))).
        replace (gauss_kernel t x + (S_k + t_k) - (gauss_kernel t x + S_N))
          with ((gauss_kernel t x + S_k - (gauss_kernel t x + S_N)) + t_k) by ring.
        apply Rle_trans with (Rabs (gauss_kernel t x + S_k - (gauss_kernel t x + S_N)) + Rabs t_k);
          [apply Rabs_triang |].
        rewrite (Rabs_pos_eq t_k) by (unfold t_k; pose proof (gauss_kernel_pos t (x + INR (S k)));
                                      pose proof (gauss_kernel_pos t (x - INR (S k))); lra).
        pose proof (Hterm k). fold S_k S_N in IH. unfold t_k in *. nra.
      - assert (N = S k) by lia; subst; rewrite !Rminus_diag_eq, Rabs_R0 by reflexivity; lra. }
    apply Rle_trans with (B * (Rsum_nat (fun k => pow r k) M - Rsum_nat (fun k => pow r k) N)); [exact Hsum_bd |].
    rewrite !geom_Rsum_bound by assumption.
    replace ((1 - pow r M) / (1 - r) - (1 - pow r N) / (1 - r))
      with ((pow r N - pow r M) / (1 - r)) by (field; lra).
    pose proof (pow_lt r M Hr0). pose proof (exp_pos (4 * PI * t)).
    assert (Hi : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
    assert (Hle_r : (pow r N - pow r M) * / (1 - r) <= pow r N * / (1 - r)) by nra.
    unfold Rdiv in *.
    replace (B * pow r N * / (1 - r)) with (B * (pow r N * / (1 - r))) by ring.
    apply Rmult_le_compat_l; [unfold B; lra | exact Hle_r]. }
  set (Bd := B * pow r N / (1 - r)).
  destruct (Rle_lt_dec (Rabs (F_heat t Ht x - gauss_shift_partial t x N)) Bd) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  set (e1 := (Rabs (F_heat t Ht x - gauss_shift_partial t x N) - Bd) / 2).
  destruct (F_heat_spec t Ht x e1 ltac:(unfold e1; lra)) as [M0 HM0].
  set (M := Nat.max N M0).
  pose proof (Hfin M ltac:(unfold M; lia)) as HM.
  pose proof (HM0 M ltac:(unfold M; lia)) as HM'. unfold R_dist in HM'.
  assert (Htri : Rabs (F_heat t Ht x - gauss_shift_partial t x N) <=
                 Rabs (F_heat t Ht x - gauss_shift_partial t x M) +
                 Rabs (gauss_shift_partial t x M - gauss_shift_partial t x N)).
  { replace (F_heat t Ht x - gauss_shift_partial t x N)
      with ((F_heat t Ht x - gauss_shift_partial t x M) +
            (gauss_shift_partial t x M - gauss_shift_partial t x N)) at 1 by ring.
    apply Rabs_triang. }
  rewrite Rabs_minus_sym in HM'. unfold e1, Bd in *. lra.
Qed.

Definition gd1 (t x : R) : R := - 2 * PI * t * x * gauss_kernel t x.

Definition gauss_shift_d1_partial (t x : R) (N : nat) : R :=
  gd1 t x + Rsum_nat (fun k => gd1 t (x + INR (S k)) + gd1 t (x - INR (S k))) N.

Lemma exp_half_dom_linear : forall a u,
  0 < a -> 0 <= u ->
  u * exp (- a * u) <= (2 / a) * exp (- a * u / 2).
Proof.
  intros a u Ha Hu.
  set (z := a * u / 2).
  assert (Hz : 0 <= z) by (unfold z; nra).
  assert (Hez : z <= exp z).
  { destruct Hz as [Hp | <-]; [pose proof (exp_ineq1 z ltac:(lra)); lra | rewrite exp_0; lra]. }
  assert (Hinv : z * exp (- z) <= 1).
  { rewrite exp_Ropp. apply Rmult_le_reg_r with (exp z); [apply exp_pos |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by (pose proof (exp_pos z); lra). exact Hez. }
  replace (- a * u) with (- z + - z) by (unfold z; field; lra).
  rewrite exp_plus.
  replace ((- z + - z) / 2) with (- z) by field.
  replace (u * (exp (- z) * exp (- z))) with (((2 / a) * exp (- z)) * (z * exp (- z))) by (unfold z; field; lra).
  apply Rle_trans with (((2 / a) * exp (- z)) * 1); [| rewrite Rmult_1_r; apply Rle_refl].
  apply Rmult_le_compat_l; [assert (H2a : 0 < 2 / a) by (apply Rdiv_lt_0_compat; lra); pose proof (exp_pos (- z)); nra | exact Hinv].
Qed.

Lemma gd1_shift_bound : forall t x k,
  0 < t -> Rabs x <= 1 ->
  let r2 := exp (- PI * t / 2) in
  let B1 := 4 * (2 * PI * t + 4) * exp (4 * PI * t) in
  Rabs (gd1 t (x + INR (S k)) + gd1 t (x - INR (S k))) <= B1 * pow r2 k.
Proof.
  intros t x k Ht Hx r2 B1.
  pose proof PI_RGT_0 as Hpi.
  assert (Hpit : 0 < PI * t) by nra.
  assert (Hone : forall y, Rabs y <= 1 ->
    Rabs (gd1 t (y + INR (S k))) <= 2 * (2 * PI * t + 4) * exp (4 * PI * t) * pow r2 k).
  { intros y Hy. unfold gd1.
    replace (- 2 * PI * t * (y + INR (S k)) * gauss_kernel t (y + INR (S k)))
      with (- (2 * PI * t * (y + INR (S k)) * gauss_kernel t (y + INR (S k)))) by ring.
    rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq 2), (Rabs_pos_eq PI), (Rabs_pos_eq t),
            (Rabs_pos_eq (gauss_kernel t _)) by (try apply gauss_kernel_nonneg; lra).
    assert (Hy_bd : Rabs (y + INR (S k)) <= 1 + INR (S k)).
    { apply Rle_trans with (Rabs y + Rabs (INR (S k))); [apply Rabs_triang |].
      rewrite (Rabs_pos_eq (INR (S k))) by apply pos_INR. lra. }
    pose proof (gauss_shift_decay_bound t y 1 (INR (S k)) Ht ltac:(lra) (pos_INR (S k)) Hy) as Hg.
    replace (PI * t * (1 + 1) * (1 + 1)) with (4 * PI * t) in Hg by ring.
    pose proof (exp_half_dom_linear (PI * t) (INR (S k)) Hpit (pos_INR (S k))) as Hlin.
    assert (He2 : exp (- PI * t * INR (S k) / 2) <= pow r2 k).
    { unfold r2. rewrite pow_exp_INR, S_INR.
      assert (He : - PI * t * (INR k + 1) / 2 <= INR k * (- PI * t / 2)) by (unfold Rdiv; nra).
      destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    assert (He1 : exp (- PI * t * INR (S k)) <= pow r2 k).
    { apply Rle_trans with (exp (- PI * t * INR (S k) / 2)); [| exact He2].
      pose proof (pos_INR (S k)).
      assert (He : - PI * t * INR (S k) <= - PI * t * INR (S k) / 2) by (unfold Rdiv; nra).
      destruct He as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
    assert (Hmul1 : (1 + INR (S k)) * exp (- PI * t * INR (S k)) <= (1 + 2 / (PI * t)) * pow r2 k).
    { replace (- (PI * t) * INR (S k)) with (- PI * t * INR (S k)) in Hlin by ring.
      replace (- (PI * t) * INR (S k) / 2) with (- PI * t * INR (S k) / 2) in Hlin by field.
      replace ((1 + INR (S k)) * exp (- PI * t * INR (S k)))
        with (exp (- PI * t * INR (S k)) + INR (S k) * exp (- PI * t * INR (S k))) by ring.
      assert (H2pit : 0 < 2 / (PI * t)) by (apply Rdiv_lt_0_compat; lra).
      nra. }
    assert (Hmul2 : 2 * PI * t * (1 + 2 / (PI * t)) = 2 * PI * t + 4) by (field; lra).
    pose proof (exp_pos (4 * PI * t)). pose proof (pow_lt r2 k (exp_pos _)).
    pose proof (gauss_kernel_nonneg t (y + INR (S k))). pose proof (Rabs_pos (y + INR (S k))).
    assert (Hstep1 : Rabs (y + INR (S k)) * gauss_kernel t (y + INR (S k)) <=
                     exp (4 * PI * t) * ((1 + 2 / (PI * t)) * pow r2 k)).
    { apply Rle_trans with ((1 + INR (S k)) * (exp (4 * PI * t) * exp (- PI * t * INR (S k)))); [nra |].
      replace ((1 + INR (S k)) * (exp (4 * PI * t) * exp (- PI * t * INR (S k))))
        with (exp (4 * PI * t) * ((1 + INR (S k)) * exp (- PI * t * INR (S k)))) by ring.
      nra. }
    assert (Hstep2 : 2 * PI * t * (Rabs (y + INR (S k)) * gauss_kernel t (y + INR (S k))) <=
                     2 * PI * t * (exp (4 * PI * t) * ((1 + 2 / (PI * t)) * pow r2 k))) by nra.
    replace (2 * PI * t * (exp (4 * PI * t) * ((1 + 2 / (PI * t)) * pow r2 k)))
      with ((2 * PI * t * (1 + 2 / (PI * t))) * exp (4 * PI * t) * pow r2 k) in Hstep2 by ring.
    rewrite Hmul2 in Hstep2.
    replace (2 * PI * t * Rabs (y + INR (S k)) * gauss_kernel t (y + INR (S k)))
      with (2 * PI * t * (Rabs (y + INR (S k)) * gauss_kernel t (y + INR (S k)))) by ring.
    assert (He4p : 0 < exp (4 * PI * t) * pow r2 k) by nra. nra. }
  apply Rle_trans with (Rabs (gd1 t (x + INR (S k))) + Rabs (gd1 t (x - INR (S k)))); [apply Rabs_triang |].
  pose proof (Hone x Hx) as H1.
  pose proof (Hone (- x) ltac:(rewrite Rabs_Ropp; exact Hx)) as H2.
  assert (Hodd : gd1 t (- x + INR (S k)) = - gd1 t (x - INR (S k))).
  { unfold gd1. replace (- x + INR (S k)) with (- (x - INR (S k))) by ring.
    rewrite gauss_kernel_even. ring. }
  rewrite Hodd, Rabs_Ropp in H2. unfold B1. lra.
Qed.

Lemma gauss_shift_d1_converges_sig : forall t x,
  0 < t -> Rabs x <= 1 ->
  {D : R | Un_cv (gauss_shift_d1_partial t x) D}.
Proof.
  intros t x Ht Hx.
  pose proof PI_RGT_0 as Hpi.
  set (r2 := exp (- PI * t / 2)).
  assert (Hr0 : 0 < r2) by (unfold r2; apply exp_pos).
  assert (Hr1 : r2 < 1) by (rewrite <- exp_0; unfold r2; apply exp_increasing; nra).
  set (B1 := 4 * (2 * PI * t + 4) * exp (4 * PI * t)).
  assert (HB1 : 0 <= B1) by (unfold B1; pose proof (exp_pos (4 * PI * t)); assert (Hpt : 0 < 4 * (2 * PI * t + 4)) by nra; nra).
  destruct (Rsum_nat_converges_of_geom_dom_sig _ B1 r2 HB1 Hr0 Hr1
              (fun k => gd1_shift_bound t x k Ht Hx)) as [S0 HS0].
  exists (gd1 t x + S0). intros eps Heps.
  destruct (HS0 eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). unfold R_dist, gauss_shift_d1_partial in *.
  replace (gd1 t x + Rsum_nat _ n - (gd1 t x + S0))
    with (Rsum_nat (fun k => gd1 t (x + INR (S k)) + gd1 t (x - INR (S k))) n - S0) by ring.
  exact HN.
Qed.

Definition F_heat_d1 (t : R) (Ht : 0 < t) (x : R) : R :=
  match Rle_dec (Rabs x) 1 with
  | left Hx => proj1_sig (gauss_shift_d1_converges_sig t x Ht Hx)
  | right _ => 0
  end.

Lemma F_heat_d1_spec : forall t (Ht : 0 < t) x,
  Rabs x <= 1 -> Un_cv (gauss_shift_d1_partial t x) (F_heat_d1 t Ht x).
Proof.
  intros t Ht x Hx. unfold F_heat_d1.
  destruct (Rle_dec (Rabs x) 1) as [Hx' | Hx']; [| contradiction].
  exact (proj2_sig (gauss_shift_d1_converges_sig t x Ht Hx')).
Qed.

Theorem F_heat_C1_on_open_unit : forall t (Ht : 0 < t),
  (forall x, Rabs x < 1 -> derivable_pt_lim (F_heat t Ht) x (F_heat_d1 t Ht x)) /\
  (forall x, Rabs x < 1 -> continuity_pt (F_heat_d1 t Ht) x) /\
  (exists L, 0 <= L /\ forall x, Rabs x <= 1 -> Rabs (F_heat_d1 t Ht x) <= L).
Proof.
  intros t Ht. pose proof PI_RGT_0 as Hpi.
  set (r2 := exp (- PI * t / 2)).
  assert (Hr2_0 : 0 < r2) by (unfold r2; apply exp_pos).
  assert (Hr2_1 : r2 < 1) by (rewrite <- exp_0; unfold r2; apply exp_increasing; nra).
  set (B1 := 4 * (2 * PI * t + 4) * exp (4 * PI * t)).
  assert (HB1 : 0 <= B1) by (unfold B1; pose proof (exp_pos (4 * PI * t)); assert (Hpt : 0 < 4 * (2 * PI * t + 4)) by nra; nra).
  assert (Hd1_fin : forall x N M, Rabs x <= 1 -> (N <= M)%nat ->
    Rabs (gauss_shift_d1_partial t x M - gauss_shift_d1_partial t x N) <= B1 * pow r2 N / (1 - r2)).
  { intros x N M Hx HNM.
    assert (Hsum_bd : Rabs (gauss_shift_d1_partial t x M - gauss_shift_d1_partial t x N) <=
                      B1 * (Rsum_nat (fun k => pow r2 k) M - Rsum_nat (fun k => pow r2 k) N)).
    { induction M as [| k IH]; [assert (N = O) by lia; subst; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra |].
      destruct (le_lt_dec N k) as [Hle | Hgt].
      - specialize (IH Hle). unfold gauss_shift_d1_partial in *. cbn [Rsum_nat].
        set (Sk := Rsum_nat (fun j => gd1 t (x + INR (S j)) + gd1 t (x - INR (S j))) k).
        set (SN := Rsum_nat (fun j => gd1 t (x + INR (S j)) + gd1 t (x - INR (S j))) N).
        set (tk := gd1 t (x + INR (S k)) + gd1 t (x - INR (S k))).
        replace (gd1 t x + (Sk + tk) - (gd1 t x + SN))
          with ((gd1 t x + Sk - (gd1 t x + SN)) + tk) by ring.
        apply Rle_trans with (Rabs (gd1 t x + Sk - (gd1 t x + SN)) + Rabs tk); [apply Rabs_triang |].
        pose proof (gd1_shift_bound t x k Ht Hx). fold Sk SN in IH. unfold tk, B1, r2 in *. nra.
      - assert (N = S k) by lia; subst; rewrite !Rminus_diag_eq, Rabs_R0 by reflexivity; lra. }
    apply Rle_trans with (B1 * (Rsum_nat (fun k => pow r2 k) M - Rsum_nat (fun k => pow r2 k) N)); [exact Hsum_bd |].
    rewrite !geom_Rsum_bound by assumption.
    replace ((1 - pow r2 M) / (1 - r2) - (1 - pow r2 N) / (1 - r2))
      with ((pow r2 N - pow r2 M) / (1 - r2)) by (field; lra).
    pose proof (pow_lt r2 M Hr2_0). assert (Hi : 0 < / (1 - r2)) by (apply Rinv_0_lt_compat; lra).
    assert (Hle_r : (pow r2 N - pow r2 M) * / (1 - r2) <= pow r2 N * / (1 - r2)) by nra.
    unfold Rdiv in *.
    replace (B1 * pow r2 N * / (1 - r2)) with (B1 * (pow r2 N * / (1 - r2))) by ring.
    apply Rmult_le_compat_l; [exact HB1 | exact Hle_r]. }
  assert (Hd1_tail : forall x N, Rabs x <= 1 ->
    Rabs (F_heat_d1 t Ht x - gauss_shift_d1_partial t x N) <= B1 * pow r2 N / (1 - r2)).
  { intros x N Hx.
    set (Bd := B1 * pow r2 N / (1 - r2)).
    destruct (Rle_lt_dec (Rabs (F_heat_d1 t Ht x - gauss_shift_d1_partial t x N)) Bd) as [Hle | Hgt]; [exact Hle |].
    exfalso. set (e1 := (Rabs (F_heat_d1 t Ht x - gauss_shift_d1_partial t x N) - Bd) / 2).
    destruct (F_heat_d1_spec t Ht x Hx e1 ltac:(unfold e1; lra)) as [M0 HM0].
    set (M := Nat.max N M0).
    pose proof (Hd1_fin x N M Hx ltac:(unfold M; lia)) as HM.
    pose proof (HM0 M ltac:(unfold M; lia)) as HM'. unfold R_dist in HM'. rewrite Rabs_minus_sym in HM'.
    assert (Htri : Rabs (F_heat_d1 t Ht x - gauss_shift_d1_partial t x N) <=
                   Rabs (F_heat_d1 t Ht x - gauss_shift_d1_partial t x M) +
                   Rabs (gauss_shift_d1_partial t x M - gauss_shift_d1_partial t x N)).
    { replace (F_heat_d1 t Ht x - gauss_shift_d1_partial t x N)
        with ((F_heat_d1 t Ht x - gauss_shift_d1_partial t x M) +
              (gauss_shift_d1_partial t x M - gauss_shift_d1_partial t x N)) at 1 by ring.
      apply Rabs_triang. }
    unfold e1, Bd in *. lra. }
  assert (Hpart_deriv : forall N x,
    derivable_pt_lim (fun u => gauss_shift_partial t u N) x (gauss_shift_d1_partial t x N)).
  { intros N x. unfold gauss_shift_partial, gauss_shift_d1_partial, gd1.
    apply derivable_pt_lim_plus; [apply gauss_kernel_deriv |].
    induction N as [| k IH]; cbn [Rsum_nat]; [apply derivable_pt_lim_const |].
    apply derivable_pt_lim_plus; [exact IH |].
    apply derivable_pt_lim_plus.
    - assert (Hl : derivable_pt_lim (fun u => u + INR (S k)) x 1).
      { replace 1 with (1 + 0) by ring. apply derivable_pt_lim_plus; [apply derivable_pt_lim_id | apply derivable_pt_lim_const]. }
      replace (- 2 * PI * t * (x + INR (S k)) * gauss_kernel t (x + INR (S k)))
        with (- 2 * PI * t * (x + INR (S k)) * gauss_kernel t (x + INR (S k)) * 1) by ring.
      exact (derivable_pt_lim_comp (fun u => u + INR (S k)) (gauss_kernel t) x 1 _ Hl (gauss_kernel_deriv t _)).
    - assert (Hl : derivable_pt_lim (fun u => u - INR (S k)) x 1).
      { replace 1 with (1 - 0) by ring. apply derivable_pt_lim_minus; [apply derivable_pt_lim_id | apply derivable_pt_lim_const]. }
      replace (- 2 * PI * t * (x - INR (S k)) * gauss_kernel t (x - INR (S k)))
        with (- 2 * PI * t * (x - INR (S k)) * gauss_kernel t (x - INR (S k)) * 1) by ring.
      exact (derivable_pt_lim_comp (fun u => u - INR (S k)) (gauss_kernel t) x 1 _ Hl (gauss_kernel_deriv t _)). }
  assert (Hpart_d1_cont : forall N, continuity (fun u => gauss_shift_d1_partial t u N)).
  { intros N x. unfold gauss_shift_d1_partial.
    assert (Hgd1_c : forall y, continuity_pt (gd1 t) y).
    { intros y. unfold gd1. apply continuity_pt_mult;
        [apply continuity_pt_scal; apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
        | apply derivable_continuous_pt; eexists; apply gauss_kernel_deriv]. }
    apply continuity_pt_plus; [apply Hgd1_c |].
    induction N as [| k IH]; cbn [Rsum_nat]; [apply continuity_pt_const; unfold constant; intros; reflexivity |].
    apply continuity_pt_plus; [exact IH |].
    apply continuity_pt_plus.
    - apply (continuity_pt_comp (fun u => u + INR (S k)) (gd1 t) x);
        [apply continuity_pt_plus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                   | apply continuity_pt_const; unfold constant; intros; reflexivity]
        | apply Hgd1_c].
    - apply (continuity_pt_comp (fun u => u - INR (S k)) (gd1 t) x);
        [apply continuity_pt_minus; [apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id
                                    | apply continuity_pt_const; unfold constant; intros; reflexivity]
        | apply Hgd1_c]. }
  assert (Hr2_cv0 : Un_cv (fun N => pow r2 N) 0).
  { intros eps Heps.
    set (M := - ln eps / (PI * t / 2)).
    destruct (archimed M) as [Hu _].
    exists (Z.to_nat (Z.max 0 (up M))). intros n Hn.
    unfold dist, R_met, R_dist. rewrite Rminus_0_r, Rabs_pos_eq by (left; apply pow_lt; exact Hr2_0).
    unfold r2. rewrite pow_exp_INR.
    assert (Hn_gt : M < INR n).
    { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
      apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
      rewrite INR_IZR_INZ. apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. lia. }
    assert (Hmul : INR n * (- PI * t / 2) < ln eps).
    { unfold M in Hn_gt.
      pose proof (Rmult_lt_compat_l (PI * t / 2) _ _ ltac:(nra) Hn_gt) as Hlt.
      replace (PI * t / 2 * (- ln eps / (PI * t / 2))) with (- ln eps) in Hlt by (field; nra). lra. }
    rewrite <- (exp_ln eps Heps). apply exp_increasing; exact Hmul. }
  assert (Hcont_d1 : forall x, Rabs x < 1 -> continuity_pt (F_heat_d1 t Ht) x).
  { intros x Hx eps Heps.
    destruct (Hr2_cv0 (eps * (1 - r2) / (3 * (B1 + 1)))
                ltac:(apply Rdiv_lt_0_compat; nra)) as [N HN].
    pose proof (HN N ltac:(lia)) as HNN. unfold R_dist in HNN.
    rewrite Rminus_0_r, Rabs_pos_eq in HNN by (left; apply pow_lt; exact Hr2_0).
    assert (Htail_lt : B1 * pow r2 N / (1 - r2) < eps / 3).
    { unfold Rdiv in *.
      assert (Hi : 0 < / (1 - r2)) by (apply Rinv_0_lt_compat; lra).
      assert (H1 : B1 * pow r2 N * / (1 - r2) <= B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2)).
      { replace (B1 * pow r2 N * / (1 - r2)) with ((B1 * / (1 - r2)) * pow r2 N) by ring.
        replace (B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2))
          with ((B1 * / (1 - r2)) * (eps * (1 - r2) * / (3 * (B1 + 1)))) by ring.
        apply Rmult_le_compat_l; [nra | lra]. }
      assert (H2 : B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2) < eps * / 3).
      { apply Rmult_lt_reg_r with (3 * (B1 + 1)); [lra |].
        replace (B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2) * (3 * (B1 + 1)))
          with (B1 * eps * ((1 - r2) * / (1 - r2)) * (/ (3 * (B1 + 1)) * (3 * (B1 + 1)))) by ring.
        rewrite !Rinv_r, Rinv_l by lra.
        replace (eps * / 3 * (3 * (B1 + 1))) with (eps * (B1 + 1)) by (field; lra). nra. }
      lra. }
    destruct (Hpart_d1_cont N x (eps / 3) ltac:(lra)) as [d [Hd Hdc]].
    exists (Rmin d ((1 - Rabs x) / 2)). split; [apply Rmin_pos; lra |].
    intros y [_ Hy].
    assert (Hy1 : Rabs y <= 1).
    { unfold R_dist in Hy.
      assert (Hy' : Rabs (y - x) < (1 - Rabs x) / 2)
        by (apply Rlt_le_trans with (Rmin d ((1 - Rabs x) / 2)); [exact Hy | apply Rmin_r]).
      assert (Htriy : Rabs y <= Rabs (y - x) + Rabs x)
        by (replace y with ((y - x) + x) at 1 by ring; apply Rabs_triang).
      lra. }
    assert (Hx_le1 : Rabs x <= 1) by lra.
    assert (Hdc' : Rabs (gauss_shift_d1_partial t y N - gauss_shift_d1_partial t x N) < eps / 3).
    { destruct (Req_dec y x) as [-> | Hne];
        [rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra
        | apply Hdc; split; [split; [exact I | auto] | apply Rlt_le_trans with (Rmin d ((1 - Rabs x) / 2)); [exact Hy | apply Rmin_l]]]. }
    pose proof (Hd1_tail x N Hx_le1) as Htx.
    pose proof (Hd1_tail y N Hy1) as Hty.
    unfold dist, R_met, R_dist.
    replace (F_heat_d1 t Ht y - F_heat_d1 t Ht x)
      with ((F_heat_d1 t Ht y - gauss_shift_d1_partial t y N) +
            (gauss_shift_d1_partial t y N - gauss_shift_d1_partial t x N) +
            (gauss_shift_d1_partial t x N - F_heat_d1 t Ht x)) by ring.
    apply Rle_lt_trans with (Rabs ((F_heat_d1 t Ht y - gauss_shift_d1_partial t y N) +
                                   (gauss_shift_d1_partial t y N - gauss_shift_d1_partial t x N)) +
                             Rabs (gauss_shift_d1_partial t x N - F_heat_d1 t Ht x)); [apply Rabs_triang |].
    apply Rle_lt_trans with (Rabs (F_heat_d1 t Ht y - gauss_shift_d1_partial t y N) +
                             Rabs (gauss_shift_d1_partial t y N - gauss_shift_d1_partial t x N) +
                             Rabs (gauss_shift_d1_partial t x N - F_heat_d1 t Ht x));
      [pose proof (Rabs_triang (F_heat_d1 t Ht y - gauss_shift_d1_partial t y N)
                               (gauss_shift_d1_partial t y N - gauss_shift_d1_partial t x N)); lra |].
    rewrite Rabs_minus_sym in Htx. lra. }
  assert (Hderiv_F : forall x, Rabs x < 1 -> derivable_pt_lim (F_heat t Ht) x (F_heat_d1 t Ht x)).
  { intros x Hx eps Heps.
    destruct (Hr2_cv0 (eps * (1 - r2) / (3 * (B1 + 1)))
                ltac:(apply Rdiv_lt_0_compat; nra)) as [N HN].
    pose proof (HN N ltac:(lia)) as HNN. unfold R_dist in HNN.
    rewrite Rminus_0_r, Rabs_pos_eq in HNN by (left; apply pow_lt; exact Hr2_0).
    assert (Htail_lt : B1 * pow r2 N / (1 - r2) < eps / 3).
    { unfold Rdiv in *.
      assert (Hi : 0 < / (1 - r2)) by (apply Rinv_0_lt_compat; lra).
      assert (H1 : B1 * pow r2 N * / (1 - r2) <= B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2)).
      { replace (B1 * pow r2 N * / (1 - r2)) with ((B1 * / (1 - r2)) * pow r2 N) by ring.
        replace (B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2))
          with ((B1 * / (1 - r2)) * (eps * (1 - r2) * / (3 * (B1 + 1)))) by ring.
        apply Rmult_le_compat_l; [nra | lra]. }
      assert (H2 : B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2) < eps * / 3).
      { apply Rmult_lt_reg_r with (3 * (B1 + 1)); [lra |].
        replace (B1 * (eps * (1 - r2) * / (3 * (B1 + 1))) * / (1 - r2) * (3 * (B1 + 1)))
          with (B1 * eps * ((1 - r2) * / (1 - r2)) * (/ (3 * (B1 + 1)) * (3 * (B1 + 1)))) by ring.
        rewrite !Rinv_r, Rinv_l by lra.
        replace (eps * / 3 * (3 * (B1 + 1))) with (eps * (B1 + 1)) by (field; lra). nra. }
      lra. }
    destruct (Hpart_deriv N x (eps / 3) ltac:(lra)) as [d Hd].
    set (d' := Rmin d ((1 - Rabs x) / 2)).
    assert (Hd' : 0 < d') by (unfold d'; apply Rmin_pos; [apply cond_pos | lra]).
    exists (mkposreal d' Hd'). intros h Hh Hhd.
    assert (Hxh_le1 : Rabs (x + h) <= 1).
    { cbn [pos] in Hhd.
      assert (Hh' : Rabs h < (1 - Rabs x) / 2) by (apply Rlt_le_trans with d'; [exact Hhd | unfold d'; apply Rmin_r]).
      assert (Htrih : Rabs (x + h) <= Rabs x + Rabs h) by apply Rabs_triang. lra. }
    assert (Hx_le1 : Rabs x <= 1) by lra.
    assert (Hrem_bd : Rabs (((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) N) -
                             (F_heat t Ht x - gauss_shift_partial t x N)) / h) <= B1 * pow r2 N / (1 - r2)).
    { assert (Hfin_mvt : forall M, (N <= M)%nat ->
        Rabs (((gauss_shift_partial t (x + h) M - gauss_shift_partial t (x + h) N) -
               (gauss_shift_partial t x M - gauss_shift_partial t x N)) / h) <= B1 * pow r2 N / (1 - r2)).
      { intros M HNM.
        set (df := fun u => gauss_shift_partial t u M - gauss_shift_partial t u N).
        set (df' := fun u => gauss_shift_d1_partial t u M - gauss_shift_d1_partial t u N).
        assert (Hdf' : forall u, derivable_pt_lim df u (df' u))
          by (intros u; apply derivable_pt_lim_minus; apply Hpart_deriv).
        assert (Hmv_ex : exists c, (df (x + h) - df x) / h = df' c /\ Rabs c <= 1).
        { destruct (Rtotal_order h 0) as [Hneg | [H0' | Hpos]].
          - destruct (MVT_cor2 df df' (x + h) x ltac:(lra) (fun u _ => Hdf' u)) as [c [Hmv [Hc1 Hc2]]].
            exists c. split.
            + replace (df (x + h) - df x) with (- (df x - df (x + h))) by ring. rewrite Hmv. field; exact Hh.
            + unfold Rabs in Hx_le1, Hxh_le1; destruct (Rcase_abs x), (Rcase_abs (x + h)); apply Rabs_le; lra.
          - contradiction.
          - destruct (MVT_cor2 df df' x (x + h) ltac:(lra) (fun u _ => Hdf' u)) as [c [Hmv [Hc1 Hc2]]].
            exists c. split.
            + rewrite Hmv. field; exact Hh.
            + unfold Rabs in Hx_le1, Hxh_le1; destruct (Rcase_abs x), (Rcase_abs (x + h)); apply Rabs_le; lra. }
        destruct Hmv_ex as [c [Hceq Hc1]].
        change ((gauss_shift_partial t (x + h) M - gauss_shift_partial t (x + h) N -
                 (gauss_shift_partial t x M - gauss_shift_partial t x N)) / h)
          with ((df (x + h) - df x) / h).
        rewrite Hceq. unfold df'. exact (Hd1_fin c N M Hc1 HNM). }
      set (LHS := ((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) N) -
                   (F_heat t Ht x - gauss_shift_partial t x N)) / h).
      set (Bd := B1 * pow r2 N / (1 - r2)).
      destruct (Rle_lt_dec (Rabs LHS) Bd) as [Hle | Hgt]; [exact Hle |].
      exfalso. set (e1 := (Rabs LHS - Bd) / 2).
      destruct (F_heat_spec t Ht (x + h) (e1 * Rabs h / 2)
                  ltac:(apply Rdiv_lt_0_compat; [pose proof (Rabs_pos_lt h Hh); unfold e1; nra | lra])) as [M1 HM1].
      destruct (F_heat_spec t Ht x (e1 * Rabs h / 2)
                  ltac:(apply Rdiv_lt_0_compat; [pose proof (Rabs_pos_lt h Hh); unfold e1; nra | lra])) as [M2 HM2].
      set (M := Nat.max N (Nat.max M1 M2)).
      pose proof (Hfin_mvt M ltac:(unfold M; lia)) as HM.
      pose proof (HM1 M ltac:(unfold M; lia)) as H1.
      pose proof (HM2 M ltac:(unfold M; lia)) as H2.
      unfold R_dist in H1, H2.
      set (LM := ((gauss_shift_partial t (x + h) M - gauss_shift_partial t (x + h) N) -
                  (gauss_shift_partial t x M - gauss_shift_partial t x N)) / h).
      assert (Hdiff : Rabs (LHS - LM) < e1).
      { unfold LHS, LM.
        replace (((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) N -
                   (F_heat t Ht x - gauss_shift_partial t x N)) / h) -
                 ((gauss_shift_partial t (x + h) M - gauss_shift_partial t (x + h) N -
                   (gauss_shift_partial t x M - gauss_shift_partial t x N)) / h))
          with (((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) M) +
                 (gauss_shift_partial t x M - F_heat t Ht x)) * / h) by (field; exact Hh).
        rewrite Rabs_mult, Rabs_inv.
        pose proof (Rabs_pos_lt h Hh) as Hah.
        apply Rmult_lt_reg_r with (Rabs h); [exact Hah |].
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
        apply Rle_lt_trans with (Rabs (F_heat t Ht (x + h) - gauss_shift_partial t (x + h) M) +
                                 Rabs (gauss_shift_partial t x M - F_heat t Ht x)); [apply Rabs_triang |].
        rewrite Rabs_minus_sym in H1. lra. }
      assert (Htri : Rabs LHS <= Rabs (LHS - LM) + Rabs LM)
        by (replace LHS with ((LHS - LM) + LM) at 1 by ring; apply Rabs_triang).
      fold LM in HM. unfold e1, Bd in *. lra. }
    pose proof (Hd h Hh ltac:(apply Rlt_le_trans with d'; [exact Hhd | unfold d'; apply Rmin_l])) as Hd_lt.
    pose proof (Hd1_tail x N Hx_le1) as Htx.
    replace ((F_heat t Ht (x + h) - F_heat t Ht x) / h - F_heat_d1 t Ht x)
      with (((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) N -
              (F_heat t Ht x - gauss_shift_partial t x N)) / h) +
            ((gauss_shift_partial t (x + h) N - gauss_shift_partial t x N) / h - gauss_shift_d1_partial t x N) +
            (gauss_shift_d1_partial t x N - F_heat_d1 t Ht x)) by (field; exact Hh).
    apply Rle_lt_trans with (Rabs (((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) N -
                                     (F_heat t Ht x - gauss_shift_partial t x N)) / h) +
                                   ((gauss_shift_partial t (x + h) N - gauss_shift_partial t x N) / h -
                                    gauss_shift_d1_partial t x N)) +
                             Rabs (gauss_shift_d1_partial t x N - F_heat_d1 t Ht x)); [apply Rabs_triang |].
    apply Rle_lt_trans with (Rabs ((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) N -
                                    (F_heat t Ht x - gauss_shift_partial t x N)) / h) +
                             Rabs ((gauss_shift_partial t (x + h) N - gauss_shift_partial t x N) / h -
                                   gauss_shift_d1_partial t x N) +
                             Rabs (gauss_shift_d1_partial t x N - F_heat_d1 t Ht x));
      [pose proof (Rabs_triang ((F_heat t Ht (x + h) - gauss_shift_partial t (x + h) N -
                                 (F_heat t Ht x - gauss_shift_partial t x N)) / h)
                               ((gauss_shift_partial t (x + h) N - gauss_shift_partial t x N) / h -
                                gauss_shift_d1_partial t x N)); lra |].
    rewrite Rabs_minus_sym in Htx. lra. }
  assert (Hbd_d1 : exists L, 0 <= L /\ forall x, Rabs x <= 1 -> Rabs (F_heat_d1 t Ht x) <= L).
  { exists (2 * PI * t + B1 / (1 - r2)).
    split.
    - assert (Hi : 0 < / (1 - r2)) by (apply Rinv_0_lt_compat; lra). unfold Rdiv. nra.
    - intros x Hx_le1.
      pose proof (Hd1_tail x 0%nat Hx_le1) as Ht0.
      cbn [pow] in Ht0. unfold gauss_shift_d1_partial in Ht0. cbn [Rsum_nat] in Ht0.
      rewrite Rplus_0_r, Rmult_1_r in Ht0.
      assert (Hgd0 : Rabs (gd1 t x) <= 2 * PI * t).
      { unfold gd1.
        replace (- 2 * PI * t * x * gauss_kernel t x) with (- (2 * PI * t * x * gauss_kernel t x)) by ring.
        rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq 2), (Rabs_pos_eq PI), (Rabs_pos_eq t),
          (Rabs_pos_eq (gauss_kernel t x)) by (try apply gauss_kernel_nonneg; lra).
        assert (Hg1 : gauss_kernel t x <= 1).
        { unfold gauss_kernel. rewrite <- exp_0.
          destruct (Req_dec x 0) as [-> | Hx0];
            [replace (- PI * t * 0 * 0) with 0 by ring; lra
            | left; apply exp_increasing; assert (Hpit : 0 < PI * t) by nra; assert (Hx2' : 0 < x * x) by nra; nra]. }
        pose proof (gauss_kernel_nonneg t x). pose proof (Rabs_pos x).
        assert (H1 : Rabs x * gauss_kernel t x <= 1) by nra.
        replace (2 * PI * t * Rabs x * gauss_kernel t x) with (2 * PI * t * (Rabs x * gauss_kernel t x)) by ring.
        assert (H2pit : 0 < 2 * PI * t) by nra. nra. }
      assert (Htri : Rabs (F_heat_d1 t Ht x) <= Rabs (F_heat_d1 t Ht x - gd1 t x) + Rabs (gd1 t x))
        by (replace (F_heat_d1 t Ht x) with ((F_heat_d1 t Ht x - gd1 t x) + gd1 t x) at 1 by ring; apply Rabs_triang).
      lra. }
  repeat split; [exact Hderiv_F | exact Hcont_d1 | exact Hbd_d1].
Qed.

Theorem F_heat_C1_on_half : forall t (Ht : 0 < t),
  (forall x, 0 <= x <= 1 / 2 -> derivable_pt_lim (F_heat t Ht) x (F_heat_d1 t Ht x)) /\
  (forall x, 0 <= x <= 1 / 2 -> continuity_pt (F_heat_d1 t Ht) x) /\
  (exists L, 0 <= L /\ forall x, 0 <= x <= 1 / 2 -> Rabs (F_heat_d1 t Ht x) <= L).
Proof.
  intros t Ht. destruct (F_heat_C1_on_open_unit t Ht) as [Hd [Hc [L [HL Hbd]]]].
  repeat split.
  - intros x Hx; apply Hd; apply Rabs_def1; lra.
  - intros x Hx; apply Hc; apply Rabs_def1; lra.
  - exists L; split; [exact HL | intros x Hx; apply Hbd; apply Rabs_le; lra].
Qed.

Lemma F_heat_periodic_1 : forall t (Ht : 0 < t) x,
  F_heat t Ht (x + 1) = F_heat t Ht x.
Proof.
  intros t Ht x.
  exact (gauss_shift_periodic_1 t x (F_heat t Ht (x + 1)) (F_heat t Ht x)
           Ht (F_heat_spec t Ht (x + 1)) (F_heat_spec t Ht x)).
Qed.

Lemma F_heat_periodic_Z : forall t (Ht : 0 < t) (m : Z) x,
  F_heat t Ht (x + IZR m) = F_heat t Ht x.
Proof.
  assert (Hnat : forall t (Ht : 0 < t) (n : nat) x, F_heat t Ht (x + INR n) = F_heat t Ht x).
  { intros t Ht n x. induction n as [| k IH]; [rewrite Rplus_0_r; reflexivity |].
    rewrite S_INR; replace (x + (INR k + 1)) with ((x + INR k) + 1) by ring.
    rewrite F_heat_periodic_1; exact IH. }
  intros t Ht m x. destruct (Z.le_gt_cases 0%Z m) as [Hm | Hm].
  - rewrite <- (Z2Nat.id m Hm), <- INR_IZR_INZ. apply Hnat.
  - set (n := Z.to_nat (- m)).
    assert (Hm_eq : m = (- Z.of_nat n)%Z) by (unfold n; lia).
    rewrite Hm_eq, opp_IZR, <- INR_IZR_INZ.
    symmetry; rewrite <- (Hnat t Ht n (x + - INR n)); f_equal; ring.
Qed.
