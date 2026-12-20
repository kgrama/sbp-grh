(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87am2_DirichletEuler341.v — Dirichlet Euler Product Convergence &
    Twisted 3-4-1 Inequality on Re(s) > 1
    (Section 2 of P87am_DirichletRamanujanKuttaka).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N12_QuadraticLine N13_SignedCFLine
                        P00R_CylinderEquivalence P02b_PrimePositionCylinder P03d_PrimeKuttakaCF
                        P85d_HeterodyneDifference P85e_EulerSieve P85f_ComplexDirichlet
                        P85l1_GammaIntegral
                        P87h_EulerPhasePositivity P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder P87s_KuttakaModularInversion
                        P87t_RamanujanCFError P87u_AllOddPrimePeriodZero
                        P87v_QuadraticL1NonZero P87ac_VonMangoldtHetCF
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.
From SBP Require Import P87am1_DirichletHeterodyneCF.

Open Scope R_scope.

(** ========================================================================= *)
(** 2. DIRICHLET EULER PRODUCT CONVERGENCE & TWISTED 3-4-1 ON Re(s) > 1       *)
(** ========================================================================= *)

Definition qleg_sieve_partial (p : Z) (ps : list nat) (s : C) (N : nat) : C :=
  c_sum_from1 (fun n => if not_div_by_list ps n
                        then c_mul (cyl_decode (qleg_cyl p n)) (nat_cpow_neg n s)
                        else c_zero) N.

Definition qleg_euler_denom_prod (p : Z) (ps : list nat) (s : C) : C :=
  fold_right (fun q acc => c_mul (qleg_euler_denom p q s) acc) c_one ps.

Lemma qleg_sieve_partial_converges : forall p ps s,
  Z.prime p -> (2 < p)%Z -> 1 < fst s ->
  exists L : C, c_lim (qleg_sieve_partial p ps s) L.
Proof.
  intros p ps s Hp Hp2 Hsg.
  set (a := fun n => if not_div_by_list ps n then cyl_decode (qleg_cyl p n) else c_zero).
  assert (Ha : forall n, (1 <= n)%nat -> c_abs (a n) <= 1).
  { intros n _. unfold a. destruct (not_div_by_list ps n).
    - apply cyl_unit_or_zero_abs_le_1, (dchi_unit (Z.to_nat p) (qleg_cyl p) (qleg_cyl_is_dirichlet p Hp Hp2)).
    - unfold c_abs, c_norm2, c_zero; simpl.
      replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra. }
  destruct (dirichlet_converges_re_gt_1 a 1 s ltac:(lra) Ha Hsg) as [L [HL _]].
  assert (Heq : forall N, qleg_sieve_partial p ps s N = dirichlet_partial a s N).
  { intros N. unfold qleg_sieve_partial, dirichlet_partial, c_sum_from1.
    induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
    rewrite IH. f_equal. unfold a.
    destruct (not_div_by_list ps (S k)); [reflexivity |].
    destruct (nat_cpow_neg (S k) s) as [x y]; unfold c_mul, c_zero; simpl; f_equal; ring. }
  exists L. destruct HL as [Hr Hi]. split; intros eps Heps.
  - destruct (Hr eps Heps) as [N HN]. exists N. intros n Hn. rewrite Heq. apply HN; exact Hn.
  - destruct (Hi eps Heps) as [N HN]. exists N. intros n Hn. rewrite Heq. apply HN; exact Hn.
Qed.

Lemma qleg_cyl_decode_scale : forall p q z,
  c_mul (cyl_decode (qleg_cyl p q)) z = c_scale (IZR (qleg p (Z.of_nat q))) z.
Proof.
  intros p q [x y]. unfold qleg_cyl.
  rewrite (quad_val_to_cyl_decode _ (qleg_range p (Z.of_nat q))).
  unfold c_mul, c_scale; cbn [fst snd]; f_equal; ring.
Qed.

Lemma qleg_sieve_partial_step : forall p q ps s N,
  Z.prime p -> (2 < p)%Z ->
  is_prime_natb q = true ->
  PrimeDescList ps ->
  (forall r, In r ps -> (r < q)%nat) ->
  c_sub (qleg_sieve_partial p ps s (q * N)%nat) (qleg_sieve_partial p (q :: ps) s (q * N)%nat) =
  c_mul (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q s)) (qleg_sieve_partial p ps s N).
Proof.
  intros p q ps s N Hp Hp2 Hq Hps Hlt.
  assert (Hq2 : (2 <= q)%nat).
  { apply is_prime_natb_iff_Zprime in Hq. pose proof (Z.prime_ge_2 _ Hq). lia. }
  unfold qleg_sieve_partial, c_sum_from1.
  induction N as [| k IH].
  - rewrite Nat.mul_0_r. cbn [c_sum].
    destruct (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q s)) as [x y];
      unfold c_sub, c_mul, c_zero; simpl; f_equal; ring.
  - replace (q * S k)%nat with (q * k + q)%nat by lia.
    rewrite !c_sum_split.
    assert (Hblk :
      c_sub (c_sum (fun j => if not_div_by_list ps (S (q * k + j))
                             then c_mul (cyl_decode (qleg_cyl p (S (q * k + j))))
                                        (nat_cpow_neg (S (q * k + j)) s)
                             else c_zero) q)
            (c_sum (fun j => if not_div_by_list (q :: ps) (S (q * k + j))
                             then c_mul (cyl_decode (qleg_cyl p (S (q * k + j))))
                                        (nat_cpow_neg (S (q * k + j)) s)
                             else c_zero) q) =
      c_mul (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q s))
            (if not_div_by_list ps (S k)
             then c_mul (cyl_decode (qleg_cyl p (S k))) (nat_cpow_neg (S k) s)
             else c_zero)).
    { rewrite c_sum_sub.
      replace q with (S (q - 1))%nat at 1 by lia.
      cbn [c_sum].
      assert (Hpref : c_sum (fun j =>
        c_sub (if not_div_by_list ps (S (q * k + j))
               then c_mul (cyl_decode (qleg_cyl p (S (q * k + j)))) (nat_cpow_neg (S (q * k + j)) s)
               else c_zero)
              (if not_div_by_list (q :: ps) (S (q * k + j))
               then c_mul (cyl_decode (qleg_cyl p (S (q * k + j)))) (nat_cpow_neg (S (q * k + j)) s)
               else c_zero)) (q - 1)%nat = c_zero).
      { apply c_sum_zero. intros j Hj.
        cbn [not_div_by_list].
        assert (Hmod : (S (q * k + j) mod q <> 0)%nat).
        { replace (S (q * k + j)) with ((S j) + k * q)%nat by lia.
          rewrite Nat.Div0.mod_add, Nat.mod_small by lia. lia. }
        rewrite (proj2 (Nat.eqb_neq _ _) Hmod). cbn [negb andb].
        destruct (not_div_by_list ps (S (q * k + j)));
          [destruct (c_mul (cyl_decode (qleg_cyl p (S (q * k + j)))) (nat_cpow_neg (S (q * k + j)) s)) as [x y] |];
          unfold c_sub, c_zero; simpl; f_equal; ring. }
      rewrite Hpref.
      replace (S (q * k + (q - 1)))%nat with (q * S k)%nat by lia.
      cbn [not_div_by_list].
      assert (Hmod0 : ((q * S k) mod q = 0)%nat)
        by (rewrite Nat.mul_comm; apply Nat.Div0.mod_mul).
      rewrite (proj2 (Nat.eqb_eq _ _) Hmod0). cbn [negb andb].
      rewrite (not_div_by_list_mul_prime q ps (S k) Hq Hps Hlt).
      destruct (not_div_by_list ps (S k)).
      - rewrite (nat_cpow_neg_mul q (S k) s ltac:(lia) ltac:(lia)).
        assert (Hchi : cyl_decode (qleg_cyl p (q * S k)) =
                       c_mul (cyl_decode (qleg_cyl p q)) (cyl_decode (qleg_cyl p (S k)))).
        { rewrite <- cyl_mul_decode.
          apply (proj1 (cyl_equiv_iff_decode_eq _ _)).
          apply (dchi_mul (Z.to_nat p) (qleg_cyl p) (qleg_cyl_is_dirichlet p Hp Hp2)). }
        rewrite Hchi.
        replace (cyl_decode (qleg_cyl p q)) with (IZR (qleg p (Z.of_nat q)), 0)
          by (unfold qleg_cyl; symmetry; apply quad_val_to_cyl_decode, qleg_range).
        destruct (nat_cpow_neg q s) as [r1 r2],
                 (cyl_decode (qleg_cyl p (S k))) as [c1 c2],
                 (nat_cpow_neg (S k) s) as [n1 n2].
        unfold c_add, c_sub, c_mul, c_scale, c_zero; cbn [fst snd];
          f_equal; ring.
      - destruct (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q s)) as [x y];
          unfold c_add, c_sub, c_mul, c_zero; simpl; f_equal; ring. }
    cbn [c_sum].
    assert (Hdist : forall a b c d : C,
      c_sub (c_add a b) (c_add c d) = c_add (c_sub a c) (c_sub b d)).
    { intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold c_add, c_sub; simpl; f_equal; ring. }
    rewrite Hdist, IH, Hblk.
    destruct (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q s)) as [p1 p2],
             (c_sum (fun k0 => if not_div_by_list ps (S k0)
                               then c_mul (cyl_decode (qleg_cyl p (S k0))) (nat_cpow_neg (S k0) s)
                               else c_zero) k) as [s1 s2],
             (if not_div_by_list ps (S k)
              then c_mul (cyl_decode (qleg_cyl p (S k))) (nat_cpow_neg (S k) s)
              else c_zero) as [t1 t2].
    unfold c_add, c_mul; simpl; f_equal; ring.
Qed.

Lemma qleg_euler_denom_nonzero : forall p q s,
  (2 <= q)%nat -> 1 <= fst s ->
  qleg_euler_denom p q s <> c_zero.
Proof.
  intros p q [sg t] Hq Hsg Heq. cbn [fst] in Hsg.
  assert (Hq2 : 2 <= INR q) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hq).
  assert (Hln : 0 < ln (INR q)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hz : c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q (sg, t)) = c_one).
  { destruct (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q (sg, t))) as [a b] eqn:Ez.
    unfold qleg_euler_denom in Heq; rewrite Ez in Heq.
    unfold c_sub, c_one, c_zero in *; cbn [fst snd] in *.
    inversion Heq; f_equal; lra. }
  assert (Habs1 : c_abs (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q (sg, t))) = 1).
  { rewrite Hz. unfold c_abs, c_norm2, c_one; cbn [fst snd].
    replace (1 * 1 + 0 * 0) with 1 by ring; apply sqrt_1. }
  assert (Habs_le : c_abs (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q (sg, t))) <= 1 / 2).
  { rewrite <- qleg_cyl_decode_scale, c_abs_mul.
    pose proof (cyl_unit_or_zero_abs_le_1 (qleg_cyl p q)) as Hcu.
    assert (Hunit : cyl_is_unit_or_zero (qleg_cyl p q)).
    { unfold qleg_cyl. destruct (qleg_range p (Z.of_nat q)) as [H | [H | H]]; rewrite H; simpl; trivial. }
    specialize (Hcu Hunit).
    rewrite nat_cpow_neg_abs; cbn [fst].
    assert (Hexp_le : exp (- sg * ln (INR q)) <= 1 / 2).
    { apply Rle_trans with (exp (- ln (INR q))).
      - assert (Hle : - sg * ln (INR q) <= - ln (INR q)) by nra.
        destruct Hle as [Hlt | He]; [left; apply exp_increasing; exact Hlt | rewrite He; right; reflexivity].
      - rewrite exp_Ropp, exp_ln by lra.
        replace (1 / 2) with (/ 2) by field; apply Rinv_le_contravar; lra. }
    pose proof (c_abs_nonneg (cyl_decode (qleg_cyl p q))); pose proof (exp_pos (- sg * ln (INR q))); nra. }
  lra.
Qed.

Lemma qleg_euler_partial_mul_denom : forall p ps s,
  PrimeDescList ps ->
  1 < fst s ->
  c_mul (qleg_euler_partial p ps s) (qleg_euler_denom_prod p ps s) = c_one.
Proof.
  intros p ps s Hps Hsg. induction Hps as [| q rest Hq _ _ IH]; simpl.
  - unfold c_mul, c_one; simpl; f_equal; ring.
  - apply is_prime_natb_iff_Zprime in Hq. pose proof (Z.prime_ge_2 _ Hq) as Hq2.
    assert (Hnz : qleg_euler_denom p q s <> c_zero)
      by (apply qleg_euler_denom_nonzero; lia || lra).
    assert (Hrearr : forall a b c d : C,
      c_mul (c_mul a b) (c_mul c d) = c_mul (c_mul c a) (c_mul b d)).
    { intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold c_mul; simpl; f_equal; ring. }
    rewrite Hrearr, IH. unfold qleg_euler_factor.
    rewrite c_mul_inv_r by exact Hnz.
    unfold c_mul, c_one; simpl; f_equal; ring.
Qed.

Lemma qleg_sieve_limit_eq_denom_mul_L : forall p ps s L S_lim,
  Z.prime p -> (2 < p)%Z ->
  PrimeDescList ps ->
  1 < fst s ->
  c_lim (dirichlet_L_partial (qleg_cyl p) s) L ->
  c_lim (qleg_sieve_partial p ps s) S_lim ->
  S_lim = c_mul (qleg_euler_denom_prod p ps s) L.
Proof.
  intros p ps s L. induction ps as [| q rest IH]; intros S_lim Hp Hp2 Hps Hsg HL HS.
  - assert (Heq : forall N, qleg_sieve_partial p [] s N = dirichlet_L_partial (qleg_cyl p) s N).
    { intros N. unfold qleg_sieve_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1.
      induction N as [| k IHk]; cbn [c_sum]; [reflexivity | rewrite IHk; reflexivity]. }
    destruct HL as [Hlr Hli], HS as [Hsr Hsi], L as [lr li], S_lim as [sr si]; simpl in *.
    assert (Hlr' : Un_cv (fun n => fst (qleg_sieve_partial p [] s n)) lr).
    { intros eps Heps. destruct (Hlr eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite Heq. apply HN; exact Hn. }
    assert (Hli' : Un_cv (fun n => snd (qleg_sieve_partial p [] s n)) li).
    { intros eps Heps. destruct (Hli eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite Heq. apply HN; exact Hn. }
    pose proof (UL_sequence _ _ _ Hsr Hlr') as Er.
    pose proof (UL_sequence _ _ _ Hsi Hli') as Ei.
    cbn [qleg_euler_denom_prod fold_right]. unfold c_mul, c_one; simpl; f_equal; lra.
  - inversion Hps as [| ? ? Hq Hlt Hrest]; subst.
    assert (Hq2 : (2 <= q)%nat).
    { apply is_prime_natb_iff_Zprime in Hq. pose proof (Z.prime_ge_2 _ Hq). lia. }
    destruct (qleg_sieve_partial_converges p rest s Hp Hp2 Hsg) as [S0 HS0].
    pose proof (IH S0 Hp Hp2 Hrest Hsg HL HS0) as HS0_eq.
    destruct HS as [Hsr Hsi], HS0 as [Hs0r Hs0i].
    destruct S_lim as [sr si], S0 as [s0r s0i],
             (c_scale (IZR (qleg p (Z.of_nat q))) (nat_cpow_neg q s)) as [qr qi] eqn:Eq; simpl in *.
    assert (Hsub_r : Un_cv (fun N => fst (qleg_sieve_partial p rest s (q * N)%nat) -
                                     fst (qleg_sieve_partial p (q :: rest) s (q * N)%nat))
                           (s0r - sr)).
    { apply CV_minus; intros eps Heps.
      - destruct (Hs0r eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia.
      - destruct (Hsr eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia. }
    assert (Hsub_i : Un_cv (fun N => snd (qleg_sieve_partial p rest s (q * N)%nat) -
                                     snd (qleg_sieve_partial p (q :: rest) s (q * N)%nat))
                           (s0i - si)).
    { apply CV_minus; intros eps Heps.
      - destruct (Hs0i eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia.
      - destruct (Hsi eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia. }
    assert (Hcv_c : forall c : R, Un_cv (fun _ => c) c).
    { intros c eps Heps. exists 0%nat. intros _ _. unfold R_dist.
      rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. exact Heps. }
    assert (Hmul_r : Un_cv (fun N => fst (c_mul (qr, qi) (qleg_sieve_partial p rest s N)))
                           (qr * s0r - qi * s0i)).
    { unfold c_mul; simpl. apply CV_minus; [apply CV_mult; [apply Hcv_c | exact Hs0r]
                                           | apply CV_mult; [apply Hcv_c | exact Hs0i]]. }
    assert (Hmul_i : Un_cv (fun N => snd (c_mul (qr, qi) (qleg_sieve_partial p rest s N)))
                           (qr * s0i + qi * s0r)).
    { unfold c_mul; simpl. apply CV_plus; [apply CV_mult; [apply Hcv_c | exact Hs0i]
                                          | apply CV_mult; [apply Hcv_c | exact Hs0r]]. }
    assert (Hmul_r' : Un_cv (fun N => fst (qleg_sieve_partial p rest s (q * N)%nat) -
                                      fst (qleg_sieve_partial p (q :: rest) s (q * N)%nat))
                            (qr * s0r - qi * s0i)).
    { intros eps Heps. destruct (Hmul_r eps Heps) as [M HM]. exists M. intros n Hn.
      pose proof (qleg_sieve_partial_step p q rest s n Hp Hp2 Hq Hrest Hlt) as Hst.
      rewrite Eq in Hst.
      change (fst (qleg_sieve_partial p rest s (q * n)%nat) - fst (qleg_sieve_partial p (q :: rest) s (q * n)%nat))
        with (fst (c_sub (qleg_sieve_partial p rest s (q * n)%nat) (qleg_sieve_partial p (q :: rest) s (q * n)%nat))).
      rewrite Hst. apply HM; exact Hn. }
    assert (Hmul_i' : Un_cv (fun N => snd (qleg_sieve_partial p rest s (q * N)%nat) -
                                      snd (qleg_sieve_partial p (q :: rest) s (q * N)%nat))
                            (qr * s0i + qi * s0r)).
    { intros eps Heps. destruct (Hmul_i eps Heps) as [M HM]. exists M. intros n Hn.
      pose proof (qleg_sieve_partial_step p q rest s n Hp Hp2 Hq Hrest Hlt) as Hst.
      rewrite Eq in Hst.
      change (snd (qleg_sieve_partial p rest s (q * n)%nat) - snd (qleg_sieve_partial p (q :: rest) s (q * n)%nat))
        with (snd (c_sub (qleg_sieve_partial p rest s (q * n)%nat) (qleg_sieve_partial p (q :: rest) s (q * n)%nat))).
      rewrite Hst. apply HM; exact Hn. }
    pose proof (UL_sequence _ _ _ Hsub_r Hmul_r') as Er.
    pose proof (UL_sequence _ _ _ Hsub_i Hmul_i') as Ei.
    cbn [qleg_euler_denom_prod fold_right]. unfold qleg_euler_denom. rewrite Eq.
    assert (HS_step : (sr, si) = c_mul (c_sub c_one (qr, qi)) (s0r, s0i)).
    { unfold c_mul, c_sub, c_one; simpl. f_equal; lra. }
    rewrite HS_step, HS0_eq.
    destruct (c_sub c_one (qr, qi)) as [a1 a2], (qleg_euler_denom_prod p rest s) as [b1 b2], L as [l1 l2].
    unfold c_mul; simpl; f_equal; ring.
Qed.

Lemma qleg_sieve_primes_up_to_diff_bound : forall p s La P,
  Z.prime p -> (2 < p)%Z -> 1 < fst s ->
  Un_cv (Rsum_nat (radial_decay (fst s))) La ->
  (1 <= P)%nat ->
  forall S_lim, c_lim (qleg_sieve_partial p (P85e_EulerSieve.primes_up_to P) s) S_lim ->
  c_abs (c_sub S_lim c_one) <= La - Rsum_nat (radial_decay (fst s)) P.
Proof.
  intros p s La P Hp Hp2 Hsg HLa HP S_lim HS.
  assert (Hfin : forall N, (P <= N)%nat ->
    c_abs (c_sub (qleg_sieve_partial p (P85e_EulerSieve.primes_up_to P) s N) c_one) <=
      La - Rsum_nat (radial_decay (fst s)) P).
  { intros N HPN.
    apply Rle_trans with (Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) P);
      [| apply Rsum_nat_tail_le_limit; [apply radial_decay_nonneg | exact HLa | exact HPN]].
    induction N as [| k IH]; [lia |].
    destruct (le_lt_dec P k) as [Hle | Hgt].
    - specialize (IH Hle). unfold qleg_sieve_partial, c_sum_from1 in *.
      cbn [c_sum Rsum_nat].
      set (Sk := c_sum (fun j => if not_div_by_list (P85e_EulerSieve.primes_up_to P) (S j)
                                 then c_mul (cyl_decode (qleg_cyl p (S j))) (nat_cpow_neg (S j) s)
                                 else c_zero) k).
      set (tk := if not_div_by_list (P85e_EulerSieve.primes_up_to P) (S k)
                 then c_mul (cyl_decode (qleg_cyl p (S k))) (nat_cpow_neg (S k) s)
                 else c_zero).
      replace (c_sub (c_add Sk tk) c_one) with (c_add (c_sub Sk c_one) tk)
        by (destruct Sk as [a b], tk as [c d]; unfold c_add, c_sub, c_one; simpl; f_equal; ring).
      apply Rle_trans with (c_abs (c_sub Sk c_one) + c_abs tk); [apply c_abs_triang |].
      assert (Htk : c_abs tk <= radial_decay (fst s) k).
      { unfold tk. destruct (not_div_by_list (P85e_EulerSieve.primes_up_to P) (S k)).
        - rewrite c_abs_mul, nat_cpow_neg_abs.
          pose proof (cyl_unit_or_zero_abs_le_1 (qleg_cyl p (S k))
                        (dchi_unit (Z.to_nat p) (qleg_cyl p) (qleg_cyl_is_dirichlet p Hp Hp2) (S k))).
          pose proof (exp_pos (- fst s * ln (INR (S k)))).
          unfold radial_decay. nra.
        - unfold c_abs, c_norm2, c_zero; simpl.
          replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0.
          apply radial_decay_nonneg. }
      fold Sk in IH. lra.
    - assert (Hk : S k = P) by lia. subst P.
      assert (Heq1 : qleg_sieve_partial p (P85e_EulerSieve.primes_up_to (S k)) s (S k) = c_one).
      { unfold qleg_sieve_partial, c_sum_from1.
        transitivity (c_sum (fun j => if not_div_by_list (P85e_EulerSieve.primes_up_to (S k)) (S j)
                                      then c_mul (cyl_decode (qleg_cyl p (S j))) (nat_cpow_neg (S j) s)
                                      else c_zero) (1 + k)%nat);
          [reflexivity | rewrite c_sum_split].
        assert (Htail0 : c_sum (fun j => if not_div_by_list (P85e_EulerSieve.primes_up_to (S k)) (S (1 + j))
                                         then c_mul (cyl_decode (qleg_cyl p (S (1 + j)))) (nat_cpow_neg (S (1 + j)) s)
                                         else c_zero) k = c_zero).
        { apply c_sum_zero. intros j Hj.
          rewrite not_div_by_list_primes_up_to_false by lia. reflexivity. }
        rewrite Htail0. cbn [c_sum].
        rewrite (not_div_by_list_1 _ (primes_up_to_PrimeDescList (S k))), nat_cpow_neg_one.
        assert (H1 : cyl_decode (qleg_cyl p 1%nat) = c_one).
        { unfold qleg_cyl; change (Z.of_nat 1) with 1%Z; rewrite qleg_1 by exact Hp2.
          rewrite quad_val_to_cyl_decode by lia; reflexivity. }
        rewrite H1.
        unfold c_add, c_mul, c_one, c_zero; simpl; f_equal; ring. }
      rewrite Heq1. unfold c_abs, c_norm2, c_sub, c_one; simpl.
      replace ((1 - 1) * (1 - 1) + (0 - 0) * (0 - 0)) with 0 by ring.
      rewrite sqrt_0. lra. }
  exact (c_lim_abs_le_from _ (c_sub S_lim c_one) P _
           (c_lim_sub _ _ _ _ HS (c_lim_const c_one)) Hfin).
Qed.

Theorem qleg_L_nonzero_re_gt_1 : forall p s L,
  Z.prime p -> (2 < p)%Z -> 1 < fst s ->
  c_lim (dirichlet_L_partial (qleg_cyl p) s) L ->
  ~ c_is_zero L.
Proof.
  intros p s L Hp Hp2 Hsg HL H0.
  destruct (pseries_converges_gt_1 (fst s) Hsg) as [La HLa].
  pose proof (Rsum_nat_tail_cv_0 _ La (radial_decay_nonneg (fst s)) HLa) as Htail.
  destruct (Htail (1 / 2) ltac:(lra)) as [N HN].
  set (P := Nat.max 1 N).
  destruct (qleg_sieve_partial_converges p (P85e_EulerSieve.primes_up_to P) s Hp Hp2 Hsg) as [S_lim HS].
  pose proof (qleg_sieve_limit_eq_denom_mul_L p (P85e_EulerSieve.primes_up_to P) s L S_lim
                Hp Hp2 (primes_up_to_PrimeDescList P) Hsg HL HS) as HS_eq.
  unfold c_is_zero in H0; subst L.
  assert (HS0 : S_lim = c_zero).
  { rewrite HS_eq. destruct (qleg_euler_denom_prod p (P85e_EulerSieve.primes_up_to P) s) as [a b];
      unfold c_mul, c_zero; simpl; f_equal; ring. }
  pose proof (qleg_sieve_primes_up_to_diff_bound p s La P Hp Hp2 Hsg HLa ltac:(unfold P; lia) S_lim HS) as Hbd.
  rewrite HS0 in Hbd.
  assert (Hone : c_abs (c_sub c_zero c_one) = 1).
  { unfold c_abs, c_norm2, c_sub, c_zero, c_one; simpl.
    replace ((0 - 1) * (0 - 1) + (0 - 0) * (0 - 0)) with 1 by ring; apply sqrt_1. }
  pose proof (HN P ltac:(unfold P; lia)) as HNP.
  unfold R_dist in HNP; rewrite Rminus_0_r in HNP; apply Rabs_def2 in HNP; lra.
Qed.

Theorem qleg_euler_product_converges : forall p s L,
  Z.prime p -> (2 < p)%Z -> 1 < fst s ->
  c_lim (dirichlet_L_partial (qleg_cyl p) s) L ->
  c_lim (fun P => qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L.
Proof.
  intros p s L Hp Hp2 Hsg HL.
  destruct (pseries_converges_gt_1 (fst s) Hsg) as [La HLa].
  pose proof (Rsum_nat_tail_cv_0 _ La (radial_decay_nonneg (fst s)) HLa) as Htail.
  assert (Hstep : forall P, (1 <= P)%nat ->
    let D := c_mul (qleg_euler_denom_prod p (P85e_EulerSieve.primes_up_to P) s) L in
    c_abs (c_sub D c_one) <= La - Rsum_nat (radial_decay (fst s)) P /\
    c_mul (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) D = L).
  { intros P HP D.
    destruct (qleg_sieve_partial_converges p (P85e_EulerSieve.primes_up_to P) s Hp Hp2 Hsg) as [S_lim HS].
    pose proof (qleg_sieve_limit_eq_denom_mul_L p (P85e_EulerSieve.primes_up_to P) s L S_lim
                  Hp Hp2 (primes_up_to_PrimeDescList P) Hsg HL HS) as HS_eq.
    split.
    - unfold D; rewrite <- HS_eq.
      exact (qleg_sieve_primes_up_to_diff_bound p s La P Hp Hp2 Hsg HLa HP S_lim HS).
    - unfold D.
      replace (c_mul (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s)
                     (c_mul (qleg_euler_denom_prod p (P85e_EulerSieve.primes_up_to P) s) L))
        with (c_mul (c_mul (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s)
                           (qleg_euler_denom_prod p (P85e_EulerSieve.primes_up_to P) s)) L)
        by (destruct (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) as [a1 a2],
                     (qleg_euler_denom_prod p (P85e_EulerSieve.primes_up_to P) s) as [b1 b2], L as [l1 l2];
            unfold c_mul; simpl; f_equal; ring).
      rewrite (qleg_euler_partial_mul_denom p _ s (primes_up_to_PrimeDescList P) Hsg).
      destruct L as [l1 l2]; unfold c_mul, c_one; simpl; f_equal; ring. }
  assert (Hmain : forall eps, 0 < eps ->
    exists N : nat, forall P, (N <= P)%nat ->
      c_abs (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L) < eps).
  { intros eps Heps.
    set (delta := Rmin (1 / 2) (eps / (2 * (c_abs L + 1)))).
    assert (Hdelta : 0 < delta).
    { unfold delta. apply Rmin_pos; [lra |].
      apply Rdiv_lt_0_compat; [exact Heps | pose proof (c_abs_nonneg L); lra]. }
    destruct (Htail delta Hdelta) as [N HN].
    exists (Nat.max 1 N). intros P HP.
    destruct (Hstep P ltac:(lia)) as [Hbd Hmul].
    set (D := c_mul (qleg_euler_denom_prod p (P85e_EulerSieve.primes_up_to P) s) L) in *.
    pose proof (HN P ltac:(lia)) as HNP.
    unfold R_dist in HNP; rewrite Rminus_0_r in HNP; apply Rabs_def2 in HNP.
    assert (HD_err : c_abs (c_sub D c_one) < delta) by lra.
    assert (HD_lo : 1 / 2 < c_abs D).
    { assert (H1 : 1 <= c_abs D + c_abs (c_sub D c_one)).
      { replace 1 with (c_abs c_one)
          by (unfold c_abs, c_norm2, c_one; simpl; replace (1 * 1 + 0 * 0) with 1 by ring; apply sqrt_1).
        replace c_one with (c_add D (c_sub c_one D)) at 1
          by (destruct D as [d1 d2]; unfold c_add, c_sub, c_one; simpl; f_equal; ring).
        replace (c_abs (c_sub D c_one)) with (c_abs (c_sub c_one D))
          by (destruct D as [d1 d2]; unfold c_abs, c_norm2, c_sub, c_one; simpl; f_equal; ring).
        apply c_abs_triang. }
      assert (Hdl : delta <= 1 / 2) by (unfold delta; apply Rmin_l).
      lra. }
    assert (Hrel : c_mul (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L) D =
                   c_mul L (c_sub c_one D)).
    { replace (c_mul (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L) D)
        with (c_sub (c_mul (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) D) (c_mul L D))
        by (destruct (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) as [e1 e2],
                     L as [l1 l2], D as [d1 d2];
            unfold c_mul, c_sub; simpl; f_equal; ring).
      rewrite Hmul.
      destruct L as [l1 l2], D as [d1 d2]; unfold c_mul, c_sub, c_one; simpl; f_equal; ring. }
    assert (Habs_eq : c_abs (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L) * c_abs D =
                      c_abs L * c_abs (c_sub D c_one)).
    { rewrite <- c_abs_mul, Hrel, c_abs_mul.
      replace (c_abs (c_sub c_one D)) with (c_abs (c_sub D c_one))
        by (destruct D as [d1 d2]; unfold c_abs, c_norm2, c_sub, c_one; simpl; f_equal; ring).
      reflexivity. }
    assert (Hd2 : delta <= eps / (2 * (c_abs L + 1))) by (unfold delta; apply Rmin_r).
    pose proof (c_abs_nonneg L) as HL0.
    pose proof (c_abs_nonneg (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L)) as HE0.
    assert (Hrhs : c_abs L * c_abs (c_sub D c_one) < eps / 2).
    { apply Rle_lt_trans with (c_abs L * delta); [destruct HL0; nra |].
      apply Rle_lt_trans with (c_abs L * (eps / (2 * (c_abs L + 1)))); [nra |].
      unfold Rdiv.
      assert (Hinv : 0 < / (2 * (c_abs L + 1))) by (apply Rinv_0_lt_compat; lra).
      apply Rmult_lt_reg_r with (2 * (c_abs L + 1)); [lra |].
      replace (c_abs L * (eps * / (2 * (c_abs L + 1))) * (2 * (c_abs L + 1)))
        with (c_abs L * eps * (/ (2 * (c_abs L + 1)) * (2 * (c_abs L + 1)))) by ring.
      rewrite Rinv_l by lra.
      replace (eps * / 2 * (2 * (c_abs L + 1))) with (eps * (c_abs L + 1)) by (field; lra).
      nra. }
    nra. }
  split; intros eps Heps; destruct (Hmain eps Heps) as [N HN]; exists N; intros P HP;
    specialize (HN P HP); unfold R_dist.
  - apply Rle_lt_trans with (c_abs (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L));
      [exact (proj1 (c_abs_components (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L))) | exact HN].
  - apply Rle_lt_trans with (c_abs (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L));
      [exact (proj1 (proj2 (c_abs_components (c_sub (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) s) L)))) | exact HN].
Qed.

Lemma qleg_euler_factor_341_ge_1 : forall p q sg theta,
  Z.prime p -> (2 < p)%Z ->
  Z.prime (Z.of_nat q) -> 1 < sg ->
  1 <= pow (c_abs (euler_factor q (sg, 0))) 3 *
       pow (c_abs (qleg_euler_factor p q (sg, theta))) 4 *
       c_abs (euler_factor q (sg, 2 * theta)).
Proof.
  intros p q sg theta Hp Hp2 Hq Hsg.
  pose proof (Z.prime_ge_2 _ Hq) as Hq2Z.
  assert (Hq2 : (2 <= q)%nat) by lia.
  set (r := exp (- sg * ln (INR q))).
  set (phi := - theta * ln (INR q)).
  assert (HqR : 2 <= INR q) by (replace 2 with (INR 2) by (simpl; ring); apply le_INR; exact Hq2).
  assert (Hln : 0 < ln (INR q)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; nra).
  assert (Hinv_abs_e : forall a,
    c_abs (euler_factor q (sg, a)) = / sqrt (1 - 2 * r * cos (- a * ln (INR q)) + r * r)).
  { intros a.
    assert (Hnorm : c_norm2 (c_sub c_one (nat_cpow_neg q (sg, a))) =
                    1 - 2 * r * cos (- a * ln (INR q)) + r * r).
    { unfold c_norm2, c_sub, c_one, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
      destruct (ccx_0_1_eval (- sg * ln (INR q)) (- a * ln (INR q))) as [Hre Him].
      rewrite Hre, Him. fold r.
      pose proof (sin2_cos2 (- a * ln (INR q))) as Hsc; unfold Rsqr in Hsc.
      replace ((1 - r * cos (- a * ln (INR q))) * (1 - r * cos (- a * ln (INR q))) +
               (0 - r * sin (- a * ln (INR q))) * (0 - r * sin (- a * ln (INR q))))
        with (1 - 2 * r * cos (- a * ln (INR q)) +
              r * r * (sin (- a * ln (INR q)) * sin (- a * ln (INR q)) +
                       cos (- a * ln (INR q)) * cos (- a * ln (INR q)))) by ring.
      rewrite Hsc; ring. }
    assert (Hnz : c_sub c_one (nat_cpow_neg q (sg, a)) <> c_zero).
    { intros H0. assert (Hc0 : c_norm2 (c_sub c_one (nat_cpow_neg q (sg, a))) = 0)
        by (rewrite H0; unfold c_norm2, c_zero; simpl; ring).
      pose proof (quad_denom_pos r (- a * ln (INR q)) ltac:(lra)); lra. }
    unfold euler_factor; rewrite c_abs_inv_eq by exact Hnz.
    unfold c_abs; rewrite Hnorm; reflexivity. }
  destruct (Z.eq_dec (Z.of_nat q) p) as [Heq | Hne].
  - assert (Hleg0 : qleg p (Z.of_nat q) = 0%Z).
    { rewrite Heq. unfold qleg. rewrite Z.mod_same by lia; reflexivity. }
    assert (Hqf1 : qleg_euler_factor p q (sg, theta) = c_one).
    { unfold qleg_euler_factor, qleg_euler_denom; rewrite Hleg0.
      replace (IZR 0) with 0 by reflexivity. destruct (nat_cpow_neg q (sg, theta)) as [x y].
      unfold c_scale, c_sub, c_inv, c_one, c_norm2; cbn [fst snd].
      f_equal; field. }
    rewrite Hqf1, !Hinv_abs_e.
    replace (- 0 * ln (INR q)) with 0 by ring; rewrite cos_0.
    replace (1 - 2 * r * 1 + r * r) with ((1 - r) * (1 - r)) by ring.
    replace (- (2 * theta) * ln (INR q)) with (2 * phi) by (unfold phi; ring).
    assert (Hc1 : c_abs c_one = 1)
      by (unfold c_abs, c_norm2, c_one; cbn [fst snd]; replace (1 * 1 + 0 * 0) with 1 by ring; apply sqrt_1).
    rewrite Hc1.
    set (s0 := sqrt ((1 - r) * (1 - r))).
    set (s2 := sqrt (1 - 2 * r * cos (2 * phi) + r * r)).
    assert (Hs0 : 0 < s0) by (unfold s0; apply sqrt_lt_R0; nra).
    assert (Hs2 : 0 < s2) by (unfold s2; apply sqrt_lt_R0; apply quad_denom_pos; lra).
    assert (Hs2_le : s2 <= 1 + r).
    { unfold s2. rewrite <- (sqrt_square (1 + r)) by lra.
      apply sqrt_le_1_alt. pose proof (COS_bound (2 * phi)). nra. }
    assert (Hs0_eq : s0 = 1 - r) by (unfold s0; apply sqrt_square; lra).
    assert (Hprod_le1 : pow s0 3 * s2 <= 1).
    { rewrite Hs0_eq.
      apply Rle_trans with (pow (1 - r) 3 * (1 + r)); [apply Rmult_le_compat_l; [apply pow_le; lra | exact Hs2_le] |].
      replace (pow (1 - r) 3 * (1 + r)) with ((1 - r) * (1 - r) * (1 - r * r)) by (simpl; ring).
      assert (H1mr2 : 0 < 1 - r * r) by nra.
      assert (H1mr2_le : 1 - r * r <= 1) by nra.
      assert (Hsq_le : (1 - r) * (1 - r) <= 1) by nra.
      nra. }
    assert (Hp_pos : 0 < pow s0 3 * s2) by (apply Rmult_lt_0_compat; [apply pow_lt; exact Hs0 | exact Hs2]).
    replace (pow (/ s0) 3 * pow 1 4 * / s2) with (/ (pow s0 3 * s2)) by (simpl; field; lra).
    apply (Rmult_le_reg_r (pow s0 3 * s2)); [exact Hp_pos |].
    rewrite Rinv_l by lra; lra.
  - assert (Hmod_nz : (Z.of_nat q mod p <> 0)%Z).
    { intros H0. apply Z.mod_divide in H0; [| lia].
      destruct Hq as [_ Hqrel].
      assert (Hle : (p <= Z.of_nat q)%Z) by (apply Z.divide_pos_le; [lia | exact H0]).
      destruct (Z.eq_dec p (Z.of_nat q)); [lia |].
      exact (Hqrel p ltac:(lia) H0). }
    destruct (euler_dichotomy p (Z.of_nat q) Hp Hp2 Hmod_nz) as [Hd | Hd].
    + assert (Hleg1 : qleg p (Z.of_nat q) = 1%Z).
      { unfold qleg. rewrite (proj2 (Z.eqb_neq _ _) Hmod_nz), Hd, Z.eqb_refl; reflexivity. }
      assert (Hqf : qleg_euler_factor p q (sg, theta) = euler_factor q (sg, theta)).
      { unfold qleg_euler_factor, qleg_euler_denom, euler_factor.
        rewrite Hleg1; replace (IZR 1) with 1 by reflexivity.
        destruct (nat_cpow_neg q (sg, theta)) as [x y]; unfold c_scale; cbn [fst snd];
          do 3 f_equal; ring. }
      rewrite Hqf. apply euler_factor_341_ge_1; assumption.
    + assert (Hlegm1 : qleg p (Z.of_nat q) = (- 1)%Z).
      { unfold qleg. rewrite (proj2 (Z.eqb_neq _ _) Hmod_nz).
        destruct (Z.eqb_spec (Zpow_mod (Z.of_nat q) (Z.to_nat ((p - 1) / 2)) p) 1); [lia |].
        rewrite Hd, Z.eqb_refl; reflexivity. }
      assert (Hnorm_m1 : c_norm2 (qleg_euler_denom p q (sg, theta)) = 1 - 2 * r * cos (phi + PI) + r * r).
      { unfold qleg_euler_denom. rewrite Hlegm1.
        replace (IZR (- 1)) with (- 1) by reflexivity.
        unfold c_norm2, c_sub, c_one, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
        destruct (ccx_0_1_eval (- sg * ln (INR q)) (- theta * ln (INR q))) as [Hre Him].
        rewrite Hre, Him. fold r phi.
        rewrite cos_plus, cos_PI, sin_PI.
        pose proof (sin2_cos2 phi) as Hsc; unfold Rsqr in Hsc.
        replace ((1 - - 1 * (r * cos phi)) * (1 - - 1 * (r * cos phi)) +
                 (0 - - 1 * (r * sin phi)) * (0 - - 1 * (r * sin phi)))
          with (1 + 2 * r * cos phi + r * r * (sin phi * sin phi + cos phi * cos phi)) by ring.
        rewrite Hsc; ring. }
      assert (Hinv_abs_q : c_abs (qleg_euler_factor p q (sg, theta)) = / sqrt (1 - 2 * r * cos (phi + PI) + r * r)).
      { assert (Hnz : qleg_euler_denom p q (sg, theta) <> c_zero).
        { intros H0. assert (Hc0 : c_norm2 (qleg_euler_denom p q (sg, theta)) = 0)
            by (rewrite H0; unfold c_norm2, c_zero; simpl; ring).
          pose proof (quad_denom_pos r (phi + PI) ltac:(lra)); lra. }
        unfold qleg_euler_factor; rewrite c_abs_inv_eq by exact Hnz.
        unfold c_abs; rewrite Hnorm_m1; reflexivity. }
      rewrite !Hinv_abs_e, Hinv_abs_q.
      replace (- 0 * ln (INR q)) with 0 by ring; rewrite cos_0.
      replace (1 - 2 * r * 1 + r * r) with ((1 - r) * (1 - r)) by ring.
      replace (- (2 * theta) * ln (INR q)) with (2 * phi) by (unfold phi; ring).
      assert (Hcos2 : cos (2 * (phi + PI)) = cos (2 * phi)).
      { replace (2 * (phi + PI)) with ((2 * phi + PI) + PI) by ring.
        rewrite !cos_plus, !sin_plus, cos_PI, sin_PI; ring. }
      pose proof (poly_341_le_1 r (phi + PI) ltac:(lra)) as Hpoly.
      rewrite Hcos2 in Hpoly.
      set (s0 := sqrt ((1 - r) * (1 - r))).
      set (s1 := sqrt (1 - 2 * r * cos (phi + PI) + r * r)).
      set (s2 := sqrt (1 - 2 * r * cos (2 * phi) + r * r)).
      assert (Hs0 : 0 < s0) by (unfold s0; apply sqrt_lt_R0; nra).
      assert (Hs1 : 0 < s1) by (unfold s1; apply sqrt_lt_R0; apply quad_denom_pos; lra).
      assert (Hs2 : 0 < s2) by (unfold s2; apply sqrt_lt_R0; apply quad_denom_pos; lra).
      assert (Hsq : (pow s0 3 * pow s1 4 * s2) * (pow s0 3 * pow s1 4 * s2) <= 1).
      { replace ((pow s0 3 * pow s1 4 * s2) * (pow s0 3 * pow s1 4 * s2))
          with (pow (s0 * s0) 3 * pow (s1 * s1) 4 * (s2 * s2)) by (simpl; ring).
        unfold s0, s1, s2; rewrite !sqrt_sqrt;
          [exact Hpoly | left; apply quad_denom_pos; lra | left; apply quad_denom_pos; lra | nra]. }
      assert (Hp_pos : 0 < pow s0 3 * pow s1 4 * s2)
        by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; apply pow_lt; assumption | exact Hs2]).
      assert (Hprod_le1 : pow s0 3 * pow s1 4 * s2 <= 1) by nra.
      replace (pow (/ s0) 3 * pow (/ s1) 4 * / s2) with (/ (pow s0 3 * pow s1 4 * s2))
        by (simpl; field; repeat split; lra).
      apply (Rmult_le_reg_r (pow s0 3 * pow s1 4 * s2)); [exact Hp_pos |].
      rewrite Rinv_l by lra; lra.
Qed.

Lemma qleg_euler_partial_341_ge_1 : forall p ps sg theta,
  Z.prime p -> (2 < p)%Z ->
  PrimeDescList ps -> 1 < sg ->
  1 <= pow (c_abs (euler_partial ps (sg, 0))) 3 *
       pow (c_abs (qleg_euler_partial p ps (sg, theta))) 4 *
       c_abs (euler_partial ps (sg, 2 * theta)).
Proof.
  intros p ps sg theta Hp Hp2 Hps Hsg.
  induction Hps as [| q rest Hq _ _ IH]; cbn [euler_partial qleg_euler_partial fold_right].
  - unfold c_abs, c_norm2, c_one; simpl.
    replace (1 * 1 + 0 * 0) with 1 by ring; rewrite sqrt_1; lra.
  - rewrite !c_abs_mul.
    apply is_prime_natb_iff_Zprime in Hq.
    pose proof (qleg_euler_factor_341_ge_1 p q sg theta Hp Hp2 Hq Hsg) as Hf.
    replace (pow (c_abs (euler_factor q (sg, 0)) * c_abs (euler_partial rest (sg, 0))) 3 *
             pow (c_abs (qleg_euler_factor p q (sg, theta)) * c_abs (qleg_euler_partial p rest (sg, theta))) 4 *
             (c_abs (euler_factor q (sg, 2 * theta)) * c_abs (euler_partial rest (sg, 2 * theta))))
      with ((pow (c_abs (euler_factor q (sg, 0))) 3 *
             pow (c_abs (qleg_euler_factor p q (sg, theta))) 4 *
             c_abs (euler_factor q (sg, 2 * theta))) *
            (pow (c_abs (euler_partial rest (sg, 0))) 3 *
             pow (c_abs (qleg_euler_partial p rest (sg, theta))) 4 *
             c_abs (euler_partial rest (sg, 2 * theta)))) by (simpl; ring).
    fold (euler_partial rest (sg, 0)) (qleg_euler_partial p rest (sg, theta))
         (euler_partial rest (sg, 2 * theta)) in *.
    nra.
Qed.

Theorem qleg_twisted_341_ge_half :
  forall p sg t Z0 L1 Z2,
    Z.prime p -> (2 < p)%Z -> 1 < sg ->
    c_lim (zeta_partial (sg, 0)) Z0 ->
    c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L1 ->
    c_lim (zeta_partial (sg, 2 * t)) Z2 ->
    1 <= 2 * pow (c_abs Z0) 3 * pow (c_abs L1) 4 * c_abs Z2.
Proof.
  intros p sg t Z0 L1 Z2 Hp Hp2 Hsg HZ0 HL1 HZ2.
  pose proof (c_lim_abs _ _ (euler_product_converges_to_zeta (sg, 0) Z0 Hsg HZ0)) as Ha0.
  pose proof (c_lim_abs _ _ (qleg_euler_product_converges p (sg, t) L1 Hp Hp2 Hsg HL1)) as Ha1.
  pose proof (c_lim_abs _ _ (euler_product_converges_to_zeta (sg, 2 * t) Z2 Hsg HZ2)) as Ha2.
  assert (Hcv1 : forall x : R, Un_cv (fun _ : nat => x) x).
  { intros x eps Heps. exists 0%nat. intros _ _. unfold R_dist; rewrite Rminus_diag, Rabs_R0; exact Heps. }
  assert (Hp3 : Un_cv (fun P => pow (c_abs (euler_partial (P85e_EulerSieve.primes_up_to P) (sg, 0))) 3)
                      (pow (c_abs Z0) 3)).
  { simpl. apply CV_mult; [exact Ha0 | apply CV_mult; [exact Ha0 | apply CV_mult; [exact Ha0 | apply Hcv1]]]. }
  assert (Hp4 : Un_cv (fun P => pow (c_abs (qleg_euler_partial p (P85e_EulerSieve.primes_up_to P) (sg, t))) 4)
                      (pow (c_abs L1) 4)).
  { simpl. apply CV_mult; [exact Ha1 | apply CV_mult; [exact Ha1 | apply CV_mult; [exact Ha1 | apply CV_mult; [exact Ha1 | apply Hcv1]]]]. }
  pose proof (CV_mult _ _ _ _ (CV_mult _ _ _ _ Hp3 Hp4) Ha2) as Hcv.
  assert (Hge1 : 1 <= pow (c_abs Z0) 3 * pow (c_abs L1) 4 * c_abs Z2).
  { destruct (Rle_lt_dec 1 (pow (c_abs Z0) 3 * pow (c_abs L1) 4 * c_abs Z2)) as [Hle | Hlt];
      [exact Hle | exfalso].
    destruct (Hcv ((1 - pow (c_abs Z0) 3 * pow (c_abs L1) 4 * c_abs Z2) / 2) ltac:(lra)) as [N HN].
    specialize (HN N ltac:(lia)).
    pose proof (qleg_euler_partial_341_ge_1 p (P85e_EulerSieve.primes_up_to N) sg t
                  Hp Hp2 (primes_up_to_PrimeDescList N) Hsg) as Hge.
    unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra. }
  lra.
Qed.
