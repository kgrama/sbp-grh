(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108t1_CoprimeEulerSieveL.v — Finite Euler-Sieve Product Factorization
 *   for Arbitrary Coprime-Supported Dirichlet L-Functions on [0 < Re(s)].
 *
 *  Decomposed from [P108t_PrimitiveConductorGrhDescent], reusing
 *  [N13f_KuttakaCoprimeLiftLine], [P87d_EtaZeroMirror.c_mul_zero_iff], and
 *  [P87ao2a_TwistedThetaCore] ([c_lim_ext], [c_lim_mul_l]).
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N09a_PrimeSieveLine
                        N13a_KuttakaSolverLine N13f_KuttakaCoprimeLiftLine
                        P00R_CylinderEquivalence P85e_EulerSieve
                        P85f1_ComplexSeriesCore P85f2_ComplexEulerSieve
                        P87d_EtaZeroMirror P87ao2a_TwistedThetaCore
                        P87ap3a1_DirichletLogDerivCore P87k_DirichletCylinderL P108s1_FiniteConductorCore.
Import ListNotations.

Open Scope R_scope.

Definition sieve_cyl (ps : list nat) (phi : nat -> cyl_val) (n : nat) : cyl_val :=
  if not_div_by_list ps n then phi n else cyl_zero.

Lemma not_div_by_list_mul_prime_all : forall (ps : list nat) (m n : nat),
  PrimeDescList ps ->
  not_div_by_list ps (m * n)%nat = not_div_by_list ps m && not_div_by_list ps n.
Proof.
  intros ps m n Hps. induction Hps as [| p rest Hp _ _ IH]; [reflexivity |].
  simpl. rewrite IH.
  assert (HpZ : Z.prime (Z.of_nat p)) by (exact (proj1 (is_prime_natb_iff_Zprime p) Hp)).
  pose proof (Z.prime_ge_2 _ HpZ) as Hp2.
  assert (Hstep : negb (((m * n)%nat mod p) =? 0)%nat =
                  negb ((m mod p) =? 0)%nat && negb ((n mod p) =? 0)%nat).
  { destruct (Nat.eqb_spec (m mod p) 0%nat) as [Hm | Hm];
      destruct (Nat.eqb_spec (n mod p) 0%nat) as [Hn | Hn]; cbn [negb andb].
    - apply (nat_mod_0_iff_Zdivide m p ltac:(lia)) in Hm.
      assert (Hmn : (Z.of_nat p | Z.of_nat (m * n)%nat)%Z) by (rewrite Nat2Z.inj_mul; apply Z.divide_mul_l; exact Hm).
      apply (proj2 (nat_mod_0_iff_Zdivide (m * n)%nat p ltac:(lia))) in Hmn.
      rewrite (proj2 (Nat.eqb_eq _ _) Hmn). reflexivity.
    - apply (nat_mod_0_iff_Zdivide m p ltac:(lia)) in Hm.
      assert (Hmn : (Z.of_nat p | Z.of_nat (m * n)%nat)%Z) by (rewrite Nat2Z.inj_mul; apply Z.divide_mul_l; exact Hm).
      apply (proj2 (nat_mod_0_iff_Zdivide (m * n)%nat p ltac:(lia))) in Hmn.
      rewrite (proj2 (Nat.eqb_eq _ _) Hmn). reflexivity.
    - apply (nat_mod_0_iff_Zdivide n p ltac:(lia)) in Hn.
      assert (Hmn : (Z.of_nat p | Z.of_nat (m * n)%nat)%Z) by (rewrite Nat2Z.inj_mul; apply Z.divide_mul_r; exact Hn).
      apply (proj2 (nat_mod_0_iff_Zdivide (m * n)%nat p ltac:(lia))) in Hmn.
      rewrite (proj2 (Nat.eqb_eq _ _) Hmn). reflexivity.
    - destruct (Nat.eqb_spec ((m * n)%nat mod p) 0%nat) as [Hmn | _]; [| reflexivity].
      exfalso.
      apply (nat_mod_0_iff_Zdivide (m * n)%nat p ltac:(lia)) in Hmn.
      rewrite Nat2Z.inj_mul in Hmn.
      assert (Hgcd : Z.gcd (Z.of_nat p) (Z.of_nat m) = 1%Z).
      { set (g := Z.gcd (Z.of_nat p) (Z.of_nat m)).
        assert (Hgp : (g | Z.of_nat p)%Z) by (unfold g; apply Z.gcd_divide_l).
        assert (Hgm : (g | Z.of_nat m)%Z) by (unfold g; apply Z.gcd_divide_r).
        assert (Hg_pos : (1 <= g)%Z)
          by (pose proof (Z.gcd_nonneg (Z.of_nat p) (Z.of_nat m));
              assert (Hg0 : g <> 0%Z) by (intro H0; apply Z.gcd_eq_0_l in H0; lia); lia).
        assert (Hg_le : (g <= Z.of_nat p)%Z) by (apply Z.divide_pos_le; [lia | exact Hgp]).
        destruct (Z.eq_dec g 1%Z) as [Heq | Hne]; [exact Heq |].
        destruct (Z.eq_dec g (Z.of_nat p)) as [Heqp | Hnep].
        - exfalso. apply Hm, (proj2 (nat_mod_0_iff_Zdivide m p ltac:(lia))). rewrite <- Heqp; exact Hgm.
        - exfalso. destruct HpZ as [_ Hndiv]. exact (Hndiv g ltac:(lia) Hgp). }
      pose proof (Z.gauss (Z.of_nat p) (Z.of_nat m) (Z.of_nat n) Hmn Hgcd) as Hpn.
      apply (proj2 (nat_mod_0_iff_Zdivide n p ltac:(lia))) in Hpn. contradiction. }
  rewrite Hstep.
  destruct (negb ((m mod p) =? 0)%nat), (negb ((n mod p) =? 0)%nat),
           (not_div_by_list rest m), (not_div_by_list rest n); reflexivity.
Qed.

Lemma sieve_cyl_unit_or_zero : forall ps phi n,
  (forall k, cyl_is_unit_or_zero (phi k)) ->
  cyl_is_unit_or_zero (sieve_cyl ps phi n).
Proof.
  intros ps phi n Hphi. unfold sieve_cyl, cyl_is_unit_or_zero.
  destruct (not_div_by_list ps n); [apply Hphi | exact I].
Qed.

Lemma sieve_cyl_mul : forall ps f phi m n,
  PrimeDescList ps ->
  (1 <= f)%nat ->
  is_dirichlet_cyl f phi ->
  cyl_decode (sieve_cyl ps phi (m * n)%nat) =
  c_mul (cyl_decode (sieve_cyl ps phi m)) (cyl_decode (sieve_cyl ps phi n)).
Proof.
  intros ps f phi m n Hps Hf Hphi.
  unfold sieve_cyl.
  rewrite (not_div_by_list_mul_prime_all ps m n Hps).
  destruct (not_div_by_list ps m), (not_div_by_list ps n); cbn [andb].
  - rewrite <- cyl_mul_decode.
    exact (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_mul _ _ Hphi m n)).
  - destruct (cyl_decode (phi m)); unfold cyl_decode, c_mul; cbn [fst snd]; f_equal; ring.
  - destruct (cyl_decode (phi n)); unfold cyl_decode, c_mul; cbn [fst snd]; f_equal; ring.
  - unfold cyl_decode, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_euler_step_alg : forall S1 S2 ap aq bp bq z : C,
  c_add (c_sub S1 (c_mul (c_mul ap bp) S2)) (c_mul c_zero z) =
  c_sub (c_add S1 (c_mul (c_mul ap aq) (c_mul bp bq)))
        (c_mul (c_mul ap bp) (c_add S2 (c_mul aq bq))).
Proof.
  intros [s1r s1i] [s2r s2i] [apr api] [aqr aqi] [bpr bpi] [bqr bqi] [zr zi].
  unfold c_add, c_sub, c_mul, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Theorem sieve_cyl_step_exact : forall p ps f phi s N,
  PrimeDescList (p :: ps) ->
  (1 <= f)%nat ->
  is_dirichlet_cyl f phi ->
  dirichlet_L_partial (sieve_cyl (p :: ps) phi) s N =
  c_sub (dirichlet_L_partial (sieve_cyl ps phi) s N)
        (c_mul (c_mul (cyl_decode (sieve_cyl ps phi p)) (nat_cpow_neg p s))
               (dirichlet_L_partial (sieve_cyl ps phi) s (N / p)%nat)).
Proof.
  intros p ps f phi s N Hps Hf Hphi.
  inversion Hps as [| ? ? Hp _ Hrest]; subst.
  assert (HpZ : Z.prime (Z.of_nat p)) by (exact (proj1 (is_prime_natb_iff_Zprime p) Hp)).
  pose proof (Z.prime_ge_2 _ HpZ) as Hp2Z.
  assert (Hp2 : (2 <= p)%nat) by lia.
  set (zp := c_mul (cyl_decode (sieve_cyl ps phi p)) (nat_cpow_neg p s)).
  unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
  induction N as [| k IH].
  - rewrite Nat.Div0.div_0_l. cbn [c_sum].
    destruct zp; unfold c_sub, c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - destruct (div_succ_mod_cases p k Hp2) as [Hnz_div Hz_div].
    destruct (Nat.eqb_spec ((S k) mod p) 0%nat) as [Hm0 | Hmn0].
    + destruct (Hz_div Hm0) as [Hq1 [Hq_eq Hdiv_eq]].
      set (q := ((S k) / p)%nat) in *.
      rewrite Hdiv_eq.
      cbn [c_sum].
      rewrite <- Hdiv_eq.
      rewrite IH.
      assert (Hsieve_false : not_div_by_list (p :: ps) (S k) = false).
      { unfold not_div_by_list; fold not_div_by_list.
        rewrite (proj2 (Nat.eqb_eq _ _) Hm0). reflexivity. }
      replace (sieve_cyl (p :: ps) phi (S k)) with cyl_zero
        by (unfold sieve_cyl; rewrite Hsieve_false; reflexivity).
      replace (S k) with (p * q)%nat by (symmetry; exact Hq_eq).
      rewrite (sieve_cyl_mul ps f phi p q Hrest Hf Hphi).
      rewrite (nat_cpow_neg_mul p q s ltac:(lia) ltac:(lia)).
      change (cyl_decode cyl_zero) with c_zero.
      unfold zp. apply c_euler_step_alg.
    + rewrite (Hnz_div Hmn0).
      cbn [c_sum]. rewrite IH.
      assert (Hsieve_eq : not_div_by_list (p :: ps) (S k) = not_div_by_list ps (S k)).
      { unfold not_div_by_list; fold not_div_by_list.
        rewrite (proj2 (Nat.eqb_neq _ _) Hmn0). reflexivity. }
      replace (sieve_cyl (p :: ps) phi (S k)) with (sieve_cyl ps phi (S k))
        by (unfold sieve_cyl; rewrite Hsieve_eq; reflexivity).
      destruct (c_sum (fun k0 => c_mul (cyl_decode (sieve_cyl ps phi (S k0))) (nat_cpow_neg (S k0) s)) k),
               (c_sum (fun k0 => c_mul (cyl_decode (sieve_cyl ps phi (S k0))) (nat_cpow_neg (S k0) s)) (k / p)%nat),
               (c_mul (cyl_decode (sieve_cyl ps phi (S k))) (nat_cpow_neg (S k) s)),
               zp;
        unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma div_nat_tends_to_inf : forall (u : nat -> R) (L : R) (p : nat),
  (2 <= p)%nat ->
  Un_cv u L ->
  Un_cv (fun N => u (N / p)%nat) L.
Proof.
  intros u L p Hp Hu eps Heps.
  destruct (Hu eps Heps) as [K HK].
  exists (p * K)%nat. intros N HN.
  apply HK.
  destruct (le_lt_dec K (N / p)%nat) as [Hle | Hlt]; [exact Hle | exfalso].
  pose proof (Nat.div_mod N p ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound N p ltac:(lia)) as Hub.
  destruct K as [| K']; [lia |].
  assert (Hmul_le : (p * (N / p) <= p * K')%nat) by (apply Nat.mul_le_mono_l; lia).
  rewrite Nat.mul_succ_r in HN.
  lia.
Qed.

Lemma euler_factor_cyl_nonzero_re_pos : forall p v s,
  (2 <= p)%nat ->
  cyl_is_unit_or_zero v ->
  0 < fst s ->
  c_sub c_one (c_mul (cyl_decode v) (nat_cpow_neg p s)) <> c_zero.
Proof.
  intros p v s Hp Hv Hsg Hz.
  assert (Habs1 : c_abs (c_mul (cyl_decode v) (nat_cpow_neg p s)) < 1).
  { rewrite c_abs_mul, nat_cpow_neg_abs.
    pose proof (cyl_unit_or_zero_abs_le_1 v Hv) as Hvb.
    assert (HpR : 1 < INR p) by (replace 1 with (INR 1) by reflexivity; apply lt_INR; lia).
    assert (Hln : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hexp : exp (- fst s * ln (INR p)) < 1).
    { rewrite <- exp_0. apply exp_increasing. nra. }
    pose proof (exp_pos (- fst s * ln (INR p))).
    nra. }
  set (z := c_mul (cyl_decode v) (nat_cpow_neg p s)) in *.
  assert (Heq1 : z = c_one).
  { unfold c_sub, c_one, c_zero in Hz.
    pose proof (f_equal fst Hz) as Hre; pose proof (f_equal snd Hz) as Him; cbn [fst snd] in Hre, Him.
    apply injective_projections; unfold c_one; cbn [fst snd]; lra. }
  assert (Habs_eq1 : c_abs z = 1)
    by (rewrite Heq1; unfold c_abs, P00R_CylinderEquivalence.c_norm2, c_one; cbn [fst snd]; replace (1 * 1 + 0 * 0) with 1 by ring; apply sqrt_1).
  lra.
Qed.

Fixpoint euler_sieve_denom (ps : list nat) (phi : nat -> cyl_val) (s : C) : C :=
  match ps with
  | [] => c_one
  | p :: rest =>
      c_mul (c_sub c_one (c_mul (cyl_decode (sieve_cyl rest phi p)) (nat_cpow_neg p s)))
            (euler_sieve_denom rest phi s)
  end.

Lemma sieve_cyl_converges_and_euler_eq : forall ps f phi s L_prim,
  PrimeDescList ps ->
  (1 <= f)%nat ->
  is_dirichlet_cyl f phi ->
  0 < fst s ->
  c_lim (dirichlet_L_partial phi s) L_prim ->
  euler_sieve_denom ps phi s <> c_zero /\
  c_lim (dirichlet_L_partial (sieve_cyl ps phi) s) (c_mul (euler_sieve_denom ps phi s) L_prim).
Proof.
  intros ps f phi s L_prim Hps Hf Hphi Hsg HL.
  induction Hps as [| p rest Hp Hlt Hrest IH].
  - split.
    + intro Hz. unfold c_one, c_zero in Hz; inversion Hz; lra.
    + cbn [euler_sieve_denom].
      eapply c_lim_ext; [intro N; reflexivity |].
      destruct L_prim; unfold c_mul, c_one; cbn [fst snd].
      replace (1 * r - 0 * r0) with r by ring.
      replace (1 * r0 + 0 * r) with r0 by ring.
      exact HL.
  - destruct IH as [HD_nz Hlim_rest].
    assert (HpZ : Z.prime (Z.of_nat p)) by (exact (proj1 (is_prime_natb_iff_Zprime p) Hp)).
    pose proof (Z.prime_ge_2 _ HpZ) as Hp2Z.
    assert (Hp2 : (2 <= p)%nat) by lia.
    set (zp := c_mul (cyl_decode (sieve_cyl rest phi p)) (nat_cpow_neg p s)).
    set (fac := c_sub c_one zp).
    assert (Hfac_nz : fac <> c_zero)
      by (apply euler_factor_cyl_nonzero_re_pos; [exact Hp2 | apply sieve_cyl_unit_or_zero, (dchi_unit f phi Hphi) | exact Hsg]).
    assert (HD'_nz : euler_sieve_denom (p :: rest) phi s <> c_zero).
    { cbn [euler_sieve_denom]. fold zp fac.
      intro Hz. apply (proj1 (P87d_EtaZeroMirror.c_mul_zero_iff _ _)) in Hz as [H0 | H0]; contradiction. }
    split; [exact HD'_nz |].
    assert (Hlim_div : c_lim (fun N => dirichlet_L_partial (sieve_cyl rest phi) s (N / p)%nat)
                             (c_mul (euler_sieve_denom rest phi s) L_prim)).
    { destruct Hlim_rest as [Hr Hi]; split;
        [exact (div_nat_tends_to_inf _ _ p Hp2 Hr)
        | exact (div_nat_tends_to_inf _ _ p Hp2 Hi)]. }
    assert (Hlim_sub :
      c_lim (fun N => c_sub (dirichlet_L_partial (sieve_cyl rest phi) s N)
                            (c_mul zp (dirichlet_L_partial (sieve_cyl rest phi) s (N / p)%nat)))
            (c_sub (c_mul (euler_sieve_denom rest phi s) L_prim)
                   (c_mul zp (c_mul (euler_sieve_denom rest phi s) L_prim)))).
    { apply c_lim_sub; [exact Hlim_rest | exact (c_lim_mul_l _ zp _ Hlim_div)]. }
    assert (Hlim_step :
      c_lim (dirichlet_L_partial (sieve_cyl (p :: rest) phi) s)
            (c_sub (c_mul (euler_sieve_denom rest phi s) L_prim)
                   (c_mul zp (c_mul (euler_sieve_denom rest phi s) L_prim)))).
    { eapply c_lim_ext; [| exact Hlim_sub].
      intro N. symmetry.
      exact (sieve_cyl_step_exact p rest f phi s N (PDL_cons p rest Hp Hlt Hrest) Hf Hphi). }
    replace (c_mul (euler_sieve_denom (p :: rest) phi s) L_prim)
      with (c_sub (c_mul (euler_sieve_denom rest phi s) L_prim)
                  (c_mul zp (c_mul (euler_sieve_denom rest phi s) L_prim))).
    + exact Hlim_step.
    + cbn [euler_sieve_denom]. fold zp.
      destruct zp, (euler_sieve_denom rest phi s), L_prim;
        unfold c_sub, c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Theorem coprime_supported_L_eq_euler_mul_primitive_re_pos : forall M chi,
  coprime_supported M chi ->
  exists (f : nat) (phi : nat -> cyl_val),
    (1 <= f)%nat /\
    Nat.divide f M /\
    is_primitive_mod f phi /\
    (forall n : nat, cyl_equiv (chi n) (cyl_mul (principal_cyl M n) (phi n))) /\
    forall s L_prim,
      0 < fst s ->
      c_lim (dirichlet_L_partial phi s) L_prim ->
      let F := euler_sieve_denom (prime_divisors_of M) phi s in
      F <> c_zero /\
      c_lim (dirichlet_L_partial chi s) (c_mul F L_prim) /\
      (forall L_chi, c_lim (dirichlet_L_partial chi s) L_chi ->
         L_chi = c_mul F L_prim /\ (c_is_zero L_chi <-> c_is_zero L_prim)).
Proof.
  intros M chi Hchi.
  pose proof (dchi_mod_pos M chi (proj1 Hchi)) as HM.
  destruct (exists_primitive_conductor_with_mask M chi HM Hchi)
    as [f [phi [Hf1 [HfM [Hprim [_ [Hmask Hdel]]]]]]].
  exists f, phi. split; [exact Hf1 | split; [exact HfM | split; [exact Hprim | split; [exact Hdel |]]]].
  intros s L_prim Hsg HL F.
  set (ps := prime_divisors_of M).
  assert (Hps : PrimeDescList ps)
    by (unfold ps, prime_divisors_of; apply PrimeDescList_filter, primes_up_to_PrimeDescList).
  assert (Hchi_eq : forall n : nat, cyl_decode (chi n) = cyl_decode (sieve_cyl ps phi n)).
  { intro n.
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (Hmask n)).
    unfold sieve_cyl.
    assert (Hiff : Nat.gcd n M = 1%nat <-> not_div_by_list ps n = true).
    { rewrite nat_gcd_1_iff_Z, <- (kuttaka_gcd_z_eq (Z.of_nat n) (Z.of_nat M)).
      rewrite (kuttaka_coprime_iff_no_prime_div M n HM).
      fold ps. rewrite not_div_by_list_true_iff.
      split; intros Hall p Hp.
      - intro Hm. apply (Hall p Hp), Nat.Lcm0.mod_divide; exact Hm.
      - intro Hdiv. apply (Hall p Hp), Nat.Lcm0.mod_divide; exact Hdiv. }
    destruct (Nat.eqb_spec (Nat.gcd n M) 1%nat) as [Hg1 | Hne].
    - rewrite (proj1 Hiff Hg1). reflexivity.
    - destruct (not_div_by_list ps n) eqn:Hnd; [| reflexivity].
      exfalso. apply Hne, (proj2 Hiff). reflexivity. }
  assert (Hpart_eq : forall N, dirichlet_L_partial chi s N = dirichlet_L_partial (sieve_cyl ps phi) s N).
  { intro N. unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
    induction N as [| k IH]; cbn [c_sum]; [reflexivity | rewrite IH, Hchi_eq; reflexivity]. }
  destruct Hprim as [[Hphi _] _].
  destruct (sieve_cyl_converges_and_euler_eq ps f phi s L_prim Hps Hf1 Hphi Hsg HL) as [HFnz Hlim_sieve].
  fold F in HFnz, Hlim_sieve.
  assert (Hlim_chi : c_lim (dirichlet_L_partial chi s) (c_mul F L_prim)).
  { eapply c_lim_ext; [| exact Hlim_sieve]. intro N; symmetry; apply Hpart_eq. }
  split; [exact HFnz | split; [exact Hlim_chi |]].
  intros L_chi HL_chi.
  pose proof (c_lim_unique _ _ _ HL_chi Hlim_chi) as HeqL.
  split; [exact HeqL |].
  rewrite HeqL. unfold c_is_zero. split.
  - intro H0. apply (proj1 (P87d_EtaZeroMirror.c_mul_zero_iff _ _)) in H0 as [HF0 | HL0];
      [contradiction | exact HL0].
  - intro HL0. rewrite HL0.
    destruct F; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
Qed.
