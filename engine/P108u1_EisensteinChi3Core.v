(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108u1_EisensteinChi3Core.v — Primitive Eisenstein Character [chi_{-3}],
 *   Ideal-Norm Splitting, and Exact Hyperbola Identity for [zeta_{Q(omega)}].
 *
 *  Decomposed core of [P108u_EisensteinDedekindZetaErh]:
 *    1. [chi3_phase] mod [3], [chi3_is_primitive_phase_char], coincidence with [qleg 3],
 *       [chi3_cyl_is_primitive_mod].
 *    2. [eis_dedekind_coeff := div_conv_qleg 3], prime splitting (3 ramified,
 *       p = 1 mod 3 split, p = 2 mod 3 inert), and 6-unit associate orbits in [eis_int].
 *    3. Exact hyperbola decomposition [eis_dedekind_partial_eq_hyperbola_sum] via
 *       [N13f.div_succ_mod_cases].
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N09_RadialDecayLine
                        N12_QuadraticLine N13f_KuttakaCoprimeLiftLine N14_DivisorConvLine
                        N19_ResidueModLine N21a_EisensteinNormParityLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P87an1_ComplexPrimitiveCylCore P108s_FiniteConductorIdealChar.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Primitive Eisenstein Character [chi_{-3}] & Ideal-Norm Splitting
 * ============================================================================ *)

Lemma prime_3_Z : Z.prime 3%Z.
Proof.
  constructor; [lia |].
  intros n Hn Hdiv.
  assert (Hn2 : n = 2%Z) by lia. subst n.
  destruct Hdiv as [q Hq]; lia.
Qed.

Definition chi3_phase (n : Z) : R :=
  if Z.eqb (n mod 3)%Z 2%Z then PI else 0.

Lemma mod3_cases : forall n : Z,
  (n mod 3 = 0 \/ n mod 3 = 1 \/ n mod 3 = 2)%Z.
Proof.
  intro n. pose proof (Z.mod_pos_bound n 3%Z ltac:(lia)). lia.
Qed.

Lemma chi3_eval : forall n : Z,
  ccx_re 0 1 0 (chi3_phase n) = (if Z.eqb (n mod 3)%Z 2%Z then -1 else 1) /\
  ccx_im 0 1 0 (chi3_phase n) = 0.
Proof.
  intro n. rewrite !ccx_unit_re, !ccx_unit_im. unfold chi3_phase.
  destruct (Z.eqb (n mod 3)%Z 2%Z);
    rewrite ?cos_PI, ?sin_PI, ?cos_0, ?sin_0; split; reflexivity.
Qed.

Theorem chi3_is_primitive_phase_char : is_primitive_phase_char 3%Z chi3_phase.
Proof.
  split.
  - split; [lia | split; [| split]].
    + intros n _. unfold chi3_phase, res_red. rewrite Z.mod_mod by lia. split; reflexivity.
    + intros a b Ha Hb.
      destruct (ccx_mul_div_recip_continuous 0 1 ltac:(lra) 0 (chi3_phase a) 0 (chi3_phase b))
        as [Cm [Cp _]].
      unfold cline_add in Cm, Cp. replace (0 + 0 - 0) with 0 in Cm, Cp by ring.
      rewrite Cm, Cp.
      destruct (chi3_eval (a * b)%Z) as [Har Hai].
      destruct (chi3_eval a) as [Ha1 Ha2].
      destruct (chi3_eval b) as [Hb1 Hb2].
      rewrite Har, Hai, Ha1, Ha2, Hb1, Hb2, Z.mul_mod by lia.
      unfold res_unit in Ha, Hb. rewrite Z.gcd_comm, <- Z.gcd_mod in Ha, Hb by lia.
      destruct (mod3_cases a) as [E1 | [E1 | E1]]; rewrite E1 in *; try discriminate;
        destruct (mod3_cases b) as [E2 | [E2 | E2]]; rewrite E2 in *; try discriminate;
        split; simpl; ring.
    + destruct (chi3_eval 1%Z) as [H1r H1i].
      rewrite (Z.mod_small 1%Z 3%Z ltac:(lia)) in H1r.
      split; assumption.
  - intros d Hd0 Hdq Hdiv.
    pose proof (Z.divide_pos_le d 3%Z ltac:(lia) Hdiv) as Hdle.
    assert (Hd12 : d = 1%Z \/ d = 2%Z) by lia.
    destruct Hd12 as [Hd1 | Hd2]; [| exfalso; destruct Hdiv as [q Hq]; lia].
    subst d. exists 2%Z.
    split; [unfold res_unit; reflexivity |].
    split; [unfold res_eq, res_red; rewrite !Z.mod_1_r; reflexivity |].
    left. destruct (chi3_eval 2%Z) as [H2r _]. rewrite H2r. simpl; lra.
Qed.

Lemma qleg_3_eval : forall z : Z,
  (z mod 3 = 0 -> qleg 3 z = 0)%Z /\
  (z mod 3 = 1 -> qleg 3 z = 1)%Z /\
  (z mod 3 = 2 -> qleg 3 z = -1)%Z.
Proof.
  intro z. rewrite <- (qleg_mod 3%Z z ltac:(lia)).
  repeat split; intro H; rewrite H; reflexivity.
Qed.

Theorem phase_char_cyl_chi3_eq_qleg3 : forall n : nat,
  cyl_decode (phase_char_cyl 3%Z chi3_phase n) = (IZR (qleg 3%Z (Z.of_nat n)), 0) /\
  cyl_decode (phase_char_cyl 3%Z chi3_phase n) = cyl_decode (qleg_cyl 3%Z n) /\
  cyl_decode (phase_char_cyl 3%Z (fun z => - chi3_phase z) n) =
  cyl_decode (phase_char_cyl 3%Z chi3_phase n).
Proof.
  intro n.
  rewrite !phase_char_cyl_decode.
  unfold phase_char_re, phase_char_im, qleg_cyl.
  rewrite !ccx_unit_re, !ccx_unit_im, cos_neg, sin_neg.
  rewrite <- !ccx_unit_re, <- !ccx_unit_im.
  destruct (chi3_eval (Z.of_nat n)) as [Hr Hi].
  rewrite Hr, Hi.
  rewrite <- !(Z_gcd_mod_l (Z.of_nat n) 3%Z ltac:(lia)).
  destruct (qleg_3_eval (Z.of_nat n)) as [H0 [H1 H2]].
  destruct (mod3_cases (Z.of_nat n)) as [Em | [Em | Em]]; rewrite Em; cbn.
  - rewrite !(H0 Em), quad_val_to_cyl_decode by lia.
    repeat split; f_equal; lra.
  - rewrite !(H1 Em), quad_val_to_cyl_decode by lia.
    repeat split; f_equal; lra.
  - rewrite !(H2 Em), quad_val_to_cyl_decode by lia.
    repeat split; f_equal; lra.
Qed.

Theorem chi3_cyl_is_primitive_mod :
  is_primitive_mod 3%nat (phase_char_cyl 3%Z chi3_phase).
Proof.
  split.
  - split; [change 3%nat with (Z.to_nat 3%Z); apply phase_char_cyl_is_dirichlet, (proj1 chi3_is_primitive_phase_char) |].
    intros n Hne. unfold phase_char_cyl.
    destruct (Z.eqb_spec (Z.gcd (Z.of_nat n) 3%Z) 1%Z) as [Hz | _]; [| reflexivity].
    exfalso; apply Hne; apply (proj2 (nat_gcd_1_iff_Z n 3%nat)); exact Hz.
  - intros d [Hd1 [Hdiv Hfac]].
    destruct Hdiv as [k Hk].
    destruct d as [| [| [| d']]]; try lia; [| destruct k as [| [| k']]; cbn [Nat.mul] in Hk; lia].
    exfalso.
    pose proof (Hfac 2%nat ltac:(reflexivity) ltac:(reflexivity)) as H2.
    apply (proj1 (cyl_equiv_iff_decode_eq _ _)) in H2.
    rewrite (proj1 (phase_char_cyl_chi3_eq_qleg3 2%nat)) in H2.
    change (qleg 3%Z (Z.of_nat 2)) with (-1)%Z in H2.
    assert (H1 : cyl_decode (cyl_finite 0 0) = (1, 0)).
    { unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hre Him];
        rewrite Hre, Him, exp_0, cos_0, sin_0; f_equal; ring. }
    rewrite H1 in H2. apply (f_equal fst) in H2; cbn [fst IZR] in H2; lra.
Qed.

Definition eis_dedekind_coeff (n : nat) : Z := div_conv_qleg 3%Z n.

Lemma eis_dedekind_coeff_prime_eval : forall p : nat,
  Z.prime (Z.of_nat p) ->
  eis_dedekind_coeff p = (1 + qleg 3%Z (Z.of_nat p))%Z.
Proof.
  intros p Hp.
  assert (Hp2 : (2 <= p)%nat) by (pose proof (Z.prime_ge_2 _ Hp); lia).
  assert (Hnd : NoDup [1%nat; p]).
  { constructor; [simpl; lia | constructor; [simpl; tauto | constructor]]. }
  assert (Hiff : forall d : nat, In d (divisors p) <-> In d [1%nat; p]).
  { intro d; rewrite in_divisors_iff by lia; simpl; split.
    - intros [Hd Hdiv].
      replace p with (p ^ 1)%nat in Hdiv by (rewrite Nat.pow_1_r; reflexivity).
      destruct (nat_prime_divide_pow p 1%nat d Hp Hd Hdiv) as [j [Hj ->]].
      destruct j as [| [| j']]; [left; reflexivity | right; left; rewrite Nat.pow_1_r; reflexivity | lia].
    - intros [<- | [<- | []]]; split; try lia; [apply Nat.divide_1_l | apply Nat.divide_refl]. }
  unfold eis_dedekind_coeff, div_conv_qleg.
  rewrite (Zsum_l_perm_eq (fun d => qleg 3%Z (Z.of_nat d)) (divisors p) [1%nat; p]
             (divisors_NoDup p) Hnd Hiff).
  cbn [map Zsum_l]. change (Z.of_nat 1) with 1%Z. rewrite qleg_1 by lia. lia.
Qed.

Lemma eis_dedekind_coeff_prime_sq_eval : forall p : nat,
  Z.prime (Z.of_nat p) ->
  eis_dedekind_coeff (p * p)%nat =
  (1 + qleg 3%Z (Z.of_nat p) + qleg 3%Z (Z.of_nat p) * qleg 3%Z (Z.of_nat p))%Z.
Proof.
  intros p Hp.
  assert (Hp2 : (2 <= p)%nat) by (pose proof (Z.prime_ge_2 _ Hp); lia).
  assert (Hnd : NoDup [1%nat; p; (p * p)%nat]).
  { constructor; [simpl; nia | constructor; [simpl; nia | constructor; [simpl; tauto | constructor]]]. }
  assert (Hiff : forall d : nat, In d (divisors (p * p)%nat) <-> In d [1%nat; p; (p * p)%nat]).
  { intro d; rewrite in_divisors_iff by nia; simpl; split.
    - intros [Hd Hdiv].
      replace (p * p)%nat with (p ^ 2)%nat in Hdiv by (cbn [Nat.pow]; lia).
      destruct (nat_prime_divide_pow p 2%nat d Hp Hd Hdiv) as [j [Hj ->]].
      destruct j as [| [| [| j']]]; cbn [Nat.pow];
        [left; reflexivity | right; left; lia | right; right; left; lia | lia].
    - intros [<- | [<- | [<- | []]]]; split; try nia;
        [apply Nat.divide_1_l | exists p; ring | apply Nat.divide_refl]. }
  unfold eis_dedekind_coeff, div_conv_qleg.
  rewrite (Zsum_l_perm_eq (fun d => qleg 3%Z (Z.of_nat d)) (divisors (p * p)%nat)
             [1%nat; p; (p * p)%nat] (divisors_NoDup _) Hnd Hiff).
  cbn [map Zsum_l]. change (Z.of_nat 1) with 1%Z.
  rewrite qleg_1, Nat2Z.inj_mul, qleg_mul by (try exact prime_3_Z; lia). lia.
Qed.

Theorem eis_dedekind_coeff_specs :
  eis_dedekind_coeff 1%nat = 1%Z /\
  (forall a b : nat, (1 <= a)%nat -> (1 <= b)%nat -> Nat.gcd a b = 1%nat ->
     eis_dedekind_coeff (a * b)%nat = (eis_dedekind_coeff a * eis_dedekind_coeff b)%Z) /\
  (forall n : nat, (1 <= n)%nat -> (0 <= eis_dedekind_coeff n)%Z) /\
  (forall m : nat, (1 <= m)%nat -> (1 <= eis_dedekind_coeff (m * m))%Z) /\
  (eis_dedekind_coeff 3%nat = 1%Z /\ eis_norm (mk_eis 1 (-1)) = 3%Z) /\
  (forall p : nat, Z.prime (Z.of_nat p) -> (Z.of_nat p mod 3 = 1)%Z ->
     eis_dedekind_coeff p = 2%Z) /\
  (forall p : nat, Z.prime (Z.of_nat p) -> (Z.of_nat p mod 3 = 2)%Z ->
     eis_dedekind_coeff p = 0%Z /\ eis_dedekind_coeff (p * p)%nat = 1%Z /\
     eis_norm (mk_eis (Z.of_nat p) 0) = Z.of_nat (p * p)).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - unfold eis_dedekind_coeff; exact (div_conv_qleg_1 3%Z prime_3_Z ltac:(lia)).
  - intros a b Ha Hb Hg; unfold eis_dedekind_coeff; exact (div_conv_qleg_mul 3%Z a b prime_3_Z ltac:(lia) Ha Hb Hg).
  - intros n Hn; unfold eis_dedekind_coeff; exact (div_conv_qleg_nonneg 3%Z n prime_3_Z ltac:(lia) Hn).
  - intros m Hm; unfold eis_dedekind_coeff; exact (div_conv_qleg_sq_ge_1 3%Z m prime_3_Z ltac:(lia) Hm).
  - rewrite (eis_dedekind_coeff_prime_eval 3%nat prime_3_Z).
    rewrite (proj1 (qleg_3_eval (Z.of_nat 3%nat)) eq_refl); lia.
  - reflexivity.
  - intros p Hp Hm; rewrite (eis_dedekind_coeff_prime_eval p Hp).
    rewrite (proj1 (proj2 (qleg_3_eval (Z.of_nat p))) Hm); lia.
  - intros p Hp Hm. repeat match goal with |- _ /\ _ => split end.
    + rewrite (eis_dedekind_coeff_prime_eval p Hp).
      rewrite (proj2 (proj2 (qleg_3_eval (Z.of_nat p))) Hm); lia.
    + rewrite (eis_dedekind_coeff_prime_sq_eval p Hp).
      rewrite (proj2 (proj2 (qleg_3_eval (Z.of_nat p))) Hm); lia.
    + unfold eis_norm; cbn [eis_a eis_b]. rewrite Nat2Z.inj_mul; ring.
Qed.

Theorem eis_associate_orbit_same_norm : forall x u1 u2 : eis_int,
  x <> eis_zero ->
  eis_norm u1 = 1%Z ->
  eis_norm u2 = 1%Z ->
  eis_associated x (eis_mul u1 x) /\
  eis_norm (eis_mul u1 x) = eis_norm x /\
  (eis_mul u1 x = eis_mul u2 x -> u1 = u2).
Proof.
  intros x u1 u2 Hx Hu1 Hu2. split; [exists u1; exact (conj Hu1 eq_refl) |].
  split; [rewrite eis_norm_mul, Hu1; lia |].
  intro Heq.
  assert (Hxn : eis_norm x <> 0%Z) by (intro H0; apply Hx, (proj1 (eis_norm_eq_0_iff x) H0)).
  assert (Hsub0 : eis_mul (eis_sub u1 u2) x = eis_zero).
  { destruct u1 as [a1 b1], u2 as [a2 b2], x as [xa xb].
    unfold eis_sub, eis_add, eis_neg, eis_mul, eis_zero in *; cbn [eis_a eis_b] in *.
    inversion Heq as [[H1 H2]]; f_equal; lia. }
  apply (f_equal eis_norm) in Hsub0. rewrite eis_norm_mul in Hsub0.
  change (eis_norm eis_zero) with 0%Z in Hsub0.
  assert (Hn0 : eis_norm (eis_sub u1 u2) = 0%Z) by nia.
  apply (proj1 (eis_norm_eq_0_iff _)) in Hn0.
  destruct u1 as [a1 b1], u2 as [a2 b2]; unfold eis_sub, eis_add, eis_neg, eis_zero in Hn0;
    cbn [eis_a eis_b] in Hn0; inversion Hn0; f_equal; lia.
Qed.

(* ============================================================================
 * Section 2: Exact Hyperbola Identity for [eis_dedekind_partial]
 * ============================================================================ *)

Definition eis_dedekind_partial (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (IZR (eis_dedekind_coeff n), 0)) s N.

Lemma c_one_eq_nat_cpow_neg_1 : forall s : C,
  nat_cpow_neg 1%nat s = c_one.
Proof.
  intros [sg t]. unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp.
  cbn [INR]. rewrite ln_1, !Rmult_0_r.
  replace ((0 - 0) / 1) with 0 by field.
  rewrite exp_0, cos_0, sin_0; unfold c_one; f_equal; ring.
Qed.

Lemma eis_hyperbola_sum_step : forall (s : C) (N M : nat),
  (M <= S N)%nat ->
  let v := fun d => c_mul (IZR (qleg 3%Z (Z.of_nat d)), 0) (nat_cpow_neg d s) in
  c_sum_from1 (fun d => c_mul (v d) (zeta_partial s (S N / d)%nat)) M =
  c_add (c_sum_from1 (fun d => c_mul (v d) (zeta_partial s (N / d)%nat)) M)
        (c_mul (IZR (Zsum_l (map (fun d => qleg 3%Z (Z.of_nat d))
                                 (filter (fun d => Nat.eqb (S N mod d) 0%nat) (seq 1 M)))), 0)
               (nat_cpow_neg (S N) s)).
Proof.
  intros s N M HM v.
  induction M as [| k IH];
    [cbn [seq filter map Zsum_l c_sum_from1 c_sum]; destruct (nat_cpow_neg (S N) s);
     unfold c_add, c_mul, c_zero; cbn [fst snd IZR]; f_equal; ring |].
  assert (Hk : (k <= S N)%nat) by lia.
  specialize (IH Hk).
  unfold c_sum_from1 in *; cbn [c_sum]; rewrite IH.
  rewrite seq_S, filter_app, map_app, Zsum_l_app; simpl Nat.add.
  assert (Hstep_div :
    c_mul (v (S k)) (zeta_partial s (S N / S k)%nat) =
    c_add (c_mul (v (S k)) (zeta_partial s (N / S k)%nat))
          (c_mul (IZR (Zsum_l (map (fun d => qleg 3%Z (Z.of_nat d))
                                   (if Nat.eqb (S N mod S k) 0%nat then [S k] else []))), 0)
                 (nat_cpow_neg (S N) s))).
  { destruct (Nat.eqb_spec (S N mod S k) 0%nat) as [Hm0 | Hmn0].
    - assert (HSN_div : (S N / S k = S (N / S k))%nat /\ S N = (S k * (S N / S k))%nat).
      { destruct (Nat.eq_dec k 0%nat) as [-> | Hk0].
        - rewrite !Nat.div_1_r, Nat.mul_1_l; split; reflexivity.
        - destruct (proj2 (div_succ_mod_cases (S k) N ltac:(lia)) Hm0) as [_ [Heq1 Heq2]].
          split; assumption. }
      destruct HSN_div as [Hdv1 Hmul].
      rewrite Hdv1.
      unfold zeta_partial, c_sum_from1; cbn [c_sum].
      cbn [map Zsum_l]; rewrite Z.add_0_r.
      set (q := S (N / S k)).
      assert (Hpow : nat_cpow_neg (S N) s = c_mul (nat_cpow_neg (S k) s) (nat_cpow_neg q s)).
      { rewrite Hmul, Hdv1. apply nat_cpow_neg_mul; lia. }
      rewrite Hpow. unfold v.
      destruct (IZR (qleg 3%Z (Z.of_nat (S k))), 0), (nat_cpow_neg (S k) s),
               (c_sum (fun k0 => nat_cpow_neg (S k0) s) (N / S k)), (nat_cpow_neg q s);
        unfold c_add, c_mul; cbn [fst snd]; f_equal; ring.
    - assert (Hdv_eq : (S N / S k = N / S k)%nat).
      { destruct (Nat.eq_dec k 0%nat) as [-> | Hk0]; [rewrite Nat.mod_1_r in Hmn0; lia |].
        exact (proj1 (div_succ_mod_cases (S k) N ltac:(lia)) Hmn0). }
      rewrite Hdv_eq. cbn [map Zsum_l].
      destruct (c_mul (v (S k)) (zeta_partial s (N / S k)%nat)), (nat_cpow_neg (S N) s);
        unfold c_add, c_mul; cbn [fst snd IZR]; f_equal; ring. }
  rewrite Hstep_div.
  cbn [filter]; destruct (Nat.eqb (S N mod S k) 0%nat); cbn [map Zsum_l]; rewrite ?Z.add_0_r, ?plus_IZR;
    destruct (c_sum (fun k0 => c_mul (v (S k0)) (zeta_partial s (N / S k0)%nat)) k),
             (c_mul (v (S k)) (zeta_partial s (N / S k)%nat)),
             (nat_cpow_neg (S N) s);
    unfold c_add, c_mul, c_zero; cbn [fst snd IZR]; f_equal; ring.
Qed.

Theorem eis_dedekind_partial_eq_hyperbola_sum : forall s N,
  eis_dedekind_partial s N =
  c_sum_from1 (fun d => c_mul (c_mul (IZR (qleg 3%Z (Z.of_nat d)), 0) (nat_cpow_neg d s))
                              (zeta_partial s (N / d)%nat)) N.
Proof.
  intros s N. induction N as [| k IH]; [reflexivity |].
  unfold eis_dedekind_partial, dirichlet_partial, c_sum_from1 in *.
  cbn [c_sum].
  pose proof (eis_hyperbola_sum_step s k k ltac:(lia)) as Hstep.
  unfold c_sum_from1 in Hstep; rewrite Hstep; clear Hstep.
  rewrite <- IH, Nat.div_same by lia.
  unfold zeta_partial, c_sum_from1; cbn [c_sum].
  rewrite c_one_eq_nat_cpow_neg_1.
  unfold eis_dedekind_coeff, div_conv_qleg, divisors.
  rewrite seq_S, filter_app; simpl Nat.add; cbn [filter].
  rewrite Nat.mod_same, Nat.eqb_refl by lia.
  rewrite map_app, Zsum_l_app; cbn [map Zsum_l]; rewrite Z.add_0_r, plus_IZR.
  set (q0 := c_sum (fun k0 => c_mul (IZR (div_conv_qleg 3%Z (S k0)), 0) (nat_cpow_neg (S k0) s)) k).
  destruct q0, (nat_cpow_neg (S k) s);
    unfold c_add, c_mul, c_zero, c_one; cbn [fst snd IZR]; f_equal; ring.
Qed.

Lemma Rsum_nat_le_limit_nonneg : forall (u : nat -> R) (L : R) (N : nat),
  (forall k : nat, 0 <= u k) ->
  Un_cv (Rsum_nat u) L ->
  Rsum_nat u N <= L.
Proof.
  intros u L N Hu Hcv.
  apply Rnot_lt_le; intro Hlt.
  destruct (Hcv ((Rsum_nat u N - L) / 2) ltac:(lra)) as [K HK].
  set (M := Nat.max N K).
  pose proof (Rsum_nat_mono u N M Hu ltac:(unfold M; lia)) as Hmono.
  pose proof (HK M ltac:(unfold M; lia)) as HM.
  unfold R_dist in HM; destruct (Rabs_def2 _ _ HM); lra.
Qed.

Lemma Rsum_nat_add_split : forall (f : nat -> R) (a b : nat),
  Rsum_nat f (a + b)%nat = Rsum_nat f a + Rsum_nat (fun k => f (a + k)%nat) b.
Proof.
  intros f a b; induction b as [| k IH]; cbn [Rsum_nat];
    [rewrite Nat.add_0_r; ring | replace (a + S k)%nat with (S (a + k))%nat by lia; cbn [Rsum_nat]; lra].
Qed.
