(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85f2_ComplexEulerSieve.v — Composed Cylinder Convergence (`Re > 1`, `Re > 0`),
    Discrete Word Bridge, and Euler Product Identity (Sections 6-7 of P85f).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Znumtheory Lia Reals Lra Rseries SeqProp List.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N02_RadialLogLine N03_PhaseCircleLine
                        N05_ContinuousLine N06_RebaseLine N07_ComplexLine
                        P00J_PolarMirrorCylinder
                        P00N_CompositeHyperplane P00P_SbpLogHeights
                        P00Q_DecayOscillationCylinder
                        P85e_EulerSieve
                        P85f1_ComplexSeriesCore.
From SBP Require Export P00R_CylinderEquivalence.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 6. COMPOSED CYLINDER CONVERGENCE (`Re > 1`, `Re > 0`) & DISCRETE BRIDGE   *)
(**    All 1D analysis lives in N09_RadialDecayLine, N10_PhaseOscillationLine,*)
(**    and P00Q_DecayOscillationCylinder; this section purely composes them.  *)
(** ========================================================================= *)

Theorem dirichlet_converges_re_gt_1 : forall (a : nat -> C) B s,
  0 <= B ->
  (forall n, (1 <= n)%nat -> c_abs (a n) <= B) ->
  1 < fst s ->
  exists D : C, c_lim (dirichlet_partial a s) D /\
    c_infinite_sum (fun k => c_mul (a (S k)) (nat_cpow_neg (S k) s)) D.
Proof.
  intros a B s HB Ha Hsg.
  assert (Hterm : forall k,
    c_abs (c_mul (a (S k)) (nat_cpow_neg (S k) s)) <= B * radial_decay (fst s) k).
  { intros k. rewrite c_abs_mul, nat_cpow_neg_abs. unfold radial_decay.
    apply Rmult_le_compat_r; [left; apply exp_pos | apply Ha; lia]. }
  assert (Hre : exists Lr, Un_cv (Rsum_nat (fun k => fst (c_mul (a (S k)) (nat_cpow_neg (S k) s)))) Lr).
  { apply Rsum_nat_converges_of_pseries_dom with B (fst s); [exact HB | exact Hsg |].
    intros k. apply Rle_trans with (c_abs (c_mul (a (S k)) (nat_cpow_neg (S k) s)));
      [apply c_abs_components | apply Hterm]. }
  assert (Him : exists Li, Un_cv (Rsum_nat (fun k => snd (c_mul (a (S k)) (nat_cpow_neg (S k) s)))) Li).
  { apply Rsum_nat_converges_of_pseries_dom with B (fst s); [exact HB | exact Hsg |].
    intros k. apply Rle_trans with (c_abs (c_mul (a (S k)) (nat_cpow_neg (S k) s)));
      [apply c_abs_components | apply Hterm]. }
  destruct Hre as [Lr HLr], Him as [Li HLi].
  exists (Lr, Li).
  assert (Hlim : c_lim (dirichlet_partial a s) (Lr, Li)).
  { unfold c_lim, dirichlet_partial, c_sum_from1; simpl. split; intros eps Heps.
    - destruct (HLr eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite (proj1 (c_sum_components _ n)). apply HN; exact Hn.
    - destruct (HLi eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite (proj2 (c_sum_components _ n)). apply HN; exact Hn. }
  split; [exact Hlim |].
  destruct Hlim as [Hr Hi]. unfold c_infinite_sum, c_lim; simpl.
  split; intros eps Heps.
  - destruct (Hr eps Heps) as [N HN]. exists N. intros n Hn. apply (HN (S n) ltac:(lia)).
  - destruct (Hi eps Heps) as [N HN]. exists N. intros n Hn. apply (HN (S n) ltac:(lia)).
Qed.

Theorem zeta_converges_re_gt_1 : forall s,
  1 < fst s ->
  exists Z : C, c_lim (zeta_partial s) Z.
Proof.
  intros s Hsg.
  assert (H1 : forall n, (1 <= n)%nat -> c_abs c_one <= 1).
  { intros _ _. unfold c_abs, c_norm2, c_one; simpl.
    replace (1 * 1 + 0 * 0) with 1 by ring. rewrite sqrt_1. lra. }
  destruct (dirichlet_converges_re_gt_1 (fun _ => c_one) 1 s ltac:(lra) H1 Hsg) as [Z [HZ _]].
  assert (Heq_z : forall N, zeta_partial s N = dirichlet_partial (fun _ => c_one) s N).
  { intros N. unfold zeta_partial, dirichlet_partial, c_sum_from1.
    induction N as [| k IH]; simpl; [reflexivity |].
    rewrite IH. f_equal. destruct (nat_cpow_neg (S k) s) as [a b].
    unfold c_mul, c_one; simpl. f_equal; ring. }
  exists Z. destruct HZ as [Hr Hi]. split; intros eps Heps.
  - destruct (Hr eps Heps) as [N HN]. exists N. intros n Hn. rewrite Heq_z. apply HN; exact Hn.
  - destruct (Hi eps Heps) as [N HN]. exists N. intros n Hn. rewrite Heq_z. apply HN; exact Hn.
Qed.

(** Full complex convergence of Dirichlet eta for ALL `0 < Re(s)` and ALL `Im(s) : R`,
    composed directly from `P00Q_DecayOscillationCylinder.dcyl_alternating_converges`. *)
Theorem eta_converges_re_pos : forall s,
  0 < fst s -> exists E : C, c_lim (eta_partial s) E.
Proof.
  intros [sg t] Hsg; simpl in Hsg.
  destruct (dcyl_alternating_converges 1 ltac:(lra) sg t Hsg) as [[Lr HLr] [Li HLi]].
  assert (Hre : forall N,
    fst (eta_partial (sg, t) N) =
    Rsum_nat (fun k => pow (-1) k * fst (dcyl_point 1 sg t k)) N).
  { intros N. unfold eta_partial, c_sum_from1.
    rewrite (proj1 (c_sum_components _ N)).
    induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
    rewrite IH. f_equal.
    rewrite (proj1 (dcyl_point_components 1 ltac:(lra) sg t k)).
    unfold c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, phase_osc_cos; cbn [fst snd].
    rewrite cval_exp_0_1. replace (S k - 1)%nat with k by lia. reflexivity. }
  assert (Him : forall N,
    snd (eta_partial (sg, t) N) =
    Rsum_nat (fun k => pow (-1) k * snd (dcyl_point 1 sg t k)) N).
  { intros N. unfold eta_partial, c_sum_from1.
    rewrite (proj2 (c_sum_components _ N)).
    induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
    rewrite IH. f_equal.
    rewrite (proj2 (dcyl_point_components 1 ltac:(lra) sg t k)).
    unfold c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_im, phase_osc_sin; cbn [fst snd].
    rewrite cval_exp_0_1. replace (S k - 1)%nat with k by lia. reflexivity. }
  exists (Lr, Li). split; simpl; intros eps Heps.
  - destruct (HLr eps Heps) as [N HN]. exists N. intros n Hn. rewrite Hre. apply HN; exact Hn.
  - destruct (HLi eps Heps) as [N HN]. exists N. intros n Hn. rewrite Him. apply HN; exact Hn.
Qed.

(** Discrete Rebase-Cylinder (`P00M`) & 1D Complex-Word (`N07`) Bridge to `c_exp_cyl`/`c_inv`. *)
Theorem rcyl_is_c_exp_cyl : forall Qr lnB0 Qb lnBb Wr Wt Wb q,
  let u  := rebase_lnB Qb lnBb Wb lnB0 (rc_beta q) *
            (IZR (rc_rho q - Hr Wr) + / 2) / Qr in
  let th := cyl_ang Wt (rc_theta q) in
  rcyl_pair Qr lnB0 Qb lnBb Wr Wt Wb q = c_exp_cyl u th.
Proof.
  intros Qr lnB0 Qb lnBb Wr Wt Wb q u th.
  rewrite rcyl_pair_is_exp_cyl.
  unfold c_exp_cyl, cyl_decode, ccx_re, ccx_im. rewrite cval_exp_0_1. reflexivity.
Qed.

Theorem rcyl_not_recip_is_c_inv : forall Qr lnB0 Qb lnBb Wr Wt Wb q,
  0 < Qr -> (3 <= Wr)%Z -> (2 <= Wt)%Z ->
  is_cyl_code Wr Wt (rc_cyl q) ->
  rcyl_pair Qr lnB0 Qb lnBb Wr Wt Wb (rcyl_not_recip Wr Wt q) =
  c_inv (rcyl_pair Qr lnB0 Qb lnBb Wr Wt Wb q).
Proof.
  intros Qr lnB0 Qb lnBb Wr Wt Wb q HQr HWr HWt Hc.
  destruct (rcyl_not_recip_is_alg_inv Qr lnB0 Qb lnBb HQr Wr Wt Wb HWr HWt q Hc) as [_ Heq].
  exact Heq.
Qed.

Theorem cx_word_is_c_exp_cyl : forall Q lnB Wr Wt w,
  let u  := lnB * (IZR (cx_rho Wt w - Hr Wr) + / 2) / Q in
  let th := cx_ang Wt w in
  cx_word_pair Q lnB Wr Wt w = c_exp_cyl u th.
Proof.
  intros Q lnB Wr Wt w u th.
  rewrite cx_word_pair_is_exp_cyl.
  unfold c_exp_cyl, cyl_decode, ccx_re, ccx_im. rewrite cval_exp_0_1. reflexivity.
Qed.

Theorem cx_word_recip_is_c_inv : forall Q lnB Wr Wt w,
  0 < Q -> (3 <= Wr)%Z -> (2 <= Wt)%Z ->
  is_cx_code Wr Wt w ->
  cx_word_pair Q lnB Wr Wt (cx_recip Wr Wt w) =
  c_inv (cx_word_pair Q lnB Wr Wt w).
Proof.
  intros Q lnB Wr Wt w HQ HWr HWt Hw.
  destruct (cx_word_recip_is_alg_inv Q lnB HQ Wr Wt HWr HWt w Hw) as [_ Heq].
  exact Heq.
Qed.

(** ========================================================================= *)
(** 7. EULER PRODUCT IDENTITY (`1 < Re(s)`) & FULL `Re(s) > 1` NON-VANISHING  *)
(**    Composes P85e_EulerSieve with `zeta_partial` and `euler_partial`.      *)
(** ========================================================================= *)

Definition sieve_partial (ps : list nat) (s : C) (N : nat) : C :=
  c_sum_from1 (fun n => if not_div_by_list ps n then nat_cpow_neg n s else c_zero) N.

Definition euler_denom_prod (ps : list nat) (s : C) : C :=
  fold_right (fun p acc => c_mul (c_sub c_one (nat_cpow_neg p s)) acc) c_one ps.

Lemma sieve_partial_converges : forall ps s,
  1 < fst s ->
  exists L : C, c_lim (sieve_partial ps s) L.
Proof.
  intros ps s Hsg.
  set (a := fun n => if not_div_by_list ps n then c_one else c_zero).
  assert (Ha : forall n, (1 <= n)%nat -> c_abs (a n) <= 1).
  { intros n _. unfold a. destruct (not_div_by_list ps n);
      unfold c_abs, c_norm2, c_one, c_zero; simpl.
    - replace (1 * 1 + 0 * 0) with 1 by ring. rewrite sqrt_1. lra.
    - replace (0 * 0 + 0 * 0) with 0 by ring. rewrite sqrt_0. lra. }
  destruct (dirichlet_converges_re_gt_1 a 1 s ltac:(lra) Ha Hsg) as [L [HL _]].
  assert (Heq : forall N, sieve_partial ps s N = dirichlet_partial a s N).
  { intros N. unfold sieve_partial, dirichlet_partial, c_sum_from1.
    induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
    rewrite IH. f_equal. unfold a.
    destruct (not_div_by_list ps (S k));
      destruct (nat_cpow_neg (S k) s) as [x y];
      unfold c_mul, c_one, c_zero; simpl; f_equal; ring. }
  exists L. destruct HL as [Hr Hi]. split; intros eps Heps.
  - destruct (Hr eps Heps) as [N HN]. exists N. intros n Hn. rewrite Heq. apply HN; exact Hn.
  - destruct (Hi eps Heps) as [N HN]. exists N. intros n Hn. rewrite Heq. apply HN; exact Hn.
Qed.

Lemma c_sum_split : forall f a b,
  c_sum f (a + b)%nat = c_add (c_sum f a) (c_sum (fun k => f (a + k)%nat) b).
Proof.
  intros f a. induction b as [| k IH].
  - rewrite Nat.add_0_r. cbn [c_sum].
    destruct (c_sum f a) as [x y]; unfold c_add, c_zero; simpl; f_equal; ring.
  - replace (a + S k)%nat with (S (a + k)) by lia. cbn [c_sum].
    rewrite IH.
    destruct (c_sum f a) as [x1 y1], (c_sum (fun k0 => f (a + k0)%nat) k) as [x2 y2],
             (f (a + k)%nat) as [x3 y3].
    unfold c_add; simpl; f_equal; ring.
Qed.

Lemma c_sum_sub : forall f g N,
  c_sub (c_sum f N) (c_sum g N) = c_sum (fun k => c_sub (f k) (g k)) N.
Proof.
  intros f g. induction N as [| k IH]; cbn [c_sum].
  - unfold c_sub, c_zero; simpl; f_equal; ring.
  - rewrite <- IH.
    destruct (c_sum f k) as [a b], (c_sum g k) as [c d], (f k) as [e h], (g k) as [u v].
    unfold c_sub, c_add; simpl; f_equal; ring.
Qed.

Lemma c_sum_zero : forall f N,
  (forall k, (k < N)%nat -> f k = c_zero) ->
  c_sum f N = c_zero.
Proof.
  intros f. induction N as [| k IH]; intros Hf; cbn [c_sum]; [reflexivity |].
  rewrite IH by (intros j Hj; apply Hf; lia).
  rewrite Hf by lia. unfold c_add, c_zero; simpl; f_equal; ring.
Qed.

(** Exact 1-prime finite Euler sieve step:
    `sieve(ps, p*N) - sieve(p::ps, p*N) = p^(-s) * sieve(ps, N)`. *)
Lemma sieve_partial_step : forall p ps s N,
  is_prime_natb p = true ->
  PrimeDescList ps ->
  (forall q, In q ps -> (q < p)%nat) ->
  c_sub (sieve_partial ps s (p * N)%nat) (sieve_partial (p :: ps) s (p * N)%nat) =
  c_mul (nat_cpow_neg p s) (sieve_partial ps s N).
Proof.
  intros p ps s N Hp Hps Hlt.
  assert (Hp2 : (2 <= p)%nat).
  { apply is_prime_natb_iff_Zprime in Hp. pose proof (Z.prime_ge_2 _ Hp). lia. }
  unfold sieve_partial, c_sum_from1.
  induction N as [| k IH].
  - rewrite Nat.mul_0_r. cbn [c_sum].
    destruct (nat_cpow_neg p s) as [x y]; unfold c_sub, c_mul, c_zero; simpl; f_equal; ring.
  - replace (p * S k)%nat with (p * k + p)%nat by lia.
    rewrite !c_sum_split.
    set (d := fun j =>
      c_sub (if not_div_by_list ps (S j) then nat_cpow_neg (S j) s else c_zero)
            (if not_div_by_list (p :: ps) (S j) then nat_cpow_neg (S j) s else c_zero)).
    assert (Hblk : c_sub (c_sum (fun j => if not_div_by_list ps (S (p * k + j))
                                          then nat_cpow_neg (S (p * k + j)) s else c_zero) p)
                         (c_sum (fun j => if not_div_by_list (p :: ps) (S (p * k + j))
                                          then nat_cpow_neg (S (p * k + j)) s else c_zero) p) =
                   c_mul (nat_cpow_neg p s)
                         (if not_div_by_list ps (S k) then nat_cpow_neg (S k) s else c_zero)).
    { rewrite c_sum_sub.
      replace p with (S (p - 1))%nat at 1 by lia.
      cbn [c_sum].
      assert (Hpref : c_sum (fun j =>
        c_sub (if not_div_by_list ps (S (p * k + j)) then nat_cpow_neg (S (p * k + j)) s else c_zero)
              (if not_div_by_list (p :: ps) (S (p * k + j)) then nat_cpow_neg (S (p * k + j)) s else c_zero))
        (p - 1)%nat = c_zero).
      { apply c_sum_zero. intros j Hj.
        cbn [not_div_by_list].
        assert (Hmod : (S (p * k + j) mod p <> 0)%nat).
        { replace (S (p * k + j)) with ((S j) + k * p)%nat by lia.
          rewrite Nat.Div0.mod_add, Nat.mod_small by lia. lia. }
        rewrite (proj2 (Nat.eqb_neq _ _) Hmod). cbn [negb andb].
        destruct (not_div_by_list ps (S (p * k + j)));
          [destruct (nat_cpow_neg (S (p * k + j)) s) as [x y] |];
          unfold c_sub, c_zero; simpl; f_equal; ring. }
      rewrite Hpref.
      replace (S (p * k + (p - 1)))%nat with (p * S k)%nat by lia.
      cbn [not_div_by_list].
      assert (Hmod0 : ((p * S k) mod p = 0)%nat)
        by (rewrite Nat.mul_comm; apply Nat.Div0.mod_mul).
      rewrite (proj2 (Nat.eqb_eq _ _) Hmod0). cbn [negb andb].
      rewrite (not_div_by_list_mul_prime p ps (S k) Hp Hps Hlt).
      destruct (not_div_by_list ps (S k)).
      - rewrite (nat_cpow_neg_mul p (S k) s ltac:(lia) ltac:(lia)).
        destruct (c_mul (nat_cpow_neg p s) (nat_cpow_neg (S k) s)) as [x y];
          unfold c_add, c_sub, c_zero; simpl; f_equal; ring.
      - destruct (nat_cpow_neg p s) as [x y];
          unfold c_add, c_sub, c_mul, c_zero; simpl; f_equal; ring. }
    cbn [c_sum].
    assert (Hdist : forall a b c d : C,
      c_sub (c_add a b) (c_add c d) = c_add (c_sub a c) (c_sub b d)).
    { intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold c_add, c_sub; simpl; f_equal; ring. }
    rewrite Hdist, IH, Hblk.
    destruct (nat_cpow_neg p s) as [p1 p2],
             (c_sum (fun k0 => if not_div_by_list ps (S k0) then nat_cpow_neg (S k0) s else c_zero) k) as [s1 s2],
             (if not_div_by_list ps (S k) then nat_cpow_neg (S k) s else c_zero) as [t1 t2].
    unfold c_add, c_mul; simpl; f_equal; ring.
Qed.

Lemma euler_partial_mul_denom : forall ps s,
  PrimeDescList ps ->
  1 < fst s ->
  c_mul (euler_partial ps s) (euler_denom_prod ps s) = c_one.
Proof.
  intros ps s Hps Hsg. induction Hps as [| p rest Hp _ _ IH]; simpl.
  - unfold c_mul, c_one; simpl; f_equal; ring.
  - assert (Hp' : is_prime_nat p) by (apply is_prime_natb_iff_Zprime; exact Hp).
    assert (Hnz' : c_sub c_one (nat_cpow_neg p s) <> c_zero)
      by (destruct (euler_factor_geometric_converges p s Hp' ltac:(lra)) as (_ & Hnz & _ & _); exact Hnz).
    assert (Hrearr : forall a b c d : C,
      c_mul (c_mul a b) (c_mul c d) = c_mul (c_mul c a) (c_mul b d)).
    { intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold c_mul; simpl; f_equal; ring. }
    rewrite Hrearr, IH. unfold euler_factor.
    rewrite c_mul_inv_r by exact Hnz'.
    unfold c_mul, c_one; simpl; f_equal; ring.
Qed.

Lemma sieve_limit_eq_denom_mul_zeta : forall ps s Z L,
  PrimeDescList ps ->
  1 < fst s ->
  c_lim (zeta_partial s) Z ->
  c_lim (sieve_partial ps s) L ->
  L = c_mul (euler_denom_prod ps s) Z.
Proof.
  intros ps s Z. induction ps as [| p rest IH]; intros L Hps Hsg HZ HL.
  - assert (Heq : forall N, sieve_partial [] s N = zeta_partial s N).
    { intros N. unfold sieve_partial, zeta_partial, c_sum_from1.
      induction N as [| k IHk]; cbn [c_sum]; [reflexivity | rewrite IHk; reflexivity]. }
    destruct HZ as [Hzr Hzi], HL as [Hlr Hli], Z as [zr zi], L as [lr li]; simpl in *.
    assert (Hzr' : Un_cv (fun n => fst (sieve_partial [] s n)) zr).
    { intros eps Heps. destruct (Hzr eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite Heq. apply HN; exact Hn. }
    assert (Hzi' : Un_cv (fun n => snd (sieve_partial [] s n)) zi).
    { intros eps Heps. destruct (Hzi eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite Heq. apply HN; exact Hn. }
    pose proof (UL_sequence _ _ _ Hlr Hzr') as Er.
    pose proof (UL_sequence _ _ _ Hli Hzi') as Ei.
    cbn [euler_denom_prod fold_right]. unfold c_mul, c_one; simpl; f_equal; lra.
  - inversion Hps as [| ? ? Hp Hlt Hrest]; subst.
    assert (Hp2 : (2 <= p)%nat).
    { apply is_prime_natb_iff_Zprime in Hp. pose proof (Z.prime_ge_2 _ Hp). lia. }
    destruct (sieve_partial_converges rest s Hsg) as [L0 HL0].
    pose proof (IH L0 Hrest Hsg HZ HL0) as HL0_eq.
    destruct HL as [Hlr Hli], HL0 as [Hl0r Hl0i].
    destruct L as [lr li], L0 as [l0r l0i], (nat_cpow_neg p s) as [pr pi] eqn:Ep; simpl in *.
    assert (Hsub_r : Un_cv (fun N => fst (sieve_partial rest s (p * N)%nat) -
                                     fst (sieve_partial (p :: rest) s (p * N)%nat))
                           (l0r - lr)).
    { apply CV_minus; intros eps Heps.
      - destruct (Hl0r eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia.
      - destruct (Hlr eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia. }
    assert (Hsub_i : Un_cv (fun N => snd (sieve_partial rest s (p * N)%nat) -
                                     snd (sieve_partial (p :: rest) s (p * N)%nat))
                           (l0i - li)).
    { apply CV_minus; intros eps Heps.
      - destruct (Hl0i eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia.
      - destruct (Hli eps Heps) as [M HM]. exists M. intros n Hn. apply HM; nia. }
    assert (Hcv_c : forall c : R, Un_cv (fun _ => c) c).
    { intros c eps Heps. exists 0%nat. intros _ _. unfold R_dist.
      rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. exact Heps. }
    assert (Hmul_r : Un_cv (fun N => fst (c_mul (pr, pi) (sieve_partial rest s N)))
                           (pr * l0r - pi * l0i)).
    { unfold c_mul; simpl. apply CV_minus; [apply CV_mult; [apply Hcv_c | exact Hl0r]
                                           | apply CV_mult; [apply Hcv_c | exact Hl0i]]. }
    assert (Hmul_i : Un_cv (fun N => snd (c_mul (pr, pi) (sieve_partial rest s N)))
                           (pr * l0i + pi * l0r)).
    { unfold c_mul; simpl. apply CV_plus; [apply CV_mult; [apply Hcv_c | exact Hl0i]
                                          | apply CV_mult; [apply Hcv_c | exact Hl0r]]. }
    assert (Hmul_r' : Un_cv (fun N => fst (sieve_partial rest s (p * N)%nat) -
                                      fst (sieve_partial (p :: rest) s (p * N)%nat))
                            (pr * l0r - pi * l0i)).
    { intros eps Heps. destruct (Hmul_r eps Heps) as [M HM]. exists M. intros n Hn.
      pose proof (sieve_partial_step p rest s n Hp Hrest Hlt) as Hst.
      rewrite Ep in Hst.
      change (fst (sieve_partial rest s (p * n)%nat) - fst (sieve_partial (p :: rest) s (p * n)%nat))
        with (fst (c_sub (sieve_partial rest s (p * n)%nat) (sieve_partial (p :: rest) s (p * n)%nat))).
      rewrite Hst. apply HM; exact Hn. }
    assert (Hmul_i' : Un_cv (fun N => snd (sieve_partial rest s (p * N)%nat) -
                                      snd (sieve_partial (p :: rest) s (p * N)%nat))
                            (pr * l0i + pi * l0r)).
    { intros eps Heps. destruct (Hmul_i eps Heps) as [M HM]. exists M. intros n Hn.
      pose proof (sieve_partial_step p rest s n Hp Hrest Hlt) as Hst.
      rewrite Ep in Hst.
      change (snd (sieve_partial rest s (p * n)%nat) - snd (sieve_partial (p :: rest) s (p * n)%nat))
        with (snd (c_sub (sieve_partial rest s (p * n)%nat) (sieve_partial (p :: rest) s (p * n)%nat))).
      rewrite Hst. apply HM; exact Hn. }
    pose proof (UL_sequence _ _ _ Hsub_r Hmul_r') as Er.
    pose proof (UL_sequence _ _ _ Hsub_i Hmul_i') as Ei.
    cbn [euler_denom_prod fold_right]. rewrite Ep.
    assert (HL_step : (lr, li) = c_mul (c_sub c_one (pr, pi)) (l0r, l0i)).
    { unfold c_mul, c_sub, c_one; simpl. f_equal; lra. }
    rewrite HL_step, HL0_eq.
    destruct (c_sub c_one (pr, pi)) as [a1 a2], (euler_denom_prod rest s) as [b1 b2], Z as [z1 z2].
    unfold c_mul; simpl; f_equal; ring.
Qed.

Lemma sieve_primes_up_to_diff_bound : forall s La P,
  1 < fst s ->
  Un_cv (Rsum_nat (radial_decay (fst s))) La ->
  (1 <= P)%nat ->
  forall L, c_lim (sieve_partial (primes_up_to P) s) L ->
  c_abs (c_sub L c_one) <= La - Rsum_nat (radial_decay (fst s)) P.
Proof.
  intros s La P Hsg HLa HP L HL.
  assert (Hfin : forall N, (P <= N)%nat ->
    c_abs (c_sub (sieve_partial (primes_up_to P) s N) c_one) <=
      La - Rsum_nat (radial_decay (fst s)) P).
  { intros N HPN.
    apply Rle_trans with (Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) P);
      [| apply Rsum_nat_tail_le_limit; [apply radial_decay_nonneg | exact HLa | exact HPN]].
    induction N as [| k IH].
    - lia.
    - destruct (le_lt_dec P k) as [Hle | Hgt].
      + specialize (IH Hle). unfold sieve_partial, c_sum_from1 in *.
        cbn [c_sum Rsum_nat].
        set (Sk := c_sum (fun j => if not_div_by_list (primes_up_to P) (S j)
                                   then nat_cpow_neg (S j) s else c_zero) k).
        set (tk := if not_div_by_list (primes_up_to P) (S k)
                   then nat_cpow_neg (S k) s else c_zero).
        replace (c_sub (c_add Sk tk) c_one) with (c_add (c_sub Sk c_one) tk)
          by (destruct Sk as [a b], tk as [c d]; unfold c_add, c_sub, c_one; simpl; f_equal; ring).
        apply Rle_trans with (c_abs (c_sub Sk c_one) + c_abs tk); [apply c_abs_triang |].
        assert (Htk : c_abs tk <= radial_decay (fst s) k).
        { unfold tk. destruct (not_div_by_list (primes_up_to P) (S k)).
          - rewrite nat_cpow_neg_abs. unfold radial_decay. lra.
          - unfold c_abs, c_norm2, c_zero; simpl.
            replace (0 * 0 + 0 * 0) with 0 by ring. rewrite sqrt_0.
            apply radial_decay_nonneg. }
        fold Sk in IH. lra.
      + assert (Hk : S k = P) by lia. subst P.
        assert (Heq1 : sieve_partial (primes_up_to (S k)) s (S k) = c_one).
        { unfold sieve_partial, c_sum_from1.
          transitivity (c_sum (fun j => if not_div_by_list (primes_up_to (S k)) (S j)
                                        then nat_cpow_neg (S j) s else c_zero) (1 + k)%nat);
            [reflexivity | rewrite c_sum_split].
          assert (Htail0 : c_sum (fun j => if not_div_by_list (primes_up_to (S k)) (S (1 + j))
                                           then nat_cpow_neg (S (1 + j)) s else c_zero) k = c_zero).
          { apply c_sum_zero. intros j Hj.
            rewrite not_div_by_list_primes_up_to_false by lia. reflexivity. }
          rewrite Htail0. cbn [c_sum].
          rewrite (not_div_by_list_1 _ (primes_up_to_PrimeDescList (S k))), nat_cpow_neg_one.
          unfold c_add, c_one, c_zero; simpl; f_equal; ring. }
        rewrite Heq1. unfold c_abs, c_norm2, c_sub, c_one; simpl.
        replace ((1 - 1) * (1 - 1) + (0 - 0) * (0 - 0)) with 0 by ring.
        rewrite sqrt_0. lra. }
  (* Pass `N -> infty` to get the bound on the limit `L`. *)
  set (B := La - Rsum_nat (radial_decay (fst s)) P).
  destruct (Rle_lt_dec (c_abs (c_sub L c_one)) B) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  set (eps := (c_abs (c_sub L c_one) - B) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct HL as [Hlr Hli].
  destruct (Hlr (eps / 2) ltac:(lra)) as [N1 HN1].
  destruct (Hli (eps / 2) ltac:(lra)) as [N2 HN2].
  set (N := Nat.max P (Nat.max N1 N2)).
  pose proof (Hfin N ltac:(unfold N; lia)) as HBN.
  pose proof (HN1 N ltac:(unfold N; lia)) as H1.
  pose proof (HN2 N ltac:(unfold N; lia)) as H2.
  unfold R_dist in H1, H2.
  assert (Hdiff : c_abs (c_sub L (sieve_partial (primes_up_to P) s N)) < eps).
  { set (dr := fst L - fst (sieve_partial (primes_up_to P) s N)).
    set (di := snd L - snd (sieve_partial (primes_up_to P) s N)).
    assert (Hdr : Rabs dr < eps / 2) by (unfold dr; rewrite Rabs_minus_sym; exact H1).
    assert (Hdi : Rabs di < eps / 2) by (unfold di; rewrite Rabs_minus_sym; exact H2).
    apply Rle_lt_trans with (Rabs dr + Rabs di); [| lra].
    unfold c_abs, c_norm2, c_sub; cbn [fst snd]. fold dr di.
    apply Rle_trans with (sqrt ((Rabs dr + Rabs di) * (Rabs dr + Rabs di))).
    - apply sqrt_le_1_alt.
      unfold Rabs; destruct (Rcase_abs dr), (Rcase_abs di); nra.
    - rewrite sqrt_square by (pose proof (Rabs_pos dr); pose proof (Rabs_pos di); lra). lra. }
  assert (Htri : c_abs (c_sub L c_one) <=
                 c_abs (c_sub L (sieve_partial (primes_up_to P) s N)) +
                 c_abs (c_sub (sieve_partial (primes_up_to P) s N) c_one)).
  { replace (c_sub L c_one)
      with (c_add (c_sub L (sieve_partial (primes_up_to P) s N))
                  (c_sub (sieve_partial (primes_up_to P) s N) c_one))
      by (destruct L as [l1 l2], (sieve_partial (primes_up_to P) s N) as [s1 s2];
          unfold c_add, c_sub, c_one; simpl; f_equal; ring).
    apply c_abs_triang. }
  unfold eps, B in *. lra.
Qed.

(** Bonus corollary: `zeta(s) <> 0` for ALL `1 < Re(s)` (extending `2 <= Re(s)`). *)
Theorem zeta_nonzero_re_gt_1 : forall s Z,
  1 < fst s ->
  c_lim (zeta_partial s) Z ->
  ~ c_is_zero Z.
Proof.
  intros s Z Hsg HZ H0.
  destruct (pseries_converges_gt_1 (fst s) Hsg) as [La HLa].
  pose proof (Rsum_nat_tail_cv_0 _ La (radial_decay_nonneg (fst s)) HLa) as Htail.
  destruct (Htail (1 / 2) ltac:(lra)) as [N HN].
  set (P := Nat.max 1 N).
  destruct (sieve_partial_converges (primes_up_to P) s Hsg) as [L HL].
  pose proof (sieve_limit_eq_denom_mul_zeta (primes_up_to P) s Z L
                (primes_up_to_PrimeDescList P) Hsg HZ HL) as HL_eq.
  unfold c_is_zero in H0. subst Z.
  assert (HL0 : L = c_zero).
  { rewrite HL_eq. destruct (euler_denom_prod (primes_up_to P) s) as [a b];
      unfold c_mul, c_zero; simpl; f_equal; ring. }
  pose proof (sieve_primes_up_to_diff_bound s La P Hsg HLa ltac:(unfold P; lia) L HL) as Hbd.
  rewrite HL0 in Hbd.
  assert (Hone : c_abs (c_sub c_zero c_one) = 1).
  { unfold c_abs, c_norm2, c_sub, c_zero, c_one; simpl.
    replace ((0 - 1) * (0 - 1) + (0 - 0) * (0 - 0)) with 1 by ring. apply sqrt_1. }
  pose proof (HN P ltac:(unfold P; lia)) as HNP.
  unfold R_dist in HNP. rewrite Rminus_0_r in HNP.
  apply Rabs_def2 in HNP. lra.
Qed.

(** ROW 6: THE EULER PRODUCT IDENTITY FOR ALL `1 < Re(s)`:
    `lim_{P -> infty} prod_{p <= P} (1 - p^(-s))^(-1) = zeta(s)`. *)
Theorem euler_product_converges_to_zeta : forall s Z,
  1 < fst s ->
  c_lim (zeta_partial s) Z ->
  c_lim (fun P => euler_partial (primes_up_to P) s) Z.
Proof.
  intros s Z Hsg HZ.
  destruct (pseries_converges_gt_1 (fst s) Hsg) as [La HLa].
  pose proof (Rsum_nat_tail_cv_0 _ La (radial_decay_nonneg (fst s)) HLa) as Htail.
  assert (Hstep : forall P, (1 <= P)%nat ->
    let D := c_mul (euler_denom_prod (primes_up_to P) s) Z in
    c_abs (c_sub D c_one) <= La - Rsum_nat (radial_decay (fst s)) P /\
    c_mul (euler_partial (primes_up_to P) s) D = Z).
  { intros P HP D.
    destruct (sieve_partial_converges (primes_up_to P) s Hsg) as [L HL].
    pose proof (sieve_limit_eq_denom_mul_zeta (primes_up_to P) s Z L
                  (primes_up_to_PrimeDescList P) Hsg HZ HL) as HL_eq.
    split.
    - unfold D. rewrite <- HL_eq.
      exact (sieve_primes_up_to_diff_bound s La P Hsg HLa HP L HL).
    - unfold D.
      replace (c_mul (euler_partial (primes_up_to P) s)
                     (c_mul (euler_denom_prod (primes_up_to P) s) Z))
        with (c_mul (c_mul (euler_partial (primes_up_to P) s)
                           (euler_denom_prod (primes_up_to P) s)) Z)
        by (destruct (euler_partial (primes_up_to P) s) as [a1 a2],
                     (euler_denom_prod (primes_up_to P) s) as [b1 b2], Z as [z1 z2];
            unfold c_mul; simpl; f_equal; ring).
      rewrite (euler_partial_mul_denom _ s (primes_up_to_PrimeDescList P) Hsg).
      destruct Z as [z1 z2]; unfold c_mul, c_one; simpl; f_equal; ring. }
  assert (Hmain : forall eps, 0 < eps ->
    exists N : nat, forall P, (N <= P)%nat ->
      c_abs (c_sub (euler_partial (primes_up_to P) s) Z) < eps).
  { intros eps Heps.
    set (delta := Rmin (1 / 2) (eps / (2 * (c_abs Z + 1)))).
    assert (Hdelta : 0 < delta).
    { unfold delta. apply Rmin_pos; [lra |].
      apply Rdiv_lt_0_compat; [exact Heps | pose proof (c_abs_nonneg Z); lra]. }
    destruct (Htail delta Hdelta) as [N HN].
    exists (Nat.max 1 N). intros P HP.
    destruct (Hstep P ltac:(lia)) as [Hbd Hmul].
    set (D := c_mul (euler_denom_prod (primes_up_to P) s) Z) in *.
    pose proof (HN P ltac:(lia)) as HNP.
    unfold R_dist in HNP. rewrite Rminus_0_r in HNP.
    apply Rabs_def2 in HNP.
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
    assert (Hrel : c_mul (c_sub (euler_partial (primes_up_to P) s) Z) D =
                   c_mul Z (c_sub c_one D)).
    { replace (c_mul (c_sub (euler_partial (primes_up_to P) s) Z) D)
        with (c_sub (c_mul (euler_partial (primes_up_to P) s) D) (c_mul Z D))
        by (destruct (euler_partial (primes_up_to P) s) as [e1 e2], Z as [z1 z2], D as [d1 d2];
            unfold c_mul, c_sub; simpl; f_equal; ring).
      rewrite Hmul.
      destruct Z as [z1 z2], D as [d1 d2]; unfold c_mul, c_sub, c_one; simpl; f_equal; ring. }
    assert (Habs_eq : c_abs (c_sub (euler_partial (primes_up_to P) s) Z) * c_abs D =
                      c_abs Z * c_abs (c_sub D c_one)).
    { rewrite <- c_abs_mul, Hrel, c_abs_mul.
      replace (c_abs (c_sub c_one D)) with (c_abs (c_sub D c_one))
        by (destruct D as [d1 d2]; unfold c_abs, c_norm2, c_sub, c_one; simpl; f_equal; ring).
      reflexivity. }
    assert (Hd2 : delta <= eps / (2 * (c_abs Z + 1))) by (unfold delta; apply Rmin_r).
    pose proof (c_abs_nonneg Z) as HZ0.
    pose proof (c_abs_nonneg (c_sub (euler_partial (primes_up_to P) s) Z)) as HE0.
    assert (Hrhs : c_abs Z * c_abs (c_sub D c_one) < eps / 2).
    { apply Rle_lt_trans with (c_abs Z * delta); [|].
      - destruct HZ0 as [Hpos | <-]; [left; nra | lra].
      - apply Rle_lt_trans with (c_abs Z * (eps / (2 * (c_abs Z + 1)))); [nra |].
        unfold Rdiv.
        assert (Hinv : 0 < / (2 * (c_abs Z + 1))) by (apply Rinv_0_lt_compat; lra).
        assert (Hkey : c_abs Z * (eps * / (2 * (c_abs Z + 1))) < eps * / 2).
        { apply Rmult_lt_reg_r with (2 * (c_abs Z + 1)); [lra |].
          replace (c_abs Z * (eps * / (2 * (c_abs Z + 1))) * (2 * (c_abs Z + 1)))
            with (c_abs Z * eps * (/ (2 * (c_abs Z + 1)) * (2 * (c_abs Z + 1)))) by ring.
          rewrite Rinv_l by lra.
          replace (eps * / 2 * (2 * (c_abs Z + 1))) with (eps * (c_abs Z + 1)) by (field; lra).
          nra. }
        exact Hkey. }
    nra. }
  split; intros eps Heps; destruct (Hmain eps Heps) as [N HN]; exists N; intros P HP;
    specialize (HN P HP); unfold R_dist.
  - apply Rle_lt_trans with (c_abs (c_sub (euler_partial (primes_up_to P) s) Z));
      [exact (proj1 (c_abs_components (c_sub (euler_partial (primes_up_to P) s) Z))) | exact HN].
  - apply Rle_lt_trans with (c_abs (c_sub (euler_partial (primes_up_to P) s) Z));
      [exact (proj1 (proj2 (c_abs_components (c_sub (euler_partial (primes_up_to P) s) Z)))) | exact HN].
Qed.
