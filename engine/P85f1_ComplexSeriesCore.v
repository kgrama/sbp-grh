(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85f1_ComplexSeriesCore.v — Complex Exponents n^(-s), Complex/Polar Sums,
    Primality, Euler Factors & Real-Axis Eta Non-Vanishing (Sections 1-5 of P85f).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Znumtheory Lia Reals Lra Rseries SeqProp List.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N02_RadialLogLine N03_PhaseCircleLine
                        N05_ContinuousLine N06_RebaseLine N07_ComplexLine
                        P00J_PolarMirrorCylinder
                        P00N_CompositeHyperplane P00P_SbpLogHeights
                        P00Q_DecayOscillationCylinder.
From SBP Require Export P00R_CylinderEquivalence.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPLEX ALGEBRA & COMPLEX EXPONENTS n^(-s) ON THE SBP CYLINDER         *)
(**    (Core C, c_mul, c_pow, c_exp_cyl, nat_cpow_neg lowered to P00R.)       *)
(** ========================================================================= *)

Theorem nat_cpow_neg_add_exp : forall n s1 s2,
  nat_cpow_neg n (c_add s1 s2) = c_mul (nat_cpow_neg n s1) (nat_cpow_neg n s2).
Proof.
  intros n [sg1 t1] [sg2 t2]. unfold nat_cpow_neg, c_add; simpl.
  replace (- (sg1 + sg2) * ln (INR n))
    with (cline_add 0 (- sg1 * ln (INR n)) (- sg2 * ln (INR n)))
    by (unfold cline_add; ring).
  replace (- (t1 + t2) * ln (INR n))
    with (- t1 * ln (INR n) + - t2 * ln (INR n)) by ring.
  apply c_exp_cyl_add.
Qed.

Theorem nat_cpow_neg_conj : forall n s,
  c_conj (nat_cpow_neg n s) = nat_cpow_neg n (c_conj s).
Proof.
  intros n [sg t]. unfold nat_cpow_neg, c_conj, c_exp_cyl, cyl_decode, ccx_re, ccx_im; simpl.
  replace (- - t * ln (INR n)) with (- (- t * ln (INR n))) by ring.
  rewrite cos_neg, sin_neg. f_equal; ring.
Qed.

Theorem nat_cpow_neg_abs : forall n s,
  c_abs (nat_cpow_neg n s) = exp (- fst s * ln (INR n)).
Proof.
  intros n s. unfold nat_cpow_neg. apply c_exp_cyl_abs.
Qed.

(** Reflection across the virtual critical line `sigma |-> 1 - sigma` (`N05.u_not_sign`): *)
Theorem nat_cpow_neg_mirror : forall n sg t,
  (1 <= n)%nat ->
  c_abs (nat_cpow_neg n (u_not_sign sg, t)) = / (INR n * c_abs (nat_cpow_neg n (sg, t))).
Proof.
  intros n sg t Hn.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  rewrite !nat_cpow_neg_abs; simpl.
  unfold u_not_sign.
  replace (- (1 - sg) * ln (INR n)) with (- ln (INR n) + - (- sg * ln (INR n))) by ring.
  rewrite exp_plus, !exp_Ropp, exp_ln by exact HnR.
  pose proof (exp_pos (- sg * ln (INR n))). field. split; lra.
Qed.

(** ========================================================================= *)
(** 2. N-TERM COMPLEX/POLAR SUMS & ZERO PREDICATE                             *)
(** ========================================================================= *)

Fixpoint c_sum (f : nat -> C) (N : nat) : C :=
  match N with
  | O => c_zero
  | S k => c_add (c_sum f k) (f k)
  end.

(** 1-indexed partial sum `f 1 + f 2 + ... + f N`. *)
Definition c_sum_from1 (f : nat -> C) (N : nat) : C :=
  c_sum (fun k => f (S k)) N.

Definition c_is_zero (z : C) : Prop := z = c_zero.

Theorem c_is_zero_iff_norm : forall z,
  (c_is_zero z <-> c_norm2 z = 0) /\
  (c_is_zero z <-> c_abs z = 0).
Proof.
  intros [a b]. unfold c_is_zero, c_zero, c_abs, c_norm2; simpl.
  split; split; intros H.
  - inversion H; ring.
  - assert (Ha : a = 0) by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; nra).
    assert (Hb : b = 0) by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; nra).
    f_equal; assumption.
  - inversion H. replace (0 * 0 + 0 * 0) with 0 by ring. apply sqrt_0.
  - assert (H0 : a * a + b * b = 0).
    { rewrite <- (sqrt_sqrt (a * a + b * b)) by nra. rewrite H. ring. }
    assert (Ha : a = 0) by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; nra).
    assert (Hb : b = 0) by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; nra).
    f_equal; assumption.
Qed.

Lemma c_sum_components : forall f N,
  fst (c_sum f N) = Rsum_nat (fun k => fst (f k)) N /\
  snd (c_sum f N) = Rsum_nat (fun k => snd (f k)) N.
Proof.
  intros f. induction N as [| k [IH1 IH2]]; simpl; [split; reflexivity |].
  unfold c_add; simpl. rewrite IH1, IH2. split; reflexivity.
Qed.

(** N-term polar-form zero predicate: vanishes iff both cosine and sine sums vanish. *)
Theorem polar_sum_is_zero_iff : forall r t N,
  c_is_zero (c_sum (fun k => c_exp_cyl (r k) (t k)) N) <->
    Rsum_nat (fun k => exp (r k) * cos (t k)) N = 0 /\
    Rsum_nat (fun k => exp (r k) * sin (t k)) N = 0.
Proof.
  intros r t N.
  destruct (c_sum_components (fun k => c_exp_cyl (r k) (t k)) N) as [Hre Him].
  assert (Hre' : Rsum_nat (fun k => fst (c_exp_cyl (r k) (t k))) N =
                 Rsum_nat (fun k => exp (r k) * cos (t k)) N).
  { clear Hre Him. induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity | rewrite IH; unfold c_exp_cyl, cyl_decode, ccx_re, cval_exp; cbn [fst]; replace ((r k - 0) / 1) with (r k) by field; reflexivity]. }
  assert (Him' : Rsum_nat (fun k => snd (c_exp_cyl (r k) (t k))) N =
                 Rsum_nat (fun k => exp (r k) * sin (t k)) N).
  { clear Hre Him Hre'. induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity | rewrite IH; unfold c_exp_cyl, cyl_decode, ccx_im, cval_exp; cbn [snd]; replace ((r k - 0) / 1) with (r k) by field; reflexivity]. }
  unfold c_is_zero, c_zero.
  destruct (c_sum (fun k => c_exp_cyl (r k) (t k)) N) as [a b] eqn:Es; simpl in *.
  rewrite Hre' in Hre. rewrite Him' in Him.
  split; intros H; [inversion H; subst; split; lra | destruct H as [H1 H2]; f_equal; lra].
Qed.

(** Exact 2-term antipodal polar cancellation on the SBP cylinder. *)
Theorem polar_antipodal_cancels : forall r t,
  c_is_zero (c_add (c_exp_cyl r t) (c_exp_cyl r (t + PI))).
Proof.
  intros r t. unfold c_is_zero, c_zero, c_add, c_exp_cyl, cyl_decode, ccx_re, ccx_im; simpl.
  rewrite cos_plus, sin_plus, cos_PI, sin_PI. f_equal; ring.
Qed.

(** Exact 4-term quadrature polar cancellation on the SBP cylinder. *)
Theorem polar_quadrature_cancels : forall r t,
  c_is_zero (c_add (c_add (c_exp_cyl r t) (c_exp_cyl r (t + PI / 2)))
                   (c_add (c_exp_cyl r (t + PI)) (c_exp_cyl r (t + 3 * PI / 2)))).
Proof.
  intros r t. unfold c_is_zero, c_zero, c_add, c_exp_cyl, cyl_decode, ccx_re, ccx_im; simpl.
  replace (t + 3 * PI / 2) with ((t + PI / 2) + PI) by lra.
  rewrite !cos_plus, !sin_plus, cos_PI, sin_PI. f_equal; ring.
Qed.

Theorem c_sum_triangle : forall f N,
  c_abs (c_sum f N) <= Rsum_nat (fun k => c_abs (f k)) N.
Proof.
  intros f. induction N as [| k IH]; simpl.
  - unfold c_abs, c_norm2, c_zero; simpl.
    replace (0 * 0 + 0 * 0) with 0 by ring. rewrite sqrt_0. lra.
  - apply Rle_trans with (c_abs (c_sum f k) + c_abs (f k)); [apply c_abs_triang | lra].
Qed.

(** ========================================================================= *)
(** 3. LIMITS, INFINITE SERIES, DIRICHLET SERIES & ZETA CONVERGENCE           *)
(** ========================================================================= *)

Definition c_lim (u : nat -> C) (L : C) : Prop :=
  Un_cv (fun n => fst (u n)) (fst L) /\
  Un_cv (fun n => snd (u n)) (snd L).

Lemma c_lim_unique : forall u L1 L2,
  c_lim u L1 -> c_lim u L2 -> L1 = L2.
Proof.
  intros u [a1 b1] [a2 b2] [Hr1 Hi1] [Hr2 Hi2]; cbn [fst snd] in *.
  f_equal; eapply UL_sequence; eassumption.
Qed.

Lemma c_lim_const : forall L : C,
  c_lim (fun _ => L) L.
Proof.
  intros [a b]; split; cbn [fst snd]; intros eps Heps; exists 0%nat; intros _ _;
    unfold R_dist; rewrite Rminus_diag, Rabs_R0; exact Heps.
Qed.

Lemma c_lim_add : forall u v Lu Lv,
  c_lim u Lu -> c_lim v Lv ->
  c_lim (fun n => c_add (u n) (v n)) (c_add Lu Lv).
Proof.
  intros u v [ar ai] [br bi] [Hur Hui] [Hvr Hvi]; split; cbn [fst snd] in *;
    [apply CV_plus; assumption | apply CV_plus; assumption].
Qed.

Lemma c_lim_sub : forall u v Lu Lv,
  c_lim u Lu -> c_lim v Lv ->
  c_lim (fun n => c_sub (u n) (v n)) (c_sub Lu Lv).
Proof.
  intros u v [ar ai] [br bi] [Hur Hui] [Hvr Hvi]; split; cbn [fst snd] in *;
    [apply CV_minus; assumption | apply CV_minus; assumption].
Qed.

Definition c_infinite_sum (f : nat -> C) (L : C) : Prop :=
  c_lim (fun N => c_sum f (S N)) L.

Definition dirichlet_partial (a : nat -> C) (s : C) (N : nat) : C :=
  c_sum_from1 (fun n => c_mul (a n) (nat_cpow_neg n s)) N.

Definition zeta_partial (s : C) (N : nat) : C :=
  c_sum_from1 (fun n => nat_cpow_neg n s) N.

(** ========================================================================= *)
(** 4. PRIMALITY (`Znumtheory.prime`) & EULER FACTORS                         *)
(** ========================================================================= *)

Definition is_prime_nat (p : nat) : Prop := Z.prime (Z.of_nat p).

Lemma prime_nat_ge_2 : forall p, is_prime_nat p -> (2 <= p)%nat.
Proof.
  intros p Hp. unfold is_prime_nat in Hp.
  pose proof (Z.prime_ge_2 (Z.of_nat p) Hp). lia.
Qed.

Example primes_2_3_5_7 :
  is_prime_nat 2%nat /\ is_prime_nat 3%nat /\ is_prime_nat 5%nat /\ is_prime_nat 7%nat.
Proof.
  unfold is_prime_nat.
  split; [apply Z.prime_2 | split; [apply Z.prime_3 | split]].
  - constructor; [lia | intros d Hd [k Hk]; assert (d = 2 \/ d = 3 \/ d = 4)%Z by lia; destruct H as [-> | [-> | ->]]; lia].
  - constructor; [lia | intros d Hd [k Hk]; assert (d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6)%Z by lia; destruct H as [-> | [-> | [-> | [-> | ->]]]]; lia].
Qed.

(** Local Euler factor `(1 - p^(-s))^(-1)` and finite Euler product over primes. *)
Definition euler_factor (p : nat) (s : C) : C :=
  c_inv (c_sub c_one (nat_cpow_neg p s)).

Definition euler_partial (ps : list nat) (s : C) : C :=
  fold_right (fun p acc => c_mul (euler_factor p s) acc) c_one ps.

(** Exact finite geometric series identity on `C`:
    `(1 - z) * sum_{k=0}^{K-1} z^k = 1 - z^K`. *)
Lemma c_geom_sum_identity : forall z K,
  c_mul (c_sub c_one z) (c_sum (c_pow z) K) = c_sub c_one (c_pow z K).
Proof.
  intros [a b]. induction K as [| k IH]; simpl.
  - unfold c_mul, c_sub, c_one, c_zero; simpl. f_equal; ring.
  - destruct (c_sum (c_pow (a, b)) k) as [sx sy] eqn:Es.
    destruct (c_pow (a, b) k) as [px py] eqn:Ep.
    unfold c_mul, c_add, c_sub, c_one in *; simpl in *.
    inversion IH as [[Hre Him]].
    f_equal; lra.
Qed.

Lemma pow_half_cv_0 : Un_cv (fun k => pow (1 / 2) k) 0.
Proof.
  intros eps Heps.
  destruct (archimed (/ eps)) as [Hu _].
  exists (Z.to_nat (Z.max 0 (up (/ eps)))).
  intros n Hn. unfold R_dist. rewrite Rminus_0_r.
  assert (Hp : 0 < pow (1 / 2) n) by (apply pow_pos_R; lra).
  rewrite Rabs_pos_eq by lra.
  assert (Hpow2 : INR n < pow 2 n).
  { clear. induction n as [| k IH]; cbn [pow]; [cbn [INR]; lra |].
    destruct k as [| k']; cbn [pow] in *; [cbn [INR]; lra |].
    rewrite !S_INR in *. pose proof (pos_INR k'). lra. }
  assert (Hinv : pow (1 / 2) n = / pow 2 n).
  { clear. induction n as [| k IH]; cbn [pow]; [field |].
    rewrite IH. field. apply Rgt_not_eq, pow_pos_R; lra. }
  rewrite Hinv.
  assert (Hbig : / eps < pow 2 n).
  { apply Rlt_trans with (INR n); [| exact Hpow2].
    apply Rlt_le_trans with (IZR (up (/ eps))); [exact Hu |].
    apply Rle_trans with (IZR (Z.max 0 (up (/ eps)))); [apply IZR_le; lia |].
    rewrite INR_IZR_INZ. apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up (/ eps)))) by lia. lia. }
  apply (Rmult_lt_reg_l (pow 2 n)); [apply pow_pos_R; lra |].
  rewrite Rinv_r by (apply Rgt_not_eq, pow_pos_R; lra).
  apply (Rmult_lt_reg_l (/ eps)); [apply Rinv_0_lt_compat; exact Heps |].
  replace (/ eps * (pow 2 n * eps)) with (pow 2 n) by (field; lra). lra.
Qed.

(** LOCAL EULER FACTOR GEOMETRIC SERIES THEOREM:
    For EVERY prime `p` (`is_prime_nat p`) and EVERY `s in C` with `Re(s) >= 1`:
      1. `|p^(-s)| <= 1 / p <= 1/2`
      2. `1 - p^(-s) <> 0` and `euler_factor p s <> 0`
      3. `sum_{k=0}^infty (p^(-s))^k = euler_factor p s` (`c_lim`)! *)
Theorem euler_factor_geometric_converges : forall p s,
  is_prime_nat p -> 1 <= fst s ->
  c_abs (nat_cpow_neg p s) <= 1 / 2 /\
  c_sub c_one (nat_cpow_neg p s) <> c_zero /\
  euler_factor p s <> c_zero /\
  c_lim (fun K => c_sum (c_pow (nat_cpow_neg p s)) K) (euler_factor p s).
Proof.
  intros p [sg t] Hp Hsg. simpl in Hsg.
  pose proof (prime_nat_ge_2 p Hp) as Hp2.
  assert (HpR : 2 <= INR p) by (replace 2 with (INR 2) by (simpl; ring); apply le_INR; exact Hp2).
  set (z := nat_cpow_neg p (sg, t)).
  assert (Hz_half : c_abs z <= 1 / 2).
  { unfold z. rewrite nat_cpow_neg_abs; simpl.
    assert (Hln : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
    apply Rle_trans with (exp (- ln (INR p))).
    - assert (Hle : - sg * ln (INR p) <= - ln (INR p)) by nra.
      destruct Hle as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
    - rewrite exp_Ropp, exp_ln by lra.
      replace (1 / 2) with (/ 2) by field.
      apply Rinv_le_contravar; lra. }
  assert (Hden_nz : c_sub c_one z <> c_zero).
  { intros Heq.
    assert (Hz1 : z = c_one).
    { destruct z as [a b]. unfold c_sub, c_one, c_zero in *; simpl in Heq.
      inversion Heq. f_equal; lra. }
    rewrite Hz1 in Hz_half. unfold c_abs, c_norm2, c_one in Hz_half; simpl in Hz_half.
    replace (1 * 1 + 0 * 0) with 1 in Hz_half by ring. rewrite sqrt_1 in Hz_half. lra. }
  assert (Hef_nz : euler_factor p (sg, t) <> c_zero).
  { intros Heq. unfold euler_factor in Heq. fold z in Heq.
    pose proof (c_mul_inv_r (c_sub c_one z) Hden_nz) as H1.
    rewrite Heq in H1.
    destruct (c_sub c_one z) as [da db].
    unfold c_mul, c_zero, c_one in H1; simpl in H1. inversion H1; lra. }
  assert (Hlim : c_lim (fun K => c_sum (c_pow z) K) (euler_factor p (sg, t))).
  { unfold euler_factor. fold z.
    set (ef := c_inv (c_sub c_one z)).
    assert (Hdiff_eq : forall K,
      c_sub (c_sum (c_pow z) K) ef = c_mul ef (c_sub c_zero (c_pow z K))).
    { intros K.
      pose proof (c_geom_sum_identity z K) as Hg.
      pose proof (c_mul_inv_r (c_sub c_one z) Hden_nz) as Hinv.
      fold ef in Hinv.
      (* Multiply Hg on the left by ef *)
      assert (Hmul_ef : c_mul ef (c_mul (c_sub c_one z) (c_sum (c_pow z) K)) =
                        c_mul ef (c_sub c_one (c_pow z K))) by (rewrite Hg; reflexivity).
      assert (Hassoc_comm : c_mul ef (c_mul (c_sub c_one z) (c_sum (c_pow z) K)) =
                            c_mul (c_mul (c_sub c_one z) ef) (c_sum (c_pow z) K)).
      { destruct ef as [e1 e2], (c_sub c_one z) as [d1 d2], (c_sum (c_pow z) K) as [s1 s2].
        unfold c_mul; simpl. f_equal; ring. }
      rewrite Hassoc_comm, Hinv in Hmul_ef.
      destruct ef as [e1 e2], (c_sum (c_pow z) K) as [s1 s2], (c_pow z K) as [p1 p2].
      unfold c_mul, c_sub, c_one, c_zero in *; simpl in *.
      inversion Hmul_ef as [[Hr Hi]]. f_equal; lra. }
    assert (Hef_pos : 0 <= c_abs ef) by apply c_abs_nonneg.
    assert (Hbound : forall K, c_abs (c_sub (c_sum (c_pow z) K) ef) <= c_abs ef * pow (1 / 2) K).
    { intros K. rewrite Hdiff_eq, c_abs_mul.
      apply Rmult_le_compat_l; [exact Hef_pos |].
      assert (Hneg_abs : c_abs (c_sub c_zero (c_pow z K)) = c_abs (c_pow z K)).
      { destruct (c_pow z K) as [p1 p2]. unfold c_abs, c_norm2, c_sub, c_zero; simpl.
        f_equal; ring. }
      rewrite Hneg_abs, c_abs_pow.
      clear - Hz_half. induction K as [| k IH]; cbn [pow]; [lra |].
      apply Rmult_le_compat; [apply c_abs_nonneg | apply pow_le, c_abs_nonneg | exact Hz_half | exact IH]. }
    split; intros eps Heps;
    destruct (pow_half_cv_0 (eps / (c_abs ef + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN];
    exists N; intros n Hn; unfold R_dist;
    specialize (HN n Hn); unfold R_dist in HN; rewrite Rminus_0_r in HN;
    rewrite Rabs_pos_eq in HN by (left; apply pow_pos_R; lra);
    specialize (Hbound n).
    - apply Rle_lt_trans with (c_abs (c_sub (c_sum (c_pow z) n) ef));
        [apply (proj1 (c_abs_components (c_sub (c_sum (c_pow z) n) ef))) |].
      apply Rle_lt_trans with (c_abs ef * pow (1 / 2) n); [exact Hbound |].
      apply Rle_lt_trans with ((c_abs ef + 1) * pow (1 / 2) n);
        [apply Rmult_le_compat_r; [left; apply pow_pos_R; lra | lra] |].
      apply (Rmult_lt_reg_l (/ (c_abs ef + 1))); [apply Rinv_0_lt_compat; lra |].
      rewrite <- Rmult_assoc, Rinv_l by lra.
      replace (/ (c_abs ef + 1) * eps) with (eps / (c_abs ef + 1)) by (field; lra). lra.
    - apply Rle_lt_trans with (c_abs (c_sub (c_sum (c_pow z) n) ef));
        [apply (proj1 (proj2 (c_abs_components (c_sub (c_sum (c_pow z) n) ef)))) |].
      apply Rle_lt_trans with (c_abs ef * pow (1 / 2) n); [exact Hbound |].
      apply Rle_lt_trans with ((c_abs ef + 1) * pow (1 / 2) n);
        [apply Rmult_le_compat_r; [left; apply pow_pos_R; lra | lra] |].
      apply (Rmult_lt_reg_l (/ (c_abs ef + 1))); [apply Rinv_0_lt_compat; lra |].
      rewrite <- Rmult_assoc, Rinv_l by lra.
      replace (/ (c_abs ef + 1) * eps) with (eps / (c_abs ef + 1)) by (field; lra). lra. }
  split; [exact Hz_half | split; [exact Hden_nz | split; [exact Hef_nz | exact Hlim]]].
Qed.

(** Any finite Euler product over primes is strictly nonzero for `Re(s) >= 1`. *)
Theorem euler_partial_nonzero : forall ps s,
  (forall p, In p ps -> is_prime_nat p) ->
  1 <= fst s ->
  ~ c_is_zero (euler_partial ps s).
Proof.
  induction ps as [| p rest IH]; intros s Hps Hsg.
  - simpl. intros H0. unfold c_is_zero, c_one, c_zero in H0. inversion H0; lra.
  - simpl. intros H0.
    assert (Hp : is_prime_nat p) by (apply Hps; left; reflexivity).
    assert (Hef : euler_factor p s <> c_zero)
      by (destruct (euler_factor_geometric_converges p s Hp Hsg) as (_ & _ & Hnz & _); exact Hnz).
    assert (Hrest : ~ c_is_zero (euler_partial rest s))
      by (apply IH; [intros q Hq; apply Hps; right; exact Hq | exact Hsg]).
    apply Hrest. unfold c_is_zero in *.
    apply (proj2 (proj1 (c_is_zero_iff_norm _))).
    apply (proj1 (proj1 (c_is_zero_iff_norm _))) in H0.
    rewrite c_norm2_mul in H0.
    assert (Hef_n : c_norm2 (euler_factor p s) <> 0)
      by (intros Hn; apply Hef; apply (proj2 (proj1 (c_is_zero_iff_norm _))); exact Hn).
    destruct (Rmult_integral _ _ H0); [contradiction | exact H].
Qed.

(** ========================================================================= *)
(** 5. THE CRITICAL STRIP (0 < Re(s) < 1): MIRROR, BOUNDS & DIRICHLET ETA     *)
(** ========================================================================= *)

(** The critical strip `0 < Re(s) < 1` is literally `N05_ContinuousLine.in_unit_open`! *)
Definition in_critical_strip (s : C) : Prop := in_unit_open (fst s).

Definition c_scale (k : R) (z : C) : C := (k * fst z, k * snd z).

Lemma c_abs_scale : forall a z,
  c_abs (c_scale a z) = Rabs a * c_abs z.
Proof.
  intros a z.
  replace (c_scale a z) with (c_mul (a, 0) z)
    by (destruct z; unfold c_scale, c_mul; cbn [fst snd]; f_equal; ring).
  rewrite c_abs_mul. f_equal.
  unfold c_abs, c_norm2; cbn [fst snd]. rewrite Rmult_0_l, Rplus_0_r. apply sqrt_Rsqr_abs.
Qed.

(** Alternating zeta (Dirichlet eta) partial sum `sum_{n=1}^N (-1)^(n-1) * n^(-s)`. *)
Definition eta_partial (s : C) (N : nat) : C :=
  c_sum_from1 (fun n => c_scale (pow (-1) (n - 1)) (nat_cpow_neg n s)) N.

(** 1. Mirror Invariance: reflecting `Re(s) |-> 1 - Re(s)` (`N05.u_not_sign`)
       preserves the critical strip `0 < Re(s) < 1` with unique fixed line `Re(s) = 1/2`. *)
Theorem critical_strip_mirror_invariant : forall s,
  in_critical_strip s ->
  in_critical_strip (u_not_sign (fst s), snd s) /\
  (u_not_sign (fst s) = fst s <-> fst s = u_sign_mirror).
Proof.
  intros [sg t] Hs. unfold in_critical_strip in *; simpl in *.
  split; [apply u_not_sign_preserves_open; exact Hs | apply u_not_sign_fixpoint].
Qed.

(** 2. Termwise Critical-Strip Bounds (`0 < Re(s) < 1`):
       For every `s` with `0 < Re(s) < 1` and every `n >= 2`:
         - `1 / n < |n^(-s)| < 1`
         - Strictly decreasing: `|(n + 1)^(-s)| < |n^(-s)|`
         - Terms vanish: `|(n + 1)^(-s)| -> 0` as `n -> infinity`! *)
Theorem critical_strip_term_bounds : forall s,
  in_critical_strip s ->
  (forall n, (2 <= n)%nat ->
     / INR n < c_abs (nat_cpow_neg n s) /\ c_abs (nat_cpow_neg n s) < 1) /\
  (forall n, (1 <= n)%nat ->
     c_abs (nat_cpow_neg (S n) s) < c_abs (nat_cpow_neg n s)) /\
  Un_cv (fun n => c_abs (nat_cpow_neg (S n) s)) 0.
Proof.
  intros [sg t] [Hsg0 Hsg1]; simpl in *.
  split; [| split].
  - intros n Hn. rewrite nat_cpow_neg_abs; simpl.
    assert (HnR : 2 <= INR n) by (replace 2 with (INR 2) by (simpl; ring); apply le_INR; exact Hn).
    assert (Hln : 0 < ln (INR n)) by (rewrite <- ln_1; apply ln_increasing; lra).
    split.
    + rewrite <- (exp_ln (INR n)) at 1 by lra.
      rewrite <- exp_Ropp. apply exp_increasing. nra.
    + rewrite <- exp_0. apply exp_increasing. nra.
  - intros n Hn. rewrite !nat_cpow_neg_abs; cbn [fst].
    apply exp_increasing.
    assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
    assert (Hlt : INR n < INR (S n)) by (apply lt_INR; lia).
    assert (Hln : ln (INR n) < ln (INR (S n))) by (apply ln_increasing; assumption).
    nra.
  - intros eps Heps.
    set (M := exp (- ln eps / sg)).
    destruct (archimed M) as [Hu _].
    exists (Z.to_nat (Z.max 0 (up M))).
    intros n Hn. unfold R_dist. rewrite Rminus_0_r, nat_cpow_neg_abs; cbn [fst].
    rewrite Rabs_pos_eq by (left; apply exp_pos).
    assert (Hn_gt : M < INR (S n)).
    { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
      apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
      rewrite INR_IZR_INZ. apply IZR_le.
      rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. lia. }
    assert (HM_pos : 0 < M) by (unfold M; apply exp_pos).
    assert (Hln_gt : - ln eps / sg < ln (INR (S n))).
    { rewrite <- (ln_exp (- ln eps / sg)). apply ln_increasing; [exact HM_pos | exact Hn_gt]. }
    rewrite <- (exp_ln eps) by exact Heps.
    apply exp_increasing.
    assert (Hmul : - ln eps < sg * ln (INR (S n))).
    { apply (Rmult_lt_reg_l (/ sg)); [apply Rinv_0_lt_compat; exact Hsg0 |].
      replace (/ sg * - ln eps) with (- ln eps / sg) by (field; lra).
      replace (/ sg * (sg * ln (INR (S n)))) with (ln (INR (S n))) by (field; lra).
      exact Hln_gt. }
    lra.
Qed.

(** 3. Exact Finite Relation Between Zeta and Eta Partial Sums (All `s in C`!):
       `zeta_partial s (2*N) - eta_partial s (2*N) = 2 * 2^(-s) * zeta_partial s N`. *)
Theorem eta_zeta_partial_relation : forall s N,
  c_sub (zeta_partial s (2 * N)%nat) (eta_partial s (2 * N)%nat) =
    c_mul (c_scale 2 (nat_cpow_neg 2%nat s)) (zeta_partial s N).
Proof.
  intros s. induction N as [| k IH].
  - unfold zeta_partial, eta_partial, c_sum_from1; simpl.
    unfold c_sub, c_mul, c_scale, c_zero; simpl. f_equal; ring.
  - replace (2 * S k)%nat with (S (S (2 * k))) by lia.
    unfold zeta_partial, eta_partial, c_sum_from1 in *.
    cbn [c_sum].
    assert (Hpow_even : pow (-1) (S (2 * k) - 1) = 1).
    { replace (S (2 * k) - 1)%nat with (2 * k)%nat by lia.
      clear. induction k as [| j IHj]; [reflexivity |].
      replace (2 * S j)%nat with (S (S (2 * j))) by lia.
      cbn [pow]. rewrite IHj. ring. }
    assert (Hpow_odd : pow (-1) (S (S (2 * k)) - 1) = -1).
    { replace (S (S (2 * k)) - 1)%nat with (S (2 * k)) by lia.
      cbn [pow]. replace (2 * k)%nat with (S (2 * k) - 1)%nat by lia.
      rewrite Hpow_even. ring. }
    rewrite Hpow_even, Hpow_odd.
    assert (Heven_mul : nat_cpow_neg (S (S (2 * k))) s =
                        c_mul (nat_cpow_neg 2%nat s) (nat_cpow_neg (S k) s)).
    { replace (S (S (2 * k))) with (2 * S k)%nat by lia.
      apply nat_cpow_neg_mul; lia. }
    rewrite Heven_mul.
    destruct (c_sum (fun k0 => nat_cpow_neg (S k0) s) (2 * k)) as [z1 z2].
    destruct (c_sum (fun k0 => c_scale (pow (-1) (S k0 - 1)) (nat_cpow_neg (S k0) s)) (2 * k)) as [e1 e2].
    destruct (c_sum (fun k0 => nat_cpow_neg (S k0) s) k) as [zk1 zk2].
    destruct (nat_cpow_neg (S (2 * k)) s) as [o1 o2].
    destruct (nat_cpow_neg 2%nat s) as [t1 t2].
    destruct (nat_cpow_neg (S k) s) as [n1 n2].
    unfold c_sub, c_add, c_mul, c_scale in *; simpl in *.
    inversion IH as [[Hr Hi]].
    f_equal; lra.
Qed.

(** 4. Alternating Series (Leibniz) Convergence & Strict Positivity of `eta(s)`
       on the Real Critical Strip `0 < Re(s) < 1`:
       For every real `sg` with `0 < sg < 1`, `eta_partial (sg, 0)` converges
       to a real limit `E` with `0 < 1 - exp (-sg * ln 2) <= fst E <= 1`,
       proving `~ c_is_zero E` (no real zeros in `(0, 1)`)! *)
Lemma leibniz_alternating_converges : forall (a : nat -> R),
  (forall k, 0 < a k) ->
  (forall k, a (S k) <= a k) ->
  Un_cv a 0 ->
  exists L : R,
    Un_cv (Rsum_nat (fun k => pow (-1) k * a k)) L /\
    a 0%nat - a 1%nat <= L <= a 0%nat.
Proof.
  intros a Ha_pos Ha_dec Ha_cv.
  set (S_alt := Rsum_nat (fun k => pow (-1) k * a k)).
  assert (Hpow_ev : forall m, pow (-1) (2 * m) = 1).
  { induction m as [| j IH]; [reflexivity |].
    replace (2 * S j)%nat with (S (S (2 * j))) by lia. cbn [pow]. rewrite IH. ring. }
  assert (Hpow_od : forall m, pow (-1) (S (2 * m)) = -1).
  { intros m. cbn [pow]. rewrite Hpow_ev. ring. }
  (* Even partial sums S(2m) are increasing; odd partial sums S(2m+1) are decreasing. *)
  assert (Hev_inc : forall m, S_alt (2 * m)%nat <= S_alt (2 * S m)%nat).
  { intros m. unfold S_alt. replace (2 * S m)%nat with (S (S (2 * m))) by lia.
    cbn [Rsum_nat]. rewrite Hpow_ev, Hpow_od.
    pose proof (Ha_dec (2 * m)%nat). lra. }
  assert (Hod_dec : forall m, S_alt (S (2 * S m)) <= S_alt (S (2 * m))).
  { intros m. unfold S_alt. replace (2 * S m)%nat with (S (S (2 * m))) by lia.
    cbn [Rsum_nat].
    assert (Hpow_ev2 : pow (-1) (S (S (2 * m))) = 1)
      by (replace (S (S (2 * m))) with (2 * S m)%nat by lia; apply Hpow_ev).
    rewrite Hpow_ev2, Hpow_od.
    pose proof (Ha_dec (S (2 * m))). lra. }
  assert (Hev_le_od : forall m, S_alt (2 * m)%nat <= S_alt (S (2 * m))).
  { intros m. unfold S_alt. cbn [Rsum_nat]. rewrite Hpow_ev.
    pose proof (Ha_pos (2 * m)%nat). lra. }
  assert (Hev_le_od_any : forall m k, (m <= k)%nat ->
    S_alt (2 * m)%nat <= S_alt (2 * k)%nat /\
    S_alt (S (2 * k)) <= S_alt (S (2 * m))).
  { intros m k Hmk. induction k as [| j IH].
    - assert (m = O) by lia; subst; lra.
    - destruct (le_lt_dec m j) as [Hle | Hgt].
      + destruct (IH Hle) as [H1 H2].
        pose proof (Hev_inc j). pose proof (Hod_dec j). lra.
      + assert (m = S j) by lia; subst; lra. }
  (* Bound S(2m) <= S(1) = a 0 and S(2) = a 0 - a 1 <= S(2m) for m >= 1 *)
  assert (Hbounds : forall m, S_alt (2 * m)%nat <= a 0%nat).
  { intros m.
    destruct (Hev_le_od_any 0%nat m ltac:(lia)) as [_ H2].
    pose proof (Hev_le_od m).
    assert (HS1 : S_alt (S (2 * 0)) = a 0%nat)
      by (change (S (2 * 0)) with 1%nat; unfold S_alt; cbn [Rsum_nat pow]; ring).
    lra. }
  (* Every index n >= 2m satisfies S(2m) <= S(n) <= S(2m+1) *)
  assert (Hbracket : forall m n, (2 * m <= n)%nat ->
    S_alt (2 * m)%nat <= S_alt n /\ S_alt n <= S_alt (S (2 * m))).
  { intros m n Hmn.
    destruct (Nat.Even_or_Odd n) as [[k Hk] | [k Hk]].
    - assert (Hmk : (m <= k)%nat) by lia.
      destruct (Hev_le_od_any m k Hmk) as [H1 H2].
      pose proof (Hev_le_od k). subst n. lra.
    - assert (Hmk : (m <= k)%nat) by lia.
      destruct (Hev_le_od_any m k Hmk) as [H1 H2].
      pose proof (Hev_le_od k).
      assert (Hnk : n = S (2 * k)) by lia. rewrite Hnk. lra. }
  (* Cauchy criterion for S_alt *)
  assert (Hc : Cauchy_crit S_alt).
  { intros eps Heps.
    destruct (Ha_cv eps Heps) as [N HN].
    exists (2 * N)%nat. intros n1 n2 H1 H2.
    destruct (Hbracket N n1 H1) as [H1a H1b].
    destruct (Hbracket N n2 H2) as [H2a H2b].
    assert (Hgap : S_alt (S (2 * N)) - S_alt (2 * N)%nat = a (2 * N)%nat).
    { unfold S_alt. cbn [Rsum_nat]. rewrite Hpow_ev. ring. }
    specialize (HN (2 * N)%nat ltac:(lia)).
    unfold R_dist in *. rewrite Rminus_0_r, Rabs_pos_eq in HN by (left; apply Ha_pos).
    apply Rabs_def1; lra. }
  destruct (R_complete S_alt Hc) as [L HL].
  exists L. split; [exact HL |].
  assert (HS1 : S_alt 1%nat = a 0%nat) by (unfold S_alt; cbn [Rsum_nat pow]; ring).
  assert (HS2 : S_alt (2 * 1)%nat = a 0%nat - a 1%nat)
    by (change (2 * 1)%nat with 2%nat; unfold S_alt; cbn [Rsum_nat pow]; ring).
  split.
  - destruct (Rle_lt_dec (a 0%nat - a 1%nat) L) as [Hle | Hlt]; [exact Hle |].
    exfalso. destruct (HL ((a 0%nat - a 1%nat - L) / 2) ltac:(lra)) as [N HN].
    specialize (HN (2 * S N)%nat ltac:(lia)).
    destruct (Hbracket 1%nat (2 * S N)%nat ltac:(lia)) as [Hlo _].
    unfold R_dist in HN. pose proof (Rle_abs (S_alt (2 * S N)%nat - L)). lra.
  - destruct (Rle_lt_dec L (a 0%nat)) as [Hle | Hlt]; [exact Hle |].
    exfalso. destruct (HL ((L - a 0%nat) / 2) ltac:(lra)) as [N HN].
    specialize (HN (2 * S N)%nat ltac:(lia)).
    pose proof (Hbounds (S N)).
    unfold R_dist in HN. pose proof (Rle_abs (L - S_alt (2 * S N)%nat)).
    rewrite Rabs_minus_sym in HN. lra.
Qed.

Theorem eta_real_converges_and_nonzero_in_critical_strip : forall sg,
  0 < sg -> sg < 1 ->
  exists E : C,
    c_lim (eta_partial (sg, 0)) E /\
    0 < 1 - exp (- sg * ln 2) /\
    1 - exp (- sg * ln 2) <= fst E <= 1 /\
    snd E = 0 /\
    ~ c_is_zero E.
Proof.
  intros sg Hsg0 Hsg1.
  set (a := fun k => exp (- sg * ln (INR (S k)))).
  assert (Ha_pos : forall k, 0 < a k) by (intros k; unfold a; apply exp_pos).
  assert (Ha_dec : forall k, a (S k) <= a k).
  { intros k. unfold a. left. apply exp_increasing.
    assert (H1 : 0 < INR (S k)) by (apply lt_0_INR; lia).
    assert (H2 : INR (S k) < INR (S (S k))) by (apply lt_INR; lia).
    pose proof (ln_increasing _ _ H1 H2). nra. }
  assert (Ha_cv : Un_cv a 0).
  { destruct (critical_strip_term_bounds (sg, 0) (conj Hsg0 Hsg1)) as (_ & _ & Hcv).
    intros eps Heps. destruct (Hcv eps Heps) as [N HN]. exists N. intros n Hn.
    specialize (HN n Hn). rewrite nat_cpow_neg_abs in HN; simpl in HN. exact HN. }
  destruct (leibniz_alternating_converges a Ha_pos Ha_dec Ha_cv) as [L [HL [Hlo Hhi]]].
  assert (Hre_eq : forall N,
    fst (eta_partial (sg, 0) N) = Rsum_nat (fun k => pow (-1) k * a k) N).
  { intros N. unfold eta_partial, c_sum_from1.
    rewrite (proj1 (c_sum_components _ N)).
    induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
    rewrite IH. f_equal.
    unfold c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, a; cbn [fst snd].
    rewrite cval_exp_0_1.
    replace (- 0 * ln (INR (S k))) with 0 by ring.
    rewrite cos_0, Rmult_1_r. replace (S k - 1)%nat with k by lia. reflexivity. }
  assert (Him_eq : forall N, snd (eta_partial (sg, 0) N) = 0).
  { intros N. unfold eta_partial, c_sum_from1.
    rewrite (proj2 (c_sum_components _ N)).
    induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
    rewrite IH. unfold c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_im; cbn [fst snd].
    replace (- 0 * ln (INR (S k))) with 0 by ring.
    rewrite sin_0. ring. }
  assert (Ha0 : a 0%nat = 1).
  { unfold a. change (INR 1) with 1. rewrite ln_1.
    replace (- sg * 0) with 0 by ring. apply exp_0. }
  assert (Ha1 : a 1%nat = exp (- sg * ln 2)).
  { unfold a. replace (INR 2) with 2 by (simpl; ring). reflexivity. }
  assert (Hpos_lo : 0 < 1 - exp (- sg * ln 2)).
  { assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hlt1 : exp (- sg * ln 2) < 1) by (rewrite <- exp_0; apply exp_increasing; nra).
    lra. }
  exists (L, 0).
  split.
  - split; simpl.
    + intros eps Heps. destruct (HL eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite Hre_eq. apply HN; exact Hn.
    + intros eps Heps. exists 0%nat. intros n _. rewrite Him_eq.
      unfold R_dist. replace (0 - 0) with 0 by ring. rewrite Rabs_R0. exact Heps.
  - simpl. rewrite Ha0, Ha1 in Hlo. rewrite Ha0 in Hhi.
    split; [exact Hpos_lo | split; [lra | split; [reflexivity |]]].
    intros H0. unfold c_is_zero, c_zero in H0. inversion H0; lra.
Qed.
