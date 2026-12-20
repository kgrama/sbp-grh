(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87w_EulerLogDeriv.v — Euler-Product Domain Switch on Re(s) > 1:
    zeta(s) * (sum Lambda(n) n^(-s)) = sum (ln n) n^(-s) = - zeta'(s),
    and the 3-4-1 de la Vallee Poussin log-derivative positivity inequality.

    Directly mirrors `CNN_DomainIntegral.integral_switches_domains` on the
    analytic stack (multiplicative Euler product <-> additive von Mangoldt sum):
      1. Elementary log-power bound: `0 <= ln n <= exp (eps * ln n) / eps`
         for all `eps > 0`, `1 <= n`.
      2. Convergence on `1 < Re(s)` via `P85f.dirichlet_converges_re_gt_1`:
         - `neg_zeta_deriv_converges_re_gt_1`: `sum (ln n) n^(-s)` converges
         - `von_mangoldt_converges_re_gt_1`:   `sum Lambda(n) n^(-s)` converges.
      3. Finite Dirichlet convolution identity from `N15.sum_div_von_mangoldt`
         (`sum_{d | n} Lambda(d) = ln n`) and tail decay to `0`, yielding:
         - `zeta_mul_von_mangoldt_eq_neg_deriv`: `c_mul Z V = D`
         - `von_mangoldt_eq_neg_log_deriv`:      `V = c_mul D (c_inv Z)`.
      4. `von_mangoldt_341_nonneg`: for `1 < sg`, `theta : R`:
         `0 <= 3 * fst V0 + 4 * fst V1 + fst V2` (via `P87h.trig_341_nonneg`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals Lra Rseries SeqProp List.
Import ListNotations.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        N14_DivisorConvLine N15_VonMangoldtLine
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P85n1_PrimeAbelCancel
                        P87h_EulerPhasePositivity
                        P87v_QuadraticL1NonZero.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DEFINITIONS & CONVERGENCE ON Re(s) > 1                                 *)
(** ========================================================================= *)

Definition neg_zeta_deriv_partial (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (ln (INR n), 0)) s N.

Definition von_mangoldt_partial (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (von_mangoldt n, 0)) s N.

Definition ln_le_exp_div : forall eps x,
  0 < eps -> 1 <= x -> 0 <= ln x /\ ln x <= exp (eps * ln x) / eps :=
  P85n1_PrimeAbelCancel.ln_le_exp_div_p85n.

Lemma dirichlet_partial_real_shift : forall (f : nat -> R) sg t eps N,
  0 < eps ->
  dirichlet_partial (fun n => (f n, 0)) (sg, t) N =
  dirichlet_partial (fun n => (f n * exp (- eps * ln (INR n)), 0)) (sg - eps, t) N.
Proof.
  intros f sg t eps N Heps.
  induction N as [| k IH]; [reflexivity |].
  unfold dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
  rewrite IH; f_equal.
  unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp, c_mul; cbn [fst snd].
  replace ((- sg * ln (INR (S k)) - 0) / 1)
    with (- eps * ln (INR (S k)) + ((- (sg - eps) * ln (INR (S k)) - 0) / 1)) by field.
  rewrite exp_plus; f_equal; ring.
Qed.

Theorem neg_zeta_deriv_converges_re_gt_1 : forall s,
  1 < fst s ->
  exists D : C, c_lim (neg_zeta_deriv_partial s) D.
Proof.
  intros [sg t] Hsg; cbn [fst] in Hsg.
  set (eps := (sg - 1) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  assert (Hsh : 1 < fst (sg - eps, t)) by (cbn [fst]; unfold eps; lra).
  assert (Hbd : forall n, (1 <= n)%nat ->
    c_abs (ln (INR n) * exp (- eps * ln (INR n)), 0) <= / eps).
  { intros n Hn.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    destruct (ln_le_exp_div eps (INR n) Heps Hn1) as [Hln0 Hln_le].
    unfold c_abs, c_norm2; cbn [fst snd].
    rewrite Rmult_0_l, Rplus_0_r, sqrt_square
      by (apply Rmult_le_pos; [exact Hln0 | left; apply exp_pos]).
    assert (Hprod : ln (INR n) * exp (- eps * ln (INR n)) <= (exp (eps * ln (INR n)) / eps) * exp (- eps * ln (INR n)))
      by (apply Rmult_le_compat_r; [left; apply exp_pos | exact Hln_le]).
    eapply Rle_trans; [exact Hprod |].
    unfold Rdiv; rewrite Rmult_assoc, Rmult_comm with (r1 := / eps), <- Rmult_assoc, <- exp_plus.
    replace (eps * ln (INR n) + - eps * ln (INR n)) with 0 by ring; rewrite exp_0; lra. }
  destruct (dirichlet_converges_re_gt_1 (fun n => (ln (INR n) * exp (- eps * ln (INR n)), 0))
              (/ eps) (sg - eps, t) ltac:(left; apply Rinv_0_lt_compat; exact Heps) Hbd Hsh) as [D [HD _]].
  exists D; unfold neg_zeta_deriv_partial.
  destruct HD as [Hre Him]; split; intros e He.
  - destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift (fun k => ln (INR k)) sg t eps n Heps); exact (HN n Hn).
  - destruct (Him e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift (fun k => ln (INR k)) sg t eps n Heps); exact (HN n Hn).
Qed.

Theorem von_mangoldt_converges_re_gt_1 : forall s,
  1 < fst s ->
  exists V : C, c_lim (von_mangoldt_partial s) V.
Proof.
  intros [sg t] Hsg; cbn [fst] in Hsg.
  set (eps := (sg - 1) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  assert (Hsh : 1 < fst (sg - eps, t)) by (cbn [fst]; unfold eps; lra).
  assert (Hbd : forall n, (1 <= n)%nat ->
    c_abs (von_mangoldt n * exp (- eps * ln (INR n)), 0) <= / eps).
  { intros n Hn.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    destruct (ln_le_exp_div eps (INR n) Heps Hn1) as [Hln0 Hln_le].
    pose proof (von_mangoldt_nonneg n) as Hvm0.
    pose proof (von_mangoldt_le_ln n Hn) as Hvm_le.
    unfold c_abs, c_norm2; cbn [fst snd].
    rewrite Rmult_0_l, Rplus_0_r, sqrt_square
      by (apply Rmult_le_pos; [exact Hvm0 | left; apply exp_pos]).
    assert (Hprod : von_mangoldt n * exp (- eps * ln (INR n)) <= (exp (eps * ln (INR n)) / eps) * exp (- eps * ln (INR n)))
      by (apply Rmult_le_compat_r; [left; apply exp_pos | lra]).
    eapply Rle_trans; [exact Hprod |].
    unfold Rdiv; rewrite Rmult_assoc, Rmult_comm with (r1 := / eps), <- Rmult_assoc, <- exp_plus.
    replace (eps * ln (INR n) + - eps * ln (INR n)) with 0 by ring; rewrite exp_0; lra. }
  destruct (dirichlet_converges_re_gt_1 (fun n => (von_mangoldt n * exp (- eps * ln (INR n)), 0))
              (/ eps) (sg - eps, t) ltac:(left; apply Rinv_0_lt_compat; exact Heps) Hbd Hsh) as [V [HV _]].
  exists V; unfold von_mangoldt_partial.
  destruct HV as [Hre Him]; split; intros e He.
  - destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift von_mangoldt sg t eps n Heps); exact (HN n Hn).
  - destruct (Him e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift von_mangoldt sg t eps n Heps); exact (HN n Hn).
Qed.

(** ========================================================================= *)
(** 2. FINITE DIRICHLET CONVOLUTION & TAIL DECAY                              *)
(** ========================================================================= *)

Fixpoint Csum1 (f : nat -> C) (N : nat) : C :=
  match N with
  | 0%nat => c_zero
  | S k => c_add (Csum1 f k) (f (S k))
  end.

Lemma Csum1_fst : forall f N, fst (Csum1 f N) = Rsum1 (fun k => fst (f k)) N.
Proof.
  intros f N; induction N as [| k IH]; [reflexivity | cbn [Csum1 Rsum1]; unfold c_add; cbn [fst]; rewrite IH; reflexivity].
Qed.

Lemma Csum1_snd : forall f N, snd (Csum1 f N) = Rsum1 (fun k => snd (f k)) N.
Proof.
  intros f N; induction N as [| k IH]; [reflexivity | cbn [Csum1 Rsum1]; unfold c_add; cbn [snd]; rewrite IH; reflexivity].
Qed.

Lemma Csum1_eq_dirichlet : forall a s N,
  dirichlet_partial a s N = Csum1 (fun n => c_mul (a n) (nat_cpow_neg n s)) N.
Proof.
  intros a s N; induction N as [| k IH]; [reflexivity |].
  unfold dirichlet_partial, c_sum_from1 in *; cbn [c_sum Csum1]; rewrite IH; reflexivity.
Qed.

Lemma Csum1_ext : forall f g N,
  (forall k, (1 <= k <= N)%nat -> f k = g k) ->
  Csum1 f N = Csum1 g N.
Proof.
  intros f g N H; apply injective_projections;
    [rewrite !Csum1_fst; apply Rsum1_ext; intros k Hk; rewrite (H k Hk); reflexivity |
     rewrite !Csum1_snd; apply Rsum1_ext; intros k Hk; rewrite (H k Hk); reflexivity].
Qed.

Lemma Csum1_add : forall f g N,
  Csum1 (fun k => c_add (f k) (g k)) N = c_add (Csum1 f N) (Csum1 g N).
Proof.
  intros f g N; apply injective_projections;
    [rewrite Csum1_fst; unfold c_add; cbn [fst]; rewrite !Csum1_fst, <- Rsum1_add; reflexivity |
     rewrite Csum1_snd; unfold c_add; cbn [snd]; rewrite !Csum1_snd, <- Rsum1_add; reflexivity].
Qed.

Lemma Csum1_mul_l : forall z f N,
  c_mul z (Csum1 f N) = Csum1 (fun k => c_mul z (f k)) N.
Proof.
  intros [xr xi] f N; induction N as [| k IH]; [cbn [Csum1]; unfold c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring |].
  cbn [Csum1]; rewrite <- IH; unfold c_mul, c_add; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma Csum1_mul_r : forall f z N,
  c_mul (Csum1 f N) z = Csum1 (fun k => c_mul (f k) z) N.
Proof.
  intros f [xr xi] N; induction N as [| k IH]; [cbn [Csum1]; unfold c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring |].
  cbn [Csum1]; rewrite <- IH; unfold c_mul, c_add; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma c_abs_sub_sym : forall z w, c_abs (c_sub z w) = c_abs (c_sub w z).
Proof. intros [x1 y1] [x2 y2]; unfold c_abs, c_norm2, c_sub; cbn [fst snd]; f_equal; ring. Qed.

Lemma Csum1_abs_le : forall f N,
  c_abs (Csum1 f N) <= Rsum1 (fun k => c_abs (f k)) N.
Proof.
  intros f N; induction N as [| k IH].
  - cbn [Csum1 Rsum1]; unfold c_abs, c_norm2, c_zero; cbn [fst snd]; rewrite Rmult_0_l, Rplus_0_r, sqrt_0; lra.
  - cbn [Csum1 Rsum1]; eapply Rle_trans; [apply c_abs_triang | lra].
Qed.

Lemma Rsum_l_div_vm_eq_Rsum1 : forall n,
  (1 <= n)%nat ->
  ln (INR n) = Rsum1 (fun b => if Nat.eqb (n mod b) 0 then von_mangoldt b else 0) n.
Proof.
  intros n Hn.
  rewrite <- (sum_div_von_mangoldt n Hn).
  assert (Hgen : forall a len,
    Rsum_l (map von_mangoldt (filter (fun d => Nat.eqb (n mod d) 0) (seq a len))) =
    Rsum1 (fun j => if Nat.eqb (n mod (a + j - 1)%nat) 0 then von_mangoldt (a + j - 1)%nat else 0) len).
  { intros a len; revert a; induction len as [| l IH]; intros a; [reflexivity |].
    rewrite seq_S, filter_app, map_app, Rsum_l_app, IH; cbn [filter map Rsum_l Rsum1].
    replace (a + S l - 1)%nat with (a + l)%nat by lia.
    destruct (Nat.eqb (n mod (a + l)) 0); cbn [map Rsum_l]; ring. }
  unfold divisors; rewrite Hgen.
  apply Rsum1_ext; intros k Hk; replace (1 + k - 1)%nat with k by lia; reflexivity.
Qed.

Lemma Csum1_eq_zeta : forall s N,
  zeta_partial s N = Csum1 (fun n => c_mul c_one (nat_cpow_neg n s)) N.
Proof.
  intros s N; induction N as [| k IH]; [reflexivity |].
  unfold zeta_partial, c_sum_from1 in *; cbn [c_sum Csum1]; rewrite IH.
  f_equal; unfold c_mul, c_one; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma zeta_mul_vm_conv_diff : forall s N,
  c_sub (c_mul (zeta_partial s N) (von_mangoldt_partial s N)) (neg_zeta_deriv_partial s N) =
  Csum1 (fun a => Csum1 (fun b =>
    if Nat.leb (a * b) N then c_zero
    else c_mul (von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N.
Proof.
  intros s N.
  unfold von_mangoldt_partial, neg_zeta_deriv_partial.
  rewrite Csum1_eq_zeta, !Csum1_eq_dirichlet, Csum1_mul_r.
  assert (Hprod : Csum1 (fun a => c_mul (c_mul c_one (nat_cpow_neg a s))
                                       (Csum1 (fun b => c_mul (von_mangoldt b, 0) (nat_cpow_neg b s)) N)) N =
                  Csum1 (fun a => Csum1 (fun b => c_mul (von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N).
  { apply Csum1_ext; intros a Ha; rewrite Csum1_mul_l; apply Csum1_ext; intros b Hb.
    rewrite (nat_cpow_neg_mul a b s ltac:(lia) ltac:(lia)).
    unfold c_mul, c_one; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hprod.
  assert (Hsplit : Csum1 (fun a => Csum1 (fun b => c_mul (von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N =
                   c_add (Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_mul (von_mangoldt b, 0) (nat_cpow_neg (a * b) s) else c_zero) N) N)
                         (Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_zero else c_mul (von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N)).
  { rewrite <- Csum1_add; apply Csum1_ext; intros a Ha; rewrite <- Csum1_add; apply Csum1_ext; intros b Hb.
    destruct (Nat.leb (a * b) N); unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hsplit.
  assert (Hmatch : Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_mul (von_mangoldt b, 0) (nat_cpow_neg (a * b) s) else c_zero) N) N =
                   Csum1 (fun n => c_mul (ln (INR n), 0) (nat_cpow_neg n s)) N).
  { (* Show both fst and snd match via Rsum1 double-sum swap, just like P87v.S_mertens_double_sum *)
    assert (Hcomp : forall (proj : C -> R),
      (forall z w, proj (c_add z w) = proj z + proj w) ->
      (forall r z, proj (c_mul (r, 0) z) = r * proj z) ->
      proj c_zero = 0 ->
      Rsum1 (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N) N =
      Rsum1 (fun n => ln (INR n) * proj (nat_cpow_neg n s)) N).
    { intros proj Hadd Hmul Hz.
      assert (Hrhs : Rsum1 (fun n => ln (INR n) * proj (nat_cpow_neg n s)) N =
                     Rsum1 (fun n => Rsum1 (fun b => if Nat.eqb (n mod b) 0 then von_mangoldt b * proj (nat_cpow_neg n s) else 0) N) N).
      { apply Rsum1_ext; intros n Hn.
        rewrite Rsum_l_div_vm_eq_Rsum1 by lia.
        rewrite Rmult_comm, <- Rsum1_scale, (Rsum1_zero_if_gt _ n N ltac:(lia)).
        - apply Rsum1_ext; intros b Hb; destruct (Nat.eqb (n mod b) 0); ring.
        - intros b Hb; rewrite (proj2 (Nat.eqb_neq _ _)); [ring | rewrite Nat.mod_small by lia; lia]. }
      rewrite Hrhs.
      rewrite (Rsum1_swap (fun n b => if Nat.eqb (n mod b) 0 then von_mangoldt b * proj (nat_cpow_neg n s) else 0) N N).
      rewrite (Rsum1_swap (fun a b => if Nat.leb (a * b) N then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N N).
      apply Rsum1_ext; intros b Hb.
      assert (Hcol : forall K, (K <= N)%nat ->
        Rsum1 (fun n => if Nat.eqb (n mod b) 0 then von_mangoldt b * proj (nat_cpow_neg n s) else 0) K =
        Rsum1 (fun a => if Nat.leb (a * b) K then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N).
      { intros K HK; induction K as [| K' IH].
        - cbn [Rsum1]; symmetry; rewrite (Rsum1_ext _ (fun _ => 0)); [rewrite Rsum1_const; ring |].
          intros a Ha; rewrite (proj2 (Nat.leb_gt _ _)) by nia; reflexivity.
        - cbn [Rsum1]; rewrite IH by lia.
          destruct (Nat.eqb_spec (S K' mod b) 0) as [Hdiv | Hndiv].
          + assert (Hex : exists a0, (1 <= a0 <= N)%nat /\ (a0 * b = S K')%nat).
            { exists (S K' / b)%nat; pose proof (Nat.div_mod (S K') b ltac:(lia)); split; nia. }
            destruct Hex as [a0 [Ha0 Ha0b]].
            assert (Hstep : Rsum1 (fun a => if Nat.leb (a * b) (S K') then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N =
                            Rsum1 (fun a => if Nat.leb (a * b) K' then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N +
                            von_mangoldt b * proj (nat_cpow_neg (a0 * b) s)).
            { assert (Hadd' : Rsum1 (fun a => (if Nat.leb (a * b) K' then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) +
                                              (if Nat.eqb a a0 then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0)) N =
                              Rsum1 (fun a => if Nat.leb (a * b) (S K') then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N).
              { apply Rsum1_ext; intros a Ha; destruct (Nat.eqb_spec a a0) as [-> | Hne].
                - rewrite (proj2 (Nat.leb_gt _ _)) by lia; rewrite (proj2 (Nat.leb_le _ _)) by lia; ring.
                - destruct (Nat.leb_spec (a * b) K'); [rewrite (proj2 (Nat.leb_le _ _)) by lia; ring |
                                                       rewrite (proj2 (Nat.leb_gt _ _)) by nia; ring]. }
              rewrite <- Hadd', Rsum1_add; f_equal.
              assert (Hsing : forall m, (a0 <= m)%nat ->
                Rsum1 (fun a => if Nat.eqb a a0 then von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) m =
                von_mangoldt b * proj (nat_cpow_neg (a0 * b) s)).
              { intros m Hm; induction m as [| m' IHm]; [lia |].
                cbn [Rsum1]; destruct (Nat.eqb_spec (S m') a0) as [<- | Hne].
                - rewrite (Rsum1_ext _ (fun _ => 0)) by (intros j Hj; rewrite (proj2 (Nat.eqb_neq _ _)) by lia; reflexivity).
                  rewrite Rsum1_const; ring.
                - rewrite IHm by lia; ring. }
              apply Hsing; lia. }
            rewrite Hstep, Ha0b; reflexivity.
          + rewrite Rplus_0_r; apply Rsum1_ext; intros a Ha.
            destruct (Nat.leb_spec (a * b) K') as [Hle | Hgt].
            * rewrite (proj2 (Nat.leb_le _ _)) by lia; reflexivity.
            * rewrite (proj2 (Nat.leb_gt _ _)); [reflexivity |].
              destruct (Nat.eq_dec (a * b) (S K')) as [Heq | Hne]; [| lia].
              exfalso; apply Hndiv; rewrite <- Heq, Nat.Div0.mod_mul; reflexivity. }
      symmetry; apply Hcol; lia. }
    apply injective_projections.
    - rewrite !Csum1_fst.
      rewrite (Rsum1_ext (fun a => fst (Csum1 _ N))
                         (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then von_mangoldt b * fst (nat_cpow_neg (a * b) s) else 0) N)).
      + rewrite (Rsum1_ext (fun n => fst (c_mul (ln (INR n), 0) (nat_cpow_neg n s)))
                           (fun n => ln (INR n) * fst (nat_cpow_neg n s)))
          by (intros; unfold c_mul; cbn [fst snd]; ring).
        apply (Hcomp fst); intros; [unfold c_add; reflexivity | unfold c_mul; cbn [fst snd]; ring | reflexivity].
      + intros a Ha; rewrite Csum1_fst; apply Rsum1_ext; intros b Hb.
        destruct (Nat.leb (a * b) N); [unfold c_mul; cbn [fst snd]; ring | reflexivity].
    - rewrite !Csum1_snd.
      rewrite (Rsum1_ext (fun a => snd (Csum1 _ N))
                         (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then von_mangoldt b * snd (nat_cpow_neg (a * b) s) else 0) N)).
      + rewrite (Rsum1_ext (fun n => snd (c_mul (ln (INR n), 0) (nat_cpow_neg n s)))
                           (fun n => ln (INR n) * snd (nat_cpow_neg n s)))
          by (intros; unfold c_mul; cbn [fst snd]; ring).
        apply (Hcomp snd); intros; [unfold c_add; reflexivity | unfold c_mul; cbn [fst snd]; ring | reflexivity].
      + intros a Ha; rewrite Csum1_snd; apply Rsum1_ext; intros b Hb.
        destruct (Nat.leb (a * b) N); [unfold c_mul; cbn [fst snd]; ring | reflexivity]. }
  rewrite Hmatch; unfold c_sub, c_add; cbn [fst snd]; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma zeta_mul_vm_diff_bound : forall s M,
  (1 <= M)%nat ->
  c_abs (c_sub (c_mul (zeta_partial s (M * M)) (von_mangoldt_partial s (M * M)))
               (neg_zeta_deriv_partial s (M * M))) <=
  (Rsum1 (fun a => exp (- fst s * ln (INR a))) (M * M) - Rsum1 (fun a => exp (- fst s * ln (INR a))) M) *
  Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) (M * M) +
  Rsum1 (fun a => exp (- fst s * ln (INR a))) (M * M) *
  (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) (M * M) -
   Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M).
Proof.
  intros s M HM.
  set (N := (M * M)%nat).
  rewrite zeta_mul_vm_conv_diff.
  eapply Rle_trans; [apply Csum1_abs_le |].
  assert (H1 : Rsum1 (fun a => c_abs (Csum1 (fun b => if Nat.leb (a * b) N then c_zero else c_mul (von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N)) N <=
               Rsum1 (fun a => Rsum1 (fun b =>
                 if Nat.leb (a * b) N then 0
                 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N).
  { apply Rsum1_le; intros a Ha; eapply Rle_trans; [apply Csum1_abs_le |].
    apply Rsum1_le; intros b Hb; destruct (Nat.leb (a * b) N).
    - unfold c_abs, c_norm2, c_zero; cbn [fst snd]; rewrite Rmult_0_l, Rplus_0_r, sqrt_0; lra.
    - rewrite c_abs_mul, nat_cpow_neg_abs.
      assert (Hvm : c_abs (von_mangoldt b, 0) = von_mangoldt b).
      { unfold c_abs, c_norm2; cbn [fst snd]; rewrite Rmult_0_l, Rplus_0_r, sqrt_square by apply von_mangoldt_nonneg; reflexivity. }
      rewrite Hvm, mult_INR, ln_mult by (apply lt_0_INR; lia).
      replace (- fst s * (ln (INR a) + ln (INR b))) with (- fst s * ln (INR a) + - fst s * ln (INR b)) by ring.
      rewrite exp_plus; lra. }
  eapply Rle_trans; [exact H1 |].
  assert (Hle : (M <= N)%nat) by (unfold N; nia).
  rewrite (Rsum1_split _ M N Hle).
  assert (Hpart1 : Rsum1 (fun a => Rsum1 (fun b =>
                     if Nat.leb (a * b) N then 0
                     else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) M <=
                   Rsum1 (fun a => exp (- fst s * ln (INR a))) N *
                   (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N -
                    Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M)).
  { assert (Hinner : Rsum1 (fun a => Rsum1 (fun b =>
                       if Nat.leb (a * b) N then 0
                       else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) M <=
                     Rsum1 (fun a => exp (- fst s * ln (INR a)) *
                       (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N -
                        Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M)) M).
    { apply Rsum1_le; intros a Ha.
      rewrite (Rsum1_split _ M N Hle).
      assert (Hz : Rsum1 (fun b => if Nat.leb (a * b) N then 0
                     else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) M = 0).
      { rewrite (Rsum1_ext _ (fun _ => 0)); [rewrite Rsum1_const; ring |].
        intros b Hb; rewrite (proj2 (Nat.leb_le _ _)) by (unfold N; nia); reflexivity. }
      rewrite Hz, Rplus_0_l.
      rewrite (Rsum1_split (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M N Hle).
      ring_simplify (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M +
                     Rsum1 (fun b => von_mangoldt (M + b) * exp (- fst s * ln (INR (M + b)))) (N - M) -
                     Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M).
      rewrite <- Rsum1_scale; apply Rsum1_le; intros k Hk.
      destruct (Nat.leb (a * (M + k)) N); [| lra].
      apply Rmult_le_pos; [left; apply exp_pos | apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]]. }
    eapply Rle_trans; [exact Hinner |].
    rewrite (Rsum1_ext _ (fun a => (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N -
                                    Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M) *
                                   exp (- fst s * ln (INR a)))) by (intros; ring).
    rewrite Rsum1_scale, Rmult_comm.
    apply Rmult_le_compat_r.
    - rewrite (Rsum1_split _ M N Hle).
      assert (Hnn : 0 <= Rsum1 (fun k => von_mangoldt (M + k) * exp (- fst s * ln (INR (M + k)))) (N - M)).
      { rewrite <- (Rmult_0_r (INR (N - M))), <- Rsum1_const; apply Rsum1_le; intros k _.
        apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]. }
      lra.
    - rewrite (Rsum1_split _ M N Hle).
      assert (Hnn : 0 <= Rsum1 (fun k => exp (- fst s * ln (INR (M + k)))) (N - M)).
      { rewrite <- (Rmult_0_r (INR (N - M))), <- Rsum1_const; apply Rsum1_le; intros k _; left; apply exp_pos. }
      lra. }
  assert (Hpart2 : Rsum1 (fun k => Rsum1 (fun b =>
                     if Nat.leb ((M + k) * b) N then 0
                     else exp (- fst s * ln (INR (M + k))) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) (N - M) <=
                   (Rsum1 (fun a => exp (- fst s * ln (INR a))) N - Rsum1 (fun a => exp (- fst s * ln (INR a))) M) *
                   Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N).
  { rewrite (Rsum1_split (fun a => exp (- fst s * ln (INR a))) M N Hle).
    ring_simplify (Rsum1 (fun a => exp (- fst s * ln (INR a))) M +
                   Rsum1 (fun k => exp (- fst s * ln (INR (M + k)))) (N - M) -
                   Rsum1 (fun a => exp (- fst s * ln (INR a))) M).
    rewrite Rmult_comm, <- Rsum1_scale; apply Rsum1_le; intros k Hk.
    rewrite Rmult_comm with (r2 := exp (- fst s * ln (INR (M + k)))), <- Rsum1_scale; apply Rsum1_le; intros b Hb.
    destruct (Nat.leb ((M + k) * b) N); [| lra].
    apply Rmult_le_pos; [left; apply exp_pos | apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]]. }
  lra.
Qed.

(** ========================================================================= *)
(** 3. MAIN THEOREMS: -zeta'(s)/zeta(s) = sum Lambda(n) n^(-s) ON Re(s) > 1   *)
(** ========================================================================= *)

Lemma c_lim_mul_pair : forall (u v : nat -> C) U V,
  c_lim u U -> c_lim v V ->
  c_lim (fun n => c_mul (u n) (v n)) (c_mul U V).
Proof.
  intros u v [Ur Ui] [Vr Vi] [Hure Huim] [Hvre Hvim].
  split; unfold c_mul; cbn [fst snd].
  - apply CV_minus; apply CV_mult; assumption.
  - apply CV_plus; apply CV_mult; assumption.
Qed.

Lemma real_dirichlet_pos_fst : forall f sg N,
  fst (dirichlet_partial (fun n => (f n, 0)) (sg, 0) N) =
  Rsum1 (fun n => f n * exp (- sg * ln (INR n))) N.
Proof.
  intros f sg N; rewrite Csum1_eq_dirichlet, Csum1_fst; apply Rsum1_ext; intros n Hn.
  unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp, c_mul; cbn [fst snd].
  replace (- 0 * ln (INR n)) with 0 by ring; rewrite cos_0, sin_0.
  replace ((- sg * ln (INR n) - 0) / 1) with (- sg * ln (INR n)) by field; ring.
Qed.

Lemma nonneg_Rsum1_cv_tail_small : forall f L,
  (forall n, (1 <= n)%nat -> 0 <= f n) ->
  Un_cv (Rsum1 f) L ->
  (forall N, Rsum1 f N <= L) /\
  (forall eps, 0 < eps -> exists M0, forall M, (M0 <= M)%nat ->
     Rsum1 f (M * M) - Rsum1 f M < eps).
Proof.
  intros f L Hf Hcv.
  assert (Hmono : forall a b, (a <= b)%nat -> Rsum1 f a <= Rsum1 f b).
  { intros a b Hab; rewrite (Rsum1_split f a b Hab).
    assert (Hnn : 0 <= Rsum1 (fun k => f (a + k)%nat) (b - a)).
    { rewrite <- (Rmult_0_r (INR (b - a))), <- Rsum1_const; apply Rsum1_le; intros k Hk; apply Hf; lia. }
    lra. }
  assert (HleL : forall N, Rsum1 f N <= L).
  { intros N; destruct (Rle_lt_dec (Rsum1 f N) L) as [Hok | Hgt]; [exact Hok | exfalso].
    destruct (Hcv ((Rsum1 f N - L) / 2) ltac:(lra)) as [K HK].
    pose proof (HK (Nat.max K N) ltac:(lia)) as Hd; unfold R_dist in Hd.
    pose proof (Hmono N (Nat.max K N) ltac:(lia)).
    unfold Rabs in Hd; destruct (Rcase_abs _) in Hd; lra. }
  split; [exact HleL |].
  intros eps Heps; destruct (Hcv (eps / 2) ltac:(lra)) as [M0 HM0].
  exists (Nat.max M0 1); intros M HM.
  pose proof (HM0 M ltac:(lia)) as Hd; unfold R_dist in Hd.
  pose proof (HleL (M * M)%nat) as Hsq; pose proof (HleL M) as Hm.
  unfold Rabs in Hd; destruct (Rcase_abs _) in Hd; lra.
Qed.

Theorem zeta_mul_von_mangoldt_eq_neg_deriv : forall s Z V D,
  1 < fst s ->
  c_lim (zeta_partial s) Z ->
  c_lim (von_mangoldt_partial s) V ->
  c_lim (neg_zeta_deriv_partial s) D ->
  c_mul Z V = D.
Proof.
  intros [sg t] Z V D Hsg HZ HV HD; cbn [fst] in Hsg.
  destruct (zeta_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg)) as [Zr HZr].
  destruct (von_mangoldt_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg)) as [Vr HVr].
  assert (HZ_cv : Un_cv (Rsum1 (fun a => exp (- sg * ln (INR a)))) (fst Zr)).
  { destruct HZr as [Hre _]; intros e He; destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    pose proof (HN n Hn) as H1.
    assert (Heq : fst (zeta_partial (sg, 0) n) = Rsum1 (fun a => exp (- sg * ln (INR a))) n).
    { rewrite Csum1_eq_zeta, Csum1_fst; apply Rsum1_ext; intros a Ha.
      unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp, c_mul, c_one; cbn [fst snd].
      replace (- 0 * ln (INR a)) with 0 by ring; rewrite cos_0, sin_0.
      replace ((- sg * ln (INR a) - 0) / 1) with (- sg * ln (INR a)) by field; ring. }
    rewrite Heq in H1; exact H1. }
  assert (HV_cv : Un_cv (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b)))) (fst Vr)).
  { destruct HVr as [Hre _]; intros e He; destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    pose proof (HN n Hn) as H1; unfold von_mangoldt_partial in H1.
    rewrite real_dirichlet_pos_fst in H1; exact H1. }
  destruct (nonneg_Rsum1_cv_tail_small (fun a => exp (- sg * ln (INR a))) (fst Zr)
              (fun a _ => Rlt_le _ _ (exp_pos _)) HZ_cv) as [HZ_le HZ_tail].
  destruct (nonneg_Rsum1_cv_tail_small (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (fst Vr)
              (fun b _ => Rmult_le_pos _ _ (von_mangoldt_nonneg b) (Rlt_le _ _ (exp_pos _))) HV_cv) as [HV_le HV_tail].
  assert (HZr0 : 0 <= fst Zr) by (pose proof (HZ_le 0%nat); cbn [Rsum1] in *; lra).
  assert (HVr0 : 0 <= fst Vr) by (pose proof (HV_le 0%nat); cbn [Rsum1] in *; lra).
  assert (Hdiff_zero : c_abs (c_sub (c_mul Z V) D) = 0).
  { destruct (Req_dec (c_abs (c_sub (c_mul Z V) D)) 0) as [H0 | Hnz]; [exact H0 | exfalso].
    assert (Hpos : 0 < c_abs (c_sub (c_mul Z V) D)) by (pose proof (c_abs_nonneg (c_sub (c_mul Z V) D)); lra).
    set (eps := c_abs (c_sub (c_mul Z V) D) / 4).
    assert (Heps : 0 < eps) by (unfold eps; lra).
    pose proof (c_lim_mul_pair _ _ Z V HZ HV) as HZV.
    assert (HM1 : exists M1, forall M, (M1 <= M)%nat ->
      c_abs (c_sub (c_mul (zeta_partial (sg, t) (M * M)) (von_mangoldt_partial (sg, t) (M * M))) (c_mul Z V)) < eps).
    { destruct HZV as [Hre Him].
      destruct (Hre (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Him (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 (Nat.max N2 1)); intros M HM.
      assert (Hsq : (Nat.max N1 N2 <= M * M)%nat) by nia.
      pose proof (HN1 (M * M)%nat ltac:(lia)) as H1; pose proof (HN2 (M * M)%nat ltac:(lia)) as H2; unfold R_dist in *.
      eapply Rle_lt_trans; [apply c_abs_le_re_im | unfold c_sub; cbn [fst snd]; lra]. }
    assert (HM2 : exists M2, forall M, (M2 <= M)%nat ->
      c_abs (c_sub (neg_zeta_deriv_partial (sg, t) (M * M)) D) < eps).
    { destruct HD as [Hre Him].
      destruct (Hre (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Him (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 (Nat.max N2 1)); intros M HM.
      assert (Hsq : (Nat.max N1 N2 <= M * M)%nat) by nia.
      pose proof (HN1 (M * M)%nat ltac:(lia)) as H1; pose proof (HN2 (M * M)%nat ltac:(lia)) as H2; unfold R_dist in *.
      eapply Rle_lt_trans; [apply c_abs_le_re_im | unfold c_sub; cbn [fst snd]; lra]. }
    set (B := fst Zr + fst Vr + 1).
    assert (HB : 0 < B) by (unfold B; lra).
    destruct (HZ_tail (eps / (2 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [M3 HM3].
    destruct (HV_tail (eps / (2 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [M4 HM4].
    destruct HM1 as [M1 HM1]; destruct HM2 as [M2 HM2].
    set (M := Nat.max (Nat.max M1 M2) (Nat.max M3 (Nat.max M4 1))).
    pose proof (HM1 M ltac:(unfold M; lia)) as Hc1.
    pose proof (HM2 M ltac:(unfold M; lia)) as Hc2.
    pose proof (HM3 M ltac:(unfold M; lia)) as Ht1.
    pose proof (HM4 M ltac:(unfold M; lia)) as Ht2.
    pose proof (zeta_mul_vm_diff_bound (sg, t) M ltac:(unfold M; lia)) as Hconv; cbn [fst] in Hconv.
    assert (Hconv_eps : c_abs (c_sub (c_mul (zeta_partial (sg, t) (M * M)) (von_mangoldt_partial (sg, t) (M * M)))
                                     (neg_zeta_deriv_partial (sg, t) (M * M))) <= eps).
    { eapply Rle_trans; [exact Hconv |].
      pose proof (HZ_le (M * M)%nat); pose proof (HV_le (M * M)%nat).
      assert (Hnn1 : 0 <= Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat - Rsum1 (fun a => exp (- sg * ln (INR a))) M).
      { rewrite (Rsum1_split _ M (M * M)%nat ltac:(unfold M; nia)).
        assert (0 <= Rsum1 (fun k => exp (- sg * ln (INR (M + k)))) (M * M - M)%nat)
          by (rewrite <- (Rmult_0_r (INR (M * M - M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; left; apply exp_pos); lra. }
      assert (Hnn2 : 0 <= Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat -
                          Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) M).
      { rewrite (Rsum1_split _ M (M * M)%nat ltac:(unfold M; nia)).
        assert (0 <= Rsum1 (fun k => von_mangoldt (M + k) * exp (- sg * ln (INR (M + k)))) (M * M - M)%nat)
          by (rewrite <- (Rmult_0_r (INR (M * M - M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]); lra. }
      assert (Hp1 : (Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat - Rsum1 (fun a => exp (- sg * ln (INR a))) M) *
                    Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat <= eps / (2 * B) * B)
        by (assert (0 <= Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat)
              by (rewrite <- (Rmult_0_r (INR (M * M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]);
            unfold B in *; nra).
      assert (Hp2 : Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat *
                    (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat -
                     Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) M) <= B * (eps / (2 * B)))
        by (assert (0 <= Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat)
              by (rewrite <- (Rmult_0_r (INR (M * M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; left; apply exp_pos);
            unfold B in *; nra).
      replace (eps / (2 * B) * B) with (eps / 2) in Hp1 by (field; lra).
      replace (B * (eps / (2 * B))) with (eps / 2) in Hp2 by (field; lra).
      lra. }
    assert (Htri : c_abs (c_sub (c_mul Z V) D) <=
                   c_abs (c_sub (c_mul (zeta_partial (sg, t) (M * M)) (von_mangoldt_partial (sg, t) (M * M))) (c_mul Z V)) +
                   c_abs (c_sub (c_mul (zeta_partial (sg, t) (M * M)) (von_mangoldt_partial (sg, t) (M * M)))
                                (neg_zeta_deriv_partial (sg, t) (M * M))) +
                   c_abs (c_sub (neg_zeta_deriv_partial (sg, t) (M * M)) D)).
    { replace (c_sub (c_mul Z V) D)
        with (c_add (c_add (c_sub (c_mul Z V) (c_mul (zeta_partial (sg, t) (M * M)) (von_mangoldt_partial (sg, t) (M * M))))
                           (c_sub (c_mul (zeta_partial (sg, t) (M * M)) (von_mangoldt_partial (sg, t) (M * M)))
                                  (neg_zeta_deriv_partial (sg, t) (M * M))))
                    (c_sub (neg_zeta_deriv_partial (sg, t) (M * M)) D))
        by (unfold c_sub, c_add; cbn [fst snd]; apply injective_projections; cbn [fst snd]; ring).
      eapply Rle_trans; [apply c_abs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r, c_abs_triang |].
      rewrite (c_abs_sub_sym (c_mul Z V)); lra. }
    unfold eps in *; lra. }
  pose proof (proj2 (proj2 (c_is_zero_iff_norm (c_sub (c_mul Z V) D))) Hdiff_zero) as Hz.
  unfold c_is_zero, c_sub, c_zero in Hz.
  apply injective_projections;
    [pose proof (f_equal fst Hz) as H1; cbn [fst] in H1; lra |
     pose proof (f_equal snd Hz) as H2; cbn [snd] in H2; lra].
Qed.

Theorem von_mangoldt_eq_neg_log_deriv : forall s Z V D,
  1 < fst s ->
  c_lim (zeta_partial s) Z ->
  c_lim (von_mangoldt_partial s) V ->
  c_lim (neg_zeta_deriv_partial s) D ->
  V = c_mul D (c_inv Z).
Proof.
  intros s Z V D Hsg HZ HV HD.
  pose proof (zeta_mul_von_mangoldt_eq_neg_deriv s Z V D Hsg HZ HV HD) as Hmul.
  pose proof (zeta_nonzero_re_gt_1 s Z Hsg HZ) as Hnz.
  rewrite <- Hmul.
  assert (Hinv : c_mul Z (c_inv Z) = c_one) by (apply c_mul_inv_r; intros Hz; apply Hnz; rewrite Hz; unfold c_is_zero, c_zero; simpl; split; ring).
  replace (c_mul (c_mul Z V) (c_inv Z)) with (c_mul V (c_mul Z (c_inv Z)))
    by (unfold c_mul; cbn [fst snd]; apply injective_projections; cbn [fst snd]; ring).
  rewrite Hinv; unfold c_mul, c_one; cbn [fst snd]; apply injective_projections; cbn [fst snd]; ring.
Qed.

(** ========================================================================= *)
(** 4. 3-4-1 LOG-DERIVATIVE POSITIVITY ON Re(s) > 1                           *)
(** ========================================================================= *)

Theorem von_mangoldt_341_nonneg : forall sg theta V0 V1 V2,
  1 < sg ->
  c_lim (von_mangoldt_partial (sg, 0)) V0 ->
  c_lim (von_mangoldt_partial (sg, theta)) V1 ->
  c_lim (von_mangoldt_partial (sg, 2 * theta)) V2 ->
  0 <= 3 * fst V0 + 4 * fst V1 + fst V2.
Proof.
  intros sg theta V0 V1 V2 Hsg [H0 _] [H1 _] [H2 _].
  assert (Hpart : forall N,
    0 <= 3 * fst (von_mangoldt_partial (sg, 0) N) +
         4 * fst (von_mangoldt_partial (sg, theta) N) +
             fst (von_mangoldt_partial (sg, 2 * theta) N)).
  { intros N; unfold von_mangoldt_partial; rewrite !Csum1_eq_dirichlet, !Csum1_fst.
    replace (3 * Rsum1 (fun n => fst (c_mul (von_mangoldt n, 0) (nat_cpow_neg n (sg, 0)))) N +
             4 * Rsum1 (fun n => fst (c_mul (von_mangoldt n, 0) (nat_cpow_neg n (sg, theta)))) N +
                 Rsum1 (fun n => fst (c_mul (von_mangoldt n, 0) (nat_cpow_neg n (sg, 2 * theta)))) N)
      with (Rsum1 (fun n => von_mangoldt n * exp (- sg * ln (INR n)) *
                            (3 + 4 * cos (- theta * ln (INR n)) + cos (2 * (- theta * ln (INR n))))) N).
    - rewrite <- (Rmult_0_r (INR N)), <- Rsum1_const; apply Rsum1_le; intros n Hn.
      apply Rmult_le_pos; [apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos] |
                           apply trig_341_nonneg].
    - rewrite <- !Rsum1_scale, <- !Rsum1_add; apply Rsum1_ext; intros n Hn.
      unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp, c_mul; cbn [fst snd].
      replace (- 0 * ln (INR n)) with 0 by ring; rewrite cos_0.
      replace ((- sg * ln (INR n) - 0) / 1) with (- sg * ln (INR n)) by field.
      replace (- (2 * theta) * ln (INR n)) with (2 * (- theta * ln (INR n))) by ring; ring. }
  destruct (Rle_lt_dec 0 (3 * fst V0 + 4 * fst V1 + fst V2)) as [Hok | Hneg]; [exact Hok | exfalso].
  set (eps := - (3 * fst V0 + 4 * fst V1 + fst V2) / 16).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (H0 eps Heps) as [N0 HN0]; destruct (H1 eps Heps) as [N1 HN1]; destruct (H2 eps Heps) as [N2 HN2].
  set (N := Nat.max N0 (Nat.max N1 N2)).
  pose proof (HN0 N ltac:(unfold N; lia)) as D0; pose proof (HN1 N ltac:(unfold N; lia)) as D1; pose proof (HN2 N ltac:(unfold N; lia)) as D2.
  pose proof (Hpart N) as Hp; unfold R_dist, Rabs in *.
  destruct (Rcase_abs _) in D0; destruct (Rcase_abs _) in D1; destruct (Rcase_abs _) in D2; unfold eps in *; lra.
Qed.
