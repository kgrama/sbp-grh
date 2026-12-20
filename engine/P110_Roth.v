(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P110_Roth.v — Roth's Theorem Composed on the SBP Cylinder Stack.
 *
 *  Pure top-level composition (zero duplicated helpers, zero [vm_compute],
 *  zero [Admitted], zero custom [Axiom]):
 *    - N15_VonMangoldtLine        (`ln_le_compat`)
 *    - N17_SiegelPigeonholeLine   (`siegel_lemma`, `mat_vec_Z`)
 *    - N18_LiouvilleLine          (`effective_liouville_quadratic`,
 *                                  `sqrt2_irrational_Z`)
 *    - P01_BaseVariantCylinder    (`bv_rho`)
 *    - P02b_PrimePositionCylinder (`pp_rho`)
 *    - P87t_RamanujanCFError      (`gcf_p`, `gcf_q`, `gcf_step_diff`)
 *    - P109_ABC                   (`abc_conjecture`)
 *    - P110a_ABCRothBridge        (`abc_implies_nth_root_lower`)
 *
 *  Proved here:
 *    1. `roth_iff_cylinder_form` & `roth_cylinder_base_invariant`:
 *       exact equivalence between Roth's inequality and the linear SBP
 *       cylinder form in every base `0 < lnB`.
 *    2. `effective_roth_quadratic` & `effective_roth_sqrt2`:
 *       unconditional, effective Roth for all quadratic irrationals (`d = 2`),
 *       instantiated for `sqrt 2`.
 *    3. `abc_implies_roth_nth_root`:
 *       `P109_ABC.abc_conjecture` implies `roth_statement (m^(1/n))` for
 *       every irrational `n`-th root (`m >= 2`, `n >= 2`).
 *    4. `roth_cf_regular_step_gap` & `roth_siegel_auxiliary_exists`:
 *       regular CF convergent gap `1 / (q_k * q_{k+1})` and universal Siegel
 *       integer-kernel existence.
 *
 *  Note: Full unconditional Roth for arbitrary degree `d >= 3` (which needs
 *  Roth's multivariate index lemma) is not claimed here; unconditional
 *  effective Roth is proved for `d = 2`, and conditional Roth from ABC is
 *  proved for all irrational `n`-th roots.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Rseries Rpower Lra Arith PeanoNat ZArith List Lia.
From SBP Require Import N15_VonMangoldtLine N17_SiegelPigeonholeLine
                        N18_LiouvilleLine P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder P03e_HalfSpacePolyhedron
                        P87t_RamanujanCFError
                        P109_ABC P110a_ABCRothBridge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ROTH'S STATEMENT & EXACT SBP CYLINDER EQUIVALENCE                      *)
(** ========================================================================= *)

Definition roth_statement (alpha : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall (p : Z) (q : nat), (1 <= q)%nat ->
        alpha <> IZR p / INR q ->
        C / Rpower (INR q) (2 + eps) <= Rabs (alpha - IZR p / INR q).

Definition roth_cylinder_form (lnB alpha : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists c0 : R,
      forall (p : Z) (q : nat), (1 <= q)%nat ->
        alpha <> IZR p / INR q ->
        c0 - (2 + eps) * pp_rho lnB q <=
        ln (Rabs (alpha - IZR p / INR q)) / lnB.

Theorem roth_iff_cylinder_form : forall lnB alpha,
  0 < lnB ->
  (roth_statement alpha <-> roth_cylinder_form lnB alpha).
Proof.
  intros lnB alpha HlnB. split.
  - intros Hroth eps Heps.
    destruct (Hroth eps Heps) as [C0 [HC Hbound]].
    exists (ln C0 / lnB).
    intros p q Hq Hne.
    pose proof (Hbound p q Hq Hne) as Hle.
    assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
    assert (Hpow_pos : 0 < Rpower (INR q) (2 + eps)) by (unfold Rpower; apply exp_pos).
    assert (Hlhs_pos : 0 < C0 / Rpower (INR q) (2 + eps)) by (apply Rdiv_lt_0_compat; lra).
    apply (ln_le_compat _ _ Hlhs_pos) in Hle.
    unfold Rdiv in Hle at 1.
    rewrite ln_mult, ln_Rinv in Hle by (try apply Rinv_0_lt_compat; lra).
    unfold Rpower in Hle. rewrite ln_exp in Hle.
    unfold pp_rho, pp_cyl; cbn [bv_rho].
    assert (Hinv : 0 < / lnB) by (apply Rinv_0_lt_compat; exact HlnB).
    replace (ln C0 / lnB - (2 + eps) * (ln (INR q) / lnB))
      with ((ln C0 + - ((2 + eps) * ln (INR q))) * / lnB) by (field; lra).
    unfold Rdiv. nra.
  - intros Hcyl eps Heps.
    destruct (Hcyl eps Heps) as [c0 Hbound].
    exists (exp (c0 * lnB)). split; [apply exp_pos |].
    intros p q Hq Hne.
    pose proof (Hbound p q Hq Hne) as Hle.
    assert (Habs_pos : 0 < Rabs (alpha - IZR p / INR q))
      by (apply Rabs_pos_lt; intros H0; apply Hne; lra).
    unfold pp_rho, pp_cyl in Hle; cbn [bv_rho] in Hle.
    pose proof (Rmult_le_compat_r lnB _ _ ltac:(lra) Hle) as Hle'.
    replace (ln (Rabs (alpha - IZR p / INR q)) / lnB * lnB)
      with (ln (Rabs (alpha - IZR p / INR q))) in Hle' by (field; lra).
    replace ((c0 - (2 + eps) * (ln (INR q) / lnB)) * lnB)
      with (c0 * lnB - (2 + eps) * ln (INR q)) in Hle' by (field; lra).
    replace (exp (c0 * lnB) / Rpower (INR q) (2 + eps))
      with (exp (c0 * lnB - (2 + eps) * ln (INR q))).
    + rewrite <- (exp_ln _ Habs_pos).
      destruct (Rle_lt_or_eq_dec _ _ Hle') as [Hlt | ->];
        [left; apply exp_increasing; exact Hlt | right; reflexivity].
    + unfold Rpower, Rdiv. rewrite <- exp_Ropp, <- exp_plus. f_equal; ring.
Qed.

Theorem roth_cylinder_base_invariant : forall lnB1 lnB2 alpha,
  0 < lnB1 -> 0 < lnB2 ->
  (roth_cylinder_form lnB1 alpha <-> roth_cylinder_form lnB2 alpha).
Proof.
  intros lnB1 lnB2 alpha H1 H2.
  rewrite <- (roth_iff_cylinder_form lnB1 alpha H1).
  rewrite <- (roth_iff_cylinder_form lnB2 alpha H2).
  reflexivity.
Qed.

(** ========================================================================= *)
(** 2. EFFECTIVE QUADRATIC ROTH (VIA N18_LiouvilleLine)                       *)
(** ========================================================================= *)

Theorem effective_roth_quadratic : forall (a b c : Z) (alpha : R),
  IZR a * alpha * alpha + IZR b * alpha + IZR c = 0 ->
  (forall (p : Z) (q : nat), (1 <= q)%nat ->
     (a * p * p + b * p * Z.of_nat q + c * Z.of_nat q * Z.of_nat q <> 0)%Z) ->
  roth_statement alpha.
Proof.
  intros a b c alpha Hroot Hirr eps Heps.
  set (C0 := Rmin 1 (/ (Rabs (IZR a) * (2 * Rabs alpha + 1) + Rabs (IZR b) + 1))).
  destruct (effective_liouville_quadratic a b c alpha Hroot Hirr) as [HC Hbound].
  fold C0 in HC, Hbound.
  exists C0. split; [exact HC |].
  intros p q Hq _.
  apply Rle_trans with (C0 / (INR q * INR q)); [| apply Hbound; exact Hq].
  assert (Hq1 : 1 <= INR q) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hpow : INR q * INR q <= Rpower (INR q) (2 + eps)).
  { replace (INR q * INR q) with (Rpower (INR q) 2).
    - unfold Rpower.
      assert (Hln : 0 <= ln (INR q)) by (rewrite <- ln_1; apply ln_le_compat; lra).
      destruct (Req_dec (ln (INR q)) 0) as [Hz | Hnz];
        [rewrite Hz; right; f_equal; ring | left; apply exp_increasing; nra].
    - unfold Rpower. replace (2 * ln (INR q)) with (ln (INR q) + ln (INR q)) by ring.
      rewrite exp_plus, exp_ln by lra. reflexivity. }
  unfold Rdiv. apply Rmult_le_compat_l; [lra | apply Rinv_le_contravar; nra].
Qed.

Theorem effective_roth_sqrt2 : roth_statement (sqrt 2).
Proof.
  apply (effective_roth_quadratic 1 0 (-2) (sqrt 2)).
  - rewrite Rmult_1_l, sqrt_sqrt by lra. lra.
  - exact sqrt2_irrational_Z.
Qed.

(** ========================================================================= *)
(** 3. ABC IMPLIES ROTH FOR IRRATIONAL n-TH ROOTS (VIA P110a_ABCRothBridge)   *)
(** ========================================================================= *)

Theorem abc_implies_roth_nth_root : forall (m n : nat),
  abc_conjecture ->
  (2 <= m)%nat -> (2 <= n)%nat ->
  let alpha := Rpower (INR m) (/ INR n) in
  (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
  roth_statement alpha.
Proof.
  intros m n Habc Hm Hn alpha Hirr eps Heps.
  destruct (abc_implies_nth_root_lower m n Habc Hm Hn Hirr eps Heps) as [C0 [HC Hbound]].
  exists C0. split; [exact HC | intros p q Hq _; apply Hbound; exact Hq].
Qed.

(** ========================================================================= *)
(** 4. CONTINUED-FRACTION CONVERGENT GAP & SIEGEL AUXILIARY CONNECTION        *)
(** ========================================================================= *)

Theorem roth_cf_regular_step_gap : forall (b : nat -> R) (k : nat),
  0 < gcf_q (fun _ => 1) b k ->
  0 < gcf_q (fun _ => 1) b (S k) ->
  Rabs (gcf_p (fun _ => 1) b (S k) / gcf_q (fun _ => 1) b (S k)
        - gcf_p (fun _ => 1) b k / gcf_q (fun _ => 1) b k)
  = / (gcf_q (fun _ => 1) b k * gcf_q (fun _ => 1) b (S k)).
Proof.
  intros b k Hq0 Hq1.
  rewrite gcf_step_diff by lra.
  assert (Hprod1 : Rprod_from1 (fun _ => 1) (S k) = 1).
  { clear. induction (S k) as [| m IH]; cbn [Rprod_from1]; [reflexivity | rewrite IH; ring]. }
  assert (Hpow1 : Rabs ((- 1) ^ k) = 1).
  { clear. induction k as [| m IH]; cbn [pow]; [apply Rabs_R1 |].
    rewrite Rabs_mult, IH. replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra); ring. }
  rewrite Hprod1, Rmult_1_r.
  unfold Rdiv. rewrite Rabs_mult, Hpow1, Rmult_1_l.
  apply Rabs_pos_eq. left; apply Rinv_0_lt_compat; nra.
Qed.

Theorem roth_siegel_auxiliary_exists : forall (M N B H : nat) (A : list (list Z)),
  length A = M ->
  (forall r, In r A -> length r = N /\ forall a, In a r -> (Z.abs a <= Z.of_nat B)%Z) ->
  ((2 * (N * B * H) + 1) ^ M < (S H) ^ N)%nat ->
  exists x : list Z,
    length x = N /\
    x <> repeat 0%Z N /\
    mat_vec_Z A x = repeat 0%Z M /\
    (forall v, In v x -> (Z.abs v <= Z.of_nat H)%Z).
Proof.
  exact siegel_lemma.
Qed.

(** ========================================================================= *)
(** 5. P01 UNIT-FRAME REBASE & P03e HALF-SPACE POLYHEDRON FOR ROTH            *)
(** ========================================================================= *)

(** Rebasing to [lnB := ln (INR q)] (for [2 <= q]) places [q^(2 + eps)] at
    fixed variant coordinate [2 + eps], giving an exact [<->] for Roth's
    inequality on the unit frame. *)
Theorem roth_unit_frame_rebase_iff : forall alpha (p : Z) (q : nat) C0 eps,
  (2 <= q)%nat -> 0 < C0 -> alpha <> IZR p / INR q ->
  (C0 / Rpower (INR q) (2 + eps) <= Rabs (alpha - IZR p / INR q) <->
   (ln (/ Rabs (alpha - IZR p / INR q)) - ln (/ C0)) / ln (INR q) <=
   bv_rho (bvcyl_unit_frame (INR q) (2 + eps))).
Proof.
  intros alpha p q C0 eps Hq HC Hne.
  set (d := Rabs (alpha - IZR p / INR q)).
  assert (Hq1 : 1 < INR q) by (replace 1 with (INR 1) by reflexivity; apply lt_INR; lia).
  assert (Hd_pos : 0 < d) by (unfold d; apply Rabs_pos_lt; intros H0; apply Hne; lra).
  assert (HinvC : 0 < / C0) by (apply Rinv_0_lt_compat; exact HC).
  assert (HinvD : 0 < / d) by (apply Rinv_0_lt_compat; exact Hd_pos).
  rewrite <- (bvcyl_unit_frame_scale_le_iff (INR q) (/ C0) (/ d) (2 + eps) Hq1 HinvC HinvD).
  set (E := exp ((2 + eps) * ln (INR q))).
  assert (HE : 0 < E) by (unfold E; apply exp_pos).
  unfold Rpower; fold E. split; intros H.
  - assert (H1 : C0 <= d * E).
    { pose proof (Rmult_le_compat_r E (C0 / E) d ltac:(lra) H) as Hm.
      replace (C0 / E * E) with C0 in Hm by (field; lra); exact Hm. }
    apply Rmult_le_reg_l with (r := d); [exact Hd_pos |].
    apply Rmult_le_reg_l with (r := C0); [exact HC |].
    replace (C0 * (d * / d)) with C0 by (field; lra).
    replace (C0 * (d * (/ C0 * E))) with (d * E) by (field; lra).
    exact H1.
  - assert (H1 : C0 <= d * E).
    { pose proof (Rmult_le_compat_l (C0 * d) (/ d) (/ C0 * E) ltac:(nra) H) as Hm.
      replace (C0 * d * / d) with C0 in Hm by (field; lra).
      replace (C0 * d * (/ C0 * E)) with (d * E) in Hm by (field; lra).
      exact Hm. }
    apply Rmult_le_reg_r with (r := E); [exact HE |].
    replace (C0 / E * E) with C0 by (field; lra).
    exact H1.
Qed.

Theorem roth_ramanujan_cf_un_cv_bridge : forall (x : R) (b : nat -> R) (k : nat),
  0 < gcf_q (fun _ => 1) b k ->
  0 < gcf_q (fun _ => 1) b (S k) ->
  Un_cv (ram_exp_mobius x) (exp x) /\
  Rabs (gcf_p (fun _ => 1) b (S k) / gcf_q (fun _ => 1) b (S k)
        - gcf_p (fun _ => 1) b k / gcf_q (fun _ => 1) b k)
  = / (gcf_q (fun _ => 1) b k * gcf_q (fun _ => 1) b (S k)).
Proof.
  intros x b k Hq0 Hq1.
  split; [exact (ram_exp_mobius_cv_exp x) | exact (roth_cf_regular_step_gap b k Hq0 Hq1)].
Qed.

(** Exact 2-half-space Roth polyhedron in [[u_err; u_q]] at [(p, q)]:
    [u_err >= ln (/ d)], [u_q <= ln q], [u_err - (2 + eps) * u_q <= - ln C0],
    feasible IF AND ONLY IF [ln (/ d) - (2 + eps) * ln q <= - ln C0],
    i.e. [C0 / q^(2 + eps) <= |alpha - p/q|]. *)
Definition roth_polyhedron_2 (alpha : R) (p : Z) (q : nat) (C0 eps : R) : list HalfSpace :=
  [ mk_halfspace [1; - (2 + eps)] (- ln C0);
    mk_halfspace [- 1; 0] (- ln (/ Rabs (alpha - IZR p / INR q)));
    mk_halfspace [0; 1] (ln (INR q)) ].

Theorem roth_polyhedron_2_feasible_iff : forall alpha (p : Z) (q : nat) C0 eps,
  - 2 <= eps ->
  (exists u_err u_q, in_polyhedron (roth_polyhedron_2 alpha p q C0 eps) [u_err; u_q]) <->
  ln (/ Rabs (alpha - IZR p / INR q)) - (2 + eps) * ln (INR q) <= - ln C0.
Proof.
  intros alpha p q C0 eps Heps. split.
  - intros [u_err [u_q Hp]].
    unfold in_polyhedron, roth_polyhedron_2 in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
    nra.
  - intros Hle.
    exists (ln (/ Rabs (alpha - IZR p / INR q))), (ln (INR q)).
    unfold in_polyhedron, roth_polyhedron_2.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.
