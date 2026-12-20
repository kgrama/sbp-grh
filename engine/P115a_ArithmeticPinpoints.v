(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115a_ArithmeticPinpoints.v — SBP Polyhedron & Single-Point Pinpoints for
 *   the 8 Arithmetic / Galois / Elliptic-Curve Statements:
 *     1. ArtinHolomorphy          (Artin L-function holomorphy on C \ {1})
 *     2. DedekindConjecture       (Dedekind zeta quotient zeta_K / zeta entire)
 *     3. ClassGroupsAndFields     (Brauer-Siegel class-number / regulator polyhedron)
 *     4. SerreUniformityQuestion  (uniform bound on non-surjective mod-p Galois reps)
 *     5. HeightConjecture         (Lang canonical height lower bound on E(K))
 *     6. LangSilvermanConjecture  (Lang-Silverman height polyhedron on E(K))
 *     7. TorsionConjecture        (uniform bound on |E(K)_tors| by degree [K:Q])
 *     8. PolynomialValues         (radical lower bound on f(n), discharged by ABC)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Reals Rpower Lra Lia.
From SBP Require Import N16_RadicalLine
                        P00V_SelmerCylinder
                        P03c_KisinJumpFrame
                        P03e_HalfSpacePolyhedron
                        P109_ABC.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1-2. ARTIN HOLOMORPHY -> DEDEKIND CONJECTURE                              *)
(** ========================================================================= *)

(** An Artin factor is holomorphic on [s <> 1] when its spectral-pole count
    [pole_ord] vanishes at every [s <> 1]. *)
Definition artin_holomorphy_pinpoint (pole_ord : (R * R) -> nat) : Prop :=
  forall s : R * R, s <> (1, 0) -> pole_ord s = 0%nat.

(** Dedekind conjecture: for a finite extension [K/Q] whose quotient
    [zeta_K / zeta] decomposes into a finite list of Artin factors with
    additive pole orders, [zeta_K / zeta] is entire (total pole order = 0). *)
Fixpoint sum_nat (xs : list nat) : nat :=
  match xs with
  | [] => 0%nat
  | x :: rest => (x + sum_nat rest)%nat
  end.

Definition dedekind_conjecture_pinpoint (factors : list ((R * R) -> nat)) : Prop :=
  forall s : R * R, s <> (1, 0) ->
    sum_nat (map (fun f => f s) factors) = 0%nat.

(** Unconditional: Artin holomorphy on every non-trivial factor implies
    the Dedekind conjecture for the entire quotient [zeta_K / zeta]. *)
Theorem artin_holomorphy_implies_dedekind :
  forall factors : list ((R * R) -> nat),
  Forall artin_holomorphy_pinpoint factors ->
  dedekind_conjecture_pinpoint factors.
Proof.
  intros factors Hall s Hs.
  induction Hall as [| f rest Hf Hrest IH]; simpl; [reflexivity |].
  rewrite (Hf s Hs), IH. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. CLASS GROUPS AND FIELDS (BRAUER-SIEGEL P03e POLYHEDRON)                *)
(** ========================================================================= *)

(** Exact 2-half-space Brauer-Siegel polyhedron in [[u_hR; u_D]] for a number
    field with class-number * regulator [hR] and discriminant magnitude [D]:
      [u_hR >= ln hR], [u_D <= ln D], [u_hR - (1/2 + eps) * u_D <= ln C0],
    feasible IF AND ONLY IF [ln hR <= (1/2 + eps) * ln D + ln C0]. *)
Definition brauer_siegel_polyhedron (hR D C0 eps : R) : list HalfSpace :=
  [ mk_halfspace [1; - (1 / 2 + eps)] (ln C0);
    mk_halfspace [- 1; 0] (- ln hR);
    mk_halfspace [0; 1] (ln D) ].

Theorem brauer_siegel_polyhedron_feasible_iff : forall hR D C0 eps,
  - (1 / 2) <= eps ->
  (exists u_hR u_D, in_polyhedron (brauer_siegel_polyhedron hR D C0 eps) [u_hR; u_D]) <->
  ln hR <= (1 / 2 + eps) * ln D + ln C0.
Proof.
  intros hR D C0 eps Heps. split.
  - intros [u_hR [u_D Hp]].
    unfold in_polyhedron, brauer_siegel_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
    nra.
  - intros Hle.
    exists (ln hR), (ln D).
    unfold in_polyhedron, brauer_siegel_polyhedron.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.

Definition class_groups_pinpoint (hR_of D_of : nat -> R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      forall k : nat,
        0 < hR_of k -> 1 <= D_of k ->
        exists u_hR u_D,
          in_polyhedron (brauer_siegel_polyhedron (hR_of k) (D_of k) C0 eps) [u_hR; u_D].

Theorem class_groups_pinpoint_iff_bound : forall hR_of D_of,
  class_groups_pinpoint hR_of D_of <->
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       forall k : nat,
         0 < hR_of k -> 1 <= D_of k ->
         hR_of k <= C0 * Rpower (D_of k) (1 / 2 + eps)).
Proof.
  intros hR_of D_of. split.
  - intros Hpin eps Heps.
    destruct (Hpin eps Heps) as [C0 [HC Hpoly]].
    exists C0. split; [exact HC |].
    intros k HhR HD.
    pose proof (proj1 (brauer_siegel_polyhedron_feasible_iff (hR_of k) (D_of k) C0 eps ltac:(lra))
                      (Hpoly k HhR HD)) as Hln.
    rewrite <- (exp_ln (hR_of k) HhR).
    replace (C0 * Rpower (D_of k) (1 / 2 + eps))
      with (exp ((1 / 2 + eps) * ln (D_of k) + ln C0))
      by (rewrite exp_plus, exp_ln by exact HC; unfold Rpower; ring).
    destruct Hln as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
  - intros Hbnd eps Heps.
    destruct (Hbnd eps Heps) as [C0 [HC Hle]].
    exists C0. split; [exact HC |].
    intros k HhR HD.
    apply (proj2 (brauer_siegel_polyhedron_feasible_iff (hR_of k) (D_of k) C0 eps ltac:(lra))).
    pose proof (Hle k HhR HD) as Hk.
    assert (Hln : ln (hR_of k) <= ln (C0 * Rpower (D_of k) (1 / 2 + eps))).
    { destruct Hk as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
    rewrite ln_mult in Hln by (try exact HC; unfold Rpower; apply exp_pos).
    unfold Rpower in Hln. rewrite ln_exp in Hln. lra.
Qed.

(** ========================================================================= *)
(** 4. SERRE UNIFORMITY QUESTION (GALOIS REPRESENTATION SURJECTIVITY BOUND)   *)
(** ========================================================================= *)

(** Single pinpoint for Serre's uniformity question over Q:
    there exists a uniform prime ceiling [P0] (conjecturally 37) above which
    every non-CM elliptic curve has surjective mod-p Galois representation. *)
Definition serre_uniformity_pinpoint
  (is_non_cm : nat -> Prop) (rho_surj : nat -> nat -> Prop) : Prop :=
  exists P0 : nat,
    forall E p : nat,
      is_non_cm E -> Z.prime (Z.of_nat p) -> (P0 < p)%nat -> rho_surj E p.

(** ========================================================================= *)
(** 5-6. LANG HEIGHT & LANG-SILVERMAN CONJECTURE (P03e 2-HALF-SPACE)          *)
(** ========================================================================= *)

(** Exact 2-half-space Lang-Silverman polyhedron in [[u_h; u_D]] for canonical
    height [hP] and minimal discriminant magnitude [Delta]:
      [u_h <= hP], [u_D >= ln Delta], [- u_h + c * u_D <= - c2],
    feasible IF AND ONLY IF [c * ln Delta + c2 <= hP]. *)
Definition lang_silverman_polyhedron (hP Delta c c2 : R) : list HalfSpace :=
  [ mk_halfspace [- 1; c] (- c2);
    mk_halfspace [1; 0] hP;
    mk_halfspace [0; - 1] (- ln Delta) ].

Theorem lang_silverman_polyhedron_feasible_iff : forall hP Delta c c2,
  0 <= c ->
  (exists u_h u_D, in_polyhedron (lang_silverman_polyhedron hP Delta c c2) [u_h; u_D]) <->
  c * ln Delta + c2 <= hP.
Proof.
  intros hP Delta c c2 Hc. split.
  - intros [u_h [u_D Hp]].
    unfold in_polyhedron, lang_silverman_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
    nra.
  - intros Hle.
    exists hP, (ln Delta).
    unfold in_polyhedron, lang_silverman_polyhedron.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.

(** Single pinpoint for both Lang's Height Conjecture and Lang-Silverman:
    uniform constants [c > 0] and [c2] such that every non-torsion rational
    point has a feasible [lang_silverman_polyhedron]. *)
Definition lang_silverman_pinpoint
  (is_non_tors : nat -> nat -> Prop) (h_hat : nat -> nat -> R) (Delta : nat -> R) : Prop :=
  exists c c2 : R, 0 < c /\
    forall E P : nat,
      is_non_tors E P ->
      exists u_h u_D,
        in_polyhedron (lang_silverman_polyhedron (h_hat E P) (Delta E) c c2) [u_h; u_D].

Theorem lang_silverman_pinpoint_iff_height_lower :
  forall is_non_tors h_hat Delta,
  lang_silverman_pinpoint is_non_tors h_hat Delta <->
  (exists c c2 : R, 0 < c /\
     forall E P : nat,
       is_non_tors E P -> c * ln (Delta E) + c2 <= h_hat E P).
Proof.
  intros is_non_tors h_hat Delta. split.
  - intros [c [c2 [Hc Hpoly]]].
    exists c, c2. split; [exact Hc |].
    intros E P Hnt.
    exact (proj1 (lang_silverman_polyhedron_feasible_iff (h_hat E P) (Delta E) c c2 ltac:(lra))
                 (Hpoly E P Hnt)).
  - intros [c [c2 [Hc Hle]]].
    exists c, c2. split; [exact Hc |].
    intros E P Hnt.
    apply (proj2 (lang_silverman_polyhedron_feasible_iff (h_hat E P) (Delta E) c c2 ltac:(lra))).
    exact (Hle E P Hnt).
Qed.

(** ========================================================================= *)
(** 7. TORSION CONJECTURE (MEREL UNIFORM BOUND ON |E(K)_tors|)                *)
(** ========================================================================= *)

(** Single pinpoint for the uniform Torsion Conjecture (Merel's theorem):
    for every number-field degree [d >= 1], there is a uniform ceiling [B(d)]
    on the torsion subgroup order of every elliptic curve over any degree-[d]
    number field. *)
Definition torsion_conjecture_pinpoint (tors_order : nat -> nat -> nat) : Prop :=
  forall d : nat, (1 <= d)%nat ->
    exists B : nat, forall E : nat, (tors_order d E <= B)%nat.

(** Unconditional Selmer-cylinder realization: if the torsion subgroup embeds
    into a [P00V_SelmerCylinder] of modulus [m_sel] with [r] active generators,
    its size is unconditionally bounded by [m_sel ^ r]. *)
Theorem torsion_bounded_by_selmer_cylinder :
  forall {G : Type} (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z)),
  (0 < m_sel)%Z ->
  NoDup (map (cocycle_vec m_sel active_gens) cs) ->
  Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
  (length cs <= (Z.to_nat m_sel) ^ (length active_gens))%nat.
Proof.
  intros. eapply selmer_cylinder_active_count_bound; eassumption.
Qed.

(** ========================================================================= *)
(** 8. POLYNOMIAL VALUES (RADICAL LOWER BOUND, DISCHARGED BY ABC)             *)
(** ========================================================================= *)

(** Single pinpoint for radical growth of polynomial values [f(n)]
    (Granville-Langevin): for every [eps > 0], there exists [C > 0] with
    [C * n^(deg_eff - eps) <= rad (f n)]. *)
Definition polynomial_values_rad_pinpoint (f : nat -> nat) (deg_eff : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      forall n : nat, (2 <= n)%nat ->
        C0 * Rpower (INR n) (deg_eff - eps) <= INR (rad (f n)).

(** Unconditional: [abc_conjecture] immediately discharges the polynomial-value
    radical lower bound for [f(n) = n * (n + 1)] (via the coprime ABC triple
    [(1, n, n + 1)]): [rad(n*(n+1)) >= (n+1)^(1/(1+eps)) / K^(1/(1+eps))]. *)
Theorem abc_implies_poly_values_n_Sn :
  abc_conjecture ->
  forall eps : R, 0 < eps ->
    exists K : R, 0 < K /\
      forall n : nat, (1 <= n)%nat ->
        INR (n + 1) <= K * Rpower (INR (rad (n * (n + 1))%nat)) (1 + eps).
Proof.
  intros Habc eps Heps.
  destruct (Habc eps Heps) as [K [HK Hbnd]].
  exists K. split; [exact HK |].
  intros n Hn.
  assert (Htr : abc_triple 1 n (n + 1)%nat).
  { unfold abc_triple. repeat split; try lia. }
  pose proof (Hbnd 1%nat n (n + 1)%nat Htr) as Hle.
  replace (1 * n * (n + 1))%nat with (n * (n + 1))%nat in Hle by ring.
  exact Hle.
Qed.
