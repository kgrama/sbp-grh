(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115b_HigherAGPinpoints.v — SBP Polyhedron & Single-Point Pinpoints for
 *   the 10 Higher-Dimensional AG / Abelian & Shimura Variety Statements:
 *     1. BogomolovMiyaokaYau       (Chern-slope P03e polyhedron: c1^2 <= 3 * c2)
 *     2. BombieriLangConjecture    (non-Zariski-density outside proper locus Z)
 *     3. BombieriLangHeights       (P03e height ceiling outside exceptional Z)
 *     4. BombieriLangHypersurface  (deg d > n + 2 => K_X = d - n - 2 > 0)
 *     5. UniformBombieriLang       (uniform rational-point count outside Z)
 *     6. EffectiveFaltings         (P03e height polyhedron on genus >= 2 / abelian)
 *     7. EffectiveFaltingsCosets   (finite torsion-coset cover of X \cap Gamma)
 *     8. ShafarevichVarieties      (finite varieties with good reduction outside S)
 *     9. ZilberPinkConjecture      (finite special-subvariety cover of atypical locus)
 *    10. ZilberPinkHeights         (P03e height ceiling on atypical intersections)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia.
From SBP Require Import P03e_HalfSpacePolyhedron.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. BOGOMOLOV-MIYAOKA-YAU (P03e CHERN-SLOPE POLYHEDRON: c1^2 <= 3 * c2)    *)
(** ========================================================================= *)

(** Exact 2-half-space BMY polyhedron in [[u_1; u_2]] for Chern numbers
    [(c1_sq, c2)] of a minimal surface of general type:
      [u_1 >= c1_sq], [u_2 <= c2], [u_1 - 3 * u_2 <= 0],
    feasible IF AND ONLY IF [c1_sq <= 3 * c2]. *)
Definition bmy_chern_polyhedron (c1_sq c2 : R) : list HalfSpace :=
  [ mk_halfspace [1; - 3] 0;
    mk_halfspace [- 1; 0] (- c1_sq);
    mk_halfspace [0; 1] c2 ].

Theorem bmy_polyhedron_feasible_iff : forall c1_sq c2 : R,
  (exists u_1 u_2, in_polyhedron (bmy_chern_polyhedron c1_sq c2) [u_1; u_2]) <->
  c1_sq <= 3 * c2.
Proof.
  intros c1_sq c2. split.
  - intros [u_1 [u_2 Hp]].
    unfold in_polyhedron, bmy_chern_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
    lra.
  - intros Hle.
    exists c1_sq, c2.
    unfold in_polyhedron, bmy_chern_polyhedron.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.

Definition bmy_pinpoint
  (is_general_type_surface : nat -> Prop) (c1_sq c2 : nat -> R) : Prop :=
  forall S : nat, is_general_type_surface S ->
    exists u_1 u_2, in_polyhedron (bmy_chern_polyhedron (c1_sq S) (c2 S)) [u_1; u_2].

Theorem bmy_pinpoint_iff_inequality :
  forall is_gt c1_sq c2,
  bmy_pinpoint is_gt c1_sq c2 <->
  (forall S : nat, is_gt S -> c1_sq S <= 3 * c2 S).
Proof.
  intros is_gt c1_sq c2. split.
  - intros Hpin S HS. exact (proj1 (bmy_polyhedron_feasible_iff (c1_sq S) (c2 S)) (Hpin S HS)).
  - intros Hle S HS. exact (proj2 (bmy_polyhedron_feasible_iff (c1_sq S) (c2 S)) (Hle S HS)).
Qed.

(** ========================================================================= *)
(** 2-5. BOMBIERI-LANG (CONJECTURE, HEIGHTS, HYPERSURFACE, UNIFORM)           *)
(** ========================================================================= *)

(** Bombieri-Lang Conjecture pinpoint: for every variety [X] of general type,
    there exists a proper closed exceptional locus [Z] (modeled by predicate
    [in_Z]) containing all but finitely many rational points of [X(K)]. *)
Definition bombieri_lang_pinpoint
  {Pt : Type} (is_general_type : nat -> Prop) (on_X : nat -> Pt -> Prop)
  (is_proper_locus : nat -> (Pt -> Prop) -> Prop) : Prop :=
  forall X : nat, is_general_type X ->
    exists (in_Z : Pt -> Prop) (exc : list Pt),
      is_proper_locus X in_Z /\
      forall P : Pt, on_X X P -> ~ in_Z P -> In P exc.

(** Bombieri-Lang Heights polyhedron: [h(P) <= B] outside the proper locus [Z]. *)
Definition height_ceiling_polyhedron (hP B : R) : list HalfSpace :=
  [ mk_halfspace [1] B;
    mk_halfspace [- 1] (- hP) ].

Theorem height_ceiling_polyhedron_feasible_iff : forall hP B : R,
  (exists u, in_polyhedron (height_ceiling_polyhedron hP B) [u]) <-> hP <= B.
Proof.
  intros hP B. split.
  - intros [u Hp].
    unfold in_polyhedron, height_ceiling_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 _]; subst.
    unfold in_halfspace in H1, H2; cbn [hs_normal hs_rhs rdot] in H1, H2.
    lra.
  - intros Hle. exists hP.
    unfold in_polyhedron, height_ceiling_polyhedron.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.

Definition bombieri_lang_heights_pinpoint
  {Pt : Type} (is_general_type : nat -> Prop) (on_X : nat -> Pt -> Prop)
  (is_proper_locus : nat -> (Pt -> Prop) -> Prop) (h_pt : Pt -> R) : Prop :=
  forall X : nat, is_general_type X ->
    exists (in_Z : Pt -> Prop) (B : R),
      is_proper_locus X in_Z /\
      forall P : Pt, on_X X P -> ~ in_Z P ->
        exists u, in_polyhedron (height_ceiling_polyhedron (h_pt P) B) [u].

(** Unconditional Northcott descent: [BombieriLangHeights] + Northcott finiteness
    on bounded-height slices implies [BombieriLangConjecture]. *)
Theorem bombieri_lang_heights_implies_conjecture :
  forall {Pt : Type} (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper : nat -> (Pt -> Prop) -> Prop) (h_pt : Pt -> R),
  (forall B : R, exists xs : list Pt, forall P : Pt, h_pt P <= B -> In P xs) ->
  bombieri_lang_heights_pinpoint is_gt on_X is_proper h_pt ->
  bombieri_lang_pinpoint is_gt on_X is_proper.
Proof.
  intros Pt is_gt on_X is_proper h_pt Hnorth Hht X HX.
  destruct (Hht X HX) as [in_Z [B [Hprop Hbnd]]].
  destruct (Hnorth B) as [xs Hxs].
  exists in_Z, xs. split; [exact Hprop |].
  intros P Hon HnZ.
  apply Hxs.
  exact (proj1 (height_ceiling_polyhedron_feasible_iff (h_pt P) B) (Hbnd P Hon HnZ)).
Qed.

(** Bombieri-Lang Hypersurface: by adjunction, a smooth hypersurface of degree
    [d] in [P^(n+1)] has canonical bundle [O(d - n - 2)], so it is of general
    type IF AND ONLY IF [n + 3 <= d] (i.e. [d > n + 2]). *)
Definition hypersurface_canonical_deg (d n : nat) : Z :=
  (Z.of_nat d - Z.of_nat n - 2)%Z.

Theorem hypersurface_general_type_iff : forall d n : nat,
  (0 < hypersurface_canonical_deg d n)%Z <-> (n + 3 <= d)%nat.
Proof.
  intros d n. unfold hypersurface_canonical_deg. lia.
Qed.

(** Uniform Bombieri-Lang pinpoint: uniform cardinality ceiling [N0] on the
    exceptional rational points outside [Z], depending only on the family. *)
Definition uniform_bombieri_lang_pinpoint
  {Pt : Type} (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
  (is_proper : nat -> (Pt -> Prop) -> Prop) : Prop :=
  exists N0 : nat,
    forall X : nat, is_gt X ->
      exists (in_Z : Pt -> Prop) (exc : list Pt),
        is_proper X in_Z /\
        (length exc <= N0)%nat /\
        forall P : Pt, on_X X P -> ~ in_Z P -> In P exc.

(** Unconditional: [UniformBombieriLang] implies [BombieriLangConjecture]. *)
Theorem uniform_bombieri_lang_implies_conjecture :
  forall {Pt : Type} (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper : nat -> (Pt -> Prop) -> Prop),
  uniform_bombieri_lang_pinpoint is_gt on_X is_proper ->
  bombieri_lang_pinpoint is_gt on_X is_proper.
Proof.
  intros Pt is_gt on_X is_proper [N0 Hunif] X HX.
  destruct (Hunif X HX) as [in_Z [exc [Hprop [_ Hcov]]]].
  exists in_Z, exc. split; assumption.
Qed.

(** ========================================================================= *)
(** 6-7. EFFECTIVE FALTINGS & EFFECTIVE FALTINGS COSETS                       *)
(** ========================================================================= *)

(** Effective Faltings pinpoint: an explicit height ceiling [B(C)] via the
    [height_ceiling_polyhedron] for every rational point on a curve [C] of
    genus [g(C) >= 2]. *)
Definition effective_faltings_pinpoint
  {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop)
  (h_pt : Pt -> R) (B_of : nat -> R) : Prop :=
  forall C : nat, (2 <= genus C)%nat ->
    forall P : Pt, on_C C P ->
      exists u, in_polyhedron (height_ceiling_polyhedron (h_pt P) (B_of C)) [u].

Theorem effective_faltings_pinpoint_iff_bound :
  forall {Pt : Type} (genus : nat -> nat) (on_C : nat -> Pt -> Prop)
         (h_pt : Pt -> R) (B_of : nat -> R),
  effective_faltings_pinpoint genus on_C h_pt B_of <->
  (forall C : nat, (2 <= genus C)%nat ->
     forall P : Pt, on_C C P -> h_pt P <= B_of C).
Proof.
  intros Pt genus on_C h_pt B_of. split.
  - intros Hpin C Hg P HP.
    exact (proj1 (height_ceiling_polyhedron_feasible_iff (h_pt P) (B_of C)) (Hpin C Hg P HP)).
  - intros Hle C Hg P HP.
    exact (proj2 (height_ceiling_polyhedron_feasible_iff (h_pt P) (B_of C)) (Hle C Hg P HP)).
Qed.

(** Effective Faltings Cosets pinpoint (Mordell-Lang): for a subvariety [X]
    of a semiabelian variety [A] and a finite-rank subgroup [Gamma], [X \cap Gamma]
    is covered by finitely many translates (cosets) contained in [X], with
    effective bound [M_of X]. *)
Definition effective_faltings_cosets_pinpoint
  {Pt : Type} (in_X_cap_Gamma : nat -> Pt -> Prop)
  (in_coset : nat -> Pt -> Prop) (M_of : nat -> nat) : Prop :=
  forall X : nat,
    exists cosets : list nat,
      (length cosets <= M_of X)%nat /\
      forall P : Pt, in_X_cap_Gamma X P ->
        Exists (fun c => in_coset c P) cosets.

(** ========================================================================= *)
(** 8. SHAFAREVICH VARIETIES (FINITE GOOD-REDUCTION CLASSES OUTSIDE S)        *)
(** ========================================================================= *)

(** Shafarevich Varieties pinpoint: for any finite bad-prime set [S] and
    dimension/polarization index [d], there are only finitely many isomorphism
    classes of smooth varieties (or polarized abelian varieties) with good
    reduction outside [S]. *)
Definition shafarevich_varieties_pinpoint
  (good_outside : list nat -> nat -> nat -> Prop) : Prop :=
  forall (S : list nat) (d : nat),
    exists classes : list nat,
      forall V : nat, good_outside S d V -> In V classes.

(** ========================================================================= *)
(** 9-10. ZILBER-PINK CONJECTURE & ZILBER-PINK HEIGHTS                        *)
(** ========================================================================= *)

(** An intersection [X \cap H] inside an ambient Shimura/semiabelian variety
    of dimension [amb_dim] is atypical when [dim_X + dim_H < amb_dim + dim_inter],
    i.e., strictly positive excess dimension. *)
Definition is_atypical_dim (amb_dim dim_X dim_H dim_inter : nat) : Prop :=
  (dim_X + dim_H < amb_dim + dim_inter)%nat.

(** Zilber-Pink Conjecture pinpoint: the union of all atypical intersections
    of [X] with special subvarieties is contained in a finite union of proper
    special subvarieties of [X]. *)
Definition zilber_pink_pinpoint
  {Pt : Type} (in_atypical : nat -> Pt -> Prop)
  (is_proper_special : nat -> (Pt -> Prop) -> Prop) : Prop :=
  forall X : nat,
    exists specials : list (Pt -> Prop),
      Forall (is_proper_special X) specials /\
      forall P : Pt, in_atypical X P -> Exists (fun S => S P) specials.

(** Zilber-Pink Heights pinpoint: every point in the atypical locus outside
    the optimal special subvarieties satisfies a [P03e] height ceiling [h(P) <= B]. *)
Definition zilber_pink_heights_pinpoint
  {Pt : Type} (in_atypical : nat -> Pt -> Prop) (h_pt : Pt -> R) : Prop :=
  forall X : nat,
    exists B : R,
      forall P : Pt, in_atypical X P ->
        exists u, in_polyhedron (height_ceiling_polyhedron (h_pt P) B) [u].

Theorem zilber_pink_heights_pinpoint_iff_bound :
  forall {Pt : Type} (in_atypical : nat -> Pt -> Prop) (h_pt : Pt -> R),
  zilber_pink_heights_pinpoint in_atypical h_pt <->
  (forall X : nat, exists B : R, forall P : Pt, in_atypical X P -> h_pt P <= B).
Proof.
  intros Pt in_atypical h_pt. split.
  - intros Hpin X. destruct (Hpin X) as [B HB]. exists B.
    intros P HP. exact (proj1 (height_ceiling_polyhedron_feasible_iff (h_pt P) B) (HB P HP)).
  - intros Hle X. destruct (Hle X) as [B HB]. exists B.
    intros P HP. exact (proj2 (height_ceiling_polyhedron_feasible_iff (h_pt P) B) (HB P HP)).
Qed.
