(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P203_ExplicitCardClosures.v — Explicit Coq Definitions and Closures for
 *   Previously Stated-Only Cards (#08, #12, #23, #27, #28, #29, #36, #38).
 *
 *  Re-export facade for:
 *    - [P203_ExplicitCardClosuresArithmetic]: polynomial values (#27),
 *      effective Faltings Z-cosets (#12), and explicit Fueter-Polya (#23).
 *    - [P203_ExplicitCardClosuresCurvesAndUniform]: smooth hypersurface
 *      Bombieri-Lang (#08), Serre uniformity & GL_2(F_p) (#28), Shafarevich
 *      varieties (#29), uniform Bombieri-Lang (#36), and uniform Mordell
 *      count sharp (#38).
 *
 *  All declarations compile cleanly with zero [vm_compute], zero [Admitted],
 *  and zero custom axioms. Verified under Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Rpower Lra.
From SBP Require Import N15_VonMangoldtLine N16_RadicalLine
                        P02_MasterCylinder P02d_IntegerMaster P03e_HalfSpacePolyhedron
                        P109_ABC P111_MordellShafarevich
                        P115a_ArithmeticPinpoints P115b_HigherAGPinpoints
                        P115c_VariantPinpoints P202g_FueterPolya.
From SBP Require Export P203_ExplicitCardClosuresArithmetic
                        P203_ExplicitCardClosuresCurvesAndUniform.
Import ListNotations.

Open Scope R_scope.

(* Preserve canonical declarations for card-referenced anchors. *)

(** 1. Polynomial Values (#27) *)

Theorem abc_implies_poly_values_pinpoint_n_Sn :
  abc_conjecture ->
  polynomial_values_rad_pinpoint (fun n => (n * (n + 1))%nat) 1.
Proof. exact P203_ExplicitCardClosuresArithmetic.abc_implies_poly_values_pinpoint_n_Sn. Qed.

Theorem abc_implies_poly_values_pinpoint_cubic :
  abc_conjecture ->
  polynomial_values_rad_pinpoint (fun n => (n * (n * n - 1))%nat) 2.
Proof. exact P203_ExplicitCardClosuresArithmetic.abc_implies_poly_values_pinpoint_cubic. Qed.

(** 2. Bombieri-Lang Hypersurface (#08) *)

Definition SmoothHypersurface : Set :=
  P203_ExplicitCardClosuresCurvesAndUniform.SmoothHypersurface.

Definition hypersurface_is_general_type (H : SmoothHypersurface) : Prop :=
  P203_ExplicitCardClosuresCurvesAndUniform.hypersurface_is_general_type H.

Theorem hypersurface_degree_threshold : forall H : SmoothHypersurface,
  hypersurface_is_general_type H <-> (hs_dim H + 3 <= hs_deg H)%nat.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.hypersurface_degree_threshold. Qed.

Theorem smooth_fermat_surface_general_type : forall d : nat,
  (5 <= d)%nat ->
  hypersurface_is_general_type (mk_smooth_hypersurface 2%nat d ltac:(lia)).
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.smooth_fermat_surface_general_type. Qed.

Definition bombieri_lang_hypersurface_pinpoint {Pt : Type}
  (on_H : SmoothHypersurface -> Pt -> Prop)
  (is_proper : SmoothHypersurface -> (Pt -> Prop) -> Prop) : Prop :=
  P203_ExplicitCardClosuresCurvesAndUniform.bombieri_lang_hypersurface_pinpoint on_H is_proper.

Theorem bombieri_lang_implies_hypersurface :
  forall {Pt : Type}
         (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper_X : nat -> (Pt -> Prop) -> Prop)
         (encode : SmoothHypersurface -> nat)
         (on_H : SmoothHypersurface -> Pt -> Prop)
         (is_proper_H : SmoothHypersurface -> (Pt -> Prop) -> Prop),
  (forall H, hypersurface_is_general_type H -> is_gt (encode H)) ->
  (forall H P, on_H H P -> on_X (encode H) P) ->
  (forall H Zsub, is_proper_X (encode H) Zsub -> is_proper_H H Zsub) ->
  bombieri_lang_pinpoint is_gt on_X is_proper_X ->
  bombieri_lang_hypersurface_pinpoint on_H is_proper_H.
Proof. exact (@P203_ExplicitCardClosuresCurvesAndUniform.bombieri_lang_implies_hypersurface). Qed.

(** 3. Effective Faltings Cosets (#12) *)

Definition in_z_coset (a m x : Z) : Prop :=
  P203_ExplicitCardClosuresArithmetic.in_z_coset a m x.

Definition contained_cosets_pinpoint
  {Pt : Type} (on_X : nat -> Pt -> Prop) (in_X_cap_Gamma : nat -> Pt -> Prop)
  (in_coset : nat -> Pt -> Prop) (M_of : nat -> nat) : Prop :=
  P203_ExplicitCardClosuresArithmetic.contained_cosets_pinpoint on_X in_X_cap_Gamma in_coset M_of.

Theorem effective_faltings_cosets_z_union :
  forall (X Gamma : Z -> Prop) (cs : list (Z * Z)),
  Forall (fun am => z_coset_contained X (fst am) (snd am)) cs ->
  (forall x, X x /\ Gamma x -> Exists (fun am => in_z_coset (fst am) (snd am) x) cs) ->
  exists cosets : list (Z * Z),
    (length cosets <= length cs)%nat /\
    Forall (fun am => z_coset_contained X (fst am) (snd am)) cosets /\
    forall x, X x /\ Gamma x -> Exists (fun am => in_z_coset (fst am) (snd am) x) cosets.
Proof. exact P203_ExplicitCardClosuresArithmetic.effective_faltings_cosets_z_union. Qed.

Theorem finite_cover_implies_effective_faltings_cosets :
  forall (Pt : Type) (idx : Pt -> nat) (unidx : nat -> Pt)
         (in_X_cap_Gamma : nat -> Pt -> Prop) (M_of : nat -> nat),
  (forall P, unidx (idx P) = P) ->
  (forall X, exists pts : list Pt,
     (length pts <= M_of X)%nat /\
     forall P, in_X_cap_Gamma X P -> In P pts) ->
  effective_faltings_cosets_pinpoint in_X_cap_Gamma (fun c P => P = unidx c) M_of.
Proof. exact P203_ExplicitCardClosuresArithmetic.finite_cover_implies_effective_faltings_cosets. Qed.

Theorem concrete_singleton_z_cosets_example :
  let X := fun x : Z => (x = 0 \/ x = 1 \/ x = 3)%Z in
  let Gamma := fun x : Z => True in
  exists cosets : list (Z * Z),
    (length cosets <= 3)%nat /\
    Forall (fun am => z_coset_contained X (fst am) (snd am)) cosets /\
    forall x, X x /\ Gamma x -> Exists (fun am => in_z_coset (fst am) (snd am) x) cosets.
Proof. exact P203_ExplicitCardClosuresArithmetic.concrete_singleton_z_cosets_example. Qed.

(** 4. Fueter-Polya Explicit (#23) *)

Theorem im_fueter_polya_4term_diag : forall n mx my,
  im_fueter_polya_4term n mx my mx my.
Proof. exact P203_ExplicitCardClosuresArithmetic.im_fueter_polya_4term_diag. Qed.

Theorem im_fueter_polya_4term_symm : forall n mx my mu mv,
  im_fueter_polya_4term n mx my mu mv ->
  im_fueter_polya_4term n mu mv mx my.
Proof. exact P203_ExplicitCardClosuresArithmetic.im_fueter_polya_4term_symm. Qed.

Theorem im_fueter_polya_4term_mod3 : forall n mx my mu mv,
  im_fueter_polya_4term n mx my mu mv ->
  ((im_n (im_euler_pow n mx)) mod 3 = (im_n (im_euler_pow n mu)) mod 3)%nat.
Proof. exact P203_ExplicitCardClosuresArithmetic.im_fueter_polya_4term_mod3. Qed.

Theorem im_fueter_polya_4term_unique_y : forall n mx my mu mv,
  (1 <= n)%nat ->
  im_fueter_polya_4term n mx my mu mv ->
  P02d_IntegerMaster.im_n mx = P02d_IntegerMaster.im_n mu ->
  P02d_IntegerMaster.im_n my = P02d_IntegerMaster.im_n mv.
Proof. exact P203_ExplicitCardClosuresArithmetic.im_fueter_polya_4term_unique_y. Qed.

Theorem im_fueter_polya_4term_unique_x : forall n mx my mu mv,
  (1 <= n)%nat ->
  im_fueter_polya_4term n mx my mu mv ->
  P02d_IntegerMaster.im_n my = P02d_IntegerMaster.im_n mv ->
  P02d_IntegerMaster.im_n mx = P02d_IntegerMaster.im_n mu.
Proof. exact P203_ExplicitCardClosuresArithmetic.im_fueter_polya_4term_unique_x. Qed.

Theorem im_fueter_polya_4term_n1_linear : forall mx my mu mv,
  im_fueter_polya_4term 1%nat mx my mu mv <->
  (P02d_IntegerMaster.im_n mx + 3 * P02d_IntegerMaster.im_n my =
   P02d_IntegerMaster.im_n mu + 3 * P02d_IntegerMaster.im_n mv)%nat.
Proof. exact P203_ExplicitCardClosuresArithmetic.im_fueter_polya_4term_n1_linear. Qed.

(** 5. Serre Uniformity (#28) *)

Open Scope Z_scope.

Definition WeierstrassCurveQ : Set :=
  P203_ExplicitCardClosuresCurvesAndUniform.WeierstrassCurveQ.

Theorem E11_short_disc_neg496 : wc_disc E11_short = -496.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.E11_short_disc_neg496. Qed.

Theorem wc_scale_j_invariant : forall u (Hu : u <> 0) E,
  wc_j_num (wc_scale u Hu E) * wc_j_den E =
  wc_j_num E * wc_j_den (wc_scale u Hu E).
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.wc_scale_j_invariant. Qed.

Definition in_GL2_mod (p : Z) (M : Mat2Z) : Prop :=
  P203_ExplicitCardClosuresCurvesAndUniform.in_GL2_mod p M.

Definition in_borel_mod (p : Z) (M : Mat2Z) : Prop :=
  P203_ExplicitCardClosuresCurvesAndUniform.in_borel_mod p M.

Theorem borel_mod_closed_mul : forall p A B,
  1 < p ->
  in_borel_mod p A -> in_borel_mod p B ->
  in_borel_mod p (mat2_mul A B).
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.borel_mod_closed_mul. Qed.

Theorem borel_strict_subset_GL2 : forall p : Z,
  2 <= p ->
  in_GL2_mod p lower_unipotent_mat2 /\ ~ in_borel_mod p lower_unipotent_mat2.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.borel_strict_subset_GL2. Qed.

Theorem serre_uniformity_from_bad_prime_ceiling :
  forall is_non_cm rho_surj (P0 : nat),
  (forall E p : nat, is_non_cm E -> Z.prime (Z.of_nat p) -> ~ rho_surj E p -> (p <= P0)%nat) ->
  serre_uniformity_pinpoint is_non_cm rho_surj.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.serre_uniformity_from_bad_prime_ceiling. Qed.

Theorem serre_37_ceiling_closes_pinpoint :
  forall is_non_cm rho_surj,
  (forall E p : nat, is_non_cm E -> Z.prime (Z.of_nat p) -> (37 < p)%nat -> rho_surj E p) ->
  serre_uniformity_pinpoint is_non_cm rho_surj.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.serre_37_ceiling_closes_pinpoint. Qed.

Theorem serre_surjective_excludes_borel :
  forall (p : Z) (rho_im : Mat2Z -> Prop),
  2 <= p ->
  (forall M, in_GL2_mod p M -> rho_im M) ->
  exists M, rho_im M /\ ~ in_borel_mod p M.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.serre_surjective_excludes_borel. Qed.

(** 6. Shafarevich Varieties (#29) *)

Open Scope nat_scope.

Theorem bounded_index_implies_shafarevich_varieties :
  forall (good_outside : list nat -> nat -> nat -> Prop)
         (B : list nat -> nat -> nat),
  (forall S d V, good_outside S d V -> V <= B S d) ->
  shafarevich_varieties_pinpoint good_outside.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.bounded_index_implies_shafarevich_varieties. Qed.

Definition weierstrass_good_outside (S : list nat) (d code : nat) : Prop :=
  P203_ExplicitCardClosuresCurvesAndUniform.weierstrass_good_outside S d code.

Theorem abc_implies_shafarevich_varieties_g1 :
  abc_conjecture ->
  shafarevich_varieties_pinpoint weierstrass_good_outside.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.abc_implies_shafarevich_varieties_g1. Qed.

(** 7. Uniform Bombieri-Lang (#36) *)

Open Scope R_scope.

Theorem uniform_height_and_northcott_implies_uniform_bl :
  forall {Pt : Type}
         (is_gt : nat -> Prop) (on_X : nat -> Pt -> Prop)
         (is_proper : nat -> (Pt -> Prop) -> Prop) (h_pt : Pt -> R)
         (B0 : R) (N0 : nat),
  (forall X, is_gt X ->
     exists in_Z : Pt -> Prop,
       is_proper X in_Z /\
       forall P : Pt, on_X X P -> ~ in_Z P -> h_pt P <= B0) ->
  (exists ball : list Pt,
     (length ball <= N0)%nat /\
     forall P : Pt, h_pt P <= B0 -> In P ball) ->
  uniform_bombieri_lang_pinpoint is_gt on_X is_proper /\
  bombieri_lang_pinpoint is_gt on_X is_proper.
Proof. exact (@P203_ExplicitCardClosuresCurvesAndUniform.uniform_height_and_northcott_implies_uniform_bl). Qed.

(** 8. Uniform Mordell Count Sharp (#38) *)

Theorem cone_packing_implies_uniform_mordell_sharp :
  forall (genus rk pt_count small_pts large_pts : nat -> nat),
  (forall C, (2 <= genus C)%nat -> (pt_count C <= small_pts C + large_pts C)%nat) ->
  (forall g : nat, (2 <= g)%nat ->
     exists c1 c2 : R, 1 <= c1 /\ 1 <= c2 /\
       forall C : nat, genus C = g ->
         INR (small_pts C) <= Rpower c1 (1 + INR (rk C)) /\
         INR (large_pts C) <= Rpower c2 (1 + INR (rk C))) ->
  uniform_mordell_count_sharp_pinpoint genus rk pt_count /\
  uniform_mordell_count_pinpoint genus rk pt_count.
Proof. exact P203_ExplicitCardClosuresCurvesAndUniform.cone_packing_implies_uniform_mordell_sharp. Qed.
