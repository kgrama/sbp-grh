(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P114_AbsoluteShtuka.v — Local Shtukas over F_p and Absolute Shtukas:
 *   Rational Filtered Subspace Systems, Weighted Log-p Loss Cost Bounds,
 *   Concrete Frobenius Compatibility & Archimedean-Mirror Assembly.
 *
 *  Note: [P113_DiophantineCorollaries.v] already occupies P113; this module
 *  occupies P114 and connects directly into [P201_IntegerMasterBridge.v].
 *  Packages [N31_ShtukaLine] and [P00Z_ShtukaCylinder] with local rank-2
 *  shtukas, [P02b] prime places, and [P87s] archimedean radial mirror into
 *  [AbsoluteShtuka], proving log-weighted local-loss bounding by a single
 *  matrix+entropy cost and coefficient-wise Frobenius-power dimension
 *  preservation at every prime [p].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia Reals Lra List.
Import ListNotations.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine
                        N31_ShtukaLine N31a_ShtukaEntropyLine
                        P00S_ProjCylinder P00Z_ShtukaCylinder
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P02d_IntegerMaster P85m1_PsiEtaKernel
                        P87s_KuttakaModularInversion P87y_FrobeniusOp
                        P112_ShimuraModularity.
From SBP Require Export N13a_KuttakaSolverLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. LOCAL RANK-2 SHTUKA OVER F_p VIA [P87y_FrobeniusOp] & [N13]            *)
(** ========================================================================= *)

(** A rank-2 local shtuka at prime [p] with two marked legs ([ls_zero], [ls_pole])
    and Frobenius-shift matrix [ls_phi : mat2]. *)
Record LocalShtuka : Type := mk_local_shtuka {
  ls_p    : Z;
  ls_zero : Z;
  ls_pole : Z;
  ls_phi  : mat2
}.

(** Frobenius-twisted action on [F_p^2]:
      [Phi(x, y) = (M * (frob_p(x), frob_p(y))) mod p]. *)
Definition ls_apply (S : LocalShtuka) (v : Z * Z) : Z * Z :=
  let p := ls_p S in
  let M := ls_phi S in
  let fx := frob_mod p (fst v) in
  let fy := frob_mod p (snd v) in
  ((m11 M * fx + m12 M * fy) mod p,
   (m21 M * fx + m22 M * fy) mod p).

Definition ls_trace (S : LocalShtuka) : Z :=
  (m11 (ls_phi S) + m22 (ls_phi S)) mod (ls_p S).

Definition ls_det (S : LocalShtuka) : Z :=
  (mat2_det (ls_phi S)) mod (ls_p S).

Lemma lin_mod_idemp : forall p a b u v,
  0 < p -> (a * (u mod p) + b * (v mod p)) mod p = (a * u + b * v) mod p.
Proof.
  intros p a b u v Hp.
  rewrite Z.add_mod, !Z.mul_mod_idemp_r, <- Z.add_mod by lia. reflexivity.
Qed.

(** Exact F_p-additivity of a local shtuka (from [P87y.frob_mod_add]). *)
Theorem local_shtuka_add : forall S x1 y1 x2 y2,
  Z.prime (ls_p S) ->
  ls_apply S (x1 + x2, y1 + y2) =
  ((fst (ls_apply S (x1, y1)) + fst (ls_apply S (x2, y2))) mod ls_p S,
   (snd (ls_apply S (x1, y1)) + snd (ls_apply S (x2, y2))) mod ls_p S).
Proof.
  intros S x1 y1 x2 y2 Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  unfold ls_apply; cbn [fst snd].
  rewrite !frob_mod_id by exact Hp.
  f_equal; rewrite !lin_mod_idemp, Z.add_mod_idemp_l, Z.add_mod_idemp_r by lia; f_equal; ring.
Qed.

(** Exact F_p-scaling of a local shtuka (from [P87y.frob_mod_mul]). *)
Theorem local_shtuka_scale : forall S c x y,
  Z.prime (ls_p S) ->
  ls_apply S (c * x, c * y) =
  ((c * fst (ls_apply S (x, y))) mod ls_p S,
   (c * snd (ls_apply S (x, y))) mod ls_p S).
Proof.
  intros S c x y Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  unfold ls_apply; cbn [fst snd].
  rewrite !frob_mod_id by exact Hp.
  f_equal; rewrite !lin_mod_idemp, Z.mul_mod_idemp_r by lia; f_equal; ring.
Qed.

(** ========================================================================= *)
(** 2. KUTTAKA UNIMODULAR SHTUKA: EXACT ISOMORPHISM AWAY FROM LEGS            *)
(** ========================================================================= *)

(** Inverse of [kuttaka_mat q = [[0, 1], [1, -q]]] is [kuttaka_mat_inv q] from [N13a_KuttakaSolverLine]. *)
Definition kuttaka_shtuka (p z_leg p_leg q : Z) : LocalShtuka :=
  mk_local_shtuka p z_leg p_leg (kuttaka_mat q).

Definition kuttaka_shtuka_inv (p z_leg p_leg q : Z) : LocalShtuka :=
  mk_local_shtuka p p_leg z_leg (kuttaka_mat_inv q).

Theorem kuttaka_shtuka_det : forall p z_leg p_leg q,
  ls_det (kuttaka_shtuka p z_leg p_leg q) = (- 1) mod p.
Proof.
  intros p z_leg p_leg q. unfold ls_det, kuttaka_shtuka. cbn [ls_phi ls_p].
  rewrite kuttaka_mat_det. reflexivity.
Qed.

(** Exact round-trip isomorphism on [F_p^2] for every prime [p] and every
    *kuttaka* quotient [q]: [Phi^{-1}(Phi(x, y)) = (x mod p, y mod p)]. *)
Theorem kuttaka_shtuka_roundtrip : forall p z_leg p_leg q x y,
  Z.prime p ->
  ls_apply (kuttaka_shtuka_inv p z_leg p_leg q)
           (ls_apply (kuttaka_shtuka p z_leg p_leg q) (x, y)) =
  (x mod p, y mod p).
Proof.
  intros p z_leg p_leg q x y Hp.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold ls_apply, kuttaka_shtuka, kuttaka_shtuka_inv, kuttaka_mat, kuttaka_mat_inv.
  cbn [ls_p ls_phi fst snd m11 m12 m21 m22].
  rewrite !frob_mod_id by exact Hp.
  rewrite !Z.mod_mod by lia.
  f_equal.
  - rewrite Z.add_mod, !Z.mul_mod_idemp_r, <- Z.add_mod by lia.
    replace (q * (0 * (x mod p) + 1 * (y mod p)) + 1 * (1 * (x mod p) + - q * (y mod p)))
      with (x mod p) by ring.
    apply Z.mod_mod; lia.
  - rewrite Z.add_mod, !Z.mul_mod_idemp_r, <- Z.add_mod by lia.
    replace (1 * (0 * (x mod p) + 1 * (y mod p)) + 0 * (1 * (x mod p) + - q * (y mod p)))
      with (y mod p) by ring.
    apply Z.mod_mod; lia.
Qed.

(** ========================================================================= *)
(** 3. ABSOLUTE SHTUKA ASSEMBLY OVER [P02b] PRIME PLACES + ARCHIMEDEAN LEG    *)
(** ========================================================================= *)

(** An SBP absolute shtuka family assigns a local rank-2 shtuka to every
    finite prime place [p] on [P02b_PrimePositionCylinder], coupled with
    the archimedean radial mirror [kuttaka_mat 0] ([t |-> 1/t]). *)
Record AbsShtukaFamily : Type := mk_abs_shtuka {
  as_local : nat -> LocalShtuka;
  as_place_compat : forall p : nat, ls_p (as_local p) = Z.of_nat p
}.

Lemma primes_up_to_Zprime : forall M p : nat,
  In p (primes_up_to M) -> Z.prime (Z.of_nat p).
Proof.
  intros M p Hin.
  destruct (primes_up_to_all_prime M p Hin) as [Hp2 [_ Hdiv]].
  split; [lia |].
  intros d Hd [k Hk].
  set (dn := Z.to_nat d).
  set (kn := Z.to_nat k).
  assert (Hmul : p = (kn * dn)%nat) by nia.
  assert (Hdn : (2 <= dn)%nat) by lia.
  assert (Hkn : (2 <= kn)%nat) by nia.
  destruct (Nat.le_ge_cases dn kn) as [Hle | Hge].
  - apply (Hdiv dn Hdn ltac:(nia)); rewrite Hmul, Nat.Div0.mod_mul; reflexivity.
  - apply (Hdiv kn Hkn ltac:(nia)); rewrite Hmul, Nat.mul_comm, Nat.Div0.mod_mul; reflexivity.
Qed.

Lemma primes_up_to_NoDup : forall M : nat, NoDup (primes_up_to M).
Proof.
  intro M; unfold primes_up_to; apply NoDup_filter, seq_NoDup.
Qed.

(** Every finite place [p] in [P02b.primes_up_to M] is prime, so every local
    fiber [as_local F p] is an exact F_p-linear Frobenius shtuka. *)
Theorem abs_shtuka_all_places_linear : forall (F : AbsShtukaFamily) (M p : nat) x1 y1 x2 y2,
  In p (primes_up_to M) ->
  ls_apply (as_local F p) (x1 + x2, y1 + y2) =
  ((fst (ls_apply (as_local F p) (x1, y1)) + fst (ls_apply (as_local F p) (x2, y2))) mod Z.of_nat p,
   (snd (ls_apply (as_local F p) (x1, y1)) + snd (ls_apply (as_local F p) (x2, y2))) mod Z.of_nat p).
Proof.
  intros F M p x1 y1 x2 y2 Hin.
  rewrite <- (as_place_compat F p).
  apply local_shtuka_add.
  rewrite (as_place_compat F p). exact (primes_up_to_Zprime M p Hin).
Qed.

(** Base-invariance of the prime-place curve hosting the shtuka family
    (directly from [P02b_PrimePositionCylinder.primes_up_to_rebase_exact]). *)
Theorem abs_shtuka_places_rebase_invariant : forall (lnB1 lnB2 : R) (M : nat),
  (0 < lnB1)%R -> (0 < lnB2)%R ->
  map (bvcyl_rebase lnB2) (map (pp_cyl lnB1) (prime_seq_up_to M)) =
  map (pp_cyl lnB2) (prime_seq_up_to M).
Proof.
  intros lnB1 lnB2 M H1 H2.
  apply primes_up_to_rebase_exact; lra.
Qed.

(** Archimedean place [infty] leg-swap involution: [kuttaka_mat 0] swaps the
    0-leg and infty-leg via [t |-> 1/t] and satisfies the exact Jacobi theta
    modular transformation ([P87s_KuttakaModularInversion]). *)
Theorem abs_shtuka_archimedean_leg_mirror : forall t : R,
  (0 < t)%R ->
  mat2_mobius (kuttaka_mat 0) (mat2_mobius (kuttaka_mat 0) t) = t /\
  (1 + 2 * psi_val (mat2_mobius (kuttaka_mat 0) t) = sqrt t * (1 + 2 * psi_val t))%R.
Proof.
  intros t Ht.
  destruct (kuttaka_mat_0_is_radial_mirror t Ht) as [Hm Hpsi].
  split; [| exact Hpsi].
  rewrite Hm.
  assert (Hinv : (0 < / t)%R) by (apply Rinv_0_lt_compat; exact Ht).
  destruct (kuttaka_mat_0_is_radial_mirror (/ t) Hinv) as [Hm2 _].
  rewrite Hm2, Rinv_inv. reflexivity.
Qed.

(** Elliptic / CM shtuka fiber: assigns to each prime [p] the local Frobenius
    matrix with trace [ec_ap A 0 p] ([P112_ShimuraModularity]). *)
Definition cm_elliptic_shtuka_family (A : Z) : AbsShtukaFamily.
Proof.
  refine (mk_abs_shtuka
    (fun p => mk_local_shtuka (Z.of_nat p) 1 (-1) (mk_mat2 (ec_ap A 0 p) (- Z.of_nat p) 1 0))
    _).
  intros p; reflexivity.
Defined.

(** At every supersingular prime [p == 3 (mod 4)], the CM elliptic shtuka
    fiber has exact vanishing Frobenius trace [ls_trace = 0]. *)
Theorem abs_shtuka_cm_supersingular_trace_zero : forall (A : Z) (p : nat),
  Z.prime (Z.of_nat p) ->
  (Z.of_nat p) mod 4 = 3 ->
  ls_trace (as_local (cm_elliptic_shtuka_family A) p) = 0.
Proof.
  intros A p Hp Hmod4.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  unfold ls_trace, cm_elliptic_shtuka_family; cbn [as_local ls_phi ls_p m11 m22].
  rewrite ec_ap_supersingular_3mod4 by assumption.
  rewrite Z.add_0_r, Z.mod_0_l by lia. reflexivity.
Qed.

(** ========================================================================= *)
(** 4. ABSOLUTE SHTUKA: RATIONAL FILTERED SYSTEM, COST BOUND & FROBENIUS      *)
(** ========================================================================= *)

Record AbsoluteShtuka : Type := mk_absolute_shtuka {
  abs_system       : RatFilteredSystem;
  abs_local_family : AbsShtukaFamily;
  abs_mat_bounds   : list R;
  abs_bounds_len   : length abs_mat_bounds = length (rfs_cutoffs abs_system);
  abs_bounds_dom   : Forall2 (fun b D => (IZR (Z.abs D) <= b)%R)
                             abs_mat_bounds (rfs_minors abs_system)
}.

Definition mk_absolute_shtuka_mat2
  (A : mat2) (Hdet : mat2_det A <> 0) (D : Z) (HD : 0 < D)
  (w1 w2 : R) (Hw1 : (0 < w1)%R) (Hw2 : (0 < w2)%R) (Hsum : (w1 + w2 = 1)%R) : AbsoluteShtuka.
Proof.
  refine (mk_absolute_shtuka
    (mk_rank2_shtuka_system A Hdet D HD w1 w2 Hw1 Hw2 Hsum)
    (mk_abs_shtuka (fun p => mk_local_shtuka (Z.of_nat p) 1 (-1) A) (fun _ => eq_refl))
    [INR (Z.to_nat (mat2_frob_norm_sq A)); (INR (Z.to_nat (mat2_frob_norm_sq A)) / 2)%R]
    eq_refl _).
  assert (Hfn : 0 <= mat2_frob_norm_sq A) by (unfold mat2_frob_norm_sq; nia).
  cbn [rfs_minors mk_rank2_shtuka_system].
  constructor.
  - rewrite INR_IZR_INZ, Z2Nat.id by exact Hfn; apply IZR_le.
    destruct (Z.eq_dec (m11 A) 0); unfold mat2_frob_norm_sq;
      [pose proof (Z_abs_le_sq (m12 A)) | pose proof (Z_abs_le_sq (m11 A))]; nia.
  - constructor; [| constructor].
    rewrite INR_IZR_INZ, Z2Nat.id by exact Hfn.
    pose proof (mat2_hadamard_det_bound A) as Hhad.
    apply IZR_le in Hhad; rewrite mult_IZR in Hhad; replace (IZR 2) with 2%R in Hhad by reflexivity; lra.
Defined.

Definition kuttaka_absolute_shtuka (q : Z) : AbsoluteShtuka :=
  mk_absolute_shtuka_mat2 (kuttaka_mat q)
    (ltac:(rewrite kuttaka_mat_det; lia))
    1 ltac:(lia) (/ 2)%R (/ 2)%R ltac:(lra) ltac:(lra) ltac:(lra).

Theorem absolute_shtuka_master_properties :
  forall (AS : AbsoluteShtuka) (M : nat) (lnB lnB2 : R),
    (0 < lnB)%R -> (0 < lnB2)%R ->
    let S := abs_system AS in
    (forall p j1 j2 x1 y1 x2 y2,
       In p (primes_up_to M) ->
       (j1 < length (rfs_cutoffs S))%nat ->
       (j2 < length (rfs_cutoffs S))%nat ->
       (nth j1 (rfs_cutoffs S) 0%nat <= nth j2 (rfs_cutoffs S) 0%nat)%nat ->
       Z.prime (Z.of_nat p) /\
       (rfs_local_dim S (Z.of_nat p) j1 <= rfs_local_dim S (Z.of_nat p) j2)%R /\
       ls_apply (as_local (abs_local_family AS) p) (x1 + x2, y1 + y2) =
       ((fst (ls_apply (as_local (abs_local_family AS) p) (x1, y1)) +
         fst (ls_apply (as_local (abs_local_family AS) p) (x2, y2))) mod Z.of_nat p,
        (snd (ls_apply (as_local (abs_local_family AS) p) (x1, y1)) +
         snd (ls_apply (as_local (abs_local_family AS) p) (x2, y2))) mod Z.of_nat p)) /\
    (shtuka_weighted_loss_sum S (primes_up_to M) <=
     shtuka_matrix_entropy_cost (abs_mat_bounds AS) (rfs_weights S))%R /\
    (sc_total_loss_rho lnB S (primes_up_to M) <=
     sc_matrix_entropy_cost_rho lnB (abs_mat_bounds AS) (rfs_weights S))%R /\
    (forall p, In p (primes_up_to M) ->
       (forall j, (j < length (rfs_cutoffs S))%nat ->
          mat_frob_pow (Z.of_nat p) (rfs_reduce_at S (Z.of_nat p) j) = rfs_reduce_at S (Z.of_nat p) j /\
          mat_fp_image_size (Z.of_nat p) (rfs_amb_dim S)
                            (mat_frob_pow (Z.of_nat p) (rfs_reduce_at S (Z.of_nat p) j)) =
          mat_fp_image_size (Z.of_nat p) (rfs_amb_dim S) (rfs_reduce_at S (Z.of_nat p) j) /\
          mat_fp_im_dim (Z.of_nat p) (rfs_amb_dim S)
                        (mat_frob_pow (Z.of_nat p) (rfs_reduce_at S (Z.of_nat p) j)) =
          rfs_local_dim S (Z.of_nat p) j) /\
       rfs_frob_local_loss S (Z.of_nat p) = rfs_local_loss S (Z.of_nat p) /\
       sc_local_loss_rho lnB S p = (rfs_frob_local_loss S (Z.of_nat p) * pc_log_rho lnB p)%R) /\
    (map (bvcyl_rebase lnB2) (map (pp_cyl lnB) (prime_seq_up_to M)) =
     map (pp_cyl lnB2) (prime_seq_up_to M) /\
     sc_total_loss_rho lnB2 S (primes_up_to M) =
     ((lnB / lnB2) * sc_total_loss_rho lnB S (primes_up_to M))%R).
Proof.
  intros AS M lnB lnB2 H1 H2 S.
  assert (Hpr : Forall (fun p => Z.prime (Z.of_nat p)) (primes_up_to M))
    by (rewrite Forall_forall; exact (primes_up_to_Zprime M)).
  pose proof (primes_up_to_NoDup M) as Hnd.
  split; [intros p j1 j2 x1 y1 x2 y2 Hin Hj1 Hj2 Hle; split;
          [exact (primes_up_to_Zprime M p Hin)
          | split; [exact (proj2 (proj2 (shtuka_line_frob_compat S (Z.of_nat p) j1 j2
                                          (primes_up_to_Zprime M p Hin) Hj1 Hj2 Hle)))
                   | exact (abs_shtuka_all_places_linear (abs_local_family AS) M p x1 y1 x2 y2 Hin)]] |].
  split; [exact (shtuka_line_log_loss_cost_bound S (abs_mat_bounds AS) (primes_up_to M)
                   Hnd Hpr (abs_bounds_len AS) (abs_bounds_dom AS)) |].
  split; [exact (sc_loss_cost_bound_cylinder lnB S (abs_mat_bounds AS) (primes_up_to M)
                   H1 Hnd Hpr (abs_bounds_len AS) (abs_bounds_dom AS)) |].
  split; [intros p Hin; pose proof (primes_up_to_Zprime M p Hin) as Hp; split;
          [intros j _; destruct (mat_frob_preserves_im_dim (Z.of_nat p) (rfs_amb_dim S)
                                   (firstn (nth j (rfs_cutoffs S) 0%nat) (rfs_mat S)) Hp) as [Hm [_ [Hs Hd]]];
             change (mat_red (Z.of_nat p) (firstn (nth j (rfs_cutoffs S) 0%nat) (rfs_mat S)))
               with (rfs_reduce_at S (Z.of_nat p) j) in Hm, Hs, Hd;
             split; [exact Hm | split; assumption]
          | split; [exact (proj1 (proj2 (sc_frob_preserves_cylinder_loss_and_dim lnB S p Hp)))
                   | symmetry; exact (proj2 (proj2 (sc_frob_preserves_cylinder_loss_and_dim lnB S p Hp)))]] |].
  split; [exact (abs_shtuka_places_rebase_invariant lnB lnB2 M H1 H2)
         | exact (sc_rebase_scaling lnB lnB2 S (primes_up_to M) ltac:(lra) ltac:(lra))].
Qed.

Corollary kuttaka_absolute_shtuka_properties :
  forall (q : Z) (M : nat) (lnB lnB2 : R),
    (0 < lnB)%R -> (0 < lnB2)%R ->
    let AS := kuttaka_absolute_shtuka q in
    let S := abs_system AS in
    (shtuka_weighted_loss_sum S (primes_up_to M) <=
     shtuka_matrix_entropy_cost (abs_mat_bounds AS) (rfs_weights S))%R /\
    (sc_total_loss_rho lnB S (primes_up_to M) <=
     sc_matrix_entropy_cost_rho lnB (abs_mat_bounds AS) (rfs_weights S))%R /\
    (forall p, In p (primes_up_to M) ->
       rfs_local_dim S (Z.of_nat p) 1%nat = 2%R /\
       rfs_stage_loss S (Z.of_nat p) 1%nat = 0%R /\
       rfs_frob_local_loss S (Z.of_nat p) = rfs_local_loss S (Z.of_nat p)).
Proof.
  intros q M lnB lnB2 H1 H2 AS S.
  destruct (absolute_shtuka_master_properties AS M lnB lnB2 H1 H2) as [_ [Hlog [Hcyl [Hfrob _]]]].
  split; [exact Hlog | split; [exact Hcyl | intros p Hin]].
  pose proof (primes_up_to_Zprime M p Hin) as Hp.
  destruct (sc_kuttaka_zero_stage2_loss q 1 ltac:(lia) (/ 2)%R (/ 2)%R ltac:(lra) ltac:(lra) ltac:(lra) p Hp)
    as [_ [Hd Hl]].
  unfold S, AS, kuttaka_absolute_shtuka, mk_absolute_shtuka_mat2,
         rfs_local_dim, rfs_stage_loss, rfs_reduce_at, mk_rank2_shtuka_system in Hd, Hl |- *;
    cbn [abs_system rfs_cutoffs rfs_amb_dim rfs_mat] in Hd, Hl |- *.
  split; [exact Hd | split; [exact Hl | exact (proj1 (proj2 (Hfrob p Hin)))]].
Qed.
