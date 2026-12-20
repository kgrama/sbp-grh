(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202c_ShtukaBundleMod.v — Rank-2 Shtuka Bundle Modifications on [int_master]
 *
 *  Packages [P114_AbsoluteShtuka.LocalShtuka] with its leg-modification
 *  divisor degree [ls_zero - ls_pole] and Frobenius determinant [mat2_det],
 *  proving unimodular *kuttaka* bundle roundtrip and CM elliptic Frobenius
 *  degree / supersingular trace vanishing on [int_master].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Lia.
From SBP Require Import N13_SignedCFLine P02d_IntegerMaster
                        P114_AbsoluteShtuka P201_IntegerMasterBridge.

Open Scope Z_scope.

(** Rank-2 shtuka bundle modification packaging a [P114.LocalShtuka] with its
    leg divisor degree [ls_zero - ls_pole] and Frobenius determinant. *)
Record ShtukaBundleMod : Type := mk_shtuka_bundle_mod {
  sb_shtuka : LocalShtuka
}.

Definition sb_mod_deg (B : ShtukaBundleMod) : Z :=
  ls_zero (sb_shtuka B) - ls_pole (sb_shtuka B).

Definition sb_det (B : ShtukaBundleMod) : Z :=
  mat2_det (ls_phi (sb_shtuka B)).

(** Sentinel-free invariant: in SBP, [0] is the sentinel ([N08_SentinelLine]),
    never a valid coordinate/leg. *)
Definition sb_legs_nonsentinel (B : ShtukaBundleMod) : Prop :=
  ls_zero (sb_shtuka B) <> 0 /\ ls_pole (sb_shtuka B) <> 0.

Definition im_kuttaka_bundle_mod (m : int_master) : ShtukaBundleMod :=
  mk_shtuka_bundle_mod (im_kuttaka_shtuka m).

Definition im_kuttaka_bundle_mod_inv (m : int_master) : ShtukaBundleMod :=
  mk_shtuka_bundle_mod (im_kuttaka_shtuka_inv m).

(** Kuttaka shtuka bundle modification on [int_master]:
    - neither leg is the SBP sentinel [0] ([1 <> 0] and [im_signed m <> 0]);
    - modification divisor degree is [1 - im_signed m];
    - Frobenius matrix is unimodular ([det = -1]);
    - exact Frobenius-modification roundtrip recovers [(x mod p, y mod p)]. *)
Theorem im_kuttaka_bundle_mod_properties : forall m x y,
  Z.prime (im_p m) ->
  sb_legs_nonsentinel (im_kuttaka_bundle_mod m) /\
  sb_mod_deg (im_kuttaka_bundle_mod m) = 1 - im_signed m /\
  sb_det (im_kuttaka_bundle_mod m) = -1 /\
  ls_apply (sb_shtuka (im_kuttaka_bundle_mod_inv m))
           (ls_apply (sb_shtuka (im_kuttaka_bundle_mod m)) (x, y)) =
  (x mod im_p m, y mod im_p m).
Proof.
  intros m x y Hp.
  unfold sb_legs_nonsentinel.
  split; [split | split; [| split]].
  - unfold im_kuttaka_bundle_mod, im_kuttaka_shtuka, kuttaka_shtuka; simpl. lia.
  - unfold im_kuttaka_bundle_mod, im_kuttaka_shtuka, kuttaka_shtuka; simpl.
    apply im_signed_never_zero.
  - unfold sb_mod_deg, im_kuttaka_bundle_mod, im_kuttaka_shtuka, kuttaka_shtuka; simpl.
    reflexivity.
  - unfold sb_det, im_kuttaka_bundle_mod, im_kuttaka_shtuka, kuttaka_shtuka; simpl.
    apply kuttaka_mat_det.
  - unfold im_kuttaka_bundle_mod, im_kuttaka_bundle_mod_inv; cbn [sb_shtuka].
    exact (im_kuttaka_shtuka_roundtrip m x y Hp).
Qed.

Definition im_cm_bundle_mod (m : int_master) : ShtukaBundleMod :=
  mk_shtuka_bundle_mod
    (as_local (cm_elliptic_shtuka_family (im_signed m)) (Z.to_nat (im_p m))).

(** CM elliptic shtuka bundle modification on [int_master]:
    - sign-mirror legs [(1, -1)] are sentinel-free;
    - Frobenius determinant equals [im_p m] ([deg Frob_p = p]);
    - supersingular trace vanishes ([ls_trace = 0]) whenever [im_p m == 3 mod 4]. *)
Theorem im_cm_bundle_mod_det_and_supersingular : forall m : int_master,
  Z.prime (im_p m) ->
  (im_p m) mod 4 = 3 ->
  sb_legs_nonsentinel (im_cm_bundle_mod m) /\
  sb_det (im_cm_bundle_mod m) = im_p m /\
  ls_trace (sb_shtuka (im_cm_bundle_mod m)) = 0.
Proof.
  intros m Hp Hmod4.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  unfold sb_legs_nonsentinel.
  split; [split | split].
  - unfold im_cm_bundle_mod, cm_elliptic_shtuka_family; simpl; lia.
  - unfold im_cm_bundle_mod, cm_elliptic_shtuka_family; simpl; lia.
  - unfold sb_det, im_cm_bundle_mod, cm_elliptic_shtuka_family, mat2_det; simpl.
    rewrite Z2Nat.id by lia. lia.
  - unfold im_cm_bundle_mod; simpl.
    exact (im_abs_shtuka_cm_supersingular_zero m Hp Hmod4).
Qed.

(** Integer trace and local rank-2 Artin / Frobenius Euler factor,
    delegating directly to [N13_SignedCFLine.mat2_trace / mat2_euler_poly]. *)
Definition sb_trace (B : ShtukaBundleMod) : Z :=
  mat2_trace (ls_phi (sb_shtuka B)).

Definition sb_euler_poly (B : ShtukaBundleMod) (z : Z) : Z :=
  mat2_euler_poly (ls_phi (sb_shtuka B)) z.

(** Exact local Artin Euler factor identity in [Z]:
    [det(I - z * Phi) = 1 - tr(Phi) * z + det(Phi) * z^2]. *)
Theorem sb_euler_poly_char : forall B z,
  sb_euler_poly B z = 1 - sb_trace B * z + sb_det B * z * z.
Proof.
  intros B z. apply mat2_euler_poly_char.
Qed.

(** At every supersingular prime [im_p m == 3 (mod 4)], the CM elliptic
    local Artin Euler factor collapses exactly in [Z] to [1 + im_p m * z^2]. *)
Corollary im_cm_euler_poly_supersingular : forall (m : int_master) (z : Z),
  Z.prime (im_p m) ->
  (im_p m) mod 4 = 3 ->
  sb_euler_poly (im_cm_bundle_mod m) z = 1 + im_p m * z * z.
Proof.
  intros m z Hp Hmod4.
  rewrite sb_euler_poly_char.
  destruct (im_cm_bundle_mod_det_and_supersingular m Hp Hmod4) as [_ [Hdet _]].
  rewrite Hdet.
  assert (Htr0 : sb_trace (im_cm_bundle_mod m) = 0).
  { unfold sb_trace, mat2_trace, im_cm_bundle_mod, cm_elliptic_shtuka_family; simpl.
    rewrite (im_deuring_supersingular_3mod4 m Hp Hmod4). lia. }
  rewrite Htr0. ring.
Qed.
