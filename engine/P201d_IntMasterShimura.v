(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P201d_IntMasterShimura.v — P112 (Shimura Modularity) & P113 Corollaries
 *   Directly on [int_master]
 *
 *  Lifts Deuring supersingular vanishing, congruent-number point count,
 *  *kuttaka* quadratic twist sign law, and Frey curve discriminant/radical
 *  collapse onto [P02d_IntegerMaster.int_master].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia.
From SBP Require Import N12_QuadraticLine N16_RadicalLine
                        P02d_IntegerMaster P112_ShimuraModularity
                        P113_DiophantineCorollaries P201c_IntMasterMordell.

Open Scope Z_scope.

(** Deuring's supersingular trace theorem directly on [int_master]:
    for any valid [int_master] with [im_p m mod 4 = 3], the CM curve
    [y^2 = x^3 + (im_signed m) x] has exact Frobenius trace [0] at [im_p m]. *)
Theorem im_deuring_supersingular_3mod4 : forall m : int_master,
  Z.prime (im_p m) ->
  (im_p m) mod 4 = 3 ->
  ec_ap (im_signed m) 0 (Z.to_nat (im_p m)) = 0.
Proof.
  intros m Hp Hmod4.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  apply ec_ap_supersingular_3mod4; rewrite Z2Nat.id by lia; assumption.
Qed.

(** Congruent-number curve point count on [int_master]:
    [#E_{im_signed m}(F_{im_p m}) = im_p m + 1] whenever [im_p m == 3 mod 4]. *)
Corollary im_congruent_number_point_count : forall m : int_master,
  Z.prime (im_p m) ->
  (im_p m) mod 4 = 3 ->
  ec_point_count (- (im_signed m * im_signed m)) 0 (Z.to_nat (im_p m)) = im_p m + 1.
Proof.
  intros m Hp Hmod4.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  pose proof (congruent_number_ec_point_count (im_signed m) (Z.to_nat (im_p m))) as Hc.
  rewrite Z2Nat.id in Hc by lia.
  exact (Hc Hp Hmod4).
Qed.

(** Quadratic twist sign law on [int_master] via *kuttaka* inversion:
    twisting by [d = im_signed md] scales [ec_ap] by [qleg (im_p m) (im_signed md)]. *)
Theorem im_quadratic_twist_sign_law : forall m md : int_master,
  Z.prime (im_p m) ->
  2 < im_p m ->
  (im_signed md) mod (im_p m) <> 0 ->
  let d := im_signed md in
  ec_ap (d * d * im_signed m) (d * d * d * im_w m) (Z.to_nat (im_p m)) =
  qleg (im_p m) d * ec_ap (im_signed m) (im_w m) (Z.to_nat (im_p m)).
Proof.
  intros m md Hp Hp2 Hd d.
  pose proof (ec_ap_quadratic_twist (im_signed m) (im_w m) d (Z.to_nat (im_p m))) as Htw.
  rewrite Z2Nat.id in Htw by lia.
  exact (Htw Hp Hp2 Hd).
Qed.

(** Frey curve discriminant and radical collapse on [int_master] Fermat triples. *)
Theorem im_frey_disc_and_rad_collapse : forall ma mb mc : int_master, forall n : nat,
  (1 <= n)%nat ->
  im_fermat_solution ma mb mc n ->
  cubic_disc 0 (Z.of_nat (im_n (im_euler_pow n ma))) (- Z.of_nat (im_n (im_euler_pow n mb))) =
    Z.of_nat (16 * (im_n ma * im_n mb * im_n mc) ^ (2 * n)) /\
  (rad (16 * (im_n ma * im_n mb * im_n mc) ^ (2 * n)) <=
   2 * rad (im_n ma) * rad (im_n mb) * rad (im_n mc))%nat.
Proof.
  intros ma mb mc n Hn Hsol.
  pose proof (im_fermat_to_nat ma mb mc n Hsol) as Hnat.
  split.
  - apply frey_disc_exact. destruct Hnat as [_ [_ [_ [_ Heq]]]]. exact Heq.
  - exact (proj1 (frey_rad_collapse (im_n ma) (im_n mb) (im_n mc) n Hn Hnat)).
Qed.
