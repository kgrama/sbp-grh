(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02_MasterCylinder.v — The Consolidated SBP Master Cylinder unifying all
    15 standalone 1D number lines (N01..N15) and core cylinders (P00J, P00M,
    P00P, P00Q, P00R, P01).

    Re-export facade for:
      - [P02_MasterCylinderCore]: [master_cyl] state, [mc_valid], 15-axis
        projections/operations, rebase group laws, [master_cylinder_coherence],
        and Euler base-line stepping ([mc_euler_step], [mc_euler_pow]).
      - [P02_MasterCylinderCompute]: domain-switching integral ([mc_integrate]),
        drive-list accumulator ([mc_run]), mirror-relative offset primitives,
        and carry-free 0-ULP bitwise / 1-bit Gray complex symmetries.
      - [P02_MasterCylinderDiscrete]: zero-float [discrete_cyl], [dc_of_mc]
        commutation, zero-cycle domain mode register ([dc_mode], [dc_state]),
        and CNN dense add/sub, memdrive & CSD ladders.
      - [P02_MasterCylinderSphere]: Riemann sphere S^2 compactification
        ([mc_ext], [mc_to_S2], [mc_rebase_ext], [mc_mirror_ext]).

    Zero continued-fraction approximations, zero Admitted, zero custom Axiom.
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Reals List.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N07_ComplexLine N13_SignedCFLine
                        N14_DivisorConvLine N15_VonMangoldtLine
                        P00C_Integers P00D_GrayAdder
                        P00E_NumberLineOps P00G_ReadingDomains
                        P00R_CylinderEquivalence P01_BaseVariantCylinder
                        P01a_EulerBaseStep.
From SBP Require Export P02_MasterCylinderCore
                        P02_MasterCylinderCompute
                        P02_MasterCylinderDiscrete
                        P02_MasterCylinderSphere.

Open Scope R_scope.

(* Preserve qualified P02_MasterCylinder.<decl> resolution for card anchors. *)
Notation discrete_cyl := P02_MasterCylinderDiscrete.discrete_cyl (only parsing).
Notation dc_euler_pow := P02_MasterCylinderDiscrete.dc_euler_pow (only parsing).

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem master_cylinder_coherence : forall m lnB2,
  mc_valid m -> lnB2 <> 0 ->
  mc_decode (mc_rebase lnB2 m) = mc_decode m /\
  mc_decode m <> (0, 0) /\
  mc_mirror (mc_rebase lnB2 m) = mc_rebase lnB2 (mc_mirror m) /\
  (bvcyl_mirror (mc_bv m) = mc_bv m <-> bv_rho (mc_bv m) = 0) /\
  gray_decode (mc_W m) (mc_gray m) = mc_w m /\
  (bvcyl_in_strip (mc_bv (mc_rebase lnB2 m)) <-> bvcyl_in_strip (mc_bv m)) /\
  mc_osc_point (mc_rebase lnB2 m) = mc_osc_point m /\
  mc_decay m * mc_decay (mc_mirror m) = / INR (mc_n m) /\
  (mc_gauss_radial (mc_rebase lnB2 m) = mc_gauss_radial m /\ 0 < mc_gauss_radial m) /\
  (mc_qleg m = - 1 \/ mc_qleg m = 0 \/ mc_qleg m = 1)%Z /\
  (forall q, mat2_det (kuttaka_mat q) = (- 1)%Z) /\
  ((0 <= mc_div_conv m)%Z /\ (1 <= div_conv_qleg (mc_p m) (mc_n m * mc_n m))%Z) /\
  (0 <= mc_von_mangoldt m /\ Rsum_l (map von_mangoldt (divisors (mc_n m))) = ln (INR (mc_n m))).
Proof.
  exact P02_MasterCylinderCore.master_cylinder_coherence.
Qed.

Theorem mc_euler_step_decode : forall s q m,
  mc_bv m = bvcyl_nat_base s (mc_n m) ->
  (1 <= mc_n m)%nat -> (1 <= q)%nat ->
  mc_decode (mc_euler_step q m) = c_mul (mc_decode m) (nat_cpow_neg q s) /\
  mc_decode (mc_euler_step q m) = nat_cpow_neg (mc_n m * q) s.
Proof.
  exact P02_MasterCylinderCore.mc_euler_step_decode.
Qed.

Theorem mc_compute_primitives_coherence : forall Q N Wr_n Wt_n m k ds M_one M_sign b,
  0 < Q -> (0 < N)%Z ->
  let Wr := Z.of_nat Wr_n in
  let Wt := Z.of_nat Wt_n in
  (3 <= Wr)%Z -> (2 <= Wt)%Z ->
  is_cx_code Wr Wt (mc_w m) ->
  let lnB := bv_lnB (mc_bv m) in
  (rd_log Q lnB (mc_w (mc_integrate k m)) =
     rd_log Q lnB (mc_w m) * pow (rd_log Q lnB 1%Z) k /\
   rd_lin Q lnB (mc_w (mc_integrate k m)) =
     rd_lin Q lnB (mc_w m) + INR k * rd_lin Q lnB 1%Z /\
   rd_ang_mod N (mc_w (mc_integrate k m)) =
     line_add_mod 0%Z N (rd_ang_mod N (mc_w m)) (rd_ang_mod N (Z.of_nat k))) /\
  (rd_lin Q lnB (mc_w (mc_run ds m)) =
     rd_lin Q lnB (mc_w m) + fold_right Rplus 0 (map (rd_lin Q lnB) ds) /\
   rd_log Q lnB (mc_w (mc_run ds m)) =
     rd_log Q lnB (mc_w m) * fold_right Rmult 1 (map (rd_log Q lnB) ds)) /\
  mc_w (mc_line_add M_one m b) =
    (mc_w (mc_line_add M_sign m b) - (M_one - M_sign))%Z /\
  mc_gray (mc_cx_recip Wr Wt m) = not_msb (Wr + Wt) (mc_gray m).
Proof.
  exact P02_MasterCylinderCompute.mc_compute_primitives_coherence.
Qed.
