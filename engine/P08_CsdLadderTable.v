(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P08_CsdLadderTable.v — every CSD ladder, recoded at shift 128.

    P07_CsdLadder.v models the evaluator and carries four of the twenty-four tap
    lists. This file carries the other twenty. Each is the signed recoding
    (P10_CsdRecode.v sig_scan) of its P06_ScaleNumerators.v t128_ numerator,
    floor(c * 2^128) of the exact ratio, and reproduces it exactly; a layout
    narrows it to its width with P06 scale_at.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.

Require Import P07_CsdLadder.
From SBP Require Import P06_ScaleNumerators.

Import ListNotations.
Open Scope Z_scope.

Definition avogadro_taps : list tap :=
  [(-6, 1); (-3, -1); (0, -1); (2, -1); (8, 1); (10, 1); (16, 1); (19, 1);
   (25, -1); (27, -1); (29, 1); (32, -1); (34, -1); (36, -1); (39, 1);
   (47, 1); (50, -1); (52, 1); (55, -1); (58, 1); (62, -1); (63, -1);
   (65, 1); (71, -1); (74, -1); (77, -1); (80, 1); (83, 1); (86, -1);
   (88, -1); (91, 1); (92, 1); (94, -1); (96, 1); (99, -1); (100, -1);
   (104, 1); (107, 1); (110, -1); (112, -1); (118, 1); (120, 1); (121, 1);
   (125, -1); (127, -1); (128, -1)].

Definition avogadro_to_silver_taps : list tap :=
  [(-6, 1); (-1, -1); (3, 1); (11, -1); (18, -1); (21, -1); (26, -1);
   (28, 1); (33, -1); (34, -1); (41, 1); (44, 1); (46, 1); (53, 1); (55, 1);
   (57, 1); (64, 1); (68, 1); (71, -1); (75, 1); (80, -1); (81, -1); (83, 1);
   (87, -1); (92, -1); (94, 1); (98, -1); (103, 1); (105, 1); (106, 1);
   (108, -1); (112, 1); (116, 1); (120, 1); (123, -1); (126, -1); (128, -1)].

Definition base10_to_base2_taps : list tap :=
  [(-2, 1); (1, -1); (3, -1); (4, -1); (7, 1); (9, 1); (12, -1); (13, -1);
   (15, 1); (19, -1); (24, 1); (27, 1); (28, 1); (32, -1); (34, 1); (37, -1);
   (38, -1); (41, 1); (44, -1); (47, -1); (51, 1); (53, 1); (54, 1);
   (61, -1); (64, 1); (67, 1); (70, 1); (73, 1); (75, 1); (76, 1); (83, -1);
   (86, -1); (95, -1); (96, -1); (98, 1); (101, -1); (104, -1); (106, -1);
   (113, -1); (116, -1); (119, -1); (120, -1); (122, 1); (124, -1); (127, 1);
   (128, 1)].

Definition base10_to_silver_taps : list tap :=
  [(-1, 1); (1, 1); (3, 1); (6, -1); (8, 1); (10, -1); (12, 1); (14, -1);
   (17, 1); (20, 1); (22, -1); (30, 1); (32, 1); (33, 1); (35, -1); (38, 1);
   (43, -1); (44, -1); (47, 1); (50, -1); (54, 1); (58, -1); (62, -1);
   (66, -1); (69, 1); (72, 1); (76, -1); (77, -1); (79, 1); (82, -1);
   (83, -1); (86, 1); (88, -1); (91, 1); (100, -1); (103, 1); (104, 1);
   (106, -1); (109, 1); (113, 1); (114, 1); (117, -1); (120, -1); (122, -1);
   (124, -1); (127, -1)].

Definition base2_to_base10_taps : list tap :=
  [(2, 1); (4, 1); (7, -1); (8, -1); (12, 1); (18, 1); (20, 1); (23, -1);
   (25, -1); (26, -1); (31, 1); (33, 1); (39, -1); (43, -1); (45, 1);
   (54, -1); (58, -1); (60, 1); (62, -1); (66, 1); (69, 1); (74, -1);
   (78, 1); (81, 1); (83, 1); (84, 1); (86, -1); (88, 1); (91, -1); (93, -1);
   (95, -1); (102, 1); (103, 1); (106, -1); (111, -1); (114, 1); (117, 1);
   (121, 1); (122, 1); (126, -1)].

Definition e2trib_taps : list tap :=
  [(-1, 1); (2, -1); (3, -1); (6, 1); (11, 1); (13, -1); (15, 1); (18, -1);
   (26, 1); (30, 1); (32, 1); (34, 1); (36, -1); (40, 1); (42, 1); (45, 1);
   (47, -1); (51, 1); (53, 1); (54, 1); (57, -1); (60, 1); (69, -1); (72, 1);
   (76, 1); (80, 1); (83, -1); (86, 1); (90, 1); (93, 1); (94, 1); (98, -1);
   (100, -1); (103, -1); (105, -1); (106, -1); (111, 1); (113, 1); (116, 1);
   (121, 1); (124, 1); (126, 1)].

Definition i2s_taps : list tap :=
  [(-2, 1); (-1, 1); (1, -1); (4, 1); (6, 1); (8, 1); (11, 1); (14, -1);
   (16, 1); (20, -1); (21, -1); (29, 1); (31, 1); (37, 1); (40, -1);
   (43, -1); (44, -1); (48, 1); (57, -1); (59, -1); (61, -1); (63, -1);
   (69, 1); (71, 1); (76, -1); (78, 1); (81, -1); (83, -1); (86, 1); (90, 1);
   (92, -1); (97, 1); (100, -1); (107, 1); (110, -1); (112, -1); (116, 1);
   (119, -1); (121, -1); (124, 1); (126, 1); (128, 1)].

Definition lightms_to_silver_taps : list tap :=
  [(-4, 1); (-1, -1); (2, 1); (4, 1); (8, -1); (11, -1); (14, 1);
   (17, 1); (20, -1); (22, -1); (29, -1); (31, 1); (33, -1); (37, 1);
   (39, 1); (41, 1); (43, 1); (46, 1); (49, -1); (51, -1); (52, -1);
   (56, 1); (59, -1); (62, 1); (66, -1); (68, -1); (69, -1); (72, 1);
   (73, 1); (75, -1); (78, 1); (80, 1); (82, 1); (88, -1); (91, -1);
   (92, -1); (98, 1); (100, 1); (103, -1); (106, -1); (110, 1); (111, 1);
   (117, -1); (120, 1); (123, -1); (127, 1); (128, 1)].

Definition phi2silver_taps : list tap :=
  [(1, 1); (5, 1); (6, 1); (10, -1); (14, 1); (16, 1); (18, 1); (20, 1);
   (23, -1); (25, 1); (27, -1); (32, 1); (35, 1); (38, 1); (41, 1); (44, 1);
   (46, 1); (48, 1); (51, 1); (56, -1); (58, -1); (59, -1); (61, 1);
   (64, -1); (67, 1); (71, 1); (74, -1); (76, -1); (78, -1); (82, 1);
   (83, 1); (89, -1); (91, -1); (96, 1); (98, -1); (102, 1); (107, 1);
   (108, 1); (110, -1); (113, 1); (117, -1); (121, 1); (123, 1); (125, 1)].

Definition pi_taps : list tap :=
  [(0, 1); (3, 1); (6, 1); (8, 1); (12, 1); (15, -1); (16, -1); (22, 1);
   (25, 1); (28, 1); (31, -1); (33, 1); (38, -1); (39, -1); (43, 1);
   (46, -1); (51, -1); (52, -1); (57, 1); (58, 1); (63, -1); (65, -1);
   (67, -1); (73, -1); (76, 1); (78, 1); (80, 1); (81, 1); (84, -1);
   (86, -1); (89, 1); (92, -1); (94, -1); (96, -1); (97, -1); (102, 1);
   (106, 1); (113, -1); (114, -1); (117, 1); (119, 1); (121, -1); (124, 1);
   (125, 1)].

Definition plastic_to_silver_taps : list tap :=
  [(2, 1); (4, 1); (7, 1); (10, -1); (12, -1); (15, -1); (16, -1); (20, 1);
   (29, -1); (33, -1); (38, 1); (39, 1); (42, -1); (46, 1); (48, -1);
   (51, 1); (55, -1); (58, -1); (62, 1); (65, -1); (70, -1); (74, -1);
   (76, -1); (78, 1); (81, -1); (82, -1); (87, 1); (90, -1); (93, 1);
   (95, 1); (98, -1); (100, -1); (103, -1); (105, -1); (108, -1); (109, -1);
   (112, 1); (115, -1); (119, 1); (121, 1); (124, -1); (128, 1)].

Definition s2i_taps : list tap :=
  [(3, 1); (4, 1); (7, -1); (11, -1); (14, -1); (17, -1); (19, 1); (21, -1);
   (23, 1); (29, -1); (31, -1); (37, 1); (43, -1); (45, -1); (48, -1);
   (52, 1); (54, 1); (58, 1); (63, -1); (66, -1); (69, -1); (71, 1);
   (73, -1); (79, 1); (82, -1); (85, 1); (88, 1); (90, -1); (93, 1); (97, 1);
   (99, 1); (100, 1); (102, -1); (107, 1); (110, 1); (115, 1); (118, -1);
   (119, -1); (124, 1); (128, 1)].

Definition silver2phi_taps : list tap :=
  [(-1, 1); (3, -1); (5, -1); (6, -1); (8, 1); (11, -1); (15, 1); (19, -1);
   (21, -1); (23, -1); (24, -1); (31, 1); (33, 1); (38, -1); (41, 1);
   (45, 1); (47, -1); (51, 1); (62, -1); (65, -1); (66, -1); (69, 1);
   (71, -1); (74, 1); (78, 1); (79, 1); (82, -1); (84, -1); (88, -1);
   (91, 1); (94, 1); (96, 1); (98, -1); (100, 1); (106, -1); (108, -1);
   (115, -1); (117, -1); (120, 1); (126, 1)].

Definition silver_to_avogadro_taps : list tap :=
  [(6, 1); (11, 1); (16, -1); (20, -1); (21, -1); (23, 1); (28, -1);
   (32, -1); (33, -1); (35, 1); (37, -1); (42, 1); (43, 1); (45, -1);
   (49, 1); (52, 1); (54, 1); (57, -1); (60, 1); (62, 1); (64, -1); (68, 1);
   (74, 1); (75, 1); (78, -1); (79, -1); (83, 1); (86, 1); (90, 1); (94, 1);
   (96, -1); (100, 1); (105, 1); (108, -1); (110, -1); (113, -1); (118, 1);
   (126, -1)].

Definition silver_to_base10_taps : list tap :=
  [(1, 1); (3, -1); (7, 1); (15, -1); (17, -1); (20, 1); (21, 1); (23, -1);
   (26, 1); (27, 1); (30, -1); (31, -1); (34, 1); (38, -1); (40, -1);
   (44, -1); (45, -1); (49, 1); (51, -1); (53, 1); (55, -1); (58, 1);
   (61, -1); (65, 1); (68, 1); (71, 1); (75, 1); (77, 1); (80, -1); (84, -1);
   (85, -1); (88, 1); (92, 1); (93, 1); (95, -1); (99, 1); (103, -1);
   (111, 1); (115, -1); (118, 1); (122, -1); (124, -1); (127, -1)].

Definition silver_to_lightms_taps : list tap :=
  [(4, 1); (7, 1); (11, -1); (14, 1); (18, 1); (20, 1); (23, 1);
   (26, -1); (30, -1); (32, -1); (33, -1); (35, 1); (38, -1); (40, -1);
   (43, 1); (47, -1); (49, -1); (52, 1); (58, -1); (64, -1); (67, 1);
   (71, -1); (74, -1); (76, -1); (82, 1); (85, 1); (88, -1); (90, -1);
   (92, -1); (95, -1); (98, -1); (99, -1); (102, 1); (108, 1); (111, -1);
   (114, 1); (116, 1); (119, -1); (123, 1); (126, -1); (128, -1)].

Definition silver_to_plastic_taps : list tap :=
  [(-2, 1); (0, -1); (3, 1); (7, 1); (9, 1); (11, -1); (14, 1); (18, -1);
   (23, 1); (25, 1); (31, -1); (35, 1); (38, -1); (45, 1); (46, 1); (49, -1);
   (52, -1); (55, -1); (57, -1); (61, -1); (64, -1); (67, -1); (69, 1);
   (71, -1); (74, 1); (77, -1); (80, -1); (82, -1); (87, 1); (89, 1);
   (91, 1); (93, -1); (97, 1); (98, 1); (101, -1); (103, -1); (105, -1);
   (108, -1); (110, -1); (113, -1); (115, 1); (121, -1); (123, -1);
   (124, -1); (128, 1)].

Definition trib2e_taps : list tap :=
  [(1, 1); (3, 1); (6, -1); (18, 1); (20, -1); (29, 1); (31, 1); (34, 1);
   (35, 1); (39, -1); (40, -1); (43, 1); (44, 1); (48, -1); (51, 1); (53, 1);
   (55, 1); (57, 1); (59, 1); (63, -1); (67, 1); (70, 1); (71, 1); (76, -1);
   (79, 1); (80, 1); (86, -1); (87, -1); (89, 1); (92, -1); (93, -1);
   (96, 1); (98, 1); (100, 1); (101, 1); (103, -1); (106, 1); (107, 1);
   (111, -1); (116, -1); (121, 1); (125, -1); (128, 1)].

Theorem table_is_in_range :
in_range csd_m avogadro_taps
  /\ in_range csd_m avogadro_to_silver_taps
  /\ in_range csd_m base10_to_base2_taps
  /\ in_range csd_m base10_to_silver_taps
  /\ in_range csd_m base2_to_base10_taps
  /\ in_range csd_m e2trib_taps
  /\ in_range csd_m i2s_taps
  /\ in_range csd_m lightms_to_silver_taps
  /\ in_range csd_m phi2silver_taps
  /\ in_range csd_m pi_taps
  /\ in_range csd_m plastic_to_silver_taps
  /\ in_range csd_m s2i_taps
  /\ in_range csd_m silver2phi_taps
  /\ in_range csd_m silver_to_avogadro_taps
  /\ in_range csd_m silver_to_base10_taps
  /\ in_range csd_m silver_to_lightms_taps
  /\ in_range csd_m silver_to_plastic_taps
  /\ in_range csd_m trib2e_taps.
Proof.
  unfold in_range, csd_m, SCALE_BITS.
  repeat split; intros sh sg Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin]; [inversion Heq; lia |]);
    contradiction.
Qed.

Theorem table_tap_counts :
length avogadro_taps = 46%nat
  /\ length avogadro_to_silver_taps = 37%nat
  /\ length base10_to_base2_taps = 46%nat
  /\ length base10_to_silver_taps = 46%nat
  /\ length base2_to_base10_taps = 40%nat
  /\ length e2trib_taps = 42%nat
  /\ length i2s_taps = 42%nat
  /\ length lightms_to_silver_taps = 47%nat
  /\ length phi2silver_taps = 44%nat
  /\ length pi_taps = 44%nat
  /\ length plastic_to_silver_taps = 42%nat
  /\ length s2i_taps = 40%nat
  /\ length silver2phi_taps = 40%nat
  /\ length silver_to_avogadro_taps = 38%nat
  /\ length silver_to_base10_taps = 43%nat
  /\ length silver_to_lightms_taps = 41%nat
  /\ length silver_to_plastic_taps = 45%nat
  /\ length trib2e_taps = 43%nat.
Proof. repeat split; reflexivity. Qed.

(** ** Each list reproduces its 2^128 numerator exactly *)

Theorem avogadro_numerator : num csd_m avogadro_taps = t128_avogadro.
Proof. vm_compute. reflexivity. Qed.

Theorem avogadro_to_silver_numerator : num csd_m avogadro_to_silver_taps = t128_avogadro_to_silver.
Proof. vm_compute. reflexivity. Qed.

Theorem base10_to_base2_numerator : num csd_m base10_to_base2_taps = t128_base10_to_base2.
Proof. vm_compute. reflexivity. Qed.

Theorem base10_to_silver_numerator : num csd_m base10_to_silver_taps = t128_base10_to_silver.
Proof. vm_compute. reflexivity. Qed.

Theorem base2_to_base10_numerator : num csd_m base2_to_base10_taps = t128_base2_to_base10.
Proof. vm_compute. reflexivity. Qed.

Theorem e2trib_numerator : num csd_m e2trib_taps = t128_e2trib.
Proof. vm_compute. reflexivity. Qed.

Theorem i2s_numerator : num csd_m i2s_taps = t128_i2s.
Proof. vm_compute. reflexivity. Qed.

Theorem lightms_to_silver_numerator : num csd_m lightms_to_silver_taps = t128_lightms_to_silver.
Proof. vm_compute. reflexivity. Qed.

Theorem phi2silver_numerator : num csd_m phi2silver_taps = t128_phi2silver.
Proof. vm_compute. reflexivity. Qed.

Theorem pi_numerator : num csd_m pi_taps = t128_pi.
Proof. vm_compute. reflexivity. Qed.

Theorem plastic_to_silver_numerator : num csd_m plastic_to_silver_taps = t128_plastic_to_silver.
Proof. vm_compute. reflexivity. Qed.

Theorem s2i_numerator : num csd_m s2i_taps = t128_s2i.
Proof. vm_compute. reflexivity. Qed.

Theorem silver2phi_numerator : num csd_m silver2phi_taps = t128_silver2phi.
Proof. vm_compute. reflexivity. Qed.

Theorem silver_to_avogadro_numerator : num csd_m silver_to_avogadro_taps = t128_silver_to_avogadro.
Proof. vm_compute. reflexivity. Qed.

Theorem silver_to_base10_numerator : num csd_m silver_to_base10_taps = t128_silver_to_base10.
Proof. vm_compute. reflexivity. Qed.

Theorem silver_to_lightms_numerator : num csd_m silver_to_lightms_taps = t128_silver_to_lightms.
Proof. vm_compute. reflexivity. Qed.

Theorem silver_to_plastic_numerator : num csd_m silver_to_plastic_taps = t128_silver_to_plastic.
Proof. vm_compute. reflexivity. Qed.

Theorem trib2e_numerator : num csd_m trib2e_taps = t128_trib2e.
Proof. vm_compute. reflexivity. Qed.

(** ** Every forward-and-back pair: the numerator product against 2^256,
    and a one-octave displacement, 2^23, carried through both ladders. *)

Theorem i2s_s2i_product_drift :
  num csd_m i2s_taps * num csd_m s2i_taps - 2 ^ (2 * csd_m) = -1629726681673634763224007263579593963291.
Proof. vm_compute. reflexivity. Qed.

Theorem i2s_s2i_round_trip_on_one_octave :
  ladder s2i_taps (ladder i2s_taps (2 ^ 23)) = 2 ^ 23 + (1).
Proof. vm_compute. reflexivity. Qed.

Theorem base10_to_base2_base2_to_base10_product_drift :
  num csd_m base10_to_base2_taps * num csd_m base2_to_base10_taps - 2 ^ (2 * csd_m) = -126081111404072142251435869881885226636.
Proof. vm_compute. reflexivity. Qed.

Theorem base10_to_base2_base2_to_base10_round_trip_on_one_octave :
  ladder base2_to_base10_taps (ladder base10_to_base2_taps (2 ^ 23)) = 2 ^ 23 + (2).
Proof. vm_compute. reflexivity. Qed.

Theorem base10_to_silver_silver_to_base10_product_drift :
  num csd_m base10_to_silver_taps * num csd_m silver_to_base10_taps - 2 ^ (2 * csd_m) = -914291761751175745802888692645759650748.
Proof. vm_compute. reflexivity. Qed.

Theorem base10_to_silver_silver_to_base10_round_trip_on_one_octave :
  ladder silver_to_base10_taps (ladder base10_to_silver_taps (2 ^ 23)) = 2 ^ 23 + (0).
Proof. vm_compute. reflexivity. Qed.

Theorem avogadro_to_silver_silver_to_avogadro_product_drift :
  num csd_m avogadro_to_silver_taps * num csd_m silver_to_avogadro_taps - 2 ^ (2 * csd_m) = -13819039848610167576207663978866727868268.
Proof. vm_compute. reflexivity. Qed.

Theorem avogadro_to_silver_silver_to_avogadro_round_trip_on_one_octave :
  ladder silver_to_avogadro_taps (ladder avogadro_to_silver_taps (2 ^ 23)) = 2 ^ 23 + (2).
Proof. vm_compute. reflexivity. Qed.

Theorem lightms_to_silver_silver_to_lightms_product_drift :
  num csd_m lightms_to_silver_taps * num csd_m silver_to_lightms_taps - 2 ^ (2 * csd_m) = -1873261159831492665065131534465969919503.
Proof. vm_compute. reflexivity. Qed.

Theorem lightms_to_silver_silver_to_lightms_round_trip_on_one_octave :
  ladder silver_to_lightms_taps (ladder lightms_to_silver_taps (2 ^ 23)) = 2 ^ 23 + (-2).
Proof. vm_compute. reflexivity. Qed.

Theorem plastic_to_silver_silver_to_plastic_product_drift :
  num csd_m plastic_to_silver_taps * num csd_m silver_to_plastic_taps - 2 ^ (2 * csd_m) = -735495048173089210593730206581316987711.
Proof. vm_compute. reflexivity. Qed.

Theorem plastic_to_silver_silver_to_plastic_round_trip_on_one_octave :
  ladder silver_to_plastic_taps (ladder plastic_to_silver_taps (2 ^ 23)) = 2 ^ 23 + (0).
Proof. vm_compute. reflexivity. Qed.

Theorem phi2silver_silver2phi_product_drift :
  num csd_m phi2silver_taps * num csd_m silver2phi_taps - 2 ^ (2 * csd_m) = -682812451226948039911551194402697229664.
Proof. vm_compute. reflexivity. Qed.

Theorem phi2silver_silver2phi_round_trip_on_one_octave :
  ladder silver2phi_taps (ladder phi2silver_taps (2 ^ 23)) = 2 ^ 23 + (2).
Proof. vm_compute. reflexivity. Qed.

Theorem e2trib_trib2e_product_drift :
  num csd_m e2trib_taps * num csd_m trib2e_taps - 2 ^ (2 * csd_m) = -389519479498168858317338048583681370636.
Proof. vm_compute. reflexivity. Qed.

Theorem e2trib_trib2e_round_trip_on_one_octave :
  ladder trib2e_taps (ladder e2trib_taps (2 ^ 23)) = 2 ^ 23 + (0).
Proof. vm_compute. reflexivity. Qed.

(** AVOGADRO and PI have no reverse entry: constants.py carries PI for
    pi -> e only. *)

(** ** The phi^10 pair, e <-> phi^10

    Recoded from P06 t128_e2phi10 and t128_phi10_2e by the same sig_scan;
    P10_CsdRecode.v signed_recode_rebuilds_the_phi10_lists rebuilds both lists
    from their numerators. *)

Definition e2phi10_taps : list tap :=
  [(2, 1); (5, -1); (7, -1); (8, -1); (10, 1); (12, -1); (15, 1); (16, 1);
   (20, -1); (22, 1); (25, -1); (27, -1); (28, -1); (33, 1); (40, -1);
   (42, -1); (45, -1); (48, -1); (51, -1); (52, -1); (55, 1); (60, 1);
   (66, 1); (71, -1); (72, -1); (75, 1); (76, 1); (79, -1); (81, -1);
   (85, 1); (87, 1); (89, -1); (93, 1); (95, -1); (97, 1); (100, -1);
   (103, 1); (106, 1); (109, 1); (112, -1); (115, 1); (117, 1); (120, 1);
   (123, -1); (125, -1); (128, 1)].

Definition phi10_2e_taps : list tap :=
  [(-2, 1); (0, 1); (2, -1); (4, 1); (11, -1); (13, 1); (16, -1); (22, -1);
   (25, -1); (26, -1); (28, 1); (32, -1); (34, -1); (37, 1); (38, 1);
   (41, -1); (44, -1); (48, 1); (49, 1); (56, -1); (58, 1); (63, -1);
   (66, -1); (68, -1); (73, 1); (75, 1); (78, 1); (80, 1); (85, 1); (86, 1);
   (90, -1); (91, -1); (93, 1); (97, -1); (102, 1); (103, 1); (108, -1);
   (111, 1); (113, -1); (118, 1); (120, 1); (123, 1)].

Theorem phi10_pair_is_in_range :
  in_range csd_m e2phi10_taps /\ in_range csd_m phi10_2e_taps.
Proof.
  unfold in_range, csd_m, SCALE_BITS.
  split; intros sh sg Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin]; [inversion Heq; lia |]);
    contradiction.
Qed.

Theorem phi10_pair_tap_counts :
  length e2phi10_taps = 46%nat /\ length phi10_2e_taps = 42%nat.
Proof. split; reflexivity. Qed.

Theorem e2phi10_numerator : num csd_m e2phi10_taps = t128_e2phi10.
Proof. vm_compute. reflexivity. Qed.

Theorem phi10_2e_numerator : num csd_m phi10_2e_taps = t128_phi10_2e.
Proof. vm_compute. reflexivity. Qed.

Theorem e2phi10_phi10_2e_product_drift :
  num csd_m e2phi10_taps * num csd_m phi10_2e_taps - 2 ^ (2 * csd_m) = -1596488396358114029633058879128135608288.
Proof. vm_compute. reflexivity. Qed.

Theorem e2phi10_phi10_2e_round_trip_on_one_octave :
  ladder phi10_2e_taps (ladder e2phi10_taps (2 ^ 23)) = 2 ^ 23 + (2).
Proof. vm_compute. reflexivity. Qed.

(** e -> phi^10 is e -> phi over ten, to the floor: one factor of the base
    phi^10 is ten factors of phi. *)
Theorem e2phi10_is_a_tenth_of_e2phi : t128_e2phi10 = t128_e2phi / 10.
Proof. vm_compute. reflexivity. Qed.
