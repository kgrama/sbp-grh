(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap1_FiniteCharDualGroup.v — Constructive Dual Character Group of
    (Z/qZ)^* by Subgroup Extension (Facade; P87 composed analysis series,
    strictly below P108/P117).

    Re-export facade for:
      - [P87ap1a_UnitSubgroupExt]: unit group [U_q] and coset subgroup extension
      - [P87ap1_FiniteCharDualGroupCore]: subgroup dual extension [subgroup_dual_extend]
        and full dual group [U_q_dual_group]
      - [P87ap1_FiniteCharDualGroupComplete]: completeness [sub_dual_complete],
        principal split [sub_dual_trivial_split], lifting [lift_char], and
        [finite_char_dual_group_exists]

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From SBP Require Export
  P87ap1a_UnitSubgroupExt
  P87ap1_FiniteCharDualGroupCore
  P87ap1_FiniteCharDualGroupComplete.
