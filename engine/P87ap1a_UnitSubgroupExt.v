(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap1a_UnitSubgroupExt.v — Unit Group U_q = (Z/qZ)^* and Coset Subgroup
    Extension (Facade; P87 composed analysis series, strictly below P108/P117).

    Re-export facade for:
      - [P87ap1a_UnitSubgroupExtCore]: finite sum permutation helpers,
        multiplicative unit group [U_q], subgroup predicates [is_subgroup] /
        [is_sub_char] / [is_sub_dual], and minimum coset order
        [subgroup_min_order].
      - [P87ap1a_UnitSubgroupExtCoset]: coset subgroup extension
        [coset_ext_list], [find_coset_k], [ext_char], uniqueness helpers, and
        [coset_ext_subgroup_spec].

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From SBP Require Export
  P87ap1a_UnitSubgroupExtCore
  P87ap1a_UnitSubgroupExtCoset.
