(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2_HolomorphicBoxIdentity.v — Analytic Continuation / Identity
    Theorem on Right Half-Planes via Cauchy Disk Expansion (Facade).

    Re-export facade for:
      - [P87ap2c_CauchyDiskFormula]: Cauchy integral formula on disks
      - [P87ap2_HolomorphicBoxIdentityCore]: complex powers [c_pow], finite sums
        [c_sum_nat], geometric Cauchy expansion [c_geom_cauchy_identity],
        circle continuity, and complex Riemann integral linearity
      - [P87ap2_HolomorphicBoxIdentityTheorem]: Cauchy power-series zero
        theorem [hol_box_power_series_zero] and half-plane identity theorem
        [holomorphic_identity_halfplane]

    Promotes [A87ap2_HolomorphicBoxIdentity] with ZERO [Admitted], ZERO custom
    [Axiom]/[Parameter], ZERO [vm_compute]. *)

From SBP Require Export
  P87ap2c_CauchyDiskFormula
  P87ap2_HolomorphicBoxIdentityCore
  P87ap2_HolomorphicBoxIdentityTheorem.
