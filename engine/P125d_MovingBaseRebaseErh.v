(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d_MovingBaseRebaseErh.v — Moving-Base SBP Sub-Logarithmic Drift
 *   Closure of Full ERH and Quasi-ERH (Facade Module).
 *
 *  Minimal consolidated stack (reduced via Memristor-CNN structural
 *  deduplication from 10 files / 4,040 lines to 4 core modules + facade):
 *    - [P125d1_MovingBaseCore]: trajectory definitions, continuous cylinder
 *      link, [B_0 < 1] orientation-reversal symmetry, and beta-decay bound.
 *    - [P125d2_MovingBaseErhClosures]: Quasi-ERH, full ERH/RH/GRH/Dedekind
 *      strip closures, and Hilbert-Polya circle corollary under bounded value
 *      dial and sub-logarithmic base drift.
 *    - [P125d3_MovingBaseConverse]: converse proving [~ riemann_hypothesis]
 *      forces linear-in-[ln X] base drift (non-vacuity).
 *    - [P125d4_MovingBaseMertensAndUsb]: two-sided effective base corridor
 *      around [B = 1], unconditional prime-cylinder Mertens corridor (exact
 *      outer wall [Qr / (2 * D)]), minimal [P120] universal solver carriers
 *      ([moving_base_gain_usb], [moving_base_drift_usb]), and constructive
 *      [<->] equivalence with [P120b.erh_prime_usb].
 *    - [P125d5_HilbertPolyaInStrip]: strip Hilbert-Polya operator
 *      [hp_strip_op], mirror-reciprocal Cayley trichotomy on [(0, 1)],
 *      [N23_IdeleNormLine] embedding ([strip_idele]), and direct bridge into
 *      [P108k_HilbertPolyaLandauOpenAi].
 *    - [P125d6_PeterssonSqrtWedge]: unconditional prime irrational-sqrt &
 *      integer Petersson strict margin, plus the [P03a]/[P03b] Siegel-Petersson
 *      collision wedge driving moving-base drift and contracting the strip idele
 *      defect.
 *    - [P125d7_SelmerCubePeterssonAsymmetry]: unconditional contrast between
 *      the symmetric Petersson [2*sqrt p] wall and parity-asymmetric Selmer
 *      cubes [m^r] ([m^3] for [r = 3]), proving the asymmetric 3-regime
 *      discretization trigger ([RegUnstable] forward vs. [RegStable] /
 *      [RegMetastable] mirror) via [P125a] and [P116i].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P125d1_MovingBaseCore
                        P125d2_MovingBaseErhClosures
                        P125d3_MovingBaseConverse
                        P125d4_MovingBaseMertensAndUsb
                        P125d5_HilbertPolyaInStrip
                        P125d6_PeterssonSqrtWedge
                        P125d7_SelmerCubePeterssonAsymmetry.
