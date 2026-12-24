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
 *    - [P125d8_PeterssonUpperCylSupply]: concrete zero-slack [SiegelLowerCyl]
 *      and [PeterssonUpperCyl] supplies on Cesàro Mertens ([m = 1]), mod-[q]
 *      residue-averaged Mertens ([m = INR q]), and [pp_wedge_hyp] at [beta = 1]
 *      unconditionally, plus exact [<->] equivalence with [pp_sum_beta_cancel]
 *      (and [Hdec_beta_prop] for [0 < beta < 1]).
 *    - [P125d9_GraySpiralPrimeCF]: exact Euler continued fraction summation of
 *      the Petersson prime margin, 1D Gray-spiral bit-parity telescoping and
 *      unconditional [O(p^{-1/2})] alternating CF sign cancellation across
 *      primes (with concrete [PeterssonUpperCyl] at growing lever [sqrt p_m]),
 *      and exact [<->] phase-discrepancy equivalence to [pp_wedge_hyp] /
 *      [Hdec_beta_prop].
 *    - [P125d10_PrimeStackErh]: wires [P02c_PrimeStack] into ERH — mod-4
 *      Gray-LSB [pgray_chi4] exact Cesàro prime-race identity +
 *      [PeterssonUpperCyl], prime complex-spiral critical-strip mirror &
 *      Cayley/idele bridge, conditional [prime_stack_erh_closure], and
 *      Section 4 dishonest/forced boundary contrast (external forcing [F(X)]
 *      + explicit [ForcedBetaBoundary] contract, zero axioms).
 *    - [P125d11_DualBoundaryUsbSolver]: feeds both the honest ([beta = 1])
 *      and dishonest forced ([beta < 1]) boundaries directly into
 *      [P120_UniversalSolverWitness] ([DomainAffineWitness], XOR envelope
 *      separation into affine forward vs. [RegUnstable] mirror, exact
 *      forcing-cancel solver equivalence, and anti-cheat converse).
 *    - [P125d12_PrimeStackShtukaGrayClash]: couples the base Prime-Stack
 *      Shtuka-Entropy Polyhedron ([P02c4], [P03e], [P03g]) to the Prime-Stack
 *      Gray Spiral ([P125d9] CF cancellation, [P125d10] mod-4 Cesàro race and
 *      [pcx] strip mirror), proves clash contradiction engines, unconditional
 *      [beta = 1] inhabitation, [<->] equivalence to [pp_wedge_hyp] /
 *      [Hdec_beta_prop] / [pp_gray_discrepancy_bound], conditional ERH/RH
 *      discharge at [beta = 1/2], and the anti-cheat [~ riemann_hypothesis]
 *      converse.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P125d1_MovingBaseCore
                        P125d2_MovingBaseErhClosures
                        P125d3_MovingBaseConverse
                        P125d4_MovingBaseMertensAndUsb
                        P125d5_HilbertPolyaInStrip
                        P125d6_PeterssonSqrtWedge
                        P125d7_SelmerCubePeterssonAsymmetry
                        P125d8_PeterssonUpperCylSupply
                        P125d9_GraySpiralPrimeCF
                        P125d10_PrimeStackErh
                        P125d11_DualBoundaryUsbSolver
                        P125d12_PrimeStackShtukaGrayClash.
