/**
 * SBP 4-to-64-bit Number System SDK (JavaScript / ES Module)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e, P06, P85, P88), derived from the Rocq/Coq 9.1.1 engine.
 *
 * Zero dependencies. Works in Node.js (v18+) and modern browsers.
 * Thin re-export barrel preserving 100% public API compatibility.
 */

export * from "./core_bigint.js";
export * from "./ieee_bridge.js";
export * from "./polar_complex.js";
export * from "./layers23.js";
export * from "./lines.js";
export * from "./u32_tier.js";
export * from "./sbp_micro.js";
