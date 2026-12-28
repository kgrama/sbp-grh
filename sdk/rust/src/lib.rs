//! SBP 4-to-64-bit Number System SDK (Rust)
//! License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
//! Copyright (c) 2026 kgrama. No patent license is granted.
//!
//! Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
//! and cylinder layers (P00-P03e, P06, P85, P88), derived from the Rocq/Coq 9.1.1 engine.
//!
//! Zero external dependencies. Uses `u64` words and `i128`/`u128` intermediates for exact 64-bit ops.

pub mod format;
pub mod ieee_bridge;
pub mod layers23;
pub mod lines;
pub mod ops;
pub mod polar_complex;
pub mod word;

pub use format::*;
pub use ieee_bridge::*;
pub use layers23::*;
pub use lines::*;
pub use ops::*;
pub use polar_complex::*;
pub use word::*;
pub mod two_readings;
