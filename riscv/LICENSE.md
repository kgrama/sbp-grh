# Licensing Notice (`riscv/`)

This directory contains components under two distinct licenses:

## 1. Ibex RISC-V Core (`riscv/ibex/`) — Apache License 2.0

The `riscv/ibex/` directory is a git submodule tracking the upstream
[lowRISC/ibex](https://github.com/lowRISC/ibex) repository. The Ibex core
retains its original license: **Apache License, Version 2.0**.

See [ibex/LICENSE](ibex/LICENSE) for the full text.

## 2. SBP Elements — PolyForm Noncommercial License 1.0.0 (Modified: No Patent License)

All SBP elements in `riscv/` outside the upstream `riscv/ibex/` submodule —
including any SBP-specific RTL extensions, wrappers, instructions, firmware,
benchmarks, scripts, and documentation added for SBP — are licensed under the
**PolyForm Noncommercial License 1.0.0, modified: no patent license**
(Copyright (c) 2026 kgrama. No patent license is granted.).

See [../LICENSE.md](../LICENSE.md) for the full terms.

## Note on Separation

Upstream `riscv/ibex/` is kept unmodified as a submodule; any SBP changes or
integrations should live alongside it (or be clearly marked) so the Apache 2.0
and PolyForm licensing boundaries remain unambiguous.
