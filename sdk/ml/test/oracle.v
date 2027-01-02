(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(* P12G, P12H, P12I, P12K and P12L extracted to OCaml, the reference the C loops are compared with. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlZInt ExtrOcamlNatInt.
From SBP Require Import P12A_RebaseAccWord P12B_RebaseGemmWord P12B1_RebaseWord16
                        P12F_RebaseDiffusion P12G_RebaseInfer P12H_RebaseStateSpace
                        P12I_DeltaLine P12K_CodeSum P12L_RebaseExperts.
Extraction Language OCaml.
Extraction "oracle.ml" sbp4 sbp8 of_bin axpby wgelu wsigmoid wrelu wexp
  wsoftplus wtanh wgelut wcenter sstep quant quant_near keep_row pdot mdot csum wdot wnorm wsoft wsilu unquant wput route blk_for.
