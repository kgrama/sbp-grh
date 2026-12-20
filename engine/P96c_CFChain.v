(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P96c_CFChain.v — the P94 correction from Ramanujan continued fractions.

    P96_ChainCorrection.v reads corr from chord pieces. This file reads it
    from two Ramanujan continued fractions of fixed depth:

      exp CF   e^x = 1 + 2x / (2 - x + x^2/(6 + x^2/(10 + x^2/(14 + x^2/(18 + x^2/22)))))
      ln CF    ln((1+u)/(1-u)) = 2u / (1 - u^2/(3 - 4u^2/(5 - 9u^2/(7 - ...)))),  u = t/(2+t)

    in Q23 integers (2^23 codes per neper, CH_R of P96), each division the
    round-half-up floor division kdiv. Notation: g is the P94 gap in native
    base-e codes, x = g / 2^23 nepers.

    SUM, any g, and DIFFERENCE for g >= 2 Np:
      k = g >> 23, lin = g land (2^23 - 1);  t = E_k * e^-lin / 2^23,
      E_k = round(2^23 e^-k) for k = 0 .. 18 (inputs, integer exp CF at Q60);
      n = ln CF(t), d = ln CF(-t). Past P96's absorption ends both are 0.

    DIFFERENCE for g < 2 Np: P96 dif_sq, d(g) = d(2g) - n(g) until the gap
    reaches SQ_T = 2^24 (P96 squaring_step), each n(g) the CF sum above.

    Operations per evaluation:
      sum and difference >= 2 Np: 14 divides, 3 multiplies
      difference < 2 Np:          one sum term per doubling, up to 24

    Measured against the exact corrections (Python integer mirror of these
    definitions, 300000 gaps log-uniform over 1 .. 144229622, f64 reference):
      sum max 2.2 codes, difference max 10.9 codes.
    P96b proves 48723 (sum) and 288200 (difference) for the chord chain. No
    error bound is proved here; the convergence of the two CFs at these depths
    is measured, not derived.

    Proved here:
      cf_reference     values the Python mirror returns

    No admissions; closed under the global context.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Bool.
From SBP Require Import P96_ChainCorrection.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** 1. THE TWO CONTINUED FRACTIONS                                            *)
(** ========================================================================= *)

(** Round-half-up floor division (sbp cf::kdiv_i128). *)
Definition kdiv (a b : Z) : Z :=
  if b =? 0 then a
  else if 0 <? b then (a + b / 2) / b else (a - (- b) / 2) / b.

(** ln(1 + t/q) * q, depth d levels below the top divide. *)
Definition ln_cf (d : nat) (t : Z) : Z :=
  let u := kdiv (t * CH_R) (2 * CH_R + t) in
  let v := kdiv (u * u) CH_R in
  let fix lv (k : nat) (h : Z) : Z :=
    match k with
    | O => h
    | S k' => lv k' ((2 * Z.of_nat k - 1) * CH_R
                     - kdiv (Z.of_nat k * Z.of_nat k * v * CH_R) h)
    end in
  kdiv (2 * u * CH_R) (lv d ((2 * Z.of_nat d + 1) * CH_R)).

(** The exp CF denominator at x: 2q + x + x^2 q / h, levels 22 .. 6. *)
Definition exp_den (x : Z) : Z :=
  let x2 := kdiv (x * x) CH_R in
  let h := fold_left (fun h a => a * CH_R + kdiv (x2 * CH_R) h)
                     [18; 14; 10; 6] (22 * CH_R) in
  2 * CH_R + x + kdiv (x2 * CH_R) h.

(** e^-x * q = q - 2 x q / den. *)
Definition exp_neg (x : Z) : Z := CH_R - kdiv (2 * x * CH_R) (exp_den x).

(** ========================================================================= *)
(** 2. SUM AND LARGE-GAP DIFFERENCE                                           *)
(** ========================================================================= *)

(** E_k = round(2^23 e^-k), k = 0 .. 18. *)
Definition cf_E : list Z :=
  [8388608; 3085996; 1135275; 417644; 153643; 56522; 20793; 7649; 2814;
   1035; 381; 140; 52; 19; 7; 3; 1; 0; 0].

(** t = e^-x * q from whole nepers and the lin fraction. *)
Definition cf_t (g : Z) : Z :=
  kdiv (nth (Z.to_nat (Z.shiftr g 23)) cf_E 0 * exp_neg (Z.land g (CH_R - 1)))
       CH_R.

Definition SUM_END : Z := 138415082.
Definition DIF_END : Z := 144229622.

Definition cf_sum (g : Z) : Z := if SUM_END <=? g then 0 else ln_cf 6 (cf_t g).

(** ========================================================================= *)
(** 3. DIFFERENCE                                                            *)
(** ========================================================================= *)

Definition cf_dif_big (g : Z) : Z := if DIF_END <=? g then 0 else ln_cf 6 (- cf_t g).

(** P96 dif_sq with the CF sum: d(g) = d(2g) - n(g) until g >= SQ_T. *)
Fixpoint cf_dif_sq (fuel : nat) (g : Z) : Z :=
  match fuel with
  | O => cf_dif_big g
  | S f => if (0 <? g) && (g <? SQ_T) then cf_dif_sq f (2 * g) - cf_sum g
           else cf_dif_big g
  end.

Definition cf_dif (g : Z) : Z := cf_dif_sq DIF_FUEL g.

(** The correction P94 takes. *)
Definition corr_cf (same : bool) (g : Z) : Z := if same then cf_sum g else cf_dif g.

(** Values the Python mirror of these definitions returns. *)
Theorem cf_reference :
  cf_sum 0 = 5814541 /\ cf_sum 8388608 = 2627829 /\ cf_sum 50000000 = 21604 /\
  cf_dif 1 = -133734422 /\ cf_dif 1000 = -75788468 /\
  cf_dif 1048576 = -17962449 /\ cf_dif 8388608 = -3847646 /\
  cf_dif 16777216 = -1219817 /\ cf_dif 50000000 = -21660.
Proof. repeat split; vm_compute; reflexivity. Qed.
