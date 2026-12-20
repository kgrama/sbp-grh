(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P06_ScaleNumerators.v — every rebase scale, over 2^128, narrowed per width.

    A rebase from base A to base B multiplies a displacement by
    c = ln A / ln B. Each c is stored once, as floor(c * 2^128), and a layout
    of width W reads it narrowed to Q = 2^W: scale_at n p = n / 2^(128 - W)
    (floor). P102_DynamicRebaseScaleFilter.v rebase_error_width_relative shows
    the narrowed scale moves any finite displacement of a width-W word by at
    most 5/4 code.

    The numerators are computed with mpmath at 120 digits from the exact
    ratios: phi = (1 + sqrt 5)/2, silver = 1 + sqrt 2, tribonacci and plastic
    as the real roots of x^3 - x^2 - x - 1 and x^3 - x - 1, Avogadro
    6.02214076e23, 1/alpha 137.035999177 (CODATA 2022), light-ms 299792.458 m.
    They are inputs, not values Coq derives. The CSD ladders of
    P07_CsdLadder.v and P08_CsdLadderTable.v are the signed recodings of the
    t128_ numerators (P10_CsdRecode.v sig_scan) and reproduce them exactly.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Lia.
From SBP Require Import P04_Layout.

Import ListNotations.
Open Scope Z_scope.

Definition SCALE_BITS : Z := 128.

(** The scale denominator of a layout is its word width. *)
Definition p_q (p : SbpParams) : Z := 2 ^ p_width p.

(** A 2^128 numerator narrowed to the layout's width, by floor. *)
Definition scale_at (n : Z) (p : SbpParams) : Z := n / 2 ^ (SCALE_BITS - p_width p).

Theorem named_widths_fit_the_scale : forall p, In p named_layouts ->
  0 < p_width p <= SCALE_BITS.
Proof.
  intros p Hin; cbn in Hin;
  repeat (destruct Hin as [Heq | Hin]; [rewrite <- Heq; split; vm_compute; [reflexivity | discriminate] |]);
  contradiction.
Qed.

Theorem p_q_pos : forall p, In p named_layouts -> 0 < p_q p.
Proof.
  intros p Hin. pose proof (named_widths_fit_the_scale p Hin).
  unfold p_q. apply Z.pow_pos_nonneg; lia.
Qed.

(** ** The CSD ladder ratios, ln source / ln target *)

Definition t128_e2phi : Z := 707136336225300988755653054716659079299.
Definition t128_phi2e : Z := 163747898821626430907091605614239006851.
Definition t128_silver_to_base2 : Z := 432687167666651512384371052296736600153.
Definition t128_base2_to_silver : Z := 267611563018490313131355235497716813537.
Definition t128_avogadro : Z := 18632126953104031358505748589406248961397.
Definition t128_avogadro_to_silver : Z := 21139874427268143513312992732487647039707.
Definition t128_base10_to_base2 : Z := 1130393554869435518674010122299176348979.
Definition t128_base10_to_silver : Z := 888986369707842837535239580601872332462.
Definition t128_base2_to_base10 : Z := 102435199438739363750012109250103232700.
Definition t128_e2trib : Z := 558409465355764747921482113426460414100.
Definition t128_i2s : Z := 1899616896602103002303318937039690993045.
Definition t128_phi2silver : Z := 185787163619637251145101671403621218472.
Definition t128_pi : Z := 389531395041969593093088289785991088536.
Definition t128_plastic_to_silver : Z := 108566058862002294079012277406275265137.
Definition t128_s2i : Z := 60955495523564088451836200926014872081.
Definition t128_silver2phi : Z := 623251289170751155875962568056956246276.
Definition t128_silver_to_avogadro : Z := 5477425593784841420285462713666864124.
Definition t128_silver_to_base10 : Z := 130251816206552409180760365771104838574.
Definition t128_silver_to_plastic : Z := 1066558834787388458615711080607587737425.
Definition t128_trib2e : Z := 207360541719228603279436973195153764473.

(** Light-ms (299792.458 m), ln silver / ln light-ms and back. *)
Definition t128_silver_to_lightms : Z := 23782377271711548172092571185151102491.
Definition t128_lightms_to_silver : Z := 4868818954236654292306480400830633998563.

(** phi^10 (Lucas L_10, P84_WidthAndRange.v dB table), ln e / ln phi^10 and
    back: the last stage of the 64-bit chord chain (P106_SumDiffWidths.v). *)
Definition t128_e2phi10 : Z := 70713633622530098875565305471665907929.
Definition t128_phi10_2e : Z := 1637478988216264309070916056142390068512.

(** ** Gateway and zoom scales (P83, P86, P102) *)
Definition s128_base2_to_phi : Z := 490149557726056899595036673425472380152.
Definition s128_phi_to_base2 : Z := 236238281585948186687064987793821025320.
Definition s128_base2_to_trib : Z := 387059946509334792625331040920904460926.
Definition s128_trib_to_base2 : Z := 299158025214380112296096728635073854019.
Definition s128_base2_to_e : Z := 235865763225513294137944142764154484399.
Definition s128_e_to_base2 : Z := 490923683258796565746369346286093237521.
Definition s128_silver_to_light_ms : Z := t128_silver_to_lightms.
Definition s128_light_ms_to_silver : Z := t128_lightms_to_silver.

(** The scales at width 16 and 32. *)
Theorem gateway_scales_at_16_and_32 :
  scale_at s128_base2_to_phi sbp16 = 94399 /\ scale_at s128_base2_to_phi sbp32 = 6186557180 /\
  scale_at s128_phi_to_base2 sbp16 = 45497 /\ scale_at s128_phi_to_base2 sbp32 = 2981746314 /\
  scale_at s128_base2_to_trib sbp16 = 74545 /\ scale_at s128_base2_to_trib sbp32 = 4885383356 /\
  scale_at s128_trib_to_base2 sbp16 = 57615 /\ scale_at s128_trib_to_base2 sbp32 = 3775905129 /\
  scale_at s128_base2_to_e sbp16 = 45426 /\ scale_at s128_base2_to_e sbp32 = 2977044471 /\
  scale_at s128_e_to_base2 sbp16 = 94548 /\ scale_at s128_e_to_base2 sbp32 = 6196328018.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Polar Cylinder radian / turn gateway scales (P00J, P86c)
    Exact ratios floor(c * 2^128) computed with mpmath at 120 digits:
      1 / (2*pi), 2*pi, ln 2 / (2*pi), 2*pi / ln 2,
      ln(1 + sqrt 2) / (2*pi), 2*pi / ln(1 + sqrt 2). *)
Definition s128_rad_to_turn    : Z := 54157620742477409023451113735280473968.
Definition s128_turn_to_rad    : Z := 2138057168129933495719360746323741566601.
Definition s128_base2_to_turn  : Z := 37539202123483027982259314570135846135.
Definition s128_turn_to_base2  : Z := 3084564473598155715115280023933038215277.
Definition s128_silver_to_turn : Z := 47733096458241321006173597401908918971.
Definition s128_turn_to_silver : Z := 2425823963434163539089694240827071702397.

(** The cylinder radian/turn scales at width 16 and 32. *)
Theorem cylinder_radian_scales_at_16_and_32 :
  scale_at s128_rad_to_turn sbp16 = 10430 /\ scale_at s128_rad_to_turn sbp32 = 683565275 /\
  scale_at s128_turn_to_rad sbp16 = 411774 /\ scale_at s128_turn_to_rad sbp32 = 26986075409 /\
  scale_at s128_base2_to_turn sbp16 = 7229 /\ scale_at s128_base2_to_turn sbp32 = 473811343 /\
  scale_at s128_turn_to_base2 sbp16 = 594065 /\ scale_at s128_turn_to_base2 sbp32 = 38932677165 /\
  scale_at s128_silver_to_turn sbp16 = 9193 /\ scale_at s128_silver_to_turn sbp32 = 602476378 /\
  scale_at s128_turn_to_silver sbp16 = 467196 /\ scale_at s128_turn_to_silver sbp32 = 30618203003.
Proof. repeat split; vm_compute; reflexivity. Qed.
