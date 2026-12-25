(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_RebasingMirrorAdder.v — Shifter-Free, Carry-Free Rebasing Mirror
      Half & Full Adders at Arbitrary Bitwidth W (4 <= W).

    Builds directly on [SBP_MirrorAdder.v] (unsigned `SbpWord W`, sentinel
    separation, XNOR sign testing, zero carry bits) and [N06_RebaseLine.v]
    (the 1D rebase line `L_beta`):

      - State is a pair of unsigned W-bit SBP words:
            Record SbpRebased := { rb_word : SbpWord W; rb_beta : SbpWord W }.
      - **Zero shifters** (no `Z.shiftr`, no `Z.shiftl`, no `/ 2`, no `quot2`).
      - **Zero carry bits** (no `SbpCarry`, no `SbpAddOut`, no `cin`).
      - **Zero rounding error** when `beta` stays within `[0, top]`:
          * When `raw` is in `[lo, hi]`: `word' = raw`, `beta' = beta`.
          * On underflow (`raw < lo`): `raw' = raw + S`, `beta' = beta - 1` (finer).
          * On overflow  (`raw > hi`): `raw' = raw - S`, `beta' = beta + 1` (coarser).
        Fixed mirror-anchored rebase step:
          * `AxMult`: window `[H, top]` (`top = full - 3`), anchor `one = 3*Q`, step `S = Q`.
          * `AxSign`: window `[0, full - 1]`, anchor `H = 2*Q`, step `S = H`.
      - Exact conservation law (when `beta` does not clamp):
            raw = sw_code rb_word + (sw_code rb_beta - sw_code beta) * S.
      - Signed `AxMult` adders use **XNOR** (`sw_same_sign_xnor` / `bit_xnor`)
        from [SBP_MirrorAdder.v].

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps N01_SignMirrorLine
                        N06_RebaseLine.
Require Import SBP_MirrorAdder.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. REBASED SBP STATE & SYMMETRIC `L_beta` STEP HELPERS                    *)
(** ========================================================================= *)

Section RebasingMirrorAdder.

Variable W : Z.
Hypothesis HW : 4 <= W.

Let Q    := w_quarter W.
Let H    := w_msb W.
Let full := w_full W.
Let top  := full - 3.
Let one  := w_one W.

Record SbpRebased : Type := mk_rebased {
  rb_word : SbpWord W;
  rb_beta : SbpWord W
}.

(** Step the rebase coordinate `beta` one slot coarser (`+1`) or finer (`-1`)
    on `L_beta`, clamped monotonically inside `[0, top]`. *)
Definition beta_step_coarse (beta : SbpWord W) : SbpWord W :=
  clamp_window W 0 top (sw_code W beta + 1)
    (ltac:(lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia)).

Definition beta_step_fine (beta : SbpWord W) : SbpWord W :=
  clamp_window W 0 top (sw_code W beta - 1)
    (ltac:(lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia)).

Lemma beta_step_coarse_exact : forall beta : SbpWord W,
  sw_code W beta < top ->
  sw_code W (beta_step_coarse beta) = sw_code W beta + 1.
Proof.
  intros beta Hb. pose proof (sw_range W beta).
  unfold beta_step_coarse. apply clamp_window_exact. lia.
Qed.

Lemma beta_step_fine_exact : forall beta : SbpWord W,
  0 < sw_code W beta ->
  sw_code W beta <= top + 1 ->
  sw_code W (beta_step_fine beta) = sw_code W beta - 1.
Proof.
  intros beta Hlo Hhi. unfold beta_step_fine. apply clamp_window_exact. lia.
Qed.

(** Shifter-free single rebase step by fixed step `S`:
    - `raw < lo`  -> `raw + S`, `beta - 1` (finer)
    - `raw > hi`  -> `raw - S`, `beta + 1` (coarser)
    - in-window   -> `raw`,     `beta`     (unchanged) *)
Definition rebase_step_once (lo hi S raw : Z) (beta : SbpWord W)
  (Hlo : 0 <= lo) (Hhi : hi < full) (Hlh : lo <= hi) : SbpRebased :=
  if Z_lt_dec raw lo then
    mk_rebased (clamp_window W lo hi (raw + S) Hlo Hhi Hlh)
               (beta_step_fine beta)
  else if Z_lt_dec hi raw then
    mk_rebased (clamp_window W lo hi (raw - S) Hlo Hhi Hlh)
               (beta_step_coarse beta)
  else
    mk_rebased (sw_mk W raw ltac:(lia)) beta.

(** Two shifter-free rebase steps (covers every 3-operand full add/sub). *)
Definition rebase_step_twice (lo hi S raw : Z) (beta : SbpWord W)
  (Hlo : 0 <= lo) (Hhi : hi < full) (Hlh : lo <= hi) : SbpRebased :=
  if Z_lt_dec raw lo then
    let r1 := raw + S in
    let b1 := beta_step_fine beta in
    rebase_step_once lo hi S r1 b1 Hlo Hhi Hlh
  else if Z_lt_dec hi raw then
    let r1 := raw - S in
    let b1 := beta_step_coarse beta in
    rebase_step_once lo hi S r1 b1 Hlo Hhi Hlh
  else
    mk_rebased (sw_mk W raw ltac:(lia)) beta.

(** Exactness when NOT saturated: word is `raw`, `beta` is unchanged. *)
Theorem rebase_step_once_exact : forall lo hi S raw beta Hlo Hhi Hlh,
  lo <= raw <= hi ->
  let r := rebase_step_once lo hi S raw beta Hlo Hhi Hlh in
  sw_code W (rb_word r) = raw /\ rb_beta r = beta.
Proof.
  intros lo hi S raw beta Hlo Hhi Hlh Hrng r.
  unfold r, rebase_step_once.
  destruct (Z_lt_dec raw lo); [lia |].
  destruct (Z_lt_dec hi raw); [lia |].
  cbn [rb_word rb_beta sw_code sw_mk]. split; reflexivity.
Qed.

Theorem rebase_step_twice_exact : forall lo hi S raw beta Hlo Hhi Hlh,
  lo <= raw <= hi ->
  let r := rebase_step_twice lo hi S raw beta Hlo Hhi Hlh in
  sw_code W (rb_word r) = raw /\ rb_beta r = beta.
Proof.
  intros lo hi S raw beta Hlo Hhi Hlh Hrng r.
  unfold r, rebase_step_twice.
  destruct (Z_lt_dec raw lo); [lia |].
  destruct (Z_lt_dec hi raw); [lia |].
  cbn [rb_word rb_beta sw_code sw_mk]. split; reflexivity.
Qed.

(** Exact 0-LSB conservation law when underflowing/overflowing by 1 step `S`. *)
Theorem rebase_step_once_underflow : forall lo hi S raw beta Hlo Hhi Hlh,
  raw < lo ->
  lo <= raw + S <= hi ->
  let r := rebase_step_once lo hi S raw beta Hlo Hhi Hlh in
  sw_code W (rb_word r) = raw + S /\
  rb_beta r = beta_step_fine beta.
Proof.
  intros lo hi S raw beta Hlo Hhi Hlh Hlt Hfit r.
  unfold r, rebase_step_once.
  destruct (Z_lt_dec raw lo); [| lia].
  cbn [rb_word rb_beta].
  rewrite clamp_window_exact by exact Hfit.
  split; reflexivity.
Qed.

Theorem rebase_step_once_overflow : forall lo hi S raw beta Hlo Hhi Hlh,
  hi < raw ->
  lo <= raw - S <= hi ->
  let r := rebase_step_once lo hi S raw beta Hlo Hhi Hlh in
  sw_code W (rb_word r) = raw - S /\
  rb_beta r = beta_step_coarse beta.
Proof.
  intros lo hi S raw beta Hlo Hhi Hlh Hgt Hfit r.
  unfold r, rebase_step_once.
  destruct (Z_lt_dec raw lo); [lia |].
  destruct (Z_lt_dec hi raw); [| lia].
  cbn [rb_word rb_beta].
  rewrite clamp_window_exact by exact Hfit.
  split; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. MULTIPLICATIVE-MIRROR REBASING HALF & FULL ADDERS (STEP = Q, XNOR)     *)
(** ========================================================================= *)

Definition rebase_pos_once (raw : Z) (beta : SbpWord W) : SbpRebased :=
  rebase_step_once H top Q raw beta
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia)).

Definition rebase_pos_twice (raw : Z) (beta : SbpWord W) : SbpRebased :=
  rebase_step_twice H top Q raw beta
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia)).

Definition rmult_half_add_pos (a b beta : SbpWord W) : SbpRebased :=
  rebase_pos_once (raw_half W one a b) beta.

Definition rmult_full_add_pos (a b c beta : SbpWord W) : SbpRebased :=
  rebase_pos_twice (raw_full W one a b c) beta.

Definition rmult_half_sub_pos (a b beta : SbpWord W) : SbpRebased :=
  rebase_pos_once (raw_half W one a (sw_not_mult W HW b) + 1) beta.

Definition rmult_full_sub_pos (a b c beta : SbpWord W) : SbpRebased :=
  rebase_pos_twice (raw_full W one a (sw_not_mult W HW b) (sw_not_mult W HW c) + 2) beta.

(** Exact 0-LSB conservation for ANY two finite positive words `a, b ∈ [H, top]`:
    one rebase step of `±Q` always lands strictly inside `[H, top]`, with
    `raw = word' + (beta' - beta) * Q` when `beta ∈ [1, top - 1]`. *)
Theorem rmult_half_add_pos_exact_conservation : forall a b beta : SbpWord W,
  H <= sw_code W a <= top ->
  H <= sw_code W b <= top ->
  0 < sw_code W beta < top ->
  let r := rmult_half_add_pos a b beta in
  H <= sw_code W (rb_word r) <= top /\
  raw_half W one a b =
    sw_code W (rb_word r) + (sw_code W (rb_beta r) - sw_code W beta) * Q.
Proof.
  intros a b beta Ha Hb Hbeta r.
  pose proof (w_geom W HW) as Hg; fold Q H full one in Hg.
  unfold r, rmult_half_add_pos, rebase_pos_once.
  set (raw := raw_half W one a b).
  assert (Hraw_rng : H - Q <= raw <= top + Q - 3)
    by (unfold raw, raw_half, top in *; lia).
  match goal with
  | |- context [rebase_step_once H top Q raw beta ?p1 ?p2 ?p3] =>
      destruct (Z_lt_dec raw H) as [Hlt | Hge];
      [pose proof (rebase_step_once_underflow H top Q raw beta p1 p2 p3 Hlt ltac:(unfold top in *; lia)) as [Hw Hb'];
       cbv zeta in Hw, Hb'; rewrite Hw, Hb', beta_step_fine_exact by lia;
       split; [unfold top in *; lia | ring]
      | destruct (Z_lt_dec top raw) as [Hgt | Hle];
        [pose proof (rebase_step_once_overflow H top Q raw beta p1 p2 p3 Hgt ltac:(unfold top in *; lia)) as [Hw Hb'];
         cbv zeta in Hw, Hb'; rewrite Hw, Hb', beta_step_coarse_exact by lia;
         split; [unfold top in *; lia | ring]
        | pose proof (rebase_step_once_exact H top Q raw beta p1 p2 p3 ltac:(lia)) as [Hw Hb'];
          cbv zeta in Hw, Hb'; rewrite Hw, Hb';
          split; [lia | ring]]]
  end.
Qed.

(** Total signed multiplicative-mirror rebasing adders using **XNOR** for sign. *)
Definition rmult_half_add (a b beta : SbpWord W) : SbpRebased :=
  let r := rmult_half_add_pos (sw_mag W HW a) (sw_mag W HW b) beta in
  mk_rebased (sw_apply_sign W HW (sw_same_sign_xnor W a b) (rb_word r)) (rb_beta r).

Definition rmult_full_add (a b c beta : SbpWord W) : SbpRebased :=
  let same_ab  := sw_same_sign_xnor W a b in
  let same_abc := bit_xnor same_ab (sw_is_pos_half W c) in
  let r := rmult_full_add_pos (sw_mag W HW a) (sw_mag W HW b) (sw_mag W HW c) beta in
  mk_rebased (sw_apply_sign W HW same_abc (rb_word r)) (rb_beta r).

Definition rmult_half_sub (a b beta : SbpWord W) : SbpRebased :=
  let r := rmult_half_sub_pos (sw_mag W HW a) (sw_mag W HW b) beta in
  mk_rebased (sw_apply_sign W HW (sw_same_sign_xnor W a b) (rb_word r)) (rb_beta r).

Definition rmult_full_sub (a b c beta : SbpWord W) : SbpRebased :=
  let same_ab  := sw_same_sign_xnor W a b in
  let same_abc := bit_xnor same_ab (sw_is_pos_half W c) in
  let r := rmult_full_sub_pos (sw_mag W HW a) (sw_mag W HW b) (sw_mag W HW c) beta in
  mk_rebased (sw_apply_sign W HW same_abc (rb_word r)) (rb_beta r).

(** ========================================================================= *)
(** 3. SIGN-MIRROR REBASING HALF & FULL ADDERS (STEP = H, XNOR)               *)
(** ========================================================================= *)

Definition rebase_full_once (raw : Z) (beta : SbpWord W) : SbpRebased :=
  rebase_step_once 0 (full - 1) H raw beta
    (ltac:(lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia)).

Definition rebase_full_twice (raw : Z) (beta : SbpWord W) : SbpRebased :=
  rebase_step_twice 0 (full - 1) H raw beta
    (ltac:(lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia)).

Definition rsign_half_add (a b beta : SbpWord W) : SbpRebased :=
  rebase_full_once (raw_half W H a b) beta.

Definition rsign_full_add (a b c beta : SbpWord W) : SbpRebased :=
  rebase_full_twice (raw_full W H a b c) beta.

Definition rsign_half_sub (a b beta : SbpWord W) : SbpRebased :=
  rebase_full_once (raw_half W H a (sw_not_sign W HW b) + 1) beta.

Definition rsign_full_sub (a b c beta : SbpWord W) : SbpRebased :=
  rebase_full_twice (raw_full W H a (sw_not_sign W HW b) (sw_not_sign W HW c) + 2) beta.

(** Exact 0-LSB conservation for ANY two words `a, b ∈ [0, full)` and
    `beta ∈ [1, top - 1]`. *)
Theorem rsign_half_add_exact_conservation : forall a b beta : SbpWord W,
  0 < sw_code W beta < top ->
  let r := rsign_half_add a b beta in
  raw_half W H a b =
    sw_code W (rb_word r) + (sw_code W (rb_beta r) - sw_code W beta) * H.
Proof.
  intros a b beta Hbeta r.
  pose proof (w_geom W HW) as Hg; fold Q H full in Hg.
  pose proof (sw_range W a). pose proof (sw_range W b).
  unfold r, rsign_half_add, rebase_full_once.
  set (raw := raw_half W H a b).
  assert (Hraw_rng : -H <= raw <= full - 1 + H - 1)
    by (unfold raw, raw_half; lia).
  match goal with
  | |- context [rebase_step_once 0 (full - 1) H raw beta ?p1 ?p2 ?p3] =>
      destruct (Z_lt_dec raw 0) as [Hlt | Hge];
      [pose proof (rebase_step_once_underflow 0 (full - 1) H raw beta p1 p2 p3 Hlt ltac:(lia)) as [Hw Hb'];
       cbv zeta in Hw, Hb'; rewrite Hw, Hb', beta_step_fine_exact by lia; ring
      | destruct (Z_lt_dec (full - 1) raw) as [Hgt | Hle];
        [pose proof (rebase_step_once_overflow 0 (full - 1) H raw beta p1 p2 p3 Hgt ltac:(lia)) as [Hw Hb'];
         cbv zeta in Hw, Hb'; rewrite Hw, Hb', beta_step_coarse_exact by lia; ring
        | pose proof (rebase_step_once_exact 0 (full - 1) H raw beta p1 p2 p3 ltac:(lia)) as [Hw Hb'];
          cbv zeta in Hw, Hb'; rewrite Hw, Hb'; ring]]
  end.
Qed.

Theorem rsign_half_add_id_r : forall a beta : SbpWord W,
  rb_word (rsign_half_add a (sw_msb W HW) beta) = a /\
  rb_beta (rsign_half_add a (sw_msb W HW) beta) = beta.
Proof.
  intros a beta. pose proof (sw_range W a).
  pose proof (w_geom W HW) as Hg; fold Q H full in Hg.
  unfold rsign_half_add, rebase_full_once.
  match goal with
  | |- context [rebase_step_once 0 (full - 1) H ?raw beta ?p1 ?p2 ?p3] =>
      pose proof (rebase_step_once_exact 0 (full - 1) H raw beta p1 p2 p3
                    ltac:(unfold raw_half; rewrite sw_msb_code; lia)) as [Hw Hb];
      cbv zeta in Hw, Hb;
      split; [apply sw_eq; rewrite Hw; unfold raw_half; rewrite sw_msb_code; fold H; ring | exact Hb]
  end.
Qed.

(** XNOR-guarded mirror cancellation never saturates and never rebases. *)
Definition rsign_cancel_zero (a b beta : SbpWord W) : SbpRebased :=
  if negb (sw_same_sign_xnor W a b) && (sw_code W a + sw_code W b =? full - 1)
  then mk_rebased (sw_zero W HW) beta
  else rsign_half_add a b beta.

Theorem rsign_cancel_zero_spec : forall a beta : SbpWord W,
  rsign_cancel_zero a (sw_not_sign W HW a) beta = mk_rebased (sw_zero W HW) beta.
Proof.
  intros a beta. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range W a).
  unfold rsign_cancel_zero.
  assert (Hopp : sw_same_sign_xnor W a (sw_not_sign W HW a) = false).
  { unfold sw_same_sign_xnor, sw_is_pos_half.
    rewrite sw_not_sign_code. unfold not_sign.
    rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
    fold H.
    destruct (Z.leb_spec H (sw_code W a));
    destruct (Z.leb_spec H (2 ^ W - 1 - sw_code W a));
    unfold full, w_full in *; try reflexivity; lia. }
  rewrite Hopp. cbn [negb andb].
  rewrite sw_not_sign_code. unfold not_sign.
  rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
  replace (sw_code W a + (2 ^ W - 1 - sw_code W a)) with (full - 1) by (unfold full, w_full; lia).
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** ========================================================================= *)
(** 4. UNIFIED SHIFTER-FREE REBASING DUAL-MIRROR INTERFACE                    *)
(** ========================================================================= *)

Definition r_half_add (ax : MirrorAxis) (a b beta : SbpWord W) : SbpRebased :=
  match ax with
  | AxSign => rsign_half_add a b beta
  | AxMult => rmult_half_add a b beta
  end.

Definition r_full_add (ax : MirrorAxis) (a b c beta : SbpWord W) : SbpRebased :=
  match ax with
  | AxSign => rsign_full_add a b c beta
  | AxMult => rmult_full_add a b c beta
  end.

Definition r_half_sub (ax : MirrorAxis) (a b beta : SbpWord W) : SbpRebased :=
  match ax with
  | AxSign => rsign_half_sub a b beta
  | AxMult => rmult_half_sub a b beta
  end.

Definition r_full_sub (ax : MirrorAxis) (a b c beta : SbpWord W) : SbpRebased :=
  match ax with
  | AxSign => rsign_full_sub a b c beta
  | AxMult => rmult_full_sub a b c beta
  end.

End RebasingMirrorAdder.

(** ========================================================================= *)
(** 5. CONCRETE EXAMPLES AT W = 8 AND W = 32 (SHIFTER-FREE, EXACT)            *)
(** ========================================================================= *)

Definition rb8_1    : SbpWord 8 := sw_mod 8 ltac:(lia) 0xC0.
Definition rb8_m1   : SbpWord 8 := sw_mod 8 ltac:(lia) 0x3F.
Definition rb8_e    : SbpWord 8 := sw_mod 8 ltac:(lia) 0xE0.
Definition rb8_small: SbpWord 8 := sw_mod 8 ltac:(lia) 0x90.
Definition rb8_beta : SbpWord 8 := sw_mod 8 ltac:(lia) 0x80. (** alpha = 1 flank *)

(** Overflow e * e at W=8: raw = 0x100 > 0xFD.
    Subtracts fixed step Q = 0x40: word' = 0xC0, beta' = 0x81 (EXACT: 0xC0 + 0x40 = 0x100). *)
Example rb8_mult_e_mul_e_rebases :
  let r := rmult_half_add 8 ltac:(lia) rb8_e rb8_e rb8_beta in
  sw_code 8 (rb_word 8 r) = 0xC0 /\ sw_code 8 (rb_beta 8 r) = 0x81.
Proof. split; vm_compute; reflexivity. Qed.

(** Underflow 0x90 * 0x90 at W=8: raw = 0x60 < 0x80.
    Adds fixed step Q = 0x40: word' = 0xA0, beta' = 0x7F (EXACT: 0xA0 - 0x40 = 0x60). *)
Example rb8_mult_underflow_rebases :
  let r := rmult_half_add 8 ltac:(lia) rb8_small rb8_small rb8_beta in
  sw_code 8 (rb_word 8 r) = 0xA0 /\ sw_code 8 (rb_beta 8 r) = 0x7F.
Proof. split; vm_compute; reflexivity. Qed.

(** Non-saturated 1 / e at W=8: exact 0xA0, beta unchanged at 0x80. *)
Example rb8_mult_one_div_e_exact :
  let r := rmult_half_sub 8 ltac:(lia) rb8_1 rb8_e rb8_beta in
  sw_code 8 (rb_word 8 r) = 0xA0 /\ sw_code 8 (rb_beta 8 r) = 0x80.
Proof. split; vm_compute; reflexivity. Qed.

(** Sign-mirror cancellation of 1 and -1: emits 0, beta unchanged. *)
Example rb8_sign_cancel_zero :
  let r := rsign_cancel_zero 8 ltac:(lia) rb8_1 rb8_m1 rb8_beta in
  sw_code 8 (rb_word 8 r) = 0 /\ sw_code 8 (rb_beta 8 r) = 0x80.
Proof. split; vm_compute; reflexivity. Qed.

(** Overflow 3-operand full add e * e * e at W=8:
    raw = 0x120 -> 0x120 - 0x40 = 0xE0, beta' = 0x81 (EXACT: 0xE0 + 0x40 = 0x120). *)
Example rb8_mult_e_cubed_rebases :
  let r := rmult_full_add 8 ltac:(lia) rb8_e rb8_e rb8_e rb8_beta in
  sw_code 8 (rb_word 8 r) = 0xE0 /\ sw_code 8 (rb_beta 8 r) = 0x81.
Proof. split; vm_compute; reflexivity. Qed.

(** Non-saturated e^2 at W=32: exact 0xC1000000, beta unchanged. *)
Definition rb32_e    : SbpWord 32 := sw_mod 32 ltac:(lia) 0xC0800000.
Definition rb32_beta : SbpWord 32 := sw_mod 32 ltac:(lia) 0x80000000.

Example rb32_mult_e_sq_exact :
  let r := rmult_half_add 32 ltac:(lia) rb32_e rb32_e rb32_beta in
  sw_code 32 (rb_word 32 r) = 0xC1000000 /\ sw_code 32 (rb_beta 32 r) = 0x80000000.
Proof. split; vm_compute; reflexivity. Qed.
