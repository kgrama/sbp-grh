
type bool =
| True
| False

type nat =
| O
| S of nat

type ('a, 'b) prod =
| Pair of 'a * 'b

type comparison =
| Eq
| Lt
| Gt

val compOpp : comparison -> comparison

type sumbool =
| Left
| Right

type positive =
| XI of positive
| XO of positive
| XH

type z =
| Z0
| Zpos of positive
| Zneg of positive

module Pos :
 sig
  val succ : positive -> positive

  val add : positive -> positive -> positive

  val add_carry : positive -> positive -> positive

  val pred_double : positive -> positive

  val mul : positive -> positive -> positive

  val iter : ('a1 -> 'a1) -> 'a1 -> positive -> 'a1

  val compare_cont : comparison -> positive -> positive -> comparison

  val compare : positive -> positive -> comparison

  val of_succ_nat : nat -> positive
 end

module Z :
 sig
  val double : z -> z

  val succ_double : z -> z

  val pred_double : z -> z

  val pos_sub : positive -> positive -> z

  val add : z -> z -> z

  val opp : z -> z

  val sub : z -> z -> z

  val mul : z -> z -> z

  val pow_pos : z -> positive -> z

  val pow : z -> z -> z

  val compare : z -> z -> comparison

  val leb : z -> z -> bool

  val ltb : z -> z -> bool

  val of_nat : nat -> z

  val pos_div_eucl : positive -> z -> (z, z) prod

  val div_eucl : z -> z -> (z, z) prod

  val modulo : z -> z -> z
 end

val z_lt_dec : z -> z -> sumbool

val z_le_dec : z -> z -> sumbool

val z_lt_ge_dec : z -> z -> sumbool

val z_le_gt_dec : z -> z -> sumbool

module W :
 sig
  val rdx : z -> z

  val half : z -> z

  val msb : z -> z -> z
 end

val mp_pos : z -> z -> z

val vadd : z -> z -> z -> z -> z -> z

val sBP8_MSB_Z : z

val clamp_disp : z -> z

val from_disp : z -> z

type ftok = { ft_depth : z; ft_path : z; ft_phase : z; ft_content : z;
              ft_scale : z }

val fcnn_vadd : z -> z -> z -> z -> z -> z

val fcnn_same_span : z -> ftok -> bool

val fcnn_masked_tap : z -> z -> z -> ftok -> ftok -> z -> z

val fcnn_apply_disp : ftok -> z -> ftok

val fcnn_rf : nat -> z -> z

val fcnn_turn : z -> z -> ftok -> ftok
