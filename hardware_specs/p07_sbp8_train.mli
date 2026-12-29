
type comparison =
| Eq
| Lt
| Gt

module Pos :
 sig
  val succ : int -> int

  val add : int -> int -> int

  val add_carry : int -> int -> int

  val pred_double : int -> int

  val mul : int -> int -> int

  val iter : ('a1 -> 'a1) -> 'a1 -> int -> 'a1

  val compare_cont : comparison -> int -> int -> comparison

  val compare : int -> int -> comparison

  val of_succ_nat : int -> int
 end

module Z :
 sig
  val double : int -> int

  val succ_double : int -> int

  val pred_double : int -> int

  val pos_sub : int -> int -> int

  val add : int -> int -> int

  val opp : int -> int

  val sub : int -> int -> int

  val mul : int -> int -> int

  val pow_pos : int -> int -> int

  val pow : int -> int -> int

  val compare : int -> int -> comparison

  val leb : int -> int -> bool

  val ltb : int -> int -> bool

  val of_nat : int -> int

  val pos_div_eucl : int -> int -> int * int

  val div_eucl : int -> int -> int * int

  val div : int -> int -> int
 end

val z_lt_dec : int -> int -> bool

val z_le_dec : int -> int -> bool

val z_lt_ge_dec : int -> int -> bool

val z_le_gt_dec : int -> int -> bool

val sBP8_MSB_Z : int

val clamp_disp : int -> int

val to_disp : int -> int

val from_disp : int -> int

val sym_shift : int -> int -> int

val sgd_step_word : int -> int -> int -> int

val sgd_step_vec : int list -> int list -> int -> int list

val train_steps : int list -> (int list * int) list -> int list
