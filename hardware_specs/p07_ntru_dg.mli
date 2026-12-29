
module Pos :
 sig
  val succ : int -> int

  val add : int -> int -> int

  val add_carry : int -> int -> int

  val pred_double : int -> int

  val mul : int -> int -> int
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
 end

val ntru_det : int -> int -> int -> int -> int

val ntru_v1 : int -> int -> int -> int -> int

val ntru_v2 : int -> int -> int -> int -> int

val ntru_s1 : int -> int -> int -> int -> int -> int

val ntru_s2 : int -> int -> int -> int -> int

val ntru_norm_sq : int -> int -> int

val dg_log_w : int -> int -> int

val dg_log_w2 : int -> int -> int -> int -> int
