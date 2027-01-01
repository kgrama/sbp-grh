
val negb : bool -> bool

type nat =
| O
| S of nat

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> nat

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val add : nat -> nat -> nat

val mul : nat -> nat -> nat

val sub : nat -> nat -> nat

val eqb : bool -> bool -> bool

module Nat :
 sig
  val leb : nat -> nat -> bool

  val ltb : nat -> nat -> bool
 end

module Pos :
 sig
  val succ : int -> int

  val add : int -> int -> int

  val add_carry : int -> int -> int

  val pred_double : int -> int

  val mul : int -> int -> int

  val iter : ('a1 -> 'a1) -> 'a1 -> int -> 'a1

  val div2 : int -> int

  val div2_up : int -> int

  val compare_cont : comparison -> int -> int -> comparison

  val compare : int -> int -> comparison

  val eqb : int -> int -> bool

  val iter_op : ('a1 -> 'a1 -> 'a1) -> int -> 'a1 -> 'a1

  val to_nat : int -> nat

  val of_succ_nat : nat -> int
 end

module Coq_Pos :
 sig
  val succ : int -> int

  val size : int -> int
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

  val eqb : int -> int -> bool

  val max : int -> int -> int

  val min : int -> int -> int

  val to_nat : int -> nat

  val of_nat : nat -> int

  val pos_div_eucl : int -> int -> int * int

  val div_eucl : int -> int -> int * int

  val div : int -> int -> int

  val modulo : int -> int -> int

  val div2 : int -> int

  val shiftl : int -> int -> int

  val shiftr : int -> int -> int

  val succ : int -> int

  val pred : int -> int

  val sgn : int -> int

  val abs : int -> int

  val log2 : int -> int

  val log2_up : int -> int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : nat -> nat -> nat list

val repeat : 'a1 -> nat -> 'a1 list

val nth : nat -> 'a1 list -> 'a1 -> 'a1

val firstn : nat -> 'a1 list -> 'a1 list

val skipn : nat -> 'a1 list -> 'a1 list

val hd : 'a1 -> 'a1 list -> 'a1

val concat : 'a1 list list -> 'a1 list

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val omul_raw : int -> int -> int -> int

module W :
 sig
  val rdx : int -> int

  val half : int -> int

  val quarter : int -> int

  val msb : int -> int -> int

  val word : int -> int -> int -> int

  val idx_one : int -> int

  val one : int -> int -> int
 end

val line_add : int -> int -> int -> int

type ('w, 'x, 'p, 'a) sline = { s_mul : ('w -> 'x -> 'p);
                                s_switch : ('p -> 'a);
                                s_add : ('a -> 'a -> 'a) }

val lstep : ('a1, 'a2, 'a3, 'a4) sline -> 'a4 -> ('a1 * 'a2) -> 'a4

val ldot : ('a1, 'a2, 'a3, 'a4) sline -> 'a4 -> 'a1 list -> 'a2 list -> 'a4

val lgemv :
  ('a1, 'a2, 'a3, 'a4) sline -> 'a1 list list -> 'a2 list -> 'a4 list -> 'a4
  list

val lgemm :
  ('a1, 'a2, 'a3, 'a4) sline -> 'a1 list list -> 'a2 list list -> 'a4 list
  list -> 'a4 list list

type fmt = { f_i : int; f_l : int }

val fmsb : fmt -> int

val fone : fmt -> int

val frdx : fmt -> int

val dmax : fmt -> int

type word0 =
| Sent of int
| On of int * int

type opnd = word0

type acc = word0

val zero : word0

val rdiv : int -> int -> int

val code_bad : fmt -> int -> bool

val bad : fmt -> word0 -> bool

val up : fmt -> int -> bool

val code_mag : fmt -> int -> int

val wplace : fmt -> fmt -> fmt -> int -> int -> int

val mdist : fmt -> int -> int

val c_bad : fmt -> int

val enc_d : fmt -> int -> int

val dist : fmt -> int -> int

val anum : fmt -> acc -> int

val cdiv : int -> int -> int

val store : fmt -> int -> int -> acc

val nan : fmt -> word0

val w_mul : fmt -> fmt -> fmt -> fmt -> opnd -> opnd -> acc

val widen : fmt -> fmt -> acc -> acc

val crossed : int -> int -> bool

val acc_add : fmt -> acc -> acc -> acc

val acc_rebase : fmt -> int -> acc -> acc

val add_wide : fmt -> fmt -> acc -> acc -> acc

val sbp_line : fmt -> fmt -> fmt -> fmt -> fmt -> (opnd, opnd, acc, acc) sline

val sbp_dot :
  fmt -> fmt -> fmt -> fmt -> fmt -> acc -> opnd list -> opnd list -> acc

val sbp_gemv :
  fmt -> fmt -> fmt -> fmt -> fmt -> opnd list list -> opnd list -> acc list
  -> acc list

val sbp_gemm :
  fmt -> fmt -> fmt -> fmt -> fmt -> opnd list list -> opnd list list -> acc
  list list -> acc list list

val sbp4 : fmt

val sbp8 : fmt

val sbp16 : fmt

val mul_4_8 : opnd -> opnd -> acc

val add_8_8 : acc -> acc -> acc

val dot_4_8 : acc -> opnd list -> opnd list -> acc

val gemv_4_8 : opnd list list -> opnd list -> acc list -> acc list

val gemm_4_8 :
  opnd list list -> opnd list list -> acc list list -> acc list list

val disp : fmt -> int -> int -> int

val k_lo : fmt -> int

val k_hi : fmt -> int

val k_of : fmt -> int -> int -> int

val outside : fmt -> int -> int -> bool

val count_out : fmt -> fmt -> int -> word0 list -> int

val pick_base : fmt -> fmt -> int -> word0 list -> int -> int list -> int

val enc_code : fmt -> int -> bool -> int -> int

val enc : fmt -> fmt -> int -> word0 -> word0

val enc_block :
  fmt -> fmt -> int -> int -> int list -> word0 list -> word0 list

val kdiv : int -> int -> int

val q11 : int

val q15 : int

val ln_u : int -> int

val den : int -> int

val exp_k : int list

val exp16 : int -> int

val ln16 : int -> int

val sum16 : int -> int

val dif16 : int -> int

val up16 : int -> bool

val flip : int -> int

val disp16 : int -> int -> int

val room : int

val wput : bool -> int -> word0

val wneg : word0 -> word0

val wmul : word0 -> word0 -> word0

val wadd : word0 -> word0 -> word0

val lsum : (int -> int) -> int -> int -> int

val pairs : (int -> int) -> int list -> int list

val tree : (int -> int) -> nat -> int list -> int list

val depth : int list -> nat

val total : (int -> int) -> int list -> int

val top : int list -> int

val poss : int -> int -> int list -> int list

val logp : (int -> int) -> int -> int -> int list -> int list

val softmax :
  (int -> int) -> fmt -> fmt -> int -> int -> int -> int -> int list -> acc
  list -> opnd list

val softmax_16 : int -> int -> int -> int -> int list -> acc list -> opnd list

val softmax_8 : int -> int -> int -> int -> int list -> acc list -> opnd list

val lnx : (int -> int) -> int -> int -> int

val lin : (int -> int) -> int -> int -> word0

val logsig : (int -> int) -> int -> int

val sigmoid : (int -> int) -> int -> int -> word0

val tanh_rel : (int -> int) -> (int -> int) -> (int -> int) -> int -> int

val stanh :
  (int -> int) -> (int -> int) -> (int -> int) -> int -> int -> word0

val relu : (int -> int) -> int -> int -> word0

val swish : (int -> int) -> (int -> int) -> int -> int -> int -> int -> word0

val silu : (int -> int) -> (int -> int) -> int -> int -> word0

val gelu : (int -> int) -> (int -> int) -> int -> int -> word0

val swiglu : (int -> int) -> (int -> int) -> int -> int -> int -> word0

val geglu : (int -> int) -> (int -> int) -> int -> int -> int -> word0

val squares : (int -> int) -> int list -> int list

val half_rms : (int -> int) -> (int -> int) -> int list -> int list -> int

val rmsnorm :
  (int -> int) -> (int -> int) -> int list -> int list -> word0 list

val zsum : int list -> int

val center : int list -> int list

val layernorm :
  (int -> int) -> (int -> int) -> int list -> int list -> word0 list

val num : fmt -> int -> acc -> int

val act :
  (int -> int -> word0) -> fmt -> fmt -> int -> int -> int -> int -> int list
  -> acc list -> opnd list

val norm :
  (int list -> word0 list) -> fmt -> fmt -> int -> int -> int list -> acc list
  -> opnd list

val lin16 : int -> int -> word0

val sigmoid16 : int -> int -> word0

val tanh16 : int -> int -> word0

val relu16 : int -> int -> word0

val silu16 : int -> int -> word0

val gelu16 : int -> int -> word0

val swiglu16 : int -> int -> int -> word0

val geglu16 : int -> int -> int -> word0

val rmsnorm16 : int list -> int list -> word0 list

val layernorm16 : int list -> int list -> word0 list

val act_8 :
  (int -> int -> word0) -> int -> int -> int -> int -> int list -> acc list ->
  opnd list

val norm_8 :
  (int list -> word0 list) -> int -> int -> int list -> acc list -> opnd list

val rot : (word0 * word0) -> word0 -> word0 -> word0 * word0

val rope16 : (word0 * word0) list -> word0 list -> word0 list

type cfg = { c_sn : int; c_sd : int; c_tn : int; c_td : int; c_budget : 
             int; c_base : int; c_cands : int list; c_eps : int list }

val dot_8_8 : acc -> opnd list -> opnd list -> acc

val enc8 : cfg -> word0 list -> opnd list

val op16 : opnd -> word0

val vin16 : cfg -> acc -> int

val requant : cfg -> acc list -> opnd list

val gain : word0 list -> word0 list -> word0 list

val norm8 : cfg -> word0 list -> acc list -> opnd list

val rope : cfg -> (word0 * word0) list -> opnd list -> opnd list

val gate : cfg -> acc list -> acc list -> opnd list

type entry = opnd list * opnd list

val attend : cfg -> opnd list -> entry list -> acc list

type mat = opnd list list

type head = { h_q : mat; h_k : mat; h_v : mat }

val proj : mat -> opnd list -> acc list

val head_step :
  cfg -> (word0 * word0) list -> head -> opnd list -> entry list -> acc
  list * entry list

type layer = { l_g1 : word0 list; l_heads : head list; l_wo : mat;
               l_g2 : word0 list; l_w1 : mat; l_w2 : mat; l_w3 : mat }

val ffn : cfg -> layer -> acc list -> acc list

val block :
  cfg -> (word0 * word0) list -> layer -> entry list list -> acc list -> acc
  list * entry list list

val layers :
  cfg -> (word0 * word0) list -> layer list -> entry list list list -> acc
  list -> acc list * entry list list list

type model = { m_emb : acc list list; m_layers : layer list; m_g : word0 list;
               m_out : mat }

val empty : model -> entry list list list

val step :
  cfg -> model -> (word0 * word0) list -> nat -> entry list list list -> acc
  list * entry list list list

val argmax : nat -> nat -> int -> acc list -> nat

val greedy : acc list -> nat

type 'a img = 'a list list list

val pix : nat -> nat -> opnd img -> nat -> nat -> opnd list

val patch : nat -> nat -> nat -> opnd img -> nat -> nat -> opnd list

val conv : mat -> nat -> nat -> nat -> nat -> opnd img -> acc img -> acc img

val up2 : 'a1 img -> 'a1 img

val cat : 'a1 img -> 'a1 img -> 'a1 img

val chunks : nat -> nat -> 'a1 list -> 'a1 list list

val split : nat -> 'a1 list -> 'a1 list list

val unlog : int -> int

val ln_silu : int list -> int list -> word0 list

val norm_silu : cfg -> acc list -> opnd list

val gn_silu : cfg -> nat -> nat -> acc img -> opnd img

type res = { r_g : nat; r_m : nat; r_w1 : mat; r_wt : mat; r_w2 : mat }

val resblock : cfg -> res -> opnd list -> acc img -> acc img

val ctx_entry : cfg -> head -> opnd list -> entry

val mha :
  cfg -> head list -> opnd list list -> opnd list list -> acc list list

val cross :
  cfg -> head list -> mat -> word0 list -> opnd list list -> acc list list ->
  acc list list

val one16 : word0

val mod_norm : cfg -> acc list -> acc list -> acc list -> opnd list

val gate_add : opnd list -> opnd list -> acc list -> acc list

type ditw = { d_dim : nat; d_mod : mat; d_heads : head list; d_wo : mat;
              d_w1 : mat; d_w2 : mat }

val dit : cfg -> ditw -> opnd list -> acc list list -> acc list list

val axpby : word0 -> word0 -> word0 -> word0 -> word0

val net_words : cfg -> acc list -> word0 list option

val guide : word0 -> word0 -> word0 list -> word0 list -> word0 list

val sample_step : word0 -> word0 -> word0 list -> word0 list -> word0 list

val sample :
  ('a1 -> opnd list -> acc list) -> cfg -> ('a1 * (word0 * word0)) list ->
  word0 list -> word0 list option
