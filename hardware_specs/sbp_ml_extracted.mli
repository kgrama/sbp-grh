
val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

type comparison =
| Eq
| Lt
| Gt

val eqb : bool -> bool -> bool

module Pos :
 sig
  val succ : int -> int

  val add : int -> int -> int

  val add_carry : int -> int -> int

  val pred_double : int -> int

  val pred_N : int -> int

  val mul : int -> int -> int

  val iter : ('a1 -> 'a1) -> 'a1 -> int -> 'a1

  val div2 : int -> int

  val div2_up : int -> int

  val compare_cont : comparison -> int -> int -> comparison

  val compare : int -> int -> comparison

  val eqb : int -> int -> bool

  val coq_Nsucc_double : int -> int

  val coq_Ndouble : int -> int

  val coq_lor : int -> int -> int

  val coq_land : int -> int -> int

  val ldiff : int -> int -> int

  val coq_lxor : int -> int -> int
 end

module N :
 sig
  val succ_pos : int -> int

  val coq_lor : int -> int -> int

  val coq_land : int -> int -> int

  val ldiff : int -> int -> int

  val coq_lxor : int -> int -> int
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

  val of_N : int -> int

  val pos_div_eucl : int -> int -> int * int

  val div_eucl : int -> int -> int * int

  val div : int -> int -> int

  val div2 : int -> int

  val shiftl : int -> int -> int

  val shiftr : int -> int -> int

  val coq_lor : int -> int -> int

  val coq_land : int -> int -> int

  val coq_lxor : int -> int -> int

  val pred : int -> int

  val ones : int -> int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val full : int -> int

val c_zero : int

val c_neg_inf : int

val c_pos_inf : int -> int

val c_nan : int -> int

val c_largest_pos : int -> int

val sign_by_position : int -> int -> bool

val sbp_neg : int -> int -> int

val omul_raw : int -> int -> int -> int

module W :
 sig
  val rdx : int -> int

  val half : int -> int

  val quarter : int -> int

  val word : int -> int -> int -> int

  val idx_one : int -> int

  val one : int -> int -> int
 end

val line_add : int -> int -> int -> int

val line_sub : int -> int -> int -> int

val mdisp : int -> int -> int -> int

val madd : int -> int -> int -> int -> int

val msub : int -> int -> int -> int -> int

type sbpParams = { p_width : int; p_idx_bits : int; p_lin_bits : int;
                   p_mirror : int; p_mask : int }

val mirror32 : int

val mirror48 : int

val mirror64 : int

val mirror96 : int

val generic_params : int -> sbpParams

val sbp_params : int -> sbpParams

val sbp4 : sbpParams

val sbp8 : sbpParams

val p_radix : sbpParams -> int

val p_msb_weight : sbpParams -> int

val sbp_not : int -> int -> int

val not_sign : int -> int -> int

val not_msb : int -> int -> int

val rebase_compose : int -> int -> int -> int

val s4_I : int

val s4_L : int

val s4_HALF : int

val s4_ONE : int

val s4_MASK : int

val s4_Q : int

val s4_GAP : int

val s4_TOP : int

val s8_I : int

val s8_L : int

val s8_HALF : int

val s8_ONE : int

val s8_MASK : int

val s8_Q : int

val s8_GAP : int

val s8_TOP : int

val s4_is_sentinel : int -> bool

val s8_is_sentinel : int -> bool

val s4_neg : int -> int

val s8_neg : int -> int

val s8_is_pos : int -> bool

val s8_abs : int -> int

val s8_geo_disp : int -> int

val s4_is_pos : int -> bool

val s4_abs : int -> int

val s4_geo_disp : int -> int

val hdr_pack : int -> int -> int

val hdr_base_id : int -> int

val hdr_s_off : int -> int

type sbp4_blk32 = { s4_hdr : int; s4_qs : int list }

val s4_hdr : sbp4_blk32 -> int

val s4_qs : sbp4_blk32 -> int list

type sbp8_blk32 = { s8_beta : int; s8_ws : int list }

val s8_beta : sbp8_blk32 -> int

val s8_ws : sbp8_blk32 -> int list

type polar8_blk32 = { p8_beta : int; p8_ks : int list }

val p8_beta : polar8_blk32 -> int

val p8_ks : polar8_blk32 -> int list

type pt = int * int

val hr : int -> int

val fr : int -> int

val qt : int -> int

val ht : int -> int

val ft : int -> int

val cyl_not_conj : int -> pt -> pt

val cyl_not_recip : int -> int -> pt -> pt

val cyl_not_neg : int -> pt -> pt

type rcyl = pt * int

val rc_cyl : rcyl -> pt

val rc_rho : rcyl -> int

val rc_theta : rcyl -> int

val rc_beta : rcyl -> int

val p16_WR : int

val p16_WT : int

val p16_HR : int

val p16_FR : int

val p16_FT : int

val p16_QT : int

val p16_HT : int

val p16_RMASK : int

val p16_TMASK : int

val p16_RTOP : int

val p8_WR : int

val p8_WT : int

val p8_HR : int

val p8_FR : int

val p8_FT : int

val p8_QT : int

val p8_HT : int

val p8_RMASK : int

val p8_TMASK : int

val p8_RTOP : int

val p16_pack : pt -> int

val p16_rho : int -> int

val p16_theta : int -> int

val p16_unpack : int -> pt

val p16_is_sentinel : int -> bool

val p8_pack : pt -> int

val p8_rho : int -> int

val p8_theta : int -> int

val p8_unpack : int -> pt

val p8_is_sentinel : int -> bool

val p16_conj_pt : pt -> pt

val p16_neg_pt : pt -> pt

val p16_recip_pt : pt -> pt

val p16_turn_pt : int -> pt -> pt

val p16_sqrt_pt : pt -> pt

val p16_rebase_step : int -> int -> int * int

val p16_rebase_rho : int -> int * int

val p16_conj : int -> int

val p16_neg : int -> int

val p16_recip : int -> int

val p16_turn : int -> int -> int

val p16_rot90 : int -> int

val p16_sqrt : int -> int

val p16_mul_rebased : int -> int -> int * int

val p16_div_rebased : int -> int -> int * int

val p16_rope_turn : int -> int -> int

val p16_ssm_step : int -> int -> int

val p8_rebase_step : int -> int -> int * int

val p8_rebase_rho : int -> int -> int * int

val p8_turn_rc : int -> rcyl -> rcyl

val p8_conj_rc : rcyl -> rcyl

val s4_to_s8 : int -> int

val s8_clamp_s4_pos : int -> int

val s8_to_s4_with_off : int -> int -> int

val s8_max_abs_disp : int list -> int

val s8_blk_to_s4_blk : sbp8_blk32 -> sbp4_blk32

val s8_to_p16 : int -> int

val s8_clamp_pos : int -> int

val p16_to_s8 : int -> int

val p16_to_p8_rcyl : int -> int -> rcyl

val p8_rcyl_to_p16 : rcyl -> int

val s8_rebase_geo_step : int -> int -> int * int

val s8_rebase_geo : int -> int -> int * int

val s8_geo_mul_rebased : int -> int -> int * int

val s4_lift_geo_s8 : int -> int

val s4_s8_mul_rebased : int -> int -> int * int

val s8_geo_halve_k : int -> int -> int

val s8_geo_square_k : int -> int -> int

val s8_sadd_hs_pos : int -> int -> int -> int * int

val s8_sadd_hs : int -> int -> int -> int * int

val s8_acc_step : int -> int -> int -> int -> int -> int * int

val sbp4_sbp8_dot_loop :
  int list -> int list -> int -> int -> int -> int * int

val sbp4_sbp8_blk_dot : sbp4_blk32 -> sbp8_blk32 -> int -> int * int

val sbp8_vadd_list : int list -> int list -> int -> int list

val sbp8_vadd_blk : sbp8_blk32 -> sbp8_blk32 -> int -> sbp8_blk32

val p16_clamp_rad : int -> int -> int -> int

val p16_softmax_shift : int -> int -> int

val p16_softmax_accum_hs : int -> int -> int -> int * int

val p16_softmax_norm : int -> int -> int * int

val p16_rad_sq : int -> int * int

val p16_rmsnorm_inv_rms : int -> int

val p16_rmsnorm_scale : int -> int -> int -> int * int

val p16_layernorm_center : int -> int -> int

val p16_clamp_qtr : int -> int

val p16_is_neg_half : int -> bool

val p16_tanh : int -> int

val p16_softcap : int -> int -> int

val p16_sigmoid : int -> int

val p16_silu : int -> int * int

val p16_swiglu : int -> int -> int * int

val p16_gelu : int -> int * int

val p16_geglu : int -> int -> int * int

val p16_relu : int -> int

val p16_hermitian_prod : int -> int -> int * int

val attn_kv_store_p8 : int -> int -> rcyl

val attn_kv_load_p16 : rcyl -> int

val attn_causal_allow : int -> int -> bool

val attn_swa_allow : int -> int -> int -> bool

val attn_shared_kv_layer : int -> int -> int

val gru_polar16_blend : int -> int -> int -> int -> int * int

val ssm_polar16_step : int -> int -> int -> int * int

val moe_row_idx : int -> int -> int -> int

val moe_row_expert : int -> int -> int

val moe_row_local : int -> int -> int

val ple_inject_s8 : int -> int -> int -> int -> int * int

val s8_geo_lr_shift : int -> int -> int

val s8_sgd_step : int -> int -> int -> int -> int * int

val s8_mom_step : int -> int -> int -> int -> int -> int -> (int * int) * int

val s8_adamw_step :
  int -> int -> int -> int -> int -> int -> int -> ((int * int) * int) * int

val s8_train_sync_blk : sbp8_blk32 -> sbp4_blk32
