(* Driver invoking the Coq-extracted Verilog lowering emitter. *)

let char_list_to_string (cs : char list) : string =
  let buf = Buffer.create (List.length cs) in
  List.iter (Buffer.add_char buf) cs;
  Buffer.contents buf

let rec int_to_nat (n : int) : Sbp_verilog_gen.nat =
  if n <= 0 then Sbp_verilog_gen.O else Sbp_verilog_gen.S (int_to_nat (n - 1))

let write_file path content =
  let oc = open_out path in
  output_string oc content;
  close_out oc

let () =
  let w = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 32 in
  let out_dir = if Array.length Sys.argv > 2 then Sys.argv.(2) else "../sbp_rtl" in
  let wn = int_to_nat w in
  let m1 = char_list_to_string (Sbp_verilog_gen.gen_mirror_adder_v wn) in
  let m2 = char_list_to_string (Sbp_verilog_gen.gen_rebasing_mirror_adder_v wn) in
  let m3 = char_list_to_string (Sbp_verilog_gen.gen_alu_decoder_v) in
  write_file (out_dir ^ "/sbp_mirror_adder_lowered.v") m1;
  write_file (out_dir ^ "/sbp_rebasing_mirror_adder_lowered.v") m2;
  write_file (out_dir ^ "/sbp_alu_decoder_lowered.v") m3;
  Printf.printf "Lowered Verilog (W=%d) to %s/\n" w out_dir
