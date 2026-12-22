let () =
  let s_list = [S3_e; S3_12] and t_list = [S3_e; S3_13] and u_list = [S3_e; S3_23] in
  let inv (x : s3Elem) : s3Elem = Obj.magic s3_group.g_inv (Obj.magic x)
  and mul (x : s3Elem) (y : s3Elem) : s3Elem = Obj.magic s3_group.g_mul (Obj.magic x) (Obj.magic y)
  and eqb (x : s3Elem) (y : s3Elem) : bool = s3_group.g_eqb (Obj.magic x) (Obj.magic y) in
  let matA i j = match i, j with S3_e, S3_e -> 2.0 | S3_e, S3_13 -> 3.0 | S3_12, S3_e -> 5.0 | S3_12, S3_13 -> 7.0 | _ -> 0.0 in
  let matB j k = match j, k with S3_e, S3_e -> 1.0 | S3_e, S3_23 -> 4.0 | S3_13, S3_e -> 6.0 | S3_13, S3_23 -> 8.0 | _ -> 0.0 in
  let a_G g = List.fold_left (fun acc s -> acc +. List.fold_left (fun a2 t -> if eqb (mul s (inv t)) g then a2 +. matA s t else a2) 0.0 t_list) 0.0 s_list in
  let b_G g = List.fold_left (fun acc t -> acc +. List.fold_left (fun a2 u -> if eqb (mul t (inv u)) g then a2 +. matB t u else a2) 0.0 u_list) 0.0 t_list in
  List.iter (fun s -> List.iter (fun u ->
    let got = group_alg_mul s3_group (Obj.magic a_G) (Obj.magic b_G) (Obj.magic (mul s (inv u))) in
    let exp_v = List.fold_left (fun acc t -> acc +. matA s t *. matB t u) 0.0 t_list in
    _assert "S_3 TPP embeds 2x2 MM" (_close got exp_v)
  ) u_list) s_list;
  Printf.printf "Card #69 Cohn-Umans S_3 TPP (order 6) embedded 2x2 MM verified exact.\nPASS\n"
