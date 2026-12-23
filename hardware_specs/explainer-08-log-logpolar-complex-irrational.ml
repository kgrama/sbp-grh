let () =
  let ln2 = Float.log 2.0 in
  (* 1. Log & Rebase number lines *)
  let m1 = cyl_mag 16.0 ln2 5 21 and m1_inv = cyl_mag 16.0 ln2 5 (not_sign 5 21) in
  let a1 = rebase_alpha 8.0 ln2 4 11 and a1_inv = rebase_alpha 8.0 ln2 4 (not_rebase 4 11) in
  Printf.printf "E08 Log line: |z(21)|=%.6f |z(~21)|=%.6f prod=%.12f; rebase prod=%.12f\n"
    m1 m1_inv (m1 *. m1_inv) (a1 *. a1_inv);
  _assert "Log line NOT reciprocal" (_close (m1 *. m1_inv) 1.0);
  _assert "Rebase line NOT inverse" (_close (a1 *. a1_inv) 1.0);
  (* 2. Log-Polar number line & cylinder *)
  let th = cyl_ang 4 5 and th_c = cyl_ang 4 (not_sign 4 5) in
  _assert "Phase circle NOT conjugation" (_close (Float.cos th_c) (Float.cos th) && _close (Float.sin th_c) (~-. (Float.sin th)));
  let packed_not = unpack_polar 4 (not_sign 8 (pack_polar 4 (10, 5))) in
  _assert "Packed log-polar NOT = cyl_not_recip" (packed_not = cyl_not_recip 4 4 (10, 5));
  (* 3. 1D Complex number line L_C *)
  let w = cx_word 4 10 5 in
  _assert "Complex line rad(conj(w)) = recip(w)" (cx_rad 4 4 (cx_conj 4 w) = cx_recip 4 4 w);
  _assert "Complex line recip involutive" (cx_recip 4 4 (cx_recip 4 4 w) = w);
  (* 4. Irrational number lines: Liouville sqrt(2) + Kuttaka + Padovan plastic *)
  _assert "kuttaka_mat det = -1" (mat2_det (kuttaka_mat 2) = -1);
  _assert "plastic_mat det = 1" (mat3_det plastic_mat = 1);
  for k = 0 to 15 do
    _assert "Padovan recurrence" (padovan (k + 3) = padovan (k + 1) + padovan k)
  done;
  let rho = float_of_int (padovan 35) /. float_of_int (padovan 34) in
  let plastic_res = Float.abs (rho *. rho *. rho -. rho -. 1.0) in
  let c_liou = 1.0 /. (2.0 *. Float.sqrt 2.0 +. 2.0) in
  List.iter (fun (p, q) ->
    let diff = Float.abs (Float.sqrt 2.0 -. float_of_int p /. float_of_int q) in
    _assert "Liouville sqrt(2) bound" (diff >= c_liou /. float_of_int (q * q))
  ) [(1,1); (3,2); (7,5); (17,12); (41,29)];
  Printf.printf "E08 Irrational lines: plastic rho=%.6f (|rho^3-rho-1|=%.2e), sqrt(2) Liouville C=%.4f verified\n"
    rho plastic_res c_liou;
  _assert "Plastic ratio residual < 1e-4" (plastic_res < 1e-4);
  Printf.printf "PASS: E08 Log, Log-Polar, Complex, and Irrational number lines verified on hardware.\n"
