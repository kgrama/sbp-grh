let () =
  let a i j = float_of_int (i * 3 + j + 1) in
  let b i j = float_of_int ((i + 1) * (j + 2) - 1) in
  for i = 0 to 2 do
    for j = 0 to 2 do
      let ref_v = mat_mul 3 a b i j in
      let lad_v = bilinear_eval 3 23 laderman_alg a b i j in
      _assert "Laderman 3x3 exact" (_close ref_v lad_v)
    done
  done;
  Printf.printf "Card #66 Laderman 23-product 3x3 verified on all 9 output entries: C[2][2]=%.1f\nPASS\n"
    (bilinear_eval 3 23 laderman_alg a b 2 2)
