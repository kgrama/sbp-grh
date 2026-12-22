let () =
  let a i j = float_of_int ((i * 2 + j + 1) * 3 - 2) in
  let b i j = float_of_int ((i + 1) * (j + 2) + i) in
  for i = 0 to 1 do
    for j = 0 to 1 do
      let ref_v = mat_mul 2 a b i j in
      let str_v = bilinear_eval 2 7 strassen_alg a b i j in
      Printf.printf "  C[%d][%d] mat_mul=%.1f strassen_7=%.1f\n" i j ref_v str_v;
      _assert "Strassen 2x2 matches mat_mul" (_close ref_v str_v)
    done
  done;
  Printf.printf "PASS: Coq-extracted Strassen 2x2 (7-product) verified against schoolbook mat_mul.\n"
