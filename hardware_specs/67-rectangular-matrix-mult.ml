let () =
  let n = 2 and m = 3 and p = 2 in
  let a i j = float_of_int (i * 3 + j + 1) and b i j = float_of_int (i + 2 * j + 1) in
  let alg = rect_naive_alg m p in
  for i = 0 to n - 1 do
    for j = 0 to p - 1 do
      let r1 = rect_mat_mul n m p a b i j in
      let r2 = rect_bilinear_eval n m p (n * m * p) alg a b i j in
      _assert "rect_naive_alg exact" (_close r1 r2)
    done
  done;
  Printf.printf "Card #67 Rectangular MM <2,3,2> (rank=%d) verified exact against rect_mat_mul.\nPASS\n" (n*m*p)
