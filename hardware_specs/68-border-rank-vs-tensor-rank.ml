let () =
  let eps = 1e-6 in
  let a0 = 2.0 and a1 = 3.0 and b0 = 5.0 and b1 = 7.0 in
  let border_2 = [
    { t2_u0 = 1.0; t2_u1 = eps; t2_v0 = 1.0; t2_v1 = eps; t2_w0 = 0.0; t2_w1 = 1.0 /. eps };
    { t2_u0 = 1.0; t2_u1 = 0.0; t2_v0 = 1.0; t2_v1 = 0.0; t2_w0 = 1.0; t2_w1 = ~-. (1.0 /. eps) }
  ] in
  let exact_v = toeplitz2_eval a0 a1 b0 b1 in
  let approx_v = sum_t2_terms border_2 a0 a1 b0 b1 in
  Printf.printf "Card #68 Toeplitz2 exact=(%.4f,%.4f) vs border-rank-2 (eps=1e-6)=(%.4f,%.6f)\n"
    (fst exact_v) (snd exact_v) (fst approx_v) (snd approx_v);
  _assert "Border rank 2 converges within O(eps)" (_close ~tol:1e-4 (fst exact_v) (fst approx_v) && _close ~tol:1e-4 (snd exact_v) (snd approx_v));
  Printf.printf "PASS: Toeplitz2 border rank 2 vs exact rank 3 verified.\n"
