let () =
  let s6 = sigma_sum 6 and s28 = sigma_sum 28 and s496 = sigma_sum 496 and s17 = sigma_sum 17 in
  Printf.printf "Card #56 sigma(6)=%d sigma(28)=%d sigma(496)=%d sigma(17)=%d\n" s6 s28 s496 s17;
  _assert "6, 28, 496 perfect" (s6 = 12 && s28 = 56 && s496 = 992 && s17 = 18);
  _assert "perfect ratio polyhedron" (_poly_ok (perfect_ratio_polyhedron 56.0 28.0) [56.0; 28.0]);
  Printf.printf "PASS: Euclid perfect numbers & prime non-perfectness verified.\n"
