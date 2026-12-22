let () =
  let wt = 4 in
  let p = (6, 11) in
  let w = pack_polar wt p in
  let p' = unpack_polar wt w in
  Printf.printf "E04 Polar pack/unpack: (6,11) -> %d -> (%d,%d)\n" w (fst p') (snd p');
  _assert "unpack (pack p) = p" (p = p');
  let c1 = Cyl_finite (0.4, 0.7) and c2 = Cyl_finite (-0.4, -0.7) in
  let prod = cyl_decode (cyl_mul c1 c2) in
  Printf.printf "cyl_decode(z * 1/z) = (%.6f, %.6f)\n" (fst prod) (snd prod);
  _assert "z * 1/z = 1" (_close (fst prod) 1.0 && _close (snd prod) 0.0);
  let bv = { bv_rho = 1.5; bv_theta = 0.9; bv_lnB = Float.log 2.0 } in
  let bv2 = bvcyl_rebase (Float.log 10.0) bv in
  let d1 = bvcyl_decode bv and d2 = bvcyl_decode bv2 in
  Printf.printf "Rebase log2 -> log10: decode1=(%.6f,%.6f) decode2=(%.6f,%.6f)\n" (fst d1) (snd d1) (fst d2) (snd d2);
  _assert "bvcyl_rebase preserves decode" (_close (fst d1) (fst d2) && _close (snd d1) (snd d2));
  Printf.printf "PASS: E04 polar packing, cylinder equivalence & rebase invariance verified.\n"
