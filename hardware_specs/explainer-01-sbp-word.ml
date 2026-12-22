let () =
  let w8_1 = W.one 3 5 and w16_1 = W.one 5 11 and w32_1 = W.one 9 23 in
  Printf.printf "E01 SBP Word 1.0 anchors: 8b=0x%X 16b=0x%X 32b=0x%X\n" w8_1 w16_1 w32_1;
  _assert "8-bit 1.0 = 0xC0" (w8_1 = 0xC0);
  _assert "16-bit 1.0 = 0xC000" (w16_1 = 0xC000);
  _assert "32-bit 1.0 = 0xC0000000" (4 * w32_1 = 3 * W.full 9 23);
  let a = W.word 5 6 7 and b = W.word 5 5 12 in
  let va = W.coq_val 3 5 a and vb = W.coq_val 3 5 b and vab = W.coq_val 3 5 (a + b - w8_1) in
  Printf.printf "val(a)=%.6f val(b)=%.6f val(a+b-one)=%.6f rel_err=%.2e\n" va vb vab (Float.abs (vab -. va *. vb) /. vab);
  _assert "W.val_mul exact" (_close ~tol:1e-12 vab (va *. vb));
  let step0 = (W.coq_val 3 5 (W.msb 3 5 + 1) -. W.coq_val 3 5 (W.msb 3 5)) /. W.coq_val 3 5 (W.msb 3 5) in
  let step1 = (W.coq_val 3 5 (w8_1 + 1) -. W.coq_val 3 5 w8_1) /. W.coq_val 3 5 w8_1 in
  Printf.printf "Uniform relative step: at msb=%.6f at 1.0=%.6f\n" step0 step1;
  _assert "No subnormal cliff" (_close ~tol:1e-12 step0 step1);
  let g1 = geo 32.0 1.0 3.0 and g2 = geo 32.0 1.0 5.0 and g12 = geo 32.0 1.0 8.0 in
  let o1 = off 32.0 1.0 3.0 and o2 = off 32.0 1.0 5.0 and o12 = off 32.0 1.0 8.0 in
  _assert "Two readings exact" (_close g12 (g1 *. g2) && _close o12 (o1 +. o2));
  Printf.printf "PASS: E01 SBP word mirrors, val_mul, no-subnormal step, and two readings verified.\n"
