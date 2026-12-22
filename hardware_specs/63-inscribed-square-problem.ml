let () =
  let a = 3.0 and b = 2.0 in
  let x0 = a *. b /. Float.sqrt (a *. a +. b *. b) in
  let p1 = (x0, x0) and p2 = (~-. x0, x0) and p3 = (~-. x0, ~-. x0) and p4 = (x0, ~-. x0) in
  let s2 = dist2_R2 p1 p2 and d2_val = dist2_R2 p1 p3 in
  Printf.printf "Card #63 Ellipse (a=3,b=2) square at +-%.4f: side^2=%.4f diag^2=%.4f\n" x0 s2 d2_val;
  _assert "Ellipse equation holds" (_close ((x0/.a)**2.0 +. (x0/.b)**2.0) 1.0);
  _assert "Equal sides & diag^2 = 2*side^2" (_close s2 (dist2_R2 p2 p3) && _close d2_val (2.0 *. s2));
  Printf.printf "PASS: Inscribed square on ellipse via Coq dist2_R2 verified.\n"
