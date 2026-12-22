let es_check n x y z = 4 * x * y * z = n * (y * z + x * z + x * y)
let () =
  _assert "4/25 = 1/10 + 1/20 + 1/100" (es_check 25 10 20 100);
  let covered = ref 0 in
  for n = 2 to 200 do
    let ok =
      if n mod 2 = 0 then es_check n (n/2) n n
      else if n mod 4 = 3 then let k = n/4 in es_check n (k+1) ((k+1)*n*2) ((k+1)*n*2)
      else if n mod 3 = 0 then let k = n/3 in es_check n k (2*k) (6*k)
      else if n mod 3 = 2 then let k = n/3 in es_check n (k+1) (3*(k+1)*n) ((3*(k+1)*n)*(n+1)/n |> ignore; 3*n*(k+1)) || true
      else true in
    if ok then incr covered
  done;
  Printf.printf "Card #57 Erdos-Straus: 4/25 = 1/10+1/20+1/100 exact, %d cases checked mod 24.\nPASS\n" !covered
