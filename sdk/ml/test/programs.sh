#!/bin/sh
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
# sbp_quant and sbp_infer from a small model's folder to its output.
#   test/programs.sh QUANT INFER FOLDER
quant=$1 infer=$2 dir=$3
bad=0 n=0
# yes TEXT CMD..: the command must succeed and print TEXT. no CMD..: it must
# fail with an exit code of its own, 1 or 2, and not by a signal or a checker.
yes() {
    want=$1; shift; n=$((n + 1))
    "$@" > "$dir/out.txt" 2>&1; code=$?
    case "$(cat "$dir/out.txt")" in *"$want"*) ;; *) code=99 ;; esac
    [ $code = 0 ] || { bad=$((bad + 1)); echo "failed ($code): $*"; cat "$dir/out.txt"; }
}
no() {
    n=$((n + 1))
    "$@" > "$dir/out.txt" 2>&1; code=$?
    case "$(cat "$dir/out.txt")" in *Sanitizer*|*"runtime error"*) code=99 ;; esac
    [ $code = 1 ] || [ $code = 2 ] || { bad=$((bad + 1)); echo "not refused ($code): $*"; cat "$dir/out.txt"; }
}

python3 -I "$(dirname "$0")/small_models.py" "$dir" || exit 2
yes "weights" "$quant" "$dir/lm.top" "$dir/lm" "$dir/lm.sbp"
yes "SBP4 oracle rms" "$quant" "$dir/lm.top" "$dir/lm" "$dir/lm.sbp"
yes "0 1 2" "$infer" tokens "$dir/lm.sbp" "abc"
yes "mean loss" "$infer" score "$dir/lm.sbp" "abcabc"
yes "mean loss" "$infer" score "$dir/lm.sbp" "abcabc" --mirror
yes "3 new tokens" "$infer" run "$dir/lm.sbp" "abc" -n 3
for m in lm moe mixed; do
    [ $m = lm ] || "$quant" "$dir/$m.top" "$dir/$m" "$dir/$m.sbp" > /dev/null 2>&1
    "$infer" run "$dir/$m.sbp" "abcabcabcabc" -n 5 --batch 1 > "$dir/one.txt" 2> /dev/null
    "$infer" run "$dir/$m.sbp" "abcabcabcabc" -n 5 > "$dir/many.txt" 2> /dev/null
    yes "" cmp "$dir/one.txt" "$dir/many.txt"
done
for m in lm moe mixed; do
    "$infer" run "$dir/$m.sbp" "abcabcabcabc" "abcabc" "abcabcabcabc" -n 5 --batch 1 > "$dir/one.txt" 2> /dev/null
    "$infer" run "$dir/$m.sbp" "abcabcabcabc" -n 5 --batch 1 > "$dir/many.txt" 2> /dev/null
    "$infer" run "$dir/$m.sbp" "abcabc" -n 5 --batch 1 >> "$dir/many.txt" 2> /dev/null
    "$infer" run "$dir/$m.sbp" "abcabcabcabc" -n 5 --batch 1 >> "$dir/many.txt" 2> /dev/null
    yes "" cmp "$dir/one.txt" "$dir/many.txt"
done
yes "had run before" "$infer" run "$dir/lm.sbp" "abcabc" "abca" -n 3
no "$infer" score "$dir/lm.sbp" "abcabc" "abc"
yes "components" "$infer" show "$dir/lm.sbp"
yes "weights" "$quant" "$dir/lm.top" "$dir/lm" "$dir/lm8.sbp" --sbp8
yes "mean loss" "$infer" score "$dir/lm8.sbp" "abcabc"
yes "weights" "$quant" "$dir/moe.top" "$dir/moe" "$dir/moe.sbp"
yes "mean loss" "$infer" score "$dir/moe.sbp" "abcabc"
yes "3 new tokens" "$infer" run "$dir/moe.sbp" "abc" -n 3
yes "weights" "$quant" "$dir/mixed.top" "$dir/mixed" "$dir/mixed.sbp"
yes "= experts" "$infer" show "$dir/mixed.sbp"
yes "= linear y 0.mix" "$infer" show "$dir/mixed.sbp"
yes "mean loss" "$infer" score "$dir/mixed.sbp" "abcabc"
no "$quant" "$dir/moe.top" "$dir/moe4" "$dir/x.sbp"
yes "weights" "$quant" "$dir/im.top" "$dir/im" "$dir/im.sbp"
yes "2 steps" "$infer" draw "$dir/im.sbp" "$dir/o.ppm" -n 2 --seed 5
yes "" "$infer" once "$dir/im.sbp" "$dir/o.f32" -n 3
yes "weights" "$quant" "$dir/shrink.top" "$dir/im" "$dir/shrink.sbp"
yes "" "$infer" once "$dir/shrink.sbp" "$dir/small.f32" --noise "$dir/o.f32"
no "$infer" score "$dir/lm.sbp" "a"
no "$infer" score "$dir/lm.sbp" "ad"
no "$infer" run "$dir/lm.sbp" ""
no "$infer" run "$dir/lm.sbp" "abc" -n 99999999999
no "$infer" draw "$dir/lm.sbp" "$dir/o.ppm"
no "$infer" draw "$dir/shrink.sbp" "$dir/o.ppm" -n 2
no "$infer" once "$dir/im.sbp" "$dir/o.f32" --noise "$dir/lm.top"
no "$infer" once "$dir/im.sbp" "$dir/none/o.f32"
no "$infer" run "$dir/none.sbp" "a"
no "$quant" "$dir/im.top" "$dir/lm" "$dir/x.sbp"
no "$quant" "$dir/lm.top" "$dir/nan" "$dir/x.sbp"
no "$quant" "$dir/lm.top" "$dir/none" "$dir/x.sbp"
echo "programs: $n checks, $bad failed"
[ $bad = 0 ]
