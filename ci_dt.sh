#!/bin/bash
# 使い方: ci_dt.sh <試験の名前(cases41 など)> → dt.py の出力を tests/baseline の基準と比べる。違えば差を出して 1 で終わる。
# 走らせるのは写した作業場所(dt.py は今の場所に t.sn・t.s を書き、layer は今の場所の option.ms で決まるため)。
# cases74 は layer で答えが変わる: L4(option.ms の無い場所)の strict と、L0(tests/L0/option.ms を置いた場所)の strict・既定を比べる。
# tests/baseline/<名前>.L1.strict.out がある試験は、L1(tests/L1/option.ms を置いた場所)でも strict・既定を比べる。
set -u
b=$1; here=$(cd "$(dirname "$0")" && pwd); rc=0
one() {        # one <layer: "" か L0 か L1> <strict|default> <基準のファイル>
  w=$(mktemp -d); cp "$here"/*.py "$here"/std.sn "$w"/; cp -r "$here"/tests "$w"/
  [ -n "$1" ] && cp "$here"/tests/$1/option.ms "$w"/
  if [ "$2" = strict ]; then (cd "$w" && python3 dt.py "tests/$b.txt" strict) > "$w/out" 2>&1
  else (cd "$w" && DT_CHECKINT=1 python3 dt.py "tests/$b.txt" default) > "$w/out" 2>&1; fi
  if diff <(sed 's/ *$//' "$w/out") <(sed 's/ *$//' "$here/tests/baseline/$3") > "$w/diff"; then echo "ok: $b $1 $2"
  else echo "基準と違う: $b $1 $2(< 今 / > 基準)"; cat "$w/diff"; rc=1; fi
  rm -rf "$w"
}
if [ "$b" = cases74 ]; then
  one "" strict cases74.L4.strict.out; one L0 strict cases74.L0.strict.out; one L0 default cases74.L0.default.ci.out
else
  one "" strict "$b.strict.out"; one "" default "$b.default.ci.out"
  if [ -f "$here/tests/baseline/$b.L1.strict.out" ]; then one L1 strict "$b.L1.strict.out"; one L1 default "$b.L1.default.ci.out"; fi
fi
exit $rc
