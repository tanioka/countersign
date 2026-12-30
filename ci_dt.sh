#!/bin/bash
# 使い方: ci_dt.sh <試験の名前(cases41 など)> → dt.py の出力を tests/baseline の基準と比べる。違えば差を出して 1 で終わる。
# 走らせるのは写した作業場所(dt.py は今の場所に t.sn・t.s を書き、layer は今の場所の option.ms で決まるため)。
# 試験は続いた組に切り、組ごとに別の作業場所で、CPU の数だけ並べて走らせる(DT_JOBS で変えられる。1 なら 1 本ずつ)。出力は元の順に繋いで、切らない時と同じ物を基準と比べる。
# cases74 は layer で答えが変わる: L4(option.ms の無い場所)の strict と、L0(tests/L0/option.ms を置いた場所)の strict・既定を比べる。
# tests/baseline/<名前>.L1.strict.out がある試験は、L1(tests/L1/option.ms を置いた場所)でも strict・既定を比べる。
set -u
b=$1; here=$(cd "$(dirname "$0")" && pwd); rc=0
[ -s "$here/tests/$b.txt" ] || { echo "試験のファイルが無いか空です: tests/$b.txt"; exit 1; }          # 1 件も走らせずに ok にしない
jobs=${DT_JOBS:-$(nproc)}; case $jobs in ''|*[!0-9]*) jobs=1;; esac; jobs=$((10#$jobs)); [ "$jobs" -ge 1 ] || jobs=1          # 10#: 08 を 8 進と読まない
top=$(mktemp -d); trap 'rm -rf "$top"' EXIT
base=$top/base; mkdir "$base"; cp "$here"/*.py "$here"/std.sn "$base"/; cp -r "$here"/tests "$base"/; rm -rf "$base/tests/baseline"
(cd "$base" && python3 -m compileall -q . > /dev/null 2>&1)          # 組ごとに翻訳し直さない(写す時は cp -p で時刻を保つ)
n=$(grep -c '' "$here/tests/$b.txt"); size=$(( n / (jobs * 6) + 1 )); [ $size -lt 8 ] && size=8; [ "$jobs" = 1 ] && size=$((n + 1))
mkdir "$top/parts"; split -l $size -a 4 -d "$here/tests/$b.txt" "$top/parts/p" || exit 1
export top base
part() {       # part <組> <layer の option.ms か空> <strict|default>
  w=$top/w.$1; cp -rp "$base" "$w"; [ -n "$2" ] && cp "$2" "$w"/; cp "$top/parts/$1" "$w/part.txt"
  if [ "$3" = strict ]; then (cd "$w" && python3 dt.py part.txt strict) > "$top/out.$1" 2>&1
  else (cd "$w" && DT_CHECKINT=1 python3 dt.py part.txt default) > "$top/out.$1" 2>&1; fi
  rm -rf "$w"
}
export -f part
one() {        # one <layer: "" か L0 か L1> <strict|default> <基準のファイル>
  rm -f "$top"/out.*; opt=""; [ -n "$1" ] && opt=$here/tests/$1/option.ms
  ls "$top/parts" | xargs -P "$jobs" -I{} bash -c 'part "$1" "$2" "$3"' _ {} "$opt" "$2"
  for p in "$top"/parts/*; do cat "$top/out.$(basename "$p")"; done > "$top/all"
  if diff <(sed 's/ *$//' "$top/all") <(sed 's/ *$//' "$here/tests/baseline/$3") > "$top/diff"; then echo "ok: $b $1 $2"
  else echo "基準と違う: $b $1 $2(< 今 / > 基準)"; cat "$top/diff"; rc=1; fi
}
if [ "$b" = cases74 ]; then
  one "" strict cases74.L4.strict.out; one L0 strict cases74.L0.strict.out; one L0 default cases74.L0.default.ci.out
else
  one "" strict "$b.strict.out"; one "" default "$b.default.ci.out"
  if [ -f "$here/tests/baseline/$b.L1.strict.out" ]; then one L1 strict "$b.L1.strict.out"; one L1 default "$b.L1.default.ci.out"; fi
fi
exit $rc
