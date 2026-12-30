#!/bin/bash
# 使い方: ci_dt.sh <試験の名前(cases41 など)> … → dt.py の出力を tests/baseline の基準と比べる。違えば差を出して 1 で終わる(幾つか渡せば、全部見てから)。
# casesP1:2/3 と書くと、3 つに分けた 2 つ目だけを走らせ、基準も同じ行だけと比べる(1/3・2/3・3/3 で全部)。
# 走らせるのは写した作業場所(dt.py は今の場所に t.sn・t.s を書き、layer は今の場所の option.ms で決まるため)。
# 試験は続いた組に切り、組ごとに別の作業場所で、CPU の数だけ並べて走らせる(DT_JOBS で変えられる。1 なら 1 本ずつ)。出力は元の順に繋いで、切らない時と同じ物を基準と比べる。
# cases74 は layer で答えが変わる: L4(option.ms の無い場所)の strict と、L0(tests/L0/option.ms を置いた場所)の strict・既定を比べる。
# tests/baseline/<名前>.L1.strict.out がある試験は、L1(tests/L1/option.ms を置いた場所)でも strict・既定を比べる。
set -u
here=$(cd "$(dirname "$0")" && pwd); rc=0
[ $# -ge 1 ] || { echo "使い方: ci_dt.sh <試験の名前> …"; exit 2; }
jobs=${DT_JOBS:-$(nproc)}; case $jobs in ''|*[!0-9]*) jobs=1;; esac; jobs=$((10#$jobs)); [ "$jobs" -ge 1 ] || jobs=1          # 10#: 08 を 8 進と読まない
top=$(mktemp -d); trap 'rm -rf "$top"' EXIT
base=$top/base; mkdir "$base"; cp "$here"/*.py "$here"/std.sn "$base"/; cp -r "$here"/tests "$base"/; rm -rf "$base/tests/baseline"
(cd "$base" && python3 -m compileall -q . > /dev/null 2>&1)          # 組ごとに翻訳し直さない(写す時は cp -p で時刻を保つ)
export top base
part() {       # part <組> <layer の option.ms か空> <strict|default>
  w=$top/w.$1; cp -rp "$base" "$w"; [ -n "$2" ] && cp "$2" "$w"/; cp "$top/parts/$1" "$w/part.txt"
  if [ "$3" = strict ]; then (cd "$w" && python3 dt.py part.txt strict) > "$top/out.$1" 2>&1
  else (cd "$w" && DT_CHECKINT=1 python3 dt.py part.txt default) > "$top/out.$1" 2>&1; fi
  rm -rf "$w"
}
export -f part
one() {        # one <layer: "" か L0 か L1> <strict|default> <基準のファイル>
  sed -n "${from},${last}p" "$here/tests/baseline/$3" > "$top/want"; [ -s "$top/want" ] || { echo "基準が無いか空です: tests/baseline/$3"; rc=1; return; }
  rm -f "$top"/out.*; opt=""; [ -n "$1" ] && opt=$here/tests/$1/option.ms
  ls "$top/parts" | xargs -P "$jobs" -I{} bash -c 'part "$1" "$2" "$3"' _ {} "$opt" "$2"
  for p in "$top"/parts/*; do cat "$top/out.$(basename "$p")"; done > "$top/all"
  if diff <(sed 's/ *$//' "$top/all") <(sed 's/ *$//' "$top/want") > "$top/diff"; then echo "ok: $a $1 $2"
  else echo "基準と違う: $a $1 $2(< 今 / > 基準)"; cat "$top/diff"; rc=1; fi
}
for a in "$@"; do
  b=${a%%:*}; f=$here/tests/$b.txt; n=0; [ -f "$f" ] && n=$(grep -c '' "$f")
  [ "$n" -ge 1 ] || { echo "試験のファイルが無いか空です: tests/$b.txt"; rc=1; continue; }          # 1 件も走らせずに ok にしない
  from=1; to=$n; last='$'                             # 丸ごとの時は、基準を最後の行まで比べる(余った行も食い違いにする)
  if [ "$a" != "$b" ]; then                          # 分けた 1 つ: 基準は試験の 1 行に 1 行(全部の行が試験で、行の数が同じ時だけ分けられる)
    [[ ${a#*:} =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] && i=${BASH_REMATCH[1]} && k=${BASH_REMATCH[2]} && [ "$i" -le "$k" ] && [ "$k" -le "$n" ] || { echo "分け方が読めません: $a"; rc=1; continue; }
    ok=1; for g in "$here/tests/baseline/$b".*.out; do [ "$(grep -c '' "$g")" = "$n" ] || ok=0; done
    [ "$(grep -c '§' "$f")" = "$n" ] && [ $ok = 1 ] || { echo "基準と行が揃わないので分けられません: $b"; rc=1; continue; }
    from=$(( n * (i - 1) / k + 1 )); to=$(( n * i / k )); last=$to
  fi
  m=$(( to - from + 1 )); size=$(( m / (jobs * 6) + 1 )); [ $size -lt 8 ] && size=8; [ "$jobs" = 1 ] && size=$((m + 1))
  rm -rf "$top/parts"; mkdir "$top/parts"; sed -n "${from},${to}p" "$f" > "$top/src"; split -l $size -a 4 -d "$top/src" "$top/parts/p" || exit 1
  if [ "$b" = cases74 ]; then
    one "" strict cases74.L4.strict.out; one L0 strict cases74.L0.strict.out; one L0 default cases74.L0.default.ci.out
  else
    one "" strict "$b.strict.out"; one "" default "$b.default.ci.out"
    if [ -f "$here/tests/baseline/$b.L1.strict.out" ]; then one L1 strict "$b.L1.strict.out"; one L1 default "$b.L1.default.ci.out"; fi
  fi
done
exit $rc
