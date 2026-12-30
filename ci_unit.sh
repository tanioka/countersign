#!/bin/bash
# 使い方: ci_unit.sh <同時に走らせる数> <試験> …   試験は test_x.py か、分けて走らせる時は test_x.py:例,表(コンマ区切りの引数)
# 試験ごとにリポジトリを丸ごと写した別の作業場所で走らせる(今の場所や tests/ に書く試験どうしが混ざらないように)。
# 1 本が落ちても残りを走らせ、落ちた試験をまとめて出して 1 で終わる。
set -u
here=$(cd "$(dirname "$0")" && pwd); jobs=$1; shift
[ $# -ge 1 ] || { echo "試験がありません"; exit 2; }
top=$(mktemp -d); trap 'rm -rf "$top"' EXIT; mkdir "$top/ng" "$top/ok"
export top here
unit() {
  t=${1%%:*}; args=(); [ "$t" != "$1" ] && IFS=, read -ra args <<< "${1#*:}"
  d=$(mktemp -d "$top/w.XXXXXX"); cp -rp "$here/." "$d"; s=$SECONDS
  (cd "$d" && python3 "$t" ${args[@]+"${args[@]}"}) > "$d.log" 2>&1 < /dev/null; c=$?
  { echo "::group::$1($((SECONDS - s)) 秒、終わりの値 $c)"; cat "$d.log"; echo "::endgroup::"; } > "$d.out"
  n=$(basename "$d"); if [ $c = 0 ]; then echo "$1" > "$top/ok/$n"; else echo "$1" > "$top/ng/$n"; fi
  flock "$top/lock" cat "$d.out"; rm -rf "$d"
}
export -f unit
printf '%s\n' "$@" | xargs -P "$jobs" -I{} bash -c 'unit "$1"' _ {}
done_=$(ls "$top/ok" "$top/ng" | grep -c '^w\.')
[ "$done_" = $# ] || { echo "走り終わった試験が $done_ 本しかありません($# 本のはず)"; exit 1; }
if [ -n "$(ls "$top/ng")" ]; then echo "落ちた試験: $(cat "$top"/ng/* | tr '\n' ' ')"; exit 1; fi
echo "全部通った($# 本)"
