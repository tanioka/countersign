#!/bin/bash
# 乱数で作ったプログラムを dt.py で照らす(処理系と機械語の答えを、Float・文字列・リスト・構造体まで比べる)。
# 使い方: ./ci_fuzz_dt.sh <件数> <種> [fuzz_sir.py の組み合わせ…]
# 違う値(断り・罠でない食い違い)があれば、その行を出して失敗する
set -u
n=$1; seed=$2; shift 2
w=$(mktemp -d)
cp *.py std.sn "$w/"; mkdir -p "$w/tests"
cd "$w"
python3 fuzz_sir.py "$n" "$seed" --emit-dt tests/fz.txt "$@" > /dev/null
if [ "${FZMODE:-strict}" = default ]; then DT_CHECKINT=1 python3 dt.py tests/fz.txt default > fz.out 2>&1; else python3 dt.py tests/fz.txt strict > fz.out 2>&1; fi      # FZMODE=default で既定のモード(--check-int)
bad=$(grep '<<<' fz.out | grep -v 'ASMERR\|END trap')
echo "照らした数: $(grep -c '^r' fz.out)  断り・罠: $(grep '<<<' fz.out | grep -c 'ASMERR\|END trap')"
if [ -n "$bad" ]; then
  echo "違う値:"; echo "$bad"
  for id in $(echo "$bad" | cut -d: -f1); do grep "^$id§" tests/fz.txt; done
  exit 1
fi
echo "違う値なし"
