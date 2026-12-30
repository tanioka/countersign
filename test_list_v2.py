#!/usr/bin/env python3
"""test_list_v2.py — リスト操作チートシート(設計者の documents/ja-jp/guide/list_cheat_sheet.md、2026-12-25 の正式仕様)の読みを
インタープリタの旗 --list-v2 の下に段階的に入れる試験。期待値は、チートシートの確定・実測の行と、core0.2 の実測の答え。

第1段: 括りの中の並びは要素の席。値の項は、器でも1つの要素のまま(`[[1 2] [3 4]]` の長さ 2、`[1 2 [3 4]]` の長さ 3、
`[`ab` `cd`]` は 2 つの要素)。関数・流れ・印・穴の混じる並びは今までの読み(後の段で直す)。
第2段: 後置 `~` の鍵の切り出しは、残りが1つのスカラーなら要素自身(`[5 6] ' 1~` は 6)、空なら `!_`(§4)。
位置 0 の残り `[~xs]` は恒等で、単独の要素は要素自身(`f : [~xs] ? xs + 1` で `f 5` は 6。§3)。

既定(旗なし)の読みはまだ変えない。旗なしの答えも並べて、既定を途中で壊していないことを見る。
使い方: python3 test_list_v2.py"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
bad = 0; D = tempfile.mkdtemp()
def run(src, *flags):
    p = os.path.join(D, "t.sn"); open(p, "w", encoding="utf-8").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *flags, p], capture_output=True, text=True,
                       env=dict(os.environ, SIGN_SHOW_LAST="1"), timeout=120)
    return (r.stdout.strip().split("\n") or [""])[-1]
def check(name, got, want):
    global bad
    ok = got == want
    print(("ok  " if ok else "NG  ") + name, "" if ok else "(得: %r 期待: %r)" % (got, want)); bad += not ok
# (綴り, --list-v2 の期待, 旗なしの期待)
CASES = [
    ("||[1 2 [3 4]]||", "3", "4"),
    ("||[`ab` `cd`]||", "2", None),
    ("||[[1 2] [3 4]]||", "2", "4"),
    ("x : 1 2\n||[x x]||", "2", None),
    ("||[(1 2) (3 4)]||", "2", "4"),
    ("||[[[1 2]] [[3 4]]]||", "2", "4"),
    ("||[[1 2] 3]||", "2", None),
    ("[[1 2] [3 4]] ' 0", "[1, 2]", "1"),
    ("[1 2 [3 4]] ' 2", "[3, 4]", None),
    ("[1 2 [3 4]] ' 0", "1", "1"),
    ("||[1 2 3]||", "3", "3"),
    # 第2段: 後置 `~` の切り出し(§4)と、位置 0 の残り(§3)
    ("([5 6] ' 1~) + 1", "7", None),
    ("[5 6] ' 1~", "6", "[6]"),
    ("([1 2 3] ' 2~) + 1", "4", None),
    ("[1 2 3] ' 1~", "[2, 3]", "[2, 3]"),
    ("[1 2 3] ' 3~", "__", None),
    ("`abc` ' 1~", "`bc`", "`bc`"),
    ("f : [~xs] ? xs + 1\nf 5", "6", None),
    ("f : [~xs] ? xs\nf 5", "5", "[5]"),
    ("f : [~xs] ? ||xs||\nf 5 6", "2", "2"),
    ("f : [~xs] ? xs ' 0\nf [7]", "7", None),
    ("f : a [~xs] ? xs + a\nf 1 5", "6", None),
]
for src, v2, v1 in CASES:
    check("--list-v2: " + src.replace("\n", " ⏎ "), run(src, "--list-v2"), v2)
    if v1 is not None: check("旗なし(今の既定): " + src.replace("\n", " ⏎ "), run(src), v1)
print("NG %d" % bad if bad else "all ok"); sys.exit(1 if bad else 0)
