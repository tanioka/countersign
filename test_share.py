#!/usr/bin/env python3
"""共通部分式(枝をまたぐ式、sign_fuse.share_exprs)の試験。処理系 = 共通化した asm = 共通化しない asm、共通化が働いたか、罠の起きる時が変わらないか。"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from emu_cpu import interp, run_asm
import sign_interp
import sign_asm
G = "g : a b ?\n\ta > b : 0 - 1\n\t((a + b) / 2) > 10 : (a + b) / 2\n\t((a + b) / 2) * 3\n"
H = "h : lo hi n ?\n\tlo > hi : n\n\t((lo + hi) / 2) % 2 = 0 : h (((lo + hi) / 2) + 1) hi (n + 1)\n\th lo (((lo + hi) / 2) - 1) (n + 2)\n"
BIG = 9223372036854775000
CASES = [
    ("先の枝で抜ける", G + "g 3 1\n", True),
    ("式が 10 より大", G + "g 30 40\n", True),
    ("式が 10 以下", G + "g 1 5\n", True),
    ("先の枝で抜ける(a+b が溢れる)", G + "g %d 1\n" % BIG, True),      # a > b で抜けるので、a + b は評価されない。罠にならない
    ("式が溢れる(抜けない)", G + "g 1 %d\n" % BIG, True),            # 元でも (a + b) で溢れる。同じ結果(罠)になる
    ("自己再帰(ループ)", H + "h 0 100 0\n", True),
    ("自己再帰 空", H + "h 5 1 7\n", True),
    ("共有する式が無い", "k : a b ?\n\ta > b : 0\n\t(a + b) / 2\n", False),
    ("1 回しか出ない", "k : a b ?\n\ta > b : (a + b) / 2\n\t0\nk 1 2\n", False),
]
ng = 0
def gen(src, share):
    sign_asm.SHARE[0] = share
    try: return sign_asm.generate(sign_interp.parse_source(src))
    finally: sign_asm.SHARE[0] = True
for name, src, want_share in CASES:
    if not src.rstrip().splitlines()[-1].startswith(("g ", "h ", "k ")) and name in ("共有する式が無い",): src += "k 1 2\n"
    want = interp(src)
    r = {}
    for sh in (True, False):
        try:
            t = gen(src, sh); r[sh] = (run_asm(t), t.count("lsr #63") + t.count("2 で割った商(負にならない)"))      # 範囲が分かると、2 で割る所は lsr 1 本になる(2026-12-29。最小値の対を既定にして範囲が細かくなった)
        except Exception as e:
            r[sh] = (("断り", str(e)[:50]), False)
    ok = r[True][0] == want and r[False][0] == want and (r[True][1] < r[False][1]) == want_share     # 働いたかは、2 で割る所の命令(`lsr #63`。div_pow2)が減ったかで見る(使われない保存は消される)
    print(("ok  " if ok else "NG  ") + name, "" if ok else "処理系=%s 共通化=%s なし=%s" % (want, r[True], r[False]))
    ng += (not ok)
# 連ねた比べの 3 つ目からの項は、前の比べが外れると求めない。そこで初めて出る式を、後の枝で「もう置いてある」と読んではいけない(2027-01-02)
C1 = "k : x y ?\n\t0 < x < (y * 3 + 7) : 1\n\ty * 3 + 7\n\n"
C2 = "k : x y ?\n\t(y * 3 + 7) < x < 90 : 1\n\ty * 3 + 7\n\n"      # 1 つ目の項は必ず求めるので、預けてよい
for name, src in [("連ねた比べの 3 つ目の項(外れ)", C1 + "k (0 - 1) 5\n"), ("連ねた比べの 3 つ目の項(成り立つ)", C1 + "k 3 5\n"), ("連ねた比べの 3 つ目の項(続けて呼ぶ)", C1 + "(k 30 5) * 1000 + (k (0 - 1) 9)\n"),
                  ("連ねた比べの 1 つ目の項", C2 + "(k 30 5) * 1000 + (k (0 - 1) 9)\n")]:
    want = interp(src); got = [run_asm(gen(src, sh)) for sh in (True, False)]; ok = got == [want, want]; ng += not ok
    print(("ok  " if ok else "NG  ") + name, "" if ok else "処理系=%s 共通化・なし=%s" % (want, got))
print("全部 ok" if not ng else "NG %d 件" % ng); sys.exit(1 if ng else 0)
