#!/usr/bin/env python3
"""test_prove.py — 線形整数算術の証明器(sign_prove.py)が、解の在る制約を「解が無い」と言わないこと。
小さい箱(-6〜6)の整数を総当たりして、解を 1 つでも見つけたら unsat() は False でなければならない。False は「分からない」なので、逆は誤りにしない
(ただし、言えて当たり前の形は True と言えることも見る)。「解が無い」を誤って言うと、範囲の外になりうる添字を「必ず範囲の中」と読み、答えが `!_` になる場合の道を出し忘れる。
使い方: python3 test_prove.py [個数=3000] [種=1]"""
import itertools, random, sys
import sign_prove as P
n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000; r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1); bad = 0
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def unsat(cs):
    s = P.Sys()
    for co, k in cs: s.add(co, k)
    return s.unsat()
check("x >= 1 と x <= 0 は解が無い", unsat([({"x": 1}, -1), ({"x": -1}, 0)]))
check("2x + 1 >= 0 と x <= 0 は x = 0 が解", not unsat([({"x": 2}, 1), ({"x": -1}, 0)]))
check("1 <= 2x <= 1 は整数の解が無い(切り上げ)", unsat([({"x": 2}, -1), ({"x": -2}, 1)]))
box = range(-6, 7); V = ["x", "y", "z"]; said = wrong = sat = 0; ex = ""
for _ in range(n):
    vs = V[:r.randint(1, 3)]
    cs = [({v: r.randint(-4, 4) for v in vs}, r.randint(-8, 8)) for _ in range(r.randint(2, 5))]
    has = any(all(sum(c[v] * a for v, a in zip(vs, p)) + k >= 0 for c, k in cs) for p in itertools.product(box, repeat=len(vs)))
    u = unsat(cs); sat += has; said += u
    if has and u: wrong += 1; ex = ex or repr(cs)
check("乱数 %d 組: 解の在る %d 組を「解が無い」と言わない(「解が無い」と言えた組 %d)" % (n, sat, said), wrong == 0 and said > 0, "%d 組。例 %s" % (wrong, ex))
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
