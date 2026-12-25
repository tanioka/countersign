#!/usr/bin/env python3
"""値の定義は、書いた行で 1 回走る(value_spec V9)。コンパイラは、1 か所でしか引かない定義を引く所へ置いて出すので、読み書きの順が変わる置き方をしてはいけない。
`w : (@a) + 1` ⏎ `v : w * 2` ⏎ `a # 1` ⏎ `v` が、書いた後の値で計算されていた。`w : a # 5` ⏎ `(c > 9) & w` の書き込みが、丸ごと消えることもあった。
- 例: 仕様から手で出した答え
- 表: 読む(書く)定義 × それを使う定義 × 間の行 × 引き方。処理系の値と比べ、違う値は 1 件も許さない(出せないなら断る)
- 乱数: 定義と書き込みを 4〜9 行並べた源
使い方: python3 test_def_row.py [例|表|乱数|全部] …"""
import itertools, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T
M = "0x10000 # 6\n0x10008 # 3\n"
CASES = [      # (源, 答え)
    ("w : (@0x10000) + 1\nv : w * 2\n0x10000 # 1\nv", "14"), ("w : (@0x10000) + 1\nv : w * 2\nu : v + 1\n0x10000 # 1\nu", "15"), ("w : 1 (@0x10000) 3\nv : w ' 1\n0x10000 # 1\nv", "6"), ("w : 1 (@0x10000) 3\nv : w ' 1~\n0x10000 # 1\nv ' 0", "6"),
    ("w : (@0x10000) > 3\nv : w | 9\n0x10000 # 1\nv", "6"), ("xs : (@0x10000) 2 3\nv : [+] xs\n0x10000 # 1\nv", "11"), ("n : (@0x10000) + 1\nxs : [1 ~ n]\n0x10000 # 1\n||xs||", "7"), ("set : x ? 0x10000 # x\nw : (@0x10000) + 1\nv : w * 2\nset 1\nv", "14"),
    ("w : (@0x10000) + 1\n[(0x10000 # 5) , w] ' 1", "7"), ("w : 0x10000 # 5\n((@0x10000) > 9) & w\n@0x10000", "5"), ("w : 0x10000 # 5\nv : (3 > 2) | w\n@0x10000", "5"), ("w : 0x10000 # 5\nv : (@0x10000) + (w & 1)\nv", "6"),
    ("a : 1 + 2\nb : a + 1\nc : b + 1\nd : c + 1\ne : d + 1\nf : e + 1\ng : f + 1\nh : g + 1\nh", "10"),      # 4 段より長い鎖
]
RD = {"足す": "w : (@0x10000) + 1\n", "比べ": "w : (@0x10000) > 3\n", "負": "w : -(@0x10000)\n", "関数": "gt : x ? @x\nw : (gt 0x10000) + 1\n", "並び": "w : 2 (@0x10000) (@0x10008)\n", "範囲": "w : [1 ~ ((@0x10000) + 1)]\n", "書く": "w : 0x10000 # 5\n", "2 つ読む": "w : (@0x10000) + @0x10008\n"}
DV = {"倍": "v : w * 2\n", "既定": "v : w | 9\n", "条件": "v : ((@0x10008) > 2) & w\n", "要素": "v : w ' 1\n", "切り出し": "v : w ' 1~\n", "長さ": "v : ||w|| + 1\n", "和": "v : [+] w\n", "関数": "ad : x y ? x + y\nv : ad w 1\n", "鎖": "k1 : w + 1\nk2 : k1 * 3\nv : k2 - 1\n", "無し": "v : w\n"}
BT = {"無し": "", "書く": "0x10000 # 1\n", "ほかへ書く": "0x10008 # 9\n", "関数で書く": "set : x ? 0x10000 # x\nset 2\n", "定義が書く": "z : (0x10000 # 1) & 7\n", "2 つ書く": "0x10000 # 1\n0x10008 # 1\n"}
US = {"そのまま": "v", "足す": "v + 100", "書いてから": "[(0x10000 # 4) , v] ' 1", "条件": "((@0x10008) > 100) & v", "読むと並べる": "(@0x10000) + (v | 0)", "関数の中": "q : k ? k + 1\nq (v | 0)", "長さ": "||v||", "読み直す": "(v | 0) + @0x10000"}
def table():
    for (a, r), (b, d), (c, m), (e, u) in itertools.product(RD.items(), DV.items(), BT.items(), US.items()): yield "%s・%s・%s・%s" % (a, b, c, e), M + r + d + m + u
def rnd(seed, n):
    R = random.Random(seed)
    for i in range(n):
        ls, ds = [], []
        def val(d=0):
            return R.choice(["@0x10000", "@0x10008", str(R.randint(0, 9))] + (["%s" % R.choice(ds)] * 3 if ds else []) + (["(%s) %s (%s)" % (val(d + 1), R.choice("+-*"), val(d + 1))] * 3 if d < 2 else []) + (["((%s) > %d) | (%s)" % (val(d + 1), R.randint(0, 9), val(d + 1))] if d < 2 else []))
        for _ in range(R.randint(4, 9)):
            if R.random() < .62: nm = "d%d" % len(ds); ls.append("%s : %s" % (nm, val())); ds.append(nm)
            else: ls.append("%s # (%s)" % (R.choice(["0x10000", "0x10008"]), val()))
        yield "r%d" % i, M + "\n".join(ls) + "\n" + (" + ".join("(%s)" % x for x in R.sample(ds, min(len(ds), R.randint(1, 3)))) if ds else "5")
def main(what):
    bad = 0
    if "例" in what:
        for src, want in CASES:
            w, c = T.interp(M + src + "\n"), T.comp(M + src + "\n")
            if w != want or T.norm(c) != T.norm(want) and not c.startswith("断り"): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, src))
        print("例: %d 件" % len(CASES))
    if "表" in what: bad += T.both(random.Random(25).sample(list(table()), 1500), 620, "表(%d 件から 1500 件)" % len(list(table())))
    if "全部" in what: bad += T.both(list(table()), 1450, "表")
    if "乱数" in what: bad += T.both(list(rnd(1225, 600)), 300, "乱数")
    return bad
if __name__ == "__main__":
    b = main(sys.argv[1:] or ["例", "表", "乱数"]); print("%d 件 NG" % b if b else "全部 ok"); sys.exit(1 if b else 0)
