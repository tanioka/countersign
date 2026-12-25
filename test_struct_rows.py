#!/usr/bin/env python3
"""構造体を、並び・積・余りの引数の隣に置く形(operator_table 12.1: 構造体は並びの 1 要素。算術・ビット・比べの項に置いた構造体は `!_`)。
コンパイラは構造体を欄の値の並びで持つので、空白の並び `pt qt` は欄が 1 本に繋がり、`(pt , qt) ' 1` の `* 2` は器の繰り返しになっていた。
- 例: 仕様から手で出した答え
- 表: 並べ方 × 使い方。コンパイラの値を処理系の値と比べ、違う値は 1 件も許さない(出せないなら断る)
- 乱数: 構造体・並び・積・括りの関数を混ぜた式
使い方: python3 test_struct_rows.py [例|表|乱数] …"""
import itertools, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T
A = "(@0x10000)"; M = "0x10000 # 6\n0x10008 # 7\n"; MK = "mk : a b ? [\n\tx : a\n\ty : b\n]\n"
S = "pt :\n\tx : 3\n\ty : 4\n\nqt :\n\tx : 7\n\ty : @0x10000\n\nzt :\n\tx : 7\n\ty : @0x10000\n\tz : 1\n\n"
CASES = [      # (源, 答え)
    ("||pt 5||", "2"), ("(pt 5) ' 1", "5"), ("(5 pt) ' 1 ' y", "4"), ("||mk 4 6 9||", "2"), ("(mk 4 6 9) ' 1", "9"), ("||mk 4 (6 9)||", "2"), ("(mk 4 6 (mk 7 8)) ' 1 ' x", "7"), ("u : k ? mk k 5 6\n||u 1||", "2"),
    ("||(mk 1 2) (mk 3 4)||", "2"), ("((mk 1 2) (mk 3 4)) ' 1 ' y", "4"), ("nn : pt zt\n||nn||", "2"), ("((pt , qt) ' 1) * 2", "__"), ("||((pt , qt) ' 1) 8||", "2"), ("((pt , 9) ' 1) + 1", "10"), ("(pt , 9) ' 1", "9"),
    ("g : [~l] ? ||l||\ng (pt qt)", "2"), ("g : [~l] ? (l ' 1) * 2\ng (pt , qt)", "__"), ("g : [p ~r] ? p\n(g (mk 1 2)) | 5", "5"), ("f : p ? mk (p > 9) 5\n||f (@0x10000)||", "0"), ("(mk 4 (6 9)) ' x", "__"), ("pt ^ 2", "__"), ("f : p ? p * 2\n(f pt) | 5", "5"),
]
ROW = {"pt , qt": "pt , qt", "pt qt": "pt qt", "mk , mk": "mk " + A + " 6 , mk 7 8", "(mk)(mk)": "(mk " + A + " 6) (mk 7 8)", "名前": ("nn : pt , qt\n", "nn"), "名前・空白": ("nn : pt qt\n", "nn"), "名前・3 つ": ("nn : [pt qt pt]\n", "nn"), "関数": ("u : k ? mk k 5 , mk 7 8\n", "u " + A), "関数・空白": ("u : k ? pt qt\n", "u 1"),
       "形違い": "pt , zt", "余り": "mk 1 2 (mk " + A + " 8)", "余りが数": "mk 1 2 " + A, "mk , 数": "mk 4 6 , " + A, "数 , pt": A + " , pt", "pt , 数": "pt , " + A, "数 pt": A + " pt", "関数・余り": ("u : k ? mk k 5 6\n", "u " + A), "関数・数": ("u : k ? pt , k\n", "u " + A), "pt , 器": "pt , (8 " + A + ")", "値なし": "pt , (" + A + " < 3) , 5"}
USE = ["||%s||", "(%s) ' 0", "(%s) ' 1", "(%s) ' 1 ' y", "(%s) ' 0 ' x", "(%s) ' -1", "((%s) ' 1) + 1", "((%s) ' 0) + 1", "((%s) ' 1) * 2", "((%s) ' 1) = 9", "(((%s) ' 1) > 2) | 5", "((%s) ' 1) == 9", "-((%s) ' 1)", "||(%s) ' 1||", "||((%s) ' 1) 8||", "(((%s) ' 1) 8) ' 1", "||((%s) ' 1) ((%s) ' 0)||", "||((%s) ' 1) , 8||", "((((%s) ' 1) , 8) ' 1) + 1",
       "||(%s) 8||", "((%s) 8) ' 2", "||(%s) (%s)||", "((%s) (%s)) ' 3 ' x", "||(%s) , (%s)||", "((%s) ' 1) == ((%s) ' 1)", "(((%s) ' 1) | 5) ' y", "||(3 < 5) & (%s)||", "[+] (%s)", "||(%s) ' 1~||", "((%s) ' 1~) ' 0 ' y", "((%s) ' [1 ~ 0]) ' 0 ' y", "(%s) == (%s)", "(@((%s) ' 1)) | 5", "(((%s) ' 1)~ 8) ' 2",
       "q : %s\n||q||", "q : %s\nq ' 1", "q : %s\n(q ' 0) ' y", "q : %s\n(q ' 1) + 1", "v : k ? %s\n||v 1||", "v : k ? %s\n((v 1) ' 1) + 1", "v : k ? ((%s) ' k) * 2\nv 1", "inc : x ? x + 1\ninc ((%s) ' 1)",
       "g : p ? p ' y\ng ((%s) ' 1)", "g : p ? ||p||\ng ((%s) ' 1)", "g : p ? ||p 8||\ng ((%s) ' 1)", "g : p ? p * 2\ng ((%s) ' 1)", "g : p ? p + 1\ng ((%s) ' 1)", "g : p ? p\n||g (%s)||", "g : [~l] ? ||l||\ng (%s)", "g : [~l] ? (l ' 1) ' y\ng (%s)", "g : [~l] ? (l ' 1) * 2\ng (%s)", "g : [~l] ? (l ' 1) + 1\ng (%s)", "g : [~l] ? ||(l ' 1) 8||\ng (%s)",
       "g : [a ~r] ? a ' y\ng (%s)", "g : [a ~r] ? ||a||\ng (%s)", "g : [a ~r] ? ||r||\ng (%s)", "g : [a ~r] ? ||a r||\ng (%s)", "g : [a ~r] ? a * 2\ng (%s)", "g : [a ~r] ? (r ' 0) ' y\ng (%s)", "g : [a ~r] ? (r ' 0) + 1\ng (%s)", "g : [a b] ? b + 1\ng (%s)", "g : [a b] ? a + 1\ng (%s)"]
def rnd(seed, n):
    R = random.Random(seed); FN = []
    def num(d):
        c = R.random()
        if d <= 0 or c < .25: return R.choice(["3", "5", A, "(@0x10008)", "1"])
        if c < .55: return "((%s) ' %s)" % (st(d - 1), R.choice("xy"))
        if c < .78: return "((%s) %s (%s))" % (num(d - 1), R.choice("++*"), num(d - 1))
        if c < .9: return "||%s||" % R.choice([st, row, prod])(d - 1)
        return "(f%d (%s))" % (fn(True), arg(d - 1))
    def st(d):
        c = R.random()
        if d <= 0 or c < .45: return R.choice(["pt", "qt", "zt", "mk 1 2", "mk " + A + " 5"])
        if c < .6: return "mk (%s) (%s)" % (num(d - 1), num(d - 1))
        if c < .8: return "(%s) ' %d" % (R.choice([row, prod])(d - 1), R.randint(0, 1))
        if c < .9: return "((%s) > 2) & (%s)" % (num(d - 1), st(d - 1))
        return "f%d (%s)" % (fn(False), arg(d - 1))
    def many(d, sep): return sep.join("(%s)" % R.choice([st, st, num])(d - 1) for _ in range(R.randint(2, 3)))
    def row(d): return many(d, " ")
    def prod(d): return many(d, " , ")
    def arg(d): return R.choice([st, st, row, prod, num])(d)
    def fn(number):
        i = len(FN); FN.append(None); h = R.choice(["p ?", "[~p] ?", "[p ~r] ?", "[~p] ?", "[p q] ?", "[x y] ?"]); v = R.choice(h.translate(str.maketrans("[]?~", "    ")).split())
        FN[i] = "f%d : %s %s\n" % (i, h, R.choice(["%s ' y", "||%s||", "(%s ' 1) ' x", "%s ' 0", "||%s 8||", "||%s , 8||", "(%s ' 0) + 1", "%s + 1", "%s * 2", "(%s 8) ' 1", "(%s , 8) ' 1"] if number else ["%s", "%s ' 0", "%s ' 1", "mk (%s ' x) 9", "(%s , pt) ' 0", "(%s pt) ' 1"]) % v); return i
    for i in range(n):
        FN.clear(); e = R.choice([num, num, lambda d: "(%s) ' %s" % (st(d), R.choice("xy01")), lambda d: "||%s||" % R.choice([row, prod])(d), lambda d: "((%s) ' 1) + 1" % R.choice([row, prod])(d), lambda d: "(%s) ' 1" % R.choice([row, prod])(d)])(3)
        yield "r%d" % i, M + MK + S + "".join(FN) + ("nn : %s\n%s" % (e, R.choice(["nn", "nn + 1", "||nn||"])) if R.random() < .3 else e)
def main(what):
    bad = 0; plain = lambda ps: [p for p in ps if ": " not in T.interp(p[1] + "\n")]      # 答えが構造体の物は、印字の綴りが違うので除く
    if "例" in what:
        for src, want in CASES:
            src = M + MK + S + src; w, c = T.interp(src + "\n"), T.comp(src + "\n")
            if T.norm(w) != T.norm(want) or T.norm(c) != T.norm(want) and not c.startswith("断り"): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, src))
        print("例: %d 件" % len(CASES))
    if "表" in what:
        ps = [("%s | %s" % (r, u.replace("\n", "⏎")), M + MK + S + (e[0] if isinstance(e, tuple) else "") + u.replace("%s", e[1] if isinstance(e, tuple) else e)) for (r, e), u in itertools.product(ROW.items(), USE)]
        bad += T.both(plain(ps), 860, "表")
    if "乱数" in what: bad += T.both(plain(rnd(1225, 700)), 460, "乱数")
    return bad
if __name__ == "__main__":
    b = main(sys.argv[1:] or ["例", "表", "乱数"]); print("%d 件 NG" % b if b else "全部 ok"); sys.exit(1 if b else 0)
