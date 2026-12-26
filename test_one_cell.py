#!/usr/bin/env python3
"""数 1 つと、長さ 1 の器の見分け。切り出し(`xs ' 1~`)・括りの口が受けた器・`~5` は、長さ 1 でも器のまま(`[4]`。list_model §2.5)。
書いた並びの `!_` が消えて 1 つ残った物は、その項そのもの(operator_table 10.0。数なら数、器なら器)。
コンパイラは、どちらも長さ 1 の器で運ぶので、数と器を両方答えうる関数の答えを足すと、`[4] + 1` が 5 になっていた(正しくは `!_`)。
- 例: 仕様から手で出した答え
- 関数: 数の枝 × 器の枝 × 引数 × 使い方
- 並び: 数か器を答える呼びを項に持つ並び × 使い方
値は印字のまま比べる(`5` と `[5]` は違う)。違いは 1 件も許さない。
- 積: 数か器を答える呼びを `,` の辺に置く積(辺がどれも数なら平ら。コンパイラは、その時を罠で止める)
- 切る: 1 つだけの切り出し `xs ' ~k`・範囲の切り出し・位置の鍵 × 使い方
- 残り: 残りの口が受けた物を返す関数の、呼びの重ね × 使い方
- 配る: 器の項を口へ配る呼びで、項が `!_` で消えうる物
使い方: python3 test_one_cell.py [例|関数|並び|積|切る|残り|配る] [件数] [種]"""
import itertools, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T
M = "0x10000 # 4\n"
CASES = [      # (源, 答え)
    ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n(t (3 4)) + 1", "__"), ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n(t (7 4)) + 1", "8"), ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n(t (3 4)) * 2", "[4, 4]"),
    ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n(t (7 4)) * 2", "14"), ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n-(t (3 4))", "__"), ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\nw : t (3 4)\nw = 4", "__"),
    ("u : x ?\n\tx > 9 : 5\n\tx > 2 : [0 , x] ' 1~\n\n(u 4) + 1", "__"), ("u : x ?\n\tx > 9 : 5\n\tx > 2 : [0 , x] ' 1~\n\n(u 14) + 1", "6"), ("u : x ?\n\tx > 9 : 5\n\tx > 2 : [0 , x] ' 1~\n\n(u 1) + 1", "1"),
    # 括りの口 `[~xs]` が受けた 1 つは、返しても器
    ("s : c [~xs] ?\n\tc > 1 : c\n\txs\n\ns 1 4", "[4]"), ("s : c [~xs] ?\n\tc > 1 : c\n\txs\n\ns 2 4", "2"), ("s : c [~xs] ?\n\tc > 1 : c\n\txs\n\n(s 2 4) + 1", "3"), ("s : c [~xs] ?\n\tc > 1 : 5 6\n\txs\n\ns 1 4", "[4]"),
    ("m : a ? (a > 3) a\ns : c [~xs] ?\n\tc > 1 : c\n\txs\n\ns 1 (m 2)", "[2]"), ("i : [~xs] ? xs\nj : [~ys] ? i ys\nj 3", "[3]"), (M + "i : [~xs] ? xs\ni ((@0x10000) > 9) (@0x10000)", "[4]"),
    # 構造の比べ `==` は、長さ 1 の器と中身の数を等しいと見る。答えは左そのもの(数か器かも)
    ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n(t (3 4)) == 4", "[4]"), ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n(t (7 4)) == 7", "7"), ("t : [x ~xs] ?\n\tx > 5 : x\n\txs\n\n((t (3 4)) == 4) + 1", "__"),
    # `~5` は長さ 1 の器
    ("~5", "[5]"), ("(~5) + 1", "__"), ("f : x ?\n\tx > 5 : x x\n\t~5\n\nf 5", "[5]"),
    # 並びの項の呼びが消えて 1 つだけ残れば、その項そのもの
    ("f : x ?\n\tx > 3 : x x\n\n4 (f 1)", "4"), ("f : x ?\n\tx > 3 : x x\n\n(4 (f 1)) + 1", "5"), ("f : x ?\n\tx > 3 : x x\n\nh : x ? x (f x)\nh 2", "2"),
    ("f : x ?\n\tx > 3 : x\n\ng : x ? [0 , x] ' 1~\nh : x ? (f x) (g x)\nh 2", "[2]"), ("f : x ?\n\tx > 3 : x\n\ng : x ? [0 , x] ' 1~\nh : x ? (f x) (g x)\n(h 2) + 1", "__"),
    # 器の項を口へ配った余り: 全部消えれば答えそのもの、答えが消えて余りが 1 つ残れば器。余りをじかに書いた並びなら、残った 1 つそのもの
    ("add : a b ? a * 10 + b\nu : x ? add 7 (x (x > 5))\nu 3", "73"), ("add : a b ? a * 10 + b\nu : x ? add 7 (x (x > 5))\nu 6", "[76, 6]"), ("add : a b ? a * 10 + b\nu : x ? (add 7 (x (x > 5))) + 1\nu 3", "74"),
    ("lt : a b ? a < b\nu : x ? lt x (5 x)\nu 6", "[6]"), ("lt : a b ? a < b\nu : x ? (lt x (5 x)) + 1\nu 6", "__"), ("lt : a b ? a < b\nu : x ? lt x 5 x\nu 6", "6"), ("lt : a b ? a < b\ng : x ? x + 1\nu : x ? lt 9 (5 (g x))\nu 7", "[8]"),
    ("lt : a b ? a < b\nu : x ? lt [(x > 5) (x > 5) x]\n(u 3) + 1", "1"),
    # `,` の辺が長さ 1 の器なら入れ子
    ("f : [~xs] ? xs ' 1~\n((4 , (f (7 4)) , 1) ' 0) + 1", "__"), ("f : [~xs] ? xs ' 1~\nh : y ? y , (f (7 y))\nh 4", "[[4], [4]]"), ("u : x ? x (x > 5)\n(u 7) , 7", "[[7, 7], [7]]"),
    # いつも `!_` と前もって分かる辺も消える(V4)。空の器 `[]` の行は残らず、残る辺が 1 つなら、その辺そのもの
    ("t : [a ~r] ? r\nu : x ? (x , x) , (t 6) , x\nu 2", "[[2, 2], [2]]"), ("t : [a ~r] ? r\nu : x ? (x , 1) , (t 7) , (x , 3)\nu 2", "[[2, 1], [2, 3]]"), ("t : [a ~r] ? r\nu : x ? (x , x) , (t 6)\nu 2", "[2, 2]"),
    ("u : x ? (x , x) , (x ' 1~) , x\nu 2", "[[2, 2], [2]]"), ("t : [a ~r] ? r\nw : (1 , 2) , (t 6)\nw ' 1", "2"),
    ("t : [a ~r] ? r\nu : x ? ((t 9) , x) , 7\nu 4", "[4, 7]"), ("t : [a ~r] ? r\nv : 4\n((t 9) , v) , 7 , 1", "[4, 7, 1]"),
    ("t : [a ~r] ? r\nu : x ? t [(2 x) , x]\nu 5", "[[5]]"), ("t : [a ~r] ? r\nu : x ? (t [(2 x) , x]) ' 0\nu 5", "[5]"),
    # `xs ' ~k` は 1 つだけの切り出しで、長さ 1 の器。位置の鍵 `xs ' k` は項そのもの
    ("0x10000 # 6\na : @0x10000\nw : (4 a 9) ' ~0\nw + 1", "__"), ("0x10000 # 6\na : @0x10000\nw : (4 a 9) ' 0\nw + 1", "5"), ("0x10000 # 6\na : @0x10000\nw : ((4 a) , (3 a 5)) ' ~0\nw", "[[4, 6]]"), ("vs : (4 5) , (6 7)\n(vs ' ~2) + 1", "1"),
    # 残りの口が受けた物は、重ねて渡しても器。口に入って余りが 1 つ残り、呼びの答えが `!_` なら、その数そのもの
    (M + "k : [~r] ? r\nu : x ? k (k x)\n(u (@0x10000)) + 1", "__"), ("k : [~r] ? r\n(k (k 3)) * 2", "[3, 3]"), (M + "k : [~r] ? r\nt : [a ~r] ? r\n||k (t (@0x10000))||", "0"),
    (M + "cs : n ? n > 5 & n\nu : x ? cs x 1\n(u (@0x10000)) + 1", "2"), (M + "cs : n ? n > 3 & n\nu : x ? cs x 1\n(u (@0x10000)) + 1", "__"),
    # 空の器は `!_`: 算術では単位で消える
    ("vs : 5 6\n(vs ' 2~) + 1", "1"), ("vs : 5 6\n(vs ' 1~) + 1", "__"), ("t : [x ~xs] ? xs + 1\nt 3", "1"), ("t : [x ~xs] ? xs + 1\nt 3 4", "__"), ("t : [x ~xs] ? 7 - xs\nt 3", "7"), ("t : a [x ~xs] ? xs\nu : x ? t (@0x10000) 2 (x > 5)\n(u 1) + 1", "1"),
]
VAL = [("vx", "x"), ("v7", "7"), ("va", "x + 1"), ("vs", "(x > 90) x"), ("vm", "x (x > 90)")]
CEL = [("sl", "[0 , x] ' 1~"), ("s1", "(0 x) ' [1 ~ 1]"), ("ll", "x x"), ("l4", "4 5"), ("up", "~5")]
LCEL = [("xs", "xs"), ("x1", "xs ' 1~"), ("x0", "xs ' [0 ~ 0]"), ("sl", "[0 , x] ' 1~"), ("ll", "x x")]
USE = [("根", "%s"), ("足す", "(%s) + 1"), ("右に足す", "1 + (%s)"), ("引く", "(%s) - 1"), ("掛ける", "(%s) * 2"), ("右に掛ける", "2 * (%s)"), ("割る", "(%s) / 2"), ("余り", "(%s) % 2"), ("冪", "(%s) ^ 2"), ("等しい", "(%s) = 4"),
       ("比べ", "(%s) > 1"), ("右の比べ", "1 < (%s)"), ("負", "-(%s)"), ("絶対値", "|(%s)|"), ("反転", "!!(%s)"), ("ビット", "(%s) && 1"), ("ずらす", "(%s) << 1"), ("比べ|", "((%s) > 1) | 9"), ("足す|", "((%s) + 1) | 9"), ("2 度", "(%s) + (%s)"),
       ("重ねる", "((%s) + 1) * 2"), ("長さ", "||%s||"), ("0 番", "(%s) ' 0"), ("項", "1 (%s)"), ("&", "(%s) & 9"), ("|", "(%s) | 9"), ("中で足す", "k : y ? (%s) + y\nk 1"), ("条件", "k : y ?\n\t(%s) > y : 1\n\t2\n\nk 1"), ("返す", "k : y ? %s\nk 1"),
       ("返して足す", "k : y ? %s\n(k 1) + 1"), ("名前", "w : %s\nw + 1"), ("名前 2 度", "w : %s\nw + w"), ("名前 * 2", "w : %s\nw * 2"), ("名前 = 4", "w : %s\nw = 4"), ("構造の比べ", "(%s) == 7"), ("構造の比べを足す", "((%s) == 4) + 1"), ("構造の比べを返す", "k : y ? (%s) == 7\nk 1")]
def fns():
    for (a, v), (b, c) in itertools.product(VAL, CEL):
        yield "n_%s_%s" % (a, b), "f : x ?\n\tx > 5 : %s\n\t%s\n" % (v, c), ["7", "3", "(@0x10000)"]
        yield "o_%s_%s" % (a, b), "f : x ?\n\tx > 5 : %s\n\tx > 2 : %s\n" % (v, c), ["7", "3", "1"]
        yield "r_%s_%s" % (a, b), "f : x ?\n\tx < 5 : %s\n\t%s\n" % (c, v), ["7", "3"]
    for (a, v), (b, c) in itertools.product(VAL, LCEL): yield "l_%s_%s" % (a, b), "f : [x ~xs] ?\n\tx > 5 : %s\n\t%s\n" % (v, c), ["(7 4)", "(3 4)", "(3 4 6)", "(3 (@0x10000))"]
def funcs():
    for (n, src, args) in fns():
        for a, (u, form) in itertools.product(args, USE): yield "%s_%s_%s" % (n, a, u), (M if "@" in a else "") + src + "\n" + form.replace("%s", "f " + a)
FN = [("a", "f : x ?\n\tx > 5 : x\n\tx > 2 : [0 , x] ' 1~\n"), ("b", "f : x ?\n\tx > 5 : x\n\tx > 2 : x x\n"), ("c", "f : x ?\n\tx > 5 : x x\n\tx > 2 : [0 , x] ' 1~\n"), ("d", "f : x ?\n\tx > 5 : [0 , x , x] ' 1~\n\tx > 2 : (x > 4) x\n"),
      ("e", "f : [x ~xs] ?\n\tx > 5 : x\n\txs\n"), ("g", "f : [~xs] ? xs ' 1~\n"), ("h", "f : x ? x x\n")]
ARG = {"e": ["(7 4)", "(3 4)", "(3 4 6)", "3"], "g": ["(7 4)", "(3 4 6)", "3"]}; SC = ["1", "vn", "(vn > 9)", "(vn > 2)"]
def rows():
    for fn, src in FN:
        for row in ("F", "SF", "FS", "SFS", "FF", "SSF", "FSS", "SFF"):
            for its in itertools.product(*[SC if c == "S" else ["(f %s)" % a for a in ARG.get(fn, ["7", "3", "1"])] for c in row]):
                for u, form in USE[:2] + [USE[i] for i in (4, 9, 12, 17, 21, 22, 23, 26, 28, 29)]: yield "%s_%s_%s" % (fn, " ".join(its), u), "vn : 4\n" + src + "\n" + form.replace("%s", " ".join(its))
def commas():
    """数か器を答える呼びを `,` の辺に置く積: 辺がどれも数なら平らな器、1 つでも器なら入れ子"""
    for fn, src in FN + [("k", "f : x ? x (x > 5)\n")]:
        for row in ("FS", "SF", "FF", "SFS"):
            for its in itertools.product(*[["1", "vn"] if c == "S" else ["(f %s)" % a for a in ARG.get(fn, ["7", "3", "(@0x10000)"])] for c in row]):
                for form in ("%s", "((%s) ' 0) + 1", "((%s) ' -1) + 1", "||%s||", "h : y ? %s\nh 1", "h : y ? (%s) ' 0\n(h 1) + 1"): yield "%s %s %s" % (fn, " , ".join(its), form), (M if "@" in "".join(its) else "") + "vn : 4\n" + src + "\n" + form.replace("%s", " , ".join(its))
BOX = [("字面", "", "vs : 4 5 6\n", "vs"), ("読み", M, "a : @0x10000\n", "(9 a 7)"), ("呼び", "", "f : x ? 9 x 7\n", "(f 3)"), ("入れ子", "", "vs : (4 5) , (6 7)\n", "vs"), ("入れ子の読み", M, "a : @0x10000\n", "((9 a) , (a 5 7))"), ("数と器", "", "vs : 3 , (4 5)\n", "vs")]
CUT = ["~0", "~1", "~2", "~(-1)", "[0 ~ 0]", "[1 ~ 1]", "1~", "0", "1", "2"]
def cuts():
    """1 つだけの切り出し `xs ' ~k`(`xs ' [k ~ k]` と同じ、長さ 1 の器)・範囲の切り出し・位置の鍵を、いろいろな器と使い方で"""
    for (n, m, d, b), k in itertools.product(BOX, CUT):
        for u, form in USE[:2] + [USE[i] for i in (4, 9, 12, 17, 21, 22, 23, 26, 28, 29)] + [("引く 1", "(%s) ' 1"), ("0 番に足す", "((%s) ' 0) + 1")]: yield "%s ' %s %s" % (n, k, u), m + d + form.replace("%s", b + " ' " + k)
RF = {"k": "k : [~r] ? r\n", "j": "j : [~ys] ? k ys\n", "t": "t : [a ~r] ? r\n", "d": "d : a [~r] ? r\n", "c": "c : [~r] ? r ' 0~\n", "o": "o : [~r] ? r ' ~0\n", "l": "l : [~r] ? ||r|| r\n", "e": "e : [~r] ? r ' 0\n"}
SIDE = [("辺", "(8 , 9) , (%s) , 5"), ("辺 2 つ", "(%s) , (8 , 9)"), ("辺を引く", "((8 , 9) , (%s) , 5) ' 1"), ("数の辺", "(%s) , 8")]
def rests():
    """残りの口 `[~r]` が受けた物を返す関数の、呼びの重ね(`k (k 3)`): 1 つでも器のまま"""
    for d in (1, 2, 3):
        for fs in itertools.product(RF, repeat=d):
            for a, (u, form), w in itertools.product(["3", "(@0x10000)", "3 4", "(@0x10000) 5", "(3 4 5)", "x"], USE[:2] + [USE[i] for i in (4, 9, 12, 17, 21, 22, 23)] + SIDE, (0, 1)):
                e = a
                for f in fs: e = "%s %s" % (f, "(%s)" % e if e != a else a) if f != "d" else "d 9 %s" % ("(%s)" % e if e != a else a)
                if w and "\n" in form: continue
                s = form.replace("%s", e); s = "u : x ? %s\nu 7" % s if w or "x" in a.replace("0x", "") else s
                if "k :" in form and "k" in fs + ("k",) * ("j" in fs): continue
                need = [f for f in RF if f in fs or f == "k" and "j" in fs]; yield "%s %s %s %d" % ("".join(fs), a, u, w), (M if "@" in a else "") + "".join(RF[f] for f in need) + s
PF = "add : a b ? a * 10 + b\nlt : a b ? a < b\ng : x ? x + 1\ncb : [b c] a ? a * 100 + b * 10 + c\n"; PI = ["x", "5", "(x > 5)", "(6 % (x - 3))", "(x = 3)", "(3 < 2)"]
def pours():
    """器の項を口へ配る呼びで、項が消えうる物: 余りが全部消えれば答えそのもの(`add 7 (x (x > 5))` は 73)、答えが消えて余りが 1 つ残れば器(`lt x (5 x)` は [6])"""
    for f, n, br in itertools.product(["g", "add 7", "add", "lt x", "lt", "cb"], (2, 3), ("(%s)", "[%s]", "(%s ,)")):
        for its in itertools.product(PI, repeat=n):
            arg = br.replace(" ,", "") % (" , " if "," in br else " ").join(its)
            for a, form in itertools.product((3, 6), ("%s", "(%s) + 1", "1 (%s)")): yield "%s %s %d %s" % (f, arg, a, form), PF + "u : x ? " + form % (f + " " + arg) + "\nu %d" % a
def table(ps, k, seed, cap, nm):
    ps = list(ps); ps = random.Random(seed).sample(ps, k) if k and k < len(ps) else ps; bad = cut = 0
    for n, s in ps:
        s = s if s.endswith("\n") else s + "\n"
        try: c = T.comp(s)
        except Exception as e: c = "壊れ %r" % e
        if c.startswith("断り") or c == "罠": cut += 1; continue
        w = T.interp(s)
        if T.norm(w) != T.norm(c): bad += 1; print("NG  ", n, "処理系", w, "/ コンパイラ", c, "\n" + s)
    print("%s: %d 件(出せない %d、違い %d)" % (nm, len(ps), cut, bad))
    if cut > cap * len(ps): bad += 1; print("NG   断りが多すぎる")
    return bad
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "関数", "並び", "積", "切る", "残り", "配る"]; ns = [int(a) for a in argv if a.isdigit()]; k, seed = (ns + [700, 1][len(ns):])[:2]; bad = 0
    if "例" in what:
        for s, want in CASES:
            w, c = T.interp(s + "\n"), T.comp(s + "\n")
            if w != want or c != want: bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, s))
        print("例: %d 件" % len(CASES))
    if "関数" in what: bad += table(funcs(), k, seed, .22, "関数")
    if "並び" in what: bad += table(rows(), k, seed, .14, "並び")
    if "積" in what: bad += table(commas(), k, seed, .7, "積")
    if "切る" in what: bad += table(cuts(), k, seed, .5, "切る")
    if "残り" in what: bad += table(rests(), k, seed, .5, "残り")
    if "配る" in what: bad += table(pours(), k, seed, .2, "配る")
    print("全部 ok" if not bad else "違い %d 件" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
