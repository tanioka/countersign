#!/usr/bin/env python3
"""test_write_order.py — 並びの中の書き込みとメモリの読みは、機械語でも、インタープリタと同じ順に起きて、消えない
【仕様】行は左から 2 つずつ畳む(value_spec V3)。長さの見えない器を決まった口 2 つ以上へ渡す適用は、後ろの項ごと `!_`(R143)。項の中の書き込みを、いつするかの決まりは無い(OPEN_QUESTIONS.md の W11)
【実装】項は書いた順に計算し、口の埋まった関数は、次の項を計算する前に走る。答えが `!_` になる呼びでも、実引数の書き込みは起きる。決められない形は、断る(違う答えや、違う番地の中身は出さない)
- 例: 答えと、走らせた後の番地の中身を名指しした例。機械語 = インタープリタ = 書いた値(断りは不可)
- 開: 呼びの所で本体を書き開く出し方。「例」と一緒に走らせる
- 断: まだ出せない形。違う値を出さずに断る(出せるようになれば、書いた値であること)
- 乱: 書く関数・読む関数・口の数の違う関数・器・比べを、種を決めて組んだ式。答えと番地の中身を比べる
使い方: python3 test_write_order.py [例|断|乱 [件数] [種]] …"""
import multiprocessing as mp, os, random, re, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import test_slots as T
from test_mixed_values import same                              # 長さ 1 の器 `[x]` と x は、見せ方の違いとして通す
D = {"wa": "wa : v ? (0x10008 # v) & (v + 1)", "wb": "wb : v ? (0x10010 # v) & (v * 2)", "wv": "wv : v ? (0x10018 # v) & (v > 9)", "w2": "w2 : a b ? (0x10010 # a) & (a + b)", "wr": "wr : a [~r] ? (0x10010 # a) & (a + ||r||)",
     "wd": "wd :\n\t\ta\n\t\tb : a + 1\n\t? (0x10010 # a) & (a * 10 + b)\n", "rb": "rb : v ? (@0x10010) + v", "rg": "rg : v ? (@0x10010) > v",
     "ct": "ct : v ? (0x10010 # (@0x10010) + v) & v", "cg": "cg : v ? (0x10010 # (@0x10010) + v) & (v > 3)", "ap": "ap : f v ? @f v (wb 2)", "aq": "aq : f v ? @f v (rb 2)",
     "inc": "inc : v ? v + 1", "add": "add : a b ? a + b", "a3": "a3 : a b c ? a * 100 + b * 10 + c", "k2": "k2 : a b ? a", "one": "one : n ? n", "gt": "gt : n ?\n\tn > 5 : n\n", "tw": "tw : n ? n (n + 1)", "db": "db : v ? [* 2,] v", "pk": "pk : v ? [> 3,] v",
     "tl": "tl : [a ~r] ? r", "hd": "hd : [a ~r] ? a", "id": "id : [~v] ? v", "ln": "ln : [~v] ? ||v||", "sm": "sm : [~v] ? [+] v", "g3": "g3 : a [b ~r] ? a + b", "l3": "l3 : p [~r] ? ||r||", "fo": "fo :\n\t\ta\n\t\tb : a + 1\n\t? a * 10 + b\n",
     "mk": "mk : a b ? [\n\tx : a\n\ty : b\n]", "vs": "vs : 4 5 6"}
CELLS = "(@0x10008) (@0x10010) (@0x10018)"                      # wa・wb・wv の書く番地
def close(src):
    """使う定義だけを、呼ばれる物から先に並べる"""
    need, work = set(), [src]
    while work:
        for w in re.findall(r"[a-z]\w*", work.pop()):
            if w in D and w not in need: need.add(w); work.append(D[w])
    return "\n".join(D[w] for w in D if w in need)
def prog(e, last, x=5): return "0x10000 # %d\n0x10008 # 0\n0x10010 # 0\n0x10018 # 0\n%s\nu : x ? %s\n%s\n" % (x, close(e), e, last)
CASE = [# 答えが `!_` の呼びの、実引数の書き込み(R143 の呼び・口の開いたまま残る呼び・長さ・論理の左)
        ("add (tw (wb x)) 3", "!_", "[0 5 0]"), ("1 (add (tw (wb x)) 3) 4", "[1 4]", "[0 5 0]"), ("add (tw (wb x)) (wa 3)", "!_", "[3 5 0]"), ("a3 1 (tw (wb x)) (wa 3)", "!_", "[3 5 0]"), ("add (tw (wb (wa 3))) (wb 7)", "!_", "[3 7 0]"),
        ("(add (tw (wb x)) 3) + 1", "1", "[0 5 0]"), ("(add (tw (wb x)) 3) | (wa 7)", "8", "[7 5 0]"), ("||add (tw (wb x)) 3||", "0", "[0 5 0]"), ("add (add (tw (wb x)) 3) 5", "!_", "[0 5 0]"), ("add (add (tw (wb x)) 3) 5 6", "11", "[0 5 0]"),
        ("add (wb x)", "!_", "[0 5 0]"), ("add (wb (x > 3))", "!_", "[0 5 0]"), ("add (wb (x > 9))", "!_", "[0 0 0]"), ("1 (add (wb x)) 3", "[1 13]", "[0 5 0]"), ("(wb x) & (3 < 2)", "!_", "[0 5 0]"), ("(3 < 2) & (wb x)", "!_", "[0 0 0]"), ("7 | (wb x)", "7", "[0 0 0]"),
        # 口の埋まった関数は、次の項を計算する前に走る
        ("wb 1 (wb 2)", "[2 4]", "[0 2 0]"), ("wb 1 (wb 2) (wb 3)", "[2 4 6]", "[0 3 0]"), ("wb 1 (@0x10010)", "[2 1]", "[0 1 0]"), ("wb 3 (1 + @0x10010)", "[6 4]", "[0 3 0]"), ("rb 0 (wb 3)", "[0 6]", "[0 3 0]"), ("wb 1 (wb 2 (wb 3))", "[2 4 6]", "[0 3 0]"),
        ("rb (wb 3) (wb 4)", "[9 8]", "[0 4 0]"), ("w2 1 2 (wb 3)", "[3 6]", "[0 3 0]"), ("wd 1 2 (wb 3)", "[12 6]", "[0 3 0]"), ("wd 1 (wb 3)", "16", "[0 1 0]"), ("wr 1 (wb 3)", "2", "[0 1 0]"), ("1 (wb 2 (rb 3)) 4", "[1 4 5 4]", "[0 2 0]"), ("inc (wb 1 (rb 2))", "[3 3]", "[0 1 0]"),
        ("||wb 1 (wb 2)||", "2", "[0 2 0]"), ("(wb 1 (wb 2)) ' 1", "4", "[0 2 0]"), ("sm (wb 1 (wb 2))", "6", "[0 2 0]"), ("[wb] 1 (wb 2)", "[2 4]", "[0 2 0]"), ("[v ? (0x10010 # v) & v] 1 (wb 2)", "[1 4]", "[0 2 0]"), ("a3 (1 wb 2 (wb 3))", "146", "[0 3 0]"),
        ("wb 1 inc (rb 2)", "[2 4]", "[0 1 0]"), ("rb 1 inc (wb 2)", "[1 5]", "[0 2 0]"), ("inc 1 wb 2 (wb 3)", "[2 4 6]", "[0 3 0]"), ("inc 1 rb 2 (wb 3)", "[2 2 6]", "[0 3 0]"), ("1 wb 2 (wb 3)", "[1 4 6]", "[0 3 0]"), ("wb 1 wb (wb 2)", "[2 8]", "[0 4 0]"),
        ("wb inc 1 (rb 2)", "[3 3]", "[0 1 0]"), ("add 1 wb 2 (rb 3)", "[6 6]", "[0 3 0]"), ("(wb inc) 1 (wb 2)", "[3 4]", "[0 2 0]"), ("(w2 x) 2 (rb 3)", "[7 8]", "[0 5 0]"), ("(one wb) 1 (rb 3)", "[2 4]", "[0 1 0]"),
        ("ap $wb 1", "[2 4]", "[0 2 0]"), ("aq $wb 1", "[2 3]", "[0 1 0]"), ("ap $rb 1", "[1 4]", "[0 2 0]"), ("aq $inc 1", "[2 2]", "[0 0 0]"),
        # 消えうる項・器・流れ・文字がある行
        ("wb (x > 9) (rb 1) (rb 2)", "[2 3]", "[0 1 0]"), ("wb (x > 3) (rb 1) (rb 2)", "[10 6 7]", "[0 5 0]"), ("wb (x > 9) (wb 3)", "12", "[0 6 0]"), ("w2 (x > 9) 1 (wb 3)", "7", "[0 1 0]"), ("(wb (x > 9)) (tl (x 3)) (wb 1)", "[6 2]", "[0 1 0]"), ("wb 1 (rg 0)", "[2 1]", "[0 1 0]"),
        ("wb 1 (gt (wb 2)) (wb 3)", "[2 6]", "[0 3 0]"), ("w2 vs (wb 4)", "[9 6 8]", "[0 4 0]"), ("w2 vs (rb 4)", "[9 6 8]", "[0 4 0]"), ("wb 1 (tw (rb 3))", "[2 4 5]", "[0 1 0]"), ("wb (tw x) (rb 2)", "[10 6 7]", "[0 5 0]"), ("wb 1 vs (rb 3)", "[2 4 5 6 4]", "[0 1 0]"),
        ("wb (x 3)~ (rb 1)", "[10 3 6]", "[0 5 0]"), ("wb (tl x)~ 1 (rb 2)", "[2 3]", "[0 1 0]"), ("wb 1 \\a (rb 2)", "`2a3`", "[0 1 0]"), ("[wb,] 1 (rb 2)", "[2 4]", "[0 2 0]"), ("1 wb (pk x) (rb 2)", "[1 10 7]", "[0 5 0]"),
        # 論理の右は、左で決まれば走らない
        ("add ((x > 3) | (wb x))", "!_", "[0 0 0]"), ("add ((x > 9) | (wb (x > 3)))", "!_", "[0 5 0]"), ("add ((x > 9) & (wb (x > 3)))", "!_", "[0 0 0]"), ("inc ((one x) (sm ((x > 3) | (wb (x > 3)))))", "[6 5]", "[0 0 0]"), ("tw (ln ((x + 1) & (wb (x > 3))))", "[1 2]", "[0 5 0]"),
        # 書いた数だけ走る(ct・cg は、呼ぶたびに番地の値へ足す)
        ("1 (id (ct x))", "[1 5]", "[0 5 0]"), ("1 (id (cg 1)) 2", "[1 2]", "[0 1 0]"), ("1 ((tw (ct x)) ' 1~)", "[1 6]", "[0 5 0]"), ("(@0x10010) (id (ct x))", "[0 5]", "[0 5 0]"), ("1 (id ((rg 1) | (wb (x + 1))))", "[1 12]", "[0 6 0]"), ("(ct 1) (pk (ct x)) (cg 7)", "[1 5 7]", "[0 13 0]"),
        ("add (tw (ct x)) (ct 1)", "!_", "[0 6 0]"), ("1 (add (tw (ct x)) 3) (ct 1)", "[1 1]", "[0 6 0]"), ("(cg x) (cg 1) (cg 7)", "[5 7]", "[0 13 0]"), ("ct 1 (ct 2) (ct 3)", "[1 2 3]", "[0 6 0]"), ("sm (ct x) (cg 1)", "5", "[0 6 0]"),
        # 消えた実引数の後ろの項が、前の口へ詰まる(計算は 1 度だけ)
        ("g3 (wv x) 3 4", "7", "[0 0 5]"), ("l3 (wv x) 3 4", "1", "[0 0 5]"), ("l3 (rg (wb x)) (tw 3)", "1", "[0 5 0]"), ("fo (wv x) 3", "34", "[0 0 5]"), ("g3 (cg x) 3 4", "8", "[0 5 0]"), ("g3 (cg 1) 3 4", "7", "[0 1 0]"), ("1 (l3 (cg 1) 3 4) 5", "[1 1 5]", "[0 1 0]"), ("1 (l3 (wv x) 3) 4", "[1 1]", "[0 0 5]"),
        # いつも空の器を答える、書き込みのある実引数と、最後の口に着く `!_`
        ("l3 (tl (wb x)) x 3", "1", "[0 5 0]"), ("g3 (tl (wb x)) x 3", "8", "[0 5 0]"), ("add (tl (wb x)) x 3", "8", "[0 5 0]"), ("l3 (tl (wb x)) (rb x) 3", "1", "[0 5 0]"), ("l3 (rb x) (tl (wb x)) 3", "1", "[0 5 0]"), ("l3 (pk (wb 1)) x (sm (tl (db x)))", "0", "[0 1 0]"),
        ("l3 (tl ((wv 3) (wb x))) x (sm (tl (db x)))", "0", "[0 5 3]"), ("1 (add (tl (wb x)) x) 3", "[1 8]", "[0 5 0]"),
        # 先に計算して捨てる項を幾つも重ねても、残る値が器であることが、比べの項で分かる(要素 1 つの器と数の比べは `!_`)
        ("(fo (1 + (ct x)) (id x (wb x)) (pk 11)) > 3", "!_", "[0 5 0]"), ("((wb x) & ((wa x) & (pk 11))) > 3", "!_", "[5 5 0]"), ("((x > 3) & ((x > 4) & (pk 11))) > 3", "!_", "[0 0 0]"), ("((x > 3) & ((x > 4) & (pk 11))) + 1", "!_", "[0 0 0]"),
        # `,` の行へ撒く呼びは、数える時と写す時の 2 度走らせない。その前後の読みと書き込みも、書いた順
        ("(1 2 (tw (ct 1))) , 3", "[[1 2 1 2] [3]]", "[0 1 0]"), ("((@0x10010) 2 (tw (ct 1))) , (@0x10010)", "[[0 2 1 2] [1]]", "[0 1 0]"), ("(add vs (id (@0x10010) (wb (x + 1)))) , (wb 3)", "[[9 6 0 12] [6]]", "[0 3 0]"),
        # 長さの中の並びは、関数に包んでから数える。包んだ関数の中の書き込みも、答えが `!_` の呼びに残る
        ("a3 1 (add 1) ||(1 (wb (x > 3)))||", "!_", "[0 5 0]"), ("add (tw x) ||(1 (wb (x > 3)))||", "!_", "[0 5 0]"), ("add 1 ||(1 (wb (x > 3)))|| (rb 1)", "[3 6]", "[0 5 0]"),
        # 余りのある呼びの、先に計算して預ける実引数: その前の読みと書き込みも、書いた順に計算する
        ("a3 (@0x10010) (ct (rb 3)) 6 7", "[36 7]", "[0 3 0]"), ("a3 (@0x10010) (ct (rb 3)) (rb (x + 1)) (@0x10010)", "[39 3]", "[0 3 0]"), ("a3 (wb 1) (ct (rb 3)) 6 7", "[246 7]", "[0 5 0]"), ("a3 (wb 1) (rb (rb 3)) 6 7", "[256 7]", "[0 1 0]"), ("a3 (@0x10010) (ct x) (rb 6) 7", "[61 7]", "[0 5 0]"),
        # 括った呼びを並べた行・演算子の両側・全部が実引数の呼び
        ("(wb 1) (wb 2)", "[2 4]", "[0 2 0]"), ("(wb 1) (rb 3)", "[2 4]", "[0 1 0]"), ("(wb 1) + (@0x10010)", "3", "[0 1 0]"), ("(@0x10010) + (wb 2)", "4", "[0 2 0]"), ("add (wb 1) (rb 3)", "6", "[0 1 0]"), ("add 1 (wb 2) (rb 3)", "[5 5]", "[0 2 0]"), ("(wb 1) , (rb 2)", "[2 3]", "[0 1 0]")]
STOP = [("(x > 9) w2 (x 3) sm", "8", "[0 5 0]"),
        # 消えうる項や、長さが走らせる時に決まる器が、関数の後ろに来る行・構造体を並べた行・外の仮引数を見る、その場の関数
        ("wb (pk x) (rb 2)", "[10 7]", "[0 5 0]"), ("w2 (x (pk x)) (rb 2)", "[10 7]", "[0 5 0]"), ("rb (pk x) (wb 2)", "[5 4]", "[0 2 0]"), ("[v ? (0x10010 # v) & (v + x)] 1 (wb 2)", "[6 4]", "[0 2 0]"),
        ("wb 1 inc (gt (rb 2)) 3", "[2 4]", "[0 1 0]"), ("wb 1 (mk 1 (wb 2))", "[2 [x: 1, y: 4]]", "[0 2 0]"),
        # 関数を受けて、そのまま返す呼びの後ろに、項が続く行
        ("(one (wv (gt 3))) 12", "12", "[0 0 12]"), ("(id (inc (gt 3))) 3", "4", "[0 0 0]"), ("(id (gt (gt 3))) 3", "!_", "[0 0 0]"), ("ln (k2 2 (gt (wv 1)))", "!_", "[0 0 1]"), ("l3 (wv x) x (gt 3)", "0", "[0 0 5]")]
# (本体, 呼ぶ行, はずの答え): 呼びの所で本体を書き開く出し方(出せない形の後の段)で、実引数のメモリの読み `(@p)` を本体へ移しても、意味と順が変わらない。変わるなら、断る
OPEN = [("(x > 9) w2 (x 3)", "u (@0x10000)\n(@0x10010) (@0x10018)", "[5 0]"), ("1 w2 (x 3)", "u (@0x10000)\n(@0x10010) (@0x10018)", "[5 0]"), ("(x > 9) add (x 3)", "(u (@0x10000)) , 5", "[8 5]"),      # `((@p) 3)` は、書いた `(x 3)` と違って、長さの見えない器(R143)
        ("[1 2] ^ ((wb 7) - 12 + x)", "u (@0x10010)", "[[1 2] [1 2]]"), ("x (wb 7) x", "1 (u (@0x10010)) 5", "[1 0 14 0 5]")]      # 書いた後の番地を読まない
# ---- 乱数の式
def expr(r):
    def num(d):
        """数を答えるつもりの式"""
        k = r.randrange(100)
        if d <= 0 or k < 15: return r.choice(("x", "x", "1", "3", "(x + 1)", "(x > 9)", "(x > 3)"))
        if k < 30: return r.choice(("(@0x10010)", "(rb %s)", "(rb %s)", "(rg %s)")).replace("%s", num(d - 2))
        if k < 50: return "(%s %s)" % (r.choice(("wa", "wb", "wb", "wv", "ct", "cg")), num(d - 2))
        if k < 62: return "(%s %s)" % (r.choice(("inc", "gt", "one")), num(d - 1))
        if k < 70: return "(%s %s %s)" % (r.choice(("add", "k2", "a3")), num(d - 1), num(d - 1))
        if k < 76: return "(%s %s)" % (r.choice(("ln", "hd", "sm")), box(d - 1))
        if k < 96: return "(%s %s %s)" % (num(d - 1), r.choice(("+", "*", "-", ">", "<", "&", "|")), num(d - 1))
        return "||%s||" % box(d - 1)
    def box(d):
        k = r.randrange(100)
        if d <= 0 or k < 15: return r.choice(("vs", "(tw x)", "(x 3)", "(x (x > 9))"))
        if k < 55: return "(%s %s)" % (r.choice(("tw", "db", "pk")), num(d - 1))
        if k < 70: return "(%s %s %s)" % (r.choice(("tl", "id")), num(d - 1), num(d - 1))
        return "(%s %s)" % (num(d - 1), num(d - 1)) if k < 88 else "(tl %s)" % box(d - 1)
    def item(d): return num(d) if r.random() < .6 else box(d)
    k = r.randrange(10)
    if k < 5: return " ".join(r.choice(("wb", "wb", "rb", "inc", "add", "w2", "wv", "gt", "wd", "wr", "rg", "sm", "ct")) if r.random() < .45 else item(2) for _ in range(r.choice((2, 3, 3, 4, 5))))      # 関数の混じる行
    f = r.choice(("add", "a3", "k2", "hd", "g3", "l3", "fo", "inc", "ln", "sm", "id", "tl", "gt", "one")); c = "(%s)" % " ".join([f] + [item(3) for _ in range(max(1, {"add": 2, "a3": 3, "k2": 2, "hd": 2, "g3": 2, "l3": 2, "fo": 2}.get(f, 1) + r.choice((-1, 0, 0, 1))))])
    return c[1:-1] if k < 7 else "%s %s %s" % (num(1), c, num(2)) if k < 8 else "%s %s %s" % (c, r.choice(("+", "|", "&", ">")), num(2)) if k < 9 else r.choice(("||%s||", "%s , (wb 3)", "inc %s", "ln %s", "sm %s", "add 1 %s")) % c
def go(p):
    """(式, x, はずの答え, はずの番地の中身) → (式, x, 違いの文, 断ったか)"""
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp(); T.comp("1\n")      # 働き手ごとに別のフォルダ。番地の層を先に決めておく
    e, x, *want = p; alarm = getattr(T.signal, "alarm", lambda n: 0); out, no = [], False
    def halt(c): return c == "罠" or c.startswith(("断り", "sign: stopped"))
    for lasts, hope in zip((("u (@0x10000)",), ("||u (@0x10000)||\n" + CELLS, "u (@0x10000)\n" + CELLS)), want or (None, None)):      # 途中の行には、答えが器の呼びを置けないので、長さの行で走らせる
        alarm(60)
        try:
            for src in (prog(e, last, x) for last in lasts):
                w, c = T.interp(src), T.comp(src)
                if not halt(c): break
        except T.TO: out.append("時間切れ"); continue
        finally: alarm(0)
        stop = halt(c); no |= stop
        if hope is not None and T.norm(w) != T.norm(hope): out.append("はず %s / インタープリタ %s" % (hope, w[:80]))
        if not stop and not w.startswith("断り") and not same(w, c): out.append("インタープリタ %s / 機械語 %s" % (w[:80], c[:80]))
    return e, x, out, no
if __name__ == "__main__":
    args = sys.argv[1:]; nums = [int(a) for a in args if a.isdigit()]; what = [a for a in args if not a.isdigit()] or ["例", "断", "乱"]; n = nums[0] if nums else 300; bad = 0
    def some(k):
        if k != "乱": return [(e, 5, a, m) for e, a, m in (CASE if k == "例" else STOP)]
        r = random.Random("書き込みの順 %d" % (nums[1] if len(nums) > 1 else 1)); out = {}
        while len(out) < n:
            e = expr(r)
            if re.search(r"\b(w[abv2dr]|c[tg])\b", e) and len(e) < 110: out.setdefault(e, (e, r.choice((5, 5, 10, 1))))
        return list(out.values())
    if "例" in what:
        T.comp("1\n"); no = 0                                    # 番地の層を先に決めておく
        for e, last, hope in OPEN:
            src = "0x10000 # 5\n0x10010 # 0\n0x10018 # 0\n%s\nu : x ? %s\n%s\n" % (close(e), e, last); w, c = T.interp(src), T.comp(src); no += c.startswith("断り")
            if T.norm(w) != T.norm(hope) or not c.startswith("断り") and not same(hope, c): bad += 1; print("NG  %s の %s: はず %s / インタープリタ %s / 機械語 %s" % (e, last.replace("\n", "⏎"), hope, w, c[:80]))
        print("開: %d 件、出せない %d" % (len(OPEN), no))
    with mp.Pool(min(3, os.cpu_count() or 1), maxtasksperchild=60) as pool:
        for k in what:
            res = pool.map(go, some(k), chunksize=4); ng = [x for x in res if x[2] or k == "例" and x[3]]; bad += len(ng); no = sum(x[3] for x in res)
            for e, x, out, stop in ng: print("NG  %s(x は %d): %s" % (e, x, "。".join(out) or "断り"))
            if k == "乱" and no > .6 * len(res): bad += 1; print("NG  断る形・止まる形が多すぎます: %d / %d" % (no, len(res)))
            print("%s: %d 件、違い %d、出せない %d" % (k, len(res), len(ng), no))
    print("全部 ok" if not bad else "NG(%d)" % bad); sys.exit(bad > 0)
