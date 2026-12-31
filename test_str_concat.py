#!/usr/bin/env python3
"""test_str_concat.py — 文字列を組み立てる関数の答え・実引数を、続けて連結する形の試験。

ここで見る事(どれもコンパイラが、違う文字か `!_` を出していた):
  1. 字面の文字列や、もらった文字列をそのまま返す枝のある関数の答えの連結 `` `<` (nm x) `>` ``(答えを写さずに、長さだけ進めていた)
  2. 組み立てる枝より長い文字列を返す枝(置き場の長さに数えていなかった)
  3. 文字列・数の混ざる連結を実引数に置く形 ``st (x `cm`)``(文字列も数も長さ 1 と数えていた)
  4. 文字列の累積 ``ac (n - 1) (s `*`)``(前は「読めません」で断っていた)
  5. 連結の乱数の源
処理系の答えと、機械語を emu_cpu で走らせた答えを比べる(--strict)。
python test_str_concat.py [件数] [種]"""
import collections, random, re, sys
import test_flow_items as F, test_slots as T
M = "0x10000 # %d\n"; bad = 0
H = {"st": "[~v] ? `<` v `>`", "jn": "[a] [b] ? a `, ` b", "tw": "[~v] ? v v", "id": "[~v] ? v", "ln": "[~v] ? ||v||", "un": "n ? n `cm`",
     "nm": "n ?\n\tn = 1 : `one`\n\tn = 3 : `three`\n\tn > 5 : `n=` n\n\t`many ` n\n", "sg": "n ?\n\tn < 0 : `minus`\n\tn = 0 : `zero`\n\t`plus`\n", "ch": "n ?\n\tn > 2 : \\a\n\t\\b\n", "mx": "n c ?\n\tn > 2 : c `y`\n\t`a long one`\n",
     "pk": "n [~s] ?\n\tn > 2 : s\n\ts `!` n\n", "pl": "n [~s] ?\n\tn > 2 : s `!` n\n\ts\n", "sh": "n [~s] ?\n\tn > 5 : (s ' 0) `b`\n\ts\n",
     "ac": "n [~s] ?\n\tn < 1 : s\n\tac (n - 1) (s `*`)\n", "ad": "n c [~s] ?\n\tn < 1 : `[` s\n\tn = 2 : ad (n - 1) c (s `--`)\n\tad (n - 1) c (s c)\n"}
def words(t): return re.findall(r"(?<!\\)\b[a-z][a-z0-9]*", re.sub(r"`[^`]*`|\\.", "", t))
def src(body, call, x=3):
    """p の本体が body の源。x は走らせる時に読む数"""
    need = []
    def add(z):
        if z in H and z not in need: need.append(z); [add(y) for y in words(H[z])]
    for z in words(body): add(z)
    return M % x + "".join("%s : %s\n%s" % (z, H[z], "" if "\n" not in H[z] else "\n") for z in H if z in need) + "p : x [~s] ?%s\n%s" % (body if body[0] == "\n" else " " + body, call)
def both(s, want=None, may=False):
    """may: 断ってもよい"""
    global bad
    w, g = F.run(T.interp, s + "\n"), F.run(T.comp, s + "\n")
    if want is not None and T.norm(w) != T.norm(want): bad += 1; print("NG   処理系の答え %s は %s のはず\n%s" % (w, want, s))
    if w.startswith("断り"): return "処"
    if g.startswith("断り") and may: return "断"
    if T.norm(w) != T.norm(g): bad += 1; print("NG   処理系 %s / コンパイラ %s\n%s" % (w, g, s)); return "違"
    return "同"
CASES = [      # (本体, x, 答え, 断ってもよいか)。呼びは p (@0x10000) `hello`
    ("`<` (nm x) `>`", 3, "`<three>`"), ("`<` (nm x) `>`", 6, "`<n=6>`"), ("`<` (nm x) `>`", 2, "`<many 2>`"), ("(nm x) `, ` (nm (x + 1)) `, ` (nm (x - 2))", 3, "`three, many 4, one`"), ("(nm x) (x + 1) s", 3, "`three4hello`"),
    ("`<` (mx x \\k) `>`", 2, "`<a long one>`"), ("`<` (mx x \\k) `>`", 3, "`<ky>`"), ("(mx x \\k) (mx x \\k)", 2, "`a long onea long one`"), ("(mx x \\k) (x + 1)", 2, "`a long one3`"), ("`<` (sg (x - 3)) `>`", 3, "`<zero>`"),
    ("`<` (sh x s) `>`", 3, "`<hello>`"), ("`<` (sh x s) `>`", 6, "`<hb>`"), ("(sh x s) (sh x s)", 3, "`hellohello`", True), ("(pl x s) `|` (pl 3 s)", 2, "`hello|hello!3`", True), ("(pk 2 s) `|` (pk x s)", 3, "`hello!2|hello`", True),
    ("st (x `cm`)", 3, "`<3cm>`"), ("st (`w=` x ` h=` (x * 1000000))", 3, "`<w=3 h=3000000>`"), ("st (s x)", 3, "`<hello3>`"), ("st (st (s x))", 3, "`<<hello3>>`"), ("(st (s x)) (st (x s))", 3, "`<hello3><3hello>`"), ("st (s s s)", 3, "`<hellohellohello>`"),
    ("(un x) `, ` (un (x * 100))", 3, "`3cm, 300cm`"), ("ln (s x s)", 3, "11"), ("tw (x s)", 3, "`3hello3hello`"), ("st (nm x)", 3, "`<three>`"), ("st (`(` (nm x) `)` (x + 1))", 3, "`<(three)4>`"), ("\n\tx > 5 : st (s x)\n\tst (`q` s s)\n", 3, "`<qhellohello>`"), ("\n\tx > 2 : `<` (nm x) `>`\n\ts\n", 3, "`<three>`"),
    ("ac x s", 3, "`hello***`"), ("st (ac x s)", 3, "`<hello***>`"), ("(ac x s) `|` (ac (x - 1) `c`)", 3, "`hello***|c**`"), ("ac (x - 3) s", 3, "`hello`"), ("ad x \\z s", 3, "`[helloz--z`"), ("ac (x * 20) s", 3, "`hello%s`" % ("*" * 60)), ("`(` (ad x \\z (~s)) `)`", 4, None)]
MORE = [      # 源そのまま
    ("p : s ?\n\t||s|| > 1 : s\n\t`zz`\n\np `j5k`", "`zz5k`"), ("qst : `ab`\ncb : a [~q] ? q a\nhd : a b ? a\np : [z ~r] ? cb (hd z z \\a r)\np \\j 5 \\k", "`a5kj`"), ("cb : a [~q] ? q a\nhd : a b ? a\nqst : `ab`\np : [z ~r] ? cb (hd z z~ \\a r) r\np \\j 5 \\k", "`a5k5kj`"),
    (M % 7 + "p : x ?\n\tx > 5 : (p (x - 1)) `c`\n\t`zz`\n\nq : x ? `<` (p x) `>`\nq (@0x10000)", "`<zzcc>`"), (M % 3 + "g : n c [~s] ?\n\tn < 1 : s\n\tg (n - 1) c (s c)\n\nst : [~v] ? `<` v `>`\nst (g (@0x10000) \\z `ab`)", "`<abzzz>`"),
    (M % 3 + "g : n [~s] ?\n\tn < 1 : `done ` s\n\tg (n - 1) (s `-=`)\n\ng (@0x10000) `ab`", "`done ab-=-=-=`")]
def table(n, seed):
    rd = random.Random(seed); num = lambda: rd.choice(["x", "x", "1", "3", "(x + 1)", "(x - 3)", "(x * 7)", "9"]); lit = lambda: "`" + rd.choice(["ab", "c", "hello", " ", "w=", "-", "xyz"]) + "`"
    def S(d):                                                 # 文字列の 1 項
        r = rd.random()
        if d <= 0 or r < .22: return rd.choice([lit(), "s", "s"])
        if r < .40: return "(%s %s)" % (rd.choice(["nm", "nm", "sg", "un"]), num())
        if r < .58: return "(%s (%s))" % (rd.choice(["st", "st", "id", "tw"]), C(d - 1))
        if r < .66: return "(jn (%s) (%s))" % (C(d - 1), C(d - 1))
        if r < .76: return "(%s %s (%s))" % (rd.choice(["pk", "pl", "ac"]), rd.choice(["x", "1", "2", "3"]), C(d - 1))
        if r < .82: return "(ad %s \\z (%s))" % (rd.choice("123"), C(d - 1))
        return "(mx %s \\k)" % num() if r < .88 else "((%s > %s) & %s | %s)" % (num(), rd.choice("125"), lit(), lit())
    def C(d):                                                 # 連結
        its = [S(d) for _ in range(rd.choice([1, 2, 2, 3, 3]))]
        for _ in range(rd.choice([0, 0, 1, 1])): its.insert(rd.randrange(len(its) + 1), rd.choice([num(), "\\q", "(ch %s)" % num(), "(ln s)"]))
        return " ".join(its)
    for _ in range(n):
        b = C(2)
        if rd.random() < .4: b = "\n\tx > %s : %s\n\t%s\n" % (rd.choice("1246"), b, C(1))
        yield src(b, "p %s %s" % (rd.choice(["(@0x10000)", "(@0x10000)", "3"]), lit()), rd.randrange(1, 8))
def main(argv):
    n, seed = ([int(a) for a in argv] + [120, 1][len(argv):])[:2]
    for b, x, want, *may in CASES: both(src(b, "p (@0x10000) `hello`", x), want, may=want is None or bool(may))
    for s, want in MORE: both(s, want)
    print("例: %d 件" % (len(CASES) + len(MORE))); c = collections.Counter(both(s, may=True) for s in table(n, seed)); print("乱数: %s" % dict(c))
    global bad
    if c["断"] > .8 * n: bad += 1; print("NG   断る形が多すぎます")
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
