#!/usr/bin/env python3
"""論理の演算子の辺に、値と丸ごとの関数が立つ形(V7: 値が残れば関数は消え、値が `!_` なら関数が残って、後ろの項を取る)。
`inc ((tw x) | inc)`・`((f x 6) ; inc) 3` のように、値の辺は関数の呼びの答え・器・`!_` になりうる物。値はメモリから読むので、コンパイラは前もって解けない。
- 例: 確かめた答え
- 深い: 辺の入れ子 18 段。辺を 2 度ずつ見ると、段ごとに手間が倍になって終わらない(1 本 20 秒まで)
- 表: 値の辺 × 演算子 × 関数の辺 × 置き場(3 本に 1 本は、いちばん外の式)。処理系(--strict)とコンパイラ(emu_cpu)の印字が同じか。コンパイラが断るのは数えるだけ
使い方: python3 test_side_fn.py [例|深い|表] [件数] [種]"""
import random, re, signal, sys
import test_slots as T
D = {"inc": "inc : v ? v + 1\n", "add": "add : a b ? a * 10 + b\n", "sub": "sub : a b ? a - b\n", "f": "f : v ? v > 10 & v\n", "g": "g : v ? v * 2\n", "k": "k : [~r] ? r\n", "tw": "tw : n ? n (n + 1)\n", "tl": "tl : [a ~r] ? r\n",
     "ev": "ev : n ?\n\tn > 5 : n (n + 1)\n\n", "p": "p : a [b] ? a + b\n", "a1": "a1 : add 1\n", "p1": "p1 : [+ 1]\n", "vs": "vs : 4 5 6\n", "ws": "ws : 7 8\n"}
def src(e, v, out=False):
    """式 e の x に v を渡す源。out: 関数の中でなく、いちばん外の式に書く(前もって解く段が違う)"""
    ws = set("".join(c if c.isalnum() else " " for c in e).split()); ws |= {"add"} if "a1" in ws else set(); ds = "0x10000 # %d\n" % v + "".join(D[z] for z in D if z in ws)
    return ds + (re.sub(r"\bx\b", "(@0x10000)", e) if out else "u : x ? %s\nu (@0x10000)" % e)
CASES = [(src(e, v), w) for e, v, w in [
    # 必ず残る器と、丸ごとの関数
    ("inc ((tw x) | inc)", 5, "[6, 6]"), ("inc (vs | inc)", 5, "[5, 5, 6]"), ("inc ((tl vs) | inc)", 5, "[6, 6]"), ("inc ((tl (tl vs)) | inc)", 5, "7"), ("inc (inc | (tw x))", 5, "[6, 6]"), ("inc ((tw x) ; inc)", 5, "[6, 6]"),
    # 口より多い項を持つ、`!_` になりうる呼び
    ("inc ((f x 6) | inc)", 5, "7"), ("inc ((f x 6) | inc)", 12, "[13, 6]"), ("((f x 6) | inc) 3", 5, "[6, 3]"), ("((f x) | inc) 3", 5, "4"), ("((f x) | inc) 3", 12, "[12, 3]"),
    # 空になりうる器
    ("inc ((k (f x)) | [inc])", 5, "__"), ("inc ((k (f x)) | [inc])", 12, "13"), ("inc ((tl (tl (tl vs))) | inc)", 5, "__"), ("||(tw x) | inc||", 5, "2"),
    # 関数の辺は、後ろに項があればそれを取る
    ("sub ((f x) | inc) 5 6", 5, "0"), ("sub ((f x) | inc) 5 6", 12, "[7, 6]"), ("(inc ((f x) | inc)) 5", 5, "7"), ("add 1 ((f x) | inc)", 5, "__"), ("add 1 ((f x) | inc)", 12, "22"), ("5 ((f x) | inc)", 5, "5"), ("((x x) & inc) 3", 5, "3"), ("[+ 1] ((f x) | inc)", 5, "__"), ("[+ 1] ((f x) | inc)", 12, "13"), ("||(f x) | inc||", 5, "__"), ("||(f x) | inc||", 12, "1"), ("add ((tl vs) | inc) 5", 5, "[56, 5]"), ("add (inc | (tw x)) 5", 1, "[12, 5]")]]
N = 18
DEEP = [("inc " + e, v, w) for z, v, w in [("(f x)", 5, "__"), ("(f x)", 12, "13"), ("(tw x)", 5, "[6, 6]"), ("x", 5, "6")] for e in ["(" * N + z + " | inc)" * N, ("(%s | " % z) * N + "inc" + ")" * N]] \
    + [("inc " + "(" * N + "x" + "".join(" | (add %d))" % i if i % 2 else " ; (f x))" for i in range(N)), 5, "6")]
V = ["x", "(f x)", "(x > 5)", "(6 / (x - 5))", "(tw x)", "(tl vs)", "(tl (tl vs))", "(tl (tl ws))", "vs", "(vs ' 1~)", "(f x 6)", "(f x 6 7)", "(g x 7)", "(k (f x))", "(k x)", "(ev x)", "(x x)", "(x , 2)", "(add 1 (f x))", "(add (f x) 3)", "(0 x)", "(g (f x))", "(tw (f x))", "(vs ' x~)"]
F = ["inc", "inc", "(add 1)", "[inc]", "k", "(sub x)", "add", "(p 1)", "(add (f x))", "[+ 1]", "(sub 1 (f x))", "_", "(inc g)", "a1", "p1"]
PUT = ["%s", "inc %s", "inc %s", "add 1 %s", "%s 3", "%s 3 4", "||%s||", "1 %s 9", "%s + 1", "%s & 4", "%s | 4", "add %s 5", "sub %s 5 6", "k %s", "(inc %s) 5", "5 %s", "%s (3 4)", "[+ 1] %s", "%s , 5", "%s = 6"]
def side(r):
    v, f, w, o = r.choice(V), r.choice(F), r.choice(V), r.choice(["|", "|", ";", "&"]); z = r.random()
    if z < .6: return "(%s %s %s)" % (v, o, f)
    if z < .8: return "(%s %s %s)" % (f, o, v)
    return "((%s %s %s) %s %s)" % (v, o, w, r.choice("|;"), f) if z < .9 else "(%s %s (%s %s %s))" % (v, o, w, r.choice("|;"), f)
def table(k, seed):
    r = random.Random(seed)
    for i in range(k): e = r.choice(PUT) % side(r); v = r.choice([1, 5, 6, 12]); yield "辺%d_%d %s %d%s" % (seed, i, e, v, " 外" * (i % 3 == 0)), src(e, v, i % 3 == 0)
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "深い", "表"]; k, seed = ([int(a) for a in argv if a.isdigit()] + [700, 3][len([a for a in argv if a.isdigit()]):])[:2]; bad = 0
    if "例" in what:
        for s, want in CASES:
            w, c = T.interp(s + "\n"), T.comp(s + "\n")
            if T.norm(w) != T.norm(want) or T.norm(c) != T.norm(want): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, s))
        print("例: %d 件" % len(CASES))
    if "深い" in what:
        def late(*_): raise TimeoutError
        signal.signal(signal.SIGALRM, late)
        for e, v, want in DEEP:
            signal.alarm(20)
            try: c = T.comp(src(e, v) + "\n")
            except TimeoutError: c = "20 秒で終わらない"
            signal.alarm(0)
            if T.norm(c) != T.norm(want): bad += 1; print("NG   答え %s / コンパイラ %s\n%s" % (want, c, src(e, v)))
        print("深い: %d 件" % len(DEEP))
    if "表" in what: bad += T.both(table(k, seed), .5 * k, "値の辺と関数の辺")
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
