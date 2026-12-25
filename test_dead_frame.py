#!/usr/bin/env python3
"""関数が返す器は、返った後も消えない置き場(呼ぶ側がくれた置き場か、受けた器の中)にある。コンパイラは、返る関数自身の置き場に組んだ器を
そのまま返すことがあり、次の呼びが上書きしていた(`f : x ?` ⏎ `x > 2 : x x`、`g : x ?` ⏎ `x > 1 : f x` ⏎ `x x` の `4 (g 5) (g 9)` が [4, 2147417920, 21, 9, 9])。
値が偶然合っても見逃さないように、エミュレータの読みを見張る: スタックの先(sp)より下を読む命令は、1 つも許さない。
- 例: 返し方ごとの源(`!_` なら次の枝へ進む枝の呼び・切り出し・受けた器をそのまま返す関数・入れ子の表)
- 乱数: 切り出しを返す関数と、受けた器(か、その一部)を返す関数を重ねた源
使い方: python3 test_dead_frame.py [例|乱数] [乱数の件数] [種]"""
import os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T, emu_cpu as E
DEAD = []; load0 = E.Cpu.load
def load(self, a, n=8):
    sp = self.r["sp"]
    if sp - 0x1000000 <= a < sp and sp > 0x70000000:
        pc = sys._getframe(1).f_locals.get("pc", 0) - 1; ln = self.prog[pc] if 0 <= pc < len(self.prog) else "?"
        fn = max(((i, l) for l, i in self.labels.items() if i <= pc and not l.startswith(".L")), default=(0, "?"))[1]
        if not fn.startswith("_sign_print") and "[sp], #" not in ln: DEAD.append("%s の `%s`(sp%+d)" % (fn, ln, a - sp))      # 印字は最上位の答えを読む(呼びは終わっている)。後置の `ldp …, [sp], #n` は、このエミュレータでは sp を先に動かす
    return load0(self, a, n)
E.Cpu.load = load
PAIRS = "pairs : [a b ~rest] ?\n\trest : [a b] (pairs rest)\n\ta : ~[a b]\n\n"
WRAP = "fg : [~xs] ?\n\t(xs ' 0) > 3 : xs\n\t(xs ' 0) (xs ' 1)\n\nfa : [~xs] ? (fg xs)\n"
STEP = "mk : a b ? [\n\tx : a\n\ty : b\n]\n\nstep : p n ?\n\tn < 1 : p\n\tstep (mk ((p ' x) + (p ' y)) (p ' x)) (n - 1)\n\n"
CASES = [      # (源, 答え)
    # 値が `!_` なら次の枝へ進む枝(V8・R128)の呼び: 末尾の飛びにはできないが、答えは呼ぶ側の置き場に組む
    ("f : x ?\n\tx > 2 : x x\n\ng : x ?\n\tx > 1 : f x\n\tx x\n\n4 (g 5) (g 9)", "[4, 5, 5, 9, 9]"),
    ("f : x ?\n\tx > 2 : x x\n\ng : x ?\n\tx > 1 :\n\t\tx > 6 : f x\n\t\tf (x + 1)\n\tx x\n\n4 (g 5) (g 9) (g 1)", "[4, 6, 6, 9, 9, 1, 1]"),
    ("f : x ?\n\tx > 2 : x x\n\ng : x ?\n\tx > 1 : f x\n\tx x\n\nh : x ?\n\tx > 3 : g x\n\tx > 1 : f x\n\t0 0\n\n4 (h 5) (h 9) (h 1) (h 3)", "[4, 5, 5, 9, 9, 0, 0, 3, 3]"),
    ("f : x ?\n\tx > 2 : x x\n\ng : x ?\n\tx > 1 : f x\n\tx x\n\np : g 5\nq : g 9\np q", "[5, 5, 9, 9]"),
    ("f : x ?\n\tx > 2 : x x\n\ng : x ?\n\tx > 1 : f x\n\tx x\n\ns : [x ~xs] ?\n\txs : x + (s xs)\n\tx\n\ns ((g 5) (g 9))", "28"),
    ("g : [~a] ?\n\t||a|| > 2 : a `cd`\n\nk : [~a] ?\n\t||a|| > 1 : g a\n\t`zz` a\n\n(k `xyz`) (k `pqr`) (k `ab`)", "`xyzcdpqrcdzzab`"),
    # 切り出しは写さずに見せるので、元の器がこの関数で組んだ物なら写して返す
    ("f : x y ? [x , y , 1] ' [0 ~ 1]\n4 (f 3 5) (f 7 6) (f 5 8)", "[4, 3, 5, 7, 6, 5, 8]"),
    ("f : x ?\n\tx > 5 : x x\n\tx > 2 : (x x) ' 1~\n\n4 (f 3) (f 7)", "[4, 3, 7, 7]"),
    ("f : x ?\n\tx > 5 : x x\n\tx > 2 : (([x , x , 1] ' 1~) ' 1~)\n\n4 (f 3) (f 7)", "[4, 1, 7, 7]"),
    ("f : x ? x (x + 1) (x + 2)\ng : x ? (f x) ' [1 ~ 2]\n4 (g 3) (g 7)", "[4, 4, 5, 8, 9]"),
    # 受けた器(か、その一部)を返す関数へ、その場で組んだ器を渡して、答えを返す
    ("f : [~xs] ? xs\nk : y ? f (3 y 5)\n4 (k 1) (k 2)", "[4, 3, 1, 5, 3, 2, 5]"),
    ("f : [~xs] ? xs\ng : [~xs] ? f xs\nk : y ? g (3 y 5)\n4 (k 1) (k 2)", "[4, 3, 1, 5, 3, 2, 5]"),
    ("f : [x ~xs] ?\n\tx > 5 : x x\n\txs\n\nk : y ? f (3 y 5)\n4 (k 1) (k 2) (k 7)", "[4, 1, 5, 2, 5, 7, 5]"),
    ("f : [~xs] ? xs\nk : y ? (f (y y)) ' [1 ~ 1]\n(f (4 2 9)) 4 (k 7)", "[4, 2, 9, 4, 7]"),
    ("m : a ? a (a + 1) (a + 2)\nf : [~xs] ?\n\txs ' 5 : xs\n\txs ' 1~\n\nk : y ? f (m y)\n4 (k 1) (k 2)", "[4, 2, 3, 3, 4]"),
    # 答えの長さは、呼び先が組む時の上界と、受けた器をそのまま返す時の長さの、大きい方で見積もる(足りないと、答えが空になる)
    (WRAP + "4 (fa (4 1 3 8)) (fa (5 6 7 8 9)) (fa (1 2 3 4))", "[4, 4, 1, 3, 8, 5, 6, 7, 8, 9, 1, 2]"), (WRAP + "fc : y ? (fa (y (y * 2) y y))\n4 (fc 8) (fc 2)", "[4, 8, 16, 8, 8, 2, 4]"),
    (WRAP + "fb : [~xs] ? 1 (fa xs) 2\n4 (fb (4 1 3 8)) (fb (1 2 3 4))", "[4, 1, 4, 1, 3, 8, 2, 1, 1, 2, 2]"),
    # 組んだ器を渡して自分を呼び、底の枝で受けた器を返す
    (STEP + "((step (mk 1 0) 10) ' x) + ((step (mk 2 1) 9) ' y)", "178"), (STEP + "k : a ? (step (mk a 0) 5) ' x\n(k 1) (k 2)", "[8, 16]"),
    ("step : n [~p] ?\n\tn < 1 : p\n\tn > 100 : p ' 1~\n\tstep (n - 1) ((p ' 1) ((p ' 0) + (p ' 1)))\n\n4 (step 10 (0 1)) (step 5 (0 1)) (step 101 (5 6))", "[4, 55, 89, 5, 8, 6]"),
    # 入れ子の答えの表(記述子)も、引く所の置き場に組む
    (PAIRS + "ps : pairs [1 2 3 4]\nps ' 1 ' 1", "4"), (PAIRS + "ps : pairs [1 2 3 4]\nps", "[[1, 2], [3, 4]]"), (PAIRS + "xs : pairs [1 2 3]\nxs 9", "[1, 2, 3, 9]"),
    (PAIRS + "ps : pairs [1 2 3 4]\nf : [~m] ? (m ' 0 ' 0) + (m ' 1 ' 1)\nf ps", "5"),
]
def views(r):
    """関数の中で組んだ器の切り出しを返す関数を重ねる"""
    ps = []
    def item(): return r.choice(ps + ps + ["1", "0", "%s + 1" % ps[0], "%s * 2" % ps[-1]])
    def call(f, a): return "%s %s" % (f[0], " ".join(a() for _ in range(f[1])))
    def base(d, fs):
        k = r.random()
        if fs and k < .35: return "(%s)" % call(r.choice(fs), lambda: r.choice(ps + ["2"]))
        its = [item() for _ in range(r.randint(2, 4))]
        if k < .5: return "(" + " ".join("(%s)" % i if " " in i else i for i in its) + ")"
        return "[" + " , ".join(its) + "]" if k < .9 or d else "(%s)" % view(d + 1, fs)
    def view(d, fs): return base(d, fs) + r.choice([" ' 1~", " ' 1~", " ' 1~", " ' 2~", " ' [0 ~ 1]", " ' [1 ~ 1]", " ' 0~"])
    def val(fs): return r.choice([view(0, fs), view(0, fs), view(0, fs), base(0, fs), item(), "%s %s" % (ps[0], ps[-1])])
    fs, src = [], ""
    for nm in ("f", "g", "h")[:r.randint(1, 3)]:
        ps[:] = ["x"] if r.random() < .6 else ["x", "y"]
        if r.random() < .45: b = " " + view(0, fs)
        else: b = "".join("\n\t%s > %d : %s" % (r.choice(ps), c, val(fs)) for c in sorted(r.sample(range(1, 8), r.randint(1, 2)), reverse=True)) + ("\n\t" + val(fs) if r.random() < .7 else "") + "\n"
        src += "%s : %s ?%s\n" % (nm, " ".join(ps), b); fs.append((nm, len(ps)))
    its = ["(%s)" % call(r.choice(fs), lambda: str(r.randint(1, 9))) for _ in range(r.randint(1, 4))]
    if r.random() < .4: its.insert(r.randint(0, len(its)), "4")
    return src, " ".join(its)
def relays(r):
    """器の口で受けた物(か、その一部)を返す関数へ、その場で組んだ器を渡す関数を重ねる"""
    src, row, lst = "", [], []        # 数を受けて器を返す関数 / 器を受けて器を返す関数
    def rowx(v):
        its = [r.choice([v, v, v, "%s + 1" % v, "%s * 2" % v, str(r.randint(0, 9))]) for _ in range(r.randint(2, 4))]
        return "(" + " ".join("(%s)" % i if " " in i else i for i in its) + ")" if r.random() < .6 else "[" + " , ".join(its) + "]"
    def view(b): return b + r.choice([" ' 1~", " ' 1~", " ' 0~", " ' [0 ~ 1]", " ' [1 ~ 1]", " ' 2~"])
    def ofnum(d=0):
        k = r.random()
        if lst and k < .55: return "(%s %s)" % (r.choice(lst), ofnum(d + 1) if d < 2 and r.random() < .35 else rowx("y"))
        return "(%s y)" % r.choice(row) if row and k < .7 else rowx("y")
    def oflst(): k = r.random(); return "(%s xs)" % r.choice(lst) if lst and k < .3 else "(xs ' 0) (xs ' 1)" if k < .45 else view("xs") if k < .75 else "xs"
    def body(): b = ofnum(); return view(b) if r.random() < .3 else b
    for nm in r.sample(["f" + c for c in "abcdefgh"], r.randint(2, 4)):
        k = r.random(); c = r.randint(1, 8)
        if k < .55:
            if k < .22: src += "%s : [~xs] ? %s\n" % (nm, oflst())
            elif k < .38: src += "%s : [~xs] ?\n\t(xs ' 0) > %d : %s\n\t%s\n\n" % (nm, c, oflst(), oflst())
            else: src += "%s : [x ~xs] ?\n\tx > %d : %s\n\t%s\n\n" % (nm, c, r.choice(["x x", "xs", "x (xs ' 0)", "x"]), r.choice(["xs", "xs", "xs ' 1~", "x x"]))
            lst.append(nm)
        else: src += "%s : y ? %s\n" % (nm, body()) if k < .78 else "%s : y ?\n\ty > %d : %s\n\t%s\n\n" % (nm, c, body(), r.choice([body(), "y y", "y"])); row.append(nm)
    its = ["(%s %d)" % (r.choice(row), r.randint(1, 9)) if row and (not lst or r.random() < .7) else "(%s (%s))" % (r.choice(lst), " ".join(str(r.randint(1, 9)) for _ in range(r.randint(2, 4)))) for _ in range(r.randint(1, 4))]
    if r.random() < .4: its.insert(r.randint(0, len(its)), "4")
    return src, " ".join(its)
def one(nm, src, want=None):
    """(違いの文か None, 出せたか)"""
    DEAD.clear()
    try: c = T.comp(src + "\n")
    except Exception as e: return "壊れ %r" % e, True
    if c.startswith("断り"): return None, False
    if DEAD: return "消えた置き場を読む: " + DEAD[0], True
    w = T.interp(src + "\n")
    if want is not None and w != want: return "答え %s / 処理系 %s" % (want, w), True
    return None if T.norm(w) == T.norm(c) else "処理系 %s / コンパイラ %s" % (w, c), True
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "乱数"]; ns = [int(a) for a in argv if a.isdigit()]; bad = 0
    if "例" in what:
        for s, w in CASES:
            e, ok = one("例", s, w)
            if e or not ok: bad += 1; print("NG  ", e or "断った", "\n" + s)
        print("例: %d 件" % len(CASES))
    if "乱数" in what:
        n = ns[0] if ns else 700; r = random.Random(ns[1] if len(ns) > 1 else 1225); cut = 0
        for i in range(n):
            d, u = (views if i % 2 else relays)(r); k = r.random()
            s = d + ("\n%s" % u if k < .7 else "\n||%s||" % u if k < .85 else "\nkk : z ? z %s\nkk 1" % u); e, ok = one("乱数", s); cut += not ok
            if e: bad += 1; print("NG  ", e, "\n" + s, "\n")
        print("乱数: %d 件(出せない %d)" % (n, cut))
        if cut > n * .06: bad += 1; print("NG   断りが多すぎる")
    print("全部 ok" if not bad else "違い %d 件" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
