#!/usr/bin/env python3
"""test_float_run.py — 走らせる時に値が決まる Float の試験(メモリから読んだ数で組み立てた器・枝・選び)。

ここで見る事:
  1. 走らせる時に決まる Float の器を、関数で受け、次の関数へ渡せる(Int の器で出せる形と同じ)。出した答えは処理系と同じ
  2. Int の枝と Float の枝を持つ関数: 印(Int か Float か)を枝の空と取り違えない。どの枝も成り立たなければ `!_`
  3. 答えが Int か Float かが実行で決まる数を、足す・比べる・選ぶ・渡す・並べる
  4. 器の中の -0.0・NaN・`!_`・2^63 以上の UInt を取り違えない
  5. 1 つだけ残った並びは数。Float の項がみな消えうる並びは、つづりの違いを知らせてから出す
python test_float_run.py"""
import contextlib, io, os, random, re, struct, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.pop("SIGN_SHOW_LAST", None)
import a64emu, sign_asm as A, sign_interp as S
bad = n_ok = 0
def check(name, got, want):
    global bad, n_ok
    if repr(got) == repr(want): n_ok += 1              # repr で比べる: 1 と 1.0、0.0 と -0.0、NaN を見分ける
    else: bad += 1; print("NG  %s\n    得た: %r\n    期待: %r" % (name.replace("\n", "⏎"), got, want))
F_ = os.path.join(tempfile.mkdtemp(), "t.sn"); NI = 1 << 63; M64 = (1 << 64) - 1; SAID = [""]
def quiet(): return contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO())
def interp(src, strict=True):
    """処理系の答え(Python の値。`!_` は None)"""
    S.STRICT_GATES = strict; S.DVS[0] = strict; S.MEMORY.clear(); e, o = quiet()
    try:
        with e, o: r = S.run(src) if strict else S.run_default(src, "t.sn")[0]
    except (S.SignError, SyntaxError) as x: return "断り " + str(x)[:60]
    finally: S.STRICT_GATES = False; S.DVS[0] = False
    def val(v): return None if S.is_unit(v) else [val(x) for x in v] if isinstance(v, list) else float(v) if isinstance(v, float) else int(v) if isinstance(v, int) else v
    return val(r[-1]) if r else None
def comp(src, strict=True):
    """出した機械語を a64emu で走らせた答え(印 TOPKIND で読む)。断れば "断り …" """
    open(F_, "w", encoding="utf-8").write(src); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False; o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([F_, "--no-lint"] + ["--strict"] * strict)
    SAID[0] = e.getvalue()
    if rc: return "断り " + A.refusal_line(e.getvalue())
    tx = o.getvalue(); m = a64emu.Emu(tx, b"", 20_000_000)
    try: why = m.run()
    except KeyError as x: return "飛び先の無い札 " + str(x)      # 出した機械語が、置いていない札へ飛ぶ(組み立てられない)
    if why != "ret": return "止まる " + why
    k = re.search(r"// TOPKIND: (\S+)", tx); k = k.group(1) if k else "I"; x, n, fl = m.r[0] & M64, m.r[1] & M64, m.r[2] & M64
    def word(a): return sum(m.mem.get(a + i, 0) << (8 * i) for i in range(8))
    def f(w): return None if w == NI else -0.0 if w == 0x7FF0000000000002 else struct.unpack("<d", struct.pack("<Q", w))[0]
    def i(w): return None if w == NI else w - (1 << 64) if w > NI else w
    if re.search(r"bl _neon_\S+\n\tldp x29, x30", tx): return None if x == 1 else f(m.fr[0] & M64)
    if k in ("D", "I"): return f(x) if k == "D" else i(x)
    if k == "Q": return f(x) if n == 1 else i(x)
    if k in ("G", "L"):
        ws = [(i if k == "L" else f)(word(x + 8 * j)) for j in range(n)]
        return None if n == 0 else ws[0] if "// FLAGGED:" in tx and fl == 1 and n == 1 else ws
    if k == "M":
        ws = [(f if m.mem.get(fl + j, 0) & 255 == 2 else i)(word(x + 8 * j)) for j in range(n)]
        return None if n == 0 else ws[0] if n == 1 else ws
    if k == "N": return [[f(word(p + 8 * q)) for q in range(l)] for p, l in ((word(x + 16 * j), word(x + 16 * j + 8)) for j in range(n))]
    return "形 " + k
def both(src, want=...):
    """処理系とコンパイラが、両方のモードで同じ答え(want があればそれ)"""
    for st in (True, False):
        w = interp(src, st)
        if want is not ...: check("処理系%s %s" % ("(厳しく)" * st, src), w, want)
        check("コンパイラ%s %s" % ("(厳しく)" * st, src), comp(src, st), w)
def rt(body, v="1", arg="(@0x10000)", defs=""): return defs + "0x10000 # %s\nk : x %s\nk %s\n" % (v, body, arg)      # x は走らせる時に決まる
H = "((@0x10000) * 1.5)"

# 1. 走らせる時に決まる Float の器を、関数で受けて次の関数へ渡す
LIB = {"id": "id : [~v] ? v\n", "sm": "sm : [~v] ? [+] v\n", "av": "av : [~v] ? ([+] v) / ||v||\n", "tl": "tl : [a ~q] ? q\n", "hd": "hd : [a ~q] ? a\n", "sw": "sw : [a b ~q] ? b a q~\n", "pz": "pz : z [~r] ? r z\n", "bl": "bl : [a] y ? a y a\n",
       "mp": "mp : k [h ~t] ? (h * k) (mp k t~)~\n", "fi": "fi : k [h ~t] ?\n\th > k : h (fi k t~)~\n\tfi k t~\n\n", "bg": "bg : a b ?\n\ta > b : a\n\tb\n\n", "mx": "mx : [h ~t] ?\n\t||t|| = 0 : h\n\tbg h (mx t~)\n\n",
       "cl": "cl : a ?\n\ta > 2.5 : 2.5\n\ta\n\n", "ci": "ci : a ?\n\ta > 2 : 2\n\ta\n\n", "sq": "sq : a ? a * a\n"}
def lib(s, v5="v : 0.5 1.5 2.5 3.5 4.5\ni : 1 2 3\n"): ws = set(re.findall(r"[a-z]+", s)); ws |= {"bg"} if "mx" in ws else set(); return "".join(LIB[n] for n in LIB if n in ws) + (v5 if ws & {"v", "i"} else "")
ROW = ["2.5 x 3.5", "x 2.5", "3 x 0.5 1", "x x x x", "2.5 x 3.5 0.5 1.5", "v~ x", "x v~", "x i~", "(x 2.5)~", "x 2.5 (x > 9)"]
ONE = ["id %s", "sm %s", "av %s", "tl %s", "hd %s", "sw %s", "pz 2.5 %s", "mp 2.0 %s", "fi 1.0 %s", "mx %s", "tl (id %s)~", "id (tl %s)~", "sm (sw %s)~", "sm (mp 2.0 %s)~", "id 2 (id %s)~", "(id %s) 9.5", "(sm %s) x", "||(id %s)||", "[* 2.0,] (%s)", "[> 1.0,] (%s)",
       "[- 1,] ([* 2.0,] (%s))", "[sq,] (%s)", "[+] (%s)", "(%s) , x", "(id %s) ' 1", "(%s) ' 1~", "(sm %s) / 2", "(sm %s) > 2.0"]
refused = []
for b in ONE:
    for r in ROW:
        s = rt("? " + b % r, "1", H, lib(b + " " + r))
        for st in (True, False):
            g = comp(s, st)
            if isinstance(g, str) and g.startswith("断り"): refused.append((b, r)) if st else None
            else: check("器 %s%s" % ("(厳しく)" * st, s), g, interp(s, st))
check("器を渡す形で断るのは 1 割まで(%d 件中 %d 件)" % (len(ONE) * len(ROW), len(refused)), len(refused) * 10 <= len(ONE) * len(ROW) or refused, True)

# 2. Int の枝と Float の枝(前は、走らせる時に決まる Int の枝が成り立っても、次の Float の枝へ進んだ)。どの枝も成り立たなければ `!_`
B1 = "?\n\tx > 0 : x + 1\n\t0.5\n"
both(rt(B1), 2); both(rt(B1, "-1"), 0.5); both(rt(B1, "-1", H), 0.5); both(rt(B1, "1", H), 2.5)
both(rt("?\n\tx > 9 : x + 1\n\tx > 8 : 1.5\n", "5"), None); both(rt("?\n\tx > 9 : x + 1\n\tx > 4 : 1.5\n", "5"), 1.5); both(rt("?\n\tx > 9 : 1.5\n\tx > 3 : x\n", "5"), 5)
R_ = "r : n acc ?\n\tn <= 0 : acc\n\tr (n - 1) %s\n\n"
for a, e, w in (("n", "1.5", 1), ("(acc + 0.25)", "3", 3.75), ("(acc * 2)", "x", 40), ("((acc > 2) & acc)", "x", 5), ("(acc + n)", "(x * 0.5)", 8.5), ("(n > 1.5 & n)", "2.5", None)): both(rt("? r 3 " + e, "5", defs=R_ % a), w)      # 数え下げの間に種類が変わる・根の答えの種類が実行で決まる

# 3. 種類が実行で決まる数(f の答えは x > 2 なら Int の x、でなければ 0.5)
F = "f : x ?\n\tx > 2 : x\n\t0.5\n\n"; G = "f : x ?\n\tx > 2 : x\n\tx > 1 : 0.5\n\n"
Q = ["f x", "(f x) + 1", "1 - (f x)", "(f x) * 2.5", "(f x) / 2", "(f x) / 0", "-(f x)", "|(f x) - 4|", "(f x) > 1", "1 < (f x)", "(f x) = 0.5", "(f x) != 3", "(f x) == 3", "(f x) >= 0.5", "((f x) > 1) | 7", "((f x) > 1) & (f 9)", "(f x) + (f 1)", "((f x) * (f 9)) - (f x)", "(f x) 2.5", "2.5 (f x) 1",
     "||(f x)||", "g (f x)", "g (g (f x))", "h (f x) x", "(f x) , 1.5", "sm (f x) 2.5", "((x > 1) & x) | 2.5", "((x > 1) & 2.5) | x", "(x > 9) | 2.5", "x & 2.5", "(1 + ((x > 9) & 2.5)) * 3", "((x > 3) & 2.5) + x", "[+] (f x) 1.5 x", "(f x) & x", "\n\tf x : 3.5\n\t7\n", "\n\t(f x) > 1 : (f x) - 7\n\t(f x) * 2\n", "\n\tg (f x) : f x\n\t9\n"]
for d in (F, G):
    for q in Q:
        for v in ("1", "2", "5"): both(rt("?" + " " * (q[0] != "\n") + q, v, defs=d + "g : a ? a + a\nh : a b ?\n\ta > b : a\n\tb\n\nsm : [~v] ? [+] v\n"))
for s, w in ((F + "0x10000 # 5\n1 (f (@0x10000)) 9\n", [1, 5, 9]), (F + "0x10000 # 1\n1 (f (@0x10000)) 9\n", [1.0, 0.5, 9.0]), (G + "0x10000 # 1\n(f (@0x10000)) (f 7)\n", 7), ("p : x ? (x > 2) & 2.5\n0x10000 # 1\n1 (p (@0x10000)) 9\n", [1, 9])): both(s, w)      # 最上位の並びは、残った項に Float があるかで上げる
both(rt("? f x", "9223372036854775806", defs="f : x ?\n\tx > 3 : x\n\t0.5\n\n"), 9223372036854775806)
check("Int どうしの桁あふれは `!_`", comp(rt("? (f x) + (f x)", "9223372036854775806", defs=F)), None)
for s in ("(f x) + 1", "(f x) > 1", "g (f x)"): check("番地か Float かが実行で決まる計算は断る", comp(rt("? " + s, "5", defs="g : a ? a + a\nf : x ?\n\tx > 2 : 0x10\n\t0.5\n\n"))[:2], "断り")

# 4. 器の中の -0.0・NaN・`!_`・大きな UInt
N = "n : 1.5 -0.0 2.5\nid : [~v] ? v\n"
for s, w in (("(x -0.0 2.5) ' 1", -0.0), ("(x (x * -0.0) 2.5) ' 1", -0.0), ("(id n~ x) ' 1", -0.0), ("x -0.0 2.5", [1.5, -0.0, 2.5]), ("((x * -0.0) , x) ' 0", -0.0), ("(x 2.5) , (-0.0 x)", [[1.5, 2.5], [-0.0, 1.5]]), ("||(x -0.0 2.5)||", 3), ("[+ 1.0,] ((x / 0) - (x / 0) x)", [float("nan"), 2.5]),
             ("[+ 1,] ((x > 9) x 2)", [2.5, 3.0]), ("[g,] (3.5 x)", [3.5]), ("(x / 0) - x", float("inf")), ("((x / 0) - (x / 0)) != x", float("nan")), ("|(x * -0.0)|", 0.0)): both(rt("? " + s, "1", H, N + "g : v ? (v > 2) & v\n"), w)
U = 1 << 64
for s, w in (("0rFFFFFFFFFFFFFFFF + x", float(U - 1)), ("0r8000000000000000 x", [float(U >> 1), 1.5]), ("us~ x", [float(U >> 1), 5.0, 1.5]), ("(us~ x) , (x 2.5)", [[float(U >> 1), 5.0, 1.5], [1.5, 2.5]]), ("(us ' 1) * x", 7.5)): both(rt("? " + s, "1", H, "us : 0r8000000000000000 0r5\n"), w)

# 5. 1 つだけ残った並びは数、切り出しや残りは器。撒いた Int の器は、Float の行の中では Float へ上がる。`!_` の実引数は消えて、関数が後ろの項を取る(V3)
for s, w in (("((x > 9) & x) 2.5", 2.5), ("(x > 9) 2.5", 2.5), ("(x > 9) (x > 8)", None), ("tl x 2.5", [2.5]), ("id ((x > 9) & x) 2.5", [2.5]), ("v ' 2~", [3.5]), ("(v ' 2~) ((x > 9) & 2.5)", [3.5]), ("(x i~) , (2.5 x)", [[1.5, 1.0, 2.0], [2.5, 1.5]]), ("(x i) , v", [[1.5, 1.0, 2.0], [1.5, 2.5, 3.5]]),
             ("1.5 (g ((x > 9) & x)) 7.5 8.5", [1.5, 15.0, 8.5]), ("1.5 (g ((x > 1) & x)) 7.5 8.5", [1.5, 3.0, 7.5, 8.5]), ("[+ 1.0,] ([* 2.0,] (v x))", [4.0, 6.0, 8.0, 4.0]), ("(x 2.5) = x", None), ("(x 2.5) != x", None)): both(rt("? " + s, "1", H, "tl : [a ~q] ? q\nid : [~v] ? v\ng : a ? a * 2\nv : 1.5 2.5 3.5\ni : 1 2\n"), w)
T2 = "t2 : [a b ~q] ? q\n"
check("Float の項が残れば同じ", comp(rt("? 1 (t2 x 0.5 2.5) 9", "1", H, T2)), [1.0, 2.5, 9.0]); check("Float の項がみな消えうる並びは知らせる", "Float の項がみな `!_` で消えた時は" in SAID[0], True)
check("消えないと分かる並びは知らせない", (comp(rt("? 1 x 9", "1", H)), "消えた時は" in SAID[0]), ([1.0, 1.5, 9.0], False))
both("p : [a b c ~r] ? h r\nh : x ? ||x||\np 1.5 2.5 3.5 4.5\n", 1)        # 字面だけの時は、前もって解いて数のまま

# 6. 名前を付けた Float の定数・別名・関数の中の定義。値は使う所に入る
for s, w in (("c : 0.25\n0x10000 # 1\nk : x ? x + c\nk (@0x10000)\n", 1.25), ("c : 0.25\nd : c\n0x10000 # 1\nk : x ? [x d 2.5]\nk (@0x10000)\n", [1.0, 0.25, 2.5]), ("c : 0.25\n0x10000 # 1\nk : c ? c * 2.5\nk (@0x10000)\n", 2.5), ("c : 0.25\n0x10000 # 1\nk : x ? [* c,] (x 2.0)\nk ((@0x10000) * 2.0)\n", [0.5, 0.5])): both(s, w)

# 7. 乱数の式(種は固定): 枝・比べ・算術・選び・再帰。出した答えはどれも処理系と同じ
def gen(rd):
    fs = {}; lit = lambda: rd.choice(["0.5", "1.5", "2.5", "-1.5", "1", "2", "3", "0"])
    def ex(d, vs):
        r = rd.random()
        if d == 0 or r < .25: return rd.choice(vs) if rd.random() < .7 else lit()
        if r < .62: return "(%s %s %s)" % (ex(d - 1, vs), rd.choice("+-*/"), ex(d - 1, vs))
        if r < .72 and fs: f = rd.choice(sorted(fs)); return "(%s %s)" % (f, " ".join(ex(0, vs) for _ in range(fs[f])))
        if r < .80: return "(%s & %s)" % (cd(vs), ex(d - 1, vs))
        return "((%s & %s) | %s)" % (cd(vs), ex(d - 1, vs), ex(d - 1, vs)) if r < .9 else rd.choice(["|%s|", "(-%s)"]) % rd.choice(vs)
    def cd(vs): return "(%s %s %s)" % (ex(rd.choice([0, 1]), vs), rd.choice(["<", ">", "<=", ">=", "=", "!="]), ex(0, vs))
    def body(vs): return "? " + ex(2, vs) if rd.random() < .4 else "?\n" + "".join("\t%s : %s\n" % (cd(vs)[1:-1], ex(rd.choice([0, 1, 2]), vs)) for _ in range(rd.choice([1, 2]))) + "\t%s\n" % ex(1, vs) * (rd.random() < .9)
    s = "0x10000 # %s\n" % rd.choice("1235")
    for nm, k in (("f", 1), ("g", 2)): s += "%s : %s %s\n" % (nm, " ".join("ab"[:k]), body(list("ab"[:k]))); fs[nm] = k
    if rd.random() < .3: s += "r : n acc ?\n\tn <= 0 : acc\n\tr (n - 1) %s\n\nk : x ? r 3 %s\n" % (ex(1, ["acc", "n"]), ex(1, ["x"]))
    else: s += "k : x %s\n" % body(["x"])
    return s + "k %s\n" % rd.choice(["(@0x10000)", H, "((@0x10000) * 0.5)"])
rd = random.Random(7); no = 0
for j in range(300):
    s = gen(rd); st = j % 2 == 0; w = interp(s, st)
    if isinstance(w, str): continue
    g = comp(s, st)
    if isinstance(g, str) and g.startswith("断り"): no += 1
    else: check("乱数 " + s, g, w)
check("乱数の式で断るのは 1 割まで(300 本中 %d 本)" % no, no <= 30, True)

# 字面の実引数で枝を畳んだ複製(const_param_fold)の名前は、段ごとに別。2027-01-01 までは、`f 2` の複製と、その中の `f 1` の複製が同じ `f$c0` で、前の複製が消え、答えの前の方が無くなった
FC = "f : n ?\n\tn < 1 : 1.5 2.5\n\t%s (f (n - 1))~\n\n"
for s in [FC % a + b for a in ("5", "n", "0 n") for b in ("f 1", "f 2", "f 3", "||(f 2)||", "(f 1)~ (f 2)~")] + ["f : n ?\n\tn < 1 : 1.5 2.5\n\tn < 2 : (n + 0.5) (f (n - 1))~\n\tn != 2 : f (n - 1)\n\t0 (f (n - 1))~\n\n||(f 3)||"]:
    for st in (True, False):
        w, g = interp(s, st), comp(s, st); check("複製の名前 " + s, w if isinstance(g, str) and g.startswith("断り") else g, w)      # 断るのはよい。違う答えは出さない

print("%d 件 ok" % n_ok if not bad else "NG %d 件(ok %d 件)" % (bad, n_ok)); print("全部通った" if not bad else ""); sys.exit(1 if bad else 0)
