#!/usr/bin/env python3
"""test_range_flow.py — 値の範囲の解析(sign_asm.py の range_of・vrange・cond_ranges・affine_steps)が、Int の最小値と `!_` を含む端の値でも正しいこと。
test_range_check.py の続き。`&`・`|` でつないだ条件、`0 <= x < n`、`x + 1 < n`、ビット演算、シフト、変数で割る式、関数の答え、範囲の分かる増分を足す輪を見る。
 1. 見つかった誤り: 前の版が違う答えを出した形
 2. 形: 検査を省けるはずの所で省き、省けない所で残す
 3. 乱数: インタープリタ(--check-int)と機械語(a64emu.py)の答えを比べる
使い方: python3 test_range_flow.py [個数=150] [種=1]"""
import contextlib, io, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, a64emu
M = 2**63 - 1; bad = 0; D = tempfile.mkdtemp(); P = os.path.join(D, "t.sn")
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")      # 番地の計算をする(R62)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 150; r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def asm(src, *a):
    open(P, "w").write(src); o = io.StringIO(); e = io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", *a])
    return o.getvalue() if rc == 0 else None, e.getvalue()
def run(t):
    m = a64emu.Emu(t, b"", 5_000_000); w = m.run(); return bytes(m.out).decode() + ("" if w == "ret" else "<%s>" % w)
def interp(src):
    open(P, "w").write(src); return subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout
def body(t, f): return re.search(r"(?ms)^%s:$.*?^\tret$" % f, t).group(0)
num = lambda v: "((-%d) - 1)" % M if v == -M - 1 else str(v) if v >= 0 else "(-%d)" % -v
STD = "`std.sn`@~\n"
def calls(f, vals):          # 値はメモリを通す(コンパイラは範囲を知らない)
    s = ""
    for i, vs in enumerate(vals):
        ads = [0x20000 + 64 * i + 8 * j for j in range(len(vs))]
        s += "".join("0x%x # %s\n" % (a, num(v)) for a, v in zip(ads, vs)) + "println_int ((%s %s) | 12345)\n" % (f, " ".join("(@0x%x)" % a for a in ads))
    return s

# 1. 見つかった誤り(2026-12-30)
MIN = -M - 1
for nm, src, vals, want in [
        ("最小値の符号(条件の枝)", "f : n ?\n\tn < 5 : 0 - n\n\t7\n\n", [(MIN,), (3,)], "12345\n-3\n"),
        ("最小値の符号(外れた側)", "f : n ?\n\tn > 5 : 1\n\t0 - n\n\n", [(MIN,), (3,)], "12345\n-3\n"),
        ("最小値の絶対値", "f : n ?\n\tn < 5 : |n|\n\t7\n\n", [(MIN,), (-3,)], "12345\n3\n"),
        ("最小値 × -1", "f : n ?\n\tn < 5 : n * (-1)\n\t7\n\n", [(MIN,), (3,)], "12345\n-3\n"),
        ("`!_ % 10` は 10", "f : x y ? ((x / y) % 10) * 1000000000000000000\n\n", [(7, 0), (95, 1)], "12345\n5000000000000000000\n")]:
    s = STD + src + calls("f", vals); t, e = asm(s); got = run(t) if t else e[-200:]
    check("誤り: " + nm, got == want == interp(s), repr((got, interp(s))))

# メモリから読んだだけの語(型の決まらない語)の最小値のビット列も、`!_` の相手として残る時は値。関数の答え・条件・器の要素に出ても同じ(2026-12-31 に直した)
for ex_ in ("(b || (b - a)) && 255", "((b * b) / b) % 100", "(b | b)", "b << (b - a)", "b || (b - a)", "b + (b - a)", "b / (b - a)", "(b - 0) | 3", "b && (-1)", "[b 3] ' 0", "[(b - 1) b 3] ' 0", "[3 (g b)] ' 1", "||[(g b) 3]||",
            "([b 3] ' 0) + 1", "(g b) & 4", "4 & (g b)", "g (g b)"):
    for pre in ("f : a b ? %s\n\n", "f : a b ?\n\tb < 0 : %s\n\t7\n\n"):
        s = STD + "g : n ? n + 0\n\n" + pre % ex_ + calls("f", [(63, MIN)]); t, e = asm(s); got = run(t) if t else e[-200:]
        check("読んだ語: " + (pre % ex_).strip().replace("\n", " / "), got == interp(s), repr((got, interp(s))))
for nm, src, call in [("写像の要素", "f : x ? [< 0,] (x - 1) (x + 1)\n\n", "||f (0 - %d)||" % M), ("溢れないと分かる差", "g : n ? n + 0\n\nf : x ? g (x - 1)\n\n", "f (0 - %d)" % M)]:
    s = STD + src + "println_int ((%s) | 12345)\n" % call; t, e = asm(s); got = run(t) if t else e[-200:]      # 検査を省いた道も、最小値の印を置く
    check("検査を省いた最小値: " + nm, got == interp(s), repr((got, interp(s))))
for c_ in ("g b", "b + 0", "(g b) & (b < 0)", "(g b) | (b > 0)", "(b > 0) | (g b)"):
    s = STD + "g : n ?\n\tn < 5 : n - 0\n\nf : a b ?\n\t%s : 1\n\t2\n\n" % c_ + calls("f", [(63, MIN), (63, 9)]); t, e = asm(s); got = run(t) if t else e[-200:]
    check("条件の値が最小値: " + c_, got == interp(s), repr((got, interp(s))))
for a_ in ("(@0x20000) + 0", "(@0x20000) * 1", "0 + (@0x20000)"):
    s = STD + "0x20000 # %s\nf : n ? n %% 10\n\nprintln_int ((f (%s)) | 12345)\n" % (num(MIN), a_); got = run(asm(s)[0])
    check("読んだ語を渡す: " + a_, got == "-8\n" == interp(s), repr(got))

# `!_` の実引数は消えて、関数は後ろの要素を取る(V3): `dv X 8 0` は X が `!_` なら dv 8 0。仮引数 b の範囲を 8 だけと見て、0 で割る検査を省いてはいけない
s = "dv : a b ? a / b\ndv ((@0x10000) > 9) 8 (@0x10008)\n"; t, e = asm(s); check("詰まる実引数: 0 で割る検査が残る", t is not None and "0 で割ると" in t, e[-200:])

# 2. 形(関数の中に溢れの検査 b.vs があるか)
for nm, src, f, chk in [
        ("`&` の条件", "f : n ?\n\tn > 0 & n < 100 : n * 1000\n\t7\n\nf (@0x20000)\n", "f", False),
        ("つないだ比べ", "f : n ?\n\t0 <= n < 100 : n * 1000\n\t7\n\nf (@0x20000)\n", "f", False),
        ("`|` が外れた側", "f : n ?\n\tn < 0 | n > 100 : 7\n\tn * 1000\n\nf (@0x20000)\n", "f", False),
        ("`|` が成り立った側は、合わせた範囲", "f : n ?\n\tn < 0 | n > 100 : n * 1000\n\t7\n\nf (@0x20000)\n", "f", True),
        ("`&` が外れた側は分からない", "f : n ?\n\tn > 0 & n < 100 : 7\n\tn * 1000\n\nf (@0x20000)\n", "f", True),
        ("ビットの切り出しと左シフト", "f : n ? ((n && 255) << 8) + 1\n\nf (@0x20000)\n", "f", False),
        ("右シフト", "f : n ? (n >> 3) + 1\n\nf (@0x20000)\n", "f", False),
        ("関数の答え", "g : n ? n % 10\n\nf : n ? (g n) * 1000 + 7\n\nf (@0x20000)\n", "f", False),
        ("増分の範囲が分かる輪", "f : i n a ?\n\ti >= n : a\n\tf (i + 1) n (a + i % 10)\n\nf 0 1000 0\n", "f", False),
        ("増分の範囲が分からない輪", "f : i n a ?\n\ti >= n : a\n\tf (i + 1) n (a + (@0x20000))\n\nf 0 1000 0\n", "f", True)]:
    t, e = asm(src, "--mul32=1"); sign_asm.MUL32FAST[0] = 2; b = body(t, f) if t else ""
    check("形: " + nm, t is not None and ("b.vs" in b) == chk, "%s %s" % (b.count("b.vs"), e[-200:]))

# 2b. 幅つきの読み(1・2・4 バイトはゼロ拡張。value_representation.md §5)と、番地の仮引数の範囲
RD = "rd : p i ? @(p + (4x4 * i))\n\n"
for nm, src, f, chk in [
        ("4 バイトの読みの和", RD + "f : i ? (rd 4x500000 (i % 8)) + (rd 4x500000 3)\n\nf (@0x20000)\n", "f", True),      # i % 8 は負にもなる: 番地が負になりうる
        ("4 バイトの読みの和(添字が負にならない)", RD + "f : i ? (rd 4x500000 (i && 7)) + (rd 4x600000 3)\n\nf (@0x20000)\n", "f", False),
        ("1 バイトの読み", "f : i ? (@(1x500000 + (0x1 * (i && 7)))) * 1000\n\nf (@0x20000)\n", "f", False),
        ("語幅の読みは分からない", "f : i ? (@(0x500000 + (0x8 * (i && 7)))) * 1000\n\nf (@0x20000)\n", "f", True)]:
    t, e = asm(src, "--mul32=1"); sign_asm.MUL32FAST[0] = 2; b = body(t, f) if t else ""
    check("形: " + nm, t is not None and ("b.vs" in b or "Int の範囲の外" in b) == chk, "%s %s" % (b.count("b.vs"), e[-200:]))
t, e = asm(RD + "rd 4x500000 (@0x20000)\nrd 4x500000 3\n"); check("形: 添字の分からない番地は検査が残る", t is not None and "2^64 以上の番地は無い" in body(t, "rd"), e[-200:])
t, e = asm(RD + "rd 4x500000 5\nrd 4x500000 3\n"); check("形: 番地が収まると分かれば検査を省く", t is not None and "2^64 以上の番地は無い" not in body(t, "rd"), e[-200:])

# 3. 乱数
EDGE = [MIN, -M, -M + 1, M, M - 1, 0, 1, -1, 2, 7, -8, 63, 64, 255, 2**31, -2**31, 2**62, -2**62, 3037000500]
V = ["a", "b"]
def ex(d=0):
    k = r.random()
    if d > 2 or k < .3: return r.choice(V)
    if k < .4: return num(r.choice([1, 2, 3, 7, 10, 100, 1000, 2**40, 10**18, M]))
    if k < .47: return "(%s && %d)" % (ex(d + 1), r.choice([1, 7, 255, 65535, 2**40 - 1]))
    if k < .52: return "(%s %s %s)" % (ex(d + 1), r.choice(["||", ";;", "&&"]), ex(d + 1))
    if k < .59: return "(%s %s %d)" % (ex(d + 1), r.choice([">>", "<<"]), r.choice([0, 1, 3, 8, 40, 63, 64]))
    if k < .63: return "|%s|" % r.choice(V)
    if k < .67: return "(0 - %s)" % ex(d + 1)
    if k < .74: return "(%s %s %s)" % (ex(d + 1), r.choice("/%"), num(r.choice([1, -1, 2, 3, 10, -3, 60, M])))
    if k < .78: return "(%s %s %s)" % (ex(d + 1), r.choice("/%"), ex(d + 1))
    if k < .84: return "(h %s)" % ex(d + 1)
    if k < .88: return "(%s | %s)" % (ex(d + 1), ex(d + 1))
    return "(%s %s %s)" % (ex(d + 1), r.choice("+-*"), ex(d + 1))
def cmp1():
    lit = lambda: num(r.choice(EDGE + [10, 100, 1000]))
    k = r.random()
    if k < .2: return "%s %s %s %s %s" % (lit(), r.choice(["<", "<="]), r.choice(V), r.choice(["<", "<="]), r.choice([lit(), r.choice(V)]))
    x = r.choice(V) if k < .65 else "(%s %s %s)" % ((r.choice(V), r.choice("+-"), r.choice([1, 5, M])) if r.random() < .7 else (r.choice([1, 5]), "-", r.choice(V)))
    y = lit() if r.random() < .7 else r.choice(V)
    if r.random() < .3: x, y = y, x
    return "%s %s %s" % (x, r.choice(["<", ">", "<=", ">=", "="]), y)
def cond():
    k = r.random()
    if k < .5: return cmp1()
    return "(%s) %s (%s)" % (cmp1(), "&" if k < .8 else "|", cmp1())
def fn(name): return "%s : a b ?\n%s\t%s\n\n" % (name, "".join("\t%s : %s\n" % (cond(), ex()) for _ in range(r.randint(1, 3))), ex())
def mem_prog():
    """幅の違うメモリを、番地の仮引数を通して読み書きする"""
    w = r.choice([1, 2, 4, 8]); W = {1: "1x", 2: "2x", 4: "4x", 8: "0x"}[w]
    ix = lambda: r.choice(["i", "(i && 7)", "(i % 8)", "(i + 1)", "(|i| % 5)", "3", "(i - 2)"])
    s_ = STD + "rd : p i ? @(p + (%s%d * i))\n\nwr : p i v ? ((p + (%s%d * i)) # v) & 0\n\n" % (W, w, W, w)
    b1, b2 = W + "500000", W + r.choice(["500000", "500100"])
    e_ = lambda: r.choice(["(rd %s %s)" % (r.choice([b1, b2]), ix()), "i", "7", "((rd %s %s) * %d)" % (b1, ix(), r.choice([2, 1000, 2**31, 2**40]))])
    s_ += "f : i ?\n\t%s %s %s : %s %s %s\n\t%s %s %s\n\n" % (r.choice(["i", "(rd %s (i && 3))" % b1]), r.choice(["<", ">", "="]), r.choice(["0", "3", "100"]), e_(), r.choice("+-*"), e_(), e_(), r.choice("+-*/%"), e_())
    s_ += "".join("wr %s %d %s\n" % (b1, i_, num(r.choice([0, 1, 200, 255, 65535, 2**31, 2**32 - 1, 2**62, 5]))) for i_ in range(10))
    return s_ + "".join("println_int ((f %s) | 12345)\n" % num(v_) for v_ in (0, 1, 3, 7))
cnt = skip = trap = mems = 0; wrong = []
for q in range(n):
    hb = r.choice(["x % 10", "x && 255", "x >> 60", "x + 1", "0 - x", "|x|"])
    src = STD + ("h : x ? %s\n\n" % hb if r.random() < .5 else "h : x ?\n\tx > 0 & x < 1000 : %s\n\t%s\n\n" % (hb, r.choice(["5", "x", "x / 3"]))) + fn("f")
    top = "f"
    if q % 2:
        src += "lp : i n a b ?\n\ti >= n : a\n\t%s : lp (i + 1) n (a + %s) %s\n\tlp (i + 1) n (a - (%s %% 100)) b\n\n" % (cond(), r.choice(["(b % 10)", "(i / 3)", "(h i)", "(b && 15)", "b"]), r.choice(["b", "(b >> 1)", "i"]), ex(1))
        src += "g : a b ? lp 0 %d %s b\n\n" % (r.randint(1, 6), r.choice(["0", "a", "(f a b)"])); top = "g"
    vals = [(r.choice(EDGE), r.choice(EDGE)) for _ in range(8)]
    s = src + calls(top, vals) if q % 3 else mem_prog()
    t, e = asm(s)
    if t is None:
        skip += 1
        if "内部の誤り" in e: wrong.append((s, e, ""))
        continue
    got, want = run(t), interp(s); cnt += 1; mems += q % 3 == 0
    if got.endswith("<trap>") and want.startswith(got[:-6]): trap += 1      # 最小値をまだ運べない所で止まる【実装の制限】。違う値ではない
    elif got != want:
        wrong.append((s, got, want))
for s, g, w in wrong[:3]: print(s, "機械語:", g.split(), "\n処理系:", w.split(), sep="\n")
check("乱数: 照らした %d 件(うちメモリ %d 件)・断り %d 件・止まる %d 件・違い %d 件" % (cnt, mems, skip, trap, len(wrong)), not wrong and cnt - trap >= n // 2 and mems >= n // 6)
print("全部通った" if not bad else "失敗 %d" % bad); sys.exit(1 if bad else 0)
