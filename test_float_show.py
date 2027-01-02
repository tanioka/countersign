#!/usr/bin/env python3
"""test_float_show.py — --target=linux の試験用の印字(SIGN_SHOW_LAST=1)で、答えの Float をインタープリタと同じ綴りで出す(docs/external_form.md)。

コンパイルしたプログラムは、ふつうは最後の行の値を出さない(V9)。ここは、インタープリタと機械語の答えを比べるための印字だけの段。
数(-0.0・inf・nan・`!_`)・Int か Float かが実行で決まる数・Float の並び・Vector・文字や数と混ざる並び・Float の行のある入れ子を見る。
python3 test_float_show.py [乱数の数]"""
import contextlib, io, os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import emu_cpu, sign_asm, sign_interp as S
P = os.path.join(tempfile.mkdtemp(), "t.sn"); n = bad = cut = 0
def machine(src):
    open(P, "w", encoding="utf-8").write(src + "\n"); o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", "--target=linux"])
    if rc: return "断り " + sign_asm.refusal_line(e.getvalue())
    try: return emu_cpu.run_asm(o.getvalue(), linux=True)[1].rstrip("\n")
    except Exception as x: return "壊れ " + repr(x)[:80]
def interp(src):
    open(P, "w", encoding="utf-8").write(src + "\n")
    return subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout.rstrip("\n")
def check(src, want=None, may_cut=False):
    """want: 手で書いた答え。無ければインタープリタの答えと比べる。may_cut: コンパイラが断ってよい"""
    global n, bad, cut; n += 1; i, m = interp(src), machine(src)
    if may_cut and m.startswith("断り"): cut += 1; return
    if (want is not None and i != want) or m != i or not i: bad += 1; print("NG  %r 期待 %r / インタープリタ %r / 機械語 %r" % (src, want, i, m))
M = "0x10000 # 7\n"; X = "(@0x10000)"
for src, want in [
    ("7.0 / 2", "3.5"), ("0.1 + 0.2", "0.30000000000000004"), ("1.0 / 0.0", "inf"), ("-1.0 / 0.0", "-inf"), ("0.0 / 0.0", "nan"), ("0.0 * (0.0 - 1.0)", "-0.0"), ("0.0", "0.0"),
    ("1000000000000000000000.0", "1000000000000000000000.0"), ("0.00001 / 3.0", "0.0000033333333333333337"), ("-7.25", "-7.25"), ("(3.5 < 2.0)", "!_"), ("0r5 + 1.5", "6.5"),
    (M + "k : x ? x / 2.0\nk " + X, "3.5"), (M + "k : x ? (x * 0.0) * (0.0 - 1.0)\nk " + X, "-0.0"), (M + "k : x ? (x > 9) & (x * 1.5)\nk " + X, "!_"),      # 走らせる時に決まる数
    ("f : x ? (x > 2 & 1.5) | x\nf 1", "1"), ("f : x ? (x > 2 & 1.5) | x\nf 3", "1.5"), (M + "k : x ? (x > 2 & 1.5) | x\nk " + X, "1.5"), (M + "k : x ? (x > 9 & 1.5) | x\nk " + X, "7"),      # Int か Float かが実行で決まる
    ("x : 1.5 2.5\nx", "[1.5 2.5]"), ("2.5 3", "[2.5 3.0]"), ("[* 1.5,] 1 2 3", "[1.5 3.0 4.5]"), (M + "k : x ? x (x * 1.5)\nk " + X, "[7.0 10.5]"), (M + X + " (" + X + " * 1.5) 3", "[7.0 10.5 3.0]"),
    (M + X + " ((" + X + " > 9) & 2.5) 3", "[7 3]"), (M + X + " ((" + X + " > 3) & 2.5) 3", "[7.0 2.5 3.0]"), ("\\a 2.5 3", "`a2.53`"),
    ("[1.0 2.0 3.0 4.1]", "[1.0 2.0 3.0 4.1]"), ("[1.0 2.0 3.0 4.1] + [1.0 2.0 3.0 4.1]", "[2.0 4.0 6.0 8.2]"),      # Vector
    ("[1 2.5 , 3]", "[[1.0 2.5] [3.0]]"), ("1.5 2.5 , 3.5", "[[1.5 2.5] [3.5]]"), ("xs : 1 2 , 3.5 4\nxs", "[[1 2] [3.5 4.0]]"), ("1.5 , 2 3", "[[1.5] [2 3]]"), ("1 2 , 3.5", "[[1 2] [3.5]]"), (M + X + " 2.5 , 3", "[[7.0 2.5] [3.0]]"),      # 前は Float の行を、ビット列の整数で出していた
    ("xs : 1.5 2.5 , 3 4\nxs ' 1", "[3 4]"), ("y : 1.5\nx : 1 2 , 3 4\nk : a ? a * y\nk 2\nx", "[[1 2] [3 4]]"),
]: check(src, want)
r = random.Random(int(os.environ.get("SEED", "327")))
def num():
    k = r.randrange(6)
    return str(r.randrange(-99, 100)) if k == 0 else S.float_text(r.choice([0.0, -0.0, 0.1, 0.5, 2.5, 1e-7, 1e22, 123456789.125, 5e-324, 1.7976931348623157e308])) if k == 1 else S.float_text(round(r.uniform(-50, 50), r.randrange(1, 5)))
def atom(): return r.choice([num, num, lambda: "(%s * %s)" % (X, num()), lambda: "(%s %s %s)" % (num(), r.choice("+-*/"), S.float_text(r.choice([0.5, 3.0, 0.7]))), lambda: "((%s > %d) & %s)" % (X, r.choice([3, 9]), num())])()
for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 60):
    row = lambda: " ".join(atom() for _ in range(r.randrange(1, 4)))
    check(M + r.choice([atom, row, row, lambda: row() + " , " + row(), lambda: "xs : %s , %s\nxs" % (row(), row()), lambda: "k : x ? %s\nk %s" % (row().replace(X, "x"), X)])(), may_cut=True)
print("%d 件(コンパイラの断り %d)" % (n, cut)); print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
