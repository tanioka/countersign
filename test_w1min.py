"""test_w1min.py — 案 D の段 1(2026-12-26): `!_` にならない 1 語の Int が、印のビット列を Int の最小値(値)として持つ時の演算。
alpha1 V5 では最小値は値【仕様】。段 1 では、まだ 1 語の値に最小値を入れない【実装】。この試験は SIGN_W1MIN の入口で演算を直した形を出させ、
呼ぶ前の実引数を最小値に差し替えて(段 2 で実引数が運ぶ形を先に作る)、答えを、値域を -2^63 〜 2^63 - 1 とした Python の計算と比べる。
使い方: python3 test_w1min.py"""
import contextlib, io, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a64emu, sign_asm

MIN, MAX = -(1 << 63), (1 << 63) - 1
def rng(z): return z if MIN <= z <= MAX else None
def tdiv(a, b): q = abs(a) // abs(b); return q if (a < 0) == (b < 0) else -q
# (式(x は最小値、y は 2 つ目の実引数), y, Python の答え(None は `!_`))
CASES = [
    ("x + 0", 0, MIN), ("0 + x", 0, MIN), ("x - 0", 0, MIN), ("x * 1", 0, MIN), ("1 * x", 0, MIN),
    ("x + y", 0, MIN), ("y + x", 0, MIN), ("x - y", 0, MIN), ("x * y", 1, MIN), ("y * x", 1, MIN),
    ("x + 1", 0, MIN + 1), ("x + y", 5, MIN + 5), ("x - 1", 0, None), ("x - y", 1, None), ("x + (0 - 1)", 0, None), ("x + y", -1, None),
    ("x - y", -1, MIN + 1), ("x * 2", 0, None), ("x * y", -1, None), ("x * y", 2, None), ("x * x", 0, None), ("x + x", 0, None),
    ("x / (0 - 1)", 0, None), ("x / y", -1, None), ("x / y", 1, MIN), ("x / 2", 0, tdiv(MIN, 2)), ("x / y", 3, tdiv(MIN, 3)),
    ("x % y", -1, 0), ("x % y", 3, MIN - tdiv(MIN, 3) * 3), ("0 - x", 0, None), ("y - x", -1, MAX),
    ("-x", 0, None), ("|x|", 0, None), ("(x + 1) - 1", 0, MIN),     # 前は、1 度しか出ない式にも共有の印が付き、印を運ばずに止まっていた(2027-01-02)
]
GUARD = [f"\t(%s) < (0 - {MAX}) : 1", "\t(%s) < 0 : 2", "\t(%s) >= 0 : 3", "\t4"]
def code(v): return "終わり trap" if v == "STOP" else 4 if v is None else 1 if v == MIN else 2 if v < 0 else 3
bad = []
P = os.path.join(HERE, "tests", "_w1min.sn") if os.path.isdir(os.path.join(HERE, "tests")) else "/tmp/_w1min.sn"
def run1(e, y, row):
    """1 つの比べだけの本体(同じ式を何行にも書くと、出す側が式を 1 回にまとめる。まとめた式の最小値はまだ印を運ばない)"""
    src = "f : x y ?\n" + (GUARD[row] % e) + "\n\t4\n\nf ((@0x20000) + 0) 0\nf 5 %s\n" % (y if y >= 0 else "(0 - %d)" % -y)      # 読んだ語の呼びは、仮引数の範囲を広げるだけ
    open(P, "w").write(src)
    o, er = io.StringIO(), io.StringIO(); os.environ["SIGN_W1MIN"] = "1"      # 段 1 の入口だけ(--no-intmin と SIGN_W1MIN=1。返値の対は使わない)
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er): rc = sign_asm.main([P, "--no-lint", "--no-range", "--no-intmin"])
    finally: os.environ.pop("SIGN_W1MIN", None)
    if rc: return "出せない: " + er.getvalue()[-200:]
    t2, k = re.subn(r"\tmov x0, #5\s+// 実引数\(字面\)\n", "\tmovz x0, #0x8000, lsl #48  // 試験: 最小値を渡す\n", o.getvalue())
    if k != 1: return "実引数を差し替えられない"
    m = a64emu.Emu(t2, b"", 5_000_000); why = m.run()
    return a64emu.s64(m.r[0]) if why == "ret" else "終わり " + why
for e, y, want in CASES:
    got = 4
    for row in range(3):
        r_ = run1(e, y, row)
        if r_ != 4: got = r_; break
    ok = got == code(want)
    if not ok: bad.append(e)
    print(("ok  " if ok else "NG  ") + "%-14s y=%-3d 答え %s(期待 %s)" % (e, y, got, code(want)))
print("%d 件 NG" % len(bad) if bad else "全部 ok")
if os.path.exists(P): os.remove(P)
sys.exit(1 if bad else 0)
