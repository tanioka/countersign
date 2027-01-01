#!/usr/bin/env python3
"""test_mul32.py — 値が 32 ビットに収まる時だけ短い掛け算を使う(sign_mul32.py、--mul32)こと。
 1. 形: 2 乗(既定)と小さい字面との積(--mul32)が、短い道と前の道(関数の後ろ)に分かれる。違う 2 つの数の積は前のまま。0 以上 2^31 未満と分かる数の余りは w の msub。旗が無ければ前のまま
 2. 答え: 32 ビットの端・溢れる端・最小値に着く値で、機械語(a64emu.py)を、旗の無い時(終わり方も)とインタープリタ(--check-int)と比べる
 3. 段だけの試験: x12・旗が後で読まれる列は、替えない
 4. Lean: lean があれば formal/divmagic/Mul32.lean を検査する(SIGN_REQUIRE_LEAN=1 なら、無いことを失敗にする)
使い方: python3 test_mul32.py [種=1] [個数=50]"""
import contextlib, io, os, random, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, sign_mul32, a64emu
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); NQ = int(sys.argv[2]) if len(sys.argv) > 2 else 50
P = os.path.join(tempfile.mkdtemp(), "t.sn"); bad = 0; M = (1 << 63) - 1
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def asm(src, *a):
    open(P, "w").write("`std.sn`@~\n" + src); o = io.StringIO(); e = io.StringIO()
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", *a])
    finally: sign_asm.MUL32FAST[0] = 2
    return o.getvalue() if rc == 0 else None, e.getvalue()
def run(t):
    m = a64emu.Emu(t, b"", 20_000_000); why = m.run(); return bytes(m.out).decode(), why
def part(t, f): return t.split("\n%s:\n" % f, 1)[1].split("\n\n", 1)[0]
num = lambda v: "((-%d) - 1)" % M if v == -M - 1 else str(v) if v >= 0 else "(-%d)" % -v

# 1. 形
IN = "\n0x20000 # 5\n0x20008 # 9\nprintln_int ((f (@0x20000) (@0x20008)) | 77)\n"
for nm, body, a, yes, no in [
        ("2 つの数の積(替えない)", "f : a b ? a * b\n", ("--mul32",), ("smulh",), ("smull", "sxtw")), ("2 乗の比べ(既定)", "f : a b ?\n\ta * a > b : 1\n\t0\n", (), ("smull x",), ()), ("字面との積(--mul32=1 では替えない)", "f : a b ? a * 3\n", ("--mul32=1",), ("smulh",), ("sbfx",)), ("字面との積(負にならない)", "f : a b ?\n\ta > 0 : a * 3\n\t7\n", ("--mul32",), ("tst x", "lsl #1"), ("sbfx",)),
        ("字面との積(3 倍)", "f : a b ? a * 3\n", ("--mul32",), ("sbfx", ", #0, #61", "lsl #1"), ("smull",)), ("字面との積(1000 倍)", "f : a b ? a * 1000\n", ("--mul32",), ("sbfx", ", #0, #53"), ("smull",)), ("切る", "f : a b ? a * a\n", ("--no-mul32",), ("smulh",), ("smull", "sxtw")), ("積(両方の範囲が分かる)", "f : a b ?\n\t0 <= a < 1000000 & 0 <= b < 1000000 : a * b\n\t7\n", ("--mul32",), ("smull x",), ("sxtw", "smulh")), ("余り(範囲が分かる)", "f : a b ?\n\t0 <= a < 1000000 & b > 0 : a % b\n\t7\n", (), ("msub w",), ("msub x",)),
        ("余り(範囲が分からない)", "f : a b ?\n\tb > 0 : a % b\n\t7\n", ("--mul32",), ("msub x",), ("msub w",)), ("余り(負になりうる)", "f : a b ?\n\t(-1000) < a < 1000 & b > 0 : a % b\n\t7\n", ("--mul32",), ("msub x",), ("msub w",))]:
    t, e = asm(body + IN, *a); b = part(t, "f") if t else ""
    check("形: " + nm, bool(t) and all(y in b for y in yes) and not any(y in b for y in no), b[-900:] + e[-200:])
t, e = asm("f : a b ? (a * 3) - (b * 2)\n" + IN, "--mul32"); check("形: 積が 2 つとも短い道になる", part(t, "f").count("sbfx x") >= 1 and part(t, "f").count("m0:") + part(t, "f").count("m1:") == 2 and "smulh" not in part(t, "f").split("\tret", 1)[0], part(t, "f"))
t, e = asm("f : a b ?\n\ta * a > b : 1\n\t0\n" + IN, "--mul32"); check("形: ふつうの道に smulh が無い", "smulh" not in part(t, "f").split("\tret", 1)[0])

# 2. 答え
B = 1 << 31; EDGE = [0, 1, -1, 2, 3, -3, B, B - 1, -B, -B - 1, B + 1, 2 * B, 2 * B - 1, -2 * B, M, M - 1, -M, -M - 1, 1 << 62, -(1 << 62), 1 << 60, (1 << 60) - 1, (1 << 60) + 1, -(1 << 60), -(1 << 60) - 1, M // 3, M // 3 + 1, -(M // 3) - 1, 3037000499, 3037000500, -3037000500, 46341, 10**9 + 7, (1 << 32) + 5, 3 << 40]
bads = []; cnt = used = 0
for q in range(NQ):
    k = r.random(); c = num(r.choice([2, 3, 4, 5, 7, 9, 17, 33, -1, -3, -5, 1000, 65537, B - 1, B, 10**12, 1 << 40, 1 << 61, M]))
    e_ = r.choice(["a * a", "a * a", "a * %s" % c, "(a * b) + a", "(a * b) * a", "(a * b) - (b * b)", "%s * b" % c, "(a * a) * %s" % c])
    if k < 0.4: body = "f : a b ? %s\n" % e_
    elif k < 0.65: body = "f : a b ?\n\t%s > b : 1\n\t%s = a : 2\n\ta < %s : 3\n\t4\n" % (e_, e_, e_)
    elif k < 0.8: body = "f : a b ?\n\t0 <= a <= %d & b != 0 : (a %% b) + (a * b)\n\t7\n" % r.choice([100, B - 1, B, 2 * B])
    else: body = "f : a b ? g 4 a b\n\ng : i x y ?\n\ti < 1 : x\n\tx * y > 1000000 : g (i - 1) (x - y) y\n\tg (i - 1) (x * y) (y + 1)\n"
    vs = [(r.choice(EDGE), r.choice(EDGE)) for _ in range(9)] + [(r.randint(-B, B), r.randint(-B, B))]
    src = body + "\n" + "".join("0x%x # %s\n0x%x # %s\nprintln_int ((f (@0x%x) (@0x%x)) | 12345)\n" % (0x20000 + 16 * i, num(x), 0x20008 + 16 * i, num(y), 0x20000 + 16 * i, 0x20008 + 16 * i) for i, (x, y) in enumerate(vs))
    t1, e1 = asm(src, *(["--mul32=1"] if q % 4 == 0 else [])); t0, e0 = asm(src, "--no-mul32")
    if t1 is None or t0 is None: bads.append((src, e1, e0)); continue
    cnt += 1; used += "sxtw" in t1 or "sbfx" in t1 or "\ttst x" in t1 or "msub w" in t1; w = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout
    a1, a0 = run(t1), run(t0)
    if a1 != a0 or (a1[0] != w if a1[1] == "ret" else not w.startswith(a1[0])): bads.append((src, a1, a0, w))
for b in bads[:2]: print(*b, sep="\n---\n")
check("答え: %d 本(短い道のある %d 本)が、旗なし・インタープリタと同じ" % (cnt, used), not bads and used >= cnt * 0.2, "違い %d 本" % len(bads))

# 3. 段だけ
SEQ = ["f:", "\tmul x11, x1, x1", "\tsmulh x12, x1, x1", "\tcmp x12, x11, asr #63", "\tccmp xzr, x11, #1, eq", "\tb.vs .L1"]
E_ = ["\tret", ".L1:", "\tadd x0, x12, #1", "\tret"]
for nm, after, n in [("ふつう", ["\tmov x0, x11"], 1), ("x12 が後で読まれる", ["\tmov x0, x12"], 0), ("旗が後で読まれる", ["\tcset x0, eq"], 0), ("x12 が書かれてから読まれる", ["\tmov x12, #1", "\tmov x0, x12"], 1),
                     ("輪の先で x12 が読まれる", ["\tcbz x3, .L2", "\tmov x0, x11", "\tret", ".L2:", "\tadd x0, x12, x11"], 0)]:
    o, k = sign_mul32.short_mul(SEQ + after + E_); check("段: " + nm, k == n and (n or o == SEQ + after + E_), "\n".join(o))

# 4. Lean
lean = os.environ.get("SIGN_LEAN") or shutil.which("lean") or next((p for p in [os.path.expanduser("~/lean/bin/lean")] if os.path.exists(p)), None)
LF = os.path.join(HERE, "formal", "divmagic", "Mul32.lean")
if lean:
    p = subprocess.run([lean, LF], capture_output=True, text=True, timeout=600); out = p.stdout + p.stderr
    check("Lean: Mul32.lean を検査(エラー・sorry が無い)", p.returncode == 0 and "sorry" not in out and "error" not in out and "sorry" not in open(LF, encoding="utf-8").read(), out[-800:])
elif os.environ.get("SIGN_REQUIRE_LEAN") == "1": check("Lean: lean が見つからない", False)
else: print("飛ばす  Lean(lean が無い)")
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
