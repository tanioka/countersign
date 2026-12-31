#!/usr/bin/env python3
"""test_ovf_jump.py — 比べの項の和・差・積が溢れたら、`!_` を作らずに外れの道へ直に飛ぶ(sign_asm.py の ovf_jump、既定。--no-ovfjump で切る)こと。
 1. 形: 飛べる所では「`!_` か」の比べが消え、冷たい道が外れの道へ飛ぶ。右の項に呼びがある左の項・`!_` になりうる項・旗を切った時は前のまま
 2. 答え: 溢れる・溢れない・最小値に着く値で、機械語(a64emu.py)をインタープリタ(--check-int)と比べる。旗を切った時とは、終わり方(罠 7)と溢れの印も同じ
 3. 最適化の段 avail: 溢れの冷たい道が、前のブロックで分かっているコピーを使う(冷たい道だけのための mov が、ふつうの道に残らない)
使い方: python3 test_ovf_jump.py [種=1] [個数=60]"""
import contextlib, io, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, a64emu
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); NQ = int(sys.argv[2]) if len(sys.argv) > 2 else 60
P = os.path.join(tempfile.mkdtemp(), "t.sn"); bad = 0; M = (1 << 63) - 1
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def asm(src, *a):
    open(P, "w").write("`std.sn`@~\n" + src); o = io.StringIO(); e = io.StringIO()
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", *a])
    finally: sign_asm.OVFJUMP[0] = sign_asm.PEEP[0] = True
    return o.getvalue() if rc == 0 else None, e.getvalue()
def run(t):
    m = a64emu.Emu(t, b"", 20_000_000); why = m.run(); return bytes(m.out).decode(), why
def part(t, f): return t.split("\n%s:\n" % f, 1)[1].split("\n\n", 1)[0]
def interp(): return subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout
num = lambda v: "((-%d) - 1)" % M if v == -M - 1 else str(v) if v >= 0 else "(-%d)" % -v
NI = "movz x13, #0x8000, lsl #48  // __"; JP = "との比べは外れ(V6)"

# 1. 形
IN = "\n0x20000 # 5\n0x20008 # 9\nprintln_int ((f (@0x20000) (@0x20008)) | 77)\n"
for nm, src, a, jump in [
        ("左の積", "f : a b ?\n\ta * a > b : 1\n\t0\n", (), True), ("右の和", "f : a b ?\n\tb < a + b : 1\n\t0\n", (), True), ("等しい", "f : a b ?\n\ta - b = 3 : 1\n\t0\n", (), True),
        ("旗を切る", "f : a b ?\n\ta * a > b : 1\n\t0\n", ("--no-ovfjump",), False), ("最適化を切る", "f : a b ?\n\ta * a > b : 1\n\t0\n", ("--no-opt",), False),
        ("左の積、右に呼び(右も評価する)", "g : x ?\n\tx > 3 : g (x - 1)\n\tx\n\nf : a b ?\n\ta * a > g b : 1\n\t0\n", (), False)]:
    t, e = asm(src + IN, *a); b = part(t, "f") if t else ""
    check("形: " + nm, bool(t) and (JP in b) == jump, b[-900:] + e[-200:])
t, e = asm("f : a b ?\n\ta * a > b : 1\n\t0\n" + IN); b = part(t, "f").split(":\n", 1)[0]
check("形: ふつうの道に「`!_` か」の比べが無い", NI not in part(t, "f"), part(t, "f"))
hot = part(t, "f").split("\tret", 1)[0]
check("段 avail: 冷たい道だけのための mov が、ふつうの道に残らない", not re.search(r"\tmov x(9|10), x", hot), hot)

# 2. 答え
EDGE = [0, 1, -1, 2, -2, 3, M, M - 1, -M, -M - 1, 1 << 62, -(1 << 62), (1 << 62) - 1, 1 << 32, -(1 << 32), 3037000499, 3037000500, -3037000500, 1 << 31, 10, -7]
def term(d=1):
    k = r.random()
    if d == 0 or k < 0.25: return r.choice(["a", "b", "a", "b", num(r.choice([0, 1, 2, 3, -1, 7, 1000, M, -M, 1 << 62]))])
    return "(%s %s %s)" % (term(0), r.choice("+-*"), term(d - 1 if r.random() < 0.4 else 0))
CMP = ["<", "<=", ">", ">=", "=", "!=", "==", "!=="]
def cond():
    k = r.random()
    if k < 0.6: return "%s %s %s" % (term(), r.choice(CMP), term())
    if k < 0.75: return "%s < %s <= %s" % (term(), term(), term())
    if k < 0.9: return "(%s %s %s) %s (%s %s %s)" % (term(), r.choice(CMP), term(), r.choice("&|"), term(), r.choice(CMP), term())
    return "!(%s %s %s)" % (term(), r.choice(CMP), term())
bads = []; cnt = jumps = traps = ref = 0
for q in range(NQ):
    k = r.random()
    if k < 0.7: body = "f : a b ?\n\t%s : 1\n\t%s : 2\n\t0\n" % (cond(), cond())
    elif k < 0.85: body = "f : a b ? ((%s %s %s) & 5) | 6\n" % (term(), r.choice(CMP), term())
    else: body = "f : a b ?\n\t%s : a\n\tb = 0 : 4\n\tf (a / 2) (b / 2)\n" % cond()
    vs = [(r.choice(EDGE), r.choice(EDGE)) for _ in range(9)]
    src = body + "\n" + "".join("0x%x # %s\n0x%x # %s\nprintln_int ((f (@0x%x) (@0x%x)) | 12345)\n" % (0x20000 + 16 * i, num(x), 0x20008 + 16 * i, num(y), 0x20000 + 16 * i, 0x20008 + 16 * i) for i, (x, y) in enumerate(vs))
    t1, e1 = asm(src); t0, e0 = asm(src, "--no-ovfjump")
    if t1 is None or t0 is None:
        ref += 1
        if (t1 is None) != (t0 is None): bads.append((src, "片方だけ断った", e1, e0))
        continue
    cnt += 1; jumps += JP in t1; w = interp(); g1, y1 = run(t1); g0, y0 = run(t0)
    if (g1, y1) != (g0, y0): bads.append((src, "旗の有無で違う", g1, y1, g0, y0)); continue
    if y1 != "ret": traps += 1; ok = w.startswith(g1)
    else: ok = g1 == w
    if not ok: bads.append((src, "インタープリタと違う", g1, y1, w))
for b in bads[:2]: print(*b, sep="\n---\n")
check("答え: %d 本(飛びを使った %d 本、最小値の罠で止まった %d 本、断った %d 本)" % (cnt, jumps, traps, ref), not bads and jumps > cnt // 2, "違い %d 本" % len(bads))
# 左の項が溢れて、右の項に呼びがある: 旗の有無で同じ(コンパイラは右の項も評価する。インタープリタは評価しない: 前からの食い違い、docs/interp_vs_compiler.md)
src = "g : x ? println_int x\n\nf : a b ?\n\ta * a > g b : 1\n\t0\n\n0x20000 # %d\n0x20008 # 9\nprintln_int ((f (@0x20000) (@0x20008)) | 77)\n" % M
t, e = asm(src)
t0, e0 = asm(src, "--no-ovfjump")
check("左の項が溢れて、右の項に呼びがある: 旗の有無で同じ", bool(t and t0) and run(t) == run(t0), str((run(t), run(t0))))
# 溢れの印(V11)は残る
t, e = asm("f : a b ?\n\ta * a > b : 1\n\t0\n" + IN.replace("# 5", "# %d" % M))
check("溢れの印 _sign_iovf を、冷たい道で前と同じく置く", "_sign_iovf]" in part(t, "f") and run(t) == ("0\n", "ret"), str(run(t)))
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
