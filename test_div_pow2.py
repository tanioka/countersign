#!/usr/bin/env python3
"""test_div_pow2.py — 2 の冪の字面で割る商・余り(sign_asm.py の div_pow2)が、割り算の命令を使わずに正しいこと。
商は 0 へ丸め、余りは割られる数の符号を持つ。ずらすだけ・下のビットを取るだけでは、負の数で答えがずれる。
 1. 形: 割り算の命令が出ない(2 の冪でない数と、--no-opt では出る)
 2. 答え: 値域の端・負の数・2 の冪のまわりと乱数を、Python の計算・インタープリタ(--check-int)・機械語(a64emu.py)で比べる
    (値は字面と、メモリを通した物の両方。Int と UInt、余りを 0・ほかの数と比べる条件、`!_` を割る形も)
使い方: python3 test_div_pow2.py [種=1]"""
import contextlib, io, os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, a64emu
M = 2**63 - 1; bad = 0; D = tempfile.mkdtemp(); r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
P = os.path.join(D, "t.sn")
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def asm(src, *a):
    open(P, "w").write("`std.sn`@~\n" + src); o = io.StringIO(); e = io.StringIO(); peep, opt = sign_asm.PEEP[0], os.environ.get("SIGN_OPT")
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", *a])
    finally:
        sign_asm.PEEP[0] = peep; sign_asm.DIVCONST[0] = False; os.environ.pop("SIGN_OPT", None)
        if opt is not None: os.environ["SIGN_OPT"] = opt
    return o.getvalue() if rc == 0 else None, e.getvalue()
def run(t):
    m = a64emu.Emu(t, b"", 20_000_000); why = m.run(); return bytes(m.out).decode(), why
def part(t, f): return t.split("\n%s:\n" % f, 1)[1].split("\n\tret", 1)[0]
num = lambda v: str(v) if v >= 0 else "(-%d)" % -v
def qr(a, b): q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1); return q, a - q * b

# 1. 形(2 の冪でない字面は、既定では sdiv。--divconst で掛け算とずらし)
GET = "\nprintln_int ((f (@0x20000)) | 5)\n"
for body, want, args in [("n / 2", 0, ()), ("n % 2", 0, ()), ("n / 1024", 0, ()), ("n % 1024", 0, ()), ("n / 1", 0, ()), ("n / 10", 1, ()), ("n % 3", 1, ()), ("n / 10", 0, ("--divconst",)), ("n % 3", 0, ("--divconst",)), ("n / (-2)", 1, ()), ("n / 2", 1, ("--no-opt",))]:
    t, e = asm("f : n ? %s\n%s" % (body, GET), *args); check("形: %s %s" % (body, " ".join(args)), t and (part(t, "f").count("div ") > 0) == bool(want), e[-200:])
t, e = asm("f : n ?\n\tn < 0 : 0\n\t(n / 8) + (n % 8)\n" + GET); b = part(t, "f"); check("形: 負にならないと分かれば、ずらすだけ", "lsr x0" in b and "asr" not in b and "#63" not in b, b)

# 2. 答え
ED = [0, 1, -1, 2, -2, 3, -3, 7, -7, 8, -8, 9, -9, M, M - 1, -M, -M + 1, 2**62, -2**62, 2**62 - 1, -2**62 - 1]
KS = [0, 1, 2, 3, 5, 12, 31, 32, 33, 61, 62]
for k in KS:
    d = 1 << k; vs = ED + [s * ((1 << k) + x) for s in (1, -1) for x in (-1, 0, 1)] + [r.randint(-M, M) >> r.randint(0, 62) for _ in range(6)]
    vs = list(dict.fromkeys(v for v in vs if abs(v) <= M)); c1 = r.choice([1, 3, 2, -1]); exp = []; L = []
    src = "q : n ? n / %d\n\nm : n ? n %% %d\n\nz : n ?\n\tn %% %d = 0 : 1\n\t0\n\ny : n ?\n\t0 != n %% %d : 1\n\t0\n\nw : n ?\n\tn %% %d = %s : 1\n\t0\n\ng : n ?\n\tn < 0 : 0 - 1\n\t(n / %d) ;; (n %% %d)\n\nv : n ? ((n > 0) / %d) | 9\n\nu : n ? ((n > 0) %% %d = 0) | 9\n\n" % (d, d, d, d, d, num(c1), d, d, d, d)
    for i, v in enumerate(vs):
        a = num(v)
        if i % 3: src += "0x%x # %s\n" % (0x20000 + 8 * i, a); a = "(@0x%x)" % (0x20000 + 8 * i)
        for f in "qmzywg": src += "println_int ((%s %s) | 5)\n" % (f, a)
        q, m = qr(v, d); exp += [q, m, int(m == 0), int(m != 0), int(m == c1), -1 if v < 0 else q ^ m]
    src += "".join("println_int (%s %s)\n" % (f, num(x)) for x in (40, -40) for f in "vu")
    exp += [40 // d, 0 if 40 % d == 0 else 9]
    t, e = asm(src)
    if t is None: check("商と余り: %d" % d, False, e[-300:]); continue
    got, why = run(t); n_ = len(exp); g = got.split("\n")
    p = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout
    to, _ = asm(src, "--no-opt"); go, _ = run(to)
    df = [(i, x, y) for i, (x, y) in enumerate(zip(exp, g)) if str(x) != y][:4]
    check("商と余り: %d(%d 個)" % (d, n_), why == "ret" and g[:n_] == [str(x) for x in exp] and got == p == go, "ずれ %r 処理系と同じ %s --no-opt と同じ %s" % (df, got == p, got == go))

# UInt(`0r`): 上の半分も値
U = [0, 1, 5, 2**63 - 1, 2**63, 2**63 + 5, 2**64 - 1]
F = lambda d: "q%d : n ? n / %d\n\nm%d : n ? n %% %d\n\n" % (d, d, d, d)
DS = (1, 2, 8, 16, 2**62); src = "is : a b ?\n\ta = b : 1\n\t0\n\n" + "".join(F(d) for d in DS)
for d in DS: src += "".join("println_int (is (q%d 0r%x) 0r%x)\nprintln_int (is (m%d 0r%x) 0r%x)\nprintln_int (is (m%d 0r%x) 0r%x)\n" % (d, v, v // d, d, v, v % d, d, v, v % d + 1) for v in U)
t, e = asm(src)
if t is None: check("UInt", False, e[-300:])
else:
    got, why = run(t); p = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout
    check("UInt(%d 個)" % (3 * len(U) * len(DS)), why == "ret" and got == p == "1\n1\n0\n" * (len(U) * len(DS)) and "UInt の商" not in t, "%r\n%r" % (got, p))
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
