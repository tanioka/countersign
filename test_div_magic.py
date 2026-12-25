#!/usr/bin/env python3
"""test_div_magic.py — 2 の冪でない字面で割る商・余り(sign_asm.py の div_const)が、割り算の命令を使わずに正しいこと。
商は smulh(掛ける数 m)・(m ≥ 2^63 なら足す)・asr・負なら 1 を足す、余りは msub。正しさは Lean で証明した(formal/divmagic/DivMagic.lean)。
 1. 掛ける数の条件: div_magic が選ぶ (m, s) が、Lean の Good と同じ条件を満たす(小さい数は全部、大きい数は乱数と端)。
    Lean の条件をそのまま Python で読み直し、選び方の上限(s ≤ ⌈log2 d⌉ − 1、DivMagic.good_of)も確かめる
 2. 命令の並びの答え: Lean の seqQ と同じ手順を Python で 64 ビットのまま計算し、値域の端と乱数で 0 へ丸めた商と比べる
 3. 形: 割り算の命令が出ない(--no-opt では出る)
 4. 答え: 機械語(a64emu.py)を、インタープリタ(--check-int)・--no-opt と比べる(値は字面とメモリを通した物、割る数は正と負)
 5. Lean: lean があれば DivMagic.lean を検査する(sorry が無いこと)。SIGN_REQUIRE_LEAN=1 なら、lean が無いことを失敗にする
使い方: python3 test_div_magic.py [種=1]"""
import contextlib, io, os, random, shutil, subprocess, sys, tempfile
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
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", "--divconst", *a])      # 掛け算とずらしは --divconst で入る
    finally:
        sign_asm.PEEP[0] = peep; sign_asm.DIVCONST[0] = False; os.environ.pop("SIGN_OPT", None)
        if opt is not None: os.environ["SIGN_OPT"] = opt
    return o.getvalue() if rc == 0 else None, e.getvalue()
def run(t):
    m = a64emu.Emu(t, b"", 50_000_000); why = m.run(); return bytes(m.out).decode(), why
def part(t, f): return t.split("\n%s:\n" % f, 1)[1].split("\n\tret", 1)[0]
num = lambda v: str(v) if v >= 0 else "(-%d)" % -v
def tdiv(a, b): return abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
pow2 = lambda a: a & (a - 1) == 0

# 1. 掛ける数の条件
DS = [d for d in range(3, 5000) if not pow2(d)] + [10**9 + 7, 10**18 + 9, M, M - 1, 2**62 + 1, 2**62 - 1, 3 * 2**60, 2**32 + 1, 641, 6700417, 1000000]
DS += [d for d in (r.randint(3, M) >> r.randint(0, 60) for _ in range(3000)) if d >= 3 and not pow2(d)]
fail = [d for d in DS if not (lambda ms: 0 <= ms[0] < 2**64 and sign_asm.div_magic_good(d, *ms) and ms[1] <= (d - 1).bit_length() - 1)(sign_asm.div_magic(d))]
check("掛ける数: %d 個の割る数で、Lean の Good の条件・m < 2^64・s ≤ ⌈log2 d⌉ − 1" % len(DS), not fail, fail[:5])
def good_lean(d, m, s):                                   # Lean の定義を字のとおりに: 2 ≤ d ∧ 2^(64+s) < m*d ∧ m*d ≤ 2^(64+s) + 2^(s+1)
    return 2 <= d and 2 ** (64 + s) < m * d and m * d <= 2 ** (64 + s) + 2 ** (s + 1)
check("掛ける数: sign_asm.div_magic_good は Lean の Good と同じ(選んだ数と、1 ずらした数で)",
      all(sign_asm.div_magic_good(d, m + e, s) == good_lean(d, m + e, s) for d in DS[:3000] for (m, s) in [sign_asm.div_magic(d)] for e in (-1, 0, 1)))

# 2. 並びの答え(Lean の seqQ を 64 ビットのまま): smulh・add・asr・符号の 1・neg
def wrap(x): x &= 2**64 - 1; return x - 2**64 if x >= 2**63 else x
def seq(n, d):
    a = abs(d); m, s = sign_asm.div_magic(a); M_ = wrap(m)
    t = (n * M_) >> 64                                  # smulh: 符号つきの積の上の 64 ビット
    if m >= 2**63: t = wrap(t + n)                      # add
    t = t >> s                                          # asr
    q = wrap(t + ((t >> 63) & 1))                       # add q, t, t, lsr #63
    return wrap(-q) if d < 0 else q
NS = [0, 1, -1, 2, -2, M, -M, -M - 1, M - 1, -M + 1, 2**62, -2**62]
bad_seq = []
for d in DS[:4000:7] + [-d for d in DS[:4000:11]]:
    ns = NS + [k * abs(d) + e for k in (1, -1, 2, -2, M // abs(d), -(M // abs(d))) for e in (-1, 0, 1)] + [r.randint(-M - 1, M) for _ in range(20)]
    for n in ns:
        if -2**63 <= n < 2**63 and seq(n, d) != tdiv(n, d): bad_seq.append((n, d))
check("並び: 値域の端(-2^63 も)・割る数の倍数のまわり・乱数で、0 へ丸めた商と同じ", not bad_seq, bad_seq[:5])

# 3. 形
GET = "\nprintln_int ((f (@0x20000)) | 5)\n"
for body, want, args in [("n / 3", 0, ()), ("n % 7", 0, ()), ("n / 10", 0, ()), ("n % 1000000007", 0, ()), ("n / (-3)", 0, ()), ("n % (-10)", 0, ()),
                         ("n / 9223372036854775807", 0, ()), ("n / 7", 1, ("--no-opt",)), ("n / (-4)", 1, ())]:
    t, e = asm("f : n ? %s\n%s" % (body, GET), *args); check("形: %s %s" % (body, " ".join(args)), t and (part(t, "f").count("div ") > 0) == bool(want), e[-200:])
t, e = asm("f : n ?\n\tn < 0 : 0\n\tn / 7\n" + GET); b = part(t, "f"); check("形: 負にならないと分かれば、符号の 1 を足さない", "smulh" in b and "#63" not in b, b)
t, e = asm("g : n d ?\n\tn < 10 : d\n\tg (n / 10) (d + 1)\n\nprintln_int (g (@0x20000) 1)\n"); b = part(t, "g")
lp = b.split("\n.L", 1)[1] if "\n.L" in b else ""
check("形: ループの中で同じ数で割ると、掛ける数の組み立て(movz・movk)はループの前に出る(sign_opt の licm)", "movk" in b.split("\n.L", 1)[0] and "movk" not in lp and "smulh" in lp, b)

# 4. 答え(機械語・インタープリタ・--no-opt)
for d in [3, 5, 6, 7, 10, 11, 12, 25, 100, 641, 1000, 10**9 + 7, 2**32 + 1, 2**62 + 1, M, -3, -7, -10, -1000, -M] + [r.choice(DS[3000:]) * r.choice((1, -1)) for _ in range(5)]:
    a = abs(d)
    vs = [0, 1, -1, 2, -2, M, -M, M - 1, -M + 1] + [k * a + e for k in (1, -1, 3, -3) for e in (-1, 0, 1)] + [r.randint(-M, M) >> r.randint(0, 62) for _ in range(8)]
    vs = list(dict.fromkeys(v for v in vs if abs(v) <= M)); exp = []
    src = "q : n ? n / %s\n\nm : n ? n %% %s\n\nz : n ?\n\tn %% %s = 0 : 1\n\t0\n\n" % (num(d), num(d), num(d))
    for i, v in enumerate(vs):
        x = num(v)
        if i % 3: src += "0x%x # %s\n" % (0x20000 + 8 * i, x); x = "(@0x%x)" % (0x20000 + 8 * i)
        for f in "qmz": src += "println_int ((%s %s) | 5)\n" % (f, x)
        q = tdiv(v, d); rm = v - q * d; exp += [q, rm, int(rm == 0)]
    t, e = asm(src)
    if t is None: check("商と余り: %d" % d, False, e[-300:]); continue
    got, why = run(t); n_ = len(exp); g = got.split("\n")
    p = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout
    to, _ = asm(src, "--no-opt"); go, _ = run(to)
    df = [(i, x, y) for i, (x, y) in enumerate(zip(exp, g)) if str(x) != y][:4]
    check("商と余り: %d(%d 個、割り算の命令 %d)" % (d, n_, part(t, "q").count("div ") + part(t, "m").count("div ")),
          why == "ret" and g[:n_] == [str(x) for x in exp] and got == p == go and "div " not in part(t, "q") + part(t, "m"),
          "ずれ %r 処理系と同じ %s --no-opt と同じ %s" % (df, got == p, got == go))

# 5. Lean
lean = os.environ.get("SIGN_LEAN") or shutil.which("lean") or (os.path.expanduser("~/lean/bin/lean") if os.path.exists(os.path.expanduser("~/lean/bin/lean")) else None)
LF = os.path.join(HERE, "formal", "divmagic", "DivMagic.lean")
if lean:
    rr = subprocess.run([lean, LF], capture_output=True, text=True, timeout=600)
    out = rr.stdout + rr.stderr
    check("Lean: DivMagic.lean を検査(エラー・sorry が無い)", rr.returncode == 0 and "sorry" not in out and "error" not in out, out[-800:])
    check("Lean: 証明に sorry を書いていない", "sorry" not in open(LF, encoding="utf-8").read())
elif os.environ.get("SIGN_REQUIRE_LEAN") == "1": check("Lean: lean が見つからない", False)
else: print("飛ばす  Lean(lean が無い)")
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
