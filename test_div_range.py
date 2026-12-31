#!/usr/bin/env python3
"""test_div_range.py — 割られる数の範囲が分かる時に、字面で割る所を掛け算 1 つとずらしにする(sign_asm.py の div_range、既定。--no-rangediv で切る)こと。
 1. 選ぶ数: range_magic の (k, m) が、Lean の RangeMagic.Good と同じ条件を満たし、並びの答えが 0 へ丸めた商と同じ(端と乱数。小さい範囲は全数)
 2. 形: 範囲が分かれば割り算の命令が出ない。分からない・広すぎる・旗を切った時は出る
 3. 答え: 機械語(a64emu.py)を、インタープリタ(--check-int)と比べる
 4. Lean: lean があれば RangeMagic.lean を検査する(sorry が無いこと)。SIGN_REQUIRE_LEAN=1 なら、lean が無いことを失敗にする
使い方: python3 test_div_range.py [種=1] [個数=60]"""
import contextlib, io, os, random, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, a64emu
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); NQ = int(sys.argv[2]) if len(sys.argv) > 2 else 60
D = tempfile.mkdtemp(); P = os.path.join(D, "t.sn"); bad = 0
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def tdiv(n, d): return abs(n) // abs(d) * (1 if (n < 0) == (d < 0) else -1)
def asm(src, *a):
    open(P, "w").write("`std.sn`@~\n" + src); o = io.StringIO(); e = io.StringIO()
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", *a])
    finally: sign_asm.RANGEDIV[0] = True
    return o.getvalue() if rc == 0 else None, e.getvalue()
def run(t):
    m = a64emu.Emu(t, b"", 20_000_000); why = m.run(); return bytes(m.out).decode() + ("" if why == "ret" else "<%s>" % why)
def part(t, f): return t.split("\n%s:\n" % f, 1)[1].split("\n\tret", 1)[0]
num = lambda v: str(v) if v >= 0 else "(-%d)" % -v

# 1. 選ぶ数
n = 0; ng = []
for _ in range(20000):
    d = r.choice([3, 5, 6, 7, 9, 10, 11, 12, 60, 100, 641, 1000, 3600, 10**9 + 7, 2**31 - 1, r.randrange(3, 1 << r.randrange(3, 32))])
    if not d & (d - 1): continue
    N = r.choice([1, d - 1, d, d + 1, 255, 10**6, 2 * 10**7, 2**31 - 1, 2**32 - 1, 2**40, r.randrange(1, 1 << r.randrange(1, 60))])
    km = sign_asm.range_magic(d, N)
    if km is None: continue
    k, m = km; n += 1
    if not (2**k < m * d and N * (m * d) < (N + 1) * 2**k and N * m < 2**63): ng.append((d, N, k, m)); continue
    for x in {0, 1, N, N - 1, N - N % d, max(0, N - N % d - 1), min(N, d), min(N, d - 1), r.randint(0, N)}:
        for y in (x, -x):
            if (y * m >> k) + (y < 0) != tdiv(y, d): ng.append((d, N, y))
check("選ぶ数: %d 組が Lean の条件を満たし、端と乱数で商と同じ" % n, not ng and n > 8000, str(ng[:3]))
check("選ぶ数: 小さい範囲は全数", all((y * m >> k) + (y < 0) == tdiv(y, d) for d in (3, 7, 10, 60, 100) for N in (99, 5000) for k, m in [sign_asm.range_magic(d, N)] for y in range(-N, N + 1)))

# 2. 形
GET = "\nprintln_int ((f (@0x20000)) | 5)\n"
for nm, src, args, want in [
        ("範囲が分かる(0 以上)", "f : n ?\n\t0 <= n < 1000000 : n / 60\n\t7\n", ("--rangediv",), "smull"), ("負にもなる", "f : n ?\n\t(-1000) < n < 1000 : n %% 7\n\t7\n".replace("%%", "%"), ("--rangediv",), "smull"),
        ("32 ビットに収まらない範囲", "f : n ?\n\t0 <= n < 4000000000 : n / 1000\n\t7\n", ("--rangediv",), "mul"), ("範囲が分からない", "f : n ? n / 60\n", ("--rangediv",), "sdiv"),
        ("積が 64 ビットに収まらない範囲", "f : n ?\n\t0 <= n < 100000000000 : n / 10\n\t7\n", ("--rangediv",), "sdiv"), ("自分を割って回る輪(桁を取り出す)", "f : n ? g n 0\n\ng : n a ?\n\tn = 0 : a\n\tg (n / 10) (a + (n % 10))\n", (), "sdiv"), ("範囲が広すぎる", "f : n ?\n\tn >= 0 : n / 60\n\t7\n", ("--rangediv",), "sdiv"), ("旗が無い(既定)", "f : n ?\n\t0 <= n < 1000000 : n / 60\n\t7\n", (), "smull"), ("旗を切る", "f : n ?\n\t0 <= n < 1000000 : n / 60\n\t7\n", ("--no-rangediv",), "sdiv")]:
    t, e = asm(src + GET, *args); b = part(t, "g" if "\ng :" in src else "f") if t else ""
    check("形: " + nm, bool(t) and "\t%s " % want in b and ("sdiv" in b) == (want == "sdiv"), b[-600:] + e[-200:])

# 3. 答え
bads = []; cnt = 0; used = 0
for q in range(NQ):
    d = r.choice([3, 7, 10, 60, 3600, 1000003, r.randrange(3, 5000), 2**31 - 1]) * r.choice([1, 1, -1]); d2 = r.choice([3, 10, 60, -7])
    hi = r.choice([10, 100, 86400, 10**6, 2**31 - 1, 2**31, 2**33, 10**12]); lo = r.choice([0, 0, -hi, -5, 3])
    if lo >= hi: lo = 0
    ds = num(d)
    ex = r.choice(["n / %s" % ds, "n %% %s" % ds, "(n / %s) + (n %% %s)" % (ds, ds), "((n / %s) %% %s) * 3" % (ds, num(d2)), "((n %% %s) / %s) - n" % (ds, num(d2)), "(n / %s) * %s" % (ds, ds)])
    src = "f : n ?\n\t%s <= n <= %d : %s\n\t7\n\ng : i n a ?\n\ti > n : a\n\tg (i + 1) n (a + ((i %% %s) / %s))\n\n" % (num(lo), hi, ex, ds, num(d2))
    vs = [lo, hi, lo + 1, hi - 1, 0, abs(d), abs(d) - 1, -abs(d), lo - 1, hi + 1] + [r.randint(lo, hi) for _ in range(4)]
    src += "".join("0x%x # %s\nprintln_int ((f (@0x%x)) | 5)\n" % (0x20000 + 8 * i, num(v), 0x20000 + 8 * i) for i, v in enumerate(vs)) + "println_int ((g %s 60 0) | 5)\n" % num(r.choice([0, -50, 1]))
    t, e = asm(src, "--rangediv")
    if t is None: bads.append((src, e)); continue
    cnt += 1; used += "範囲" not in e and ("smull" in part(t, "f") or "割られる数の大きさは" in part(t, "f"))
    want = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout
    got = run(t)
    if got != want: bads.append((src, got, want))
for b in bads[:2]: print(*b, sep="\n---\n")
check("答え: %d 本(うち掛け算を使った %d 本)がインタープリタと同じ" % (cnt, used), not bads and used >= NQ // 3)

# 4. Lean
lean = os.environ.get("SIGN_LEAN") or shutil.which("lean") or next((p for p in [os.path.expanduser("~/lean/bin/lean")] if os.path.exists(p)), None)
LF = os.path.join(HERE, "formal", "divmagic", "RangeMagic.lean")
if lean:
    p = subprocess.run([lean, LF], capture_output=True, text=True, timeout=600); out = p.stdout + p.stderr
    check("Lean: RangeMagic.lean を検査(エラー・sorry が無い)", p.returncode == 0 and "sorry" not in out and "error" not in out and "sorry" not in open(LF, encoding="utf-8").read(), out[-800:])
elif os.environ.get("SIGN_REQUIRE_LEAN") == "1": check("Lean: lean が見つからない", False)
else: print("飛ばす  Lean(lean が無い)")
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
