"""test_sir.py — SIR(sign_sir.py)の別の道の試験(signet-ring)。
SIR は countersign で作られた、strict の読みを木の形に書き出した中間表現。signet-ring では `--asm --via-sir` で選んだ時だけ通る別の道で、
SIR に下げられない形・signet-ring の読みと分かれる形は Unsup で断り、ふつうの道で出す。ここでは次を見る:
  - SIR の評価が、signet-ring のインタープリタ(--strict)と同じ答え(乱数と、countersign の試験から取った見本)
  - signet-ring の読みと分かれる形(Address・UInt の字面、部分適用、値の口に器を渡す呼び、関数の呼びを含む並び)は下げない
  - --via-sir の道の機械語が、インタープリタと同じ答え(乱数。a64emu.py で整数と `!_` を見る)
  - 旗の動き(付けた時だけ SIR を通し、どちらの道かを標準エラーに出す)
使い方: python3 test_sir.py"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import sign_interp as S, sign_sir as R, fuzz_sir as F
from fixblank import fix

def fuzz(*args, timeout=3000):
    r = subprocess.run([sys.executable, os.path.join(HERE, "fuzz_sir.py"), *args], capture_output=True, text=True, timeout=timeout, cwd=HERE)
    assert r.returncode == 0, " ".join(args) + "\n" + r.stdout[-1500:]

def test_range():
    assert R.I64_MIN == -(2**63 - 1)

def test_fuzz_front_all_modes():
    # SIR の評価と signet-ring の --strict の評価器を、乱数のプログラムで比べる
    for mode in ("", "--lists", "--flows", "--defaults", "--names", "--partial", "--strings", "--structs", "--floats", "--novoid"):
        fuzz("300", "7", *([mode] if mode else []))

def test_fuzz_via_sir_asm():
    # --via-sir の道の機械語(a64emu.py)と評価器を比べる
    for mode in ("", "--partial", "--flows", "--lists"):
        fuzz("40", "5", "--asm", "--sir-only", *([mode] if mode else []))

# countersign の test_sir.py から取った見本。答えは書かず、SIR の評価とインタープリタ(--strict)を比べる(下げない形は数えるだけ)
SAMPLES = [
    "s : `abc`\n||s||\n", "\\a\n", "s : `abc`\ns ' 1\n", "s : `abc`\ns ' -1\n", "s : `abc`\ns ' 5\n", "s : `abc`\ns + 1\n",
    "s : `abc`\n5 + (s + 1)\n", "s : `abc`\ns * 2\n", "s : `abc`\ns * 0\n", "s : `abc`\ns * -1\n", "s : `abc`\n2 * s\n",
    "s : `abc`\n||s * 3||\n", "s : `abc`\n(s ' 1) + 1\n", "\\a - \\b\n", "3 * \\a\n", "\\a * 3\n", "\\a + \\b\n", "\\a + 100\n", "\\a - 97\n",
    "g : x y ? x + y\n||g 1||\n", "f : x ? ||x||\nf `abcd`\n", "f : x ? x ' 1\nf `abc`\n", "f : x ? x + 1\nf `abc`\n",
    "p :\n\ta : 1\n\tb : 2\n\tc : 7\np ' a\n", "p :\n\ta : 1\n\tb : 2\n\tc : 7\np ' 3\n", "p :\n\ta : 1\n\tb : 2\n\tc : 7\n||p||\n",
    "Pt : x y ? [\n\tl : x\n\tn : x + y\n]\n(Pt 3 4) ' n\n", "x : 5\nx : 6\nx\n", "a : 1\na : 2\nb : 7\nb + a\n",
    "Point : x y ? [\n\tx : x + 1\n\ty : y\n]\n(Point 3 2) ' x\n",
    "1.5 + 2\n", "3 / 2\n", "1 < 1.5\n", "2.5 < 1.5\n", "0.0 & 7\n", "[3 4 5] ' 1.5\n", "||__||\n",
    "[1 2] * 2\n", "||[1 2] * 3||\n", "[1 2] + 1\n", "5 + ([1 2] + 1)\n",
    "g : x ? x + 1\nsb : a b ? a - b\n(sb 10 (3 > 5)) (g __) 5\n", "g : x ? x + 1\nsb : a b ? a - b\n(g __) (sb 10 (3 > 5)) 5\n",
    "f : x y ?\n\tx > y : x / y\n\tx + 1\nf 3 4\n", "f : n ?\n\tn < 2 : n\n\t(f (n - 1)) + (f (n - 2))\nf 15\n",
]

def test_samples_agree_with_interpreter():
    lowered = 0
    for src in SAMPLES:
        t = fix(src)
        b = F.obs_sir(t)
        if b[0] == "unsup": continue
        lowered += 1
        a = F.obs_strict(t)
        if a[0] in ("refuse", "other") or b in (("partial",), ("fuel",)): continue
        assert a == b, (src, "インタープリタ", a, "SIR", b)
    assert lowered >= 20, lowered

def test_refuse_signet_ring_readings():
    # signet-ring の読みと分かれる形は下げない(Unsup)
    for src in ("0x10 + 0x4\n", "1 0x10\n", "0r1 + 0r2\n", "0b101\n",                      # Address・UInt の字面(SIR は Int だけ)
                "add : a b ? a + b\ndbl : x ? x * 2\ndbl (add 1) 3\n",                         # 部分適用
                "f : x ? ||x||\nf `ab`\n", "la : 1 2 3\ngf : xs i ? xs + i\ngf la 1\n",       # 値の口に器を渡す(signet-ring は器を口へ撒く)
                "add : a b ? a + b\nk : a ? a * 2\nf : x ?\n\tx = 5 : x\n\tadd __ 4\nf (0 - 4) 10\n"):   # 関数の呼びを含む並び(余りの実引数)
        try:
            f, top = R.lower(S.parse_source(fix(src)))
            R.raise_ast(f, top)
            assert False, src
        except R.Unsup: pass

def _compile(src, *flags):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "a.sn"); open(p, "w", encoding="utf-8").write(fix(src))
        o = os.path.join(d, "a.s")
        r = subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "--asm", *flags, p, "-o", o], capture_output=True, text=True, timeout=300)
        return r.returncode, r.stderr, open(o).read() if os.path.exists(o) else ""

def test_via_sir_flag():
    P = "f : x y ?\n\tx > y : x / y\n\tx + 1\n\nf 3 4\n"
    rc, err, t_sir = _compile(P, "--strict", "--via-sir")
    assert rc == 0 and "SIR 経由で出します" in err and t_sir
    rc, err, t_plain = _compile(P, "--strict")                        # 旗なしは SIR を通さず、道の行も出さない
    assert rc == 0 and "via-sir" not in err and t_plain
    rc, err, t = _compile("c : \\a\n\n(c + 1)\n", "--strict", "--via-sir")      # SIR に下げられない形は、ふつうの道で出す
    assert "ふつうの道で出します" in err, err
    rc, err, t = _compile("0x10 + 0x4\n", "--strict", "--via-sir")
    assert "ふつうの道で出します" in err, err

if __name__ == "__main__":                      # `python3 test_sir.py` で走らせる
    import traceback
    ng = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try: fn(); print("ok ", name)
            except BaseException: ng += 1; print("NG ", name); traceback.print_exc()
    print("全部 ok" if not ng else "%d 件 NG" % ng)
    sys.exit(1 if ng else 0)
