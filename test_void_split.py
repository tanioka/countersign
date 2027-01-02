"""実行時に `!_` になりうる実引数の組み分けと、撒いた器の畳み込みで、片方の答えが `!_` でも、もう片方の道へ落ちない(value_spec V3、coproduct_spec R51・R83)。
コンパイラは「実引数が値なら書いたとおりの呼び、`!_` なら外した呼び」に組み分ける。前は、枝の行と同じに「値が `!_` なら次へ」と読んで、
`f 3 0`(0 割りで `!_`)の代わりに `f 0` の答えを、`f xs~` の途中が `!_` の時に積んだ途中の値を、黙って出していた。
使い方: python3 test_void_split.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import emu_cpu, sign_asm, sign_interp
M = "0x10000 # 5\n0x10008 # 0\n0x10010 # 9\n"; A, B, C = "(@0x10000)", "(@0x10008)", "(@0x10010)"      # 前もって解けない 5・0・9
D2 = "f :\n\t\tx\n\t\tp : 2\n\t? x / p\n\n"
DV = "dv : a b ? a / b\n"; LT = "lt : a b ? (a < b) & b\n"
CASES = [      # (源, 答え)
    (M + D2 + "f (%s > 3) %s" % (A, B), "!_"),           # f 5 0 は 0 割り。`f 0`(= 0 / 2 = 0)へ落ちない
    (M + D2 + "f (%s > 9) %s" % (A, B), "0"),            # 実引数が `!_`: 消えて `f 0`
    (M + D2 + "f (%s > 3) %s" % (A, C), "0"),
    (M + DV + "dv (%s > 3) %s 7" % (A, B), "7"),         # (dv 5 0) 7
    (M + DV + "dv (%s > 9) %s 7" % (A, B), "0"),         # dv 0 7
    (M + DV + "dv (%s > 9) 8 %s" % (A, B), "!_"),        # dv 8 0
    (M + "g : a ? a > 100\ng (%s > 3) 7" % A, "7"),      # (g 5) 7 の g 5 は `!_`
    (M + "g : a ? a > 100\ng (%s > 9) 7" % A, "!_"),     # g 7
    # 撒いた器の畳み込み `f xs~` は `f (f x0 x1) x2`。途中が `!_` なら積んだ途中の値を出さない
    (M + DV + "h : [~xs] ? dv xs~\nh %s %s" % (A, B), "!_"),
    (M + DV + "h : [~xs] ? dv xs~\nh %s %s %s" % (C, A, B), "!_"),
    (M + DV + "h : [~xs] ? dv xs~\nh %s %s" % (C, A), "1"),
    (M + DV + "h : [~xs] ? dv xs~\nh %s" % C, "9"),
    (M + LT + "h : [~xs] ? lt xs~\nh %s %s %s" % (B, A, C), "9"),
    (M + LT + "h : [~xs] ? lt xs~\nh %s %s" % (C, A), "!_"),
]
D = tempfile.mkdtemp(); fails = 0
def interp(f, *fl): return (subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *fl, f], capture_output=True, text=True, timeout=60).stdout.strip().split("\n") or [""])[-1]
def comp(f, *fl):
    o, e = io.StringIO(), io.StringIO()
    sign_asm.STRICT[0] = sign_asm.DVS_ASM[0] = sign_interp.STRICT_GATES = False      # 前の呼びの指定を持ち越さない(別の処理で走らせたのと同じ)
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([f, "--no-lint", "--target=linux", *fl])
    if rc: return "断り: " + e.getvalue().strip()[-150:]
    r = emu_cpu.run_asm(o.getvalue(), linux=True); return r[1].strip().split("\n")[0] if r[0] != "trap" else "罠"
for i, (src, want) in enumerate(CASES):
    src = emu_cpu.known(src)
    f = os.path.join(D, "c%d.sn" % i); open(f, "w", encoding="utf-8").write(src + "\n")
    got = {"解釈器": interp(f, "--check-int"), "コンパイラ": comp(f), "コンパイラ --strict": comp(f, "--strict"), "コンパイラ --strict --via-sir": comp(f, "--strict", "--via-sir")}
    bad = {k: v for k, v in got.items() if v != want}
    print("ok  " if not bad else "NG  ", repr(src[len(M):])[-60:], "" if not bad else (want, bad)); fails += bool(bad)
print("%d 件 NG" % fails if fails else "全部 ok"); sys.exit(1 if fails else 0)
