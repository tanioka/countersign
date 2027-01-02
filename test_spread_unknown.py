"""test_spread_unknown.py — --strict は、中身に種類の未知な物(番地から読んだ `@p`。R78)の見える器を後置 `~` で撒く形を断る(alpha1 coproduct_spec.md §5 Q20・§6.2 の G7)。
断る・通すの答えは、設計者の alpha1(Sign 063d8a97)の読む段に通して確かめた物。既定のモードは、今までどおり走らせる(利用者の決め 2027-01-02)。"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as S
bad = 0
def check(name, got, want):
    global bad
    ok = got == want; bad += not ok
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {got}\n    期待: {want}"), flush=True)
def refused(src):
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): ok, why = S.strict_read(src, os.path.join(HERE, "t.sn"))
    S.IMPORT_STACK.clear()
    return not ok and "種類の未知な物が見える" in why[0]
K = "k : x ? 1 (@0x10)\n\n"
REFUSE = ["(@0x10)~\n", "[(@0x10) 1]~\n", "[1 , (@0x10)]~\n", "((@0x10) + 1)~\n", "(-(@0x10))~\n", "(||(@0x10)||)~\n", "((@0x10) | 2)~\n", "((@0x10) 1 & 2)~\n", "q : (@0x10)\n\nq~\n",
    "xs : 1 (@0x10)\n\nxs~\n", "xs : 1 2\n\nxs ' ((@0x10)~)\n", "p : [\n\ta : 1\n\tb : @0x10\n]\n\np~\n", "g : p ? [@p]~\n", "g : p ? @p\n\n(g 0x10)~\n", K + "(k 1)~\n", K + "q : 3 (k 1)\n\nq~\n",
    "lv : b k n ?\n\tk >= n : [(@(b + (0x8 * k)))]\n\t[(@(b + (0x8 * k))) (lv b (k + 1) n)~]\n", "h : [x ~r] ? [r~ 1]\n\nh 1 (@0x10)\n"]
PASS = ["[(@0x10) 1]\n", "q : @0x10\n\nq~\n", "val : x ? x\n\n[(val (@0x10)) 1]~\n", "val : x ? x\n\nlv : b k n ?\n\tk >= n : [(val (@(b + (0x8 * k))))]\n\t[(val (@(b + (0x8 * k)))) (lv b (k + 1) n)~]\n",
    "([+] (@0x10) 0)~\n", K + "q : k 1\n\nq~\n", "g : x ? 1 , (@0x10)\n\n(g 1)~\n", "up : k n ?\n\tk >= n : [k]\n\t[k (up (k + 1) n)~]\n", "inc : x ? x + 1\n\np : $inc\n\n(@p 3)~\n",
    "h : [x ~r] ? 1 x~\n\nh (@0x10) 1\n", "g : x ? x\n\nap : k x ? @k x\n\n(ap $g 1)~\n"]
for s in REFUSE: check("断る: " + repr(s), refused(s), True)
for s in PASS: check("通す: " + repr(s), refused(s), False)
def sign(src, *opt):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w", encoding="utf-8").write(src)
        r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), p, *opt], capture_output=True, text=True, encoding="utf-8"); return r.returncode, r.stdout, r.stderr
SRC = "`std.sn`@~\n\n0x200000 # 3\nxs : (@0x200000) 4\nprintln_int ([+] xs~)\n"
check("既定のモードは走る", sign(SRC)[:2], (0, "7\n")); check("既定のモードは知らせも出さない", sign(SRC)[2], "")
rc, o, e = sign(SRC, "--strict"); check("--strict は断り、直し方を言う", (rc != 0, o, "5:18" in e, "   5 | println_int ([+] xs~)" in e, "val : x ? x" in e), (True, "", True, True, True))
with tempfile.TemporaryDirectory() as d:                                # 取り込んだ関数の答えでも
    open(os.path.join(d, "lib.sn"), "w", encoding="utf-8").write("two : p ? (@p) 1\n"); m = os.path.join(d, "m.sn"); open(m, "w", encoding="utf-8").write("`lib.sn`@~\n\n(two 0x10)~\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), m, "--strict"], capture_output=True, text=True, encoding="utf-8"); check("取り込んだ関数の答えを撒く形も断る", "種類の未知な物が見える" in r.stderr + r.stdout, True)
print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
