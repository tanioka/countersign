#!/usr/bin/env python3
"""test_early.py — すぐ返る呼びを、枠を作る前に返す(sign_early.py。既定。--no-early で切る)こと。
 1. 形: 入口で比べて返る。返値が仮引数・字面・`!_`・1 回の計算の時、条件がどちら向きでも。溢れうる返値・枝の前に出力のある関数・輪は前のまま
 2. 答え: 乱数で作った再帰の関数を、旗なし・インタープリタ(--check-int)と比べる。x19〜x28・sp が呼びの前後で変わらないことも見る(模擬機で、呼ぶ側の値が壊れれば答えが変わる)
 3. 命令の数: fib で減る
 4. 深さの上限(V10): 深すぎる再帰は、前と同じに打ち切る
使い方: python3 test_early.py [種=1] [個数=50]"""
import contextlib, io, os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, sign_early, a64emu
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); NQ = int(sys.argv[2]) if len(sys.argv) > 2 else 50
P = os.path.join(tempfile.mkdtemp(), "t.sn"); bad = 0
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def asm(src, *a):
    open(P, "w").write("`std.sn`@~\n" + src); o = io.StringIO(); e = io.StringIO()
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", *a])
    finally: sign_asm.EARLY[0] = True
    return o.getvalue() if rc == 0 else None, e.getvalue()
def run(t):
    m = a64emu.Emu(t, b"", 30_000_000); m.prof = {}; why = m.run(); return bytes(m.out).decode(), why, sum(m.prof.values())
def interp(): return subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout

# 1. 形
t, e = asm("f : n ?\n\tn < 2 : n\n\t(f (n - 1)) + (f (n - 2))\n\nf 5\n"); check("形: 何も付けなければ、早く返る", ".Learly_f:" in t)
for nm, src, want in [
        ("返値が仮引数", "f : n ?\n\tn < 2 : n\n\t(f (n - 1)) + (f (n - 2))\n", True), ("返値が字面", "f : n ?\n\tn < 1 : 7\n\t(f (n - 1)) + (f (n - 2))\n", True),
        ("`=` の条件", "f : n ?\n\tn = 0 : 1\n\t(f (n - 1)) * 2 + 1\n", True), ("2 つ目の仮引数を返す", "f : n a ?\n\tn < 1 : a\n\t(f (n - 1) (a + 1)) + 1\n", True),
        ("溢れうる計算の返値", "f : n ?\n\tn < 2 : n * n\n\t(f (n - 1)) + (f (n - 2))\n\nf (@0x20000)\n", False), ("溢れない計算の返値", "f : n ?\n\tn <= 0 : n + 1\n\t(f (n - 1)) + (f (n - 2))\n", True), ("輪のある関数", "f : n a ?\n\tn < 1 : a\n\tn < 5 : f (n - 1) a\n\t(f (n - 2) a) + 1\n", False), ("負の数との比べ", "f : n ?\n\tn < (-4) : 1000000\n\t(f (n - 1)) + (f (n - 2))\n", True), ("呼びの無い関数", "f : n ?\n\tn < 2 : n\n\tn + 1\n", False)]:
    t, e = asm(src + "\nf %s\n" % ("5 1" if "n a" in src else "5"), "--early"); check("形: " + nm, bool(t) and (".Learly_f:" in t) == want, (t or "")[:900] + e[-200:])
t, e = asm("f : n ?\n\tn < 2 : n\n\t(f (n - 1)) + (f (n - 2))\n\nf 5\n", "--no-early"); check("形: --no-early なら前のまま", ".Learly_" not in t)

# 2. 答え
bads = []; cnt = used = 0
for q in range(NQ):
    c = r.choice(["n < 2", "n = 0", "n <= 1", "1 > n", "n != 3 & n < 3", "n < a", "!(n > 1)", "a > n"]); v = r.choice(["n", "a", "7", "0", "(-3)", "(3 < 2)", "a + 1", "n * 2", "100000"])
    rec = r.choice(["(f (n - 1) a) + (f (n - 2) b)", "(f (n - 1) (a + 1)) * 3 - (f (n - 2) n)", "1 + (f (n - 1) (n - a))", "(f (n - 2) a) | (f (n - 1) b)", "(g n (f (n - 1) a)) + n", "(f (n - 1) (f (n - 2) a)) + 1"]).replace("b", "(a - 1)")
    g = "g : x y ?\n\tx < 3 : y\n\t(h x) + y\n\nh : x ?\n\tx > 100 : 0\n\tx * 2\n\n"
    src = g + "f : n a ?\n\tn < (-4) : %s\n\t%s : %s\n\t%s\n\n" % (r.choice(["a", "5"]), c, v, rec) if r.random() < 0.4 else g + "f : n a ?\n\t%s : %s\n\tn < (-4) : 1\n\t%s\n\n" % (c, v, rec)
    src += "".join("0x%x # %d\n" % (0x20000 + 8 * i, x) for i, x in enumerate([0, 1, 2, 5, 9, -3, 1])) + "".join("println_int ((f (@0x%x) (@0x20030)) | 12345)\n" % (0x20000 + 8 * i) for i in range(6))
    t1, e1 = asm(src, "--early"); t0, e0 = asm(src, "--no-early")
    if t1 is None or t0 is None:
        if (t1 is None) != (t0 is None): bads.append((src, e1, e0))
        continue
    cnt += 1; used += ".Learly_f:" in t1; w = interp(); a1, a0 = run(t1), run(t0)
    if a1[:2] != a0[:2] or a1[0] != w and a1[1] == "ret": bads.append((src, a1, a0, w))
for b in bads[:2]: print(*b, sep="\n---\n")
check("答え: %d 本(早く返る形 %d 本)が、旗なし・インタープリタと同じ" % (cnt, used), not bads and used >= cnt // 4, "違い %d 本" % len(bads))

# 3. 命令の数
FIB = "fib : n ?\n\tn < 2 : n\n\t(fib (n - 1)) + (fib (n - 2))\n\nprintln_int (fib 15)\n"
n1, n0 = run(asm(FIB, "--early")[0]), run(asm(FIB, "--no-early")[0]); check("fib 15: 答えが同じで、走る命令が 2 割より多く減る(%d → %d)" % (n0[2], n1[2]), n1[0] == n0[0] == "610\n" and n1[2] < n0[2] * 0.8)

t, e = asm("d : n ?\n\tn < 1 : 0\n\t1 + (d (n - 1))\n\nprintln_int (d 5)\n", "--early"); b = t.split("\nd:\n", 1)[1].split("\tbl d", 1)[0]
check("続けて進む側は、自分を呼ぶまでに 1 度も必ず飛ぶ命令を通らない", "\tb " not in b and b.count("\tb.") == 2, b)

check("深さの検査が 1 命令短い", "\tldr x10, [x10, :lo12:_sign_stack_limit]\n\tmov x9, sp\n\tcmp x9, x10\n\tb.lo _sign_deep" in b and "add x10" not in b, b)

check("始まりを 64 バイトにそろえる(早く返る関数だけ)", "\t.p2align 6\nd:\n" in t and t.count(".p2align 6") == 1 + ("\t.p2align 6\nstd_" in t) * t.count("\t.p2align 6\nstd_"), str(t.count(".p2align 6")))

# 4. 深さの上限
D = "d : n ?\n\tn < 1 : 0\n\t1 + (d (n - 1))\n\nprintln_int ((d 50) | 77)\nprintln_int ((d 10000000) | 77)\nprintln_int 5\n"
a1, a0 = run(asm(D, "--early")[0]), run(asm(D, "--no-early")[0]); check("深すぎる再帰: 前と同じに打ち切る", a1[:2] == a0[:2] and a1[0].startswith("50\n") and a1[0].endswith("5\n"), str((a1, a0)))
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
