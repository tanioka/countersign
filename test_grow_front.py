#!/usr/bin/env python3
"""test_grow_front.py — 前へ伸びる器を渡して自分を呼ぶ関数(`ac (n - 1) (n s~)`)の、作業領域の頭。

作業領域に入るかの確かめは、領域の頭の番地を使う。頭は、外からの入口では自分で決め、再帰の入口(`<名前>.rec`)では、実引数の後ろの 1 語で受ける。
前は再帰の入口で受けておらず、フレームの残り物を読んでいた(--no-opt で、違う長さの器を答えた)。
最適化あり・なしの機械語を模擬機で走らせ、インタープリタの答えと比べる。作業領域が足りないという知らせも、あってはいけない
(歩く幅が変数の `ac (n - b) b (n s~)` で、回る回数を b の値で見積もっていた)。
使い方: python3 test_grow_front.py [乱数の種] [本数]"""
import contextlib, io, os, random, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import emu_cpu, sign_asm, test_choose as X
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); N = int(sys.argv[2]) if len(sys.argv) > 2 else 120; bad = 0
def check(nm, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + nm, "" if c else why); bad += not c
def asm(src, *f):
    p = os.path.join(X.T.D, "g.sn"); open(p, "w", encoding="utf-8").write(src); o = io.StringIO(); keep = sign_asm.PEEP[0]
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): rc = sign_asm.main([p, "--no-lint", "--target=linux", "--strict", *f])
    finally: sign_asm.PEEP[0] = keep
    return None if rc else o.getvalue()
def run(t):
    try: w = emu_cpu.run_asm(t, linux=True)
    except RuntimeError as e: return str(e)
    return "罠" if w[0] == "trap" else "知らせ" if "overflow" in w[1] else w[1].strip()
MODES = [(), ("--no-opt",), ("--no-thread", "--no-copies", "--no-early")]

# 1. 例: 答えを手で出した源
head = "0x10000 # 3\n0x10008 # 1\n"
many = "ac : n b c d e f g [~s] ? n > 0 & (ac (n - 1) b c d e f g (n s~)) | s\nac (@0x10000) 2 3 4 5 6 7 9"
for nm, src, want in [
        ("歩く幅が変数", "ac : n b [~s] ? n > 0 & (ac (n - b) b (n s~)) | s\nac (@0x10000) (@0x10008) 9", "[1 2 3 9]"),
        ("歩く幅が 1", "ac : n [~s] ? n > 0 & (ac (n - 1) (n s~)) | s\nac (@0x10000) 9", "[1 2 3 9]"),
        ("頭をスタックで渡す(実引数 9 語)", many, "[1 2 3 9]")]:
    for f in MODES:
        t = asm(head + src, *f); w = X.T.interp(head + src + "\n")
        check("%s %s" % (nm, " ".join(f)), t is not None and "bl ac.rec" in t and run(t) == want == w, str((t and run(t), w)))

# 2. 乱数: 伸び方・歩き方・仮引数の数・後に残る仕事を変える
ng, n, rec, said = [], 0, 0, 0
for k in range(N):
    e = r.choice(["n s~", "n s~", "b n s~", "(n * b) s~", "s~ n", "(n + 1) n s~"]); ex = r.choice([0, 0, 1, 4, 6]); nx = r.choice(["n - 1", "n - 2", "n - b"])
    ps = "".join(" c%d" % i for i in range(ex)); c = r.choice(["n > 0", "n > b", "n != 0 & n > 0"])
    call = "ac (%s) b%s (%s)" % (nx, ps, e); body = r.choice(["%s & (%s) | s" % (c, call), "\n\t%s : %s\n\ts" % (c, call), "%s & (%s) | (7 s~)" % (c, call)])
    src = "0x10000 # %d\n0x10008 # %d\nac : n b%s [~s] ? %s\nac (@0x10000) (@0x10008) %s%s\n" % (r.choice([0, 1, 3, 6, 11]), r.choice([1, 1, 2]), ps, body, "".join("%d " % (i + 20) for i in range(ex)), r.choice(["9", "9 8", "9 8 7"]))
    w = X.F.run(X.T.interp, src)
    for f in MODES:
        t = asm(src, *f)
        if t is None: continue
        g = run(t); n += 1; rec += "bl ac.rec" in t
        if g == "知らせ": said += 1
        elif not X.same(w, g): ng.append((f, src, w, g))
for b in ng[:3]: print(*b, sep="\n")
check("乱数: 走らせた %d 回(再帰の入口を使う %d 回、作業領域が足りないと知らせた %d 回)で、インタープリタと同じ" % (n, rec, said), not ng and not said and rec > n // 4, "違い %d 回" % len(ng))
print("失敗 %d" % bad); sys.exit(bad > 0)
