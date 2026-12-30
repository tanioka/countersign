#!/usr/bin/env python3
"""test_compare_low.py — 比較演算は空白2つ以上と空白1つの間(alpha2、演算子表の段 11、--compare-low)。
`inc 4 < 5` は `[inc 4] < 5` で、`inc [4 < 5]`(alpha1)ではない。範囲 `~` は比較より強い。`,`・`==`・`:`・`?` は比較より緩い。
設計者の alpha2/javascript/test/compare_low.test.js と同じく、期待値は書かずに、括らずに書いた綴りと括りで書いた綴りを比べる
(インタープリタの既定のモードと --strict の答え、コンパイラの機械語の答え)。2026-12-30 から既定。前の読みは --compare-high。以前の既定(--compare-low なし)は alpha1 の読みのまま。
使い方: python3 test_compare_low.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, a64emu
bad = 0; D = tempfile.mkdtemp()
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def interp(src, *flags):
    p = os.path.join(D, "t.sn"); open(p, "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *flags, p], capture_output=True, text=True, env=dict(os.environ, SIGN_SHOW_LAST="1"))
    import re
    return r.returncode, r.stdout, "\n".join(re.sub(r"t\.sn:\d+:\d+:", "t.sn:", l) for l in r.stderr.split("\n") if "t.sn" in l or "エラー" in l)
def machine(src, *flags):
    p = os.path.join(D, "m.sn"); open(p, "w", encoding="utf-8").write("`std.sn`@~\n\n" + src)
    o = io.StringIO(); e = io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([p, "--no-lint", *flags])
    if rc: return "断り " + e.getvalue().strip().split("\n")[-1][:120]
    m = a64emu.Emu(o.getvalue(), b"", 10**7); why = m.run(); return why + " " + bytes(m.out).decode()
DEFS = "inc : x ? x + 1\nx : 1\n\n"
SAME = [("`inc 4 < 5` は `[inc 4] < 5`", DEFS + "inc 4 < 5", DEFS + "[inc 4] < 5"),
        ("両側に並べた項: `inc 1 < inc 5` は `[inc 1] < [inc 5]`", DEFS + "inc 1 < inc 5", DEFS + "[inc 1] < [inc 5]"),
        ("`!=` も同じ", DEFS + "inc 1 != 3", DEFS + "[inc 1] != 3"),
        ("`=` も同じ", DEFS + "inc 1 = 2", DEFS + "[inc 1] = 2"),
        ("範囲の連鎖の辺: `inc 0 < 2 < 3` は `[inc 0] < 2 < 3`", DEFS + "inc 0 < 2 < 3", DEFS + "[inc 0] < 2 < 3"),
        ("`?` の右: `f : y ? inc y < 3` は `f : y ? [inc y] < 3`", DEFS + "f : y ? inc y < 3\n\nf 1", DEFS + "f : y ? [inc y] < 3\n\nf 1"),
        ("`,` は比較より緩い", DEFS + "inc 1 < 3 , 5", DEFS + "[inc 1] < 3 , 5"),
        ("`==` は比較より緩い", DEFS + "inc 1 < 3 == 2", DEFS + "[inc 1] < 3 == 2"),
        ("`x + 1  inc 1 < 9` は `[x + 1] [[inc 1] < 9]`", DEFS + "x + 1  inc 1 < 9", DEFS + "[x + 1] [[inc 1] < 9]"),
        ("比較は空白2つ以上の組を切らない: `1 2  3 < 4` は `[1 2] [3 < 4]`", "1 2  3 < 4", "[1 2] [3 < 4]"),
        ("比較の右は空白2つ以上で止まる: `inc 1 < 3  5` は `[[inc 1] < 3] 5`", DEFS + "inc 1 < 3  5", DEFS + "[[inc 1] < 3] 5"),
        ("範囲は比較より強い: `1 ~ 3 < 5` は `[1 ~ 3] < 5`", "1 ~ 3 < 5", "[1 ~ 3] < 5"),
        ("並べた項の無い辺は alpha1 と同じ: `x + 1 < 3`", DEFS + "x + 1 < 3", DEFS + "[x + 1] < 3")]
DIFFER = [("`inc 4 < 5` は `inc [4 < 5]` ではない", DEFS + "inc 4 < 5", DEFS + "inc [4 < 5]"),
          ("`1 2  3 < 4` は `[1 2 3] < 4` ではない", "1 2  3 < 4", "[1 2 3] < 4")]
F = "--compare-low"
for name, a, b in SAME:
    ra, rb = interp(a, F), interp(b, F); check("既定のモード: " + name, ra == rb and ra[0] == 0, "%r / %r" % (ra, rb))
    ra, rb = interp(a, F, "--strict"), interp(b, F, "--strict"); check("--strict(断る時は同じ断り): " + name, ra == rb, "%r / %r" % (ra, rb))
for name, a, b in DIFFER:
    ra, rb = interp(a, F), interp(b, F); check("既定のモード: " + name, ra != rb, "同じ答え %r" % (ra,))
# 既定(2026-12-30 から)も段 11 の読み: 旗なしでも --compare-low と同じ答え
for name, a, b in SAME + DIFFER:
    check("旗なしは --compare-low と同じ: " + name, interp(a) == interp(a, F), "%r / %r" % (interp(a), interp(a, F)))
# --compare-high は前の alpha1 の読み: `inc 4 < 5` は `inc [4 < 5]`
H = "--compare-high"
ra, rb = interp(DEFS + "inc 4 < 5", H), interp(DEFS + "inc [4 < 5]", H); check("--compare-high は alpha1 の読み: `inc 4 < 5` は `inc [4 < 5]`", ra == rb and ra[0] == 0, "%r / %r" % (ra, rb))
# 値まで見る: alpha2 では (inc 4) = 5 が 5 < 5 なので外れ、(inc 4 < 6) は成り立つ
r1 = interp(DEFS + "inc 4 < 6", F)[1].strip(); r2 = interp(DEFS + "inc 4 < 5", F)[1].strip()
check("値: `inc 4 < 6` は成り立ち(左の値 5)、`inc 4 < 5` は外れて `!_`", (r1, r2) == ("5", "__") or (r1, r2) == ("5", ""), repr((r1, r2)))
# コンパイラ: 括らない綴りと括りの綴りで機械語の答えが同じ
for name, a, b in SAME[:6]:
    ma, mb = machine(a, F), machine(b, F); check("機械語: " + name, ma == mb and not ma.startswith("断り"), "%s / %s" % (ma, mb))
print("\n" + ("全部通った" if not bad else "%d 件 食い違い" % bad)); sys.exit(1 if bad else 0)
