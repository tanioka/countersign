#!/usr/bin/env python3
"""test_cmp_both.py — 比べは短絡しない(alpha1 value_spec V7「ほかの演算子は両側を読む」。短絡は `&`・`|` だけ)こと。
`!=`・`!==` は、片方だけ `!_` なら成り立つ(#313 の問1 ウ)。左の項が `!_` でも、3 項の範囲が途中で外れても、残りの項を左から評価する(中の出力が出る)。機械語(a64emu.py)とインタープリタ(--check-int・--strict)で、
出力の並びと答えを照らす。数・Float・文字・文字列・リストと、枝の条件・`&` の左の両方の形。
使い方: python3 test_cmp_both.py"""
import contextlib, io, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, a64emu
D = tempfile.mkdtemp(); bad = 0
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
PRE = '`std.sn`@~\n\nu : x ?\n\tx > 100 : x\n\np : x ? println_int x\n\ngi : x ? ((p x) & x) | x\n\ngu : x ?\n\t(p x) < 0 : x\n\ngf : x ? (gi x) * 0.5\n\nuf : x ?\n\tx > 100 : x * 0.5\n\ngc : x ?\n\t(p x) > 0 : \\a\n\t\\b\n\nuc : x ?\n\tx > 100 : \\a\n\ngs : x ?\n\t(p x) > 0 : `abc`\n\t`d`\n\nus : x ?\n\tx > 100 : `abc`\n\ngl : x ? (p x) , 2\n\nul : x ?\n\tx > 100 : (x , 2)\n\n'      # p は印字して返す。u*: 100 以下なら `!_`。g*: 印字してから値を返す
#        形, a = 5・b = 9 の時の出力
CASES = [
    ("(u a) < (gi b)", "9"), ("(u a) = (gi b)", "9"), ("(u a) == (gi b)", "9"), ("(u a) != (gi b)", "9 T"), ("(gu a) < (gu b)", "5 9"), ("3 < (gi b)", "9 T"),
    ("(u a) < (gf b)", "9"), ("(uf a) < (gi b)", "9"), ("(uf a) !== (gf b)", "9 T"), ("(gu a) = (gf b)", "5 9"), ("(gf a) < (gf b)", "5 9 T"),
    ("(u a) != (gc b)", "9 T"), ("(uc a) !== (gi b)", "9 T"), ("(gi a) != (gc b)", "5 9 T"), ("(gf a) < (gc b)", "5 9"), ("(gf a) != (gc b)", "5 9 T"),
    ("(us a) != (gc b)", "9 T"), ("(gs a) != (gc b)", "5 9 T"), ("(us a) !== (gi b)", "9 T"), ("(us a) = (gs b)", "9"), ("(u a) < (gl b)", "9"),
    ("(u a) < (gi b) < (gi a)", "9 5"), ("(gi a) < (gi b) < (gi a)", "5 9 5"), ("a > 100 > (gi b)", "9"), ("0 < (gu a) < (gi b)", "5 9"), ("1 < (gi a) < (gi b)", "5 9 T"),
    ("0.5 < (u a) < (gf b)", "9"), ("9.5 > (gf b) > (gi a)", "9 5"), ("(a * a) < b < (gi b)", "9"), ("(uc a) & (gc b)", ""), ("(gc a) & (gc b)", "5 9 T")]
def one(j):
    e, w, form = j; k = CASES.index((e, w)); p = os.path.join(D, "t%d_%d.sn" % (k, form))
    f = "f : a b ?\n\t%s : 1\n\t0\n" % e if form == 0 else "f : a b ? ((%s) & 1) | 0\n" % e
    open(p, "w").write(PRE + f + "\n0x20000 # 5\n0x20008 # 9\nprintln_int (f (@0x20000) (@0x20008))\n")
    return p, [subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), m, p], capture_output=True, text=True).stdout for m in ("--check-int", "--strict")]
JOBS = [(e, w, form) for e, w in CASES for form in (0, 1)]; ref = 0
with ThreadPoolExecutor(os.cpu_count() or 2) as ex: R = list(ex.map(one, JOBS))
for (e, w, form), (p, (ci, st)) in zip(JOBS, R):
    want = "".join(x + "\n" for x in w.replace("T", "").split()) + ("1\n" if "T" in w else "0\n")
    o = io.StringIO(); er = io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er): rc = sign_asm.main([p, "--no-lint"])
    if rc: got = want; ref += 1
    else: m = a64emu.Emu(o.getvalue(), b"", 10_000_000); y = m.run(); got = bytes(m.out).decode() + ("" if y == "ret" else y)
    check(("条件 " if form == 0 else "`&` ") + e, got == ci == st == want, repr((got, ci, st, want)))
check("断った形は 6 つまで(いま %d)" % ref, ref <= 6)
# `&`・`|` は短絡する(V7)
p = os.path.join(D, "s.sn"); open(p, "w").write(PRE + "f : a b ? ((u a) & (gi b)) | 3\n\n0x20000 # 5\n0x20008 # 9\nprintln_int (f (@0x20000) (@0x20008))\n")
o = io.StringIO()
with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): sign_asm.main([p, "--no-lint"])
m = a64emu.Emu(o.getvalue(), b"", 10_000_000); m.run()
check("`&` は短絡する", bytes(m.out) == b"3\n" and subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", p], capture_output=True, text=True).stdout == "3\n")
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
