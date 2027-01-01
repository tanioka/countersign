#!/usr/bin/env python3
"""test_uint_void.py — UInt(`0r`・`0b`)の算術とビット演算の `!_` は、プレフィックスの無い Int と同じ単位元。吸収元は番地(`0x`)と文字(`0u`)だけ(設計者の答え 2027-01-01 12:44、Discussion #308。同じ日の #313 の「2」を改めた物)。
インタープリタ(--check-int)とコンパイラを照らす。コンパイラは、答えが Int か UInt かが道で変わる形を断ってよいが、違う値は出さない。使い方: python3 test_uint_void.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import sign_asm, emu_cpu
P = os.path.join(tempfile.mkdtemp(), "t.sn"); bad = refused = 0
PRE = "0x10000 # 3\n0x10008 # 0\nf : x ? (x > 2) & x\nu : x ? (x > 0r2) & x\n\n"; Z = "(f (@0x10008))"; M = "(f (@0x10000))"
OPS = ["+", "-", "*", "/", "%", "&&", "||", ";;", "<<", ">>", "^"]
CASES = [(f"0r5 {o} (3 < 2)", "0r5") for o in OPS] + [(f"(3 < 2) {o} 0r5", "0r5") + ((1,) if o == "^" else ()) for o in OPS] + [(f"(u 0r1) {o} 0r5", "0r5") for o in OPS[:6]] + [(f"0r5 {o} {Z}", "0r5") for o in OPS[:6]] + [
    ("0b101 + (1 / 0)", "0r5"), ("0r5 + nope", "0r5"), ("0r5 + (3 < 2) + 0r2", "0r7"), ("(0r5 + 0r1) + 0r2", "0r8"), ("(u 0r3) + 0r1", "0r4"), ("(0r5 + (u 0r1)) | 0r7", "0r5"), ("(u 0r1) + (u 0r2)", "!_"),
    ("(0r5 + (u 0r1)) & 9", "9"), ("5 + (3 < 2)", "5"), ("(3 < 2) * 5", "5"), (f"{Z} + 7", "7"), (f"{M} + 7", "10"), ("(u 0r1) + 7", "7", 1), ("(u 0r1) + (-7)", "-7", 1), ("7 + (u 0r1)", "7"), ("(0r5 + 1) + (3 < 2)", "0r6"),
    (f"{Z} + (-(0r5))", "0rFFFFFFFFFFFFFFFB", 1), ("(3 < 2) + (-(0r5))", "0rFFFFFFFFFFFFFFFB", 1), (f"w : x ? ((x > 2) & x) + (-(0r5))\nw (@0x10008)", "0rFFFFFFFFFFFFFFFB", 1),      # 残った UInt は UInt のまま出る
    ("0r5 | (3 < 2)", "0r5"), ("0r5 != (3 < 2)", "0r5"), ("0r5 ; (3 < 2)", "0r5"), ("(@0x10000) + (3 < 2)", "3"), ("-(0r5)", "0rFFFFFFFFFFFFFFFB"), ("0r1 (0r5 + (3 < 2)) 0r2", "[0r1, 0r5, 0r2]", 1),
    ("0u41 + (3 < 2)", "!_"), ("0x10 + (3 < 2)", "!_"), ("(3 < 2) + 0x10", "!_"), ("0x10 * (3 < 2)", "!_")]
for e, w, *no in CASES:
    open(P, "w", encoding="utf-8").write(PRE + e + "\n"); i = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout.strip()
    o, er = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er): rc = sign_asm.main([P, "--no-lint", "--target=linux"])
    m = None if rc else emu_cpu.run_asm(o.getvalue(), linux=True)[1].strip(); refused += m is None
    good = i == w and (m == w or m is None and bool(no)); bad += not good
    print("ok  " if good else "NG  ", e, "" if good else (w, i, m or er.getvalue()[-200:]))
print("断った形", refused); print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
