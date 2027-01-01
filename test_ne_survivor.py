#!/usr/bin/env python3
"""test_ne_survivor.py — `!=`・`!==` は、片方だけ `!_` なら、有る方を答える(設計者の答え 2026-12-31、Discussion #313 の問1 ウ: `(3 < 2) != 3` は 3)。両方 `!_` なら `!_`。
【仕様】設計者の答えの例は `!=`。【実装】`!==` と、数でない物(文字・文字列・器・番地)も同じにするのは、core0.2 と operator_table.md に合わせた。
インタープリタ(--check-int)とコンパイラの答えを照らす。コンパイラは、種類の混ざる形を断ってよいが、違う値を出してはならない。使い方: python3 test_ne_survivor.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import sign_asm, emu_cpu
P = os.path.join(tempfile.mkdtemp(), "t.sn"); bad = refused = 0
PRE = "0x10000 # 3\n0x10008 # 0\nf : x ? (x > 2) & x\nh : x ? (x > 2) & \\a\ns : x ? (x > 2) & `ab`\nl : x ? (x > 2) & (x 5)\nc : a b ?\n\ta != b : 1\n\t2\n\nv : a b ? a != b\n"
M = "(@0x10000)"; Z = "(@0x10008)"      # 走らせる時に 3・0
CASES = [("(3 < 2) != 3", "3"), ("3 != (3 < 2)", "3"), ("(3 < 2) != (1 / 0)", "!_"), ("(3 < 2) !== 3", "3"), ("(3 < 2) = 3", "!_"), ("(3 < 2) == 3", "!_"), ("nope != 3", "3"), ("3 != 3", "!_"), ("3 != 4", "3"),
         ("(f %s) != 7" % Z, "7"), ("7 != (f %s)" % Z, "7"), ("(f %s) != 7" % M, "3"), ("(f %s) != (f %s)" % (Z, Z), "!_"), ("(f %s) != (f %s)" % (Z, M), "3"), ("(f %s) != 3" % M, "!_"),
         ("((f %s) != 7) + 1" % Z, "8"), ("((f %s) != (f %s)) | 9" % (Z, Z), "9"), ("((f %s) != 0) & 9" % Z, "9"), ("c (1 + %s) (f 9)" % M, "1"), ("v (1 + %s) (f 9)" % M, "4"),
         ("(h %s) != \\b" % Z, "\\b"), ("\\b !== (h %s)" % Z, "\\b"), ("(h %s) != \\a" % M, "!_"), ("((h %s) != (h %s)) | 9" % (Z, Z), "9", 1),
         ("((s %s) != (f %s)) & 9" % (Z, M), "9", 1), ("(l %s) !== [1 2]" % Z, "[1, 2]", 1), ("((l %s) !== (f %s)) & 9" % (Z, M), "9", 1), ("((l %s) !== (f %s)) | 8" % (Z, Z), "8", 1), ("(f %s) != 2.5" % Z, "2.5", 1), ("(3 < 2) != 0x10", "0x10", 1),
         ("[!=] (3 < 2) 3", "!_"), ("[!= 3] (3 < 2)", "!_"), ("[!= 3] (f %s)" % Z, "!_", 1), ("1 != 2 != 1", "2", 1), ("[!=] 3 3 7", "!_"), ("[!=] %s %s 7" % (M, M), "!_"), ("3 != 3 != 7", "!_", 1),
         # 並び・値の定義・器の混ざる所(前もって `!_` に畳む段が、片方の `!_` だけで `!_` にしていた)
         ("1 [6 (3 != (3 < 2))] 3", "[1, 6, 3, 3]"), ("w : ((3 < 2) != 3)\n(w + 1) 2 w", "[4, 2, 3]"), ("g : [~q] ? ||q||\ng ((1 / 0) != (l 3)) 7", "3", 1),
         ("u : x ?\n\t((1 / 0) !== (l 3)) : 1\n\t2\n\nu 6", "1"), ("d : a b ? a * 10 + b\nd ((3 != (f 1)) + 3) ([1 2] != (1 / 0))", "[61, 2]", 1),
         ("j : x ? x + 1\ng : a ? 1 (a != j)\ng 3", "[1, 3]"), ("j : x ? x + 1\ng : a ? (j !== a) + 1\ng 3", "4"),      # 比べの辺に残った関数は `!_`
         ("o : x ? (x + 1) != 7\no (9223372036854775800 + 2 * %s + 1)" % M, "7"),      # 項が溢れた時は、有る方
         # 定義の順(#313 の問1 ア): 欄の右辺の自分の名前と撒く行は外の名前を引き、裸の名前の鍵は引かない
         ("p : [x : x]\nx : 5\np ' x", "5"), ("p : [\n\ta : 1\n\tq~\n]\nq : [b : 5]\np ' b", "5", 1), ("x : t\nt : p ' x\np : [x : 5]\nx", "5"), ("p : [x : 5]\nt : p ' x\nx : 7\nx + t", "12"),
         ("q : $f9\n0x10018 # 7\nk : @0x10018\nf9 : x ? x + k\n@q 1", "8"), ("q : $f9\nr : q\n@r 1\nk : 7\nf9 : x ? x + k", "8", 1),      # 番地を取るだけの行は、関数の本体の引く物を先に走らせない
         ("([= 5,] 3) != 5", "5", 1), ("5 != ([= 5,] %s)" % M, "5", 1), ("([* 2,] (f %s)) != 5" % Z, "5", 1), ("([* 2,] 6) != 5", "!_"),      # 写像の答えは、空なら `!_`
         ("r : t\n[+] : a b ? a * b\nt : 2 + 3\nr", "6", 1),
         ("([* 2,] 9223372036854775807) != 5", "5"), ("box : [fn : $f9]\n0x10018 # 7\nk : @0x10018\nf9 : x ? x + k\n@(box ' fn) 1", "8", 1), ("t : j\ni : j + 1\nj : i + 1\nt", "1"),      # 輪は、書いた順のまま走る
         ("g : x ? (([1 2] != (x + 1)) & 9) | 8\ng (9223372036854775804 + %s)" % M, "9", 1)]      # 前へ移す行は、それより上の演算子の上書きの後に走る
import sign_sir, sign_interp
for src, w in [("p : [\n\ta : 1 / 0\n\tb : a != 3\n]\np ' b\n", 3), ("p : [\n\ta : 4\n\tb : a != 3\n]\np ' b\n", 4)]:      # SIR: 前の欄は `!_` でありうる
    g = sign_sir.evaluate(*sign_sir.lower(sign_interp.parse_source(src))); bad += g != ("val", w); print("ok  " if g == ("val", w) else "NG  ", "SIR", repr(src), g)
for e, w, *no in CASES:
    open(P, "w", encoding="utf-8").write(PRE + e + "\n"); i = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout.strip()
    o, er = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er): rc = sign_asm.main([P, "--no-lint", "--target=linux"])
    m = None if rc else emu_cpu.run_asm(o.getvalue(), linux=True)[1].split("\n知らせ")[0].strip(); refused += m is None; n = lambda v: v.strip("\\").replace("0x", "")
    good = i == w and (m is None and bool(no) or m is not None and (n(m) == n(w) or w == "0x10" and m == "16")); bad += not good; print("ok  " if good else "NG  ", e, "" if good else (w, i, m or er.getvalue()[-160:]))
print("断った形", refused); print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
