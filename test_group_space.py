#!/usr/bin/env python3
"""test_group_space.py — 空白2つ以上の余積(alpha2、演算子表の 10.0、2026-12-23)。
空白2つ以上は、空白1つの余積より結合度が1つ低い余積: `+ 2  * 4  5` は `[+ 2] [* 4] 5`。空白3つ以上は2つと同じ。
設計者の alpha2/javascript/test/group_space.test.js と同じく、期待値は書かずに、空白2つで書いた綴りと括りで書いた綴りを比べる
(インタープリタの既定のモードと --strict の答え・知らせ、コンパイラの機械語の答え)。--no-group-space では alpha1 の読み(空白の数を数えない)。
使い方: python3 test_group_space.py"""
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
    return r.returncode, r.stdout, "\n".join(l for l in r.stderr.split("\n") if "t.sn" in l or "エラー" in l)
def machine(src):
    p = os.path.join(D, "m.sn"); open(p, "w", encoding="utf-8").write("`std.sn`@~\n\n" + src)
    o = io.StringIO(); e = io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([p, "--no-lint"])
    if rc: return "断り " + e.getvalue().strip().split("\n")[-1][:120]
    m = a64emu.Emu(o.getvalue(), b"", 10**7); why = m.run(); return why + " " + bytes(m.out).decode()
DEFS = "inc : x ? x + 1\ndouble : x ? x * 2\nx : 1\ny : 2\nz : 3\n\n"
SAME = [("利用者の例: `+ 2  * 4  5` は `[+ 2] [* 4] 5`", "+ 2  * 4  5", "[+ 2] [* 4] 5"),
        ("空白3つ以上は2つと同じ", "+ 2   * 4    5", "+ 2  * 4  5"),
        ("関数の名前でも同じ: `inc double  5` は `[inc double] 5`", DEFS + "inc double  5", DEFS + "[inc double] 5"),
        ("要素の区切り: `x + 1  y * 2  z` は `[x + 1] [y * 2] z`", DEFS + "x + 1  y * 2  z", DEFS + "[x + 1] [y * 2] z"),
        ("呼び出しの答えを並べる: `inc 1  double 2`", DEFS + "inc 1  double 2", DEFS + "[inc 1] [double 2]"),
        ("項が1つの組は括らない: `inc  1` は `inc 1`", DEFS + "inc  1", DEFS + "inc 1"),
        ("`,` の内で組む: `1 2  3 4 , 5  6` は `[1 2] [3 4] , 5 6`", "1 2  3 4 , 5  6", "[1 2] [3 4] , 5 6"),
        ("`:` の右で組む", DEFS + "n : inc 1  double 2\n\nn", DEFS + "n : [inc 1] [double 2]\n\nn"),
        ("`?` の隣の空白2つは組を作らない", "f : x ?  x + 1\n\nf 2", "f : x ? x + 1\n\nf 2"),
        ("`:` の隣の空白2つは組を作らない", DEFS + "n  :  inc 1\n\nn", DEFS + "n : inc 1\n\nn"),
        ("括りの中でも組む: `[+ 2  * 4] 5` は `[[+ 2] [* 4]] 5`", "[+ 2  * 4] 5", "[[+ 2] [* 4]] 5"),
        ("括りの縁の空白は組を作らない", "[  1 2  ]", "[1 2]"),
        ("行の終わりの空白は組を作らない", DEFS + "inc 1  ", DEFS + "inc 1"),
        ("続きの行のつなぎ目は組を作らない", "n : 1 2\n 3 4\n\nn", "n : 1 2 3 4\n\nn"),
        ("頭に空白を2つ置いた続きの行も同じ", "n : 1 2\n  3 4\n\nn", "n : 1 2 3 4\n\nn"),
        ("文字の字面の空白の後の空白2つ", "\\   \\a", "\\  \\a"),
        ("文字列の中の空白2つはそのまま", "s : `a  b`\n\ns", "s : `a  b`\n\ns"),
        ("`|` の内で組む", DEFS + "(inc 1  double 2) | 0", DEFS + "([inc 1] [double 2]) | 0"),
        ("行の中の関数の本体でも組む", "f : a b ? a + 1  b * 2\n\nf 3 4", "f : a b ? [a + 1] [b * 2]\n\nf 3 4")]
for name, a, b in SAME:
    for flags in ((), ("--strict",)):
        ra, rb = interp(a, *flags), interp(b, *flags)
        check("%s%s" % (name, " --strict" if flags else ""), ra == rb and "Traceback" not in ra[2], "%r\n    %r" % (ra, rb))
check("文字列の中の空白2つはそのまま(値)", interp("s : `a  b`\n\ns")[1].strip() == "`a  b`", interp("s : `a  b`\n\ns"))
check("空白1つだけの行は alpha1 と同じ(点なしは括りの中だけ)", interp("+ 2 * 4 5") == interp("+ 2 * 4 5", "--no-group-space"))
check("--no-group-space では空白の数を数えない(alpha1): `inc 1  double 2` は `inc 1 double 2`",
      interp(DEFS + "inc 1  double 2", "--no-group-space") == interp(DEFS + "inc 1 double 2", "--no-group-space"))
# コンパイラ: 同じ読みの木から出すので、括りで書いた綴りと同じ答え
MS = [("println_int (+ 2  * 4  5)", "println_int ([+ 2] [* 4] 5)"),
      ("f : a b ? a + 1  b * 2\n\nprintln_int ((f (@0x20000) 4) ' 1)", "f : a b ? [a + 1] [b * 2]\n\nprintln_int ((f (@0x20000) 4) ' 1)"),
      ("inc : x ? x + 1\n\ndouble : x ? x * 2\n\nprintln_int (inc double  5)", "inc : x ? x + 1\n\ndouble : x ? x * 2\n\nprintln_int ([inc double] 5)")]
for a, b in MS:
    ma, mb = machine(a), machine(b)
    check("コンパイラ: %s" % a.split("\n")[-1], ma == mb and ma.startswith("ret"), "%r %r" % (ma, mb))
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
