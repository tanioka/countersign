#!/usr/bin/env python3
"""test_book_forms.py — 入門の本にある形を、少しずつ変えてコンパイラで試す: 文字列を返す関数の答えをつなぐ形、欄を続けて引く形、構造体を並べた器。
インタープリタ(--check-int・--strict)と機械語の出力が、書いた答えと同じか。出せない形は断ってよい(違う答えは出さない)。
使い方: python3 test_book_forms.py"""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
shutil.copy(os.path.join(HERE, "std.sn"), D); open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def sh(*a): return subprocess.run([sys.executable, *a], cwd=D, capture_output=True, text=True, input="", timeout=300)
def check(src, want, asm=True):
    global bad
    open(os.path.join(D, "t.sn"), "w").write("`std.sn`@~\n" + src); why = []
    for a in (("--check-int",), ("--strict",)):
        p = sh(os.path.join(HERE, "sign.py"), *a, "t.sn")
        if p.stdout != want: why.append((a, p.stdout, p.stderr[-200:]))
    c = sh(os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "t.sn")
    if c.returncode == 0:
        open(os.path.join(D, "t.s"), "w").write(c.stdout); m = re.search(r"end=ret .*?out=(b'.*?'|b\".*?\") devw", sh(os.path.join(HERE, "a64emu.py"), "t.s", "/dev/null", "5000000").stdout)
        if not m or eval(m.group(1)).decode() != want: why.append(("機械語", m and m.group(1)))
    elif asm: why.append(("断り", c.stderr[-250:]))
    print(("ok  " if not why else "NG  ") + src.strip().split("\n")[-1], why or ""); bad += bool(why)
C = "cls : n ?\n\tn < 0 : `neg`\n\tn = 0 : `zero`\n\t`pos`\n\n"
check(C + "println [(cls -3) (cls 0) (cls 8)]\n", "negzeropos\n"); check(C + "f : n ? `x` (cls n) `y`\nprintln (f 3)\n", "xposy\n"); check(C + "0x20000 # 0\nprintln ((cls (@0x20000)) ` ok`)\n", "zero ok\n")
check(C + "sc : n ? seq2 (print_int n) (n - 2)\nprintln ((cls (sc 1)) (cls (sc 2)) ` ok`)\n", "12negzero ok\n")            # 中の呼びは 1 回だけ、書いた順
check("mb : n ?\n\tn > 1 : `big`\n\nprintln ((mb 3) `-` (mb 0) `.`)\n", "big-.\n"); check(C + "g : n ?\n\tn > 5 : cls n\n\t`low`\n\nprintln ((g 8) ` ` (g 2))\n", "pos low\n"); check(C + "println ((cls 1) 5 \\c)\n", "pos5c\n")
P = "".join("%s : [\n\tname : `%s`\n\tage : %d\n]\n\n" % (a, b, c) for a, b, c in (("ann", "Ann", 31), ("bob", "Bobby", 25), ("cy", "Cy", 40)))
T = "ast : [\n\top : `+`\n\tl : 1\n\tr : [\n\t\top : `*`\n\t\tl : -2\n\t]\n]\n\n"
check(T + "println (ast ' r ' op)\nprintln_int (ast ' r ' l)\nprintln_int ((ast ' r ' zz) | 8)\n", "*\n-2\n8\n"); check(T + "op : 5\ng : ast ? ast\nprintln (ast ' r ' op)\nprintln_int (g op)\n", "*\n5\n")
for L in ("people : [ann bob cy]\n", "people : ann , bob , cy\n"):
    check(P + L + "println ((people ' 1) ' name)\nprintln_int ((people ' -1) ' age)\nprintln_int (((people ' 5) ' age) | 99)\nprintln_int (((people ' 1) ' foo) | 99)\nprintln_int ||people||\n", "Bobby\n40\n99\n99\n3\n")
check(P + "people : [ann bob cy]\nage_at : i ? (people ' (i)) ' age\nname_at : i ? (people ' (i)) ' name\noldest : i b ?\n\ti >= 3 : b\n\t(age_at i) > (age_at b) : oldest (i + 1) i\n\toldest (i + 1) b\n\nprintln (name_at (oldest 0 0))\nf : people ? people + 1\nprintln_int (f 4)\n", "Cy\n5\n")
check("age : 7\nq : [\n\tage : 1\n\tz : 2\n]\n\nw : [\n\tin : q\n\tq : 3\n]\n\nprintln_int ((w ' in ' z) | 9)\n", "9\n", False)                # 欄の右辺の名前は、同じ括りの欄が先(R133)
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
