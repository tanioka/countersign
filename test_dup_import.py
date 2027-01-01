#!/usr/bin/env python3
"""test_dup_import.py — 取り込んだ名前と自分の定義(か、2 つの取り込み)の同名は、知らせて、ファイルの中で先に書いた方が残る(設計者の答え 2027-01-01、#313 の問1)。
インタープリタ(既定・--check-int・--strict)とコンパイラが同じ答え・同じ知らせを出す事、取り込んだファイルの中ではその名前が自分の定義を指したままな事、
取り込みを後ろに書いても名前が引ける事(P2)を見る。
使い方: python3 test_dup_import.py"""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
shutil.copy(os.path.join(HERE, "std.sn"), D)
W = lambda n, s: open(os.path.join(D, n), "w", encoding="utf-8").write(s)
W("a.sn", "`std.sn`@~\ntwice : n ? max (n * 2) 10\n"); W("b.sn", "max : a b ? a - b\nsub3 : n ? max n 3\n"); W("c.sn", "`std.sn`@~\n#pub : n ? max n 10\n")
def sh(*a): return subprocess.run([sys.executable, *a], cwd=D, capture_output=True, text=True, input="", timeout=300)
said = lambda e: sorted(set(re.findall(r"name-duplicate: (?:\S+: )?名前 (\w+) が", e)))
def check(nm, src, want, dup=(), refuse=False):
    """refuse: コンパイラは断ってよい(違う答えは出さない)"""
    global bad
    W("t.sn", src); why = []
    for a in ((), ("--check-int",), ("--strict",)):
        p = sh(os.path.join(HERE, "sign.py"), *a, "t.sn")
        if p.stdout != want or said(p.stderr) != sorted(dup): why.append(("処理系",) + a + (p.stdout, p.stderr[-300:]))
    a = sh(os.path.join(HERE, "sign.py"), "--asm", "t.sn")
    if a.returncode == 0:
        W("t.s", a.stdout); m = re.search(r"end=ret .*out=(b'.*?') devw", sh(os.path.join(HERE, "a64emu.py"), "t.s", "/dev/null", "2000000").stdout)
        if not m or eval(m.group(1)).decode() != want: why.append(("コンパイラ", m and m.group(1)))
    elif not refuse: why.append(("断り", a.stderr[-300:]))
    if said(a.stderr) != sorted(dup): why.append(("コンパイラの知らせ", a.stderr[-300:]))
    print(("ok  " if not why else "NG  ") + nm, why or ""); bad += bool(why)
S = "`std.sn`@~\n"
check("取り込みが先なら、取り込んだ物", S + "\nmax : a b ? a * 100 + b\n\nprintln_int ((max 3 4) | 99)\n", "4\n", ["max"])
check("自分の定義が先なら、自分の定義", "max : a b ? a * 100 + b\n" + S + "println_int (max 3 4)\nprintln_int (clamp 5 1 3)\n", "304\n3\n", ["max"])
check("自分の定義が先、取り込みが使う行より後", "max : a b ? a * 100 + b\nk : max 3 4\n" + S + "println_int k\n", "304\n", ["max"])
check("取り込んだ中では、元の定義のまま", S + "str_len : p ? 7\nprintln `abc`\nprintln_int (clamp 5 1 3)\n", "abc\n3\n", ["str_len"])
check("値の同名。取り込みは後ろ", "println_int 5\nmax : 5\nprintln_int (max | 9)\n" + S, "5\n5\n", ["max"])
check("2 段の取り込みと、自分の定義", "`a.sn`@~\n" + S + "max : 5\nprintln_int (twice 8)\nprintln_int (max 3 4)\n", "16\n4\n", ["max"])
check("2 つの取り込みの同名", "`a.sn`@~\n`b.sn`@~\nprintln_int (twice 8)\nprintln_int (sub3 8)\nprintln_int (max 3 4)\n", "16\n5\n4\n", ["max"])
check("2 つの取り込みの同名(逆の順)", "`b.sn`@~\n`a.sn`@~\nprintln_int (twice 8)\nprintln_int (sub3 8)\nprintln_int (max 3 4)\n", "16\n5\n-1\n", ["max"])
check("同じファイルを 2 つの道で取り込む(同名でない)", S + "`a.sn`@~\nprintln_int (twice 8)\nprintln_int (max 3 4)\n", "16\n4\n")
check("別の取り込みが開いた物を使う取り込み", S + "`a.sn`@~\nmax : 1\nprintln_int (twice 8)\nprintln_int (min 3 4)\n", "16\n3\n", ["max"])
check("公開の印のある取り込み", S + "`c.sn`@~\nprintln_int (pub 8)\nprintln_int (max 3 4)\n", "10\n4\n")
check("仮引数は隠しなので、同名でない", S + "f : max ? max + 1\nprintln_int (f 4)\n", "5\n")
check("同じ名前の定義が、仮引数にもある", S + "f : max ? max + 1\nmax : 3\nprintln_int (f 4)\nprintln_int (max 3 8)\n", "5\n8\n", ["max"])
check("取り込みより前の行から引く", "k : min 3 4\nprintln_int k\n" + S, "3\n")
check("同名が無ければ、今までどおり", S + "mymax : a b ? a * 100 + b\n\nprintln_int (mymax 3 4)\n", "304\n")
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
