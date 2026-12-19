#!/usr/bin/env python3
"""利用者の名前と std.sn の中の名前がぶつかっても、コンパイルした物がインタープリタと同じ答えを出す事(仮引数が勝つ)。
使い方: python3 test_name_clash.py [--all]   --all は std.sn の仮引数と関数の名前を全部試す(数分)"""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def sh(*a): return subprocess.run([sys.executable, *a], cwd=D, capture_output=True, text=True, input="", timeout=120)
def check(nm, src):
    global bad
    open(os.path.join(D, "t.sn"), "w", encoding="utf-8").write("`std.sn`@~\n" + src)
    i = sh(os.path.join(HERE, "sign.py"), "--check-int", "t.sn").stdout; a = sh(os.path.join(HERE, "sign.py"), "--asm", "t.sn")
    open(os.path.join(D, "t.s"), "w", encoding="utf-8").write(a.stdout)
    e = sh(os.path.join(HERE, "a64emu.py"), "t.s", "/dev/null", "400000").stdout if a.returncode == 0 else a.stderr
    m = re.search(r"end=ret .*out=(b'.*?') devw", e); c = bool(m) and bool(i) and eval(m.group(1)).decode() == i
    print(("ok  " if c else "NG  ") + nm + ("" if c else "\n" + repr((i, e[-300:])))); bad += not c
TAIL = "println `ok`\nprintln_float 2.5\nprintln_int (str_to_int (seq2 (str_put 4x600000 `-17`) 4x600000))\n"
std = open(os.path.join(HERE, "std.sn"), encoding="utf-8").read(); ps, fs = set(), set()
for m in re.finditer(r"(?m)^([a-z]\w*) :((?: +[\[\]~\w]+)+) \?", std): fs.add(m.group(1)); ps |= set(re.findall(r"[a-z]\w*", m.group(2)))
ps -= fs; full = "--all" in sys.argv
for p in sorted(ps if full else ps & {"d", "n", "i", "x", "p", "a", "dst", "s"}):
    check(f"関数の名前 {p}", f"{p} : q0 ? q0 + 1\nprintln_int ({p} 41)\n" + TAIL)
    check(f"値の名前 {p}", f"{p} : 41\nprintln_int ({p} + 1)\n" + TAIL)
for f in sorted(fs if full else fs & {"max", "abs", "print_int", "seq2", "str_len"}): check(f"仮引数の名前 {f}", f"zq : {f} ? {f} + 1\nprintln_int (zq 41)\n")
check("再帰の関数 d", "d : n ?\n\tn < 1 : 0\n\t1 + (d (n - 1))\n\nprintln_int (d 10)\n")
check("取り込みを後ろに書く", "d : n ? n + 1\n`std.sn`@~\nprintln_int (d 10)\n")
print("全部通った" if not bad else f"{bad} 件 NG"); sys.exit(bool(bad))
