#!/usr/bin/env python3
"""名前のパッケージ `Foo@~`(【実装だけ】N36。設計者の experimental に合わせた撒き)の試験: 処理系とコンパイラ。python test_pkg_name.py"""
import os, sys, subprocess, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(os.path.abspath(__file__))
FOO = "#foo: x?\n\tx + 1\n\nbase: 40\n#answer: base + 2\nsecret: 99\n"
bad = 0
def check(name, got, want):
    global bad
    ok = got == want; bad += not ok
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"  got {got!r} want {want!r}"))
def interp(d, src):
    p = os.path.join(d, "main.sn"); open(p, "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, "-c", "import sys; sys.path.insert(0, %r); import sign_interp as S; S.IMPORT_STACK.append(%r); print(S.show(S.run(open(%r, encoding='utf-8').read())[-1]))" % (HERE, p, p)], capture_output=True, text=True, cwd=d)
    return (r.stdout.strip().splitlines() or [r.stderr.strip()[-200:]])[-1]
def asm(d, src):
    p = os.path.join(d, "main.sn"); open(p, "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "--asm", p], capture_output=True, text=True, cwd=d)
    if r.returncode != 0: return "ASMERR " + r.stderr.strip()[-120:]
    s = os.path.join(d, "main.s"); open(s, "w").write(r.stdout)
    e = subprocess.run([sys.executable, os.path.join(HERE, "a64emu.py"), s], capture_output=True, text=True)
    import re
    m = re.search(r"x0=(-?\d+)", e.stdout)
    return m.group(1) if m else e.stdout[-120:]
with tempfile.TemporaryDirectory() as d:
    open(os.path.join(d, "Foo.sn"), "w", encoding="utf-8").write(FOO)
    check("撒いた公開の関数", interp(d, "Foo@~\nfoo 41\n"), "42")
    check("撒いた公開の値", interp(d, "Foo@~\nanswer\n"), "42")
    check("公開でない名前は撒かれない", interp(d, "Foo@~\nsecret\n"), "!_")
    check("取り込みと定義の同名は `!_`(P2。experimental は取り込む側が勝つ)", interp(d, "answer : 7\nFoo@~\nanswer\n"), "!_")
    check("コンパイラ: 撒いた公開の関数", asm(d, "Foo@~\nfoo 41\n"), "42")
    check("コンパイラ: 撒いた公開の値", asm(d, "Foo@~\nanswer\n"), "42")
    check("無い名前のパッケージは何も定義しない", interp(d, "Bar@~\n5\n"), "5")
sys.exit(1 if bad else 0)
