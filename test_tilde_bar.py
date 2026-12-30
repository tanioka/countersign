#!/usr/bin/env python3
"""test_tilde_bar.py — 閉じの `||`・`|` の直前に付けた後置 `~` を後置と読む(`||[1 2 3] ' 1~||`)。
前は `~` を詰めた中置と読み、閉じの `||` を前置の演算子と見て断っていた。core0.2 はこの綴りを受ける。
使い方: python3 test_tilde_bar.py"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
def run(src, *flags):
    p = os.path.join(D, "t.sn"); open(p, "w", encoding="utf-8").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *flags, p], capture_output=True, text=True, env=dict(os.environ, SIGN_SHOW_LAST="1"), timeout=120)
    return (r.stdout.strip().split("\n") or [""])[-1]
for src, want in [("||[1 2 3] ' 1~||", "2"), ("||[1 2 3] ' 1~|| + 1", "3"), ("x : 1 2\n||x~||", "2"), ("||[1 2 3] ' 0~||", "3")]:
    for fl in ([],):
        got = run(src, *fl); ok = got == want; bad += not ok
        print(("ok  " if ok else "NG  ") + " ".join(fl) + " " + src.replace("\n", " ⏎ "), "" if ok else "(得: %r 期待: %r)" % (got, want))
print("NG %d" % bad if bad else "all ok"); sys.exit(1 if bad else 0)
