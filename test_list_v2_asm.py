#!/usr/bin/env python3
"""test_list_v2_asm.py — コンパイラの --list-v2 の関門。コンパイラはリスト操作チートシートの読みをまだ機械語にしていないので、
旗の下では、インタープリタで前の読みと新しい読みを比べ、答えの変わらないプログラムだけを通す(機械語は旗なしと同じ)。
答えの変わるプログラムは理由を言って断る(黙って前の読みの答えを出さない)。
使い方: python3 test_list_v2_asm.py"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
def asm(src, *flags):
    p = os.path.join(D, "t.sn"); open(p, "w", encoding="utf-8").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", *flags, p], capture_output=True, text=True, timeout=300)
    return r.returncode, r.stdout, r.stderr
def check(name, ok, note=""):
    global bad
    print(("ok  " if ok else "NG  ") + name, "" if ok else note); bad += not ok
SAME = ["1 + 2", "f : a b ? a * b\n\nf 3 4", "xs : 1 2 3\n\nxs ' 1", "f : a b ? [a b]\n\nf 1 2", "len : [x ~xs] ?\n\txs ' 0 : 1 + (len xs)\n\t1\n\nlen 1 2 3",
        "0x10000 # 5\nf : a ? a + 1\n\nf (@0x10000)"]
DIFF = ["f : x ? x ' 0~\n\n(f 5) + 1", "||[[1 2] [3 4]]||", "g : [~xs] ? xs * 2\n\ng 5", "f : [x ~xs] ? xs & 1 | 2\n\nf 5", "m : 1 2 , 3 4\n\n||m [5 6]||"]
for src in SAME:
    rc0, o0, e0 = asm(src); rc1, o1, e1 = asm(src, "--list-v2")
    check("同じ答えの物は旗なしと同じ機械語: " + src.replace("\n", " ⏎ "), rc0 == 0 and rc1 == 0 and o0 == o1 and o0.strip() != "", "(rc %d %d %s)" % (rc0, rc1, e1[:120]))
for src in DIFF:
    rc0, o0, e0 = asm(src); rc1, o1, e1 = asm(src, "--list-v2")
    check("答えの変わる物は断る: " + src.replace("\n", " ⏎ "), rc1 != 0 and o1.strip() == "" and "--list-v2" in e1 and "新しい読み" in e1, "(rc %d %s)" % (rc1, (e1 or o1)[:120]))
rc, o, e = asm("f : a ? a + 1\n\n||f (@0x10000)||", "--list-v2")
check("読みの分かれうる形があって、書いていない番地を読む物(入力)は断る", rc != 0 and "書いていない番地" in e, e[:120])
# 形を見ただけで同じ答えと分かる物(sign_v2check.py)は、入力を読んでも、--real-dev でも通す
OPEN = "f : a ? a * 2 + 1\n\nf (@0x10000)"
rc0, o0, e0 = asm(OPEN); rc1, o1, e1 = asm(OPEN, "--list-v2")
check("形で分かる物は、入力を読んでも旗なしと同じ機械語", rc0 == 0 and rc1 == 0 and o0 == o1 and o0.strip() != "", e1[:120])
rc0, o0, e0 = asm(OPEN, "--real-dev"); rc1, o1, e1 = asm(OPEN, "--list-v2", "--real-dev")
check("形で分かる物は --real-dev でも通す", rc0 == rc1 and o0 == o1, e1[:120])
rc, o, e = asm("xs : 1 2\n\n||[xs xs]||", "--list-v2", "--real-dev")
check("読みの分かれうる形は --real-dev と一緒に出さない", rc != 0 and "--real-dev" in e, e[:120])
print("NG %d" % bad if bad else "all ok"); sys.exit(1 if bad else 0)
