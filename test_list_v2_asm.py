#!/usr/bin/env python3
"""test_list_v2_asm.py — コンパイラの --list-v2。前の読みで同じ意味に書ける形は木を書き直して(sign_v2check.lower)新しい読みの答えを機械語で出す。
それ以外は関門: インタープリタで前の読みと新しい読みを比べ、答えの変わらないプログラムだけを通す(機械語は旗なしと同じ)。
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
DIFF = ["||[[1 2] 3]||", "g : [~xs] ? xs\n\ng 5\ng 5 6", "f : [x ~xs] ? xs & 1 | 2\n\nf 5", "m : 1 2 , 3 4\n\n||m [5 6]||"]
# 前の読みで同じ意味に書ける形(sign_v2check.lower)は、書き直した木から機械語を出す = 新しい読みの答え
NEW = ["([5 6] ' 1~) + 1", "xs : 5 6 7\n\n(xs ' 2~) + 1", "g : [~xs] ? xs * 2\n\ng 5", "0x10000 # 5\ng : [~xs] ? xs + 1\n\ng (@0x10000)", "g : [~xs] ? xs * 2\n\n(g (3 < 2)) + 1",
       "||[[1 2] [3 4]]||", "m : [[1 2] [3 4]]\n\n(m ' 1) ' 0", "0x10000 # 1\nxs : 1 2\nys : 3 4\nm : [xs ys]\n\n(m ' (@0x10000)) ' 0", "m : [[1 2] [3 4] [5 6]]\n\nm ' 2",
       "len : [x ~xs] ?\n\txs ' 0 : 1 + (len xs)\n\t1\n\nys : 4 5 6\nlen ys", "0x10000 # 7\nsum : [x ~xs] ?\n\txs ' 0 : x + (sum xs)\n\tx\n\nsum 1 2 (@0x10000)", "f : [x ~xs] ? x + (xs ' 0)\n\n(f 5) + 1",
       "f : x ? x ' 0~\n\n(f 5) + 1", "0x10000 # 5\nf : x ? ||x||\n\n(f (@0x10000)) + 10", "f : x ? ||x||\n\nf (3 < 2)",
       "xs : [10 20]\nxs ' -1~", "5 ' 0~", "f : [~xs] ? xs ' -1~\n\nf [4 5 6]", "f : x ? (x ' -1~) + 1\n\nf 5", "([10 , 20] ' 1~) == 20", "0x10000 # 6\nf : [~xs] ? xs ' -1~\n\nf [4 5 (@0x10000)]",
       "g : x ? x + 1\np : x ? g (x > 5)\nw : x ? ||(p x)||\n\nw 3", "g : x ? x + 1\np : x ? g (x > 5)\nw : x ? ||(p x)||\n\n(w 7) + 1", "0x10000 # 5\n||((@0x10000) - 9)||", "k : x y ? x + y\n[(||(k 2 (3 < 2))||) 9]"]
for src in SAME:
    rc0, o0, e0 = asm(src); rc1, o1, e1 = asm(src, "--list-v2")
    check("同じ答えの物は旗なしと同じ機械語: " + src.replace("\n", " ⏎ "), rc0 == 0 and rc1 == 0 and o0 == o1 and o0.strip() != "", "(rc %d %d %s)" % (rc0, rc1, e1[:120]))
for src in DIFF:
    rc0, o0, e0 = asm(src); rc1, o1, e1 = asm(src, "--list-v2")
    check("答えの変わる物は断る: " + src.replace("\n", " ⏎ "), rc1 != 0 and o1.strip() == "" and "--list-v2" in e1 and "新しい読み" in e1, "(rc %d %s)" % (rc1, (e1 or o1)[:120]))
rc, o, e = asm("xs : 1 2\n\n[xs (@0x10000)]", "--list-v2")
check("読みの分かれうる形があって、書いていない番地を読む物(入力)は断る", rc != 0 and "書いていない番地" in e, e[:120])
# 新しい読みの答え: インタープリタ(--list-v2)と機械語(--asm --list-v2、エミュレータ)を dt.py で照らす
import glob, shutil
W = os.path.join(D, "dt"); os.makedirs(W)
for f in glob.glob(os.path.join(HERE, "*.py")) + [os.path.join(HERE, "std.sn")]: shutil.copy(f, W)
open(os.path.join(W, "new.txt"), "w", encoding="utf-8").write("".join("n%d§%s\n" % (i, src.replace("\n", "⏎")) for i, src in enumerate(NEW)))
r = subprocess.run([sys.executable, "dt.py", "new.txt", "default"], capture_output=True, text=True, timeout=1200, cwd=W, env=dict(os.environ, DT_LIST_V2="1", DT_CHECKINT="1"))
lines = [l for l in r.stdout.split("\n") if l.startswith("n")]
check("dt が全部の行を出す", len(lines) == len(NEW), r.stdout[-300:] + r.stderr[-300:])
for l in lines:
    i = int(l[1:l.index(":")])
    check("新しい読みの答えを機械語で出す: " + NEW[i].replace("\n", " ⏎ "), "<<<" not in l and "ASMERR" not in l, l[:160])
for src in NEW[:3]:
    rc0, o0, e0 = asm(src); rc1, o1, e1 = asm(src, "--list-v2")
    check("前の読みと違う機械語: " + src.replace("\n", " ⏎ "), rc1 == 0 and o1.strip() != "" and o0 != o1, e1[:120])
# 取り込みのあるプログラム: 取り込んだ定義も開いて形を見る。書き直した自分の木から機械語を出す
open(os.path.join(D, "lib.sn"), "w", encoding="utf-8").write("seq2 : a b ? b\ndbl : x ? x * 2\n")
IMP = "`lib.sn`@~\n\nseq2 (0x10008 # 3) (dbl (@0x10000))"
rc0, o0, e0 = asm(IMP); rc1, o1, e1 = asm(IMP, "--list-v2")
check("取り込みのある物も、形で分かれば入力を読んでも旗なしと同じ機械語", rc0 == 0 and rc1 == 0 and o0 == o1 and o0.strip() != "", e1[:160])
# 形を見ただけで同じ答えと分かる物(sign_v2check.py)は、入力を読んでも、--real-dev でも通す
OPEN = "f : a ? a * 2 + 1\n\nf (@0x10000)"
rc0, o0, e0 = asm(OPEN); rc1, o1, e1 = asm(OPEN, "--list-v2")
check("形で分かる物は、入力を読んでも旗なしと同じ機械語", rc0 == 0 and rc1 == 0 and o0 == o1 and o0.strip() != "", e1[:120])
rc0, o0, e0 = asm(OPEN, "--real-dev"); rc1, o1, e1 = asm(OPEN, "--list-v2", "--real-dev")
check("形で分かる物は --real-dev でも通す", rc0 == rc1 and o0 == o1, e1[:120])
rc, o, e = asm("xs : 1 2\n\n||[xs xs]||", "--list-v2", "--real-dev")
check("読みの分かれうる形は --real-dev と一緒に出さない", rc != 0 and "--real-dev" in e, e[:120])
print("NG %d" % bad if bad else "all ok"); sys.exit(1 if bad else 0)
