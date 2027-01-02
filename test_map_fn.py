#!/usr/bin/env python3
"""test_map_fn.py — 自分で書いた関数の写像 `[f,] 並び`(R50)と、撒く実引数 `x~` を 1 回だけ評価すること。
インタープリタ(既定・--check-int・--strict)とコンパイラの出力が、書いた答えと同じかを見る。出せない形は断ってよい(違う答えは出さない)。
使い方: python3 test_map_fn.py"""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
shutil.copy(os.path.join(HERE, "std.sn"), D); open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def sh(*a): return subprocess.run([sys.executable, *a], cwd=D, capture_output=True, text=True, input="", timeout=300)
HEAD = "`std.sn`@~\nsq : x ? x * x\npos : x ? x > 2\nsay : x ? seq2 (print_int x) (x + 1)\nls : [~l] ? (say 1) l~\n\n"
def check(src, want, asm=True, strict=True):
    """asm: True なら出せる事、False なら断る事、None ならどちらでもよい"""
    global bad
    open(os.path.join(D, "t.sn"), "w").write(HEAD + src); why = []
    for a in ((), ("--check-int",), ("--strict",))[:3 if strict else 2]:
        p = sh(os.path.join(HERE, "sign.py"), *a, "t.sn")
        if p.stdout != want: why.append((a, p.stdout, p.stderr[-200:]))
    c = sh(os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "t.sn")
    if c.returncode == 0:
        open(os.path.join(D, "t.s"), "w").write(c.stdout); m = re.search(r"end=ret .*?out=(b'.*?') devw", sh(os.path.join(HERE, "a64emu.py"), "t.s", "/dev/null", "5000000").stdout)
        if not m or eval(m.group(1)).decode() != want: why.append(("機械語", m and m.group(1)))
        if asm is False: why.append("断らずに出した")
    elif asm: why.append(("断り", c.stderr[-250:]))
    print(("ok  " if not why else "NG  ") + src.strip().split("\n")[-1], why or ""); bad += bool(why)
L = lambda e: "println_int_list (%s)\n" % e
# 写像
for e, w in [("[sq,] [1 2 3]~", "[1 4 9]"), ("[sq,] 1 2 3", "[1 4 9]"), ("[sq,] [1 ~ 4]~", "[1 4 9 16]"), ("[$sq,] 1 2", "[1 4]"), ("[abs,] (-1) 2 (-3)", "[1 2 3]"), ("[sq,] (sq 2) (sq 3)", "[16 81]"),
             ("[sq,] 1 (3 < 2) 3", "[1 9]"), ("([sq,] 1 2 3) ([sq,] 4 5)~", "[1 4 9 16 25]")]: check(L(e), w + "\n")      # 実引数の `!_` は消える(R95)
check("xs : 1 2 3\n" + L("[sq,] xs~") + L("[sq,] xs"), "[1 4 9]\n[1 4 9]\n")
check("xs : [sq,] [1 2 3]~\nprintln_int (xs ' 1)\n", "4\n"); check("println_int ||([sq,] [1 2 3]~)||\n", "3\n"); check("println_int ([+] ([sq,] 1 2 3)~)\n", "14\n"); check("println_int ([sq,] 4)\n", "16\n")
check("0x20000 # 7\nxs : 1 (@0x20000) 2\n" + L("[sq,] xs~"), "[1 49 4]\n", strict=False); check("0x20000 # 7\nval : x ? x\n\nxs : 1 (val (@0x20000)) 2\n" + L("[sq,] xs~"), "[1 49 4]\n")      # --strict は、読んだ物の見える並びを `~` で撒く形を断る(G7。test_spread_unknown.py); check("0x20000 # 2\n" + L("[sq,] 1 (3 < (@0x20000)) 3"), "[1 9]\n")
check("fib : n ?\n\tn < 2 : n\n\t(fib (n - 1)) + (fib (n - 2))\n\n" + L("[fib,] [1 ~ 10]~"), "[1 1 2 3 5 8 13 21 34 55]\n")
check("println_int ([+] ([pos,] 1 2 3 4)~)\nprintln_int ||([pos,] 1 2 3 4)||\n", "7\n2\n")                       # 答えが `!_` の要素は消える(R50 の `F a , F b` と V4)
check("big : x ? x * 9223372036854775807\nprintln_int ((([big,] 1 2) ' 0) = 9223372036854775807 & 1)\n", "1\n", None)
check("tw : x ? x x\n" + L("[tw,] 1 2"), "", False); check("f : [~l] ? [sq,] l~\n" + L("f 1 2 3"), "[1 4 9]\n", None)
# 範囲に関数の番地を並べた繰り返し `[a ~ b] $f`(stack_abi.md §3.1)。答えの `!_` は並びから消える
for e, w in [("[0 ~+ 1 ~ 5] $sq", "[0 1 4 9 16 25]"), ("[6 ~ 2] $sq", "[36 25 16 9 4]"), ("[1 ~ 4] $pos", "[3 4]"), ("0 ([1 ~ 3] $sq)~", "[0 1 4 9]")]: check(L(e), w + "\n")
check("r : [1 ~ 4]\n" + L("r $sq") + "println_int ([+] (r $sq)~)\nprintln_int (([1 ~ 4] $sq) ' 2)\nprintln_int ||([1 ~ 4] $sq)||\n", "[1 4 9 16]\n30\n9\n4\n")
check("tw : x ? x x\nprintln_int ||([1 ~ 3] $tw)||\n", "3\n", False)
# 端が実行時の範囲(前は、尽きても止まらなかった)
check("g : a ? [sq,] [1 ~ a]~\nh : a ? [1 ~ a] $sq\nm : [x ~t] ? (sq x) (m t)~\nk : a ? m [1 ~ a]\nj : a ? m [5 ~+ 2 ~ a]\n" + L("g 3") + L("h 4") + L("k 3") + L("g 0") + L("j 9"), "[1 4 9]\n[1 4 9 16]\n[1 4 9]\n[1 0]\n[25 49 81]\n")
# 撒く実引数は、書いた順に 1 回だけ評価する
check("println_int ([+] ([say,] 1 2 3)~)\n", "1239\n"); check("println_int ([+] ([* 2,] (say 1) (say 2))~)\n", "1210\n"); check(L("0 ([say,] 4 5)~"), "45[0 5 6]\n")
check("println_int ([+] (ls 5 6)~)\n", "113\n", None); check(L("(say 7) (ls 5 6)~"), "71[8 2 5 6]\n", None); check(L("(say 7) (ls 5 6)~ (say 8)"), "718[8 2 5 6 9]\n", None)
check("g : [~l] ? seq2 (say 3) ||l||\nprintln_int (g (ls 5 6)~)\n", "133\n", None); check("e : x ?\n\tx > 5 : 1 2\n\nprintln_int ([+] (1 (e 9)~))\nprintln_int ([+] (1 2 (e 1)~))\n", "4\n3\n", None)
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
