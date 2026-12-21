#!/usr/bin/env python3
"""test_higher_order.py — 関数の番地を渡す形(写像・畳み込み・取り込んだ関数の番地)、残りを受ける口 `[h ~t]` へ並べて渡す実引数、並びの項を評価する順。
インタープリタ(--check-int)の出力と機械語の出力が、書いた答えと同じか。asm=None の形は断ってよい(違う答えは出さない)。
使い方: python3 test_higher_order.py"""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
shutil.copy(os.path.join(HERE, "std.sn"), D); open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def sh(*a): return subprocess.run([sys.executable, *a], cwd=D, capture_output=True, text=True, input="", timeout=300)
HEAD = "`std.sn`@~\nsq : x ? x * x\npos : x ? x > 2\nadd : a b ? a + b\nsay : x ? seq2 (print_int x) (x + 1)\nl2 : x ? (say 1) x x\nsc : x ? seq2 (print_int x) `ab`\nbs : x ? `a` (seq2 (print_int x) x) `b`\n\n"
def check(src, want, asm=True):
    global bad
    open(os.path.join(D, "t.sn"), "w").write(HEAD + src); why = []
    p = sh(os.path.join(HERE, "sign.py"), "--check-int", "t.sn")
    if want is not None and p.stdout != want: why.append(("処理系", p.stdout, p.stderr[-200:]))
    want = p.stdout if want is None else want
    c = sh(os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "t.sn")
    if c.returncode == 0:
        open(os.path.join(D, "t.s"), "w").write(c.stdout); m = re.search(r"end=ret .*?out=(b'.*?'|b\".*?\") devw", sh(os.path.join(HERE, "a64emu.py"), "t.s", "/dev/null", "5000000").stdout)
        if not m or eval(m.group(1)).decode() != want: why.append(("機械語", m and m.group(1), want))
    elif asm: why.append(("断り", c.stderr[-250:]))
    print(("ok  " if not why else "NG  ") + " / ".join(src.strip().split("\n")[-2:]), why or ""); bad += bool(why)
L = lambda e: "println_int_list (%s)\n" % e
MP = "mp : f [h ~t] ? (@f h) (mp f t)~\n"
# 関数を受け取る写像・選び出し・畳み込み(前は、後ろの実引数を受け取らずに答えの後ろへ積んでいた)
check(MP + L("mp $sq 1 2 3") + L("mp $sq (4 5)") + "xs : 6 7\n" + L("mp $sq xs"), "[1 4 9]\n[16 25]\n[36 49]\n")
check(MP + "inc : x ? x + 1\n" + L("mp $inc (mp $sq 1 2 3)") + L("(mp $sq 1 2 3) 7"), "[2 5 10]\n[1 4 9 7]\n")
check("fl : f [h ~t] ? ((@f h) & h) (fl f t)~\n" + L("fl $pos 1 2 3 4"), "[3 4]\n")
check("fo : f a [h ~t] ?\n\t||t|| = 0 : @f a h\n\tfo f (@f a h) t\n\nprintln_int (fo $add 0 1 2 3)\n", "6\n")
check("sm : f [h ~t] ?\n\t||t|| = 0 : @f h\n\t(@f h) + (sm f t)\n\nprintln_int (sm $sq 1 2 3)\n", "14\n")
check("g : f [~l] ? (@f (l ' 0)) ||l||\n" + L("g $sq 4 5 6"), "[16 3]\n"); check("g : a [h ~t] ? (h + a) (g a t)~\n" + L("g 5 1 2 3") + L("g 5 1 2"), "[6 7 8]\n[6 7]\n")
check("g : [h ~t] ? (h + 1) (g t)~\n" + L("g 1 2 3") + L("g 1 2"), "[2 3 4]\n[2 3]\n"); check("f : [~l] ? [sq,] l~\nh : [~l] ? [+] ([sq,] l~)~\nk : [~l] ? [* 2,] l~\n" + L("f 1 2 3") + "println_int (h 1 2 3)\n" + L("k 1 2 3"), "[1 4 9]\n14\n[2 4 6]\n")
check("f : [x ~l] ? [sq,] l~\n" + L("f 1 2 3"), "[4 9]\n"); check("g : f a ? @f a\n" + L("g $sq 4 5 6"), "[16 5 6]\n"); check("g : f a b ? @f (a + b)\n" + L("g $sq 4 5 6"), "[81 6]\n")
# 前の口に字面の器が来る呼びは、器を先に繋いで前から取る(後ろをまとめない)
check("0x10000 # 4\nf : x [b ~bs] ? bs\n" + L("f [(@0x10000) 2] [3 4] 5"), "[3 4 5]\n"); check("pair : [a ~as] [b ~bs] ? a + b\nprintln_int (pair [2 3] [1 2] 7)\n", "5\n")
# 取り込んだ関数の番地
check(MP + "ap : f x ? @f x\na2 : f x y ? @f x y\nprintln_int (ap $abs (-3))\nprintln_int (a2 $max 3 8)\n" + L("mp $abs (-1) 2 (-3)") + L("[1 ~ 3] $even"), "3\n8\n[1 2 3]\n[0 1 0]\n")
check("p : $abs\nprintln_int (@p (-3))\n", "3\n"); check("g : abs ? abs + 1\nprintln_int (g 4)\n", "5\n")
# 器を途中の口へそのまま渡す(前から 1 つずつ取られる)・数の並びと番地が混ざる: 違う答えを出さない
check("g : [h ~t] f ? (@f h) (g t f)~\n" + L("g [1 2 3] $sq"), None, None); check("g : f l i ?\n\ti >= ||l|| : 0\n\t(print_int (@f (l ' (i)))) : g f l (i + 1)\n\tg f l (i + 1)\n\nprintln_int (g $sq (~[4 5 6]) 0)\n", None, None)
check("g : f l i ?\n\ti >= ||l|| : 0\n\t(print_int (@f (l ' (i)))) : g f (~l) (i + 1)\n\t0\n\nprintln_int (g $sq (~[4 5 6]) 0)\n", "1625360\n")
for s in ("k : v ? v $sq\nprintln_int_list (k 1 2 3)\n", "k : [~v] ? v $sq\nprintln_int ||(k 1 2 3)||\n", "k : v ? 5 $sq\nprintln_int ||(k 1)||\n"): check(s, None, None)
# 範囲の写像 `[a ~ b] $f` と、構造体の並びを実行時に引く形が同じ源にある(前は構造体を直す途中で関数の番地を印に変え、範囲の写像が読めなくなって断っていた)
check("ann : [\n\tname : `Ann`\n\tage : 31\n]\n\nbob : [\n\tname : `Bobby`\n\tage : 25\n]\n\npeople : [ann bob]\n0x20010 # 1\n" + L("[1 ~ 4] $pos") + "println ((people ' (@0x20010)) ' name)\n", "[3 4]\nBobby\n")
# 定義の無い名前に当てた `$` は `!_` で、並びから消える(R21・R56)。インタープリタは前、要素に残していた
check(L("[1 ~ 4] $nosuch") + L("1 2 $nosuch") + "println_int ||(1 2 $nosuch)||\n", "[1 2 3 4]\n[1 2]\n2\n")
# 累積を、器を組み立てて返す関数の答えで置き換える(差し込みの並べ替え。本 01_recipes のレシピ 5)
INS = "ins : i [h ~t] ?\n\ti <= h : i h t~\n\tt : h (ins i t)~\n\th i\n\nisort : k n [~acc] ?\n\tk = n : acc\n\tisort (k + 1) n (ins k acc)\n\n"
check(INS + L("isort 1 4 0") + L("isort 0 9 5") + L("isort 3 3 7"), "[0 1 2 3]\n[0 1 2 3 4 5 5 6 7 8]\n[7]\n")
check("dup : [h ~t] ? h h t~\ngr : k [~acc] ?\n\tk = 0 : acc\n\tgr (k - 1) (dup acc)\n\n" + L("gr 3 7") + L("gr 0 7 8"), "[7 7 7 7]\n[7 8]\n")
# 上向きのカウンタが負から始まる累積: 回る回数の見積もりに、入口の値が負の分と 1 回を足す(前は見積もりが外れて `!_`)
CNT = "isort : k n [~acc] ?\n\tk = n : acc\n\tisort (k + 1) n acc~ k\n\nh : s ? isort s 4 0\n"
check(CNT + L("isort (-5) 4 0") + L("h (-3)") + L("h 2"), "[0 -5 -4 -3 -2 -1 0 1 2 3]\n[0 -3 -2 -1 0 1 2 3]\n[0 2 3]\n")
check(INS + "g : a b ? isort (a - 2) b 9\n" + L("isort (-5) 4 0") + L("g (-4) 3"), "[-5 -4 -3 -2 -1 0 0 1 2 3]\n[-6 -5 -4 -3 -2 -1 0 1 2 9]\n")
check("cnt : k n [~acc] ?\n\tk > n : acc\n\tcnt (k + 1) n acc~ (k * k)\n\n" + L("cnt (-3) 3 0") + "println_int ||(cnt (-100) 100 0)||\n", "[0 9 4 1 0 1 4 9]\n202\n")
# 恒等射に付けた名前の番地 `$i`・`$[i]`(`i : _`)は `$_` と同じ恒等射の番地(R49)。前のインタープリタは値の名前と読んで `!_` にしていた
IDN = "i : _\nap : f x ? @f x\nmp : f [h ~t] ? (@f h) (mp f t)~\nq : $i\n"
check(IDN + "println_int (ap $i 9)\nprintln_int (ap $[i] 6)\nprintln_int (@q 7)\n" + L("mp $i 1 2 3"), "9\n6\n7\n[1 2 3]\n")
check(IDN + "inc : x ? x + 1\nsw : i x ? ap i x\nprintln_int (sw $inc 4)\n", "5\n")
# 仮引数に当てた `$f`: 番地だけが来る口なら同じ番地(μ、R99)、数だけが来る口なら `!_`。混ざる口は断る
check("inc : x ? x + 1\ndbl : x ? x * 2\ntw : f ? $f\npick : f g k ?\n\tk > 0 : $f\n\t$g\n\nprintln_int (@(tw $inc) 5)\nprintln_int (@(pick $inc $dbl 1) 5)\nprintln_int (@(pick $inc $dbl 0) 5)\n", "6\n6\n10\n")
check("tw : f ? $f\ntw2 : f ? $f + 1\nprintln_int ((tw 5) | 7)\nprintln_int (tw2 5)\n", "7\n1\n")
# 手続き(`:` の行の無い字下げの本体)は行を順に評価し、最後でない行が `!_` ならそこで止まって `!_`(R76)
check("pp : x ?\n\t(3 < 2)\n\tprint_int 5\n\tx\n\nqq : x ?\n\tprint_int 7\n\t(3 < 2)\n\tx\n\nrr : x ?\n\tprint_int 8\n\tx + 1\n\nprintln_int ((pp 1) | 99)\nprintln_int ((qq 1) | 99)\nprintln_int ((rr 1) | 99)\n", "99\n799\n82\n")
# 関数に当てた値の演算子は解なしで `!_`(R87。`[+ inc] 5`・`|inc| 5` は 5)
check("inc : x ? x + 1\ni : _\ns : [+ inc]\nprintln_int ([+ inc] 5)\nprintln_int (s 5)\nprintln_int ([+ i] 5)\nprintln_int (|inc| 5)\n", "5\n5\n5\n5\n")
# 値だけが来る括りの仮引数の名前に当てた `$` は `!_`(R99)。括りの名前が外の関数の名前を隠す形も崩さない
check("inc : x ? x + 1\nf : [inc] ? inc + 1\ng : [a b] ? ($a == $a) | (a + b)\nprintln_int (f 5)\nprintln_int (g [3 4])\n", "6\n7\n")
# 返した構造体の関数の欄(R125): 仮引数を使わない 1 つの関数に決まれば関数のまま、枝で違う関数なら `!_`
check("inc : x ? x + 1\ndbl : x ? x * 2\nq : x ? [g : inc]\nf : y ?\n\ty > 0 : [g : inc]\n\t[g : dbl]\n\nk : v ? v + 1\nprintln_int ((q 1) ' g 4)\nprintln_int (k ((f 1) ' g 4))\n", "5\n5\n")
# 並びの項は、書いた順に 1 回ずつ評価する
for e, w in (("(say 7) (l2 5)~ (say 8)", "718[8 2 5 5 9]"), ("(l2 5)~ (say 8) (l2 6)~", "181[2 5 5 9 2 6 6]"), ("(say 7) (l2 5)~", "71[8 2 5 5]"), ("(seq2 (print_int 9) 9) (pos (say 4)) (l2 1)~ (seq2 (print_int 8) 8)", None)): check(L(e), w and w + "\n", w is not None or None)
check("f : a ? a (say a) (l2 a)~ (say 3)\n" + L("f 4"), "413[4 5 2 4 4 4]\n"); check("println ((sc 1) (bs 2) (sc 3))\n", "123aba2bab\n"); check("println ((sc 1) (bs 2) (sc 3) (bs 4) 5)\n", "1234aba2baba4b5\n")
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
