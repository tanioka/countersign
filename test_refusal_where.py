#!/usr/bin/env python3
"""test_refusal_where.py — コンパイラが断った時に添える、所(関数と行)と直し方(sign_where.py)の試験。
- 所: 断る源ごとに、言う行と関数の名前。直し方は、画面に出た行のとおりに源を書き換えて、機械語の出力とインタープリタの出力を比べる
- 並べる: 出し直しで出せる源と一緒に置いても、断る源の方の行を言うか。問題の無い行を足しても、行がずれないか
- 元のまま: 断った後も、ふつうの源の機械語が変わらないか。断る時に、書き出す先のファイルを作らないか
- 読めない源: 読む段の誤りにも、行と桁を出すか
- 落ちない: 記録してある断る源で、案内の中の誤りが無いか
使い方: python3 test_refusal_where.py [所|並べる|元のまま|読めない|落ちない] …"""
import collections, contextlib, io, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000); os.environ.pop("SIGN_SHOW_LAST", None)
import a64emu, sign_asm as A, sign_interp as S, sign_where as W
D = tempfile.mkdtemp(); shutil.copy(os.path.join(HERE, "std.sn"), D); os.chdir(D); W.DEBUG = True; bad = n = now = 0; cnt = collections.Counter()
def ok(name, c, why=""):
    global bad, n
    n += 1
    if not c: bad += 1; print("NG  %s\n    %s" % (name, str(why).replace("\n", "\n    ")[:1500]))
def comp(src, args=()):
    """(終わりの値, 機械語, 知らせ)"""
    S.POS.clear(); S.POS_KEEP.clear(); open("t.sn", "w", encoding="utf-8").write(src); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False; o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main(["t.sn", "--no-lint", *args])
    return rc, o.getvalue(), e.getvalue()
def machine(src):
    rc, text, err = comp(src)
    if rc: return "断り " + err
    m = a64emu.Emu(text, b"", 20_000_000); why = m.run(); return (m.out if isinstance(m.out, str) else bytes(m.out).decode("utf-8", "replace")) + ("" if why == "ret" else " 止まる " + why)
def interp(src):
    open("i.sn", "w", encoding="utf-8").write(src); r = subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "i.sn"], capture_output=True, text=True, errors="replace", timeout=60)
    return r.stdout if r.returncode == 0 else "誤り " + r.stderr
def told(err):
    """(言った行, 関数の名前, 直し方の [(行, 文)], 直し方の足す行, 直し方の言葉)"""
    where, _, fix = err.partition("  直し方: "); m = re.search(r"^  場所: (?:(?:関数|定義) `([^`]+)` の )?", where, re.M); row = r"^  +(\d+) \| (.*)$"
    return [int(l) for l, _ in re.findall(row, where, re.M)], m and m.group(1), [(int(l), t) for l, t in re.findall(row, fix, re.M)], re.findall(r"^     \+ \| (.*)$", fix, re.M), fix.split("\n")[0]
def mend(src, err):
    """画面の直し方のとおりに書き換えた源"""
    _, _, rows, more, _ = told(err); L = src.split("\n")
    if not rows: return None
    for l, t in rows: L[l - 1] = t
    k = min(l for l, _ in rows)
    while k > 1 and L[k - 1][:1] in ("\t", " ", ""): k -= 1      # 足す関数は、直した行を持つ文の前に置く
    if more == ["std@~"]: k = 1
    return "\n".join(L[:k - 1] + more + ([""] if more else []) + L[k - 1:])
STD = "std@~\n\n"; M23 = "m : [1 2 3] , [4 5 6]\n"
CASES = [      # (名前, 源, 言う行, 関数の名前, 直した後の出力。None は直し方を書かない形、「」の付いた文は直し方の言葉)
    ("数と文字列の枝", STD + "fizz : n ?\n\tn % 15 = 0 : `FizzBuzz`\n\tn % 3 = 0 : `Fizz`\n\tn % 5 = 0 : `Buzz`\n\tn\n\nprintln (fizz 7)\nprintln (fizz 9)\n", [4, 5, 6, 7], "fizz", "7\nFizz\n"),
    ("数と文字列の枝(括りの口)", STD + "jn : [x ~q] ?\n\t||q|| = 0 : x\n\tx `, ` (jn q~)\n\nprintln (jn 1 20 300)\n", [4, 5], "jn", "1, 20, 300\n"),
    ("std.sn が無い", "f : n ?\n\tn > 3 : `big`\n\tn\n\nf 2\nf 7\n", [2, 3], "f", ""),
    ("`|` の左が数", STD + "safe : a b ? (a / b) | `error`\n\nprintln (safe 6 0)\nprintln (safe 6 2)\n", [3], "safe", "error\n3\n"),
    ("数と文字列の枝(自分を呼ぶ)", STD + "pos : k i [x ~xs] ?\n\tx = k : i\n\t||xs|| = 0 : `none`\n\tpos k (i + 1) xs~\n\nprintln (pos 3 0 1 2 3)\n", [4, 5, 6], "pos", None),
    ("仮引数を使う写像", STD + "row : n ? [* n,] [1 ~ 9]\n\nprint_int_list (row 7)\n", [3], "row", "[7 14 21 28 35 42 49 56 63]"),
    ("左に仮引数", STD + "row : n ? [n -,] (1 2 3)\n\nprint_int_list (row 7)\n", [3], "row", "[6 5 4]"),
    ("途中に置いた写像", STD + "line : n ? print_int_list ([* n,] [1 ~ 5])\n\nline 1\nline 2\n", [3], "line", "[1 2 3 4 5][2 4 6 8 10]"),
    ("2 つの口の関数の写像", STD + "c : n k ?\n\tk = 0 | k = n : 1\n\t(c (n - 1) (k - 1)) + (c (n - 1) k)\n\nrow : n ? [c n,] [0 ~ n]\n\nprint_int_list (row 4)\n", [7], "row", "[1 4 6 4 1]"),
    ("計算した器を撒く", STD + M23 + "sum : [~xs] ? [+] xs~\nprintln_int (sum (m ' 0)~)\n", [5], None, "6\n"),
    ("名前の付いた器を撒く", STD + "push : x [~s] ? x s~\ntop : [x ~s] ? x\n\ns1 : push 3 (push 2 [1])~\nprintln_int (top s1~)\n", [7], None, "3\n"),
    ("行ごとの写像", STD + M23 + "sum : [~r] ? [+] r~\nprint_int_list ([sum,] m)\n", [5], None, "[6 15]"),
    ("行ごとの写像(裸の口)", STD + M23 + "sum : r ? [+] r~\nprint_int_list ([sum,] m)\n", [5], None, "[6 15]"),
    ("文字列の並びの写像", STD + "ns : `ken` , `mai` , `taro`\n[println,] ns\n", [4], None, "ken\nmai\ntaro\n"),
    ("長さの写像", STD + "ws : `ab` , `cde` , `f`\nlen : [~s] ? ||s||\nprint_int_list ([len,] ws)\n", [5], None, "[2 3 1]"),
    ("文字列への写像", STD + "up : c ? (c >= \\a & c <= \\z) & (c - 32) | c\n\nprintln ([up,] `Hello`)\n", [5], None, "HELLO\n"),
    ("文字を除く写像", STD + "keep : c ? (c != \\a) & c\n\nprintln ([keep,] `banana`)\n", [5], None, "bnn\n"),
    ("文字列から数への写像", STD + "code : c ? c - \\0\n\nprint_int_list ([code,] `0123`)\n", [5], None, "[0 1 2 3]"),
    ("関数の中の、文字列から数への写像", STD + "vowel : c ? (c = \\a | c = \\e | c = \\i | c = \\o | c = \\u) & 1 | 0\nsum : [~v] ? [+] v~\ncount : [~s] ? sum ([vowel,] s)~\n\nprintln_int (count `education`~)\n", [5], "count", "5\n"),
    ("数を文字列にする写像", STD + "xs : 1 2 3\nprintln ([int_to_str,] xs)\n", [4], None, "1, 2, 3\n"),
    ("裸の口へ文字列", STD + "show_age : name age ? name ` is ` (int_to_str age)\n\nprintln (show_age `Taro` 15)\n", [3], "show_age", "Taro is 15\n"),
    ("関数の名前を渡す", STD + "twice : f x ? f (f x)\ninc : n ? n + 1\n\nprintln_int (twice inc 5)\n", [6], None, "7\n"),
    ("文字の比べを 1 か 0 に", STD + "hit : c x ? (x = c) & 1 | 0\n\nprintln_int (hit \\l \\l)\nprintln_int (hit \\l \\m)\n", [3], "hit", "1\n0\n"),
    ("読んだ値の定義", STD + "T : 0x500000\n\nT # 30\nv : @T\nprintln (`temp=` v)\n", [6], "v", "temp=30\n"),
    ("読んだ値の文字列を 2 度使う", STD + "T : 0x500000\n\nT # 30\ns : int_to_str (@T)\nprintln s\nprintln s\n", [6], "s", "30\n30\n"),
    ("取り込みと同じ名前", STD + "even : n ? n % 2\nxs : 1 2 3 4\n\nprint_int_list ([even,] xs)\n", [6], None, "[1 0 1 0]"),
    ("文字列に足す", STD + "rv : [c ~s] ? (rv s~) c\nf : [~s] ? (rv s~) + 1\n\nprintln (f `abc`)\n", [4], "f", "「計算には使えません」"),
    ("文字列にした数に足す", STD + "f : n ? (int_to_str n) + 1\n\nprintln (f 3)\n", [3], "f", "4\n"),
    ("括りの中で、文字列にした数に足す", STD + "age : 15\nprintln (`next: ` ((int_to_str age) + 1))\n", [4], None, "next: 16\n"),
    ("文字か文字列の答えに足す", STD + "g : n ?\n\tn > 9 : `big`\n\t\\0 + n\n\nf : n ? (g n) + 1\n\nprintln (f 3)\n", [7], "f", "「中の 1 文字を使うなら `(g n) ' 0`」"),
    ("番号で引いた文字列をつなぐ", STD + "days : `sun` , `mon` , `tue` , `wed`\nsay : n ? `today is ` (days ' (n))\n\nprintln (say 3)\n", [4], "say", "「まだつなげません」"),
    ("構造体の並び", STD + "a :\n\tname : `ken`\n\tage : 15\n\nb :\n\tname : `mai`\n\tage : 14\n\nps : a , b\nprintln ((ps ' 1) ' `name`)\n", [4, 5], "a", "「構造体を並べた物(`ps`)」"),
    ("構造体を答える関数", STD + "mk : a b ? [\n\tx : a\n\ty : b\n]\n\nq : mk 3 4\nprintln_int ((q ' `x`) + (q ' `y`))\n", [9], None, "「構造体を答える関数(`mk`)」"),
    ("書き出す関数", STD + "#row : n ? [* n,] [1 ~ 9]\n\nprint_int_list (row 7)\n", [3], "row", "[7 14 21 28 35 42 49 56 63]"),
    ("数と文字列の枝(値の決まった呼び)", STD + "tag : n ?\n\tn % 2 = 0 : `even`\n\tn\n\nprintln (tag 3)\n", [4, 5], "tag", "3\n"),
    ("口の数の合わない写像", STD + "add : a b ? a + b\nvs : 1 2 3\n\nprint_int_list ([add ,] vs~)\n", [6], None, "「`add` の口は 2 つです」"),
    ("二股の再帰", STD + "db : [c ~s] ? (db s~) c (db s~)\n\nprintln (db `abc`~)\n", [3], "db", None),
    ("`!_` になりうる積", "f : n ?\n\tn > 2 : n , n\n\t1 < 0\n\n||(f 1) , (f 5)||\n", [5], None, None)]
def places():
    """断る源の所と直し方。後で出せるようになった形は、出した答えだけを見る(断る形が少なくなったら、入れ替える)"""
    global now
    for name, src, lines, fn, want in CASES:
        rc, _, err = comp(src); ls, f, _, _, say = told(err)
        if rc == 0: now += 1; g, i = machine(src), interp(src); ok(name + ": 出せた源の答え", g == i, "機械語 %r / インタープリタ %r" % (g, i)); print("出せるようになった形: " + name); continue
        ok(name + ": 断るか", rc == 1 and "出せません: " in err, err)
        ok(name + ": 所", (ls, f) == (lines, fn), err)
        if want is None: ok(name + ": 直し方を言わない", not say, err)
        elif want[:1] == "「": ok(name + ": 直し方の言葉", want[1:-1] in say, err)
        else:
            new = mend(src, err); ok(name + ": 直し方がある", new is not None, err)
            if new is not None: g, i = machine(new), interp(new); ok(name + ": 直した源の答え", g == i == want, "機械語 %r / インタープリタ %r / はず %r\n%s" % (g, i, want, new))
    ok("断る形が 3 分の 2 以上", now * 3 <= len(CASES), "出せるようになった形 %d。CASES を、断る形に入れ替えます" % now); err = comp(CASES[4][1])[2]
    ok("枝の種類の言葉", not err or re.search(r"4 \| .*← 数$", err, re.M) and re.search(r"5 \| .*← 文字列$", err, re.M) and not re.search(r"6 \| .*←", err), err)
    for c in CASES[5:10]: err = comp(c[1])[2]; ok("中の言葉・中の名前を出さない " + c[0], not re.search(r"\((sec|post|struct)\)|mkrow|mkarg|_secm|\$k|の中\]", err.split("直し方")[0]), err)
    err = comp(STD + "mk : a b ?\n\tx : a\n\ty : b\n\nq : mk 3 4\nprintln_int ((q ' `x`) + (q ' `y`))\n")[2]; ok("断った時も、名前の打ち間違いの知らせを出す", "名前 `x` は" in err and "loose-reading" in err, err)
GOOD = [      # 初めの読みは断り、出し直しで出せる源
    "avg_a : [~xs] ? (sum_a xs~) / ||xs||\nsum_a : [~xs] ? [+] xs~\n\nprintln_int (avg_a 80 90 70)\n", "rep_a : s n ?\n\tn = 1 : s\n\ts (rep_a s (n - 1))\n\nprintln (rep_a `ab` 3)\n",
    "cap_a : [c ~s] ? (c - 32) s\n\nprintln (cap_a `hello`~)\n", "days_a : `sun` , `mon` , `tue`\nday_a : n ? days_a ' (n)\n\nprintln (day_a 2)\n",
    "ins_a : x [y ~ys] ?\n\tx <= y : x y ys~\n\t||ys|| = 0 : y x\n\ty (ins_a x ys~)\n\nprint_int_list (ins_a 3 1 2 4 5)\n"]
def pairs():
    for i, g in enumerate(GOOD):
        rc, _, err = comp(STD + g); ok("出せる源 %d" % i, rc == 0, err)
        for j, k in enumerate(((28, 0), (9, 15), (29, 5), (0, 16), (5, 28))[i]):
            name, src, lines, fn, _ = CASES[k]; b = src[len(STD):]; s, d = (STD + b + "\n" + g, 0) if (i + j) % 2 else (STD + g + "\n" + b, g.count("\n") + 1)
            if comp(src)[0] == 0: continue
            rc, _, err = comp(s); ls, f, _, _, _ = told(err); ok("並べる: %d と %s(ずれ %d)" % (i, name, d), rc == 1 and [l - d for l in ls] == lines and f == fn, err + "\n" + s)
def same():
    keep = [comp(STD + g)[1] for g in GOOD] + [comp(open(os.path.join(HERE, "samples", f), encoding="utf-8").read())[1] for f in ("font.sn", "star_rain.sn")]
    for i in (0, 5, 9, 15, 23, 28): comp(CASES[i][1])
    ok("断った後も、機械語は同じ", keep == [comp(STD + g)[1] for g in GOOD] + [comp(open(os.path.join(HERE, "samples", f), encoding="utf-8").read())[1] for f in ("font.sn", "star_rain.sn")])
    c = next(c for c in CASES if comp(c[1])[0])
    for a in (["-o", "x.s"], ["--elf=x.elf"], ["--pi-bundle=x_dir"]):
        rc, out, err = comp(c[1], a); ok("断った時に書き出さない %s" % a, rc == 1 and not out and not any(os.path.exists(x) for x in ("x.s", "x.elf", "x_dir")) and told(err)[0] == c[2], (rc, out[:80], err))
def unread():
    for src, row, mark in (("f : x ? x + 1\n\nf 1 ! 2\n", "     3 | f 1 ! 2", "       |     ^"), ("f : x ?\n\t\ty : 1\n\t? x + y\n\nf 3\n", "     3 | \t? x + y", "       | \t^"), ("g : [~] ? 3\n\ng 1\n", "     1 | g : [~] ? 3", "       |         ^")):
        for t in (comp(src)[2], interp(src)): ok("読めない源の所 %r" % src, row in t.split("\n") and mark in t.split("\n"), t)
    open("lib.sn", "w").write("a : 1\nb : (2\n"); err = comp("`lib.sn`@~\na\n")[2]; ok("取り込んだファイルの誤り", "取り込んだ lib.sn の 2 行目" in err and "     2 | b : (2" in err, err)
KNOWN = {"cases119": "c1", "cases120": "sp09 sp39 sp41 sp57 sp61 sp62 sp66 sp67 sp75 sp77", "cases62": "g03", "cases79": "k344 k381 k423 k469 k510 k512 k513 k520 k556 k691 k692 k693", "cases80": "c14", "cases91": "s83e7",
         "casesP1": "sq6 fm13 sw22 oq34 oy12 oy18 oy21 oy42 oy68 oz1 oz5 oz12 ov11 ov16 ow2 ot23 ot29 ot31 ot32 ot35 os13 ac02 pz11 cv08 cc10 yc12 yc13 yc15 yc16 yc17 hz14 hz15 dq09 hc27"}      # 断りの文の種類ごとに 1 つ
def steady():
    where = 0
    for f, tags in KNOWN.items():
        have = dict(l.rstrip("\n").split("§", 1) for l in open(os.path.join(HERE, "tests", f + ".txt"), encoding="utf-8") if "§" in l)
        for t in tags.split():
            src = have[t].replace("⏎", "\n").replace("⇥", "\t")
            try: rc, _, err = comp(src)
            except Exception as e: ok("落ちない %s %s" % (f, t), False, repr(e) + "\n" + src); continue
            ls = told(err)[0]; where += bool(ls); ok("行は源の中 %s %s" % (f, t), all(0 < l <= src.count("\n") + 1 for l in ls), err); cnt[rc] += 1
    ok("記録した源のうち、所を言う物が 9 割以上", where >= .9 * cnt[1], (where, cnt)); print("記録した源: 断り %d のうち、所を言う物 %d(出せるようになった物 %d)" % (cnt[1], where, cnt[0]))
if __name__ == "__main__":
    what = sys.argv[1:] or ["所", "並べる", "元のまま", "読めない", "落ちない"]
    for w in what: {"所": places, "並べる": pairs, "元のまま": same, "読めない": unread, "落ちない": steady}[w]()
    print("%s(%d 件、違い %d)" % ("全部 ok" if not bad else "NG", n, bad)); shutil.rmtree(D, ignore_errors=True); sys.exit(bad > 0)
