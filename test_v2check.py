#!/usr/bin/env python3
"""test_v2check.py — sign_v2check.py(読みで答えの変わりうる形を、走らせずに見つける)の確かめ。

書き直した木(sign_v2check.lower)に sign_v2check.sensitive が None と答えたプログラムについて、
「書き直した木を前の読みで走らせた答え」と「元の木を新しい読み(--list-v2)で走らせた答え」が、答え・書き出し・記憶とも同じことを見る
(書き直しの無いプログラムでは、前の読みと新しい読みが同じ、という確かめになる)。相手は、今ある試験(tests/cases*.txt)の全部と、種を決めた乱数のプログラム。
None と答えるはずの形・理由を答えるはずの形も、いくつか名指しで見る。
使い方: python3 test_v2check.py"""
import glob, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(100000)
import sign_interp as S, sign_v2check as V
D = tempfile.mkdtemp(); bad = 0
def check(name, ok, note=""):
    global bad
    if not ok: print("NG  " + name, note)
    bad += not ok
def probe(i_src):
    i, src = i_src; d = os.path.join(D, "p%d" % i); os.makedirs(d, exist_ok=True); p = os.path.join(d, "t.sn")
    open(p, "w", encoding="utf-8").write(src)
    out = []
    for fl in (["--v2-lower"], ["--list-v2"]):          # 書き直した木を前の読みで / 元の木を新しい読みで
        try: out.append(subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "--v2-probe"] + fl + [p], capture_output=True, text=True, timeout=20, cwd=d).stdout)
        except subprocess.TimeoutExpired: out.append("TIMEOUT")
    cut = lambda t: "\n".join(l for l in t.split("\n") if not l.startswith("--open--"))      # 外からの読みの回数は答えではない(同じ番地を読み直す回数は式の形で変わる)
    return src, cut(out[0]), cut(out[1])
def accepted(srcs):
    r = []
    for src in srcs:
        try: nodes = S.parse_source(src)
        except BaseException: continue
        if V.sensitive(V.lower(nodes)) is None: r.append(src)
    return r
# 1. 名指し
for src in ["1 + 2\n", "f : a b ? a * b\n\nf 3 4\n", "xs : 1 2 3\n\nxs ' 1\n", "f : a b ? [a b]\n\nf 1 2\n", "f : a ? a * 2 + 1\n\nf (@0x10000)\n",
            "f : n ? n < 1 & 0 | 1 + (f (n - 1))\n\nf 10\n", "xs : 1 2 3\n\n||xs||\n", "`abc` ' 1~\n", "xs : 1 2 3\n\nxs ' 1~\n", "xs : 1 2 3\n\nxs ' 3~\n", "g : [~xs] ? xs ' 1\n\ng 5 6\n", "f : a b ? (a << 2) || (b && 3)\n\nf (@0x10000) 5\n", "f : p ? (@p) + 1\n\nf 0x10000\n", "add : a b ? a + b\n\n(add 1) 3\n", "f : x ? ||x||\n\nf (3 < 2)\n", "`std.sn`@~\n\nprint `abc`\n", "`std.sn`@~\n\nseq2 (println `ab`) (print \\c)\n", "`std.sn`@~\nf : n ? seq2 (println `v`) (n + 1)\n\nf (@0x10000)\n", "seq3 : a b c ? c\nLED : 0x500000\ninit : z ? seq3 (LED # 0) (0x9200010 # 500) 0\n\ninit 0\n", "[1 1.5]\n", "f : x ? [x 1]\n\nf (7 / 2)\n", "f : c ? c 1\n\nf \\a\n", "f : c ? c + 1\n\nf \\a\n", "up : c n ? c - n\n\n(up \\b 1) (up \\c 1)\n", "p : [\n\tx : 1\n\ty : 2\n]\n\n(p ' x) + (p ' y)\n", "p : [\n\tx : 1\n]\nq : [\n\tx : 5\n]\n\nps : [p q]\nps\n", "xs : 1 2 3\n\n([* 2,] xs) ' 1\n", "xs : 1 2 3\n\n([+] xs) + 1\n", "[+ 1,] 1 2 (@0x10000)\n", "add : a b ? a + b\ninc : add 1\n\ninc (@0x10000)\n", "inc : x ? x + 1\n\ninc 4 5\n", "inc : x ? x + 1\np : inc\n\np 3\n", "add : a b ? a + b\n\nadd [1 2]\n", "add : a b ? a + b\nxs : 1 2 3\n\n(add xs) ' 1\n", "xs : 1 2 3\n\n(xs == xs) ' 0\n"]:
    r_ = V.sensitive_program(S.parse_source(src), os.path.join(HERE, "_.sn"))
    check("None のはず: " + src.strip().replace("\n", " ⏎ "), r_ is None, str(r_))
for src in ["([5 6] ' 1~) + 1\n", "xs : 5 6 7\n\nxs ' 2~\n", "g : [~xs] ? xs * 2\n\ng 5\n", "f : x ? x ' 0~\n\n(f 5) + 1\n", "x : 3 < 2\n\n||x||\n"]:
    n_ = S.parse_source(src)
    check("書き直すと None のはず: " + src.strip().replace("\n", " ⏎ "), V.sensitive(n_) is not None and V.sensitive(V.lower(n_)) is None, str(V.sensitive(V.lower(n_))))
for src in ["||[[1 2] [3 4]]||\n", "m : [[1 2] [3 4]]\n\n(m ' 1) ' 0\n", "xs : 1 2\nys : 3 4\nm : [xs ys]\n\n||m||\nm ' 1\n", "xs : 1 2\n\n[xs xs]\n"]:
    n_ = S.parse_source(src)
    check("書き直すと None のはず(行の器): " + src.strip().replace("\n", " ⏎ "), V.sensitive(n_) is not None and V.sensitive(V.lower(n_)) is None, str(V.sensitive(V.lower(n_))))
for src in ["len : [x ~xs] ?\n\txs ' 0 : 1 + (len xs)\n\t1\n\nlen 1 2 3\n", "sum : [x ~xs] ?\n\txs ' 0 : x + (sum xs)\n\tx\n\nys : 1 2 3 4\nsum ys\n", "f : [x ~xs] ? x + (xs ' 0)\n\nf 5\n"]:
    check("None のはず(残り): " + src.strip().replace("\n", " ⏎ "), V.sensitive(V.lower(S.parse_source(src))) is None, str(V.sensitive(V.lower(S.parse_source(src)))))
for src, key in [("f : c ? [c c]\n\nf \\a\n", "A"), ("f : c ? [c 1]\n\nf \\a\nf 2\n", "A"), ("f : [x ~xs] ? xs & 1 | 2\n\nf 5\n", "D"), ("f : [x ~xs] ?\n\txs : 1\n\t2\n\nf 5\n", "D"), ("f : [x ~xs] ? xs 9\n\nf 5\n", "D"), ("f : [x ~xs] ? ||xs||\n\nf 5\n", "F"),
                 ("f : a b ? a b\n\nxs : 1 2\nf xs xs\n", "E"), ("m : [[1 2] [3 4]]\n\nm [5 6]\n", "A"), ("[[1 2] 3]\n", "A"), ("[[1 2]]\n", "B"), ("0x10000 # 2\nxs : 1 2 3\n\nxs ' (@0x10000)~\n", "C"), ("g : [~xs] ? xs\n\ng 5\ng 5 6\n", "E"), 
                 ("||u||\n", "F"), ("xs : 1 2\n\nxs << 1\n", "ビット"), ("m : 1 2 , 3 4\n\nm [5 6]\n", "E"), ("`ab` , `cd`\n", "積")]:
    r = V.sensitive(S.parse_source(src))
    check("理由を答えるはず(%s): %s" % (key, src.strip().replace("\n", " ⏎ ")), r is not None and (key in r), str(r))
# 1b. 取り込み: 取り込んだファイルの定義も開いて見る(使う定義だけ)。書き直しは自分のファイルの木にだけ掛かる
imp = os.path.join(D, "imp"); os.makedirs(imp)
open(os.path.join(imp, "lib.sn"), "w", encoding="utf-8").write("seq2 : a b ? b\ndbl : x ? x * 2\nbad : [x ~xs] ? xs & 1 | 2\n")
for name, src, want in [("使う定義が通る", "`lib.sn`@~\n\nseq2 (0x10008 # 3) (dbl (@0x10008))\n", None), ("自分の木を書き直す", "`lib.sn`@~\n\nxs : 5 6\n(dbl (xs ' 1~)) + 1\n", None),
                        ("使う定義が変わりうる形", "`lib.sn`@~\n\nbad 5\n", "D"), ("無いファイル", "`nai.sn`@~\n\n1 + 2\n", "取り込み")]:
    p_ = os.path.join(imp, "main.sn"); open(p_, "w", encoding="utf-8").write(src)
    r = V.sensitive_program(S.parse_source(src), p_)
    check("取り込み: " + name, (r is None) if want is None else (r is not None and want in r), str(r))
    if want is None:
        o = [subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "--v2-probe", fl, p_], capture_output=True, text=True, timeout=60, cwd=imp).stdout for fl in ("--v2-lower", "--list-v2")]
        cut_ = lambda t: "\n".join(l for l in t.split("\n") if not l.startswith("--open--"))
        check("取り込み: " + name + "(書き直した木の前の読み = 元の木の新しい読み)", cut_(o[0]) == cut_(o[1]) and "--mem--" in o[0], o[0][:80] + " / " + o[1][:80])
# 2. 今ある試験
corpus = []
for f in sorted(glob.glob(os.path.join(HERE, "tests", "cases*.txt"))):
    for line in open(f, encoding="utf-8"):
        if "§" in line: corpus.append(line.rstrip("\n").split("§", 1)[1].replace("⏎", "\n") + "\n")
acc = [] if os.environ.get("V2CHECK_NO_CORPUS") == "1" else accepted(corpus)      # 乱数のプログラムだけを種を変えて走らせる時
# 3. 乱数のプログラム(tools の fuzz と同じ文法)
R = random.Random(int(os.environ.get("V2CHECK_SEED", "20261231")))
def lit(): return R.choice(["1", "2", "3", "0", "7", "10", "1.5", "0x10", "`ab`", "`c`", "\\a", "\\b", "[[1 2] [3 4]]", "[[5 6] [7 8] [9 10]]", "[1 2 3]", "__", "(~`ab`)", "(~`c`)"])
def expr(names, fns, d=0):
    r = R.random()
    if d > 3 or r < 0.25: return lit() if (R.random() < 0.45 or not names) else R.choice(names)
    if r < 0.40: return "%s %s %s" % (sub(names, fns, d), R.choice(["+", "-", "*", "/", "%", "+", "*", "<<", ">>", "&&", "||", "==", "!==", "=="]), sub(names, fns, d))
    if r < 0.50: return "[%s]" % " ".join(sub(names, fns, d) for _ in range(R.randint(1, 3)))
    if r < 0.58: return " ".join(sub(names, fns, d) for _ in range(R.randint(2, 3)))
    if r < 0.66: return "%s ' %s" % (sub(names, fns, d), R.choice(["0", "1", "2", "1~", "0~", "(@0x10000)", "1 ' 0"]))
    if r < 0.72: return "||%s||" % expr(names, fns, d + 1)
    if r < 0.80 and fns:
        f, ar = R.choice(fns); return "%s %s" % (f, " ".join(sub(names, fns, d) for _ in range(max(1, ar + R.choice([0, 0, 0, 0, 1, -1])))))
    if r < 0.86: return "%s %s %s" % (sub(names, fns, d), R.choice(["<", "=", ">"]), sub(names, fns, d))
    if r < 0.93: return "%s %s %s" % (sub(names, fns, d), R.choice(["&", "|"]), sub(names, fns, d))
    if r < 0.955: return "%s %s" % (R.choice(["[+ 1,]", "[* 2,]", "[- 1,]", "[+]", "[*]", "[% 3,]"]), " ".join(sub(names, fns, d) for _ in range(R.randint(1, 2))))
    if r < 0.963: return "(0x10008 # %s)" % sub(names, fns, d)
    if r < 0.97: return R.choice(["@0x10000", "@0x10008"])
    return "[[%s]]" % expr(names, fns, d + 1)
def sub(names, fns, d):
    e = expr(names, fns, d + 1)
    return e if e.replace(".", "").replace("`", "").isalnum() or e.startswith("[") else "(%s)" % e
def prog():
    lines = []; names = []; fns = []
    if R.random() < 0.4: lines.append("0x10000 # %s" % R.choice(["5", "2", "0", "1.5", "[1 2]"]))
    for i in range(R.randint(0, 3)):
        if R.random() < 0.15:                                       # 丸ごとの値を受ける関数(標準ライブラリの print の形)
            nm = "w%d" % i; h = "h%d" % i
            lines.append("%s : [~s] ? %s (~s) 0\n%s : s i ?\n\t%s\n\t(0x9000000 # (s ' (i))) : %s (~s) (i + 1)\n\t%s\n" % (nm, h, h, R.choice(["i >= ||s|| : 0", "i > 5 : ||s||", "i >= ||s|| : i"]), h, R.choice(["0", "i", "s ' 0"])))
            fns.append((nm, 1))
        elif R.random() < 0.12:
            nm = "s%d" % i; lines.append("%s : [\n\tx : %s\n\ty : %s\n]\n" % (nm, expr(names, fns, 2), lit()))
            names.append("(%s ' x)" % nm); names.append("(%s ' y)" % nm); names.append(nm)
        elif fns and R.random() < 0.15:
            f, ar = R.choice(fns); nm = "g%d" % i                    # 別名・部分適用の定義
            lines.append("%s : %s" % (nm, f if R.random() < 0.4 else "%s %s" % (f, lit()))); fns.append((nm, max(1, ar - 1)))
        elif R.random() < 0.5:
            nm = "v%d" % i; lines.append("%s : %s" % (nm, expr(names, fns))); names.append(nm)
        elif R.random() < 0.3:
            nm = "f%d" % i; lines.append("%s : [~r] ? %s\n" % (nm, expr(names + ["r"], fns))); fns.append((nm, R.choice([1, 1, 2, 3])))
        elif R.random() < 0.4:
            nm = "f%d" % i; fns.append((nm, R.choice([1, 1, 2, 3])))
            if R.random() < 0.5: lines.append("%s : [h ~t] ? %s\n" % (nm, expr(names + ["h", "t"], fns)))
            else: lines.append("%s : [h ~t] ?\n\tt ' 0 : %s\n\t%s\n" % (nm, R.choice(["h + (%s t)" % nm, "1 + (%s t)" % nm, "(%s t) h" % nm, expr(names + ["h", "t"], fns)]), R.choice(["h", "1", "0"])))
        elif R.random() < 0.3:                                      # 名前の仮引数 + 残りだけの口(標準ライブラリの str_put・サンプルの putstr の形)
            nm = "p%d" % i; h = "k%d" % i
            if R.random() < 0.5:
                lines.append("%s : b i [~s] ?\n\t%s\n\t(0x9000000 # (s ' (i))) : %s b (i + 1) s\n\t%s\n" % (nm, R.choice(["i >= ||s|| : i", "i > 4 : ||s||", "i >= ||s|| : b"]), nm, R.choice(["b", "i", "0"])))
                fns.append((nm, 3)); wa = "%s %s 0 %%s" % (nm, R.choice(["1", "2", "(@0x10000)"]))
            else:
                lines.append("%s : b [~s] ? %s b (~s) 0\n%s : b s i ?\n\ti >= ||s|| : i\n\t(0x9000000 # ((s ' (i)) - \\a)) : %s b (~s) (i + 1)\n\tb\n" % (nm, h, h, h))
                fns.append((nm, 2)); wa = "%s %s %%s" % (nm, R.choice(["1", "2", "(@0x10000)"]))
            if R.random() < 0.85:                                   # 形の合う呼びを 1 つは置く(乱数の実引数だけでは、通る形がほとんど出ない)
                fns.pop(); v = "u%d" % i
                lines.append("%s : %s\n" % (v, wa % R.choice(["`ab`", "`abc`", "`c`", "\\a", "`ab`", "7", "[1 2]", "__", "0x10", "``"])))
                names.append(v)
        elif R.random() < 0.2:                                      # 記憶へ仮引数を書く関数・順に行う関数・その再帰の輪(実物のプログラムの形)。`__` は「無い」
            nm = "m%d" % i; q = "q%d" % i; v = lambda: R.choice(["a", "a", "(a + 1)", "\\a", "`ab`", "[1 2]", "__", "(@0x10008)"])
            lines.append("%s : a b ? b\n" % q)
            lines.append(R.choice([
                "%s : a ? 0x10008 # %s\n" % (nm, v()),
                "%s : a ?\n\ta > 3 : %s\n\t%s (0x10008 # %s) (%s (a + 1))\n" % (nm, R.choice(["__", "0", "a"]), q, v(), nm),
                "%s : a ?\n\ta > 3 : __\n\t(@0x10008) = 0 : %s (%s (a + 1)) (%s (a + 2))\n\t%s %s (%s (a + 1))\n" % (nm, q, nm, nm, q, v(), nm)]))
            fns.append((nm, 1)); fns.append((q, 2))
        elif R.random() < 0.1:                                      # 穴 `_` を返す枝のある関数(サンプルの当たり判定の形)
            nm = "o%d" % i
            lines.append("%s : a b ?\n\t%s : %s\n\t_\n" % (nm, R.choice(["a < b", "(a < b) & (b < 5)", "a = b"]), R.choice(["1", "a", "b + 1"])))
            fns.append((nm, 2))
        elif R.random() < 0.1:                                      # 文字列を積んだ物を丸ごと渡し、行を引いて渡す(サンプルの絵の読み込みの形)
            nm = "t%d" % i; v = "A%d" % i; rw = "r%d" % i
            lines.append("%s : [%s]\n" % (v, " , ".join(R.choice(["`ab`", "`abc`", "`c`", "`.e`"]) for _ in range(R.randint(2, 3)))))
            lines.append("%s : b s i ?\n\ti >= ||s|| : b\n\t%s (b + ((s ' (i)) - \\a)) (~s) (i + 1)\n" % (rw, rw))
            lines.append("%s : b rows r ?\n\tr >= %s : b\n\t%s (%s b (~(rows ' (r))) 0) (~rows) (r + 1)\n" % (nm, R.choice(["2", "3", "||rows||"]), nm, rw))
            u = "w%dx" % i; lines.append("%s : %s %s (~%s) 0\n" % (u, nm, R.choice(["0", "1", "(@0x10000)"]), v)); names.append(u)
            if R.random() < 0.3: names.append(v)
        elif R.random() < 0.08:                                     # 上で定義した文字列・器の長さを、関数の中から見る
            nm = "n%d" % i; v = "M%d" % i
            lines.append("%s : %s\n%s : a ? %s\n" % (v, R.choice(["`abc`", "`c`", "1 2 3", "7", "__", "(@0x10000)", "[[1 2] [3 4]]"]), nm, R.choice(["a < ||%s||" % v, "||%s|| + a" % v, "[||%s|| a]" % v])))
            fns.append((nm, 1)); names.append(v)
        else:
            nm = "f%d" % i; ar = R.randint(1, 2); ps = ["a", "b"][:ar]
            lines.append("%s : %s ? %s\n" % (nm, " ".join(ps), expr(names + ps, fns + [(nm, ar)] if R.random() < 0.1 else fns))); fns.append((nm, ar))
    lines.append(expr(names, fns))
    return "\n".join(lines) + "\n"
fz = accepted([prog() for _ in range(int(os.environ.get("V2CHECK_FUZZ", "1500")))])
with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 2)) as ex:
    res = list(ex.map(probe, enumerate(acc + fz)))
nd = 0
for src, a, b in res:
    if "TIMEOUT" in (a, b): continue                       # 時間の中で終わらなかった物は比べない
    if a != b or "--mem--" not in a:
        nd += 1
        if os.environ.get("V2CHECK_DUMP"): open(os.environ["V2CHECK_DUMP"], "a").write(repr((src, a, b)) + "\n")
        if nd <= 10: check("None と答えたのに、書き直した木(前の読み)と元の木(新しい読み)で変わる: " + repr(src)[:120], False, "\n  前: %s\n  新: %s" % (a.split("\n--out--")[0][:80], b.split("\n--out--")[0][:80]))
        else: bad += 1
# 丸ごとの値として使う `[~s]`(要素を引く・長さを見る・丸ごと渡す): 文字列・文字・番地でない数は通し、番地かもしれない値は通さない(新しい読みは番地の `' k` が記憶を読む)
W_ = "w : [~s] ? h (~s) 0\nh : s i ?\n\ti >= ||s|| : 0\n\t(0x9000000 # (s ' (i))) : h (~s) (i + 1)\n\t0\n\n"
for a_, want in [("`abc`", True), ("\\a", True), ("65", True), ("0x10", False), ("(0x10 & 0x11)", False)]:
    r_ = V.sensitive_program(S.parse_source(W_ + "w " + a_ + "\n"), os.path.join(HERE, "_.sn"))
    check("丸ごとの値の `[~s]` へ %s を渡す: %s" % (a_, "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
r_ = V.sensitive_program(S.parse_source("g : [~xs] ? xs\n\ng `ab`\n"), os.path.join(HERE, "_.sn"))
check("書き直さない「実引数 1 つ」の `[~xs]`(文字列を渡す)は None でないはず", r_ is not None, str(r_))
# 実物のプログラムの形: 記憶へ仮引数の数を書く関数、順に行う関数と再帰の輪、「無い」の `__`・`!_`
for src_, want in [("q : a b ? b\nm : a ?\n\ta > 3 : __\n\tq (0x10008 # a) (m (a + 1))\n\nm 1\n[(@0x10008) 2]\n", True),
                   ("m : a ? 0x10008 # a\n\nm 5\n[(@0x10008) 2]\n", True),
                   ("f : a ?\n\ta : __\n\t!_\n\n[(f 1) 2]\n", True),
                   ("m : a ? 0x10008 # [a a]\n\nm 1\n[(@0x10008) 2]\n", False),
                   ("m : a ? 0x10008 # `ab`\n\nm 1\n[(@0x10008) 2]\n", False)]:
    r_ = V.sensitive_program(S.parse_source(src_), os.path.join(HERE, "_.sn"))
    check("%s: %s" % ("None のはず" if want else "None でないはず(記憶へ数でない物を書く)", src_.strip().replace("\n", " ⏎ ")), (r_ is None) == want, str(r_))
# 文字の混じる算術・ビットの演算: 文字を引くと数、文字 * 数 は文字列(数とは追わない)
for src_, want in [("f : c ? [(c - \\a) 1]\n\nf \\b\n", True), ("f : c ? [(c && 255) 1]\n\nf \\b\n", True), ("f : c ? [(c * 2) 1]\n\nf \\b\n", False)]:
    r_ = V.sensitive_program(S.parse_source(src_), os.path.join(HERE, "_.sn"))
    check("%s: %s" % ("None のはず" if want else "None でないはず(文字 * 数 は文字列)", src_.strip().replace("\n", " ⏎ ")), (r_ is None) == want, str(r_))
# 名前の仮引数 + 残りだけの口(`putstr : base i [~s]`): 残りへ文字列・文字を 1 つ渡す呼びだけを通す
M_ = "q : a b ? b\np : b i [~s] ?\n\ti >= ||s|| : 0\n\tq ((0x10000 + (0x8 * i)) # ((s ' (i)) - \\a)) (p b (i + 1) s)\n\n"
for a_, want in [("`abc`", True), ("`c`", True), ("\\a", True), ("7", True), ("[1 2]", True), ("[0x10 0x20]", False), ("0x10", False), ("__", False), ("(@0x10008)", False)]:
    r_ = V.sensitive_program(S.parse_source(M_ + "p 1 0 " + a_ + "\n[(@0x10000) 5]\n"), os.path.join(HERE, "_.sn"))
    check("`名前… [~s]` の残りへ %s を渡す: %s" % (a_, "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
r_ = V.sensitive_program(S.parse_source(M_ + "p 1 0\n"), os.path.join(HERE, "_.sn"))
check("`名前… [~s]` の残りを渡さない呼びは None でないはず", r_ is not None, str(r_))
r_ = V.sensitive_program(S.parse_source("[2 3] * (||__||)\n"), os.path.join(HERE, "_.sn"))
check("定義の無い `__` の長さは書き直さない(None でないはず)", r_ is not None, str(r_))
# 関数の中から見る、上で定義した名前の長さ: どの関数が動くよりも前に定義が済んでいれば通す
for src_, want in [("M : `abc`\nf : i ? i < ||M||\n\nf 1\n", True), ("f : i ? i < ||M||\n0x10000 # (f 1)\nM : `abc`\n\nf 1\n", False), ("K : @0x10000\nM : `abc`\nf : i ? i < ||M||\n\nf 1\n", False)]:
    r_ = V.sensitive_program(S.parse_source(src_), os.path.join(HERE, "_.sn"))
    check("%s: %s" % ("None のはず" if want else "None でないはず(定義より前に関数が動きうる)", src_.strip().replace("\n", " ⏎ ")), (r_ is None) == want, str(r_))
# 字面の文字列を丸ごと渡す `(~`文字列`)`: 名前の仮引数が、撒かれずに文字列 1 つを受ける
for src_, want in [("f : p n ? ||p|| + n\n\nf (~`abc`) 5\n", True), ("x : p ? (p ' 0) - \\a\n\n[(x (~`c`)) 9]\n", True),
                   ("m : b [~s] ? ||s|| + b\nw : p n ? m n p\n\nw (~`abc`) 5\n", True), ("f : p n ? [p n]\n\nf (~`abc`) 5\n", False), ("f : p n ? ||p|| + n\n\nf `abc` 5\n", False)]:
    r_ = V.sensitive_program(S.parse_source(src_), os.path.join(HERE, "_.sn"))
    check("%s: %s" % ("None のはず" if want else "None でないはず", src_.strip().replace("\n", " ⏎ ")), (r_ is None) == want, str(r_))
# 文字列を積んだ物を丸ごと渡し、行を引いて渡す(絵の読み込みの形)。穴 `_` を返す枝
T_ = "A : [`ab` , `c`]\nrw : b s i ?\n\ti >= ||s|| : b\n\trw (b + ((s ' (i)) - \\a)) (~s) (i + 1)\nld : b rows r ?\n\tr >= 2 : b\n\tld (rw b (~(rows ' (r))) 0) (~rows) (r + 1)\n\n"
for tl_, want in [("x : ld 0 (~A) 0\n[x 2]\n", True), ("A ' 0\n", False), ("ld 0 A 0\n", False), ("x : ld 0 (~A) 0\n[A x]\n", False)]:
    r_ = V.sensitive_program(S.parse_source(T_ + tl_), os.path.join(HERE, "_.sn"))
    check("積んだ文字列: %s %s" % (tl_.strip().replace("\n", " ⏎ "), "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
r_ = V.sensitive_program(S.parse_source("A : [`ab` , `c`]\nrw : b s i ?\n\ti >= ||s|| : b\n\trw (b + ((s ' (i)) - \\a)) (~s) (i + 1)\nld : b r ?\n\tr >= 2 : b\n\tld (rw b (~(A ' (r))) 0) (r + 1)\n\n[(ld 0 0) 2]\n"), os.path.join(HERE, "_.sn"))
check("積んだ文字列の名前から、関数の中で直に 1 行を引いて渡す `(~(A ' (r)))` は None のはず", r_ is None, str(r_))
for src_, want in [("o : a b ?\n\ta < b : 1\n\t_\n\n[(o 1 2) (o 2 1) 5]\n", True), ("o : a b ?\n\ta < b : 1\n\t_\n\n||(o 2 1)||\n", True), ("o : a b ?\n\ta < b : 1\n\t_\n\nq : a b ? b\n||(q (0x10008 # 1) (o 2 1))||\n", False)]:
    r_ = V.sensitive_program(S.parse_source(src_), os.path.join(HERE, "_.sn"))
    check("穴を返す枝: %s %s" % (src_.strip().replace("\n", " ⏎ "), "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
# 数の器を残りで受ける(`put : i [~v]` に `put 1 (newrec …)`): 要素は数
r_ = V.sensitive_program(S.parse_source("nr : a b ? [a b (a * 2) 0]\np : i [~v] ? (0x10000 + (0x8 * i)) # ((v ' 0) + (v ' 2))\n\np 1 (nr 3 4)\n[(@0x10008) 1]\n"), os.path.join(HERE, "_.sn"))
check("数の器を `名前… [~v]` の残りへ渡し、要素を記憶へ書く形は None のはず", r_ is None, str(r_))
# 文字列をつなぐ呼び(括らずに並べる `pr `Hello, ` name`): どちらの読みでも、つないだ 1 つの文字列。括ると(`pr (`Hello, ` name)`)新しい読みでは 2 つの要素
C_ = "pr : [~s] ? h (~s) 0\nh : s i ?\n\ti >= ||s|| : i\n\t(0x9000000 # (s ' (i))) : h (~s) (i + 1)\n\t0\n"
for hl_, cl_, want in [("pr `Hello, ` name", "hello `Sign`", True), ("pr `<` name `>`", "hello \\a", True), ("pr (`Hello, ` name)", "hello `Sign`", False), ("pr `Hello, ` name", "hello 7", False)]:
    r_ = V.sensitive_program(S.parse_source(C_ + "hello : [~name] ? " + hl_ + "\n\n" + cl_ + "\n"), os.path.join(HERE, "_.sn"))
    check("文字列をつなぐ呼び %s / %s: %s" % (hl_, cl_, "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
r_ = V.sensitive_program(S.parse_source(C_ + "\npr `ab` 5\n"), os.path.join(HERE, "_.sn"))
check("文字列と数を並べて `[~s]` へ渡す呼びは None でないはず", r_ is not None, str(r_))
# 無いかもしれない残り(`k1 … (l ' (i))`): 本体が長さを `||e|| = k :` の形でだけ見るなら通す
U_ = "w : [~l] ? d (~l) 0\nd : l i ?\n\ti >= 4 : i\n\t(k1 3 i (l ' (i))) | (d (~l) (i + 1))\n\nw [5 6 7]\n"
for b_, want in [("\t||e|| = 1 : e ' 0\n\t__\n", True), ("\t||e|| > 0 : e ' 0\n\t__\n", False), ("\t||e|| = 0 : 5\n\t__\n", False)]:
    r_ = V.sensitive_program(S.parse_source("k1 : l i [~e] ?\n" + b_ + U_), os.path.join(HERE, "_.sn"))
    check("無いかもしれない残りの長さ %s: %s" % (b_.strip().split("\n")[0].strip(), "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
r_ = V.sensitive_program(S.parse_source("k1 : l i [~e] ? e ' 0\n\nk1 1 2 0x10\n"), os.path.join(HERE, "_.sn"))
check("`名前… [~e]` の残りへ番地を渡す呼びは None でないはず", r_ is not None, str(r_))
r_ = V.sensitive_program(S.parse_source("w : [~s] ? h (~s) 0\nh : s i ? ||s|| + i\n\nw (~`ab`)\n"), os.path.join(HERE, "_.sn"))
check("丸ごと渡す `(~`ab`)` を `[~s]` へ渡す呼びは None でないはず(長さが読みで変わる)", r_ is not None, str(r_))
r_ = V.sensitive_program(S.parse_source("v0 : (~`ab`)\nw : [~s] ? h (~s) 0\nh : s i ? ||s|| + i\n\nw v0\n"), os.path.join(HERE, "_.sn"))
check("丸ごと渡す `(~`ab`)` を右辺に持つ名前を `[~s]` へ渡す呼びは None でないはず", r_ is not None, str(r_))
# 切り出しの書き直し: 最後の 1 つ `x ' -1~` → `x ' -1`、数の字面の `5 ' 0~` → `5`
for src_, want in [("xs : [10 20]\nxs ' -1~\n", True), ("5 ' 0~\n", True), ("f : [~xs] ? xs ' -1~\n\nf [4 5 6]\n", True), ("f : x ? (x ' -1~) + 1\n\nf 5\n", True),
                   ("x : [[1 2] [3 4]]\nx ' -1~\n", False), ("x : 0x10\n(x ' 0~) 3\n", False)]:
    r_ = V.sensitive_program(S.parse_source(src_), os.path.join(HERE, "_.sn"))
    check("切り出し %s: %s" % (src_.strip().replace("\n", " ⏎ "), "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
# 数(か `!_`)になる式の長さ `||(p x)||` → `(p x) & ||(p x)||`(書き込みのある式は書き直さない)
for src_, want in [("g : x ? x + 1\np : x ? g (x > 5)\nw : x ? ||(p x)||\n\nw 3\n", True), ("q : a b ? b\n||(q (0x10008 # 5) (3 < 2))||\n", False)]:
    r_ = V.sensitive_program(S.parse_source(src_), os.path.join(HERE, "_.sn"))
    check("式の長さ %s: %s" % (src_.strip().replace("\n", " ⏎ "), "None のはず" if want else "None でないはず"), (r_ is None) == want, str(r_))
print("今ある試験 %d 件のうち None が %d 件、乱数のプログラムの None が %d 件。答えの変わった物 %d 件" % (len(corpus), len(acc), len(fz), nd))
print("NG %d" % bad if bad else "all ok"); sys.exit(1 if bad else 0)
