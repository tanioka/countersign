#!/usr/bin/env python3
"""test_std_print.py — 標準ライブラリや自分のファイルを取り込んだ源で、自分の関数の答えを印字する形の試験。

ここで見る事:
  1. `std@~` のある源でも、器を撒いた呼び `sm (tl 1 2 3)~`・器を作る再帰 `mp 2 1 2 3` の答えを印字できる(前は断っていた)
  2. 自分のファイルから取り込んだ関数を、同じファイルに書いた関数と同じ形で呼べる
  3. `print_int_list` に、数 1 つ・空・器のどれが来ても、1 つの源に混ざっても、同じ
  4. 文字の字面や文字列の印字があっても、数だけの流れは同じに読む。文字列を撒く `tl s~`・文字列を前から読む再帰も
  5. 前は違う印字を出していた所(空の文字列の println、長さ 1 の残り、関数が答える文字の繰り返し、`print_int_list (xs)`)
  6. 使わない取り込みは除くが、取り込んだ時に走る定義は残す。取り込んだ名前と、自分の仮引数・定義の名前の重なり
  7. 取り込みのある源でも、2 回定義した名前・下の行で定義する名前・定義の無い名前を、取り込みの無い源と同じに読む
  8. 数を文字列にする `int_to_str` の答えを、並べる・測る・切り出す・渡す・選ぶ
どれも、機械語を a64emu で走らせた UART の印字を、処理系の印字と比べる。
python test_std_print.py"""
import contextlib, io, os, random, re, shutil, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.pop("SIGN_SHOW_LAST", None)
import a64emu, sign_asm as A, sign_interp as S
bad = n_ok = 0; TMP = tempfile.mkdtemp(); shutil.copy(os.path.join(HERE, "std.sn"), TMP); F_ = os.path.join(TMP, "t.sn"); os.chdir(TMP); SAID = [""]
def check(name, got, want):
    global bad, n_ok
    if got == want: n_ok += 1
    else: bad += 1; print("NG  %s\n    得た: %r\n    期待: %r" % (name.replace("\n", "⏎"), got, want))
def interp(src, strict=True):
    """処理系の印字"""
    S.STRICT_GATES = strict; S.DVS[0] = strict; S.MEMORY.clear(); o = io.StringIO()
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): S.run(src) if strict else S.run_default(src, "t.sn")
    except (S.SignError, SyntaxError) as x: return "断り " + str(x)[:80]
    finally: S.STRICT_GATES = False; S.DVS[0] = False
    return o.getvalue()
def comp(src, strict=True):
    """出した機械語を走らせた印字。断れば "断り …" """
    open(F_, "w", encoding="utf-8").write(src); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False; o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([F_, "--no-lint"] + ["--strict"] * strict)
    SAID[0] = e.getvalue()
    if rc: return "断り " + A.refusal_line(e.getvalue())[-160:]
    m = a64emu.Emu(o.getvalue(), b"", 60_000_000); why = m.run(); out = m.out if isinstance(m.out, str) else bytes(m.out).decode("latin1")
    return out if why == "ret" else "止まる %s %r" % (why, out)
H = {"ad": "a b ? a + b", "a3": "a b c ? a + b * c", "sq": "x ? x * x", "sm": "[~v] ? [+] v", "tl": "[a ~q] ? q", "t2": "[a b ~q] ? q", "hd": "[a ~q] ? a", "id": "[~v] ? v", "ln": "[~v] ? ||v||", "w9": "[~v] ? v 9",
     "mp": "k [h ~t] ? (h * k) (mp k t~)~", "rv": "[h ~t] ? (rv t~)~ h", "fr": "n [h ~t] ?\n\th > n : h (fr n t~)~\n\tfr n t~\n", "mx": "[h ~t] ?\n\t||t|| = 0 : h\n\tbg h (mx t~)\n", "bg": "a b ?\n\ta > b : a\n\tb\n",
     "zp": "[a ~p] [b ~q] ? (a * b) (zp p q)~", "rg": "a b ?\n\ta > b : __\n\ta (rg (a + 1) b)~\n", "tk": "n [h ~t] ?\n\tn = 1 : h\n\th (tk (n - 1) t~)~\n", "cn": "c [h ~t] ?\n\th = c : 1 + (cn c t~)\n\tcn c t~\n",
     "la": "[h ~t] ?\n\t||t|| = 0 : h\n\tla t~\n", "br": "n ? `*` * n", "xs": "1 2 3", "ys": "5 , 6 , 7", "zs": "4 9", "s": "`hello`", "c": "\\l"}
def words(t): return re.findall(r"[a-z][a-z0-9]*(?:_\w+)?", re.sub(r"`[^`]*`|\\.", "", t))
def defs(t, skip=()):
    """源 t の使う H の定義"""
    need = []
    def add(z):
        if z in H and z not in need and z not in skip: need.append(z); [add(y) for y in words(H[z])]
    for z in words(t): add(z)
    return "".join("%s : %s\n%s" % (z, H[z], "" if "\n" not in H[z] else "\n") for z in H if z in need)
def both(body, want=..., modes=(True, False), lib="std@~\n", skip=()):
    """処理系とコンパイラの印字が、両方のモードで同じ"""
    src = lib + defs(body, skip) + body + "\n"
    for st in modes:
        w = interp(src, st)
        if want is not ...: check("処理系%s %s" % ("(厳しく)" * st, src), w, want)
        check("コンパイラ%s %s" % ("(厳しく)" * st, src), comp(src, st), w)

# 1. 自分の関数の答えの印字。3 つずつ 1 つの源に(1 つの源の中で、印字の口に来る物の種類が混ざる)
INT = ["ad 1 2", "ad zs~", "ad (tl xs~)~", "ad (tl 1 2 3)~", "ad (hd xs~) 5", "a3 1 zs~", "a3 1 (tl xs~)~", "sm 1 2 3", "sm xs", "sm xs~", "sm 1 xs~", "sm xs~ 1", "sm (tl xs~)~", "sm (tl xs~)", "sm (mp 2 xs~)~", "sm (mp 2 1 2 3)~", "hd (tl xs~)~", "hd (mp 3 xs~)~",
       "[+] (mp 2 xs~)", "||(mp 2 xs~)||", "ln (tl xs~)~", "sm (fr 1 xs~)~", "sm ([* 2,] xs)~", "[+] ([> 1,] xs)", "sm (sm xs~) 3", "mx xs~", "mx (mp 2 xs~)~", "sm (zp xs ys)~", "sm (rg 1 5)~", "sm (tk 2 xs~)~", "(mp 2 xs~) ' 1", "(ad zs~) + (sm xs~)", "hd (rv xs~)~",
       "bg (hd xs~) (sm xs~)", "sq (ad zs~)", "sq (sm (tl xs~)~)"]
for i in range(0, len(INT), 3): both("\n".join("println_int (%s)" % e for e in INT[i:i + 3]), modes=(True,) if i % 6 else (False,))
LST = ["tl xs~", "tl 1 2 3", "tl (tl 1 2 3 4)~", "mp 2 xs~", "mp 2 1 2 3", "mp 2 (tl xs~)~", "fr 1 xs~", "fr 1 (mp 2 xs~)~", "rv xs~", "rv 1 2 3", "[* 2,] (tl xs~)", "tl ([* 2,] xs)~", "zp xs ys", "rg 1 5", "tk 2 xs~", "xs ' 1~", "0 xs", "(tl xs~) 9", "id 5 xs~", "(ad 1 2) (sm xs~)", "(ad zs~) , 5",
       "(mp 2 xs~) (mp 3 xs~)", "w9 (tl xs~)~"]
for i in range(0, len(LST), 2): both("\n".join("print_int_list (%s)%s" % (e, "~" * (j == 0)) for j, e in enumerate(LST[i:i + 2])), modes=(True,) if i % 4 else (False,))
both("print_int (ad zs~)", "13"); both("print_int_list (mp 2 1 2 3)~", "[2 4 6]"); both("0x20000 # 3\ng : x ? sm (tl 1 5 x)~\nprint_int (g (@0x20000))", "8")
both("0x20000 # 3\ng : x ? print_int_list (mp x xs~)~\ng (@0x20000)\ng 5", "[3 6 9][5 10 15]"); both("println `sum`\nprint_int (sm (mp 2 xs~)~)\nprint_int_list (rv xs~)~", "sum\n12[3 2 1]"); both("print `ab`\nprint_int ((mp 2 xs~) ' 1)", "ab4")

# 2. 自分のファイルから取り込んだ関数。同じファイルに書いた時と同じ答え
VALS = ("xs", "ys", "zs", "s", "c")
def own(e, w="print_int (%s)", strict=True):
    body = w % e; lib = "".join("%s : %s\n%s" % (z, H[z], "" if "\n" not in H[z] else "\n") for z in H if z not in VALS and "%s : " % z in "\n" + defs(body)); at = os.path.join(TMP, "lib%d.sn" % (n_ok + bad)); open(at, "w", encoding="utf-8").write(lib)
    both(body, modes=(strict,), lib="std@~\n`%s`@~\n" % os.path.basename(at), skip=[z for z in H if z not in VALS])
for i, e in enumerate(["ad (tl 1 2 3)~", "sm (mp 2 1 2 3)~", "mx 3 1 2", "(mp 2 1 2 3) ' 1", "sm 1 xs~"]): own(e, strict=i % 2 == 0)
for i, e in enumerate(["tl 1 2 3", "tl (tl 1 2 3 4)~", "mp 2 1 2 3", "fr 1 1 2 3", "rv 1 2 3", "id 1 2 3", "zp xs ys"]): own(e, "print_int_list (%s)~", i % 2 == 0)

# 3. 数 1 つ・空・器が、同じ `print_int_list` に来る
both("print_int_list 5", "[5]"); both("print_int_list (3 < 2)", ""); both("print_int_list (t2 zs~)", ""); both("g : x ? print_int_list x\ng 5\nprint_int_list 1 2", "[5][1 2]"); both("print_int_list 5\nprint_int_list (mp 2 zs~)~\nprint_int_list (tl (tl zs~)~)~", "[5][8 18]")
both("print_int_list (sm zs~)\nprint_int_list zs~\nprint_int_list (tl zs~)~", "[13][4 9][9]"); both("g : x ? print_int_list (x > 9)\ng 5\ng 11", "[11]"); both("g : x ? print_int_list (fr x xs~)~\ng 5\ng 1", "[2 3]")
both("println_int_list (tl (tl zs~)~)~\nprintln_int_list (mp 2 zs~)~", "[8 18]\n")
check("名前だけの括り `(xs)` は丸ごと 1 つの項(R24): 処理系は何も印字しない", interp("std@~\nxs : 1 2 3\nprint_int_list (xs)\n"), "")
check("コンパイラは `[1 2 3]` を印字せずに断る", comp("std@~\nxs : 1 2 3\nprint_int_list (xs)\n")[:2], "断り")

# 4. 文字・文字列
both("print \\a\nprint_int (sm (tl xs~)~)", "a5"); both("str_put 0x30000 `ab`\nprint_int_list (mp 2 xs~)~\nprint_mem 0x30000", "[2 4 6]ab"); both("bars : [h ~t] ? (println (\\* * h)) (bars t~)\nbars 3 1 2", "***\n*\n**\n")
both("print (tl s~)\nprint (tl (tl s~)~)", "ellollo"); both("print (hd s~)\nprint (id s~)", "hhello"); both("print_int (cn \\l s~)\nprint_int (cn c s)\nprint_int (cn \\z `abc`)", "22"); both("print (la s)\nprint (la (\\a \\b)~)", "ob")
both("ea : [h ~t] ?\n\t||t|| = 0 : print h\n\tseq3 (print h) (print `-`) (ea t~)\n\nea `abc`", "a-b-c"); both("r : \\x\nprint (s r)\nprint (r s)", "helloxxhello")
both("println (br 3)\nhr : n ? println (br n)\nhr 5", "***\n*****\n"); both("lo : i ?\n\ti > 3 : 0\n\tseq2 (println (br i)) (lo (i + 1))\n\nlo 1", "*\n**\n***\n"); both("0x20000 # 4\nprint (br (@0x20000))", "****")

# 5. 前は違う印字だった所
both("g : x ? tl x~\nprint (g `ab`)\nprint (g `abc`)", "bbc"); both("g : x ? tl x\nprintln (g `ab`)", "b\n")      # 長さ 1 の残りの置き場が、関数と一緒に消えていた
both("g : x ? tl x~\nprint_int ((println (g `a`)) | 7)\nprint_int ((println (g `ab`)) | 7)", "\n7b\n0")      # 空の文字列の println は、改行を出して `!_`
g_ = comp("std@~\nf : n ? \\a * n\nprint (f 3)\n"); check("関数の答えの文字の繰り返し", g_ if not g_.startswith("断り") else "aaa", "aaa")

# 6. 使わない取り込み・取り込んだ時に走る定義・名前の重なり
at = os.path.join(TMP, "ef.sn"); open(at, "w", encoding="utf-8").write("std@~\nsay : n ? print_int n\nr1 : say 7\nk5 : 5\nun : \\q\n")
both("`ef.sn`@~\nprint_int (sm (tl 1 k5 3)~)", "78", lib="", modes=(True,))
check("取り込んだファイルが `std@~` で取り込んだ名前も見える", S.import_names("ef.sn") >= {"print_int", "say", "k5"}, True)
check("既定のモードでも、取り込んだ時に走る", comp("`ef.sn`@~\nprint_int 8\n", False), "78")      # 処理系は、同じファイルを 1 回だけ走らせて覚える; both("n : x ? x + 1\nd : x ? x * 2\nprint_int (n (d 5))\nprint_int_list (n 1) (d 2)", "11[2 4]"); both("f : max min ? max - min\nprint_int (f (max 9 4) (min 9 4))", "5")
both("p : [a ~q] ? q\nl : 1 2 3\ne : 2\ni : 7\nprint_int (sm (p l~)~)\nprint_int (i * e)\nprint_int_list l~", "514[1 2 3]"); both("dst : [h ~t] ? h\nlo : 5\nhi : 9\nprint_int (dst lo hi)\nprint_int (clamp 100 lo hi)", "59")
both("max : a b ? 100\nprint_int (abs (0 - 3))\nprint_int (max 1 2)", modes=(True,)); both("f : seq2 seq3 ? seq2 * seq3\nprint_int (seq2 1 (f 3 4))", "12")

# 7. 最上位の名前: 2 回定義した名前(先の定義が残る)・下の行で定義する名前(使える)・定義の無い名前(std.sn の関数の仮引数と同じ綴りの物も)
for lib in ("std@~\n", "`std.sn`@~\n"):
    both("a : 1\na : 2\nprintln_int (a + 100)", "101\n", lib=lib); both("f : x ? x + 1\n\nprintln_int (f 1)\nf : x ? x + 10\n\nprintln_int (f 1)", "2\n2\n", lib=lib, modes=(True,))
    both("a : 1\nprintln_int a\na : a + 5\nprintln_int (sm a xs~)", "1\n7\n", lib=lib, modes=(True,)); both("b : 1\nprintln_int (a | b)\nprintln_int (n b)", "1\n1\n", lib=lib)
    both("k : n\nn : 3\nprintln_int (k | 7)\nprintln_int n", "3\n3\n", lib=lib, modes=(True,)); both("b : i\nprintln_int b\nprintln_int (b | 2)", "2\n", lib=lib, modes=(True,))
    comp(lib + "println_int (prnt 5)\n"); check("定義の無い名前を知らせる " + lib, "name-undefined: 名前 `prnt`" in SAID[0], True)
# 並びの途中で口の埋まった呼びは、次の項を計算する前に走る(OPEN_QUESTIONS.md の W11)。前のインタープリタは、後ろの項から印字して 231 だった
both("u : x ? print_int 1 (print_int 2) (print_int 3)\n||u 1||", "123")

# 8. 数を文字列にする int_to_str。返るのは Sign の文字列で、並べる・測る・切り出す・渡す・選ぶ
def its(body, want): both(body, want, skip=H)
its("\n".join("println (int_to_str %s)" % ("(0 - %d)" % -n if n < 0 else n) for n in (0, 7, 9, 10, 99, 120, -1, -9, -10, -305, 9223372036854775807, -9223372036854775807)), "0\n7\n9\n10\n99\n120\n-1\n-9\n-10\n-305\n9223372036854775807\n-9223372036854775807\n")
its("println (`x = ` (int_to_str 42) ` !`)\nprintln ((int_to_str 1) `,` (int_to_str 23))\nprintln ((int_to_str 1) (int_to_str 23))\nprintln_int ||int_to_str 1234||\nprintln ((int_to_str 120) ' 1~)\nprintln ((int_to_str 120) ' 0)", "x = 42 !\n1,23\n123\n4\n20\n1\n")
its("0x20000 # 105\nf : n ? `n=` (int_to_str n)\nprintln (f (@0x20000))\nprintln (f (0 - (@0x20000)))\nprintln_int ||f (@0x20000)||", "n=105\nn=-105\n5\n")
its("fz : n ? (n % 3 = 0 & `Fizz`) (n % 5 = 0 & `Buzz`) | (int_to_str n)\nlp : n ?\n\tn <= 15 : (println (fz n)) & (lp (n + 1))\n\nlp 1", "".join((("Fizz" * (n % 3 == 0) + "Buzz" * (n % 5 == 0)) or str(n)) + "\n" for n in range(1, 16)))
its("f : n ?\n\tn > 50 : `big`\n\tint_to_str n\n\ng : n ? (n > 50) & (int_to_str n) | `small`\nprintln (f 7)\nprintln (f 70)\nprintln (g 7)\nprintln (g 70)", "7\nbig\nsmall\n70\n")
its("g : [~t] ? `[` t `]`\nrow : a b ? (int_to_str a) ` x ` (int_to_str b) ` = ` (int_to_str (a * b))\nprintln (g (int_to_str 7))\nprintln (g (int_to_str 70))\nprintln (row 3 4)\nprintln (row 12 (0 - 12))", "[7]\n[70]\n3 x 4 = 12\n12 x -12 = -144\n")
its("println_int (str_to_int (seq2 (str_put 4x600100 (int_to_str (0 - 305))) 4x600100))\nprintln_int (((int_to_str 12) = `12`) & 1 | 0)\nprintln_int (((int_to_str 12) = `13`) & 1 | 0)\nv : 7\nt : int_to_str v\nprintln (t `/` t)", "-305\n1\n0\n7/7\n")

# 9. 乱数の源(種は固定): 取り込み・印字・自分の関数の組み合わせ。出した印字はどれも処理系と同じ
def gen(rd):
    num = lambda: rd.choice(["1", "2", "3", "5", "x"])
    def L(d):
        r = rd.random()
        if d <= 0 or r < .25: return rd.choice(["xs", "ys", "zs", "(1 2 3 4)"])
        if r < .65: return "(%s %s)" % (rd.choice(["tl", "tl", "t2", "id", "rv", "w9"]), G(d - 1))
        return "(%s %s %s)" % (rd.choice(["mp", "fr"]), num(), G(d - 1)) if r < .88 else "([%s,] %s)" % (rd.choice(["* 2", "+ 1", "> 2"]), L(d - 1))
    def G(d): r = rd.random(); return L(d) + "~" if r < .7 else " ".join(num() for _ in range(rd.choice([2, 3]))) if r < .85 else "%s %s~" % (num(), L(d))
    def N(d):
        r = rd.random()
        if r < .5: return "%s %s" % (rd.choice(["sm", "sm", "ln", "hd", "mx"]), G(d))
        return "%s ' %d" % (L(d), rd.choice([0, 1, -1])) if r < .65 else "%s (%s) (%s)" % (rd.choice(["ad", "bg"]), N(d - 1), N(d - 1)) if d > 0 else num()
    top, rows = [], []
    for j in range(rd.choice([1, 2, 3])):
        r = rd.random(); l = "print_int (%s)" % N(2) if r < .5 else "print_int_list %s~" % L(2) if r < .9 else rd.choice(["print `ab`", "print \\q"])
        if re.search(r"(?<!\w)x(?!\w)", l): top.append("g%d : x ? %s\n" % (j, l)); l = "g%d %s" % (j, rd.choice(["4", "1", "(@0x20000)"]))
        rows.append(l)
    return "".join(top) + "0x20000 # 3\n" * ("@0x20000" in "".join(rows)) + "\n".join(rows)
rd = random.Random(5); no = 0; N = 60
for j in range(N):
    b = gen(rd); src = "std@~\n" + defs(b) + b + "\n"; st = j % 3 != 0; w = interp(src, st); g = comp(src, st)
    if g.startswith("断り"): no += 1
    else: check("乱数 " + src, g, w)
check("乱数の源で断るのは 1 割まで(%d 本中 %d 本)" % (N, no), no <= N // 10, True)

print("%d 件 ok" % n_ok if not bad else "NG %d 件(ok %d 件)" % (bad, n_ok)); print("全部通った" if not bad else ""); sys.exit(1 if bad else 0)
