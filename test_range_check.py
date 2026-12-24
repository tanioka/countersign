#!/usr/bin/env python3
"""test_range_check.py — 溢れの検査を省く判断(sign_asm.py の range_of・cond_ranges)が、値域の端でも正しいこと。
枝の条件で「溢れない」と分かる計算だけ、コンパイラは検査を省き、`!_` の道も出さない。省き過ぎれば、端の値で違う答えになる。
 1. 形: 省けるはずの所で省き、省けない所で残す(機械語の b.vs・bl を数える)
 2. 乱数: 比べ・段・端の値を変えた関数を、インタープリタ(--check-int)と機械語(a64emu.py)で比べる。値は出力、溢れの知らせは印で比べる
使い方: python3 test_range_check.py [個数=120] [種=1]"""
import contextlib, io, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_asm, a64emu
M = 2**63 - 1; bad = 0; D = tempfile.mkdtemp(); n = int(sys.argv[1]) if len(sys.argv) > 1 else 120; r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
def check(name, c, why=""):
    global bad
    if not c or "乱数の" not in name: print(("ok  " if c else "NG  ") + name, "" if c else why)
    bad += not c
def asm(src):
    p = os.path.join(D, "t.sn"); open(p, "w").write(src); o = io.StringIO(); e = io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([p, "--no-lint"])
    return o.getvalue() if rc == 0 else None, e.getvalue()
def body(t, f): return re.search(r"(?ms)^%s:$.*?^\tret$" % f, t).group(0)

# 1. 形(関数 f の中の、溢れの検査と、スタックを使う自分への呼び)
for src, ovf, bl in [("f : i n ?\n\ti < n : f (i + 1) n\n\ti\n\nf (@0x20000) (@0x20008)\n", 0, 0), ("f : i n ?\n\tn > i : f (i + 1) n\n\ti\n\nf (@0x20000) (@0x20008)\n", 0, 0), ("f : i n ?\n\ti >= n : i\n\tf (i + 1) n\n\nf (@0x20000) (@0x20008)\n", 0, 0),
                     ("f : i n ?\n\ti > n : f (i - 1) n\n\ti\n\nf (@0x20000) (@0x20008)\n", 0, 0), ("f : n ?\n\tn > 0 : f (n - 1)\n\t7\n\nf (@0x20000)\n", 0, 0),
                     ("f : i n ?\n\ti <= n : f (i * 3 + 1) n\n\ti\n\nf (@0x20000) (@0x20008)\n", 2, 1), ("f : i n ?\n\ti < n : f (i + i + 2) n\n\ti\n\nf (@0x20000) (@0x20008)\n", 1, 1), ("f : i n ?\n\ti < n * 2 : f (i + i) n\n\ti\n\nf (@0x20000) (@0x20008)\n", 2, 1)]:
    t, e = asm(src); b = body(t, "f") if t else ""
    got = (b.count("b.vs"), b.count("bl f")); check("形: %s" % src.split("\n")[1].strip() + " / " + src.split("\n")[2].strip(), (got[0] > 0) == (ovf > 0) and got[1] == bl, "検査 %d・呼び %d %s" % (got + (e[-200:],)))

# 前の枝の値が `!_` だった時は、条件が成り立ったまま次の枝へ来る(R128)。字面だけの条件の枝も同じ。輪の範囲は、呼ばれ方から分かる
for nm, src, want in [("成り立つ枝の値が溢れる", "f : a b ?\n\t3 > 1 : a - b\n\t77\n\n0x20000 # %d\nprintln_int (f @0x20000 (-9))\n" % (M - 2), "77\n"),
                      ("成り立つ枝の値が、呼びの `!_`", "j : a b ?\n\ta > b : a\n\nf : a b ?\n\t2 > 1 : j a b\n\t8\n\nprintln_int (f 1 2)\nprintln_int (f 2 1)\n", "8\n2\n"),
                      ("次の枝で、前の条件は外れていない", "f : a ?\n\ta > 0 - 1 : (a - 1) * %d\n\ta + 3\n\nprintln_int ((f %d) | 5)\n" % (M, M - 1), "5\n"),
                      ("枝の範囲は次の枝へ漏れない", "f : b ?\n\tb < b : 1\n\tb - 2\n\nprintln_int ((f (-%d)) | 5)\nprintln_int (f 0)\n" % M, "5\n-2\n"),      # -M - 2 は溢れ(-M - 1 は V5 で最小値の値)
                      ("呼び合う関数", "ev : n ?\n\tn = 0 : 1\n\tod (n - 1)\n\nod : n ?\n\tn = 0 : 0\n\tev (n - 1)\n\nprintln_int (ev 1001)\n", "0\n")]:
    t, e = asm("`std.sn`@~\n" + src); m = a64emu.Emu(t or "", b"", 3_000_000); m.run() if t else None
    p = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", os.path.join(D, "t.sn")], capture_output=True, text=True)
    check("道: " + nm, bytes(m.out).decode() == want and p.stdout == want, "%r %r %s" % (bytes(m.out), p.stdout, e[-200:]))

# インタープリタの速い道(1 歩ずつの輪)でも、最後でない枝から呼んだ答えが `!_` なら、呼んだ側の次の枝へ進む
def routes(args=()):
    o = []
    for env in ({}, {"SIGN_NO_PURE": "1"}, {"SIGN_NO_FAST": "1"}, {"SIGN_NO_PURE": "1", "SIGN_NO_FAST": "1"}):
        o.append(subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *args, os.path.join(D, "t.sn")], capture_output=True, text=True, env=dict(os.environ, **env)).stdout)
    return o
for nm, src, want, args in [("整数の輪", "q : i b ?\n\ti > 0 : q (i - 1) 0\n\t(b > 5)\n\nprintln_int ((q 1 9) | 77)\nprintln_int ((q 3 9) | 77)\nprintln_int ((q 3 4) | 77)\n", "9\n9\n77\n", ()),
                            ("括りの輪", "d : [x ~xs] b ?\n\t||xs|| > 0 : d xs 0\n\t(b > 5)\n\nys : [1 2 3]\nprintln_int ((d ys 9) | 77)\nprintln_int ((d ys 4) | 77)\n", None, ()),
                            ("溢れで止まる輪", "lp : i n a b ?\n\ti >= n : a\n\ta < b : lp (i + 1) n (b - a) a\n\tlp (i + 1) n (a * 3) b\n\nprintln_int ((lp 0 4 4611686018427387904 9223372036854775805) | 5)\n", "4611686018427387892\n", ("--check-int",))]:
    open(os.path.join(D, "t.sn"), "w").write("`std.sn`@~\n" + src); o = routes(args); check("速い道: " + nm, o == [want or o[3]] * 4, repr(o))

# 2. 乱数
EDGE = [M, M - 1, M - 2, M - 3, -M, -M + 1, -M + 2, -M + 3, 0, 1, -1, 5, 2**62, -2**62, 3037000499, 3037000500]
num = lambda v: str(v) if v >= 0 else "(-%d)" % -v
def ex(d=0):
    k = r.random()
    if d > 1 or k < .45: return r.choice("ab")
    if k < .6: return num(r.choice([1, 2, 3, 7, M, M - 1]))
    l = ex(d + 1)                                  # 左は名前を含む式: 字面だけの計算は前もって解かれ、捨てられる呼びの中の溢れは知らせが出ない(答えは同じ)
    return "(%s %s %s)" % (l if re.search("[ab]", l) else r.choice("ab"), r.choice("+-*+-"), r.choice([ex(d + 1), str(r.randint(1, 3))]))
def cond():
    c = "%s %s %s" % (r.choice(["a", "b", ex(1)]), r.choice(["<", ">", "<=", ">=", "="]), r.choice(["a", "b", ex(1), num(r.choice(EDGE))]))
    return c
cnt = said = skip = mins = 0
for q in range(n):
    rows = "".join("\t%s : %s\n" % (cond(), ex()) for _ in range(r.randint(1, 3)))
    src = "`std.sn`@~\nf : a b ?\n%s\t%s\n\n" % (rows, r.choice(["a", "77", ex()]))
    top = "f"
    if q % 3:                             # 呼び合う関数と輪: 仮引数の範囲は、呼ぶ所の実引数から決まる
        st = lambda: r.choice(["(a + 1)", "(a - 1)", "(a + b)", "b", "(b - a)", "(a * 3)", "(a * b)", ex()])
        src += "lp : i n a b ?\n\ti >= n : a\n\t%s : lp (i + 1) n %s %s\n\tlp (i + 1) n %s %s\n\n" % (cond(), st(), r.choice(["b", "a"]), st(), r.choice(["b", "a"]))
        src += "g : a b ?\n\t%s : f %s b\n\tlp 0 %d %s %s\n\n" % (cond(), r.choice(["a", ex()]), r.randint(1, 5), r.choice(["a", "b", "1"]), r.choice(["b", "3"]))
        top = "g"
    vals = [(r.choice(EDGE), r.choice(EDGE)) for _ in range(6)]
    # 実引数は、字面(コンパイラが範囲を知る)と、メモリを通した値(知らない)の両方
    for i, (x, y) in enumerate(vals):
        if q % 2: src += "0x%x # %s\n0x%x # %s\nprintln_int ((%s (@0x%x) (@0x%x)) | 12345)\n" % (0x20000 + 16 * i, num(x), 0x20008 + 16 * i, num(y), top, 0x20000 + 16 * i, 0x20008 + 16 * i)
        else: src += "println_int ((%s %s %s) | 12345)\n" % (top, num(x), num(y))
    t, e = asm(src)
    if t is None: skip += 1; continue
    m = a64emu.Emu(t, b"", 3_000_000); why = m.run(); got = bytes(m.out).decode()
    p = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", os.path.join(D, "t.sn")], capture_output=True, text=True)
    p2 = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", os.path.join(D, "t.sn")], capture_output=True, text=True, env=dict(os.environ, SIGN_NO_PURE="1"))
    cell = m.labels.get("_sign_iovf"); flag = bool(cell and any(m.mem.get(cell[1] + j, 0) for j in range(8)))
    cnt += 1; said += "int-overflow" in p.stderr
    if why == "trap" and m.r[16] == 7 and p.stdout == p2.stdout and p.stdout.startswith(got):
        mins += 1; continue                   # V5: 最小値は値。機械語はまだ運べず、最小値に着いた所で止まる(罠 7)。止まるまでの出力は同じ
    check("乱数の %d" % q, why == "ret" and got == p.stdout == p2.stdout and flag == ("int-overflow" in p.stderr), "\n%s処理系 %r %s\n機械語 %r 印 %s %s" % (src, p.stdout, p.stderr[-300:], got, flag, why))
check("乱数 %d 本(断り %d、溢れの知らせが出た物 %d、機械語が Int の最小値で止まった物 %d): 出力と、溢れの印が一致" % (cnt, skip, said, mins), bad == 0 and cnt > n * .8 and said > 0)
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
