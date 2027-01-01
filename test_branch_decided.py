#!/usr/bin/env python3
"""test_branch_decided.py — 本体の枝は、条件の成り立った最初の枝の値が、`!_` でも答え(2026-12-31 の設計者の決め。alpha2 の「選んだ枝の値が答え」、core-v02 の reference.md §6)。
 1. 例: 答えを手で書いた形を、インタープリタ(既定・--strict)と機械語(a64emu.py)で見る。--branch-fall は前の alpha1 の読み(V8・R128: 値が `!_` の枝は次の枝へ進む)
 2. 法則: 1 枝ずつ別の関数へ剥がしても同じ。`(c & v) | 残り` は、値が無ければ残り(V7。枝とは違う)。期待値は書かず、2 つの綴りを比べる
使い方: python3 test_branch_decided.py [乱数の個数=60] [種=1]"""
import contextlib, io, os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a64emu, sign_asm
D = tempfile.mkdtemp(); P = os.path.join(D, "t.sn"); bad = 0

def interp(src, *args):
    open(P, "w", encoding="utf-8").write("`std.sn`@~\n\n" + src + "\n")
    return subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", *args, P], capture_output=True, text=True).stdout
def machine(src, *args):
    open(P, "w", encoding="utf-8").write("`std.sn`@~\n\n" + src + "\n"); out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err): rc = sign_asm.main(["--target=linux", *args, P])
    if rc: return "断り " + err.getvalue()[-200:]
    m = a64emu.Emu(out.getvalue(), b"", 20_000_000); why = m.run()
    return bytes(m.out).decode() if why in ("ret", "exit") else "%s %s" % (why, bytes(m.out))
def check(name, c, why=""):
    global bad
    if not c: bad += 1; print("NG ", name, why)

# 1. (名前, 源, 新しい読み, 前の読み)。`| 100` は、答えが `!_` なら 100
EX = [
    ("値が 0 割り", "f : x ?\n\tx > 0 : 1 / 0\n\t7\n\nprintln_int ((f 3) | 100)\nprintln_int ((f (0 - 1)) | 100)", "100\n7\n", "7\n7\n"),
    ("値が無ければ次、は `|` で書く", "f : x ? ((x > 0) & (1 / 0)) | 7\nprintln_int ((f 3) | 100)", "7\n", "7\n"),
    ("後ろの枝の条件も成り立つ", "f : x ?\n\tx > 0 : 1 / 0\n\tx > 1 : 5\n\t7\n\nprintln_int ((f 3) | 100)", "100\n", "5\n"),
    ("条件が全部外れたら既定の行", "f : x ?\n\tx > 9 : 1\n\tx > 5 : 2\n\t7\n\nprintln_int ((f 3) | 100)", "7\n", "7\n"),
    ("既定の行が無ければ `!_`", "f : x ?\n\tx > 9 : 1\n\tx > 5 : 2\n\nprintln_int ((f 3) | 100)", "100\n", "100\n"),
    ("入れ子の枝で何も選ばれなければ `!_`", "f : x ?\n\tx > 0 :\n\t\tx > 10 : 1\n\t\tx > 20 : 2\n\t7\n\nprintln_int ((f 3) | 100)\nprintln_int ((f 12) | 100)\nprintln_int ((f 0) | 100)", "100\n1\n7\n", "7\n1\n7\n"),
    ("最後でない枝の再帰の答えが `!_`", "f : n ?\n\tn = 0 : 1 / 0\n\tn > 0 : f (n - 1)\n\tn\n\nprintln_int ((f 3) | 100)", "100\n", "0\n"),
    ("最後でない枝の再帰も末尾(積まない)", "f : n a ?\n\tn > 0 : f (n - 1) (a + 1)\n\ta\n\nprintln_int (f 300000 0)", "300000\n", "300000\n"),
    ("枝の値のブロックに枝が無ければ手続き(V8・R130)", "t : x ?\n\tx > 10 :\n\t\tx < 20\n\t\tx * 2\n\t2\n\nprintln_int ((t 15) | 100)\nprintln_int ((t 25) | 100)\nprintln_int ((t 5) | 100)", "30\n100\n2\n", "30\n2\n2\n"),
    ("枝の値の手続き: 書いてから読む", "w : x ?\n\tx > 0 :\n\t\t0x20000 # x\n\t\t0x20008 # (x + 1)\n\t\t@0x20000 + @0x20008\n\t0\n\nprintln_int (w 4)", "9\n", "9\n"),
    ("枝の値の手続き: 最後の行は末尾", "lp : n acc ?\n\tn > 0 :\n\t\tn < 100000\n\t\tlp (n - 1) (acc + n)\n\tacc\n\nprintln_int (lp 20000 0)", "200010000\n", None),          # 前の読みでは末尾でないので、深さで打ち切られる
    ("枝の値の手続き: 入れ子", "h : x ?\n\tx > 0 :\n\t\tx > 5 :\n\t\t\tx < 9\n\t\t\tx * 3\n\t\t1\n\t0\n\nprintln_int ((h 7) | 100)\nprintln_int ((h 9) | 100)\nprintln_int (h 3)", "21\n100\n1\n", "21\n1\n1\n"),
    ("溢れ", "f : a ?\n\ta > 0 : a + 9223372036854775807\n\t7\n\nprintln_int ((f 3) | 100)", "100\n", "7\n"),
    ("枝の値に残った裸の関数は関数のまま返り(#313 の問3 ウ)、`|` の辺では値に譲る", "inc : x ? x + 1\nf : x ?\n\tx > 0 : inc\n\t7\n\nprintln_int ((f 1) | 100)", "100\n", None),
    ("範囲の外の添字", "f : i ?\n\ti > 0 : [1 2 3] ' (i + 0)\n\t7\n\nprintln_int ((f 2) | 100)\nprintln_int ((f 9) | 100)", "3\n100\n", "3\n7\n"),
    ("値が空の器", "tl : [a ~q] ? q\nf : [~v] ?\n\t9 > 5 : tl v\n\t1 2\n\nprintln_int ||f 3||\nprintln_int ||f [3 4 5]||", "0\n2\n", "2\n2\n"),
    ("文字列の枝", "g : [~a] ?\n\t||a|| > 2 : a `cd`\n\nk : [~a] ?\n\t||a|| > 1 : g a\n\t`zz` a\n\nprintln ((k `xyz`) (k `ab`) (k `a`))", "xyzcdzza\n", "xyzcdzzabzza\n"),
    ("残りだけの口へ空の器: 本体を読む(R64)", "f : [~s] ?\n\t(s ' 0) = 1 : f (s ' 1~)\n\t7\n\nprintln_int ((f [1 1]) | 100)", "7\n", "7\n"),
]
for nm, src, new, old in EX:
    for how, got in (("既定", interp(src)), ("--strict", interp(src, "--strict")), ("機械語", machine(src)), ("機械語 --strict", machine(src, "--strict"))): check("%s(%s)" % (nm, how), got == new, "%r のはずが %r" % (new, got))
    if old is None: continue
    for how, got in (("処理系", interp(src, "--branch-fall")), ("機械語", machine(src, "--branch-fall"))): check("%s(--branch-fall %s)" % (nm, how), got == old, "%r のはずが %r" % (old, got))

# 2. 乱数の枝: 元の形・1 枝ずつ別の関数へ剥がした形・機械語
r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1); n = int(sys.argv[1]) if len(sys.argv) > 1 else 60; skip = differ = 0
def val(): return r.choice(["a", "b", "a + b", "a / b", "a % b", "(a > b)", "(b < 2)", "a * 9223372036854775807", "7", "((a > 1) & b)", "((a / b) | 5)"])
def cond(): return "%s %s %s" % (r.choice("ab"), r.choice(["<", ">", "<=", ">=", "="]), r.choice(["a", "b", "0", "1", "2"]))
for q in range(n):
    rows = [(cond(), val()) for _ in range(r.randint(1, 4))]; last = val() if r.random() < .7 else None
    whole = "f : a b ?\n" + "".join("\t%s : %s\n" % x for x in rows) + ("\t%s\n" % last if last else "") + "\n"
    peel = "".join("v%d : a b ? %s\n" % (i, v) for i, (_, v) in enumerate(rows)) + ("d : a b ? %s\n" % last if last else "")
    for i, (c, _) in reversed(list(enumerate(rows))):         # f は 1 枝ずつ: 条件が成り立てば vi、外れれば次の関数
        nxt = "f%d a b" % (i + 1) if i + 1 < len(rows) else "d a b" if last else None
        peel += "%s : a b ?\n\t%s : v%d a b\n%s\n" % ("f" if i == 0 else "f%d" % i, c, i, "\t%s\n" % nxt if nxt else "")
    chain = "f : a b ? " + " | ".join(["((%s) & (%s))" % x for x in rows] + (["(%s)" % last] if last else [])) + "\n"
    calls = "\n".join("println_int ((f %d %d) | 12345)" % (x, y) for x in (0, 1, 2, 3) for y in (0, 1, 2))
    a, b, c = interp(whole + calls), interp(peel + calls), interp(chain + calls); m, mp = machine(whole + calls), machine(peel + calls)
    check("乱数の %d: 剥がしても同じ" % q, a == b, "\n%s\n%r\n%r" % (whole + peel, a, b))
    check("乱数の %d: --branch-fall は `(c & v) | 残り` と同じ" % q, interp(whole + calls, "--branch-fall") == c, "\n" + whole)
    differ += a != c
    for w, g in ((whole, m), (peel, mp)):
        if g.startswith("断り"): skip += 1
        else: check("乱数の %d: 機械語" % q, g == a, "\n%s\n処理系 %r\n機械語 %r" % (w, a, g))
check("乱数 %d 本(機械語の断り %d、`(c & v) | 残り` と答えの違う物 %d)" % (n, skip, differ), skip < n * .2 and differ > 0)
print("全部 ok(乱数 %d 本、機械語の断り %d、`(c & v) | 残り` と違う物 %d)" % (n, skip, differ) if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
