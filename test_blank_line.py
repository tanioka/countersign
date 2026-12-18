#!/usr/bin/env python3
"""定義の終わりの空行が無い源: 既定のモードは、評価器もコンパイラも REPL も、空行がある時と同じ答えを出して知らせる。--strict は断る。
  python3 test_blank_line.py      (2026-12-18 利用者の決め)"""
import os, sys, subprocess, tempfile, re
R = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def sh(args, **k): return subprocess.run([sys.executable] + args, capture_output=True, text=True, cwd=D, timeout=300, **k)
def check(name, got, want):
    global bad; ok = got == want; bad += not ok
    print("%s  %s" % ("ok " if ok else "NG ", name) + ("" if ok else ": %r 期待 %r" % (got, want)))
def put(s, n="t.sn"): open(os.path.join(D, n), "w", encoding="utf-8").write(s)
def interp(s, *a):
    put(s); r = sh([os.path.join(R, "sign.py"), *a, "t.sn"]); return r.stdout, r.stderr, r.returncode
def comp(s, *a):
    put(s); r = sh([os.path.join(R, "sign.py"), "--asm", *a, "t.sn", "--no-lint", "-o", "t.s"])
    if r.returncode: return "断り", r.stderr, r.returncode
    e = sh([os.path.join(R, "a64emu.py"), "t.s"]); m = re.search(r"out=(b'.*?') ", e.stdout); return eval(m.group(1)).decode() if m else e.stdout, r.stderr, 0
K = "definition-end-blank-line"
CASES = [
 ("比べの連鎖", "f : n ?\n\t0 < n < 10 : 1\n\t0\n|println_int_list (f 5 + f 20)\n", "[1 20]\n"),
 ("数を器のように引く(裸の名前は欄の名前)", "sm : l i ?\n\tl ' i\n|println_int (sm 1 0)\nprintln_int 7\n", "7\n"),
 ("番地を足す輪", "c : n a ?\n\tn <= 0 : a\n\tc (n - 1) (a + 0x2)\n|println_int ((c 3 0x1) / 0x1)\n", "7\n"),
 ("定義が続く", "f : n ?\n\tn + 1\n|g : n ?\n\tn * 2\n|println_int (g (f 3))\n", "8\n"),
 ("構造体の定義の後", "p :\n\ta : 3\n\tb : 4\n|println_int ((p ' a) + (p ' b))\n", "7\n"),
 ("注釈の行は空行に数えない", "f : n ?\n\tn + 1\n`注`\n|println_int (f 3)\n".replace("注", "note"), "4\n"),
]
for name, s, want in CASES:
    s = "`std.sn`@~\n" + s; full, short = s.replace("|", "\n"), s.replace("|", "")
    a, b = interp(full), interp(short)
    check(name + ": 評価器(空行あり)", (a[0], K in a[1]), (want, False)); check(name + ": 評価器(空行なし)", (b[0], b[1].count("知らせ: " + K), b[2]), (want, 1, 0))
    a, b = comp(full), comp(short)
    check(name + ": コンパイラ(空行あり)", (a[0], K in a[1]), (want, False)); check(name + ": コンパイラ(空行なし)", (b[0], b[1].count("知らせ: " + K)), (want, 1))
    r = interp(short, "--strict"); check(name + ": --strict は断る", (r[0], "エラー" in r[1] and K in r[1], r[2]), ("", True, 1))
    r = comp(short, "--strict"); check(name + ": --asm --strict は断る", (r[0], K in r[1]), ("断り", True))
r = interp("`std.sn`@~\nf : n ?\n\tn\ng : n ?\n\tn\nprintln_int (f 5)\n"); check("無い所が 2 つ: 知らせは 1 つで、行を全部言う", (r[1].count(K), "[4 行目]" in r[1], "ほかに 6 行目" in r[1]), (1, True, True))
put("ff : n ?\n\tn + 1\ngg : 3\n", "lib.sn"); s = "`lib.sn`@~\n`std.sn`@~\nprintln_int (ff 3)\n"
for nm, r in (("評価器", interp(s)), ("コンパイラ", comp(s))): check("取り込んだファイル(%s): 名前を言う" % nm, (r[0], "lib.sn の定義" in r[1]), ("4\n", True))
r = interp("`std.sn`@~\nf : n ?\n\tn\nx : (1 +\n"); check("ほかの誤りは、その誤りとして断る", ("式が必要です" in r[1], r[2]), (True, 1))
put("f : n ?\n\tn + 1\nf 3\n"); r = sh([os.path.join(R, "sign.py")], input="f : n ?\n\t0 < n < 10 : 1\n\t0\nf 5 + f 20\n\n"); check("REPL へ流し込む", "[1, 20]" in r.stdout, True)
sys.path.insert(0, R)
print("\n全部通った" if not bad else "\n%d 件 食い違い" % bad); sys.exit(1 if bad else 0)
