#!/usr/bin/env python3
"""test_widths.py — 幅の違う番地(`0x…` は 8 byte、`1x…` `2x…` `4x…`)を同じ関数へ渡しても、それぞれの幅で読み書きすること(sign_asm.py の split_widths)。
インタープリタの記憶は番地ごとの入れ物なので、幅を取り違えても答えが変わらない。機械語は本当のバイト列なので、取り違えると別の数になる。
 1. 形: 幅ごとに写しを作る・作らなくてよい所では作らない
 2. std.sn: 文字列の関数に、`0x…` の番地・`4x…` の番地・メモリから取り出した番地(幅を持たない。仕様 R62)のどれを渡しても同じ
 3. 乱数: 番地を渡し合う関数(返す・ずらす・渡し直す・自分を呼ぶ)に、幅の違う番地を混ぜて渡し、インタープリタ(--check-int)と機械語を比べる
使い方: python3 test_widths.py [個数=60] [種=1]"""
import os, random, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0; shutil.copy(os.path.join(HERE, "std.sn"), D); open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60; r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
def sh(*a): return subprocess.run([sys.executable, *a], cwd=D, capture_output=True, text=True, input="", timeout=300)
def both(src):
    open(os.path.join(D, "t.sn"), "w").write("`std.sn`@~\n" + src); i = sh(os.path.join(HERE, "sign.py"), "--check-int", "t.sn"); a = sh(os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "t.sn")
    open(os.path.join(D, "t.s"), "w").write(a.stdout); o = sh(os.path.join(HERE, "a64emu.py"), "t.s", "/dev/null", "20000000").stdout if a.returncode == 0 else ""
    m = re.search(r"end=ret .*?out=(b'.*?'|b\".*?\") devw", o); return i.stdout, eval(m.group(1)).decode() if m else None, a.stdout, a.stderr[-300:] + o[-200:]
def check(nm, src, want=None, copies=None, quiet=False):
    global bad
    i, a, t, e = both(src); c = bool(i) and i == a and (want is None or i == want); k = len(set(re.findall(r"(?m)^\w+_24_w\d+(?=:)|^[\w]+\$w\d+(?=:)", t)))
    if copies is not None: c = c and k == copies
    if not quiet or not c: print(("ok  " if c else "NG  ") + nm, "" if c else "\n%s\n処理系 %r\n機械語 %r 写し %d\n%s" % (src, i, a, k, e))
    bad += not c
RW = "rd : p ? @p\nwr : p v ? p # v\n\n"
check("8 byte と 4 byte", RW + "wr 0x500000 (-5)\nwr 4x600000 7\nprintln_int (rd 0x500000)\nprintln_int (rd 4x600000)\n", "-5\n7\n", 2)
check("1・2・4・8 byte", RW + "".join("wr %sx%x %d\nwr %sx%x %d\n" % (w or 0, 0x500000 + 0x1000 * w, v, w or 0, 0x500000 + 0x1000 * w + (w or 8), v + 1) for w, v in ((1, 200), (2, 60000), (4, 4000000000), (0, -9)))
      + "".join("println_int (rd %sx%x)\n" % (w, 0x500000 + 0x1000 * w) for w in (1, 2, 4, 0)), "200\n60000\n4000000000\n-9\n", 6)
check("幅が 1 つなら写さない", RW + "wr 4x600000 7\nprintln_int (rd 4x600000)\n", "7\n", 0)
check("番地を使わない口では分けない", "pk : a b ? b\nprintln_int (pk 4x600000 1)\nprintln_int (pk 0x600000 2)\n", "1\n2\n", 0)
check("返した番地・名前の番地・自分への呼び", "A : 4x600000\nB : 0x500000\nat : p i w ? p + (w * i)\nfill : p w n ?\n\tn < 1 : 0\n\t((at p (n - 1) w) # (n * 3)) : fill p w (n - 1)\n\nsum : p w n ?\n\tn < 1 : 0\n\t(@(at p (n - 1) w)) + (sum p w (n - 1))\n\n"
      "fill A 0x4 5\nfill B 0x8 4\nprintln_int (sum A 0x4 5)\nprintln_int (sum B 0x8 4)\n", "45\n30\n")
check("メモリから取り出した番地は語幅。4x0 を足して付け直す", "rd : p ? @p\n0x500000 # 4x600004\n4x600004 # 9\n4x600008 # 8\nprintln_int (rd (4x0 + (@0x500000)))\n0x500008 # (-3)\n0x500010 # 0x500008\nprintln_int (rd (@0x500010))\n", "9\n-3\n")
for s in ("0x500000", "4x500000"):
    for b in ("0x502000", "4x502000"):
        check("std.sn の文字列 %s %s" % (s, b), ("S : %s\nB : %s\nT : 4x00501000\nstr_put S `apple,-12,, xyz `\nprintln_int (str_split S 44 T 10)\ng : i ? arr_get T i\n" % (s, b)) + "".join("println_int (str_len (g %d))\nprintln_mem (g %d)\n" % (i, i) for i in range(4)) +
              "println_int (str_to_int (g 1))\nprintln_int (str_is_int (g 1))\nprintln_int (str_trim (g 3))\nstr_upper (g 3)\nstr_reverse (g 3)\nstr_cpy B (g 0)\nprintln_int (str_cat B (g 3))\nprintln_mem B\nprintln_int (str_cmp B (g 0))\nprintln_int (str_find B (g 3))\nprintln_int (str_chr B 101)\n"
              "println_int (str_eq (g 0) (g 0))\nprintln_int (str_starts B (g 0))\nprintln_int (str_ends B (g 3))\nstr_sub B (g 0) 1 3\nprintln_mem B\nstr_lower S\nstr_int B (-345)\nprintln_mem B\nstr_hex B 255\nprintln_mem B\n",
              "4\n5\napple\n3\n-12\n0\n\n5\n xyz \n-12\n1\n3\n8\nappleZYX\n1\n5\n4\n1\n1\n1\nppl\n-345\nff\n")
b0 = bad
for q in range(N):
    fs = ["rd : p ? @p", "wr : p v ? p # v"]; nm = ["rd"]
    for k in range(r.randint(1, 4)):
        g = r.choice(nm); f = "f%d" % k
        fs.append(r.choice(["%s : p ? %s p" % (f, g), "%s : p ? (%s p) + 1" % (f, g), "%s : p ? (%s p) + (@p)" % (f, g), "%s : p ?\n\t(@p) > 5 : %s p\n\t(@p) - 1\n" % (f, g), "%s : p ? %s (id1 p)" % (f, g),
                            "%s : p ? %s (seq2 (p # (%s p)) p)" % (f, g, g), "%s : p ? %s (p | 0x500000)" % (f, g), "%s : p ? tw p %s 2" % (f, {"rd": "0"}.get(g, "1"))])); nm.append(f)
    fs += ["id1 : p ? p", "tw : p a n ?\n\tn < 1 : (@p) + a\n\ttw p (a + 1) (n - 1)\n"]
    cells = [(w, 0x500000 + 0x100 * i) for i, w in enumerate(r.choice([0, 1, 2, 4, 4, 0]) for _ in range(5))]; src = "\n".join(fs) + "\n\n"
    for w, a in cells:                                 # 隣(幅ぶん先)にも別の数を置く: 広く読めば混ざる
        hi = 2**(8 * w) - 2 if w else 2**40
        for d in (0, w or 8): src += "%s\n" % ("wr %dx%x %s" % (w, a + d, "(%d)" % (r.randint(0, hi) if w else r.randint(-hi, hi))))
    for _ in range(6): w, a = r.choice(cells); src += "println_int (%s %dx%x)\n" % (r.choice(nm), w, a)
    check("乱数の %d" % q, src, quiet=True)
print("%s乱数 %d 本" % ("ok  " if bad == b0 else "NG  ", N)); print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
