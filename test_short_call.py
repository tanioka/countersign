#!/usr/bin/env python3
"""値の数が足りない呼び出しの知らせ(alpha1 §4 R48 の leftover-lambda・R125 の bare-function-return)を、既定のモードで、書いた所で分かる時だけ出す【実装】。"""
import glob, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as S
D = tempfile.mkdtemp(); bad = 0
def ok(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name + ("" if c else "\n" + str(why)[:900])); bad += not c
def run(src, *a, prog="sign.py", inp=""):
    if src is not None: open(os.path.join(D, "t.sn"), "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, os.path.join(HERE, prog), *a] + (["t.sn"] if src is not None else []), cwd=D, capture_output=True, text=True, input=inp, timeout=120)
    return r.stdout.strip(), [l for l in (r.stderr + ("" if a[:1] == ("--asm",) else r.stdout)).split("\n") if "leftover-lambda" in l or "bare-function-return" in l], r
P = "`std.sn`@~\ng : a b ? a + b\ninc : x ? x + 1\n"
SAY = {                                          # 源, 出力, 言う言葉
 "行": ("g 1\nprintln_int 7\n", "7", ["関数 `g` に渡す値が 1 つ足りません(2 つ受ける関数に、1 つ)", "R48", "[4 行目]"]),
 "名前だけの行": ("g\n", "", ["2 つ足りません(2 つ受ける関数に、0 つ)"]),
 "足し算の中": ("println_int ((g 1) + 5)\n", "5", ["`g` に渡す値が 1 つ"]),
 "比べの中": ("f : k ?\n\t(g k) < 5 : 1\n\t2\n\nprintln_int (f 1)\n", "2", ["`g` に渡す値が 1 つ", "[5 行目]"]),
 "表示の中": ("println_int (g 1)\n", "", ["関数 `g` に渡す値が 1 つ"]),
 "取り込んだ関数": ("println_int ((max 1) + 1)\n", "1", ["関数 `max` に渡す値が 1 つ足りません(2 つ受ける関数に、1 つ)"]),
 "名前の付いた足りない関数": ("h : g 1\nprintln_int (h + 2)\n", "2", ["関数 `h` に渡す値が 1 つ足りません(1 つ受ける関数に、0 つ)"]),
 "途中の行": ("f : k ?\n\tg k\n\tk\n\nprintln_int ((f 1) + 1)\n", "1", ["関数 `g`", "[5 行目]"]),
 "返す所": ("f : k ? g k\nprintln_int ((f 1) + 1)\n", "1", ["警告: leftover-lambda", "`f` の呼びの答えは関数で", "1 つ足りません", "[5 行目]"]),
 "強く結ぶ +": ("s : n ?\n\tn = 0 : 0\n\tn + s (n - 1)\n\ns 3\n", "", ["関数 `s`", "`+ (s …)` と書きます"]),
 "逆の順番": ("5 inc\n", "", ["関数 `inc`", "関数の後ろに書きます"]),
}
for nm, (src, out, has) in SAY.items():
    for m in ([], ["--check-int"]):
        o, w, r = run(P + src, *m); ok(f"言う: {nm} {m}", o == out and len(w) == 1 and all(h in w[0] for h in has), (o, r.stderr))
QUIET = {
 "足りる": ("println_int (g 1 2)\n", "3"), "足りない関数に名前を付けて使う": ("h : g 1\nprintln_int (h 2)\n", "3"), "括って続ける": ("println_int ((g 1) 2)\n", "3"),
 "合成": ("println_int ((inc g 1 2) + 0)\n", "4"), "器が口を埋める": ("println_int (g [1 2])\nxs : 3 4\nprintln_int (g xs)\n", "3\n7"), "撒く": ("f : [~xs] ? g xs\nprintln_int (f 1 2)\n", "3"),
 "`$` で渡す": ("f : h ? (@h) 1\nprintln_int (f $inc)\n", "2"), "`$` で返す": ("f : k ? $[g k]\nprintln_int (@(f 1) 2)\n", "3"), "多い": ("println_int ((g 1 2 3) ' 0)\n", "3"),
 "既定値": ("f :\n\t\tx\n\t\ty : 1\n\t? x + y\n\nprintln_int ((f 1) + 0)\n", "2"), "隠した名前": ("f : g ? g + 1\nprintln_int (f 1)\n", "2"), "点なし": ("println_int ([+ 1] 5)\n", "6"),
}
for nm, (src, out) in QUIET.items():
    o, w, r = run(P + src); ok(f"言わない: {nm}", o == out and not w, (o, r.stderr))
o, w, r = run(P + "rd : p ? @p\nprintln_int ((g (rd 0x20000) 2) + 5)\n"); ok("言わない: 読み取りが `!_` で、走らせて初めて足りなくなる", not w, (o, r.stderr))
o, w, r = run(P + "println_int ((g 1) + 5)\n", "--asm"); ok("コンパイラも言う", r.returncode == 0 and len(w) == 1 and "`g`" in w[0], r.stderr)
o, w, r = run(P + "tick : z ? (g 1) + z\n", "--display=null", "--frames=1", prog="sign_console.py"); ok("ゲーム機", len(w) == 1, r.stdout + r.stderr)
o, w, r = run(None, inp="g : a b ? a + b\ng 1\n(g 1) + 2\n"); ok("REPL: 行の答えの関数は見えるので言わず、計算の中なら言う", len(w) == 1 and "<fn/1>" not in w[0], r.stdout + r.stderr)
S.STRICT_GATES = True; S.DVS[0] = True; n, over = 0, []
for f in sorted(glob.glob(os.path.join(HERE, "**", "*.sn"), recursive=True)):
    for d in (S.WARNINGS, S.WARN_LINES, S.WARN_MORE, S.STATIC_NOTES): d.clear()
    S.IMPORT_STACK[:] = [f]; S.CURFILE[0] = f
    try: nodes = S.parse_source(open(f, encoding="utf-8").read())
    except Exception: continue
    S.static_short(nodes, S.Env()); n += 1; over += [(os.path.relpath(f, HERE), m[:60]) for _, m in S.STATIC_NOTES]
ok(f"載せている源 {n} 本で余計に出ない", n > 100 and not over, over)
print("全部通った" if not bad else f"{bad} 件 NG"); sys.exit(bool(bad))
