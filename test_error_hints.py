#!/usr/bin/env python3
"""ほかの言語の書き方で止まった時の `→ 案内:`【実装】。エラーの文は変えない。案内に書いた Sign の形が、そのとおり動く事も確かめる。"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); D = tempfile.mkdtemp(); bad = 0
import sign_interp as S
def run(src, *a, prog="sign.py", repl=False):
    open(os.path.join(D, "t.sn"), "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, os.path.join(HERE, prog), *a] + ([] if repl else ["t.sn"]), cwd=D, capture_output=True, text=True, input=src if repl else "", timeout=60)
    return " ".join(r.stdout.split()), r.stderr, r
def ok(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name + ("" if c else "\n" + str(why)[:900])); bad += not c
TAB, STR, COM, FUN, VAR = "空白でなくタブ", "文字列は ` で囲みます", "コメントは、行をまるごと", "関数は `f : x ? x + 1`", "後から変えられません"
HINT = [("x : \"a\"\n", STR), ("x : 'a'\n", STR), ("p : [\n\ta : 1\n]\np.a\n", "欄は `'`"), ("x : 5 # これは五\n", COM), ("# comment\n", COM), ("x : 5 // five\n", COM), ("x : 5 -- five\n", COM), ("/* a */\n", COM),
 ("f : x ?\n    x > 0 : 1\n    0\n", TAB), ("f : x ?\n\tx > 9 : 1\n  x > 0 : 2\n\t0\n", TAB), ("p :\n  a : 1\n  b : 2\n", TAB), ("2 ** 3\n", "べきは `^`"), ("hi : ? 7\n", "引数の無い関数"), ("x : 1\nx += 1\n", VAR), ("x++\n", VAR),
 ("x : 1; y : 2\n", "`;` は要りません"), ("x : 5\ny : x > 3 ? 1 : 0\n", "1 行で選ぶなら"), ("f = (x) => x + 1\n", FUN), ("def f(x):\n\treturn x\n", FUN), ("x := 5\n", "名前を付けるのは `:`"), ("3 <> 4\n", "`!=`"), ("x : `abc\n", "閉じの ` がありません"),
 ("x : 1 + 2)\n", "閉じる括弧が 1 つ多い"), ("while x < 3 :\n\tx\n", "自分を呼ぶ関数"), ("for i in 1 ~ 3 :\n\ti\n", "自分を呼ぶ関数"), ("if x > 3 : 1\n", "関数の本体の枝"), ("x : 5\u3000+ 3\n", "全角の空白"), ("x\uff1a5\n", "半角の `:`"), ("f(x) : x + 1\n", FUN), ("p : [a : 1, b : 2]\n", "1 行に 1 つずつタブ"), ("x : 1 , 2 ,\n", "最後の `,`")]
for src, has in HINT:
    o, e, r = run(src); ok("案内: " + repr(src)[1:40], r.returncode == 1 and e.count("→ 案内:") == 1 and has in e and "エラー: t.sn:" in e, e)
NONE = ["x : (1 + 2\n", "x : 3 +\n", "f : 5 ? 1\n", "x : `a \"b\" // c` +\n", "x : 5 +\n\t* 3\n", "表 : k ? [* k,] [1 ~ 9]\n"]
for src in NONE: o, e, r = run(src); ok("案内なし: " + repr(src)[1:40], r.returncode == 1 and "案内" not in e, e)
P = "`std.sn`@~\n"
for src, out in [("`これはコメント`\nx : 5\nprintln_int x\n", "5"), ("println `hello`\n", "hello"), ("println_int (2 ^ 3)\n", "8"), ("hi : z ? 7\nprintln_int (hi 0)\n", "7"), ("x : 5\nprintln_int (((x > 3) & 1) | 0)\nprintln_int (((x > 9) & 1) | 0)\n", "1 0"), ("println_int (3 != 4)\n", "3"),
                 ("w : x ?\n\tx < 3 : w (x + 1)\n\tx\n\nprintln_int (w 0)\n", "3"), ("f : x ? x + 1\nprintln_int (f 1)\n", "2"), ("p : [\n\ta : 1\n\tb : 2\n]\nprintln_int (p ' b)\n", "2")]:
    o, e, r = run(P + src); ok("案内の形が動く: " + repr(src)[1:40], o == out and not e, (o, e))
o, e, r = run(P + "f : x ?\n  x * 2\n  x + 1\n\nprintln_int (f 5)\n"); ok("空白の 2 行は、黙って 1 行につながらない", "space-indent" in e and "[3 行目]" in e, (o, e))
o, e, r = run(P + "f : x ?\n  x + 1\n\nprintln_int (f 5)\nx : 1 +\n  2\nprintln_int x\n"); ok("答えが変わらない続きの行では言わない", o == "6 3" and not e, (o, e))
o, e, r = run("x = 5\nx\n"); ok("行の頭の =", "`=` は比べです" in e, e)
o, e, r = run("x : 5 # five\n"); ok("# の後ろの言葉", COM in e, e)
o, e, r = run("x : \"a\"\n", "--asm"); ok("コンパイラ", r.returncode == 1 and STR in e, e)
o, e, r = run("x : \"a\"\n", "--strict"); ok("--strict", r.returncode == 1 and STR in e, e)
o, e, r = run("2 ** 3\n", repl=True); ok("REPL", "べきは `^`" in o, o)
o, e, r = run("tick : z ? 2 ** 3\n", "--display=null", "--frames=1", prog="sign_console.py"); ok("ゲーム機", "べきは `^`" in o + e, (o, e))
import glob
over = [f for f in glob.glob(os.path.join(HERE, "**", "*.sn"), recursive=True) if S.space_indent(open(f, encoding="utf-8").read().split("\n"))]; ok("載せている源で space-indent が余計に出ない", not over, over)
print("全部通った" if not bad else f"{bad} 件 NG"); sys.exit(bool(bad))
