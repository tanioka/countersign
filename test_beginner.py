#!/usr/bin/env python3
"""初めての人が書きそうな間違いを、既定のモードで走らせる。答えが思った物と違う時に、黙っていない事(知らせの文は【実装】)。"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
def run(src, *a, prog="sign.py"):
    open(os.path.join(D, "t.sn"), "w", encoding="utf-8").write("`std.sn`@~\n" + src)
    r = subprocess.run([sys.executable, os.path.join(HERE, prog), *a, "t.sn"], cwd=D, capture_output=True, text=True, input="", timeout=60)
    return " ".join(r.stdout.split()), r.stderr, r
def ok(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name + ("" if c else "\n" + str(why)[:900])); bad += not c
SAY = [                                          # 名前, 源, 出力, stderr にある言葉
 ("局所の変数のつもり", "f : x ?\n\ty : x + 1\n\ty * 2\n\nprintln_int (f 5)\n", "2", ["loose-reading", "本体の `:` の行は名前を定義しません", "もう 1 つの関数の仮引数で受けます", "名前 `y`"]),
 ("else", "f : x ?\n\tx > 0 : 1\n\telse : 2\n\nprintln_int (f -5)\n", "", ["loose-reading", "名前 `else`", "最後の行に書きます"]),
 ("return", "f : x ?\n\treturn x + 1\n\nprintln_int (f 5)\n", "6", ["`return` は要りません"]),
 ("true", "f : b ?\n\tb : 1\n\t0\n\nprintln_int (f true)\n", "", ["真偽の値はありません"]),
 ("hi()", "hi : z ? println_int 7\nhi()\n", "", ["loose-reading", "empty-written"]),
 ("文字列の +", "println `ab` + `cd`\n", "", ["container-arith", "空白で並べます"]),
 ("並びの +", "println_int_list ([1 2] + [3 4])\n", "", ["container-arith", "`[1 2]~ [3 4]~`"]),
 ("条件の !", "f : x ?\n\t!(x > 3) : 1\n\t0\n\nprintln_int (f 1)\n", "0", ["leftover-lambda", "この枝は選ばれません"]),
 ("並びを変数で引く", "xs : 10 20 30\ni : 1\nprintln_int ((xs ' i) + 0)\n", "0", ["field-undefined", "`(i)` と括ります"]),
 ("関数を返す関数", "add : x ? y ? x + y\nprintln_int (add 1 2)\n", "2", ["bare-function-return", "`x y ? …`"]),
 ("関数を値のつもりで渡す", "ap : h x ? @h x\ninc : x ? x + 1\nprintln_int (ap inc 5)\n", "", ["`$inc` と書き"]),
 ("f 1 + f 2", "f : x ? x + 1\nprintln_int (f 1 + f 2)\n", "2", ["`+ (f …)` と書きます"]),
 ("文字列を裸の仮引数へ", "f : s ?\n\ts = `ab` : 1\n\t0\n\nprintln_int ((f `ab`) + 0)\n", "", ["string-spread", "`[~s]`"]),
 ("str_len に文字列", "println_int ((str_len `abc`) + 0)\n", "", ["string-spread", "||`abc`||", "str_put"]),
 ("str_eq に文字列", "println_int ((str_eq `abc` `abc`) + 0)\n", None, ["string-spread", "`=` で比べられます"]),
 ("既定値の口が開いた呼び出しを渡す", "f :\n\t\tx\n\t\ty : x + 1\n\t? y * 2\n\nprintln_int (f 5)\n", "", ["leftover-lambda", "R124", "`(f …) + 0`"]),
 ("枝の : の書き忘れ", "f : x ?\n\tx > 0 1\n\t2\n\nprintln_int (f 5)\n", "", ["branch-colon", "[3 行目]", "`x > [0 1]`"]),      # 比較演算は段 11(2026-12-30 から既定): `x > [0 1]` は成り立たず、関数は `!_` で終わる
 ("枝の : の書き忘れ(&)", "f : x ?\n\tx > 0 & x < 9 1\n\t2\n\nprintln_int (f 5)\n", "", ["branch-colon"]),
 ("枝の : の書き忘れ(前の読み)", "f : x ?\n\tx > 0 1\n\t2\n\nprintln_int (f 5)\n", "2", ["branch-colon", "次の行へ進みます"], ["--compare-high"]),
 ("小数を println_int", "r : 2.5\nprintln_int (r * 2)\n", "", ["not-an-int", "`println_float`"]),
 ("小数を int_to_str", "r : 2.5\nprintln (`r = ` (int_to_str r))\n", "r =", ["not-an-int", "`println_float`"]),
 ("0 除算", "println_int ((1 / 0) + 5)\n", "5", ["zero-division"]),
]
for nm, src, out, has, *fl in SAY:
    o, e, r = run(src, *(fl[0] if fl else ())); ok("言う: " + nm, (out is None or o == out) and r.returncode == 0 and all(h in e for h in has), (o, e))
TIPS = [                                         # 案内した書き方は、そのとおり動く
 ("もう 1 つの関数で受ける", "f : x ? f2 (x + 1)\nf2 : y ? y * 2\nprintln_int (f 5)\n", "12"), ("既定値の口を計算で閉じる", "f :\n\t\tx\n\t\ty : x + 1\n\t? y * 2\n\nprintln_int ((f 5) + 0)\n", "12"), ("呼ぶだけの関数を挟む", "f :\n\t\tx\n\t\ty : x + 1\n\t? y * 2\n\ng : x ? f x\nprintln_int (g 5)\n", "12"), ("空白でつなぐ", "println (`ab` `cd`)\n", "abcd"), ("並びをつなぐ", "println_int_list ([1 2]~ [3 4]~)\n", "[1 2 3 4]"),
 ("要素ごとに足す", "println_int_list ([+ 1,] [1 2])\n", "[2 3]"), ("比べだけの行は、そこで終わる条件", "f : x ?\n\tx > 0\n\tx + 1\n\nprintln_int (f 5)\nprintln_int ((f -5) + 0)\n", "6 0"),
 ("小数を出す", "println_float 1.5\nprintln_float (0.1 + 0.2)\n", "1.5 0.3"), ("逆の比べ", "f : x ?\n\tx <= 3 : 1\n\t0\n\nprintln_int (f 1)\n", "1"), ("括った鍵", "xs : 10 20 30\ni : 1\nprintln_int (xs ' (i))\n", "20"),
 ("仮引数を並べる", "add : x y ? x + y\nprintln_int (add 1 2)\n", "3"), ("`$` で渡す", "ap : h x ? @h x\ninc : x ? x + 1\nprintln_int (ap $inc 5)\n", "6"), ("呼び出しを括る", "f : x ? x + 1\nprintln_int ((f 1) + (f 2))\n", "5"),
 ("[~s] で受ける", "f : [~s] ?\n\ts = `ab` : 1\n\t0\n\nprintln_int (f `ab`)\n", "1"), ("文字の数", "println_int ||`abc`||\n", "3"), ("メモリの文字列", "str_put 0x500000 `abc`\nprintln_int (str_len 0x500000)\n", "3"),
 ("数を文字列にする", "fz : n ? (n % 3 = 0 & `Fizz`) (n % 5 = 0 & `Buzz`) | (int_to_str n)\nprintln (fz 7)\nprintln (fz 9)\nprintln (fz 15)\n", "7 Fizz FizzBuzz"),
 ("小数のベクトルの +", "v : [1.0 2.0 3.0 4.0]\nw : v + v\nprintln_int (((w ' 0) = 2.0) & 7)\n", "7"), ("最後の行が既定", "f : x ?\n\tx > 0 : 1\n\t2\n\nprintln_int (f -5)\n", "2"),
]
for nm, src, out in TIPS:
    o, e, r = run(src); ok("案内どおり: " + nm, o == out and not e, (o, e))
for f, n in [("str_len", 1), ("str_cat", 2), ("str_cmp", 2), ("str_eq", 2), ("str_chr", 2), ("str_find", 2), ("str_starts", 2), ("str_ends", 2), ("str_upper", 1), ("str_lower", 1), ("str_trim", 1), ("str_reverse", 1), ("str_split", 4), ("file_size", 1), ("print_mem", 1)]:
    bad_ = []
    for v in ("`abc`", "5", "0x700000"):           # 文字列・数・何も置いていない番地
        try: run(" ".join([f, v] + ["1"] * (n - 1)) + "\n")
        except subprocess.TimeoutExpired: bad_.append(v)
    ok(f"{f}: 違う物を渡しても止まる", not bad_, bad_)
for f, n in [("arr_sum", 2), ("arr_find", 3), ("arr_count", 3), ("arr_sorted", 2), ("ia_sum", 2)]:
    try: run(" ".join([f, "`abc`"] + ["1"] * (n - 1)) + "\n"); ok(f"{f}: 文字列を渡しても止まる", True)
    except subprocess.TimeoutExpired: ok(f"{f}: 文字列を渡しても止まる", False)
o, e, r = run("f : x ?\n\tx > 9 : 1\n\tx < 0 5\n\t2\n"); ok("ほかに枝がある時は、エラーに案内が付く", "body-bare-row-between" in e and "枝の `:` がありません" in e, e)
FL = [("1.5", "1.5"), ("2.0", "2.0"), ("3", "3.0"), ("(0 - 0.25)", "-0.25"), ("(0.1 + 0.2)", "0.3"), ("100.0", "100.0"), ("1234567.891", "1234567.891"), ("0.05", "0.05"), ("0.000001", "0.000001"), ("0.0000001", "0.0"), ("9.9999999", "10.0"), ("1.030405", "1.030405"), ("999999999999999.0", "999999999999999.0"), ("0.0", "0.0")]
src = "".join(f"println_float {a}\n" for a, _ in FL) + "println_float 1000000000000000.0\nprintln_float `ab`\n"; want = " ".join(b for _, b in FL)
for m in ([], ["--strict"]): o, e, r = run(src, *m); ok(f"println_float {m}", o == want, (o, e[-300:]))
o, e, r = run(src.replace("println_float `ab`\n", ""), "--asm"); open(os.path.join(D, "t.s"), "w").write(o if False else r.stdout)
q = subprocess.run([sys.executable, os.path.join(HERE, "a64emu.py"), os.path.join(D, "t.s")], capture_output=True, text=True, timeout=120).stdout
ok("println_float: コンパイラも同じ", "out=b'" + want.replace(" ", "\\n") + "\\n'" in q, (q[:400], e))
o, e, r = run("f : x ?\n\ty : x + 1\n\ty * 2\n\nprintln_int (f 5)\n", "--asm"); ok("コンパイラも理由を言う", r.returncode == 0 and "loose-reading" in e, e)
o, e, r = run("f : x ? (1 2\n"); ok("どちらの読みでも断る源は、エラーだけ", r.returncode != 0 and "loose-reading" not in e, e)
print("全部通った" if not bad else f"{bad} 件 NG"); sys.exit(bool(bad))
