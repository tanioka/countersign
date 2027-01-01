"""既定値の口(仕様 coproduct_spec R107・R124・R139、value_spec V2・V3)。
- 既定値が計算の `!_` になる時も、本体は走る(その仮引数は `!_`)。`f : x, p : (x > 100) ? x + 1` の `f 5` は 6。
- 既定値の口だけが開いた適用 `(f 5)` は、並びの項では関数のまま: 後ろに値が続けばその口に入り(`1 (f 5) 2` は `1 (f 5 2)`)、関数の後ろなら合成(`g (f 5) 2` は `f 5 (g 2)`、`g (f 5)` は g の口が開いたままで `!_`)。
  並びの終わり・残る `,` の因子・行の根・本体の返す所では既定値で埋める。
- 根に書いても、関数の本体・枝の値に書いても、同じ値。
使い方: python3 test_default_slots.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import emu_cpu, sign_asm, sign_interp
def F(ps, body, n="f"): return n + " :\n" + "".join("\t\t%s\n" % p for p in ps) + "\t? " + body + "\n\n"
M = "0x10000 # 5\n0x10008 # 0\n"; a, z = "(@0x10000)", "(@0x10008)"; NO = True      # NO: コンパイラはまだ断ってよい
V = ["x", "p : (x > 100)"]; f1 = F(["x", "p : 3"], "x * 10 + p"); f2 = F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q"); gd = F(["x", "p : 7"], "x + p", "gd")
G = "g : x ? x + 1\ng2 : x y ? x * 1000 + y\n"; H = "hd : [x ~xs] ? x\nsm : [~xs] ? [+] xs\ntl : a [x ~xs] ? xs\ncb : [b c] a ? a * 100 + b * 10 + c\nh3 : a b c ? a * 100 + b * 10 + c\nvk : 1 2\n"
CASES = [      # (源, 答え[, 断ってよいか])
    # 既定値が実行時に `!_`
    (M + F(V, "x + 1") + f"f {a}", "6"), (M + F(V, "x + p") + f"f {a}", "5"), (M + F(V, "p | 9") + f"f {a}", "9"), (M + F(V, "p") + f"f {a}", "!_"), (M + F(V, "x , p") + f"f {a}", "5"), (M + F(V, "||p||") + f"f {a}", "0"),
    (M + F(["x", "p : (x > 3)"], "x + p") + f"f {a}", "10"), (M + F(["x", "p : 100 / x"], "[x (p | 9)]") + f"f {z}", "[0, 9]"), (M + F(["x", "p : 100 / x"], "[x (p | 9)]") + f"f {a}", "[5, 20]"),
    (M + F(V + ["q : 3"], "x + q") + f"f {a}", "8"), (M + F(V + ["q : p + 3"], "x + q") + f"f {a}", "8"), (M + F(V + ["q : (x < 3)"], "[x (p | 10) (q | 20)]") + f"f {a}", "[5, 10, 20]"),
    (M + F(V, "x + 1") + f"(f {a}) + 10", "16"), (M + "g : x ? x > 100\n" + F(["x", "p : g x"], "x + 1") + f"f {a}", "6"), (M + "vs : 10 20 30\n" + F(["x", "p : vs ' x~"], "p | 4") + f"f {a}", "4"),
    (M + F(["n", "p : (n > 2)"], "(n > 0) & ((p | 100) + (f (n - 1))) | 0") + f"f {a}", "212"), (F(["x", "p : x + 1"], "x * p") + "f 9223372036854775807", "9223372036854775807"),
    # 実引数も既定値も `!_`・あふれた実引数は既定値
    (M + F(V, "[x (p | 9)]") + f"f {a} ({a} > 100)", "[5, 9]"), (M + F(V, "[x (p | 9)]") + f"f {a} ({a} > 1)", "[5, 5]"), (M + F(V + ["q : 3"], "x + (p | 10) + q") + f"f {a} (3 < 2) 7", "22"),
    (M + f1 + f"f 1 ({a} * 9223372036854775807)", "13"), (f2 + "f 5 nope 2", "532"), (f2 + "f nope 5 2", "524"),
    # 口の残る適用を項に置いた並び
    (M + f1 + f"1 (f {a}) 2", "[1, 52]"), (f1 + "1 (f 5) 2 3", "[1, 52, 3]"), (f2 + "1 (f 5) 2 3 4", "[1, 523, 4]"), (f2 + "1 (f 5 2) 3", "[1, 523]"), (f1 + "[1 (f 5)]", "[1, 53]"), (f1 + "||1 (f 5) 2||", "2"), (f1 + "(1 (f 5) 2) ' 1", "52"),
    (f1 + "1 (f 5) (3 < 2) 2", "[1, 53, 2]"), (f1 + "k : f 5\n1 k 2", "[1, 52]"), (f1 + "k : f 5\nk 2", "52"), (f1 + "k : f 5\nk + 1", "54"), (f1 + "k : f 5\nk , 1", "[53, 1]"),
    # `,` の因子(2 つ以上残れば既定値で埋める)
    (f1 + "2 , (f 6)", "[2, 63]"), (f1 + "2 , (f 6) , (f 7)", "[2, 63, 73]"), (M + f1 + f"(f 6) , (f {a})", "[63, 53]"), (f1 + "(f 6) , (3 < 2)", "63"), (f1 + "((f 5) , 2) ' 0", "53"),
    # `,` の因子の呼びは、実引数が消えて口が開いても、隣の項を取らない(並びの途中に積を積む時も)
    (f1 + "u : x ? 7 ((f (x > 5)) , 2)\nu 1", "[7, 2]"), (f1 + "u : x ? 7 (2 , (f (x > 5))) 4\nu 1", "[7, 2, 4]"), (f1 + "u : x ? 7 ((f (x > 0)) , 2)\nu 1", "[7, 13, 2]"), (M + f1 + "ad : a b ? a * 10 + b\nu : x ? ad (75 2) (x , (f (x > 5)) , 2)\nu 1", "[752, 1, 2]"),
    # 関数の実引数に置けば合成(左の関数から実行する)
    (f1 + G + "g (f 5)", "!_"), (M + f1 + G + f"g (f {a})", "!_"), (f1 + G + "g (f 5) 2", "53"), (f1 + G + "g2 1 (f 5)", "!_"), (f1 + G + "g2 (f 5) 1 2", "1052"), (f1 + G + "k : f 5\ng k", "!_"), (f1 + G + "g ((f 5) + 0)", "54"), (f1 + G + "g ((f 5) | 0)", "54"),
    (f1 + gd + "gd 1 (f 5)", "58"), (f1 + gd + "gd (f 5) 7", "64"), (f1 + gd + "gd (f 5)", "!_"), (f1 + G + "(g (f 5)) | 9", "9"), (f1 + G + "(g (f 5)) , 2", "2"),
    # 値の頭の後ろに積む項も、後ろの項を取る
    (M + G + f"g {a} 7 (g2 1) 5", "[6, 7, 1005]"), (M + "g : x ? x + 1\nm : a b c ? a + b + c\nf : x ? (g (x > 5)) x 7 (m __ 1 2) 5\nf 3", "[4, 7, 8]"),
    # 添字を置いたレジスタを、器を組む間の呼びが壊していた
    ("g : x ? x + 1\nh : x ? ((g x) , 2) ' 0\nh 5", "6"), (M + G + f"((g {a}) , 2) ' 1", "2"),
    # 既定値の口だけが開いた適用を、残りを受ける口へ渡す並び(合成)・器の `,` の辺(埋まる)・演算の辺(埋まる)に置く
    (f1 + H + "hd 5 (f 1)", "15"), (f1 + H + "hd 5 (f 1 2)", "5"), (f1 + H + "hd vk (f 1)", "11"), (f1 + H + "sm 5 6 (f 1)", "21"), (f1 + H + "sm 5 (f 1) 6", "21"), (f1 + H + "sm (5 , (f 1) , 6)", "24"), (f1 + H + "tl 5 6 7 (f 1)", "!_"),
    (f1 + H + "u : x ? cb 5 [5 , (f x) , x]\nu 3", "[550, 33, 3]"), (f1 + H + "u : x ? tl ((x + 2) , x , (f 7)) vk\nu 7", "[73, 1, 2]"), (f1 + H + "w : f 5\nu : x ? x , w\nu 4", "[4, 53]"), (f1 + H + "w : (f 5) , (3 < 2)\nw 7", "[53, 7]"),
    (f1 + H + "u : x ? cb 1 (2 , (f (1 > 1)) , x)\nu 7", "[210, 7]"), (f1 + H + "w : f 6\nh3 1 (f 5) 2 (w = 5)", "!_", NO), (f1 + H + "h3 1 (f 5) 2 3", "173", NO),
    (M + f1 + G + f"u : x ? 1 (1 < (f x)) (g ({a} , 9))\nu 5", "[1, 1, 6, 9]"), (f1 + "mk : n ? n , (n + 1)\nf 1 ((mk 1) << 2)", "13", NO), (f1 + "u : x ? f x (2 - (x , 2)) x 6\nu 4", "[43, 4, 6]", NO), (M + f1 + "vk : 1 2\nf 7 ((3 < 2) , 5)", "75"),
    # 走らせる時に決まる値の並びの終わりに残った、口の開いた適用は、既定値で埋まる。後ろの項が足りなければ、取れるだけ取って、残りは既定値
    (M + f1 + "u : x ? 1 (f x)\nu (@0x10000)", "[1, 53]"), (M + f1 + "u : x ? ||1 (f x)||\nu (@0x10000)", "2"), (M + f1 + "u : x ? (1 (f x)) ' 1\nu (@0x10000)", "53"), (M + f1 + "u : x ? 1 (1 (f x)) 3\nu (@0x10000)", "[1, 1, 53, 3]"), (M + f1 + "u : x ? (1 (f x)) | 9\nu (@0x10000)", "[1, 53]"), (M + f1 + "vs : 7 8\nu : x ? vs (f x)\nu (@0x10000)", "[7, 8, 53]"),
    (M + f2 + "u : x ? 1 (f x) 2\nu (@0x10000)", "[1, 524]"), (M + f2 + "u : x ? (f x) 2\nu (@0x10000)", "524"), (M + f2 + "u : x ? 1 (f x) (x + 1)\nu (@0x10000)", "[1, 564]"), (M + f2 + G + "u : x ? 1 (f (g x))\nu (@0x10000)", "[1, 634]"), (M + f1 + G + "u : x ? 1 (f x) (g x)\nu (@0x10000)", "[1, 56]"), (M + f1 + "u : x ?\n\tx > 3 : 1 (f x)\n\t2 (f 3)\n\nu (@0x10000)", "[1, 53]"),
    (M + f2 + "u : x ? 1 ((f x) 2) 3\nu (@0x10000)", "[1, 523]"), (M + f1 + "u : x ? 1 ((x > 9) (f x)) 2\nu (@0x10000)", "[1, 52]", NO), (M + f1 + "u : x ? 1 ((x > 3) (f x)) 2\nu (@0x10000)", "[1, 5, 53, 2]", NO), (M + f1 + H + "u : x ? hd (x (f 1))\nu (@0x10000)", "5"), (M + f1 + H + "u : x ? hd x (f 1)\nu (@0x10000)", "15"),      # 中の並びに値が残らなければ、開いた口は外の項を取る
    # 既定値が、呼びを渡した仮引数を使う(呼びは 1 度だけ)。溢れた実引数も既定値
    (M + F(["x", "p : x"], "x * 10 + p") + G + "u : x ? f (g x)\nu (@0x10000)", "66"), (M + F(["x", "p : x"], "p") + G + "u : x ? (f (g x)) + 1\nu (@0x10000)", "7"), (M + F(["x", "p : x", "q : p"], "x * 100 + p * 10 + q") + G + "u : x ? 1 (f (g x)) 2\nu (@0x10000)", "[1, 622]"),
    (M + F(["x", "p : x + 1"], "x * 10 + p") + G + "h : x ? x * 4611686018427387904\nu : x ? f (g x) (h x)\nu (@0x10000)", "67"), (M + F(["x", "p : x + 1"], "x * 10 + p") + G + "h : x ? x * 4611686018427387904\nu : x ? 1 (f (g x) (h x)) 2\nu (@0x10000)", "[1, 67, 2]"),
    # 括らない `,` の辺の並びは、括った辺と同じ(R121): 口の開いた適用は、辺の中の後ろの項を取る
    (f1 + "(f 5) 2 , 7", "[52, 7]"), (f1 + "((f 5) 2) , 7", "[52, 7]"), (M + f1 + "u : x ? (f x) 2 , (f 3) x\nu (@0x10000)", "[52, 35]"), (f1 + G + "g (f 5) 2 , 7", "[53, 7]"), (f1 + G + "g (f 5) , 7", "7"), (f1 + "1 (f 5) 2 , 7", "[[1, 52], [7]]", NO), (f1 + "(f 5) (f 6) , 7", "[113, 7]", NO), (f1 + "((f 5) (f 6)) , 7", "[113, 7]", NO),
]
SAME = ["1 (f 5) 2", "1 (f 5) 2 3", "(f 5) 2 (f 6) 7", "[1 (f 5) 2]", "[(f 5) 2]", "[1 (f 5)]", "(f 5) , 2", "2 , (f 5)", "(f 5) , (3 < 2)", "1 & (f 5)", "(f 5) & 1", "(f 5) | 1", "g (f 5)", "g (f 5) 2", "g2 1 (f 5)", "g2 (f 5) 1 2", "gd (f 5)", "gd 1 (f 5)", "gd (f 5) 7",
        "g ((f 5) | 0)", "(g (f 5)) , 2", "(g (f 5)) | 9", "1 (g (f 5)) 2", "(f 5) + 1", "(f 5) > 3", "||1 (f 5) 2||"]      # 5 を仮引数に置き換えて、根・本体・枝の値で比べる
D = tempfile.mkdtemp(); fails = 0; refused = 0
def interp(f, *fl): return (subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", *fl, f], capture_output=True, text=True, timeout=60).stdout.strip().split("\n") or [""])[-1]
def comp(f, *fl):
    o, e = io.StringIO(), io.StringIO()
    sign_asm.STRICT[0] = sign_asm.DVS_ASM[0] = sign_interp.STRICT_GATES = False      # 前の呼びの指定を持ち越さない(別の処理で走らせたのと同じ)
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([f, "--no-lint", "--target=linux", *fl])
    if rc: return "断り: " + e.getvalue().strip()[-150:]
    r = emu_cpu.run_asm(o.getvalue(), linux=True); return r[1].strip().split("\n")[0] if r[0] != "trap" else "罠"
def one(i, src, want, no=False):
    global fails, refused
    f = os.path.join(D, "c%s.sn" % i); open(f, "w", encoding="utf-8").write(src + "\n")
    got = {"解釈器": interp(f), "コンパイラ": comp(f), "コンパイラ --strict": comp(f, "--strict"), "コンパイラ --strict --via-sir": comp(f, "--strict", "--via-sir")}
    if want is None: want = got["解釈器"]
    ref = {k for k, v in got.items() if no and v.startswith("断り: ")}; refused += bool(ref)
    bad = {k: v for k, v in got.items() if v != want and k not in ref}
    print("ok  " if not bad else "NG  ", repr(src)[-60:], ("(断り)" if ref else "") if not bad else (want, bad)); fails += bool(bad); return want
for i, c in enumerate(CASES): one(i, *c)
for i, e in enumerate(SAME):
    for j, fx in enumerate((f1, f2)):
        w = one("s%d_%d" % (i, j), fx + G + gd + e, None, NO); b = e.replace("(f 5)", "(f z)")
        one("b%d_%d" % (i, j), fx + G + gd + "h : z ? " + b + "\nh 5", w, NO); one("v%d_%d" % (i, j), fx + G + gd + "h : z ?\n\tz > 0 : " + b + "\n\t(3 < 2)\n\nh 5", w, NO)
print("断った形", refused); print("%d 件 NG" % fails if fails else "全部 ok"); sys.exit(1 if fails else 0)
