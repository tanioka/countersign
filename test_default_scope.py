"""既定値の式と、内側の関数から見える名前(仕様 coproduct_spec R133・value_spec V9)。
既定値の右に見えるのは前の仮引数まで。自分と後ろの仮引数の名前は、外の定義を指す。外に同じ名前の定義があっても、答えは変わらない。
コンパイラは、定義と同じ名前の仮引数を付け替える(`x` → `x_`)。前は既定値の式の `x` を直さず、外の `x` を読んで違う値を黙って出していた。
使い方: python3 test_default_scope.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import emu_cpu, sign_asm, sign_interp
def F(ps, body, n="f"): return n + " :\n" + "".join("\t\t%s\n" % p for p in ps) + "\t? " + body + "\n\n"
CASES = [      # (源, 答え)
    # 前の仮引数。外の x は見えない
    ("x : 7\n" + F(["x", "y : x"], "x + y") + "f 1", "2"),
    ("x : 7\n" + F(["x", "y : x"], "x + y") + "f 1 5", "6"),
    ("x : 7\n" + F(["x", "y : x + 1"], "x + y") + "f 1", "3"),
    ("x : 7\n" + F(["x", "y : -x"], "y") + "f 1", "-1"),
    ("x : 7\n" + F(["x", "y : x , 2"], "y") + "f 1", "[1, 2]"),
    ("x : 7\n" + F(["x", "y : (x > 3) | 0"], "x + y") + "f 1", "1"),
    ("x : 7\nvs : 10 20 30\n" + F(["x", "y : vs ' x~"], "y") + "f 1", "20"),
    ("x : 7\ninc : a ? a + 1\n" + F(["x", "y : inc x"], "x + y") + "f 1", "3"),
    ("x : 1 2 3\n" + F(["x", "y : x"], "x + y") + "f 1", "2"),                     # 外が並び
    ("x : `abc`\n" + F(["x", "y : x"], "x + y") + "f 1", "2"),                     # 外が文字列
    (F(["x", "y : x"], "x + y") + "x : 7\nf 1", "2"),                              # 外の定義が後ろにある
    ("x : 7\n" + F(["x", "y : x"], "x + y") + "g : x ? f (x + 1)\ng 3", "8"),      # 呼ぶ側にも x がある
    ("x : 7\n" + F(["x", "y : x"], "x + y", "g") + F(["x", "y : g x"], "x + y") + "f 1", "3"),
    ("n : 7\n" + F(["n", "acc : n"], "n > 0 & (f (n - 1) (acc + n)) | acc") + "f 4", "14"),
    # 既定値の口を、後ろの既定値が使う
    ("x : 7\ny : 100\n" + F(["x", "y : x", "z : y + x"], "x + y * 10 + z * 100") + "f 1", "211"),
    ("x : 7\ny : 100\n" + F(["x", "y : x", "z : y + x"], "x + y * 10 + z * 100") + "f 1 2", "321"),
    # 自分と後ろの仮引数の名前は、外の定義
    ("y : 100\n" + F(["x", "y : y"], "x + y") + "f 1", "101"),
    ("x : 7\ny : 100\n" + F(["x", "y : y + x"], "x + y") + "f 1", "102"),
    ("z : 100\n" + F(["x", "y : z", "z : 5"], "x + y + z") + "f 1", "106"),
    # 付け替えた名前が、内側の関数の仮引数や欄に当たらない
    ("x : 7\ntw : p y ? @p y\ng : x ? tw $[x_ ? x_ * x] 5\ng 3", "15"),
    ("x : 7\ng : x ? [\n\tx_ : 9\n\tp : x\n]\n(g 1) ' p", "1"),
]
D = tempfile.mkdtemp(); fails = 0
def interp(f, *fl): return (subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *fl, f], capture_output=True, text=True, timeout=60).stdout.strip().split("\n") or [""])[-1]
def comp(f, *fl):
    o, e = io.StringIO(), io.StringIO()
    sign_asm.STRICT[0] = sign_asm.DVS_ASM[0] = sign_interp.STRICT_GATES = False      # 前の呼びの指定を持ち越さない(別の処理で走らせたのと同じ)
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([f, "--no-lint", "--target=linux", *fl])
    if rc: return "断り: " + e.getvalue().strip()[-150:]
    r = emu_cpu.run_asm(o.getvalue(), linux=True); return r[1].strip().split("\n")[-1] if r[0] != "trap" else "罠"
for i, (src, want) in enumerate(CASES):
    f = os.path.join(D, "c%d.sn" % i); open(f, "w", encoding="utf-8").write(src + "\n")
    got = {"解釈器": interp(f), "コンパイラ": comp(f), "コンパイラ --strict": comp(f, "--strict"), "コンパイラ --strict --via-sir": comp(f, "--strict", "--via-sir")}
    bad = {k: v for k, v in got.items() if v != want}
    print("ok  " if not bad else "NG  ", repr(src)[-60:], "" if not bad else (want, bad)); fails += bool(bad)
print("%d 件 NG" % fails if fails else "全部 ok"); sys.exit(1 if fails else 0)
