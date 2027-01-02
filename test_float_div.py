#!/usr/bin/env python3
"""test_float_div.py — --float-div: プレフィックスの無い整数どうしの `/` の答えを f64 にする読み(NumPy の形。docs/designer_questions.md N49)。
既定(alpha1 の V5: 0 へ切り捨て)は変えない。番地・UInt・文字・器の `/`、`%`、`~/`、std.sn の中の `/` も変えない。コンパイラは、まだ断る。
使い方: python3 test_float_div.py"""
import os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); P = os.path.join(D, "t.sn"); n = bad = 0
def run(src, *fl, **env):
    open(P, "w", encoding="utf-8").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *fl, P], capture_output=True, text=True, env=dict(os.environ, SIGN_SHOW_LAST="1", **env))
    return r.returncode, r.stdout.strip(), r.stderr
def check(name, got, want):
    global n, bad; n += 1
    if got != want: bad += 1; print("NG  %s: %r のはずが %r" % (name, want, got))
CASES = [      # (源, 既定, --float-div)
    ("7 / 2", "3", "3.5"), ("6 / 2", "3", "3.0"), ("-7 / 2", "-3", "-3.5"), ("7 / (0 - 2)", "-3", "-3.5"), ("1 / 0", "!_", "!_"), ("7 % 2", "1", "1"),
    ("(3 < 2) / 2", "2", "2"), ("7 / (3 < 2)", "7", "7"), ("(6 / 2) == 3", "3", "3.0"), ("9007199254740993 + 1", "9007199254740994", "9007199254740994"),
    ("123456789 * 987654321", "121932631112635269", "121932631112635269"), ("7.0 / 2", "3.5", "3.5"),
    ("0r7 / 0r2", "0r3", "0r3"), ("0r7 / 2", "0r3", "0r3"), ("7 / 0r2", "3", "3"), ("[1 2 3 4] / 2", "[[1 2] [3 4]]", "[[1 2] [3 4]]"), ("7 ~/ 2 ~ 1", "[7 3 1]", "[7 3 1]"),
    ("[/ 2,] 1 2 3", "[0 1 1]", "[0.5 1.0 1.5]"), ("[/] 100 5 2", "10", "10.0"), ("xs : 5 6 7 8\nxs ' (3 / 2)", "6", "7"),      # 番号に来た小数は四捨五入(type_system.md §4.1)
    ("half : x ? x / 2\nhalf 7", "3", "3.5"), ("s : n a ? (n = 0 & a) | (s (n - 1) (a + n / 2))\ns 5000 0", "6250000", "6251250.0"),
    ("`std.sn`@~\nfdiv 7 2", "3", "3"), ("`std.sn`@~\nfdiv (0 - 7) 2", "-4", "-4"), ("`std.sn`@~\nisqrt 1000", "31", "31"), ("`std.sn`@~\nlcm 4 6", "12", "12"),      # std.sn の中は切り捨てのまま
    ("`std.sn`@~\nprintln_int 9876543210\nprintln_int (0 - 907)\n7 / 2", "9876543210\n-907\n3", "9876543210\n-907\n3.5"),
]
for src, old, new in CASES:
    for fl in ([], ["--check-int"]):
        check("%r %s" % (src, fl), run(src, *fl)[1], old); check("%r --float-div %s" % (src, fl), run(src, "--float-div", *fl)[1], new)
    check("%r 速い道なし" % src, run(src, "--float-div", SIGN_NO_PURE="1")[1], new)
check("桁無しの Int", run("(10 ^ 400) / (10 ^ 399)", "--float-div")[1], "10.0"); check("f64 に入らない商", run("(10 ^ 400) / 2", "--float-div")[1], "inf")
r = random.Random(313); q = []                       # 乱数: それぞれを f64 に直してから割った答え(NumPy の int64 の `/` と同じ)
for _ in range(300):
    a, b = (r.choice([r.randrange(-50, 51), r.randrange(-2 ** 62, 2 ** 62)]) for _ in "ab"); b = b or 7; q.append((a, b))
import sign_interp as S
S.FLOAT_DIV[0] = True
for a, b in q: n += 1; v = S.arith("/", a, b); ok = type(v) is float and v == float(a) / float(b); bad += not ok; ok or print("NG  %d / %d: %r" % (a, b, v))
S.FLOAT_DIV[0] = False
for a, b in q: n += 1; v = S.arith("/", a, b); ok = type(v) is int and v == (abs(a) // abs(b)) * (1 if (a < 0) == (b < 0) else -1); bad += not ok; ok or print("NG  既定 %d / %d: %r" % (a, b, v))
rc, out, err = run("7 / 2", "--asm", "--float-div"); check("コンパイラは断る", (rc, out, "まだインタープリタだけ" in err), (1, "", True))
print("%d 件" % n); print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
