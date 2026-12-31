#!/usr/bin/env python3
"""test_range_memo.py — 値の範囲の解析(sign_asm.py の range_of・vrange・maybe・row_ranges)が答えを覚えること(_asked・asking)。
 1. 覚えない時(問いごとに数え直す)と、出力・知らせが 1 文字も違わないこと: 手で書いた形、見本、乱数のプログラム
 2. 長い式・枝の多い関数で、尋ね直しが爆発しないこと: 時間でなく、数え直した回数の増え方で見る(機械の速さに左右されないため)
使い方: python3 test_range_memo.py [個数=60] [種=1]"""
import contextlib, io, os, random, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import sign_asm
P = sign_asm.Program; ASKED = P._asked; bad = 0; D = tempfile.mkdtemp(); F = os.path.join(D, "t.sn")
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
n = int(sys.argv[1]) if len(sys.argv) > 1 else 60; r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def asm(path, *fl):
    o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([path, "--target=linux", *fl])
    return rc, o.getvalue(), e.getvalue()
class Forget(dict):                                    # 何も覚えない表
    def get(self, k, d=None): return d
@contextlib.contextmanager
def forgetting():
    """覚えるのをやめる: どの問いも、その場で数える"""
    def plain(self, tag, x, f):
        d = self.__dict__
        if d.get("_ask_memo") is None: d["_ask_memo"] = Forget(); d["_ask_rngs"] = ({}, {})
        return f(x)
    P._asked = plain; old = P.asking
    @contextlib.contextmanager
    def asking(self):
        d = self.__dict__
        if not isinstance(d.get("_ask_memo"), Forget): d["_ask_memo"] = Forget(); d["_ask_rngs"] = ({}, {})
        yield
    P.asking = asking
    try: yield
    finally: P._asked = ASKED; P.asking = old
def same(name, path, *fl, quiet=False):
    a = asm(path, *fl)
    with forgetting(): b = asm(path, *fl)
    if a != b or not quiet: check(name, a == b, open(path, encoding="utf-8").read()[:400])
    return a[0]

# 1. 覚えない時と同じ
FORMS = {"枝の中の同じ式": "f : n ?\n\tn < 0 : n * n + n\n\tn > 100 : n * n + n\n\tn * n + n\n\nf 5\nf 200\n",
         "同じ節を違う範囲で": "f : n k ?\n\tk = 0 : n\n\tn > 3 & n < 9 : (f (n + 1) (k - 1)) + (n - 9223372036854775800)\n\tf (n + 2) (k - 1)\n\nf 1 5\n",
         "一番上の名前": "a : 3 + 4\nb : a * a\nf : n ? n / b + (b / a) * n\n\nf 9\n",
         "関数の答えの範囲": "g : n ?\n\tn > 0 : n % 10\n\t0\n\nh : n ? (g n) * (g (n + 1)) - (g n)\n\nh 7\n",
         "`!_` になる枝": "f : n ?\n\tn > 5 : 1 / (n - 6)\n\tn > 2 : n * 9223372036854775807\n\t(n > 1) | (0 - n)\n\nf 6\nf 3\nf 0\n"}
for k, s in FORMS.items():
    open(F, "w").write(s)
    for fl in ([], ["--no-intmin"], ["--no-range"], ["--branch-fall"]): check("%s %s が出せる" % (k, " ".join(fl)), same("%s %s" % (k, " ".join(fl)), F, *fl) == 0)
for s in ("fib_bench", "lt", "se", "mt", "backoff"): same("見本 " + s, os.path.join(HERE, "samples", s + ".sn"))
def expr(d, vs):
    if d == 0 or r.random() < .15: return r.choice(vs) if r.random() < .6 else str(r.choice([0, 1, 2, 3, 7, 10, 63, 1000, 2**31, 2**62, 2**63 - 1]))
    k = r.random()
    if k < .55: return "(%s %s %s)" % (expr(d - 1, vs), r.choice("+-*"), expr(d - 1, vs))
    if k < .75: return "(%s %s %s)" % (expr(d - 1, vs), r.choice(["/", "%", "&&", "||", "<<", ">>"]), expr(d - 1, vs))
    if k < .83: return "(0 - %s)" % expr(d - 1, vs)
    if k < .9: return "|%s|" % expr(0, vs)
    return "(%s %s %s)" % (cond(d - 1, vs), r.choice("&|"), expr(d - 1, vs))
def cond(d, vs): return "(%s %s %s)" % (expr(min(d, 1), vs), r.choice(["<", "<=", ">", ">=", "=", "!="]), expr(min(d, 1), vs))
def prog():
    s = ""
    for i in range(r.randint(1, 3)):
        vs = ["a", "b"] + ["(f%d %s %s)" % (j, r.choice("ab"), r.choice(["a", "b", "3"])) for j in range(i)]
        s += "f%d : a b ?\n" % i + "".join("\t%s : %s\n" % (cond(1, ["a", "b"])[1:-1], expr(2, vs)) for _ in range(r.randint(0, 4))) + "\t%s\n\n" % expr(3, vs)
    return s + "".join("f%d %d %d\n" % (i, r.randint(0, 99), r.randint(0, 9)) for _ in range(2))
ok_ = 0
for i in range(n):
    open(F, "w").write(prog()); ok_ += same("乱数 %d" % i, F, *r.choice([[], [], ["--no-intmin"], ["--branch-fall"]]), quiet=True) == 0
check("乱数 %d 本のうち、出せた %d 本" % (n, ok_), ok_ * 2 >= n, "出せる物が少なすぎて、確かめになっていない")

# 2. 数え直した回数
cnt = [0]
def work(src):
    olds = {k: getattr(P, k) for k in ("_range_of", "_vrange", "_maybe", "cond_ranges")}; cnt[0] = 0
    def wrap(f):
        def g(self, *a): cnt[0] += 1; return f(self, *a)
        return g
    for k, f in olds.items(): setattr(P, k, wrap(f))
    open(F, "w").write(src)
    try: rc = asm(F, "--no-lint")[0]
    finally:
        for k, f in olds.items(): setattr(P, k, f)
    return cnt[0] if rc == 0 else None
LONG = lambda m: "h : a b ? " + " + ".join("%s * %d" % ("ab"[i % 2], i % 9 + 2) for i in range(m)) + "\n\nh 3 4\n"
ROWS = lambda m: "g : n ?\n" + "".join("\tn = %d : n * %d + %d\n" % (i, i % 9 + 2, i) for i in range(m)) + "\t0\n\ng 3\n"
for nm, g in (("長い式", LONG), ("枝の多い関数", ROWS)):
    a, b = work(g(30)), work(g(120))                       # 大きさ 4 倍: 2 乗なら 16 倍。前は 3 乗を超えていた(式は 100 倍以上)
    check("%s: 大きさ 4 倍で、数える回数は %.1f 倍" % (nm, b / a), b <= a * 20, "%d → %d" % (a, b))
print("失敗 %d" % bad); sys.exit(bool(bad))
