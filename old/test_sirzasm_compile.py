import os
"""Lean の `compileS`(formal/lean/SirZAsm.lean)の命令列が、`sign_asm.py`(--no-peephole --no-opt)の出力と同じ並びか、
乱数の式の木(字面・変数 x y z・`+ - * / %`)で突き合わせる。値域の解析 `nov` は「いつも溢れうる」(偽)にする
(`sign_asm.py` が溢れ無しを示せない式だけを使うので揃う。字面どうしの演算は避ける)。
使い方: SIRZ_LEAN=<lean の実行ファイル> python3 test_sirzasm_compile.py [個数] [種]   (lean が無ければ飛ばす)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"          # 証明は、深さの検査(V10)を除いた命令列について。既定の出力との差が検査の命令だけなことは test_depth.py で見る
import contextlib, io, os, random, re, subprocess, sys, tempfile
import sign_asm as A

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or __import__("shutil").which("lean")
OPS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod"}
VARS = ["x", "y", "z"]
CMPS = {"<": "lt", "<=": "le", ">": "gt", ">=": "ge", "=": "eq"}

def gen(rnd, depth):
    if depth == 0 or rnd.random() < 0.25:
        return ("var", rnd.randrange(3)) if rnd.random() < 0.6 else ("lit", rnd.randrange(0, 10))
    if rnd.random() < 0.15: return ("neg", gen(rnd, depth - 1))
    if rnd.random() < 0.25:
        l, r = gen(rnd, depth - 1), gen(rnd, depth - 1)
        if l[0] == "lit" and r[0] == "lit": l = ("var", rnd.randrange(3))
        return ("cmp", rnd.choice(list(CMPS)), l, r)
    o = rnd.choice(list(OPS))
    l, r = gen(rnd, depth - 1), gen(rnd, depth - 1)
    # 字面どうしは畳み込みや値域の解析で形が変わるので、少なくとも片方に変数を含める
    if l[0] == "lit" and r[0] == "lit": l = ("var", rnd.randrange(3))
    return ("op", o, l, r)

def gen_c(rnd, depth):
    """呼び(`f` は仮引数 2 つ)を葉に含む式。呼びの実引数も呼びを含みうる(字面だけの引数は避ける)。先頭が呼びだと末尾呼びになるので op か cmp で包む。"""
    def leaf(d):
        if d > 0 and rnd.random() < 0.5:
            return ("call", arg(d - 1), arg(d - 1))
        return ("var", rnd.randrange(3)) if rnd.random() < 0.7 else ("lit", rnd.randrange(1, 10))
    def arg(d):
        while True:
            t = ("op", rnd.choice(list(OPS)), leaf(d), leaf(d)) if rnd.random() < 0.6 else leaf(d)
            if t[0] != "lit" and not (t[0] == "op" and t[2][0] == "lit" and t[3][0] == "lit"): return t
    while True:
        l, r = leaf(depth), leaf(depth)
        if "call" not in (l[0], r[0]) or (l[0] == "lit" and r[0] == "lit"): continue
        if rnd.random() < 0.2: return ("cmp", rnd.choice(list(CMPS)), l, r)
        if rnd.random() < 0.15: return ("neg", ("op", rnd.choice(list(OPS)), l, r))
        return ("op", rnd.choice(list(OPS)), l, r)

def src(e):
    if e[0] == "call": return "(f %s %s)" % (src(e[1]), src(e[2]))
    if e[0] == "var": return VARS[e[1]]
    if e[0] == "lit": return str(e[1])
    if e[0] == "neg": return "-%s" % (src(e[1]) if e[1][0] in ("var", "lit") else "(%s)" % src(e[1]))
    return "(%s %s %s)" % (src(e[2]), e[1], src(e[3]))   # op・cmp とも

def lean_term(e):
    if e[0] == "call": return "(E.call2 0 %s %s)" % (lean_term(e[1]), lean_term(e[2]))
    if e[0] == "var": return "(E.var %d)" % e[1]
    if e[0] == "lit": return "(E.lit %d)" % e[1]
    if e[0] == "neg": return "(E.neg %s)" % lean_term(e[1])
    if e[0] == "cmp": return "(E.cmp .%s %s %s)" % (CMPS[e[1]], lean_term(e[2]), lean_term(e[3]))
    return "(E.op .%s %s %s)" % (OPS[e[1]], lean_term(e[2]), lean_term(e[3]))

def gen_cn(rnd, depth):
    if depth == 0 or rnd.random() < 0.4:
        e = gen(rnd, rnd.randrange(1, 3))
        if e[0] == "lit": e = ("var", rnd.randrange(3))
        return ("val", e)
    return (rnd.choice(["and", "or"]), gen_cn(rnd, depth - 1), gen_cn(rnd, depth - 1))

def src_cn(c):
    if c[0] == "val": return src(c[1])
    return "(%s %s %s)" % (src_cn(c[1]), "&" if c[0] == "and" else "|", src_cn(c[2]))

def lean_cn(c):
    if c[0] == "val": return "(Cn.val %s)" % lean_term(c[1])
    return "(Cn.%s %s %s)" % (c[0], lean_cn(c[1]), lean_cn(c[2]))

# 行つきの再帰(2 引数の関数 g。自分を呼ぶ): (Sign の本体, Lean の行)
RCFUNS = [
    # 1 引数(第 3 要素 = 引数の個数)
    ("\t(x > 0) : x * (g (x - 1))\n\t1\n",
     "(Rows.row (Cn.val (E.cmp .gt (E.var 0) (E.lit 0))) (E.op .mul (E.var 0) (E.call1 0 (E.op .sub (E.var 0) (E.lit 1)))) (Rows.dflt (E.lit 1)))", 1),
    ("\t(x > 0) : x + (g (x - 1))\n\t0\n",
     "(Rows.row (Cn.val (E.cmp .gt (E.var 0) (E.lit 0))) (E.op .add (E.var 0) (E.call1 0 (E.op .sub (E.var 0) (E.lit 1)))) (Rows.dflt (E.lit 0)))", 1),
    ("\t(x > 0) : (g (x - 2)) + 1\n\t0\n",
     "(Rows.row (Cn.val (E.cmp .gt (E.var 0) (E.lit 0))) (E.op .add (E.call1 0 (E.op .sub (E.var 0) (E.lit 2))) (E.lit 1)) (Rows.dflt (E.lit 0)))", 1),
    # 末尾呼び `(x > 0) : g (x - 1)` は実 asm が自分への末尾呼びをループ(b)にするので、橋の鎖の経路(compileR2 の bl)と食い違う。ループ形は loopCode の経路で、橋の鎖にはまだ載っていない(DESIGN_OPT_PROOF.md)
    ("\t(x > 0) : x * (g (x - 1) y)\n\t1\n",
     "(Rows.row (Cn.val (E.cmp .gt (E.var 0) (E.lit 0))) (E.op .mul (E.var 0) (E.call2 0 (E.op .sub (E.var 0) (E.lit 1)) (E.var 1))) (Rows.dflt (E.lit 1)))"),
    ("\t(x > 0) : (g (x - 1) y) + y\n\t0\n",
     "(Rows.row (Cn.val (E.cmp .gt (E.var 0) (E.lit 0))) (E.op .add (E.call2 0 (E.op .sub (E.var 0) (E.lit 1)) (E.var 1)) (E.var 1)) (Rows.dflt (E.lit 0)))"),
    ("\t((x > 0) & (y > 0)) : (g (x - 1) (y - 1)) + 1\n\tx\n",
     "(Rows.row (Cn.and (Cn.val (E.cmp .gt (E.var 0) (E.lit 0))) (Cn.val (E.cmp .gt (E.var 1) (E.lit 0)))) (E.op .add (E.call2 0 (E.op .sub (E.var 0) (E.lit 1)) (E.op .sub (E.var 1) (E.lit 1))) (E.lit 1)) (Rows.dflt (E.var 0)))"),
]

# 自分への末尾呼びのループ形(c : v、そうでなければ g as): (Sign の本体, c, v, as(Lean), 引数の個数)。実 asm の出力と loopCode の出力を突き合わせる
LPFUNS = [
    ("\t(x <= 0) : y\n\tg (x - 1) (y + x)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.var 0) (E.lit 1), E.op .add (E.var 1) (E.var 0)]", 2),
    ("\t(x <= 0) : y\n\tg (x - 1) (y * 2)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.var 0) (E.lit 1), E.op .mul (E.var 1) (E.lit 2)]", 2),
    # 呼びを含む(第 6 要素 = 先に置く呼び先の定義、第 7 要素 = 呼び先の引数の個数)
    ("\t(x <= 0) : y\n\tg ((f x) - 1) (y + x)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.call1 0 (E.var 0)) (E.lit 1), E.op .add (E.var 1) (E.var 0)]", 2, "f : p ? p + 1\n", 1),
    ("\t(x <= 0) : y\n\tg ((f x) - 2) (y + x)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.call1 0 (E.var 0)) (E.lit 2), E.op .add (E.var 1) (E.var 0)]", 2, "f : p ? p + 1\n", 1),
    # 呼び先が 2 つ(f が 0、h が 1)
    ("\t(x <= 0) : y\n\tg ((h (f x)) - 4) (y + x)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.call1 1 (E.call1 0 (E.var 0))) (E.lit 4), E.op .add (E.var 1) (E.var 0)]", 2, "f : p ? p + 1\nh : p ? p + 2\n", 1),
    # 呼び先が分岐を持つ(p > 0 なら p、でなければ niche。11 命令に bc le)
    ("\t(x <= 0) : y\n\tg ((f x) - 1) (y + x)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.call1 0 (E.var 0)) (E.lit 1), E.op .add (E.var 1) (E.var 0)]", 2, "f : p ? (p > 0)\n", 1),
    # 呼び先が入れ子(f は x + 1 の呼び先 h を呼んで 2 倍にする形の関数。ここでは f の本体だけ、ループの asm は呼び先の中身に依らない)
    ("\t(x <= 0) : y\n\tg (x - 1) (y + (f x))\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.var 0) (E.lit 1), E.op .add (E.var 1) (E.call1 0 (E.var 0))]", 2, "f : p ? (p + 1) + (p + 1)\n", 1),
    # ループの中の自分への非末尾呼び(末尾呼びの引数の中に `g (x - 1)`。自分は番地 0。loopCode の `tgt` は `fun _ => 0`)
    ("\t(x <= 0) : 0\n\tg ((x - 1) + (g (x - 1)))\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.lit 0)", "[E.op .add (E.op .sub (E.var 0) (E.lit 1)) (E.call1 0 (E.op .sub (E.var 0) (E.lit 1)))]", 1),
    # 条件の定数が違う自己呼び(SirZLoopZ8: `x <= 1` で 0。SirZLoopY の命令列とは比較の定数だけが違う)
    ("\t(x <= 1) : 0\n\tg ((x - 1) + (g (x - 1)))\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 1)))", "(E.lit 0)", "[E.op .add (E.op .sub (E.var 0) (E.lit 1)) (E.call1 0 (E.op .sub (E.var 0) (E.lit 1)))]", 1),
    # 呼びが先で引き算が後(SirZLoopZ9: `g ((g (x - 1)) + (x - 1))`。Z8 と呼びの番地・戻り先が違う)
    ("\t(x <= 1) : 0\n\tg ((g (x - 1)) + (x - 1))\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 1)))", "(E.lit 0)", "[E.op .add (E.call1 0 (E.op .sub (E.var 0) (E.lit 1))) (E.op .sub (E.var 0) (E.lit 1))]", 1),
    # 末尾呼びの引数が x - 2(SirZLoopZ10: `g ((x - 2) + (g (x - 1)))`。条件 x ≤ 1 の外なので x - 2 ≥ 0)
    ("\t(x <= 1) : 0\n\tg ((x - 2) + (g (x - 1)))\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 1)))", "(E.lit 0)", "[E.op .add (E.op .sub (E.var 0) (E.lit 2)) (E.call1 0 (E.op .sub (E.var 0) (E.lit 1)))]", 1),
    # 自分への非末尾呼びが 2 つ(SirZLoopZ11: `g ((g (x - 1)) + (g (x - 2)))`。呼びの番地が 2 つ・戻り先が 2 つ)
    ("\t(x <= 1) : 0\n\tg ((g (x - 1)) + (g (x - 2)))\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 1)))", "(E.lit 0)", "[E.op .add (E.call1 0 (E.op .sub (E.var 0) (E.lit 1))) (E.call1 0 (E.op .sub (E.var 0) (E.lit 2)))]", 1),
    # 自分への非末尾呼びの引数が定数(`g 0`)。実機の例(SirZLoopX)の元
    ("\t(x <= 0) : 0\n\tg ((x - 1) + (g 0))\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.lit 0)", "[E.op .add (E.op .sub (E.var 0) (E.lit 1)) (E.call1 0 (E.lit 0))]", 1),
    # 呼び先がループ形(SirZLoopZ7 の h x = if x <= 0 then 0 else h (x - 1)。呼び元は g ((x-1) + (h (x-1))))
    ("\t(x <= 0) : 0\n\tg (x - 1)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.lit 0)", "[E.op .sub (E.var 0) (E.lit 1)]", 1),
    # 呼び先が 2 引数(入口で x0・x1 を読む)
    ("\t(x <= 0) : y\n\tg (x - 1) (f x y)\n",
     "(Cn.val (E.cmp .le (E.var 0) (E.lit 0)))", "(E.var 1)", "[E.op .sub (E.var 0) (E.lit 1), E.call2 0 (E.var 0) (E.var 1)]", 2, "f : p q ? p + q\n", 2),
]

# 呼び先が入れ子の関数(自分の本体の中で別の関数を呼ぶ)。実機の例 SirZLoopZ の外側の呼び先 `cOutR`(呼びは h = id 0)。(式, 引数の個数, 先に置く定義)
NFUNS = [
    ("(h p) + 1", "E.op .add (E.call1 0 (E.var 0)) (E.lit 1)", 1, "h : p ? p + 1\n"),
    # 呼び先が 2 つの別の関数を呼ぶ(SirZLoopZ3 の cTopM)
    ("(h p) + (k p)", "E.op .add (E.call1 0 (E.var 0)) (E.call1 1 (E.var 0))", 1, "h : p ? p + 1\nk : p ? p + 2\n"),
    # 引数の個数の違う 2 つの葉を呼ぶ(SirZLoopZ4 の cTopM4。k は 2 引数)
    ("(h p) + (k p 5)", "E.op .add (E.call1 0 (E.var 0)) (E.call2 1 (E.var 0) (E.lit 5))", 1, "h : p ? p + 1\nk : p q ? p + q\n"),
    # 呼び先の 1 つが入れ子の関数(SirZLoopZ5 の cTopM5。m は h を呼ぶ)
    ("(m p) + (k p)", "E.op .add (E.call1 0 (E.var 0)) (E.call1 1 (E.var 0))", 1, "h : p ? p + 1\nm : p ? (h p) + 1\nk : p ? p + 2\n"),
    # 3 段の入れ子(SirZLoopZ6 の cA6。呼び先 m → n → h)
    ("(m p) + 1", "E.op .add (E.call1 0 (E.var 0)) (E.lit 1)", 1, "h : p ? p + 1\nn : p ? (h p) + 1\nm : p ? (n p) + 1\n"),
]

HEAD = r'''import SirZAsm
open SirZAsm
def shc : Cond → String
  | .ne => "ne" | .eq => "eq" | .vs => "vs" | .lt => "lt" | .ge => "ge" | .gt => "gt" | .le => "le"
def sh : I → String
  | .movz d => s!"movz {d}" | .mov d a => s!"mov {d} {a}" | .cmpR a b => s!"cmpR {a} {b}" | .cmpI a n => s!"cmpI {a} {n}"
  | .cmpAsr a b s => s!"cmpAsr {a} {b} {s}" | .adds d a b => s!"adds {d} {a} {b}" | .subs d a b => s!"subs {d} {a} {b}"
  | .mul d a b => s!"mul {d} {a} {b}" | .smulh d a b => s!"smulh {d} {a} {b}" | .sdiv d a b => s!"sdiv {d} {a} {b}"
  | .msub d a b c => s!"msub {d} {a} {b} {c}" | .csel d a b c => s!"csel {d} {a} {b} {shc c}"
  | .bc c t => s!"bc {shc c} {t}" | .b t => s!"b {t}" | .movi d n => s!"movi {d} {n}" | .str a k => s!"str {a} {k}" | .ldr d k => s!"ldr {d} {k}" | .neg d a => s!"neg {d} {a}"
def sh2 : I2 → String
  | .base i => sh i | .enter => "enter" | .leave => "leave" | .bl t => s!"bl {t}" | .ret => "ret" | .bk t => s!"bk {t}" | .jmp t => s!"jmp {t}" | .alloca => "alloca" | .sto a j => s!"sto {a} {j}" | .ldo d j => s!"ldo {d} {j}"
def sh2b : I2 → String
  | .bl _ => "bl 0" | i => sh2 i
def outc (p : Array I2) : IO Unit := IO.println (String.intercalate ";" (p.toList.map sh2b))
def out2 (p : Array I2) : IO Unit := IO.println (String.intercalate ";" (p.toList.map sh2))
def out (p : Array I) : IO Unit := IO.println (String.intercalate ";" (p.toList.map sh))
'''

def gen_rows(rnd):
    rows = [(gen_cn(rnd, rnd.randrange(0, 3)), gen(rnd, rnd.randrange(0, 3))) for _ in range(rnd.randrange(1, 4))]
    return ("rows", rows, gen(rnd, rnd.randrange(0, 3)) if rnd.random() < 0.7 else None)

def src_rows(t):
    return "".join("\t%s : %s\n" % (src_cn(c), src(v)) for c, v in t[1]) + ("\t%s\n" % src(t[2]) if t[2] else "")

def lean_rows(t):
    r = "(Rows.dflt %s)" % lean_term(t[2]) if t[2] else "Rows.nil"
    for c, v in reversed(t[1]): r = "(Rows.row %s %s %s)" % (lean_cn(c), lean_term(v), r)
    return r

def rar(t):
    return t[1][2] if len(t[1]) > 2 else 2

def asm_body(e, cond=None, full=False, site=None, withcall=False, cfull=False, rsrc=None, rar=2):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn")
        if rsrc is not None: open(p, "w").write(rsrc); cfull = True
        elif withcall or cfull: open(p, "w").write("f : p q ? p + q\ng : x y z ? %s\ng 8 2 1\n" % src(e))
        elif site is not None: open(p, "w").write("f : p q ? p + q\ng : x y z ? (f (%s) (%s)) + 1\ng 8 2 1\n" % (src(site[0]), src(site[1])))
        elif e is not None and e[0] == "rows": open(p, "w").write("f : x y z ?\n%sf 8 2 1\n" % src_rows(e))
        elif cond is None: open(p, "w").write("f : x y z ? %s\nf 8 2 1\n" % src(e))
        else: open(p, "w").write("f : x y z ?\n\t%s : 1\n\t0\nf 8 2 1\n" % src_cn(cond))
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            A.main([p, "--no-peephole", "--no-opt"])
    ls = [re.sub(r"//.*", "", l).strip() for l in buf.getvalue().split("\n")]
    ls = [l for l in ls if l]
    if cfull:                               # 呼びを含む関数 g の全体: `stp`(enter)・仮引数の str・本体・`ldp`(leave)・`ret`
        a = ls.index("g:")
        body = ls[a + 1:]
        body = body[:next(i for i, l in enumerate(body) if l == "ret") + 1]
        body = [l for l in body if l != "mov x29, sp"]
    elif withcall:                          # 呼びを含む式 g の本体(3 つの str のあと ldp の前まで)
        a = ls.index("g:")
        body = ls[a + 1:]
        body = body[body.index("mov x29, sp") + 1:][3:]
        body = body[:next(i for i, l in enumerate(body) if l.startswith("ldp x29, x30"))]
    elif site is not None:                    # 呼ぶ側 g: 仮引数 3 つの str のあと、`bl f` と(あれば)`b 終わり`・`__` の行き先・終わりのラベルまで
        a = ls.index("g:")
        body = ls[a + 1:]
        body = body[body.index("mov x29, sp") + 1:][3:]
        j = next(i for i, l in enumerate(body) if l.startswith("bl "))
        k = j + 1
        if body[k].startswith("b "):
            k = next(i for i in range(k, len(body)) if body[i].endswith(":") and i > k + 1)
            k += 1
        body = body[:k]
    elif full:                                # 関数 f の全体: `stp`(enter)・仮引数の str・本体・`ldp`(leave)・`ret`
        a = ls.index("f:")
        body = ls[a + 1:]
        body = body[:next(i for i, l in enumerate(body) if l == "ret") + 1]
        body = [l for l in body if l != "mov x29, sp"]
    else:
        a = ls.index("mov x29, sp")
        body = ls[a + 1:]
        body = body[3:]                         # 仮引数 3 つの str
        body = body[:next(i for i, l in enumerate(body) if l.startswith("ldp x29, x30"))]
    labels, idx = {}, 0
    for l in body:
        if l.endswith(":"): labels[l[:-1]] = idx
        else: idx += 1
    r = lambda s: int(s.strip()[1:]); slot = lambda s: (int(re.search(r"#(\d+)\]", s).group(1)) - 16) // 8
    out, cur = [], -1
    for l in body:
        if l.endswith(":"): continue
        cur += 1
        op, _, rest = l.partition(" ")
        a = [x.strip() for x in rest.split(",")]
        if op == "stp": out.append("enter")
        elif op == "ldp": out.append("leave")
        elif op == "ret": out.append("ret")
        elif op == "bl": out.append("bl 0")
        elif op == "movz": out.append("movz %d" % r(a[0]))
        elif op == "neg": out.append("neg %d %d" % (r(a[0]), r(a[1])))
        elif op == "movn": out.append("movi %d %d" % (r(a[0]), -int(a[1][1:], 0) - 1))
        elif op == "mov" and a[1].startswith("#"): out.append("movi %d %d" % (r(a[0]), int(a[1][1:])))
        elif op == "mov": out.append("mov %d %d" % (r(a[0]), r(a[1])))
        elif op == "str": out.append("str %d %d" % (r(a[0]), slot(rest)))
        elif op == "ldr": out.append("ldr %d %d" % (r(a[0]), slot(rest)))
        elif op == "cmp" and len(a) == 3: out.append("cmpAsr %d %d 63" % (r(a[0]), r(a[1])))
        elif op == "cmp" and a[1].startswith("#"): out.append("cmpI %d %d" % (r(a[0]), int(a[1][1:])))
        elif op == "cmp": out.append("cmpR %d %d" % (r(a[0]), r(a[1])))
        elif op in ("adds", "subs", "mul", "smulh", "sdiv"): out.append("%s %d %d %d" % (op, r(a[0]), r(a[1]), r(a[2])))
        elif op == "msub": out.append("msub %d %d %d %d" % tuple(r(x) for x in a))
        elif op == "csel": out.append("csel %d %d %d %s" % (r(a[0]), r(a[1]), r(a[2]), a[3]))
        elif op.startswith("b."): out.append("bc %s %d" % (op[2:], labels[rest.strip()] - cur))
        elif op == "b": out.append(("b %d" if labels[rest.strip()] - cur > 0 else "bk %d") % abs(labels[rest.strip()] - cur))   # 後ろ向きは bk(自分への末尾呼びの `b entry`)
        else: raise SystemExit("知らない命令: " + l)
    if cond is not None:                    # 条件の後ろの `mov x0, #1`・`b 終わり`・`mov x0, #0` は外す(外れの飛び先は条件の大きさ + 2)
        assert out[-3] == "movi 0 1" and out[-1] == "movi 0 0", out[-3:]
        out = out[:-3]
    stores = [int(o.split()[2]) for o in out if o.startswith("str 0 ")]
    global LAST_ITEMS, CALLEE_IDS
    LAST_ITEMS = None
    CALLEE_IDS = {n: i for i, n in enumerate(re.findall(r"^(\w+) :", rsrc, re.M)[:-1])} if rsrc is not None else {}
    cf_off = 0
    if cfull:                               # 関数全体の本体だけ(先頭の stp と仮引数の str、末尾の ldp・ret を外す)の項目列
        nparam = rar if rsrc is not None else 3
        cf_off = 1 + nparam
        nonlab = [l for l in body if not l.endswith(":")]
        first = body.index(nonlab[cf_off])
        last = max(i for i, l in enumerate(body) if l.startswith("ldp"))
        body_all, body = body, body[first:last]
        out_all, out = out, out[cf_off:len(out) - 2]
    if cond is None and not full:
        lid = {n: i + 1 for i, n in enumerate(labels)}
        def lit(o):
            w = o.split(); return "(I.%s %s)" % (w[0], " ".join("Cond.%s" % x if x in CMPS_ASM else ("(%s)" % x if x.startswith("-") else x) for x in w[1:]))
        its = []
        for l in body:
            if l.endswith(":"): its.append(".lab %d" % lid[l[:-1]]); continue
            op, _, rest = l.partition(" ")
            if op.startswith("b."): its.append(".bcL (embC .%s) %d" % (op[2:], lid[rest.strip()]))
            elif op == "b": its.append(".bL %d" % lid[rest.strip()])
            elif op == "bl": its.append(".ins (FI.call %d)" % CALLEE_IDS.get(rest.strip(), 0))   # 呼び先の番号 = 定義順(g 以外)
            else: its.append(".ins (emb %s)" % lit(out[len([x for x in its if not x.startswith(".lab")])]))
        LAST_ITEMS = "[" + ", ".join(its) + "]"
        ALL_ITEMS.add(LAST_ITEMS)
        if os.environ.get("SIRZ_DUMP"): open("/tmp/items_%d_%d.txt" % (len(its), len(rsrc or "")), "w").write(LAST_ITEMS)
    if cfull: out = out_all
    return ";".join(out), (min(stores) if stores else 3)      # 預けた枠のいちばん小さい番号 = 枠の底(行の条件では、器の都合で 3 でないことがある)

def main(n=60, seed=1):
    if not LEAN or not os.path.exists(LEAN): print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    rnd = random.Random(seed)
    trees = [gen(rnd, rnd.randrange(1, 4)) for _ in range(n)]
    conds = [gen_cn(rnd, rnd.randrange(1, 4)) for _ in range(n)]
    rowss = [gen_rows(rnd) for _ in range(n)]
    funs = trees[:n // 2]                       # 関数全体(enter・仮引数・本体・leave・ret)
    def nonlit(): 
        while True:
            t = gen(rnd, rnd.randrange(1, 3))
            if t[0] != "lit" and not (t[0] == "neg" and t[1][0] == "lit"): return t
    sites = [("site", nonlit(), nonlit()) for _ in range(n // 2)]
    ctrees = [gen_c(rnd, rnd.randrange(1, 3)) for _ in range(n // 2)]
    cfuns = [gen_c(rnd, rnd.randrange(1, 3)) for _ in range(n // 3)]
    pitems = []
    items = []                                  # (見出し, 式の木か条件の木, asm の出力, 枠の底)
    skipped = 0
    if not os.environ.get("SIRZ_OLEAN"): RCF = []
    else: RCF = RCFUNS
    for t in trees + conds + rowss + [("fun", x) for x in funs] + sites + [("ce", x) for x in ctrees] + [("cfun", x) for x in cfuns] + [("rcfun", x) for x in RCF] + [("lpfun", x) for x in (LPFUNS if os.environ.get("SIRZ_OLEAN") else [])] + [("nfun", x) for x in NFUNS]:
        isc = t[0] in ("val", "and", "or")
        try:
            if t[0] == "ce": want, base = asm_body(t[1], withcall=True)
            elif t[0] == "cfun": want, base = asm_body(t[1], cfull=True)
            elif t[0] == "rcfun": want, base = asm_body(None, rsrc=("g : x ?\n%sg 5\n" if rar(t) == 1 else "g : x y ?\n%sg 8 2\n") % t[1][0], rar=rar(t))
            elif t[0] == "lpfun": want, base = asm_body(None, rsrc="%sg : %s ?\n%sg %s\n" % (t[1][5] if len(t[1]) > 5 else "", " ".join("xy"[:t[1][4]]), t[1][0], " ".join(["5", "0"][:t[1][4]])), rar=t[1][4])
            elif t[0] == "nfun": want, base = asm_body(None, rsrc="%sg : p ? %s\ng 5\n" % (t[1][3], t[1][0]), rar=t[1][2])
            elif t[0] == "site": want, base = asm_body(None, None, False, (t[1], t[2]))
            elif t[0] == "fun": want, base = asm_body(t[1], None, True)
            else: want, base = asm_body(None, t) if isc else asm_body(t)
        except AsmErrorLike: skipped += 1; continue
        pitems.append(LAST_ITEMS if t[0] != "fun" and not isc else None)
        items.append(("入れ子の呼び先の関数 " + t[1][1] if t[0] == "nfun" else "ループ形の関数 " + t[1][0] if t[0] == "lpfun" else "再帰の行つき関数 " + t[1][0] if t[0] == "rcfun" else "呼びを含む式 " + src(t[1]) if t[0] == "ce" else "呼びを含む関数 " + src(t[1]) if t[0] == "cfun" else "呼び f (%s) (%s)" % (src(t[1]), src(t[2])) if t[0] == "site" else "関数 " + src(t[1]) if t[0] == "fun" else src_cn(t) if isc else (src_rows(t) if t[0] == "rows" else src(t)), t, isc, want, base))
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, LEAN_PATH=d)
        subprocess.run([LEAN, "-o", os.path.join(d, "SirZAsm.olean"), os.path.join(HERE, "formal/lean/SirZAsm.lean")], check=True, capture_output=True, env=env)
        olean0 = os.environ.get("SIRZ_OLEAN")
        if olean0: env = dict(env, LEAN_PATH=d + os.pathsep + olean0)
        prog = (HEAD.replace("import SirZAsm\nopen SirZAsm", "import SirZAsm\nimport SirZCallU\nopen SirZAsm SirZBody") if olean0 else HEAD) + "".join(
            ("#eval let c := %s; out (compileC novR %d 0 ((compileC novR %d 0 0 c).size + 2) c)\n" % (lean_cn(t), b, b)) if isc
            else "#eval out (compileR novR %d 0 %s)\n" % (b, lean_rows(t)) if t[0] == "rows"
            else "#eval outc (compileS2 novR %d (fun _ => 0) 0 0 %s)\n" % (b, lean_term(t[1])) if t[0] == "ce"
            else "#eval outc (fcodeG %d (loopCode novR (fun _ => 0) %s %s %s %d))\n" % (t[1][4], t[1][1], t[1][2], t[1][3], 1 + t[1][4]) if t[0] == "lpfun"
            else "#eval outc (fcodeG %d (compileS2 novR %d (fun _ => 0) %d 0 (%s)))\n" % (t[1][2], t[1][2], 1 + t[1][2], t[1][1]) if t[0] == "nfun"
            else "#eval outc (fcodeG %d (compileR2 novR %d (fun _ => 0) 0 4 %s))\n" % (rar(t), rar(t), t[1][1]) if t[0] == "rcfun"
            else "#eval outc (fcodeG 3 (compileS2 novR 3 (fun _ => 0) 4 0 %s))\n" % lean_term(t[1]) if t[0] == "cfun"
            else "#eval out2 (site novR 3 [%s, %s] 0)\n" % (lean_term(t[1]), lean_term(t[2])) if t[0] == "site"
            else "#eval out2 (fcode novR 3 %s)\n" % (lean_term(t[1])) if t[0] == "fun"
            else "#eval out (compileS novR %d 0 %s)\n" % (b, lean_term(t)) for _, t, isc, _, b in items)
        f = os.path.join(d, "T.lean"); open(f, "w").write(prog)
        res = subprocess.run([LEAN, f], capture_output=True, text=True, env=env)
    lab_bad = 0; lab_n = 0
    olean = os.environ.get("SIRZ_OLEAN")
    if olean:                                   # 実 asm の項目列 P と Lean の出力 p が LabOK を満たす(判定器 labOKb を kernel で)
        ex = []
        for (_, t, isc, _, b), P in zip(items, pitems):
            if P is None: continue
            if t[0] == "nfun": continue
            if t[0] == "lpfun":                                  # ループ形: LC の列にして labOKbL(後ろ向き分岐は `.bL`)と fwdbL
                lc = "toLCs (fun a => a / 10) %d (loopCode novR (fun f => 10 * f) %s %s %s %d)" % (1 + t[1][4], t[1][1], t[1][2], t[1][3], 1 + t[1][4])
                ex.append("example : (match %s with | some q => labOKbL (%s : List Item) q | none => false) = true := by decide +kernel\n" % (lc, "[.lab 1, " + P[1:]))   # ループの頭の .L1 は仮引数の str の直後(本体の外)にあるので足す
                ex.append("example : (match %s with | some q => fwdbL q | none => false) = true := by decide +kernel\n" % lc)
                ex.append("example : (match %s with | some q => dacFinalbL (fun _ => %d) q | none => false) = true := by decide +kernel\n" % (lc, t[1][6] if len(t[1]) > 6 else 0))   # 呼びのごみを読まない証明書(DACL)と x0 が最後に書き済み
                continue
            if t[0] in ("ce", "site", "cfun", "rcfun"):          # 呼びを含む: IC の列にして labOKbC(呼びは .ins (FI.call id))。cfun・rcfun は関数全体の本体の部分
                comp = ("compileS2 novR %d (fun _ => 0) 0 0 %s" % (b, lean_term(t[1]))) if t[0] == "ce" else ("compileS2 novR 3 (fun _ => 0) 4 0 %s" % lean_term(t[1])) if t[0] == "cfun" else ("compileR2 novR %d (fun _ => 0) 0 4 %s" % (rar(t), t[1][1])) if t[0] == "rcfun" else ("site novR 3 [%s, %s] 0" % (lean_term(t[1]), lean_term(t[2])))
                ex.append("example : (match (%s).mapM toIC with | some p => labOKbC (%s : List Item) p | none => false) = true := by decide +kernel\n" % (comp, P))
                ex.append("example : (match (%s).mapM toIC with | some p => fwdbC p | none => false) = true := by decide +kernel\n" % comp)   # Fwd(分岐は前向きで本体の中。fwdbC_sound)
                continue
            comp = "compileR novR %d 0 %s" % (b, lean_rows(t)) if t[0] == "rows" else "compileS novR %d 0 %s" % (b, lean_term(t))
            ex.append("example : labOKb (%s : List Item) (%s) = true := by decide +kernel\n" % (P, comp))
        for (_, t, isc, _, b) in items:         # 再帰の行つき関数: 尺度が下がること(判定器 RDA。hterm_of_RDA で body_bridge_recR_closed の hterm になる)
            if t[0] == "rcfun":
                ex.append("example : RDA 0 1 (%s) = true := by decide +kernel\n" % t[1][1])
        for (_, t, isc, _, b) in items:         # 1 引数の再帰: rec_real_chk の前提(語の範囲 rChk)。尺度 RDA は上で検査済み
            if t[0] == "rcfun" and rar(t) == 1:
                ex.append("example : rChk arN 1 (%s) = true := by decide +kernel\n" % t[1][1])
        for (_, t, isc, _, b) in items:         # 2 引数の再帰: rec_real_chk2 の前提(語の範囲 rChk arN2 2)。尺度 RDA 0 1 は上で検査済み
            if t[0] == "rcfun" and rar(t) == 2:
                ex.append("example : rChk arN2 2 (%s) = true := by decide +kernel\n" % t[1][1])
        for (_, t, isc, _, b) in items:         # 呼びを含む関数: 入れ子の呼び先として使えること(calleeChkK。呼びの行き先は全部 id 0、引数の個数は式の呼びがそろっているときだけ)
            if t[0] == "cfun":
                lt = lean_term(t[1]); n1, n2 = "call1" in lt, "call2" in lt
                if n1 != n2:
                    cc = "fcodeG 3 (compileS2 novR 3 (fun _ => 0) 4 0 %s)" % lt
                    ex.append("example : calleeChkK (%s) (autoDCK (%s) 3) 3 0 (fun _ => 0) (fun _ => %d) = true := by decide +kernel\n" % (cc, cc, 2 if n2 else 1))
        for (_, t, isc, _, b) in items:         # 呼びを含む式: 呼びの後のごみ(x1〜・旗)を読まないこと(生存解析 dacFinalb)
            if t[0] == "ce":
                ex.append("example : (match (compileS2 novR %d (fun _ => 0) 0 0 %s).mapM toIC with | some p => dacFinalb (fun _ => 2) p | none => false) = true := by decide +kernel\n" % (b, lean_term(t[1])))
        lf = os.path.join(d2 := tempfile.mkdtemp(), "L.lean")
        open(lf, "w").write("import SirZLoopQ\nimport SirZCallW10\nopen SirZAsm SirZF SirZBody\n" + "".join(ex))
        r2 = subprocess.run([LEAN, lf], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=olean))
        lab_n = len(ex); lab_bad = r2.stdout.count("error")
        if lab_bad: print("LabOK の検査が通らない:", r2.stdout[:600], r2.stderr[:300])
    got = [l for l in res.stdout.split("\n") if l]
    if len(got) != len(items): print("Lean の出力が足りない:", res.stdout[-500:], res.stderr[-500:]); return 1
    bad = 0
    for (name, t, isc, want, b), g in zip(items, got):
        if want != g:
            bad += 1
            if bad <= 3: print("食い違い:", name, "(底 %d)" % b, "\n  asm :", want, "\n  lean:", g)
    # Lean の実例が使っている命令列(itemsX・itemsR)が、いま Python が出す命令列と一字一句同じか
    import re as _re
    here = os.path.dirname(os.path.abspath(__file__))
    for fn, nm in ((("SirZLoopX.lean", "itemsX"), ("SirZLoopY.lean", "itemsR"), ("SirZLoopZ8.lean", "itemsR8"), ("SirZLoopZ9.lean", "itemsR9"), ("SirZLoopZ10.lean", "itemsR10"), ("SirZLoopZ11.lean", "itemsR11")) if olean else ()):
        pth = os.path.join(here, "formal", "lean", fn)
        if not os.path.exists(pth): continue
        m = _re.search(r"def " + nm + r"[^\n]*:= \[\.lab 1\] \+\+ (\[.*\])\n", open(pth).read())
        if not m or m.group(1) not in ALL_ITEMS:
            print("Lean の", nm, "が Python の出す命令列と違う(", fn, ")"); bad += 1
    if olean:   # 9 個以上の引数の呼び: 模型(compileS2 の callN)の積み込みの並びが実 asm と同じか(test_stkarg.check_shape)
        import test_stkarg
        bad += test_stkarg.check_shape()
    print("式 %d 個・条件 %d 個・行 %d 個・呼び %d 個・呼びを含む式 %d 個・呼びを含む関数 %d 個・再帰の行つき関数 %d 個(出せない %d)、食い違い %d, LabOK 検査 %d 個(失敗 %d)" % (len(trees), len(conds), len(rowss), len(sites), len(ctrees), len(cfuns), len(RCF) + (len(LPFUNS) if olean else 0), skipped, bad, lab_n, lab_bad)); return 1 if (bad or lab_bad) else 0

CMPS_ASM = {"eq","ne","vs","lt","ge","gt","le"}
LAST_ITEMS = None
ALL_ITEMS = set()
AsmErrorLike = (A.AsmError, SystemExit, StopIteration, ValueError)
if __name__ == "__main__":
    sys.exit(main(*(int(a) for a in sys.argv[1:3])))
