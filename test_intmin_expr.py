"""test_intmin_expr.py — 既定の形(Int の最小値を値の語と印の対で運ぶ)の算術の式・枝・呼びを、乱数の式と端の値で、値域 [-2^63, 2^63 - 1] の Python の計算と比べる。
2027-01-01: `(x + y) + ((y - z) % 300)` で、左の最小値の印(x16)を右の中の対の演算が消し、答えが 300 になっていた(SirZPE の証明の準備で見つけた)。
最小値をまだ運べない所で止まるのは、式の途中の値が最小値になる時だけ許す。使い方: python3 test_intmin_expr.py [本数] [種] [1 なら、合流する形(`c & v`・`a | b`・比べの値)と枝の入れ子も混ぜる]"""
import contextlib, io, os, random, sys, tempfile
os.environ.setdefault("SIGN_DEPTH_CHECK", "0")
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a64emu, sign_asm, sirzp_gen

MIN, MAX = -(1 << 63), (1 << 63) - 1; H = 1 << 62
EDGE = [MIN, MIN + 1, -H, -H - 1, -300, -2, -1, 0, 1, 2, 7, H, H - 1, MAX - 1, MAX]
FIX = ["(x + y) + ((y - z) % 300)", "(x + y) + ((z - y) / 7)", "(x * y) - ((y - z) % 3)", "(x + y) * (((y - z) % 5) + 1)", "(x + y) + (-((y - z) % 300))",
       "(x + y) % ((y - z) % 300)", "(x + y) + ((x * z) + ((y - z) % 7))", "((x + y) + 1) - ((z * z) / (0 - 3))"]


MERGE = [0.0]; NEST = [0]      # 合流する形(`c & v`・`a | b`・比べの値)を混ぜる割合と、枝の入れ子の深さ


BIG = [65536, 70000, 1 << 32, (1 << 48) - 1, 1 << 62, (1 << 62) + 1, MAX - 1, MAX, -65536, -(1 << 62), -MAX]


POOL = []                  # 何度も使い回す算術の式(枝をまたぐ共通部分式の預けを起こす)


def pool(r):
    """使い回す式を決め直す(3 割は無し)。割る数は 0・-1 でない字面"""
    v = lambda: r.choice("xyz"); n = lambda: str(r.choice([2, 3, 7, 300, 65536, 1 << 62]))
    a = (r.choice("+-*"), (r.choice("+-*"), v(), v() if r.random() < 0.6 else n()), v())
    POOL[:] = [a, (r.choice("+-*/%"), a, n()), (r.choice("+-*"), (r.choice("*/%"), v(), n()), v())][:r.randrange(1, 4)] if r.random() < 0.7 else []
    return r


def gen(r, d):
    if POOL and r.random() < 0.3: return r.choice(POOL)
    if d == 0 or r.random() < 0.12:
        return r.choice("xyz") if r.random() < 0.65 else str(r.choice([0, 1, 1, 2, 3, 7, 300, -1, -2]) if r.random() < 0.85 else r.choice(BIG))      # 大きな字面(機械語では 2〜4 命令)も混ぜる
    if r.random() < 0.1: return ("neg", gen(r, d - 1))
    if r.random() < MERGE[0]:                               # 合流する形: `c & v`・`a | b`・比べの値
        q = r.random()
        if q < 0.45: return ("sel", gen_cond(r, 0), gen(r, d - 1))
        if q < 0.7: return ("or", gen(r, d - 1), gen(r, d - 1))
        return ("vc", next(c for c in iter(lambda: gen_cond(r, 0), None) if c[0] != "val"))
    return (r.choice("++--**//%"), gen(r, d - 1), gen(r, d - 1))


def src(e):
    if isinstance(e, str): return "(0 - %s)" % e[1:] if e[0] == "-" else e
    if e[0] == "sel": return "(%s & %s)" % (src_cond(e[1]), src(e[2]))
    if e[0] == "or": return "(%s | %s)" % (src(e[1]), src(e[2]))
    if e[0] == "vc": return src_cond(e[1])
    if e[0] == "call": return "(g%d %s)" % (e[1], " ".join(src(a) for a in e[2]))
    return "(-%s)" % src(e[1]) if e[0] == "neg" else "(%s %s %s)" % (src(e[1]), e[0], src(e[2]))


def parse(s):
    """FIX の綴りを木に(Python の構文で読む)"""
    import ast
    def go(n):
        if isinstance(n, ast.Name): return n.id
        if isinstance(n, ast.Constant): return str(n.value)
        if isinstance(n, ast.UnaryOp): return ("neg", go(n.operand))
        return ({ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.Mod: "%"}[type(n.op)], go(n.left), go(n.right))
    return go(ast.parse(s, mode="eval").body)


def ev(e, env, hit):
    """答え。合流する形の答えが最小値なら、受ける所が印を読まずに止まることがある(許す)"""
    v = ev_(e, env, hit)
    if v == MIN and e[0] in ("sel", "or", "vc"): hit.append(e)
    return v


def ev_(e, env, hit):
    """答え(None は `!_`)。途中で最小値になった演算があれば hit に入れる"""
    if isinstance(e, str): return env[e] if e in env else int(e)
    if e[0] == "neg":
        a = ev(e[1], env, hit); return None if a is None or a == MIN else -a
    if e[0] == "sel": return ev(e[2], env, hit) if ev_cond(e[1], env, hit) else None
    if e[0] == "or":
        a = ev(e[1], env, hit); return ev(e[2], env, hit) if a is None else a
    if e[0] == "vc":                                        # 比べの値: 成り立てば最後の比べの左の項(`!=` は有る方)、外れれば `!_`
        c = e[1]; vs = []                                   # 項は 1 度だけ求める(2 度ずつだと、深い入れ子で倍々に遅くなる)
        if not ev_cond(c, env, hit, vs): return None
        if c[0] == "ch": return vs[-2]
        u = lambda x: abs(int(x if isinstance(x, str) else x[1])) if isinstance(x, str) and x in ("0", "1") or x == ("neg", "0") else None
        lit = lambda x: isinstance(x, str) and x.isdigit() or x[0] == "neg" and isinstance(x[1], str) and x[1].isdigit()
        if (u(c[2]) == 0 and c[1] in ("<", "<=", ">", ">=") or u(c[2]) == 1 and c[1] in ("<=", ">=")) and not lit(c[3]): return vs[1]      # 単位の形 `0 < x`・`1 <= x` は x を答える(#313 のオ)
        return vs[1] if vs[0] is None else vs[0]
    if e[0] == "call":                                      # 実引数に `!_` があれば、呼び全体が `!_`
        vs = [ev(a, env, hit) for a in e[2]]
        if None in vs: return None
        v = ev_body(env["g"][e[1]], dict(zip("xyz", vs), g=env["g"]), hit)
        if v == MIN: hit.append(e)
        return v
    a, b = ev(e[1], env, hit), ev(e[2], env, hit)
    if a is None or b is None: v = b if a is None else a      # `!_` は算術の単位元
    elif e[0] in "/%":
        if b == 0: return None
        q = abs(a) // abs(b); q = q if (a < 0) == (b < 0) else -q; v = q if e[0] == "/" else a - q * b
    else: v = a + b if e[0] == "+" else a - b if e[0] == "-" else a * b
    if v is None or not MIN <= v <= MAX: return None
    if v == MIN: hit.append(e)
    return v


def gen_cond(r, d):
    """条件: ("&"/"|", 条件, 条件)・("cmp", 記号, 左, 右)・("val", 式)・連ねた比べ ("ch", 左, [(記号, 項), …])(R119: 向きの揃った 3 項か `=` だけ)"""
    if d and r.random() < 0.35: return (r.choice("&|"), gen_cond(r, d - 1), gen_cond(r, d - 1))
    if r.random() < 0.12: return ("val", gen(r, 1))
    a = gen(r, r.choice([0, 0, 1, 2])); b = gen(r, r.choice([0, 0, 1])) if r.random() < 0.6 else str(r.choice([0, 1, 5, 300, -3]))
    if r.random() < 0.2:
        os_ = [r.choice(d) for d in [r.choice([["<", "<="], [">", ">="]])] * 2] if r.random() < 0.8 else ["="] * r.randrange(2, 4)
        return ("ch", a, [(o, gen(r, r.choice([0, 0, 1, 2]))) for o in os_])
    op = r.choice(["<", "<=", ">", ">=", "=", "!=", "!="])
    return ("cmp", op, a, b) if r.random() < 0.7 else ("cmp", op, b, a)


def gen_rows(r, d=0): return ("rows", [(gen_cond(r, r.randrange(3)), gen_val(r, d)) for _ in range(r.randrange(1, 4))] + ([(None, gen(r, r.randrange(3)))] if r.random() < 0.8 else []))
def gen_val(r, d): return gen_rows(r, d - 1) if d and r.random() < 0.3 else gen(r, r.randrange(3))      # 枝の値は、枝の入れ子のことがある
def src_cond(c):
    if c[0] == "ch": return "(%s%s)" % (src(c[1]), "".join(" %s %s" % (o, src(e)) for o, e in c[2]))
    return "(%s %s %s)" % (src(c[2]), c[1], src(c[3])) if c[0] == "cmp" else src(c[1]) if c[0] == "val" else "(%s %s %s)" % (src_cond(c[1]), c[0], src_cond(c[2]))
def src_body(e, t="\n\t"):
    if e[0] != "rows": return " " + src(e)
    return "".join(t + ("" if c is None else src_cond(c) + " :") + (src_body(v, t + "\t") if c is not None else src(v)) for c, v in e[1])


def ev_cond(c, env, hit, out=None):
    """条件が成り立つか(成り立つ = `!_` でない。`!_` との比べは外れ)"""
    if c[0] == "&": return ev_cond(c[1], env, hit) and ev_cond(c[2], env, hit)
    if c[0] == "|": return ev_cond(c[1], env, hit) or ev_cond(c[2], env, hit)
    if c[0] == "val": return ev(c[1], env, hit) is not None
    if c[0] == "ch":
        vs = [ev(c[1], env, hit)] + [ev(e, env, hit) for _, e in c[2]]
        if out is not None: out += vs
        return None not in vs and all({"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "=": a == b}[o] for a, b, (o, _) in zip(vs, vs[1:], c[2]))
    a, b = ev(c[2], env, hit), ev(c[3], env, hit)
    if out is not None: out += [a, b]
    if c[1] == "!=": return a != b                          # 片方だけ `!_` なら成り立ち、両方 `!_` なら外れ(#313 の問1 ウ)
    return a is not None and b is not None and {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "=": a == b}[c[1]]


def ev_body(e, env, hit):
    """枝は、条件の成り立った最初の行の値が、`!_` でも答え(2026-12-31 の決め)"""
    if e[0] != "rows": return ev(e, env, hit)
    return next((ev_body(v, env, hit) for c, v in e[1] if c is None or ev_cond(c, env, hit)), None)


def calls(r, e, ar, p):
    """式 e の所々を、関数 g0〜(実引数の数 ar)への呼びに替える(実引数の中にも入る)。使い回す式は、そのまま残す"""
    if e in POOL: return e
    if ar and p and r.random() < p:
        f = r.randrange(len(ar)); return ("call", f, [calls(r, gen(r, r.choice([0, 0, 1, 2])), ar, p * 0.6) for _ in range(ar[f])])
    if e[0] == "rows": return ("rows", [(calls_cond(r, c, ar), calls(r, v, ar, 0.3)) for c, v in e[1]])
    if e[0] == "sel": return ("sel", calls_cond(r, e[1], ar), calls(r, e[2], ar, p))
    if e[0] == "vc": return ("vc", calls_cond(r, e[1], ar))
    return e if isinstance(e, str) else (e[0],) + tuple(calls(r, a, ar, p) for a in e[1:])


def calls_cond(r, c, ar):
    if c is None or c[0] == "val": return c and ("val", calls(r, c[1], ar, 0.2))
    if c[0] == "ch": return ("ch", calls(r, c[1], ar, 0.15), [(o, calls(r, e, ar, 0.15)) for o, e in c[2]])
    return ("cmp", c[1], calls(r, c[2], ar, 0.15), calls(r, c[3], ar, 0.15)) if c[0] == "cmp" else (c[0], calls_cond(r, c[1], ar), calls_cond(r, c[2], ar))


def gen_calls(r):
    """呼びを含む本体と、呼び先の並び [(仮引数の数, 本体)]。呼び先は、自分より前の関数を呼ぶことがある"""
    ar = [r.randrange(1, 4) for _ in range(r.randrange(1, 4))]
    def body(ar):
        if r.random() < 0.5: return calls(r, gen(r, r.randrange(3)), ar, 0.3)
        return calls(r, gen_rows(r, NEST[0]), ar, 0)
    return body(ar), [(n, sub(body(ar[:i]), {1: {"y": "x", "z": "x"}, 2: {"z": "y"}, 3: {}}[n])) for i, n in enumerate(ar)]


def sub(e, m):
    """仮引数に無い名前を、ある名前へ読み替える"""
    return m.get(e, e) if isinstance(e, str) else type(e)(sub(a, m) for a in e) if isinstance(e, (tuple, list)) else e


def code(e, flags, gs=()):
    sirzp_gen.CAP.clear()
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write("".join("g%d : %s ?%s\n\n" % (i, " ".join("xyz"[:k]), src_body(g)) for i, (k, g) in enumerate(gs)) + "f : x y z ?%s\n\nf (@0x10000) (@0x10008) (@0x10010)\n" % src_body(e)); o, er = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er): rc = sign_asm.main([p, "--no-lint"] + flags)
    if rc and gs and any(k in er.getvalue() for k in ("として使う形", "どの口に入るか", "その口に取る形")): return None, None      # 字面だけの `!_` の実引数(`g1 ((0 - 1) % 0)`)は、前段が部分適用と見て断る
    if rc: raise SystemExit("出せない: %s %s\n%s" % (src_body(e), [src_body(g) for _, g in gs], er.getvalue()[-300:]))
    P = sirzp_gen.CAP[-1]
    return o.getvalue(), "pair" if "f" in P.iflagfns else "may" if P.maybe(("seq", [("id", "f")] + [("lit", 5)] * 3)) else "w1"      # 答えの種類: 対・1 語(印のビット列は `!_`)・1 語(`!_` にならない。印のビット列は最小値)


# 溢れうる左の `|` の右を、前段が捨てていた(2027-01-01。x が最小値なら左は `!_` で、右を見る)
FIXC = [(("rows", [(("|", ("val", ("neg", "x")), ("val", ("call", 0, [("/", "1", "y")]))), "x")]), [(1, ("+", "x", "x"))]),
        (("rows", [(("|", ("val", ("-", "z", "x")), ("val", ("call", 0, ["7", ("/", "z", "y")]))), "1"), (None, "2")]), [(2, ("+", "x", "y"))]),
        # `|` の左の呼びを、消えうる実引数で場合分けした後、溢れうる実引数を見ずに右を捨てていた(2027-01-01。z * 300 が溢れれば左は `!_` で、答えは 5)
        (("call", 0, [("or", ("call", 1, [("/", "z", "y"), "1", ("*", "z", "300")]), "2"), "1", "5"]), [(3, "z"), (3, "300")]),
        # 同じ形で、溢れるのが呼び先の中(`-y` の y が最小値)
        (("call", 0, ["1", "y", ("or", ("call", 0, ["3", ("+", "z", ("call", 0, ["x", "x", "x"])), ("/", "0", "z")]), "x")]), [(3, ("neg", "y"))]),
        # 式の中の枝(前段の場合分け)に置かれた呼びの答えが最小値: 1 語で安全に持てる関数かの解析(w1safe)が、枝を危ない所と見て、印を置かなかった
        (("+", "x", ("call", 0, ["y", "y", ("or", ("call", 0, ["x", "3", ("/", "x", "z")]), "x")])), [(3, "y")]),
        # 前段が付けた括りの印(seen)の中の呼びを、同じ解析が「ほか」と見て、印を置かなかった
        (("rows", [(("cmp", "<", "z", "300"), ("rows", [(("cmp", "<=", "2", "x"), ("call", 0, [("call", 1, ["1", "z"]), "y", "y"]))]))]),
         [(3, "y"), (2, ("rows", [(("val", "x"), ("rows", [(("cmp", "!=", "0", ("or", ("call", 0, ["y", "y", "x"]), ("call", 0, [("%", "x", "y"), "x", "y"]))), "7"), (None, "1")]))]))])]

# 合流する形(`c & v`・入れ子の枝)の中の、必ず値の 1 語が最小値の時、`!_` に化けていた(2027-01-01)。既定の形で止まりもしない事まで見る
LT = lambda a, b: ("cmp", "<", a, b); SX = ("sel", LT("x", "3"), "x"); NX = ("rows", [(LT("x", "3"), ("rows", [(LT("y", "4"), "x"), (LT("y", "5"), "2")])), (None, "7")])
FIXM = [("+", SX, "1"), ("+", "1", SX), ("-", "y", SX), ("*", SX, "1"), ("/", SX, "2"), ("%", SX, "10"), ("neg", SX), ("+", ("or", SX, "y"), "1"), ("sel", LT("y", "3"), SX), ("vc", LT(SX, "5")),
        ("rows", [(LT("y", "3"), SX), (None, "2")]), ("rows", [(LT(SX, "5"), "1"), (None, "2")]), NX, ("rows", [(LT("x", "3"), ("rows", [(LT("y", "4"), "x")])), (None, ("*", "x", "y"))])]


def main(n=40, seed=1, merge=0):
    MERGE[0], NEST[0] = (0.25, 2) if merge else (0.0, 0)
    r = random.Random(seed); bad = runs = stops = no = cse = 0; POOL.clear()
    for i, (e, gs) in enumerate([(parse(s), ()) for s in FIX] + FIXC + [(e, ()) for e in FIXM] + [gen_calls(pool(r)) if k % 4 > 1 else (gen(r, r.randrange(2, 5)) if k % 2 else gen_rows(pool(r), NEST[0]), ()) for k in range(n)]):
        flags = ["--no-peephole", "--no-opt", "--no-range"] if i % 3 == 0 else []
        t, rk = code(e, flags, gs)
        if t is None: no += 1; continue
        cse += "共通部分式の値を読む" in str(t)
        m = a64emu.Emu(t, b"", 100000); m.labels["_.main"] = m.labels["f"]
        for _ in range(60):
            env = {c: r.choice(EDGE) for c in "xyz"}
            if r.random() < 0.3: env["y"] = max(MIN, min(MAX, MIN - env["x"]))      # 和がちょうど最小値になる組
            hit = []; want = ev_body(e, dict(env, g=[g for _, g in gs]), hit); m.r = [0] * 31; m.sp = 0x7F000000; m.n = m.z = m.c = m.v = 0
            m.r[17] = m.r[16] = r.choice([0, 1])                                     # 印の残り物に頼らない
            for j, c in enumerate("xyz"): m.r[j] = env[c] & a64emu.M64
            why = m.run(); runs += 1
            if why != "ret":
                stops += 1
                if hit and not len(FIX) + len(FIXC) <= i < len(FIX) + len(FIXC) + len(FIXM): continue
                got = "止まった(%s)" % why
            else:
                x0 = a64emu.s64(m.r[0])
                got = None if x0 == MIN and (rk == "may" or rk == "pair" and m.r[17] == 0) else x0
            if got != want:
                bad += 1
                if bad <= 5: print("食い違い:", src_body(e), [src_body(g) for _, g in gs], flags, env, "正", want, "機械語", got)
    print("既定の形の算術の式・枝・呼び: %d 本(共通部分式を預けて読む物 %d)・%d 回、最小値で止まった %d 回、断った %d 本、食い違い %d" % (len(FIX) + len(FIXC) + len(FIXM) + n, cse, runs, stops, no, bad)); return 1 if bad or no * 20 > n + 20 else 0


if __name__ == "__main__": sys.exit(main(*(int(a) for a in sys.argv[1:4])))
