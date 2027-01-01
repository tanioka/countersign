"""test_intmin_expr.py — 既定の形(Int の最小値を値の語と印の対で運ぶ)の算術の式と枝を、乱数の式と端の値で、値域 [-2^63, 2^63 - 1] の Python の計算と比べる。
2027-01-01: `(x + y) + ((y - z) % 300)` で、左の最小値の印(x16)を右の中の対の演算が消し、答えが 300 になっていた(SirZPE の証明の準備で見つけた)。
最小値をまだ運べない所で止まるのは、式の途中の値が最小値になる時だけ許す。使い方: python3 test_intmin_expr.py [本数] [種]"""
import contextlib, io, os, random, sys, tempfile
os.environ.setdefault("SIGN_DEPTH_CHECK", "0")
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a64emu, sign_asm, sirzp_gen

MIN, MAX = -(1 << 63), (1 << 63) - 1; H = 1 << 62
EDGE = [MIN, MIN + 1, -H, -H - 1, -300, -2, -1, 0, 1, 2, 7, H, H - 1, MAX - 1, MAX]
FIX = ["(x + y) + ((y - z) % 300)", "(x + y) + ((z - y) / 7)", "(x * y) - ((y - z) % 3)", "(x + y) * (((y - z) % 5) + 1)", "(x + y) + (-((y - z) % 300))",
       "(x + y) % ((y - z) % 300)", "(x + y) + ((x * z) + ((y - z) % 7))", "((x + y) + 1) - ((z * z) / (0 - 3))"]


def gen(r, d):
    if d == 0 or r.random() < 0.12:
        return r.choice("xyz") if r.random() < 0.65 else str(r.choice([0, 1, 1, 2, 3, 7, 300, -1, -2]))
    if r.random() < 0.1: return ("neg", gen(r, d - 1))
    return (r.choice("++--**//%"), gen(r, d - 1), gen(r, d - 1))


def src(e):
    if isinstance(e, str): return "(0 - %s)" % e[1:] if e[0] == "-" else e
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
    """答え(None は `!_`)。途中で最小値になった演算があれば hit に入れる"""
    if isinstance(e, str): return env[e] if e in env else int(e)
    if e[0] == "neg":
        a = ev(e[1], env, hit); return None if a is None or a == MIN else -a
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
    """条件: ("&"/"|", 条件, 条件)・("cmp", 記号, 左, 右)・("val", 式)"""
    if d and r.random() < 0.35: return (r.choice("&|"), gen_cond(r, d - 1), gen_cond(r, d - 1))
    if r.random() < 0.12: return ("val", gen(r, 1))
    a = gen(r, r.choice([0, 0, 1, 2])); b = gen(r, r.choice([0, 0, 1])) if r.random() < 0.6 else str(r.choice([0, 1, 5, 300, -3]))
    return ("cmp", r.choice(["<", "<=", ">", ">=", "="]), a, b) if r.random() < 0.7 else ("cmp", r.choice(["<", "<=", ">", ">=", "="]), b, a)


def gen_rows(r): return ("rows", [(gen_cond(r, r.randrange(3)), gen(r, r.randrange(3))) for _ in range(r.randrange(1, 4))] + ([(None, gen(r, r.randrange(3)))] if r.random() < 0.8 else []))
def src_cond(c): return "(%s %s %s)" % (src(c[2]), c[1], src(c[3])) if c[0] == "cmp" else src(c[1]) if c[0] == "val" else "(%s %s %s)" % (src_cond(c[1]), c[0], src_cond(c[2]))
def src_body(e): return "".join("\n\t%s%s" % ("" if c is None else src_cond(c) + " : ", src(v)) for c, v in e[1]) if e[0] == "rows" else " " + src(e)


def ev_cond(c, env, hit):
    """条件が成り立つか(成り立つ = `!_` でない。`!_` との比べは外れ)"""
    if c[0] == "&": return ev_cond(c[1], env, hit) and ev_cond(c[2], env, hit)
    if c[0] == "|": return ev_cond(c[1], env, hit) or ev_cond(c[2], env, hit)
    if c[0] == "val": return ev(c[1], env, hit) is not None
    a, b = ev(c[2], env, hit), ev(c[3], env, hit)
    return a is not None and b is not None and {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "=": a == b}[c[1]]


def ev_body(e, env, hit):
    """枝は、条件の成り立った最初の行の値が、`!_` でも答え(2026-12-31 の決め)"""
    if e[0] != "rows": return ev(e, env, hit)
    return next((ev(v, env, hit) for c, v in e[1] if c is None or ev_cond(c, env, hit)), None)


def code(e, flags):
    sirzp_gen.CAP.clear()
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write("f : x y z ?%s\n\nf (@0x10000) (@0x10008) (@0x10010)\n" % src_body(e)); o, er = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er): rc = sign_asm.main([p, "--no-lint"] + flags)
    if rc: raise SystemExit("出せない: %s\n%s" % (src_body(e), er.getvalue()[-300:]))
    P = sirzp_gen.CAP[-1]
    return o.getvalue(), "pair" if "f" in P.iflagfns else "may" if P.maybe(("seq", [("id", "f")] + [("lit", 5)] * 3)) else "w1"      # 答えの種類: 対・1 語(印のビット列は `!_`)・1 語(`!_` にならない。印のビット列は最小値)


def main(n=40, seed=1):
    r = random.Random(seed); bad = runs = stops = 0
    for i, e in enumerate([parse(s) for s in FIX] + [gen(r, r.randrange(2, 5)) if k % 2 else gen_rows(r) for k in range(n)]):
        flags = ["--no-peephole", "--no-opt", "--no-range"] if i % 2 else []
        t, rk = code(e, flags); m = a64emu.Emu(t, b"", 100000); m.labels["_.main"] = m.labels["f"]
        for _ in range(60):
            env = {c: r.choice(EDGE) for c in "xyz"}
            if r.random() < 0.3: env["y"] = max(MIN, min(MAX, MIN - env["x"]))      # 和がちょうど最小値になる組
            hit = []; want = ev_body(e, env, hit); m.r = [0] * 31; m.sp = 0x7F000000; m.n = m.z = m.c = m.v = 0
            m.r[17] = m.r[16] = r.choice([0, 1])                                     # 印の残り物に頼らない
            for j, c in enumerate("xyz"): m.r[j] = env[c] & a64emu.M64
            why = m.run(); runs += 1
            if why != "ret":
                stops += 1
                if hit: continue
                got = "止まった(%s)" % why
            else:
                x0 = a64emu.s64(m.r[0])
                got = None if x0 == MIN and (rk == "may" or rk == "pair" and m.r[17] == 0) else x0
            if got != want:
                bad += 1
                if bad <= 5: print("食い違い:", src_body(e), flags, env, "正", want, "機械語", got)
    print("既定の形の算術の式と枝: %d 本・%d 回、最小値で止まった %d 回、食い違い %d" % (len(FIX) + n, runs, stops, bad)); return 1 if bad else 0


if __name__ == "__main__": sys.exit(main(*(int(a) for a in sys.argv[1:3])))
