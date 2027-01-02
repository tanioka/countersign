"""formal/lean/SirZPC.lean の枝の翻訳のうち、ほかの関数への呼びを含む物を、今の sign_asm.py の既定の出力と並べて比べる。
呼び先の性質(答えを対で返すか・`!_` になりうるか・範囲・最小値を渡してよい口)は、処理系が決めた物をそのまま Lean へ渡す。
関数の最後の仕事になる呼び(枝の値が呼びそのもの)は、飛びになる別の形なので入れない。旗は test_sirzpc_lean.py と同じ。
使い方: python3 test_sirzpk_lean.py [本数] [種](lean が PATH に無ければ飛ばす)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"
import random, sys
import test_sirzpc_lean as C
E = C.E
TOP = (-(1 << 63), (1 << 63) - 1)


def with_calls(r, e, ar, p, arg=False):
    """式 e の所々を、関数 g0〜 への呼びに替える。arg は、e が実引数の中か(そこの `a | (g b)` は、前段が場合分けに開くので、呼びを入れない)"""
    if e in E.POOL and r.random() < 0.9: return e                       # 使い回す式は、そのまま残す(呼びを入れると、共通部分式でなくなる)
    if r.random() < p:
        f = r.randrange(len(ar)); args = [with_calls(r, E.gen(r, r.randrange(0, 3), False), ar, p * 0.5, True) for _ in range(ar[f])]
        args = [a if "var" in str(a) or a[0] == "lit" or a[0] == "neg" and a[1][0] == "lit" else ("var", 1) for a in args]      # 字面だけの計算・字面だけの実引数の呼びは、前段が畳む
        if "var" not in str(args): args[0] = ("var", 2)
        return ("call", f, args)
    if e[0] in ("op", "vcmp"): return (e[0], e[1], with_calls(r, e[2], ar, p, arg), with_calls(r, e[3], ar, p, arg))
    if e[0] == "neq": return ("neq", with_calls(r, e[1], ar, p, arg), with_calls(r, e[2], ar, p, arg))
    if e[0] == "ch3": return e[:3] + tuple(with_calls(r, x, ar, p, arg) for x in e[3:])
    if arg and e[0] == "alt": return e
    if e[0] in ("sel", "alt"):
        a, b = with_calls(r, e[1], ar, p, arg), with_calls(r, e[2], ar, p, arg)
        if "call" in str(b) and "call" not in str(a): a = ("op", "/", a, ("var", r.randrange(3)))       # 左が必ず値だと、右の実引数が消えうる呼びは、前段が捨てる
        return (e[0], a, b)
    if e[0] == "neg" and e[1][0] != "lit": return ("neg", with_calls(r, e[1], ar, p, arg))
    return e


def cond(r, c, ar):
    if c[0] == "or" and c[1][0] == "val" and c[1][1][0] == "var": c = ("or", ("cmp", "<", c[1][1], ("lit", 5)), c[2])      # `y | (g (x < 3))`: 左は必ず値なので、右の実引数が消えうる呼びは、前段が捨てる
    if c[0] in ("and", "or"): return (c[0], cond(r, c[1], ar), cond(r, c[2], ar))
    if c[0] == "ne": return ("ne", with_calls(r, c[1], ar, 0.12), with_calls(r, c[2], ar, 0.12))
    if c[0] == "ch": return ("ch", with_calls(r, c[1], ar, 0.12), [(o, with_calls(r, e, ar, 0.12)) for o, e in c[2]])
    return (c[0], c[1], with_calls(r, c[2], ar, 0.12), with_calls(r, c[3], ar, 0.12)) if c[0] == "cmp" else ("val", with_calls(r, c[1], ar, 0.2))


def val(r, e, ar):
    """値そのものの呼びは飛びになる(`test_sirzpf_lean.py` が見る)ので、算術に包む。`c & v`・`a | b` の選ばれる側も同じ"""
    def keep(e):
        if e[0] == "call": return ("op", r.choice("+-*"), e, ("var", 0))
        return ("sel", e[1], keep(e[2])) if e[0] == "sel" else ("alt", keep(e[1]), keep(e[2])) if e[0] == "alt" else e
    return keep(with_calls(r, e, ar, 0.25))


def gen_prog(r):
    E.pool(r, 0.5)
    ar = [r.randrange(1, 4) for _ in range(r.randrange(1, 4))]
    gs = [E.src(v) if r.random() < 0.6 else C.src(C.gen_r(r)) for v in (E.gen(r, r.randrange(0, 3)) for _ in ar)]
    while True:
        def go(R): return [(None if c is None else cond(r, c, ar), go(v) if isinstance(v, list) else val(r, v, ar)) for c, v in R]
        rows = go(C.gen_r(r))
        if "call" in str(rows): return ar, gs, rows


def text(ar, gs, rows):
    """g の仮引数は、先頭の ar 個の名前。ほかの名前は x に読み替える"""
    import re
    out = []
    for i, (n, g) in enumerate(zip(ar, gs)):
        ps = "xyz"[:n]; out.append("g%d : %s ? %s\n" % (i, " ".join(ps), re.sub(r"[xyz]", lambda m: m[0] if m[0] in ps else "x", g)))
    return "\n".join(out) + "\nf : x y z ?%s" % C.src(rows)


def att(P, n):
    b = lambda s: "fun f => [%s].getD f false" % ", ".join("true" if "g%d" % i in s else "false" for i in range(n))
    P.w1safe(); rg = [P.__dict__.get("vfret", {}).get("g%d" % i, TOP) for i in range(n)]
    rm = {"g%d" % i for i in range(n) if P.ret_maybe.get("g%d" % i, False)}
    return ("{ pr := %s, rm := %s, w1 := %s, rg := fun f => [%s].getD f none, sf := fun f i => ([%s].getD f []).contains i, slf := 99, me := %s : Att }") % (b(P.iflagfns), b(rm), b(P._w1ret),
        ", ".join("none" if x is None else "some (%d, %d)" % x for x in rg), ", ".join(str(sorted(P._w1safe.get("g%d" % i, ()))) for i in range(n)), "true" if "f" in P.iflagfns else "false")


def main(n=150, seed=1):
    if not E.LEAN or not os.path.exists(E.LEAN): print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    r = random.Random(seed); es = []; no = 0
    while len(es) < n:
        ar, gs, rows = gen_prog(r); t = text(ar, gs, rows)
        E.CSE.update(keys=[], slot={}, flag={})
        try: w = E.slots(E.asm_body(t)); rows = E.share(rows)
        except ValueError:                                                           # 処理系が断る形は引き直す
            no += 1
            if no > 5 + n // 5: print("断った物が多すぎる: %d" % no, t); return 1
            continue
        es.append((t, rows, att(E.G.CAP[-1], len(ar)), w))
    got, err = E.run_lean(("SirZT", "SirZP", "SirZPE", "SirZPC"), E.HEAD.replace("import SirZPE", "import SirZPC") + "def outK (A : Att) (R : SirZP.Rows) : IO Unit := IO.println ((if @ckW A (@rootAwR A (fun _ => none) R) true (fun _ => none) R then \"\" else \"検査落ち \") ++ (if chkD 3 (@rootW (A) 3 R) [some []] then \"\" else \"置く前に読む \") ++ \";\".intercalate ((@rootW A 3 R).map shH))\n"
                          + "".join("#eval outK %s %s\n" % (a, C.lean(e)) for _, e, a, _ in es))
    if len(got) != len(es): print("Lean の出力が足りない:", got[-1:], err[-900:]); return 1
    bad = 0
    for (t, e, a, w), g in zip(es, got):
        if w != g:
            bad += 1
            if bad <= int(os.environ.get("SHOW", "3")): print("食い違い:", t, "\n  性質:", a, E.diff(w, g))
    print("既定の形の呼びを含む枝: %d 本(呼び %d 個。共通部分式を預けて読む物 %d)、食い違い %d(ほかに、処理系が断って引き直した %d)" % (n, sum(w.count("bl ") for *_, w in es), sum("'rf'" in str(e) for _, e, _, _ in es), bad, no)); return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(*(int(a) for a in sys.argv[1:3])))
