"""formal/lean/SirZPF.lean の関数の本体の翻訳 `bodyF` を、今の sign_asm.py の既定の出力と並べて比べる。
自分への呼び・互いの呼び・末尾の呼び(輪と飛び)を含む乱数のプログラムの、どの関数も見る。関数の性質と仮引数の範囲は、処理系が決めた物をそのまま Lean へ渡し、
定理 `run_list` の前提の検査(`chkTab`・`chkCalls`)が通ることも見る。
旗は test_sirzpc_lean.py と同じで、ループ不変式の預け(`--no-hoist`)も切る。使い方: python3 test_sirzpf_lean.py [本数] [種](lean が PATH に無ければ飛ばす)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"
import random, re, sys
import test_sirzpk_lean as KT
C, E = KT.C, KT.E
E.G.FLAGS.append("--no-hoist")          # 輪で変わらない式を 1 回だけ求めて預けるのも、別の変換なので切る


def body(r, ar):
    """関数の本体: 枝の並び。値がそのまま呼びの行(末尾の呼び)も多めに"""
    def val(v):
        v = KT.with_calls(r, v, ar, 0.2)
        return ("call", r.randrange(len(ar)), None) if r.random() < 0.3 else v
    def fill(v):
        if v[0] != "call" or v[2] is not None: return v
        args = [KT.with_calls(r, E.gen(r, r.randrange(0, 3)), ar, 0.1) for _ in range(ar[v[1]])]
        args = [a if "var" in str(a) or a[0] == "lit" or a[0] == "neg" and a[1][0] == "lit" else ("var", 1) for a in args]
        if "var" not in str(args): args[0] = ("var", 0)
        return ("call", v[1], args)
    return [(None if c is None else once(KT.cond(r, c, ar)), fill(val(v))) for c, v in C.gen_r(r)]


def once(c):
    """負の字面とその字面を含む式の比べ `(-9) < (y + (-9))` は、共通部分式の預けが `--no-share` でも残るので外す"""
    if c[0] in ("and", "or"): return (c[0], once(c[1]), once(c[2]))
    return ("cmp", c[1], *(("lit", 4) if x[0] == "neg" and x[1][0] == "lit" and str(x) in str(y) else x for x, y in ((c[2], c[3]), (c[3], c[2])))) if c[0] == "cmp" else c


def gen_prog(r):
    ar = [r.randrange(1, 4) for _ in range(r.randrange(1, 4))]
    return ar, [[(None if c is None else names(c, n), names(v, n)) for c, v in body(r, ar)] for n in ar], [[r.choice([None, None, None, 0, 1, 7]) for _ in range(n)] for n in ar]


def names(t, n):
    """仮引数に無い名前を、ある名前へ読み替える"""
    if isinstance(t, tuple): return ("var", t[1] % n) if t[0] == "var" else tuple(names(x, n) for x in t)
    return [names(x, n) for x in t] if isinstance(t, list) else t


def text(ar, bs, top):
    return "\n".join("g%d : %s ?%s\n" % (i, " ".join("xyz"[:n]), C.src(b)) for i, (n, b) in enumerate(zip(ar, bs))) \
        + "".join("\ng%d %s\n" % (i, " ".join("(@%#x)" % (0x10000 + 8 * (3 * i + j)) if a is None else str(a) for j, a in enumerate(t))) for i, t in enumerate(top))


def bodies(ls, ar):
    """どの関数も、仮引数の str の後から、終わりの ldp の前まで"""
    out = []
    for i, n in enumerate(ar):
        a = ls.index("g%d:" % i); e = next((j for j in range(a + 1, len(ls)) if re.fullmatch(r"(g\d+|_\.main|\w+\.rec):|\.(globl|global|section).*", ls[j])), len(ls)); f = ls[a + 1:e]
        ret = f.index("ret"); s = f.index("mov x29, sp") + 1
        if f[s:s + n] != ["str x%d, [x29, #%d]" % (j, 16 + 8 * j) for j in range(n)]: raise SystemExit("仮引数の置き方が違う: %s" % f[:8])
        hot, head = f[s + n:ret - 1], None
        if hot and re.fullmatch(r"\.L\w+:", hot[0]): head = hot[0][:-1]
        h2, j = [], 0
        while j < len(hot):
            m = re.fullmatch(r"b g(\d+)", hot[j + 1]) if hot[j].startswith("ldp x29, x30") and j + 1 < len(hot) else None
            if m: h2.append("@tail " + m[1]); j += 2
            elif head and hot[j] == "b " + head: h2.append("@loop"); j += 1
            else: h2.append(hot[j]); j += 1
        out.append(E.seq(h2, f[ret + 1:]))
    return out


def table(P, ar, bs):
    """処理系が決めた性質を、Lean の関数の表(List Fn)に。値域の全部の範囲は「分からない」と同じ"""
    P.w1safe(); b = lambda x: "true" if x else "false"; rng = lambda x: "none" if x is None else "some (%d, %d)" % x
    pr = P.__dict__.get("prange", {}); fn = lambda i: "g%d" % i; vf = P.__dict__.get("vfret", {})
    return "[%s]" % ", ".join("{ ar := %d, G := [%s], R := %s, pr := %s, rm := %s, w1 := %s, rg := %s, nv := %s, sf := %s }" % (
        n, ", ".join(rng(pr.get(fn(i), {}).get("xyz"[j])) for j in range(n)), C.lean(bs[i]), b(fn(i) in P.iflagfns), b(P.ret_maybe.get(fn(i), False)), b(fn(i) in P._w1ret),
        rng(vf.get(fn(i), KT.TOP)), b(fn(i) in P.fret_none), sorted(P._w1safe.get(fn(i), ()))) for i, n in enumerate(ar))


HEAD = E.HEAD.replace("import SirZPE", "import SirZPF") + """def outP (L : List Fn) : IO Unit := do
  for f in List.range L.length do IO.println (";".intercalate ((codeF (attOf L) (progOf L) f).map shH))
  IO.println s!"{chkTab L} {chkCalls L}"
"""


def main(n=100, seed=1):
    if not E.LEAN or not os.path.exists(E.LEAN): print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    r = random.Random(seed); es = []
    for _ in range(n):
        ar, bs, top = gen_prog(r); t = text(ar, bs, top); w = bodies(E.G.compile_text(t), ar); es.append((t, w, table(E.G.CAP[-1], ar, bs)))
    got, err = E.run_lean(("SirZT", "SirZP", "SirZPE", "SirZPC", "SirZPF"), HEAD + "".join("#eval outP %s\n" % L for _, _, L in es))
    if len(got) != sum(len(w) + 1 for _, w, _ in es): print("Lean の出力が足りない:", got[-1:], err[-900:]); return 1
    bad = ng = far = k = 0; show = int(os.environ.get("SHOW", "3"))
    for t, w, L in es:
        out, ck = got[k:k + len(w)], got[k + len(w)]; k += len(w) + 1
        for i, (a, b) in enumerate(zip(w, out)):
            if a != b:
                bad += 1
                if bad <= show: print("食い違い: g%d\n%s" % (i, t), "\n  表:", L, "\n  asm :", a, "\n  lean:", b)
        if ck == "true false" and re.search(r"-?\b\d{12,18}\b", " ".join(re.findall(r"G := \[(.*?)\], R", L))): far += 1      # 足し引きの段だけで変わる仮引数: 処理系は呼びを 2^40 回までと置いて範囲を決める(affine_params)。検査は 1 段ずつ見るので通らない
        elif ck != "true true":
            ng += 1
            if ng <= show: print("表の検査に落ちた: %s\n%s" % (ck, t), "\n  表:", L)
    ws = [x for _, w, _ in es for x in w]
    print("既定の形の関数: プログラム %d 本・関数 %d 個(輪 %d・飛び %d・呼び %d)、食い違い %d、表の検査に落ちた %d(ほかに、呼びの回数の上限を使う範囲で、呼びの検査を通らない %d)"
          % (n, len(ws), *(sum(w.count(k) for w in ws) for k in ("loop", "tail", "bl ")), bad, ng, far)); return 1 if bad or ng else 0


if __name__ == "__main__":
    sys.exit(main(*(int(a) for a in sys.argv[1:3])))
