"""formal/lean/SirZPG.lean の、関数まるごとの並び `codeT`(仮引数を枠へ置く所・本体・`ret`・後ろに置く冷たい道の塊)を、今の sign_asm.py の既定の出力と、位置まで並べて比べる。
自分への呼び・互いの呼び・末尾の呼び(輪と飛び)を含む乱数のプログラムの、どの関数も見る。関数の性質と仮引数の範囲は、処理系が決めた物をそのまま Lean へ渡し、
定理 `flat_list`・`run_list` の前提の検査(`chkTab`・`chkCalls`)が通ることも見る。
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
        args = [KT.with_calls(r, E.gen(r, r.randrange(0, 3), False), ar, 0.1, True) for _ in range(ar[v[1]])]
        args = [a if "var" in str(a) or a[0] == "lit" or a[0] == "neg" and a[1][0] == "lit" else ("var", 1) for a in args]
        if "var" not in str(args): args[0] = ("var", 0)
        return ("call", v[1], args)
    def rows(R): return [(None if c is None else once(KT.cond(r, c, ar)), rows(v) if isinstance(v, list) else fill(val(v))) for c, v in R]      # 値は枝の入れ子のことがある
    return rows(C.gen_r(r))


def once(c):
    """負の字面とその字面を含む式の比べ `(-9) < (y + (-9))` は、共通部分式の預けが `--no-share` でも残るので外す"""
    if c[0] in ("and", "or"): return (c[0], once(c[1]), once(c[2]))
    if c[0] in ("ne", "ch"):                                                       # 連ねた比べ・`!=` は、負の字面を正に
        f = lambda x: ("lit", 4) if x[0] == "neg" and x[1][0] == "lit" else x
        return ("ne", f(c[1]), f(c[2])) if c[0] == "ne" else ("ch", f(c[1]), [(o, f(x)) for o, x in c[2]])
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
    """どの関数も、フレームを作った後から冷たい道の終わりまで。フレームを戻す命令は、続く `ret`・`b g` と合わせて 1 つに数える。
    本体の飛びと塊の中の飛びは相対、`b.vs`・合流点へ戻る `b`・輪の `b` は、関数の中の位置(@)で書く"""
    out = []
    for i, n in enumerate(ar):
        a = ls.index("g%d:" % i); e = next((j for j in range(a + 1, len(ls)) if re.fullmatch(r"(g\d+|_\.main|\w+\.rec):|\.(globl|global|section).*", ls[j])), len(ls)); f = ls[ls.index("mov x29, sp", a) + 1:e]
        u, pos = [], {}
        for l in f:
            if l.startswith("ldp x29, x30"): continue
            if l.endswith(":"): pos[l[:-1]] = len(u)
            else: u.append(l)
        end = u.index("ret"); r = []
        for k, l in enumerate(u):
            m = re.fullmatch(r"b\.vs (\S+)|b (\.L\w+)", l); t = re.fullmatch(r"b g(\d+)", l)
            if t: r.append("tail " + t[1])
            elif l == "ret": r.append("ret")
            elif m and (m[1] or pos[m[2]] <= k): r.append("%s @%d" % ("b.vs" if m[1] else "b", pos[m[1] or m[2]]))
            else: r.append(E.ins(l, lambda x, k=k: str(pos[x] - k)))
        out.append(";".join(r))
    return out


def table(P, ar, bs):
    """処理系が決めた性質を、Lean の関数の表(List Fn)に。値域の全部の範囲は「分からない」と同じ"""
    P.w1safe(); b = lambda x: "true" if x else "false"; rng = lambda x: "none" if x is None else "some (%d, %d)" % x
    pr = P.__dict__.get("prange", {}); fn = lambda i: "g%d" % i; vf = P.__dict__.get("vfret", {})
    return "[%s]" % ", ".join("{ ar := %d, G := [%s], R := %s, pr := %s, rm := %s, w1 := %s, rg := %s, nv := %s, sf := %s }" % (
        n, ", ".join(rng(pr.get(fn(i), {}).get("xyz"[j])) for j in range(n)), C.lean(bs[i]), b(fn(i) in P.iflagfns), b(P.ret_maybe.get(fn(i), False)), b(fn(i) in P._w1ret),
        rng(vf.get(fn(i), KT.TOP)), b(fn(i) in P.fret_none), sorted(P._w1safe.get(fn(i), ()))) for i, n in enumerate(ar))


def entry(P, ar):
    """答えを対でも 1 語の値でも返さないのに、範囲の下の端が最小値の関数。最小値は、答えに着く前に、受けられない口の入口か計算の所で止まる(罠 7)。
    模型の表は「最小値が来ないのは、呼ぶ側が入口で止めるから」を持たないので、定理の前提から外れる"""
    fn = lambda i: "g%d" % i; vf = P.__dict__.get("vfret", {})
    return {i for i in range(len(ar)) if fn(i) not in P.iflagfns and fn(i) not in P._w1ret and not P.ret_maybe.get(fn(i), False) and fn(i) not in P.fret_none and vf.get(fn(i), KT.TOP)[0] == KT.TOP[0]}


HEAD = E.HEAD.replace("import SirZPE", "import SirZPG") + """def shT (hd : Nat) : T → String
  | .h (.loop _) => s!"b @{hd}" | .h x => shH x | .bvs t => s!"b.vs @{t}" | .c x => shJ x | .bk t => s!"b @{t}" | .ret => "ret"
def outP (L : List Fn) : IO Unit := do
  for f in List.range L.length do IO.println (";".intercalate ((codeT (attOf L) (progOf L) f).map (shT ((progOf L).ar f))))
  IO.println s!"{chkTab L} {chkCalls L}"
"""


def main(n=100, seed=1):
    if not E.LEAN or not os.path.exists(E.LEAN): print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    r = random.Random(seed); es = []
    no = 0
    while len(es) < n:
        ar, bs, top = gen_prog(r); t = text(ar, bs, top); ls = E.G.compile_text(t)
        if not ls:                                                                   # 処理系が断る形(消えうる実引数と `(g x) | y` を並べて渡す物)は引き直す
            no += 1
            if no > 5 + n // 5: print("断った物が多すぎる: %d" % no, t); return 1
            continue
        w = bodies(ls, ar); es.append((t, w, table(E.G.CAP[-1], ar, bs), entry(E.G.CAP[-1], ar)))
    got, err = E.run_lean(("SirZT", "SirZP", "SirZPE", "SirZPC", "SirZPF", "SirZPG"), HEAD + "".join("#eval outP %s\n" % L for _, _, L, _ in es))
    if len(got) != sum(len(w) + 1 for _, w, _, _ in es): print("Lean の出力が足りない:", got[-1:], err[-900:]); return 1
    bad = ng = far = stp = k = 0; show = int(os.environ.get("SHOW", "3"))
    for t, w, L, odd in es:
        out, ck = got[k:k + len(w)], got[k + len(w)]; k += len(w) + 1
        for i, (a, b) in enumerate(zip(w, out)):
            if a != b and i not in odd:
                bad += 1
                if bad <= show: print("食い違い: g%d\n%s" % (i, t), "\n  表:", L, E.diff(a, b))
        if ck == "true false" and re.search(r"-?\b\d{12,18}\b", " ".join(re.findall(r"G := \[(.*?)\], R", L))): far += 1      # 足し引きの段だけで変わる仮引数: 処理系は呼びを 2^40 回までと置いて範囲を決める(affine_params)。検査は 1 段ずつ見るので通らない
        elif ck == "false true" and odd: stp += 1
        elif ck != "true true":
            ng += 1
            if ng <= show: print("表の検査に落ちた: %s\n%s" % (ck, t), "\n  表:", L)
    ws = [x for _, w, _, _ in es for x in w]
    print("既定の形の関数: プログラム %d 本・関数 %d 個(輪 %d・飛び %d・呼び %d・冷たい道 %d)、食い違い %d、表の検査に落ちた %d(ほかに、呼びの回数の上限を使う範囲で、呼びの検査を通らない %d、最小値を入口で止める関数のある物 %d、処理系が断って引き直した %d)"
          % (n, len(ws), sum(x.startswith("b @") for w in ws for x in w.split(";ret")[0].split(";")), *(sum(w.count(k) for w in ws) for k in ("tail", "bl ", "b.vs")), bad, ng, far, stp, no)); return 1 if bad or ng else 0


if __name__ == "__main__":
    sys.exit(main(*(int(a) for a in sys.argv[1:3])))
