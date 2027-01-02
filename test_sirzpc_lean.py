"""formal/lean/SirZPC.lean の枝の翻訳 `rootW` が出す命令列(冷たい道の中身を含む)と、今の sign_asm.py の既定の出力を、乱数の行の並びで並べて比べる。
条件は、比べ(`< <= > >= =`・`!=`・連ねた比べ)・`&`・`|`・式の値。行の値は、式か、枝の入れ子。定理の前提の検査 `ckW` が通るかも見る(落ちた物は別に数え、多ければ失敗にする)。枝の条件で名前の範囲が絞られ、対や見張りが要らなくなる所も同じか見る。
旗は test_sirzpe_lean.py と同じ。枝をまたぐ共通部分式の預けは、処理系の付けた印を写し、読む前に必ず置いてあるか(`chkD`)も見る。使い方: python3 test_sirzpc_lean.py [本数] [種](lean が PATH に無ければ飛ばす)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"
import random, subprocess, sys, tempfile
import test_sirzpe_lean as E
E._cse_hook()

CMP = E.CMP


def gen_c(r, d):
    """条件: ("cmp", 記号, 左, 右)・("and"/"or", 条件, 条件)・("val", 式)"""
    if d and r.random() < 0.35: return (r.choice(["and", "or"]), gen_c(r, d - 1), gen_c(r, d - 1))
    q = r.random()
    con = lambda x: "var" not in str(x)                # 字面だけの条件・字面どうしの比べは、前段が畳む
    if q < 0.12: x = E.gen(r, r.randrange(1, 3)); return ("val", ("var", 0) if con(x) else x)
    op = r.choice(list(CMP)); v = ("var", r.randrange(3)); n = ("lit", r.choice([0, 1, 2, 3, 5, 9, 100]) if r.random() < 0.85 else r.choice(E.BIG))
    if r.random() < 0.25: n = ("neg", ("lit", max(n[1], 1)))
    if q < 0.5: a, b = v, n                                                      # 範囲の分かる形
    elif q < 0.62: a, b = v, ("var", r.randrange(3))
    elif q < 0.8: a, b = ("op", r.choice("+-"), *((v, n) if r.random() < 0.7 else (n, v))), r.choice([n, ("var", r.randrange(3)), ("lit", 4)])      # `x + 3 < 9`
    else: a, b = E.gen(r, r.randrange(0, 3), False), E.gen(r, r.randrange(0, 3), False)
    if con(a) and con(b): a = v
    if r.random() < 0.15: return ("ne", a, b) if r.random() < 0.7 else ("ne", b, a)
    if r.random() < 0.2:                                                         # 連ねた比べ(R119): 向きの揃った 3 項 `0 <= x < 9` か、`=` だけ。隣が字面どうしの物は、前段が畳む
        os_ = [r.choice(d) for d in [r.choice([["<", "<="], [">", ">="]])] * 2] if r.random() < 0.8 else ["="] * r.randrange(2, 4)
        ks = [r.choice([v, ("var", r.randrange(3)), n, E.gen(r, r.randrange(0, 3), False)]) for _ in range(len(os_) + 1)]
        for i in range(len(os_)):
            if con(ks[i]) and con(ks[i + 1]): ks[i + 1] = ("var", r.randrange(3))
        return ("ch", ks[0], list(zip(os_, ks[1:])))
    return ("cmp", op, a, b) if r.random() < 0.7 else ("cmp", op, b, a)


def gen_r(r, d=2):
    """行の並び [(条件, 値)]。値は、式か、行の並び(枝の入れ子)。既定の行の条件は None"""
    val = lambda: gen_r(r, d - 1) if d and r.random() < 0.2 else E.gen(r, r.randrange(0, 4), False)
    return [(gen_c(r, r.randrange(0, 3)), val()) for _ in range(r.randrange(1, 4))] + ([(None, E.gen(r, r.randrange(0, 4), False))] if r.random() < 0.8 else [])


def src_c(c):
    while c[0] in ("sh", "rf"): c = c[3]
    if c[0] == "cmp": return "(%s %s %s)" % (E.src(c[2]), c[1], E.src(c[3]))
    if c[0] == "ne": return "(%s != %s)" % (E.src(c[1]), E.src(c[2]))
    if c[0] == "ch": return "(%s%s)" % (E.src(c[1]), "".join(" %s %s" % (o, E.src(e)) for o, e in c[2]))
    return E.src(c[1]) if c[0] == "val" else "(%s %s %s)" % (src_c(c[1]), {"and": "&", "or": "|"}[c[0]], src_c(c[2]))


def lean_c(c):
    if c[0] == "cmp": return "(SirZP.Cn.val (SirZP.E.cmp .%s %s %s))" % (CMP[c[1]], E.lean(c[2]), E.lean(c[3]))
    if c[0] == "val" and c[1][0] == "neq": c = ("ne",) + c[1][1:]                  # 条件に置いた `!=`・連ねた比べは、値でなく条件の形で出る
    if c[0] == "val" and c[1][0] == "ch3": c = ("ch", c[1][3], [(c[1][1], c[1][4]), (c[1][2], c[1][5])])
    if c[0] == "ne": return "(SirZP.Cn.ne %s %s)" % (E.lean(c[1]), E.lean(c[2]))
    if c[0] == "ch": return "(SirZP.Cn.ch %s [%s])" % (E.lean(c[1]), ", ".join("(.%s, %s)" % (CMP[o], E.lean(e)) for o, e in c[2]))
    return "(SirZP.Cn.val %s)" % E.lean(c[1]) if c[0] == "val" else "(SirZP.Cn.%s %s %s)" % (c[0], lean_c(c[1]), lean_c(c[2]))


def src(rows, t="\n\t"): return "".join(t + ("" if c is None else src_c(c) + " : ") + (src(v, t + "\t") if isinstance(v, list) else E.src(v)) for c, v in rows)
def lean(rows):
    if not rows: return "SirZP.Rows.nil"
    c, v = rows[0]
    return "(SirZP.Rows.dflt %s)" % E.lean(v) if c is None else "(SirZP.Rows.row %s %s %s)" % (lean_c(c), lean(v) if isinstance(v, list) else "(SirZP.Rows.dflt %s)" % E.lean(v), lean(rows[1:]))


def body(t):
    """行の並びの関数 f の本体の命令。預けの印も覚え直す"""
    E.CSE.update(keys=[], slot={}, flag={}); return E.asm_body("f : x y z ?" + t)


def main(n=150, seed=1):
    if not E.LEAN or not os.path.exists(E.LEAN): print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    r = random.Random(seed); es = []
    for _ in range(n): E.pool(r); e = gen_r(r); w = body(src(e)); e = E.share(e); es.append((e, E.slots(w), "f" in E.G.CAP[-1].iflagfns))
    got, err = E.run_lean(("SirZT", "SirZP", "SirZPE", "SirZPC"), E.HEAD.replace("import SirZPE", "import SirZPC") + "def outW (me : Bool) (R : SirZP.Rows) : IO Unit := IO.println ((if @ckW { noCall with me := me } (@rootAwR { noCall with me := me } (fun _ => none) R) true (fun _ => none) R then \"\" else \"検査落ち \") ++ (if chkD 3 (@rootW ({ noCall with me := me }) 3 R) [some []] then \"\" else \"置く前に読む \") ++ \";\".intercalate ((@rootW { noCall with me := me } 3 R).map shH))\n"
                          + "".join("#eval outW %s %s\n" % ("true" if me else "false", lean(e)) for e, _, me in es))
    if len(got) != len(es): print("Lean の出力が足りない:", got[-1:], err[-900:]); return 1
    bad = out = 0; cse = sum("'rf'" in str(e) for e, _, _ in es)
    for (e, w, _), g in zip(es, got):
        if g.startswith("検査落ち"): out += 1      # 決して通らない行(`z < 3` の中の `z = 100`)で範囲の見積もりが粗くなり、処理系が余分な見張りを置く所。模型は見張りを持たず、前提の外と断る
        elif w != g:
            bad += 1
            if bad <= int(os.environ.get("SHOW", "3")): print("食い違い:", src(e), E.diff(w, g))
    print("既定の形の枝: 行の並び %d 個(共通部分式を預けて読む物 %d)、食い違い %d(ほかに、前提の検査を通らない %d)" % (n, cse, bad, out)); return 1 if bad or out > 1 + n // 300 else 0


if __name__ == "__main__":
    sys.exit(main(*(int(a) for a in sys.argv[1:3])))
