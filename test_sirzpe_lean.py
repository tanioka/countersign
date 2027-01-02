"""formal/lean/SirZPE.lean の式の翻訳 `rootP` が出す命令列(冷たい道の中身を含む)と、今の sign_asm.py の既定の出力を、乱数の式で並べて比べる。
既定の形 = Int の最小値を値の語と印 x17 の対で運ぶ(2026-12-29 から)。`--no-peephole --no-opt --no-range`、深さの検査なし。
式は、名前(仮引数)・字面(大きな物も)・符号・`+ - * / %`・比べの値(`(x < 3) + 1`・`(x != y) + 1`・`(0 < x < 9) + 1`)・選ぶ演算(`(c & v) + 1`・`(a | b) + 1`)。使い方: python3 test_sirzpe_lean.py [本数] [種](lean が PATH に無ければ飛ばす)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"
import random, re, shutil, subprocess, sys, tempfile
import sirzp_gen as G

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
CMP = {"<": "lt", "<=": "le", ">": "gt", ">=": "ge", "=": "eq"}
OPS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "mod"}


M = (1 << 63) - 1
BIG = [65535, 65536, 65537, 70000, 1 << 32, (1 << 32) - 1, 5000000000, 1 << 47, (1 << 48) - 1, 0x1234000056780000, 1 << 62, M >> 1, M // 3, M - 65536, M - 1, M]


def lit(r):
    """字面。大きな物(機械語では 2〜4 命令)も混ぜる"""
    q = r.random(); return r.choice([0, 1, 1, 2, 3, 5, 7, 100]) if q < 0.8 else r.choice(BIG) if q < 0.95 else r.randrange(1 << r.randrange(16, 63))


POOL = []                                     # 何度も使い回す算術の式(共通部分式の預けを起こす。枝の試験だけが使う)


def pool(r, often=0.7):
    """使い回す式を決め直す。大きさが 5 以上の算術で、割る数は 0・-1 でない字面(sign_fuse の `_arith_ok`)"""
    v = lambda: ("var", r.randrange(3)); n = lambda: ("lit", r.choice([2, 3, 5, 7, 100, 300, 65536, 1 << 62]))
    def one(d):
        if d == 0: return v() if r.random() < 0.7 else n()
        o = r.choice("+-*+-*/%"); return ("op", o, one(d - 1) if r.random() < 0.8 else v(), n() if o in "/%" else one(r.randrange(d)))
    a = ("op", r.choice("+-*"), one(1), v()); POOL[:] = [a, ("op", r.choice("+-*/%"), a, n()), ("op", r.choice("+-*"), one(1), one(1))][:r.randrange(1, 4)] if r.random() < often else []


def gen(r, d, root=True):
    if POOL and r.random() < 0.3: return r.choice(POOL)
    if d == 0 or r.random() < 0.15:
        q = r.random()
        if q < 0.6: return ("var", r.randrange(3))
        n = lit(r); return ("lit", n) if q < 0.85 else ("neg", ("lit", max(n, 1)))
    if r.random() < 0.12:
        a = gen(r, d - 1, False); return a if a[0] == "neg" and a[1][0] == "lit" else ("neg", a)
    if r.random() < 0.15:                                                       # 比べの値 `(x < 3) + 1`。字面どうしは前段が畳み、`(7 / 0) < y` は必ず `!_` と見て実引数から消す
        q = r.random(); k = 3 if q < 0.25 else 2
        a, b, *e = (("lit", 3) if "var" not in str(x) and x[0] not in ("lit", "neg") else x for x in [gen(r, d - 1, False) for _ in range(k)])
        if k == 3 or q < 0.5:                                                   # `!=` の値と、3 項の連ねた比べの値。字面どうしが隣り合う物は、前段が畳む
            if "var" not in str(a): a = ("var", r.randrange(3))
            if k == 2: return ("neq", a, b)
            if "var" not in str(b): b = ("var", r.randrange(3))
            os_ = r.choice([["<", "<="], [">", ">="], ["="]]); return ("ch3", r.choice(os_), r.choice(os_), a, b, e[0])
        return ("vcmp", r.choice(list(CMP)), a if "var" in str(a) + str(b) else ("var", r.randrange(3)), b)
    if not root and r.random() < 0.25:                                            # 選ぶ演算 `(c & v) + 1`・`(a | b) + 1`。根(関数の答え)に直に置いた物は、処理系が別の並びで出す
        a, b = gen(r, d - 1, False), gen(r, d - 1, False); return (r.choice(["sel", "alt"]), a if "var" in str(a) else ("var", r.randrange(3)), b if "var" in str(b) or b[0] in ("lit", "neg") else ("lit", 3))      # 字面だけの計算は、`x & (1 / 0)` のように必ず `!_` だと前段が消す
    return ("op", r.choice("++--**//%"), gen(r, d - 1, False), gen(r, d - 1, False))


def flip(op, a, b):
    """単位の形(#313 のオ): 字面の 0・1 が左の `0 < x`・`1 <= x` は、読む段で `x > 0`・`x >= 1` と同じ木になる(答えは x)"""
    n = 0 if a == ("neg", ("lit", 0)) else a[1] if a[0] == "lit" else None; lit = b[0] == "lit" or b[0] == "neg" and b[1][0] == "lit"
    return ({"<": ">", "<=": ">=", ">": "<", ">=": "<="}[op], b, a) if not lit and (n == 0 and op != "=" or n == 1 and op in ("<=", ">=")) else (op, a, b)


def src(e):
    if e[0] in ("sh", "rf"): return src(e[3])
    if e[0] == "var": return "xyz"[e[1]]
    if e[0] == "lit": return str(e[1])
    if e[0] == "neg": return "(-%s)" % src(e[1])
    if e[0] == "call": return "(g%d %s)" % (e[1], " ".join(src(a) for a in e[2]))
    if e[0] == "neq": return "(%s != %s)" % (src(e[1]), src(e[2]))
    if e[0] == "ch3": return "(%s %s %s %s %s)" % (src(e[3]), e[1], src(e[4]), e[2], src(e[5]))
    if e[0] in ("sel", "alt"): return "(%s %s %s)" % (src(e[1]), "&" if e[0] == "sel" else "|", src(e[2]))
    return "(%s %s %s)" % (src(e[2]), e[1], src(e[3]))


# ---- 共通部分式(sign_fuse.share_exprs)の預け: 処理系が付けた印を、こちらの式の木に写す ----
CSE = {"keys": [], "slot": {}, "flag": {}}


def _cse_hook():
    """枝の関数 f に付いた印(式ごとの鍵)と、預け場所・印のスロットを覚える"""
    import sign_fuse, sign_asm
    se, rs = sign_fuse.share_exprs, next(c for c in vars(sign_asm).values() if isinstance(c, type) and "reserve_shared" in vars(c))
    rs_ = rs.reserve_shared
    def share_exprs(nodes):
        out = se(nodes)
        for d in out:
            if isinstance(d, tuple) and d[0] == "def":
                ks = {}
                def walk(t):
                    if isinstance(t, tuple) and t[:1] == ("block",) and len(t) > 3 and t[2] == "sh" and "#" in str(t[3]): ks[t[3]] = tree(t[1])
                    if isinstance(t, (tuple, list)):
                        for x in t: walk(x)
                walk(d); CSE["keys"].append((d[1], [(k, ks[k]) for k in sorted(ks, key=lambda k: int(k.rsplit("#", 1)[1]))]))
        return out
    def reserve(self, body):
        rs_(self, body); CSE["slot"][self.name] = dict(self.cse); CSE["flag"][self.name] = dict(self.cse_f)
    sign_fuse.share_exprs, rs.reserve_shared = share_exprs, reserve


def tree(t):
    """処理系の算術の木を、こちらの書き方に"""
    while t[0] == "block": t = t[1]
    if t[0] == "id": return ("name", t[1])
    if t[0] == "lit": return ("lit", t[1])
    if t[0] == "neg": return ("neg", tree(t[1]))
    return ("op", t[1], tree(t[2]), tree(t[3]))


def bare(e):
    """印を外した式"""
    if e[0] in ("sh", "rf"): return bare(e[3])
    return tuple(bare(x) if isinstance(x, tuple) else x for x in e)


def share(t, fn="f", names="xyz"):
    """木 t(式・条件・行の並び)に、関数 fn の預けの印を付ける。同じ式のうち、初めに求める所が `sh`、後は `rf`"""
    ks = dict(CSE["keys"]).get(fn, []); slot, flag = CSE["slot"].get(fn, {}), CSE["flag"].get(fn, {})
    nm = lambda e: ("var", names.index(e[1])) if e[0] == "name" else tuple(nm(x) if isinstance(x, tuple) else x for x in e)
    for i, (k, key) in enumerate(ks):
        key, seen = nm(key), []
        def rep(x):
            if isinstance(x, list): return [rep(y) for y in x]
            if not isinstance(x, tuple): return x
            if x and x[0] in ("op", "sh", "rf") and bare(x) == key:
                seen.append(1); return ("sh" if len(seen) == 1 else "rf", i, k in flag, x)
            return tuple(rep(y) for y in x)
        t = rep(t)
    return t


def slots(w, fn="f", n=3):
    """枠の番号を模型の番号に: 預け場所は 1000 + 2i(印は隣)、一時の枠は預け場所の数だけ前へ"""
    ks = [k for k, _ in dict(CSE["keys"]).get(fn, [])]; slot, flag = CSE["slot"].get(fn, {}), CSE["flag"].get(fn, {})
    to = {slot[k]: 1000 + 2 * i for i, k in enumerate(ks) if k in slot}; to.update({flag[k]: 1001 + 2 * i for i, k in enumerate(ks) if k in flag})
    s = len(slot) + len(flag)
    return re.sub(r"\b(str|ldr) (\d+) (\d+)", lambda m: "%s %s %d" % (m[1], m[2], to.get(int(m[3]), int(m[3]) - s if int(m[3]) >= n + s else int(m[3]))), w)


def lean(e):
    if e[0] in ("sh", "rf"): return "(SirZP.E.%s %d %s %s)" % (e[0], e[1], "true" if e[2] else "false", lean(e[3]))
    if e[0] in ("var", "lit"): return "(SirZP.E.%s %d)" % e
    if e[0] == "neg": return "(SirZP.E.neg %s)" % lean(e[1])
    if e[0] == "call":
        c = "SirZP.E.anil"
        for a in reversed(e[2]): c = "(SirZP.E.acons %s %s)" % (lean(a), c)
        return "(SirZP.E.callN %d %s)" % (e[1], c)
    if e[0] == "vcmp": o, a, b = flip(*e[1:]); return "(SirZP.E.cmp .%s %s %s)" % (CMP[o], lean(a), lean(b))
    if e[0] == "neq": return "(SirZP.E.neV %s %s)" % (lean(e[1]), lean(e[2]))
    if e[0] == "ch3": return "(SirZP.E.ch3 .%s .%s %s %s %s)" % (CMP[e[1]], CMP[e[2]], lean(e[3]), lean(e[4]), lean(e[5]))
    if e[0] in ("sel", "alt"): return "(SirZP.E.%s %s %s)" % (e[0], lean(e[1]), lean(e[2]))
    return "(SirZP.E.op .%s %s %s)" % (OPS[e[1]], lean(e[2]), lean(e[3]))


def ins(l, rel):
    """命令 1 つの共通の書き方(飛び先は rel(ラベル) で相対に)"""
    r = lambda x: x[1:]
    m = re.fullmatch(r"(ldr|str) (x\d+), \[x29, #(\d+)\]", l)
    if m: return "%s %s %d" % (m[1], r(m[2]), (int(m[3]) - 16) // 8)
    m = re.fullmatch(r"mov (x\d+), #(-?\d+)", l)
    if m: return "movi %s %s" % (r(m[1]), m[2])
    m = re.fullmatch(r"movn (x\d+), #(0x[0-9a-f]+|0)", l)
    if m: return "movi %s %d" % (r(m[1]), -int(m[2], 0) - 1)
    m = re.fullmatch(r"movz (x\d+), #0x8000, lsl #48", l)
    if m: return "movz " + r(m[1])
    m = re.fullmatch(r"ccmp xzr, (x\d+), #1, (vc|eq)", l)
    if m: return "ccmp%s %s" % (m[2], r(m[1]))
    m = re.fullmatch(r"csel (x\d+), (x\d+), (x\d+), eq", l)
    if m: return "cseleq %s %s %s" % (r(m[1]), r(m[2]), r(m[3]))
    m = re.fullmatch(r"cset (x\d+), eq", l)
    if m: return "cseteq " + r(m[1])
    if l[:1] == "@": return l[1:]                            # 末尾の呼び(test_sirzpf_lean.py が印にした物)
    if l == "adrp x12, _sign_iovf": return "adrp"
    m = re.fullmatch(r"str (x1[34]), \[x12, :lo12:_sign_iovf\]", l)
    if m: return "iovf " + r(m[1])
    if l == "b.eq .Ltrap_intmin": return "trapeq"
    if l in ("cbnz x17, .Ltrap_intmin", "cbnz x14, .Ltrap_intmin"): return "trapnz " + l[6:8]
    m = re.fullmatch(r"bl g(\d+)", l)
    if m: return "bl " + m[1]
    m = re.fullmatch(r"cbz (x\d+), \.Ltrap_intmin", l)
    if m: return "cbzT " + r(m[1])
    m = re.fullmatch(r"(tbnz|tbz) (x\d+), #63, (\S+)", l)
    if m: return "%s %s %s" % (m[1], r(m[2]), rel(m[3]))
    m = re.fullmatch(r"(cbnz|cbz) (x\d+), (\S+)", l)
    if m: return "%s %s %s" % (m[1], r(m[2]), rel(m[3]))
    m = re.fullmatch(r"(b|b\.\w+) (\.L\w+)", l)
    if m: return "%s %s" % (m[1], rel(m[2]))
    m = re.fullmatch(r"cmp (x\d+), (x\d+), asr #63", l)
    if m: return "cmpasr %s %s" % (r(m[1]), r(m[2]))
    m = re.fullmatch(r"(\w+) ((?:[x#]\d+(?:, )?)+)", l)
    if m: return "%s %s" % (m[1], " ".join(x[1:] if x[0] == "x" else x for x in m[2].split(", ")))
    raise SystemExit("知らない命令: " + l)


def asm(e): return asm_body("f : x y z ? %s" % src(e))
def asm_body(t):
    """定義 t の関数 f の本体(仮引数の str の後から ldp の前まで)。`b.vs` は冷たい道の中身を角括弧に入れて添える"""
    ls = G.func(G.compile_text(t + "\n\nf (@0x10000) (@0x10008) (@0x10010)\n"))
    a = ls.index("mov x29, sp") + 4; z = next(i for i, l in enumerate(ls) if l.startswith("ldp x29, x30"))
    return seq(ls[a:z], ls[ls.index("ret") + 1:])


def seq(hot, cold):
    """ふつうの道の命令の並び hot を 1 行に。cold は関数の後ろの冷たい道"""
    def pos(seq):
        p, n = {}, 0
        for l in seq:
            if l.endswith(":"): p[l[:-1]] = n
            else: n += 1
        return p
    hp, heads = pos(hot), [re.fullmatch(r"b\.vs (\S+)", l)[1] for l in hot if l.startswith("b.vs ")]
    out, k = [], 0
    for l in hot:
        if l.endswith(":"): continue
        m = re.fullmatch(r"b\.vs (\S+)", l)
        if m:
            i = cold.index(m[1] + ":"); j = next((q for q in range(i + 1, len(cold)) if cold[q][:-1] in heads), len(cold))
            blk = cold[i + 1:j]; cp = pos(blk); c, n = [], 0
            for x in blk:
                if x.endswith(":"): continue
                b = re.fullmatch(r"b (\S+)", x)
                if b and b[1] not in cp:
                    if hp.get(b[1]) != k + 2: raise SystemExit("冷たい道の戻り先が 2 つ先でない: %s" % x)
                    c.append("done")
                else: c.append(ins(x, lambda t, n=n: str(cp[t] - n)))
                n += 1
            out.append("cold[" + ",".join(c) + "]")
        else: out.append(ins(l, lambda t: str(hp[t] - k)))
        k += 1
    return ";".join(out)


HEAD = r'''import SirZPE
open SirZT SirZP
def shC : Cond → String
  | .ne => "ne" | .eq => "eq" | .vs => "vs" | .lt => "lt" | .ge => "ge" | .gt => "gt" | .le => "le"
def shI : I → String
  | .movz d => s!"movz {d}" | .mov d a => s!"mov {d} {a}" | .cmpR a b => s!"cmp {a} {b}" | .cmpI a n => s!"cmp {a} #{n}"
  | .cmpAsr a b _ => s!"cmpasr {a} {b}" | .adds d a b => s!"adds {d} {a} {b}" | .subs d a b => s!"subs {d} {a} {b}"
  | .mul d a b => s!"mul {d} {a} {b}" | .smulh d a b => s!"smulh {d} {a} {b}" | .sdiv d a b => s!"sdiv {d} {a} {b}"
  | .csel d a b .eq => s!"cseleq {d} {a} {b}"
  | .msub d a b c => s!"msub {d} {a} {b} {c}" | .bc c t => s!"b.{shC c} {t}" | .b t => s!"b {t}" | .movi d n => s!"movi {d} {n}"
  | .str a k => s!"str {a} {k}" | .ldr d k => s!"ldr {d} {k}" | .neg d a => s!"neg {d} {a}"
  | .ccmpVc a => s!"ccmpvc {a}" | .ccmpEq a => s!"ccmpeq {a}" | .adrpI => "adrp" | .strF => "iovf 13" | _ => "?"
def shJ : J → String
  | .i x => shI x | .tbnz a t => s!"tbnz {a} {t}" | .tbz a t => s!"tbz {a} {t}" | .cbz a t => s!"cbz {a} {t}" | .cbnz a t => s!"cbnz {a} {t}"
  | .subR d a b => s!"sub {d} {a} {b}" | .addR d a b => s!"add {d} {a} {b}" | .back t => s!"back {t}" | .done => "done" | .cbzT a => s!"cbzT {a}"
  | .mov0 d => s!"movi {d} 0" | .mov1 d => s!"movi {d} 1" | .cmn1 a => s!"cmn {a} #1" | .csetEq d => s!"cseteq {d}"
  | .subI1 d a => s!"sub {d} {a} #1" | .addI1 d a => s!"add {d} {a} #1" | .strF14 => "iovf 14"
def shH : H → String
  | .stC k q _ => if q then s!"str 17 {cv k + 1}" else s!"str 0 {cv k}" | .ldC k _ _ => s!"ldr 0 {cv k}"
  | .j x => shJ x | .trapEq => "trapeq" | .trapNz r => s!"trapnz {r}" | .call f => s!"bl {f}" | .tail f _ => s!"tail {f}" | .loop _ => "loop" | .cold _ g aw => "cold[" ++ ",".intercalate ((coldCode g aw).toList.map shJ) ++ "]"
instance noCall : Att := ⟨fun _ => true, fun _ => true, fun _ => false, fun _ => none, fun _ _ => false, 0, false⟩          -- 呼びの無い式では使わない
def out (e : SirZP.E) : IO Unit := IO.println (";".intercalate ((rootP (fun _ => none) 3 e).map shH))
'''


def run_lean(mods, text):
    """Lean の源 text を走らせた出力の行と、誤りの文。SIRZ_OLEAN があれば、組み立て済みの olean を使う"""
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ); pre = os.environ.get("SIRZ_OLEAN")
        env["LEAN_PATH"] = d + (os.pathsep + pre if pre else "")
        for m in mods:
            if not pre: subprocess.run([LEAN, "-o", os.path.join(d, m + ".olean"), os.path.join(HERE, "formal/lean/%s.lean" % m)], check=True, capture_output=True, env=env)
        f = os.path.join(d, "T.lean"); open(f, "w").write(text)
        res = subprocess.run([LEAN, f], capture_output=True, text=True, env=env)
    return [l for l in res.stdout.split("\n") if l], res.stdout[-400:] + res.stderr


def diff(w, g):
    """食い違いの始まりの前後だけ(飛び先の数だけの違いは、後の食い違いの結果なので飛ばす)"""
    a, b = w.split(";"), g.split(";"); i = next((i for i, (x, y) in enumerate(zip(a, b)) if re.sub(r"^(c?b\S*.*?) @?\d+$", r"\1", x) != re.sub(r"^(c?b\S*.*?) @?\d+$", r"\1", y)), min(len(a), len(b))); z = slice(max(i - 20, 0), i + 16)
    return "\n  %d 番目から\n  asm : %s\n  lean: %s" % (i, ";".join(a[z]), ";".join(b[z]))


def imm_check():
    """ここまでに出た字面の命令の並びが、どれも Lean の `immSeq` と同じか(SirZPI.lean)。違う数を返す"""
    ks = sorted(G.IMM, key=str)
    got, err = run_lean(("SirZT", "SirZPI"), "import SirZPI\nopen SirZP\n" + "".join('#eval IO.println (";".intercalate ((immSeq (BitVec.ofInt 64 (%d))).map (shMv %s)))\n' % (v, x[1:]) for x, v in ks))
    bad = [(k, G.IMM[k], g) for k, g in zip(ks, got) if ";".join(G.IMM[k]) != g]
    if len(got) != len(ks): print("Lean の出力が足りない(字面):", err[-500:]); return 1
    for b in bad[:3]: print("字面の並びの食い違い:", b)
    print("字面を置く並び: %d 通り(2 命令以上 %d)、食い違い %d" % (len(ks), sum(len(v) > 1 for v in G.IMM.values()), len(bad))); return len(bad)


def main(n=150, seed=1):
    if not LEAN or not os.path.exists(LEAN): print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    r = random.Random(seed); es = []
    FIX = [("op", o, a, b) for o in "+-*/%" for a in (("var", 0), ("lit", 0), ("lit", 1), ("lit", 5), ("neg", ("lit", 1)), ("neg", ("lit", 5)))
           for b in (("var", 1), ("lit", 0), ("lit", 1), ("lit", 5), ("neg", ("lit", 1)), ("neg", ("lit", 5)))]      # 名前と字面の組を全部
    for e in FIX + [gen(r, r.randrange(1, 5)) for _ in range(n)]:
        es.append((e, asm(e)))
    got, err = run_lean(("SirZT", "SirZP", "SirZPE"), HEAD + "".join("#eval out %s\n" % lean(e) for e, _ in es))
    if len(got) != len(es): print("Lean の出力が足りない:", got[-1:], err[-500:]); return 1
    bad = 0
    for (e, w), g in zip(es, got):
        if w != g:
            bad += 1
            if bad <= int(os.environ.get("SHOW", "3")): print("食い違い:", src(e), diff(w, g))
    print("既定の形の算術の式: 名前と字面の組 %d 個・乱数 %d 個、食い違い %d" % (len(FIX), n, bad)); return 1 if imm_check() or bad else 0


if __name__ == "__main__":
    sys.exit(main(*(int(a) for a in sys.argv[1:3])))
