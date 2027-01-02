"""sign_asm.py の既定の形(Int の最小値を値の語と印 x17 の対で運ぶ。2026-12-29 から)の算術の命令列を取り出し、
formal/lean/SirZP.lean の `J` の配列(Lean の文字)に写す。sirzt_gen.py(前の既定 `--no-intmin` の形)の既定版。
  * 取り出すのは、算術の命令(`adds` など)から合流点(`ret` の前のラベル)までと、関数の後ろの冷たい道。
  * 合流点は `J.done`、冷たい道から合流点へ戻る `b` は `J.back`、罠 7 へ飛ぶ `cbz` は `J.cbzT`。
  * `--no-peephole --no-opt --no-range`、深さの検査なし(SIGN_DEPTH_CHECK=0)。
使い方: python3 sirzp_gen.py         (Lean の文字を出す)
        python3 sirzp_gen.py --write (formal/lean/SirZP{add,sub,div,mod}.lean を書く)
        python3 sirzp_gen.py --check (その 4 つが今の出力と同じか確かめる。違えば exit 1)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"
import contextlib, io, re, sys, tempfile
import sign_asm as A

_fcd = A.Program.find_cut_dyn
def _cap(self):
    CAP.append(self); return _fcd(self)
A.Program.find_cut_dyn = _cap

FLAGS = ["--no-peephole", "--no-opt", "--no-range"]
# 項を作る関数: m は最小値を 1 語で返す(`!_` を返さない。処理系の w1)。n は `!_` も最小値も返す(答えを値の語と印の対で返す)
M = ("m : k ?\n\tk < 1 : (0 - 9223372036854775807) - 1\n\tk\n\n"
     "n : k ?\n\tk < 1 : (0 - 9223372036854775807) - 1\n\tk > 5 : k\n\n")
# 項の種類 → 左・右の項の書き方(SirZP.K)
KINDS = {"val": ("(x / 7)", "(y / 7)"), "may": ("((x / 7) / y)", "((y / 7) / x)"), "w1": ("(m x)", "(m y)"), "pair": ("(n x)", "(n y)")}
OPS = [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/"), ("mod", "%")]
TEMPLATES = [("tpl_%s_%s_%s" % (o, kl, kr), o, kl, kr, "%s %s %s" % (KINDS[kl][0], sym, KINDS[kr][1])) for o, sym in OPS for kl in KINDS for kr in KINDS]
CAP = []
UNKNOWN = set()


IMM = {}                                   # 字面の並び: (レジスタ, 値) → 命令の並び(即値は 10 進)。test_sirzpe_lean.py が Lean の `immSeq` と比べる


def group_imm(ls):
    """字面を置く `movz`・`movn` + `movk` のまとまりを、模型の `movi` に当たる 1 行 `mov xd, #値` にまとめる(SirZPI.lean の `immSeq_ok`)。`!_` の印 `movz xd, #0x8000, lsl #48` はそのまま"""
    out, i = [], 0
    while i < len(ls):
        m = re.fullmatch(r"mov(z|n)? (x\d+), #(0x[0-9a-f]+|\d+)(?:, lsl #(\d+))?", ls[i]); j = i + 1
        if not m or ls[i].endswith("#0x8000, lsl #48") and m[1] == "z": out.append(ls[i]); i += 1; continue
        c, s = int(m[3], 0), int(m[4] or 0); u = c << s if m[1] != "n" else (~(c << s)) & (1 << 64) - 1
        seq = ["mov%s %s, #%d%s" % (m[1] or "", m[2], c, ", lsl #%d" % s if s else "")]
        while m[1] and j < len(ls):
            k = re.fullmatch(r"movk %s, #(0x[0-9a-f]+|\d+)(?:, lsl #(\d+))?" % m[2], ls[j])
            if not k: break
            c, s = int(k[1], 0), int(k[2] or 0); u = u & ~(0xFFFF << s) | c << s; seq.append("movk %s, #%d%s" % (m[2], c, ", lsl #%d" % s if s else "")); j += 1
        v = u - (1 << 64) if u >> 63 else u; IMM[m[2], v] = seq; out.append("mov %s, #%d" % (m[2], v)); i = j
    return out


def compile_text(src):
    CAP.clear()
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write(src)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
            A.main([p] + FLAGS)
    ls = [re.sub(r"//.*", "", l).strip() for l in buf.getvalue().split("\n")]
    return group_imm([l for l in ls if l])


def func(ls, name="f"):
    a = ls.index(name + ":")
    z = next((i for i in range(a + 1, len(ls)) if ls[i].startswith(".global") or (ls[i].endswith(":") and not ls[i].startswith(".L"))), len(ls))
    return ls[a + 1:z]


def tail(ls):
    """外の演算の命令(項を x9・x10・印 x16・x17 に置いた後)から合流点まで(ラベルを含む)と、`ret` の後ろの冷たい道。合流点のラベルも返す"""
    r = ls.index("ret")
    st = max(i for i in range(r) if ls[i].startswith("ldr x9, [x29") or ls[i] == "mov x9, x0" or ls[i].startswith("ldr x16, [x29")) + 1
    hot = ls[st:r - 1]                    # `ldp x29, x30, …` の前まで
    if not hot[-1].endswith(":"): raise SystemExit("合流点のラベルが無い: %r" % hot[-1])
    return hot, ls[r + 1:], hot[-1][:-1]


def to_lean(hot, cold, join):
    seq = hot[:-1] + [join + ":"] + cold   # 合流点のラベルの所に J.done を置く
    pos, n = {}, 0
    for l in seq:
        if l.endswith(":"):
            pos[l[:-1]] = n
            if l[:-1] == join: n += 1
        else: n += 1
    out, k = [], 0
    def rel(lab):
        t = pos[lab] - k
        return ("back %d" % -t) if t < 0 else t
    for l in seq:
        if l.endswith(":"):
            if l[:-1] == join: out.append("J.done"); k += 1
            continue
        m = None
        def g(p):
            nonlocal m
            m = re.fullmatch(p, l); return m
        if g(r"adds x(\d+), x(\d+), x(\d+)"): s = "J.i (I.adds %s %s %s)" % m.groups()
        elif g(r"subs x(\d+), x(\d+), x(\d+)"): s = "J.i (I.subs %s %s %s)" % m.groups()
        elif g(r"ccmp xzr, x(\d+), #1, vc"): s = "J.i (I.ccmpVc %s)" % m.group(1)
        elif g(r"ccmp xzr, x(\d+), #1, eq"): s = "J.i (I.ccmpEq %s)" % m.group(1)
        elif g(r"b\.(vs|eq|ne) (\S+)"):
            t = rel(m.group(2))
            if isinstance(t, str): raise SystemExit("後ろへの条件つきの分岐: %s" % l)
            s = "J.i (I.bc Cond.%s %d)" % (m.group(1), t)
        elif g(r"mov x(\d+), x(\d+)"): s = "J.i (I.mov %s %s)" % m.groups()
        elif g(r"cmp x(\d+), x(\d+)"): s = "J.i (I.cmpR %s %s)" % m.groups()
        elif g(r"cmp x(\d+), #(\d+)"): s = "J.i (I.cmpI %s %s)" % m.groups()
        elif g(r"cmn x(\d+), #1"): s = "J.cmn1 %s" % m.group(1)
        elif g(r"cmp x(\d+), x(\d+), asr #63"): s = "J.i (I.cmpAsr %s %s 63)" % m.groups()
        elif g(r"(mul|smulh) x(\d+), x(\d+), x(\d+)"): s = "J.i (I.%s %s %s %s)" % m.groups()
        elif g(r"add x(\d+), x(\d+), #1"): s = "J.addI1 %s %s" % m.groups()
        elif g(r"sub x(\d+), x(\d+), #1"): s = "J.subI1 %s %s" % m.groups()
        elif g(r"cset x(\d+), eq"): s = "J.csetEq %s" % m.group(1)
        elif g(r"sdiv x(\d+), x(\d+), x(\d+)"): s = "J.i (I.sdiv %s %s %s)" % m.groups()
        elif g(r"msub x(\d+), x(\d+), x(\d+), x(\d+)"): s = "J.i (I.msub %s %s %s %s)" % m.groups()
        elif g(r"mov x(\d+), #0"): s = "J.mov0 %s" % m.group(1)
        elif g(r"mov x(\d+), #1"): s = "J.mov1 %s" % m.group(1)
        elif g(r"movz x(\d+), #0x8000, lsl #48"): s = "J.i (I.movz %s)" % m.group(1)
        elif g(r"(tbnz|tbz) x(\d+), #63, (\S+)"): s = "J.%s %s %d" % (m.group(1), m.group(2), rel(m.group(3)))
        elif g(r"cbz x(\d+), \.Ltrap_intmin"): s = "J.cbzT %s" % m.group(1)
        elif g(r"(cbz|cbnz) x(\d+), (\S+)"): s = "J.%s %s %d" % (m.group(1), m.group(2), rel(m.group(3)))
        elif g(r"sub x(\d+), x(\d+), x(\d+)"): s = "J.subR %s %s %s" % m.groups()
        elif g(r"add x(\d+), x(\d+), x(\d+)"): s = "J.addR %s %s %s" % m.groups()
        elif g(r"b (\S+)"):
            t = rel(m.group(1)); s = ("J." + t) if isinstance(t, str) else "J.i (I.b %d)" % t
        elif l == "adrp x12, _sign_iovf": s = "J.i I.adrpI"
        elif l == "str x13, [x12, :lo12:_sign_iovf]": s = "J.i I.strF"
        elif l == "str x14, [x12, :lo12:_sign_iovf]": s = "J.strF14"
        else: UNKNOWN.add(l); s = "?? " + l

        out.append(s); k += 1
    return out


THM = """theorem {n}_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.{kl} x) (pr : pre K.{kr} y) : Spec AOp.{o} K.{kl} K.{kr} K.{rk} x fx y fy (runJ {n} 80 s) := by
  rw [st_pc0 s hs]
  simp [{n}, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide
"""
THM_INT = """
/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem {n}_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.{kl} x) (pr : pre K.{kr} y) (hd : (runJ {n} 80 s).pc = DONE) :
    {dec} = arithD AOp.{o} (decK K.{kl} x fx) (decK K.{kr} y fy) :=
  {sp} AOp.{o} K.{kl} K.{kr} x fx y fy _ pl pr ({n}_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd
"""


def mulfix(o, t):
    """積: 上の 64 ビット(smulh)と下の 64 ビットと溢れを新しい名前に置き、その間の関係(smulh_eq_iff)だけを bv_decide に渡す
    (128 ビットの掛け算の回路を開かない)"""
    if o != "mul": return t
    t = t.replace("  rw [st_pc0 s hs]\n", "  rw [st_pc0 s hs]\n  have hF := smulh_eq_iff x y\n"
                  "  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y\n"
                  "  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x\n")
    return t.replace("  unfold NICHE at *; bv_decide", "  generalize smulh x y = h at *\n  generalize x * y = p at *\n  generalize x.smulOverflow y = ov at *\n  unfold NICHE at *; bv_decide")


def rkind():
    """関数 f の答えの種類: 答えを対で返す関数(iflagfns)なら pair、そうでなければ may"""
    p = CAP[-1]
    return "pair" if "f" in getattr(p, "iflagfns", ()) else "may"


HEAD = """import SirZP
import Std.Tactic.BVDecide
/-! 既定の形の {op} のテンプレートと、その正しさ(`sirzp_gen.py --write` が今の sign_asm.py の出力から作る。手で直さない) -/

namespace SirZP
open SirZT

-- BEGIN GENERATED
"""
TAIL = """-- END GENERATED

end SirZP
"""


def generate(op=None):
    """演算 op のテンプレートと定理の Lean の文字(op が None なら全部)"""
    blocks = []
    for name, o, kl, kr, e in TEMPLATES:
        if op is not None and o != op: continue
        ls = func(compile_text(M + "f : x y ? %s\n\nf (@0x10000) (@0x10008)\n" % e))
        hot, cold, join = tail(ls)
        body = to_lean(hot, cold, join)
        rk = rkind()
        blocks.append("def %s : Array J := #[\n%s]\n\nset_option maxHeartbeats 4000000 in\n" % (name, ",\n".join("  " + x for x in body))
                      + mulfix(o, THM.format(n=name, o=o, kl=kl, kr=kr, rk=rk)).replace("unfold NICHE at *; bv_decide", "generalize BitVec.srem x y = q at *\n  by_cases hxn : x = NICHE <;> by_cases hyn : y = NICHE <;> simp only [hxn, hyn] at * <;>\n    (unfold NICHE at *; bv_decide)" if o == "mod" else "unfold NICHE at *; bv_decide")
                      + (THM_INT.format(n=name, o=o, kl=kl, kr=kr,
                         dec="decodeP ((runJ %s 80 s).r 0) ((runJ %s 80 s).r 17)" % (name, name) if rk == "pair" else "decode ((runJ %s 80 s).r 0)" % name,
                         sp="spec_int" if rk == "pair" else "spec_int_may") if rk in ("pair", "may") else ""))
    return "\n".join(blocks)


def path_of(op):
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), "formal", "lean", "SirZP%s.lean" % op)


if __name__ == "__main__":
    texts = {o: HEAD.format(op=o) + generate(o).strip() + "\n" + TAIL for o, _ in OPS}
    if UNKNOWN: print("知らない命令:\n  " + "\n  ".join(sorted(UNKNOWN))); sys.exit(1)
    if "--write" in sys.argv:
        for o, t in texts.items(): open(path_of(o), "w", encoding="utf-8").write(t)
        print("書いた: " + ", ".join(os.path.basename(path_of(o)) for o in texts))
    elif "--check" in sys.argv:
        bad = [o for o, t in texts.items() if not os.path.exists(path_of(o)) or open(path_of(o), encoding="utf-8").read() != t]
        if bad:
            print("formal/lean/SirZP{%s}.lean が今の sign_asm.py の出力と違います。python3 sirzp_gen.py --write で作り直してください" % ",".join(bad)); sys.exit(1)
        print("SirZP: %d 個のテンプレート(と定理の文)が今の sign_asm.py の出力と同じ" % len(TEMPLATES))
    else:
        for t in texts.values(): print(t)
