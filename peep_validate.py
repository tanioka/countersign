"""peep_validate.py — `sign_peep.py`(覗き穴)の実出力を、Lean の検査器 `peepOK`(formal/lean/SirZCert.lean)に渡す。

`--no-peephole --no-opt`(前)と、`SIGN_OPT=0` の覗き穴だけの出力(後)を関数ごとに取り、差分(窓)ごとに
  前のプログラム ──(窓 W を W' に置き換え)──> 次のプログラム
の列に分けて、各段が `peepOK pre post W W' a Lb S`(記号実行で W と W' が a を除いて同じ結果 + a がこのあと読まれない証明書)を満たすことを
Lean で `decide` する。`peep_valid`(健全性)により、各段で「止まるなら止まり、出力は同じ」。
扱う命令は忠実な機械 `FI`(SirZFaith.lean)の範囲(スカラ・枠・分岐・ラベル)。呼び・ヒープの命令を含む関数は対象外(数を報告する)。
"""
import os; os.environ["SIGN_SMULL"] = "0"      # smull への置き換え(sign_asm.to_smull)は全部の段の後: 検証は mul のままの列について
import contextlib, io, os, re, shutil, subprocess, sys, tempfile, difflib
import sign_asm as A

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or shutil.which("lean")

CONDS = {"eq": "eq", "ne": "ne", "cs": "cs", "hs": "cs", "cc": "cc", "lo": "cc", "mi": "mi", "pl": "pl", "vs": "vs", "vc": "vc",
         "hi": "hi", "ls": "ls", "ge": "ge", "lt": "lt", "gt": "gt", "le": "le"}

CHARSET = ["ascii"]
SRC_DIR = [None]   # 取り込む `*.sn` を探す場所(元のソースのあるフォルダ)。None なら一時フォルダ(取り込みの無いソースだけ)

def compile_src(src, flags, env=None):
    d0 = SRC_DIR[0]
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d0 or d, ".pv_%d.sn" % os.getpid() if d0 else "t.sn")
        open(p, "w").write(src)
        buf = io.StringIO(); old = dict(os.environ)
        if env: os.environ.update(env)
        try:
            A.PEEP[0] = True
            with contextlib.redirect_stdout(buf):
                A.main([p, "--charset=" + CHARSET[0]] + flags + ([] if "--intmin" in flags else ["--no-intmin"]))      # 模型は前の既定の形(2026-12-29 に最小値の対を既定にした。対の冷たい道は最小値を本道へ戻すので、模型の ovL を広げるまでは --no-intmin の出力を照らす)
        finally:
            os.environ.clear(); os.environ.update(old)
            if d0:
                try: os.remove(p)
                except OSError: pass
    return buf.getvalue().split("\n")

def fn_bodies(lines):
    """関数名 → 命令・ラベルの行(コメントを除く)。`ldp x29` の手前まで・入口(`stp`・`mov x29`)の後から"""
    out = {}; cur = None
    for l in lines:
        t = re.sub(r"//.*", "", l).strip()
        if not t: continue
        if re.fullmatch(r"[A-Za-z_][\w.$]*:", t) and not t.startswith(".L"):
            cur = t[:-1]; out[cur] = []; continue
        if cur is not None: out[cur].append(t)
    return out

def body_only(ls):
    """プロローグ(`mov x29, sp` まで)を除き、関数の終わりまで。エピローグ `ldp x29, x30, [sp], #N` とそれに続く `ret`/外への `b` は
    「関数の外へ出る」分岐 `b .EXIT`(ラベルが無い = プログラムの外)にする。出口では x0〜x8・x13〜 を観測する(`live_obs`)。
    1 つ目のエピローグの後ろにある基本ブロックも含める。`mov x29, sp` か `ldp x29, x30` が無ければ None"""
    st = next((i for i, a in enumerate(ls) if a == "mov x29, sp"), None)
    if st is None: return None
    out = []; seen_ldp = False; i = st + 1
    while i < len(ls):
        a = ls[i]
        if a.startswith(".") and not a.endswith(":"): break            # .size・.section などの指示行で終わり
        if a.startswith("ldp x29, x30"):
            seen_ldp = True; out.append("b .EXIT")
            if i + 1 < len(ls) and (ls[i + 1] == "ret" or (ls[i + 1].startswith("b ") and not ls[i + 1].split()[1].startswith(".L"))): i += 1
        else: out.append(a)
        i += 1
    return out if seen_ldp and out else None

# 命令の木: ("ins", "FI.mov 1 2") ・ ("lab", n) ・ ("bcL", cond, n) ・ ("bL", n)。解析した情報(読む・書くレジスタ)も持つ
class Op:
    def __init__(s, fi, rd, wr, kind="ins", **kw): s.fi = fi; s.rd = set(rd); s.wr = set(wr); s.kind = kind; s.__dict__.update(kw)

ADDR = {}
FAILS = []                                  # 検証できなかった窓(前の列, 後の列)。調査用
USE_FACTS = [True]                           # False なら窓の検査で事実(facts_for)を使わない(並べ替えの段は事実なしで足り、事実の計算が重い)
MAXSPAN = [10 ** 9]                          # 窓に広げる区画数の上限(sign_opt の段の検証では小さくする)
MAXFN = [int(os.environ.get("SIRZ_MAXFN", "400"))]   # これより長い関数は対象外(事実の不動点の計算が重い。数は対象外として出す)
MAXP = 1000                                  # 検査する列(前+窓+後)の最大長

def parse(ls, labs=None):
    if labs is None: labs = {}
    def lab(n):
        if n not in labs: labs[n] = len(labs)
        return labs[n]
    ops = []; kc = {}                       # kc: レジスタ → 直前の movz/movk で決まった定数(movk を movi の定数に畳む)
    for a in ls:
        m = re.fullmatch(r"bov (\S+)", a)   # 冷たい道へ(fuse_adrp が `b.vs .Lc` を `bov 戻り先` にしたもの)
        if m:
            for d in (0, 12, 13): kc.pop(d, None)
            ops.append(Op(None, [], [], "ovL", n=lab(m.group(1)), mayw={0, 12, 13})); continue
        if a.endswith(":"): ops.append(Op(None, [], [], "lab", n=lab(a[:-1]))); kc.clear(); continue
        R = lambda x: int(x[1:])
        m = re.fullmatch(r"movz x(\d+), #(0x[0-9a-fA-F]+|\d+)(?:, lsl #(\d+))?", a)
        if m and not (m.group(2) == "0x8000" and m.group(3) == "48"):
            d = int(m.group(1)); v = (int(m.group(2), 0) << int(m.group(3) or 0)) % M64
            kc[d] = v; sv = v - M64 if v >= 1 << 63 else v
            ops.append(Op("FI.movi %d (%d)" % (d, sv), [], [d], sym=("movi", d, sv))); continue
        m = re.fullmatch(r"movk x(\d+), #(0x[0-9a-fA-F]+|\d+)(?:, lsl #(\d+))?", a)
        if m:
            d = int(m.group(1))
            if d not in kc: return None
            sh = int(m.group(3) or 0); v = (kc[d] & ~(0xffff << sh) | (int(m.group(2), 0) << sh)) % M64
            kc[d] = v; sv = v - M64 if v >= 1 << 63 else v
            ops.append(Op("FI.movi %d (%d)" % (d, sv), [], [d], sym=("movi", d, sv))); continue
        m = re.fullmatch(r"b\.(\w+) (\S+)", a)
        if m and m.group(1) in CONDS: ops.append(Op(None, [], [], "bcL", c=CONDS[m.group(1)], n=lab(m.group(2)))); continue
        m = re.fullmatch(r"b (\S+)", a)
        if m: ops.append(Op(None, [], [], "bL", n=lab(m.group(1)))); continue
        m = re.fullmatch(r"(tbz|tbnz) x(\d+), #(\d+), (\S+)", a)
        if m and int(m.group(3)) < 64: ops.append(Op(None, [int(m.group(2))], [], "tbzL", nz=(m.group(1) == "tbnz"), r=int(m.group(2)), b=int(m.group(3)), n=lab(m.group(4)))); continue
        m = re.fullmatch(r"(cbz|cbnz) x(\d+), (\S+)", a)
        if m: ops.append(Op(None, [int(m.group(2))], [], "cbzL", nz=(m.group(1) == "cbnz"), r=int(m.group(2)), n=lab(m.group(3)))); continue
        m = re.fullmatch(r"adrpadd x(\d+), (\.L\w+)", a)
        if m:                               # adrp + add :lo12: の対は、ラベルごとの別々の定数(リンク後の番地の代わり)にする
            d = int(m.group(1)); v = ADDR.setdefault(m.group(2), 0x10000000 + 0x1000 * (len(ADDR) + 1))
            kc.pop(d, None)
            ops.append(Op("FI.movi %d (%d)" % (d, v), [], [d], sym=("movi", d, v))); continue
        m = re.fullmatch(r"adrp x(\d+), (\.L\w+)", a)
        if m:                               # 対から離れた adrp(並べ替えの後): 番地の定数そのものを入れる(次の `add :lo12:` は +0。TCB: 番地の模型)
            d = int(m.group(1)); v = ADDR.setdefault(m.group(2), 0x10000000 + 0x1000 * (len(ADDR) + 1))
            kc.pop(d, None)
            ops.append(Op("FI.movi %d (%d)" % (d, v), [], [d], sym=("movi", d, v))); continue
        m = re.fullmatch(r"add x(\d+), x(\d+), :lo12:(\.L\w+)", a)
        if m and m.group(1) == m.group(2):
            o = parse_ins("add x%s, x%s, #0" % (m.group(1), m.group(1)))
            if o is None: return None
            for d in o.wr: kc.pop(d, None)
            ops.append(o); continue
        o = parse_ins(a)
        if o is None: return None
        for d in o.wr: kc.pop(d, None)
        ops.append(o)
    return ops, labs

COLD = ["adrp x12, _sign_iovf", "mov x13, #1", "str x13, [x12, :lo12:_sign_iovf]", "movz x0, #0x8000, lsl #48"]

def strip_cold(ls):
    """冷たい道の塊を本体から外し、(残りの行, {冷たい道のラベル: 戻り先のラベル}) を返す。
    `b.vs` 以外から冷たい道へ入る・塊の形が違う、なら (None, None)(扱えない)"""
    import sign_asm as _A
    ls = _A.drop_min_guards(list(ls))       # 冷たい道の頭の最小値の見張り(SirZT の `I.minG`。x12・x13 だけを書き、旗を変えない)を外す
    cold = {}; drop = set()
    for i, a in enumerate(ls):
        if a.endswith(":") and ls[i + 1:i + 5] == COLD and i + 5 < len(ls):
            m = re.fullmatch(r"b (\S+)", ls[i + 5])
            if m: cold[a[:-1]] = m.group(1); drop.update(range(i, i + 6))
    out = [("bov " + cold[a[5:]]) if a.startswith("b.vs ") and a[5:] in cold else a for i, a in enumerate(ls) if i not in drop]
    for a in out:
        if "_sign_iovf" in a: return None, None
        for L in cold:
            if re.search(r"(^|[ ,])%s$" % re.escape(L), a): return None, None
    return out, cold

def parse_ins(a):
    R = lambda x: int(x[1:])
    m = re.fullmatch(r"ccmp xzr, x(\d+), #1, (vc|eq)", a)     # 溢れの判定(`adds` の V と、和が `!_` かどうか)。記号の窓には入れない
    if m: d = int(m.group(1)); return Op("FI.ccmp0 %d FCond.%s" % (d, m.group(2)), [d], [], sym=("ccmp0", d, m.group(2)), flags=True, usesflags=True)
    m = re.fullmatch(r"movz x(\d+), #0x8000, lsl #48", a)
    if m: return Op("FI.movz %s" % m.group(1), [], [int(m.group(1))], sym=("movz", int(m.group(1))))
    m = re.fullmatch(r"(sub|add) sp, sp, #(\d+)", a)
    if m: o = m.group(1); n = int(m.group(2)); return Op("FI.%sI 31 31 (BitVec.ofInt 64 %d)" % (o, n), [31], [31], sym=(o + "I", 31, 31, n))
    m = re.fullmatch(r"mov x(\d+), sp", a)
    if m and m.group(1) != "29": d = int(m.group(1)); return Op("FI.mov %d 31" % d, [31], [d], sym=("mov", d, 31))
    m = re.fullmatch(r"mov sp, x(\d+)", a)
    if m: u = int(m.group(1)); return Op("FI.mov 31 %d" % u, [u], [31], sym=("mov", 31, u))
    m = re.fullmatch(r"mov x(\d+), x(\d+)", a)
    if m: d, u = map(int, m.groups()); return Op("FI.mov %d %d" % (d, u), [u], [d], sym=("mov", d, u))
    m = re.fullmatch(r"mov x(\d+), #(-?\d+)", a)
    if m: d = int(m.group(1)); return Op("FI.movi %d (%s)" % (d, m.group(2)), [], [d], sym=("movi", d, int(m.group(2))))
    m = re.fullmatch(r"movn x(\d+), #(\d+)", a)
    if m: d = int(m.group(1)); n = -(int(m.group(2)) + 1); return Op("FI.movi %d (%d)" % (d, n), [], [d], sym=("movi", d, n))
    m = re.fullmatch(r"cmp x(\d+), x(\d+)", a)
    if m: u, v = map(int, m.groups()); return Op("FI.cmpR %d %d" % (u, v), [u, v], [], sym=("cmpR", u, v), flags=True)
    m = re.fullmatch(r"cmp x(\d+), #(\d+)", a)
    if m: u = int(m.group(1)); n = int(m.group(2)); return Op("FI.cmpI %d (BitVec.ofInt 64 %d)" % (u, n), [u], [], sym=("cmpI", u, n), flags=True)
    m = re.fullmatch(r"cmp x(\d+), x(\d+), asr #(\d+)", a)
    if m: u, v, sh = map(int, m.groups()); return Op("FI.cmpAsr %d %d %d" % (u, v, sh), [u, v], [], sym=("cmpAsr", u, v, sh), flags=True)
    m = re.fullmatch(r"(adds|subs|add|sub) x(\d+), x(\d+), x(\d+)", a)
    if m: o = m.group(1); d, u, v = map(int, m.groups()[1:]); return Op("FI.%s %d %d %d" % (o, d, u, v), [u, v], [d], sym=(o, d, u, v), flags=o.endswith("s"))
    m = re.fullmatch(r"(adds|subs|add|sub) x(\d+), x(\d+), #(\d+)", a)
    if m:
        o = m.group(1); d, u, n = map(int, m.groups()[1:])
        return Op("FI.%sI %d %d (BitVec.ofInt 64 %d)" % (o, d, u, n), [u], [d], sym=(o + "I", d, u, n), flags=o.endswith("s"))
    m = re.fullmatch(r"(mul|smulh|sdiv) x(\d+), x(\d+), x(\d+)", a)
    if m: o = m.group(1); d, u, v = map(int, m.groups()[1:]); return Op("FI.%s %d %d %d" % (o, d, u, v), [u, v], [d], sym=(o, d, u, v))
    m = re.fullmatch(r"msub x(\d+), x(\d+), x(\d+), x(\d+)", a)
    if m: d, u, v, w = map(int, m.groups()); return Op("FI.msub %d %d %d %d" % (d, u, v, w), [u, v, w], [d], sym=("msub", d, u, v, w))
    m = re.fullmatch(r"csel x(\d+), x(\d+), x(\d+), (\w+)", a)
    if m and m.group(4) in CONDS:
        d, u, v = map(int, m.groups()[:3]); c = CONDS[m.group(4)]
        return Op("FI.csel %d %d %d FCond.%s" % (d, u, v, c), [u, v], [d], sym=("csel", d, u, v, c), usesflags=True)
    m = re.fullmatch(r"neg x(\d+), x(\d+)", a)
    if m: d, u = map(int, m.groups()); return Op("FI.neg %d %d" % (d, u), [u], [d], sym=("neg", d, u))
    m = re.fullmatch(r"ldr x(\d+), \[x29, #(\d+)\]", a)
    if m: d, k = map(int, m.groups()); return Op("FI.ldr %d %d" % (d, k), [], [d], sym=("ldr", d, k))
    m = re.fullmatch(r"(lsl|lsr) x(\d+), x(\d+), #(\d+)", a)
    if m and int(m.group(4)) < 64:
        d, u, sh = int(m.group(2)), int(m.group(3)), int(m.group(4)); left = m.group(1) == "lsl"
        return Op("FI.shi %d %d %d %s" % (d, u, sh, "true" if left else "false"), [u], [d], sym=(m.group(1), d, u, sh))
    m = re.fullmatch(r"asr x(\d+), x(\d+), #(\d+)", a)        # 算術右シフト(定数で割る商の並び。Lean の FI.asri)
    if m and int(m.group(3)) < 64:
        d, u, sh = map(int, m.groups())
        return Op("FI.asri %d %d %d" % (d, u, sh), [u], [d], sym=("asr", d, u, sh))
    m = re.fullmatch(r"ldr ([xw])(\d+), \[x(\d+), x(\d+), lsl #(\d+)\]", a)
    if m and int(m.group(3)) not in (29, 31) and int(m.group(4)) not in (29, 31) and int(m.group(5)) < 64:
        d, p, q, sh = map(int, m.groups()[1:]); sz = 8 if m.group(1) == "x" else 4
        return Op("FI.pldx %d %d %d %d %d" % (d, p, q, sh, sz), [p, q], [d], sym=("pldx", d, p, q, sh, sz))
    m = re.fullmatch(r"ldrb w(\d+), \[x(\d+), x(\d+)\]", a)      # ldrb wd,[xp,xq]: 1 バイト、シフト 0
    if m and int(m.group(2)) not in (29, 31) and int(m.group(3)) not in (29, 31):
        d, p, q = map(int, m.groups())
        return Op("FI.pldx %d %d %d 0 1" % (d, p, q), [p, q], [d], sym=("pldx", d, p, q, 0, 1))
    m = re.fullmatch(r"(ldr|ldrb) ([xw])(\d+), \[x(\d+)\]", a)
    if m and int(m.group(4)) not in (29, 31):
        d, p = int(m.group(3)), int(m.group(4)); sz = 1 if m.group(1) == "ldrb" else (8 if m.group(2) == "x" else 4)
        return Op("FI.pld %d %d %d" % (d, p, sz), [p], [d], sym=("pld", d, p, sz))
    m = re.fullmatch(r"(str|strb) ([xw])(\d+), \[x(\d+)\]", a)
    if m and int(m.group(4)) not in (29, 31):
        v, p = int(m.group(3)), int(m.group(4)); sz = 1 if m.group(1) == "strb" else (8 if m.group(2) == "x" else 4)
        return Op("FI.pst %d %d %d" % (v, p, sz), [v, p], [], sym=("pst", v, p, sz), store=WORLD)
    m = re.fullmatch(r"(ldr|ldrb) ([xw])(\d+), \[(x\d+|sp), #(\d+)\]", a)
    if m and m.group(4) != "x29":       # オフセットつき: sz に 16*オフセットを足して (世界, 番地, オフセット) ごとに別の値にする
        d = int(m.group(3)); p = 31 if m.group(4) == "sp" else int(m.group(4)[1:]); off = int(m.group(5))
        sz = (1 if m.group(1) == "ldrb" else (8 if m.group(2) == "x" else 4)) + 16 * off
        return Op("FI.pld %d %d %d" % (d, p, sz), [p], [d], sym=("pld", d, p, sz))
    m = re.fullmatch(r"(str|strb) ([xw])(\d+), \[(x\d+|sp), #(\d+)\]", a)
    if m and m.group(4) != "x29":
        v = int(m.group(3)); p = 31 if m.group(4) == "sp" else int(m.group(4)[1:]); off = int(m.group(5))
        sz = (1 if m.group(1) == "strb" else (8 if m.group(2) == "x" else 4)) + 16 * off
        return Op("FI.pst %d %d %d" % (v, p, sz), [v, p], [], sym=("pst", v, p, sz), store=WORLD)
    if a == "wfi":                      # 割り込み待ち: 世界だけが変わる命令として、世界トークンの更新(特別なサイズ)で表す
        return Op("FI.pst 31 31 7777777", [31], [], sym=("pst", 31, 31, 7777777), store=WORLD)
    m = re.fullmatch(r"bl ([\w.$]+)", a)
    if m:
        cid = CALLID.setdefault(m.group(1), len(CALLID) + 1)
        return Op("FI.call %d" % cid, range(8), range(19), sym=("call", cid), store=WORLD, flags=True)
    m = re.fullmatch(r"str x(\d+), \[x29, #(\d+)\]", a)
    if m: u, k = map(int, m.groups()); return Op("FI.str %d %d" % (u, k), [u], [], sym=("str", u, k), store=k)
    return None

# ---- 記号実行の鏡(Lean の `symrun`・`winOK` と同じ)。窓ごとの a の選び・証明書 S の計算に使う。最後に決めるのは Lean の `decide` ----
M64 = 1 << 64
CB = 4000000000          # 事実の第 2 成分が CB 以上なら定数 (j - CB)(Lean の `CB`・`FSt.fv`)
SL = 1000                # 事実の第 1 成分が SL 以上なら枠 x - SL(枠 = 定数/レジスタの事実。Lean の `SL`・`FSt.fl`)
CB2 = CB + (1 << 64)     # 事実の第 2 成分が CB2 以上ならレジスタ j - CB2(レジスタ = レジスタ。Lean の `CB2`)
CB3 = CB2 + (1 << 64)    # 事実の第 2 成分が CB3 以上なら二項演算の式(Lean の `CB3`・`expCode`): t = j - CB3, op = t // KK, 被演算子 t // K % K と t % K(どちらも CB3 未満の第 2 成分)
K = CB3; KK = CB3 * CB3
EXPOP = ["add", "sub", "mul", "smulh"]
expcode = lambda op, j1, j2: CB3 + op * KK + j1 * K + j2
def fterm0(j):
    if j >= CB2: return ("inp", j - CB2)
    return ("cst", j - CB) if j >= CB else ("memv", j)
def fterm(j):
    if j >= CB3:
        t = j - CB3
        return (EXPOP[min(t // KK, 3)], fterm0(t // K % K), fterm0(t % K))
    return fterm0(j)
def opd_r(o, a): return CB2 <= o < CB3 and o - CB2 == a
def exp_opds(j):
    t = j - CB3
    return t // K % K, t % K
def refs_reg(j, a):
    """Lean の `refsReg`: 事実の第 2 成分がレジスタ a を参照するか"""
    if j >= CB3:
        o1, o2 = exp_opds(j)
        return opd_r(o1, a) or opd_r(o2, a)
    return opd_r(j, a)
WORLD = 1000000
CALLID = {}         # 呼び先の名前 → 番号(Lean の `FI.call id`)

def sym_run(ops, facts=()):
    r = {}; mem = {}; fl = [0, ("cst", 0), ("cst", 0)]
    fm = {}
    for x, j in facts: fm.setdefault(x, j)          # Lean の find?(最初の一致)と同じ
    R = lambda x: r.get(x, fterm(fm[x]) if x in fm else ("inp", x))
    Mm = lambda k: mem.get(k, fterm(fm[SL + k]) if SL + k in fm else ("memv", k))
    for o in ops:
        s = o.sym; t = s[0]
        if t == "movz": r[s[1]] = ("cst", 1 << 63)
        elif t == "mov": r[s[1]] = R(s[2])
        elif t == "movi": r[s[1]] = ("cst", s[2] % M64)
        elif t == "cmpR": fl[:] = [1, R(s[1]), R(s[2])]
        elif t == "cmpI": fl[:] = [1, R(s[1]), ("cst", s[2] % M64)]
        elif t == "cmpAsr": fl[:] = [1, R(s[1]), ("sra", R(s[2]), s[3])]
        elif t in ("adds", "subs", "add", "sub"):
            d, u, v = s[1:]; ru, rv = R(u), R(v)
            r[d] = (t[:3] if t.startswith("add") else "sub", ru, rv)
            if t.endswith("s"): fl[:] = [2 if t == "adds" else 1, ru, rv]
        elif t in ("addsI", "subsI", "addI", "subI"):
            d, u, n = s[1:]; ru = R(u); c = ("cst", n % M64)
            r[d] = ("add" if t.startswith("add") else "sub", ru, c)
            if t.endswith("sI"): fl[:] = [2 if t == "addsI" else 1, ru, c]
        elif t in ("mul", "smulh", "sdiv"): r[s[1]] = (t, R(s[2]), R(s[3]))
        elif t == "msub": r[s[1]] = ("msub", R(s[2]), R(s[3]), R(s[4]))
        elif t == "csel": r[s[1]] = ("csel", s[4], tuple(fl), R(s[2]), R(s[3]))
        elif t == "neg": r[s[1]] = ("sub", ("cst", 0), R(s[2]))
        elif t == "ldr": r[s[1]] = Mm(s[2])
        elif t == "str": mem[s[2]] = R(s[1])
        elif t == "lsl": r[s[1]] = ("mul", R(s[2]), ("cst", (1 << s[3]) % M64))
        elif t == "lsr": r[s[1]] = ("lsr", R(s[2]), s[3])
        elif t == "asr": r[s[1]] = ("sra", R(s[2]), s[3])
        elif t == "pldx":
            r[s[1]] = ("add", ("add", ("mul", Mm(WORLD), ("cst", 37)), ("mul", ("add", R(s[2]), ("mul", R(s[3]), ("cst", (1 << s[4]) % M64))), ("cst", 41))), ("cst", s[5]))
        elif t == "pld":
            r[s[1]] = ("add", ("add", ("mul", Mm(WORLD), ("cst", 37)), ("mul", R(s[2]), ("cst", 41))), ("cst", s[3]))
        elif t == "pst":
            mem[WORLD] = ("add", ("add", ("add", ("mul", Mm(WORLD), ("cst", 43)), ("mul", R(s[2]), ("cst", 47))), ("mul", R(s[1]), ("cst", 53))), ("cst", s[3]))
        elif t == "call":
            mix = ("mix", s[1], tuple(R(i) for i in range(8)), Mm(WORLD))
            for x in range(19): r[x] = ("add", mix, ("cst", x))
            mem[WORLD] = ("add", ("mul", mix, ("cst", 31)), ("cst", 1))
            fl[:] = [1, ("cst", 0), ("cst", 0)]
    return r, mem, tuple(fl)

def uses_a(t, a):
    if t[0] == "inp": return t[1] == a
    if t[0] in ("memv", "cst"): return False
    if t[0] == "csel": return uses_a(t[2][1], a) or uses_a(t[2][2], a) or uses_a(t[3], a) or uses_a(t[4], a)
    if t[0] in ("sra", "lsr"): return uses_a(t[1], a)
    if t[0] == "mix": return any(uses_a(x, a) for x in t[2]) or uses_a(t[3], a)
    return any(uses_a(x, a) for x in t[1:])

def win_ok(a, W, W2, facts=()):
    s, sm, sf = sym_run(W, facts); s2, sm2, sf2 = sym_run(W2, facts)
    fm = {}
    for x, j in facts: fm.setdefault(x, j)
    dflt = lambda x: fterm(fm[x]) if x in fm else ("inp", x)
    for x in set(s) | set(s2):
        if x == a: continue
        t, t2 = s.get(x, dflt(x)), s2.get(x, dflt(x))
        if t != t2 or uses_a(t, a): return False
    if sf != sf2 or uses_a(sf[1], a) or uses_a(sf[2], a): return False
    dm = lambda k: fterm(fm[SL + k]) if SL + k in fm else ("memv", k)
    for k in set(sm) | set(sm2):
        t, t2 = sm.get(k, dm(k)), sm2.get(k, dm(k))
        if t != t2 or uses_a(t, a): return False
    return True

def refs_w(o, j):
    if j >= CB3:
        o1, o2 = exp_opds(j)
        return any(CB2 <= x < CB3 and (x - CB2) in o.wr for x in (o1, o2))
    return CB2 <= j < CB3 and (j - CB2) in o.wr

def refs_s(st, j):
    if st is None: return False
    if st == j: return True
    return j >= CB3 and st in exp_opds(j)

def _kept(o, p):
    return (p[0] not in o.wr and not refs_s(getattr(o, "store", None), p[1]) and not refs_w(o, p[1])
            and (p[0] < SL or getattr(o, "store", None) != p[0] - SL))

def opd_terms(fs, d, x):
    """Lean の `opdTerms`: [(被演算子の第 2 成分, 根拠の事実 or None)]"""
    out = [] if d == x else [(CB2 + x, None)]
    for q in fs:
        if q[0] == x and q[1] < CB3 and not refs_reg(q[1], d): out.append((q[1], q))
    return out

def out_why(o, fs):
    """Lean の outF の鏡: 命令 o を実行した後に成り立つ事実 → それを導くのに使う fs の事実の集合(最小のものを 1 つ選ぶ)。
    生成される事実(根拠が空 or fs の 1 つ)を先に、そうでなければ保たれる事実(自分自身)"""
    if o.kind == "ovL": return {}            # Lean の itemOut: 冷たい道は事実を全部消す(x0・x12・x13 を書きうる)
    if o.kind != "ins": return {p: frozenset([p]) for p in fs}
    out = {}
    t = o.sym[0]
    if t == "str":
        x, j = o.sym[1], o.sym[2]
        if j < CB and x < SL:
            out[(x, j)] = frozenset()
            for q in fs:
                if q[0] == x and CB2 <= q[1] < CB3 and q[1] - CB2 < SL: out.setdefault((q[1] - CB2, j), frozenset([q]))
            for q in fs:
                if q[0] == x and q[1] < CB2: out.setdefault((SL + j, q[1]), frozenset([q]))
    elif t == "ldr":
        d, j = o.sym[1], o.sym[2]
        if j < CB and d < SL:
            out[(d, j)] = frozenset()
            for q in fs:
                if q[0] == SL + j and q[1] < CB2: out.setdefault((d, q[1]), frozenset([q]))
    elif t == "movi":
        if o.sym[1] < SL: out[(o.sym[1], CB + o.sym[2] % M64)] = frozenset()
    elif t == "mov" and o.sym[1] != o.sym[2] and o.sym[1] < SL and o.sym[2] < SL:
        d, y = o.sym[1], o.sym[2]
        out[(d, CB2 + y)] = frozenset(); out[(y, CB2 + d)] = frozenset()
        for q in fs:
            if q[0] == y and (q[1] < CB3 or not refs_reg(q[1], d)): out.setdefault((d, q[1]), frozenset([q]))
        for q in fs:
            if CB2 <= q[1] < CB3 and q[1] - CB2 == y and q[0] != d and q[0] < SL:
                out.setdefault((q[0], CB2 + d), frozenset([q])); out.setdefault((d, CB2 + q[0]), frozenset([q]))
    elif t in EXPOP:
        d, a, b = o.sym[1], o.sym[2], o.sym[3]
        if d < SL and a < SL and b < SL:
            ta, tb = opd_terms(fs, d, a), opd_terms(fs, d, b)
            for j1, w1 in ta:
                for j2, w2 in tb:
                    w = frozenset(q for q in (w1, w2) if q is not None)
                    k = (d, expcode(EXPOP.index(t), j1, j2))
                    if k not in out or len(w) < len(out[k]): out[k] = w
    for p in fs:
        if _kept(o, p): out.setdefault(p, frozenset([p]))
    return out

def out_facts(o, fs):
    """Lean の outF の鏡: 命令 o を実行した後に成り立つ事実(fs は事実の集合)"""
    return set(out_why(o, fs))

def facts_for(P):
    """各 pc の入口で成り立つ事実(『レジスタ = 枠・定数・レジスタ』)の前向きの最大不動点。0 番は空。Lean の invOK を満たす"""
    n = len(P)
    labidx = {}
    for i, o in enumerate(P):
        if o.kind == "lab" and o.n not in labidx: labidx[o.n] = i
    uni = set()
    for o in P:
        if o.kind == "ins" and o.sym[0] in ("str", "ldr"): uni.add((o.sym[1], o.sym[2]))
    slots = {j for _, j in uni} | {CB + o.sym[2] % M64 for o in P if o.kind == "ins" and o.sym[0] == "movi"}
    regs = {x for o in P for x in (o.wr | o.rd)} | {x for x, _ in uni}
    uni0 = set(uni)
    uni = {(x, j) for x in regs for j in slots}
    uni |= {(x, CB2 + y) for x in regs for y in regs if x != y}
    consts = {CB + o.sym[2] % M64 for o in P if o.kind == "ins" and o.sym[0] == "movi"}
    uni |= {(SL + k, c) for k in {j for _, j in uni0} for c in consts | {j for _, j in uni0}}
    def fix(F):
        ch = True
        while ch:
            ch = False
            for k in range(n):
                out = out_facts(P[k], F[k])
                for s2 in item_succ(P, k, labidx):
                    if s2 < n and not F[s2] <= out:
                        F[s2] &= out; ch = True
        return F
    F = [set(uni) for _ in range(n + 1)]
    F[0] = set()
    fix(F)
    # 式の事実: 基本の事実の不動点から、各 `add/sub/mul/smulh d a b` で生成されうる式を全レジスタの候補に足して、もう一度不動点を取る
    exu = set()
    for k, o in enumerate(P):
        if o.kind == "ins" and o.sym[0] in EXPOP and len(o.sym) > 3 and all(isinstance(v, int) for v in o.sym[1:4]):
            d_, a_, b_ = o.sym[1:4]
            if d_ < SL and a_ < SL and b_ < SL:
                for j1, _ in opd_terms(F[k], d_, a_):
                    for j2, _ in opd_terms(F[k], d_, b_):
                        exu.add(expcode(EXPOP.index(o.sym[0]), j1, j2))
    if exu:
        ex_all = {(x, c) for x in regs for c in exu}
        F2 = [F[k] | ex_all for k in range(n)] + [set(F[n]) | ex_all]
        F2[0] = set()
        F = fix(F2)
    return [sorted(F[k]) for k in range(n)]

_MF = {}
def min_facts(P, n0, N, Fmax=None):
    """窓の入口 n0 で N が成り立つのに必要な最小の事実(後ろ向きに伝える)。0 番に事実が要る(= 証明できない)なら None。
    Lean の invOK(各辺 Fs[s] ⊆ out(Fs[k]))を満たす最小の Fs を作るので、検査が小さくて済む"""
    n = len(P)
    if Fmax is None: Fmax = facts_for(P)
    key = id(Fmax)
    if key not in _MF or _MF[key][0] is not Fmax or _MF[key][3] != n:
        labidx = {}
        for i, o in enumerate(P):
            if o.kind == "lab" and o.n not in labidx: labidx[o.n] = i
        succ = [[s2 for s2 in item_succ(P, k, labidx) if s2 < n] for k in range(n)]
        pred = [[] for _ in range(n)]
        for k in range(n):
            for s2 in succ[k]: pred[s2].append(k)
        _MF.clear()
        _MF[key] = (Fmax, {}, (succ, pred), n)
    _, whys, (succ, pred), _ = _MF[key]
    def why(k):
        if k not in whys: whys[k] = out_why(P[k], set(Fmax[k]))
        return whys[k]
    F = [set() for _ in range(n + 1)]
    F[n0] = set(N)
    # n0 の事実を導く前の pc から後ろ向きに
    work = list(pred[n0]) if n0 < n else []
    work += [k for k in range(n) if n0 in succ[k]] if False else []
    inq = set(work)
    # 初回: 後続に事実がある pc をすべて見る(n0 の前任者から始める)
    while work:
        k = work.pop(); inq.discard(k)
        need = set(F[k])
        w = why(k)
        for s2 in succ[k]:
            for p in F[s2]:
                if p not in w: return None
                need |= w[p]
        if need != F[k]:
            F[k] = need
            for q in pred[k]:
                if q not in inq: inq.add(q); work.append(q)
    if F[0]: return None
    return [sorted(F[k]) for k in range(n)]

def lean_facts(Fs):
    return "[" + ", ".join("[" + ", ".join("(%d, %d)" % p for p in f) + "]" for f in Fs) + "]"

OBS = [12]      # 観測しないレジスタは x9〜OBS[0]。覗き穴の検証は x9〜x12(作業用)、sign_opt の検証は x9〜x18(呼び出しで壊れてよいレジスタ)
def live_obs(x): return x < 9 or x > OBS[0]          # 出力として観測するレジスタ

def item_succ(P, k, labidx):
    o = P[k]
    if o.kind == "bcL": return [labidx.get(o.n, len(P)), k + 1]
    if o.kind == "bL": return [labidx.get(o.n, len(P))]
    if o.kind in ("cbzL", "tbzL", "ovL"): return [labidx.get(o.n, len(P)), k + 1]
    return [k + 1]

def find_cert(P, n0, m, a):
    """a がこのあと読まれない pc の集合 S(最大不動点)の補集合 T を返す。n0 が S に入らなければ None"""
    labidx = {}
    for i, o in enumerate(P):
        if o.kind == "lab" and o.n not in labidx: labidx[o.n] = i
    n = len(P)
    S = {k for k in range(n) if k < n0 or k == n0 or k >= n0 + m}
    ok_end = not live_obs(a)
    changed = True
    while changed:
        changed = False
        for k in sorted(S):
            if k == n0: good = (n0 + m) in S or (n <= n0 + m and ok_end)
            else:
                o = P[k]
                if a in o.rd: good = False
                elif a in o.wr: good = True
                else: good = all((k2 in S) or (n <= k2 and ok_end) for k2 in item_succ(P, k, labidx))
            if not good: S.discard(k); changed = True
    return [k for k in range(n) if k not in S] if n0 in S else None  # 補集 T


def lean_item(o):
    if o.kind == "ins": return "Item.ins (%s)" % o.fi
    if o.kind == "lab": return "Item.lab %d" % o.n
    if o.kind == "bcL": return "Item.bcL FCond.%s %d" % (o.c, o.n)
    if o.kind == "tbzL": return "Item.tbzL %s %d %d %d" % ("true" if o.nz else "false", o.r, o.b, o.n)
    if o.kind == "cbzL": return "Item.cbzL %s %d %d" % ("true" if o.nz else "false", o.r, o.n)
    if o.kind == "ovL": return "Item.ovL %d" % o.n
    return "Item.bL %d" % o.n

_SP_WRITES_ONE = {"movz", "mov", "add", "sub", "addI", "subI", "mul", "smulh", "sdiv", "msub", "csel", "movi", "neg", "shi", "asri", "ldr"}   # 書くのがレジスタ 1 つだけの命令
def sp_safe(ops):
    """`x29`・`sp`(29・31)を読む命令は `sp` だけを書く(Lean の `spCheck` より保守的: 疑わしければ False)。promote の実機の定理(枠の大きさが前後で違う)の前提 `SP`"""
    for o in ops:
        if o.kind == "ins":
            m = re.match(r"FI\.(\w+)((?:\s+(?:\d+|\([^()]*\)|true|false|FCond\.\w+))*)\s*$", o.fi)
            if not m: return False
            toks = re.findall(r"\([^()]*\)|\S+", m.group(2))
            regs = [t for t in toks if t.isdigit()]
            if not any(t in ("29", "31") for t in regs): continue
            if not (m.group(1) in _SP_WRITES_ONE and regs and regs[0] == "31"): return False
        elif o.kind in ("tbzL", "cbzL") and o.r in (29, 31): return False
    return True

def da_cert(ops, A):
    """確定代入の証明書: `pc` ごとの「必ず書き済みの局所スロット」(前向きの必ず解析の最大不動点)。長さ len+1(最後が出口)。
    局所(番号 < A)を読む `ldr` が、書き済みでないかもしれなければ None(初期値のごみを読みうる)"""
    n = len(ops)
    lab = {}
    for i, o in enumerate(ops):
        if o.kind == "lab": lab.setdefault(o.n, i)
    def succ(p, o):
        if o.kind in ("ins", "lab"): return [p + 1]
        t = lab.get(o.n, n)
        return [t] if o.kind == "bL" else [p + 1, t]
    def rd(o):
        m = re.match(r"FI\.ldr (\d+) (\d+)$", o.fi) if o.kind == "ins" else None
        return int(m.group(2)) if m else None
    def wr(o):
        m = re.match(r"FI\.str (\d+) (\d+)$", o.fi) if o.kind == "ins" else None
        return int(m.group(2)) if m else None
    allk = frozenset(wr(o) for o in ops if wr(o) is not None)
    D = [allk] * (n + 1); D[0] = frozenset()
    changed = True
    while changed:
        changed = False
        for p, o in enumerate(ops):
            out = D[p] | ({wr(o)} if wr(o) is not None else set())
            for t in succ(p, o):
                t = min(t, n)
                if t != 0 and not D[t] <= out:
                    D[t] = D[t] & out; changed = True
    for p, o in enumerate(ops):
        k = rd(o)
        if k is not None and k < A and k not in D[p]: return None
    return [sorted(d) for d in D]

def lean_list(ops, ins_only=False):
    return "[" + ", ".join(("(%s)" % o.fi) if ins_only else "(%s)" % lean_item(o) for o in ops) + "]"

def fuse_adrp(ls):
    """`adrp xD, .LN` と直後の `add xD, xD, :lo12:.LN` を 1 行の擬似命令 `adrpadd xD, .LN` にする(対でなければそのまま)"""
    ls2, _ = strip_cold(ls)                 # 溢れの冷たい道の塊を外し、`b.vs .Lc` を `bov 戻り先`(Item.ovL)にする
    if ls2 is not None: ls = ls2
    ex = []
    for l in ls:                       # stp/ldp xA, xB, [x29, #N] は 8 バイトの保存・読みの 2 つ(N と N+8)
        m = re.fullmatch(r"(stp|ldp) x(\d+), x(\d+), \[x29, #(\d+)\]", l)
        if m and int(m.group(2)) not in (29, 30) and int(m.group(3)) not in (29, 30):
            op = "str" if m.group(1) == "stp" else "ldr"; n = int(m.group(4))
            ex += ["%s x%s, [x29, #%d]" % (op, m.group(2), n), "%s x%s, [x29, #%d]" % (op, m.group(3), n + 8)]
        else: ex.append(l)
    ls = ex
    out = []; i = 0
    while i < len(ls):
        m = re.fullmatch(r"adrp x(\d+), (\.L\w+)", ls[i])
        out.append(ls[i]); i += 1          # adrp と add :lo12: は融合しない(並べ替えで離れうるので、どちらも 1 命令として扱う。parse 参照)
    return out

def split_regions(pre_ls, post_ls, labs):
    """差分を『単位』の並びに分ける。変わらない命令は 1 命令ずつ、変わった部分は 1 塊(前の並び・後の並び)。None なら扱えない命令がある"""
    pre_ls, post_ls = fuse_adrp(pre_ls), fuse_adrp(post_ls)
    a, b = parse(pre_ls, labs), parse(post_ls, labs)
    if a is None or b is None: return None
    pa, pb = a[0], b[0]
    # 後が前の部分列(削除だけ)なら、最も早く合わせる(difflib は削除と置換を混ぜた窓にすることがある)
    j = 0; keep = []
    for q, ln in enumerate(pre_ls):
        if j < len(post_ls) and ln == post_ls[j]: keep.append(q); j += 1
    if j == len(post_ls) and len(post_ls) < len(pre_ls):
        units = []; ks = set(keep)
        for q in range(len(pre_ls)):
            units.append(["eq", [pa[q]], [pa[q]], "old"] if q in ks else ["rg", [pa[q]], [], "old"])
        return units
    sm = difflib.SequenceMatcher(None, pre_ls, post_ls, autojunk=False)
    units = []
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == "equal":
            for q in range(i1, i2): units.append(["eq", [pa[q]], [pa[q]], "old"])
        elif tag == "delete":                       # 連続する削除は 1 命令ずつの窓にする(1 つずつ検証できる)
            for q in range(i1, i2): units.append(["rg", [pa[q]], [], "old"])
        elif FINE[0]: units += fine_units(pre_ls[i1:i2], post_ls[j1:j2], pa[i1:i2], pb[j1:j2])
        else: units.append(["rg", pa[i1:i2], pb[j1:j2], "old"])
    return units

FINE = [False]       # True: 置換の塊を、命令の名前で揃えた小さな塊に分ける(1 つの塊で 2 つ以上のレジスタが変わるとき。validate_function の再試行)
def fine_units(la, lb, oa, ob):
    key = lambda l: l.split()[0] if l.split() else l
    units = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, [key(l) for l in la], [key(l) for l in lb], autojunk=False).get_opcodes():
        if tag == "equal":
            for q in range(i2 - i1):
                a, b = oa[i1 + q], ob[j1 + q]
                units.append(["eq", [a], [a], "old"] if la[i1 + q] == lb[j1 + q] else ["rg", [a], [b], "old"])
        elif tag == "delete":
            for q in range(i1, i2): units.append(["rg", [oa[q]], [], "old"])
        else: units.append(["rg", oa[i1:i2], ob[j1:j2], "old"])
    return units

def cur_prog(segs, upto=None):
    out = []
    for sg in segs[:upto]:
        out += sg[2] if sg[3] == "new" else sg[1]
    return out

ARGBASE = 100000     # promote の検証: 積み上げ引数([x29,#o]、o ≥ 枠の大きさ F)の枠の番号は ARGBASE + (o - F)。枠を大きくしても同じ番号になる(局所の枠は x29 から数えた k のまま)

def frame_of(ls):
    """関数の行から枠の大きさ F(エピローグ `ldp x29, x30, [sp], #F`)。無ければ None"""
    for a in ls:
        m = re.fullmatch(r"ldp x29, x30, \[sp\], #(\d+)", a)
        if m: return int(m.group(1))
    return None

def norm_frame(ls, F):
    """`[x29, #o]`(o ≥ F)を `[x29, #(ARGBASE + o - F)]` に書き換える(積み上げ引数を枠の大きさによらない番号にする)"""
    def f(l):
        return re.sub(r"\[x29, #(\d+)\]", lambda m: "[x29, #%d]" % (ARGBASE + int(m.group(1)) - F) if int(m.group(1)) >= F else m.group(0), l)
    return [f(l) for l in ls]

PROMO = re.compile(r"FI\.(str|ldr|mov) (\d+) (\d+)")
def explode_promote(segs):
    """promote の塊を小さな単位に分ける: 保存(`str xc,[枠]`)・復元(`ldr xc,[枠]`)の追加、`str xN,[k]` → `mov xc,xN`(= `mov` の追加 + `str` の除去)、`ldr xM,[k]` → `mov xM,xc`"""
    out = []
    for sg in segs:
        if sg[0] != "rg" or not sg[2] or not all(o.kind == "ins" for o in sg[1] + sg[2]): out.append(sg); continue
        O, N = sg[1], sg[2]
        mm = lambda o: PROMO.fullmatch(str(o.fi))
        if any(mm(o) is None for o in O + N): out.append(sg); continue
        saves = [o for o in N if mm(o).group(1) == "str" and 19 <= int(mm(o).group(2)) <= 28]
        rests = [o for o in N if mm(o).group(1) == "ldr" and 19 <= int(mm(o).group(2)) <= 28]
        rest = [o for o in N if o not in saves and o not in rests]
        pairs = []
        ok = len(rest) == len(O)
        for a, b in zip(O, rest):
            ma, mb = mm(a), mm(b)
            if ok and ma.group(1) == "str" and mb.group(1) == "mov" and mb.group(3) == ma.group(2) and 19 <= int(mb.group(2)) <= 28: pairs.append(("st", a, b))
            elif ok and ma.group(1) == "ldr" and mb.group(1) == "mov" and mb.group(2) == ma.group(2) and 19 <= int(mb.group(3)) <= 28: pairs.append(("ld", a, b))
            else: ok = False
        if not ok or not (saves or rests or pairs): out.append(sg); continue
        for o in saves: out.append(["rg", [], [o], "old"])
        for kd, a, b in pairs:
            if kd == "st": out.append(["rg", [a], [], "old"]); out.append(["rg", [], [b], "old"])
            else: out.append(["rg", [a], [b], "old"])
        for o in rests: out.append(["rg", [], [o], "old"])
    return out

_FLAGS = [("f", "N"), ("f", "Z"), ("f", "C"), ("f", "V")]
_KNOWN = {"movz", "mov", "movi", "cmpR", "cmpI", "cmpAsr", "adds", "subs", "add", "sub", "addI", "subI", "addsI", "subsI", "mul", "smulh", "sdiv", "msub",
          "csel", "neg", "ldr", "str", "lsl", "lsr", "asr", "pldx", "pld", "pst", "call"}

def fp(o):
    """命令の足跡(読む場所・書く場所)。Lean の FI.rdL・FI.wrL と同じか、それより大きく取る(Python が通したものは Lean も通る)。未知の命令は None"""
    if o.kind != "ins" or o.sym[0] not in _KNOWN: return None
    n = o.sym[0]
    rd = {("r", x) for x in o.rd}; wr = {("r", x) for x in o.wr}
    if getattr(o, "flags", False): wr |= set(_FLAGS)
    if getattr(o, "usesflags", False): rd |= set(_FLAGS)
    if n == "ldr": rd.add(("m", o.sym[2]))
    if n == "str": wr.add(("m", o.sym[2]))
    if n in ("pld", "pldx", "pst", "call"): rd.add(("m", WORLD))
    if n in ("pst", "call"): wr.add(("m", WORLD))
    return rd, wr

def indep(a, b):
    """Lean の Indep a b(a の書き先は b の読み先にも書き先にも無く、b の書き先は a の読み先に無い)"""
    fa, fb = fp(a), fp(b)
    if fa is None or fb is None: return False
    return not (fa[1] & (fb[0] | fb[1])) and not (fb[1] & fa[0])

def swap_plan(W, W2):
    """W を W2 に並べ替える、隣り合う入れ替えの位置の並び(各入れ替えで Indep が成り立つもの)。並べ替えでない・衝突があれば None"""
    if len(W) != len(W2) or sorted(str(o.fi) for o in W) != sorted(str(o.fi) for o in W2): return None
    cur = list(W); ps = []
    for t in range(len(W2)):
        p = next((q for q in range(t, len(cur)) if str(cur[q].fi) == str(W2[t].fi)), None)
        if p is None: return None
        for q in range(p - 1, t - 1, -1):
            if not indep(cur[q], cur[q + 1]): return None
            cur[q], cur[q + 1] = cur[q + 1], cur[q]; ps.append(q)
    return ps

def _validate_function0(pre_ls, post_ls, Fa=None, Fb=None):
    """(段の Lean 文の並び, 失敗の理由) を返す。窓が 1 つの差分で足りないとき(前の `mov` からの伝播など)は、
    前後の変わらない命令も含めて広げる(分岐・ラベルをまたがない範囲)"""
    labs = {}
    promo = Fa is not None and Fb is not None and Fa != Fb
    if promo: pre_ls, post_ls = norm_frame(pre_ls, Fa), norm_frame(post_ls, Fb)
    segs = split_regions(pre_ls, post_ls, labs)
    if segs is None: return [], "未対応の命令"
    if promo: segs = explode_promote(segs)
    stmts = []
    def ver(sg, new): return sg[2] if (new or sg[3] == "new") else sg[1]
    todo = [i for i, sg in enumerate(segs) if sg[0] == "rg"]
    while todo:
        progress = False
        for i in list(todo):
            n = len(segs)
            # `mov xd, xs; cbz xd, L` → `mov xd, xs; cbz xs, L`(直後の xd = xs。SirZBr.lean の cbzSubOK)。その後の mov の除去は通常の窓
            sg = segs[i]
            if [o.kind for o in sg[1]] == ["ins", "cbzL"] and [o.kind for o in sg[2]] == ["cbzL"]:
                mm = re.fullmatch(r"FI\.mov (\d+) (\d+)", str(sg[1][0].fi))
                c0, c1 = sg[1][1], sg[2][0]
                if mm and c0.r == int(mm.group(1)) and c1.r == int(mm.group(2)) and c0.nz == c1.nz and c0.n == c1.n:
                    A_ = cur_prog(segs, i); B_ = cur_prog(segs[i + 1:])
                    if len(A_) + len(B_) + 2 <= MAXP:
                        stmts.append("example : cbzSubOK %s %s = true := by decide +kernel\n" % (lean_list(A_), lean_list(B_)))
                        segs[i] = ["rg", [sg[1][0]], [], "old"]
                        segs.insert(i + 1, ["eq", [c1], [c1], "old"])
                        todo[:] = [t + 1 if t > i else t for t in todo]
                        progress = True; break
            # 塊の中に cbz の読み替えが 1 つだけあり、他が命令だけなら、前の命令の窓・cbz の読み替え・後の命令の窓に分ける
            k1, k2 = [o.kind for o in segs[i][1]], [o.kind for o in segs[i][2]]
            if k1.count("cbzL") == 1 and k2.count("cbzL") == 1 and set(k1) <= {"ins", "cbzL"} and set(k2) <= {"ins", "cbzL"} and len(k1) + len(k2) > 2:
                sg = segs[i]; i1, i2 = k1.index("cbzL"), k2.index("cbzL")
                parts = [["rg", sg[1][:i1], sg[2][:i2], "old"], ["rg", sg[1][i1:i1 + 1], sg[2][i2:i2 + 1], "old"], ["rg", sg[1][i1 + 1:], sg[2][i2 + 1:], "old"]]
                parts = [p for p in parts if p[1] or p[2]]
                segs[i:i + 1] = parts
                todo[:] = [t for t in todo if t != i]
                todo[:] = [t + len(parts) - 1 if t > i else t for t in todo]
                todo.extend(range(i, i + len(parts))); todo.sort()
                progress = True; break
            # 事実つきの `cbz` の読み替え(SirZBr.lean の cbzSubFOK): `cbz xr, L` → `cbz xr', L`(入口で r = r' が成り立つ)
            if [o.kind for o in segs[i][1]] == ["cbzL"] and [o.kind for o in segs[i][2]] == ["cbzL"]:
                c0, c1 = segs[i][1][0], segs[i][2][0]
                if c0.nz == c1.nz and c0.n == c1.n and c0.r != c1.r:
                    pre_ = cur_prog(segs, i); post_ = cur_prog(segs[i + 1:]); P_ = pre_ + segs[i][1] + post_
                    if len(P_) <= MAXP:
                        Fmax_ = facts_for(P_)
                        if (c0.r, CB2 + c1.r) in Fmax_[len(pre_)]:
                            Fm_ = min_facts(P_, len(pre_), [(c0.r, CB2 + c1.r)], Fmax_)
                            if Fm_ is not None:
                                stmts.append("example : cbzSubFOK %s %s %s %d %d %d %s = true := by decide +kernel\n" % (
                                    lean_list(pre_), lean_list(post_), "true" if c0.nz else "false", c0.r, c1.r, c0.n, lean_facts(Fm_)))
                                segs[i][3] = "new"; todo.remove(i); progress = True; break
            # `b.c L0; mov xd, xd; b L1; L0:` → `b.!c L1; L0:`: 間の自己コピー(何もしない)を先に窓として消し、残りを分岐の反転にする
            if [o.kind for o in segs[i][1]] == ["bcL", "ins", "bL"] and [o.kind for o in segs[i][2]] == ["bcL"] \
                    and re.fullmatch(r"FI\.mov (\d+) \1", str(segs[i][1][1].fi)):
                sg = segs[i]
                segs[i:i + 1] = [["rg", [sg[1][1]], [], "old"], ["rg", [sg[1][0], sg[1][2]], sg[2], "old"]]
                todo[:] = [t + 1 if t > i else t for t in todo if t != i]
                todo.extend([i, i + 1]); todo.sort()
                progress = True; break
            # 分岐の反転 `b.c L0; b L1; L0:` → `b.!c L1; L0:`(SirZBr.lean の invBrOK)
            if [o.kind for o in segs[i][1]] == ["bcL", "bL"] and [o.kind for o in segs[i][2]] == ["bcL"]:
                NEG = {"eq": "ne", "ne": "eq", "cs": "cc", "cc": "cs", "mi": "pl", "pl": "mi", "vs": "vc", "vc": "vs",
                       "hi": "ls", "ls": "hi", "ge": "lt", "lt": "ge", "gt": "le", "le": "gt"}
                b0, b1, b2 = segs[i][1][0], segs[i][1][1], segs[i][2][0]
                pre_ = cur_prog(segs, i); post_ = cur_prog(segs[i + 1:])
                if NEG.get(b0.c) == b2.c and b2.n == b1.n and post_ and post_[0].kind == "lab" and post_[0].n == b0.n \
                        and not any(o.kind == "lab" and o.n == b0.n for o in pre_) and len(pre_) + len(post_) + 2 <= MAXP:
                    stmts.append("example : invBrOK %s %s %d = true := by decide +kernel\n" % (lean_list(pre_), lean_list(post_[1:]), b0.n))
                    segs[i][3] = "new"; todo.remove(i); progress = True; break
            # デッドな枠スロットへの保存の除去(SirZDs.lean の dsCertOK): 窓 `[str xa,[x29,#k]] → []`。
            # 証明書 S = スロット k がこの先で読まれない位置(最大不動点)。直後の位置が S に入っていること
            dsw = segs[i][1] if (len(segs[i][1]) == 1 and not segs[i][2]) else (segs[i][2] if (len(segs[i][2]) == 1 and not segs[i][1]) else None)    # 足すだけの塊(promote の保存)は、足した後の列から消す窓として検査する
            if dsw is not None and dsw[0].kind == "ins":
                md = re.fullmatch(r"FI\.str (\d+) (\d+)", str(dsw[0].fi))
                if md:
                    aa, kk = int(md.group(1)), int(md.group(2))
                    pre_ = cur_prog(segs, i); post_ = cur_prog(segs[i + 1:]); P_ = pre_ + dsw + post_
                    nP = len(P_)
                    if post_ and nP <= MAXP:
                        labidx_ = {}
                        for q, o in enumerate(P_):
                            if o.kind == "lab" and o.n not in labidx_: labidx_[o.n] = q
                        def rdk(o): return o.kind == "ins" and re.fullmatch(r"FI\.ldr \d+ %d" % kk, str(o.fi)) is not None
                        def strk(o): return o.kind == "ins" and re.fullmatch(r"FI\.str \d+ %d" % kk, str(o.fi)) is not None
                        S_ = set(range(nP)); ch_ = True
                        while ch_:
                            ch_ = False
                            for q in sorted(S_):
                                o = P_[q]
                                good = (not rdk(o)) and (strk(o) or all((q2 in S_) or q2 >= nP for q2 in item_succ(P_, q, labidx_)))
                                if not good: S_.discard(q); ch_ = True
                        if len(pre_) + 1 in S_:
                            Tb_ = "[" + ", ".join("false" if q in S_ else "true" for q in range(nP)) + "]"
                            stmts.append("example : dsCertOK %s %s %d %d %s = true := by decide +kernel\n" % (lean_list(pre_), lean_list(post_), aa, kk, Tb_))
                            segs[i][3] = "new"; todo.remove(i); progress = True; break
            # 末尾に到達できない塊を足す(SirZBr.lean の extOK: 旧は無条件分岐で終わり、足す塊のラベルは旧のどの分岐の行き先でもない)
            if not segs[i][1] and segs[i][2] and i == len(segs) - 1:
                pre_ = cur_prog(segs, i)
                if pre_ and pre_[-1].kind == "bL" and len(pre_) + len(segs[i][2]) <= MAXP:
                    stmts.append("example : extOK %s %d %s = true := by decide +kernel\n" % (lean_list(pre_[:-1]), pre_[-1].n, lean_list(segs[i][2])))
                    segs[i][3] = "new"; todo.remove(i); progress = True; break
            # `b L; L:` の除去(窓が分岐を含む: SirZBr.lean の bElimOK)
            if [o.kind for o in segs[i][1]] == ["bL"] and not segs[i][2]:
                pre_ = cur_prog(segs, i); post_ = cur_prog(segs[i + 1:]); l_ = segs[i][1][0].n
                if post_ and post_[0].kind == "lab" and post_[0].n == l_ and not any(o.kind == "lab" and o.n == l_ for o in pre_) \
                        and len(pre_) + len(post_) <= MAXP:
                    stmts.append("example : bElimOK %s %s %d = true := by decide +kernel\n" % (lean_list(pre_), lean_list(post_[1:]), l_))
                    segs[i][3] = "new"; todo.remove(i); progress = True; break
            isins = lambda sg: all(o.kind == "ins" for o in sg[1] + sg[2])
            lo = i
            while lo > 0 and isins(segs[lo - 1]): lo -= 1
            hi = i
            while hi + 1 < n and isins(segs[hi + 1]): hi += 1
            spans = sorted(((j, k) for j in range(lo, i + 1) for k in range(i, hi + 1) if k - j < MAXSPAN[0]), key=lambda jk: (jk[1] - jk[0], jk))
            if not USE_FACTS[0]:      # 並べ替え: 直線の区間で変わった塊を全部含む窓を先に試す(命令が遠くへ動くとき。幅の上限を超えてよい)
                rgs = [t for t in range(lo, hi + 1) if segs[t][0] == "rg" and segs[t][3] == "old"]
                if rgs and rgs[-1] - rgs[0] >= MAXSPAN[0] and rgs[0] <= i <= rgs[-1]: spans = [(rgs[0], rgs[-1])] + spans
            for j, k in spans:
                span = segs[j:k + 1]
                W = [o for sg in span for o in ver(sg, False)]
                W2 = [o for sg in span for o in ver(sg, True)]
                if not W and W2 and j == k == i and all(o.kind == "ins" for o in W2):
                    W, W2 = W2, []          # 命令を足すだけの塊は、足した後の列から命令を消す窓として検証する(デッドな書き込みの追加。licm のヘッダ前への複写)
                if not W or any(o.kind != "ins" for o in W + W2): continue
                pre = cur_prog(segs, j); post = cur_prog(segs[k + 1:])
                P = pre + W + post
                cand = sorted({x for o in W + W2 for x in o.wr}) + list(range(9, OBS[0] + 1)) + [8, 7, 6, 5, 4, 3, 2, 1, 0]
                done = False
                # 命令の並べ替えだけの窓は、足跡の衝突が無い入れ替えの列として検査する(SirZSwap.lean の schedOK。記号実行より小さい)
                ps = swap_plan(W, W2) if (W and W2 and len(P) <= MAXP) else None
                if ps is not None and ps:
                    for a_ in [99] + cand:
                        if any(a_ in o.rd for o in W): continue
                        S = find_cert(P, len(pre), len(W), a_)
                        if S is None: continue
                        S = "[" + ", ".join("true" if k in set(S) else "false" for k in range(len(P))) + "]"
                        stmts.append("example : schedOK %s %s %s %s %s %d (fun x => decide (x < 9 ∨ %d < x)) %s = true := by decide +kernel\n" % (
                            lean_list(pre), lean_list(post), lean_list(W, True), lean_list(W2, True), "[" + ", ".join(map(str, ps)) + "]", a_, OBS[0], S))
                        for q in range(j, k + 1):
                            segs[q][3] = "new"
                            if q in todo: todo.remove(q)
                        done = True; break
                    if done: progress = True; break
                Fs = None
                for a_ in cand:
                    for use_f in ((False, True) if USE_FACTS[0] else (False,)):
                        if use_f:
                            if Fs is None: Fs = facts_for(P)
                            rd_ = {x for o in W + W2 for x in (set(o.rd) | set(o.wr))} | {SL + o.sym[2] for o in W + W2 if o.kind == "ins" and o.sym[0] in ("ldr", "str")}
                            N = [p for p in Fs[len(pre)] if p[0] != a_ and not refs_reg(p[1], a_) and p[0] in rd_]
                            if not N: continue
                            Fm = None
                            for sub in [[p] for p in N] + [[p, q] for ii, p in enumerate(N) for q in N[ii + 1:] if p[0] != q[0]][:60] + ([N] if len(N) > 1 else []):    # 1 つの事実で足りるものから試す(余計な事実は証明を壊すことがある)
                                Fm = min_facts(P, len(pre), sub, Fs)
                                if Fm is not None and win_ok(a_, W, W2, [p for p in Fm[len(pre)] if p[0] != a_ and not refs_reg(p[1], a_)]): break
                                Fm = None
                            if Fm is None: continue
                            fac = [p for p in Fm[len(pre)] if p[0] != a_ and not refs_reg(p[1], a_)]
                        else: fac = []
                        if not win_ok(a_, W, W2, fac): continue
                        if len(P) > MAXP: continue          # 大きすぎる窓は Lean のカーネルがメモリを使い切るので対象外
                        S = find_cert(P, len(pre), len(W), a_)
                        if S is None: continue
                        S = "[" + ", ".join("true" if k in set(S) else "false" for k in range(len(P))) + "]"   # 印(長さ n の Bool 列)
                        if use_f:
                            stmts.append("example : peepOKI %s %s %s %s %d (fun x => decide (x < 9 ∨ %d < x)) %s %s = true := by decide +kernel\n" % (
                                lean_list(pre), lean_list(post), lean_list(W, True), lean_list(W2, True), a_, OBS[0], S, lean_facts(Fm)))
                        else:
                            stmts.append("example : peepOK %s %s %s %s %d (fun x => decide (x < 9 ∨ %d < x)) %s = true := by decide +kernel\n" % (
                                lean_list(pre), lean_list(post), lean_list(W, True), lean_list(W2, True), a_, OBS[0], S))
                        for q in range(j, k + 1):
                            segs[q][3] = "new"
                            if q in todo: todo.remove(q)
                        done = True; break
                    if done: break
                if done: progress = True; break
            if progress: break
        if not progress:
            FAILS.extend([segs[i][1], segs[i][2], cur_prog(segs, i), cur_prog(segs[i + 1:])] for i in todo)
            return stmts, "順序をつけられない窓(%d 個)" % len(todo)
    return stmts, None


PREAMBLE = "import SirZCert\nimport SirZDs\nimport SirZSwap\nimport SirZPromote\nimport SirZStkArg\nimport SirZCallZ3\nopen SirZT SirZF SirZStkArg\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"


def validate_function(pre_ls, post_ls, Fa=None, Fb=None, depth=0):
    """_validate_function0 に、1 つの窓で足りないときの分解を足す: 差分の塊の旧に `ldr d,[k]`、新に `mov d,r`(r は入口で枠 k と等しい)があるとき、
    (1) 塊の先頭に `mov d,r` を足す(デッドな書き込みの追加)、(2) `ldr d,[k]` を消す(コピーの事実による冗長除去)、(3) 残りの差分、の 3 手に分けて検証する"""
    if depth == 0 and max(len(pre_ls), len(post_ls)) > MAXFN[0]: return [], "大きすぎる関数"
    st, why = _validate_function0(pre_ls, post_ls, Fa, Fb)
    if why and depth == 0 and str(why).startswith("順序をつけられない窓") and not FINE[0]:
        FINE[0] = True
        try: st2, why2 = _validate_function0(pre_ls, post_ls, Fa, Fb)
        finally: FINE[0] = False
        if not why2: return st2, why2
    if not why or depth >= 30 or Fa is not None or not str(why).startswith("順序をつけられない窓"): return st, why
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, pre_ls, post_ls, autojunk=False).get_opcodes():
        if tag != "replace": continue
        # `ldr xd,[k]; cbz xd,L` → `cbz xr,L`(入口で r = 枠 k): ldr → mov(コピーの事実)、cbz の読み替え(cbzSubFOK)、mov の除去(デッドな書き込み)の 3 手
        if i2 - i1 == 2 and j2 - j1 == 1:
            try: o1 = parse([pre_ls[i1]], {})[0][0]; o2 = parse([pre_ls[i1 + 1]], {}, )[0][0]; n1 = parse([post_ls[j1]], {})[0][0]
            except BaseException: continue
            m = re.fullmatch(r"FI\.ldr (\d+) (\d+)", str(o1.fi))
            if m and o2.kind == "cbzL" and n1.kind == "cbzL" and o2.r == int(m.group(1)) and n1.r != o2.r:
                mid1 = pre_ls[:i1] + ["mov x%d, x%d" % (o2.r, n1.r)] + pre_ls[i1 + 1:]
                mid2 = pre_ls[:i1] + ["mov x%d, x%d" % (o2.r, n1.r), post_ls[j1]] + pre_ls[i1 + 2:]
                tot = []; ok = True
                for x, y in ((pre_ls, mid1), (mid1, mid2), (mid2, post_ls)):
                    a_, w_ = validate_function(x, y, None, None, depth + 1)
                    tot += a_
                    if w_: ok = False; break
                if ok: return tot, None
        for p in range(i1, i2):
            try: po = parse([pre_ls[p]], {})[0][0]
            except BaseException: continue
            m = re.fullmatch(r"FI\.ldr (\d+) (\d+)", str(po.fi))
            if not m: continue
            d = int(m.group(1))
            for q in range(j1, j2):
                try: qo = parse([post_ls[q]], {})[0][0]
                except BaseException: continue
                if not re.fullmatch(r"FI\.mov %d \d+" % d, str(qo.fi)): continue
                mid1 = pre_ls[:i1] + [post_ls[q]] + pre_ls[i1:]
                mid2 = mid1[:p + 1] + mid1[p + 2:]
                tot = []; ok = True
                for x, y in ((pre_ls, mid1), (mid1, mid2), (mid2, post_ls)):
                    a_, w_ = validate_function(x, y, None, None, depth + 1)
                    tot += a_
                    if w_: ok = False; break
                if ok: return tot, None
    return st, why


# ---- promote の一般の定理(SirZPromote.lean)への出力 ----
_SAVE = re.compile(r"(stp|ldp) x(\d+), x(\d+), \[x29, #(\d+)\]|(str|ldr) x(\d+), \[x29, #(\d+)\]")
_STR = re.compile(r"str x(\d+), \[x29, #(\d+)\]")
_LDR = re.compile(r"ldr x(\d+), \[x29, #(\d+)\]")
_MOV = re.compile(r"mov x(\d+), x(\d+)")

def _is_save(l, Fa):
    """プロローグの保存・エピローグの復元(x19〜x28 を枠の拡張部分 [x29,#N≥Fa] に出し入れする行)"""
    m = _SAVE.fullmatch(l)
    if not m: return False
    if m.group(1): return all(19 <= int(m.group(i)) <= 28 for i in (2, 3)) and int(m.group(4)) >= Fa
    return 19 <= int(m.group(6)) <= 28 and int(m.group(7)) >= Fa

def promote_body(xa, xb, Fa, Fb, full=True):
    """promote の前後の本体(`body_only`)から、SirZPromote の `promoteOK ws P Q = true ∧ exitOK ws P = true` の文を作る。
    入口の保存・出口の復元(`str/ldr xr,[枠の拡張部分]`)は、前の列にも同じ行を足した列 `P` との比較にする(足す操作は窓の検査 `validate_function` で別に検査する)。
    積み上げ引数の番号は枠の大きさによらない番号にそろえる。`full=False` なら保存・復元を取り除いた本体だけを比べる(`exitOK` なし)。{文, 理由}"""
    if Fa is None or Fb is None: return [], "枠が分からない"
    A0 = norm_frame(xa, Fa); B = norm_frame(xb, Fb)
    B = fuse_adrp(B)                            # stp/ldp を 2 つの str/ldr にする
    A0 = fuse_adrp(A0)
    nonsave = [l for l in B if not _is_save(l, Fa)]
    if len(A0) != len(nonsave): return [], "行数が合わない(%d と %d)" % (len(A0), len(nonsave))
    it = iter(A0)
    if full: A = [l if _is_save(l, Fa) else next(it) for l in B]      # 前の列に、後の列と同じ保存・復元を同じ位置に足す
    else: A = A0; B = nonsave
    labs = {}
    pa, pb = parse(A, labs), parse(B, labs)
    if pa is None or pb is None or len(pa[0]) != len(pb[0]): return [], "解析できない"
    P, Q = pa[0], pb[0]
    webs = {}                                   # (k, r) → その網の str・ldr の pc の集合
    saves = {}                                  # (N, r) → 保存・復元の pc の集合(保存先の枠 N は「r を退避する網」)
    for p, (oa, ob) in enumerate(zip(P, Q)):
        if oa.kind == ob.kind and lean_item(oa) == lean_item(ob):
            if oa.kind == "ins" and full:
                fa = oa.fi.split()
                if len(fa) == 3 and fa[0] in ("FI.str", "FI.ldr") and 19 <= int(fa[1]) <= 28 and int(fa[2]) >= 0:
                    saves.setdefault((int(fa[2]), int(fa[1])), set()).add(p)
            continue
        fa = oa.fi.split() if oa.kind == "ins" else []; fb = ob.fi.split() if ob.kind == "ins" else []
        if len(fa) == 3 and len(fb) == 3 and fa[0] == "FI.str" and fb[0] == "FI.mov" and fb[2] == fa[1] and 19 <= int(fb[1]) <= 28:
            webs.setdefault((int(fa[2]), int(fb[1])), set()).add(p)
        elif len(fa) == 3 and len(fb) == 3 and fa[0] == "FI.ldr" and fb[0] == "FI.mov" and fb[1] == fa[1] and 19 <= int(fb[2]) <= 28:
            webs.setdefault((int(fa[2]), int(fb[2])), set()).add(p)
        else: return [], "対応しない項目 %d: %s ↔ %s" % (p, oa.fi if oa.kind == "ins" else oa.kind, ob.fi if ob.kind == "ins" else ob.kind)
    if not webs: return [], "変化なし"
    for (N, r) in saves:                        # 保存先の枠が、網のスロットと重ならない
        if any(k == N for k, _ in webs): return [], "保存先の枠 %d が網のスロットと重なる" % N
    allw = list(webs) + [w for w in saves if w not in webs]          # 網と、保存の網(S・pcs が空)
    labidx = {}
    for i, o in enumerate(P):
        if o.kind == "lab" and o.n not in labidx: labidx[o.n] = i
    n = len(P)
    def slotop(o, k):
        return o.kind == "ins" and o.fi.startswith("FI.str ") and int(o.fi.split()[2]) == k
    def ldrop(o, r):
        return o.kind == "ins" and o.fi.startswith("FI.ldr ") and int(o.fi.split()[1]) == r
    S = {w: set(range(1, n)) if w in webs else set() for w in allw}     # 最大不動点(入口は外)
    preds = {q: [] for q in range(n + 1)}
    for p, o in enumerate(P):
        for q in item_succ(P, p, labidx):
            if q <= n: preds[q].append(p)
    def prom_str(p, w2=None):                   # p が網(w2 か、どれか)の `str`(レジスタ化された書き込み)
        return [w for w, pcs in webs.items() if p in pcs and slotop(P[p], w[0]) and (w2 is None or w == w2)]
    def unp_str(p, k):                          # p がスロット k への、レジスタ化されなかった `str`
        return slotop(P[p], k) and not prom_str(p)
    def kills(p, w):                            # p が網 w の値を壊す: 別の網の `str` が同じレジスタか同じスロットを書く・レジスタ化されない `str` が同じスロットを書く・同じレジスタへの復元
        return any(w2 != w and (w2[1] == w[1] or w2[0] == w[0]) for w2 in prom_str(p)) or unp_str(p, w[0]) or ldrop(P[p], w[1])
    changed = True
    while changed:
        changed = False
        for w in webs:
            for q in sorted(S[w]):
                good = all(prom_str(p, w) or (p in S[w] and not kills(p, w)) for p in preds[q])
                if not good: S[w].discard(q); changed = True
    M = {k: set(range(n + 1)) for k in {k for k, _ in allw}}      # 枠 m k が元の列と変換後の列で等しい pc の最大不動点
    changed = True
    while changed:
        changed = False
        for k in M:
            for q in sorted(M[k]):
                good = all(unp_str(p, k) or (p in M[k] and not any(w[0] == k for w in prom_str(p))) for p in preds[q])
                if not good: M[k].discard(q); changed = True
    E = {r: set(range(n + 1)) for r in {r for _, r in allw}}      # レジスタ r が元の列と変換後の列で等しい pc(入口と、r への復元の後)
    changed = True
    while changed:
        changed = False
        for r in E:
            for q in sorted(E[r]):
                good = all(ldrop(P[p], r) or (p in E[r] and not any(w[1] == r for w in prom_str(p))) for p in preds[q])
                if not good: E[r].discard(q); changed = True
    L = lambda xs: "[" + ", ".join(map(str, sorted(xs))) + "]"
    def RG(xs):                                 # pc の集合 → 区間 [a, b) の並び(長い列を短く表す)
        out = []
        for x in sorted(xs):
            if out and out[-1][1] == x: out[-1][1] = x + 1
            else: out.append([x, x + 1])
        return "[" + ", ".join("(%d, %d)" % tuple(r) for r in out) + "]"
    wl = ", ".join("⟨%d, %d, %s, %s, %s, %s⟩" % (k, r, RG(S[(k, r)]), RG(M[k]), RG(E[r]), L(webs.get((k, r), ()))) for (k, r) in sorted(allw))
    if full and not (sp_safe(P) and sp_safe(Q)): return [], "x29・sp を読む命令(`mov x, sp` など)がある: 枠の大きさが前後で違う実機の定理(SP)の対象外"
    DQ = da_cert(Q, ARGBASE) if full else None
    if full and DQ is None: return [], "初期化前かもしれない局所スロットを読む(確定代入を示せない): 枠の大きさが前後で違う実機の定理の対象外"
    stmt = "example : let ws : List Web := [%s]; let P : List Item := %s; let Q : List Item := %s; let DQ : List (List Nat) := %s; promoteOK ws P Q = true%s := by decide +kernel\n" % (wl, lean_list(P), lean_list(Q), str(DQ).replace("frozenset", "") if DQ is not None else "[]", (" ∧ exitOK ws P = true ∧ pvCheck %d %d P = true ∧ pvCheck %d %d Q = true ∧ psCheck P = true ∧ psCheck Q = true ∧ pwCheck P = true ∧ pwCheck Q = true ∧ strCheck P = true ∧ nbCheck Q = true ∧ spCheck P = true ∧ spCheck Q = true ∧ daCheck %d Q DQ = true ∧ DQ.getD 0 [] = []" % (ARGBASE, Fb, ARGBASE, Fb, ARGBASE)) if full else "")
    if not full: return [stmt], None
    st, why = validate_function(A0, A, 10 ** 9, 10 ** 9 + 16)   # 行は正規化済みなので枠の補正は不要(大きな値で補正を無効にし、Fa ≠ Fb で promote の分解を使う)。 前の列 → 保存・復元を足した列 `P`(レジスタ r は前の列で使われず、枠 N は読まれないので恒等)。窓の検査
    if why: return [], "保存・復元を足す操作を検査できない: %s" % why
    return [stmt] + st, None


def run_lean(stmts, olean, lean=None):
    """Lean に文を検査させる。メモリが積み上がらないよう、大きさの合計がほぼ同じの小さな塊に分け、2 本までの Lean を並列に走らせる。(成功か, 出力)"""
    import concurrent.futures
    lean = lean or LEAN
    nw = max(1, min(os.cpu_count() or 1, int(os.environ.get("SIRZ_LEAN_JOBS", "3"))))
    chunks, cur, size = [], [], 0
    for st in sorted(stmts, key=len, reverse=True):
        cur.append(st); size += len(st)
        if size >= 120000 or len(cur) >= 60: chunks.append(cur); cur, size = [], 0
    if cur: chunks.append(cur)
    def one(ch):
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "pv.lean"); open(p, "w").write(PREAMBLE + "".join(ch)); (os.environ.get("PV_KEEP") and shutil.copy(p, os.environ["PV_KEEP"] + "/pv%d.lean" % id(ch)))
            r = subprocess.run([lean, p], env=dict(os.environ, LEAN_PATH=olean), capture_output=True, text=True, timeout=3000)
        return r.returncode == 0, r.stdout + r.stderr + ("" if r.returncode == 0 else "\n(lean の終了コード %d)" % r.returncode)
    with concurrent.futures.ThreadPoolExecutor(nw) as ex:
        res = list(ex.map(one, chunks))
    return all(ok for ok, _ in res), "".join(m for ok, m in res if not ok)

def collect(src):
    """ソース 1 つ → {関数名: (文の並び, 理由)}。最適化前 = --no-peephole --no-opt、後 = SIGN_OPT=0(覗き穴のみ)。
    覗き穴の各パス(sign_peep.TRACE)の後の列を順にたどり、隣り合う 2 つの列ごとに窓を検証する(1 つの窓で変わるレジスタを 1 つに保つため)"""
    import sign_peep as SP
    pre = fn_bodies(compile_src(src, ["--no-peephole", "--no-opt"]))
    SP.TRACE[0] = []
    try: final = fn_bodies(compile_src(src, [], {"SIGN_OPT": "0"}))
    finally: tr_all, SP.TRACE[0] = SP.TRACE[0], None
    chains = {}
    for tr in tr_all:
        bs = [fn_bodies(l) for l in tr]
        names = [n for n in bs[0] if not n.startswith(".L")]
        if len(names) != 1: continue
        chains[names[0]] = [x[names[0]] for x in bs]
    out = {}
    for f in pre:
        if f not in final: continue
        bodies = chains.get(f, [pre[f], final[f]])
        bodies = bodies + ([final[f]] if bodies[-1] != final[f] else [])
        steps = [body_only(x) for x in bodies]
        if any(x is None for x in steps): out[f] = ([], "本体なし"); continue
        if steps[0] == steps[-1]: out[f] = ([], "変化なし"); continue
        stmts, why = [], None
        for x, y in zip(steps, steps[1:]):
            if x == y: continue
            st, why = validate_function(x, y)
            stmts += st
            if why: break
        out[f] = (stmts, why)
    return out

if __name__ == "__main__":
    import sys
    olean = os.environ.get("SIRZ_OLEAN")
    tot = {"検証": 0, "変化なし": 0, "未対応": 0}
    allst = []
    for path in sys.argv[1:]:
        for f, (st, why) in collect(open(path).read()).items():
            tag = "変化なし" if why == "変化なし" else ("検証" if why is None else "未対応")
            tot[tag] += 1
            if why is None: allst += st
            print("%s %s: %s%s" % (os.path.basename(path), f, tag, "" if why in (None, "変化なし") else " (" + why + ")"))
    print(tot, "文 %d" % len(allst))
    if olean and LEAN and allst:
        ok, msg = run_lean(allst, olean)
        print("Lean:", "OK" if ok else "NG\n" + msg[:2000]); sys.exit(0 if ok else 1)


def collect_dce(src, stage="dce", srcdir=None):
    """sign_opt の dce 段(`avail` の後の列 → `dce` の後の列)だけを検証する。{関数名: (文の並び, 理由)}。
    他の段(avail・promote・licm・並べ替え)は未対応なので、この関数は 1 本の鎖の検証ではなく、dce の各段の検証。"""
    import sign_opt as SO
    SRC_DIR[0] = srcdir
    try:
        for cs in ("ascii", "utf32"):          # ASCII 以外の文字を含むソースは ascii では出せないので utf32 でやり直す
            CHARSET[0] = cs; SO.STAGE[0] = []
            try: compile_src(src, [])
            finally: trs, SO.STAGE[0] = SO.STAGE[0], None
            if trs: break
    finally: CHARSET[0] = "ascii"; SRC_DIR[0] = None
    OBS[0] = 18; MAXSPAN[0] = 16
    try: return _collect_dce(trs, stage)
    finally: OBS[0] = 12; MAXSPAN[0] = 10 ** 9

def _collect_dce(trs, stage="dce"):
    out = {}
    for tr in trs:
        try: names = [n for n in fn_bodies(tr[0][1]) if not n.startswith(".L")]
        except BaseException: continue
        if len(names) != 1: continue
        f = names[0]; stmts, why = [], None; n_st = 0
        for (n0, a), (n1, b) in zip(tr, tr[1:]):
            if n1 != ("promote" if stage == "promote_body" else stage) or a == b: continue
            if os.environ.get("SIRZ_TRACE"): print("fn", f, flush=True)
            xa, xb = body_only(fn_bodies(a)[f]), body_only(fn_bodies(b)[f])
            if xa is None or xb is None: why = "本体なし"; break
            if stage == "promote_body": st, why = promote_body(xa, xb, frame_of(fn_bodies(a)[f]), frame_of(fn_bodies(b)[f]))
            elif stage == "promote": st, why = validate_function(xa, xb, frame_of(fn_bodies(a)[f]), frame_of(fn_bodies(b)[f]))
            elif stage == "sched":
                # 並べ替えは事実なしで足りることが多い(事実の計算は重い)。失敗したら窓を広げ、それでも駄目なら事実つきでやり直す
                old = MAXSPAN[0]
                try:
                    for uf, sp in ((False, old), (False, 48)) + (((True, old),) if len(xa) < 80 else ()):     # 事実の計算は重いので、小さい関数だけ:
                        USE_FACTS[0] = uf; MAXSPAN[0] = max(old, sp)
                        st, why = validate_function(xa, xb)
                        if not why: break
                finally: USE_FACTS[0] = True; MAXSPAN[0] = old
            else: st, why = validate_function(xa, xb)
            stmts += st; n_st += 1
            if why: break
        if n_st or why: out[f] = (stmts, why)
    return out
