"""sign_copy.py — レジスタの写しを減らす(既定。--no-copies で切る)。関数ごとに、確かめを飛ばす段と短い掛け算の後に当てる。

 1. 使う所を前へ: `mov xd, xs` の後、どちらも書き直されない間は、xd を読む所を xs にする
 2. 置く所を後へ: `計算 xa … mov xb, xa` で、xa が後で読まれず、間の xb が要らないなら、計算の行き先を初めから xb にする。
    間に枝や札があれば、そこへ来る全部の道を戻り、全部の計算の行き先を替える
 3. 読まれない計算を消す(写し・字面・足し算など、ほかに何も起こさない物だけ)
命令の順と、外へ起こる事は変えない。呼び(bl)と関数の外への飛びは、全部のレジスタを読むとする。罠(.Ltrap…)は戻らず、レジスタを読まない。
"""
import re
from sign_early import _code, _split
from sign_thread import entries
_LAB = re.compile(r"(\.?[\w$.]+):$")
_TOK = re.compile(r"(?<![\w.:#])([xw])(\d+)\b")
ALL = (1 << 31) - 1; TMP = 0x1fe00; CALLW = 0x7ffff | 1 << 30        # x0〜x30・x9〜x16・呼びで変わる x0〜x18 と x30
NOKEEP = 1 << 18 | 1 << 29 | 1 << 30                                 # 触らないレジスタ
# 行き先が 1 つで、ほかの項は読むだけの命令
PURE = {"mov", "movz", "movn", "add", "sub", "mul", "lsl", "lsr", "asr", "and", "orr", "eor", "neg", "mvn", "smulh", "umulh", "smull", "umull", "sbfx", "ubfx", "sdiv", "udiv", "madd", "msub", "cset", "csel", "csinc", "csneg", "cneg", "cinc", "sxtw"}
DEST = PURE | {"adds", "subs", "ands", "ldr", "ldrb", "ldrh", "ldrsw"}
READ = {"cmp", "cmn", "tst", "ccmp", "ccmn", "str", "strb", "strh", "stp", "cbz", "cbnz", "tbz", "tbnz"}


def _bits(s): return sum(1 << n for n in {int(m.group(2)) for m in _TOK.finditer(s)})


class _Ins:
    """1 行。use・df はレジスタの集まり(ビット)。kind: "d"(行き先 1 つ)・"r"(読むだけ)・"x"(項を書き換えない)・"-"(札や空の行)"""
    __slots__ = ("kind", "mn", "p", "use", "df")

    def __init__(s, l):
        c = _code(l); s.mn, s.p = _split(c); s.use = s.df = 0; s.kind = "-"
        if s.mn is None or s.mn.startswith("."): return
        wb = "[" in c and ("!" in c or c.rstrip()[-1] != "]")
        if s.mn in DEST and not wb and re.fullmatch(r"[xw]\d+", s.p[0]): s.kind = "d"; s.df = 1 << int(s.p[0][1:]); s.use = _bits(", ".join(s.p[1:]))
        elif s.mn in READ and not wb: s.kind = "r"; s.use = _bits(", ".join(s.p))
        elif s.mn == "b" or s.mn[:2] == "b." or s.mn == "nop": s.kind = "r"
        elif s.mn == "ret": s.kind = "x"; s.use = ALL & ~TMP
        elif s.mn in ("bl", "blr"): s.kind = "x"; s.use = ALL; s.df = CALLW
        elif s.mn == "movk": s.kind = "x"; s.use = s.df = _bits(s.p[0])
        elif s.mn == "ldp" and not wb: s.kind = "x"; s.use = _bits(s.p[2]); s.df = _bits(", ".join(s.p[:2]))
        elif s.mn in ("adrp", "adr"): s.kind = "x"; s.df = _bits(s.p[0])
        elif wb and s.mn in ("ldp", "ldr", "stp", "str"):             # 番地を書き直す形(フレームを積む・降ろすなど)
            m = re.search(r"\[(\w+)", c); base = _bits(m.group(1)); regs = _bits(", ".join(s.p[:2 if s.mn[2] == "p" else 1])); s.kind = "x"
            s.use, s.df = (base, base | regs) if s.mn[0] == "l" else (base | regs, base)
        elif s.mn in ("mov", "add", "sub") and s.p[0] == "sp": s.kind = "x"; s.use = _bits(", ".join(s.p[1:]))
        elif s.mn in ("fmov", "fcvtzs", "scvtf", "fadd", "fsub", "fmul", "fdiv", "fneg", "fabs", "fsqrt", "fcmp", "ldur", "stur"): s.kind = "x"; s.use = _bits(", ".join(s.p)); s.df = 0 if s.mn in ("fcmp", "stur") else _bits(s.p[0])
        else: s.kind = "x"; s.use = ALL                              # 知らない命令: 全部を読み、何かを書く(df は下で全部とみなす)


def _opaque(i): return i.kind == "x" and i.use == ALL and i.mn not in ("bl", "blr")


def _flow(lines, ins):
    """次へ行く行の並びと、関数の外へ出る時に読まれるレジスタ。扱えない形(札の番地を取る・br)なら None"""
    where = {m.group(1): k for k, l in enumerate(lines) for m in [_LAB.match(l)] if m}; n = len(lines); nx = []; out = [0] * n
    for k, i in enumerate(ins):
        fall = [k + 1] if k + 1 < n else []
        if i.mn == "adr" and i.p[1] in where or i.mn == "br": return None
        if i.mn == "ret": nx.append([]); continue
        if i.mn is not None and (i.mn == "b" or i.mn[:2] == "b." or i.mn in ("cbz", "cbnz", "tbz", "tbnz")):
            t = where.get(i.p[-1])
            if t is None: out[k] = 0 if i.p[-1].startswith(".Ltrap") else ALL
            nx.append(([t] if t is not None else []) + ([] if i.mn == "b" else fall)); continue
        if not fall: return None                                       # 列の終わりから落ちる
        nx.append(fall)
    return nx, out


def _live(ins, nx, out):
    """各行の前で、後で読まれうるレジスタ"""
    n = len(ins); pv = [[] for _ in range(n)]
    for k, s in enumerate(nx):
        for t in s: pv[t].append(k)
    live = [0] * n; work = list(range(n)); inq = [True] * n
    while work:
        k = work.pop(); inq[k] = False; o = out[k]
        for t in nx[k]: o |= live[t]
        i = ins[k]; v = o & ~i.df | i.use
        if v != live[k]:
            live[k] = v
            for q in pv[k]:
                if not inq[q]: inq[q] = True; work.append(q)
    return live, pv


def _root(cp, r): return cp.get(r, r)


def _forward(lines, ins, nx, pv):
    """使う所を前へ。変えた数"""
    n = len(ins); at = [None] * n; work = entries(lines)
    for k in work: at[k] = {}                                          # 入口では、何も写っていない
    def step(k, f):
        i = ins[k]
        if i.kind == "-": return f
        if _opaque(i): return {}
        if not i.df: return f
        g = {d: s for d, s in f.items() if not i.df >> d & 1 and not i.df >> s & 1}
        if i.mn == "mov" and i.p[0][0] == "x" and re.fullmatch(r"x\d+", i.p[1]):
            d, s = int(i.p[0][1:]), _root(f, int(i.p[1][1:]))
            if d != s and not (1 << d | 1 << s) & NOKEEP: g[d] = s
        return g
    while work:
        k = work.pop(); f = step(k, at[k])
        for t in nx[k]:
            g = f if at[t] is None else {d: s for d, s in at[t].items() if f.get(d) == s}
            if at[t] is None or g != at[t]: at[t] = g; work.append(t)
    c = 0
    for k, i in enumerate(ins):
        f = at[k]
        if not f or i.kind not in "dr" or not any(i.use >> d & 1 for d in f): continue
        code = lines[k].split("//")[0]; rest = lines[k][len(code):]; m = re.match(r"(\t\S+\s*)(.*)$", code, re.S); ops = m.group(2); first = ""
        if i.kind == "d": first, ops = ops.split(",", 1); first += ","
        new = _TOK.sub(lambda q: q.group(1) + str(_root(f, int(q.group(2)))), ops)
        if new != ops: lines[k] = m.group(1) + first + new + rest; ins[k] = _Ins(lines[k]); c += 1
    return c


def _rename(l, a, b, dest, uses):
    """行 l の x<a>・w<a> を b にする(dest: 行き先、uses: 読む所)"""
    code = l.split("//")[0]; rest = l[len(code):]; m = re.match(r"(\t\S+\s*)(.*)$", code, re.S); ops = m.group(2); first = ""
    sub = lambda s: _TOK.sub(lambda q: q.group(1) + str(b if int(q.group(2)) == a else int(q.group(2))), s)
    if _Ins(l).kind == "d": first, ops = ops.split(",", 1); first = (sub(first) if dest else first) + ","
    return m.group(1) + first + (sub(ops) if uses else ops) + rest


def _back(lines, ins, nx, pv, live, out):
    """置く所を後へ。変えた数。live は、変えた所を直しながら使う"""
    c = 0; ent = set(entries(lines))
    for k in range(len(ins)):
        i = ins[k]
        if i.mn != "mov" or i.kind != "d" or not re.fullmatch(r"x\d+", i.p[0]) or not re.fullmatch(r"x\d+", i.p[1]): continue
        b, a = int(i.p[0][1:]), int(i.p[1][1:]); A, B = 1 << a, 1 << b
        if a == b:
            if lines[k] != "\tnop": lines[k] = "\tnop"; ins[k] = _Ins(lines[k]); c += 1
            continue
        if (A | B) & NOKEEP or any(live[t] & A for t in nx[k]) or k == 0: continue
        region, defs, todo, ok = {k}, set(), list(pv[k]), bool(pv[k])       # region: その行の前で、xa が運ばれている
        while todo and ok:
            q = todo.pop()
            if q in region or q in defs: continue
            j = ins[q]
            if j.df & A:
                if j.kind != "d" or len(defs) > 8: ok = False
                defs.add(q); continue
            if q in ent or j.df & B or j.use & B or j.kind == "x" or len(region) > 200: ok = False; break
            region.add(q); todo += pv[q]
        # region の各行の前で xb は要らず、region の外へ抜ける道では xa も xb も要らない。計算した所からは、region へだけ続く
        if not ok or not defs or k in defs: continue
        for q in region:
            if live[q] & B or out[q] & (A | B) and q != k: ok = False; break
            if q != k and any(t not in region and live[t] & (A | B) for t in nx[q]): ok = False; break
        if ok and any(out[q] or any(t not in region and live[t] & (A | B) for t in nx[q]) for q in defs): ok = False
        if ok and any(q not in region and q not in defs for w in region for q in pv[w]): ok = False
        if not ok: continue
        for q in defs: lines[q] = _rename(lines[q], a, b, True, False); ins[q] = _Ins(lines[q])
        for q in region - {k}:
            if ins[q].use & A: lines[q] = _rename(lines[q], a, b, False, True); ins[q] = _Ins(lines[q])
        lines[k] = "\tnop"; ins[k] = _Ins(lines[k]); c += 1
        for q in region: live[q] = live[q] & ~A | B
    return c


def _sweep(lines, ins, nx, live, out):
    """読まれない計算を消す。変えた数"""
    c = 0
    for k, i in enumerate(ins):
        if i.kind == "d" and i.mn in PURE or i.mn == "movk":
            if not any(live[t] & i.df for t in nx[k]) and not i.df & NOKEEP: lines[k] = "\tnop"; ins[k] = _Ins(lines[k]); c += 1
    return c


def _sink(lines, ins, nx, live, label):
    """冷たい道(溢れた時・短い掛け算に乗らない時)だけが読む写しを、その道の入口へ移す。1 つ移したら True"""
    for k in range(len(ins) - 1, -1, -1):
        i = ins[k]
        if i.mn != "mov" or i.kind != "d" or not re.fullmatch(r"x\d+", i.p[0]) or not re.fullmatch(r"x\d+", i.p[1]) or i.df & NOKEEP or not live[k + 1] & i.df: continue
        ex, j = [], k + 1
        while j < len(ins) and live[j] & i.df:
            q = ins[j]
            if q.kind == "-" or q.use & i.df or q.df & (i.df | i.use) or _opaque(q) or q.mn in ("b", "ret", "bl", "blr") or len(ex) > 4: ex = None; break
            t = [t for t in nx[j] if t != j + 1]
            if t and live[t[0]] & i.df:
                if q.mn != "b.vs" and not re.search(r"\d+m\d+$|^\.Lsnk_", q.p[-1]): ex = None; break
                ex.append(j)
            j += 1
        if not ex or j >= len(ins): continue
        mv = lines[k]; add = []
        for n, e in enumerate(ex):
            m = re.match(r"(\t\S+\s+(?:.*,\s*)?)(\.[\w$.]+)(.*)$", lines[e]); t = m.group(2)
            at = next((z for z, l in enumerate(lines) if l == t + ":"), None)
            if t.startswith(".Lsnk_") and sum(t in _code(l) for l in lines) == 2: lines[at] = lines[at] + "\n" + mv; continue
            c = sum(l.count(":") and l.startswith(".Lsnk_") for l in lines) + len(add) // 3; new = ".Lsnk_%s_%d" % (re.sub(r"\W", "_", label), c)
            lines[e] = m.group(1) + new + m.group(3); add += [new + ":", mv, "\tb " + t]
        lines[k] = "\tnop"; lines += add
        return True
    return False


def copies(lines, label, trace=False):
    """関数 1 つの列を直す(扱えない形なら、そのまま)。trace: 冷たい道だけが読む写しを、そちらへ移すか(既定。--no-trace で切る)"""
    if any(_code(l) == "\tnop" for l in lines): return lines
    lines = list(lines); at = next((k for k, l in enumerate(lines) if l == label + ":"), None)
    if at is None: return lines
    head, body = lines[:at], lines[at:]
    while body and not body[-1].strip(): body.pop()
    tail = lines[at + len(body):]; old = list(body)
    for _ in range(10 if trace else 6):
        ins = [_Ins(l) for l in body]; fl = _flow(body, ins)
        if fl is None: return lines
        nx, out = fl; live, pv = _live(ins, nx, out); c = _forward(body, ins, nx, pv)
        live, pv = _live(ins, nx, out); c += _back(body, ins, nx, pv, live, out)
        live, pv = _live(ins, nx, out); c += _sweep(body, ins, nx, live, out)
        body = [l for l in body if l != "\tnop"]
        for _ in range(40 if trace and not c else 0):
            ins = [_Ins(l) for l in body]; nx, out = _flow(body, ins); live, pv = _live(ins, nx, out)
            if not _sink(body, ins, nx, live, label): break
            c += 1; body = [l for y in body for l in y.split("\n") if l != "\tnop"]
        if not c: break
    return lines if body == old else head + body + tail
