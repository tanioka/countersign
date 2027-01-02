"""sign_thread.py — 道ごとに分かっている事を使って、「`!_` か」の確かめを飛ばす(--thread)。関数ごとに、最適化の全部の段の後・短い掛け算の前に当てる。

`n * 3 + 1` では、積が溢れたかを調べた後、溢れた道と溢れない道が 1 度合わさり、そこで「積は `!_` か」をまた調べる。溢れない道から来たなら、答えは分かっている。

 1. 分かっている事を流す(facts): レジスタごとに「字面 c」か「最小値(`!_`)でない」。合わさる所では、全部の道で成り立つ事だけを残す。
    「最小値でない」は、溢れの検査 `ccmp xzr, xR, #1, 条件` の後の `b.vs` が飛ばなかったこと(条件が外れれば V = 1 なので、飛ばないのは条件が成り立ち、
    0 - xR が溢れない = xR が最小値でない時だけ)か、最小値との比べが外れたことから言う
 2. 上から流れ込む道で結果が決まっている比べ(札 L の後の、外へ何も起こさない数命令と `cmp`・`b.eq`/`b.ne`)を、その道から消す。
    ほかの道(溢れた時など)のために、元の並びを関数の後ろへ写し、札 L はそちらへ移す
 3. 札をはさまずに結果が決まっている比べも消す
答え・溢れの印・知らせは変わらない。
"""
import re
from sign_mul32 import _dead
from sign_early import _flags_read, _code, _split
MIN = 1 << 63; M64 = (1 << 64) - 1
_LAB = re.compile(r"(\.?[\w$.]+):$")
_X = re.compile(r"[xw](\d+)$")
_NOWRITE = {"cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp", "str", "strb", "strh", "stp", "stur", "nop", "b", "ret", "cbz", "cbnz", "tbz", "tbnz", "dmb", "stlr"}
_FLAGS = {"cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp", "adds", "subs", "ands"}
_KNOWN = {"add", "sub", "mul", "lsl", "lsr", "asr", "and", "orr", "eor", "neg", "mvn", "smulh", "umulh", "smull", "umull", "sbfx", "ubfx", "sdiv", "udiv", "madd", "msub", "sxtw", "sxtb", "uxtb", "uxtw", "adrp", "adr", "ldr", "ldrb", "ldrh", "ldrsw",
          "ldrsb", "ldur", "adds", "subs", "ands", "cset", "csel", "csinc", "csinv", "csneg", "cneg", "cinc", "fmov", "clz", "rbit", "bic", "orn", "eon", "ror", "extr", "fcvtzs", "scvtf", "fadd", "fsub", "fmul", "fdiv", "fneg", "fabs", "fsqrt"}


def _num(o): return int(o[1:], 0) if re.fullmatch(r"#-?(0x[0-9a-fA-F]+|\d+)", o) else None
def _get(f, o):
    """項について分かっている事: ("c", 字面) か "nm"(最小値でない) か None"""
    if o == "xzr": return ("c", 0)
    if o.startswith("#"): n = _num(o); return None if n is None else ("c", n & M64)
    return f.get(int(o[1:])) if re.fullmatch(r"x\d+", o) else None


def _step(f, c):
    """命令 1 つの後に分かっている事。f は壊さない。"F" は旗について: ("nm", R) は「V = 0 なら xR は最小値でない」、("cmp", a, b) は比べた 2 つの項"""
    mn, p = _split(c)
    if mn is None or mn.startswith("."): return f
    if mn in ("bl", "blr", "svc") : return {k: v for k, v in f.items() if k != "F" and 19 <= k <= 28} if mn != "svc" else {}
    g = dict(f)
    if mn in _FLAGS: g.pop("F", None)
    if mn == "ccmp" and p[0] == "xzr" and p[2] == "#1" and re.fullmatch(r"x\d+", p[1]): g["F"] = ("nm", int(p[1][1:]))
    if mn == "cmp" and len(p) == 2: g["F"] = ("cmp", p[0], p[1])
    if mn in _NOWRITE:
        if "]" in c and ("!" in c or c.rstrip()[-1] != "]"):           # 番地を書き直す形
            m = re.search(r"\[x(\d+)", c)
            if m: _kill(g, int(m.group(1)))
        return g
    if mn in ("mov", "movz") and re.fullmatch(r"x\d+", p[0]):
        d = int(p[0][1:]); v = _get(f, p[1])
        if len(p) == 3: m = re.fullmatch(r"lsl #(\d+)", p[2]); v = ("c", v[1] << int(m.group(1)) & M64) if m and v and v[0] == "c" else None
        _kill(g, d)
        if v: g[d] = v
        return g
    if mn == "movk" and re.fullmatch(r"x\d+", p[0]):
        d = int(p[0][1:]); v = f.get(d); q = int(p[2][5:]) if len(p) == 3 else 0; _kill(g, d)
        if v and v[0] == "c": g[d] = ("c", v[1] & ~(0xFFFF << q) & M64 | int(p[1][1:], 0) << q)
        return g
    if mn == "ldp":
        for o in p[:2]:
            if _X.match(o): _kill(g, int(o[1:]))
    elif mn in _KNOWN:
        if _X.match(p[0]): _kill(g, int(p[0][1:]))
    else: return {}                                                   # 知らない命令: 何も分からない
    if "[" in c and ("!" in c or c.rstrip()[-1] != "]"):
        m = re.search(r"\[x(\d+)", c)
        if m: _kill(g, int(m.group(1)))
    return g


def _kill(g, d):
    g.pop(d, None); F = g.get("F")
    if F and (F[0] == "nm" and F[1] == d or F[0] == "cmp" and "x%d" % d in F[1:]): g.pop("F")


def _meet(a, b):
    out = {}
    for k, v in a.items():
        w = b.get(k)
        if v == w: out[k] = v
        elif k != "F" and v and w and all(x == "nm" or x[0] == "c" and x[1] != MIN for x in (v, w)): out[k] = "nm"
    return out


def _cmp(f, a, b):
    """比べの結果: True(同じ)・False(違う)・None(分からない)"""
    x, y = _get(f, a), _get(f, b)
    if x is None or y is None: return None
    if x[0] == y[0] == "c": return x[1] == y[1]
    if {"nm", ("c", MIN)} == {x, y}: return False
    return None


def _refine(f, cc, taken):
    """`b.cc` の先(taken)か次で、さらに分かる事"""
    F = f.get("F")
    if not F: return f
    if F[0] == "nm" and (cc == "vs" and not taken or cc == "vc" and taken): return {**f, F[1]: f[F[1]] if F[1] in f else "nm"}
    if F[0] == "cmp" and cc in ("eq", "ne"):
        same = (cc == "eq") == taken
        for a, b in (F[1:], F[:0:-1]):
            k = _get(f, b)
            if k and k[0] == "c" and re.fullmatch(r"x\d+", a) and _get(f, a) is None:
                if same: return {**f, int(a[1:]): k}
                if k[1] == MIN: return {**f, int(a[1:]): "nm"}
    return f


def entries(lines):
    """外から入られうる行: 列の頭と、ほかの関数から呼ばれうる札(`.` で始まらない物。再帰の時だけ使う入口 `<名前>.rec` など)"""
    return [0] + [k for k, l in enumerate(lines) if k and re.match(r"[A-Za-z_$][\w.$]*:", l)]


def facts(lines):
    """各行の前で分かっている事(届かない行は None)と、行 k の次へ流れ込む時に分かっている事"""
    where = {m.group(1): k for k, l in enumerate(lines) for m in [_LAB.match(l)] if m}
    at = [None] * (len(lines) + 1); out = [None] * len(lines); work = entries(lines)
    for k in work: at[k] = {}                                          # 入口では、何も分かっていない
    def push(k, f):
        g = f if at[k] is None else _meet(at[k], f)
        if g != at[k]: at[k] = g; work.append(k)
    while work:
        k = work.pop()
        if k >= len(lines): continue
        f = at[k]; c = _code(lines[k]); mn, p = _split(c)
        if mn is None: out[k] = f; push(k + 1, f); continue
        if mn == "ret" or mn == "br": continue
        if mn == "b":
            if p[0] in where: push(where[p[0]], f)
            continue
        if mn[:2] == "b.":
            if p[0] in where: push(where[p[0]], _refine(f, mn[2:], True))
            out[k] = _refine(f, mn[2:], False); push(k + 1, out[k]); continue
        if mn in ("cbz", "cbnz", "tbz", "tbnz"):
            if p[-1] in where: push(where[p[-1]], f)
            out[k] = f; push(k + 1, f); continue
        if mn == "adr" and p[1] in where: return None, None            # 札の番地を取る: どこから来るか分からない
        out[k] = _step(f, c); push(k + 1, out[k])
    return at, out


def _pure(l): mn, p = _split(_code(l)); return mn in ("mov", "movz", "movk", "movn", "add", "sub") and re.fullmatch(r"x\d+", p[0]) is not None


def _one(lines, fresh):
    """1 か所だけ直した列(無ければ None)"""
    at, out = facts(lines)
    if at is None: return None
    where = {m.group(1): k for k, l in enumerate(lines) for m in [_LAB.match(l)] if m}
    for j in range(1, len(lines)):
        m = re.fullmatch(r"\tb\.(eq|ne) (\S+)", _code(lines[j])); q = _split(_code(lines[j - 1]))
        if not m or q[0] != "cmp" or len(q[1]) != 2 or m.group(2) not in where: continue
        cc, tgt = m.groups(); a, b = q[1]
        # 比べの前の、外へ何も起こさない命令。その前が札なら、札の前から流れ込む道だけで見る
        i = j - 1
        while i > 0 and _pure(lines[i - 1]): i -= 1
        lab = _LAB.match(lines[i - 1]) if i and lines[i - 1].startswith(".") else None
        if at[j - 1] is not None and _cmp(at[j - 1], a, b) is not None: lab, f = None, at[j - 1]          # どの道でも決まっている
        else:
            if not lab or i < 2 or out[i - 2] is None or not lines[i - 2].startswith("\t"): continue
            if _split(_code(lines[i - 2]))[0] in ("b", "ret", "br"): continue
            f = out[i - 2]
            for l in lines[i:j - 1]: f = _step(f, _code(l))
        r = _cmp(f, a, b)
        if r is None: continue
        take = r == (cc == "eq"); t = where[tgt]
        if _flags_read(lines, t if take else j + 1): continue
        pure = lines[i:j - 1]; cold = []
        if lab:
            L = lab.group(1); go = fresh()
            cold = [L + ":"] + lines[i:j + 1]
            head = lines[:i - 1]
        else: head = lines[:i]
        rest = lines[j + 1:]
        if take:
            n = next((k for k, l in enumerate(rest) if not l.startswith("\t")), len(rest))
            ends = n and _split(_code(rest[n - 1]))[0] in ("b", "ret")
            if ends and n < len(rest):                                 # 比べが外れた時だけの一続き: 結果が決まったので、こちらの道は通らない
                if lab: cold += rest[:n]
                rest = rest[n:]
            elif lab: cold.append("\tb " + go); rest = [go + ":"] + rest
            if not rest or rest[0] != tgt + ":": rest = ["\tb " + tgt] + rest
        elif lab: cold.append("\tb " + go); rest = [go + ":"] + rest
        new = head + pure + rest + cold
        w2 = {m.group(1): k for k, l in enumerate(new) for m in [_LAB.match(l)] if m}
        # もう読まれない字面を消す(作業用のレジスタ x9〜x16 だけ)
        k = len(head) + len(pure) - 1
        while k >= len(head):
            mn, p = _split(_code(new[k])); d = int(p[0][1:])
            if 9 <= d <= 16 and p[0][0] == "x" and _dead(new, k + 1, d, w2, set()):
                del new[k]; w2 = {m.group(1): z for z, l in enumerate(new) for m in [_LAB.match(l)] if m}
            k -= 1
        return new
    return None


def _dominated(lines, where, k, j):
    """行 j へは、必ず行 k を通って着くか(入口から k を通らずに j へ着けないか)"""
    seen, todo = {k}, entries(lines)
    while todo:
        q = todo.pop()
        if q in seen or q >= len(lines): continue
        if q == j: return False
        seen.add(q); mn, p = _split(_code(lines[q]))
        if mn in ("ret", "br"): continue
        if mn is not None and (mn == "b" or mn[:2] == "b." or mn in ("cbz", "cbnz", "tbz", "tbnz")):
            if p[-1] in where: todo.append(where[p[-1]])
            if mn == "b": continue
        todo.append(q + 1)
    return True


def _clone(lines, room):
    """道の合わさる札 L で、上から流れ込む道だけが知っている事により、先の比べの結果が決まるなら、L から次の札(か飛び)までのひと続きを
    ほかの道のために関数の後ろへ写し、上からの道は合わさらないようにする。直した列と、増えた行数。無ければ None"""
    at, out = facts(lines)
    if at is None: return None
    where = {m.group(1): k for k, l in enumerate(lines) for m in [_LAB.match(l)] if m}
    for L, k in where.items():
        if k == 0 or not L.startswith(".") or out[k - 1] is None or out[k - 1] == at[k] or _split(_code(lines[k - 1]))[0] in ("b", "ret", "br"): continue
        f, found = out[k - 1], False
        for j in range(k + 1, min(len(lines), k + 80)):
            c = _code(lines[j]); mn, p = _split(c)
            if mn in ("b", "ret", "br", "bl", "blr", "svc"): break
            if mn in ("b.eq", "b.ne") and "F" in f and f["F"][0] == "cmp":
                if at[j] is not None and _cmp(f, *f["F"][1:]) is not None and _cmp(at[j], *f["F"][1:]) is None: found = True; break
            f = _refine(f, mn[2:], False) if mn is not None and mn[:2] == "b." else f if mn in (None, "cbz", "cbnz", "tbz", "tbnz") else _step(f, c)
        if not found: continue
        e = k + 1
        while e < len(lines) and lines[e].startswith("\t") and _split(_code(lines[e]))[0] not in ("b", "ret", "br"): e += 1
        if e >= len(lines): continue
        ends = lines[e].startswith("\t"); seg = lines[k + 1:e + ends]
        if len(seg) > room or any(_code(l).startswith("\tadr ") for l in seg): continue
        if any(_dominated(lines, where, k, j) for j, l in enumerate(lines) if l.startswith("\t") and re.search(r"(?<![\w.$])%s$" % re.escape(L), _code(l))): continue      # 輪の頭は分けない
        return lines[:k] + lines[k + 1:] + [L + ":"] + seg + ([] if ends else ["\tb " + lines[e][:-1]]), len(seg) + 1
    return None


def thread(lines, label, trace=False):
    """関数 1 つの列を直す(変えなければ、そのまま)。trace: 道の合わさる先を、上からの道と分けて写すか(既定。--no-trace で切る)"""
    last = next((l for l in reversed(lines) if l.strip()), "")
    if _split(_code(last))[0] not in ("b", "ret") or not last.startswith("\t"): return lines
    n = [0]
    def fresh(): n[0] += 1; return ".Lthr_%s_%d" % (re.sub(r"\W", "_", label), n[0])
    room = min(160, len(lines))                    # 写してよい行の数
    for _ in range(200):
        new = _one(lines, fresh)
        if new is None and trace and room > 0:
            r = _clone(lines, room)
            if r: new = r[0]; room -= r[1]
        if new is None: break
        lines = new
    if trace:                                                          # 分けた後に、どこからも着かなくなった行を消す
        at, _ = facts(lines)
        if at is not None: lines = [l for k, l in enumerate(lines) if at[k] is not None or not l.startswith("\t") or l.startswith("\t.")]
    return lines
