"""sign_early.py — すぐ返る呼びを、枠(スタックの置き場)を作る前に返す(--early)。関数ごとに、全部の段の後で 1 回だけ当てる。

`fib : n ? ⏎ n < 2 : n ⏎ …` のような再帰では、呼びのおよそ半分が最初の枝ですぐ返る。前はその呼びも、深さの検査・枠を積む・レジスタの保存と戻しを全部通っていた。

やり方: 入口から最初の分かれ道までの並び E と、その先で `ret` に着くまでの並び T(分かれ道の無い一続き)を、記号の値で通す。
  * 値は「入口でレジスタ r に入っていた値」・「字面」・「その 2 つからの 1 回の計算」だけを追う。ほかの計算・読みの答えは「分からない」とする
  * E と T にあってよいのは、枠の中だけの読み書き・レジスタの写し・字面・外へ何も起こさない計算だけ。ほか(枠の外への書き込み・呼び・札)があれば、替えない
  * 分かれ道の比べの 2 つの項と、`ret` の時に入口と変わっている返値のレジスタ(x0〜x8・x17)が、追えた値で言え、
    呼び先が保つレジスタ(x19〜x28)が入口の値に戻っていれば、入口に「比べて、成り立てば返値を置いて ret」を足す
  * 元の道では、同じ比べはもう要らないので消す(結果が決まっている)
枠を作らない呼びは、スタックを使わないので、深さの検査(V10)も要らない。
"""
import re
_RET = [*range(0, 9), 17]
_PURE = {"add", "sub", "mul", "lsl", "lsr", "asr", "and", "orr", "eor", "neg", "mvn", "smulh", "smull", "sbfx", "ubfx", "sdiv", "udiv", "madd", "msub", "sxtw", "movk", "movn", "adrp", "adr"}
_ONE = {"add", "sub", "mul", "lsl", "lsr", "asr", "and", "orr", "eor", "neg", "smull"}      # 返値にしてよい 1 回の計算
_NOT = {"eq": "ne", "ne": "eq", "lt": "ge", "ge": "lt", "gt": "le", "le": "gt", "lo": "hs", "hs": "lo", "hi": "ls", "ls": "hi"}
_FLAGR = re.compile(r"\t(b\.\w+|cset|csel|csinc|csinv|csneg|cneg|cinc|ccmp|ccmn|adc|sbc)\b")


def _code(l): return l.split("//")[0].rstrip()
def _split(c):
    m = re.match(r"\t(\S+)\s*(.*)$", c); return (m.group(1), [x.strip() for x in re.split(r",\s*(?![^\[]*\])", m.group(2))]) if m else (None, [])


def _flags_read(lines, k):
    """lines[k] から、旗が書き直される前に読まれるか"""
    for l in lines[k:]:
        c = _code(l); mn, p = _split(c)
        if mn is None: continue
        if _FLAGR.match(c): return True
        if mn in ("cmp", "cmn", "tst", "adds", "subs", "ands", "fcmp", "bl", "ret", "b") or mn in ("cbz", "cbnz", "tbz", "tbnz"): return False      # 区切りの先は、必ず比べ直す(コンパイラの出し方)
    return False


def _step(c, env, mem):
    """命令 1 つを通す。替えてよい命令なら True"""
    mn, p = _split(c)
    def val(o):
        if re.fullmatch(r"x\d+", o): return env.get(int(o[1:]), ("in", int(o[1:])))
        if re.fullmatch(r"#-?(0x[0-9a-fA-F]+|\d+)", o): return ("im", int(o[1:], 0))
        return ("im", 0) if o == "xzr" else None
    reg = lambda o: int(o[1:]) if re.fullmatch(r"x\d+", o) and o not in ("x29", "x30") else None
    fr = lambda o: (lambda m: int(m.group(1) or 0) if m else None)(re.fullmatch(r"\[x29(?:, #(\d+))?\]", o))
    if mn in ("mov", "movz"):
        if reg(p[0]) is None: return False
        v = val(p[1])
        if len(p) == 3:
            m = re.fullmatch(r"lsl #(\d+)", p[2]); v = ("im", v[1] << int(m.group(1))) if m and v and v[0] == "im" else None
        env[reg(p[0])] = v; return True
    if mn in ("str", "stp"):
        k = fr(p[-1])
        if k is None: return False
        for i, o in enumerate(p[:-1]): mem[k + 8 * i] = val(o) if reg(o) is not None or o == "xzr" else None
        return all(reg(o) is not None or o == "xzr" for o in p[:-1])
    if mn in ("ldr", "ldp"):
        k = fr(p[-1])
        if k is None or any(reg(o) is None for o in p[:-1]): return False
        for i, o in enumerate(p[:-1]): env[reg(o)] = mem.get(k + 8 * i)
        return True
    if mn == "movk" and reg(p[0]) is not None:
        v = env.get(reg(p[0])); m = re.fullmatch(r"lsl #(\d+)", p[2]) if len(p) == 3 else None; q = int(m.group(1)) if m else 0
        env[reg(p[0])] = ("im", v[1] & ((1 << 64) - 1) & ~(0xFFFF << q) | int(p[1][1:], 0) << q) if v and v[0] == "im" else None; return True
    if mn == "movn" and reg(p[0]) is not None:
        m = re.fullmatch(r"lsl #(\d+)", p[2]) if len(p) == 3 else None; env[reg(p[0])] = ("im", ~(int(p[1][1:], 0) << (int(m.group(1)) if m else 0))); return True
    if mn in _ONE and p and reg(p[0]) is not None:
        t, rs = [], set()
        for o in p[1:]:
            v = val(o) if re.fullmatch(r"x\d+", o) else None
            if v and v[0] == "in": t.append("x%d" % v[1]); rs.add(v[1])
            elif v and v[0] == "im" and mn in ("add", "sub") and len(p) == 3 and len(t) == 1 and 0 <= v[1] < 4096: t.append("#%d" % v[1])
            elif re.fullmatch(r"#\d+|#0x[0-9a-fA-F]+|lsl #\d+|asr #\d+|lsr #\d+", o): t.append(o)
            else: t = None; break
        env[reg(p[0])] = ("op", mn, tuple(t), frozenset(rs)) if t and rs else None; return True
    if mn in _PURE and p and reg(p[0]) is not None: env[reg(p[0])] = None; return True
    return False


def early(lines, label):
    """(新しい列, 足した比べと飛びの最後の行の番号。替えなければ None)"""
    at = next((i for i, l in enumerate(lines) if l == "%s:" % label), None)
    if at is None or not any(l.startswith("\tbl ") for l in lines): return lines, None
    i = at + 1; m = re.fullmatch(r"\tstp x29, x30, \[sp, #-(\d+)\]!", _code(lines[i]) if i < len(lines) else "")
    if not m or _code(lines[i + 1]) != "\tmov x29, sp": return lines, None
    end = next((_split(_code(l))[0] for l in reversed(lines) if l.startswith("\t")), None)
    if end not in ("ret", "b") or next((l for l in reversed(lines) if l.strip()), "").endswith(":"): return lines, None      # 後ろに足した道へ、流れ込まないこと
    size = m.group(1); env, mem = {}, {}; cmp_ = None; i += 2
    while i < len(lines):                                         # E: 最初の分かれ道まで
        c = _code(lines[i]); mn, p = _split(c)
        if mn in ("cmp", "cmn") and len(p) == 2:
            if cmp_ is not None: return lines, None
            def side(o):
                if o.startswith("#"): return o
                v = env.get(int(o[1:]), ("in", int(o[1:]))) if re.fullmatch(r"x\d+", o) else None
                return None if v is None else "x%d" % v[1] if v[0] == "in" else "#%d" % v[1] if v[0] == "im" and 0 <= v[1] < 4096 else None
            cmp_ = (i, side(p[0]), side(p[1]), mn)
            w = env.get(int(p[1][1:])) if mn == "cmp" and re.fullmatch(r"x\d+", p[1]) else None
            if w and w[0] == "im":                                 # 負の字面との比べは、足し算の比べ(cmn)で同じ旗になる
                u = w[1] & ((1 << 64) - 1); u -= (1 << 64) if u >> 63 else 0
                if -4096 < u < 0: cmp_ = (i, cmp_[1], "#%d" % -u, "cmn")
        elif mn is not None and mn[:2] == "b.": break
        elif mn is None or not _step(c, env, mem): return lines, None
        i += 1
    else: return lines, None
    cc, tgt = _split(_code(lines[i]))[0][2:], _split(_code(lines[i]))[1][0]
    if cmp_ is None or cc not in _NOT or None in cmp_[:3] or not cmp_[1].startswith("x"): return lines, None
    where = {l[:-1]: k for k, l in enumerate(lines) if re.fullmatch(r"\.?[\w$.]+:", l)}

    def run(k):
        """k から ret まで通し、返値を置く命令の並びを返す(言えなければ None)"""
        e, mm = dict(env), dict(mem); n = 0; popped = False
        while k < len(lines) and n < 40:
            c = _code(lines[k]); mn, p = _split(c); n += 1
            if mn is None: k += 1; continue                       # 札・空行
            if mn == "ret": break
            if mn == "b":
                if p[0] not in where: return None
                k = where[p[0]]; continue
            if c == "\tldp x29, x30, [sp], #%s" % size: popped = True; k += 1; continue
            if popped or not _step(c, e, mm): return None
            k += 1
        else: return None
        if not popped or any(e.get(r, ("in", r)) != ("in", r) for r in range(19, 29)): return None
        put = {r: e[r] for r in _RET if r in e and e[r] != ("in", r)}
        if any(v is None for v in put.values()): return None
        out = []
        while put:                                                # 写しの順: まだ要る元の値を壊さない物から
            r = next((r for r in put if not any(v == ("in", r) or v[0] == "op" and r in v[3] for q, v in put.items() if q != r)), None)
            if r is None: return None
            v = put.pop(r)
            if v[0] == "in": out.append("\tmov x%d, x%d" % (r, v[1])); continue
            if v[0] == "op": out.append("\t%s x%d, %s" % (v[1], r, ", ".join(v[2]))); continue
            u = v[1] & ((1 << 64) - 1); cs = [(q, (u >> q) & 0xFFFF) for q in (0, 16, 32, 48)]; nz = [c for c in cs if c[1]] or [(0, 0)]; no = [c for c in cs if c[1] != 0xFFFF]
            if len(no) <= 1: q, c = (no or [(0, 0xFFFF)])[0]; out.append("\tmovn x%d, #%d, lsl #%d" % (r, 0xFFFF ^ c, q))
            elif u < 65536: out.append("\tmov x%d, #%d" % (r, u))
            elif len(nz) <= 2: out += ["\t%s x%d, #0x%x, lsl #%d" % ("movk" if k else "movz", r, c, q) for k, (q, c) in enumerate(nz)]
            else: return None
        return out

    for take in (True, False):
        k = where.get(tgt) if take else i + 1
        o = None if k is None else run(k)
        if o is None: continue
        if not take and tgt not in where or _flags_read(lines, i + 1 if take else where[tgt]): continue      # 消す比べの旗が、まだ要る
        go = ".Learly_%s" % re.sub(r"\W", "_", label); q = cmp_[0]
        after = lines[i + 1:]
        if not take:                                              # 比べが外れた時に続いていた、すぐ返る側の一続きは、もう通らない: 次の札まで消す
            n = next((j for j, l in enumerate(after) if not l.startswith("\t")), len(after)); after = after[n:]
            if not after or after[0] != "%s:" % tgt: after = ["\tb %s" % tgt] + after
        # すぐ返る側は関数の後ろに置く: 続けて進む側は 1 度も飛ばない(途中に置くと、深い再帰が Pi 4 で 10% 遅くなった。2027-01-01)
        head = ["\t%s %s, %s  // すぐ返る呼びは、枠を作る前に返す" % (cmp_[3], cmp_[1], cmp_[2]), "\tb.%s %s" % (cc if take else _NOT[cc], go)]
        return lines[:at + 1] + head + lines[at + 1:q] + lines[q + 1:i] + after + ["%s:" % go] + o + ["\tret"], at + 2
    return lines, None
