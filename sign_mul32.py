"""sign_mul32.py — 64 ビットの掛け算を、値が 32 ビットに収まる時だけ短い掛け算にする(既定。--no-mul32 で切る)。関数ごとに、最適化の全部の段の後で 1 回だけ当てる。

Cortex-A72 では、64 ビットの積(mul・msub)は掛け算器を 3 サイクル、積の上の語(smulh)は 4 サイクル塞ぐ。32 ビットどうしの積(smull・w の msub)は 1 サイクル
(ARM「Cortex-A72 Software Optimization Guide」§3.5)。

 1. 溢れを調べる積(short_mul): `mul`・`smulh`・`cmp`・`ccmp`・`b.vs .Lc` の 5 つを、「項が 32 ビットの符号の伸びなら smull、でなければ前の 5 つ(関数の後ろ)」に替える。
    替えるのは、同じ物どうしの積(2 乗)と、小さい字面との積だけ(--mul32=1 なら 2 乗だけ)。違う 2 つの数の積は、確かめが 2 つ要り、収まらない時に UNO Q で 23% 遅くなったので、替えない(2027-01-01)。
    32 ビットどうしの積の大きさは 2^62 以下なので、溢れず、最小値にも着かない: 前の 5 つなら `b.vs` は飛ばず、x11 は同じ積になる。
    前の 5 つが書く上の語(x12)と旗は、この後で読まれない(読まれないことを確かめた所だけを替える)。
    片方が小さい字面 c の時(`x * 3`)は、32 ビットでなく「c 倍しても 2^62 以下」の大きさまで短い道に乗せる(3 倍なら 2^60 まで)。3・5・9・17 倍と 2 の冪倍は、
    掛け算の命令も使わない。32 ビットを少し超える値で前の道へ落ちると、UNO Q(Cortex-A53)で 41% 遅くなった(2027-01-01)
 2. 余り(MOD32 の印の付いた msub): 割られる数 n が 0 以上 2^31 未満と分かっている時、余りも 0 以上 2^31 未満。下の 32 ビットだけを計算すれば足りる
    (2^32 を法とする計算なので、商と割る数が 32 ビットに収まる必要は無い)。
"""
import re
NONNEG = "積の下の語(字面でない方は負にならない)"
MOD32 = "余り(割られる数は 0 以上 2^31 未満: 下の 32 ビットで足りる)"
_BR = re.compile(r"\t(b|b\.\w+|bl|blr|br|ret|cbz|cbnz|tbz|tbnz|svc)\b")
_FLAGW = re.compile(r"\t(cmp|cmn|adds|subs|ands|tst|ccmp|ccmn|fcmp)\b")
_FLAGR = re.compile(r"\t(b\.\w+|cset|csel|csinc|csinv|csneg|cneg|cinc|ccmp|ccmn|adc|sbc)\b")


def _code(l): return l.split("//")[0].rstrip()
def _uses(l, n): return re.search(r"(?<![\w.#:])[xw]%s\b" % n, _code(l)) is not None


def _dead(lines, at, n, labels, seen):
    """lines[at] から先で、レジスタ x<n> が、書かれる前に読まれることが無いか(分からなければ False)"""
    k = at
    while k < len(lines):
        if k in seen: return True
        seen.add(k); c = _code(lines[k])
        if not c.startswith("\t"): k += 1; continue
        m = re.match(r"\t(\S+)\s*(.*)", c)
        if not m: k += 1; continue
        mn, ops = m.group(1), m.group(2)
        if mn == "ret": return True                                       # x12 は呼び出しをまたいで残らない作業用
        if mn in ("bl", "blr", "br", "svc"): return mn != "br"
        b = re.match(r"(b|b\.\w+|cbz|cbnz|tbz|tbnz)$", mn)
        if b:
            t = ops.split(",")[-1].strip()
            if mn != "b" and mn[:2] != "b." and _uses("\t" + ops, n): return False
            if t not in labels: return mn == "b"                          # 関数の外(罠)へ
            if not _dead(lines, labels[t], n, labels, seen): return False
            if mn == "b": return True
            k += 1; continue
        if mn.startswith("."): k += 1; continue
        p = [x.strip() for x in ops.split(",")]
        rest = ",".join(p[1:])
        if mn in ("str", "stp", "strb", "strh", "cmp", "cmn", "tst", "ccmp", "ccmn", "movk", "stur", "stlr", "stxr", "ldp") or "[" in p[0]:
            if _uses("\t" + ops, n): return False
        else:
            if _uses("\t" + rest, n): return False
            if re.fullmatch(r"[xw]%s" % n, p[0]): return True
        k += 1
    return True


def _const(lines, at, n):
    """lines[at] の直前までの一続きで、x<n> に入っている字面(emit_imm の形: mov、または movz・movn と movk)。分からなければ None"""
    up = []
    for k in range(at - 1, max(-1, at - 16), -1):
        c = _code(lines[k])
        if not c.startswith("\t") or _BR.match(c): return None
        m = re.match(r"\t(mov|movz|movn|movk) x%s, #(-?\w+)(?:, lsl #(\d+))?$" % n, c)
        if m:
            mn, v, sh = m.group(1), int(m.group(2), 0), int(m.group(3) or 0)
            if mn == "movk": up.append((v, sh)); continue
            v = v if mn == "mov" else ~(v << sh) if mn == "movn" else v << sh
            v &= (1 << 64) - 1
            for w, q in reversed(up): v = v & ~(0xFFFF << q) | w << q
            return v - (1 << 64) if v >> 63 else v
        m = re.match(r"\t(\S+)\s+[xw](\d+)\b(?:, [xw](\d+)\b)?", c)
        if m and (m.group(2) == n or m.group(1) == "ldp" and m.group(3) == n): return None
    return None


def _by_const(r, x, y, c, t, pos):
    """x<x> と字面 c(x<y> にも入っている)の積の、短い道の命令 (確かめ, 積)。確かめが成り立てば |x| ≤ 2^(n-1) で、|積| ≤ 2^62(Mul32.lean の const_fits)"""
    n = 63 - (abs(c) - 1).bit_length()                             # |c| ≤ 2^(63-n) なので、2^(n-1)·|c| ≤ 2^62
    if n < 2: return None
    if c > 0 and not c & (c - 1): p = "\tlsl x%s, x%s, #%d" % (r, x, c.bit_length() - 1)
    elif c > 2 and not (c - 1) & (c - 2) and c <= 17: p = "\tadd x%s, x%s, x%s, lsl #%d" % (r, x, x, (c - 1).bit_length() - 1)
    else: p = "\tmul x%s, x%s, x%s" % (r, x, y)
    if pos: return ["\ttst x%s, #0x%x  // 0 以上で 2^%d より小さければ、%d 倍しても溢れない" % (x, (1 << 64) - (1 << (n - 1)), n - 1, c)], p
    return ["\tsbfx x%s, x%s, #0, #%d  // %d ビットに収まれば、%d 倍しても溢れない" % (t, x, n, n, c), "\tcmp x%s, x%s" % (t, x)], p


def _drop_const(lines, k, y, end, full, labels):
    """字面を入れる `mov x<y>, #c` が、この積の後で要らなければ、その行の番号(後ろの道へ移せる)。要るなら None"""
    if not 9 <= int(y) <= 12: return None
    for q in range(k - 1, max(-1, k - 16), -1):
        c = _code(lines[q])
        if re.match(r"\tmov x%s, #" % y, c): return q if _dead(full, end + 1, y, labels, set()) else None
        if not c.startswith("\t") or _BR.match(c) or _uses(c, y): return None
    return None


def short_mul(lines, lit=True):
    """溢れを調べる積(2 乗と、lit なら小さい字面との積)を、溢れない大きさの時の短い道に替える。(新しい列, 替えた数)"""
    out = list(lines); tail = []; done = 0; k = 0
    while k < len(out):
        m = re.match(r"\tmul x(\d+), x(\d+), x(\d+)$", _code(out[k]))
        if not m: k += 1; continue
        r, a, b = m.groups(); want = [r"\tsmulh x(\d+), x%s, x%s$" % (a, b), None, r"\tccmp xzr, x%s, #1, eq$" % r, r"\tb\.vs (\.L\w+)$"]
        # 5 つの間に挟まった、関わりの無い命令は、積の前へ出せる時だけ(smulh の行き先が決まってから確かめる)
        idx = [k]; mid = []; hi = None; tgt = None; j = k + 1; ok = r not in (a, b)
        while ok and len(idx) < 5 and j < len(out) and j < k + 12:
            c = _code(out[j]); w = want[len(idx) - 1] or r"\tcmp x%s, x%s, asr #63$" % (hi, r); g = re.match(w, c)
            if g:
                if len(idx) == 1: hi = g.group(1)
                if len(idx) == 4: tgt = g.group(1)
                idx.append(j)
            elif c.startswith("\t") and not _BR.match(c) and not _FLAGW.match(c) and not _FLAGR.match(c): mid.append(j)
            else: break
            j += 1
        if not ok or len(idx) < 5 or hi in (a, b, r): k += 1; continue
        if any(re.search(r"\[|:lo12:|\bsp\b", _code(out[i])) or _uses(out[i], r) or _uses(out[i], hi) or re.match(r"\t\S+\s+[xw](%s|%s)\b" % (a, b), _code(out[i])) for i in mid): k += 1; continue
        full = out + tail                                              # 前に分けた積の、後ろの道も含めて見る
        labels = {l[:-1]: i for i, l in enumerate(full) if re.fullmatch(r"\.?\w+:", l)}
        end = idx[4]
        # 上の語は、この後で読まれないこと(冷たい道は、`b.vs` から前と同じ状態で入るので見なくてよい)。旗は、次の区切りまでに読まれないこと
        if not _dead(full, end + 1, hi, labels, set()): k += 1; continue
        f = end + 1; bad = False
        while f < len(out):
            c = _code(out[f])
            if _FLAGR.match(c): bad = True; break
            if _FLAGW.match(c) or _BR.match(c): break                    # 区切りの先は、旗を読む前に必ず比べ直す(コンパイラの出し方)
            f += 1
        if bad: k += 1; continue
        if a != b and (not lit or _const(out, k, a) is None and _const(out, k, b) is None): k += 1; continue
        base = "%sm%d" % (tgt, done); back = "%sn%d" % (tgt, done)
        hot = [out[i] for i in mid]; ca, cb = _const(out, k, a), _const(out, k, b)
        x, y, c = (a, b, cb) if cb is not None else (b, a, ca)
        g = _by_const(r, x, y, c, hi, out[k].endswith(NONNEG)) if a != b and c else None
        if a != b and g is None: k += 1; continue
        q = _drop_const(out, k, y, end, full, labels) if g and not _uses(g[1].split(",", 1)[1], y) and not any(_uses(l, y) for l in hot) else None
        if g: hot += g[0] + ["\tb.ne %s" % base, g[1] + "  // 溢れない", "%s:" % back]
        else:
            hot += ["\tcmp x%s, w%s, sxtw  // 32 ビットに収まるか" % (a, a), "\tb.ne %s" % base, "\tsmull x%s, w%s, w%s  // 32 ビットどうしの積は溢れない" % (r, a, b), "%s:" % back]
        tail += ["%s:" % base] + ([out[q]] if q is not None else []) + [out[i] for i in idx] + ["\tb %s" % back]; done += 1
        out[k:end + 1] = hot; k += len(hot)
        if q is not None: del out[q]; k -= 1
    return out + tail, done


def short_mod(lines):
    out = []
    for l in lines:
        m = re.match(r"\tmsub x(\d+), x(\d+), x(\d+), x(\d+)", l) if l.endswith(MOD32) else None
        out.append("\tmsub w%s, w%s, w%s, w%s  // %s" % (*m.groups(), MOD32) if m else l)
    return out


def short(lines, lit): return short_mul(short_mod(lines), lit)[0]
