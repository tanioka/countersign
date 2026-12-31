"""sign_mul32.py — 64 ビットの掛け算を、値が 32 ビットに収まる時だけ短い掛け算にする(--mul32)。関数ごとに、最適化の全部の段の後で 1 回だけ当てる。

Cortex-A72 では、64 ビットの積(mul・msub)は掛け算器を 3 サイクル、積の上の語(smulh)は 4 サイクル塞ぐ。32 ビットどうしの積(smull・w の msub)は 1 サイクル
(ARM「Cortex-A72 Software Optimization Guide」§3.5)。

 1. 溢れを調べる積(short_mul): `mul`・`smulh`・`cmp`・`ccmp`・`b.vs .Lc` の 5 つを、「両方の項が 32 ビットの符号の伸びなら smull、でなければ前の 5 つ(関数の後ろ)」に替える。
    32 ビットどうしの積の大きさは 2^62 以下なので、溢れず、最小値にも着かない: 前の 5 つなら `b.vs` は飛ばず、x11 は同じ積になる。
    前の 5 つが書く上の語(x12)と旗は、この後で読まれない(読まれないことを確かめた所だけを替える)。
 2. 余り(MOD32 の印の付いた msub): 割られる数 n が 0 以上 2^31 未満と分かっている時、余りも 0 以上 2^31 未満。下の 32 ビットだけを計算すれば足りる
    (2^32 を法とする計算なので、商と割る数が 32 ビットに収まる必要は無い)。
"""
import re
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


def _const32(lines, at, n):
    """lines[at] の直前までの一続きで、x<n> に 32 ビットに収まる字面が入っているか"""
    for k in range(at - 1, max(-1, at - 12), -1):
        c = _code(lines[k])
        if not c.startswith("\t") or _BR.match(c): return False
        m = re.match(r"\tmov x%s, #(-?(?:0x)?[0-9a-fA-F]+)$" % n, c)
        if m: return -(1 << 31) <= int(m.group(1), 0) < 1 << 31
        m = re.match(r"\t\S+\s+[xw](\d+)\b", c)
        if m and m.group(1) == n: return False
    return False


def short_mul(lines):
    """溢れを調べる積を、32 ビットに収まる時の短い道に替える。(新しい列, 替えた数)"""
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
        chk = [x for x in dict.fromkeys((a, b)) if not _const32(out, k, x)]
        base = "%sm%d" % (tgt, done); back = "%sn%d" % (tgt, done); done += 1
        hot = [out[i] for i in mid]
        for x in chk: hot += ["\tcmp x%s, w%s, sxtw  // 32 ビットに収まるか" % (x, x), "\tb.ne %s" % base]
        hot += ["\tsmull x%s, w%s, w%s  // 32 ビットどうしの積は溢れない" % (r, a, b)] + (["%s:" % back] if chk else [])
        if chk: tail += ["%s:" % base] + [out[i] for i in idx] + ["\tb %s" % back]
        out[k:end + 1] = hot; k += len(hot)
    return out + tail, done


def short_mod(lines):
    out = []
    for l in lines:
        m = re.match(r"\tmsub x(\d+), x(\d+), x(\d+), x(\d+)", l) if l.endswith(MOD32) else None
        out.append("\tmsub w%s, w%s, w%s, w%s  // %s" % (*m.groups(), MOD32) if m else l)
    return out


def short(lines): return short_mul(short_mod(lines))[0]
