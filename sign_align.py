"""sign_align.py — 輪の頭の位置をそろえる(既定。--no-loopalign で切る)。関数ごとに、全部の段の後で 1 回だけ当てる。

関数の中の命令は変えない。関数の前に、通らない nop を置いて、最初の輪の頭が「16 で割った余りが 8」の番地に来るようにする。
実機で輪の頭を 9 通りの位置に置いて測った(2027-01-01、sh run.sh loop): Cortex-A53(UNO Q)は 8 バイトの境目から外れると数え上げが 49%・コラッツが 11% 遅く、
Cortex-A72(Pi 4)は余り 0 でコラッツが 3%、余り 12 で 1 割ほど遅い。余り 8 なら、どちらでも、どのプログラムも遅くならない。
"""
import re
from sign_early import _code, _split
_LAB = re.compile(r"(\.?[\w$.]+):$")
PLACE = 8


def loop_head(lines, at):
    """lines[at](関数の札)から先で、最初の輪の頭の行。輪 = 前へ戻る飛びで、その飛びへ輪の頭から着けるもの(関数の後ろの冷たい道から戻る飛びは、輪ではない)。無ければ None"""
    where = {m.group(1): k for k, l in enumerate(lines) for m in [_LAB.match(l)] if m and k >= at}; n = len(lines); nx = [()] * n; heads = []
    for k in range(at, n):
        mn, p = _split(_code(lines[k])); fall = (k + 1,) if k + 1 < n else ()
        if mn in ("ret", "br"): continue
        if mn is not None and (mn == "b" or mn[:2] == "b." or mn in ("cbz", "cbnz", "tbz", "tbnz")):
            t = where.get(p[-1]); nx[k] = (() if t is None else (t,)) + (() if mn == "b" else fall)
            if t is not None and t < k: heads.append(t)
        else: nx[k] = fall
    if not heads: return None
    # 強く繋がった組(Tarjan。大きな関数のため、再帰でなく積んで回る)
    idx, low, comp, st, c, on = {}, {}, {}, [], 0, set()
    for r in [at]:
        todo = [(r, 0)]
        while todo:
            v, i = todo.pop()
            if i == 0: idx[v] = low[v] = len(idx); st.append(v); on.add(v)
            for j in range(i, len(nx[v])):
                w = nx[v][j]
                if w not in idx: todo += [(v, j + 1), (w, 0)]; break
                if w in on: low[v] = min(low[v], idx[w])
            else:
                if low[v] == idx[v]:
                    c += 1
                    while True:
                        w = st.pop(); on.discard(w); comp[w] = c
                        if w == v: break
                if todo: u = todo[-1][0]; low[u] = min(low[u], low[v])
    back = {t for k in range(at, n) for t in nx[k] if t <= k and comp.get(k) is not None and comp.get(k) == comp.get(t)}
    return min(back) if back else None


def align(lines, label):
    """関数の札の前に、境目をそろえる指示と nop を置いた列(輪が無ければ、そのまま)"""
    at = next((k for k, l in enumerate(lines) if l == "%s:" % label), None)
    h = None if at is None else loop_head(lines, at)
    if h is None: return lines
    n = 0
    for l in lines[at + 1:h]:
        c = _code(l)
        if c.startswith("\t."): return lines                      # 途中に指示のある関数は、番地が数えられない
        n += c.startswith("\t")
    return lines[:at] + ["\t.p2align 4  // 輪の頭を、16 で割った余りが %d の番地に置く(間は通らない)" % PLACE] + ["\tnop"] * ((PLACE // 4 - n) % 4) + lines[at:]
