"""sign_fnret.py — 本体の返す所に残った関数は、関数のまま返る(設計者の答え 2026-12-31、Discussion #313 の問3 ウ。alpha2 の README「本体が返す関数」)。

コンパイラの前段。機械語の呼びは値だけを返すので、木の上で次のどれかにする。
- 必ず関数を返す関数は、返す関数の口を仮引数に足す。`k : x ? inc` は `k : x r ? inc r`。`k 1 5` は 6、`(k 1) + 3` は口が残るので 3。
- 道によって関数か値になる関数(`q : x ? inc | (1 / x)`)は、呼びがちょうどの実引数で値の所(算術・比べ・行の根)に立つ時だけ、
  今までどおり(残った関数は `!_`)出す。ほかの形は断る(黙って違う答えを出さない)。
"""
import sign_interp
from sign_interp import kids

class Refuse(Exception): pass
V, ANY = "V", "?"                                # 値か `!_` / 口の数の分からない関数。ほかは整数 m(口が m 個の関数)
WHY = "関数を返すかもしれない関数 `%s`(本体の返す所に関数が残る)を、ちょうどの実引数で呼んで値として使う形のほかは、まだ出せません(関数と値の種類が道で変わります。R125 の代わりの決め: #313 の問3 ウ)"

def strip(x):
    while isinstance(x, tuple) and x and x[0] == "block" and len(x) == 2 and isinstance(x[1], tuple): x = x[1]
    return x

def lower(nodes):
    """nodes を書き直して返す。関数を返す定義が無ければ nodes のまま"""
    if not sign_interp.FN_RETURN[0]: return nodes
    def d_of(n): return n[1] if n[0] == "export" else n
    def unwrap(n):                                    # `k : [x ? inc]` は `k : x ? inc`(strict_lower と同じ)
        d = d_of(n)
        if d[0] != "def" or not isinstance(d[2], tuple) or d[2][:1] != ("block",) or strip(d[2])[:1] != ("lam",): return n
        d = ("def", d[1], strip(d[2])) + tuple(d[3:]); return ("export", d) + tuple(n[2:]) if n[0] == "export" else d
    was, nodes = nodes, [unwrap(n) for n in nodes]
    for _ in range(64):
        tops = {}
        for n in nodes:
            d = d_of(n)
            if d[0] == "def" and isinstance(d[1], str): tops.setdefault(d[1], d[2])
        ret = analyse(tops, nodes)
        nodes = anon(nodes, tops, KIND[0])
        if not any(r - {V} for r in ret.values()): return was if all(a is b for a, b in zip(was, nodes)) else nodes
        todo = {nm: next(iter(r)) for nm, r in ret.items() if len(r) == 1 and isinstance(next(iter(r)), int) and plain(tops[nm]) and not effect(tops[nm], tops)}
        todo = {nm: m for nm, m in todo.items() if not mentions(nodes, nm, ("addr", "lift"))}
        mixed = {nm for nm, r in ret.items() if r - {V} and nm not in todo}
        if not todo:
            check(nodes, mixed, tops)
            return nodes
        if mixed: check(nodes, mixed, tops)
        out = []
        for n in nodes:
            d = d_of(n)
            if d[0] == "def" and d[1] in todo and d[2] is tops[d[1]]:
                d = ("def", d[1], eta(d[2], todo[d[1]], nodes)) + tuple(d[3:])
                n = ("export", d) + tuple(n[2:]) if n[0] == "export" else d
            out.append(n)
        nodes = out
    raise Refuse("関数を返す関数の段が深すぎます")

def plain(lam): return bool(lam[1]) and all(p[0] == "name" and (len(p) < 3 or p[2] is None) for p in lam[1])
def mentions(t, nm, heads):
    """名前 nm の番地(`$nm`)を取る所があるか"""
    if isinstance(t, (tuple, list)):
        if t and t[0] in heads and ("id", nm) in [strip(y) for y in t[1:] if isinstance(y, tuple)]: return True
        return any(mentions(y, nm, heads) for y in t if isinstance(y, (tuple, list)))
    return False
def effect(t, tops, seen=None):
    """書き込みや、定義の見えない関数があるか(口を足すと、本体を走らせる時が変わる)"""
    seen = set() if seen is None else seen
    if not isinstance(t, (tuple, list)) or not t: return False
    if t[0] == "bin" and len(t) > 2 and t[1] in ("#", "@") or t[0] in ("at", "deref", "input", "importspread", "opdef"): return True
    if t[0] == "id" and len(t) == 2 and t[1] in tops and t[1] not in seen:
        seen.add(t[1])
        if effect(tops[t[1]], tops, seen): return True
    return any(effect(y, tops, seen) for y in t if isinstance(y, (tuple, list)))

def analyse(tops, nodes=()):
    """いちばん外の関数の名前 → 本体の返す所に残りうる物の集まり(V・整数・ANY)"""
    fns = {nm: b for nm, b in tops.items() if isinstance(b, tuple) and b[:1] == ("lam",)}
    ret = {nm: set() for nm in fns}
    taken, calls = [], {}                            # `$` で番地を取った関数の木 / 関数の名前 → 呼びの実引数の並び(実引数でない所に名前があれば None)
    def scan(t, own, loc):
        if isinstance(t, list):
            for y in t: scan(y, own, loc)
            return
        if not isinstance(t, tuple) or not t: return
        if t[0] == "def" and isinstance(t[1], str) and isinstance(t[2], tuple) and t[2][:1] == ("lam",): return scan(t[2], t[1], frozenset())
        if t[0] == "lam": loc = loc | {p[1] for p in t[1] or () if isinstance(p[1], str)}
        if t[0] == "addr": taken.append(t[1]); u = strip(t[1]); calls.setdefault(u[1], []).append(None) if u[0] == "id" else None
        if t[0] == "seq" and t[1]:
            h = strip(t[1][0])
            if h[0] == "id" and h[1] in fns and h[1] not in loc:
                calls.setdefault(h[1], []).append((own, t[1][1:])); return scan(list(t[1][1:]), own, loc)
        if t[0] == "id" and len(t) == 2 and t[1] in fns and t[1] not in loc: calls.setdefault(t[1], []).append(None)
        for y in kids(t): scan(y, own, loc) if isinstance(y, (tuple, list)) else None
    for n_ in nodes: scan(n_, None, frozenset())
    def targets(nm, q, seen):
        """関数 nm の仮引数 q が運びうる関数の木の並び。呼びで分からなければ、番地を取った関数の全部"""
        if (nm, q) in seen: return []
        seen.add((nm, q)); ps = []
        for p in fns[nm][1] or () if nm in fns else ():      # 前から続く名前の口(`mp : f [h ~t] ? …` の f も)
            if p[0] != "name" or len(p) > 2 and p[2] is not None: break
            ps.append(p[1])
        if q not in ps or not calls.get(nm) or None in calls[nm]: return taken
        i = ps.index(q); out = []
        for own, as_ in calls[nm]:
            if len(as_) <= i or any(isinstance(a, tuple) and a[0] == "post" for a in as_[:i + 1]): return taken
            a = strip(as_[i])
            if a[0] == "addr": out.append(a[1])
            elif a[0] == "id" and own in fns and a[1] in {p[1] for p in fns[own][1] or () if isinstance(p[1], str)}: out += targets(own, a[1], seen)
            elif a[0] != "lit": return taken
        return out
    def through(q, n_args):
        """`@q a b` の答えに残りうる物"""
        out = {V}
        for t in targets(CUR[0], q, set()):
            u = strip(t); m = None; r_ = set()
            if u[0] == "id" and u[1] in fns and plain(fns[u[1]]): m = len(fns[u[1]][1]); r_ = ret[u[1]]
            elif u[0] == "lam": m = len(u[1]) if plain(u) else n_args; r_ = kind(u[2], frozenset(q for p in u[1] or () for q in sign_interp._param_names_of(p)))
            if m is not None and (m > n_args or r_ - {V}): out.add(ANY)
        return out
    CUR = [None]
    def name(nm, busy=()):
        """名前が指す物の口の数。値なら None、分からない関数なら ANY"""
        if nm in fns: return len(fns[nm][1]) if plain(fns[nm]) else ANY
        b = strip(tops.get(nm)) if nm in tops and nm not in busy else None
        if not isinstance(b, tuple) or not b: return None
        if b[0] == "id": return name(b[1], busy + (nm,))
        k = kind(b, frozenset(), busy + (nm,))
        fs = k - {V}
        return None if not fs else next(iter(fs)) if len(k) == 1 else ANY
    def required(x, busy):                            # 括り・既定値の口を持つ関数が、値をいくつ受ければ呼ばれるか
        if x[0] == "lam": return max(1, sum(1 for p in x[1] or () if not (p[0] == "name" and len(p) > 2 and p[2] is not None)))
        if x[0] == "sec": return 1
        if x[0] != "id" or x[1] in busy: return None
        b = strip(tops.get(x[1]))
        return required(b, busy + (x[1],)) if isinstance(b, tuple) and b else None
    def sure(x, loc):                                # 必ず値が 1 つある項(字面・仮引数)
        x = strip(x)
        return x[0] == "lit" and isinstance(x[1], (int, float)) or x[0] == "id" and x[1] in loc
    def kind(x, loc, busy=()):
        x = strip(x)
        if not isinstance(x, tuple) or not x: return {V}
        k = x[0]
        if k == "id":
            if x[1] in loc: return {V}
            m = name(x[1], busy); return {V} if m is None else {m}
        if k == "lam": return {len(x[1]) if plain(x) else ANY}
        if k == "sec": return {1 if x[1] in ("left", "right") and len(x) >= 5 and x[4] is False else ANY}
        if k == "cases":
            out = set(); rows = x[1]
            if all(c is None for c, _ in rows): return {V} | kind(rows[-1][1], loc, busy) if len(rows) > 1 else kind(rows[0][1], loc, busy)
            for c, v in rows: out |= kind(v, loc, busy)
            return out | ({V} if rows[-1][0] is not None else set())
        if k == "proc": return {V} | kind(x[1][-1], loc, busy)
        if k == "bin" and len(x) == 4 and x[1] == "&": return kind(x[3], loc, busy) | (set() if sure(x[2], loc) else {V})
        if k == "bin" and len(x) == 4 and x[1] in ("|", ";") or k == "prod":
            es = [kind(y, loc, busy) for y in (x[1] if k == "prod" else x[2:4])]; out = set().union(*es)
            if not out - {V}: return {V}
            if k == "bin" and x[1] == "|" and sure(x[2], loc): return {V}
            if sum(1 for e in es if e and V not in e) >= 2: return {V}      # 関数の辺が 2 つ以上残る: どれも `!_`
            return out | {V}
        if k == "seq":
            its = x[1]; h0 = strip(its[0])
            if h0[0] == "input" and len(its) > 1 and strip(h0[1])[0] == "id" and strip(h0[1])[1] in loc: return through(strip(h0[1])[1], len(its) - 1)
            if len(its) == 1: return kind(its[0], loc, busy)
            open_ = None; val = solid = False; unsure = loose = False; done = None; fn_in = False
            ks_ = {}
            def kd(j):                                       # 項の種類は 1 度だけ読む(入れ子で、読む数が掛け算で増えないように)
                if j not in ks_: ks_[j] = kind(its[j], loc, busy)
                return ks_[j]
            for i_, y in enumerate(its):
                ys = strip(y)
                hs_ = ys
                for _ in range(20):
                    if hs_[0] == "id" and hs_[1] not in loc and isinstance(tops.get(hs_[1]), tuple): hs_ = strip(tops[hs_[1]])
                    else: break
                if i_ and hs_ in (("hole",), ("not", ("hole",))): continue             # 恒等射 `_`(と、その名前)は消えて、口を使わない(`add a _` は口が 1 つ残る)
                if ys[0] == "post" and ys[1] == "~":             # 撒く並び: 残りの口を埋める
                    if open_ is not None: open_ = None; done = i_ if done is None else done; val = True
                    else: val = True
                    unsure = True; continue
                e = kd(i_); fs = e - {V}
                if fs:
                    if V in e or len(fs) > 1:                    # 道によって関数になる項。口が足りて、どの関数も関数を返さなければ値
                        rest = [kd(j) for j in range(i_ + 1, len(its))]
                        if ANY not in fs and open_ is None and len(rest) >= max(fs) and all(sure(z, loc) for z in its[i_ + 1:]) and not any(r - {V} for r in ret.values()): return {V}
                        return {V, ANY}
                    f = next(iter(fs)); ar = f
                    if f == ANY:
                        ar = required(ys, busy); loose = True
                        if ar is None: return {V, ANY}
                    if i_: fn_in = True
                    open_ = ar if open_ is None else open_ + ar - 1
                elif open_ is None: val = True; solid = solid or sure(y, loc)
                else:
                    unsure = unsure or not sure(y, loc); open_ -= len(ys[1]) if ys[0] == "seq" and len(ys[1]) > 1 and all(sure(z, loc) for z in ys[1]) else 1      # 値を書き並べた括り `(n n n)` は、口を項の数だけ埋める
                    if open_ <= 0: open_ = None; val = True; done = i_ if done is None else done
            hd = strip(its[0])
            if unsure and any(strip(y)[0] not in ("id", "lam", "sec", "post") and kd(j) - {V} for j, y in enumerate(its)): return {V, ANY}      # `(k x) (1 / x)`: 返った関数は、`!_` を受けても関数のまま
            if open_ is None:
                r = ret[hd[1]] if hd[0] == "id" and hd[1] in ret and hd[1] not in loc else kind(hd[2], frozenset(loc) | {p[1] for p in hd[1] if isinstance(p[1], str)}, busy) if hd[0] == "lam" else {V}
                if not r: return set()                          # まだ決まっていない(輪の途中)
                if not r - {V}: return {V}
                if done == len(its) - 1 and not fn_in: return set(r) if not unsure else set(r) | {V}
                return {V, ANY}
            if not val: return {V, ANY} if loose else {V, open_} if unsure else {open_}
            return {V} if solid else {V, ANY}
        return {V}
    for _ in range(len(fns) * 4 + 4):
        ch = False
        for nm, b in fns.items():
            loc = set(); CUR[0] = nm
            for p in b[1] or ():
                if p[0] == "name": loc.add(p[1])
                else: loc |= {q for q in list(p[1] or ()) + [p[2] if len(p) > 2 else None] if isinstance(q, str)}
            r = kind(b[2], frozenset(loc))
            if r - ret[nm]: ret[nm] |= r; ch = True
        if not ch: break
    KIND[0] = kind
    return ret
KIND = [None]
def anon(nodes, tops, kind):
    """名前の無い関数 `[x ? inc]` の本体が関数を返すなら、口を足す。足せなければ断る"""
    def walk(t, loc, top=False):
        if isinstance(t, list): return [walk(y, loc) for y in t]
        if not isinstance(t, tuple) or not t: return t
        if t[0] == "def": return t[:2] + (walk(t[2], loc, True),) + tuple(t[3:])
        if t[0] == "export": return (t[0], walk(t[1], loc)) + tuple(t[2:])
        if t[0] == "lam":
            l2 = loc | {q for p in t[1] or () for q in sign_interp._param_names_of(p) if isinstance(q, str)}
            n = ("lam", t[1], walk(t[2], l2)) + tuple(t[3:])
            if top: return t if n == t else n
            k = kind(n[2], l2) - {V}
            if not k: return t if n == t else n
            if kind(n[2], l2) != k or len(k) != 1 or ANY in k or not plain(n) or effect(n, tops): raise Refuse(WHY % "[x ? …]")
            return eta(n, next(iter(k)), nodes)
        n = tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in t)
        return t if all(a is b or a == b for a, b in zip(n, t)) else n
    out = [walk(n, frozenset()) for n in nodes]
    return nodes if all(a is b for a, b in zip(out, nodes)) else out

def eta(lam, m, nodes):
    """返す所の関数へ、足した仮引数を渡す"""
    used = repr(nodes); k = 0; new = []
    inner = strip(lam[2])
    if inner[0] == "lam" and plain(inner) and not {p[1] for p in inner[1]} & {p[1] for p in lam[1]}:      # `x ? y ? …` は仮引数を並べた関数
        return ("lam", list(lam[1]) + list(inner[1]), inner[2]) + tuple(lam[3:])
    while len(new) < m:
        nm = "fr%d_" % k; k += 1
        if repr(nm) not in used: new.append(nm)
    args = [("id", q) for q in new]
    def put(x):
        y = strip(x)
        if y[0] == "cases": return ("cases", [(c, put(v)) for c, v in y[1]]) + tuple(y[2:])
        if y[0] == "bin" and len(y) == 4 and y[1] == "&": return y[:3] + (("block", put(y[3])),)
        if y[0] == "seq": return ("seq", list(y[1]) + args)
        return ("seq", [y if y[0] == "id" else ("block", y)] + args)
    return ("lam", list(lam[1]) + [("name", q, None) for q in new], put(lam[2])) + tuple(lam[3:])

VALUE_OPS = ("+", "-", "*", "/", "%", "^", "<<", ">>", "&&", "||", ";;", "==", "!==", "<", "<=", ">", ">=", "=", "!=")
def check(nodes, mixed, tops):
    """道によって関数を返す関数 mixed が、値の所のちょうどの呼びと、mixed の返す所のほかに出てくれば断る"""
    def bad(nm): raise Refuse(WHY % nm)
    def arity(nm): b = tops[nm]; return len(b[1])
    def takes_all(nm):                                # 口が残り付きの括り 1 つ(`ra : [~r] ? add r`): 実引数は、いくつでも括りが受け、後ろに余らない
        ps = tops[nm][1]; return len(ps) == 1 and ps[0][0] == "destr" and isinstance(ps[0][2], str)
    calls = {}                                       # 関数の名前 → (呼ぶ所の関数, 実引数) の並び。名前だけで使う所があれば None
    def gather(t, own):
        if isinstance(t, tuple) and t[:1] == ("def",) and isinstance(t[1], str) and isinstance(t[2], tuple) and t[2][:1] == ("lam",): own = t[1]
        if isinstance(t, tuple) and t[:1] == ("seq",) and isinstance(t[1], list) and t[1] and strip(t[1][0])[:1] == ("id",):
            calls.setdefault(strip(t[1][0])[1], []).append((own, t[1][1:])); t = t[1][1:]
        elif isinstance(t, tuple) and len(t) == 2 and t[0] == "id": calls.setdefault(t[1], []).append(None); return
        for y in t:
            if isinstance(y, (tuple, list)): gather(y, own)
    for n in nodes: gather(n, None)
    def box(x, own, seen=()):
        """x が器か文字列(口を 2 つ以上埋めうる実引数)でありうるか"""
        x = strip(x); k = x[0]
        if k == "lit": return not isinstance(x[1], (int, float)) and not (isinstance(x[1], str) and isinstance(x[1], sign_interp.Char))
        if k in ("neg", "abs", "norm", "cmp", "addr"): return False
        if k == "input": return False                   # 番地から読んだ 1 語
        if k == "bin" and len(x) == 4:
            if x[1] in ("|", ";"): return box(x[2], own, seen) or box(x[3], own, seen)
            if x[1] == "&": return box(x[3], own, seen)
            return x[1] not in VALUE_OPS + ("#", "'") or x[1] in ("*", "/", "^", "==", "!==", "!=", "=") and box(x[2], own, seen) or x[1] in ("!==", "!=") and box(x[3], own, seen) or x[1] == "'" and isinstance(strip(x[3]), tuple) and strip(x[3])[0] in ("post", "bin", "seq")
        if k == "cases": return any(box(v, own, seen) for _, v in x[1])
        if k == "id":
            if (own, x[1]) in seen: return False
            s2 = seen + ((own, x[1]),); ps = tops[own][1] if own in tops else ()
            if x[1] in {q for p in ps for q in sign_interp._param_names_of(p)}:
                i = next((i for i, p in enumerate(ps) if p[0] == "name" and p[1] == x[1]), None)
                if i is None or any(p[0] != "name" for p in ps[:i]) or not calls.get(own) or None in calls[own]: return i is None and any(p[0] == "destr" and p[2] == x[1] for p in ps) or i is not None and None in calls.get(own, ())
                return any(len(as_) > i and any(box(a, o_, s2) for a in as_[:i + 1]) for o_, as_ in calls[own])
            b = tops.get(x[1]); return b is not None and b[:1] != ("lam",) and box(b, None, s2)
        if k == "seq" and len(x[1]) > 1:
            h = strip(x[1][0])
            if h[0] == "id" and h[1] in tops and strip(tops[h[1]])[:1] == ("lam",):
                return (h[1], "()") not in seen and box(strip(tops[h[1]])[2], h[1], seen + ((h[1], "()"),))
            return not (h[0] == "sec" and h[1] == "fold" and h[2] in VALUE_OPS) and not (h[0] == "input")
        return True
    OWN = [None]
    def walk(t, place, loc):                          # place: "v" 値の所 / "r" mixed の返す所 / None ほか
        if isinstance(t, list):
            for y in t: walk(y, None, loc)
            return
        if not isinstance(t, tuple) or not t: return
        k = t[0]
        if k == "block" and len(t) == 2: return walk(t[1], place, loc)
        if k == "id":
            if len(t) == 2 and t[1] in mixed and t[1] not in loc: bad(t[1])
            return
        if k == "lam":
            l2 = loc | {q for p in t[1] or () for q in sign_interp._param_names_of(p)}
            for p in t[1] or (): walk(tuple(p), None, l2)
            return walk(t[2], None, l2)
        if k == "cases":
            for c, v in t[1]: walk(c, "v", loc); walk(v, place, loc)
            return
        if k == "proc":
            for y in t[1]: walk(y, "v" if y is not t[1][-1] else place, loc)
            return
        if k == "cmp": return [walk(y, "v", loc) for y in t[1]] and None
        if k == "neg": return walk(t[1], "v", loc)
        if k == "bin" and len(t) == 4:
            if t[1] in VALUE_OPS: walk(t[2], "v", loc); walk(t[3], "v", loc); return
            if t[1] == "&": walk(t[2], "v", loc); walk(t[3], place, loc); return
            if t[1] in ("|", ";") and strip(t[3])[0] == "lit": walk(t[2], "v", loc); return      # `(f 1) | 100`: 残った関数の辺は、値の辺があれば消える。`!_` と同じ
            if t[1] in ("|", ";"): walk(t[2], place, loc); walk(t[3], place, loc); return
        if k == "prod":
            for y in t[1]: walk(y, place, loc)
            return
        if k == "seq":
            its = t[1]; h = strip(its[0])
            if h[0] == "id" and h[1] in mixed and h[1] not in loc:
                if place is None or sign_interp.BRANCH_FALL[0] or len(its) - 1 != arity(h[1]) and not takes_all(h[1]) or any(isinstance(y, tuple) and y[0] == "post" for y in its[1:]) or not takes_all(h[1]) and any(box(y, OWN[0]) for y in its[1:]): bad(h[1])      # 器は口を 2 つ以上埋めうる(`q [0 5]`)
                return walk(list(its[1:]), None, loc)
        for y in kids(t): walk(y, None, loc)
    for n in nodes:
        d = n[1] if n[0] == "export" else n
        OWN[0] = d[1] if d[0] == "def" else None
        if d[0] == "def":
            b = d[2]
            if isinstance(b, tuple) and b[:1] == ("lam",):
                l2 = frozenset(q for p in b[1] or () for q in sign_interp._param_names_of(p))
                for p in b[1] or (): walk(tuple(p), None, l2)
                walk(b[2], "r", l2)
            else: walk(b, None, frozenset())
        else: walk(n, "v", frozenset())
