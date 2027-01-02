"""sign_order.py — 並びの中の書き込みとメモリの読みを、書いた順に、書いた数だけ走らせる

【仕様】行は左から 2 つずつ畳む(value_spec V3)。項の中の書き込みを、いつするかの決まりは無い(OPEN_QUESTIONS.md の W11)。
【実装】処理系は、並びの項を書いた順に全部計算してから、関数を当てる。答えが `!_` になる呼びでも、実引数は計算する。コンパイラは、並びを呼びごとに分けて出すので、木の上で先に直しておく。
- ahead: 口の埋まった関数の後ろにも働く項が続く `wb 1 (wb 2)`・`wb 1 (@a)` を、項を先に受ける関数の呼びにする。外へ働く、`!_` になりうる実引数は、器に集めてから配る(`g3 (wv x) 3 4`)
- drowned: 丸ごと `!_` になる呼び(R143)`add (tw (wb x)) 3` から、働きのある実引数だけを残す
並びを読む段(sign_rows)は、消えうる項で枝を分けた後の順を確かめる(Solve.owes)。
"""
import collections
import sign_interp as S
from sign_rows import Info, ORDER, Refuse, _names, devs, hushed, is_fold, is_map, is_seen, optional, seen, unb, unsized_note


def busy(nodes):
    """外へ働く(書き込み・装置の読み)式がある源の Info。無ければ None"""
    def loud(x, top=False): return isinstance(x, (tuple, list)) and (x[:2] == ("bin", "#") and not top or any(loud(y) for y in x))
    return Info(nodes, True) if any(loud(nd, True) for nd in nodes) or devs(list(nodes)) else None


def handed(nodes, info):
    """関数 → `$g` で(呼び手の仮引数を通しても)渡されうる関数 g の集まり"""
    out = collections.defaultdict(set); flow = collections.defaultdict(set)      # flow: 呼び手の仮引数を、そのまま渡す先
    def walk(x, cur):
        if isinstance(x, list): return [walk(y, cur) for y in x]
        if not isinstance(x, tuple) or not x: return
        if x[0] == "seq" and isinstance(x[1], list):
            for f in (unb(y)[1] for y in x[1] if unb(y)[0] == "id" and unb(y)[1] in info.fns):
                for n in _names([y for y in x[1] if unb(y)[0] in ("addr", "id")]): (out[f].add(n) if n in info.fns and n != f else flow[cur].add(f) if cur else None)
        for y in x: walk(y, cur)
    for nd in nodes: d = nd[1] if nd[0] == "export" else nd; walk(d[2] if d[0] == "def" else d, d[1] if d[0] == "def" else None)
    grew = True
    while grew:
        grew = False
        for f, gs in list(flow.items()):
            for g in gs:
                if not out[f] <= out[g]: out[g] |= out[f]; grew = True
    return out


def ahead(nodes):
    """並びの項は、全部計算してから関数を当てる(処理系と同じ)。口の埋まった関数の後ろにも働く項が続く `wb 1 (wb 2)`(wb は書く関数)・`wb 1 (@a)` は、呼びごとに分けて出すと、後ろの項を計算する前に wb 1 が走るので、
    項を先に受ける関数の呼びに直す"""
    info = busy(nodes)
    if not info: return nodes
    made = {}; taken = set(info.fns) | set(info.vals); hands = handed(nodes, info); cur = [None]      # made: 足した関数。cur: 今見ている定義
    def act(y, seen=()):
        """(書くか、読むか)。値の名前は、右辺を見る"""
        vs = {n for n in _names(y) if n in info.vals and n not in seen}; ws = [act(info.vals[n], (*seen, *vs)) for n in vs if info.fnform(info.vals[n], {})]
        return info.noisy(y) or any(w for w, _ in ws), info.reads(y) or any(r for _, r in ws)
    def job(y, loc):
        """関数の項の (値の口の数, 書くか, 読むか)。口の数は、後ろを全部取るなら None。関数でなければ None"""
        def seats(ps): return len(ps) if all(q[0] == "name" for q in ps) else None
        u = unb(y)
        if u[0] == "input":                                     # 番地で渡された関数 `@f`
            a = unb(u[1]); gs = {a[1]} & set(info.fns) if a[0] == "addr" else hands[cur[0]] if a[0] == "id" and a[1] in loc else ()
            a = unb(info.vals[a[1]]) if a[0] == "id" and a[1] in info.vals and a[1] not in loc else a
            if a[0] == "addr" and unb(a[1])[0] == "id": gs = {unb(a[1])[1]} & set(info.fns)
            ks = [(seats(info.fns[g][0]), *act(("id", g))) for g in gs]; ns = [n for n, _, _ in ks if n is not None]
            return (min(ns) if ns else None, any(k[1] for k in ks), any(k[2] for k in ks)) if ks else None
        if u[0] == "lam" and u[1] is not None: return (seats(u[1]), *act(y))
        if u[0] == "id" and u[1] in info.fns and u[1] not in loc: return (seats(info.fns[u[1]][0]), *act(y))
        return (None if is_fold(u) or is_map(u) else 1, *act(y)) if info.fnform(y, loc) else None
    def clash(its, jobs, loc):
        """関数の項のどれかを当てる働き(書き込み・メモリの読み)が、その口を埋めた後ろの項の働きと、順を替えられないか。読みどうしは替えてよい"""
        for i, j in enumerate(jobs):
            if not j or not (j[1] or j[2]): continue
            n = len(its) if j[0] is None and not any(jobs[i + 1:]) else j[0] or 0
            for y in (y for y, k in zip(its[i + 1:], jobs[i + 1:]) if not k):
                wr, rd = act(y)
                if n <= 0 and (wr or j[1] and rd): return True
                n = n - 1 if info.kind(y, loc) == "s" else 0    # 器は、口を一度に埋めうる
        return False
    def late(x, loc):
        """働く項を先に計算する呼び。直さなくてよければ None。値の項が全部必ず数なら、並びごと関数にして、字面でない項を渡す(`wb 1 (wb 2)` → `_ord1 (wb 2)`、`_ord1 : q ? wb 1 q`)。
        そうでなくても、関数が頭だけなら、後ろの項を残りの口で受ける(`_ord1 : p [~q] ? (wb p) q`)。どちらにもできなければ、断る。関数でありうる項のある並びは、後の段(owes)が順を確かめる"""
        its = [y for y in x[1] if not info.void(y, loc)] if len(x) == 2 and isinstance(x[1], list) else []
        jobs = [job(y, loc) for y in its]; fs = [i for i, k in enumerate(jobs) if k]
        if not fs or not clash(its, jobs, loc): return None
        vs = [i for i in range(len(its)) if i not in fs]
        def sure(y): return (info.kind(y, loc) == "s" or unb(y)[0] == "input") and info.level(y, loc) < 2
        if any(unb(its[i])[0] != "input" and info.mayfn(its[i], loc) for i in vs) and len(fs) == 1: return None
        outer = sorted({n for i in fs for n in _names(its[i]) if n in loc})      # 関数の項に出る、外の仮引数。同じ名前で渡す
        if any(unb(y)[0] == "post" for y in its) or any(unb(its[i])[0] == "seq" and any(any(act(z)) for z in unb(its[i])[1] if not job(z, loc)) for i in fs) or any(not sure(("id", n)) or info.mayfn(("id", n), loc) for n in outer): raise Refuse(ORDER)
        n = jobs[0] and jobs[0][0]; ps = [("name", n_, None) for n_ in outer]; as_ = [("id", n_) for n_ in outer]
        if all(sure(its[i]) and not (unb(its[i])[0] != "input" and info.mayfn(its[i], loc)) for i in vs):
            qs = {i: "_ordp%d" % k for k, i in enumerate(i for i in vs if unb(its[i])[0] != "lit")}; ps += [("name", q, None) for q in qs.values()]; as_ += [its[i] for i in qs]
            body = ("seq", [("id", qs[i]) if i in qs else y for i, y in enumerate(its)])
        elif fs == [0] and n and unb(its[0])[0] in ("id", "lam", "input") and (len(its) > n and all(map(sure, its[1:n + 1])) or sum(info.least(y, loc) for y in its[1:]) > n):      # 残りの口に 1 つも来ないと、口が開いたまま残る
            if unb(its[0])[0] == "id" and any(optional(q) for q in info.fns[unb(its[0])[1]][0]) and not all(sure(y) for y in its[1:n + 1]): raise Refuse(ORDER)      # 既定値の口に来た `!_` は、席を取る
            qs = ["_ordp%d" % k for k in range(n)]; ps += [("name", q, None) for q in qs] + [("destr", [], "_ordq", {}, [])]; as_ += its[1:]
            body = ("seq", [("block", ("seq", [its[0]] + [("id", q) for q in qs])), ("id", "_ordq")])
        else: raise Refuse(ORDER)
        new = via(ps, body, as_); return new if info.unseen(x, loc) else seen(new)      # 書いた並び `1 wb 2 (rb 3)` は、長さの見える器のまま(R143)
    def via(ps, body, as_):
        """足した関数 `_ordN : ps ? body` に、項 as_ を渡す呼び"""
        i = len(made) + 1
        while "_ord%d" % i in taken: i += 1
        nm = "_ord%d" % i; taken.add(nm); made[nm] = info.fns[nm] = (ps, body); info.fnarg[nm] = set(); info.rv[nm], info.rk[nm] = info.level(body, info.locs(nm)), info.kind(body, info.locs(nm))
        return ("seq", [("id", nm)] + as_)
    def pack(x, loc, inner):
        """値の口の後ろに、括りの口か既定値の口のある関数へ、外へ働く、`!_` になりうる数を渡す呼び `g3 (wv x) 3 4`(wv は書いて比べる関数): `!_` なら消えて、後ろの項の口がずれる。枝に分けると 2 度計算するので、
        実引数を 1 つの器に集めて配る関数の呼び `_ord1 (wv x) 3 4`(`_ord1 : [~q] ? g3 q`)に直す。inner: 並びの項・呼びの実引数(口が開いたまま残れば、後ろの項を取るので、必ず埋まる時だけ)"""
        h = unb(x[1][0]) if len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 2 else ("",); as_ = x[1][1:]
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc: return None
        ps = info.fns[h[1]][0]; n = next((i for i, q in enumerate(ps) if q[0] != "name" or optional(q)), len(ps))
        if not 0 < n < len(ps) or any(unb(a)[0] in ("post", "lift") or info.kind(a, loc) not in ("s", "l") or info.mayfn(a, loc) for a in as_): return None
        sure = 0                                                # 前の項だけで必ず埋まる口の数
        for a in as_:
            if sure >= n: return None
            if info.noisy(a) and info.level(a, loc) == 2 and info.kind(a, loc) == "s": break
            sure += info.least(a, loc)
        else: return None
        few = sum(info.least(a, loc) for a in as_) <= n          # 残りの口に、値が 1 つも来ない時がありうるか
        if few and (inner or sum(info.level(a, loc) == 2 for a in as_) > 1 or any(info.kind(a, loc) != "s" for a in as_)) or ps[n][0] == "name" and (any(info.level(a, loc) == 2 for a in as_[n:]) or any(info.kind(a, loc) != "s" for a in as_)): return None      # 口に来た `!_` は席を取る(R122)。既定値の口には、器が丸ごと入る
        return via([("destr", [], "_ordq", {}, [])], ("seq", [x[1][0], ("id", "_ordq")]), as_)
    def walk(x, loc, inner=False):
        """inner: 並びの項・呼びの実引数"""
        if isinstance(x, list): return [walk(y, loc, True) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        y = tuple([walk(w, loc, True) for w in z] if isinstance(z, list) and x[0] == "seq" else walk(z, loc, inner and x[0] == "block") if isinstance(z, (tuple, list)) else z for z in x)
        if y[0] == "block" and len(y) == 2 and is_seen(y[1]) and not is_seen(x[1]): return y[1]      # 括りを重ねない(重なると、丸ごと渡す印になる)
        if y[0] != "seq" or not any(act(y)): return y
        y = late(y, loc) or y; z = pack(unb(y), loc, inner); return y if z is None else seen(z) if is_seen(y) else z
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd; cur[0] = d[1] if d[0] == "def" else None
        new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) + tuple(nd[2:]) if nd[0] == "export" else new)
    return [("def", nm, ("lam",) + f) for nm, f in made.items()] + out if made else nodes


def drowned(nodes):
    """長さの見えない器を決まった口 2 つ以上へ配る、口の埋まった呼び `add (tw (wb x)) 3` は、丸ごと `!_`(R143)。それでも、実引数は書いた順に全部計算するので、中の書き込みと装置の読みは起きる。
    働きのある式だけを計算して `!_` を答える式に置く(hushed)。働きの無い呼びは、後の段が `!_` に置く"""
    info = S.STRICT_GATES and busy(nodes)
    if not info: return nodes
    said = set(); dead = {}                                     # dead: ここで置いた、いつも `!_` の式(id → 式)
    def gone(a, loc):
        """いつも `!_` の項か"""
        while isinstance(a, tuple) and a and a[0] == "block" and id(a) not in dead: a = a[1]
        return id(a) in dead or info.void(a, loc) or shut(a, loc)
    def shut(x, loc):
        """口の埋まった、R143 の呼びか"""
        h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 2 else ("",)
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc: return False
        as_ = x[1][1:]; n = info.reach(h[1]); i = lost = 0
        if n < 2 or any(unb(a)[0] in ("post", "hole", "not") or info.mayfn(a, loc) for a in as_): return False
        for a in as_:
            if n - i < 2: return False
            if gone(a, loc): lost += 1; continue               # 器より前の `!_` は消えて、口を埋めない
            if info.sunk(a, loc): return False
            if info.kind(a, loc) == "l" and info.level(a, loc) < 2: return info.unseen(a, loc) and len(as_) - lost >= len(info.fns[h[1]][0])      # 後ろに書いた項は、`!_` でも器でも 1 つに数える
            if info.kind(a, loc) != "s" or info.level(a, loc) == 2: return False
            i += 1
        return False
    def walk(x, loc):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        y = tuple(walk(z, loc) if isinstance(z, (tuple, list)) else z for z in x)      # 中の呼びから: `add (add (tw (wb x)) 3) 5 6` の外の呼びには、器は来ない
        if y[0] != "seq" or not info.noisy(y): return y
        if not shut(y, loc): return y
        said.add(unb(y[1][0])[1]); y = hushed(info.deeds(y[1][1:], loc)); dead[id(y)] = y; return y
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) + tuple(nd[2:]) if nd[0] == "export" else new)
    for f in sorted(said): unsized_note(f)
    return out if said else nodes
