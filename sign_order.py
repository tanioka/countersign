"""sign_order.py — 並びの中の書き込みとメモリの読みを、書いた順に、書いた数だけ走らせる

【仕様】行は左から 2 つずつ畳む(value_spec V3)。項の中の書き込みを、いつするかの決まりは無い(OPEN_QUESTIONS.md の W11)。
【実装】項は書いた順に計算し、口の埋まった関数は、次の項を計算する前に走る(処理系の by_turn。設計者の alpha2 のコンパイラと同じ)。答えが `!_` になる呼びでも、実引数は計算する。
コンパイラは、並びを呼びごとに分けて出すので、順はそのままで合う。合わない 2 つの形を、木の上で先に直す。
- pack: 外へ働く、`!_` になりうる数を、値の口の後ろに括りの口か既定値の口のある関数へ渡す呼び `g3 (wv x) 3 4`。枝に分けると 2 度計算するので、器に集めてから配る
- drowned: 丸ごと `!_` になる呼び(R143)`add (tw (wb x)) 3`。働きのある実引数だけを残す
並びを読む段(sign_rows)は、消えうる項で枝を分けた後に、働きが同じ順に 1 度ずつ残っているかを確かめる(Solve.owes)。
"""
import sign_interp as S
from sign_rows import Info, devs, hushed, optional, unb, unsized_note


def busy(nodes):
    """外へ働く(書き込み・装置の読み)式がある源の Info。無ければ None"""
    def loud(x, top=False): return isinstance(x, (tuple, list)) and (x[:2] == ("bin", "#") and not top or any(loud(y) for y in x))
    return Info(nodes, True) if any(loud(nd, True) for nd in nodes) or devs(list(nodes)) else None


def each(nodes, walk):
    """定義と行の式を walk で書き直した木(取り込みと演算子の上書きの行は、そのまま)"""
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd; new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) + tuple(nd[2:]) if nd[0] == "export" else new)
    return out


def pack(nodes):
    """`g3 (wv x) 3 4`(`g3 : a [b ~r] ? …`、wv は書いて比べる関数)を、実引数を 1 つの器に集めて配る関数の呼び `_ord1 (wv x) 3 4`(`_ord1 : [~q] ? g3 q`)に直す:
    `wv x` が `!_` なら消えて、後ろの項が前の口へ詰まる。器を組む段は、消えうる項を 1 度だけ計算して、残る物だけを並べる"""
    info = busy(nodes)
    if not info: return nodes
    made = {}; taken = set(info.fns) | set(info.vals)           # made: 足した関数
    def fix(x, loc, inner):
        """直した呼び。直さないなら None。inner: 並びの項・呼びの実引数(口が開いたまま残れば、後ろの項を取るので、必ず埋まる時だけ)"""
        h = unb(x[1][0]) if len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 2 else ("",); as_ = x[1][1:]
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc: return None
        ps = info.fns[h[1]][0]; n = next((i for i, q in enumerate(ps) if q[0] != "name" or optional(q)), len(ps))      # 前に並ぶ、値の口の数
        if not 0 < n < len(ps) or any(unb(a)[0] in ("post", "lift") or info.kind(a, loc) not in ("s", "l") or info.mayfn(a, loc) for a in as_): return None
        sure = 0                                                # 前の項だけで必ず埋まる口の数
        for a in as_:
            if sure >= n: return None
            if info.noisy(a) and info.level(a, loc) == 2 and info.kind(a, loc) == "s": break
            sure += info.least(a, loc)
        else: return None
        box, gone = any(info.kind(a, loc) != "s" for a in as_), sum(info.level(a, loc) == 2 for a in as_)
        if sum(info.least(a, loc) for a in as_) <= n and (inner or gone > 1 or box): return None      # 残りの口に `!_` だけが来ると、席を取る(R122)。器に集めると消える
        if ps[n][0] == "name" and (box or any(info.level(a, loc) == 2 for a in as_[n:])): return None      # 既定値の口に来た `!_` は席を取り、器は丸ごと入る
        i = len(made) + 1
        while "_ord%d" % i in taken: i += 1
        nm = "_ord%d" % i; taken.add(nm); made[nm] = f = [("destr", [], "_ordq", {}, [])], ("seq", [x[1][0], ("id", "_ordq")])
        info.fns[nm] = f; info.fnarg[nm] = set(); info.rv[nm], info.rk[nm] = info.level(f[1], info.locs(nm)), info.kind(f[1], info.locs(nm))
        return ("seq", [("id", nm)] + as_)
    def walk(x, loc, inner=False):
        if isinstance(x, list): return [walk(y, loc, True) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        y = tuple([walk(w, loc, True) for w in z] if isinstance(z, list) and x[0] == "seq" else walk(z, loc, inner and x[0] == "block") if isinstance(z, (tuple, list)) else z for z in x)
        return y if y[0] != "seq" or not info.noisy(y) else fix(y, loc, inner) or y
    out = each(nodes, walk); return [("def", nm, ("lam",) + f) for nm, f in made.items()] + out if made else nodes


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
        if y[0] != "seq" or not info.noisy(y) or not shut(y, loc): return y
        said.add(unb(y[1][0])[1]); y = hushed(info.deeds(y[1][1:], loc)); dead[id(y)] = y; return y
    out = each(nodes, walk)
    for f in sorted(said): unsized_note(f)
    return out if said else nodes
