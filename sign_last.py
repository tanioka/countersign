#!/usr/bin/env python3
"""どの出し直しでも断った源を、同じ答えになる別の書き方に直して、もう一度だけ出してみる(sign_asm.main_ の、最後の出し直しだけが使う)

- 撒かずに渡す(pour): 最後の口が残りを受ける括り `[~v]`・`[x ~v]` で、実引数の数が口の数と同じなら、`f a X~` は `f a X` と同じ。X の要素を 1 つずつ渡しても、
  X を器のまま渡しても、括りに入る物は同じになる。違う物になる時は直さない(断ったまま):
    X が器の入った器(`f m~` は、m の中の器を撒く。R64)・X の要素が `!_` でありうる(撒けば消え、器のままなら残る)・前の実引数が `!_` や器でありうる(入る口がずれる)。
  X が写像 `[g,] xs` そのものなら、答えの `!_` を消す写像(印 "drop")に替えて渡す
- 文字列の並びの中の、撒いた文字列 `s~ `!`` は、撒かない `s `!`` と同じ
- 文字を答える写像 `[f,] s`・`[+ 1,] s` は、sign_asm の補助 `_secm_tN` などが文字を 1 つずつ答えて組む。写した答えが `!_` になった時、解釈器の答えは `!_` の席を持つ器で、機械の文字列は
  その席を持てない。`print`・`println` へじかに渡した写像(印 "keep")は、席を 0 のまま組む(出す側が読み飛ばす)。ほかの所では、走らせた時に止める
"""
import os
import sign_interp as S
from sign_rows import unb, optional, is_map, is_fold

NO = (9, True, "?")      # 分からない(直さない)
NUM, ONE = (0, False, "数"), (0, False, "?")
SELECT = ("<", "<=", ">", ">=", "=", "!=")      # 選択写像 `[> 3,]`: 成り立たない要素は、器に席を残さない


def join(a, b):
    """2 つの見積もりの、どちらでもありうる時の見積もり。None はまだ何も来ていない"""
    if a is None or b is None: return a if b is None else b
    return (max(a[0], b[0]), a[1] or b[1], a[2] if a[2] == b[2] else "?")


def lower(v):
    """器 v の要素 1 つ"""
    return v if v[0] == 9 else (max(0, v[0] - 1), v[1] and v[0] > 1, v[2])


class Flow:
    """式の値の見積もり (段, 要素が `!_` でありうるか, 中の値の種類)。段は 0: 数・文字 1 つ(か `!_`)、1: 平らな器・文字列、2・3: 器の入った器、9: 分からない(どれも、これより上にはならない)。
    種類は "字": 必ず文字、"数": 必ず数、"?": 分からない。
    関数の仮引数に来る値と答えは、プログラムの中の呼びを全部集めて決める。関数を値として使う所があれば、その関数の仮引数は分からない"""

    def __init__(self, nodes):
        ds = [n[1] if n[0] == "export" else n for n in nodes]
        self.nodes = ds; self.fns = {}; self.vals = {}; twice = set()
        for d in ds:
            if d[0] != "def" or not isinstance(d[1], str): continue
            if d[1] in self.fns or d[1] in self.vals: twice.add(d[1])
            if isinstance(d[2], tuple) and d[2][:1] == ("lam",) and isinstance(d[2][1], list): self.fns[d[1]] = (d[2][1], d[2][2])
            else: self.vals[d[1]] = d[2]
        for n in twice: self.fns.pop(n, None); self.vals.pop(n, None)
        self.P = {f: {} for f in self.fns}; self.R = {}; self.V = {}
        for _ in range(60):
            self.ch = False
            for f, (ps, b) in self.fns.items(): self.put(self.R, f, self.of(b, self.env(f)))
            for n, v in self.vals.items(): self.put(self.V, n, self.of(v, {}))
            for d in ds:
                if d[0] != "def": self.of(d, {})
            if not self.ch: break
        else: self.fns = {}; self.vals = {}                    # 決まらない: 何も分からない事にする

    def put(self, m, k, v):
        n = join(m.get(k), v)
        if n is not None and n[0] > 3: n = (9, n[1], n[2])
        if n != m.get(k): m[k] = n; self.ch = True

    def env(self, f):
        return dict({n: None for q in self.fns[f][0] for n in self.names(q)}, **self.P[f])

    @staticmethod
    def names(q):
        return [q[1]] if q[0] == "name" else [z for z in list(q[1]) + [q[2]] + (list(q[4]) if len(q) > 4 and q[4] else []) if isinstance(z, str)] if q[0] == "destr" else []

    def spill(self, f):
        """関数を、呼びの頭でない所で使っている・数の合わない呼び: 仮引数には何が来てもおかしくない"""
        for q in self.fns[f][0]:
            for n in self.names(q): self.put(self.P[f], n, NO)

    def of(self, x, loc):
        """式の値の見積もり。まだ決まらない(呼びが止まらない・計算の途中)か `!_` だけなら None"""
        if isinstance(x, list): return [self.of(y, loc) for y in x] and NO
        if not isinstance(x, tuple) or not x: return NO
        x = unb(x); k = x[0]
        if k == "lit":
            v = x[1]
            if isinstance(v, S.Char): return (0, False, "字")
            if isinstance(v, str): return (1, False, "字")
            if isinstance(v, list): return (1, False, "数") if v and all(type(e) in (int, float) for e in v) else NO
            return NUM if isinstance(v, (int, float)) else NO
        if k == "id" and len(x) == 2:
            n = x[1]
            if n in loc: return loc[n]
            if n in ("__", "!_"): return None
            if n in self.fns: self.spill(n); return NO
            return self.V.get(n) if n in self.vals else NO
        if k == "seq" and isinstance(x[1], list) and x[1]: return self.row(x[1], loc)
        if k == "prod" and isinstance(x[1], list):
            r = None
            for y in x[1]: r = join(r, self.of(y, loc))
            return None if r is None else (min(9, 1 + r[0]), r[1], r[2])
        if k == "cases":
            r = None
            for c, v in x[1]:
                if c is not None: self.of(c, loc)
                r = join(r, self.of(v, loc))
            return r
        if k == "cmp":
            r = None
            for y in x[1]: r = join(r, self.of(y, loc))
            return r
        if k == "norm": self.of(x[1], loc); return NUM
        if k in ("neg", "abs", "bnot"):
            v = self.of(x[1], loc) if len(x) > 1 and isinstance(x[1], tuple) else NO
            return v if v is None or v == NUM else NO
        if k == "input": v = self.of(x[1], loc); return v if v is None else ONE if v == NUM else NO      # 番地から読んだ値。`@f` の f が関数の番地なら、何が答えになるか分からない
        if k == "lift" and len(x) == 2:
            v = self.of(x[1], loc); return None if v is None else (min(9, v[0] + 1), v[1], v[2])
        if k == "post" and x[1] == "~": return self.of(x[2], loc)
        if k == "bin" and len(x) == 4: return self.bin(x, loc)
        self.walk(x, loc); return NO

    def walk(self, x, loc):
        """見積もれない式の中の呼びも、仮引数に来る値として数える"""
        for y in x:
            if isinstance(y, tuple) and y and isinstance(y[0], str): self.of(y, loc)
            elif isinstance(y, (tuple, list)): self.walk(y, loc)

    def bin(self, x, loc):
        op, l, r = x[1], self.of(x[2], loc), None
        if op == "'" and unb(x[3])[:1] == ("id",) and x[3][0] == "id" and x[3][1] not in loc: return NO      # 裸の名前の鍵は欄の名前(R26)
        r = self.of(x[3], loc)
        if op == "&": return r                                    # 答えは右(左が `!_` なら `!_`)
        if op in ("|", ";"): return join(l, r)
        if l is None or r is None: return None
        if op == "~": return (1, False, join(l, r)[2])
        if op == "'": return NO if r[2] != "数" or r[0] > 1 else l if r[0] else lower(l)      # 添字 1 つは 1 段下ろす。器の鍵は切り出し
        if op == "#": return NUM
        if op not in ("+", "-", "*", "/", "%", "^", "<<", ">>", "&&", "||", ";;") or l[0] or r[0]: return NO
        if l[2] == r[2] == "数": return NUM
        if op not in ("+", "-"): return NO                         # 文字 * 数 は文字列
        return (0, False, "字") if (l[2], r[2]) == ("字", "数") else NUM if op == "-" and l[2] == r[2] == "字" else ONE      # 文字 ± 数は文字、文字 - 文字は数

    def row(self, its, loc):
        h = unb(its[0]); args = its[1:]
        if h[0] == "id" and len(h) == 2 and h[1] in self.fns and h[1] not in loc and args: return self.call(h[1], args, loc)
        if is_map(h) and args: return self.mapped(h, args, loc)
        if h[0] == "sec" and args:
            r = self.of(h[3], loc) if isinstance(h[3], tuple) else None; v = None
            for a in args: v = join(v, self.of(a, loc))
            if v is None: return None
            if is_fold(h): return NO if v[0] > 1 or h[2] not in SELECT + ("+", "-", "*", "/", "%", "|", "&") else NUM if v[2] == "数" else ONE if h[2] not in ("*", "/", "%") else NO      # 畳み
            return NUM if v == r == NUM and len(args) == 1 else NO                          # `[+ 1] x`
        if h[0] in ("lam", "sec", "addr"): self.walk(its, loc); return NO
        if len(its) == 1: return self.of(its[0], loc)
        vs = [(self.of(y, loc), unb(y)[:2] == ("post", "~") or y[:2] == ("post", "~")) for y in its]; vs = [v for v in vs if v[0] is not None]
        if not vs: return None
        r = None
        for v, s in vs: r = join(r, v if v[0] else (1, False, v[2]))
        return NO if any(v[0] > 1 or v[0] == 1 and not s and r[2] != "字" for v, s in vs) else r      # 撒かない器を並べると、器の入った器(文字列は繋がる)

    def call(self, f, args, loc):
        ps = self.fns[f][0]; vs = [self.of(a, loc) for a in args]; pour = [a[:2] == ("post", "~") for a in args]
        last = ps[-1][0] == "destr" and isinstance(ps[-1][2], str) if ps else False
        if len(args) != len(ps) or any(optional(q) for q in ps) or any(q[0] not in ("name", "destr") for q in ps) or any(pour[:-1]) or pour[-1] and not last: self.spill(f); return NO
        for q, v in zip(ps, vs):
            if q[0] == "name":
                if v is not None: self.put(self.P[f], q[1], v if v[0] == 0 else NO)      # 裸の口に来た器は、前から要素を取る
                continue
            if v is None: continue
            if v[0] > 3:
                for n in self.names(q): self.put(self.P[f], n, NO)
                continue
            for n in q[1]: self.put(self.P[f], n, lower(v))
            if isinstance(q[2], str): self.put(self.P[f], q[2], (max(1, v[0]), v[1], v[2]))
            for n in (q[4] if len(q) > 4 and q[4] else []):
                if isinstance(n, str): self.put(self.P[f], n, NO)
        return self.R.get(f)

    def mapped(self, h, args, loc):
        """写像の点なし `[g,] xs`・`[+ 1,] xs` の答え"""
        el = None
        for a in args:
            v = self.of(a, loc)
            if v is not None: el = join(el, lower(v) if len(args) == 1 or a[:2] == ("post", "~") else v)      # 並べた器は、要素でなく丸ごと写す
        if h[1] != "mapf":
            o = self.of(h[3], loc)
            if el is None or o is None: return None
            if el[0] or o[0]: return NO
            if h[2] in SELECT: return (1, False, el[2])
            if el[2] == o[2] == "数": return (1, h[2] not in ("+", "-", "*", "|") and not (h[1] == "right" and h[2] in ("/", "%") and unb(h[3])[0] == "lit" and bool(unb(h[3])[1])), "数")
            return (1, True, {("字", "数"): "字", ("字", "字"): "数" if h[2] == "-" else "?"}.get((el[2], o[2]), "?") if h[1] == "right" else "?") if h[2] in ("+", "-") else NO
        g = unb(h[3])
        if g[0] != "id" or g[1] not in self.fns or g[1] in loc: self.walk((h,), loc); return NO
        ps = self.fns[g[1]][0]
        if len(ps) != 1 or ps[0][0] != "name" or optional(ps[0]): self.spill(g[1]); return NO
        if el is None: return None
        self.put(self.P[g[1]], ps[0][1], el if el[0] == 0 else NO); r = self.R.get(g[1])
        return None if r is None else (min(9, 1 + r[0]), True, r[2])      # 答えの `!_` は、器に席を残す


def shapes(nodes):
    """print・println・std_pr の定義の木の綴り"""
    def plain(x): return tuple(plain(y) for y in x) if isinstance(x, (tuple, list)) else x
    m = {}
    for n in nodes:
        d = n[1] if n[0] == "export" else n
        if d[0] == "def" and d[1] in ("print", "println", "std_pr"): m.setdefault(d[1], []).append(repr(plain(d[2])))
    return m


STD = []      # std.sn の shapes(1 度だけ読む)
def std_print(nodes):
    """std.sn の print・println(書き直していない物)の名前"""
    if not STD:
        try: STD.append(shapes(S.parse_source(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "std.sn"), encoding="utf-8").read())))
        except (OSError, SyntaxError, S.SignError): STD.append({})
    own, std = shapes(nodes), STD[0]
    return {n for n in ("print", "println") if own.get(n) and own.get(n) == std.get(n) and own.get("std_pr") == std.get("std_pr")}


def rewrite(nodes, info):
    """最後の出し直しの木。直す所が無ければ、そのまま返す。出しても答えの違いうる形があれば None。info: 並びの読みの見立て(sign_rows.Info)"""
    flow = Flow(nodes); shows = std_print(nodes); hit = [False]; seen = {}, {}
    def uses(x, shown=False):
        """名前ごとの、使う所の数と、そのうち print・println へじかに渡す所(値の名前か、関数の呼びの頭)の数"""
        if isinstance(x, tuple) and x[:1] == ("id",) and len(x) == 2:
            for m in seen[:1 + shown]: m[x[1]] = m.get(x[1], 0) + 1
            return
        if isinstance(x, tuple) and x[:1] == ("block",) and len(x) == 2: return uses(x[1], shown)
        row = isinstance(x, tuple) and x[:1] == ("seq",) and len(x) == 2 and isinstance(x[1], list)
        if row and len(x[1]) == 2 and unb(x[1][0])[:1] == ("id",) and unb(x[1][0])[1] in shows: uses(x[1][0]); return uses(x[1][1], True)
        if row and shown and len(x[1]) > 1: uses(x[1][0], True); x = x[1][1:]
        for y in x:
            if isinstance(y, (tuple, list)) and y: uses(y)
    for n in nodes: uses(n[1][2] if n[0] == "export" and n[1][0] == "def" else n[2] if n[0] == "def" else n)
    only = {n for n, k in seen[0].items() if seen[1].get(n) == k}      # print・println へ渡すだけの名前
    def applied(x):
        """写像の点なしを当てた式なら、その節"""
        u = unb(x); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
        return h if is_map(h) else None
    def tag(x, t):
        """写像を当てた式の節に、答えの `!_` の扱いの印を付ける"""
        u = unb(x); hit[0] = True
        return ("block", ("seq", [unb(u[1][0])[:5] + (t,)] + list(u[1][1:])))
    def bare(x): return x[2] if x[2][0] == "block" else ("block", x[2])      # 撒いた項 `X~` の X
    def go(x, loc, il):
        if isinstance(x, list): return [go(y, loc, il) if isinstance(y, (tuple, list)) else y for y in x]
        if not x or x[0] == "lam": return x                       # 入れ子の関数の中は、仮引数に来る値を見積もっていない
        if applied(x) and x[0] == "seq":                          # 文字列を答える写像
            v = flow.of(x, loc); y = ("seq", [x[1][0]] + go(x[1][1:], loc, il))
            return tag(y, "drop" if unb(x[1][0])[2] in SELECT else "trap")[1] if v is not None and v[2] == "字" and v[0] == 1 else y
        y = tuple(go(z, loc, il) if isinstance(z, (tuple, list)) else z for z in x)
        if y[0] != "seq" or len(y) != 2 or not isinstance(y[1], list) or len(y[1]) < 2: return y
        h = unb(y[1][0]); a = y[1][-1]; args = y[1][1:]
        if h[0] != "id" or h[1] not in flow.fns or h[1] in loc:
            if h[0] in ("sec", "lam", "addr") or not any(b[:2] == ("post", "~") for b in y[1]): return y
            vs = [flow.of(b, loc) for b in y[1]]
            if not all(v is not None and v[2] == "字" and v[0] <= 1 for v in vs): return y
            hit[0] = True                                         # 文字列の並び: 撒いた文字列は、並べた文字列と同じ
            return ("seq", [bare(b) if b[:2] == ("post", "~") else b for b in y[1]])
        ps = flow.fns[h[1]][0]; m = applied(a if a[:2] != ("post", "~") else a[2])
        if h[1] in shows and len(args) == 1 and a[:2] != ("post", "~") and m and m[5:6] == ("trap",): return ("seq", [y[1][0], tag(a, "keep")])      # 出す側が `!_` の席を読み飛ばす
        if len(args) != len(ps) or a[:2] != ("post", "~") or ps[-1][0] != "destr" or not isinstance(ps[-1][2], str) or any(optional(q) for q in ps): return y
        v = flow.of(a[2], loc)
        if v is None or v[0] > 1 or v[1] and not m: return y
        for q, b in zip(ps, args[:-1]):                           # 前の口は、必ずある数・文字 1 つで埋まる
            w = flow.of(b, loc)
            if q[0] != "name" or w is None or w[0] or b[:2] == ("post", "~") or info.level(b, il) >= 2 or info.mayfn(b, il): return y
        hit[0] = True; t = m and ("drop" if m[5:6] else "list" if m[2] not in SELECT + ("|",) and v[1] else None)      # 撒けば、写した答えの `!_` は消える
        return ("seq", [y[1][0]] + args[:-1] + [tag(a[2], t) if t else bare(a)])
    def answer(n, x):
        """名前 n の答え x(枝なら、枝の値ごと)。出すだけの名前なら、文字列を答える写像は `!_` の席を残してよい"""
        if n not in only: return x
        if unb(x)[0] == "cases": u = unb(x); return ("cases", [(c, answer(n, v)) for c, v in u[1]]) + tuple(u[2:])
        m = applied(x); return tag(x, "keep") if m and m[5:6] == ("trap",) else x
    def top(n):
        if n[0] == "export": return ("export", top(n[1])) + tuple(n[2:])
        if n[0] == "def" and isinstance(n[1], str) and isinstance(n[2], tuple) and n[2][:1] == ("lam",):
            return n if n[1] not in flow.fns else n[:2] + (n[2][:2] + (answer(n[1], go(n[2][2], flow.env(n[1]), info.locs(n[1]) if n[1] in info.fns else {})),) + tuple(n[2][3:]),) + tuple(n[3:])
        if n[0] == "def": return n[:2] + (answer(n[1], go(n[2], {}, {})),) + tuple(n[3:])
        return go(n, {}, {})
    def risky(n):
        """写像の答えに付けた名前か。写した物が空になりうるか、数・文字 1 つなら、長さ `||q||` が解釈器と違いうる(何も受けない写像の長さは `!_`、答えが `!_` でも要素は 1 つ)"""
        x = flow.vals.get(n); m = applied(x) if x is not None else None; vs = unb(x)[1][1:] if m else []
        return bool(m) and not any(info.level(a, {}) == 0 and (flow.of(a, {}) or NO)[0] for a in vs)
    def lengths(x):
        if isinstance(x, tuple) and x[:1] == ("norm",) and unb(x[1])[:1] == ("id",) and risky(unb(x[1])[1]): return True
        return any(lengths(y) for y in x if isinstance(y, (tuple, list)))
    if lengths(nodes): return None
    out = [top(n) for n in nodes]
    return out if hit[0] else nodes


def worth(nodes):
    """最後の出し直しで出せるかもしれない形があるか。"写像": 写像の点なしと文字の字面(rewrite が何も直さなくても、写像の組み方が変わる)、"撒く": 撒いた項を持つ並び・呼び"""
    st = list(nodes); mp = tx = sp = False
    while st:
        x = st.pop()
        if isinstance(x, tuple) and x:
            if x[0] == "sec" and is_map(x): mp = True
            elif x[0] == "lit" and isinstance(x[1], str): tx = True
            elif x[0] == "seq" and isinstance(x[1], list) and len(x[1]) > 1 and any(isinstance(y, tuple) and y[:2] == ("post", "~") for y in x[1]): sp = True
            if mp and tx: return "写像"
        st.extend(y for y in x if isinstance(y, (tuple, list)))
    return "撒く" if sp else None
