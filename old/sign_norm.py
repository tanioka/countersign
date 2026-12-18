"""sign_norm.py — コンパイラ(--asm --strict)の前段(補正 26): 関数・恒等射・`!_` の混じる `,`・`|`・`;`・`&`・並びを、一階の式に直す。

`(inc , double , (add 1 ; lz n)) 5` のような式の答えは、実行時に `lz n` が `!_` かどうかで「どの関数が残るか」まで変わる。機械語は関数を値として
持たないので、ここで式を記号的に読み、`!_` になりうる部分式ごとに「値のとき」「`!_` のとき」に分け(value_spec V3・V4・V7、coproduct_spec R47・R48・R61・R74)、
関数の消えた式に組み直す。読めない形(既定値・括りの仮引数・無名関数・効果のある式・字面でない物)は Bail で、元の式のまま後段に任せる。

答えの種類(葉): ("U",) `!_` / ("I",) 恒等射 / ("F", 段の並び, 1 段目に入った実引数) 関数 / ("V", 式) 必ず値のある式
場合分け(節): ("?", e, 値のとき, `!_` のとき)。同じ式 e は 1 度だけ分ける(e は効果が無いので、何度読んでも同じ)。"""
OPS = {"+", "-", "*", "/", "%"}
CMPS = {"<", "<=", ">", ">=", "=", "==", "!="}
MAXLEAF, MAXSIZE, FUEL = 24, 600, 400
U, I = ("U",), ("I",)
VOID = ("prod", [("hole",), ("hole",)])                    # 置き換えの `!_`(sign_asm.id_edges と同じ)
class Bail(Exception): pass
UNDEF = set()             # 式の中で `!_` に畳んだ未定義の名前(R21。sign_asm.main が知らせる)
SURE = set()              # 前段が組んだ枝の並びの綴り。条件が成り立てば値は必ずあるので、strict_rewrite の「値が `!_` なら次の枝へ」(V9)の書き換えは要らない

def unwrap(x):
    while isinstance(x, tuple) and x[:1] == ("block",) and len(x) == 2 and isinstance(x[1], tuple): x = x[1]
    return x
def is_hole(x): return x == ("hole",) or x == ("not", ("hole",))
def size(x): return 1 + sum(size(y) for y in x) if isinstance(x, (tuple, list)) else 1
def wrap(x): return x if x[0] in ("lit", "id", "block") else ("block", x)

class Norm:
    def __init__(self, tree):
        self.tree = tree
        self.lams, self.vals, cnt, self.closed = {}, {}, {}, True
        for n in tree:
            d = n[1] if n[0] == "export" else n
            if d[0] == "def" and isinstance(d[1], str):
                cnt[d[1]] = cnt.get(d[1], 0) + 1
                (self.lams if isinstance(d[2], tuple) and d[2][0] == "lam" else self.vals)[d[1]] = d[2]
            elif d[0] in ("import", "importspread", "opdef", "def") or n[0] == "importspread": self.closed = False
        self.dup = {k for k, v in cnt.items() if v > 1}
        self.arity = {k: len(v[1]) for k, v in self.lams.items() if k not in self.dup and all(isinstance(q, tuple) and q[0] == "name" and (len(q) < 3 or q[2] is None) for q in v[1]) and v[1]}
        self.calls = {k: self.refs(v) & set(self.lams) for k, v in self.lams.items()}
        self.pure = {k: self.whites(v[2]) for k, v in self.lams.items()}
        ch = True
        while ch:
            ch = False
            for k in self.lams:
                if self.pure[k] and any(not self.pure[c] for c in self.calls[k]): self.pure[k] = False; ch = True
        self.rec = {k for k in self.lams if k in self.reach(k)}
        self.rows = []
        self.holes = {k for k, r in self.vals.items() if is_hole(unwrap(r))}
        self.addr = "('addr'," in repr(tree)
    def refs(self, x):
        if isinstance(x, list): return set().union(*map(self.refs, x)) if x else set()
        if not isinstance(x, tuple): return set()
        if x[:1] == ("id",): return {x[1]}
        return set().union(*map(self.refs, x)) if x else set()
    def reach(self, k):
        seen, st = set(), list(self.calls[k])
        while st:
            c = st.pop()
            if c not in seen: seen.add(c); st += self.calls[c]
        return seen
    def whites(self, x):
        """効果の無い節だけか(メモリ・入出力・番地・取り込みを含まない)"""
        if isinstance(x, list): return all(self.whites(y) for y in x)
        if not isinstance(x, tuple) or not x: return True
        if not isinstance(x[0], str) or x[0] == "cases": return all(self.whites(y) for y in x[1:] if isinstance(y, (tuple, list))) and (isinstance(x[0], str) or x[0] is None or self.whites(x[0]))
        if x[0] in ("lit", "id", "hole"): return True
        if is_hole(x): return True
        if x[0] == "bin" and x[1] not in OPS | {"&", "|", ";"}: return False
        if x[0] not in ("seq", "prod", "block", "cmp", "bin", "neg"): return False
        return all(self.whites(y) for y in x[1:] if isinstance(y, (tuple, list)))

    # ---- 場合分けに展開する(続きを渡す形)
    def split(self, e, kn, k):
        """e は値か `!_`。どちらか分かっていなければ分ける"""
        key = repr(e)
        if key in kn: return k(("V", e) if kn[key] else U, kn)
        self.budget -= 1
        if self.budget < 0: raise Bail()
        return ("?", e, k(("V", e), {**kn, key: True}), k(U, {**kn, key: False}))
    def const(self, e): return e[1] if e[0] == "lit" and isinstance(e[1], int) and not isinstance(e[1], bool) and len(e) == 2 else None
    def fold(self, v): return ("V", ("lit", v)) if -2 ** 63 < v < 2 ** 63 else None
    def E(self, x, ps, kn, k):
        x = unwrap(x)
        if not isinstance(x, tuple) or not x: raise Bail()
        h = x[0]
        if is_hole(x): return k(I, kn)
        if h == "lit":
            if len(x) != 2: raise Bail()
            return k(("V", x), kn)
        if h == "neg":                                                     # 前置の `-`: 字面は畳む。ほかは値か `!_`(-2^63 の溢れ)
            def n1(a, kn):
                if a[0] != "V": return k(U, kn)
                c = self.const(a[1])
                if c is not None: f = self.fold(-c); return k(f if f else U, kn)
                return self.split(("block", ("neg", wrap(a[1]))), kn, k)
            return self.E(x[1], ps, kn, n1)
        if h == "id":
            n = x[1]
            if n in ps:
                p = ps[n]
                if p is None: return self.split(x, kn, k)
                return k(("V", x if p is True else p), kn)
            if n in self.dup: raise Bail()
            if n in self.lams:
                if n not in self.arity or not self.pure[n]: raise Bail()
                return k(("F", (n,), ()), kn)
            if n in self.vals:
                r = self.vals[n]
                if is_hole(unwrap(r)): return k(I, kn)
                if unwrap(r)[0] == "lit": return k(("V", x), kn)
                if n in self.depth or not self.whites(r): raise Bail()
                self.depth.add(n)
                try: t = self.E(r, {}, {}, lambda o, _: o)
                finally: self.depth.discard(n)
                if t[0] in ("F", "I", "U"): return k(t, kn)
                if t[0] == "V" or self.valued(t): return self.split(x, kn, k)
                raise Bail()
            if self.closed and n.isidentifier(): self.undef.add(n); return k(U, kn)      # 未定義の名前は `!_` と知らせ(R21)
            raise Bail()
        if h in ("cmp", "bin") and (h == "cmp" or len(x) == 4 and x[1] not in (";", "|")) and any(is_hole(y) for y in (x[1] if h == "cmp" else x[2:])): raise Bail()      # 括らない `_` を演算・比べ・`&` の項に置く形は断り
        if h == "cmp":
            if len(x[1]) != 2 or x[2][0] not in CMPS: raise Bail()
            def c2(a, b, kn):
                ca, cb, op = self.const(a), self.const(b), x[2][0]
                if ca is not None and cb is not None and op != "!=":
                    return k(("V", a) if {"<": ca < cb, "<=": ca <= cb, ">": ca > cb, ">=": ca >= cb, "=": ca == cb, "==": ca == cb}[op] else U, kn)
                return self.split(("block", ("cmp", [wrap(a), wrap(b)], list(x[2]))), kn, k)
            return self.two(x[1][0], x[1][1], ps, kn, c2, k)
        if h == "bin" and len(x) == 4:
            op, l, r = x[1], x[2], x[3]
            if op in OPS:
                def b2(a, b, kn):
                    ca, cb = self.const(a), self.const(b)
                    if op in "/%" and cb == 0: return k(U, kn)
                    if ca is not None and cb is not None and op in "+-*":
                        f = self.fold(ca + cb if op == "+" else ca - cb if op == "-" else ca * cb)
                        return k(f if f else U, kn)
                    return self.split(("block", ("bin", op, wrap(a), wrap(b))), kn, k)
                return self.two(l, r, ps, kn, b2, k, op)
            if op == "&":
                return self.E(l, ps, kn, lambda a, kn: self.E(r, ps, kn, lambda b, kn: k(b if b[0] == "V" else U, kn)) if a[0] == "V" else k(U, kn))
            if op == "|":
                def o1(a, kn):
                    if a[0] == "V": return k(a, kn)
                    return self.E(r, ps, kn, lambda b, kn: k(b if a == U or b[0] == "V" else a if b == U else U, kn))
                return self.E(l, ps, kn, o1)
            if op == ";":
                def s1(a, b, kn):
                    if a == U or b == U: return k(b if a == U else a, kn)
                    if (a[0] == "V") == (b[0] == "V"): return k(U, kn)
                    return k(a if a[0] == "V" else b, kn)
                return self.E(l, ps, kn, lambda a, kn: self.E(r, ps, kn, lambda b, kn: s1(a, b, kn)))
            raise Bail()
        if h == "prod":
            def go(i, acc, kn):
                if i < len(x[1]): return self.E(x[1][i], ps, kn, lambda o, kn: go(i + 1, acc if o == U else acc + [o], kn))
                if len(acc) <= 1: return k(acc[0] if acc else U, kn)
                vs = [o for o in acc if o[0] == "V"]                      # 関数の辺は、ほかに残る辺があれば一斉に `!_`
                return k(U if not vs else vs[0] if len(vs) == 1 else ("V", ("prod", [wrap(v[1]) for v in vs])), kn)
            return go(0, [], kn)
        if h == "seq":
            self.gates(x, ps)
            def st(i, done, cur, ids, kn):
                """done: 積まれた値。cur: 実引数を待つ関数("F" の葉)か None。ids: 待つ関数の無い所に恒等射が残っている(関数の後ろの恒等射は合成の単位で消える。R74)"""
                if i == len(x[1]):
                    if not done: return k(cur if cur else I if ids else U, kn)
                    return k(("V", done[0] if len(done) == 1 else ("seq", [wrap(v) for v in done])), kn)
                def item(o, kn):
                    if o == U: return st(i + 1, done, cur, ids, kn)
                    if o == I: return st(i + 1, done, cur, ids or not cur, kn)
                    if o[0] == "F": return st(i + 1, done, ("F", cur[1] + o[1], cur[2]) if cur and not o[2] else self.no() if cur else o, False, kn)
                    if cur is None: return st(i + 1, done + [o[1]], None, False, kn)
                    return self.feed(cur, o[1], kn, lambda r, kn: st(i + 1, done + [r[1]] if r[0] == "V" else done, None if r[0] == "V" or r == U else r, False, kn))
                return self.E(x[1][i], ps, kn, item)
            return st(0, [], None, False, kn)
        raise Bail()
    def no(self): raise Bail()
    def isint(self, v):
        """Int と字面で分かる値か(字面・演算・比べの答え・字面の定義の名前)"""
        v = unwrap(v)
        if v[0] == "id": return v[1] in self.vals and v[1] not in self.dup and self.const(unwrap(self.vals[v[1]])) is not None
        if v[0] == "bin" and v[1] in OPS: return all(y == VOID or self.isint(y) for y in v[2:])
        return self.const(v) is not None
    def gates(self, x, ps):
        """仕様が断る形(穴の数の G7・G13、番地の呼びの G20)は畳まない。後段の検査に元の形を見せる"""
        hs = [i for i, y in enumerate(x[1]) if is_hole(y)]; n = len(x[1]); h = x[1][0]
        if len(hs) > 1: raise Bail()
        if hs and (hs[0] not in (0, n - 1) or any(unwrap(y)[:1] == ("id",) and unwrap(y)[1] in self.holes for y in x[1])): raise Bail()      # `i _` は G7
        if hs and hs[0] == n - 1 and h[:1] == ("id",) and h[1] in self.lams and self.arity.get(h[1]) != 1: raise Bail()
        if self.addr and unwrap(h)[:1] == ("id",) and unwrap(h)[1] in ps: raise Bail()
    def valued(self, t): return t[0] in ("V", "U") if t[0] != "?" else self.valued(t[2]) and self.valued(t[3])
    def two(self, l, r, ps, kn, f, k, arith=None):
        """演算・比べの 2 項(arith は算術の印)。比べは、どちらかが値でなければ `!_`。算術は、値でない項(`!_`・関数・恒等射)が消えて、残る方がそのまま答え(`double + 4` は 4)"""
        def both(a, b, kn):
            if any(o[0] == "V" and self.isbox(o[1]) for o in (a, b)): raise Bail()      # 器の演算は後段に任せる
            if a[0] == "V" and b[0] == "V": return f(a[1], b[1], kn)
            v = a if a[0] == "V" else b
            if not arith or v[0] != "V": return k(U, kn)
            if self.isint(v[1]): return k(v, kn)
            return self.split(("block", ("bin", arith, *((wrap(v[1]), VOID) if v is a else (VOID, wrap(v[1]))))), kn, k)      # 数と限らない値(器・文字なら `la * !_` は `!_`)は、演算のまま後段に読ませる
        return self.E(l, ps, kn, lambda a, kn: self.E(r, ps, kn, lambda b, kn: both(a, b, kn)))
    def feed(self, cur, v, kn, k):
        """関数の葉 cur に値 v を 1 つ渡す。続きは ("V",e)・U・("F",…)"""
        (f, *rest), args = cur[1], cur[2] + (v,)
        if len(args) < self.arity[f]: return k(("F", cur[1], args), kn)
        def after(o, kn):
            if o[0] == "V" and rest: return self.feed(("F", tuple(rest), ()), o[1], kn, k)
            if o == U and rest: return k(("F", tuple(rest), ()), kn)       # 途中の答えの `!_` は消えて、後ろの関数が残る
            return k(o, kn)
        if all(self.const(a) is not None for a in args) and self.fuel > 0:    # 実引数が全部字面なら、ここで計算する
            self.fuel -= 1
            b = self.lams[f][2]; pn = [q[1] for q in self.lams[f][1]]
            try:
                if unwrap(b)[0] != "cases":
                    sb = self.budget; self.budget = 0
                    try: t = self.E(b, dict(zip(pn, args)), {}, lambda o, _: o)
                    finally: self.budget = sb
                    if t[0] == "V" and self.const(t[1]) is not None: return after(t, kn)
                    if t[0] in ("U", "I", "F"): return after(U, kn)          # 返す所に残った関数は `!_`(R125)
            except (Bail, RecursionError): pass
        return self.split(("block", ("seq", [("id", f)] + [wrap(a) for a in args])), kn, after)

    # ---- 組み直す
    def tree_of(self, x, ps):
        self.budget, self.fuel, self.depth, self.undef = MAXLEAF, FUEL, set(), set()
        t = self.E(x, ps, {}, lambda o, kn: o)
        UNDEF.update(self.undef)
        return self.tidy(t)
    def tidy(self, t):
        """値の所の答え: 残った関数・恒等射は `!_`。両側が同じなら分けない"""
        if t[0] != "?": return None if t[0] != "V" else t[1]
        a, b = self.tidy(t[2]), self.tidy(t[3])
        return a if a == b else ("?", t[1], a, b)
    def node(self, t): return isinstance(t, tuple) and t[0] == "?"
    def total(self, t): return t is not None and (not self.node(t) or self.total(t[2]) and self.total(t[3]))
    def neg(self, e): return ("block", ("cmp", [("block", ("bin", "|", ("block", ("bin", "&", e, ("lit", 1))), ("lit", 0))), ("lit", 0)], ["="]))      # e が `!_` のときだけ値
    def expr(self, t):
        if t is None: return VOID
        if not self.node(t): return t
        _, e, a, b = t
        if a == e: return e if b is None else ("bin", "|", e, wrap(self.expr(b)))
        if b is None: return ("bin", "&", e, wrap(self.expr(a)))
        if a is None: return ("bin", "&", self.neg(e), wrap(self.expr(b)))
        l = ("block", ("bin", "&", e, wrap(self.expr(a))))
        return ("bin", "|", l, wrap(self.expr(b)) if self.total(a) else ("block", ("bin", "&", self.neg(e), wrap(self.expr(b)))))
    def leaves(self, t): return self.leaves(t[2]) + self.leaves(t[3]) if self.node(t) else [t]
    def isbox(self, l): return (l is not None and unwrap(l)[0] in ("seq", "prod") and not (unwrap(l)[0] == "seq" and unwrap(unwrap(l)[1][0])[:1] == ("id",) and unwrap(unwrap(l)[1][0])[1] in self.lams))
    def boxed(self, t): return any(self.isbox(l) for l in self.leaves(t))
    def even(self, t, e=None):
        """器の葉と数の葉が混じるとき、数の葉を「実行時に必ず消える要素を添えた並び」にして、種類を器に揃える(1 個だけ残った並びは、最上位では旗で数として印字される)"""
        if self.node(t): return ("?", t[1], self.even(t[2], t[1]), self.even(t[3], t[1]))
        if t is None or self.isbox(t): return t
        return ("seq", [wrap(t), ("block", ("cmp", [("block", ("bin", "&", e, ("lit", 0))), ("lit", 1)], ["="]))])
    def arms(self, t, pre):
        """枝の並び [(条件, 値)]。`!_` の葉は枝にしない(後ろの枝に捕まらないよう、条件で分ける)"""
        if t is None: return []
        if not self.node(t):
            c = None
            for p in pre: c = p if c is None else ("bin", "&", wrap(c), wrap(p))
            return [(c, t)]
        _, e, a, b = t
        return self.arms(a, pre + [e]) + self.arms(b, pre if self.total(a) else pre + [self.neg(e)])
    def sure(self, r): SURE.add(repr(r)); return r
    def check(self, r):
        if size(r) > MAXSIZE: raise Bail()
        s = repr(r)
        for f in self.rec:                                        # 再帰する関数の呼びを 2 度書くと、計算の量が段数の指数になる
            if f in self.refs(r) and s.count("('id', %r)" % f) > 1: raise Bail()
        return r

    # ---- どこを直すか
    def odd(self, x, ps, head=False):
        """関数・恒等射・`;`・未定義の名前が混じり、後段がそのままでは読めない式か"""
        x = unwrap(x)
        if not isinstance(x, tuple) or not x: return False
        isf = lambda y: isinstance(unwrap(y), tuple) and unwrap(y)[:1] == ("id",) and unwrap(y)[1] not in ps and (unwrap(y)[1] in self.lams or unwrap(y)[1] in self.funcval)
        isu = lambda y: isinstance(unwrap(y), tuple) and unwrap(y)[:1] == ("id",) and unwrap(y)[1] not in ps and unwrap(y)[1] not in self.lams and unwrap(y)[1] not in self.vals and self.closed and unwrap(y)[1].isidentifier()
        if is_hole(x) or isu(x): return True
        if x[0] in ("bin", "cmp", "neg") and not (x[0] == "bin" and x[1] not in OPS) and any(isu(y) for y in (x[1] if x[0] == "cmp" else x[2:] if x[0] == "bin" else x[1:])): return True
        if x[0] == "id": return isf(x) and unwrap(x)[1] in self.funcval
        if x[0] == "bin" and len(x) == 4 and x[1] in ("|", "&", ";"): return x[1] == ";" or any(isf(y) or self.odd(y, ps) or unwrap(y)[0] == "prod" for y in x[2:])
        if x[0] == "prod": return any(isf(y) or self.odd(y, ps) for y in x[1]) or self.frail(x)
        if x[0] == "seq" and isinstance(x[1], list) and x[1]:
            h = unwrap(x[1][0])
            if any(isf(y) or self.odd(y, ps) for y in x[1][1:]): return True
            if h[:1] == ("id",) and isf(h) and h[1] in self.funcval: return True
            if h[:1] == ("id",) and isf(h): return h[1] in self.arity and len(x[1]) - 1 != self.arity[h[1]]
            return self.frail(x) or self.odd(h, ps) or h[0] in ("seq", "prod", "bin") and any(isf(y) for y in self.parts(h))
        return False
    def frail(self, x):
        """入れ子の内側に、`!_` になりうる項がある器か(全部消えると、内側がまるごと消える)"""
        def soft(y):
            y = unwrap(y)
            return isinstance(y, tuple) and (y[0] in ("cmp", "bin") or y[0] == "seq" and unwrap(y[1][0])[:1] == ("id",) and unwrap(y[1][0])[1] in self.lams)
        box = lambda y: unwrap(y)[0] in ("prod", "seq") and not soft(y)
        return any(box(y) and any(soft(z) or box(z) and self.frail(y) for z in unwrap(y)[1]) for y in x[1] if isinstance(unwrap(y), tuple))
    def parts(self, x):
        x = unwrap(x)
        if not isinstance(x, tuple): return []
        if x[0] in ("prod", "seq"): return [x] + [z for y in x[1] for z in self.parts(y)]
        if x[0] == "bin" and len(x) == 4: return [x] + self.parts(x[2]) + self.parts(x[3])
        return [x]
    def val(self, x, ps):
        """値の所の式"""
        if isinstance(x, list): return [self.val(y, ps) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "addr" or x[0] == "id" and x[1] not in self.funcval: return x      # 名前だけの所(欄の鍵 `p ' a` など)は触らない
        if x[0] == "bin" and len(x) == 4 and x[1] in ("'", "@"): return x[:2] + tuple(y if unwrap(y)[:1] == ("id",) else self.val(y, ps) for y in x[2:])
        if x[0] == "lam": return self.lam(x, ps)
        if isinstance(x[0], str) and x[0] not in ("seq", "prod", "bin", "block", "cmp", "cases"): return x      # 構造体(欄の名前が内側の範囲。R133)や、残った関数と `!_` で答えの違う節(`||inc||` は `!_`、`||(3 < 2)||` は 0)の中は触らない
        if x[0] in ("seq", "prod", "bin", "block", "id", "cmp", "neg") and self.odd(x, ps):
            try: return self.check(("block", self.expr(self.tree_of(x, ps))))
            except (Bail, RecursionError): pass
            if x[0] in ("seq", "prod", "bin"): return x              # 一部だけ直すと、残りの読みが変わりうる
        if x[0] == "seq" and isinstance(x[1], list) and x[1] and not isinstance(x[1][0], list):
            return (x[0], [y if unwrap(y)[:1] == ("id",) else self.val(y, ps) for y in x[1]]) + tuple(x[2:])
        if x[0] == "id": return x
        return (x[0],) + tuple(self.val(y, ps) if isinstance(y, (tuple, list)) else y for y in x[1:])
    def lam(self, x, ps):
        p2 = dict(ps)
        for q in x[1]:
            if q[0] == "name": p2[q[1]] = True if len(q) < 3 or q[2] is None else None
            elif q[0] == "destr":
                for nm in list(q[1]) + ([q[2]] if q[2] else []) + list(q[4] if len(q) > 4 and q[4] else []): p2[nm] = None
            else: return x
        return (x[0], x[1], self.ret(x[2], p2)) + tuple(x[3:])
    def ret(self, b, ps):
        """返す所"""
        if b[0] == "cases":
            out = []
            for c, v in b[1]:
                c2 = self.val(c, ps) if c is not None and c[0] != "id" else c      # 左が名前だけの行(局所の定義。R128・G22)は後段が見る
                if isinstance(v, tuple) and v[0] == "id" and self.odd(v, ps) and v[1] not in self.lams: return b      # 枝の値が `!_` と分かる名前(G22)は後段が見る
                a = self.ret(v, ps) if isinstance(v, tuple) else v
                if isinstance(a, tuple) and a[0] == "cases" and v[0] != "cases":
                    out += [(c3 if c2 is None else c2 if c3 is None else ("bin", "&", wrap(c2), wrap(c3)), v3) for c3, v3 in a[1]]
                else: out.append((c2, a))
            if any(c is None for c, _ in out[:-1]): return b              # 既定の枝が途中に来る形は直さない
            return ("cases", out) + tuple(b[2:])
        if b[0] in ("seq", "prod", "bin", "block", "id") and self.odd(b, ps):
            try:
                t = self.tree_of(b, ps)
                if self.node(t) and self.boxed(t): return self.sure(self.check(("cases", self.arms(self.even(t), []))))
                return self.check(self.expr(t))
            except (Bail, RecursionError): return b
        return self.val(b, ps)
    def run(self):
        self.funcval, self.undef = set(), set()
        for n, r in self.vals.items():                            # 右辺が計算して関数・恒等射になる定義(`w : inc , (3 < 2)`)
            if n in self.dup or is_hole(unwrap(r)): continue
            try:
                self.budget, self.fuel, self.depth = MAXLEAF, FUEL, {n}
                if self.E(r, {}, {}, lambda o, kn: o)[0] in ("F", "I"): self.funcval.add(n)
            except (Bail, RecursionError): pass
        out = []
        for n in self.tree:
            if n[0] == "def" and isinstance(n[1], str):
                if n[1] in self.funcval: out.append(n); continue
                out.append(("def", n[1], self.lam(n[2], {}) if n[2][0] == "lam" else self.val(n[2], {})) + tuple(n[3:])); continue
            if n[0] in ("seq", "prod", "bin", "block", "id", "cmp", "neg") and self.odd(n, {}):
                try:
                    t = self.tree_of(n, {})
                    if self.node(t) and self.boxed(t):
                        nm = "row$%d" % len(self.rows); self.rows.append(nm)
                        out += [("def", nm, ("lam", [("name", "d$", None)], self.sure(self.check(("cases", self.arms(self.even(t), [])))))), ("seq", [("id", nm), ("lit", 0)])]
                    else: out.append(self.check(self.expr(t)))
                    continue
                except (Bail, RecursionError): pass
                out.append(n); continue
            out.append(self.val(n, {}) if n[0] not in ("export", "import", "importspread", "opdef", "def") else n)
        used = set().union(*(self.refs(n[2] if n[0] == "def" else n) for n in out)) if out else set()
        return [n for n in out if not (n[0] == "def" and n[1] in self.funcval and n[1] not in used)]

def normalize(tree):
    SURE.clear()
    return Norm(tree).run()
