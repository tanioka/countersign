#!/usr/bin/env python3
"""sign_v2check.py — リスト操作チートシートの読み(--list-v2)で答えが変わりうる形を、走らせずに見つける。

コンパイラは新しい読みをまだ機械語にしていない。そこで `--asm --list-v2` は、まずここでソースの木を見る。
`sensitive(nodes)` が None なら、このプログラムは入力が何であっても前の読みと新しい読みで同じ答えになる
(= 前の読みの機械語がそのまま正しい)。理由の文字列なら、変わりうる形がある(コンパイラは次に、走らせて比べる関門へ回す)。

控えめに作る: 分からない形は「変わりうる」と答える。見ているのは、インタープリタで読みの分かれる所だけ:
  A 括りの中の並び(要素の席)        `[x x]`・`[[1 2] [3 4]]`
  B 括りの中の単独の括り              `[[1 2]]`
  C 後置 `~` の鍵の切り出し           `xs ' 1~`
  D 残りを受ける口                    `[x ~xs]`・`[~xs]`
  E 入れ子の器が並ぶ行                `m [5 6]`(m が入れ子)
  F `!_` かもしれない物の長さ         `||u||`
値の形: "I" 数(Int・Float・番地。か `!_`)、"L" 数の平らな器、"T" 文字列、"F" 関数、"U" 分からない。

確かめ: tools の下の試験(test_v2check.py)が、今ある試験の全部で「None と答えたのに、インタープリタの答えが読みで変わる」物が
無いことを見る。"""

ARITH = ("+", "-", "*", "/", "%", "^")
BITS = ("<<", ">>", "&&", "||", ";;")              # ビットの演算: Int どうしなら Int(読みの分かれる所が無い)
EQ = ("==", "!==")                           # 深い等しさ: 答えは左の値か `!_`
FLAT_OK = ("+", "-", "*", "%")              # 平らな器に当てても入れ子を作らない算術
KNOWN = {"lit", "id", "block", "seq", "bin", "def", "name", "lam", "cmp", "input", "cases", "norm", "neg", "abs", "not", "bnot", "export", "post", "destr", "prod", "sec", "struct", "lift"}


class Sens(Exception):
    pass


def _is_num(v):
    return type(v) in (int, float) or (isinstance(v, int) and not isinstance(v, bool) and type(v).__name__ in ("WInt", "Raw", "UInt"))


class Check:
    def __init__(self, nodes):
        self.nodes = [n[1] if isinstance(n, tuple) and n and n[0] == "export" else n for n in nodes]
        self.defs = {}; self.order = {}; self.fns = {}; self.busy = set(); self.ret = {}
        seen = set()
        for i, n in enumerate(self.nodes):
            if isinstance(n, tuple) and n and n[0] == "def":
                nm = n[1]
                if nm in seen: self.defs[nm] = None; self.fns.pop(nm, None); continue        # 同じ名前の 2 つ目(D1): 形を決めない
                seen.add(nm); self.order[nm] = i
                if isinstance(n[2], tuple) and n[2][:1] == ("lam",): self.fns[nm] = n[2]
                else: self.defs[nm] = n[2]
        self.mem_scalar = True
        self.napar = set(); self.retna = {}; self.munit = set(); self.mtext = set(); self.nontext = set()      # munit: 残りへ `!_` かもしれない値を渡す呼びのある `名前… [~s]` の関数。nontext: 文字列をつなぐ形でない、2 つ以上の実引数の呼びのある `[~s]` の関数
        self.nparams = set()                                   # 今歩いている関数の、名前だけの仮引数(`!_` の実引数は消えるので、本体が動く時は必ず `!_` でない)
        self.rargs = {}                                        # `[~xs]` の関数 → 実引数 1 つの呼びの、実引数の形の並び
        self.pshape = {}                                       # 関数 → 仮引数ごとの形(呼ぶ所の実引数の形の合わせ)。infer が決める
        self.calls = {}; self.other = set()
        def scan(x):
            if isinstance(x, tuple) and x and isinstance(x[0], str):
                if x[0] == "seq" and x[1] and x[1][0][0] == "id" and len(x[1]) >= 2:
                    self.calls.setdefault(x[1][0][1], []).append(len(x[1]) - 1)
                    for y in x[1][1:]: scan(y)
                    return
                if x[0] == "id": self.other.add(x[1]); return
                for y in x[1:]: scan(y)
            elif isinstance(x, (list, tuple)):
                for y in x: scan(y)
        scan(self.nodes)

    def penv(self, nm):
        """名前だけの仮引数の関数の、本体を見る時の仮引数の形"""
        lam = self.fns[nm]; ps = self.pshape.get(nm)
        return {p[1]: (ps[i] if ps and i < len(ps) and ps[i] else "I") for i, p in enumerate(lam[1])}

    def infer(self):
        """仮引数の形を、呼ぶ所の実引数の形から決める(数 "I" か文字 "C"。混じれば "U")。形が変わらなくなるまで繰り返す"""
        def nu(d): return sum(v.count("U") for v in d.values())
        self.infer_from({})
        for cand in ("I", "W"):                               # 途中の回で付いた「分からない」が、再帰の輪の中で残り続けることがある: 数(次に、丸ごとの値)と置き直してもう 1 度(つじつまの合う割り当てなら、どれも正しい)
            if not nu(self.pshape): break
            keep = (self.pshape, self.rargs)
            ok_ = self.infer_from({f: [cand if x == "U" else x for x in v] for f, v in self.pshape.items()})
            if not ok_ or nu(self.pshape) >= nu(keep[0]): self.pshape, self.rargs = keep; self.ret = {}

    def infer_all(self):
        """仮引数の形と、番地でない仮引数を、つじつまが合うまで決める"""
        self.napar = set(); self.infer(); self.infer_na()
        for _ in range(6):
            old = set(self.napar); self.infer(); self.infer_na()
            if self.napar == old: return
        self.napar = set(); self.retna = {}; self.infer()

    def infer_from(self, start):
        """start から、割り当てが変わらなくなるまで繰り返す。収まれば True。収まらなければ、全部「分からない」にして False"""
        self.pshape = start; self.ret = {}
        for _ in range(40):
            new = {}; self.rargs = {}; mu0, mt0 = self.munit, self.mtext; self.munit = set(); self.mtext = set(); nt = set()
            def rec(f, i, sh):
                ps = self.pnames(f)
                if not ps or i >= len(ps): return
                cur = new.setdefault(f, [None] * len(ps))
                cur[i] = sh if cur[i] is None else self.join(cur[i], sh)
            cur = [None, []]                                        # 今見ている関数と、その仮引数の名前
            def same_param(a, f, i):
                """自分自身への呼びで、同じ位置の仮引数をそのまま(丸ごと渡す `~` 付きでも)渡している: 形の手掛かりにならない"""
                if f != cur[0] or i >= len(cur[1]): return False
                while a[0] in ("block", "lift"): a = a[1]
                return a == ("id", cur[1][i])
            def col(x, env):
                if isinstance(x, list):
                    for y in x: col(y, env)
                    return
                if not (isinstance(x, tuple) and x): return
                if not isinstance(x[0], str):
                    for y in x: col(y, env)
                    return
                if x[0] == "lam": return
                if x[0] == "cases": env = self.case_env(x, env)
                if x[0] == "seq" and len(x[1]) > 2 and x[1][0][0] == "id" and x[1][0][1] not in env and self.rest0(x[1][0][1]) is not None:
                    if all(self.text_lit(a) or (a[0] == "id" and env.get(a[1]) == "W") for a in x[1][1:]): self.rargs.setdefault(x[1][0][1], []).append("T")
                    else: nt.add(x[1][0][1])
                if x[0] == "seq" and len(x[1]) == 2 and x[1][0][0] == "id" and x[1][0][1] not in env and self.rest0(x[1][0][1]) is not None:
                    self.rargs.setdefault(x[1][0][1], []).append(self.rarg(x[1][1], env))      # "N" = 番地でないと字面で分かる数
                if x[0] == "seq" and len(x[1]) >= 2:
                    c = self.callee(x[1][0], env)
                    if c is None and x[1][0][0] == "id" and x[1][0][1] not in env and self.mfn(x[1][0][1]) is not None:
                        c = (x[1][0][1], 0)                    # `名前… [~s]`: 名前の仮引数の形も、呼ぶ所から決める
                        l_ = x[1][-1]
                        if self.shape(l_, env) not in ("T", "C") and not (l_[0] == "id" and env.get(l_[1]) == "W") and not self.nonunit(l_, env, None): self.munit.add(c[0])
                        if self.shape(l_, env) not in ("I", "L"): self.mtext.add(c[0])      # 数・数の器でない物を残りへ渡す呼びがある: 残りの要素は数とは限らない
                    if c is not None and self.spread_n(x[1], env) is None:
                        for j, a in enumerate(x[1][1:]):
                            if not same_param(a, c[0], c[1] + j): rec(c[0], c[1] + j, self.shape(a, env))
                for y in x[1:]:
                    if isinstance(y, (tuple, list)): col(y, env)
            for n in self.nodes:
                if n[0] == "def" and self.fns.get(n[1]) is n[2]:
                    lam = n[2]
                    env = self.fenv(n[1])
                    cur[0] = n[1]; cur[1] = self.pnames(n[1])
                    if env is not None: col(lam[2], env)
                    cur[0] = None; cur[1] = []
                else: col(n[2] if n[0] == "def" else n, {})
            if new == self.pshape and nt == self.nontext and mu0 == self.munit and mt0 == self.mtext: return True
            self.pshape = new; self.ret = {}; self.nontext = nt
        self.pshape = {f: ["U"] * len(self.pnames(f)) for f in self.fns if self.pnames(f)}; self.ret = {}
        self.nontext = {f for f in self.fns if self.rest0(f) is not None}
        self.munit = {f for f in self.fns if self.mfn(f) is not None}; self.mtext = set(self.munit)
        return False

    def text_rows(self, n, depth=0):
        """字面の文字列を 2 つ以上積んだ物(`[`..` , `..`]`)か、それを右辺に持つ、上で定義した名前"""
        if depth > 10: return False
        if n[0] == "block": return self.text_rows(n[1], depth + 1)
        if n[0] == "prod": return len(n[1]) >= 2 and all(self.text_lit(x) for x in n[1])
        return False

    def rows_name(self, n, env):
        return n[0] == "id" and n[1] not in env and self.defs.get(n[1]) is not None and self.text_rows(self.defs[n[1]])

    def lift_shape(self, x, env):
        """`~x` の形: "W" = 丸ごとの値 1 つ(文字列など)、"WR" = 文字列を積んだ物、None = 追えない"""
        if x[0] == "id" and env.get(x[1]) in ("W", "WR"): return env[x[1]]
        if self.text_lit(x): return "W"
        if self.rows_name(x, env): return "WR"
        y = x
        while y[0] == "block": y = y[1]
        if y[0] == "bin" and len(y) == 4 and y[1] == "'" and y[2][0] == "id" and (env.get(y[2][1]) == "WR" or self.rows_name(y[2], env)) and isinstance(y[3], tuple) and y[3][:1] != ("post",) and self.shape(y[3], env) == "I":
            return "W"                                         # 積んだ文字列の 1 行(範囲の外は `!_` で、`~!_` は `!_`: 実引数が消える)
        return None

    def text_lit(self, n):
        return n[0] == "lit" and type(n[1]) is str and n[1] != "" and len(n) == 2

    def is_lift(self, a):
        while a[0] == "block": a = a[1]
        return a[0] == "lift"

    def rarg(self, a, env):
        """`[~s]` へ渡す実引数の形。"N" = 番地でないと分かる数、"L" = 番地の混じらないと分かる数の器、"LA" = 番地が混じるかもしれない器"""
        sh = self.shape(a, env)
        if sh == "I": return "N" if self.plain_num(a) or self.na(a, env) else "I"
        if sh == "L": return "L" if self.na(a, env) else "LA"
        if sh == "N": return "ROWS"                            # 行の器(形の名前 "N" は、ここでは「番地でない数」の印と重なるので別の名前にする)
        if sh in ("W", "WR") and not (a[0] == "id" and env.get(a[1]) in ("W", "WR")): return "U"      # 丸ごと渡す `(~…)`(と、それを右辺に持つ名前)を `[~s]` へ: 前の読みは 1 つの要素として包み、新しい読みはそのまま束ねる(長さが変わる)。受けた丸ごとの値の名前だけを通す
        return sh

    def plain_num(self, n):
        """字面の数で、番地(0x…)でない物(番地は `' k` が記憶を読むので、丸ごとの値にできない)"""
        while n[0] == "block": n = n[1]
        return (n[0] == "lit" and type(n[1]) in (int, float) and len(n) == 2) or n[0] == "input"      # 記憶から読んだ値は Int(番地の型は付かない)

    def device_addr(self, n, depth=0):
        """字面からたどれる装置の番地(標準出力など。記憶ではないので、書いた物を `@` で読み返さない)"""
        import sign_interp as S
        if depth > 10: return False
        if n[0] == "block": return self.device_addr(n[1], depth + 1)
        if n[0] == "id" and self.defs.get(n[1]) is not None: return self.device_addr(self.defs[n[1]], depth + 1)
        if n[0] == "lit" and isinstance(n[1], int) and not isinstance(n[1], bool):
            try: return int(n[1]) == S.UART or S.device_at(int(n[1])) is not None
            except Exception: return False
        return False

    def rmode(self, nm):
        """`[~xs]` 1 つだけの関数の呼ばれ方: "one" = どの呼びも実引数 1 つ、"many" = どの呼びも 2 つ以上、None = 混じる・値として使う"""
        if self.rest0(nm) is None or nm in self.other or not self.calls.get(nm): return None
        ks = self.calls[nm]
        if all(k == 1 for k in ks): return "whole" if self.wbody(self.fns[nm][2], self.rest0(nm)) else "one"
        if nm not in self.nontext and self.wbody(self.fns[nm][2], self.rest0(nm)): return "whole"      # 2 つ以上渡す呼びは、どれも文字列をつなぐ呼び(`println `Hello, ` name`)
        return "many" if all(k >= 2 for k in ks) else None

    def text_arg(self, a, env):
        """文字列をつなぐ呼びの実引数: 字面の文字列(空でない)か、文字列・文字だけを受ける `[~s]` の関数の中の、その s"""
        if self.text_lit(a): return True
        f = env.get(FN)
        return (a[0] == "id" and env.get(a[1]) == "W" and f is not None and self.rest0(f) == a[1]
                and bool(self.rargs.get(f)) and all(x in ("T", "C") for x in self.rargs[f]))

    def wbody(self, body, r, norm=False):
        """本体が名前 r を「丸ごとの値」としてだけ使う: 要素を引く `r ' k`、丸ごと渡す `(~r)`、`[~xs]` の関数へそのまま渡す。
        この使い方なら、実引数 1 つの `[~r]` は書き直さなくても読みで変わらない(前の読みの長さ 1 の器も、新しい読みの値そのものも、同じ要素になる)"""
        ok = [True]
        def go(x, allowed=False):
            if not ok[0]: return
            if isinstance(x, list):
                for y in x: go(y)
                return
            if not (isinstance(x, tuple) and x): return
            if not isinstance(x[0], str):
                for y in x: go(y)
                return
            k = x[0]
            if k == "id":
                if x[1] == r and not allowed: ok[0] = False
                return
            if k == "lam": ok[0] = False; return
            if k == "cases" and any(isinstance(c, tuple) and c[:1] == ("id",) and c[1] == r for c, _ in x[1]): ok[0] = False; return
            if k == "lift" and x[1] == ("id", r): return
            if norm and k == "norm" and x[1] == ("id", r): return      # 長さ(文字列・文字だけを受ける `名前… [~s]` の残り。どちらの読みでも同じ)
            if k == "bin" and len(x) == 4 and x[1] == "'" and x[2] == ("id", r) and not (isinstance(x[3], tuple) and x[3][:1] == ("post",)): return go(x[3])
            if k == "bin" and len(x) == 4 and x[1] == "'" and x[2] == ("id", r) and x[3] == ("post", "~", ("neg", ("lit", 1))): return      # 最後の 1 つ `r ' -1~`(lower が `r ' -1` に書き直す。書き直せない時は、切り出しの所で止まる)
            if k == "seq" and len(x[1]) == 2 and x[1][0][0] == "id" and self.rest0(x[1][0][1]) is not None and x[1][1] == ("id", r): return
            if k == "seq" and len(x[1]) > 2 and x[1][0][0] == "id" and self.rest0(x[1][0][1]) is not None and all(y == ("id", r) or self.text_lit(y) for y in x[1][1:]): return      # 文字列とつないで渡す
            if k == "seq" and len(x[1]) >= 3 and x[1][0][0] == "id" and self.mfn(x[1][0][1]) is not None and x[1][-1] == ("id", r) and len(x[1]) - 1 == len(self.mfn(x[1][0][1])[0]) + 1:
                for y in x[1][1:-1]: go(y)                     # 最後の実引数として、同じ形(名前… + `[~s]`)の関数へそのまま渡す
                return
            for y in x[1:]:
                if isinstance(y, (tuple, list)): go(y)
        go(body)
        return ok[0]

    def renv(self, nm):
        m = self.rmode(nm)
        if m == "whole" and self.rargs.get(nm) and all(x in ("I", "N") for x in self.rargs[nm]) and self.head_only(self.fns[nm][2], self.rest0(nm)):
            m = "one"                                          # どの呼びも数を渡し、本体は頭 `(xs ' 0)` だけを読む(lower の作る形): 頭は数
        return {self.rest0(nm): "W" if m == "whole" else "X1" if m == "one" else "L"}

    def head_only(self, body, r):
        ids = sum(1 for x in self._all(body) if x == ("id", r))
        heads = sum(1 for x in self._all(body) if isinstance(x, tuple) and x[:3] == ("bin", "'", ("id", r)) and len(x) == 4 and x[3] == ("lit", 0))
        return ids == heads and not any(isinstance(x, tuple) and x[:1] == ("cases",) and any(isinstance(q, tuple) and q == ("id", r) for q, _ in x[1]) for x in self._all(body))

    # ---- 値の形
    def join(self, a, b):
        if a == b: return a
        return "E" if {a, b} <= {"I", "C", "E"} else "U"       # 数か文字 1 つ(か `!_`)

    def shape(self, n, env):
        k = n[0]
        if k == "lit":
            v = n[1]
            if type(v).__name__ == "Char": return "C"           # 文字 1 つ
            if isinstance(v, str): return "T"
            if type(v) is float: return "I"               # Float も数(数だけの並びは、括りの中でも行でも前の道が昇格を見る)
            return "I" if _is_num(v) else "U"
        if k == "not" and n[1] == ("hole",): return "I"      # `!_`
        if k == "hole": return "I"                             # 値の所の `_`(穴): 数の所では「無い」と同じく消えるか、相手をそのまま通す
        if k in ("neg", "abs", "bnot", "not"):
            s_ = self.shape(n[1], env); return s_ if s_ in ("I", "D") and k in ("neg", "abs") else "I" if s_ == "I" else "U"
        if k == "norm": return "I"
        if k == "input": return "I" if self.mem_scalar else "U"
        if k == "block": return self.shape(n[1], env)
        if k == "id":
            nm = n[1]
            if nm in env: return env[nm]
            if nm in self.fns: return "F"
            d = self.defs.get(nm)
            if d is None: return "I" if len(nm) >= 2 and set(nm) == {"_"} else "U"      # 定義の無い `__` は `!_`(数の所に書ける「無い」)
            if nm in self.busy: return "U"
            self.busy.add(nm)
            try: return self.shape(d, {})
            finally: self.busy.discard(nm)
        if k == "prod": return "N" if self.rows(n, env) else "L" if self.int_prod(n) else "U"
        if k == "struct": return "S"
        if k == "lift":                                        # 丸ごと渡す `(~s)`・`(~`文字列`)`(字面の文字列は撒かずに 1 つの値として渡る)
            return self.lift_shape(n[1], env) or "U"
        if k == "cmp":
            ss_ = [self.shape(x, env) for x in n[1]]
            return ss_[0] if all(x in ("I", "C", "E") for x in ss_) else "U"
        if k == "bin":
            op = n[1]
            if len(n) != 4: return "U"
            a, b = self.shape(n[2], env), self.shape(n[3], env) if isinstance(n[3], tuple) and n[3][:1] != ("post",) else "U"
            if op == "'":
                if a == "X1": return "I" if n[3] == ("lit", 0) else "U"
                if a == "W" and b in ("I", "E") and n[2][0] == "id" and env.get(FN) in self.fns and self.mfn(env[FN]) is not None and self.mfn(env[FN])[1] == n[2][1] and env[FN] not in self.mtext and n[2][1] not in env.get(LOC, ()):
                    return "I"                                 # 数・数の器だけを受ける `名前… [~v]` の残りの要素: 数(か `!_`)
                if a == "W" and b in ("I", "E") and n[2][0] == "id" and env.get(FN) in self.fns and self.rest0(env[FN]) == n[2][1] and n[2][1] not in env.get(LOC, ()) and self.rargs.get(env[FN]) and all(r in ("L", "N") for r in self.rargs[env[FN]]):
                    return "I"                                 # 数・数の器だけを受ける `[~xs]` の要素: 数(か `!_`)
                if a == "I" and b == "I": return "I"          # 数の要素(`5 ' 0` は 5、範囲の外は `!_`。番地なら記憶の中身): どれも数か `!_`
                if a in ("W", "T") and b in ("I", "E"): return "E"     # 丸ごとの値・文字列の要素: 数か文字(か `!_`)
                if a == "N" and b == "I": return "L"
                if a == "S":                                   # 構造体の欄(名前で引く)
                    st = self.struct_of(n[2], env)
                    if st is not None and n[3][0] == "id" and n[3][1] not in env:
                        for it_ in st[1]:
                            if isinstance(it_, tuple) and len(it_) == 2 and it_[0] == n[3][1]: return self.shape(it_[1], {})
                    return "U"
                if a == "RS" and b == "I": return "I"          # 残りの要素(空なら、どちらの読みでも `!_`)           # 行の器の行(か、範囲の外の `!_`)      # 実引数 1 つの `[~xs]` の xs(前の読みでは長さ 1 の器か `!_`)の頭
                return "I" if a == "L" and b == "I" else "U"
            if op == "&": return b if a in ("I", "L", "T", "C", "E") else "U"
            if op == "|": return self.join(a, b)
            if op == "#": return "I" if a == "I" and (b == "I" or (b in ("C", "E") and self.device_addr(n[2]))) else "U"       # 数を書く `番地 # 値` の答えは番地(数)。文字は装置へだけ
            if op in BITS: return "I" if a in ("I", "C", "E") and b in ("I", "C", "E") else "U"      # 文字が混じっても答えは数か `!_`
            if op in EQ: return a if a in ("I", "D", "L", "T", "N", "C") else "U"
            if op == "-" and b == "C" and a in ("I", "C", "E"): return "I"      # 文字を引くと数(文字 - 文字、数 - 文字。`!_` は `!_`)
            if op in ("+", "-") and a == "I" and b in ("C", "E"): return "I"     # 左が数なら答えは数(数 + 文字 も数)
            if op in ("+", "-") and a == "C" and b == "I": return "E"           # 文字 ± 数は文字(小数・番地・`!_` なら `!_`)
            if op in ("/", "%") and a == "E" and b == "I": return "I"           # 文字の割り算・余りは `!_`
            if op in ("+", "-", "/", "%") and "E" in (a, b) and {a, b} <= {"I", "E", "C"}: return "E"      # `*`・`^` は入れない(文字 * 数 は文字列)
            if op in ("/", "^") and {a, b} <= {"I", "D"}: return "I"
            if op in ARITH and a == "I" and b == "I": return "I"
            if op in ARITH and {a, b} <= {"I", "D"}: return "I"
            return "U"
        if k == "cases":
            env = self.case_env(n, env); r = None
            for c, body in n[1]:
                s = self.shape(body, env); r = s if r is None else self.join(r, s)
            return r or "U"
        if k == "seq":
            items = n[1]
            if len(items) == 1: return self.shape(items[0], env)
            sa = self.sec_app(items, env)
            if sa is not None: return sa
            pa = self.papp(items, env)
            if pa is not None:
                k_, f_ = pa[0], pa[1]
                if k_ == "partial": return "F"
                r_ = self.ret_shape(f_)
                if k_ == "exact": return r_
                return "L" if r_ in ("I", "L") else "U"          # 余った数が答えの後ろに並ぶ
            f = self.clean_app(items, env)
            if f is not None:
                r_ = self.ret_shape(f); k_ = self.spread_n(items, env)
                if k_: return "L" if r_ in ("I", "L") else "U"   # 余った要素が答えの後ろに並ぶ
                return r_
            ss = [self.shape(x, env) for x in items]
            if all(s == "I" for s in ss): return "L"
            if all(s in ("I", "L") for s in ss): return "L"
            return "U"
        return "F" if k == "lam" else "U"

    def simple_fn(self, nm):
        lam = self.fns.get(nm)
        if lam is None: return None
        ps = lam[1] or []
        if not all(isinstance(p, tuple) and p[0] == "name" and len(p) == 3 and p[2] is None for p in ps): return None
        return ps

    def struct_of(self, n, env, depth=0):
        """字面の構造体(か、それを右辺に持つ名前)なら、その節"""
        if depth > 20: return None
        if n[0] == "block": return self.struct_of(n[1], env, depth + 1)
        if n[0] == "struct": return n
        if n[0] == "id" and n[1] not in env and self.defs.get(n[1]) is not None: return self.struct_of(self.defs[n[1]], {}, depth + 1)
        return None

    def sure_struct(self, n, env, at):
        """必ず構造体である項(字面か、上で定義した名前): 括りや行にこれが混じると、どちらの読みでも前の道で並ぶ"""
        if n[0] == "block": return self.sure_struct(n[1], env, at)
        if n[0] == "struct": return True
        return n[0] == "id" and n[1] not in env and at is not None and self.order.get(n[1], 1 << 30) < at and self.defs.get(n[1]) is not None \
            and self.defs[n[1]][0] == "struct"

    def sec_app(self, items, env):
        """頭が演算子の節の呼び。写像 `[+ 1,] xs`(答えは Int の器 "L")と畳み込み `[+] xs`(答えは Int "I")で、
        演算が `+ - * %` かビットの演算、相手が Int、実引数が全部 Int か Int の平らな器の形だけ。ほかは None"""
        h = items[0]
        if h[0] != "sec" or len(h) < 5 or len(items) < 2: return None
        kind, op, operand, comma = h[1], h[2], h[3], h[4]
        if op not in FLAT_OK and op not in BITS: return None
        if not all(self.shape(a, env) in ("I", "L") for a in items[1:]): return None
        if kind in ("right", "left") and comma and operand is not None and self.shape(operand, env) == "I": return "L"
        if kind == "fold" and operand is None and not comma and op in FLAT_OK: return "I"
        return None

    def callee(self, n, env, depth=0):
        """呼びの頭になれる物: 名前だけの仮引数の関数 f と、もう渡した数 b。関数の名前・その別名の定義・部分適用(`add 1`)・それを括った物"""
        if depth > 20: return None
        k = n[0]
        if k == "block": return self.callee(n[1], env, depth + 1)
        if k == "id":
            if n[1] in env: return None
            if n[1] in self.fns: return (n[1], 0) if self.simple_fn(n[1]) is not None else None
            d = self.defs.get(n[1])
            return self.callee(d, {}, depth + 1) if d is not None else None
        if k == "seq" and len(n[1]) >= 2:
            pa = self.papp(n[1], env, depth + 1)
            if pa is not None and pa[0] == "partial": return (pa[1], pa[2])
        return None

    def papp(self, items, env, depth=0):
        """頭が callee で、実引数が全部数の呼び。("exact" | "partial" | "surplus", 関数の名前, 渡し終えた数)。
        関数の名前そのものが頭で数がちょうどの呼びは clean_app が見る(None を返す)"""
        if len(items) < 2: return None
        c = self.callee(items[0], env, depth)
        if c is None: return None
        f, b = c; p = len(self.simple_fn(f)); n = b + len(items) - 1
        if not all(self.shape(a, env) in ("I", "C", "E") or (self.shape(a, env) in ("W", "WR") and self.is_lift(a)) for a in items[1:]): return None
        if n == p and b == 0 and items[0][0] == "id" and items[0][1] in self.fns: return None
        return ("exact" if n == p else "partial" if n < p else "surplus", f, n)

    def clean_app(self, items, env):
        """頭が名前の付いた関数(仮引数は名前だけ)で、実引数の数が仮引数と同じ、実引数が全部数の呼び。関数の名前を返す"""
        h = items[0]
        if not (h[0] == "id" and h[1] not in env and h[1] in self.fns): return None
        if self.dfn(h[1]) is not None:                         # `[x ~xs]`: 数を並べて渡すか、数の器(か別の残り)を 1 つ渡す
            ss = [self.shape(a, env) for a in items[1:]]
            return h[1] if all(x == "I" for x in ss) or (len(ss) == 1 and ss[0] in ("L", "RS")) else None
        if self.rest0(h[1]) is not None:
            m = self.rmode(h[1])
            if m == "one": return h[1] if self.shape(items[1], env) == "I" else None      # 実引数 1 つ: lower が本体の xs を `(xs ' 0)` に書き直した形だけ(walk が見る)
            if m == "whole" and len(items) > 2: return h[1] if all(self.text_arg(a, env) for a in items[1:]) else None      # 文字列を並べて渡す: どちらの読みでも、つないだ 1 つの文字列を受ける
            if m == "whole": return h[1] if self.shape(items[1], env) in ("I", "C", "T", "L", "W") else None      # 丸ごとの値としてだけ使う本体: 数・文字・文字列・数の器を 1 つ
            if m != "many": return None
            # 字面の Int を 2 つ以上渡す呼びは、どちらの読みでも xs がその器(`!_` の実引数は消えて数が変わるので、字面の Int だけ)
            return h[1] if all(a[0] == "lit" and type(a[1]) is int and len(a) == 2 for a in items[1:]) else None
        if self.mfn(h[1]) is not None:                         # `名前… [~s]`: 名前へ数、残りへ文字列・文字(か、受けた丸ごとの値)を 1 つ
            if not self.mwhole(h[1]) or len(items) - 1 != len(self.mfn(h[1])[0]) + 1: return None
            if not all(self.shape(a, env) in ("I", "C", "E") or (self.shape(a, env) in ("W", "WR") and self.is_lift(a)) for a in items[1:-1]): return None
            l_ = items[-1]
            if self.shape(l_, env) in ("T", "C") or (l_[0] == "id" and env.get(l_[1]) == "W"): return h[1]
            return h[1] if self.shape(l_, env) in ("I", "E", "L") and self.na(l_, env) else None      # 数・文字 1 つか、数の平らな器 1 つ(番地でなく、番地は、新しい読みで残りがその番地そのものになる。`!_` かもしれない時は、本体で残りの長さを `||e|| = k :` の形でしか見られない)
        ps = self.simple_fn(h[1])
        if ps is None: return None
        if self.spread_n(items, env) is not None: return h[1]
        if len(items) - 1 != len(ps): return None
        if not all(self.shape(a, env) in ("I", "C", "E") or (self.shape(a, env) in ("W", "WR") and self.is_lift(a)) for a in items[1:]): return None
        return h[1]

    def spread_n(self, items, env):
        """名前だけの仮引数 p 個の関数へ、長さ n(字面から分かる。n >= p)の Int の器を 1 つ渡す呼び: 前から p 個が仮引数に入り、残りの n - p 個は答えの後ろに並ぶ。n - p を返す"""
        h = items[0]
        if not (h[0] == "id" and h[1] not in env and h[1] in self.fns) or len(items) != 2: return None
        ps = self.simple_fn(h[1]); n = self.slen(items[1], env)
        if ps is None or n is None or n < len(ps) or len(ps) < 1: return None
        return n - len(ps)

    def ret_shape(self, nm):
        if nm in self.ret: return self.ret[nm]
        self.ret[nm] = "I"                                   # 再帰の途中は数と見て、終わりに確かめる(違えば U)
        lam = self.fns[nm]
        env = self.fenv(nm)
        if env is None: self.ret[nm] = "U"; return "U"
        s = self.shape(lam[2], env)
        self.ret[nm] = s
        if s != "I": s2 = self.shape(lam[2], env); self.ret[nm] = s if s2 == s else "U"
        return self.ret[nm]

    def case_env(self, n, env):
        loc = [c[1] for c, _ in n[1] if isinstance(c, tuple) and c[:1] == ("id",)]      # `y : 式` は関数の中の定義かもしれない
        if not loc: return env
        env = dict(env)
        for nm in loc: env[nm] = "U"
        env[LOC] = frozenset(loc) | env.get(LOC, frozenset())
        return env

    def slen(self, n, env):
        """字面から長さの分かる、数の平らな器の長さ(分からなければ None)"""
        k = n[0]
        if k == "block": return self.slen(n[1], env)
        if k == "seq":
            return len(n[1]) if len(n[1]) >= 2 and all(x[0] == "lit" and type(x[1]) is int for x in n[1]) else None
        if k == "id" and n[1] not in env and self.defs.get(n[1]) is not None and n[1] not in self.busy:
            self.busy.add(n[1])
            try: return self.slen(self.defs[n[1]], {})
            finally: self.busy.discard(n[1])
        return None

    def int_prod(self, n):
        return n[0] == "prod" and len(n[1]) >= 2 and all(y[0] == "lit" and type(y[1]) is int and len(y) == 2 for y in n[1])

    def rows(self, n, env):
        """積 `,` の辺が全部、字面から長さの分かる Int の器(長さ 2 以上): 行の器(入れ子)。lower が要素の席 `[[1 2] [3 4]]`・`[xs ys]` をこの形にする"""
        return n[0] == "prod" and len(n[1]) >= 2 and all(self.slen(x, env) is not None for x in n[1])

    def slice_same(self, a, key, env):
        """`a ' k~` が、どちらの読みでも同じ答えになる形: 長さ n の分かる器と字面の k(0 以上)で、残りが 1 つでない(2 つ以上は同じ器、0 以下はどちらも `!_`)"""
        if not (key[0] == "lit" and type(key[1]) is int and key[1] >= 0): return False
        n = self.slen(a, env)
        return n is not None and n - key[1] != 1

    def rest0(self, nm):
        """仮引数が位置 0 の残り `[~xs]` 1 つだけの関数なら、残りの名前"""
        lam = self.fns.get(nm)
        if lam is None: return None
        ps = lam[1] or []
        if len(ps) == 1 and isinstance(ps[0], tuple) and ps[0][:1] == ("destr",) and len(ps[0]) == 5 and not ps[0][1] and ps[0][2] and not ps[0][3] and not ps[0][4]: return ps[0][2]
        return None

    def pnames(self, nm):
        if self.mfn(nm) is not None: return self.mfn(nm)[0]
        ps = self.simple_fn(nm)
        return [q[1] for q in self.fns[nm][1]] if ps is not None else []

    def na(self, x, env, depth=0):
        """番地でないと分かる値か(数・文字・文字列・`!_`、それらだけの器)。番地は `' k` が記憶を読むので、丸ごとの値にできない"""
        if depth > 30 or not isinstance(x, tuple) or not x: return False
        k = x[0]
        if k in ("block", "lift", "neg", "abs", "not", "bnot"): return self.na(x[1], env, depth + 1)
        if k == "lit": return len(x) == 2 and type(x[1]) in (int, float, str)
        if k in ("input", "hole", "norm"): return True
        if k == "id":
            nm = x[1]; f = env.get(FN)
            if env.get(nm) == "W": return True                 # 丸ごとの値(文字列・文字・番地でない数とその器だけを受ける。番地かもしれない値を渡す呼びがあれば、プログラムごと通さない)
            if nm in env:
                return f is not None and nm not in env.get(LOC, ()) and nm in self.pnames(f) and (f, self.pnames(f).index(nm)) in self.napar
            if nm in self.fns: return False
            d = self.defs.get(nm)
            if d is None: return len(nm) >= 2 and set(nm) == {"_"}
            return self.na(d, {}, depth + 1)
        if k == "cmp": return all(self.na(y, env, depth + 1) for y in x[1])
        if k == "bin" and len(x) == 4:
            if x[1] == "#": return False
            if x[1] == "'": return self.na(x[2], env, depth + 1)          # 番地でない器・文字列の要素
            return self.na(x[2], env, depth + 1) and isinstance(x[3], tuple) and self.na(x[3], env, depth + 1)
        if k == "cases":
            env = self.case_env(x, env)
            return all(self.na(b, env, depth + 1) for _, b in x[1])
        if k == "seq":
            h = x[1][0]
            if h[0] == "id" and h[1] not in env and h[1] in self.fns:
                return self.clean_app(x[1], env) == h[1] and self.ret_na(h[1])
            return all(self.na(y, env, depth + 1) for y in x[1])
        return False

    def ret_na(self, nm):
        if nm in self.retna: return self.retna[nm]
        env = self.fenv(nm) if (self.simple_fn(nm) is not None or self.mfn(nm) is not None) else None
        if env is None: self.retna[nm] = False; return False
        self.retna[nm] = True                                  # 再帰の途中は仮に「番地でない」(答えは必ずどこかの底の枝から来る)
        r = self.na(self.fns[nm][2], env)
        self.retna[nm] = r
        return r

    def infer_na(self):
        """番地でないと分かる仮引数の集まり napar を決める。全部そうだと置いて、番地かもしれない値を渡す呼びのある仮引数を外していく"""
        self.napar = {(f, i) for f in self.fns if f not in self.other for i in range(len(self.pnames(f)))}
        for _ in range(40):
            self.retna = {}; drop = set()
            def col(x, env):
                if isinstance(x, list):
                    for y in x: col(y, env)
                    return
                if not (isinstance(x, tuple) and x): return
                if not isinstance(x[0], str):
                    for y in x: col(y, env)
                    return
                if x[0] == "lam": env = {}
                if x[0] == "cases": env = self.case_env(x, env)
                if x[0] == "seq" and len(x[1]) >= 2:
                    c = self.callee(x[1][0], env)
                    if c is None and x[1][0][0] == "id" and x[1][0][1] not in env and self.mfn(x[1][0][1]) is not None: c = (x[1][0][1], 0)
                    if c is not None:
                        n_ = len(self.pnames(c[0]))
                        if self.spread_n(x[1], env) is not None: drop.update((c[0], i) for i in range(n_))
                        else:
                            for j, a in enumerate(x[1][1:]):
                                if c[1] + j < n_ and not self.na(a, env): drop.add((c[0], c[1] + j))
                for y in x[1:]:
                    if isinstance(y, (tuple, list)): col(y, env)
            for n in self.nodes:
                if n[0] == "def" and self.fns.get(n[1]) is n[2]:
                    env = self.fenv(n[1])
                    col(n[2][2], env if env is not None else {})
                else: col(n[2] if n[0] == "def" else n, {})
            new = self.napar - drop
            if new == self.napar: self.retna = {}; return
            self.napar = new
        self.napar = set(); self.retna = {}

    def mfn(self, nm):
        """仮引数が「名前 1 つ以上 + 最後に残りだけの口 `[~s]`」の関数(`putstr : base i [~s]`)なら (名前の並び, 残りの名前)"""
        lam = self.fns.get(nm)
        if lam is None: return None
        ps = lam[1] or []
        if len(ps) < 2 or not all(isinstance(p, tuple) and p[0] == "name" and len(p) == 3 and p[2] is None for p in ps[:-1]): return None
        d = ps[-1]
        if isinstance(d, tuple) and d[:1] == ("destr",) and len(d) == 5 and not d[1] and isinstance(d[2], str) and not d[3] and not d[4]: return [p[1] for p in ps[:-1]], d[2]
        return None

    def mwhole(self, nm):
        """mfn の関数で、どの呼びも実引数がちょうど(名前の数 + 1)、本体は残りを丸ごとの値としてだけ使う"""
        m = self.mfn(nm)
        if m is None or nm in self.other or not self.calls.get(nm): return False
        return all(k == len(m[0]) + 1 for k in self.calls[nm]) and self.wbody(self.fns[nm][2], m[1], norm=True)

    def menv(self, nm):
        names, rest = self.mfn(nm)
        sh = self.pshape.get(nm)
        env = {q: ((sh[i] or "I") if sh else "I") for i, q in enumerate(names)}; env[rest] = "W" if self.mwhole(nm) else "U"
        return env

    def fenv(self, nm):
        """関数の本体を見る時の、仮引数の形(形の追えない仮引数の関数は None)"""
        e = self.denv(nm) if self.dfn(nm) is not None else self.renv(nm) if self.rest0(nm) is not None else self.menv(nm) if self.mfn(nm) is not None else self.penv(nm) if self.simple_fn(nm) is not None else None
        if e is not None: e = dict(e); e[FN] = nm                  # どの関数の本体か(番地でないと分かる仮引数を引くため。名前とぶつからない鍵)
        return e

    def dfn(self, nm):
        """仮引数が `[x … ~xs]`(名前 1 つ以上と残り)1 つだけの関数なら (名前の並び, 残りの名前)"""
        lam = self.fns.get(nm)
        if lam is None: return None
        ps = lam[1] or []
        if len(ps) == 1 and isinstance(ps[0], tuple) and ps[0][:1] == ("destr",) and len(ps[0]) == 5 and ps[0][1] and all(isinstance(q, str) for q in ps[0][1]) \
                and isinstance(ps[0][2], str) and not ps[0][3] and not ps[0][4]: return list(ps[0][1]), ps[0][2]
        return None

    def denv(self, nm):
        names, rest = self.dfn(nm)
        env = {q: "I" for q in names}; env[rest] = "RS"       # RS: 位置 > 0 の残り。数の器か、空(前の読みは `!_`、新しい読みは空の器)
        return env

    def nonunit(self, n, env, at):
        """必ず `!_` でない物(数の字面・数の字面の器・文字列の字面・それを右辺に持つ、上で定義した名前)"""
        k = n[0]
        if k == "id" and n[1] in env and n[1] in self.nparams and env[n[1]] in ("I", "C", "W", "WR", "E"): return True
        if k == "lit": return _is_num(n[1]) or (isinstance(n[1], str) and n[1] != "")
        if k == "block": return self.nonunit(n[1], env, at)
        if k == "prod": return self.rows(n, env)
        if k == "seq": return len(n[1]) >= 1 and all(x[0] == "lit" and _is_num(x[1]) for x in n[1])
        if k == "id" and n[1] not in env and self.defs.get(n[1]) is not None and at is not None and self.order.get(n[1], 1 << 30) < at:
            return self.nonunit(self.defs[n[1]], {}, self.order[n[1]])
        if k == "id" and n[1] not in env and self.defs.get(n[1]) is not None and self.order.get(n[1], 1 << 30) < self.quiet_end():
            return self.nonunit(self.defs[n[1]], {}, self.order[n[1]])      # 関数の中から: どの関数が動くよりも前に定義が済んでいる名前
        return False

    def quiet_end(self):
        """頭から続く「静かな行」の終わりの位置。静かな行 = 関数の定義か、関数を呼ばず記憶にも触れない式の定義。
        ここまでに定義した名前は、どの関数の本体が動く時にも、もう定義が済んでいる"""
        if getattr(self, "_qe", None) is not None: return self._qe
        e = 0
        for n in self.nodes:
            if n[0] != "def": break
            if not (n[1] in self.fns and self.fns[n[1]] is n[2]):
                if any(isinstance(x, tuple) and x and (x[0] in ("input", "lam", "sec", "hole", "post", "lift") or (x[0] == "bin" and len(x) > 1 and x[1] == "#") or (x[0] == "id" and x[1] in self.fns)) for x in self._all(n[2])): break
            e += 1
        self._qe = e; return e

    # ---- 木を歩く
    def run(self):
        self.infer_all()
        if not self.mem_ok():                                  # 数でないかもしれない物を記憶へ書く所がある: 読んだ値は形の分からない物として、決め直す
            self.mem_scalar = False; self.ret = {}; self.pshape = {}; self.infer_all()
        for i, n in enumerate(self.nodes):
            if n[0] == "def":
                if n[1] in self.fns and self.fns[n[1]] is n[2]: self.walk_fn(n[2], i)
                elif isinstance(n[2], tuple) and n[2][:1] == ("lam",): raise Sens("同じ名前の関数の定義が 2 つあります")
                elif self.text_rows(n[2]) and self.defs.get(n[1]) is n[2]: pass      # 名前の右辺の、文字列を積んだ物(使う所は `(~名前)` だけを通す。walk の id)
                else: self.walk(n[2], {}, i, top=True)
            else: self.walk(n, {}, i, top=True)

    def mem_ok(self):
        """記憶へ書く値が全部数か。「読んだ値は数」と仮に置いて、書く値を(関数の中は仮引数の形で)見る。
        全部数なら仮定は正しい(最初に数でない物を書く所は、その前に数でない物を読んでいなければならないが、書くまでは記憶に数しか無い)"""
        def go(x, env):
            if isinstance(x, list): return all(go(y, env) for y in x)
            if not (isinstance(x, tuple) and x): return True
            if not isinstance(x[0], str): return all(go(y, env) for y in x)
            k = x[0]
            if k == "lam":
                env = dict(env)
                for p_ in self._all(x[1] or []):
                    if isinstance(p_, tuple) and len(p_) >= 2 and isinstance(p_[1], str): env[p_[1]] = "U"
                    if isinstance(p_, tuple) and p_[:1] == ("destr",) and len(p_) > 2 and isinstance(p_[2], str): env[p_[2]] = "U"
            if k == "cases": env = self.case_env(x, env)
            if k == "bin" and len(x) == 4 and x[1] == "#" and not self.device_addr(x[2]):
                try: ok_ = isinstance(x[3], tuple) and self.shape(x[3], env) == "I"
                except RecursionError: ok_ = False
                if not ok_: return False
            return all(go(y, env) for y in x[1:] if isinstance(y, (tuple, list)))
        for n in self.nodes:
            if n[0] == "def" and n[1] in self.fns and self.fns[n[1]] is n[2]:
                nm = n[1]; lam = n[2]
                env = self.fenv(nm)
                if env is None:
                    if not go(lam, {}): return False
                elif not go(lam[2], env): return False
            elif not go(n, {}): return False
        return True

    def shape0(self, n):
        try: return self.shape(n, {})
        except RecursionError: return "U"

    def _all(self, x):
        st = [x]
        while st:
            y = st.pop()
            if isinstance(y, (tuple, list)):
                yield y
                st.extend(z for z in y if isinstance(z, (tuple, list)))

    def len_eq(self, c, env):
        while isinstance(c, tuple) and c[:1] == ("block",): c = c[1]
        return (isinstance(c, tuple) and c[:1] == ("cmp",) and len(c[1]) == 2 and c[2] == ["="] and c[1][0][:1] == ("norm",) and c[1][0][1][:1] == ("id",)
                and env.get(c[1][0][1][1]) == "W" and c[1][1][:1] == ("lit",) and type(c[1][1][1]) is int and len(c[1][1]) == 2 and c[1][1][1] >= 1)

    def walk_fn(self, lam, at):
        ps = lam[1] or []
        if len(ps) == 1 and isinstance(ps[0], tuple) and ps[0][:1] == ("destr",) and len(ps[0]) == 5 and not ps[0][1] and ps[0][2] and not ps[0][3] and not ps[0][4]:
            nm_ = next((k for k, v in self.fns.items() if v is lam), None)
            return self.walk(lam[2], self.fenv(nm_) if nm_ else {ps[0][2]: "U"}, at)         # `[~xs]`: xs は、2 つ以上の呼びなら数の器、1 つの呼びなら `(xs ' 0)` でだけ読める物
        nm_ = next((k for k, v in self.fns.items() if v is lam), None)
        if nm_ and self.dfn(nm_) is not None: return self.walk(lam[2], self.fenv(nm_), at)
        if nm_ and self.mfn(nm_) is not None and self.mwhole(nm_):      # `名前… [~s]`: s は丸ごとの値(文字列か文字)。呼ばれた時は必ずある
            self.nparams = set(self.mfn(nm_)[0]) | (set() if nm_ in self.munit else {self.mfn(nm_)[1]})      # 残りは、`!_` を渡す呼びがありうるなら「必ずある」とは言えない
            try: return self.walk(lam[2], self.fenv(nm_), at)
            finally: self.nparams = set()      # `[x ~xs]`: xs は、要素を引く・同じ形の関数へ渡す所でだけ読める(walk の id)
        for p in ps:
            if isinstance(p, tuple) and p[:1] == ("destr",):
                if p[2]: raise Sens("残りを受ける口 `[… ~%s]` があります(D)" % p[2])
                raise Sens("括りの口のある関数は、まだ形を追っていません")
            if not (isinstance(p, tuple) and p[0] == "name" and len(p) == 3 and p[2] is None): raise Sens("名前だけでない仮引数は、まだ形を追っていません")
        self.nparams = {p[1] for p in ps}
        try: self.walk(lam[2], self.fenv(nm_) if nm_ else {p[1]: "I" for p in ps}, at)
        finally: self.nparams = set()           # 仮引数は数: 関数の名前は、数だけを過不足なく渡す呼びの頭にしか書けない(下の id の検査)

    def walk(self, n, env, at, top=False, head=False):
        if not (isinstance(n, tuple) and n and isinstance(n[0], str)): raise Sens("まだ見ていない形があります")
        k = n[0]
        if k == "not" and n[1] == ("hole",): return          # `!_`
        if k == "hole": return
        if k not in KNOWN: raise Sens("まだ見ていない形 `%s` があります" % k)
        if k == "lit": return
        if k == "id":
            if self.rows_name(n, env): raise Sens("積んだ文字列の名前 `%s` を、丸ごと渡す `(~%s)` 以外で使っています" % (n[1], n[1]))
            if n[1] not in env and n[1] in self.fns and not head and not top: raise Sens("関数 `%s` を値として使っています(呼びの頭以外)" % n[1])
            if env.get(n[1]) == "RS": raise Sens("残り `~%s` を、要素の取り出し・同じ形の関数へ渡す所以外で使っています(空の残りは、前の読みで `!_`、新しい読みで空の器。D)" % n[1])
            if env.get(n[1]) == "WR": raise Sens("積んだ文字列 `%s` を、行を引いて渡す `(~(%s ' k))`・丸ごと渡す `(~%s)` 以外で使っています" % (n[1], n[1], n[1]))
            if env.get(n[1]) == "W": raise Sens("丸ごとの値 `%s` を、要素の取り出し・丸ごと渡す `(~%s)` 以外で使っています(D)" % (n[1], n[1]))
            if env.get(n[1]) == "X1": raise Sens("実引数 1 つで呼ぶ `[~%s]` の残りを、頭の取り出し以外で使っています(D)" % n[1])
            return
        if k == "lam": raise Sens("名前の付かない関数・関数の中の関数は、まだ形を追っていません")
        if k in ("post", "destr", "def", "name"): raise Sens("まだ見ていない所に `%s` があります" % k)
        if k == "sec": raise Sens("演算子の節を、呼びの頭以外で使っています")
        if k == "lift":
            if self.lift_shape(n[1], env) is not None:
                y_ = n[1]
                while y_[0] == "block": y_ = y_[1]
                if y_[0] == "bin": self.walk(y_[3], env, at)
                return
            raise Sens("丸ごと渡す `~` を、丸ごとの値の名前以外に付けています")
        if k == "struct":
            for it in n[1]:
                if not (isinstance(it, tuple) and len(it) == 2 and isinstance(it[0], str)): raise Sens("構造体の欄が、名前と値の形ではありません")
                self.walk(it[1], env, at)
            return
        if k in ("neg", "abs", "bnot", "not"): return self.walk(n[1], env, at)
        if k == "input": return self.walk(n[1], env, at)
        if k == "norm":
            if n[1][0] == "id" and env.get(n[1][1]) in ("W", "WR") and n[1][1] in self.nparams: return      # 丸ごとの値の長さ(名前の仮引数は `!_` にならない)
            if not self.nonunit(n[1], env, at if not env else None): raise Sens("`!_` かもしれない物の長さ `||…||` があります(F)")
            return self.walk(n[1], env, at)
        if k == "prod":
            if self.int_prod(n): return                    # 数の字面だけを積んだ `10 , 20`: 平らな数の器(どちらの読みでも)
            if not self.rows(n, env): raise Sens("積 `,` は、辺が全部長さの分かる Int の器の形だけを追っています")
            for x in n[1]: self.walk(x, env, at)
            return
        if k == "cmp":
            for x in n[1]: self.walk(x, env, at)
            return
        if k == "cases":
            for c, _ in n[1]:
                if isinstance(c, tuple) and c[:1] == ("id",) and env.get(c[1]) in ("RS", "X1"): raise Sens("残り `~%s` を枝の条件にしています(D)" % c[1])
            env = self.case_env(n, env)
            for c, body in n[1]:
                if self.len_eq(c, env): pass                   # `||e|| = 1 :`(無いかもしれない残りの長さ。無い時、前の読みは 0、新しい読みは `!_` で、どちらもこの枝に入らない)
                elif c is not None and not (isinstance(c, tuple) and c[:1] == ("id",)): self.walk(c, env, at)
                self.walk(body, env, at)
            return
        if k == "bin":
            if len(n) != 4: raise Sens("まだ見ていない形の演算があります")
            op, a, b = n[1], n[2], n[3]
            if op == "'" and isinstance(b, tuple) and b[:2] == ("post", "~"):
                if self.shape(a, env) != "T" and not self.slice_same(a, b[2], env): raise Sens("後置 `~` の鍵の切り出しがあります(C)")
                self.walk(a, env, at); return self.walk(b[2], env, at)
            if op == "'" and a[0] == "id" and env.get(a[1]) == "X1" and b == ("lit", 0): return      # lower が作る形 `(xs ' 0)`
            if op == "'" and a[0] == "id" and env.get(a[1]) == "W" and not (isinstance(b, tuple) and b[:1] == ("post",)):
                if self.shape(b, env) not in ("I", "E"): raise Sens("丸ごとの値の要素を、数でない鍵で引いています")
                return self.walk(b, env, at)
            if op == "'" and a[0] == "id" and env.get(a[1]) == "RS" and not (isinstance(b, tuple) and b[:1] == ("post",)) and self.shape(b, env) == "I":
                return self.walk(b, env, at)                    # 残りの要素 `xs ' k`
            if op == "&" and a[0] == "id" and b == ("norm", a) and self.shape(a, env) == "I": return      # lower が作る形 `x & ||x||`(数の長さ。`!_` なら `!_`)
            if op == "&" and a[0] == "block" and b == ("norm", a[1]) and self.shape(a, env) == "I": return self.walk(a[1], env, at)      # lower が作る形 `(式) & ||式||`
            self.walk(a, env, at); self.walk(b, env, at)
            if op in ("'", "&", "|", "#") or op in EQ: return
            if op in BITS:
                if self.shape(a, env) in ("I", "C", "E") and self.shape(b, env) in ("I", "C", "E"): return
                raise Sens("Int でない物へのビットの演算 `%s` があります" % op)
            if op not in ARITH: raise Sens("演算 `%s` は、まだ形を追っていません" % op)
            sa, sb = self.shape(a, env), self.shape(b, env)
            if {sa, sb} <= {"I", "D"}: return
            if op in ("+", "-") and {sa, sb} == {"I", "C"}: return
            if op in ("+", "-", "/", "%") and "E" in (sa, sb) and {sa, sb} <= {"I", "E", "C"}: return
            if op == "-" and sb == "C" and sa in ("I", "C"): return
            if op in FLAT_OK and {sa, sb} <= {"I", "L"}: return
            raise Sens("数でない物への演算 `%s` があります(入れ子の器を作るかもしれない。E)" % op)
        if k == "block":
            inner = n[1]
            if inner[0] == "block":
                if self.shape(inner, env) not in ("I", "T"): raise Sens("括りの中の単独の括りがあります(B)")
                return self.walk(inner, env, at)
            if inner[0] == "seq" and len(inner[1]) >= 2: return self.walk_seq(inner, env, at, seat=True)
            return self.walk(inner, env, at)
        if k == "seq": return self.walk_seq(n, env, at, seat=False)
        raise Sens("まだ見ていない形 `%s` があります" % k)

    def walk_head(self, h, env, at):
        """呼びの頭の部分適用(`(add 1)`)の中を歩く"""
        while h[0] == "block": h = h[1]
        if h[0] == "seq": return self.walk_seq(h, env, at, seat=False)

    def walk_seq(self, n, env, at, seat):
        items = n[1]
        if len(items) == 1: return self.walk(items[0], env, at)
        h = items[0]
        if h[0] == "sec":
            if self.sec_app(items, env) is None: raise Sens("演算子の節の呼びが、数と数の器へ当てる写像・畳み込みの形ではありません")
            if h[3] is not None: self.walk(h[3], env, at)
            for a in items[1:]: self.walk(a, env, at)
            return
        pa = self.papp(items, env)
        if pa is not None:                                          # 部分適用・その続き・数の余る呼び
            if pa[0] == "surplus" and self.ret_shape(pa[1]) not in ("I", "L"): raise Sens("余った実引数が、形の分からない答えの後ろに並びます(E)")
            if not (h[0] == "id" and h[1] not in env and (h[1] in self.fns or self.defs.get(h[1]) is not None)): self.walk_head(h, env, at)
            for a in items[1:]: self.walk(a, env, at)
            return
        if h[0] == "id" and h[1] not in env and h[1] in self.fns:
            if self.clean_app(items, env) is None: raise Sens("関数 `%s` の呼びが、数だけを過不足なく渡す形ではありません(器を渡す・余る・足りない。E)" % h[1])
            if self.spread_n(items, env) and self.ret_shape(h[1]) not in ("I", "L"): raise Sens("器を渡して余った要素が、形の分からない答えの後ろに並びます(E)")
            for a in items[1:]:
                if a[0] == "id" and env.get(a[1]) == "RS" and self.dfn(h[1]) is not None: continue      # 残りを、同じ形の関数へそのまま渡す
                if a[0] == "id" and env.get(a[1]) == "W" and (self.rmode(h[1]) == "whole" or (self.mfn(h[1]) is not None and a is items[-1])): continue      # 丸ごとの値を、`[~xs]` の関数へそのまま渡す
                self.walk(a, env, at)
            return
        for x in items: self.walk(x, env, at)
        if any(self.sure_struct(x, env, at) for x in items): return      # 構造体の混じる並びは、括りの中でも行でも前の読みのまま
        ss = [self.shape(x, env) for x in items]
        old_path = any(x[0] == "input" for x in items)            # 括りの中でも、番地の読みの混じる並びは前の読みのまま
        if seat and not old_path:
            if not all(s == "I" for s in ss): raise Sens("括りの中に、数でないかもしれない項が並んでいます(要素の席。A)")
            return
        if not all(s in ("I", "L", "T", "C", "E") for s in ss): raise Sens("行に、形の分からない項が並んでいます(入れ子の器かもしれない。E)")


FN, LOC = "\0fn", "\0loc"


class Flagged(list):
    """書き直しの途中で「読みで変わりうる」と分かった木(中身は元の木のまま。sensitive がこの印を見て理由を返す)"""
    def __init__(self, nodes, sens): list.__init__(self, nodes); self.sens = sens


def lower(nodes):
    """lower_ を、落ちない形で呼ぶ(追えない木は書き直さずに返す。後の sensitive が「変わりうる」と答える)"""
    try: return lower_(nodes)
    except RecursionError: return nodes
    except Exception: return nodes


def lower_(nodes):
    """新しい読みの形のうち、前の読みで同じ意味に書ける物を書き直した木を返す(書き直しが無ければ同じ木)。
    書き直した木を前の読みで読んだ答え = 元の木を新しい読みで読んだ答え、になる物だけ:
      1 長さ n の分かる器の `xs ' k~` で残りが 1 つ      → `xs ' k`(新しい読みは要素自身)
      2 数の名前の `x ' 0~`                              → `x`
      3 `[~xs]` 1 つだけの関数で、どの呼びも実引数 1 つ  → 本体の `xs` を `(xs ' 0)` に(新しい読みは単独の実引数をそれ自身で束縛。前の読みの xs は長さ 1 の器か `!_`)
      4 数の名前の長さ `||x||`                           → `x & ||x||`(新しい読みは `!_` の長さが `!_`)
      5 括りの中に長さの分かる Int の器が並ぶ `[[1 2] [3 4]]`・`[xs ys]` → 積 `[[1 2] , [3 4]]`(新しい読みは器を 1 つの要素に持つ行の器)
    書き直した後の木に sensitive を当てて None なら、その木を前の読みのコンパイラへ渡せる"""
    try: c = Check(nodes); c.infer_all()
    except Exception: return nodes
    one = {nm for nm in c.fns if c.rmode(nm) == "one" and c.rargs.get(nm) and all(x in ("I", "N") for x in c.rargs[nm])}      # 実引数が全部数の時だけ(文字列は `[~xs]` でも文字列のままなので、書き直すと意味が変わる)
    def same(x, ys):                                          # 子が 1 つも変わらなければ元の節そのもの(節に付いた印は節の同一性で引かれる)
        return x if len(ys) == len(x) and all(a is b for a, b in zip(x, ys)) else None
    def flat_prod(a, env):                                    # 数の字面だけを積んだ `[10 , 20]`: 長さ(それ以外は None)
        while a[0] == "block": a = a[1]
        return len(a[1]) if a[0] == "prod" and len(a[1]) >= 2 and all(y[0] == "lit" and type(y[1]) is int and len(y) == 2 for y in a[1]) else None
    def pure(a):                                              # 書き込みも関数の定義も無い式(2 度評価しても同じ)
        return not any(isinstance(y, tuple) and y and ((y[0] == "bin" and len(y) > 1 and y[1] == "#") or y[0] in ("lam", "output", "hole")) for y in c._all(a))      # 穴 `_` のある式は関数(節)を作る
    def numlike(a, env):                                      # 数(か `!_`)か、数の平らな器と分かる物
        if c.shape(a, env) == "I": return True
        if c.shape(a, env) == "L":                             # 平らと字面で分かる物だけ(入れ子の器を括った `[[1 2] [3 4]]` も形は L だが、新しい読みでは行の器)
            b = a
            while b[0] == "block": b = b[1]
            if c.slen(a, env) is not None or (b[0] == "seq" and len(b[1]) >= 2 and all(c.shape(y, env) == "I" for y in b[1])): return True
            return False
        f = env.get(FN)
        return (a[0] == "id" and env.get(a[1]) == "W" and f is not None and c.rest0(f) == a[1] and a[1] not in env.get(LOC, ())
                and bool(c.rargs.get(f)) and all(r in ("L", "N") for r in c.rargs[f]))      # 数・数の器だけを受ける `[~xs]`
    def rw(x, env):
        if isinstance(x, list):
            ys = [rw(y, env) for y in x]; return x if same(x, ys) is not None else ys
        if not (isinstance(x, tuple) and x and isinstance(x[0], str)):
            if not isinstance(x, tuple): return x
            ys = tuple(rw(y, env) for y in x); return x if same(x, ys) is not None else ys
        k = x[0]
        if k == "id" and env.get(x[1]) == "X1": return ("block", ("bin", "'", x, ("lit", 0)))
        if k == "bin" and len(x) == 4 and x[1] == "'" and isinstance(x[3], tuple) and x[3][:2] == ("post", "~"):
            a, key = x[2], x[3][2]
            if key[0] == "lit" and type(key[1]) is int and key[1] >= 0:
                n = c.slen(a, env)
                if n is not None and n - key[1] == 1: return ("bin", "'", rw(a, env), key)
                if key[1] == 0 and a[0] == "id" and c.shape(a, env) == "I" and c.na(a, env): return a      # 番地でない数の名前だけ(番地は、並べた時の番地と Int の検査が `x ' 0~` と `x` で違う)。名前だけ: 式を外へ出すと、式の形で決まる決まり(番地と Int の比べなど)に触れる
                if key[1] == 0 and c.plain_num(a) and a[0] == "lit": return a
                if n is None and flat_prod(a, env) is not None and flat_prod(a, env) - key[1] == 1: return ("bin", "'", rw(a, env), key)
            if key == ("neg", ("lit", 1)) and (numlike(a, env) or flat_prod(a, env) is not None):
                return ("bin", "'", rw(a, env), key)          # 最後の 1 つ `x ' -1~`: 新しい読みは要素自身(数はその数、`!_` は `!_`)。前の読みの `x ' -1` と同じ値
        if k == "block" and x[1][0] == "seq" and len(x[1][1]) >= 2 and all(c.slen(y, env) is not None for y in x[1][1]):
            return ("block", ("prod", list(x[1][1])))         # 要素の席に長さの分かる器が並ぶ: 行の器(前の読みでは積 `,` が同じ値)
        if k == "norm" and x[1][0] == "id" and x[1][1] not in env and c.defs.get(x[1][1]) is not None and c.shape(x[1], env) == "I" and not c.nonunit(x[1], env, None if env else 1 << 30):
            return ("bin", "&", x[1], x)
        if k == "norm" and x[1][0] != "id" and c.shape(x[1], env) == "I" and not c.nonunit(x[1], env, None) and pure(x[1]):
            y = rw(x[1], env)                                  # 数(か `!_`)になる式の長さ: 式が `!_` なら `!_`(式は 2 度評価するので、書き込みの無い式だけ)
            return ("bin", "&", ("block", y), ("norm", y))
        if k == "lam":
            env = dict(env)
            for p in x[1] or []:
                if isinstance(p, tuple) and p[:1] == ("name",): env[p[1]] = "I"
                elif isinstance(p, tuple) and p[:1] == ("destr",):
                    for q in list(p[1]) + [p[2]] + list(p[4] if len(p) > 4 else []):
                        if isinstance(q, str): env[q] = "U"
                        elif isinstance(q, tuple) and len(q) > 1 and isinstance(q[1], str): env[q[1]] = "U"
            b_ = rw(x[2], env); return x if b_ is x[2] else ("lam", x[1], b_) + tuple(x[3:])
        if k == "cases": env = c.case_env(x, env)
        ys = (k,) + tuple(rw(y, env) if isinstance(y, (tuple, list)) else y for y in x[1:])
        return x if same(x, ys) is not None else ys
    out = []
    for nm in c.fns:                                          # 元の本体が要素を引く(`s ' k`)関数へ、番地かもしれない値を渡す呼び: 新しい読みは番地の `' k` が記憶を読む
        if c.rmode(nm) == "whole" and not all(x in ("N", "C", "T", "L", "W") for x in c.rargs.get(nm, ["U"])):
            return Flagged(nodes, "丸ごとの値として使う `[~%s]` の関数 `%s` へ、番地かもしれない値・形の分からない値を渡しています(D)" % (c.rest0(nm), nm))
    for n in c.nodes:
        if n[0] == "def" and n[1] in one and c.fns.get(n[1]) is n[2]:
            lam = n[2]; r0 = c.rest0(n[1])
            if any(isinstance(y, tuple) and y[:1] == ("cases",) and r0 in [q[1] for q, _ in y[1] if isinstance(q, tuple) and q[:1] == ("id",)] for y in c._all(lam[2])):
                out.append(n); continue                      # 本体が同じ名前を定義し直すかもしれない: 書き直さない
            b_ = rw(lam[2], {r0: "X1"})
            out.append(n if b_ is lam[2] else ("def", n[1], ("lam", lam[1], b_) + tuple(lam[3:])) + tuple(n[3:]))
        elif n[0] == "def" and c.fns.get(n[1]) is n[2] and c.dfn(n[1]) is not None:
            lam = n[2]; b_ = rw(lam[2], c.denv(n[1]))
            out.append(n if b_ is lam[2] else ("def", n[1], ("lam", lam[1], b_) + tuple(lam[3:])) + tuple(n[3:]))
        elif n[0] == "def" and isinstance(n[2], tuple) and n[2][:1] == ("lam",) and c.rest0(n[1]) is not None:
            lam = n[2]; b_ = rw(lam[2], {a: ("U" if b == "X1" else b) for a, b in (c.fenv(n[1]) or c.renv(n[1])).items()})      # 書き直さない「実引数 1 つ」の関数(文字列や器を渡す呼びがある)は、残りを形の分からない物として読む
            out.append(n if b_ is lam[2] else ("def", n[1], ("lam", lam[1], b_) + tuple(lam[3:])) + tuple(n[3:]))
        elif n[0] == "def" and c.fns.get(n[1]) is n[2] and c.simple_fn(n[1]) is not None:
            lam = n[2]; b_ = rw(lam[2], c.fenv(n[1]) or c.penv(n[1]))        # 仮引数の形は、呼ぶ所から決めた物
            out.append(n if b_ is lam[2] else ("def", n[1], ("lam", lam[1], b_) + tuple(lam[3:])) + tuple(n[3:]))
        else: out.append(rw(n, {}))
    if all(a is b for a, b in zip(out, c.nodes)): return nodes                         # 書き直しが無ければ、元の木をそのまま(木に付いた印を失わない)
    out = [n0 if o is c0 else ("export", o) + tuple(n0[2:]) if isinstance(n0, tuple) and n0 and n0[0] == "export" else o for n0, o, c0 in zip(nodes, out, c.nodes)]
    try:
        import copy
        res = copy.copy(nodes); res[:] = out; return res      # 並びの型と、並びに付いた印(layer など)を保つ
    except Exception: return out


def expand(nodes, path, seen=None):
    """最上位の取り込み `ファイル`@~ を、そのファイルの定義に開いた並び。(並び, 自分の節の位置 → 並びの位置 の表, 取り込んだ節の位置の集まり)。
    開けない時は None(ファイルが無い・定義以外がある・公開の印がある・名前が重なる・字面でない取り込み)。
    取り込んだ定義は、自分の節から名前でたどれる物だけを残す(使わない標準ライブラリの定義は見ない)"""
    import os
    import sign_interp as S
    if not any(isinstance(n, tuple) and n and n[0] == "importspread" for n in nodes): return list(nodes), {i: i for i in range(len(nodes))}, set()
    if path is None: return None
    seen = set() if seen is None else seen
    def load(node, base):
        p = node[1]
        while p[0] == "block": p = p[1]
        if not (p[0] == "lit" and isinstance(p[1], str) and len(p) == 2): return None
        full = S.import_path(base, p[1])
        if full in seen: return []
        seen.add(full)
        if not os.path.exists(full): return None
        try: sub = S.parse_source_(open(full, encoding="utf-8").read())
        except BaseException: return None
        out = []
        for n in sub:
            if isinstance(n, tuple) and n and n[0] == "importspread":
                r = load(n, os.path.dirname(full))
                if r is None: return None
                out += r
            elif isinstance(n, tuple) and n and n[0] == "def": out.append(n)
            else: return None                                  # 定義以外(式・公開の印)のあるファイルは追わない
        return out
    base = os.path.dirname(os.path.abspath(path))
    parts = []
    for n in nodes:
        if isinstance(n, tuple) and n and n[0] == "importspread":
            r = load(n, base)
            if r is None: return None
            parts.append(("imp", r))
        else: parts.append(("own", n))
    own_names = {n[1] for k, n in parts if k == "own" and n[0] in ("def",)} | {n[1][1] for k, n in parts if k == "own" and n[0] == "export" and n[1][0] == "def"}
    imp = {}
    for k, r in parts:
        if k == "imp":
            for d in r:
                if d[1] in imp or d[1] in own_names: return None      # 名前が重なる
                imp[d[1]] = d
    def ids(x, acc):
        st = [x]
        while st:
            y = st.pop()
            if isinstance(y, tuple) and len(y) == 2 and y[0] == "id" and isinstance(y[1], str): acc.add(y[1])
            elif isinstance(y, (tuple, list)): st.extend(z for z in y if isinstance(z, (tuple, list)))
        return acc
    need = set(); todo = list(ids([n for k, n in parts if k == "own"], set()))
    while todo:
        nm = todo.pop()
        if nm in imp and nm not in need: need.add(nm); todo += list(ids(imp[nm][2], set()))
    out = []; own_at = {}; imp_at = set(); i = 0
    for k, x in parts:
        if k == "own": own_at[i] = len(out); out.append(x)
        else:
            for d in x:
                if d[1] in need: imp_at.add(len(out)); out.append(d)
        i += 1
    return out, own_at, imp_at


def lower_program(nodes, path=None):
    """取り込みを開いたプログラム全体で書き直す。(自分のファイルの書き直した木, 全体の書き直した木)。
    取り込んだ定義に書き直しが要る時・取り込みを開けない時は、全体を None にする(= 形では通さない)"""
    ex = expand(nodes, path)
    if ex is None: return nodes, None
    comb, own_at, imp_at = ex
    if not imp_at and len(comb) == len(nodes): low = lower(nodes); return (nodes if isinstance(low, Flagged) else low), low
    low = lower(comb)
    if low is comb: return nodes, comb
    if isinstance(low, Flagged): return nodes, low
    if any(low[j] is not comb[j] for j in imp_at): return nodes, None      # 取り込んだファイルの木は書き直せない(コンパイラへ渡せるのは自分のファイルの木だけ)
    own = [low[own_at[i]] if i in own_at else nodes[i] for i in range(len(nodes))]
    if all(a is b for a, b in zip(own, nodes)): return nodes, low
    try:
        import copy
        res = copy.copy(nodes); res[:] = own; return res, low
    except Exception: return own, low


def sensitive_program(nodes, path=None):
    """取り込みを開いて、書き直してから見る。None: 読みで答えが変わらない。文字列: 変わりうる理由"""
    try: own, comb = lower_program(nodes, path)
    except RecursionError: return "式が深すぎて形を追えません"
    except Exception as e: return "形を追えませんでした(%s)" % type(e).__name__
    if comb is None: return "取り込み `ファイル`@~ を開いて追えませんでした(ファイルが無い・定義以外がある・名前が重なる・取り込んだ定義に書き直しが要る)"
    return sensitive(comb)


def sensitive(nodes):
    """None: 前の読みと新しい読みで、入力が何でも同じ答え。文字列: 変わりうる理由"""
    try:
        if isinstance(nodes, Flagged): return nodes.sens
        Check(nodes).run()
        return None
    except Sens as e: return str(e)
    except RecursionError: return "式が深すぎて形を追えません"
    except Exception as e: return "形を追えませんでした(%s)" % type(e).__name__
