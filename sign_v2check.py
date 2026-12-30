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
値の形は 6 つ: "I" Int(か `!_`)、"D" Float かもしれない数(行や括りに並ぶと Int を Float へ上げる所が読みで違うので、並びには置けない)、"L" 数の平らな器、"T" 文字列、"F" 関数、"U" 分からない。

確かめ: tools の下の試験(test_v2check.py)が、今ある試験の全部で「None と答えたのに、インタープリタの答えが読みで変わる」物が
無いことを見る。"""

ARITH = ("+", "-", "*", "/", "%", "^")
FLAT_OK = ("+", "-", "*", "%")              # 平らな器に当てても入れ子を作らない算術
KNOWN = {"lit", "id", "block", "seq", "bin", "def", "name", "lam", "cmp", "input", "cases", "norm", "neg", "abs", "not", "bnot", "export", "post", "destr"}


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

    # ---- 値の形
    def join(self, a, b): return a if a == b else "U"

    def shape(self, n, env):
        k = n[0]
        if k == "lit":
            v = n[1]
            if isinstance(v, str): return "T"
            if type(v) is float: return "D"
            return "I" if _is_num(v) else "U"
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
            if d is None: return "U"
            if nm in self.busy: return "U"
            self.busy.add(nm)
            try: return self.shape(d, {})
            finally: self.busy.discard(nm)
        if k == "cmp":
            return "I" if all(self.shape(x, env) == "I" for x in n[1]) else "U"
        if k == "bin":
            op = n[1]
            if len(n) != 4: return "U"
            a, b = self.shape(n[2], env), self.shape(n[3], env) if isinstance(n[3], tuple) and n[3][:1] != ("post",) else "U"
            if op == "'":
                return "I" if a == "L" and b == "I" else "U"
            if op == "&": return b if a in ("I", "L", "T") else "U"
            if op == "|": return self.join(a, b)
            if op == "#": return "U"
            if op in ("/", "^") and {a, b} <= {"I", "D"}: return "D"                # 割り算・冪の答えは Float かもしれない
            if op in ARITH and a == "I" and b == "I": return "I"
            if op in ARITH and {a, b} <= {"I", "D"}: return "D"
            return "U"
        if k == "cases":
            env = self.case_env(n, env); r = None
            for c, body in n[1]:
                s = self.shape(body, env); r = s if r is None else self.join(r, s)
            return r or "U"
        if k == "seq":
            items = n[1]
            if len(items) == 1: return self.shape(items[0], env)
            f = self.clean_app(items, env)
            if f is not None: return self.ret_shape(f)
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

    def clean_app(self, items, env):
        """頭が名前の付いた関数(仮引数は名前だけ)で、実引数の数が仮引数と同じ、実引数が全部数の呼び。関数の名前を返す"""
        h = items[0]
        if not (h[0] == "id" and h[1] not in env and h[1] in self.fns): return None
        ps = self.simple_fn(h[1])
        if ps is None or len(items) - 1 != len(ps): return None
        if not all(self.shape(a, env) == "I" for a in items[1:]): return None
        return h[1]

    def ret_shape(self, nm):
        if nm in self.ret: return self.ret[nm]
        self.ret[nm] = "I"                                   # 再帰の途中は数と見て、終わりに確かめる(違えば U)
        lam = self.fns[nm]
        s = self.shape(lam[2], {p[1]: "I" for p in lam[1]})
        self.ret[nm] = s
        if s != "I": s2 = self.shape(lam[2], {p[1]: "I" for p in lam[1]}); self.ret[nm] = s if s2 == s else "U"
        return self.ret[nm]

    def case_env(self, n, env):
        loc = [c[1] for c, _ in n[1] if isinstance(c, tuple) and c[:1] == ("id",)]      # `y : 式` は関数の中の定義かもしれない
        if not loc: return env
        env = dict(env)
        for nm in loc: env[nm] = "U"
        return env

    def nonunit(self, n, env, at):
        """必ず `!_` でない物(数の字面・数の字面の器・文字列の字面・それを右辺に持つ、上で定義した名前)"""
        k = n[0]
        if k == "lit": return _is_num(n[1]) or (isinstance(n[1], str) and n[1] != "")
        if k == "block": return self.nonunit(n[1], env, at)
        if k == "seq": return len(n[1]) >= 1 and all(x[0] == "lit" and _is_num(x[1]) for x in n[1])
        if k == "id" and n[1] not in env and self.defs.get(n[1]) is not None and at is not None and self.order.get(n[1], 1 << 30) < at:
            return self.nonunit(self.defs[n[1]], {}, self.order[n[1]])
        return False

    # ---- 木を歩く
    def run(self):
        for n in self._all(self.nodes):
            if isinstance(n, tuple) and n and isinstance(n[0], str):
                if n[0] == "bin" and len(n) == 4 and n[1] == "#" and not (isinstance(n[3], tuple) and self.shape0(n[3]) == "I"): self.mem_scalar = False
        for i, n in enumerate(self.nodes):
            if n[0] == "def":
                if n[1] in self.fns and self.fns[n[1]] is n[2]: self.walk_fn(n[2], i)
                elif isinstance(n[2], tuple) and n[2][:1] == ("lam",): raise Sens("同じ名前の関数の定義が 2 つあります")
                else: self.walk(n[2], {}, i, top=True)
            else: self.walk(n, {}, i, top=True)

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

    def walk_fn(self, lam, at):
        ps = lam[1] or []
        for p in ps:
            if isinstance(p, tuple) and p[:1] == ("destr",):
                if p[2]: raise Sens("残りを受ける口 `[… ~%s]` があります(D)" % p[2])
                raise Sens("括りの口のある関数は、まだ形を追っていません")
            if not (isinstance(p, tuple) and p[0] == "name" and len(p) == 3 and p[2] is None): raise Sens("名前だけでない仮引数は、まだ形を追っていません")
        self.walk(lam[2], {p[1]: "I" for p in ps}, at)           # 仮引数は数: 関数の名前は、数だけを過不足なく渡す呼びの頭にしか書けない(下の id の検査)

    def walk(self, n, env, at, top=False, head=False):
        if not (isinstance(n, tuple) and n and isinstance(n[0], str)): raise Sens("まだ見ていない形があります")
        k = n[0]
        if k not in KNOWN: raise Sens("まだ見ていない形 `%s` があります" % k)
        if k == "lit": return
        if k == "id":
            if n[1] not in env and n[1] in self.fns and not head and not top: raise Sens("関数 `%s` を値として使っています(呼びの頭以外)" % n[1])
            return
        if k == "lam": raise Sens("名前の付かない関数・関数の中の関数は、まだ形を追っていません")
        if k in ("post", "destr", "def", "name"): raise Sens("まだ見ていない所に `%s` があります" % k)
        if k in ("neg", "abs", "bnot", "not"): return self.walk(n[1], env, at)
        if k == "input": return self.walk(n[1], env, at)
        if k == "norm":
            if not self.nonunit(n[1], env, at if not env else None): raise Sens("`!_` かもしれない物の長さ `||…||` があります(F)")
            return self.walk(n[1], env, at)
        if k == "cmp":
            for x in n[1]: self.walk(x, env, at)
            return
        if k == "cases":
            env = self.case_env(n, env)
            for c, body in n[1]:
                if c is not None and not (isinstance(c, tuple) and c[:1] == ("id",)): self.walk(c, env, at)
                self.walk(body, env, at)
            return
        if k == "bin":
            if len(n) != 4: raise Sens("まだ見ていない形の演算があります")
            op, a, b = n[1], n[2], n[3]
            if op == "'" and isinstance(b, tuple) and b[:2] == ("post", "~"):
                if self.shape(a, env) != "T": raise Sens("後置 `~` の鍵の切り出しがあります(C)")
                self.walk(a, env, at); return self.walk(b[2], env, at)
            self.walk(a, env, at); self.walk(b, env, at)
            if op in ("'", "&", "|", "#"): return
            if op not in ARITH: raise Sens("演算 `%s` は、まだ形を追っていません" % op)
            sa, sb = self.shape(a, env), self.shape(b, env)
            if {sa, sb} <= {"I", "D"}: return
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

    def walk_seq(self, n, env, at, seat):
        items = n[1]
        if len(items) == 1: return self.walk(items[0], env, at)
        h = items[0]
        if h[0] == "id" and h[1] not in env and h[1] in self.fns:
            if self.clean_app(items, env) is None: raise Sens("関数 `%s` の呼びが、数だけを過不足なく渡す形ではありません(器を渡す・余る・足りない。E)" % h[1])
            for a in items[1:]: self.walk(a, env, at)
            return
        for x in items: self.walk(x, env, at)
        ss = [self.shape(x, env) for x in items]
        old_path = any(x[0] == "input" for x in items)            # 括りの中でも、番地の読みの混じる並びは前の読みのまま
        if seat and not old_path:
            if not all(s == "I" for s in ss): raise Sens("括りの中に、数でないかもしれない項が並んでいます(要素の席。A)")
            return
        if not all(s in ("I", "L", "T") for s in ss): raise Sens("行に、形の分からない項が並んでいます(入れ子の器かもしれない。E)")


def sensitive(nodes):
    """None: 前の読みと新しい読みで、入力が何でも同じ答え。文字列: 変わりうる理由"""
    try:
        Check(nodes).run()
        return None
    except Sens as e: return str(e)
    except RecursionError: return "式が深すぎて形を追えません"
    except Exception as e: return "形を追えませんでした(%s)" % type(e).__name__
