"""sign_guard.py — コンパイラ(--asm)の前段の検査: 評価器と違う値を黙って出す形を、名指しで断る。

コンパイラは値を 64 ビットの語で運び、UInt・番地・構造体・「1 個だけの並び」の区別を持たない。区別で答えが変わる使い方は、正しく出せるようになるまで断る(黙って違う値を出さない)。
見つけた元は、signet-ring の試験を評価器とコンパイラの両方に通した食い違い(2026-12-17。IMPLEMENTATION_NOTES.md)。

やり方: 値の出どころの印を、定義・呼びの実引数・関数の返値をまたいで動かなくなるまで流す(どれか 1 つの呼びで起きうるなら起きうるとする)。
  U = UInt(`0r…`)  A = 番地(`0x…`)  I = 数  L = 並びなど  T = 構造体  V = `!_` になりうる  R = `[~xs]` に 1 つだけ渡された数  M = メモリから読んだ物(型は分からない。設計者への問い N24)
check(木, strict) が (木, 断りの文か None) を返す。木が変わるのは、既定のモードで `番地 * 数`・`番地 << 数` を `!_` に置き換えるところだけ(番地に掛け算の射が無い。`(0x4 * 1) | 4` は 4)。"""
import sign_interp as S

ARITH = ("+", "-", "*", "/", "%", "^", "<<", ">>")
BITS = ("&&", "||", ";;")
REWRITE = [False]                                               # 調べた木が、SIR でなく書き換えの道で出すべき形を含む


def strip(x):
    while isinstance(x, tuple) and x and x[0] == "block": x = x[1]
    return x


class Guard:
    def __init__(self, nodes, strict):
        self.strict = strict; self.src = self.out = nodes; self.nodes = [n[1] if n[0] == "export" and isinstance(n[1], tuple) else n for n in nodes]
        self.fns, self.vals, self.order = {}, {}, {}
        for i, n in enumerate(self.nodes):
            if n[0] != "def" or not isinstance(n[1], str): continue
            if n[2][0] == "lam": self.fns[n[1]] = n[2]
            else: self.vals[n[1]] = n[2]
            self.order.setdefault(n[1], i)
        self.ptag = {f: [set() for _ in l[1]] for f, l in self.fns.items()}; self.ret = {f: set() for f in self.fns}; self.fields = {}
        for v, e in self.vals.items():
            if e[0] == "struct": self.fields[v] = [k for k, _ in e[1]]
        self.msg = None; self.final = False; self.void = set(); self.paren = {}; self.at = None; self.memo = {}

    def refuse(self, why):
        if self.final and self.msg is None: self.msg = why + (" [関数 %s の中]" % self.at if self.at else "")

    # ---- 印 ----
    def tags(self, x, env, busy=()):
        x = strip(x)
        if not isinstance(x, tuple) or not x: return set()
        k = x[0]
        if k == "lit":
            t = x[2] if len(x) > 2 else None
            return {"U"} if t == "UInt" else {"A"} if t == "Address" else {"I"} if isinstance(x[1], int) and not isinstance(x[1], bool) and len(x) == 2 else {"L"}
        if k == "id":
            nm = x[1]
            if nm in env: return env[nm] - {"V"}                # 本体が走るのは、実引数が `!_` でないときだけ
            if nm in self.vals: return set() if nm in busy else self.tags(self.vals[nm], {}, busy + (nm,))
            return set() if nm in self.fns else {"V"}
        if k == "struct": return {"T"}
        if k == "cmp":
            return self.tags(x[1][0], env, busy) - {"T"} | {"V"}
        if k == "cases": return set().union(*[self.tags(v, env, busy) for _, v in x[1]]) | (set() if x[1][-1][0] is None else {"V"})
        if k == "input": return {"M"}
        if k == "neg": return self.tags(x[1], env, busy) - {"T", "R", "L"}
        if k in ("norm", "abs"): return {"I"} | (self.tags(x[1], env, busy) & {"V"})
        if k == "bin":
            op = x[1]
            if op == "'": return {"I", "L", "V"}
            a, b = self.tags(x[2], env, busy), self.tags(x[3], env, busy)
            if op == "|": return a if a and "V" not in a else (a - {"V"}) | b
            if op == "&": return {"V"} if a == {"V"} else b | (a & {"V"})
            if op in ARITH or op in BITS:
                z = (a & b & {"V"}) | ({"V"} if op in ("/", "%") and not self.nonzero(x[3]) else set()); u = {"U"} & (a | b)
                if not self.strict and op in ("*", "<<") and "A" in a:
                    if a <= {"A", "V"}: return {"V"}
                    z |= {"V"}
                o = {"T", "R", "V", "L"}; base = a - o
                if not a or not b and "V" in a: return z | u                     # まだ印が来ていない(固定点の途中)
                if "V" in a: base |= b - o
                return (base or {"I"}) | z | u                                   # 答えの型は左の項で決まる(左が `!_` なら右。既定。strict は混ざれば `!_` なので断る)
            if op == "#": return {"A"} | (b & {"V"})
            return a | b
        if k == "seq":
            h = x[1][0]
            if h[0] == "id" and h[1] in self.fns and h[1] not in env: return self.call_tags(h[1], x[1][1:], env, busy)
            if h[0] == "sec": return {"I", "L", "V"}
            if len(x[1]) == 1: return self.tags(h, env, busy)
            return {"L"}
        return {"L"}

    def call_tags(self, f, args, env, busy):
        """呼びの答えの印。同じ関数でも呼びごとに違う(`seq2 a b ? b` の答えは b の印)ので、実引数の印で本体を読む。自分へ戻る呼びは、全部の呼びを合わせた印(self.ret)"""
        ps = self.fns[f][1]
        if len(args) != len(ps) or any(p[0] != "name" for p in ps) or ("f", f) in busy or sum(1 for b in busy if b[0] == "f") > 8: return set(self.ret[f])
        e2 = {p[1]: self.tags(a, env, busy) for p, a in zip(ps, args)}
        key = (f, tuple(frozenset(e2[p[1]]) for p in ps), busy)
        if key not in self.memo: self.memo[key] = self.tags(self.fns[f][2], e2, busy + (("f", f),))
        return set(self.memo[key])

    def nonzero(self, x):
        x = strip(x)
        return x[0] == "lit" and isinstance(x[1], int) and x[1] != 0

    def env_of(self, f):
        env = {}
        for p, t in zip(self.fns[f][1], self.ptag[f]):
            if p[0] == "name": env[p[1]] = t
            elif p[0] == "destr":
                for h in p[1]:
                    if isinstance(h, str): env[h] = t - {"T", "R"} | {"I"}
                if isinstance(p[2], str): env[p[2]] = (t - {"T"} | {"L"}) if not p[1] else (t - {"T", "R"} | {"I"})
        return env

    # ---- 歩く ----
    def walk(self, x, env):
        if isinstance(x, list):
            for y in x: self.walk(y, env)
            return
        if not isinstance(x, tuple) or not x: return
        if not isinstance(x[0], str) or x[0] in ("cases", "struct"):
            if x[0] == "cases":
                for c, v in x[1]:
                    if c is not None: self.walk(c, env)
                    self.walk(v, env)
            elif x[0] == "struct":
                seen = set()
                for nm, e in x[1]:
                    if not self.strict and self.uses(e, seen): self.refuse("構造体の欄 `%s` の式が、前の欄の名前を使う形(既定のモードの評価器では、欄の名前は外から見えず未定義です)" % nm)
                    seen.add(nm); self.walk(e, env)
            else:
                for y in x: self.walk(y, env)
            return
        if x[0] in ("lit", "id"): return
        if x[0] == "lam":
            e2 = dict(env)
            for p in x[1]:
                if p[0] == "name": e2[p[1]] = {"I", "L"}
            self.walk(x[2], e2); return
        if x[0] == "bin": self.bin(x, env)
        elif x[0] == "cmp": self.cmp(x, env)
        elif x[0] == "neg" and self.tags(x[1], env) & {"U"}: self.refuse("UInt(`0r…`)の符号を変える形はまだ出せません(UInt は 2^64 で回る。コンパイラは符号つきの語で計算します)")
        elif x[0] == "norm" and self.strict and self.hole(x[1]): self.refuse("恒等射の長さ `||_||` は `!_` です(まだ出せません)")
        elif x[0] == "seq": self.seq(x, env)
        for y in x[1:]:
            if isinstance(y, (tuple, list)): self.walk(y, env)

    def hole(self, x):
        x = strip(x)
        if x[0] == "id" and x[1] in self.vals: x = strip(self.vals[x[1]])
        return x[0] == "hole"

    def uses(self, e, names):
        if isinstance(e, tuple) and len(e) == 2 and e[0] == "id": return e[1] in names
        if isinstance(e, tuple) and e and e[0] == "lam": return False
        return isinstance(e, (tuple, list)) and any(self.uses(y, names) for y in e)

    def ulit(self, x):
        """UInt でも符号つきの語と同じ答えになる字面(2^63 未満)か"""
        x = strip(x)
        if x[0] == "id" and x[1] in self.vals: x = strip(self.vals[x[1]])
        return x[0] == "lit" and isinstance(x[1], int) and 0 <= x[1] < 1 << 62

    def bin(self, x, env):
        op, l, r = x[1], x[2], x[3]
        if op == "'":
            kr = strip(r)
            if kr[0] == "input" and strip(kr[1])[0] == "id" and not self.tags(kr[1], env) <= {"A"}: self.refuse("添字に `@%s` を書く形は、%s が番地と分かるときだけ出せます(数なら評価器は %s 番目を取り出します)" % ((strip(kr[1])[1],) * 3))
            if kr[0] == "sec" and len(kr) > 2 and kr[2] == "~": self.refuse("添字に括弧つきの `(k ~)`・`[k ~]` を書く形(片側の空いた `~` の節は関数の値で、切り出しではありません。切り出しは `xs ' k~`)")
            if kr[0] == "post" and kr[1] == "~" and strip(kr[2])[0] == "id": self.refuse("切り出し `xs ' %s~` の始まりに名前を書く形はまだ出せません(`~` は名前に付く印と読むので、評価器の答えは切り出しと違います。字面の数で書きます)" % strip(kr[2])[1])
            if self.strict:
                if r[0] == "block" and kr[0] == "id" and (kr[1] in env or kr[1] in self.vals): self.paren[id(r)] = ("block", ("bin", "+", kr, ("lit", 0)))      # 裸の名前の鍵は欄の名前、括弧つきは値(R64)。後の書き換えは括弧を外して見るので、値と分かる形にする
                if r[0] == "id" and strip(l)[0] in ("bin", "seq", "input"): self.refuse("計算した答えから、欄の名前 `%s` で取り出す形は --strict ではまだ出せません(コンパイラは欄の名前を運びません)" % r[1])
            bl = l
            while bl[0] == "bin" and bl[1] == "'": bl = bl[2]
            bl = strip(bl)
            if bl[0] == "id" and bl[1] in self.vals and bl[1] not in env: bl = strip(self.vals[bl[1]])
            if bl[0] == "def" and not self.strict: self.refuse("1 行で書いた欄 `[%s : …]` から取り出す形(既定のモードの評価器では、欄に入りません。欄は字下げの行で書きます)" % bl[1])
            return
        a, b = self.tags(l, env), self.tags(r, env)
        if op in ARITH:
            if ("U" in a or "U" in b) and not (self.ulit(l) and self.ulit(r) and op in ("+", "/", "%", ">>")):
                self.refuse("UInt(`0r…`)の `%s` はまだ出せません(UInt は 2^64 で回り、符号がありません。コンパイラは符号つきの語で計算するので、答えが変わります)" % op)
            if "R" in a or "R" in b: self.refuse("`[~xs]` の仮引数に数を 1 つだけ渡し、xs を `%s` で計算する形はまだ出せません(xs は 1 個の並び `[5]` で、数の 5 とは答えが違います)" % op)
            ia, ib = a & {"I", "U"}, b & {"I", "U"}
            if not self.strict:
                if op in ("*", "<<") and "A" in a:
                    if a <= {"A", "V"}: self.void.add(id(x))
                    else: self.refuse("番地(`0x…`)にも数にもなる物の `%s` はまだ出せません(番地なら答えは `!_`、数なら積です。コンパイラは番地と数を区別しません)" % op)
                elif op == "-" and "A" in a and not self.below(l, r): self.refuse("番地(`0x…`)から引く形は、負にならないと分かるときだけ出せます(負になれば `!_`。コンパイラは番地と数を区別しません)")
            elif "A" in a and op in ("/", "%", ">>", "^") or "A" in a and "A" in b and op not in ("+", "-") or "A" in b and ia or "A" in a and ib and op in ("+", "-"):
                self.refuse("番地(`0x…`)と数の `%s` は、組み合わせによって答えが `!_` になります(R62)。コンパイラは番地と数を区別しないので出しません" % op)
            elif op == "-" and "A" in a and not self.below(l, r): self.refuse("番地(`0x…`)から引く形は、負にならないと分かるときだけ出せます(負になれば `!_`。コンパイラは番地と数を区別しません)")
        elif op in BITS and self.strict and ("A" in a and b & {"I", "U"} or "A" in b and a & {"I", "U"}): self.refuse("番地(`0x…`)と数を混ぜた `%s` は、答えが `!_` です(R62)。コンパイラは番地と数を区別しないので出しません" % op)

    def below(self, l, r):
        """番地 l − r が負にならないと見てよいか: 字面どうしなら比べる。l が名前なら、r が小さい字面(1 ページまで)のとき"""
        def lit(x):
            x = strip(x)
            if x[0] == "id" and x[1] in self.vals: x = strip(self.vals[x[1]])
            return x[1] if x[0] == "lit" and isinstance(x[1], int) else None
        a, b = lit(l), lit(r)
        return b is not None and (a >= b if a is not None else 0 <= b <= 0x1000)

    def cmp(self, x, env):
        ts = [self.tags(t, env) for t in x[1]]
        if any("U" in t for t in ts) and not all(self.ulit(e) for e in x[1]): self.refuse("UInt(`0r…`)の比べはまだ出せません(UInt には符号がありません。コンパイラは符号つきの語で比べます)")
        if any("R" in t for t in ts): self.refuse("`[~xs]` の仮引数に数を 1 つだけ渡し、xs を比べる形はまだ出せません(xs は 1 個の並び `[5]` です)")
        if self.strict and any("A" in t for t in ts) and any(t & {"I", "U"} for t in ts):
            self.refuse("番地(`0x…`)と数の比べは、答えが `!_` です。コンパイラは番地と数を区別しないので出しません")

    def seq(self, x, env):
        h = strip(x[1][0]); args = x[1][1:]
        if h[0] == "sec" and len(h) > 2 and h[1] == "fold" and not self.strict and any("V" in self.tags(a, env) for a in args):
            self.refuse("畳み `[%s]` の項が `!_` になりうる形はまだ出せません" % h[2])
        if self.strict:
            if h[0] == "id" and h[1] in self.fns and h[1] not in env and any(p[0] == "name" and p[2] is not None for p in self.fns[h[1]][1]) and any("V" in self.tags(a, env) for a in args[:-1]):
                self.refuse("既定値つきの仮引数を持つ %s に、`!_` になりうる実引数を渡し、後ろに値が続く形は --strict ではまだ出せません(後ろの値が前へ詰まります)" % h[1])
            for i, it in enumerate(x[1][:-1]):
                c = strip(it)
                if it[0] != "block" or c[0] != "seq" or strip(c[1][0])[0] != "id" or strip(c[1][0])[1] not in self.fns or strip(c[1][0])[1] in env: continue
                g = strip(c[1][0])[1]; n = len(c[1]) - 1
                lit = lambda a: strip(a)[0] == "cmp" or strip(a) == ("id", "__"); short = n < len(self.fns[g][1])
                if i == 0 and self.final and any(lit(a) for a in c[1][1:]): REWRITE[0] = True      # 先頭で、字面で `!_` と分かる形は、書き換えの道(strict_rewrite)なら正しく出せる。SIR の道は罠で止まる
                if short and (i > 0 or any(p[0] == "name" and p[2] is not None for p in self.fns[g][1][n:])) or i == 0 and any("V" in self.tags(a, env) and not lit(a) for a in c[1][1:]):
                    self.refuse("(%s …) の実引数が足りないか `!_` になりえて、後ろに値が続く形は --strict ではまだ出せません(残った関数が後ろの値を受け取ります。R83)" % g)
        if h[0] != "id" or h[1] not in self.fns or h[1] in env: return
        f = h[1]; ps = self.fns[f][1]; k = sum(1 for p in ps if not (p[0] == "name" and len(p) > 2 and p[2] is not None))
        if k < len(ps) and len(args) > k and any("V" in self.tags(a, env) for a in args):
            self.refuse("%s: 既定値のある関数に、`!_` になりうる実引数を渡す形はまだ出せません(`!_` は並びから消えて、後ろの実引数が詰まるか既定値で埋まります)" % f)
        for i, (p, a) in enumerate(zip(ps, args)):
            t = self.tags(a, env); sa = strip(a)
            if p[0] == "destr" and "T" in t:
                fl = self.fields.get(sa[1]) if sa[0] == "id" and sa[1] not in env else None
                if fl is None or p[1] != fl or p[2] is not None: self.refuse("%s: 構造体を `[…]` の仮引数で受ける形は、欄を全部、書いた順に受けるときだけ出せます(欄は名前で受けます。コンパイラは位置で受けます)" % f)
            if p[0] == "destr" and not p[1] and p[2] is not None and len(ps) == 1:
                t = t | ({"R"} if len(args) == 1 and "T" not in t and not self.listy(sa, env) else set())
                if self.strict and len(args) == 1 and ("V" in self.tags(a, env) or sa[0] == "bin" and sa[1] == "'"): self.refuse("%s: `[~xs]` の仮引数に、空になりうる並びを渡す形は --strict ではまだ出せません(空でも本体は走ります。コンパイラは呼びごと `!_` にします)" % f)
            if not t <= self.ptag[f][i]: self.ptag[f][i] |= t; self.changed = True

    def listy(self, a, env):
        """a は、並びと分かるか(字面の並び・並びの定義)。分からなければ偽"""
        if a[0] == "id" and a[1] in self.vals and a[1] not in env: a = strip(self.vals[a[1]])
        return a[0] in ("str", "prod") or (a[0] == "seq" and len(a[1]) > 1 and not (a[1][0][0] == "id" and a[1][0][1] in self.fns)) or (a[0] == "bin" and a[1] in ("~", "'")) or (a[0] == "post" and a[1] == "~")

    # ---- 構造体の流れ ----
    def mixed_struct(self):
        """名前で引く仮引数(`p ' y`)に、構造体と並びの両方が来る関数"""
        for f, l in self.fns.items():
            if f not in self.live: continue
            env = self.env_of(f)
            def look(x):
                if isinstance(x, tuple) and x and x[0] == "bin" and x[1] == "'" and strip(x[2])[0] == "id" and strip(x[2])[1] in env and strip(x[3])[0] == "id" and x[3][0] == "id" and strip(x[3])[1] not in env:
                    t = env[strip(x[2])[1]]
                    if "T" in t and t & {"I", "L"}: self.refuse("%s: 欄の名前で引く仮引数に、構造体と並びの両方が渡されています(コンパイラは欄を位置で引くので、並びからも取り出してしまいます)" % f)
                    elif "T" in t and self.strict: self.refuse("%s: 仮引数で受けた構造体を、欄の名前で引く形は --strict ではまだ出せません" % f)
                if isinstance(x, (tuple, list)):
                    for y in x: look(y)
            look(l[2])

    def run(self):
        self.live = self.reach()
        for _ in range(60):
            self.changed = False; self.memo = {}
            for f, l in self.fns.items():
                if f not in self.live: continue          # 走らない関数からの呼びは数えない
                env = self.env_of(f); self.walk(l[2], env)
                r = self.tags(l[2], env)
                if not r <= self.ret[f]: self.ret[f] |= r; self.changed = True
            self.tops()
            if not self.changed: break
        self.final = True; self.memo = {}
        for f, l in self.fns.items():
            if f in self.live: self.at = f; self.walk(l[2], self.env_of(f))
        self.at = None; self.tops(); self.mixed_struct(); self.defs()
        if self.msg is None and (self.void or self.paren):
            def put(x):
                if id(x) in self.void: return ("id", "__")
                if id(x) in self.paren: return self.paren[id(x)]
                if isinstance(x, tuple):
                    y = tuple(put(z) for z in x)
                    if y and y[0] == "bin" and y[1] in ("|", "&") and strip(y[2]) == ("id", "__"): return y[3] if y[1] == "|" else ("id", "__")      # `(0x4 * 1) | 4` は 4
                    return y
                if isinstance(x, list): return [put(y) for y in x]
                return x
            self.out = put(self.src)
        return self.out, self.msg

    def reach(self):
        """走りうる関数。最上位の式から名前で辿れる物(取り込んだだけで使わない関数は、調べても走らない)。式が 1 つも無いファイル(部品・--real-dev の tick など)は全部"""
        tops = [n for n in self.nodes if n[0] not in ("def", "opdef")]
        if not tops: return set(self.fns)
        seen, st = set(), [tops]
        def ids(x, out):
            if isinstance(x, tuple) and len(x) == 2 and x[0] == "id": out.append(x[1])
            elif isinstance(x, (tuple, list)):
                for y in x: ids(y, out)
            return out
        while st:
            for nm in ids(st.pop(), []):
                if nm in seen: continue
                seen.add(nm)
                if nm in self.fns: st.append(self.fns[nm])
                elif nm in self.vals: st.append(self.vals[nm])
        return seen & set(self.fns)

    def tops(self):
        for n in self.nodes:
            if n[0] == "def" and isinstance(n[1], str):
                if n[1] in self.vals: self.walk(n[2], {})
            else: self.walk(n, {})

    def defs(self):
        """値の定義の順と効き目"""
        used = set()
        def ids(x):
            if isinstance(x, tuple) and len(x) == 2 and x[0] == "id": used.add(x[1])
            elif isinstance(x, (tuple, list)):
                for y in x: ids(y)
        for n in self.nodes: ids(n[2] if n[0] == "def" else n)
        for i, n in enumerate(self.nodes):
            if n[0] != "def" or not isinstance(n[1], str) or n[1] not in self.vals: continue
            def late(x):
                if isinstance(x, tuple) and len(x) == 2 and x[0] == "id": return x[1] if x[1] in self.vals and self.order[x[1]] > i else None
                if isinstance(x, (tuple, list)):
                    for y in x:
                        r = late(y)
                        if r: return r
                return None
            lt = late(n[2]) if n[2][0] != "struct" else None
            if lt and not self.strict: self.refuse("%s: 後ろの行の定義 `%s` を使う形(評価器は上から順に評価するので、そこではまだ `!_` です)" % (n[1], lt))
            if n[1] not in used and self.effect(n[2], set()): self.refuse("%s: 使われない定義の右辺が、メモリへ書く形はまだ出せません(評価器は定義の行も評価します)" % n[1])
        last = next((n for n in reversed(self.nodes) if n[0] != "def" and n[0] != "opdef"), None)
        if last is not None:
            s = strip(last)
            if s[0] == "seq" and "T" in self.tags(s, {}): self.refuse("最後の行の答えが構造体になる呼びは、欄の名前を印字できないので、まだ出せません")

    def effect(self, x, seen):
        if isinstance(x, tuple) and x:
            if x[0] == "bin" and x[1] == "#": return True
            if x[0] == "id" and len(x) == 2 and x[1] in self.fns and x[1] not in seen: seen.add(x[1]); return self.effect(self.fns[x[1]][2], seen)
        return isinstance(x, (tuple, list)) and any(self.effect(y, seen) for y in x)


def check(nodes, strict=False):
    """(木, 断りの文か None)"""
    full = nodes; REWRITE[0] = False
    if any(isinstance(n, tuple) and n and n[0] == "importspread" for n in nodes):          # 取り込んだ定義も見る(開けなければ、開く段の断りに任せる)
        import sign_asm
        try: full = sign_asm.expand_imports(nodes)
        except Exception: return nodes, None
    g = Guard(full, strict); out, msg = g.run()
    return (out if g.void or g.paren else nodes), msg
