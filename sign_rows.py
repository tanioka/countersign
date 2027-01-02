"""並びの中の呼びを、処理系の当て方で読み、関数の口に 1 つずつ合った呼びへ直す(コンパイラの前段。sign_asm.lower_all_ が呼ぶ)。

どの項がどの口に入るかは、値で変わる(value_spec V2・V3、alpha1 R83・R122)。
  `1 (f 5) 2`      f の口が残っていれば、後ろの 2 が入る(`1 (f 5 2)`)
  `f (3 < 2) x`    値の口に来た `!_` は消えて、x が前へ詰まる。括りの口 `[a]` に来た `!_` は席を取る(a は `!_`、x は次の口)
  `f (x > 5) 7`    `!_` になるかどうかが走らせる時に決まるなら、当て方も走らせる時に決まる
機械語の口は `!_` を運べず(`!_` の実引数は呼び全体の `!_`)、口の数の合わない呼びも出せない。ここで、項を記号の値に置き換え、
処理系の並びの読み(sign_interp の ev_seq・apply)そのもので畳んで、決まった呼びの木へ戻す。当て方の規則は、ここには書かない。
- 実行時に `!_` になりうる項は、値の時と `!_` の時の両方を畳み、答えが変わるなら枝に分ける(`("cases", …, "nofall")`)
- 括りの口に来た `!_` は、その仮引数を `!_` に置いた本体の写し(`f__v0`)を呼ぶ
- 値だけの並びの中の並び(`v (7 9)`)は、1 本の並びに開く(V2)
- 関数の後ろの関数(合成)・値の後ろに余る関数・関数でありうる値の定義の名前も、同じ畳み方で読む
読み直すのは、後の段の読みでは違う値になりうる並びだけ(Solve.worth)。どの呼びも口の数だけの数を受ける入れ子(`f (g x) (h y)`)は、
どこかが `!_` なら機械語でも処理系でも `!_` なので触らない(Solve.exact)。読み切れない形(撒き・穴・関数を含む器・長さの分からない器を口へ配る形など)は後の段に任せ、
違う値になりうるなら断る(Refuse)。"""
import collections, functools, hashlib, itertools, sys
import sign_interp as S
from sign_interp import kids

HOLES = (("hole",), ("not", ("hole",)))
ATOMS = {"lit", "id", "bin", "neg", "abs", "norm", "cmp", "input", "cases", "prod", "struct", "not", "addr", "lift1", "vec"}
LIMIT = 6                                                      # 1 つの並びで、`!_` かどうかを分ける項の数の上限
FORKS = 256                                                    # `,` の辺が消えうる積を、場合に分ける数の上限(1 つのプログラムで)
SIZE = 4000                                                    # 1 つの並びを分けた枝の、節の数の合計の上限(長い並びを 64 通りに分けると、機械語が何十万行にもなる)
WIDE = [False]                                                 # 後の段が断ったら、値の口だけの関数の呼びも全部読み直して出し直す(sign_asm.main_)
SEATED = []                                                    # 括りの口に席を取った `!_` を本体に置いた写し(Rows.seat)の、(写しの名前, 元の関数, 残した口の番号)
LEFT = [False]                                                 # 後の段に任せた並びがあるか(無ければ、WIDE で出し直しても同じ)
WEAK = [True]                                                  # 見立てで `!_` になりうるだけの項(割り算・添字・関数の答えなど、外れの見えない物)も組み分けるか。断ったら切って出し直す(sign_asm.main_)
HIT = [False]                                                  # そういう項で組み分けたか、断ったか
PART = [False]                                                 # sections が、見立てだけで、写像の受ける器の有無の枝に分けたか(lower が HIT に入れる)
NOTE = [lambda t: print(t, file=sys.stderr)]                   # 知らせの出し先(sign_asm.main_ が差し替える)


def size_of(x):
    """節の数"""
    n, st = 0, [x]
    while st:
        y = st.pop(); n += 1; st.extend(z for z in y if isinstance(z, (tuple, list)))
    return n


class GiveUp(Exception): pass
UNSURE_LEN = "数か器かが走らせる時に決まる答えを渡した、口の残る適用の長さは、まだ出せません(器なら口が埋まり、数なら関数のまま)"


class Refuse(Exception): pass


class Need(Exception):
    """この項が `!_` かどうかで、並びの読みが変わる"""
    def __init__(self, key): self.key = key


class Sy(int):
    """記号の値。node = 式、lev = `!_` になりうるか(0 ならない・1 計算の溢れだけ・2 なりうる)、lst = 長さの分からない器"""


def unb(x):
    """書いた括りを外す。撒いた項 1 つだけの括り `(x~)` は、括りが撒く印を閉じた値(R51)なので、外さない(中の `x~` を流れと読まない)"""
    while isinstance(x, tuple) and x and x[0] == "block" and (len(x) == 2 or x[2:] == SEEN) and isinstance(x[1], tuple) and x[1][:2] != ("post", "~"): x = x[1]
    return x


SEEN = ("seen",)      # `("block", 節, "seen")`: 書いた積・選ぶ演算で 1 つだけ残った辺。関数の答えの器でも、長さの見えない器(R143)に数えない印(sign_asm も読む)


def within(x):
    """長さの決まった、数だけの器の要素に solver が付けた印(`(tw x) ' 0`): 必ずある数"""
    while x[0] == "block" and len(x) == 2 and isinstance(x[1], tuple): x = x[1]
    return x[0] == "block" and x[2:3] == ("inrange",)

def seen(y):
    """y に見える器の印を付ける。前から配る口の括りは 1 重(3 重の括りは、丸ごと渡す印)"""
    while isinstance(y, tuple) and y and y[0] == "block" and isinstance(y[1], tuple): y = y[1]
    return ("block", y) + SEEN


def is_seen(y):
    while isinstance(y, tuple) and y and y[0] == "block" and isinstance(y[1], tuple):
        if y[2:] == SEEN: return True
        y = y[1]
    return False


def reopen(x):
    """見える器の印を、書いた形 `(y~)` に戻した木(処理系に読ませる時)"""
    if isinstance(x, list): return [reopen(y) if isinstance(y, (tuple, list)) else y for y in x]
    if x and x[0] == "block" and x[2:] == SEEN: return ("block", ("post", "~", ("block", reopen(x[1]))))
    return tuple(reopen(y) if isinstance(y, (tuple, list)) else y for y in x)


NAMES = {}      # ファイルのいちばん外の値の定義の名前 → 長さの見えない器(R143)かだけを表す右辺。読んだままの木で決める: 後の段は右辺を畳むので、呼びが字面に、書いた積が呼びになりうる
HIDDEN, SHOWN = ("seq", [("input", ("lit", 0)), ("lit", 0)]), ("lit", 0)


def read_names(nodes):
    ds = [d for d in (n[1] if n[0] == "export" else n for n in nodes) if d[0] == "def" and isinstance(d[1], str)]
    dr = S.DEFRHS[0]; NAMES.clear(); S.DEFRHS[0] = {d[1]: d[2] for d in ds}
    try:
        for d in ds:
            if d[2][0] != "lam" and sum(1 for e in ds if e[1] == d[1]) == 1: NAMES[d[1]] = HIDDEN if S._unseen_rhs(("id", d[1])) else SHOWN
    finally: S.DEFRHS[0] = dr


def keep_seen(old, new):
    """段の前後の木を比べ、書いた積・選ぶ演算だった実引数(`add ((mk 2) , (3 < 2))`)が、畳まれて関数の呼びだけになった所に、見える器の印を付ける。
    口が 2 つ以上ある関数の実引数だけ(1 つなら、見えても見えなくても同じ)"""
    if new is old or not new: return new
    wide = {d[1] for d in (n[1] if n[0] == "export" else n for n in new) if d[0] == "def" and isinstance(d[1], str) and isinstance(d[2], tuple) and d[2][:1] == ("lam",) and len(d[2][1] or []) > 1}
    if not wide: return new
    def bare(y):
        while isinstance(y, tuple) and y and y[0] == "block" and isinstance(y[1], tuple): y = y[1]
        return y
    lens = {d[1]: len(d[2][1] or []) for d in (n[1] if n[0] == "export" else n for n in new) if d[0] == "def" and isinstance(d[1], str) and isinstance(d[2], tuple) and d[2][:1] == ("lam",)}
    def value(h):
        """並びの頭に立つ、値と分かる項か: 数・計算の答え・口の埋まった呼び `(db x)`。並びは書いた器で、`(add 1) 5` のような適用ではない"""
        if h[0] in ("lit", "neg", "norm", "abs", "cmp") or h[0] == "bin" and len(h) == 4 and h[1] in ("+", "-", "*", "/", "%"): return True
        g = bare(h[1][0]) if h[0] == "seq" and isinstance(h[1], list) and len(h[1]) > 1 else ("",)
        return g[0] == "id" and g[1] in lens and len(h[1]) - 1 >= lens[g[1]]
    def written(u): return u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and value(bare(u[1][0])) or u[0] in ("prod", "cases") or u[0] == "bin" and len(u) == 4 and u[1] in ("|", ";", "&") or u[0] == "id" and NAMES.get(u[1]) == SHOWN or u[0] == "seq" and isinstance(u[1], list) and len(u[1]) > 1 and bare(u[1][0])[:2] == ("post", "~")      # `(@p)~ 5` は、書いた並び
    def call(u): return u[0] == "id" and len(u) == 2 and u[1] not in ("__", "_") or u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and bare(u[1][0])[0] in ("id", "input")
    def go(a, b):
        if a is b or type(a) is not type(b) or not b: return b
        if isinstance(b, list): return [go(x, y) if isinstance(y, (tuple, list)) else y for x, y in zip(a, b)] if len(a) == len(b) else b
        if b[0] == "block" and isinstance(b[1], tuple): return ("block", go(bare(a) if bare(b) is b[1] else a[1] if a[0] == "block" and isinstance(a[1], tuple) else a, b[1])) + b[2:]
        a = bare(a)
        if a[0] != b[0] or len(a) != len(b): return b
        if b[0] == "seq" and isinstance(b[1], list) and isinstance(a[1], list) and len(a[1]) == len(b[1]) > 1 and bare(b[1][0])[0] == "id" and bare(b[1][0])[1] in wide:
            return ("seq", [b[1][0]] + [seen(y) if written(bare(x)) and call(bare(y)) and bare(x) != bare(y) and not is_seen(y) else go(x, y) for x, y in zip(a[1][1:], b[1][1:])]) + b[2:]
        return tuple(go(x, y) if isinstance(y, (tuple, list)) else y for x, y in zip(a, b))
    return go(old, new) if len(old) == len(new) else new


def tidy_seen(x):
    """見える器の印の外の括りを外す(括りが重なると、丸ごと渡す印と読まれる)"""
    if isinstance(x, list): return [tidy_seen(y) if isinstance(y, (tuple, list)) else y for y in x]
    if x and x[0] == "block" and is_seen(x): return seen(tidy_seen(unb(x)))
    return tuple(tidy_seen(y) if isinstance(y, (tuple, list)) else y for y in x)


def names_of(q):
    """仮引数 q が結ぶ名前"""
    if q[0] == "name": return [q[1]]
    if q[0] == "destr": return [z for z in list(q[1]) + [q[2]] + (list(q[4]) if len(q) > 4 and q[4] else []) if isinstance(z, str)]
    return []


def optional(q): return (q[0] == "name" and len(q) > 2 and q[2] is not None) or (q[0] == "destr" and len(q) > 3 and bool(q[3]))


def single(a):
    """読み直しの間の、要素が 1 つの器 `(vs ' 2~)` の値か(`x` や、並びから配られた 1 項は、器でない)"""
    return isinstance(a, list) and len(a) == 1 and isinstance(a[0], Sy) and bool(a[0].grp) and a[0].grp[2] == 1


SECOPS = ("+", "-", "*", "/", "%", "<", "<=", ">", ">=", "=", "!=")      # 後の段(sign_asm.expand_aliases)が二項の式に書き直す節の演算子
SECMORE = ("^", "<<", ">>", "&&", "||", ";;", "&", "|", ";", "==", "!==")      # 後の段が出せない節の演算子。数に当てるなら、いつも関数にする
def ends(y):
    """論理の演算子の木の葉"""
    y = unb(y); return ends(y[2]) + ends(y[3]) if y[0] == "bin" and len(y) == 4 and y[1] in ("|", ";", "&") else [y]

def is_sec(x): return x[0] == "sec" and x[1] in ("left", "right") and x[2] in SECOPS + SECMORE and x[3] is not None and not (len(x) > 4 and x[4])      # `[+ 1]`・`[10 -]`(写像の点なし `[+ 1,]` は除く)

def chosen(u): return u[:1] == ("bin",) and len(u) == 4 and u[1] in ("|", ";", "&")      # 選ぶ演算子の答え
def is_fold(x): return x[:2] == ("sec", "fold") and x[3] is None and not (len(x) > 4 and x[4])      # 畳みの点なし `[+]`
def refs(x, acc):
    """x の中で引いている名前を acc に足す"""
    if isinstance(x, tuple) and len(x) == 2 and x[0] == "id": acc.add(x[1])
    elif isinstance(x, (tuple, list)):
        for y in x: refs(y, acc)
    return acc
def unspent(nodes, spent):
    """右辺を使う所で開いて(名前は spent)、もう誰も引かない値の定義を落とす(読み書きの無い右辺だけを開いている)"""
    while spent:
        gone = [nd for nd in nodes[:-1] if nd[0] == "def" and nd[1] in spent and nd[1] not in refs([z for z in nodes if z is not nd], set())]
        if not gone: break
        nodes = [nd for nd in nodes if not any(nd is g for g in gone)]
    return nodes
def is_map(x): return x[0] == "sec" and (x[1] == "mapf" or x[1] in ("left", "right") and x[3] is not None and len(x) > 4 and bool(x[4]))      # 写像の点なし `[+ 1,]`・`[f,]`

def two_term(s, x):
    """節 s を x に当てた二項の式"""
    a, b = (x, s[3]) if s[1] == "right" else (s[3], x)
    return ("cmp", [a, b], [s[2]]) if s[2] in SECOPS[5:] else ("bin", s[2], a, b)

NOLOC = {}      # いちばん外の式の、局所の名前の表(空)


def told(fn):
    """Info の見立ての答えを覚える: 入れ子の深い式 `g (g (g x))` で、同じ節を、深さに対して倍々に見直さない。
    答えは、節・局所の名前の表・今読んでいる枝で立った条件(sure)・開きかけの名前(busy)で決まる。関数の表(rv・rk)が変わる所では、覚えを捨てる"""
    def run(self, x, loc, *more):
        if not loc and type(loc) in (dict, tuple): loc = NOLOC
        k = fn, id(x), id(loc), more, self.sure, frozenset(self.busy) if self.busy else None; m = self.notes.get(k)
        if m is None: m = self.notes[k] = fn(self, x, loc, *more), x, loc      # 節と表も持っておく(片付けられて、同じ番号が別の節に使われないように)
        return m[0]
    run.__doc__ = fn.__doc__; return run


DULL = [False]                                           # 粗い見立てで出し直す: 器の要素がどれも数かを、分かった所からだけ数え、文字の字面のある源では流れを書き直さない
KEEN = [False]                                           # 細かい見立て(Info の cut・Ink)を使ったか。使って断ったら、粗い見立てでもう一度だけ出してみる


def may_void(own, y, f, dp=12):
    """関数 f の中の実引数 y は、`!_` になって消えうると、書き方から分かるか(比べ・当たらない枝・範囲の外かもしれない添字など。計算の溢れと、欄の名前で引く `p ' x` と、ほどけない呼びは見ない)。own: 定義の表(fns・vals)を持つ物"""
    if Crates.fs(y) or dp < 0: return False
    u = unb(y); k = u[0]; go = lambda z: may_void(own, z, f, dp - 1); mine = {n for q in own.fns[f][0] if isinstance(q, tuple) for n in names_of(q)} if f in own.fns else ()
    if k == "id" and len(u) == 2:
        if u[1] in mine: return not any(q[0] == "name" and q[1] == u[1] and (len(q) < 3 or q[2] is None) for q in own.fns[f][0])      # 値の口に来た物は、必ずある
        return u[1] == "__" or u[1] in own.vals and may_void(own, own.vals[u[1]], None, dp - 1)
    if k == "cases":
        for c, v in u[1]:
            h = unb(unb(c)[1][0]) if c is not None and unb(c)[0] == "seq" else ("",)
            if h[0] == "id" and h[1] in ("std_isi", "std_isint"): return go(v)      # std.sn の、型の確かめ `std_isi n`(数を渡せば、いつも立つ)
        return u[1][-1][0] is not None or any(go(v) for _, v in u[1])
    if k == "cmp": return True
    if k in ("neg", "post", "lift", "lift1", "abs"): return go(u[-1])
    if k == "bin" and len(u) == 4:
        if u[1] == "'": return unb(u[3])[0] != "id"
        return go(u[2]) and go(u[3]) if u[1] in ("+", "-", "*", "|") else go(u[2]) or go(u[3]) if u[1] == "&" else False if u[1] == "#" else not (u[1] in ("/", "%") and unb(u[3])[0] == "lit" and bool(unb(u[3])[1]) and not go(u[2]))
    if k in ("seq", "prod") and isinstance(u[1], list) and u[1]:
        h = unb(u[1][0])
        if k == "seq" and h[0] == "id" and h[1] in own.fns and h[1] not in mine: return len(u[1]) - 1 == len(own.fns[h[1]][0]) and may_void(own, own.fns[h[1]][1], h[1], dp - 1)
        return h[0] == "sec" or all(go(z) for z in u[1])
    return False


class Crates:
    """構造体の流れの見立て: 式の値が、構造体そのもの(1)・構造体を項に持つ器(6。1 つだけなら構造体とも読める)でありうるか(和で持つ)。構造体は 1 つの項で、器のように前から要素を取られないが、
    後の段は欄の値を並べた器で運ぶので、どこへ流れるかを先に見る。欄を名前で引く `pt ' x` は、その名前の欄に構造体を置く所がある時だけ構造体になりうる"""
    def __init__(self, nodes):
        self.fns, self.vals, self.hold, self.back, self.fields, self.one = {}, {}, {}, {}, {}, False      # one: 欄が 1 つの構造体がある
        for nd in nodes:
            d = nd[1] if nd[0] == "export" else nd
            if d[0] != "def" or not isinstance(d[1], str): continue
            r = unb(d[2]) if not self.fs(d[2]) else d[2]
            if r[0] == "lam": self.fns.setdefault(d[1], (list(r[1] or []), r[2]))
            else: self.vals.setdefault(d[1], d[2])
        self.names = {f: {n for q in ps if isinstance(q, tuple) for n in names_of(q)} for f, (ps, _) in self.fns.items()}; self.busy = set()
        rows = [((nd[1] if nd[0] == "export" else nd)) for nd in nodes]; self.ch = True
        while self.ch:
            self.ch = False
            for d in rows:
                f = d[1] if d[0] == "def" and d[1] in self.fns else None
                self.walk(self.fns[f][1] if f else d[2] if d[0] == "def" else d, f)
            for f, (_, b) in self.fns.items(): self.put(self.back, f, self.at(b, f))

    @staticmethod
    def some(x): return isinstance(x, tuple) and bool(x) and bool(Crates.fs(x)) or isinstance(x, (tuple, list)) and any(Crates.some(y) for y in x if isinstance(y, (tuple, list)))

    @staticmethod
    def fs(x):
        """構造体の字面の、欄の (名前, 値) の並び。違えば None"""
        if x[0] == "struct" and isinstance(x[1], list): return [q for q in x[1] if isinstance(q, tuple) and len(q) == 2]
        if x[0] == "block" and isinstance(x[1], tuple) and x[1][:1] == ("def",) and len(x[1]) >= 3: return [(x[1][1], x[1][2])]

    def put(self, tab, k, v):
        if v & ~tab.get(k, 0): tab[k] = tab.get(k, 0) | v; self.ch = True

    def walk(self, x, f):
        if isinstance(x, tuple) and x:
            fs = self.fs(x)
            if fs: self.one = self.one or len(fs) == 1; [self.put(self.fields, n, self.at(v, f)) for n, v in fs]
            h = unb(x[1][0]) if x[0] == "seq" and isinstance(x[1], list) and x[1] else ("",)
            if h[0] == "id" and h[1] in self.fns and not (f and h[1] in self.names[f]):
                ps = self.fns[h[1]][0]; last = len(ps) - 1; near = 0      # near: 前の実引数のうち、消えうる物の数。消えれば、後ろの実引数が前の口へ来る
                for j, a in enumerate(x[1][1:]):
                    v = self.at(a, f); far, near = near, near + (len(x[1]) > 2 and self.void(a, f))
                    if not v: continue
                    for i, q in enumerate(ps):
                        if i < j - far and not (i == last and q[0] == "destr") or i > j and not v & 2: continue      # 器に入った構造体は、後ろの口へも配られうる
                        if q[0] != "destr": self.put(self.hold, (h[1], q[1]), v | 1 if v & 2 or i != j else v); continue
                        lone = v == 1 and j == i and (i < last or len(x[1]) - 2 == j)      # 構造体 1 つだけが来る括りの口: 名前は欄の名前で当たり(R115)、残り `~p` は構造体そのもの
                        its = self.items(a, f) if v & 2 and j == i and (i < last or len(x[1]) - 2 == j) else None
                        if its:                          # 書いた積 `(n , pt)` を受ける括りの口 `[a ~r]`: a には前の項が来る
                            g, ys = its
                            for k_, n in enumerate(q[1] or []):
                                if isinstance(n, str): self.put(self.hold, (h[1], n), functools.reduce(lambda r, y: r | self.at(y, g), ys[k_:], 0) if k_ or self.sure(ys[0]) is False else self.at(ys[0], g))
                            if isinstance(q[2], str) and any(self.at(y, g) for y in ys[len(q[1] or []):]): self.put(self.hold, (h[1], q[2]), 6)
                            continue
                        for n in q[1] or []:
                            if isinstance(n, str) and not lone: self.put(self.hold, (h[1], n), 1 if v == 1 else 7)
                        if isinstance(q[2], str): self.put(self.hold, (h[1], q[2]), 1 if lone else 6)
        if isinstance(x, (tuple, list)):
            for y in x:
                if isinstance(y, (tuple, list)): self.walk(y, f)

    def items(self, x, f, dp=6):
        """書いた積 `a , b` か、口より多い実引数を渡した呼び `mk 1 2 n`(と、それに付けた名前・それを答える関数の呼び)の、(項を読む関数, 項の並び)。分からなければ None"""
        u = unb(x) if not self.fs(x) else ("",)
        if dp < 0: return None
        if u[0] == "prod" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1: return f, u[1]
        if u[0] == "id" and len(u) == 2 and u[1] in self.vals and not (f and u[1] in self.names[f]): return self.items(self.vals[u[1]], None, dp - 1)
        h = unb(u[1][0]) if u[0] == "seq" and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in self.fns or f and h[1] in self.names[f]: return None
        ps, b = self.fns[h[1]]; k = len(ps)
        if len(u[1]) - 1 == k: return self.items(b, h[1], dp - 1)
        its = [("seq", u[1][:k + 1])] + u[1][k + 1:]
        return (f, its) if len(u[1]) - 1 > k and all(q[0] == "name" for q in ps) and not any(self.at(y, f) & 2 or self.wide(y) for y in u[1][1:]) else None

    def sure(self, y):
        """必ずある項か(字面・構造体・番地が字面のメモリの読み)。分からなければ False"""
        u = unb(y); return bool(self.fs(y)) or u[0] in ("lit", "norm") or u[0] == "input" and unb(u[1])[0] == "lit"

    def void(self, y, f): return may_void(self, y, f)

    def wide(self, y):
        """器でありうる項か(空白の並びでは、要素が平らに並ぶので、項の番号が変わる)"""
        u = unb(y); return not self.fs(y) and u[0] not in ("lit", "input", "cmp", "neg", "abs", "norm") and not (u[0] == "bin" and len(u) == 4 and u[1] in ("+", "-")) or u[0] == "lit" and isinstance(u[1], str) and len(u[1]) > 1

    def at(self, x, f):
        """関数 f(いちばん外なら None)の中の式 x"""
        if not isinstance(x, tuple) or not x: return 0
        if self.fs(x): return 1
        k = x[0]
        if k == "cmp" and any(o in ("==", "!==") for o in x[2]): return self.at(x[1][0], f)
        if k in ("lit", "cmp", "neg", "abs", "norm", "input", "addr", "sec", "lam", "hole", "not", "vec"): return 0
        if k == "id" and len(x) == 2:
            if f and x[1] in self.names[f]: return self.hold.get((f, x[1]), 0)
            if x[1] not in self.vals or x[1] in self.busy: return 0
            self.busy.add(x[1])
            try: return self.at(self.vals[x[1]], None)
            finally: self.busy.discard(x[1])
        if k == "block": return self.at(x[1], f)
        if k == "bin" and len(x) == 4:
            if x[1] in ("'", "@"):
                box, q = (x[2], unb(x[3])) if x[1] == "'" else (x[3], unb(x[2])); deep = any(self.fields.values())
                if q[0] == "id" and len(q) == 2: return self.fields.get(q[1], 0)      # 裸の名前の鍵は、欄の名前(R26)
                b = self.at(box, f)
                if q[0] in ("post", "lift", "lift1", "seq", "prod") or q[:2] == ("bin", "~"): return 6 if b & 2 or b and deep else 0      # 切り出し
                i = q[1] if q[0] == "lit" and type(q[1]) is int else -q[1][1] if q[0] == "neg" and q[1][:1] == ("lit",) and type(q[1][1]) is int else None
                its = self.items(box, f) if b and i is not None else None
                if its: g, ys = its; return functools.reduce(lambda r, y: r | self.at(y, g), ys[i:] if i >= 0 else ys[:len(ys) + i + 1], 0)      # 字面の番号で引く `(pt , n) ' 1`: 前の項が消えれば、後ろの項が来る
                return 7 if b & 2 else 1 if b and deep else 0
            return self.at(x[3], f) if x[1] == "&" else self.at(x[2], f) | self.at(x[3], f) if x[1] in ("|", ";") else self.at(x[2], f) if x[1] in ("#", "==", "!==") else 0      # 立った `==` の答えは、左の値
        if k == "cases":
            r = 0
            for _, v in x[1]: r |= self.at(v, f)
            return r
        if k == "post" and len(x) == 3: return self.at(x[2], f)
        if k in ("lift", "lift1"): return 6 if self.at(x[-1], f) else 0
        if k in ("seq", "prod") and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0]); some = lambda ys: 6 if any(self.at(y, f) for y in ys) else 0
            if k == "seq" and len(x[1]) > 1:
                if h[0] == "sec" and h[1] == "fold": return 0      # 数の畳みの答え
                if h[0] == "id" and h[1] in self.fns and not (f and h[1] in self.names[f]): return self.back.get(h[1], 0) | (some(x[1][1:]) | (6 if self.back.get(h[1], 0) else 0) if len(x[1]) - 1 > len(self.fns[h[1]][0]) else 0)
            return some(x[1]) if len(x[1]) > 1 else self.at(x[1][0], f)
        return 7 if any(self.at(y, f) for z in x[1:] for y in (z if isinstance(z, list) else [z]) if isinstance(y, tuple)) else 0


class Told(dict):
    """関数の答えの表(解いている間)。どの関数の答えが読まれたかを asked に書き留める"""
    asked = set()
    def __getitem__(self, f): self.asked.add(f); return dict.__getitem__(self, f)
    def get(self, f, d=None): self.asked.add(f); return dict.get(self, f, d)


class Names(dict):
    """仮引数の名前の表。fn: 口に来る器の要素がどれも数と分かっている関数の、名前の表そのもの(中の λ の名前などを足した写しは、ただの dict)なら、その関数"""
    def __init__(self, fn=None): super().__init__(); self.fn = fn; self.of = None      # of: どの関数の表か


TABLES = []                                             # 直前に作った Info の表(前から 2 つまで)。main が始めに捨てる
def _copied(v): return type(v)(v) if type(v) in (dict, set, list) else v


def unsized_note(f): NOTE[0]("知らせ: unsized-container: 長さの見えない器(関数の答えか、それを右辺に持つ名前)を、決まった口2つ以上へ前から渡す適用は、後ろに書いた項ごと `!_` です(R143)。器は最後の括りの口 `[~xs]` で受けるか、`(~x)` で丸ごと渡します(%s)" % f)


def devs(y):
    """装置の番地の字面を含む木か"""
    if isinstance(y, list): return any(devs(z) for z in y)
    if not isinstance(y, tuple) or not y: return False
    if y[0] == "lit": return len(y) > 2 and y[2] == "Address" and isinstance(y[1], int) and 0x9000000 <= y[1] < 0xA000000
    return any(devs(z) for z in kids(y) if isinstance(z, (tuple, list)))


class Info:
    """定義の表と、式の種類・`!_` になりうるかの見立て"""
    def __init__(self, nodes, keep=False):
        """keep なら表を取っておく。同じ木(節がどれも同じ物で、中身も変わっていない)の表は、作り直さずに写す。1 回の出力で、同じ木を何度も見るため"""
        if not keep: return self.build(nodes)
        key = DULL[0], frozenset(MADE), hashlib.md5(repr(nodes).encode("utf-8", "backslashreplace")).digest()
        for ns, k, tab, num, keen in TABLES:
            if len(ns) == len(nodes) and all(a is b for a, b in zip(ns, nodes)) and k == key:
                self.__dict__.update({n: _copied(v) for n, v in tab.items()}); KEEN[0] = KEEN[0] or keen
                if num is not None: self.numb = num.of(self)
                return
        was = KEEN[0]; KEEN[0] = False
        try: self.build(nodes); keen = KEEN[0]
        finally: KEEN[0] = KEEN[0] or was
        TABLES.insert(0, (list(nodes), key, {n: _copied(v) for n, v in self.__dict__.items()}, self.numb and self.numb.of(None), keen)); del TABLES[2:]

    def build(self, nodes):
        self.fns, self.vals, seen = {}, {}, set()
        for nd in nodes:
            d = nd[1] if nd[0] == "export" else nd
            if d[0] != "def" or not isinstance(d[1], str): continue
            if d[1] in seen: self.fns.pop(d[1], None); self.vals.pop(d[1], None); continue
            seen.add(d[1]); r = unb(d[2])
            if r[0] == "lam":
                if r[1] is not None and all(isinstance(q, tuple) and q and q[0] in ("name", "destr") for q in r[1]): self.fns[d[1]] = (list(r[1]), r[2])
            else: self.vals[d[1]] = d[2]
        self.secs = {n: s for n, s in ((n, self.end(n)) for n in self.vals) if is_sec(s)}      # 節の名前 `p : [+ 1]`(`q : p` も)
        def flt(x): return any(flt(y) for y in x) if isinstance(x, (tuple, list)) else type(x) is float
        self.flt = flt(list(nodes))                             # Float の字面がどこかにあるか
        self.dev = devs(list(nodes)); self.louds = {}; self.peeks = {}             # 装置の番地の字面がどこかにあるか。関数 → 書き込み・装置の読みを含むか
        self.fnarg = {}                                         # 関数 → 関数が渡されうる仮引数の番号
        self.crates = None; self.crate_ = {}                    # 関数 → 構造体そのものでありうる残りの口の名前。器と決めると、`mk (f0 (mk 1 5)) 1`(`f0 : [~p] ? p`)を、長さの見えない器を口 2 つへ渡す呼び(R143)と読んでしまう
        if Crates.some(nodes):
            c = self.crates = Crates(nodes); self.crate_ = {f: {q[2] for q in ps if q[0] == "destr" and c.hold.get((f, q[2]), 0) & 1} for f, (ps, _) in self.fns.items()}
        self.sinks = {}                                         # 関数・値の名前 → 長さの見えない器を口 2 つ以上へ配る呼びを含むか(見立て)
        self.busy = set(); self.notes = {}; self.sure = frozenset()      # sure: 今読んでいる枝の条件に立った式(枝の値の中では、必ずある)
        self.left = None                                        # leaves の覚え(表を作り終えるまでは見ない)
        self.slim = set(); self.find_fn_args(nodes); self.nums, self.numb = frozenset(MADE & set(self.fns)), None      # nums: 器の入った器がどこかにあっても、口に来る器の要素はどれも数と分かる関数(numb: それを解いた表)
        def chars(y): return any(chars(z) for z in y if isinstance(z, (tuple, list))) or isinstance(y, tuple) and y[:1] == ("lit",) and isinstance(y[1], S.Char)
        def strs(y): return any(strs(z) for z in y if isinstance(z, (tuple, list))) or isinstance(y, tuple) and y[:1] == ("lit",) and isinstance(y[1], str) and not isinstance(y[1], S.Char)
        self.chars = chars(list(nodes))                         # 文字の字面がどこかにあるか
        def vecs(y): return any(vecs(z) for z in y if isinstance(z, (tuple, list))) or isinstance(y, tuple) and (y[:1] == ("vec",) or y[:1] == ("id",) and len(y) == 2 and y[1] in self.vecs)
        self.vecs = set()                                       # Vector の字面を(名前・関数を通しても)使う定義の名前
        while True:
            more = {d[1] for nd in nodes for d in [nd[1] if nd[0] == "export" else nd] if d[0] == "def" and isinstance(d[1], str) and d[1] not in self.vecs and vecs(d[2])}
            if not more: break
            self.vecs |= more
        self.has_vec = vecs
        for self.flat in (False,) if strs(list(nodes)) else (True, False):      # flat: 器の要素はどれも数(器の入った器を作る式が、どこにも無い。文字列があれば、解くまでもない)
            self.answers()
            if self.flat and not self.nests(list(nodes), {}): break
        while DULL[0] and not self.flat and any(q[0] == "destr" for ps, _ in self.fns.values() for q in ps):
            new = Nums(nodes, self); more = new.ins - self.nums; self.numb, self.nums = new, self.nums | new.ins
            if not any(q[0] == "destr" and q[1] for f in more for q in self.fns[f][0]): break
            self.answers()                                      # 括りの名前の種類が細かく決まると、ほかの関数も分かることがある
        if not DULL[0] and not self.flat and any(q[0] == "destr" for ps, _ in self.fns.values() for q in ps):
            def named(fs): return frozenset(f for f in fs if any(q[0] == "destr" and q[1] for q in self.fns[f][0]))      # 括りに名前のある口を持つ関数
            made, cut = self.nums, named(self.fns)
            while cut:                                          # どの関数にも数だけの器しか来ないと置いて解き、そうでない関数を外して解き直す。外す物が無くなれば、置いた事はどの呼びでも守られている
                self.nums = made | cut; self.answers(); new = Nums(nodes, self)
                if cut <= new.ins: break
                cut &= new.ins
            else: self.nums = made; self.answers(); new = Nums(nodes, self)
            KEEN[0] = KEEN[0] or bool(cut)
            for _ in range(8):                                  # 数だけと分かった所を使うと、答えの種類が細かく決まって(`[+] v` は、v が数だけなら数)、ほかの関数も分かることがある
                old, self.numb, self.nums = self.numb, new, self.nums | new.ins
                if old is not None and (old.ins, old.outs) == (new.ins, new.outs): break
                self.answers(); new = Nums(nodes, self)
        self.left = {}; self.sinks = {}; self.notes.clear()       # 表を作る途中の見立ては捨てる

    def answers(self):
        """関数の答えが `!_` になりうるか(rv)と、種類(rk)の表を、動かなくなるまで解く"""
        self.rv = Told((f, 0) for f in self.fns); self.rk = Told((f, None) for f in self.fns); reads = {}; stale = set(self.fns)
        for _ in range(12):
            ch = False
            for f in self.fns:
                if f not in stale: continue                 # 前に見た時に読んだ関数の答えが、どれも変わっていない: 見直しても同じ
                stale.discard(f); self.notes.clear(); reads[f] = self.rv.asked = self.rk.asked = set()
                v, k = self.level(self.fns[f][1], self.locs(f)), self.kind(self.fns[f][1], self.locs(f)); was = self.rv[f], self.rk[f]
                self.rv[f] = max(v, was[0]); self.rk[f] = k if was[1] in (None, k) else "?"
                if (self.rv[f], self.rk[f]) != was: ch = True; stale |= {g for g, r in reads.items() if f in r}
            if not ch: break
        else:
            for f in self.fns: self.rv[f] = 2; self.rk[f] = "?"
        self.rv, self.rk = dict(self.rv), dict(self.rk); self.notes.clear()

    def end(self, n):
        """値の名前 n を、名前だけの定義 `q : p` をたどって行き着いた右辺"""
        seen = set()
        while n in self.vals and n not in seen:
            seen.add(n); x = unb(self.vals[n])
            if x[0] != "id" or len(x) != 2: return x
            n = x[1]
        return ("id", n)

    def nests(self, x, loc):
        """器の入った器を作りうる式があるか(`,` の辺に器が立つ所・文字列・構造体・撒き・範囲など)"""
        if isinstance(x, list): return any(self.nests(y, loc) for y in x)
        if not isinstance(x, tuple) or not x: return False
        if not isinstance(x[0], str): return any(self.nests(y, loc) for y in x)      # 枝の (条件, 値)
        if x[0] == "lit": return isinstance(x[1], str) and not isinstance(x[1], S.Char) or isinstance(x[1], list) and any(type(e) not in (int, float) for e in x[1])
        if x[0] in ("def", "export", "block", "seq", "norm", "abs", "neg", "input", "addr", "cmp", "cases", "id", "not", "prod", "lam") or x[0] == "bin" and len(x) == 4 and x[1] not in ("~", "^"):
            h = unb(x[1][0]) if x[0] == "seq" and isinstance(x[1], list) and len(x[1]) > 1 else ("",)
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc and self.lump(h[1], x[1][1:], loc): return True
            if x[0] == "prod" and any(self.kind(y, loc) not in ("s", "f") for y in x[1]) or x[:2] == ("bin", "/") and self.kind(x[2], loc) != "s": return True      # 器の分け `vs / 2` は、器を並べた器
            if x[0] == "lam":
                loc = {**loc, **self.plocs(x[1] or [], ())}
                return any(self.nests(q[2], loc) for q in x[1] or [] if q[0] == "name" and len(q) > 2) or self.nests(x[2], loc)
            return any(self.nests(y, loc) for y in kids(x) if isinstance(y, (tuple, list)))
        if x[0] == "post" and len(x) == 3 and x[1] == "~": return self.nests(x[2], loc)      # 後置 `~` は 1 段下ろすだけ
        if x[0] == "lift" and len(x) == 2: return self.kind(x[1], loc) != "s" or self.nests(x[1], loc)
        if x[0] == "sec" and x[1] == "mapf": f = unb(x[3]); return f[0] != "id" or self.rk.get(f[1]) != "s"      # `[f,]` は、f の答えを並べる
        if x[0] == "sec" and x[1] in ("fold", "left", "right") and x[2] in SECOPS + SECMORE:      # 数どうしの点なし(割り算・べきは、器に当てると器を並べた器になるので、畳みと写像だけ)
            return (x[1] != "fold" and not (len(x) > 4 and x[4])) and x[2] in ("/", "^") or x[3] is not None and (self.kind(x[3], loc) != "s" or self.nests(x[3], loc))
        return True

    def mayflt(self, x, loc):
        """Float を含みうるか(並びは、Int の項も Float に揃える)"""
        if not self.flt: return False
        x = unb(x) if isinstance(x, tuple) else x
        if isinstance(x, list): return any(self.mayflt(y, loc) for y in x)
        if not isinstance(x, tuple) or not x: return False
        if x[0] == "lit": return isinstance(x[1], float) or isinstance(x[1], list) and any(isinstance(e, float) for e in x[1])
        if x[0] == "input": return True
        if x[0] == "id" and len(x) == 2:
            if x[1] in loc or x[1] in self.fns: return True
            if x[1] not in self.vals: return x[1] != "__"
            if x[1] in self.busy: return True
            self.busy.add(x[1])
            try: return self.mayflt(self.vals[x[1]], {})
            finally: self.busy.discard(x[1])
        return any(self.mayflt(y, loc) for y in kids(x) if isinstance(y, (tuple, list)))

    def find_fn_args(self, nodes):
        hot = {f: set() for f in self.fns}
        def fnish(a, own):
            a = unb(a)
            if a[0] in ("lam", "sec", "addr", "hole", "post"): return a[0] != "post"
            if a[0] == "id": return a[1] in self.fns or a[1] in own
            if a[0] == "seq" and a[1]:
                h = unb(a[1][0]); return h[0] == "id" and h[1] in self.fns and len(a[1]) - 1 < len(self.fns[h[1]][0])
            if a[0] in ("prod", "cases"): return any(fnish(z, own) for z in (a[1] if a[0] == "prod" else [v for _, v in a[1]]) if isinstance(z, tuple))
            if a[0] == "bin" and a[1] in ("|", "&", ";"): return fnish(a[2], own) or fnish(a[3], own)
            return False
        def walk(x, f):
            if isinstance(x, list):
                for y in x: walk(y, f)
                return
            if not isinstance(x, tuple) or not x: return
            if x[0] == "seq" and isinstance(x[1], list) and x[1]:
                h = unb(x[1][0])
                if h[0] == "id" and h[1] in self.fns:
                    own = {names_of(q)[0] for i, q in enumerate(self.fns[f][0]) if i in hot[f] and q[0] == "name"} if f else set()
                    bad = [i for i, a in enumerate(x[1][1:]) if isinstance(a, tuple) and fnish(a, own)]
                    if bad:
                        new = set(range(bad[0], len(self.fns[h[1]][0])))
                        if not new <= hot[h[1]]: hot[h[1]] |= new; ch[0] = True
            for y in kids(x):
                if isinstance(y, (tuple, list)): walk(y, f)
        ch = [True]
        while ch[0]:
            ch[0] = False
            for nd in nodes:
                d = nd[1] if nd[0] == "export" else nd
                walk(d, d[1] if d[0] == "def" and d[1] in self.fns else None)
        self.fnarg = hot

    def locs(self, f):
        """関数 f の仮引数の名前 → (種類, `!_` になりうるか, 関数でありうるか)"""
        m = self.notes.get(("locs", f))
        if m is None:
            m = self.notes["locs", f] = self.plocs(self.fns[f][0], self.fnarg.get(f, ()), f if f in self.nums else None); m.of = f
            for n in self.crate_.get(f, ()): m[n] = ("?",) + tuple(m[n][1:])
        return m

    def lump(self, f, as_, loc):
        """最後の括りの口 `[~t]` に、名前だけの括り `(r)` が丸ごと 1 つの項で入り(R24)、t が形を保って読まれうる呼びか。0: 入らない(後ろか前に、別の項もあれば、並んで平らになる)、
        1: ちょうどその口から始まる(t は器 r)、2: 前の器の残りと繋がって入りうる(t は、器の入った器)"""
        ps = self.fns[f][0]; a = as_[-1]; end = len(ps) - 1
        if ps[-1][0] != "destr" or ps[-1][1] or a[0] != "block" or unb(a)[0] != "id" or unb(a)[1] not in loc or self.kind(a, loc) == "s": return 0
        at = {0}                                                # 次の項が始まりうる口。"M": 前の器の残りだけが、最後の口に来ている、"X": 別の項が来ている
        for b in as_[:-1]:
            box = self.kind(b, loc) != "s"; new = set() if self.level(b, loc) < 2 else set(at)
            for p in at:
                if p in ("M", "X") or p == end: new.add("X")
                elif not box: new.add(p + 1)
                else: new |= set(range(p + 1, end + 1)) | {"M"}
            at = new
        return 2 if "M" in at else 1 if end in at else 0

    def even(self, x, loc):
        """値が、数か、数だけを並べた器か、`!_` と分かる式か(器の入った器が無いか)"""
        f = getattr(loc, "fn", None)
        return self.flat or self.numb is not None and (not loc or f is not None) and self.numb.flat(x, loc, f)

    def plocs(self, ps, hot=None, num=None):
        """num: 口に来る器の要素が、どれも数と分かっている関数の名前"""
        out = Names(num)
        for i, q in enumerate(ps):
            fn = hot is None or i in hot
            if q[0] == "name": out[q[1]] = ("s", 0, fn)
            elif q[0] == "destr":
                for j, n in enumerate(q[1]): out[n] = ("s" if self.flat or num is not None else "?", 0 if j == 0 and (len(q[1]) == 1 or i == len(ps) - 1) or n.startswith("_surv") else 2, fn)      # surplus の関数は、長さを確かめてから読む(既定値の口へ配る `_surw1_` は、無いことがある)
                if isinstance(q[2], str): out[q[2]] = ("l", 2, False)
                for n in (q[4] if len(q) > 4 and q[4] else []):
                    if isinstance(n, str): out[n] = ("?", 2, fn)
            else:
                for n in names_of(q): out[n] = ("?", 2, True)
        return out

    def fnform(self, x, loc):
        """形から関数と分かる式: 関数の名前・節・口の残る適用・関数を実引数に持つ適用(合成)と、それを右辺に持つ名前。恒等射は値として口に入るので、数えない(ident)"""
        x = unb(x)
        if x[0] == "sec": return True
        if x[0] == "prod" and len(x) == 2:                       # `,` の辺の `!_` は消える(V4): 関数の辺だけが 1 つ残れば関数
            es = [y for y in x[1] if not self.void(y, loc)]
            if len(es) != 1 or not self.fnform(es[0], loc): return False
            u = unb(es[0]); h = unb(u[1][0]) if u[0] == "seq" else u
            return not (h[0] == "id" and h[1] in self.fns and any(optional(q) for q in self.fns[h[1]][0]))      # `,` の辺は評価する所: 既定値の口の開いた適用は埋まって値になる
        if x[0] == "id":
            if x[1] in loc: return False
            if x[1] in self.fns: return True
            if x[1] not in self.vals or x[1] in self.busy: return False
            self.busy.add(x[1])
            try: return self.fnform(self.vals[x[1]], {})
            finally: self.busy.discard(x[1])
        if x[0] != "seq" or len(x) > 2 or not isinstance(x[1], list) or len(x[1]) < 2: return False
        h = unb(x[1][0])
        return h[0] == "id" and h[1] in self.fns and h[1] not in loc and (len(x[1]) - 1 < len(self.fns[h[1]][0]) or any(isinstance(a, tuple) and self.fnform(a, loc) for a in x[1][1:]))

    def fills(self, x, loc=()):
        """既定値のある関数の、既定値でない口を埋めた適用(と、それを右辺に持つ名前)なら (関数, 実引数)。演算の辺は評価する所なので、既定値の口だけが開いた適用は、埋まって値になる(R107)"""
        x, seen = unb(x), set()
        while x[0] == "id" and x[1] in self.vals and x[1] not in loc and x[1] not in seen: seen.add(x[1]); x = unb(self.vals[x[1]])
        h = unb(x[1][0]) if x[0] == "seq" and isinstance(x[1], list) and x[1] else ("",)
        if h[0] != "id" or h[1] not in self.fns or h[1] in loc: return None
        ps = self.fns[h[1]][0]; return (h[1], x[1][1:]) if any(optional(q) for q in ps) and len(x[1]) > sum(1 for q in ps if not optional(q)) else None

    def filled(self, x, loc):
        """既定値の口だけが開いた、数の答えの適用 `f1 x` を埋めた形 `f1 x __`(既定値の口に来た `!_` は既定値になる)と、`!_` になりうるか。違えば None"""
        f = self.fills(x, loc) if unb(x)[0] == "seq" else None
        if f is None: return None
        ps, as_ = self.fns[f[0]][0], f[1]                         # 消えうる実引数があれば、埋まる口がずれるので、ここでは決めない
        if len(as_) >= len(ps) or any(q[0] != "name" for q in ps) or self.rk[f[0]] not in (None, "s") or any(self.mayfn(a, loc) or self.kind(a, loc) != "s" or self.level(a, loc) == 2 for a in as_): return None
        pl = self.plocs(ps, ()); lev = max([self.rv[f[0]]] + [self.level(a, loc) for a in as_] + [self.level(q[2], pl) for q in ps[len(as_):]])
        return ("block", ("seq", [("id", f[0])] + list(as_) + [("id", "__")] * (len(ps) - len(as_)))), lev

    def edge(self, x, loc):
        """演算の辺の種類(既定値の口だけが開いた適用は、埋まった後の答え)"""
        f = self.fills(x, loc)
        return (self.rk[f[0]] or "s") if f and len(f[1]) <= len(self.fns[f[0]][0]) and all(self.kind(a, loc) == "s" for a in f[1]) else self.kind(x, loc)

    def void_op(self, x, loc):
        """必ず器になる辺のせいで、いつも `!_` の算術・ビット演算・比べか(`3 - (0 , x , x)`。左の器に数を掛ける `*`・割る `/`・畳む `^` は器を返すので、右の器だけ)"""
        def box(y): return self.stays(y, loc) and self.kind(y, loc) == "l"
        if x[0] in ("neg", "abs"): return box(x[1])              # `-(x x)`・`|x x|`
        if x[0] == "cmp":                                        # 文字列どうしの順は決まるので、器と数の比べだけ
            if x[2] in (["!="], ["!=="]) and any(self.level(y, loc) != 0 for y in x[1]): return False      # `!=` は、片方だけ `!_` なら有る方(#313 の問1 ウ)
            return any(box(p) and self.edge(q, loc) == "s" or box(q) and self.edge(p, loc) == "s" for p, q in zip(x[1], x[1][1:]))
        return x[1] in ("+", "-", "%", "&&", "||", ";;", "<<", ">>") and (box(x[2]) or box(x[3])) or x[1] in ("*", "/", "^") and box(x[3])

    def stays(self, y, loc):
        """必ず残る項か。溢れは見ないが、写像の答えは別(要素がどれも溢れれば空になり、`([* v,] x) + 1` は 1。後の段が枝に分ける)"""
        u = unb(y); return self.level(y, loc) < (1 if u[0] == "seq" and isinstance(u[1], list) and u[1] and is_map(unb(u[1][0])) else 2)

    def seen_void(self, x):
        """外れが見えている式か(比べ・字面の `!_` を含む。値の定義の名前は右辺を見る)"""
        if isinstance(x, list): return any(self.seen_void(y) for y in x)
        if not isinstance(x, tuple) or not x: return False
        if x[0] == "id" and len(x) == 2 and x[1] in self.vals and x[1] not in self.busy:
            self.busy.add(x[1])
            try: return self.seen_void(self.vals[x[1]])
            finally: self.busy.discard(x[1])
        return x[0] == "cmp" or x == ("id", "__") or x[0] == "bin" and len(x) == 4 and x[1] in ("==", "!==", "&", ";") or any(self.seen_void(y) for y in kids(x) if isinstance(y, (tuple, list)))

    def mayopen(self, x, loc, sure=False):
        """値の口に来うる `!_` で、口の開いたまま残りうる適用か(`inc (f (x > 5)) 3` の `f (x > 5)`: 外れれば f そのもの)。
        sure: 比べのように、外れが見えている実引数だけを数える(割り算・関数の答えなど、見立てで `!_` になりうるだけの物は除く)"""
        x = unb(x)
        if x[0] != "seq" or len(x) > 2 or not isinstance(x[1], list) or len(x[1]) < 2: return False
        h = unb(x[1][0])
        if h[0] != "id" or h[1] not in self.fns or h[1] in loc: return False
        ps, as_ = self.fns[h[1]][0], x[1][1:]
        def gone(a): return self.level(a, loc) == 2 and (not sure or self.seen_void(a) or self.void(a, loc))
        if len(as_) > len(ps) and FLOWN[0]:                      # 余りの項も、前の項が消えれば口へ詰まる。消えうる項が全部消えても、口が埋まるか(括りの口は、消える項も座る)。流れを書き直した並び `||((bl r) r~ (f z))||` で見る
            left = list(as_)
            for q in ps:
                while left and q[0] == "name" and not optional(q) and gone(left[0]): left.pop(0)
                if not left: return True
                left.pop(0)
            return False
        return len(as_) == len(ps) and any(q[0] == "name" and not optional(q) and gone(a) for q, a in zip(ps, as_))

    def two(self, x, loc):
        """節を当てた並び `[+ 1] a …`(`p : [+ 1]` の `p a …` も)を、二項の式で始まる並び `(a + 1) …` と見た形。違えば None"""
        h = unb(x[1][0]) if len(x[1]) >= 2 else ("",)
        if h[0] == "id" and h[1] not in loc: h = self.secs.get(h[1], h)
        if not is_sec(h): return None
        e = two_term(h, x[1][1]); return e if len(x[1]) == 2 else ("seq", [("block", e)] + x[1][2:])

    # ---- 種類: "s" 数・文字、"l" 器、"f" 関数、"?" 分からない
    @told
    def kind(self, x, loc):
        if within(x): return "s"
        x = unb(x); k = x[0]
        if k == "block" and x[1][:2] == ("post", "~"): return self.kind(x[1][2], loc)      # 閉じた流れ `(x~)`
        if k == "lit": return "l" if isinstance(x[1], (list, str)) and not isinstance(x[1], S.Char) else "s"
        if k == "vec": return "s"                                # Vector は、器でなく 1 つの値
        if k == "id":
            if x[1] in loc: return loc[x[1]][0]
            if x[1] in self.fns: return "f"
            if x[1] == "__": return "s"
            if x[1] in self.vals and x[1] not in self.busy:
                self.busy.add(x[1])
                try: return self.kind(self.vals[x[1]], {})
                finally: self.busy.discard(x[1])
            return "?"
        if k == "lift1": return "l"                              # 前もって解いた、長さ 1 の器
        if k in ("neg", "abs", "norm", "not", "addr"): return "s"
        if k == "cmp": return "s" if all(self.edge(y, loc) == "s" for y in x[1]) else "?"
        if k == "bin" and len(x) == 4:
            a, b = (self.edge(y, loc) if x[1] in ("+", "-", "*", "/", "%", "^", "&&", "||", ";;", "<<", ">>") else self.kind(y, loc) for y in x[2:])
            if x[1] == "&": return b                             # 左が真なら右
            if x[1] in ("==", "!==") and a == "l": return "l" if x[1] == "==" or b == "l" or self.level(x[2], loc) == 0 else "?"      # 成り立てば左。`!==` は、左だけ `!_` なら右
            if x[1] in ("|", ";"):
                if a == b or x[1] == "|" and a != "?" and self.level(x[2], loc) < 2 and not self.mayfn(x[2], loc): return a      # 必ず残る左
                z = self.kept(x, loc); return "?" if z is None else a if z is x[2] else b
            if x[1] == "#": return a
            if x[1] == "'":
                q = unb(x[3])
                if q[:2] == ("post", "~") and len(q) == 3 and unb(q[2])[0] not in ("lit", "neg"): return self.kind(("bin", "'", x[2], q[2]), loc)      # 切り出しは鍵が字面の時だけ。`vs ' x~` は `(vs ' x)~` で、1 つの要素
                e, u = self.elems(x[2], loc), unb(x[2])
                if a != "s" and unb(x[3])[:1] in (("post",), ("lift",)) or unb(x[3])[:2] == ("bin", "~"): return "l" if a == "l" else "?"      # 切り出しは器
                flat = u[0] in ("seq", "prod") and len(u) == 2 and isinstance(u[1], list) and u[1] and not self.mayfn(u[1][0], loc) and all(self.kind(y, loc) == "s" for y in u[1])      # 数だけを書き並べた器の要素
                return "s" if e is not None or a == "s" or b == "s" and (flat or self.even(x[2], loc)) else "?"
            if x[1] == "~": return "l"
            if x[1] in ("*", "/") and a == "l" and b == "s" and self.level(x[2], loc) < 2: return "l"      # 必ずある器の繰り返し・分け `vs * n`(n が `!_` か 0 以下なら空)
            return "s" if a == b == "s" else "?"
        if k == "input": return "s" if self.plain_addr(x[1]) else "?"
        if k == "prod":
            es = [y for y in x[1] if not self.void(y, loc)]        # `!_` の辺は消える(V4)
            ks = [self.kind(y, loc) for y in es]
            return "s" if not es else ks[0] if len(es) == 1 else "l" if sum(self.level(y, loc) < 2 for y in es) >= 2 or set(ks) == {"l"} or any(k_ == "l" and self.level(y, loc) < 2 for k_, y in zip(ks, es)) else "?"      # `(x + 2) , (ev x)` は、器の辺が消えれば数
        if k == "cases":
            ks = {self.kind(v, loc) for _, v in x[1]}
            return ks.pop() if len(ks) == 1 else "?"
        if k == "seq" and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0]); e = self.two(x, loc)
            if e is not None: return "s" if e[0] == "bin" and e[1] in ("+", "-", "%") else self.kind(e, loc)      # 器の足し引き・余りは `!_`
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc:
                if self.fnform(x, loc): return "f"
                ps, as_ = self.fns[h[1]][0], x[1][1:]
                if any(unb(a)[:2] == ("post", "~") for a in as_): return self.flowing(h[1], ps, as_, loc)
                ks = [self.kind(a, loc) for a in (as_[:-1] if ps and ps[-1][0] == "destr" and len(as_) == len(ps) else as_)]
                if ps and ps[-1][0] == "destr" and len(as_) >= len(ps) and all(self.level(a, loc) < 2 for a in as_): return self.rk[h[1]] or "s"      # 最後の括りの口が残りを受けるので、余りは出ない
                if ps and ps[-1][0] != "destr" and all(k_ in ("s", "l") for k_ in ks) and not any(unb(a)[0] == "prod" and any(self.kind(y, loc) != "s" for y in unb(a)[1]) for a in as_):      # 器を並べた積は、口に器が丸ごと入って、本体の計算が `!_` になりうる
                    dfl = any(optional(q) for q in ps); at = next((i for i, k_ in enumerate(ks[:len(ps)]) if k_ == "l"), len(ps)) if dfl else len(ps)
                    if at < len(ps) and not optional(ps[at]): return "?"      # 値の口に来た器は、既定値の口まで埋める
                    if sum(1 if dfl and self.level(a, loc) < 2 else 0 if dfl else self.least(a, loc) for a in as_) > len(ps) + (self.rv[h[1]] == 2 or at < len(ps)): return "l"      # 余りの出る呼び: 答えの後ろに積んだ器(答えが消えて余りが 1 つなら、その数そのものなので、余りは 2 つ要る)
                    if at < len(ps): l2 = self.whole_in(h[1], as_, loc); return self.inside(h[1], self.kind, l2) if l2 else "?"      # 既定値の口に来た器は、丸ごと入る
                if any(k_ == "?" and (self.thinrow(a, loc) or optional(q) and not self.single(a, loc)) for k_, a, q in zip(ks, as_, ps)): return "?"      # 器かもしれない物は、既定値の口に丸ごと入り、答えにもなる(`fq 1 (1 (ev x))`)
                return (self.rk[h[1]] or "s") if len(as_) == len(ps) and "l" not in ks else "?"
            if is_map(h) and len(x[1]) > 1 and (h[2] == "|" or any(self.level(y, loc) < 2 for y in x[1][1:])): return "l"      # 写像の点なしの答え(1 つは当たる)
            if h[0] == "sec" and h[1] == "fold" and h[2] in ("+", "-", "*") and h[3] is None and not (len(h) > 4 and h[4]) and not self.chars and len(x[1]) > 1 \
                    and all(self.kind(y, loc) in ("s", "l") and not self.mayfn(y, loc) and self.even(y, loc) and not (y[0] == "block" and unb(y)[0] == "id" and self.kind(y, loc) == "l") for y in x[1][1:]): return "s"      # 数だけの畳み `[+] v`(文字が混ざれば、答えは文字列。名前だけの括り `(v)` は 1 項のまま)
            if self.mayfn(h, loc): return "?"
            its = [y for y in x[1] if not self.void(y, loc)] or list(x[1])      # `(6 (3 < 2))` は 6(V3)
            while len(its) > 1 and self.fnform(its[-1], loc) and any(self.level(y, loc) < 2 and not self.fnform(y, loc) for y in its[:-1]): its.pop()      # 値の後ろに余る関数は消える(`5 inc` は 5)
            if len(its) == 1: return self.kind(its[0], loc)
            return "l" if sum(self.level(y, loc) < 2 for y in its) >= 2 or any(self.level(y, loc) < 2 and self.kind(y, loc) == "l" for y in its) else "?"
        return "?"

    def single(self, v, loc, ink=None, seen=None):
        """値が、器でない(数・文字 1 つか `!_`)と分かるか。kind が "?" の選ぶ形 `(c & (@p)) | 5` を、数と見分ける。ink(文字を見分ける Ink)を渡せば、文字でもないか"""
        u = unb(v); k = u[0]; seen = {} if seen is None else seen      # 見た関数 → 答え(見ている間は False)
        def one(y): return self.single(y, loc, ink, seen)
        if k in ("input", "norm", "abs", "neg"): return True      # 読んだ語・長さ
        if k == "cmp": return any(one(y) for y in u[1])        # 数との比べは、器や文字なら `!_`
        if k == "bin" and len(u) == 4:
            if u[1] in ("&", "|", ";"): return all(one(y) for y in u[3 if u[1] == "&" else 2:])
            if u[1] in ("*", "/", "^"): return one(u[2])       # 器・文字の繰り返し・分けは、左しだい
            if u[1] in ("+", "-", "%", "&&", "||", ";;", "<<", ">>"): return ink is None or not any(ink.has(y, loc) and not one(y) for y in u[2:])      # 器の足し引きは `!_`。文字と数の和は文字
        if k == "cases": return all(one(w) for _, w in u[1])
        if self.kind(u, loc) == "s": return ink is None or not ink.has(u, loc)
        h = unb(u[1][0]) if k == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in self.fns or h[1] in loc or len(u[1]) - 1 != len(self.fns[h[1]][0]) or any(self.kind(a, loc) != "s" for a in u[1][1:]): return False
        if h[1] not in seen: seen[h[1]] = False; seen[h[1]] = self.single(self.fns[h[1]][1], self.locs(h[1]), ink, seen)      # 数だけを渡した呼びは、本体の答えしだい
        return seen[h[1]]

    def thinrow(self, a, loc):
        """空でありうる器と、ほかの項を書き並べた項 `(r 5)` か。r が空なら数 1 つ、そうでなければ器で、値の口から余りが出る"""
        u = unb(a); return u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and not self.mayfn(u[1][0], loc) and any(self.kind(y, loc) == "l" for y in u[1])

    def rowish(self, b, loc):
        """器を並べる本体か(`bt : [a] y [~t] ? t a y` の a が `!_` の時の `t y`)。t が空で数 1 つだけが残っても、機械語では長さ 1 の器で運ぶ(solo が見分ける)"""
        u = unb(b)
        if u[0] == "cases": return all(self.rowish(v, loc) for _, v in u[1])
        return self.kind(b, loc) == "l" or self.thinrow(b, loc) and sum(not self.void(y, loc) for y in u[1]) > 1

    def flowing(self, f, ps, as_, loc):
        """流れ `xs~` を渡した呼びの答えの種類(R51)。残りの口が 2 つなら、流れだけで畳んで閉じ、後ろの項は余り(`add x~ 7` は `x 7`)。1 つなら、流れの頭が口に入り、続く要素は余り"""
        i = next(i for i, a in enumerate(as_) if unb(a)[:2] == ("post", "~")); k = len(ps) - i; c = unb(as_[i])[2]; ck = self.kind(c, loc)
        if k > 2 or any(self.kind(a, loc) != "s" or self.level(a, loc) == 2 or self.mayfn(a, loc) for a in as_[:max(0, i)]) or ck == "?" or self.mayfn(c, loc) or any(self.mayfn(a, loc) for a in as_[i + 1:]): return "?"
        n = sum(self.least(unb(a)[2] if unb(a)[:2] == ("post", "~") else a, loc) for a in as_[i + 1:]); sure = self.level(c, loc) < 2
        if k == 2:
            if ck == "l" and self.rk[f] not in ("s", None): return "?"
            if len(as_) == i + 1: return "s"
            return "l" if n >= 2 or n and sure and (ck == "s" or self.rv[f] < 2) else "?"
        if k <= 1 and ps[-1][0] == "destr": return self.rk[f] or "s"      # 最後の括りの口は、流れも後ろの項も受ける
        m = (self.least(c, loc) if sure else 0) - max(0, k) + n
        if m <= 0: return (self.rk[f] or "s") if ck == "s" and sure and len(as_) == i + 1 and k == 1 else "?"
        return "l" if m >= 2 or self.rv[f] < 2 else "?"

    def whole_in(self, f, as_, loc):
        """既定値の口に器が丸ごと入る呼び `f 5 (tw x)` の、本体を読むための局所の名前の表(仮引数が器)。そういう口が無いか、どの口に来るかが決まらなければ None"""
        ps = self.fns[f][0]; hit = tuple(i for i, (q, a) in enumerate(zip(ps, as_)) if q[0] == "name" and optional(q) and self.kind(a, loc) == "l")
        if not hit or f in self.busy or any(self.kind(a, loc) != "s" for i, a in enumerate(as_[:hit[-1]]) if i not in hit): return None
        k = "box", f, hit; m = self.notes.get(k)
        if m is None: m = self.notes[k] = {**self.locs(f), **{ps[i][1]: ("l", 0, False) for i in hit}}
        return m

    def inside(self, f, look, loc):
        """関数 f の本体を、局所の名前の表 loc で見立てる(自分へ戻る呼びでは、本体を重ねて開かない)"""
        self.busy.add(f)
        try: return look(self.fns[f][1], loc)
        finally: self.busy.discard(f)

    def kept(self, x, loc, isval=lambda z, loc: False):
        """`a | b`・`a ; b` の片方がいつも `!_` なら、残るもう片方の値(関数の残りうる辺は V7・R137 の読みなので None)"""
        if x[0] != "bin" or len(x) != 4 or x[1] not in ("|", ";"): return None
        if self.void(x[2], loc) == self.void(x[3], loc): return self.beats(x, loc)
        z = x[3] if self.void(x[2], loc) else x[2]; u = unb(z)
        maybe = self.mayfn(z, loc) or u[0] == "seq" and self.mayfn(u[1][0], loc) and (unb(u[1][0])[0] == "seq" or any(self.level(a, loc) == 2 for a in u[1][1:]))      # 実引数が消えて、口の開いたまま残りうる呼び
        return None if maybe and not isval(z, loc) else z

    def beats(self, x, loc):
        """`a | f`・`a ; f`(どちらの順でも)で、f が丸ごとの関数、a が必ず残る値なら、a が残る(V7)。違えば None"""
        if x[0] != "bin" or len(x) != 4 or x[1] not in ("|", ";"): return None
        z = x[2] if x[1] == "|" and (any(self.whole(y, loc) for y in ends(x[3])) or self.mayfn(x[3], loc) and self.level(x[2], loc) == 0) and self.firm(x[2], loc) and not self.mayfn(x[2], loc) else \
            next((x[i] for i, f in ((2, x[3]), (3, x[2])) if self.whole(f, loc) and self.firm(x[i], loc) and not self.mayfn(x[i], loc) and not self.noisy(f)), None)      # `a | …` は、a が残れば右を見ない。溢れて `!_` になりうる左 `(-x) | (g (0 / y))` は、右が丸ごとの関数でなければ右も残す(2027-01-01。捨てていて、溢れた時に外れになっていた)
        return z if z is None else self.beats(unb(z), loc) or z

    def firm(self, x, loc):
        """必ず残る値か。長さの見えない器を、決まった口 2 つ以上へ配る呼びは、並びごと `!_`(R143)になりうるので、数えない"""
        return self.level(x, loc) < 2 and not self.sunk(x, loc)

    def mayrow(self, x, loc):
        """書いた並びか(関数の呼びでない)。枝なら、どれかの枝が"""
        u = unb(x)
        if u[0] == "cases": return any(self.mayrow(v, loc) for _, v in u[1])
        h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and u[1] else ("",)
        return u[0] == "seq" and not (h[0] == "id" and h[1] in self.fns and h[1] not in loc) and h[0] != "sec"

    def unseen(self, a, loc, seen=()):
        """長さの見えない器(R143)の項か: 関数の答え・頭が番地の並びと、それを右辺に持つ名前"""
        if is_seen(a): return False
        u = unb(a)
        if u[0] == "id": return u[1] in self.vals and u[1] not in loc and u[1] not in seen and (NAMES[u[1]] == HIDDEN if u[1] in NAMES else self.unseen(self.vals[u[1]], loc, seen + (u[1],)))      # 読んだままの木で決めた印があれば、それを見る
        h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and u[1] else ("",)
        return h[0] == "input" or h[0] == "id" and h[1] in self.fns and h[1] not in loc and self.kind(u, loc) != "s"

    def wobbly(self, a, loc):
        """走らせる時に、器か、器でない物(`!_`・数 1 つ)かが決まる項か。構造体を答える呼びは当たらない"""
        u, k = unb(a), self.kind(a, loc)
        if k == "l": return self.level(a, loc) == 2
        if k != "?" or u[0] != "seq": return False
        h = unb(u[1][0])
        if h[0] != "id" or h[1] not in self.fns or h[1] in loc: return True      # 数の項が 1 つだけ残りうる並び `((@p) (ev (@p)))`
        b = unb(self.fns[h[1]][1]); ks = {self.kind(v, self.locs(h[1])) for v in ([v for _, v in b[1]] if b[0] == "cases" else [b])}
        return ks == {"s", "l"}

    def reach(self, f):
        """長さの見えない器(R143)が前から届く口の数。最後の括りの口と、既定値の口で止まる(処理系の fixed_reach と同じ)"""
        ps = self.fns[f][0]
        return next((i for i, q in enumerate(ps) if optional(q) or q[0] == "destr" and i == len(ps) - 1), len(ps))

    def bobs(self, x, loc):
        """長さの見えない器を口 2 つ以上へ配る呼びで、その項が走らせる時に器でなくなりうる(空の器・数 1 つ)物を含むか: 器なら並びごと `!_`(R143)、そうでなければ、残りの項で答えが出る"""
        u = unb(x)
        if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or len(u[1]) < 2: return False
        h, as_ = unb(u[1][0]), u[1][1:]
        if h[0] == "id" and h[1] in self.fns and h[1] not in loc and len(as_) > 1:
            n = self.reach(h[1])
            if any(n - i >= 2 and self.unseen(a, loc) and self.wobbly(a, loc) for i, a in enumerate(as_)): return True
        return any(self.bobs(a, loc) for a in u[1])

    def seated(self, x, loc):
        """最後でない括りの口 `[a]` に、器を配られた関数の答えで、`!_` になりうる物 `(f (mx n))` が来る呼びを含むか: `!_` は席を取り(R122)、本体は走る。後の段は、呼びごと `!_` にする"""
        u = unb(x)
        if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or len(u[1]) < 2: return False
        h = unb(u[1][0])
        if h[0] == "id" and h[1] in self.fns and h[1] not in loc and len(u[1]) > len(self.fns[h[1]][0]) and any(q[0] == "destr" and self.level(a, loc) == 2 and self.poured(unb(a), loc) for q, a in zip(self.fns[h[1]][0][:-1], u[1][1:])): return True
        return any(self.seated(a, loc) for a in u[1])

    def poured(self, u, loc):
        """値の口に、器でありうる実引数が来る呼びか"""
        h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
        return h[0] == "id" and h[1] in self.fns and h[1] not in loc and any(q[0] == "name" and self.kind(a, loc) != "s" for q, a in zip(self.fns[h[1]][0], u[1][1:]))

    def drains(self, x, loc):
        """長さの見えない器を口 2 つ以上へ配る呼び(R143)の後ろに、括りの外の項が続き、呼びのほかの実引数の数が走らせるまで分からない物を含むか:
        実引数が口に足りなければ、外の項まで飲む(`1 (add3 (g 3) 4) 2` は 1)"""
        u = unb(x)
        if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list): return False
        for y in u[1][:-1]:
            v = unb(y); h, as_ = (unb(v[1][0]), v[1][1:]) if v[0] == "seq" and len(v) == 2 and isinstance(v[1], list) and len(v[1]) > 2 else (("",), [])
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc and any(self.count(a, loc) != 1 for a in as_[1:]):
                n = self.reach(h[1])
                if any(n - i >= 2 and self.unseen(a, loc) and (self.kind(a, loc) == "l" or self.wobbly(a, loc)) for i, a in enumerate(as_)): return True      # 構造体を答える呼びは当たらない
        return any(self.drains(y, loc) for y in u[1])

    def sunk(self, x, loc):
        unseen = lambda a: self.unseen(a, loc)
        if isinstance(x, list): return any(self.sunk(y, loc) for y in x)
        if not isinstance(x, tuple) or not x: return False
        if x[0] == "id" and len(x) == 2 and x[1] not in loc and (x[1] in self.fns or x[1] in self.vals):      # 呼ぶ関数・値の名前の中も
            if x[1] not in self.sinks:
                self.sinks[x[1]] = False; self.sinks[x[1]] = self.sunk(self.fns[x[1]][1], self.locs(x[1])) if x[1] in self.fns else self.sunk(self.vals[x[1]], {})
            return self.sinks[x[1]]
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0])
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc:
                if any(self.reach(h[1]) - i >= 2 and unseen(a) for i, a in enumerate(x[1][1:])): return True
        return any(self.sunk(y, loc) for y in kids(x) if isinstance(y, (tuple, list)))

    def valside(self, x, loc, open=False):
        """`(a | f)`・`(a ; f)`(どちらの順でも)で、f が丸ごとの関数、a が関数になりえない値なら a。違えば None。
        open: 実引数が消えて口の開いたまま残りうる呼び `(g (f x))` も a に数える(残れば関数が 2 つで `!_`。後ろに取る項が無い所だけ)"""
        def semi(y):
            u = unb(y); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
            return h[0] == "id" and h[1] in self.fns and h[1] not in loc and len(u[1]) > len(self.fns[h[1]][0]) and not self.fnform(u, loc) and all(not self.mayfn(z, loc) or semi(z) for z in u[1][1:])
        def val(y):                                            # 入れ子の `((f x) ; (g x))` は、どの辺も値なら値
            u = unb(y); return not self.mayfn(y, loc) or open and (semi(y) or u[0] == "bin" and len(u) == 4 and u[1] in ("|", ";") and val(u[2]) and val(u[3]))
        x = unb(x)
        if x[0] != "bin" or len(x) != 4 or x[1] not in ("|", ";"): return None
        for i in (2, 3):
            a, b = x[i], x[5 - i]
            if not val(a): continue
            if self.whole(b, loc): return None if self.noisy(b) else a
            v = self.valside(b, loc, open)                     # `a | (b | f)` の値の辺は `a | b`
            if v is not None: return ("block", x[:2] + ((a, ("block", v)) if i == 2 else (("block", v), a)))
        return None

    def ident(self, y, loc):
        """恒等射 `_` と、その名前 `i : _` か"""
        u = unb(y); return u in HOLES or u[0] == "id" and len(u) == 2 and u[1] in self.vals and u[1] not in loc and unb(self.vals[u[1]]) in HOLES

    def whole(self, y, loc):
        """必ず残る丸ごとの関数か: 関数の名前・節・恒等射・数の実引数で口の残る適用・関数だけを並べた合成 `(inc dbl)` と、それを右辺に持つ名前。
        論理の演算子の辺は評価する所なので、既定値の口だけが開いた適用(埋まって値になる)と、実引数が全部 `!_` で消えうる適用 `(add (f x))`(`!_` になる)は、数えない"""
        u = unb(y)
        if u[0] == "sec" or self.ident(u, loc): return True
        if u[0] == "id":
            if u[1] in loc: return False
            if u[1] in self.fns: return not any(optional(q) for q in self.fns[u[1]][0])
            if u[1] not in self.vals or u[1] in self.busy: return False
            self.busy.add(u[1])
            try: return self.whole(self.vals[u[1]], {})
            finally: self.busy.discard(u[1])
        h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in self.fns or h[1] in loc: return False
        as_ = u[1][1:]
        if all(self.whole(z, loc) for z in as_): return True      # 関数だけを並べた合成
        return not any(optional(q) for q in self.fns[h[1]][0]) and len(as_) < len(self.fns[h[1]][0]) and all(not self.mayfn(z, loc) and self.kind(z, loc) == "s" for z in as_) and any(self.level(z, loc) < 2 for z in as_)

    def plain_addr(self, x):
        """番地が字面(とその足し引き)だけ: 読むのは数で、関数の番地の呼びではない"""
        x = unb(x)
        if x[0] == "lit": return True
        if x[0] == "id": return x[1] in self.vals and x[1] not in self.busy and self.plain_addr(self.vals[x[1]])
        return x[0] == "bin" and len(x) == 4 and x[1] in ("+", "-", "*") and (self.plain_addr(x[2]) or self.plain_addr(x[3]))

    def cut(self, x, loc):
        """数の字面だけの器の、字面の位置からの切り出し `vs ' 1~` に残る要素の節の並び。違えば None"""
        q = unb(x[3]) if x[0] == "bin" and len(x) == 4 and x[1] == "'" else ("",)
        if q[:2] != ("post", "~") or len(q) != 3: return None
        i = unb(q[2]); i = -unb(i[1])[1] if i[0] == "neg" and unb(i[1])[0] == "lit" else i[1] if i[0] == "lit" else None; e = self.elems(x[2], loc)
        return None if e is None or type(i) is not int else e[i:] if -len(e) <= i < len(e) else []

    def elems(self, x, loc):
        """数の字面だけの平らな器(とその名前)なら、要素の節の並び"""
        x = unb(x); e = self.cut(x, loc)
        if e is not None and len(e) > 1: return e
        if x[0] == "lift1" and self.known(x[1]) is False: return [unb(x[1])]      # 前もって解いた、長さ 1 の器
        if x[0] == "id" and x[1] in self.vals and x[1] not in loc and x[1] not in self.busy:
            self.busy.add(x[1])
            try: return self.elems(self.vals[x[1]], {})
            finally: self.busy.discard(x[1])
        if x[0] == "bin" and len(x) == 4 and x[1] == "&" and self.known(x[2]) is False: return self.elems(x[3], loc)
        if x[0] in ("seq", "prod") and len(x) == 2 and isinstance(x[1], list) and len(x[1]) >= 2:
            out = [unb(y) for y in x[1] if not self.void(y, loc)]
            if len(out) < 2: return None
            if all(y[0] == "lit" and len(y) == 2 and type(y[1]) is int or y[0] == "neg" and unb(y[1])[0] == "lit" for y in out): return out
        return None

    def level1(self, x, loc):
        """必ず値になる数だけを並べた器(とその名前)か"""
        x = unb(x)
        if x[0] == "bin" and len(x) == 4 and x[1] == "&" and (self.known(x[2]) is False or self.level(x[2], loc) == 0): return self.level1(x[3], loc)
        if x[0] == "id" and x[1] in self.vals and x[1] not in loc and x[1] not in self.busy:
            self.busy.add(x[1])
            try: return self.level1(self.vals[x[1]], {})
            finally: self.busy.discard(x[1])
        return x[0] in ("seq", "prod") and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1 and not self.mayfn(x[1][0], loc) and all(self.kind(y, loc) == "s" and self.level(y, loc) < 2 for y in x[1])

    @told
    def count(self, x, loc):
        """要素の数が前もって決まる式なら、その数(数 1 つは 1)。分からなければ None"""
        if within(x): return 1
        x = unb(x); e = self.cut(x, loc)
        if e: return len(e)
        if x[0] == "lift1": return 1 if self.level(x, loc) < 2 else None
        if x[0] == "lift" and len(x) == 2: return 1 if self.level(x[1], loc) < 2 and not self.mayfn(x[1], loc) else None      # 1 段上げた器は 1 つの項
        if x[0] == "bin" and len(x) == 4 and x[1] == "&" and (self.known(x[2]) is False or self.level(x[2], loc) == 0 or self.sure and repr(x) in self.sure): return self.count(x[3], loc)      # `3 & vk`・`(@a) & vk` は vk
        if x[0] == "id" and x[1] in self.vals and x[1] not in loc and x[1] not in self.busy:
            self.busy.add(x[1])
            try: return self.count(self.vals[x[1]], {})
            finally: self.busy.discard(x[1])
        if x[0] in ("seq", "prod") and len(x) == 2 and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0])
            if x[0] == "seq" and is_map(h) and len(x[1]) > 1:      # 計算の写像 `[* 2,] x` は、受けた数と同じ数の要素(答えの消えうる割り算などは除く)
                return len(x[1]) - 1 if all(self.kind(y, loc) == "s" and self.level(y, loc) < 2 for y in x[1][1:]) and (h[2] in ("+", "-", "*") or h[1] == "mapf") and not self.fades(h, loc) else None
            if x[0] == "seq" and h[0] == "id" and h[1] in self.fns and h[1] not in loc:
                ps, body = self.fns[h[1]][:2]; b = unb(body)
                if self.kind(x, loc) == "s": return 1 if self.level(x, loc) < 2 else None
                if len(ps) == 1 and ps[0][0] == "destr" and isinstance(ps[0][2], str) and b == ("id", ps[0][2]):      # `tl : [a ~r] ? r`
                    ns = [self.count(a, loc) for a in x[1][1:]]; return sum(ns) - len(ps[0][1]) if ns and None not in ns and sum(ns) > len(ps[0][1]) else None
                if len(ps) != len(x[1]) - 1 or any(q[0] != "name" or optional(q) for q in ps) or any(self.count(a, loc) != 1 for a in x[1][1:]) or h[1] in self.busy or b[0] not in ("seq", "prod"): return None
                self.busy.add(h[1])
                try: return self.count(b, {q[1]: ("s", 0, False) for q in ps})
                finally: self.busy.discard(h[1])
            if self.mayfn(h, loc) or x[0] == "prod" and any(self.kind(y, loc) != "s" for y in x[1]): return None      # 器の辺がある積 `(vs ' 2~) , x` は、器を並べた器で、口には辺が丸ごと入る
            ns = [self.count(y, loc) for y in x[1]]; return None if None in ns else sum(ns)
        return 1 if self.kind(x, loc) == "s" and self.level(x, loc) < 2 else None

    @told
    def least(self, x, loc):
        """並びの項として積まれる要素の数の下限(数 1 つは 1。`!_` になりうる物は 0)"""
        n = self.count(x, loc)
        if n is not None: return n
        if self.level(x, loc) == 2: return 0
        x = unb(x)
        if x[0] == "id" and x[1] in self.vals and x[1] not in loc and x[1] not in self.busy:
            self.busy.add(x[1])
            try: return self.least(self.vals[x[1]], {})
            finally: self.busy.discard(x[1])
        if x[0] == "prod": return max(1, sum(self.level(y, loc) < 2 for y in x[1]))      # 器の辺は、丸ごとで 1 つの要素
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1:
            h = unb(x[1][0])
            if is_map(h) and not self.fades(h, loc): return max(1, sum(self.least(y, loc) for y in x[1][1:]))      # 答えの消えない写像は、要素の数を変えない
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc:
                ps, b = self.fns[h[1]][0], unb(self.fns[h[1]][1])
                if b[0] in ("seq", "prod") and all(q[0] == "name" and not optional(q) for q in ps) and len(ps) == len(x[1]) - 1 and all(self.kind(a, loc) == "s" for a in x[1][1:]) and h[1] not in self.busy:      # 並びを答える関数 `tw : n ? n (n + 1)`
                    self.busy.add(h[1])
                    try: return max(1, self.least(b, {q[1]: ("s", 0, False) for q in ps}))
                    finally: self.busy.discard(h[1])
            elif not self.mayfn(h, loc): return max(1, sum(self.least(y, loc) for y in itertools.takewhile(lambda y: not self.mayfn(y, loc), x[1])))      # 並びの途中の関数は、後ろの項を取るか、消える(`(5 g)` は 5、`(5 g 3)` は 5 と g 3)
        return 1

    def solo(self, x, loc, seen=None):
        """器を答えると見た関数の呼びが、数 1 つを答えることもあるか: 書いた並びの、残りの器が空で、項が 1 つだけ残る(`h : [a ~r] ? (g a) r` の `h [5]` は 6。R24)。
        着ける関数を 1 度ずつ見る(呼ぶ道ごとにたどると、密に呼び合う関数で終わらない)"""
        seen = set() if seen is None else seen
        u = unb(x); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in self.fns or h[1] in loc: return False
        ps, body = self.fns[h[1]]; low, inner = {}, self.locs(h[1])
        if ps and ps[-1][0] == "destr" and isinstance(ps[-1][2], str): low[ps[-1][2]] = max(0, sum(self.least(a, loc) for a in u[1][len(ps):]) - len(ps[-1][1]))      # 残りの器の、必ずある要素の数
        thin = {n for q in ps[:-1] if q[0] == "destr" for n in q[1]} if any(self.level(a, loc) == 2 for a in u[1][1:]) else ()      # 席を取った `!_` でありうる、最後でない括りの名前(`bl : [a] y ? a y a` の `bl (3 < 2) 5` は 5)
        if (h[1], *low.values(), bool(thin)) in seen: return False
        seen.add((h[1], *low.values(), bool(thin)))
        def row(b):
            b = unb(b)
            if b[0] == "cases": return any(row(v) for _, v in b[1])
            if b[0] != "seq" or len(b) != 2 or not isinstance(b[1], list) or len(b[1]) < 2: return False
            if self.mayfn(b[1][0], inner): return self.solo(b, inner, seen)
            n, box = 0, False
            for y in b[1]:
                v = unb(y); v = unb(v[2]) if v[:2] == ("post", "~") and len(v) == 3 else v
                if v[0] == "id" and v[1] in low: n += low[v[1]]; box = True
                elif v[0] == "id" and v[1] in thin: box = True
                elif self.kind(v, inner) == "s": n += self.level(v, inner) < 2
                else: n += self.least(v, inner); box = True
            return box and n < 2
        return row(body)

    @told
    def arms(self, x, read, sure):
        """枝 x の値を、順に read で読んだ答え。sure: 枝の値を読む間は、条件に立った式が必ずあると見る"""
        out = []
        for c, v in x[1]:
            old = self.sure; self.sure = old if c is None or not sure else old | {repr(unb(c))}
            try: out.append(read(v))
            finally: self.sure = old
        return out

    def mayfn(self, x, loc, sure=False):
        """関数の値でありうるか"""
        if within(x): return False
        x = unb(x); k = x[0]
        if k == "block" and x[1][:2] == ("post", "~"): return self.mayfn(x[1][2], loc, sure)
        if k in ("lit", "neg", "abs", "norm", "cmp", "struct", "addr", "lift1", "vec"): return False      # `$f` は番地の値
        if k == "not": return x in HOLES
        if k == "lift" and len(x) == 2: return self.mayfn(x[1], loc, sure)      # 1 段上げた器は値
        if k == "id":
            if x[1] in loc: return loc[x[1]][2]
            if x[1] == "__": return False
            if x[1] in self.vals and x[1] not in self.busy:
                self.busy.add(x[1])
                try: return self.mayfn(self.vals[x[1]], {}, sure)
                finally: self.busy.discard(x[1])
            return True
        if k == "bin" and len(x) == 4:
            if x[1] not in ("|", "&", ";", "#"): return False
            l, r = self.mayfn(x[2], loc, sure), self.mayfn(x[3], loc, sure)
            if l == r or x[1] not in ("|", ";"): return l or r
            f, a = (x[2], x[3]) if l else (x[3], x[2]); return not (self.firm(a, loc) and (x[1] == "|" and not l or self.whole(f, loc) and not self.noisy(f)))      # 必ず残る値は、関数に勝つ(beats)
        if k == "input": return not self.plain_addr(x[1])
        def left(ys):                                          # 値が必ず残る並び・積では、余った関数は消える(`5 inc` は 5、`5 , inc` は 5)
            return any(self.mayfn(y, loc, sure) for y in ys) and not any(self.level(y, loc) < 2 and not self.mayfn(y, loc) for y in ys)
        if k == "prod": return left(x[1])
        if k == "cases": return any(self.arms(x, lambda v: self.mayfn(v, loc, sure), cut_early(x)))
        if k == "seq" and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0])
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc: return self.fnform(x, loc) or self.mayopen(x, loc, sure) or any(isinstance(a, tuple) and self.mayfn(a, loc, sure) for a in x[1][1:])
            if is_fold(h) and len(x[1]) > 1: return any(self.mayfn(y[2] if y[:2] == ("post", "~") else y, loc, sure) for y in x[1][1:])      # 当てた畳み `[+] xs` は、xs が空なら `!_`(関数は残らない)
            return left(x[1])
        return True

    def boxed(self, x, loc):
        """器を返す関数の呼びで、答えが空にもなりうるか(`(tl xs) + 1` は、空なら 1)"""
        h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and x[1] else x
        return h[0] == "id" and h[1] in self.fns and h[1] not in loc and self.rk.get(h[1]) == "l" and h[1] not in self.slim and len(x[1]) - 1 <= len(self.fns[h[1]][0]) and all(optional(q) for q in self.fns[h[1]][0][len(x[1]) - 1:]) and self.level(x, loc) == 2      # 足りない口は、既定値で埋まる所だけ

    def loses(self, h, loc):
        """写像の点なし h が、受けた物の答えを落としうるか(R50 の `F a , F b` と V4): 0 落とさない・1 溢れの時だけ・2 選択写像・0 で割る `[/ v,]`・答えが `!_` になりうる関数の `[f,]`"""
        if h[1] == "mapf": return self.level(("seq", [unb(h[3]), ("lit", 1)]), loc)
        if h[2] in SECOPS[5:]: return 2
        d = unb(h[3]); neg = d[0] == "neg"; d = unb(d[1]) if neg else d
        if h[2] in ("/", "%"): return 2 if h[1] != "right" or d[0] != "lit" or not d[1] else int(neg)
        return 0 if h[2] in ("&", "|") else 1

    def fades(self, h, loc): return self.loses(h, loc) == 2

    def alone(self, x, loc):
        """数 1 つを写した計算の写像 `[f,] x`・`[/ v,] x` の、写した値の式 `(f x)`。違えば None"""
        u = unb(x); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) == 2 else ("",)
        if not is_map(h) or h[1] != "mapf" and h[2] not in SECOPS[:5] or self.kind(u[1][1], loc) != "s" or self.mayfn(u[1][1], loc) or self.level(u[1][1], loc) == 2: return None
        return ("block", ("seq", [unb(h[3]), u[1][1]]) if h[1] == "mapf" else two_term(h, u[1][1]))

    def short(self, x, loc):
        """要素の数の分かる器を渡しても、口が埋まらない呼び `u (tl (x 2))`(`u : x [a b] ? …`)か。尽きた器は、後ろの `[~r]` の口も埋めない"""
        x = unb(x); h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in self.fns or h[1] in loc: return False
        ps, as_ = self.fns[h[1]][0], x[1][1:]
        if len(ps) < 2 or any(optional(q) for q in ps) or not any(self.kind(a, loc) == "l" or unb(a)[0] == "lift" for a in as_) and not any(q[0] == "destr" for q in ps) or any(unb(a)[0] == "post" or self.mayfn(a, loc) for a in as_): return False      # 名前だけの仮引数の関数に、数だけを渡す形は、後の段が数える
        ns = [self.count(a, loc) or (1 if unb(a)[0] == "lift" and not self.mayfn(unb(a)[1], loc) or self.kind(a, loc) == "s" else None) for a in as_]; return None not in ns and sum(ns) < len(ps)

    def tails(self, f):
        """器の残りをそのまま答える関数 `tl : [a ~r] ? r` か"""
        ps, b = self.fns[f][:2]; return len(ps) == 1 and ps[0][0] == "destr" and isinstance(ps[0][2], str) and unb(b) == ("id", ps[0][2])

    def leaves(self, x, loc):
        """長さの分かる器の、尽きない残り `tl vs`(`tl : [a ~r] ? r`)か"""
        f = unb(x[1][0])[1]; ps = self.fns[f][0]
        if self.left is None or not self.tails(f): return False
        m = self.left.get(id(x))
        if m is None or m[0] is not x or m[1] is not loc: m = self.left[id(x)] = (x, loc, self.kind(x, loc) == "l" and bool(self.count(x, loc)))      # 入れ子の `tl (tl …)` で、同じ節を何度も数えない
        return m[2]

    # ---- `!_` になりうるか: 0 ならない・1 計算の溢れの時だけ・2 なりうる
    @told
    def level(self, x, loc):
        if within(x): return 0
        x = unb(x); k = x[0]
        if self.sure and repr(x) in self.sure: return 0
        if k == "block" and x[1][:2] == ("post", "~"): return self.level(x[1][2], loc)
        if k == "lit": return 2 if isinstance(x[1], (str, list)) and len(x[1]) == 0 else 0
        if k == "vec": return 0
        if k == "id":
            if x[1] in loc: return loc[x[1]][1]
            if x[1] in self.fns: return 0
            if x[1] in self.vals and x[1] not in self.busy:
                self.busy.add(x[1])
                try: return self.level(self.vals[x[1]], {})
                finally: self.busy.discard(x[1])
            return 2
        if k in ("norm", "struct", "addr", "lam", "sec"): return 0
        if k in ("lift1", "lift") and len(x) == 2: return self.level(x[1], loc)
        if k in ("neg", "abs"): return self.level(x[1], loc) if unb(x[1])[0] == "lit" else 2 if self.kind(x[1], loc) == "l" else max(1, self.level(x[1], loc))      # 器の算術は `!_`
        if k == "input": return self.level(x[1], loc)
        if k == "prod": return min(self.level(y, loc) for y in x[1]) if x[1] else 2
        if k == "cases" and (cut_early(x) or x[2:3] != ("nofall",) and S.decided(x)):      # 前の段が分けた枝: 選んだ枝の値が、そのまま答え
            return max(self.arms(x, lambda v: self.level(v, loc), True) + [2] * (x[1][-1][0] is not None))
        if k == "cases": return 2 if x[1][-1][0] is not None else self.level(x[1][-1][1], loc)
        if k == "cmp":
            u = self.known(x) if not any(self.fnform(y, loc) for y in x[1]) else True
            return 2 if u is None or u else 0
        if k == "bin" and len(x) == 4:
            u = self.known(x)
            if u is not None: return 2 if u else 0
            l, r = (2 if x[1] in ("+", "-", "*", "/", "%", "&", "'") and self.fnform(y, loc) else self.level(y, loc) for y in x[2:])      # 演算の辺に残った関数は `!_`(R76)
            if x[1] in ("+", "-", "*", "/", "%") and (self.kind(x[3], loc) == "l" or x[1] in ("+", "-", "%") and self.kind(x[2], loc) == "l"): return 2      # 器の算術は `!_`(片方が `!_` なら、もう片方)
            if x[1] == "|": return min(l, r)
            if x[1] == "&": return max(l, r)
            if x[1] == "*" and self.kind(x[2], loc) == "l":      # 器の繰り返し `(tw x) * n` は、n が正の数の字面でなければ空になりうる(器のほうが消えれば、数の n)
                q = unb(x[3]); return max(1, l if l < 2 else 1) if q[0] == "lit" and type(q[1]) is int and q[1] > 0 else 2
            if x[1] in ("+", "-", "*"): return max(1, min(l, r))      # 算術は `!_` が両側で単位: どちらも `!_` の時だけ `!_`(と、溢れ)
            if x[1] in ("/", "%"):
                d = unb(x[3]); d = unb(d[1]) if d[0] == "neg" else d
                return 1 if d[0] == "lit" and type(d[1]) in (int, float) and d[1] not in (0, 1) else 2
            if x[1] == "~": return max(l, r)
            if x[1] == "#": return l                             # 書いた番地が答え
            if x[1] == "'":
                e = self.elems(x[2], loc); q = unb(x[3])
                if self.cut(x, loc): return 0
                if e is not None and q[0] == "lit" and type(q[1]) is int and -len(e) <= q[1] < len(e): return 0
            return 2
        if k == "seq" and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0]); e = self.two(x, loc)
            if e is not None: return 2 if len(x[1]) == 2 and self.level(x[1][1], loc) == 2 else self.level(e, loc)
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc:
                ps, n = self.fns[h[1]][0], len(x[1]) - 1
                if any(isinstance(y, tuple) and y[0] in ("post", "hole", "not") for y in x[1][1:]): return 2
                if n < len(ps): return 2 if any(optional(q) for q in ps) or n == 0 else 0
                if self.leaves(x, loc): return 0
                if any(q[0] == "destr" and q[1] and self.kind(y, loc) == "l" for q, y in zip(ps, x[1][1:])): return 2      # 括りの名前が器になりうる: 本体の算術が `!_`(`gb : [x] ? x + 1` の `gb [1 2]`)
                l2 = self.whole_in(h[1], x[1][1:], loc)
                if l2 is None and any(optional(q) for q in ps) and sum(self.kind(y, loc) != "s" for y in x[1][1:]) > 1: return 2      # 器が 2 つ: 前の器が値の口を埋め、後ろの器が既定値の口に丸ごと入りうる
                return max([self.inside(h[1], self.level, l2) if l2 else self.rv[h[1]]] + [self.level(y, loc) for y in x[1][1:]])
            if h[0] == "input" and not self.plain_addr(h[1]): return 2      # 番地で呼ぶ `@f x`: 答えは分からない
            if is_map(h) and len(x[1]) > 1:      # 写像の点なし: 答えの消えうる写像は、残る要素が無ければ空。ほかは、実引数が全部消えれば空
                return 0 if h[2] == "|" else max(self.loses(h, loc), min(self.level(y, loc) for y in x[1][1:]))
            if h[0] == "sec" and h[1] == "fold" and len(x[1]) > 1:      # 畳み `[=] x 4` は外れれば `!_`。足し引き・掛けは、実引数が全部消えた時と、溢れだけ
                if h[2] in ("/", "%") and len(x[1]) > 2 and all(unb(y)[0] == "lit" and type(unb(y)[1]) is int and unb(y)[1] > 1 for y in x[1][2:]): return max(1, self.level(x[1][1], loc))
                if len(x[1]) > 2 and any(self.kind(y, loc) == "l" for y in x[1][1:]): return 2      # 器を混ぜた計算 `[+] 1 xs` は、器があれば `!_`
                return max(1, min(self.level(y, loc) for y in x[1][1:])) if h[2] in ("+", "-", "*") else 2
            return min(self.level(y, loc) for y in x[1])
        return 2

    def noisy(self, x, loc=()):
        """書き込み・装置の読みを含む式か(そういう関数の呼びも)。いつも `!_` でも、項を落とすと、外への働きまで消える"""
        return self.does(x, self.louds, lambda y: y[0] == "bin" and len(y) == 4 and y[1] == "#" or y[0] == "input" and self.dev)

    def deeds(self, x, loc):
        """x を計算すると起きる外への働き(書き込み・装置の読み)を、起きる順に、式の並びで。呼ぶ関数が外へ何もしなければ、実引数だけを見る(実引数は、いつも書いた順に全部計算する)。
        途中の項が関数でありうる並び `add (wb (x > 3)) 5` は、残った関数が後ろの項に当たって走りうるので、丸ごと"""
        if isinstance(x, list): return [z for y in x for z in self.deeds(y, loc)]
        if not isinstance(x, tuple) or not x or not self.noisy(x) or x[0] == "id" and x[1] in self.fns and x[1] not in loc: return []      # 関数の名前だけなら、走らない
        if x[0] == "block": return self.deeds(x[1], loc)
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1 and not any(self.mayfn(y, loc) for y in x[1][1:-1]):
            h = unb(x[1][0]); call = h[0] == "id" and h[1] in self.fns and h[1] not in loc
            if call and not self.noisy(h) and unb(x[1][-1])[0] != "id": return self.deeds(x[1][1:], loc)
            if not call and not any(self.mayfn(y, loc) for y in (h, x[1][-1])): return self.deeds(x[1], loc)
        return [x]

    def reads(self, x, loc=()):
        """メモリ(装置も)を読む式か(そういう関数の呼びも)"""
        return self.does(x, self.peeks, lambda y: y[0] == "input")

    def does(self, x, memo, hits):
        """hits の当たる節を含む式か(そういう関数の呼びも)。memo: 関数 → 答え"""
        def walk(y, out):
            if isinstance(y, list): return any(walk(z, out) for z in y)
            if not isinstance(y, tuple) or not y: return False
            if hits(y): return True
            if y[0] == "id" and len(y) == 2 and y[1] in self.fns: out.add(y[1])
            return any(walk(z, out) for z in kids(y) if isinstance(z, (tuple, list)))
        def inner(f):
            if f not in memo:
                done, todo, hit = {f}, [f], False
                while todo and not hit:
                    new = set(); g = todo.pop(); hit = memo.get(g) or walk(self.fns[g][1], new); todo += new - done; done |= new
                memo[f] = bool(hit)
            return memo[f]
        fs = set(); return walk(x, fs) or any(inner(f) for f in fs)

    def hasty(self, c, x):
        """式 x の中の c を先に読むと、x の中で c より前にある書き込みの、書く前の値を見てしまうか(c はメモリを読む式)"""
        if not self.reads(c) or not self.noisy(x): return False
        parts, seen = set(), set(); wrote = [False]
        def flat(y):
            """括りと、後の段への印を除いた式"""
            if isinstance(y, list): return [flat(z) for z in y]
            if not isinstance(y, tuple) or not y: return y
            return flat(y[1]) if y[0] == "block" else tuple(flat(z) if isinstance(z, (tuple, list)) else z for z in y)
        def atoms(y):
            if y[0] in ("bin", "norm") and (y[0] == "norm" or len(y) == 4 and y[1] in ("&", "|", ";")):
                for z in y[1:] if y[0] == "norm" else y[2:]: atoms(z)
            elif self.reads(y): parts.add(repr(y))
        def go(y):
            """読む順にたどって、書き込みの後で、先に読む式に着くか"""
            if isinstance(y, list): return any([go(z) for z in y])
            if not isinstance(y, tuple) or not y: return False
            k = repr(y); late = k in parts and wrote[0]
            if k in parts: seen.add(k)
            late = any([go(z) for z in kids(y) if isinstance(z, (tuple, list))]) or late
            if y[0] == "bin" and len(y) == 4 and y[1] == "#" or y[0] == "seq" and isinstance(y[1], list) and y[1] and y[1][0][0] == "id" and self.noisy(y[1][0]): wrote[0] = True      # 書くのは、項を読んだ後
            return late
        atoms(flat(c)); return go(flat(x)) or not parts <= seen      # 直した後の式で、x の中のどこに当たるか分からなければ、先に読まない

    def acts(self, x, loc):
        """どの枝を通っても必ず走る、書き込み・装置の読みの数。(式か関数の名前) → 回数。走るかどうかが値で決まる呼び(`wr (x > 5)`)は数えない"""
        if isinstance(x, list): return sum((self.acts(y, loc) for y in x), collections.Counter())
        if not isinstance(x, tuple) or not x: return collections.Counter()
        if x[0] == "cases" and isinstance(x[1], list):
            n = collections.Counter()
            for c, v in reversed(x[1]): n = self.acts(v, loc) & n if c is not None else self.acts(v, loc); n += self.acts(c, loc) if c is not None else collections.Counter()
            return n
        if x[0] == "bin" and len(x) == 4 and x[1] in ("|", "&"): return self.acts(x[2], loc) + (self.acts(x[3], loc) if x[1] == "&" and self.level(x[2], loc) < 2 else collections.Counter())
        n = sum((self.acts(y, loc) for y in kids(x) if isinstance(y, (tuple, list))), collections.Counter())
        if x[0] == "bin" and len(x) == 4 and x[1] == "#" or x[0] == "input" and self.dev: n[repr(x)] += 1
        if x[0] == "seq" and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0])
            if h[0] == "id" and h[1] in self.fns and h[1] not in loc and self.noisy(h) and not any(self.level(a, loc) == 2 for a in x[1][1:]): n[h[1]] += 1
        return n

    def void(self, x, loc):
        """いつも `!_` と分かり、落としてもよい式か(字面だけの式と、そういう定義の名前)"""
        x = unb(x)
        if x == ("id", "__"): return True
        if x[0] == "id" and x[1] in self.vals and x[1] not in loc and x[1] not in self.busy:
            self.busy.add(x[1])
            try: return self.void(self.vals[x[1]], {})
            finally: self.busy.discard(x[1])
        if x[0] in ("bin", "cmp") and self.noisy(x): return False
        if x[0] == "bin" and len(x) == 4:
            if x[1] == "&" and (self.void(x[2], loc) or self.void(x[3], loc)): return True
            if x[1] in ("|", "+", "-", "*") and self.void(x[2], loc) and self.void(x[3], loc): return True
        if x[0] == "cmp" and (all if len(x[2]) == 1 and x[2][0] in ("!=", "!==") else any)(self.void(y, loc) for y in x[1]): return True      # `!=` は、片方だけ `!_` なら有る方(#313 の問1 ウ)
        return self.known(x) is True

    def known(self, x):
        """字面だけの式なら、`!_` かどうか。ほかは None"""
        def lit(y):
            y = unb(y)
            if y[0] == "lit": return True
            if y[0] in ("neg", "abs"): return lit(y[1])
            if y[0] == "cmp": return all(lit(z) for z in y[1])
            return y[0] == "bin" and len(y) == 4 and y[1] in ("+", "-", "*", "/", "%", "&", "|", ";") and lit(y[2]) and lit(y[3])
        if not lit(x): return None
        v = S.quiet_ev(x, S.Env())
        return None if v is None else bool(S.is_unit(v))


class Nums:
    """器の入った器を作る式がどこかにあるプログラム(Info.flat でない)で、値が数・文字か、それだけを並べた器か、`!_` と分かる式を見分ける(flat)。
    どの関数も、口に来る物(ins)と答え(outs)はそうだと置いて、そうでない所から崩す"""
    def __init__(self, nodes, info, text=False):
        self.text = text                                        # 文字列も、文字だけを並べた器と見る(文字列の要素は、どれも 1 文字)
        self.info = info; fns = info.fns; self.outs = set(fns); self.memo = {}; self.given = True      # given: 仮引数の名前に渡す物が、どこでも数や数だけの器か(実引数に来た、口の残る適用が受ける物)
        self.ins = {f for f, (ps, _) in fns.items() if not any(q[0] != "name" and (q[0] != "destr" or any(q[3:5])) or q[0] == "name" and optional(q) and not self.flat(q[2], {}, None) for q in ps)}
        tops = [(d[2], {}, None, False) if d[0] == "def" and len(d) > 2 else (d, {}, None, True) for d in (n[1] if n[0] == "export" else n for n in nodes) if not (d[0] == "def" and d[1] in fns)] + [(b, info.locs(f), f, True) for f, (_, b) in fns.items()]
        self.brk = {f for f, (ps, _) in fns.items() if any(q[0] == "destr" and q[1] for q in ps)}      # 括りに名前のある口を持つ関数
        self.deep = set()                                       # 最後の括りの口 `[~t]` に、器が丸ごと 1 つの項で入りうる関数(t だけが、器の入った器でありうる。Info.lump)
        while True:
            n = len(self.ins) + len(self.outs) - len(self.deep) + self.given; self.memo.clear()
            for t in tops: self.scan(*t)
            self.outs = {f for f in self.outs if self.flat(fns[f][1], info.locs(f), f)}
            if len(self.ins) + len(self.outs) - len(self.deep) + self.given == n: break

    def of(self, info):
        """同じ中身の表を、info に付けた物"""
        new = object.__new__(Nums); new.__dict__.update({n: _copied(v) for n, v in self.__dict__.items()}); new.info = info; new.memo = {}
        return new

    def flat(self, x, loc, f):
        """関数 f の本体(いちばん外なら None)の式 x が、数・文字か、それだけを並べた器か、`!_` と分かるか"""
        i = self.info; x = unb(x); k = x[0]
        def all_(ys): return all(self.flat(y, loc, f) for y in ys)
        if k == "block": return self.flat(x[1], loc, f)         # 閉じた流れ `(x~)`(後の段では、印の付いた括りも)
        if k == "lit": return type(x[1]) in (int, float) or isinstance(x[1], S.Char) or self.text and isinstance(x[1], str) or isinstance(x[1], list) and all(type(e) in (int, float) for e in x[1])
        if k == "id":
            if x[1] in loc: return len(loc[x[1]]) == 3 and f in self.ins and not (f in self.deep and i.fns[f][0][-1][2:3] == (x[1],))
            if x[1] == "__" or x[1] in i.fns or x[1] not in i.vals: return x[1] == "__"
            if x[1] not in self.memo: self.memo[x[1]] = False; self.memo[x[1]] = self.flat(i.vals[x[1]], {}, None)
            return self.memo[x[1]]
        if k == "norm": return True
        if k in ("neg", "abs", "lift1"): return all_(x[1:2])
        if k == "cmp": return all_(x[1])
        if k == "cases": return all_(v for _, v in x[1])
        if k == "post": return all_(x[2:3])
        if k == "input": return i.plain_addr(x[1])
        if k in ("prod", "lift"): ys = x[1] if k == "prod" else x[1:2]; return all(i.kind(y, loc) == "s" for y in ys) and all_(ys)
        if k == "bin" and len(x) == 4: return all_(x[2:3]) if x[1] == "'" else x[1] != "@" and (x[1] not in ("*", "/", "^") or i.kind(x[2], loc) == "s") and all_(x[2:])
        if k == "seq" and isinstance(x[1], list) and x[1]:
            h, as_ = unb(x[1][0]), x[1][1:]
            if h[0] == "id" and h[1] in i.fns and h[1] not in loc: return h[1] in self.outs and all_(as_)
            if h[0] == "sec" and h[1] == "mapf": g = unb(h[3]); return g[0] == "id" and g[1] in self.outs and g[1] not in loc and i.rk[g[1]] == "s" and all_(as_)
            if h[0] == "sec": return (h[3] is None or i.kind(h[3], loc) == "s" and all_([h[3]])) and all_(as_)
            def left(y): u = unb(y); return u[0] == "id" and u[1] in self.outs and u[1] not in loc      # 並びに残った関数は、後ろの数か、数だけの器を取る
            g = unb(h[1][0]) if h[0] == "seq" and isinstance(h[1], list) and h[1] else h
            return (h[:2] == ("post", "~") or not i.mayfn(h, loc) or g[0] == "id" and g[1] in i.fns and g[1] not in loc) and all(left(y) or self.flat(y, loc, f) for y in x[1])      # 口の開いた関数は撒けない(G7): 撒いた頭 `(rv t~)~ h` は、後ろの項を取らない
        return False

    def drop(self, f):
        if f not in MADE: self.ins.discard(f)                   # streams の包みには、数と、数だけの器しか渡さない

    def row(self, ys, loc, f, nxt):
        """並びの項 ys。項に残った関数は、後ろの項を取る"""
        for y in reversed(ys): self.scan(y, loc, f, nxt); nxt = nxt and self.flat(y, loc, f)

    def scan(self, x, loc, f, nxt=False):
        """口に、数や数だけの器でない物が来うる関数を、ins から外す。nxt: x が口の開いたまま残っても、後から来る物は数や数だけの器か(答え・演算の項に残った関数は `!_`。R125・R76)"""
        i = self.info
        if isinstance(x, list):
            for y in x: self.scan(y, loc, f)
            return
        if not isinstance(x, tuple) or not x: return
        if x[0] == "id" and len(x) == 2:
            if x[1] not in loc and not nxt: self.drop(x[1])       # 呼びの頭でない所に書いた関数: 何を渡されるか分からない
            return
        if x[0] == "block": return self.scan(x[1], loc, f, nxt)
        if x[0] == "post" and len(x) == 3 and x[1] == "~": return self.scan(x[2], loc, f, nxt)
        if x[0] == "prod": return self.row(x[1], loc, f, nxt)
        if x[0] == "cases":
            for c, v in x[1]: self.scan(c, loc, f, True); self.scan(v, loc, f, nxt)      # 条件に残った関数は、当てられない
            return
        if x[0] in ("lam", "struct") and isinstance(x[1], list): loc = {**loc, **{n: ("?", 2, True, None) for q in x[1] if isinstance(q, tuple) and q for n in (names_of(q) if x[0] == "lam" else [q[0]])}}
        if x[0] == "seq" and isinstance(x[1], list) and len(x[1]) > 1:
            h, as_ = unb(x[1][0]), x[1][1:]; ok = all(self.flat(a, loc, f) for a in as_); g = unb(h[3]) if h[0] == "sec" and h[1] == "mapf" else h
            if g[0] == "id" and g[1] in i.fns and g[1] not in loc:
                ps = i.fns[g[1]][0]; must = sum(not optional(q) for q in ps)
                n = sum(i.level(unb(a)[2] if unb(a)[:2] == ("post", "~") else a, loc) < 2 for a in as_) if g[1] in self.brk else len(as_)      # 埋まる口の数(少なくとも)。空でない器を撒けば、1 つは埋まる
                if not ok or (n < must and not nxt if g is h else len(ps) != 1): self.drop(g[1])      # 口の残る適用は、後で何を渡されるか分からない
                if g is h and i.lump(g[1], as_, loc): self.deep.add(g[1])
                return self.row(as_, loc, f, nxt and self.given)
            if not ok and h[0] not in ("sec", "post") and i.mayfn(h, loc): self.ins &= MADE
            def own(y): return y[0] == "id" and y[1] in loc or any(own(z) for z in y if isinstance(z, tuple) and z)
            if not ok and h[0] in ("id", "sec") and own(h): self.given = False
            if h[0] != "sec" and (ok or not i.mayfn(h[2] if h[:2] == ("post", "~") else h, loc)): return self.row(x[1], loc, f, nxt)      # 頭に残った関数が取るのも、後ろの項
            if h[0] == "sec": self.scan(h, loc, f); return self.row(as_, loc, f, nxt)
        num = x[0] in ("neg", "abs", "cmp", "norm") or x[0] == "bin" and len(x) == 4 and x[1] in ("+", "-", "*", "/", "%", "'", "|", ";", "&")
        for y in (x[1] if x[0] == "cmp" else x[1:] if isinstance(x[0], str) else x): self.scan(y, loc, f, num)


class Rows:
    def __init__(self, nodes):
        self.nodes = nodes; self.info = Info(nodes, True); self.memo = {}; self.keep = []; self.defs = []; self.clones = {}; self.count = 0
        self.cur = None; self.cuts = set(); self.changed = False; self.dead = {}; self.drunk = {}; self.comma = {}; self.mixes = {}; self.forks = 0; self.shown = set(); self.inl = []; self.unsized = set(); self.done = []; self.rhs = None; self.spent = set()      # spent: 右辺を使う所で開いた値の定義
        fns = self.info.fns
        self.brk = {f for f, (ps, _) in fns.items() if any(q[0] == "destr" for q in ps)}
        self.dfl = {f for f, (ps, _) in fns.items() if any(optional(q) for q in ps)}
        self.names = set(fns) | set(self.info.vals); self.heads = set()      # 並びの頭に立つ名前
        self.rhss = {**{f: ("lam", ps, b) for f, (ps, b) in fns.items()}, **self.info.vals, **{n: r for n, r in {**NAMES, **S.READ_HEAD}.items() if n in self.info.vals}}      # 定義の右辺(R143 の「実体の結果を右辺に持つ名前」を見る)
        def scan(x):
            if isinstance(x, tuple) and x and x[0] == "seq" and isinstance(x[1], list) and len(x[1]) >= 2 and unb(x[1][0])[0] == "id": self.heads.add(unb(x[1][0])[1])
            for y in x:
                if isinstance(y, (tuple, list)): scan(y)
        scan(list(nodes))

    def notes(self):
        for f in sorted(self.unsized): unsized_note(f)

    def run(self):
        out = []
        for nd in self.nodes:
            d = nd[1] if nd[0] == "export" else nd
            if d[0] in ("import", "importspread", "opdef"): out.append(nd); continue
            if d[0] == "def":
                self.cur = d[1]; self.rhs = unb(d[2]); d2 = (d[0], d[1], self.walk(d[2], {}, True)) + tuple(d[3:])
            else: self.cur = None; d2 = self.walk(d, {}, True)
            out.append(("export", d2) if nd[0] == "export" else d2)
        i = 0
        while i < len(self.defs):                               # 本体の写しの中の並びも読む(読む間に写しが増えることもある)
            d = self.defs[i]; self.cur = d[1]; self.defs[i] = (d[0], d[1], self.walk(d[2], {}, True)); i += 1
        if not self.changed: return self.nodes
        res = self.done + self.defs + out
        if self.shown: res = self.show(res)
        return unspent(res, self.spent)

    def show(self, x):
        """書いた並び `(1 (db (ev 4)) 1)` を包んだ関数の呼びを、口が 2 つ以上ある関数の実引数に置いた所に、見える器の印を付ける(包んだだけで、長さの見えない器(R143)ではない)"""
        if isinstance(x, list): return [self.show(y) if isinstance(y, (tuple, list)) else y for y in x]
        if not isinstance(x, tuple) or not x: return x
        x = tuple(self.show(y) if isinstance(y, (tuple, list)) else y for y in x); h = unb(x[1][0]) if x[0] == "seq" and isinstance(x[1], list) and len(x[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in self.info.fns or len(self.info.fns[h[1]][0]) < 2: return x
        def wrapped(y): u = unb(y); return u[0] == "seq" and isinstance(u[1], list) and u[1][0][0] == "id" and u[1][0][1] in self.shown and not is_seen(y)
        return ("seq", [x[1][0]] + [seen(y) if isinstance(y, tuple) and wrapped(y) else y for y in x[1][1:]]) + tuple(x[2:])

    def gapped(self, y, loc):
        """口が埋まらないまま残った呼びか、それを右辺に持つ名前 `w : ca 5`(括りの口のある関数。名前だけの仮引数の関数は、後の段が数える)か"""
        u = unb(y)
        if u[0] != "id": return self.info.short(y, loc)
        return len(u) == 2 and u[1] in self.info.vals and u[1] not in loc and self.info.short(self.info.end(u[1]), {})      # `w : f vs` は、器の要素で口が埋まる

    def unused(self, y):
        """読んだ所を `!_` に置いた値の名前。ほかに引く所が無ければ、読み書きの無い右辺の定義は要らない"""
        u = unb(y)
        if u[0] == "id" and u[1] in self.info.vals and not self.info.noisy(self.info.vals[u[1]]): self.spent.add(u[1])

    # ---- 木をたどる
    def walk(self, x, loc, place=False, head=False):
        """place: 答えがそのまま返る所(根・本体・枝の値・定義の右辺)か。head: 並びの頭か(`(f 1 , w) 5` の `,` は当てる積で、辺は評価する所でない)"""
        if isinstance(x, list): return [self.walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "block" and len(x) == 2: return (x[0], self.walk(x[1], loc, place, head))
        if x[0] == "id" and place and x is not self.rhs and self.gapped(x, loc): self.changed = True; self.unused(x); return ("id", "__")      # 答えの所に残った関数は `!_`(R125)
        if x[0] == "cases" and isinstance(x[1], list):
            rows = []
            for c, v in x[1]:
                k = self.truth(self.walk(c, loc), loc) if c is not None else None
                if k is not None and unb(k) == ("id", "__") and unb(c) != ("id", "__") and not self.pins(v): self.changed = True; continue      # 条件がいつも `!_` と解けた枝 `(x 7) + 1 : …` は通らない
                old = self.info.sure
                if c is not None and cut_early(x) and self.dup(c): self.info.sure = old | {repr(unb(c))}      # 前の段が分けた枝の中では、分けた式は必ずある
                try: rows.append((k, self.walk(v, loc, place)))
                finally: self.info.sure = old
            return ("id", "__") if not rows else rows[0][1] if len(rows) == 1 < len(x[1]) and rows[0][0] is None else (x[0], rows) + tuple(x[2:])
        if x[0] == "lam" and x[1] is not None:
            hot = self.info.fnarg.get(self.cur) if not loc and self.cur in self.info.fns else None
            own = self.info.plocs(x[1], hot if hot is not None else (() if self.cur in self.cuts else None), self.cur if hot is not None and self.cur in self.info.nums else None)
            l2 = {**loc, **own} if loc else own
            return (x[0], [self.walk(q, l2) if q[0] == "name" and len(q) > 2 and isinstance(q[2], tuple) else q for q in x[1]], self.walk(x[2], l2, True)) + tuple(x[3:])
        if x[0] == "struct" and isinstance(x[1], list):
            l2 = dict(loc); l2.update({f[0]: ("?", 2, True) for f in x[1] if isinstance(f, tuple) and f and isinstance(f[0], str)})
            return (x[0], [tuple(self.walk(z, l2) if isinstance(z, (tuple, list)) else z for z in f) if isinstance(f, tuple) else f for f in x[1]]) + tuple(x[2:])
        if x[0] == "seq" and isinstance(x[1], list) and len(x[1]) >= 2: return self.once(x, loc, False, place)
        if x[0] == "addr" and len(x) == 2 and unb(x[1])[0] == "seq": return x      # `$(f a)` は、呼ばずに関数を指す
        if x[0] in ("bin", "cmp", "neg", "abs", "prod"):         # 演算の項に、口が埋まらないまま残った呼び `(u (tl (x 2))) | 9` は `!_`(R76)
            ys = x[1] if x[0] in ("cmp", "prod") else list(x[2:]) if x[0] == "bin" and len(x) == 4 else [x[1]] if len(x) == 2 else []; zs = [("block", ("id", "__")) if self.gapped(y, loc) and self.dup(y) else y for y in ys]
            if any(z is not y for z, y in zip(zs, ys)): self.changed = True; [self.unused(y) for z, y in zip(zs, ys) if z is not y]; x = (x[0], zs) + tuple(x[2:]) if x[0] in ("cmp", "prod") else x[:2] + tuple(zs) if x[0] == "bin" else (x[0], zs[0])
        if x[0] == "bin" and len(x) == 4 and x[1] == "'" and unb(x[3])[:1] == ("id",): return (x[0], x[1], self.walk(x[2], loc), x[3])
        if x[0] == "bin" and len(x) == 4 and x[1] == "&" and self.info.known(x[2]) is False and self.info.elems(x[3], loc) is not None:
            self.changed = True; return unb(self.walk(x[3], loc, place))      # `3 & (2 , 7)` は `2 , 7`。括りは外のだけ(重ねると、後の段が 1 つの項に数える)
        if x[0] == "bin" and len(x) == 4 and x[1] == "&" and not self.info.mayfn(x[2], loc): return (x[0], x[1], self.truth(self.walk(x[2], loc), loc), self.walk(x[3], loc))
        if x[0] == "bin" and len(x) == 4 and x[1] in ("+", "-", "*", "/", "%", "^", "<<", ">>", "&&", "||", ";;") or x[0] in ("cmp", "neg", "abs"):      # 演算の項に残った丸ごとの関数は `!_`(R76)。`(f inc (tw 3)) + 1` は 1
            for i, y in enumerate(x[1] if x[0] == "cmp" else x[2:] if x[0] == "bin" else [x[1]]):      # `((ev x) , 5) + 1`: 辺が 1 つだけ残れば、その値の計算
                p = self.parts(unb(y), loc)
                if p is None: continue
                def put(z): return ("cmp", x[1][:i] + [z] + x[1][i + 1:]) + tuple(x[2:]) if x[0] == "cmp" else x[:2 + i] + (z,) + x[3 + i:] if x[0] == "bin" else (x[0], z)
                if len(p) == 1: self.changed = True; return self.walk(put(p[0]), loc, place, head)
                return self.fork(p[0], lambda: self.walk(put(p[1]), loc, place, head), lambda: self.walk(put(p[2]), loc, place, head), loc, x)
            def gone(y):
                u = unb(y); return u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and self.dup(u) and any(self.info.mayfn(z, loc) for z in u[1][1:]) and self.isfn(u, loc)
            ys = x[1] if x[0] == "cmp" else list(x[2:]) if x[0] == "bin" else [x[1]]; zs = [("block", ("id", "__")) if gone(y) else self.valued(y, loc) for y in ys]
            if any(z is not y for z, y in zip(zs, ys)): self.changed = True; x = (x[0], zs) + tuple(x[2:]) if x[0] == "cmp" else x[:2] + tuple(zs) if x[0] == "bin" else (x[0], zs[0]) + tuple(x[2:])
        if x[0] == "bin" and len(x) == 4 and x[1] in ("+", "-", "%", "*", "/", "^"):      # `((5 3) == y) + 1`: 比べが外れれば `!_` で単位(答えは 1)、成り立てば左の器で、器の算術は `!_`
            for i in (2, 3):                                     # `(bl (f x) 5) + 1`(bl : [a] y ? a y a): f x が `!_` なら、括りの口に座って、答えは器でなく y だけの数。ある時と無い時に分ける
                c = unb(x[i]); j = next((j for j, (q, a) in enumerate(zip(self.info.fns[unb(c[1][0])[1]][0][:-1], c[1][1:]), 1) if q[0] == "destr" and unb(a) != ("id", "__") and self.info.kind(a, loc) == "s" and self.info.level(a, loc) == 2), None) if c[0] == "seq" and self.info.boxed(c, loc) else None
                if j is None: continue
                if not self.dup(c[1][j]) or not self.dup(x[5 - i]): raise Refuse("括りの口に来た `!_` で、答えが数か器かが変わる呼びの計算は、まだ出せません(R122)。先に名前を付けてください")
                return self.fork(c[1][j], lambda: self.walk(x, loc, place, head), lambda: self.walk(x[:i] + (("block", unb(self.walk(("seq", c[1][:j] + [("id", "__")] + c[1][j + 1:]), loc))),) + x[i + 1:], loc, place, head), loc, x)
            box = [self.solid(y, loc) and not self.info.mayflt(y, loc) for y in x[2:]]      # 必ずある器(Float 4 つのベクトルどうしは、要素ごとに計算する)
            def crate(y):      # 器か `!_`(数にはならない)。必ずある器の繰り返し・分け `vs * n` も(左の器が消えうる `(ev x) * n` は、数の `n` になる)
                u = unb(y); return self.info.kind(u, loc) == "l" and not self.mixed(u, loc) or u[0] == "bin" and len(u) == 4 and u[1] in ("*", "/", "^") and self.solid(u[2], loc)
            if (any(box if x[1] in ("+", "-", "%") else box[1:]) or any(crate(y) and not self.info.mayflt(y, loc) and self.dying(o, loc) for y, o in (x[2:], x[:1:-1]))) and self.dup(x[2]) and self.dup(x[3]) and not self.pins(x):
                self.changed = True; return ("id", "__")      # 器と何かの計算 `(0 x) + (tw x)`・`vk % x` は、左の器の繰り返し・分け `vs * n` のほかは、いつも `!_`
            for i in (2, 3):
                c = unb(x[i]); rep = i == 2 and x[1] in ("*", "/", "^")      # 左の器に数を掛ける・割るのは、器の繰り返し・分け
                d = unb(self.info.vals[c[1]]) if c[0] == "id" and len(c) == 2 and c[1] in self.info.vals and c[1] not in loc else ("",)
                if d[0] == "bin" and len(d) == 4 and d[1] in ("/", "^") and self.info.kind(d[2], {}) == "l" and self.info.level(c, loc) == 2 and self.dup(x[5 - i]):      # 名前を付けた分け・入れ子の繰り返し `w : vs ^ n` の `w + 1`: 空なら消える
                    self.changed = True; ws = [self.walk(y, loc) for y in x[2:]]; no = self.walk(x[:2] + tuple(("id", "__") if j == i else x[j] for j in (2, 3)), loc)
                    return ("block", ("cases", [(ws[i - 2], x[:2] + tuple(ws) if rep else ("id", "__")), (None, no)], "nofall"))
                if c[0] == "bin" and len(c) == 4 and c[1] in ("/", "^", "*") and self.info.kind(c[2], loc) == "l" and not (unb(c[3])[0] == "lit" and type(unb(c[3])[1]) is int and unb(c[3])[1] > 0) \
                        and self.dup(c[3]) and self.dup(x[5 - i]):
                    kn, gone = self.info.kind(c[3], loc), self.info.level(c[3], loc) == 2
                    if kn == "l" or kn == "s" and (gone if rep else c[1] != "*"):      # 器の繰り返し・分け `(vs ^ n) + 1`・`(vs * n) * 2`: n が正の数でなければ空(`!_`)。n が器なら、器どうしの計算で、いつも `!_`
                        self.changed = True; put = lambda z: self.walk((x[0], x[1]) + tuple(z if j == i else x[j] for j in (2, 3)), loc)
                        if kn == "l": return put(("id", "__"))
                        yes = x[:2] + (self.walk(x[2], loc), self.walk(x[3], loc)) if rep else ("id", "__")
                        r = ("block", ("cases", [(("cmp", [self.walk(c[3], loc), ("lit", 0)], [">"]), yes), (None, put(("id", "__")))], "nofall"))
                        if self.info.level(c[2], loc) == 0: return r
                        if self.dup(c[2]): return ("block", ("cases", [(self.walk(c[2], loc), r), (None, put(c[3]))], "nofall"))      # 器が空なら単位元で消えて、n が残る
                if rep: continue
                l = c[1][0] if c[0] == "cmp" else c[2] if c[0] == "bin" and len(c) == 4 and c[1] in ("==", "!==", "/") else c if self.info.boxed(c, loc) or c[0] == "bin" and len(c) == 4 and c[1] == "&" and self.info.level(c, loc) == 2 else None
                ne_ = c[1] if c[0] == "cmp" and c[2] in (["!="], ["!=="]) else c[2:] if c[0] == "bin" and len(c) == 4 and c[1] == "!==" else d[2:] if d[0] == "bin" and len(d) == 4 and d[1] == "!==" else None
                if ne_ and self.info.level(ne_[0], loc) != 0 and self.info.edge(ne_[1], loc) != "l": l = None; d = ("lit", 0)      # `!=` は、左だけ `!_` なら右(数)が答え
                named = d[0] == "bin" and len(d) == 4 and d[1] in ("==", "!==")      # 名前を付けた器の比べ `w : (6 , (@p)) == 5` の `w + 1`
                if (named and self.info.edge(d[2], {}) == "l" or l is not None and self.info.edge(l, loc) == "l") and self.dup(x[5 - i]):
                    self.changed = True
                    no = self.walk((x[0], x[1]) + tuple(("id", "__") if j == i else x[j] for j in (2, 3)), loc)
                    return ("id", "__") if unb(no) == ("id", "__") and self.dup(c) else ("block", ("cases", [(self.walk(c, loc), ("id", "__")), (None, no)], "nofall"))
            ys = [self.walk(y, loc) for y in x[2:]]
            def fade(i, z):
                """i 番の辺に、器を答える口に合った呼び z を置いた計算。答えが空なら単位元で消える(`{z : __ ; _ : __ + 1}`)。そういう呼びでなければ None"""
                u = unb(z)
                if i == 0 and x[1] in ("*", "/", "^") or not self.info.boxed(u, loc) or self.info.kind(u, loc) != "l" or not self.dup(z) or not self.dup(x[3 - i]): return None
                no = self.walk(x[:2] + tuple(("id", "__") if j == i + 2 else x[j] for j in (2, 3)), loc)
                return ("id", "__") if unb(no) == ("id", "__") and self.dup(z) else ("block", ("cases", [(z, ("id", "__")), (None, no)], "nofall"))
            for i, (y, z) in enumerate(zip(x[2:], ys)):      # 上で分けた枝(`!_` か、左の器)が計算の項に立つ `1 + ((0 x) * (tl vs))`: 計算を枝の中へ入れる(枝ごとに、数か器かが違う)
                u, o = unb(z), unb(y)
                w = fade(i, z) if z is not y else None      # 読んで、器を答える口に合った呼びになった `(h (f x) (vs ' 2~)) + 1`: 答えが空なら消える(上の l と同じ)
                if w is not None: return w
                if u[0] == "cases" and u[2:] == ("nofall",) and len(u[1]) == 2 and (u[1][0][1] == ("id", "__") and o[0] == "bin" and o[1] in ("+", "-", "%", "*", "/", "^") or o[0] == "seq" and self.info.kind(y, loc) != "s") and self.dup(ys[1 - i]):      # 器を答えうる呼びを分けた枝 `(h (f x) (tw x)) + 1` も
                    return ("block", ("cases", [(k, fade(i, v) or (x[:2] + ((("block", v), ys[1]) if i == 0 else (ys[0], ("block", v))))) for k, v in u[1]], "nofall"))      # 枝の呼び `(bl z (tl r) (f z)) + 1` の、tl r が空の時の `bl z (f z)` も
            return x[:2] + tuple(ys)
        if x[0] == "bin" and len(x) == 4 and x[1] in ("==", "!=="):      # 器を答えうる呼びを枝に分けた左 `(h (f x) (vs ' 1~)) == 5`: 答えは左そのもの(数か器か)なので、比べも枝の中へ入れる
            l, r_ = self.walk(x[2], loc), self.walk(x[3], loc); u = unb(l)
            if u[0] == "cases" and u[2:] == ("nofall",) and unb(x[2])[0] == "seq" and self.info.kind(x[2], loc) != "s" and self.dup(r_): return ("block", ("cases", [(k, x[:2] + (("block", v), r_)) for k, v in u[1]], "nofall"))
            return x[:2] + (l, r_)
        if x[0] == "bin" and len(x) == 4 and x[1] in ("|", ";") and self.info.beats(x, loc) is not None: self.changed = True; return self.walk(self.held(self.info.beats(x, loc)), loc, place, head)
        if x[0] == "bin" and len(x) == 4 and x[1] in ("|", ";"):      # 丸ごとの関数が残る辺は、もう片方も関数か、答えを後で当てる所なら、`!_` と読み方が違う(place=None)
            l_, r_ = (False if place and not self.info.mayfn(x[i], loc) else None for i in (3, 2))
            return (x[0], x[1], self.walk(x[2], loc, l_), self.walk(x[3], loc, r_))
        if x[0] == "prod" and len(x) == 2 and not head and any(self.info.mayfn(y, loc) for y in x[1]):      # 既定値の口だけが開いた適用は、`,` の辺で埋まる(R107)
            fl = [self.fill(y, loc) for y in x[1]]
            if any(fl): self.changed = True; x = ("prod", [f[0] if f else y for f, y in zip(fl, x[1])])
        if x[0] in ("prod", "norm") and len(x) == 2:             # いつも `!_` になった呼び: `,` の辺なら消え(V4)、長さは 0
            if x[0] == "norm":
                y = self.length(x[1], loc)
                if y is not None: self.changed = True; return y
                y = self.walk(x[1], loc)
                return ("lit", 0) if unb(y) == ("id", "__") and unb(x[1]) != ("id", "__") else ("norm", y)
            if not place and any(self.info.level(y, loc) < 2 and not self.info.mayfn(y, loc) for y in x[1]): x = ("prod", [self.sealed(y, loc) for y in x[1]])      # 必ず残る値の辺が隣にある時だけ。1 つだけ残った関数の辺は、関数そのもの(V4)で、後ろの項を取る
            ys = [self.walk(y, loc) for y in x[1]]; ks = [y for y, y0 in zip(ys, x[1]) if not (unb(y) == ("id", "__") and unb(y0) != ("id", "__")) and not self.idle(y0, loc)]
            if len(ks) > 1 and not place and any(self.pend(y, loc) for y in ks): ks = [y for y in ks if not self.info.void(y, loc)]
            if len(ys) > len(ks) == 1 and not place and self.pend(ks[0], loc): raise Refuse("`,` の辺が 1 つだけ残り、それが既定値の口の開いた適用である形は、まだ出せません(`,` の辺は評価する所なので、既定値で埋まる)")
            return ("prod", ys) if len(ks) == len(ys) else ("id", "__") if not ks else self.held(ks[0]) if len(ks) == 1 else ("prod", ks)
        hd = x[:1] if isinstance(x[0], str) else ((self.walk(x[0], loc) if isinstance(x[0], (tuple, list)) else x[0]),)
        return tuple(hd) + tuple(self.walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x[1:])

    def truth(self, c, loc):
        """枝の条件・`&` の左に立つ書いた並び: 要るのは空(`!_`)かどうかだけなので、器を作らずに、残る項 1 つで見る"""
        u = unb(c)
        if u[0] == "cases" and u[2:] == ("nofall",): return ("block", ("cases", [(k, self.truth(v, loc)) for k, v in u[1]], "nofall"))
        if u[0] not in ("seq", "prod") or len(u) > 2 or not isinstance(u[1], list) or len(u[1]) < 2 or u[0] == "seq" and self.info.mayfn(u[1][0], loc): return c
        if any(self.info.mayfn(y, loc) or unb(y)[0] == "post" or self.info.kind(y, loc) != "s" for y in u[1]) or not self.dup(u): return c
        self.changed = True
        r = next((y for y in u[1] if self.info.level(y, loc) == 0), None)
        if r is None:
            for y in reversed(u[1]): r = y if r is None else ("bin", "|", y, r)
        return r if unb(r)[0] == "id" else ("block", r)

    def pend(self, x, loc):
        """既定値の口だけが開いた適用か"""
        u = unb(x)
        if u[0] != "seq" or not isinstance(u[1], list) or len(u[1]) < 2: return False
        h = unb(u[1][0])
        if h[0] != "id" or h[1] not in self.dfl or h[1] in loc: return False
        ps, n = self.info.fns[h[1]][0], len(u[1]) - 1
        return n < len(ps) and all(optional(q) for q in ps[n:])

    def isfn(self, x, loc, seen=()):
        """口の開いた関数と決まった式か: 関数の名前・口の残る適用と、そういう定義の名前"""
        u = unb(x)
        if u[0] == "id" and u[1] not in loc:
            if u[1] in self.info.fns: return True
            return u[1] in self.info.vals and u[1] not in seen and self.isfn(self.info.vals[u[1]], {}, seen + (u[1],))
        if u[0] != "seq" or not isinstance(u[1], list) or len(u[1]) < 2 or len(u) > 2: return False
        def all_f(t): return t[1][0] in "fF" if t[0] == "v" else all_f(t[2]) and all_f(t[3])
        try: sv = Solve(self, u, loc, True); return bool(sv.used) and all_f(sv.tree()) and not sv.pourkeys and not any(isinstance(v, Sy) and v.kind == "?" for v in sv.atoms.values())      # 数か器か分からない項・余りの出うる呼びの答えは、器なら口を埋める
        except GiveUp: return False

    def isval(self, x, loc):
        """並びの答えが、どの場合も値か(`!_`・関数にならない)"""
        u = unb(x)
        if u[0] != "seq" or not isinstance(u[1], list) or len(u[1]) < 2 or len(u) > 2: return False
        def all_v(t): return t[1][0] == "v" if t[0] == "v" else all_v(t[2]) and all_v(t[3])
        try: return all_v(Solve(self, u, loc, True).tree())
        except GiveUp: return False

    def length(self, x, loc):
        """`||x||` の x が関数と決まっていれば `!_`(R27)。実行時の `!_` で口が開いたまま残る時がある呼びなら、その時は `!_`・答えのある時は長さ"""
        u = unb(x)
        def held(r):
            """関数が残った時の長さ r。実引数は読まれるので、その中の書き込みは起きる"""
            for a in reversed(u[1][1:] if u[0] == "seq" and isinstance(u[1], list) else []):
                if self.info.noisy(a): r = ("block", ("bin", "&", ("block", ("bin", "|", ("block", self.walk(a, loc)), ("lit", 0))), ("block", r)))
            return r
        if self.isfn(x, loc): return held(("id", "__"))
        if u[0] == "id" and len(u) == 2 and u[1] in self.info.vals and u[1] not in loc and self.info.mayfn(u, loc) and self.steady(u[1], loc): self.spent.add(u[1]); u = unb(self.info.vals[u[1]])      # `w : f (x > 5)` の `||w||`
        if u[0] == "bin" and len(u) == 4 and u[1] in ("|", ";") and self.info.mayfn(u, loc):      # `||(f x) | inc||`: 値が `!_` なら関数が残って `!_`
            def size(y):
                y = unb(y); v = self.info.valside(y, loc)
                if not self.info.mayfn(y, loc): return ("norm", self.walk(y, loc))
                if v is not None and self.info.void(v, loc): return ("id", "__")
                a, b = (v, None) if v is not None else (y[2], y[3]) if y[0] == "bin" and len(y) == 4 and y[1] == "|" and not self.info.mayfn(y[2], loc) else (None, None)
                if a is None or not self.dup(a): raise Refuse("関数の残りうる論理の演算子の答えの長さは、まだ出せません(関数が残れば `!_`)")
                return ("block", ("cases", [(self.walk(a, loc), ("norm", self.walk(a, loc))), (None, ("id", "__") if b is None else size(b))], "nofall"))
            try: return size(u)
            except Refuse:                                     # どの辺も前もって決まる形(`inc | dbl | 7`)は、後の段が読む
                if any(self.info.level(y, loc) == 2 and self.info.known(y) is None and not self.info.void(y, loc) and not self.info.whole(y, loc) for y in ends(u)): raise
        def fn(y): return self.info.fnform(y, loc) or self.info.ident(y, loc)
        if u[0] == "prod" and any(fn(y) for y in u[1]) and not any(self.info.level(y, loc) < 2 and not fn(y) for y in u[1]):
            raise Refuse("`,` の辺に関数と、`!_` になりうる値だけが並ぶ形の長さは、まだ出せません(値が全部消えると、残った関数の長さは `!_`)")
        if u[0] != "seq" or not isinstance(u[1], list) or len(u[1]) < 2 or len(u) > 2: return None
        self.solos(u, loc); p = self.flow(u, loc)
        if p is not None:
            def size(y): z = self.length(y, loc); return ("norm", self.walk(y, loc)) if z is None else z
            if p[0] is None: self.changed = True; return size(p[1])
            return self.fork(p[0], lambda: size(u), lambda: size(p[1]), loc, x)
        def leaves(t): return [t[1][0]] if t[0] == "v" else leaves(t[2]) + leaves(t[3])
        def put(t):
            if t[0] == "v": return ("norm", t[1][1]) if t[1][0] == "v" else held(("lit", 0) if t[1][0] in "uw" else ("id", "__"))
            a, b = put(t[2]), put(t[3])
            if a == b:
                if t[1] in sv.pourkeys: raise GiveUp             # 器の長さと口の数が合わない時に気づけない
                return a
            node = sv.node_of(t[1])
            if not self.dup(node): raise GiveUp
            return ("block", ("cases", [(node, a), (None, b)], "nofall"))
        sv = None
        try:
            sv = Solve(self, u, loc, True, lifts=True)
            if not sv.used: return None
            t = sv.tree()
            def loose(t, on=frozenset()):                       # 合成の答え `g (ff z r)` で、空でありうる r を分けていない所があるか(空なら ff の口が開いたまま残り、長さは `!_`)
                return any(sv.levs.get(k) == 2 and k not in on for k in t[1][2]) if t[0] == "v" else loose(t[2], on | {t[1]}) or loose(t[3], on)
            if (sv.fnitem or sv.weakitem) and loose(t): raise Refuse(UNSURE_LEN)
            if not any(k in "fF" for k in leaves(t)): return None
            if any(isinstance(v, Sy) and v.kind == "?" for v in sv.atoms.values()): raise Refuse(UNSURE_LEN)      # 器なら口が埋まる
            r = put(t)
            if self.info.noisy(u) and self.info.acts(u, loc) - self.info.acts(r, loc): raise Refuse("実引数が消えて関数が残りうる呼びの長さ `||…||` で、実引数の中に書き込みや装置の読みがある形は、まだ出せません")
            return r
        except GiveUp:
            h = unb(u[1][0])
            if sv is not None and (sv.lost or (sv.fnitem or sv.weakitem) and sv.pourkeys) or h[0] == "id" and h[1] in self.info.fns and h[1] not in loc and len(u[1]) - 1 < len(self.info.fns[h[1]][0]) and any(self.info.kind(a, loc) == "?" for a in u[1][1:]):
                raise Refuse(UNSURE_LEN)
            if h[0] == "id" and h[1] in self.info.fns and h[1] not in loc:      # 書き込みのある実引数は 2 度読めないので、消える時を分けられない。走らせる時の長さは、`!_` の長さ 0 と、残った関数の長さ `!_` を見分けない
                gone = [a for a in u[1][1:] if self.info.level(a, loc) == 2]
                if any(self.info.noisy(a) for a in gone) and len(u[1]) - 1 - len(gone) < sum(q[0] == "name" and not optional(q) for q in self.info.fns[h[1]][0]):
                    raise Refuse("書き込みや装置の読みがあって、消えうる実引数を渡した呼びの長さ `||…||` は、まだ出せません(実引数が消えると関数が残り、長さは `!_`)")
            if h[0] == "id" and h[1] in self.dfl and h[1] not in loc:      # 既定値のある関数の、値の口が開いたまま残れば(`||f1 (x > 5)||`)、長さは `!_`
                need = sum(not optional(q) for q in self.info.fns[h[1]][0]); may = [a for a in u[1][1:] if self.info.level(a, loc) == 2]
                if len(u[1]) - 1 - len(may) < need:
                    sure = any(self.info.seen_void(a) for a in may); HIT[0] = HIT[0] or not sure
                    if sure or WEAK[0]: raise Refuse(UNSURE_LEN)
            return None

    def sealed(self, x, loc):
        """`,` の辺に立つ、既定値のある関数の呼び `f1 (x > 5)` は、実引数が消えると値の口が開いて `!_`。並びの項に置くと、残った関数が隣の項を取るので、そう書いた行の関数の呼びにする"""
        u = unb(x); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in self.dfl or h[1] in loc: return x
        ps, as_ = self.info.fns[h[1]][0], u[1][1:]
        if len(as_) != sum(not optional(q) for q in ps) or any(q[0] != "name" for q in ps) or any(self.info.kind(a, loc) != "s" or self.info.mayfn(a, loc) or not self.dup(a) for a in as_): return x
        z = u
        for a in [a for a in as_ if self.info.level(a, loc) == 2]: z = ("cases", [(a, ("block", z)), (None, ("id", "__"))], "nofall")
        if z is u: return x
        self.changed = True; return ("block", z)

    def fill(self, x, loc):
        """`,` の辺(評価する所)に立つ、既定値の口だけが開いた適用(と、それを右辺に持つ名前)を埋めた形と、`!_` になりうるか。違えば None(R107)"""
        u = unb(x)
        if u[0] != "id": return self.info.filled(x, loc)
        if len(u) != 2 or u[1] not in self.info.vals or u[1] in loc: return None
        f = self.info.filled(self.info.vals[u[1]], {})
        if f is None or not self.steady(u[1], loc): return None
        self.spent.add(u[1]); return f

    def shut(self, x, loc):
        """走らせる時に、数になるか口の開いた関数が残るかが決まる呼びを、関数の時だけ `!_` にした節(`,` の辺。そのまま並びの項に置くと、残った関数が隣の項を取る)"""
        sv = Solve(self, unb(x), loc, True); t = sv.tree()
        def put(t):
            if t[0] == "v":
                if t[1][0] == "v" and t[1][4]: raise GiveUp         # 答えが器
                return t[1][1] if t[1][0] == "v" else ("id", "__")
            a, b = put(t[2]), put(t[3])
            if a == b: return a
            node = sv.node_of(t[1])
            if not self.dup(node): raise GiveUp
            return ("block", ("cases", [(node, a), (None, b)], "nofall"))
        return put(t)

    def once(self, x, loc, inner, place=False):
        k = (id(x), inner, place, self.info.sure)
        if k not in self.memo: self.keep.append(x); self.memo[k] = self.row(x, loc, inner, place)
        return self.memo[k]

    def hid(self, a):
        """長さの見えない器(関数の答えと、それを右辺に持つ名前。R143)か"""
        dr = S.DEFRHS[0]; S.DEFRHS[0] = self.rhss
        try: return not is_seen(a) and S._unseen_rhs(unb(a))
        finally: S.DEFRHS[0] = dr

    def spill(self, x, loc, top=True):
        """既定値のある関数 f1 に渡した器の要素を、実引数に書き並べる(`f1 (tw x)` は `f1 ((tw x) ' 0) ((tw x) ' 1)`)。要素が既定値の口まで埋めれば値、
        足りなければ口の開いた適用で、並びの項なら後ろの項が入る(R107・R124)。後の段は実引数の数だけを見るので、数が前もって決まらない項は断る"""
        u = unb(x)
        if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or len(u[1]) < 2: return x
        out = [self.spill(y, loc, False) if isinstance(y, tuple) else y for y in u[1]] if top else list(u[1]); h = unb(out[0])
        if h[0] == "id" and h[1] in self.dfl and h[1] not in loc:
            ps, as_ = self.info.fns[h[1]][0], out[1:]; short = len(as_) < len(ps)
            if (short or any(self.info.level(a, loc) == 2 for a in as_)) and all(q[0] == "name" for q in ps) and any(self.info.kind(a, loc) == "l" for a in as_):      # 消えうる実引数 `ft (tw x) (f x) 9` があれば、どの口に来るかを決めるために
                new = []
                for a in as_:
                    if len(new) >= len(ps) or optional(ps[len(new)]) or self.info.kind(a, loc) != "l": new.append(a); continue      # 既定値の口に来た器は、丸ごと入る(spread_ok)
                    if len(new) + 1 < len(ps) and not optional(ps[len(new) + 1]) and self.hid(a): return x      # 長さの見えない器が、値の口 2 つ以上へ届く: 並びごと `!_`(R143。Solve.sink が読む)
                    b, n = unb(a), self.info.count(a, loc); its = [b] if n == 1 else self.info.elems(b, loc) or ([y if self.info.kind(y, loc) == "s" else ("block", ("bin", "'", y, ("lit", 0)), "inrange") for y in b[1]] if b[0] in ("seq", "prod") and n == len(b[1]) and not self.info.mayfn(b[1][0], loc) else None)
                    if n is not None and len(new) + n > len(ps) and any(unb(y)[0] == "lift" for y in as_): return x      # 1 段上げた器 `~l` と並ぶと、器の余りは答えと組のまま 1 行になる(Solve.out)
                    if n is not None and its is None and self.dup(b): its = [("block", ("bin", "'", a, ("lit", i)), "inrange") for i in range(n)]
                    if its is None:
                        if top or not short: return x if out == u[1] else ("seq", out) if top else ("block", ("seq", out))
                        raise Refuse("既定値のある関数に、長さが走らせる時に決まる器を渡した適用を、並びの項に置く形は、まだ出せません(器が短ければ既定値の口が開いたまま、後ろの項が入る。R107・R124)")
                    new += its
                if len(new) != len(as_) or any(a is not b for a, b in zip(new, as_)): self.changed = True; out = [out[0]] + new
        if len(out) == len(u[1]) and all(a is b for a, b in zip(out, u[1])): return x
        return ("seq", out) if top else ("block", ("seq", out))

    def sunken(self, its, loc):
        """既定値のある関数の呼びの項で、値の口か、口が埋まった後ろの余りに来た、1 段上げた数 `(~3)` を、数 3 にする(器を丸ごと受けるのは既定値の口だけ。R107)。
        前の項がどれも必ず口を 1 つ埋めて、来る所が決まる時だけ"""
        h, i_ = unb(its[0]), self.info
        if h[0] != "id" or h[1] not in self.dfl or h[1] in loc or any(q[0] != "name" for q in i_.fns[h[1]][0]): return its
        ps, out = i_.fns[h[1]][0], its[:1]
        for i, a in enumerate(its[1:]):
            u = unb(a); up = u[0] == "lift" and len(u) == 2 and i_.kind(u[1], loc) == "s" and not i_.mayfn(u[1], loc)
            if up and i >= len(ps) and not (i_.level(("seq", its[:len(ps) + 1]), loc) < 2): return out + its[i + 1:]      # 答えが消えると、余りの `(~3)` だけが残りうる。残れば数でなく、長さ 1 の器
            out.append(("block", unb(u[1])) if up and not (i < len(ps) and optional(ps[i])) else a)
            if not up and (i_.kind(a, loc) != "s" or i_.mayfn(a, loc)) or i_.level(u[1] if up else a, loc) == 2: return out + its[i + 2:]
        return out

    def plain(self, x, loc):
        """並びの項を 1 つずつ読む。項の括りの中の並びは、後ろの項が入りうるので、口の開いた関数が残らない時だけ直す"""
        def item(y, head):
            if y[0] == "block" and len(y) == 2 and isinstance(y[1], tuple): return ("block", item(y[1], head))
            if y[0] == "seq" and isinstance(y[1], list) and len(y[1]) >= 2: return self.once(y, loc, True)
            return self.walk(y, loc, head=head)
        its = [item(y, i == 0) for i, y in enumerate(x[1])]
        if len(x) == 2 and not self.info.mayfn(x[1][0], loc):      # 値の並びの、読んで `!_` になった項は消える(V3。`((tw x) - 3) 5` は 5)。残すと、後の段が、要素 1 つの器の印 `[5 __]` と読む
            ks = [z for y, z in zip(x[1], its) if unb(z) != ("id", "__") or unb(y) == ("id", "__")]
            if len(ks) < len(its):
                self.changed = True; its = ks
                if len(its) < 2: return self.held(its[0]) if its else ("id", "__")
        h = unb(its[0])
        if h[0] == "id" and h[1] in self.info.fns and h[1] not in loc and self.info.reach(h[1]) >= 2:      # 余りを積んだ呼び `f3 (g x 7) …` は長さの見えない器(R143)なのに、読むと、見える並び `((g x) 7)` になる
            for i, (y, z) in enumerate(zip(x[1][1:], its[1:])):
                if self.info.reach(h[1]) - i >= 2 and y is not z and self.calls(unb(y), loc) and self.info.kind(y, loc) in "l?" and self.hid(y) and not self.hid(z) and unb(z)[0] == "seq": raise Refuse(SURPLUS)
        if h[0] == "sec" and len(x) == 2: its = its[:1] + [self.drowned(y, z, loc) for y, z in zip(x[1][1:], its[1:])]
        if h[0] == "id" and h[1] in self.brk and h[1] not in self.dfl and h[1] not in loc and len(x) == 2:
            ps = self.info.fns[h[1]][0]; k = len(ps)
            def item_(y): y = unb(y); return y[0] in ATOMS | {"seq"} and y not in HOLES
            if len(its) - 1 > k and ps[-1][0] == "destr" and isinstance(ps[-1][2], str) and all(item_(y) for y in its[1:k]) and all(item_(y) or unb(y)[:2] == ("post", "~") and all(self.info.level(z, loc) < 2 for z in x[1][1:k]) for y in its[k:]):
                its = its[:k] + [("block", ("seq", its[k:]))]      # 最後の括りの口は、残りを丸ごと受ける(sign_asm.rest_args が、`!_` の数え方のためにまとめずに置いた呼び)
        return ("seq", its) + tuple(x[2:])

    def drowns(self, y, loc):
        """括って置いた呼び y が、長さの見えない器を口 2 つ以上へ配る(R143)なら、読んだ答えの種類の集まり("u" 口が埋まって `!_`・"w" 後ろの項も飲む)。違うか、決まらなければ空"""
        u = unb(y); m = self.drunk.get((id(u), self.info.sure))
        if m is not None and m[0] is u and m[1] is loc: return m[2]
        def leaves(t): return [t[1][0]] if t[0] == "v" else leaves(t[2]) + leaves(t[3])
        ks = set()
        if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and self.info.sunk(u, loc) and not self.info.noisy(u):
            try: ks = set(leaves(Solve(self, u, loc, True).tree()))
            except GiveUp: pass
        self.drunk[id(u), self.info.sure] = u, loc, ks; return ks

    def drowned(self, y, z, loc):
        """節(写像の点なし・畳み)の実引数に括って置いた呼び y が、長さの見えない器を口 2 つ以上へ配って、いつも `!_`(R143)なら `!_`、そうでなければ読んだ後の z"""
        ks = self.drowns(y, loc)
        if not ks & {"w", "u"}: return z
        if ks <= {"w", "u"}: self.changed = True; return ("id", "__")
        raise Refuse("長さの見えない器(R143)を口 2 つ以上へ配るかどうかが、`!_` になりうる実引数で変わる呼びを、写像の点なし・畳みの実引数に置く形は、まだ出せません")

    def vain(self, a, loc):
        """いつも `!_` で、落としてよい実引数か。口が開いたまま残る呼び `lt 6 (3 < 2)` は、計算の項では `!_` でも、実引数では関数(合成)"""
        u = unb(a)
        if u[0] == "lift" and len(u) == 2: return self.vain(u[1], loc)      # `~!_` も `!_`
        return self.info.void(a, loc) or self.idle(a, loc) or self.dying(a, loc) and self.dup(a) and not self.pins(a) and not self.info.mayfn(a, loc)

    def lead(self, x, loc):
        """既定値のある関数の、値の口に来た、いつも `!_` の実引数は消える(V3)。`w : f1 (3 < 2) 0` は `w : f1 0` で、既定値の口が開いたまま(R107・R124)。裸の名前の鍵 `vs ' x` のような演算も"""
        def gone(a): return self.vain(a, loc)
        h = unb(x[1][0])
        if h[0] != "id" or h[1] not in self.dfl or h[1] in loc: return x
        ps, i, out = self.info.fns[h[1]][0], 0, [x[1][0]]
        for j, a in enumerate(x[1][1:], 1):
            if i >= len(ps) or ps[i][0] != "name" or optional(ps[i]) or not gone(a) and (self.info.kind(a, loc) != "s" or self.info.level(a, loc) == 2): out += x[1][j:]; break
            if not gone(a): out.append(a); i += 1
        if len(out) == len(x[1]) or len(out) < 2: return x
        self.changed = True; return ("seq", out)

    def calls(self, u, loc):
        """決まった関数を呼ぶ式か"""
        return u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and unb(u[1][0])[0] == "id" and unb(u[1][0])[1] in self.info.fns and unb(u[1][0])[1] not in loc

    def commas(self, u, loc):
        """実引数か、実引数の中の呼びの実引数に、書いた積 `a , b` があるか"""
        if not self.calls(u, loc): return u[0] == "prod"
        m = self.comma.get(id(u))
        if m is None or m[0] is not u: m = self.comma[id(u)] = u, any(self.commas(unb(a), loc) for a in u[1][1:])
        return m[1]

    def mixed(self, x, loc):
        """関数でありうる項のある、書いた並び・積か(その名前と、それを答える関数の呼びも)。`9 sec 2`・`5 , (lt 0)` は、関数の項が消えて 1 つだけ残りうる"""
        u = unb(x)
        if u[0] == "id" and len(u) == 2 and u[1] in self.info.vals and u[1] not in loc: u, loc = unb(self.info.vals[u[1]]), {}
        if u[0] == "cases": return any(self.mixed(v, loc) for _, v in u[1])
        if self.calls(u, loc):
            f = unb(u[1][0])[1]
            if f not in self.mixes: self.mixes[f] = False; self.mixes[f] = self.mixed(self.info.fns[f][1], self.info.locs(f))
            return self.mixes[f]
        return u[0] in ("seq", "prod") and len(u) == 2 and isinstance(u[1], list) and (u[0] == "prod" or len(u[1]) > 0 and not self.info.mayfn(u[1][0], loc)) and any(self.info.mayfn(z, loc) for z in u[1])

    def solid(self, x, loc):
        """必ずある器と言い切れるか"""
        return self.info.kind(x, loc) == "l" and self.info.firm(x, loc) and self.info.stays(x, loc) and not self.mixed(x, loc)

    def pins(self, x):
        """落とすと、ほかの所が出せなくなる名前を含む式か: 構造体(呼ぶ関数の仮引数が構造体だと分からなくなる。`(f pt) + (f (1 2))` の f)と、走らせる時に決まる値の名前(使わない定義 `w : u (@p)` は、まだ出せない)"""
        def lits(v): u = unb(v); return u[0] == "lit" or u[0] == "neg" and lits(u[1]) or u[0] in ("seq", "prod") and all(lits(z) for z in u[1]) or self.info.known(u) is not None      # `vn : (3 < 2)` も
        if isinstance(x, list): return any(self.pins(y) for y in x)
        if not isinstance(x, tuple) or not x: return False
        return x[0] == "struct" or x[0] == "id" and len(x) == 2 and x[1] in self.info.vals and not lits(self.info.vals[x[1]]) or any(self.pins(y) for y in kids(x) if isinstance(y, (tuple, list)))

    def parts(self, u, loc):
        """書いた積 `a , b` の辺を片付ける: いつも `!_` の辺は消え、1 つだけ残れば、その物(V4)。器の辺が混ざる積(器を並べた器)の消えうる辺は、あるかないかで場合に分ける。
        変わらなければ None、消えただけなら (直した項,)、分けるなら (分ける辺, 今の項, その辺がない時の項)"""
        if u[0] != "prod" or len(u) != 2 or any(self.info.mayfn(z, loc) for z in u[1]): return None
        def put(es): return ("id", "__") if not es else self.held(es[0]) if len(es) == 1 else ("block", ("prod", es))      # 残った名前は括らない(`sm (vk)` は、vk を 1 つの要素として渡す)
        es = [z for z in u[1] if not self.dying(z, loc) or self.pins(z)]
        if len(es) < len(u[1]): return (put(es),)
        k = None if all(self.info.kind(z, loc) == "s" for z in es) else next((k for k, z in enumerate(es) if self.info.level(z, loc) == 2 and self.dup(z)), None)
        return None if k is None else (es[k], ("block", u), put(es[:k] + es[k + 1:]))

    def fork(self, c, yes, no, loc, x):
        """式 x を、その中の式 c が値なら yes、`!_` なら no を読んだ枝に分ける。yes を読む間は、c が必ずあると見る"""
        if self.info.hasty(c, x): raise Refuse(HASTY)
        self.forks += 1; self.changed = True; old = self.info.sure
        if self.forks > FORKS: raise Refuse("`,` の辺が消えうる積を、関数の実引数や計算の項に置いた所が多すぎて、場合分けを書き切れません。積を関数に分けてください")
        self.info.sure = old | {repr(unb(c))}
        try: a = yes()
        finally: self.info.sure = old
        b = no(); return a if a == b else ("block", ("cases", [(self.walk(c, loc), a), (None, b)], "nofall"))      # c は、2 度読んでよい式だけ(parts)

    def sides(self, x, loc):
        """関数の実引数に書いた積 `f (a , b)` の辺を片付ける(parts)。器を答えうる呼び `g (f (a , b))` は、外の呼びごと分ける。(直した呼び, None) か (辺がある時の呼び, 分ける辺, ない時の呼び)"""
        for i, a in enumerate(x[1][1:], 1):
            u = unb(a)
            def put(z): return ("seq", x[1][:i] + [z] + x[1][i + 1:])
            if self.calls(u, loc) and self.commas(u, loc) and self.info.kind(u, loc) != "s":
                y, c, *no = self.sides(u, loc)
                if no: return put(("block", y)), c, put(("block", no[0]))
                if y is not u: return self.sides(put(("block", y)), loc)
                continue
            p = self.parts(u, loc)
            if p is not None and len(p) == 1: self.changed = True; return self.sides(put(p[0]), loc)
            if p is not None: return put(p[1]), p[0], put(p[2])
        return x, None

    def slide(self, x, ps, loc):
        """流れ `xs~` より前の値の口に、消えうる実引数がある呼び `add (f x) xs~` があれば、(その実引数, それを除いた並び)。残る口の数が変わると、流れの読みも変わる
        (1 つなら前から口へ、2 つなら左からの畳み込み。R51)。いつも消えるなら (None, 除いた並び)"""
        k = next((i for i, a in enumerate(x[1]) if i and unb(a)[:2] == ("post", "~") and len(unb(a)) == 3), 0)
        if any(self.info.mayfn(a, loc) for a in x[1][1:k]):              # 合成 `ft 9 (fd 5) 9 0~`: 関数の項は口を使わず、残りの口を「口 - 1」増やす(R51。`inc add n~` の残りの口は 2 つ)
            z = unb(x[1][k])[2]; vs = [a for a in x[1][1:k] if not self.info.mayfn(a, loc)]
            def opens(a):
                u = unb(a); as_ = u[1][1:] if self.calls(u, loc) else ()
                if not (as_ or u[0] == "id" and u[1] in self.info.fns and u[1] not in loc) or any(self.info.kind(y, loc) != "s" or self.info.level(y, loc) == 2 or self.info.mayfn(y, loc) for y in as_): return 9
                qs = self.info.fns[unb(u[1][0])[1] if as_ else u[1]][0]; return 9 if qs[-1][0] == "destr" and qs[-1][2] else len(qs) - len(as_)      # 残りを受ける `[~r]` のある合成は G19
            n = len(ps) - len(vs) + sum(opens(a) - 1 for a in x[1][1:k] if self.info.mayfn(a, loc)); z = ("block", unb(z))
            if n > 2 or self.info.kind(z, loc) != "s" or self.info.mayfn(z, loc) or any(self.info.kind(a, loc) != "s" or self.info.level(a, loc) == 2 for a in vs): return None
            if n <= 1: return None, ("seq", x[1][:k] + [z] + x[1][k + 1:])
            return (None, ("seq", [z] + x[1][k + 1:]) if x[1][k + 1:] else z) if self.info.level(z, loc) < 2 and not self.info.noisy(x) else None      # 口 2 つなら、要素 1 つの畳み込みで、その数
        for j, (a, q) in enumerate(zip(x[1][1:k], ps), 1):
            if q[0] == "destr" and j == len(ps): return None
            if optional(q): continue                                     # 既定値の口は既定値になる
            rest = ("seq", x[1][:j] + x[1][j + 1:])
            if q[0] == "destr" and self.info.kind(a, loc) != "s" and not self.info.mayfn(a, loc) and self.info.count(a, loc) not in (0, 1):      # 括りの口に来た器は、続く要素を後ろの口へ配る
                if self.info.level(a, loc) == 2: raise Refuse(SEAT_FLOW)
                return None
            if q[0] == "destr" and (self.info.level(a, loc) < 2 or not self.info.mayfn(a, loc)): continue      # 括りの口は、`!_`・空の器にも席を取らせる(R122)
            if self.vain(a, loc): return None, rest
            if unb(a)[0] == "lift" and not self.info.mayfn(unb(a)[1], loc) and self.info.level(unb(a)[1], loc) < 2: continue      # 1 段上げた器 `~vs` は 1 つの項
            if self.info.mayfn(a, loc) or self.info.kind(a, loc) not in ("s", "l"): return None
            if self.info.kind(a, loc) == "l" and self.info.level(a, loc) != 2:      # 必ずある、長さの見えない器が決まった口 2 つ以上へ来て、書いた項で口が全部埋まる呼びは、丸ごと `!_`(R143)
                return (None, ("id", "__")) if self.hid(a) and len(x[1]) > len(ps) > j and all(r[0] == "name" and not optional(r) for r in ps[j - 1:]) and not self.info.noisy(x) and not any(self.left(y, loc) for y in x[1][j + 1:]) else None
            if self.info.level(a, loc) != 2: continue
            if not self.dup(a): raise Refuse("流れ `xs~` の前に、`!_` になりうる、2 度読めない実引数を置く形は、まだ出せません(消えれば、残る口の数と流れの読みが変わります)")
            return a, rest
        z = unb(x[1][k])[2] if k and len(ps) - (k - 1) <= 2 else None
        if z is not None and len(ps) - (k - 1) <= 1 and not (len(ps) - (k - 1) == 1 and optional(ps[-1])) and self.r_flat(z, loc): return None, ("seq", x[1][:k] + [("block", unb(z))] + x[1][k + 1:])      # 口が 1 つ残るか、口の埋まった関数へ来た流れは、撒かない器と同じ
        e = self.info.elems(z, loc) if z is not None and len(ps) - (k - 1) == 1 and optional(ps[-1]) else None
        if e: return None, ("seq", x[1][:k] + [("block", y) for y in e] + x[1][k + 1:])      # 既定値の口が 1 つ残る関数へ来た、要素の見えている流れ `fd 5 vs~` は、要素を 1 つずつ
        f = unb(x[1][0])[1]; e = self.info.elems(z, loc) if z is not None and len(ps) - (k - 1) == 2 and optional(ps[-1]) and all(q[0] == "name" for q in ps) and self.info.rk.get(f) == "s" and self.info.rv.get(f) < 2 and all(self.dup(a) for a in x[1][1:k]) else None
        if e:                                                        # 口 2 つなら左からの畳み込み。既定値の口のある関数は、後の段が畳めないので、書き開く
            z = ("block", e[0])
            for y in e[1:]: z = ("block", ("seq", x[1][:k] + [z, ("block", y)]))
            return None, ("seq", [z] + x[1][k + 1:]) if x[1][k + 1:] else z
        if z is not None and self.info.kind(z, loc) == "s" and not self.info.mayfn(z, loc):
            z = z if z[0] == "block" else ("block", z); rest = x[1][k + 1:]
            if len(ps) - (k - 1) <= 1: return None, ("seq", x[1][:k] + [z] + rest)      # 口が 1 つ残るか、口の埋まった関数へ来た、数の流れ `5~` は、数 5 と同じ
            if self.info.level(z, loc) < 2: return None, ("seq", [z] + rest) if rest else z      # 口 2 つなら、要素 1 つの畳み込みで、その数
        if k and any(q[0] == "destr" and self.info.level(a, loc) == 2 for a, q in zip(x[1][1:k], ps[:-1])): raise Refuse(SEAT_FLOW)
        return None

    def veiled(self, x, i, new, loc):
        """i 番目の実引数に置いた呼び(答えは長さの見えない器)を、見える並び new に読み直した x。決まった口 2 つ以上へ届く所では、見えない器なら並びごと `!_`(R143)、見える並びなら前から配る(R142)。
        必ず器で、書いた項で口が全部埋まる時は `!_`、口が残る時は元の呼びのまま。器かどうかが決まらなければ断る"""
        y = ("seq", x[1][:i] + [new] + x[1][i + 1:]); u = unb(new)
        if i == 0 or not self.calls(x, loc) or u[0] not in ("seq", "prod", "cases") or self.info.kind(new, loc) == "s" or not self.calls(unb(x[1][i]), loc) or not self.hid(x[1][i]) or self.hid(new): return y
        f = unb(x[1][0])[1]; sure = all(self.info.kind(a, loc) == "s" and self.info.level(a, loc) < 2 and not self.info.mayfn(a, loc) for a in x[1][1:i])
        if self.info.reach(f) - (i - 1 if sure else 0) < 2: return y
        if sure and self.info.least(new, loc) >= 2 and not any(self.left(z, loc) for z in x[1][i + 1:]) and not self.info.noisy(x): return ("id", "__") if len(x[1]) > len(self.info.fns[f][0]) else x
        raise Refuse(SURPLUS)

    def closes(self, x, loc):
        """長さの見えない器が決まった口 2 つ以上へ届き、書いた項で口が全部埋まる呼びか: 丸ごと `!_`(R143)。見るのは、後の段が読み違える形だけ:
        流れを受けて余りを積む呼び `add xs~ 7`(流れを書き開いて、見える並びにする)と、1 段上げた器 `~vs` のある呼び(余りを、閉じた呼びの外に出す)と、
        前に呼びの実引数がある物(消えうると見て、口が残って後ろの項も飲むと読む)"""
        if not self.calls(x, loc): return False
        f = unb(x[1][0])[1]; n = self.info.reach(f); up = any(unb(a)[0] == "lift" for a in x[1][1:])
        if n < 2 or up and len(x[1]) <= len(self.info.fns[f][0]): return False
        for i, a in enumerate(x[1][1:n]):
            u = unb(a)
            pours = self.calls(u, loc) and any(unb(y)[:2] == ("post", "~") for y in u[1][1:])
            if self.calls(u, loc) and (pours or (up or any(unb(b)[0] not in ("lit", "neg", "id") for b in x[1][1:i + 1])) and self.info.level(u, loc) < 2) and self.info.kind(u, loc) == "l" and self.hid(a):
                if self.info.noisy(x) or any(self.left(z, loc) for z in x[1][i + 2:]): return False
                if len(x[1]) <= len(self.info.fns[f][0]):          # 口が残り、後ろの項も飲む
                    if pours: raise Refuse(SURPLUS)
                    return False
                self.unsized.add(f); return True
            if self.info.kind(a, loc) != "s" or self.info.level(a, loc) == 2 or self.info.mayfn(a, loc): return False
        return False

    def left(self, y, loc):
        """関数が項に残りうるか: 関数と、`!_` になりうる物だけに当てた写像の点なし `[* 2,] (f x)`(全部 `!_` なら写像が残る。撒いた物も)"""
        u = unb(y); u = unb(u[2]) if u[:2] == ("post", "~") and len(u) == 3 else unb(u[1]) if u[0] == "lift" and len(u) == 2 else u
        return self.info.mayfn(u, loc) or u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and is_map(unb(u[1][0])) and all(self.info.level(z, loc) == 2 for z in u[1][1:])

    def r_flat(self, z, loc):
        """撒いても撒かなくても、口への配り方と余りの積み方が同じ、数だけの器か(名前は、要素の見えている物だけ)"""
        u = unb(z)
        if self.info.kind(z, loc) != "l" or self.info.mayfn(z, loc) or u[0] in ("lit", "post", "lift") or u[0] == "id" and self.info.elems(z, loc) is None: return False
        return self.info.flat or self.info.elems(z, loc) is not None or u[0] == "seq" and is_map(unb(u[1][0])) and all(self.info.kind(y, loc) == "s" for y in u[1][1:])

    def tells(self, f, n):
        """関数 f は、値の口 n に来た物が数か器かで、答えの種類か `!_` になりうるかが変わるか(既定値の式が n を使う物も)"""
        ps = self.info.fns[f][0]; ls = [{**self.info.locs(f), n: (k, 0, False)} for k in "sl"]
        return any(optional(q) and n in _names(q[2]) for q in ps) or len({(self.info.inside(f, self.info.kind, l), self.info.inside(f, self.info.level, l)) for l in ls}) > 1

    def flow(self, x, loc):
        """口が 2 つ以上残る関数へ来た、空になりうる流れ `add (ev x)~ 5`(R51)があれば、(撒く物, その流れを `!_` に置いた並び)。長さ 0 の流れは、着いた口で計算の `!_` と同じに読む(R112)が、
        後の段は、空の時も畳み込みで口が埋まったと読む"""
        h = unb(x[1][0]); ps = self.info.fns[h[1]][0] if h[0] == "id" and h[1] in self.info.fns and h[1] not in loc else ()
        for i, (a, q) in enumerate(zip(x[1][1:-1], ps), 1):      # 値の口へ来た、消えうる物を 1 段上げた器 `ca (~(ev x)) vs`: `!_` を上げても `!_` で、後ろの項の口がずれる
            u = unb(a)
            if u[0] == "lift" and len(u) == 2 and q[0] == "name" and not optional(q) and self.info.level(u[1], loc) == 2 and not self.info.mayfn(u[1], loc) and self.dup(u[1]) and sum(self.most(y, loc) for y in x[1][1:i] + x[1][i + 1:]) >= len(ps): return u[1], ("seq", x[1][:i] + x[1][i + 1:])
        for i, (a, q) in enumerate(zip(x[1][1:], ps), 1):         # 値の口へ来た、並びを 1 段上げた器 `fp (~(x (ev x)))`: 項が消えて 1 つだけ残れば、器でなくその数
            u = unb(a); w = unb(u[1]) if u[0] == "lift" and len(u) == 2 and q[0] == "name" and not optional(q) else ("",)
            if w[0] != "seq" or len(w) > 2 or not isinstance(w[1], list) or len(w[1]) < 2 or self.calls(w, loc) or any(self.info.mayfn(y, loc) or unb(y)[0] == "post" for y in w[1]) or self.info.least(u[1], loc) > 1 or not self.tells(h[1], q[1]): continue
            j = next((j for j, y in enumerate(w[1]) if self.info.level(y, loc) == 2), None)
            if j is None: continue
            if not self.dup(w[1][j]): raise Refuse(EITHER)
            es = w[1][:j] + w[1][j + 1:]
            return w[1][j], ("seq", x[1][:i] + [es[0] if len(es) == 1 and self.info.kind(es[0], loc) == "s" else ("block", ("lift", ("block", ("seq", es) if len(es) > 1 else unb(es[0]))))] + x[1][i + 1:])
        r = self.slide(x, ps, loc) if ps else None
        if r is not None: return r
        for i, a in enumerate(x[1]):
            u = unb(a); r = None
            if u[:2] == ("post", "~") and len(u) == 3:
                if len(ps) - i + 1 < 2 or self.info.level(u[2], loc) != 2: continue
                v = unb(u[2]); vs = [unb(y)[2] if unb(y)[:2] == ("post", "~") else y for y in v[1]] if v[0] == "seq" and len(v) == 2 else ()
                if vs and not any(self.info.mayfn(y, loc) for y in vs):      # 並びを撒いた `add ((f x) (g x))~`: どれか 1 つの項があれば、空でない
                    j = next((j for j, y in enumerate(vs) if self.info.level(y, loc) == 2 and self.dup(y)), None)
                    if min(self.info.level(y, loc) for y in vs) < 2: continue
                    if j is not None and len(vs) > 1:
                        es = v[1][:j] + v[1][j + 1:]; rest = ("post", "~", ("block", ("seq", es) if len(es) > 1 else unb(es[0]))) if len(es) > 1 or unb(es[0])[0] != "post" else unb(es[0])
                        return vs[j], ("seq", x[1][:i] + [rest] + x[1][i + 1:])
                if not self.dup(u[2]): raise Refuse("空になりうる流れ `xs~` を、口が 2 つ以上残る関数へ渡す形で、器を 2 度読めない物は、まだ出せません(空なら、後ろの項が口に入ります)")
                r = u[2], ("id", "__")
            elif u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1: r = self.flow(u, loc)
            if r is not None:
                y = self.veiled(x, i, ("block", r[1]), loc)
                if y is x: continue
                return r[0], y
        return None

    def tame(self, x, loc):
        """値の並びの、既定値の口が開いたまま残りうる呼びの後ろの流れ `(ft (x / x) x 7) x (0 x)~` を、間の項で口が必ず埋まるなら、撒かない器に(余りとして積むだけなので、同じ要素)。
        口が開いたまま流れが来うる形は断る(流れは要素を 1 つずつ、器は丸ごと入る)"""
        if self.calls(x, loc) or not any(unb(y)[:2] == ("post", "~") for y in x[1][1:]): return x
        out, left, dfl, was = [], 0, False, False                    # left: 開いたまま残りうる口の数の上限
        for y in x[1]:
            u = unb(y)
            if u[:2] == ("post", "~") and len(u) == 3 and was and dfl:      # 値の口だけの関数の後ろの流れは、後の段が読む
                if left: raise Refuse("既定値の口が開いたまま残りうる呼びの後ろに、流れ `xs~` を置く形は、まだ出せません(流れは要素を 1 つずつ、器は丸ごと入ります。R51・R107)")
                if not left and not self.info.mayfn(u[2], loc): y = ("block", unb(u[2]))
            elif self.calls(u, loc) and self.info.mayfn(u, loc):
                ps = self.info.fns[unb(u[1][0])[1]][0]; was, dfl = True, dfl or any(optional(q) for q in ps)
                left += max(0, len(ps) - sum(self.info.kind(a, loc) == "s" and self.info.level(a, loc) < 2 and not self.info.mayfn(a, loc) for a in u[1][1:]))
            elif self.info.mayfn(u, loc): return x                      # 合成など、残る口の数えられない関数は、後の段が読む
            else: left = max(0, left - self.info.least(y, loc))
            out.append(y)
        if all(a is b for a, b in zip(out, x[1])): return x
        self.changed = True; return ("seq", out)

    def row(self, x, loc, inner=False, place=False):
        if len(x) > 2: return self.plain(x, loc)
        def keep(y):
            """必ずある左の後ろの器 `0 & (7 7)` は、書いた器 `(7 7)`(後の段は、選ぶ演算の答えの長さを 1 と数える)"""
            u = z = unb(y)
            while z[0] == "bin" and len(z) == 4 and z[1] == "&" and self.info.known(z[2]) is False: z = unb(z[3])
            return ("block", z) if z is not u and z[0] in ("seq", "prod") and self.info.elems(z, loc) is not None else y
        ys = [keep(y) for y in x[1]]
        if any(a is not b for a, b in zip(ys, x[1])): self.changed = True; x = ("seq", ys)
        if self.closes(x, loc): self.changed = True; return ("id", "__")
        x = self.tame(x, loc)
        p = None if inner else self.flow(x, loc)
        def again(y): return self.row(y, loc, inner, place) if y[0] == "seq" else self.walk(y, loc, place)
        if p is not None and p[0] is None: self.changed = True; return again(p[1])
        if p is not None: return self.fork(p[0], lambda: self.row(x, loc, inner, place), lambda: again(p[1]), loc, x)
        if self.calls(x, loc) and self.commas(x, loc):
            x, c, *no = self.sides(x, loc)
            if no: return self.fork(c, lambda: self.row(x, loc, inner, place), lambda: self.row(no[0], loc, inner, place), loc, x)
        if place and not inner and self.rhs is not x and self.dup(x) and (self.info.short(x, loc) or self.calls(x, loc) and self.info.fns[unb(x[1][0])[1]][0][0][0] == "name" and not optional(self.info.fns[unb(x[1][0])[1]][0][0]) and all(self.vain(a, loc) for a in x[1][1:])):
            self.changed = True; return ("id", "__")      # 答えの所に、口が埋まらないまま残った呼び(R125)。実引数が全部消える `fd (tl x) (3 < 2)` も
        if not inner and place is not None and self.rhs is not x:
            y = self.under(x, loc)
            if y is not None: self.changed = True; return y
        h = unb(x[1][0]); fn = h[0] == "id" and h[1] in self.info.fns and h[1] not in loc
        for u in map(unb, x[1][1:] if fn else x[1]):                          # 恒等射は値として口に入り(`inc _` は 1)、口の開いたまま残りうる呼び `(g (f x))` と組めば、どちらも関数で `!_`
            if u[0] == "bin" and len(u) == 4 and u[1] in ("|", ";") and any(self.info.ident(y, loc) for y in ends(u)) and self.info.mayfn(u, loc) and (fn or any(self.info.mayfn(y, loc) and not self.info.whole(y, loc) for y in ends(u))):
                raise Refuse("`!_` になりうる値と恒等射 `_` を論理の演算子で組んだ項 `inc ((f x) | _)` は、まだ出せません(値が `!_` なら、恒等射が値として口に入ります)")
        if fn and any(u[0] == "bin" and len(u) == 4 and u[1] in ("+", "-", "*", "/", "%", "^") and any(unb(o)[0] in ("prod", "seq") and not self.info.mayfn(unb(o), loc) and self.info.kind(o, loc) == "?" and (unb(o)[0] == "prod" or not (unb(unb(o)[1][0])[0] == "id" and unb(unb(o)[1][0])[1] in self.info.fns)) for o in u[2:]) for u in map(unb, x[1][1:-1])):
            raise Refuse("器か数 1 つかが走らせる時に決まる並び `[1 , (6 / x)]` を計算の項に置いた実引数の後ろに、項が続く形は、まだ出せません(1 つだけ残れば数で、計算の答えがあります)")
        its = [self.info.beats(unb(y), loc) for y in x[1]]
        if not inner and place is not None and its[-1] is None: its[-1] = self.last(x, loc)
        if any(z is not None for z in its): self.changed = True; x = ("seq", [y if z is None else self.held(z) for y, z in zip(x[1], its)])      # `inc ((tw x) | inc)` は `inc (tw x)`: 必ず残る値が、丸ごとの関数に勝つ(V7)
        def drowned(y): u = unb(y); return self.drowns(u[1] if u[0] == "lift" and len(u) == 2 else y, loc) == {"u"}
        if any(drowned(y) for y in x[1]): self.changed = True; x = ("seq", [("block", ("id", "__")) if drowned(y) else y for y in x[1]])      # 口が埋まって `!_` になった呼び `1 (h (tw x) (vs ' 2~)) 9`: 後ろの項は飲まない
        x = self.lead(self.spill(self.lead(x, loc), loc), loc)      # 器を書き並べる前にも: 消える実引数を数えると、器の届く口がずれる(`fc (3 < 2) (tw x)` は `fc (tw x)` で、R143)
        sv = None; self.solos(x, loc)
        try:
            sv = Solve(self, x, loc, inner, place); r = sv.result()
            if r is not None:
                if self.info.noisy(x) and any(self.info.hasty(c, x) for c in self.asks(r)): raise Refuse(HASTY)
                if sv.fmix and place is None or self.info.noisy(x) and self.info.acts(x, loc) - self.info.acts(r, loc): raise GiveUp      # 直した形から、書き込みが消えていないか
                r = self.spill(r, loc)
                if sv.mixed and not place:
                    r = self.wrap(r, loc)
                    if r[0] == "seq" and not self.hid(x): self.shown.add(r[1][0][1])      # 書いた並び(呼びの答えでない)
                self.changed = True
                return r
        except GiveUp:
            LEFT[0] = True
            if sv is not None and (sv.weak or sv.held): HIT[0] = True
            if sv.risky() if sv is not None else self.unread(x, loc): raise Refuse("`!_` になりうる実引数と、長さの分からない器か関数の項を一緒に渡す並びは、どの項がどの口に入るかが実行で決まるので、まだ出せません(V3・R122)")
            if not fn and any(self.calls(unb(y), loc) and any(self.info.mayfn(a, loc) for a in unb(y)[1][1:]) for y in x[1][:-1]): raise Refuse(LEFTFN)      # 後の段は、実引数に来て、そのまま返った関数を、`!_` と読んで落とす
        y = self.plain(self.voids(x, loc), loc)
        if fn and y is not x and y[0] == "seq" and len(y) == 2:      # 読んだ後で、いつも `!_` と分かった実引数が、流れの前にある `add (ft 5 6 vs) xs~`
            p = self.slide(y, self.info.fns[h[1]][0], loc)
            if p is not None and p[0] is None: self.changed = True; return again(p[1])
        def sunk(v): return any(self.calls(unb(z), loc) and any(unb(a) == ("id", "__") for a in unb(z)[1][1:]) for z in v[1])
        if not fn and y is not x and y[0] == "seq" and len(y) == 2 and sunk(y) and not sunk(x): self.changed = True; return again(y)      # 読んだ後で、項の呼びの実引数がいつも `!_` と分かった `1 (ba (~(add (tw x) 2))) 9`: 口の残り方から読み直す
        return y

    def asks(self, r):
        """組み分けた枝の条件を、先に読む順に"""
        u = unb(r)
        if u[0] == "cases":
            for c, v in u[1]:
                if c is not None: yield c
                yield from self.asks(v)

    def solos(self, x, loc):
        """長さの見えない器か、数 1 つかが、走らせる時に決まる答えが、口 2 つ以上へ届く呼びを、中の呼びも含めて断る"""
        u = unb(x)
        if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or not u[1]: return
        h = unb(u[1][0]); n = self.info.reach(h[1]) if h[0] == "id" and h[1] in self.info.fns and h[1] not in loc else 0      # 残りの口の数
        for a in u[1][1:]:
            if n >= 2 and self.info.kind(a, loc) in "l?" and self.hid(a) and self.info.solo(a, loc): raise Refuse(SOLO)
            n -= self.info.least(a, loc) if n >= 2 else 0
        for a in u[1]: self.solos(a, loc)

    def under(self, x, loc):
        """括って置いた呼び 1 つに当てた畳み・写像の点なし `[+] (tw (f x) vs)`: 後ろに項が無いので、残った関数は `!_`(R125)。呼びを枝に分けたら、節を枝の中へ入れる。直す所が無ければ None"""
        s, u = unb(x[1][0]), unb(x[1][1])
        if s[0] != "sec" or len(x[1]) != 2 or not (s[1] == "fold" or is_map(s)) or not self.dup(s) or u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or len(u[1]) < 2: return None
        def push(v):
            c = unb(v); return v if c == ("id", "__") else ("cases", [(k, push(w)) for k, w in c[1]]) + tuple(c[2:]) if c[0] == "cases" else ("seq", [x[1][0], ("block", v)])
        y = self.once(u, loc, False, True); c = unb(y); return ("block", push(y)) if c[0] == "cases" and c[2:] == ("nofall",) else None

    def valued(self, y, loc):
        """計算の項・`&` の辺では、残った丸ごとの関数は `!_`: `((f x) | inc) + 1` は `(f x) + 1`"""
        u = unb(y); v = self.info.valside(u, loc, True)
        if v is not None: return v if unb(v)[0] == "id" else ("block", unb(v))
        if u[0] != "bin" or len(u) != 4 or u[1] != "&": return y
        l, r = self.valued(u[2], loc), self.valued(u[3], loc)
        if (self.info.whole(l, loc) or self.info.whole(r, loc)) and not self.info.noisy(u): return ("block", ("id", "__"))
        return y if l is u[2] and r is u[3] else ("block", ("bin", "&", l, r))

    def held(self, z):
        """選ぶ演算の答えに残った値。関数の答えの器でも、長さの見えない器(R143)に数えない"""
        return seen(z) if self.hid(z) else z if unb(z)[0] == "id" else ("block", unb(z))

    def last(self, x, loc):
        """最後の項が `(a | f)`(f は丸ごとの関数、a は `!_` になりうる値)なら a: a が `!_` の時、残った f は取る項が無く、並びの答えは f を消しても同じ
        (`inc inc` も `inc` も、値の所では `!_`。`5 inc` も `5`)。口が全部、既定値の無い名前の関数か、値の並びだけ。違えば None"""
        h, v = unb(x[1][0]), self.info.valside(x[1][-1], loc, True); fn = h[0] == "id" and h[1] in self.info.fns
        return None if v is None or fn and (h[1] in loc or any(q[0] != "name" or optional(q) for q in self.info.fns[h[1]][0])) or not fn and self.info.mayfn(h, loc) else v

    def most(self, a, loc):
        """項の要素の数の上限(分からなければ 99)"""
        a = unb(a); n = 1 if a[0] == "lift" or self.info.kind(a, loc) == "s" else self.info.count(a, loc)
        return n or (sum(self.most(y, loc) for y in a[1]) if a[0] in ("seq", "prod") and len(a) == 2 and not self.info.mayfn(a[1][0], loc) else 99)

    def unread(self, x, loc):
        """記号に置き換える所で諦めた並び(関数か値かが走らせる時に決まる辺のある器など)を後の段に任せると、違う値になりうるか:
        関数の項がある(合成。後の段は、器の要素に数える)か、いつも `!_` の実引数の後ろに、要素の見えている器が来る(`bc (3 < 2) [4 , 6 , (f (6 % m))]`。後の段は、器を次の口へ丸ごと渡す)か、
        1 段上げた数が消えて口の残りうる、既定値のある関数の呼びの後ろに、項が続く(`(fo (~(f x)) (~(g x))) 8`。後の段は、口が埋まったと読む)"""
        def ajar(y):
            u, i_ = unb(y), self.info; h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",)
            return h[0] == "id" and h[1] in self.dfl and h[1] not in loc and any(unb(a)[0] == "lift" for a in u[1][1:]) and sum(i_.level(unb(a)[1] if unb(a)[0] == "lift" else a, loc) < 2 for a in u[1][1:]) < len(i_.fns[h[1]][0])
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and any(ajar(y) for y in x[1][:-1]): return True
        h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and x[1] else ("",)
        if h[0] != "id" or h[1] not in self.info.fns or h[1] in loc: return False
        as_ = [unb(a) for a in x[1][1:]]
        if any(a[0] in ("post", "hole", "not") for a in as_): return False      # `xs~` を撒く形・穴は、後の段が読むか断る
        def opens(a):                                            # いつも `!_` の実引数が消えて、口の残る適用 `add 7 (vs ' x)`
            g = unb(a[1][0]) if a[0] == "seq" and len(a) == 2 and isinstance(a[1], list) and a[1] else ("",)
            return g[0] == "id" and g[1] in self.info.fns and g[1] not in loc and not any(optional(q) for q in self.info.fns[g[1]][0]) and any(self.dying(y, loc) for y in a[1][1:]) and sum(not self.dying(y, loc) for y in a[1][1:]) < len(self.info.fns[g[1]][0])
        if any(self.info.fnform(a, loc) or opens(a) for a in as_): return True
        ps = self.info.fns[h[1]][0]
        for i, a in enumerate(as_[:max(0, self.info.reach(h[1]) - 1)] if not self.info.flat else ()):      # 消えうる、長さの見えない器: 消えた時に、後ろの項だけで口が埋まりうる `f3 (ev x) (~vs) (vs 7)`(埋まらなければ、どちらも `!_`)
            if self.info.kind(a, loc) in "l?" and self.hid(a) and self.info.level(a, loc) == 2 and sum(self.most(y, loc) for y in as_[i + 1:]) >= len(ps) - i: return True
        gone = next((i for i, a in enumerate(as_) if a == ("id", "__") or self.info.void(a, loc) or self.dying(a, loc)), None)
        return gone is not None and any(a[0] == "prod" or a[0] == "seq" and len(a) == 2 and not self.info.mayfn(a[1][0], loc) for a in as_[gone + 1:])

    def idle(self, x, loc):
        """落としてよい、いつも `!_` の演算か(`(mk x) - 1`。読み書きのある物は落とさない)"""
        return unb(x)[0] in ("bin", "cmp") and not self.info.known(unb(x)) and self.dying(x, loc) and self.dup(x)

    def voids(self, x, loc):
        """既定値のある関数へ渡す、いつも `!_` の演算(`f1 1 ((mk 1) << 2)`)を、字面の `__` にした並び。席を取って既定値になるのは後の段が読むが、後の段は字面の `!_` しか見分けない"""
        h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and x[1] else ("",)
        if h[0] != "id" or h[1] not in self.dfl or h[1] in loc: return x
        as_, one = [], True
        for i, a in enumerate(x[1][1:]):                         # 口の数より後ろに書いた物は、どの口にも来ない。前に器があれば、どの口に来るかがここでは決まらない
            if one and i < len(self.info.fns[h[1]][0]) and self.idle(a, loc): as_.append(("id", "__")); continue
            as_.append(a); one = one and (self.info.kind(a, loc) == "s" or self.info.void(a, loc))
        if as_ == x[1][1:]: return x
        self.changed = True; return ("seq", [x[1][0]] + as_)

    def wrap(self, r, loc):
        """答えが値になるか器になるかが走らせる時に決まる並びを、演算の項・実引数の所に置く: 関数に包む(関数の答えなら、機械語は両方を運べる)"""
        names = []
        def ids(y):
            if isinstance(y, tuple) and len(y) == 2 and y[0] == "id" and y[1] in loc:
                if y[1] not in names: names.append(y[1])
            elif isinstance(y, (tuple, list)):
                for z in (kids(y) if isinstance(y, tuple) and y else y):
                    if isinstance(z, (tuple, list)): ids(z)
        ids(r)
        if any(loc[n][0] != "s" or loc[n][1] == 2 or loc[n][2] for n in names):
            raise Refuse("並びの答えが、値になるか器になるかが走らせる時に決まる形(実引数が `!_` なら後ろの項が前へ詰まる)を、演算の項・実引数に置いた所は、まだ出せません。関数に包んで返してください")
        k = 1
        while "row%d_q" % k in self.names: k += 1
        nm = "row%d_q" % k; self.names.add(nm)
        self.done.append(("def", nm, ("lam", [("name", n, None) for n in names or ["_rwz_"]], unb(r))))
        return ("seq", [("id", nm)] + ([("id", n) for n in names] or [("lit", 0)]))

    def steady(self, w, loc):
        """値の定義 w の右辺を、使う所で読んでよいか: 仮引数に隠れる名前が無く、メモリを読むなら、定義より後に書く所が無い"""
        def walk(y, f):
            if isinstance(y, list): return any(walk(z, f) for z in y)
            return isinstance(y, tuple) and bool(y) and (f(y) or any(walk(z, f) for z in kids(y) if isinstance(z, (tuple, list))))
        rhs = self.info.vals[w]
        if walk(rhs, lambda y: y[0] == "id" and len(y) == 2 and y[1] in loc) or not self.dup(rhs): return False
        reads = lambda y: y[0] == "input" or y[0] == "id" and len(y) == 2 and y[1] in self.info.fns and walk(self.info.fns[y[1]][1], lambda z: z[0] == "input")
        if not walk(rhs, reads): return True
        at = next(i for i, nd in enumerate(self.nodes) if (nd[1] if nd[0] == "export" else nd)[:2] == ("def", w))
        writes = lambda y: y[0] == "bin" and len(y) > 1 and y[1] == "#"
        return not any(walk(nd, writes) for i, nd in enumerate(self.nodes) if i > at or (nd[1] if nd[0] == "export" else nd)[1:2] and (nd[1] if nd[0] == "export" else nd)[1] in self.info.fns)

    def sunk(self, w):
        """値の定義 w の右辺が、長さの見えない器を決まった口 2 つ以上へ配る適用(R143)で、いつも `!_` か"""
        u = unb(self.info.vals[w])
        if u[0] != "seq" or not isinstance(u[1], list) or len(u[1]) < 2 or len(u) > 2: return False
        def leaves(t): return [t[1][0]] if t[0] == "v" else leaves(t[2]) + leaves(t[3])
        try: return all(k in "wu" for k in leaves(Solve(self, u, {}, True).tree()))
        except GiveUp: return False

    # ---- 2 度読んでよい式か
    def dup(self, x, seen=None):
        seen = set() if seen is None else seen
        if isinstance(x, list): return all(self.dup(y, seen) for y in x)
        if not isinstance(x, tuple) or not x or x[0] == "lit": return True
        if x[0] == "bin" and len(x) > 1 and x[1] == "#": return False
        if x[0] == "input":
            if self.info.dev: return False
        if x[0] == "id" and len(x) == 2:
            if x[1] == self.cur: return False
            if x[1] in self.info.fns and x[1] not in seen:
                seen.add(x[1]); return self.dup(self.info.fns[x[1]][1], seen)
            return True
        return all(self.dup(y, seen) for y in kids(x) if isinstance(y, (tuple, list)))

    # ---- 括りの口に `!_` が来た時の本体の写し
    def seat(self, f, void):
        """f の void 番の仮引数が `!_` の時の (写しの名前, None) か、仮引数が残らなければ (None, 本体)"""
        key = (f, tuple(sorted(void)))
        ps, body = self.info.fns[f]
        rest = [q for i, q in enumerate(ps) if i not in void]
        gone, empty = set(), set()
        for i in void:
            q = ps[i]
            if q[0] == "destr" and isinstance(q[2], str): empty.add(q[2])
            gone |= set(names_of(q))
        b = blank(body, gone)
        if key not in self.dead: self.dead[key] = True; self.dead[key] = self.nil(b)        # 自分へ戻る呼びは、いつも `!_` と置いて見る
        if self.dead[key]: return None, None
        if not rest:
            if f in self.inl: raise GiveUp
            self.inl.append(f)
            try: return None, self.walk(b, {})
            finally: self.inl.pop()
        if key not in self.clones:
            nm = "%s__v%s" % (f, "_".join(str(i) for i in sorted(void)))
            while nm in self.names: nm += "_"
            self.names.add(nm); self.clones[key] = nm; SEATED.append((nm, f, [i for i in range(len(ps)) if i not in void]))
            self.rhss[nm] = ("lam", rest, b); self.info.fns[nm] = (rest, b); self.info.fnarg[nm] = {rest.index(q) for i, q in enumerate(ps) if i in self.info.fnarg.get(f, ()) and i not in void}
            if f in self.info.nums: self.info.nums = self.info.nums | {nm}      # 口に来る物が数と分かる関数なら、写しも
            for t in (self.info.numb.ins, self.info.numb.outs, self.info.numb.deep, self.info.numb.brk) if self.info.numb is not None else ():
                if f in t: t.add(nm)
            self.info.rv[nm] = 0; self.info.rk[nm] = None
            for _ in range(6):                                   # 自分へ戻る呼びがあれば、落ち着くまで。種類も写しで見る(`bl : [a] y ? a y a` の a が `!_` なら、答えは器でなく y)
                v, k = self.info.level(b, self.info.locs(nm)), self.info.kind(b, self.info.locs(nm)); k = k if self.info.rk[nm] in (None, k) else "?"
                if k == "?" and self.info.rk.get(f) == "l" and self.info.rowish(b, self.info.locs(nm)): k = "l"; self.info.slim.add(nm)
                if v <= self.info.rv[nm] and k == self.info.rk[nm]: break
                self.info.rv[nm] = max(v, self.info.rv[nm]); self.info.rk[nm] = k; self.info.notes.clear()
            if any(q[0] == "destr" for q in rest): self.brk.add(nm)
            self.defs.append(("def", nm, ("lam", rest, b)))
        return self.clones[key], None


    def dying(self, x, loc=()):
        """いつも `!_` になり、落としてもよい式か(書き込み・装置の読みのある物は、値が `!_` でも落とさない)"""
        return not self.info.noisy(x) and self.dies(x, loc)

    def nil(self, b):
        """関数の本体 b の答えは、いつも `!_` か。取る項の無い点なしの畳み・写像 `[+] v`(v は空)も、答えの所に残った関数なので `!_`(R125)"""
        u = unb(b)
        if u[0] == "cases": return all(c is not None and self.dying(c) or self.nil(v) for c, v in u[1])
        return self.dying(b) or u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and unb(u[1][0])[0] == "sec" and all(self.dying(y) for y in u[1][1:])

    def dies(self, x, loc=()):
        """いつも `!_` になる式か(`!_` に置いた名前のためのほか、字面の外れた比べ・そういう定義の名前も)。分からなければ False"""
        x = unb(x); k = x[0]
        if x == ("id", "__"): return True
        if k == "id":
            v = self.info.vals.get(x[1])
            if v is None or x[1] in loc or x[1] in self.info.busy: return False
            self.info.busy.add(x[1])
            try: return self.dies(v)
            finally: self.info.busy.discard(x[1])
        if k == "input" or k in ("neg", "abs") and self.dies(x[1], loc): return self.dies(x[1], loc)
        if k == "cmp" or k == "bin" and len(x) == 4 and x[1] in ("+", "-", "*", "/", "%", "&"):      # 演算の辺に残った関数は `!_`(R76)
            f = [self.info.fnform(y, {n: 0 for n in loc}) and not self.info.fills(y, loc) for y in (x[1] if k == "cmp" else x[2:])]
            if any(f) and (x[2] not in (["!="], ["!=="]) if k == "cmp" else x[1] == "&"): return True
            if any(f) and all(g or self.dies(y, loc) for g, y in zip(f, x[1] if k == "cmp" else x[2:])): return True      # 単独の `!=` も、算術と同じに、有る方が残る(#313 の問1 ウ)
        if (k == "bin" and len(x) == 4 or k in ("cmp", "neg", "abs")) and self.info.void_op(x, loc if isinstance(loc, dict) else {}): return True
        if k == "cmp": return (all if len(x[2]) == 1 and x[2][0] in ("!=", "!==") else any)(self.dies(y, loc) for y in x[1]) or self.info.known(x) is True      # `!=` は、片方だけ `!_` なら有る方
        if k == "bin" and len(x) == 4:
            if x[1] == ";" and all(unb(y)[0] == "lit" and self.info.level(y, {}) == 0 for y in x[2:]): return True      # 両方が値の `;` は `!_`
            if x[1] == "'" and x[3][0] == "id" and self.info.elems(x[2], loc if isinstance(loc, dict) else {}) is not None: return True      # 裸の名前の鍵は欄の名前(R26)で、書いた並び `vs : 4 5 6` には無い
            if x[1] in ("&", "'", "~"): return self.dies(x[2], loc) or x[1] != "'" and self.dies(x[3], loc)
            if x[1] in ("/", "%") and self.info.known(x) is True: return True      # 字面の 0 で割る `1 / 0`: 値の時の当て方は起きない(#582)
            return x[1] != "#" and self.dies(x[2], loc) and self.dies(x[3], loc)      # `|`・`;` と、`!_` が両側で単位の算術
        if k == "cases": return all(c is not None and self.dies(c, loc) or self.dies(v, loc) for c, v in x[1])
        if k == "prod": return all(self.dies(y, loc) for y in x[1])
        if k == "seq" and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0])
            if h[0] == "id" and h[1] in self.info.fns and h[1] not in loc:
                ps, as_ = self.info.fns[h[1]][0], x[1][1:]
                if len(as_) != len(ps) or any(y[0] in ("post", "hole") for y in as_): return False
                if len(ps) == 1 and ps[0][0] == "destr" and ps[0][1] and isinstance(ps[0][2], str) and unb(self.info.fns[h[1]][1]) == ("id", ps[0][2]):      # `tl : [a ~r] ? r` の `tl x`・`tl (||vs||)`: 要素が前の名前の数までなら、残りはいつも空
                    n = self.info.count(as_[0], loc if isinstance(loc, dict) else {})
                    if n is not None and n <= len(ps[0][1]): return True
                bad = {i for i, y in enumerate(as_) if self.dies(y, loc)}
                if bad and any(self.info.kind(y, loc if isinstance(loc, dict) else {}) != "s" for i, y in enumerate(as_) if i not in bad and ps[i][0] == "name" or i > min(bad) and i not in bad): return False      # 後ろの器は、空いた口へ前から入る(`bc (3 < 2) [1 2 3]`)
                if any(optional(q) for q in ps): return len(as_) - len(bad) < sum(1 for q in ps if not optional(q))      # 値の口の `!_` は消えて、後ろの実引数が詰まる(`f1 (3 < 2) 1` は `f1 1`)
                if any(ps[i][0] == "name" and not optional(ps[i]) or ps[i][0] == "destr" and ps[i][1] and (i == len(ps) - 1 or ps[i][2]) for i in bad): return True
                if not bad or any(optional(q) for q in ps): return False
                key = (h[1], tuple(sorted(bad)))
                if key not in self.dead: self.dead[key] = True; self.dead[key] = self.nil(blank(self.info.fns[h[1]][1], {n for i in bad for n in names_of(ps[i])}))
                return self.dead[key]
            return all(self.dies(y, loc) for y in x[1])
        return False


def rest_only(ps, i):
    """最後の口が、残りを受ける名前だけの括り `[~xs]` か"""
    return i == len(ps) - 1 and ps[i][0] == "destr" and not ps[i][1] and isinstance(ps[i][2], str)


def dull(x, n, sunk=False):
    """式 x の中の名前 n は、どこでも器なら `!_` になる計算の項に立つか(器の段の違いが、答えに見えない)。sunk: x がそういう項に立つか"""
    u = unb(x)
    if u == ("id", n): return sunk
    if u[0] == "bin" and len(u) == 4 and u[1] in ("+", "-", "%"): return dull(u[2], n, True) and dull(u[3], n, True)
    if u[0] == "bin" and len(u) == 4 and u[1] in ("*", "/", "^"): return dull(u[2], n, sunk) and dull(u[3], n, True)
    if u[0] in ("neg", "abs"): return dull(u[1], n, True)
    return not any(z == n for z in _names(u))


def _names(x):
    """式に出る名前"""
    if isinstance(x, tuple) and len(x) == 2 and x[0] == "id": yield x[1]
    elif isinstance(x, (tuple, list)):
        for y in x:
            if isinstance(y, (tuple, list)): yield from _names(y)


def blank(x, ns):
    """x の中の名前 ns を `!_` に置く(長さは 0)。内側の仮引数・欄の名前が隠す所は除く。並び・積の中の `!_` は消える(V3・V4)"""
    if not ns: return x
    if isinstance(x, list): return [blank(y, ns) for y in x]
    if not isinstance(x, tuple) or not x: return x
    if x[0] == "id" and len(x) == 2: return ("id", "__") if x[1] in ns else x
    if x[0] == "norm" and len(x) == 2:
        u = unb(x[1]); u = unb(u[2]) if u[0] == "post" and u[1] == "~" else u
        if u[0] == "id" and u[1] in ns: return ("lit", 0)
    if x[0] == "post" and len(x) == 3 and x[1] == "~" and unb(x[2])[0] == "id" and unb(x[2])[1] in ns: return ("hole",)      # 空の流れは、書いた `_` と同じ(R84)
    if x[0] == "lam":
        n2 = ns - {n for q in x[1] or [] for n in names_of(q)}
        return ("lam", blank(x[1], n2), blank(x[2], n2)) + tuple(x[3:])
    if x[0] == "struct" and isinstance(x[1], list):
        n2 = ns - {f[0] for f in x[1] if isinstance(f, tuple) and f and isinstance(f[0], str)}
        return ("struct", [tuple(blank(z, n2) if isinstance(z, (tuple, list)) else z for z in f) if isinstance(f, tuple) else f for f in x[1]]) + tuple(x[2:])
    if x[0] == "bin" and len(x) == 4 and x[1] == "'" and x[3][:1] == ("id",): return (x[0], x[1], blank(x[2], ns), x[3])
    hd = x[:1] if isinstance(x[0], str) else ((blank(x[0], ns) if isinstance(x[0], (tuple, list)) else x[0]),)
    return tuple(hd) + tuple(blank(y, ns) if isinstance(y, (tuple, list)) else y for y in x[1:])


class Solve:
    """1 つの並びを読む"""
    def __init__(self, rows, x, loc, inner=False, place=False, lifts=False):
        self.r, self.x, self.loc, self.info, self.inner, self.open = rows, x, loc, rows.info, inner, inner or place is None
        self.lifts = lifts or any(f in rows.dfl or f in rows.info.fns and any(q[0] == "destr" for q in rows.info.fns[f][0][:-1]) for f in _names(x))      # 1 段上げた器 `~(ev x)` を読むか: 空の時に、値の口だけの関数の呼びは、後の段でも `!_`
        self.atoms, self.used, self.asg, self.nested, self.n, self.seen, self.lastx, self.unsized, self.opened, self.place = {}, set(), {}, False, 0, {}, None, False, [], place
        self.weak = set(); self.levs = {}; self.src = {}; self.hard = None; self.hung = []; self.fed = set(); self.loose = set(); self.told = False; self.over1 = set(); self.flood = {}; self.alone = set()      # alone: 実引数 1 つとして渡った項。over1: 答えに余りが出うる flood の呼び。bared: 長さの見えない器に数えない項(選ぶ演算の答え)があるか。hung: 器を配った呼びの答えを受けて、口が開いたまま閉じた括り。fed: そのうち、後の項を受けた物。loose: 並びの中で、余りの出うる答えを受けて口が開いたままの呼び(後の項を受ければ外す)。flood: 長さの分からない器を口へ配った呼びの答えの鍵 → 呼びの形
        self.wide = False; self.head_input = self.maybe = self.mixed = self.rows = self.inrow = self.uns = self.fmix = self.tailfn = self.fnitem = self.weakitem = self.held = self.shown = self.bared = False; self.poured = set(); self.pours = []; self.pourkeys = {}; self.lost = False
        self.vloc = {k: (a, b, False) for k, (a, b, c) in loc.items()}      # 仮引数は値と見る(関数を受ける仮引数の並びは、後の段が読む)
        self.loud = self.info.noisy(x); self.did = None            # 外へ働く式があるか。数え直している間だけ、走った式の並び
        self.sx = self.sym(x, True)
        self.fnrow = bool(self.used)

    # ---- 項を記号に置き換える
    def sym(self, y, top=False, head=False):
        if y[0] == "block" and y[2:] == SEEN: self.shown = True; return ("bin", "|", ("id", "__"), ("block", self.sym(y[1])))
        if y[0] == "block" and len(y) == 2 and isinstance(y[1], tuple): return ("block", self.sym(y[1], head=head))
        if within(y): return self.atom(y)                      # 書き開いた器の要素 `(mk 75) ' 0`: 必ずある数
        if y[0] == "lift" and len(y) == 2 and self.lifts and not top and self.info.kind(y[1], self.loc) == "l" and not self.info.mayfn(y[1], self.loc):      # 1 段上げた器 `~(ev x)`: 口には、器 1 つが丸ごと入る。中の器が `!_` なら `!_`
            nm = "__sy%d" % len(self.atoms); v = self.sy(self.r.walk(y[1], self.loc), self.info.level(y[1], self.loc), False)
            v.node, v.kind, v.inrow = ("lift", v.node), "up", self.inrow; self.atoms[nm] = v; self.src[nm] = y; return ("id", nm)
        if y[0] == "seq" and len(y) == 2 and isinstance(y[1], list) and len(y[1]) >= 2:
            if not top: self.nested = True
            h = unb(y[1][0])
            if not top and is_map(h) and self.info.kind(y, self.loc) == "l": return self.atom(y)      # 写像の点なしの答え: 書いた切り出しと同じ、見える器
            if not top and is_fold(h) and not self.info.mayfn(y, self.loc): return self.atom(y)      # 当てた畳みの答え `[+] xs`: 数か、空なら `!_`
            if self.info.mayfn(h, self.loc) and not (h[0] == "seq" or h[0] == "id" and (h[1] in self.info.fns or h[1] in self.info.vals) and h[1] not in self.loc or h[0] == "bin" and h[1] in ("|", ";", "&")): raise GiveUp
            if not top and unb(y[1][0])[0] == "input": self.head_input = True
            if not top and self.info.level(y, self.loc) == 2: self.maybe = True
            row = not top and not self.info.mayfn(y[1][0], self.loc)      # 値の並び(呼びでない)
            if row: self.rows = True
            if row and self.info.level(y[1][0], self.loc) and any(self.info.mayfn(z, self.loc, True) for z in y[1][1:]): self.tailfn = True
            if row and any(self.info.mayflt(z, self.loc) for z in y[1]): raise GiveUp      # 並びは Int の項も Float に揃える: 項をばらすと `2.0` が 2 に戻る
            old, self.inrow, ou, self.uns = self.inrow, row, self.uns, row and h[0] == "input"
            if any(self.fnlike(z) or unb(z)[0] in ("seq", "bin") and self.info.mayfn(z, self.vloc, True) for z in y[1][1:]) or h[0] == "seq" and self.info.mayfn(h, self.vloc, True): self.fnitem = True
            elif any(unb(z)[0] in ("seq", "bin") and self.info.mayfn(z, self.vloc) for z in y[1][1:]) or h[0] == "seq" and self.info.mayfn(h, self.vloc): self.weakitem = True      # 見立てで `!_` になりうるだけの実引数
            try: return ("seq", [self.sym(z, head=i == 0) for i, z in enumerate(self.r.sunken(y[1], self.loc))])
            finally: self.inrow, self.uns = old, ou
        if y[0] == "id" and y[1] in self.info.fns and y[1] not in self.loc: self.used.add(y[1]); return y
        z = self.info.kept(y, self.loc, self.r.isval) if not top else None
        if z is not None and self.unseen(z): self.bared = True; return ("bin", "|", ("id", "__"), ("block", self.sym(z)))
        if z is not None: return ("block", self.sym(z))        # 選ぶ演算の答えは、長さの見えない器(R143)に数えない
        if y[0] == "prod" and not top and len(y) == 2:               # `!_` の辺は消える(V4): 1 つだけ残れば、その辺そのもの
            es = [z for z in y[1] if not self.info.void(z, self.loc) and not self.r.idle(z, self.loc)]
            if 1 < len(es) < sum(1 for z in y[1] if not self.info.void(z, self.loc)): return self.sym(("prod", es), head=head)
            if len(es) == 1 < len(y[1]) and not self.r.pend(es[0], self.loc) and not self.info.mayfn(es[0], self.loc):
                return self.sym(seen(es[0])) if self.unseen(es[0]) else ("block", self.sym(es[0]))      # 書いた積の答えも、長さの見えない器に数えない
        if y[0] == "prod" and self.info.fnform(y, self.loc):
            self.fnitem = True; return ("block", self.sym(next(z for z in y[1] if not self.info.void(z, self.loc))))
        if y[0] == "id" and len(y) == 2 and y[1] in self.info.vals and y[1] not in self.loc and y[1] not in self.opened and self.info.mayfn(y, self.loc) and self.r.steady(y[1], self.loc):
            self.fnitem = True; self.r.spent.add(y[1])
            if self.r.sunk(y[1]): nm = "__sy%d" % len(self.atoms); self.atoms[nm] = S.UNIT; return ("id", nm)      # 右辺が長さの見えない器の適用なら、その行で閉じて `!_`(R143)
            self.opened.append(y[1])                               # 関数でありうる値の定義 `w : f 5`: 右辺を開く(後ろの項を取る)
            try: return ("block", self.sym(self.info.vals[y[1]]))
            finally: self.opened.pop()
        if y[0] == "bin" and len(y) == 4 and y[1] in ("|", ";", "&") and self.info.mayfn(y, self.loc) and not top:      # 辺に関数の立つ論理の演算子: 答えが関数なら、後ろの項を取る
            self.fnitem = self.bared = True; return ("bin", y[1], self.sym(y[2]), self.sym(y[3]))
        if y[0] not in ATOMS or y in HOLES or self.info.mayfn(y, self.loc): raise GiveUp
        if y[0] == "prod" and not top and len(y) == 2 and any(self.info.mayfn(z, self.loc) for z in y[1]):      # 関数の辺は、値の辺が残れば消える(V4。隣の辺の値は取らない)
            fl = [None if head else self.r.fill(z, self.loc) for z in y[1]]      # 既定値の口だけが開いた適用は、`,` の辺で埋まって値になる
            if any(fl): return self.edges(y[1], fl)
            es = [z for z in y[1] if not self.r.isfn(z, self.loc)]
            es = [self.r.walk(z, self.loc) if self.info.mayfn(z, self.loc) and self.r.isval(z, self.loc) else z for z in es]      # 余った関数の消える呼び(`add 1 3 (sec 4)`)は、読んだ後の形で見る
            if any(self.info.mayfn(z, self.loc) for z in es):
                if head: raise GiveUp
                return self.edges(es, [None] * len(es))      # 関数か値かが走らせる時に決まる辺
            if all(self.info.level(z, self.loc) == 2 for z in es): raise GiveUp      # 値の辺が全部消えうる(1 つだけ残った関数の辺は、関数そのもの)
            return ("block", self.sym(("prod", es) if len(es) > 1 else seen(es[0]) if self.unseen(es[0]) else es[0]))
        if y[0] == "prod" and not top and len(y) == 2 and len(y[1]) >= 2 and all(self.info.kind(z, self.loc) == "s" for z in y[1]):      # 数だけの `1 , x` は、書いた並び `1 x` と同じ平らな器
            its = [unb(z) for z in self.sym(("seq", list(y[1])))[1]]
            for z in its:
                a = self.atoms.get(z[1][1] if z[0] == "input" else z[1]) if z[0] in ("input", "id") else None
                if isinstance(a, Sy): a.uns = False
            return ("block", ("seq", [z[1] if z[0] == "input" else z for z in its]))      # ただし `(@p) , x` の長さは見える(`(@p) x` は番地の呼びで、見えない)
        return self.atom(y)

    def edges(self, es, fl):
        """関数でありうる辺のある `,` の並びを、書いた並びと同じ平らな記号の並びに。fl は埋まった形(Info.filled)。
        数か関数かが走らせる時に決まる辺は、必ず残る値の辺が隣にあれば、関数の時に消える(V4)"""
        fn = [f is None and self.info.mayfn(z, self.loc) for z, f in zip(es, fl)]
        keep = [i for i, z in enumerate(es) if not (fn[i] and self.r.isfn(z, self.loc)) and (fl[i] or not self.r.dying(z, self.loc))]
        sure = any(fl[i][1] < 2 if fl[i] else not fn[i] and self.info.level(es[i], self.loc) < 2 for i in keep)
        if any(fl[i] is None and self.info.edge(es[i], self.loc) != "s" for i in keep) or not sure and (len(keep) < len(es) or any(fn[i] or fl[i] for i in keep)): raise GiveUp
        self.nested = self.rows = True; old, self.inrow = self.inrow, True; its = []
        try:
            for i in keep:
                if fl[i] or fn[i]:
                    nm = "__sy%d" % len(self.atoms); lev = fl[i][1] if fl[i] else 2; v = self.sy(self.r.walk(fl[i][0], self.loc) if fl[i] else self.r.shut(es[i], self.loc), lev, False); v.inrow = True
                    if lev == 2: v.seen, v.lev = True, 2; self.weak.discard(v.key); self.levs[v.key] = 2      # 消えるかどうかを、走らせる時に見る
                    self.atoms[nm] = v; self.src[nm] = es[i]; its.append(("id", nm)); continue
                z = unb(self.sym(es[i])); a = self.atoms.get(z[1][1] if z[0] == "input" else z[1]) if z[0] in ("input", "id") else None
                if isinstance(a, Sy): a.uns = False
                its.append(z[1] if z[0] == "input" else z)
        finally: self.inrow = old
        return ("block", ("seq", its) if len(its) > 1 else its[0])      # 1 辺だけ残れば、その辺そのもの(V4)

    def fnlike(self, y):
        """関数か(並びの頭でない所に立てば、前の関数との合成か、値の後ろで余る関数)"""
        return self.info.fnform(y, self.loc)

    def atom(self, y):
        nm = "__sy%d" % len(self.atoms); node = self.r.walk(y, self.loc); u = unb(y)
        if self.r.dying(y, self.loc) or self.loud and self.r.dies(y, self.loc): vals = S.UNIT      # 外へ働く式も。働きは owes が残す
        else:
            lev, k = self.info.level(y, self.loc), self.info.kind(y, self.loc); e = self.info.elems(y, self.loc)
            if e is not None:
                vals = [self.sy(z, 0, False) for z in e]
                for i, z in enumerate(vals): z.grp = (nm, i, len(vals), node); z.inrow = True
            elif k == "l": vals = [self.sy(node, lev, True)]
            else: vals = self.sy(node, lev, False); vals.kind = "s" if k == "?" and chosen(u) and self.info.single(y, self.loc) else k; vals.inrow = self.inrow
        self.atoms[nm] = vals; self.src[nm] = y
        return ("input", ("id", nm)) if u[0] == "input" else ("id", nm)

    def sy(self, node, lev, lst):
        self.n += 1; s = Sy(1 << 80 | self.n); s.seen = lev < 2 or self.info.seen_void(node)
        s.node, s.lev, s.lst = node, lev if s.seen or WEAK[0] else 1, lst
        s.key = repr(node) if self.r.dup(node) else "%s#%d" % (repr(node), self.n)
        self.levs[s.key] = max(s.lev, self.levs.get(s.key, 0))
        if s.lev == 2 and not s.seen: self.weak.add(s.key)
        s.grp = None; s.guard = frozenset(); s.call = None; s.kind = "s"; s.inrow = False; s.uns = self.uns; self.seen[s.key] = node
        return s

    # ---- 処理系で畳む
    def fold(self):
        env = S.Env()
        for f in self.used: env.set(f, S.Closure(params=self.info.fns[f][0], body=("symbody", f), env=env))
        for nm, v in self.atoms.items():
            if isinstance(v, Sy) and self.asg.get(v.key) is False: v = S.UNIT
            elif type(v) is list and len(v) == 1 and self.asg.get(v[0].key) is False: v = S.UNIT
            env.set(nm, S.WLen(v) if type(v) is list and not any(e.lst for e in v) else v)
        if self.did is not None:
            loud, get = {nm for nm in self.atoms if self.acts(self.src.get(nm, ()))}, env.get
            def look(nm):
                if nm in loud: loud.discard(nm); v = self.atoms[nm]; self.did += [self.src[nm]] if not isinstance(v, (Sy, list)) else [(v[0] if isinstance(v, list) else v).node] if not isinstance(v, list) or v[0].lst else [v[0].grp[3]]
                return get(nm)
            env.get = look
        nw, nl, dr = len(S.WARNINGS), S.LEFTOVERS[0], S.DEFRHS[0]; self.pours = []; self.evs = {}; self.sank = False; self.hung = []; self.fed = set(); self.loose = set()
        S.DEFRHS[0] = {**self.r.rhss, **self.src}
        o = S.run_fixed, S.apply, S.ev, S.sink_fn, S._ev_seq, S.ev_unit_op, S.binop, S.Pipe, S.compose
        S.run_fixed, S.apply, S.ev, S.sink_fn, S._ev_seq = (lambda g: self.record(g, o[0])), (lambda f, x: self.feed(f, x, o[1])), (lambda n, e: self.read(n, e, o[2])), (lambda need=0: self.sink(o[3], need)), \
            (lambda items, e, pre=None: self.tail(items, e, pre, o[4]))
        S.ev_unit_op, S.binop = (lambda n, e: (n[2] == ("id", "__") or (self.decide(n[2], e), self.decide(n[3], e), n[1] == "|" and self.overs(n, e))) and o[5](n, e)), (lambda op, l, rt: self.known_binop(op, l, rt, o[6]))
        S.Pipe, S.compose = self.piped(o[7]), (lambda f, g: self.full(f) and o[8](f, g))
        try: return S.ev(self.sx, env)
        except (S.SignError, RecursionError): raise GiveUp
        finally:
            S.run_fixed, S.apply, S.ev, S.sink_fn, S._ev_seq, S.ev_unit_op, S.binop, S.Pipe, S.compose = o
            for kv in S.WARNINGS[nw:]: S.WARN_LINES.pop(kv, None)
            del S.WARNINGS[nw:]; S.LEFTOVERS[0] = nl; S.DEFRHS[0] = dr

    def read(self, n, env, ev):
        if n[0] == "input" and isinstance(n[1], tuple) and n[1][0] == "id" and n[1][1] in self.atoms: return env.get(n[1][1])
        if n[0] == "bin" and len(n) == 4 and n[1] in ("|", ";", "&"):      # 辺は decide と本物の両方が見るので、覚えないと入れ子の深さで手間が倍々になる
            k = (id(n), id(env))
            if k not in self.evs: self.evs[k] = (n, env, ev(n, env))      # n と env も持っておく(id が使い回されないように)
            return self.evs[k][2]
        return ev(n, env)

    def decide(self, n, env):
        """論理の演算子の辺: 値か `!_` かで読み方が変わる"""
        self.settle(S.ev(n, env)); return True

    def overs(self, n, env):
        """`a | b` の左が、計算の溢れだけで `!_` になりうる(level 1)時も、右が値なら、そこで分ける(分けないと右が捨てられる。2027-01-01。
        `g ((h (z / y) (z * 300)) | 2)` で z * 300 が溢れると、2 でなく `!_` を渡していた)。右が関数・器の時は、前のとおり溢れを読まない"""
        a, b = S.ev(n[2], env), S.ev(n[3], env)
        if not isinstance(a, Sy) or a.lst or not isinstance(b, Sy) or b.lst: return
        k = next((k for k in sorted(a.guard) + [a.key] * (a.lev == 1) if k not in self.asg and (k == a.key or self.levs.get(k) == 1)), None)      # 実引数の次に、呼びそのもの(呼び先の中の溢れ)
        if k is not None: raise Need(k)

    def settle(self, v):
        for e in (v if isinstance(v, list) else [v]):
            if isinstance(e, Sy) and not e.lst and e.lev == 2 and e.key not in self.asg: raise Need(e.key)
            if isinstance(e, Sy) and e.lst: raise GiveUp
            if isinstance(e, Sy): self.guards(e)

    def guards(self, e):
        """呼びの答え e が、最後の括りの口に来た空の器・`!_` で `!_` になりうるなら、そこを先に決める(見張りの鍵)"""
        for k in sorted(e.guard):
            if self.levs.get(k) == 2 and k not in self.asg: raise Need(k)

    def undecided(self, e):
        """項 e が走らせる時に `!_` になりうるのに、まだ決めていない鍵(e そのものか、見張り)。無ければ None"""
        if e.lev == 2 and e.key not in self.asg: return e.key
        return next((k for k in sorted(e.guard) if self.levs.get(k) == 2 and k not in self.asg), None)

    def anyof(self, es):
        """2 つ以上の項を括った器が空(どの項も `!_`)になりうるなら、どれかが残るかを見る鍵(`a | b | c`)。必ず残るなら None"""
        lev = min(2 if self.undecided(e) else 1 if e.lev == 1 or any(self.levs.get(k) == 1 for k in e.guard) else 0 for e in es)
        if not lev: return None
        node = es[-1].node
        for e in reversed(es[:-1]): node = ("block", ("bin", "|", e.node, node))
        self.n += 1; k = repr(node) if self.r.dup(node) else "%s#%d" % (repr(node), self.n)
        self.levs[k] = max(lev, self.levs.get(k, 0)); self.seen[k] = node
        if lev == 2 and any(e.key in self.weak or e.guard & self.weak for e in es): self.weak.add(k)
        return k

    def known_binop(self, op, l, rt, binop):
        self.settle(l); self.settle(rt())
        return binop(op, l, rt)

    def tail(self, items, env, pre, ev_seq):
        """`(x inc) 3` の並び `x inc` は、x があれば余った inc が消えて x、x が `!_` なら inc そのもの(後ろの 3 を取る): 前の項が全部消えうる時は、消えるかどうかで分ける"""
        if self.did is not None: return ev_seq(items, env, pre)      # 走る式を数える間は、項を 1 度ずつだけ読む
        if pre is None and len(items) >= 2 and (self.open or items is not self.sx[1]):
            lead = None
            for i, m in enumerate(items):
                v = S.ev_head(m, env)                         # 並びの項なので、既定値の口だけが開いた適用は埋めない(R107)
                if S.is_unit(v) and not (isinstance(v, S.Closure) and v.__dict__.get("sink")): continue
                w = v[0] if isinstance(v, list) and len(v) == 1 and isinstance(v[0], Sy) and v[0].lst else v      # 空になりうる器も、空なら消える
                if isinstance(w, Sy) and self.undecided(w): lead = lead or self.undecided(w); continue
                if lead and isinstance(v, S.Closure) and (not v.dead or v.__dict__.get("sink")):
                    r = v if i == len(items) - 1 else ev_seq(items[i:], env)
                    if isinstance(r, S.Closure) and (not r.dead or r.__dict__.get("sink")): raise Need(lead)      # 飲みかけの呼び(R143)も、前の項が消えれば、括りの外の項まで飲む
                elif i == 0 and isinstance(v, S.Closure) and len(items) > 2: self.after(items, env, ev_seq)
                break
        r = ev_seq(items, env, pre)
        if self.flood and items is not self.sx[1] and isinstance(r, S.Closure) and not r.dead:      # 器を配った呼びの答えを受けて、口が開いたまま閉じた括り `(bn (bb z r))`(feed)。合成 `(cb (nl z) (g r))` なら、段ごとに
            for c in r.parts or (r,): self.hung.append((c.args, self.floods(c.args), any(self.floods([a]) & self.over1 and (self.shown or self.bared or len(c.args) - j + S.fixed_reach(c) < 2) for j, a in enumerate(c.args))))
        if isinstance(r, list) and len(r) > 1 and isinstance(r[0], Sy) and getattr(r[0], "risk", None) and items[0][0] == "id" and items[0][1] in self.used: EXACT.update(r[0].risk); RISKS.update((items[0][1], c.split("'", 6)[5]) for c in r[0].risk)      # `hd (g r) x 5`: g の答えに余りが出れば、長さの見えない器が口 2 つへ届いて、後ろの 5 ごと `!_`(R143)
        if self.flood:                                           # `add 1 ((be r) (f z))`: f z が `!_` でも、口の開いたままの `be r` の括りの口に座る。項は落ちるので、足りない長さを `!_` と読まず、止める
            for m, n in zip(items, items[1:]):
                u = unb(m); h = unb(u[1][0]) if u[0] == "seq" and isinstance(u[1], list) and u[1] else ("",)
                if h[0] == "id" and h[1] in self.used and any(q[0] == "destr" for q in self.info.fns[h[1]][0][1:]) and S.is_unit(S.ev_head(n, env)): STOPS.update(self.floods([S.ev_head(m, env)]))
        if isinstance(r, list) and items is not self.sx[1]:         # 括りの中の並びの器: 口へ配って余れば、1 つでも器のまま(out)
            for e in r:
                if isinstance(e, Sy): e.inrow = True
        return r

    def floods(self, args):
        """実引数の中の、長さの分からない器を口へ配った呼び"""
        its = [repr(e.node) for a in args for e in (a if isinstance(a, list) else [a]) if isinstance(e, Sy)]
        return {c for c in self.flood.values() if any(c in t for t in its)}

    def after(self, items, env, ev_seq):
        """`(cs 4 (g (x > 5))) 8`: 口の埋まった呼びの後ろに関数が余る。呼びの答えがあれば関数は消え、`!_` なら関数が残って後ろの 8 を取るので、答えが消えるかどうかで分ける"""
        def left(v): return isinstance(v, S.Closure) and (not v.dead or v.__dict__.get("sink"))      # 口の開いた関数か、後ろの項を飲む途中の呼び(R143)
        for j in range(2, len(items)):
            v = S.ev_head(items[j], env)
            if not left(v): continue
            p = ev_seq(items[:j], env); k = self.undecided(p) if isinstance(p, Sy) and not p.lst else None
            r = v if j == len(items) - 1 else ev_seq(items[j:], env)
            if k is None or not left(r): return
            if not self.r.dup(p.node): raise GiveUp
            raise Need(k)

    def hidden(self):
        """長さの見えない器を決まった口 2 つ以上へ配る呼び(R143。答えは `!_`)があるか。括らずに後ろへ書いた項は並びごと `!_` で、
        口の埋まった形を括って並びの項に置けば、そこで閉じる(`1 (add (g 3) 4) 2` は `[1, 2]`)"""
        def unseen(a):
            u = unb(a)
            if is_seen(a): return False
            if u[0] == "id" and u[1] in self.info.vals and u[1] not in self.loc and u[1] not in self.info.busy:      # `xs : mk 3` の xs
                self.info.busy.add(u[1])
                try: v = unb(self.info.vals[u[1]]); h = unb(v[1][0]) if v[0] == "seq" and isinstance(v[1], list) and v[1] else ("lit", 0); return self.info.kind(v, {}) == "l" and (h[0] == "input" or h[0] == "id" and h[1] in self.info.fns)
                finally: self.info.busy.discard(u[1])
            if u[0] != "seq" or not isinstance(u[1], list) or len(u[1]) < 2: return False
            h = unb(u[1][0])
            return h[0] == "input" or h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc and self.info.kind(u, self.loc) == "l"
        def walk(y, top):
            u = unb(y)
            if u[0] != "seq" or not isinstance(u[1], list) or not u[1]: return False
            h = unb(u[1][0])
            if h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc:
                ps, as_ = self.info.fns[h[1]][0], u[1][1:]
                n = self.info.reach(h[1])
                if top and any(unb(unb(a)[1][0])[0] == "id" and unseen(a) and self.info.level(a, self.loc) < 2 and n - i >= 2 for i, a in enumerate(as_) if unb(a)[0] == "seq" and unb(a)[1]): return True
                if (len(as_) >= len(ps) if not top else self.r.rhs is self.x and self.r.cur in self.r.heads) and any(unseen(a) and n - i >= 2 and (top or self.info.level(a, self.loc) < 2) for i, a in enumerate(as_)): return True
            return any(walk(a, False) for a in u[1])
        return walk(self.x, True)

    def sink(self, mk, need):
        """長さの見えない器(関数の答え・`(@p) 9` のように頭が番地の並び。R143)を、決まった口 2 つ以上へ配る形は、並びごと `!_`"""
        if not (isinstance(self.lastx, list) and all(isinstance(e, Sy) for e in self.lastx)): raise GiveUp
        un = [k for k in map(self.undecided, self.lastx) if k is not None]
        if un and len(self.lastx) - len(un) < 2: raise Need(un[0])      # `h3 2 (lt 9 x x) x`: `lt 9 x` が `!_` なら、余りの x が 1 つ残る。器でなく数なので、決まった口に入る
        if self.info.crates is not None and any(self.info.crates.at(e.node, getattr(self.loc, "of", None)) & 1 for e in self.lastx if isinstance(e.node, tuple)):
            raise Refuse("構造体かもしれない物を、残りの口 `[~p]` の関数に通してから、決まった口 2 つ以上の関数へ渡す形は、まだ出せません(構造体は 1 つの項で、長さの見えない器(R143)ではありません)")
        self.unsized = self.sank = True; self.r.unsized.add(self.lastf)
        return mk(need)

    def feed(self, f, x, apply):
        for a, ks, _ in self.hung:
            if isinstance(f, S.Closure) and f.args is a: self.fed.add(id(a)); EXACT.update(ks)      # `1 (bn (bb z r)) 9`: bb の答えに余りが出れば、bn の口は括りの中で埋まり、後ろの 9 は取らない。余りの無い読みなので、余りを積む形にせず、長さが違えば止める
        if self.flood: self.alone |= {e.key for e in (x if isinstance(x, list) and len(x) == 1 else [x]) if isinstance(e, Sy)}
        self.lastx = x; self.lastf = f.body[1] if isinstance(f.body, tuple) and f.body[0] == "symbody" else "_"
        if isinstance(f, S.Closure) and f.params is not None and isinstance(x, Sy) and (x.call or chosen(unb(x.node))) and x.kind == "?" and len(f.args) < len(f.params) \
                and not (len(f.args) == len(f.params) - 1 and f.params[-1][0] == "destr"):      # 数か器かが走らせる時に決まる答えを、決まった口へ渡す(器なら要素が前から口へ入る)
            def gone(e): return e is S.UNIT or isinstance(e, Sy) and e.lev == 2 and e.key != x.key or isinstance(e, list) and any(gone(z) for z in e)
            self.lost = bool(self.asg) or (self.undecided(x) is not None if x.call else any(gone(v) for v in self.atoms.values())); raise GiveUp      # `!_` かどうかで読みが変わる項も絡むなら、後の段には任せない(選ぶ形そのものが `!_` になる時は、後の段も口が埋まらないと見る)
        if isinstance(f, S.Closure) and f.params is not None and isinstance(x, Sy) and x.lev == 2 and not x.lst and x.key not in self.asg:      # 計算の溢れだけの `!_`(lev 1)は組み分けない(呼びごと `!_`)
            q = f.params[len(f.args)] if len(f.args) < len(f.params) else None
            if not (q is not None and rest_only(f.params, len(f.args))): raise Need(x.key)      # `[~xs]` だけの最後の口は、機械語でも 0 個を受ける
        if isinstance(f, S.Closure) and f.params is not None and isinstance(x, Sy):      # 最後の括りの口が空なら `!_` になる呼びの答え(見張りの鍵)
            if not (len(f.args) < len(f.params) and rest_only(f.params, len(f.args))): self.guards(x)
        if isinstance(f, S.Closure) and f.params is not None and isinstance(x, list) and f.params and f.params[-1][0] == "destr" and 0 < len(f.params) - len(f.args) - 1 < len(x):
            # 器の要素が前の口と最後の括りの口に分かれる: `!_` の要素は器から消えるので、残った数によっては最後の口まで届かず、口が開いたまま(`q (7 (f 5))` は `q 7`。`q 7 (f 5)` の `!_` は席を取る)
            un = [self.undecided(e) for e in x if isinstance(e, Sy)]
            if len(x) - sum(k is not None for k in un) < len(f.params) - len(f.args): raise Need(next(k for k in un if k is not None))
        if isinstance(f, S.Closure) and f.params is not None and isinstance(f.body, tuple) and f.body[0] == "symbody" and isinstance(x, list) and any(isinstance(e, Sy) and e.lst for e in x) \
                and len(f.args) < len(f.params) and not (len(f.args) == len(f.params) - 1 and f.params[-1][0] == "destr") and not optional(f.params[len(f.args)]):      # 既定値の口に来た器は、丸ごと入る
            for e in x:
                if e.lev == 2 and e.key not in self.asg: raise Need(e.key)      # 空の器なら `!_` と同じ
            if id(x) in S.UNSEEN and S.UNSEEN[id(x)] is x and S.fixed_reach(f) >= 2: return S.sink_fn(len(f.params) - len(f.args) - 1)
            its = self.unpack(x)
            if its is None:                                    # 前の、長さの決まる項だけで口が埋まる `g (9 (ev x))` は `(g 9) (ev x)`
                own = []
                for i, e in enumerate(x):
                    if len(own) >= len(f.params) - len(f.args): return apply(f, S.WLen(own + x[i:]))
                    z = self.unpack([e])
                    if z is None: break
                    own += z
            return self.pour(f, x) if its is None else S.apply(f, S.WLen(its))      # 長さが前もって決まる器は、要素を 1 つずつ配る(余りは答えの後ろに積む)
        def spare(c): return any(self.floods([a]) & self.over1 and (self.shown or self.bared or len(c.args) - j + S.fixed_reach(c) < 2) for j, a in enumerate(c.args))
        def name(c): return repr((c.body, [getattr(e, "node", None) for a in c.args for e in (a if isinstance(a, list) else [a])]))
        if self.loose and isinstance(f, S.Closure) and isinstance(f.args, list): self.loose.discard(name(f))
        self.told = False; y = apply(f, x)
        if self.flood and isinstance(y, S.Closure) and not y.dead and y.params is not None and isinstance(y.args, list) and spare(y): self.loose.add(name(y))
        if S.is_unit(y) and self.flood and not self.told and isinstance(f, S.Closure) and f.params is not None and any(optional(q) for q in f.params): EXACT.update(self.floods(list(getattr(f, "args", None) or []) + [x]) & self.over1)      # `kd (add r 5) (tw z)`: add の答えを 1 つと見て `!_` になった呼び。余りが出れば、次の口へ入って値になりうるので、長さが違えば止める
        return y

    def full(self, f):
        """長さの分からない器を渡した呼び(pour)の後ろに関数が続く: 器で口が埋まっていれば余った関数は消え、埋まっていなければ合成になる。どちらかは走らせるまで分からない"""
        if getattr(f.native, "pour", False): self.lost = True; raise GiveUp
        return True

    def piped(self, pipe):
        """処理系の Pipe(関数の段の並び)。後ろに関数が足される時に、前の段を見る"""
        full = self.full
        class Stages(list):
            def extend(st, xs):
                for s in st: full(s)
                list.extend(st, xs)
        class Pipe(pipe):
            def __init__(p, f): pipe.__init__(p, f); p.stages = Stages(p.stages)
        return Pipe

    def pour(self, f, x):
        """長さの分からない器 x を、決まった口へ前から配る: 後ろの項も繋いだ 1 本の器にして、残りの口へまとめて渡す(`f (g 3) (7 9)` は `f ((g 3) (7 9))`)"""
        if any(optional(q) for q in f.params): raise GiveUp      # `fd ((ev x) 5)` と書き直すと、後の段が、実引数 1 つで既定値の口が開いたままと読む。既定値の口に来る器は、丸ごと入る
        k = len(f.args)
        def seats(es, last=False):
            """前の項 es の後ろに書いた物が、最後でない括りの口(last なら、残りだけの最後の括りの口 `[~t]`)から始まりうるか。どちらも、空の器や `!_` でも埋まる"""
            lo = k + sum((self.info.count(e.node, self.loc) or 1) if e.lev < 2 or self.asg.get(e.key) else 0 for e in es); end = len(f.params) - 1
            return rest_only(f.params, end) and (lo == end or lo < end and any(e.lst and self.info.count(e.node, self.loc) is None for e in es)) if last else any(q[0] == "destr" for q in f.params[lo:-1])
        if any(q[0] == "destr" and len(q[1]) > 1 for q in f.params[k:-1]) and unb(self.x[1][0]) != ("id", f.body[1]): self.lost = True; raise GiveUp      # `1 (ab ([> 5,] x)) 9`(ab : [a b] y): 要素が足りるかは走らせるまで分からず、足りなければ、開いた口へ後ろの項が入る
        def seat_at(es):
            """前の項 es のすぐ後ろに来た `!_`(空の器)が取る、最後でない括りの口の番号と、前の口を埋める要素。口に当たらなければ None。長さの分からない器が前にあれば、長さを先に決める(`||r|| = 1` の鍵)"""
            u = next((self.undecided(e) for e in es if self.undecided(e)), None)
            if u: raise Need(u)
            ns = [self.info.count(e.node, self.loc) if e.lst else 1 for e in es]; un = [e for e, n in zip(es, ns) if n is None]; m = k + sum(n or 0 for n in ns)
            if len(un) > 1 or un and not self.r.dup(un[0].node): self.lost = True; raise GiveUp
            for j in range(m + len(un), len(f.params) - 1):
                if f.params[j][0] != "destr" or not un and j > m: continue
                if un:
                    c = ("cmp", [("norm", un[0].node), ("lit", j - m)], ["="]); key = repr(c); self.levs[key] = 2; self.seen[key] = ("block", c)
                    if key not in self.asg: raise Need(key)
                    if not self.asg[key]: continue
                out = []
                for e, n in zip(es, ns):
                    if not e.lst: out.append(e); continue
                    n = j - m if n is None else n
                    for i in range(n): z = self.sy(("block", ("bin", "'", e.node, ("lit", i)), "inrange"), 0, False); z.grp = (e.key, i, n, e.node); z.inrow = True; out.append(z)
                return j, out
            return None
        def go(args):
            es = []; reach = S.fixed_reach(f); came = False
            for i_, a in enumerate(args):
                if S.is_unit(a):
                    if seats(es):                                # 括りの口に来れば席を取り、値の口なら消える。どちらかは器の長さで決まる
                        at = seat_at(es)
                        if at is not None:
                            rest = [e for b in args[i_ + 1:] for e in (b if isinstance(b, list) else [b])]; its = [e for e in rest if not S.is_unit(e)]
                            if len(its) < len(rest) and any(q[0] == "destr" for q in f.params[at[0] + 1:-1]): self.lost = True; raise GiveUp      # 後ろの `!_` も、別の席に来うる
                            g = S.apply(S.apply(f, S.WLen(at[1])), S.UNIT)
                            g = S.apply(g, S.WLen(its)) if its else S.apply(g, S.UNIT) if rest and rest_only(f.params, at[0] + 1) else g
                            return S.finalize(g) if isinstance(g, S.Closure) and g.variadic and g.args else g
                    came = came or seats(es, True); continue
                came = False                                     # 後ろに要素が続けば、残りだけの口に来るのは、その要素
                if es and isinstance(a, list) and len(a) == 1 and isinstance(a[0], Sy) and a[0].lst and S._unseen_rhs(unb(a[0].node)) and reach - sum((self.info.count(e.node, self.loc) or 1) if e.lev < 2 or self.asg.get(e.key) else 0 for e in es) >= 2:
                    self.lost = True; raise GiveUp               # 前の器が短ければ、長さの見えない器が口 2 つ以上へ届いて、並びごと `!_`(R143)。前の器の長さは、走らせるまで分からない
                for e in (a if isinstance(a, list) else [a]):
                    if not isinstance(e, Sy): raise GiveUp
                    if e.lev == 2 and e.key not in self.asg and (seats(es) or seats(es, True)): raise Need(e.key)      # 空の器も、括りの口に来れば席を取る
                    es.append(e)
            head, guard, void = [], set(), set()
            for i, a in enumerate(f.args):
                if S.is_unit(a): void.add(i); continue
                if not isinstance(a, Sy): raise GiveUp
                head.append(a.node); guard |= a.guard | ({a.key} if a.lev else set())
            blind = len(es) == 1 and S.fixed_reach(f) >= 2 and S._unseen_rhs(es[0].node)      # 合成で渡った器(`k add 3 4` の k の答え)は R143 の外。書き直した呼び `add (k (3 4))` は、後の段が R143 の `!_` と読むので、印を付ける
            if f.params[-1][0] != "destr" and sum(1 for e in es if e.lev < 2) > len(f.params) - k:      # 必ず余る: 出す側の包みは、長さと口の数が合う時だけ答える(合わなければ罠)。前の括りの口に席を取った `!_` は、包みでは読めない
                self.lost = self.lost or any(q[0] == "destr" and (S.is_unit(a) or isinstance(a, Sy) and a.lev == 2) for q, a in zip(f.params, f.args)); raise GiveUp
            args = head + [seen(es[0].node) if blind else self.pack(es)] + [("id", "__")] * came
            if came: CAME[0] = True
            if not void: self.poured.add(repr(("seq", [("id", f.body[1])] + args)))
            self.pours.append(repr(("seq", [("id", f.body[1])] + args)))
            kd = self.answer(f.body[1], [], void) if void else self.info.rk.get(f.body[1]); r = self.call(f.body[1], args, void, guard | ({es[0].key} if len(es) == 1 else set()), kd if kd in ("l", "?") else None)
            if not S.is_unit(r):
                e = r[0] if isinstance(r, list) else r; self.flood[e.key] = repr(unb(e.node))
                if f.params[-1][0] != "destr": self.over1.add(self.flood[e.key])
                if not void: self.pourkeys[e.key] = self.pours[-1]
            if came and S.is_unit(r) and not any(self.pours[-1] in q for q in self.asg): self.pours.pop()      # 残りの口まで来て、いつも `!_`: 余りは出ないので、長さを確かめる所は要らない
            return r
        go.pour = True
        return S.apply(S.native_var(go), x)

    def unpack(self, es):
        """長さの決まった器の項を、要素(`x ' i`)に開いた並び。長さの決まらない器・2 度読めない器があれば None"""
        out = []
        for e in es:
            old = self.info.sure
            if self.asg.get(e.key): self.info.sure = old | {repr(unb(e.node))}      # 必ずある方の枝
            try: n = self.info.count(e.node, self.loc) if e.lst else 0
            finally: self.info.sure = old
            if n is None or n and not self.r.dup(e.node): return None
            if not n: out.append(e); continue
            for i in range(n):
                z = self.sy(("block", ("bin", "'", e.node, ("lit", i)), "inrange"), 0, False); z.grp = (e.key, i, n, e.node); z.inrow = True; out.append(z)
        return out

    def record(self, g, run):
        if not (isinstance(g.body, tuple) and g.body[0] == "symbody"): return run(g)
        f = g.body[1]; ps = self.info.fns[f][0]; out, void, guard, brief = [], set(), set(), None
        for i, q in enumerate(ps):
            a = g.args[i] if i < len(g.args) else S.UNIT; last = i == len(ps) - 1
            if optional(q) and S.is_unit(a):                        # 既定値の口に来た `!_` は、既定値が数の字面なら、それを置く。ほかは後の段(strict_lower)が読む
                d = unb(q[2]) if q[0] == "name" else ("",); d = unb(d[1]) if d[0] == "neg" else d; up = any(unb(z)[0] == "lift" for z in self.src.values())
                if d[0] != "lit" or type(d[1]) is not int: raise GiveUp
                if i >= len(g.args):
                    if self.open or self.fnitem or self.weakitem or unb(self.x[1][0]) != ("id", f) or not (up or self.wide): raise GiveUp
                    if self.canon(self.x) == self.canon(("seq", [("id", f)] + out)): continue      # 書かなかった実引数は、書かないまま(評価する所で埋まる。R107)
                    brief = len(out) if brief is None else brief      # ほかの呼びの実引数や並びの項になる答えでは、開いたままに読まれないように書く。その呼び 1 つが答えなら、書かない(Sy.brief)
                if not (self.nested or up): raise GiveUp
                out.append(("block", unb(q[2]))); continue
            if S.is_unit(a):
                if q[0] != "destr": return S.UNIT
                if q[1] and (last or q[2]): return S.UNIT       # 最後の括りと、残りも受ける括りは、空なら本体を読まない(R64)
                if rest_only(ps, i): out.append(("id", "__")); continue
                void.add(i); continue
            es = list(a) if isinstance(a, list) else [a]
            if any(not isinstance(e, Sy) for e in es): raise GiveUp      # 入れ子の器・文字列の要素
            if last and i == 0 and len(es) > 1 and self.flood: STOPS.update(self.floods([e for e in es if e.key in self.alone]))      # `tl z (ca r)` の `ca r` が開いたままなら、合成(`tl z` の答えを受ける)。書いた並び `tl (z (ca r))` なら、余った関数は消える
            up = isinstance(a, Sy) and unb(a.node)[0] == "lift"      # 1 段上げた器 `~(ev x)`
            if q[0] == "name" and optional(q) and (up or single(a) or isinstance(a, list) and self.crate(a)):      # 既定値の口に来た器は、丸ごと入る。本体が器の算術なら `!_`
                loc = self.info.plocs(ps, ()); loc[q[1]] = ("l", 0, False)
                if self.r.dying(self.info.fns[f][1], loc) and self.r.dup(self.info.fns[f][1]): return S.UNIT
                if up and not dull(self.info.fns[f][1], q[1]): raise GiveUp      # 器を並べた器の段が見える本体
                if up: out.append(("block", unb(a.node)[1])); self.hard = self.info.inside(f, self.info.level, loc); continue
            if q[0] == "name" and optional(q) and single(a):      # 要素が 1 つの器 `(vs ' 2~)` も、中の数でなく器
                if self.fnitem or self.weakitem: raise GiveUp
                out.append(es[0].grp[3]); continue
            if q[0] == "name" and optional(q) and isinstance(a, list): out.append(self.pack(es)); continue
            if q[0] == "name" or not last:
                if any(e.lst for e in es) or q[0] == "name" and len(es) != 1: raise GiveUp      # 長さの分からない器の要素
                out.append(es[0].node if len(es) == 1 else self.pack(es))
                if len(es) == 1 and not optional(q): guard |= es[0].guard | ({es[0].key} if es[0].lev else set())      # 既定値の口に来た `!_` は既定値になり、呼びは `!_` にならない
            else:
                if len(es) == 1 and q[1] and not optional(q): guard |= es[0].guard | ({es[0].key} if es[0].lev else set())
                elif q[1]:                                       # 2 つ以上の項が来ても、全部 `!_` なら空: 呼び全体が `!_`(R64)
                    k = self.anyof(es)
                    if self.asg.get(k) is False: return S.UNIT
                    if k: guard.add(k)
                out.append(self.pack(es))      # 最後の括りの口の実引数は、1 本の並びに括る(rest_args と同じ形)
        if void and self.flood: EXACT.update(self.floods(g.args))      # `bq (bc r) __`: bc の答えに余りが出れば、長さの見えない器が口 2 つへ届いて `!_`(R143)。席を抜いた写しでは口が減るので、余りを積む形にしない
        r = self.call(f, out, void, guard, self.answer(f, g.args, void))
        if self.flood and not S.is_unit(r): (r[0] if isinstance(r, list) else r).risk = self.floods([a for i, a in enumerate(g.args) if self.info.reach(f) - i >= 2])
        if brief is not None and not S.is_unit(r): e = r[0] if isinstance(r, list) else r; u = unb(e.node); e.brief = ("block", ("seq", u[1][:1 + brief])) if brief else None
        return r

    def crate(self, a):
        """既定値の口に来た並び a は、器か(数 1 つや空にならないか)。どれかの項が `!_` かどうかで変わるなら、そこを先に決める"""
        self.wide = True; sure = [e for e in a if self.undecided(e) is None]
        if len(sure) > 1 or any(e.lst for e in sure): return True
        k = next((self.undecided(e) for e in a if e not in sure), None)
        if k is None: raise GiveUp
        raise Need(k)

    def answer(self, f, args, void=()):
        """呼びの答えの種類。定義だけでは分からない("?")か、既定値の口に器が来たなら、口に入った項の種類で本体を読み直す。void 番の括りの口に `!_` が来ていれば、その口を `!_` に置いた写しの種類"""
        self.hard = None
        if void:
            nm, body = self.r.seat(f, void); args = [a for i, a in enumerate(args) if i not in void]
            if nm is None: return None if body is None else self.info.kind(body, {})
            f = nm
        k = self.info.rk.get(f); args = [S.UNIT if S.is_unit(a) else a for a in args]      # 空の器は、既定値の口では既定値
        if k != "?" and not any(optional(q) and isinstance(a, list) for q, a in zip(self.info.fns[f][0], args)) or f in self.info.busy: return k
        ps, body = self.info.fns[f]; loc = self.info.plocs(ps, ())
        for q, a in zip(ps, args):
            es = a if isinstance(a, list) else [a]
            one = "l" if optional(q) and isinstance(a, list) else "s" if all(S.is_unit(e) or isinstance(e, Sy) and not e.lst and e.kind == "s" for e in es) else "?"
            for n in names_of(q):
                if loc[n][0] != "l": loc[n] = (one,) + loc[n][1:]
        if any(optional(q) and isinstance(a, list) for q, a in zip(ps, args)): self.hard = self.info.inside(f, self.info.level, loc)
        return self.info.inside(f, self.info.kind, loc)

    def call(self, f, args, void, guard, kind):
        """呼びの記号の値。void 番の括りの口に `!_` が来ていれば、その口を `!_` に置いた写しを呼ぶ"""
        if void:
            nm, body = self.r.seat(f, void)
            if nm is None and body is None: return S.UNIT            # 写しの答えはいつも `!_`
            if nm is not None: S.DEFRHS[0].setdefault(nm, self.r.rhss[nm])      # 写しの答えの器も、長さの見えない器(R143)
            s = self.sy(("block", body) if nm is None else ("block", ("seq", [("id", nm)] + args)), 2 if nm is None else self.info.rv[nm], False); s.void = True
        elif (("id", "__") in args or self.info.tails(f)) and self.r.dying(("seq", [("id", f)] + args), self.loc): return S.UNIT      # 残りだけの口が空で、本体の答えがいつも `!_`(`sm : [~v] ? [+] v` の `sm r`、r が空)。残りがいつも空の `tl 5`
        else: x = ("seq", [("id", f)] + args); s = self.sy(("block", x), 2 if kind is None else 0 if self.info.leaves(x, self.loc) or self.info.sure and repr(x) in self.info.sure else self.info.rv[f] if self.hard is None else self.hard, False); self.hard = None
        s.call = f; s.guard = frozenset(guard); s.kind = "?" if kind == "?" else "s"
        if self.did is not None and self.acts(unb(s.node)[1][0] if unb(s.node)[0] == "seq" else s.node): self.did.append(s.node)
        if self.asg.get(s.key) is False: self.told = True; return S.UNIT      # この枝では `!_` と確かめてある
        if kind == "l": s.lst = True; return S.WLen([s])
        return s

    def pack(self, es):
        """実引数に置く 1 本の並び。長さは見えているので、頭がメモリの読みなら `,` で書く(`(@p) x` は長さの見えない器、R143)"""
        its = self.join(es)
        if len(its) == 1: return its[0]
        return ("block", ("prod" if unb(its[0])[0] == "input" and all(e.kind == "s" and not e.lst and not e.grp for e in es) and not any(e.uns for e in es) else "seq", its))

    def join(self, es):
        """要素の並びを項の並びへ。名前の付いた器の要素が全部そろっていれば、名前に戻す"""
        out, i = [], 0
        while i < len(es):
            g = es[i].grp
            if g and g[1] == 0 and all(i + j < len(es) and es[i + j].grp and es[i + j].grp[:2] == (g[0], j) for j in range(g[2])): out.append(g[3]); i += g[2]; continue
            out.append(es[i].node); i += 1
        return out

    # ---- 答えの木へ
    def tree(self, depth=0):
        try: o = self.out(self.fold()); return ("v", self.owes(o) if self.loud else o)
        except Need as e:
            k = e.key
            if k in self.weak: HIT[0] = True
            if depth >= LIMIT: raise GiveUp
            self.asg[k] = True; a = self.tree(depth + 1)
            self.asg[k] = False; b = self.tree(depth + 1)
            del self.asg[k]
            return ("if", k, a, b)

    def out(self, v):
        """(種類, 節, 見張りの鍵の集合, 写しを呼ぶか, 値が器か)。種類は "v" 値・"u" `!_`・"f" `!_` を受けて口の開いた関数(演算子の被演算子では `!_`)・
        "F" 丸ごと残った関数・"w" 後ろの項を飲む途中の、長さの見えない器の適用(R143。値としては `!_`)"""
        if (isinstance(v, S.Closure) or S.is_unit(v)) and any(not any(c in k for k in self.asg) for c in self.pours): raise GiveUp      # 器をまとめて渡した呼びは、器の長さと口の数が合う時だけの読み。答えにも条件にも残らないと、合わない時に気づけない(`d sec (tl vs)`)
        if self.sank and self.pours and isinstance(v, (Sy, list)):      # 長さの見えない器の適用(R143)に飲まれた、器を配った呼び `1 (add (ev z) (ca r)) 8`: 器の長さによっては、口が開いたまま残って、後ろの項を受ける
            t = repr([e.node for e in (v if isinstance(v, list) else [v]) if isinstance(e, Sy)])
            if any(c not in t and not any(c in k for k in self.asg) for c in self.pours): self.lost = True; raise GiveUp
        if isinstance(v, (Sy, list)) and (self.loose or any(sp and id(a) not in self.fed for a, _, sp in self.hung)): self.lost = True; raise GiveUp      # 口が開いたまま並びから消えた項 `(g r) (nl (g r))`: g の答えに余りが出れば、その余りで口が埋まって、値が残る(決まった口が 2 つ以上なら、R143 で `!_` のまま)
        if isinstance(v, S.Closure) and v.__dict__.get("sink") and self.inner: return ("w", None, frozenset(), False, None)
        if isinstance(v, S.Closure) and not v.dead and S.has_defaults(v) and len(v.args) >= S.required(v): raise GiveUp      # 既定値の口だけが開いた適用は、評価する所で埋まる(R107)
        if isinstance(v, S.Closure) and not v.dead: return ("f" if S.is_unit(S.ru_unit(v)) else "F", None, frozenset(), False, None)
        if S.is_unit(v): return ("u", ("id", "__"), frozenset(), False, None)
        if isinstance(v, Sy): return ("v", getattr(v, "brief", None) or v.node, v.guard if v.call else frozenset(), hasattr(v, "void"), v.lst)
        if isinstance(v, list) and all(isinstance(e, Sy) for e in v):
            its = self.join(v)
            if any(e.grp and any(y is e.node for y in its) for e in v) and any(unb(e.node)[0] == "lift" for e in v): raise GiveUp      # 1 段上げた器 `~l` と並ぶと、口へ配った器の余りは、答えと組のまま 1 行になる(`fq vs 1 (~(5 6))` は [5 6] [1] [5 6])
            if len(v) == 1: return ("v", getattr(v[0], "brief", None) or its[0], v[0].guard if v[0].call else frozenset(), hasattr(v[0], "void"), v[0].lst)
            sure = [e.lev < 2 or bool(self.asg.get(e.key)) for e in v]
            if self.fnrow and any(e.inrow for e in v) and sum(sure) < 2:
                h = unb(self.x[1][0]); call = h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc and bool(v[0].call) and not any(e.lst or e.kind != "s" for e in v)
                if not call or not any(sure):
                    if bool(v[0].call) and any(sure) and not v[0].lst: self.held = True      # 答えの種類が分からない呼び(`ap $cs (x 1)`): 後の段は、残った余り 1 つを数と読む。器と分かる答え `(tl 7 r) z` は、後の段が、残った数を見分ける
                    if any(unb(y)[0] == "seq" and not self.r.calls(unb(y), self.loc) and self.info.mayfn(y, self.loc) for y in self.x[1]): self.lost = True      # 括った並び `((tl r) (tl r) (g r)) 9` の、前の項が全部消えれば残る関数を、後の段は落とす
                    raise GiveUp      # 答えだけが残れば値、余りだけが 1 つ残れば器: どちらかが走らせる時に決まる
                if not sure[0]: return ("v", ("seq", its) + (("cell",) if v[sure.index(True)].inrow else ()), frozenset(), any(hasattr(e, "void") for e in v), True)      # 必ず残る余りがある: 答えが `!_` で消えて余り 1 つでも、それが器の要素なら、積んだ器のまま(印 "cell")。書いた項なら、その値
            return ("v", ("seq", its), frozenset(), any(hasattr(e, "void") for e in v), True)
        raise GiveUp

    def acts(self, y):
        """外へ働くか、メモリを読む式か"""
        return self.info.noisy(y) or self.info.reads(y)

    def owes(self, o):
        """答え o に、この枝で走る式の働き(書き込みと読み)が、走る順に残っているか。`!_` の答えなら、残す式を 6 つ目に置く(`add (wb (x > 3))` の wb は、答えに残らない)。値の答えから消えた書き込みは、先に計算して捨てる"""
        self.did = []
        try: self.fold(); did = self.did
        finally: self.did = None
        loud = [d for d in did if self.info.noisy(d)]
        if not loud: return o
        if o[0] != "v": return o + (loud,)
        node = o[1]; have = self.runs(node, [repr(unb(d)) for d in did]); gone = self.outer([d for d in loud if repr(unb(d)) not in have])
        if gone: node = pay(gone, node)
        if not self.keeps(node, did): raise Refuse(ORDER)
        return (o[0], node) + o[2:]

    def keeps(self, node, did):
        """式 node が、式の並び did の働きを、同じ順に 1 度ずつ行うか。読みは、答えに要らなければ消えてよく、読みどうしの順と、書き込みを挟まない読み直しは問わない"""
        loud = {repr(unb(d)) for d in did if self.info.noisy(d)}; want = [repr(unb(d)) for d in did]; have = self.runs(node, want)
        def cut(ks):
            """書き込みの並びと、その間ごとの読みの集まり"""
            out = [set()]
            for k in ks:
                if k in loud: out += [k, set()]
                else: out[-1].add(k)
            return out
        a, b = cut(have), cut(want)
        return len(a) == len(b) and all(p == q if isinstance(q, str) else p <= q for p, q in zip(a, b))

    def outer(self, did):
        """式の並び did のうち、ほかの式の中で走る物を除いた並び"""
        ks = [repr(unb(d)) for d in did]
        return [d for i, d in enumerate(did) if not any(j != i and len(k) > len(ks[i]) and ks[i] in k for j, k in enumerate(ks))]

    def runs(self, x, want):
        """式 x を機械語が計算する順に並べた、want の式"""
        if isinstance(x, list): return [k for y in x for k in self.runs(y, want)]
        if not isinstance(x, tuple) or not x: return []
        u = unb(x); k = repr(u)
        return [z for y in kids(u) if isinstance(y, (tuple, list)) for z in self.runs(y, want)] + [k] * (k in want)

    def paid(self, r):
        """`!_` の答え r を、残す式を計算して `!_` を答える節に"""
        if len(r) < 6: return r
        node = hushed(self.outer(r[5]))
        if not self.keeps(node, r[5]): raise Refuse(ORDER)
        return ("v", node, frozenset(), False, False)

    def build(self, t):
        if t[0] == "v": return t[1]
        a, b = self.build(t[2]), self.build(t[3])
        if a[0] != "v" and b[0] != "v" and (len(a) > 5 or len(b) > 5) and a[5:] != b[5:]: a, b = self.paid(a), self.paid(b)
        if a[:2] == b[:2]:
            if t[1] in self.pourkeys and self.pourkeys[t[1]] not in repr(a[1]): raise GiveUp      # 条件から消えると、器の長さと口の数の合わない時に気づけない
            return a
        if "F" in (a[0], b[0]): self.fmix = True                # 丸ごとの関数が残る時がある: `|`・`;` の辺では、`!_` と読み方が違う
        if a[0] != "v" and b[0] != "v":
            if t[1] in self.pourkeys: self.lost = True; raise GiveUp      # 上と同じ
            return ("u", ("id", "__"), frozenset(), False, None) + tuple(a[5:])
        if a[0] == "v" and b[0] != "v" and len(b) > 5 and self.runs(a[1], [repr(unb(d)) for d in b[5]]) != [repr(unb(d)) for d in b[5]]: b = self.paid(b)
        if b[0] == "v" and a[0] != "v": a = self.paid(a)
        again = self.refills(a[1], t[1]) if a[0] == "v" and b[0] != "v" else False
        if a[0] == "v" and b[0] != "v" and t[1] in a[2] and not again and not (SUR[0] and self.spills(a[1], repr(unb(self.node_of(t[1]))))): return a      # `!_` なら呼び全体が `!_`(機械語の呼びがそうする)。後ろにも項のある、surplus が直す呼びは、条件を書いておく(実引数を 1 本に繋ぐので、`!_` の後ろの項が口に入る)
        node = self.node_of(t[1])
        if not self.r.dup(node): self.lost = self.lost or again; raise GiveUp
        an, bn = (z[1] if z[0] == "v" else ("id", "__") for z in (a, b))
        def lone(z): u = unb(z[1]); h = unb(u[1][0]) if u[0] == "seq" else ("",); return u[0] == "cases" or h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc
        if (a[4] or b[4]) and not all(z[4] is None or z[4] and lone(z) for z in (a, b)): self.mixed = True      # 器になるか、値・`!_` になるかが、走らせる時に決まる(器を答える呼び 1 つか `!_` なら、器の長さで運べる)
        return ("v", ("block", ("cases", [(node, an), (None, bn)], "nofall")), a[2] & b[2], True, b[4] if a[4] is None else a[4])

    def spills(self, x, key):
        """x の中に、surplus が直す関数へ器を渡し、key の実引数の後ろにも項のある呼びがあるか"""
        if isinstance(x, list): return any(self.spills(y, key) for y in x)
        if not isinstance(x, tuple) or not x: return False
        h = unb(x[1][0]) if x[0] == "seq" and isinstance(x[1], list) and len(x[1]) > 2 else ("",)
        if h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc and (SEATS[0] or all(q[0] == "name" for q in self.info.fns[h[1]][0])) and any(self.info.kind(y, self.loc) != "s" for y in x[1][1:]) and any(key in repr(y) for y in x[1][1:-1]): return True      # `kb (bn z r) (ev z) r` の r が空なら、`bn z r` も消える
        return any(self.spills(y, key) for y in kids(x) if isinstance(y, (tuple, list)))

    def refills(self, x, key):
        """x の中に、key の実引数が消えても既定値で足りる呼びがあるか。後の段は、詰めた呼び(`f1 (x > 5) 5` は `f1 5`)を埋めて値にするので、`!_` にはならない"""
        if isinstance(x, list): return any(self.refills(y, key) for y in x)
        if not isinstance(x, tuple) or not x: return False
        if x[0] == "seq" and isinstance(x[1], list) and x[1]:
            h = unb(x[1][0])
            if h[0] == "id" and h[1] in self.r.dfl and h[1] not in self.loc and len(x[1]) - 2 >= sum(not optional(q) for q in self.info.fns[h[1]][0]) and any(repr(unb(y)) == key for y in x[1][1:]): return True
        return any(self.refills(y, key) for y in kids(x) if isinstance(y, (tuple, list)))

    def node_of(self, key):
        for v in self.atoms.values():
            for e in (v if type(v) is list else [v]):
                if isinstance(e, Sy) and e.key == key: return e.node[1] if e.node[0] == "lift" else e.node      # `~X` があるかは、X があるか
        if key in self.seen: return self.seen[key]
        raise GiveUp

    def fold_inner(self, t):
        """並びの項を単独で読む時: どれかの場合に口の開いた関数が残るなら、外の並びの項が入りうるので読まない"""
        if t[0] == "v": return t[1][0] in "fFw"
        return self.fold_inner(t[2]) or self.fold_inner(t[3])

    def opaque(self):
        """長さの分からない器の項(器を返す呼び・器の仮引数など)があるか"""
        return any(isinstance(v, list) and v and v[0].lst for v in self.atoms.values()) or any(self.info.rk.get(f) == "l" for f in self.used)

    def shifts(self, y):
        """器を答える呼び `h (f x) 3 4`(h : p q ? p q)に、消えうる実引数と、余り(口より多い項・器)がある物を含むか。消えれば後ろの項の口がずれる。後の段がその当て方を分けるのは、数を答える呼びだけ"""
        u = unb(y)
        if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or len(u[1]) < 2: return False
        h, as_ = unb(u[1][0]), u[1][1:]
        if h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc and self.info.rk.get(h[1]) != "s" and (len(as_) > len(self.info.fns[h[1]][0]) or any(self.info.kind(a, self.loc) not in ("s", "?") for a in as_)) \
                and any(self.info.level(a, self.loc) == 2 for a, q in zip(as_, self.info.fns[h[1]][0]) if not optional(q)) and any(q[0] == "name" for q in self.info.fns[h[1]][0]): return True      # 既定値の口は、来た `!_` に席を取らせて既定値になるので、ずれない
        return any(self.shifts(a) for a in as_)

    def risky(self):
        """読み切れなかった並びを後の段に任せると、違う値になりうるか: 消えうる実引数(括りの口なら席を取る)と、長さの分からない器が混ざる"""
        if self.fnitem and self.fnrow or self.lost or self.held and WEAK[0]: return True
        if self.fnrow and (not self.place and not self.used & self.r.dfl and self.over() or self.shifts(self.x) or self.info.bobs(self.x, self.loc) or self.info.drains(self.x, self.loc) or self.info.seated(self.x, self.loc)): return True
        if not self.fnrow or not self.worth(): return False
        if self.used & self.r.dfl:                               # 既定値のある関数は後の段が読むが、並びの実引数の項が消えると、器か数か(`f1 7 ((vk ' i) , 5)`)が変わる。見立てで `!_` になりうるだけの呼び(`f1 5 (g (6 / m))`)は、関数が残れば合成
            return self.rows and any(isinstance(v, Sy) and v.inrow and v.lev == 2 for v in self.atoms.values()) or bool(self.weak) and (self.weakitem or self.rows)      # `f2 1 2 (f1 1 (2 , 3)) (4 , 7)`: 見立てだけの `!_` の後ろの器は、席がずれる
        if all(len(self.info.fns[f][0]) == 1 and rest_only(self.info.fns[f][0], 0) for f in self.used): return False      # `[~xs]` だけの関数は、残りを丸ごと受ける: 当て方に迷う所が無い
        seat = any(q[0] == "destr" for f in self.used for q in self.info.fns[f][0][:-1])      # 最後でない括りの口は、来た `!_` が席を取る(R122)。後の段は読めない
        lone = len(self.x[1]) == 2                               # 実引数が 1 つだけなら、数か器かの決まらない選ぶ形 `k2 (c & (up xs) | ys)` が `!_` でも、後ろに詰める項は無い
        def lev(v): return any(e.lev == 2 and (e.seen or seat) and not (lone and e.kind == "?" and chosen(unb(e.node))) for e in (v if isinstance(v, list) else [v]) if isinstance(e, Sy))
        return any(v is S.UNIT or lev(v) for v in self.atoms.values())      # 見立てで `!_` になりうるだけの実引数は、後の段が走らせる時に確かめる(gen_spsel)

    def giveup(self): raise GiveUp

    def drop_void(self):
        """値の口だけの関数の呼びから、いつも `!_` の実引数を消す(V3: 値の口に来た `!_` は消えて口を使わない)。どの口に来ても、余りの項でも消えるので、当て方は後の段に任せる"""
        its = unb(self.sx)[1]; h = unb(its[0])
        if h[0] != "id" or h[1] not in self.used or h[1] in self.r.dfl or len(self.x[1]) != len(its): return None      # 既定値の口に来た `!_` は、席を取って既定値になる
        gone = [i for i, y in enumerate(its) if i and unb(y)[0] == "id" and self.atoms.get(unb(y)[1], 0) is S.UNIT]
        es = [self.r.walk(self.x[1][i], self.loc) for i in gone if self.info.noisy(self.x[1][i])]
        if es:                                                   # 外へ働く項は、先に計算してから消す。前に、外へ働くか、メモリを読む項があれば、順が変わるので、後の段に任せる
            if any(i not in gone and (self.info.noisy(y) or self.info.reads(y)) for i, y in enumerate(self.x[1][:max(i for i in gone if self.info.noisy(self.x[1][i]))])): return None
            x = ("seq", [y for i, y in enumerate(self.x[1]) if i not in gone or not self.info.noisy(y)])
            r = self.r.once(x, self.loc, self.inner, self.place) if len(x[1]) > 1 else None
            return None if r is None else pay(es, r)
        if gone and len(gone) == len(its) - 1 and self.place and self.r.rhs is not self.x and self.info.fns[h[1]][0][0][0] == "name" and not self.info.noisy(self.x): return ("id", "__")      # 実引数が全部消えた呼び: 口の開いた関数が答えの所に残る(R125)
        if gone and h[1] in self.r.brk:                        # 括りの口に来た `!_` は席を取る(R122): その席を `!_` に置いた写しの、口の開いた適用
            ps, at, void, keep = self.info.fns[h[1]][0], 0, set(), []
            for i, y in enumerate(self.x[1][1:], 1):
                if at >= len(ps) - 1 or i not in gone and (self.info.kind(y, self.loc) != "s" or self.info.level(y, self.loc) == 2 or self.info.mayfn(y, self.loc)): return None
                if i not in gone: keep.append(y); at += 1
                elif ps[at][0] == "destr": void.add(at); at += 1
            nm = self.r.seat(h[1], void)[0] if void else None
            if nm is not None: return ("seq", [("id", nm)] + keep) if keep else ("id", nm)
        if gone and len(gone) == len(its) - 1 and self.r.rhs is self.x and self.r.cur in self.r.heads: return ("id", h[1])      # 値の定義の右辺 `u : f (3 < 2)` の u は f そのもの(後で `u 5` と当てる時)
        if not gone or len(gone) == len(its) - 1 or all(self.info.known(unb(self.x[1][i])) for i in gone): return None      # 字面だけの `!_` は、後の段も消す
        x = ("seq", [y for i, y in enumerate(self.x[1]) if i not in gone])
        r = Solve(self.r, x, self.loc, self.inner).result()      # 消した後の並びで、もう一度見る
        return r if r is not None else self.r.plain(x, self.loc)

    def unseen(self, a):
        """長さの見えない器(R143)を右辺に持つ名前か"""
        dr = S.DEFRHS[0]; S.DEFRHS[0] = {**self.r.rhss, **getattr(self, "src", {})}
        try: return not is_seen(a) and S._unseen_rhs(unb(a))
        finally: S.DEFRHS[0] = dr

    def worth(self):
        """読み直す並びか。値の口だけの関数の呼びは後の段も読めるので、括りの口のある関数が並びの頭・口の残りうる項に立つ物と、`!_` の実引数がある物だけ"""
        vs = list(self.atoms.values())
        if WIDE[0] or (self.tailfn or self.fnitem or self.weakitem) and not self.exact(self.x): return True
        def lifted(y): return isinstance(y, (tuple, list)) and (y[:1] in (("lift1",), ("lift",)) or any(lifted(z) for z in y))
        if any(lifted(a) for a in self.x[1][1:]): return True      # 前もって解いた、長さ 1 の器や、1 段上げた器 `~(ev x)` を含む実引数: 後の段は、器のまま値の口へ渡す
        if self.rows and self.nested or self.shown: return True      # 書いた並びを実引数に置いた呼び(要素が幾つもの口へ入る)。積の辺が 1 つだけ残った器も、要素を口へ配る
        ks = {self.info.kind(a, self.loc) for a in self.x[1][1:]}
        if (not self.place or self.r.cur not in self.info.fns and "l" in ks and "?" not in ks) and self.over(): return True             # 後の段が後ろの項を口へ入れるのは、返す所に組む並びだけ(gen_build)。`,` の辺・添字の左・演算の項では入れない
        if (self.opaque() or self.rows) and any(isinstance(v, Sy) and v.lev == 2 for v in vs): return True      # 長さの分からない器・並びの実引数と、消えうる実引数が混ざる
        if any(chosen(unb(v[0].node)) if isinstance(v, list) and v and v[0].lst else isinstance(v, Sy) and v.kind == "?" and chosen(unb(v.node)) for v in vs): return True      # 論理の演算子の答えの器は、後の段が器と気づかずに 1 つの口へ入れることがある
        def tail0(a): u = unb(a); h = unb(u[1][0]) if u[0] == "seq" and isinstance(u[1], list) and u[1] else ("",); return h[0] == "id" and h[1] in self.used and self.info.tails(h[1]) and self.r.dying(a, self.loc)
        if any(isinstance(v, list) and any(isinstance(e, Sy) and e.lst for e in v) for v in vs) and (any(v is S.UNIT for v in vs) or any(tail0(a) for a in self.x[1][1:])): return True      # いつも `!_` の実引数と、器(`f (3 < 2) vk`・`f r (tl 5)`)
        if self.head_input and (self.maybe or any(v is S.UNIT for v in vs)): return True      # 頭が番地の並び(長さの見えない器、R143)の前後に、消えうる項がある
        if self.shifts(self.x) or self.info.bobs(self.x, self.loc) or self.info.drains(self.x, self.loc): return True
        def grows(y, top):
            """並びの項の中の呼びで、消えうる実引数と、余りの出る実引数(器・口より多い項)がある物: 答えの器を、外の並びの途中に組むことになる"""
            u = unb(y)
            if u[0] != "seq" or not isinstance(u[1], list) or not u[1]: return False
            h = unb(u[1][0])
            if not top and h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc:
                as_ = u[1][1:]
                if any(self.info.level(a, self.loc) == 2 and self.info.kind(a, self.loc) != "l" for a in as_) and (len(as_) > len(self.info.fns[h[1]][0]) or any(self.info.kind(a, self.loc) == "l" for a in as_)): return True
                if any(unb(a)[0] == "seq" and len(unb(a)[1]) >= 2 and not self.info.mayfn(unb(a)[1][0], self.loc) for a in as_): return True      # 並びの実引数は幾つもの口を埋める(`inc (add (1 x)) 5` の add は埋まっている)
            return any(grows(a, False) for a in u[1])
        if grows(self.x, True): return True
        def loose(y, top):
            """並びの項の中の、口の数の合わない呼び・器を口へ配る呼び(答えが器になるか、関数が残るかは、当て方で決まる)"""
            u = unb(y)
            if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or not u[1]: return False
            h = unb(u[1][0]); as_ = u[1][1:]
            if not top and h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc:
                ps = self.info.fns[h[1]][0]; rest = ps and ps[-1][0] == "destr"
                if len(as_) != len(ps) or any(self.info.kind(a, self.loc) not in ("s", "?") for a in (as_[:-1] if rest else as_)): return True
            return any(loose(a, False) for a in u[1])
        if loose(self.x, True): return True
        def off(y):
            """長さの決まった器を、数の合わない口へ渡す呼び(余りは答えの後ろに積む)。後の段の包みは、長さと口の数が合う時しか答えない"""
            u = unb(y)
            if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or not u[1]: return False
            h = unb(u[1][0]); as_ = u[1][1:]
            if h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc:
                ps = self.info.fns[h[1]][0]
                if ps and ps[-1][0] != "destr" and any(self.info.kind(a, self.loc) == "l" for a in as_):
                    ns = [self.info.count(a, self.loc) for a in as_]
                    if None not in ns and sum(ns) != len(ps): return True
                if ps and ps[-1][0] == "destr" and any(self.info.kind(a, self.loc) == "l" and self.info.count(a, self.loc) is not None for a in as_[:-1]): return True      # 前の口へ来た器の余りは、最後の括りの口へ、後ろの項と一緒に入る
                if len(ps) > 1 and any(unb(a)[0] == "id" and unb(a)[1] not in self.loc and self.unseen(a) for a in as_): return True      # 頭が番地の並びに付けた名前(R143)
            return any(off(a) for a in u[1])
        if off(self.x): return True
        def heads(y, top):
            """並びの項をほかの項と組む関数"""
            u = unb(y)
            if u[0] == "id": return {u[1]} if u[1] in self.info.fns and u[1] not in self.loc else set()
            if u[0] != "seq" or not isinstance(u[1], list) or not u[1]: return set()
            h = unb(u[1][0])
            if h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc:
                ps, as_ = self.info.fns[h[1]][0], u[1][1:]
                open_ = len(as_) < len(ps) or any(q[0] == "name" and self.info.level(a, self.loc) == 2 for q, a in zip(ps, as_))
                return ({h[1]} if top or open_ else set()) | {f for a in as_ for f in heads(a, False)}
            return {f for a in u[1] for f in heads(a, False)}
        return bool(heads(self.x, True) & self.r.brk) or self.hidden()

    def over(self):
        """口より多い項(器なら要素の数)を持つ呼びで、値の口に消えうる実引数が来るか(消えれば、後ろの項がその口に入る。V3)"""
        h = unb(self.x[1][0]); as_ = self.x[1][1:]
        if h[0] != "id" or h[1] not in self.info.fns or h[1] in self.loc: return False
        ps = self.info.fns[h[1]][0]
        return (len(as_) if self.fnitem else sum(0 if self.info.void(a, self.loc) else self.info.count(a, self.loc) or (2 if self.info.kind(a, self.loc) == "l" else 1) for a in as_)) > len(ps) and any(q[0] == "name" and self.info.level(a, self.loc) == 2 for q, a in zip(ps, as_))      # 器は、要素が 1 つずつ口へ入る

    def exact(self, y):
        """どの呼びも口の数だけの数の実引数を持つ、入れ子の呼びか: どこかが `!_` なら、機械語でも処理系でも答えは `!_`(口が 1 つ開いたまま残る)"""
        u = unb(y)
        if u[0] != "seq" or len(u) > 2 or not isinstance(u[1], list) or len(u[1]) < 2: return False
        h = unb(u[1][0]); as_ = u[1][1:]
        if h[0] != "id" or h[1] not in self.info.fns or h[1] in self.loc or h[1] in self.r.dfl: return False
        ps = self.info.fns[h[1]][0]
        return len(as_) == len(ps) and all(q[0] == "name" and not self.fnlike(a) and not (unb(a)[0] == "bin" and unb(a)[1] in ("|", ";") and self.info.mayfn(a, self.vloc)) and self.info.kind(a, self.loc) != "l" and (unb(a)[0] != "seq" or self.exact(a)) for q, a in zip(ps, as_))      # 論理の演算子の辺に立つ関数は、残れば後ろの項を取る

    def tidy(self):
        """口の数の合った、必ず値 1 つの実引数だけの呼びか(どう読んでも同じ)"""
        h = unb(self.x[1][0]); as_ = self.x[1][1:]
        return h[0] == "id" and h[1] in self.used and len(as_) == len(self.info.fns[h[1]][0]) and all(self.info.kind(a, self.loc) == "s" and self.info.level(a, self.loc) < 2 for a in as_)

    def lumps(self, x):
        """名前だけの括りが丸ごと 1 つの項で入りうる呼び(Info.lump)が、中にあるか"""
        if isinstance(x, tuple) and x[:1] == ("seq",) and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1:
            h = unb(x[1][0])
            if h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc and self.info.lump(h[1], x[1][1:], self.loc): return True
        return any(self.lumps(y) for y in x if isinstance(y, (tuple, list)))

    def result(self):
        """直した節。直す所が無ければ None"""
        if not self.fnrow and not self.nested: return None
        h = unb(self.x[1][0])
        if h[0] == "id" and h[1] in self.used and self.info.tails(h[1]) and self.info.fns[h[1]][0][0][1] and not (self.fnitem or self.weakitem) and self.r.dying(self.x, self.loc): return None      # いつも空の残り `tl 5` は、呼びのまま置く(外の呼びは、中の並びを自分で読み直す)
        lump = not self.info.flat and self.lumps(self.x)
        flat = all(isinstance(v, Sy) and v.kind == "s" or isinstance(v, list) and all(e.grp or e.lst and (not lump and self.info.even(e.node, self.loc) or unb(e.node)[0] == "lift1" or self.info.level1(e.node, self.loc)) for e in v) for v in self.atoms.values() if v is not S.UNIT)
        if not flat and (not self.fnrow or self.nested and self.rows): return None if not self.fnrow else self.giveup()      # 階の深い器が混ざると、並びの中の並びは 1 行のまま(`m [5 6]`)。開けない
        if self.fnrow and not self.worth():
            if not self.tidy(): LEFT[0] = True
            return self.drop_void()
        t = self.tree()
        if self.inner and self.fold_inner(t):
            if (self.fnitem or self.weakitem) and self.over(): self.held = True; raise GiveUp      # `[+] (q (g (x > 5)) (x < 5) 1)`: 関数が残るかもしれない合成。後の段は合成と読まない
            return None
        r = self.build(t)
        if t[0] != "v" and r[0] == "v" and size_of(r[1]) > SIZE: raise GiveUp
        if self.fnrow and any(isinstance(v, Sy) and v.kind == "?" for v in self.atoms.values()) \
                and (r[3] or not self.same(r[1]) if r[0] == "v" else r[0] == "u" or self.fnitem): raise GiveUp      # 数か器か分からない項を数と見て読んだ形は、変わるなら使わない(器なら、要素が幾つもの口へ入る)
        if r[0] in "fF":                                         # 答えの所に残った関数は `!_`(R125)
            gone = (any(v is S.UNIT for v in self.atoms.values()) or unb(self.x[1][0])[:1] == ("id",) and unb(self.x[1][0])[1] in self.r.brk and not any(isinstance(v, Sy) and v.kind == "?" for v in self.atoms.values())) and not self.info.noisy(self.x)      # 消える実引数のせいで口が開いた `ap $g vn`。括りの口のある関数の、口に足りない呼び `ca 5`(後の段は、名前だけの仮引数の関数しか数えない)。数か器か分からない項は、器なら口を埋める
            if not (self.fnitem or self.shown or gone) or not self.place or self.r.rhs is self.x: return self.drop_void()
            if self.fnrow and any(isinstance(v, Sy) and v.kind == "?" and chosen(unb(v.node)) for v in self.atoms.values()): self.lost = True; raise GiveUp      # 器なら、要素が前から口へ入って埋まる `w1 (3 < 2) (c & (up xs) | ys)`
            return self.paid(r)[1] if len(r) > 5 else ("id", "__")
        if r[0] != "v": return None if not self.fnrow or r[0] == "w" and self.inner else (self.paid(r)[1] or ("id", "__") if self.canon(self.x) != "__" else None)      # "w" も、括って閉じた所では `!_`
        if not r[3] and self.same(r[1]): return r[1] if not self.fnrow and self.nested and unb(r[1])[0] == "seq" else None
        return unb(r[1]) if unb(r[1])[0] == "seq" else r[1]

    def same(self, r):
        """読んだ形 r は、項を 1 つずつ読んだだけの形と同じか(項だけでは読めない並びなら、違う)"""
        try: return self.canon(r) == self.canon(self.r.plain(self.x, self.loc))
        except Refuse: return False

    def canon(self, y):
        """括りと、並びの中の並びを開いた形(読み方が変わったかを見る)"""
        u = unb(y)
        if u[0] != "seq" or not isinstance(u[1], list): return repr(u)
        h = unb(u[1][0]); call = h[0] == "id" and h[1] in self.info.fns and h[1] not in self.loc; out = []
        for z in u[1]:
            c = self.canon(z)
            if (not call or z is u[1][-1] and not WEAK[0] and repr(u) in self.poured) and isinstance(c, tuple) and c[0] == "row": out += c[1]      # 組み分けない出し直しでは、`f xs 1` を `f (xs 1)` に書き直さない(どちらも後の段が読む)
            else: out.append(c)
        return ("call" if call else "row", out)


LEFTFN = "関数を受けて返しうる呼び `(f (g x)) 3`(g の口が開いたまま残れば、f の答えは関数で、後ろの項を取ります)は、残るかが走らせる時に決まる時は、まだ出せません。`f (g x)` を、項の続かない行に分けてください"
ORDER = "外へ働く呼び(書き込みや装置の読み)が幾つもあって、口の埋まった関数の後ろにも項が続く並びは、まだ出せません(項を全部計算してから、関数を当てます)。呼びごとに括って、行を分けてください"
HASTY = "書き込みのある項の後ろに、メモリを読む、`!_` になりうる項が続く形は、まだ出せません(消えるかを先に確かめると、書く前の値を読んでしまいます)。書き込みを、前の行に分けてください"
SEC_BOX = "数か器かの分からない、`!_` になりうる物に節 `[+ 1] …` を当てる形は、まだ出せません(`!_` なら節が残って `!_`。`… + 1` と書き直すと 1 になります)"
EITHER = "数か器かが走らせる時に決まる呼びの答えを 1 段上げた `~(f x)` を、本体で計算する値の口へ渡す形は、まだ出せません(数なら数、器なら器のまま入ります)"
SURPLUS = "余りを答えの後ろに積む呼び(長さの見えない器。R143)を、決まった口 2 つ以上の関数へ、流れ `xs~` などと一緒に渡す形は、まだ出せません"
SEC_MAP = "`!_` になりうる物だけに写像の点なし `[* 2,] …` を当てた答えを、並びの項や長さに使う形は、まだ出せません(全部 `!_` なら、写像が残って後ろの項を取ります)"
SEAT_FLOW = "流れ `xs~` の前の括りの口 `[a]` に、`!_` になりうる実引数を渡す形は、まだ出せません(`!_` は席を取り、流れは次の口から入ります。R122・R51)"
SOLO = "器を答える時と、数 1 つを答える時がある関数の答え(`h : [a ~r] ? (g a) r` は、残り r が空なら数 1 つ)を、決まった口 2 つ以上の関数へ渡す形は、まだ出せません(器なら並びごと `!_`(R143)、数ならその値)"
DEEP = "2 段上げた数 `~(~x)` を、本体で計算する値の口へ渡す形は、まだ出せません(口に入るのは長さ 1 の器 `[x]` で、計算すると `!_`)"
SEC_FOLD = "口の開いたまま残りうる適用を、点なしの畳み `[+] …` の項に置く形は、まだ出せません(実引数が `!_` なら、関数が後ろの項を取ります)"

def sections(nodes, chain=False):
    """`!_` になりうる数に当てる節 `[+ 1] (f x)` を、口 1 つの関数 `_sec1 : v ? v + 1` の呼びに直した節の並び(無ければ元のまま)。
    節は関数なので、`!_` の実引数は消えて節が残り(V3)、後ろに項があればそれを取る(`[+ 1] (f x) 5` は 6、後ろが無ければ `!_`)。前は `(f x) + 1` と
    書き直していたので、`!_ + 1` の 1 になっていた。器の実引数は、節が丸ごと受ける(`[* 2] xs` は繰り返し)ので、関数にするのは数と分かる物だけ。消えない物は二項の式にする。
    chain: 節を並べた合成 `[- 1] [* 2] (f x)`(左から順に当てる)だけを見て、関数を並べた合成にする。後の段(compose_sections)が括り直すと、残った時の順が変わるので、その前に呼ぶ"""
    def seen(x): return isinstance(x, (tuple, list)) and (isinstance(x, tuple) and len(x) > 3 and x[0] == "sec" and (is_sec(x) or not chain and (x[1] == "fold" or len(x) > 4 and x[4])) or any(seen(y) for y in x))
    if not chain: PART[0] = False
    if not S.STRICT_GATES or not seen(nodes): return nodes
    HIT[0] = False; ch = [False]; r = Rows(nodes); info = r.info; defs = []; made = {}; taken = set(info.fns) | set(info.vals); spent = set()
    named = info.secs                                       # `p : [+ 1]` の `p (f x)`
    def free(x, loc):
        if isinstance(x, list): return [n for y in x for n in free(y, loc)]
        if not isinstance(x, tuple) or not x: return []
        return [x[1]] if x[0] == "id" and len(x) == 2 and x[1] in loc else [n for y in kids(x) if isinstance(y, (tuple, list)) for n in free(y, loc)]
    def fn(s, loc):
        """節 s を当てる関数の名前と、包む局所の名前。局所の名前が、必ず数の口でなければ None"""
        own = sorted(set(free(s[3], loc)))
        if any(loc[n][:2] != ("s", 0) or loc[n][2] for n in own): return None
        k = repr((s[1:4], own))
        if k not in made:
            n = len(taken) + 1
            while "_sec%d" % n in taken: n += 1
            made[k] = nm = "_sec%d" % n; taken.add(nm); body = two_term(s, ("id", "_secv_")); ps = [("name", n_, None) for n_ in own + ["_secv_"]]      # 利用者の名前と重ならない綴り
            defs.append(("def", nm, ("lam", ps, body))); info.fns[nm] = (ps, body); info.fnarg[nm] = set()
            info.rv[nm], info.rk[nm] = info.level(body, info.locs(nm)), info.kind(body, info.locs(nm))
        return made[k], own
    def stop(sure, why):
        """`!_` になりうるのが見立てだけなら、組み分けない出し直し(WEAK)では見ない"""
        if not sure and not WEAK[0]: return
        HIT[0] = HIT[0] or not sure; raise Refuse(why)
    def kind_(a, loc):
        """関数の項のある並び(合成)は、口が余れば器を答える。畳んで見て、答えが数・`!_`・口の開いた関数のどれかなら "f"、器でありうるなら "?" """
        k, u = info.kind(a, loc), unb(a)
        if k != "f" or u[0] != "seq" or not any(isinstance(y, tuple) and info.mayfn(y, loc) for y in u[1][1:]): return k
        def boxy(t): return t[1][0] == "v" and (t[1][4] or t[1][4] is None) if t[0] == "v" else boxy(t[2]) or boxy(t[3])
        try: sv = Solve(r, u, loc, True); return "?" if boxy(sv.tree()) or any(isinstance(v, Sy) and v.kind == "?" for v in sv.atoms.values()) else "f"
        except GiveUp: return "?"
    def bare(a, loc, more=False):
        """写像の点なしが、実引数が全部消えて残りうる適用か(`1 ([* 2,] (f x)) 5` は後ろの 5 を取って [1, 10]。長さは `!_`)。more: 後ろに項が続く(撒いた `([* 2,] (f x))~ 5` も、残った写像が 5 を取る)"""
        u = unb(a); u = unb(u[2]) if more and u[:2] == ("post", "~") and len(u) == 3 else unb(u[1]) if u[0] == "lift" and len(u) == 2 else u
        while u[0] == "bin" and len(u) == 4 and u[1] in ("&", "|"): u = unb(u[3])      # 選ぶ演算では、最後の辺が残った時だけ関数が答え(`([* 2,] r) | 7` は、r が空なら 7)
        h = unb(u[1][0]) if u[0] == "seq" and isinstance(u[1], list) and len(u[1]) >= 2 else ("",)
        if h[0] == "sec" and len(h) > 4 and h[4] and all(unb(y)[0] != "post" and info.level(y, loc) == 2 for y in u[1][1:]): stop(any(info.seen_void(y) for y in u[1][1:]), SEC_MAP)
    def counted(a, loc):
        """写像の点なしの答えの長さ `||[> 6,] (f x) 3||`。数に当てた、答えの消えうる写像は、残る答えを数える(実引数が全部 `!_` なら、写像が残って `!_`)。器 1 つを写す形は、後の段が受けた器の空かで分ける(gen_norm)"""
        u = unb(a); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) >= 2 else ("",); as_ = u[1][1:] if h[0] == "sec" else []
        if is_map(h) and h[2] != "|" and len(as_) == 1 and unb(as_[0])[:2] == ("post", "~") and len(unb(as_[0])) == 3: as_ = [unb(as_[0])[2]]; a = ("block", ("seq", [u[1][0]] + as_))      # `[* 2,] xs~` は `[* 2,] xs` と同じ
        if is_map(h) and as_ and unb(as_[0])[0] != "post":
            call = h[1] == "mapf"
            if any(info.has_vec(y) for y in as_): raise Refuse("Vector に当てた写像の長さ `||[* 2.0,] v||` は、まだ出せません")      # 1 つの値だが、`||v||` は 4
            lose = info.loses(h, loc)
            if (lose == 2 or len(as_) == 1 and (call or h[2] in SECOPS[:5])) and all(info.kind(y, loc) == "s" and r.dup(y) for y in as_) and (call or info.kind(h[3], loc) == "s") and r.dup(h[3]):
                n = None                                 # 答えの消えない写像は、受けた実引数の数。消えうる写像(溢れも)は、残る答えの数
                def got(y):                              # y を写した答え。`!_` の実引数は、写す前に消える(`!_ / 0` は 0 で、`!_` でない)
                    e = ("seq", [unb(h[3]), y]) if call else two_term(h, y)
                    if call and info.kind(e, loc) != "s": return ("block", ("bin", "&", ("block", e), ("lit", 1)))      # 器の答えも、写した並びでは要素 1 つ
                    return ("block", ("bin", "&", y, ("block", e)) if not call and h[2] in SECOPS[:5] and info.level(y, loc) else e)
                for y in as_: z = ("norm", got(y) if lose else y); n = z if n is None else ("bin", "+", n, z)
                return ("block", n) if any(info.level(y, loc) == 0 for y in as_) else ("block", ("cases", [(y, n) for y in as_] + [(None, ("id", "__"))], "nofall"))
            if len(as_) == 1 and info.kind(as_[0], loc) == "l":      # 空の器は写像が残る
                if info.level(as_[0], loc) == 0: return None
                if r.dup(as_[0]): return ("block", ("cases", [(as_[0], ("norm", a)), (None, ("id", "__"))], "nofall"))
        bare(a, loc)
    def mapname(a, loc):
        """写像の点なしの答えに付けた名前 `q : [* 2,] (xs ' [2~])` なら、(その右辺, たどった名前)。違えば None"""
        u = unb(a); via = []
        while u[0] == "id" and len(u) == 2 and u[1] in info.vals and u[1] not in loc and u[1] not in via: via.append(u[1]); u = unb(info.vals[u[1]])
        h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) >= 2 else ("",)
        return (("block", u), via) if via and is_map(h) else None
    def parted(h, its, w, loc):
        """最後の実引数が写像の答えの呼び `g ([* 2,] X)`・`g q~`(後ろに取る項は無い)で、X が空なら写像が残る時: X で枝に分けられるなら X。残っても空の器を渡しても g の答えが同じ `!_` なら True。どちらでもなければ None"""
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc: return None
        ps, b = info.fns[h[1]][:2]; a = unb(its[-1]); u = unb(w[0]) if w else unb(a[2]) if a[:2] == ("post", "~") and len(a) == 3 else a; at = {} if w else loc
        if u[0] != "seq" or len(u) != 2 or not isinstance(u[1], list) or len(u[1]) < 2 or not is_map(unb(u[1][0])): return None
        as_ = [unb(y)[2] if unb(y)[:2] == ("post", "~") and len(unb(y)) == 3 else y for y in u[1][1:]]
        if unb(u[1][0])[2] == "|" or any(info.level(y, at) < 2 for y in as_): return True      # 必ず 1 つは受ける
        if len(its) - 1 != len(ps) or any(info.kind(y, loc) != "s" or info.level(y, loc) == 2 or info.mayfn(y, loc) for y in its[1:-1]): return None      # 前の実引数が 1 つずつ口を埋めて、写像が最後の口に来る時だけ
        if ps[-1][0] == "destr" and r.nil(blank(b, set(names_of(ps[-1])))): return True
        if len(as_) == 1 and r.dup(as_[0]) and (w is None or all(r.steady(n, loc) for n in w[1])): return as_[0]
        return True if ps[-1][0] == "name" and not optional(ps[-1]) else None
    def spelled(a, loc):
        """値の口へ配る写像の点なし `g ([> 2,] x 7)` を、要素を書いた並び `g ((x > 2) (7 > 2))` に直す(どちらも見える器。選択写像の長さは走らせる時に決まるので、後の段は口へ配れない)"""
        u = unb(a)
        while u[0] == "bin" and len(u) == 4 and u[1] == "|" and info.level(u[2], loc) == 0 and info.kind(u[2], loc) == "l": u = unb(u[2])      # 必ず残る左
        h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) >= 2 else ("",); as_ = u[1][1:] if h[0] == "sec" else []
        call = h[:2] == ("sec", "mapf")
        if h[0] != "sec" or not call and (h[1] not in ("left", "right") or not (len(h) > 4 and h[4]) or h[2] not in SECOPS + ("&", "|") or h[3] is None or not r.dup(h[3])): return a
        spr = [y for y in as_ if unb(y)[0] == "post"]
        if len(as_) == 1 and spr and unb(as_[0])[1] == "~" and h[2] != "|":      # 数か、数の器を 1 つ撒いて写す `[* 2,] xs~` は、`[* 2,] xs` と同じ(後の段が、答えの長さを走らせる時に確かめて配る)
            z = unb(as_[0])[2]
            if info.even(z, loc) and not info.mayfn(z, loc) and (info.elems(z, loc) is None or not call and h[2] in SECOPS[5:]): return ("block", ("seq", [u[1][0], z]))
        if spr:
            es = [info.elems(unb(y)[2], loc) if unb(y)[1] == "~" else None for y in spr]
            if None in es: return a
            if sum(len(e) for e in es) + len(as_) - len(spr) > 16: return a
            as_ = [z for y in as_ for z in (info.elems(unb(y)[2], loc) if unb(y)[0] == "post" else [y])]
        if any(info.kind(y, loc) != "s" or (call or h[2] in SECOPS[:5]) and info.level(y, loc) for y in as_ + ([h[3]] if not call and h[2] in "&|" else [])): return a      # 算術の写像は `!_` の実引数を除く(`!_ * 2` は 2)
        if h[2] != "|" and all(info.level(y, loc) for y in as_): return a      # 実引数が全部 `!_` なら、当てられずに残った写像は関数で、`!_` ではない
        def one(y):
            if call: return ("seq", [unb(h[3]), y])
            e = two_term(h, y)
            return ("bin", "&", ("block", e), y) if h[1] == "left" and h[2] in SECOPS[5:] else e      # 選択写像 `[6 >,] x` が残すのは実引数(`6 > x` の値は左の 6)
        if call and (not r.dup(h[3]) or any(info.kind(("block", one(y)), loc) != "s" for y in as_)): return a
        return ("block", ("seq", [("block", one(y)) for y in as_])) if len(as_) > 1 else ("block", one(as_[0]))
    def row(x, loc, place):
        its = x[1]; k = 0; ss = []
        h = unb(its[0])
        if not chain and h[0] == "id" and h[1] in info.fns and h[1] not in loc and info.fns[h[1]][0]:
            ps = info.fns[h[1]][0]; took = [not optional(q) and (q[0] == "name" or i < len(ps) - 1) for i, q in enumerate(ps)]      # 前から要素を取る口(既定値の口と最後の括りの口は、器を丸ごと受ける)
            pick = [all(took) or i < len(ps) and took[i] and all(info.kind(a, loc) == "s" and info.level(a, loc) < 2 and not info.mayfn(a, loc) for a in its[1:i + 1]) for i in range(len(its) - 1)]
            new = [its[0]] + [spelled(a, loc) if t else a for a, t in zip(its[1:], pick)]
            if any(p is not q for p, q in zip(new, its)): its = new; x = ("seq", its)
        while k < len(its):
            h = unb(its[k]); s = (h, loc) if is_sec(h) else (named[h[1]], {}) if h[0] == "id" and h[1] in named and h[1] not in loc else None
            if s is None or ss and not chain: break
            ss.append(s); k += 1
        if not chain and len(its) > 1:
            for i, a in enumerate(its):                    # 写像の答え(名前 `q : [> 6,] (tl xs)` で引いた物も)。受けた器が空なら写像が残って、後ろの項を取り、`g ([* 2,] (tl xs))` は写像との合成で `!_`
                more = i < len(its) - 1 or place is False and i > 0 and info.mayfn(its[0], loc)
                u = unb(a); w = mapname(u[2] if u[:2] == ("post", "~") and len(u) == 3 else a, loc); c = None if more else parted(h, its, w, loc)
                if c is True: continue                           # 空の器を受けても `!_` を答える関数: 残った時と同じ
                if c is not None:
                    guess = w is None and not info.seen_void(c)
                    if guess and not WEAK[0]: continue           # 枝に分けて断った時の出し直し: 組み分けずに出す(知らせが付く)
                    PART[0] = PART[0] or guess; return ("block", ("cases", [(c, x), (None, ("id", "__"))], "nofall"))      # 答えが全部消えただけの空の器なら、g は走る
                if w is None: bare(a, loc, more)
                elif more and info.fades(unb(unb(w[0])[1][0]), {}): bare(w[0], {}, True)      # 答えの消えない写像の `q 7` は、残っても後ろの 1 つを写すので、並べた器と同じ
        if not ss:
            h = unb(its[0])
            if h[0] == "sec" and h[1] == "fold" and not (len(h) > 4 and h[4]) and not (place is not False and len(its) == 2):      # 後ろに項の無い畳み 1 つの答え・計算の項なら、残った関数は `!_`(Rows.under)
                for a in its[1:]:
                    if info.mayopen(a, loc): stop(info.mayopen(a, loc, True), SEC_FOLD)
                    elif unb(a)[0] == "seq" and info.mayfn(a, loc): stop(False, SEC_FOLD)      # 関数を並べた合成 `(c d x)` は、途中の答えが `!_` なら残りの関数が開いたまま
            return x
        if k == len(its) or (len(ss) < 2) == chain or unb(its[k])[0] in ("post", "sec") or its[k][0] == "id" and its[k][1] in named and its[k][1] not in loc: return x
        a = r.valued(its[k], loc) if unb(its[k])[:2] == ("bin", "&") else its[k]; v, u = info.valside(a, loc, True), unb(a)
        if a is not its[k]: its = its[:k] + [a] + its[k + 1:]; x = ("seq", its)
        if v is not None: a = v                              # `[+ 1] ((f x) | inc)`: 値が `!_` なら関数が残って、節との合成
        lev, kind = info.level(a, loc), kind_(a, loc); plain = x if chain else info.two(x, loc)      # 消えない物に当てるなら、二項の式と同じ
        if v is None and u[0] == "bin" and len(u) == 4 and u[1] in ("|", ";") and info.mayfn(u, loc): lev, kind = 2, "f" if all(kind_(y, loc) in "sf" for y in u[2:]) else "?"      # 関数の辺も `!_` になりうる `((f x) | (add (f x)))`
        if lev == 0 and kind != "f" and all(s[2] in SECOPS for s, _ in ss) and not (chain and any(unb(y)[0] == "id" for y in its[:k])): return plain      # 名前を並べた合成 `p q x` は、後の段が読まない
        if kind not in "sf":
            if chain and any(unb(y)[0] == "id" for y in its[:k]): raise Refuse("節の名前を並べた合成 `p q xs`(`p : [+ 1]`)を、器でありうる物に当てる形は、まだ出せません")      # 後の段は名前の並びを合成と読まない
            if lev and place and not chain and len(ss) == 1 and k == len(its) - 1 and r.dup(a):      # 返す所で、後ろに取る項も無い: a があれば二項の式、無ければ節が残って `!_`
                return ("cases", [(a, two_term(ss[0][0], a)), (None, ("id", "__"))], "nofall")
            if lev == 2 or lev and kind == "?": stop(lev == 2 and info.seen_void(a), SEC_BOX)      # 種類の分からない物の計算は、器なら `!_`
            return plain
        fs = [fn(s, l) for s, l in ss]
        if None in fs:
            if lev == 2: stop(info.seen_void(a), SEC_BOX)
            return plain
        if len(fs) == 1: return ("seq", [("id", fs[0][0])] + [("id", n) for n in fs[0][1]] + its[1:])
        return ("seq", [("block", ("seq", [("id", f)] + [("id", n) for n in own])) if own else ("id", f) for f, own in fs] + its[k:])      # 関数を並べた合成(左から順に当てる)
    def walk(x, loc, place=False):
        """place: 答えがそのまま返る所(関数の本体・枝の値・いちばん外の式)か。None は計算の項"""
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        if x[0] == "block" and len(x) == 2: return ("block", walk(x[1], loc, place)) if isinstance(x[1], tuple) else x
        if x[0] == "cases" and isinstance(x[1], list): return (x[0], [(walk(c, loc) if c is not None else None, walk(v, loc, place)) for c, v in x[1]]) + tuple(x[2:])
        if x[0] == "cmp" and isinstance(x[1], list): x = (x[0], [walk(y, loc, None) for y in x[1]]) + tuple(x[2:])
        else: x = tuple(walk(y, loc, None if x[0] in ("bin", "neg", "abs") else False) if isinstance(y, (tuple, list)) else y for y in x)
        if x[0] == "norm" and not chain:
            w = mapname(x[1], loc)                         # `||q||` は、右辺を書いた `||[* 2,] (xs ' [2~])||` と同じに読む
            if w is None or not all(r.steady(n, loc) for n in w[1]): y = counted(x[1] if w is None else w[0], loc)
            else: y = counted(w[0], loc)
            if y is not None and (w is None or all(r.steady(n, loc) for n in w[1])):
                ch[0] = True
                if w is not None: spent.update(w[1])
                return y
        if x[0] != "seq" or len(x) != 2 or not isinstance(x[1], list) or len(x[1]) < 2: return x
        y = row(x, loc, place); ch[0] = ch[0] or y is not x; return y
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        if d[0] == "def" and d[1] in info.fns and unb(d[2])[0] == "lam": b = unb(d[2]); new = (d[0], d[1], ("lam", b[1], walk(b[2], info.locs(d[1]), True)) + tuple(b[3:])) + tuple(d[3:])
        else: new = walk(d, {}, d[0] != "def")
        out.append(("export", new) + tuple(nd[2:]) if nd[0] == "export" else new)
    return unspent(defs + out, spent) if ch[0] else nodes

SUR = [False]                                                      # 値の口へ配る、長さが実行で決まる器の余りを、答えの後ろに積む形で出す(出した物に、長さが合わなければ止める所があった時の出し直し)
SURN = [0]                                                         # surplus が直した呼びの数
STOPS = set()                                                      # 口が開いたまま残れば止める呼びの形(surplus は、足りない時を `!_` と読まない)
RISKS = set()                                                      # (外の関数, 中の関数): 中の呼びの答えに余りが出れば、後ろの項ごと `!_` になる組(出す側が、長さの見えない器と分かった所で断る)
EXACT = set()                                                      # 余りの出ない長さでだけ正しい読みをした呼びの形(surplus は触らない)
CAME = [False]                                                     # 空の実引数が残りだけの口 `[~t]` に来る呼びを、`!_` を後ろに書いた `bq (r z) __` に直したか(surplus だけが読める形)
SEATS, SEATN = [True], [0]                                         # SEATS: 括りの口・既定値の口のある関数の呼びも、surplus で直す(出せなければ、値の口だけの関数に絞って出し直す)。SEATN: そのうち直した呼びの数
HID_FLOW = "長さの見えない器(関数の答え)と、長さが実行で決まる流れ `xs~` を、一緒に %s へ渡す形は、まだ出せません(R143・R51。器かどうかで、答えが `!_` になるか、流れの前の口が埋まるかが変わります)"
MAY_OPEN = "口が開いたまま残りうる呼びと、長さが実行で決まる流れ `xs~` を、一緒に %s へ渡す形は、まだ出せません(R51)"
ROW_ARG = "`%s … xs~` の余りに器を積んだ答えを、ほかの関数の実引数に置く形は、まだ出せません(R143)"
NUM_OR_BOX = "答えが数か器かが、流れ `xs~` の長さで変わる呼び `%s … xs~` を、口が 2 つ以上残りうる関数の実引数に置く形は、まだ出せません(R51・R143。数なら口に 1 つ入り、器なら並びごと `!_`)"
OPEN_FOLD = "途中の答えが `!_` になりうる畳み込み `%s … xs~` を、並びの途中や式の中に置く形は、まだ出せません(R51。`!_` は口に入らず、口の開いた関数が残って後ろの項を取ります)"
END = ("end",)                                                     # streams.go: 並びの途中の呼びの、実引数の終わり
HALTS = set()                                                      # streams が作った、必ず止まる関数
NO_FLOW = "書き直せる流れがありません"
TOO_MANY = "器を撒いた呼びの場合分けが多すぎて、書き切れません。呼びを関数に分けてください"
MADE = set()                                                       # streams が作った包み。数と、数だけを並べた器だけを渡す
DRAIN = [False]                                                    # 並びに残りうる関数の後ろに流れのある並び `(add r) xs~` があったか(streams.drain)
FLOWN, FLOWS = [False], [False]                                    # FLOWS: 流れのある源か。FLOWN: 実行で長さの決まる器を撒いた呼び `add 1 r~` を、流れの無い呼びに書き直して出す(streams。後の段が断ったら。sign_asm.main_)
OPEN, SPARE = [False], [False]                                     # OPEN: 必ずある項だけで口が埋まる並び `g (9 (ev x)~)` も、撒いた項を開く(smooth)。SPARE: 開かずに残した並びがある
SURCHK = {}                                                        # surplus が作った関数 → 要る要素の数。器がそれより短ければ、口の開いた関数が残る形なので、走らせる時に止める
def surplus(nodes, before):
    """値の口だけの関数 g へ、長さが実行で決まる器を渡す呼び `g (ev x)` を、残りの器を持つ関数 `_sur1 : [_a ~_r] ? (g _a) _r` の呼びにした節の並び(無ければ元のまま)。
    器は前から要素を口へ配り、余りは答えの後ろに積む(R142)。前の口が書いた数で埋まっていれば `_sur2 : _p [_a ~_r] ? (add _p _a) _r`、口が幾つか残れば `[_a _b ~_r]`。
    要素が口より少なければ、口の開いた関数が残る(`!_` ではない)ので、その関数には長さの確かめを付ける(SURCHK)。
    before: 並びを読む前の節の並び。g の答えが消えて余りが 1 つだけ残ると、余りが器の要素なら長さ 1 の器、後ろに書いた項ならその値で、並びを読んだ後の形 `f (器 項)` からは
    見分けられない。答えの消えうる g は、器 1 つを渡す呼びと、並びを読む前から `f (器 項)` と書いてある呼びだけを直す"""
    SURCHK.clear(); SURCHK.update({f: 0 for f in HALTS})
    if not SUR[0] or not S.STRICT_GATES: return nodes
    r = Rows(nodes); info = r.info; defs = []; made = {}; taken = set(info.fns) | set(info.vals); ch = [False]
    def slots(h):
        """h の口の並び: "V" 値の口・"B" 最後でない括りの口(`!_` も席を取る。R122)・"D" 既定値の口・"L" 最後の括りの口・"R" 残りだけの最後の括りの口 `[~t]`(来た物が空でも、本体が走る)。読まない形は None"""
        ps = info.fns[h][0]; ks = "".join("D" if q[0] == "name" and optional(q) else "V" if q[0] == "name" else "LR"[not q[1]] if i == len(ps) - 1 else "B" for i, q in enumerate(ps))
        return None if any(q[0] not in ("name", "destr") or q[0] == "destr" and any(q[3:5]) for q in ps) or "D" in ks.rstrip("D") else ks
    def helper(h, k, short):
        """h の前の k 個の口を数で埋め、残りの口へ器を配る関数。short: 要素が要る口より少ない時に、止める("止")・`!_` を答える("無")・足りないことが無い("")。
        余りは答えの後ろに積む。最後が括りの口なら、余りはその口へ。後ろに "着" があれば、最後の口 `[~t]` には、空の実引数が来ている(余りが無くても、本体は走る)"""
        if (h, k, short) not in made:
            n = len(taken) + 1
            while "_sur%d" % n in taken: n += 1
            ks = slots(h); end = ks[-1] in "LR"; m = len(ks) - end - k; came = short.endswith("着"); must = m if came else len(ks.rstrip("D")) - k      # 要る要素の数(最後の括りの口も 1 つは要る)
            made[h, k, short] = nm = "_sur%d" % n; taken.add(nm); ns = ["_surp%d_" % i for i in range(k)] + ["_sur%s%d_" % ("vw"[i >= must], i) for i in range(m)]; rest = ("post", "~", ("id", "_surr_"))
            ps = [("name", p, None) for p in ns[:k]] + [("destr", ns[k:], "_surr_", {}, [])]; call = [("id", h)] + [("id", p) for p in ns]; body = ("seq", call + [("id", "_surr_")]) if end else ("seq", [("block", ("seq", call)), rest])
            if short[:1] == "無" and (must > 1 or ks[k] == "B"): body = ("cases", [(("id", "_surr_" if end and not came else ns[k + must - 1]), body), (None, ("id", "__"))], "nofall")
            defs.append(("def", nm, ("lam", ps, body))); info.fns[nm] = (ps, body); info.fnarg[nm] = set(); info.nums |= {nm}; info.notes.pop(("locs", nm), None); info.rv[nm], info.rk[nm] = info.level(body, info.locs(nm)), info.kind(body, info.locs(nm))
            if short[:1] == "止": SURCHK[nm] = must
        return made[h, k, short]
    def place(ks, k, as_, loc):
        """実引数 as_ の k 番目からを 1 つの並びに繋いで、口 ks へ前から配れるか。どの口から始まるかの幅を追って、`!_` や空の器が席を取る口(B・D)・それだけで本体の走る口(R)と、器が丸ごと入る口(D)に来ないかを見る。
        配れれば (要素の数の下限, None)、席を取るかどうかを分ければ配れるなら (None, 分ける実引数の番号)、読めなければ None"""
        lo = hi = k
        for i, a in enumerate(as_[k:], k):
            at = ks[lo:hi + 1]; box = info.kind(a, loc) != "s"; sure = info.level(a, loc) < 2
            if box and ("D" in at or ("L" in at or "R" in at) and a[0] == "block" and unb(a)[0] == "id"): return None      # 名前だけの括り `(r)` は、最後の括りの口へ丸ごと 1 つの項(R24)
            if not sure and ("B" in at or "D" in at): return (None, i) if lo == hi and r.dup(a) else None
            n = info.count(a, loc) if box else 1
            lo += (n or 1) if sure else 0; hi += n or len(ks)
        return lo - k, None
    def pours(as_, loc, m, must, calc):
        """m 個の口(要る口は must 個)へ、器の要素を配る実引数の並びか: 長さが実行で決まるか、口より長い器がある(`!_` になりうる数が前にあれば、器の要素がその口に入る)。
        器か数か分からない、並びと関数の答えも(数なら、1 つの要素として受ける)"""
        ks = [info.kind(a, loc) for a in as_]
        if any(unb(a)[0] in ("post", "lift", "struct", "hole", "not", "addr", "sec") or info.mayfn(a, loc) or k == "?" and not flat(unb(a), loc) for a, k in zip(as_, ks)) or set(ks) == {"s"}: return False
        ns = [info.count(a, loc) for a in as_]; return None in ns or sum(ns) > m or calc and sum(ns) < must
    def under(c, go):
        """条件 c が立った枝の中で go を読む"""
        old = info.sure
        if c is not None and r.dup(c): info.sure = old | {repr(unb(c))}
        try: return go()
        finally: info.sure = old
    def flat(u, loc, seen=None):
        """数と、数だけの器を並べた物か、それを答える関数の呼び。seen は見た関数(どれも満たすかを見るので、着ける関数を 1 度ずつ見る。道ごとに持つと、密に呼び合う関数で終わらない)"""
        k = info.kind(u, loc); seen = set() if seen is None else seen
        if k in ("s", "l"): return True
        if u[0] == "cases": return all(under(c, lambda: flat(unb(v), loc, seen)) for c, v in u[1])
        if u[0] != "seq" or len(u) != 2 or not isinstance(u[1], list) or not u[1]: return False
        h = unb(u[1][0])
        if h[0] == "id" and h[1] in info.fns and h[1] not in loc:
            if len(u[1]) - 1 != len(info.fns[h[1]][0]): return False
            if h[1] in seen: return True
            seen.add(h[1]); return flat(unb(info.fns[h[1]][1]), info.locs(h[1]), seen)
        its = [unb(y[2]) if y[:2] == ("post", "~") and len(y) == 3 else y for y in map(unb, u[1])]      # 撒いた器 `r~` も、要素を並べた物
        return not info.mayfn(h, loc) and all(y[0] not in ("post", "lift") and flat(y, loc, seen) for y in its)
    def row(x, loc, calc):
        """calc: 演算の項(R76)か、答えがそのまま返る所(R125)。口の開いたまま残った適用は `!_` と同じなので、器が短くても止めない。ほかの所(並びの項・長さ・実引数)では関数が残る"""
        h, as_ = unb(x[1][0]), x[1][1:]
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc or h[1].startswith("_"): return x
        ks = slots(h[1]); came = ks is not None and ks[-1] == "R" and len(as_) > 1 and SEATS[0] and info.void(as_[-1], loc)      # いつも `!_` の実引数が最後に立つ `bq (r z) __`: 前の要素が最後の口 `[~t]` の手前まで埋めれば、本体が走る
        if came: as_ = as_[:-1]
        if repr(x) in EXACT: return x
        calc = calc and repr(x) not in STOPS
        k = next((i for i, a in enumerate(as_) if info.kind(a, loc) != "s" or info.level(a, loc) == 2 or info.mayfn(a, loc)), len(as_))
        if ks is None or k >= min(len(as_), len(ks)) or ks[k] in "DLR" or not SEATS[0] and set(ks) != {"V"}: return x      # 既定値の口と最後の括りの口には、器が丸ごと入る
        m, must = len(ks) - k if ks[-1] not in "LR" else 1 << 30, len(ks.rstrip("D")) - k - came
        if not (info.rk.get(h[1]) in ("s", "l") or flat(unb(info.fns[h[1]][1]), info.locs(h[1]))) or not pours(as_[k:], loc, m, must, calc): return x
        if info.rv.get(h[1]) == 2 and (len(as_) > k + 1 or unb(as_[k])[0] in ("seq", "cases") and info.mayrow(as_[k], loc) and not (repr(bare(x)) in calls and spread(x) not in split)): return x
        if m > 1 and any(info.sunk(("seq", [("id", h[1])] + [("lit", 0)] * k + [a]), loc) for a in as_[k:]): return x      # 長さの見えない器を口 2 つ以上へ配れば、並びごと `!_`(R143)
        q = place(ks, k, as_, loc)
        if q is None or q[1] is not None and info.void(as_[q[1]], loc): return x      # いつも `!_` の項は、無い時へ分けても同じ式のままで、終わらない
        if q[1] is not None:                                   # 空の器や `!_` が席を取る口: ある時と無い時に分ける
            i = q[1] + 1; c = as_[q[1]]; no = walk(r.once(("seq", x[1][:i] + [("id", "__")] + x[1][i + 1:]), loc, False, calc), loc, calc)
            if not calc and info.mayfn(no, loc): return x        # 空の時に関数が残り、後ろの項を取る所: 止める形のまま
            return ("cases", [(c, under(c, lambda: row(x, loc, calc))), (None, no)], "nofall")
        if not came and ks[-1] == "R" and len(as_) > k + 1 and info.level(as_[-1], loc) == 2:      # 空でありうる実引数が最後に立つ: ある時と無い時に分ける
            c = as_[-1]; no = ("seq", x[1][:-1] + [("id", "__")])
            return ("cases", [(c, under(c, lambda: row(x, loc, calc))), (None, row(no, loc, calc))], "nofall") if r.dup(c) else x
        ch[0] = True; SURN[0] += 1; SEATN[0] += set(ks) != {"V"}; f = helper(h[1], k, ("" if q[0] >= must else "無" if calc else "止") + "着" * came)
        return ("seq", [("id", f)] + as_[:k] + (as_[k:] if len(as_) == k + 1 else [("block", ("seq", as_[k:]))]))      # 最後の括りの口は、後ろの項も繋いで受ける
    def walk(x, loc, calc=False):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        if x[0] == "cases" and isinstance(x[1], list): return (x[0], [(walk(c, loc) if c is not None else None, under(c, lambda: walk(v, loc, calc))) for c, v in x[1]]) + tuple(x[2:])
        if x[0] == "block" and len(x) == 2 and isinstance(x[1], tuple): return ("block", walk(x[1], loc, calc))
        if x[0] == "cmp" and isinstance(x[1], list): return parts(x[1], loc, lambda ys: (x[0], ys) + tuple(x[2:]))
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1:
            h = unb(x[1][0]); ps = info.fns[h[1]][0] if h[0] == "id" and h[1] in info.fns and h[1] not in loc else None
            # 余りの無い呼び `g (add 1 (ev x))`・写像 1 つの実引数: 口の開いた適用が来ても、答えは口が開いたままで `!_`(`[~c]` だけの口は、関数を 1 つ受けて答える)
            sub = calc and (h[0] == "sec" and len(x[1]) == 2 if ps is None else len(x[1]) - 1 <= len(ps) and (all(q[0] == "name" and not optional(q) for q in ps) or len(ps) == 1 and ps[0][0] == "destr" and bool(ps[0][1])))
            ks = slots(h[1]) if calc and ps is not None and not sub and len(x[1]) - 1 <= len(ps) else None
            def vals(i): return ks is not None and set(ks[sum(info.level(a, loc) < 2 for a in x[1][1:i]):]) == {"V"}      # 値の口にしか来ない実引数 `ba 7 (tw r)` も
            last = calc and ps is None and h[0] != "sec" and not info.mayfn(h, loc)      # 値の並びのいちばん後ろの項: 後ろに取る項が無いので、残った関数は消える
            ys, new = [], []
            for i, y in enumerate(x[1]): n = SURN[0]; ys.append(walk(y, loc, sub or last and i == len(x[1]) - 1 or i > 0 and vals(i))); new.append(SURN[0] > n)
            x = ("seq", ys); z = row(x, loc, calc)
            if z is x and ps is not None and any(new[i + 1] and info.kind(ys[i + 1], loc) != "s" and not (i == len(ps) - 1 and q[0] == "destr") and unb(ys[i + 1])[0] != "post" for i, q in enumerate(ps[:len(ys) - 1])):
                raise Refuse("長さが実行で決まる器の余りを積んだ答えを、ほかの関数の口へ配る形は、まだ出せません")      # 数 1 つと見ていた実引数が器に変わる。最後の括りの口は、器を丸ごと受ける。撒いた物 `add (g r)~` は、器の要素を畳む
            return z
        if x[0] == "prod" and isinstance(x[1], list): return parts(x[1], loc, lambda ys: (x[0], ys) + tuple(x[2:]))
        if x[0] in ("neg", "abs"): return parts([x[1]], loc, lambda ys: (x[0], ys[0]) + tuple(x[2:]))
        if x[0] == "bin" and len(x) == 4 and x[1] in ("+", "-", "*", "/", "%", "^", "<<", ">>", "&&", "||", ";;", "|", ";", "&", "'"): return parts(list(x[2:]), loc, lambda ys: x[:2] + tuple(ys))
        return tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x)
    def parts(ys, loc, put):
        """演算の項 ys を直して、put で組む。並びを読む段が枝に分けた項 `(cases …) + 1` の枝の呼びを直すと、枝ごとに数か器かが違ってくるので、演算を枝の中へ入れる"""
        zs, hit = [], None
        for i, y in enumerate(ys):
            n = SURN[0]; z = walk(y, loc, True); zs.append(z if SURN[0] == n else fade(z, loc))
            if SURN[0] > n and unb(zs[-1])[0] == "cases": hit = i if hit is None else -1
        if hit is None: return put(zs)
        def push(c):
            c = fade(c, loc)
            if unb(c)[0] != "cases": return put([("block", c) if i == hit else z for i, z in enumerate(zs)])
            c = unb(c)
            if hit < 0 or c[2:] != ("nofall",) or c[1][-1][0] is not None or not all(r.dup(z) for i, z in enumerate(zs) if i != hit): raise Refuse("枝ごとに数か器かが違う項の計算は、まだ出せません")
            return ("block", ("cases", [(k, under(k, lambda: push(v))) for k, v in c[1]], "nofall"))
        return push(zs[hit])
    def fade(z, loc):
        """演算の項になる、器を答える呼び z の値の口に、足りない長さでは `!_` の `_sur1 r` が来ていれば、ある時と無い時に分ける: `(bl 6 (ca r)) + 1` は、r の要素が 1 つなら、bl の口が開いたままで 1"""
        u = unb(z); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and u[1] else ("",)
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc or info.kind(u, loc) == "s" or len(u[1]) - 1 > len(info.fns[h[1]][0]): return z
        for q, a in zip(info.fns[h[1]][0], u[1][1:]):
            w = unb(a)
            if q[0] == "name" and not optional(q) and w[0] == "seq" and isinstance(w[1], list) and unb(w[1][0])[0] == "id" and unb(w[1][0])[1] in made.values() and info.level(a, loc) == 2 and r.dup(a): return ("block", ("cases", [(a, u), (None, ("id", "__"))], "nofall"))
        return z
    calls, split = set(), set()
    def spread(x):
        """呼びの実引数を、並びの括りを開いて並べた形"""
        def its(y): u = unb(y); return [z for w in u[1] for z in its(w)] if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and u[1] and not (unb(u[1][0])[0] == "id" and unb(u[1][0])[1] in info.fns) else [repr(bare(u))]
        return repr([repr(unb(x[1][0]))] + [z for a in x[1][1:] for z in its(a)])
    def bare(x):
        """括りを外した形(並びを読む段が、括りを付けたり外したりするので)"""
        x = unb(x) if isinstance(x, tuple) else x
        return type(x)(bare(y) for y in x) if isinstance(x, (tuple, list)) else x
    def scan(x):
        if isinstance(x, tuple) and x[:1] == ("seq",) and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1: calls.add(repr(bare(x))) if len(x[1]) == 2 else split.add(spread(x))
        for y in x:
            if isinstance(y, (tuple, list)): scan(y)
    scan(before)
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        if d[0] == "def" and d[1] in info.fns and unb(d[2])[0] == "lam": b = unb(d[2]); new = (d[0], d[1], ("lam", b[1], walk(b[2], info.locs(d[1]), True)) + tuple(b[3:])) + tuple(d[3:])
        else: new = walk(d, {}, d[0] not in ("def", "opdef", "import", "importspread"))
        out.append(("export", new) + tuple(nd[2:]) if nd[0] == "export" else new)
    return defs + r.defs + out if ch[0] else nodes

def guarded(nodes):
    """surplus が作った関数のうち、器の要素が口より少なければ口の開いた関数が残る物に、長さの確かめを付ける(`_dN` は、後の段が N 番目の括りの口に付ける名前)"""
    def one(nd):
        b = unb(nd[2]) if nd[0] == "def" and nd[1] in SURCHK else ("",)
        return nd if b[0] != "lam" else nd[:2] + (("lam", b[1], ("block", b[2], "lenchk", SURCHK[nd[1]], ("id", "_d%d" % (len(b[1]) - 1)), not SURCHK[nd[1]])) + tuple(b[3:]),) + tuple(nd[3:])
    return [one(nd) for nd in nodes] if SURCHK else nodes

UNSURE = [False]                                                   # choose が、数かもしれないので残した選ぶ形があるか
def unfold(nodes):
    """器を選ぶ畳み `[|] ([* 2,] v) 3`・`[&] v (1 2)` を、中置 `([* 2,] v) | 3` に直す(R31: 点なしの畳みは、中置を結合の向きに並べた物と同じ)。
    点なしは実引数を全部読むので、書き込みや装置の読みのある物は触らない。数だけの畳みも、そのまま(コード生成が、預けてから畳む)"""
    def bare(x): return [bare(y) for y in x] if isinstance(x, list) else x if not isinstance(x, tuple) else ("block", bare(x[1])) if x[0:1] == ("block",) and x[2:3] in (("spid",), ("choose",)) else tuple(bare(y) for y in x)
    if not any(w in repr(nodes) for w in ("('sec', 'fold', '|'", "('sec', 'fold', '&'")): return nodes
    info = Info(bare(list(nodes)))
    def ids(x, out):
        if isinstance(x, tuple) and x[:1] == ("id",) and len(x) == 2: out.add(x[1])
        elif isinstance(x, (tuple, list)):
            for y in x: ids(y, out)
        return out
    def reach(x):
        """式 x から、呼び・名前をたどって着く定義の名前"""
        seen, todo = set(), list(ids(x, set()))
        while todo:
            n = todo.pop(); b = info.fns[n][1] if n in info.fns else info.vals.get(n)
            if n not in seen and b is not None: seen.add(n); todo += ids(b, set())
        return seen
    def spins(x): return any(f in reach(info.fns[f][1]) for f in reach(x) if f in info.fns)      # 自分へ戻る関数を呼びうるか
    def go(x, loc):
        if isinstance(x, list): return [go(y, loc) for y in x]
        if not isinstance(x, tuple) or not x or x[0] == "lam": return x
        x = tuple(go(y, loc) if isinstance(y, (tuple, list)) else y for y in x)
        h = unb(x[1][0]) if x[0] == "seq" and isinstance(x[1], list) and len(x[1]) > 2 else ("",)
        for _ in range(8):
            if h[0] == "id" and h[1] in info.vals and h[1] not in loc: h = unb(info.vals[h[1]])      # 名前を付けた物 `p : [|]`
        if h[:2] != ("sec", "fold") or h[2] not in ("|", "&") or h[3] is not None or len(h) > 4 and h[4]: return x
        as_ = [bare(y) for y in x[1][1:]]
        if any(unb(y)[0] == "post" or info.noisy(y) or info.mayfn(y, loc) or spins(y) for y in as_) or not any(info.kind(y, loc) == "l" for y in as_): return x      # 関数は後ろの器と組になり(R41)、終わらない呼びは読まずに済ませられない
        return functools.reduce(lambda a, b: ("bin", h[2], a, b), x[1][1:])
    def one(d):
        if d[0] != "def": return go(d, {})
        if not (isinstance(d[2], tuple) and d[2][:1] == ("lam",)): return (d[0], d[1], go(d[2], {})) + tuple(d[3:])
        return (d[0], d[1], (d[2][0], d[2][1], go(d[2][2], info.locs(d[1]))) + tuple(d[2][3:])) + tuple(d[3:]) if d[1] in info.fns else d
    return [("export", one(nd[1])) + tuple(nd[2:]) if nd[0] == "export" else one(nd) for nd in nodes]

def choose(nodes, all_=False):
    """条件で選ぶ `(c & a) | b` で、答えが数 1 つと限らない物(器・文字列・文字)を、枝に直す。`c & a` は、c が `!_` なら a を読まずに `!_`、`l | r` は、l が `!_` でなければ r を読まずに l(V7)なので、
    本体の枝 `c : a`(値が `!_` なら次の枝へ進む。V8・R128)と同じ。本体の答えの所なら、そのまま枝に書き直す。ほかの所(並びの項・実引数・長さ・添字)なら、枝に印 "choose" を付け、
    出す側が、枝だけを本体に持つ関数へ切り出す(sign_asm の cut_choices)。all_: 数かもしれない物も直す(数としては出せなかった時の出し直し)"""
    UNSURE[0] = False; nodes = unfold(nodes); txt = repr(nodes)
    if SEEN[0] in txt:                                      # 見える器の印は実引数の物。答えの所(本体・枝の値)に残った印は外す
        def open_(x):
            if not isinstance(x, tuple) or not x: return x
            if x[0] == "block" and x[2:] == SEEN: return open_(x[1])
            if x[0] == "block" and len(x) == 2: return ("block", open_(x[1]))
            return ("cases", [(c, open_(v)) for c, v in x[1]]) + x[2:] if x[0] == "cases" and isinstance(x[1], list) else x
        def lam_(d): return d[:2] + (("lam", d[2][1], open_(d[2][2])) + d[2][3:],) + d[3:] if d[0] == "def" and isinstance(d[2], tuple) and d[2][:1] == ("lam",) and len(d[2]) > 2 else d if d[0] == "def" else open_(d)
        nodes = [("export", lam_(nd[1])) + nd[2:] if nd[0] == "export" else lam_(nd) for nd in nodes]
    if not any(op in txt for op in ("('bin', '&', ", "('bin', '|', ")): return nodes
    def bare(x):
        """撒く項の番号・直した枝の印 `("block", 節, "spid", 番号)`・`("block", 枝, "choose")` を外した木(値を見分けるのに使う)"""
        if isinstance(x, list): return [bare(y) for y in x]
        if not isinstance(x, tuple): return x
        return ("block", bare(x[1])) if x[0:1] == ("block",) and x[2:3] in (("spid",), ("choose",)) else tuple(bare(y) for y in x)
    ns = bare(list(nodes)); r = Rows(ns); info = r.info; ink = Ink(ns, info); ch = [False]
    def under(c, go):
        """条件 c が立った枝の値を、go で読む(その中では、c は必ずある)"""
        old = info.sure
        if c is not None and r.dup(bare(c)): info.sure = old | {repr(unb(bare(c)))}
        try: return go()
        finally: info.sure = old
    def alts(x):
        """`|` で並べた、(条件, 値) の並び。条件が無ければ None"""
        u = unb(x)
        if u[:2] == ("bin", "|") and len(u) == 4: return alts(u[2]) + alts(u[3])
        return [(u[2], u[3])] if u[:2] == ("bin", "&") and len(u) == 4 else [(None, x)]
    def pick(x): u = unb(x); return u[:1] == ("bin",) and len(u) == 4 and u[1] in ("&", "|")
    def shut(v): return ("block", v) if v[:2] == ("post", "~") else shut(unb(v)) if is_seen(v) else v      # 値の `xs~` は、閉じた器 `(xs~)`。見える器の印は、実引数の物なので外す
    def ends_(x): return [y for _, v in alts(x) for y in (ends_(v) if pick(v) else [shut(v)])]
    def once(n, seen):
        """名前 n を、まだ見ていないか(どれか 1 つの道で成り立てばよい見分けなので、名前ごとに 1 度だけ見る。道ごとに見ると、呼び合う関数で終わらない)"""
        new = n not in seen; seen.add(n); return new
    def fnv(v, loc, seen):
        """関数の値でありうるか(当てた点なし・撒く並びは、ここでは値と見る)"""
        u = unb(v); k = u[0]
        if k == "id": return loc[u[1]][2] if u[1] in loc else u[1] in info.fns or u[1] in info.vals and once(u[1], seen) and fnv(info.vals[u[1]], {}, seen)
        if k == "cases": return any(fnv(w, loc, seen) for _, w in u[1])
        if k == "bin" and len(u) == 4 and u[1] in ("&", "|", ";"): return fnv(u[2], loc, seen) or fnv(u[3], loc, seen)
        if k == "seq" and isinstance(u[1], list) and u[1]:
            h = unb(u[1][0])
            if h[0] == "id" and h[1] in info.fns and h[1] not in loc: return info.fnform(u, loc) or once(h[1], seen) and fnv(info.fns[h[1]][1], info.locs(h[1]), seen)
            return (h[0] == "id" or len(u[1]) < 2) and fnv(h, loc, seen)
        return k in ("lam", "sec", "hole", "not", "addr", "lift")
    def solid(v, loc, seen):
        """器か文字・文字列でありうると、はっきり分かるか(字面・残りの器・器を答える関数の呼び)"""
        u = unb(v); k = u[0]
        if info.kind(u, loc) == "l" or k == "lit" and isinstance(u[1], (str, list)): return True
        if k == "id": return u[1] not in loc and u[1] in info.vals and once(u[1], seen) and solid(info.vals[u[1]], {}, seen)
        if k == "cases": return any(solid(w, loc, seen) for _, w in u[1])
        if k == "bin" and len(u) == 4: return u[1] in ("|", ";", "*") and solid(u[2], loc, seen) or u[1] in ("&", "|", ";") and solid(u[3], loc, seen)
        if k != "seq" or len(u) != 2 or not isinstance(u[1], list) or not u[1]: return False
        h = unb(u[1][0]); return once(h[1], seen) and solid(info.fns[h[1]][1], info.locs(h[1]), seen) if h[0] == "id" and h[1] in info.fns and h[1] not in loc else any(solid(y, loc, seen) for y in u[1])
    def wants(x, loc):
        vs = [bare(v) for v in ends_(x)]
        if any(fnv(v, loc, set()) for v in vs) or all(info.single(v, loc, ink) for v in vs): return False
        if not any(solid(v, loc, set()) for v in vs): UNSURE[0] = True; return all_      # 数かもしれない: まず数として出してみて、出せなければ枝に直す
        return True
    def rows(x, loc):
        as_ = [(c, v) for c, v in alts(x) if not info.void(bare(v), loc) and (c is None or not info.void(bare(c), loc))]; out = []      # いつも `!_` の辺は読まない
        for i, (c, v) in enumerate(as_):
            if c is not None and unb(c)[0] in ("lit", "id") and info.level(bare(c), loc) == 0: c = None      # 必ず成り立つ条件
            last = i == len(as_) - 1 or c is None and info.level(bare(v), loc) == 0      # 必ず残る値の後ろは読まない(溢れなどで `!_` になりうる計算は 1)
            out.append((None if c is None and last else ("lit", 1) if c is None else cond(c, loc), walk(shut(v), loc, True)))
            if last: break
        return ("cases", out, "fall") if out else ("id", "__")
    def cond(c, loc):
        """枝の条件・`&` の左: 値が有るかだけを見るので、選ぶ形のままでも出せることが多い。出せなかった時の出し直しで、有れば 1 の枝に直す(種類が揃わなくてもよい)"""
        u = unb(c)
        if not pick(u): return walk(c, loc)
        if not wants(u, loc): return ("block", ("bin", u[1], cond(u[2], loc), cond(u[3], loc)))
        UNSURE[0] = True; l, r, one = cond(u[2], loc), cond(u[3], loc), ("lit", 1)
        if not all_: return ("block", ("bin", u[1], l, r))
        ch[0] = True; return ("block", ("cases", [(l, one), (r, one)] if u[1] == "|" else [(l, ("cases", [(r, one)]))]), "choose")
    def walk(x, loc, tail=False):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: return ("lam", x[1], walk(x[2], {**loc, **info.plocs(x[1], ())}, True)) + tuple(x[3:])
        if x[0] == "block" and len(x) == 2: return ("block", walk(x[1], loc, tail))
        if x[0] == "cases" and isinstance(x[1], list): return ("cases", [(cond(c, loc) if c is not None else None, under(c, lambda: walk(v, loc, tail))) for c, v in x[1]]) + tuple(x[2:])
        if pick(x) and x[0] == "bin" and wants(x, loc): ch[0] = True; b = rows(x, loc); return b if tail else ("block", b, "choose")
        if x[0] == "bin" and len(x) == 4 and x[1] == "&": return x[:2] + (cond(x[2], loc), walk(x[3], loc))
        return tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x)
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        if d[0] == "def" and d[1] in info.fns and unb(d[2])[0] == "lam":
            r.cur = d[1]; b = unb(d[2]); y = ("def", d[1], ("lam", b[1], walk(b[2], info.locs(d[1]), True)) + tuple(b[3:])) + tuple(d[3:])
            out.append(("export", y) + tuple(nd[2:]) if nd[0] == "export" else y)
        else: r.cur = None; out.append(walk(nd, {}))
    return out if ch[0] else nodes


def whole_params(nodes, info):
    """1 段上げた器 `f (~l)` で、器が丸ごと来うる仮引数の、名前(関数を見分けず、広めに見る)と (関数, 名前)。値の口の仮引数は、これのほかは数"""
    calls, out = [], set()
    def walk(x, loc, of=None):
        """of: loc がその関数の仮引数だけの時の、関数の名前"""
        if isinstance(x, list):
            for y in x: walk(y, loc, of)
            return
        if not isinstance(x, tuple) or not x: return
        if x[0] == "def" and len(x) > 2 and x[1] in info.fns and isinstance(x[2], tuple) and unb(x[2])[0] == "lam" and not loc:
            b = unb(x[2]); walk(b[1], {}); return walk(b[2], info.plocs(b[1] or [], ()), x[1])
        if x[0] == "lam" and x[1] is not None: loc, of = {**loc, **info.plocs(x[1], ())}, None
        h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1 else ("",)
        for i, a in enumerate(x[1][1:] if h[0] == "id" else ()):
            u = unb(a)
            if u[0] != "lift": continue
            ps = [m for q in info.fns[h[1]][0][i:] for n in names_of(q) for m in (n, (h[1], n))] if h[1] in info.fns and h[1] not in loc else None      # 前に消えうる実引数があれば、後ろの口へずれるので、そこから後ろの口を全部
            if ps is None: out.update(m for f, (qs, _) in info.fns.items() for q in qs for n in names_of(q) for m in (n, (f, n))); continue      # どの関数か分からない呼び
            if info.kind(u[1], loc) != "s": out.update(ps)
            else: calls.append(({n if of is None else (of, n) for n in _names(u[1]) if n in loc}, ps))
        for y in x:
            if isinstance(y, (tuple, list)): walk(y, loc, of)
    walk(list(nodes), {})
    while True:
        new = {n for src, ps in calls if src & out for n in ps} - out
        if not new: return out
        out |= new


class Ink:
    """文字の字面のあるプログラムで、値が文字・文字列や、それを並べた器でありうる式を見分ける(has)。文字の並びは文字列に繋がるので、数だけの流れとは別に読む。
    どの関数の口(ins)にも答え(outs)にも文字は来ないと置いて、来うる所を足していく"""
    def __init__(self, nodes, info):
        self.info, self.ins, self.outs, self.memo = info, set(), set(), {}; fns = info.fns
        tops = [(d[2] if d[0] == "def" and len(d) > 2 else d, {}) for d in (n[1] if n[0] == "export" else n for n in nodes) if not (d[0] == "def" and d[1] in fns)] + [(b, info.locs(f)) for f, (_, b) in fns.items()]
        self.loose = set()                                      # 呼びの頭でない所に書いた関数: どこかの仮引数に渡って、何を渡されるか分からない
        for x, loc in tops: self.free(x, loc)
        for f, (ps, _) in fns.items():
            for k, q in enumerate(ps):
                if q[0] not in ("name", "destr") or optional(q) and (q[0] == "destr" or self.has(q[2], {})): self.stain(f, k)
        while True:
            n = len(self.ins) + len(self.outs); self.memo.clear()
            for x, loc in tops: self.scan(x, loc)
            self.outs |= {f for f, (_, b) in fns.items() if self.has(b, info.locs(f))}
            if len(self.ins) + len(self.outs) == n: break

    def fn(self, y, loc): u = unb(y); return u[1] if u[0] == "id" and u[1] in self.info.fns and u[1] not in loc else None

    def one(self, a, loc):
        """口 1 つに入る項か(数・文字 1 つか、1 段上げた器 `(~s)`)"""
        return unb(a)[0] == "lift" or self.info.kind(a, loc) == "s" and unb(a)[0] != "post"

    def free(self, x, loc, head=False):
        if isinstance(x, tuple) and x and x[0] == "lam" and x[1] is not None: loc = {**loc, **self.info.plocs(x[1], ())}
        f = self.fn(x, loc) if isinstance(x, tuple) and x and x[0] in ("id", "block") else None
        if f is not None: self.loose |= set() if head else {f}; return
        call = isinstance(x, tuple) and len(x) == 2 and x[0] == "seq" and isinstance(x[1], list)
        for k, y in enumerate(x[1] if call else x if isinstance(x, (tuple, list)) else ()): self.free(y, loc, call and k == 0) if isinstance(y, (tuple, list)) else None

    def stain(self, f, k=0, only=False):
        """関数 f の k 番目からの口に、文字が来うる。only: その口だけ"""
        self.ins |= {(f, n) for q in self.info.fns[f][0][k:k + 1 if only else None] for n in names_of(q)}

    def callee(self, y, loc):
        """並びの項 y に残って、ほかの項を受けうる関数の名前(λ なら None)"""
        u, i = unb(y), self.info
        if u[0] == "id": return {u[1]} if self.fn(u, loc) else self.loose if u[1] in loc and (len(loc[u[1]]) < 3 or loc[u[1]][2]) else set()
        if u[0] == "lam": return None
        if u[0] not in ("sec", "hole", "addr") and not i.mayfn(u, loc): return set()
        f = self.fn(u[1][0], loc) if u[0] == "seq" and isinstance(u[1], list) and u[1] else None
        if f is None: return {g for g in _names(u) if g in i.fns} | (self.loose if any(g in loc for g in _names(u)) else set())
        cs = [self.callee(a, loc) for a in u[1][1:]]; return None if None in cs else {f}.union(*cs)

    def has(self, x, loc):
        if isinstance(x, list): return any(self.has(y, loc) for y in x)
        if not isinstance(x, tuple) or not x: return False
        if not isinstance(x[0], str): return any(self.has(y, loc) for y in x)
        x = unb(x); k = x[0]; i = self.info; of = getattr(loc, "of", None)
        if k == "lit": return isinstance(x[1], str) or isinstance(x[1], list) and any(isinstance(e, str) for e in x[1])
        if k == "id":
            if x[1] in loc: return of is None or (of, x[1]) in self.ins
            if x[1] in i.fns or x[1] == "__" or x[1] not in i.vals: return False
            if x[1] not in self.memo: self.memo[x[1]] = True; self.memo[x[1]] = self.has(i.vals[x[1]], {})
            return self.memo[x[1]]
        if k in ("norm", "input", "addr") or x[:2] == ("bin", "#"): return False
        if k == "lam": return True
        if k == "cases": return any(self.has(v, loc) for _, v in x[1])
        if k == "bin" and len(x) == 4: return self.has(x[2], loc) or x[1] != "'" and self.has(x[3], loc)
        if k == "seq" and isinstance(x[1], list) and x[1]:
            f, as_ = self.fn(x[1][0], loc), x[1][1:]
            for y in as_ if f is not None else x[1]:             # 並びに残る関数・渡した関数が、文字を答えうる
                cs = self.callee(y, loc)
                if cs is None or cs & self.outs: return True
            if f is not None:
                ps = i.fns[f][0]; sit = len(as_) <= len(ps) and all(self.one(a, loc) for a in as_) or len(ps) == 1 and ps[0][0] == "destr"
                return f in self.outs or not sit and self.has(as_, loc)      # 口に収まらない項は、答えの後ろに積まれる
        if k == "sec" and any(n in self.outs for n in _names(x)): return True
        return any(self.has(y, loc) for y in kids(x) if isinstance(y, (tuple, list)))

    def scan(self, x, loc):
        """口に文字が来うる呼びを見つける"""
        i = self.info
        if isinstance(x, list):
            for y in x: self.scan(y, loc)
            return
        if not isinstance(x, tuple) or not x: return
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **i.plocs(x[1], ())}
        if x[0] == "seq" and isinstance(x[1], list) and len(x[1]) > 1 and any(self.has(y, loc) for y in x[1]):
            f, sure = self.fn(x[1][0], loc), True
            for k, a in enumerate(x[1][1:] if f is not None else ()):      # 項の来る口が決まっていれば、その口だけ
                n, one = len(i.fns[f][0]), self.one(a, loc)
                if self.has(a, loc): self.stain(f, min(k, n - 1) if sure else 0, sure and k < n and (one or k == n - 1))
                sure = sure and one and i.level(a, loc) < 2 and not i.mayfn(a, loc)
            for y in x[1][f is not None:]:                        # 並びに残る関数・渡した関数は、どの項を渡されるか分からない
                for g in self.callee(y, loc) or (): self.stain(g)
        for y in x:
            if isinstance(y, (tuple, list)): self.scan(y, loc)


def streams(nodes):
    """実行で長さの決まる器 X を撒いた呼び `f P X~ …` を、流れの無い呼びに書き直した節の並び(無ければ元のまま)。読みは、流れが着いた時に残っている口の数で決まる(R51)。前の実引数が消えたり、
    幾つもの口を埋めたりして数が決まらなければ、枝に分ける
    - 1 つ以下: 撒かない `f P X …` と同じに、前から口へ入り、余りは答えの後ろに積む。最後の括りの口なら丸ごと。既定値の口なら、頭の要素だけが入る(`_fl1 : _p [_h ~_t] ? (f _p _h) _t~`)
    - 2 つ: 左からの畳み込み。後の段が畳めるのは値の口だけの関数なので、括りの口・既定値の口のある関数は包む(`_fw1 : _p _a _e ? f _p _a _e`)。要素が 1 つなら、f は当てずに、その要素が答え
    - 3 つ以上: G19
    X が空なら、着いた口で計算の `!_` と同じ(R112): 値の口では消え、括りの口 `[a]` では席を取り(R122)、既定値の口では既定値(R107)。口の開いた関数が残る呼びは、並びの後ろの項を取るので、並びごと枝に分ける(fan)
    既定(FLOWN でない時)は書き直さずに、後の段が違う答えを出す呼びがあるかだけを見て、あれば断る(出し直しは sign_asm.main_)"""
    MADE.clear(); HALTS.clear()
    fs = {d[1] for n in nodes for d in (n[1] if n[0] == "export" else n,) if d[0] == "def" and len(d) > 2 and unb(d[2])[0] == "lam"}
    def pours(x):
        """流れか、流れを並べた括りを、名前の付いた関数へ渡す呼びか、流れの後ろに、名前の付いた関数か、その呼びのある並び `r~ (add z) 5` があるか"""
        def spread(a): u = unb(a); return u[:2] == ("post", "~") or u[0] == "seq" and isinstance(u[1], list) and any(unb(b)[:2] == ("post", "~") for b in u[1])
        def opens(a): u = unb(a); u = unb(u[1][0]) if u[0] == "seq" and isinstance(u[1], list) and u[1] else u; return u[0] == "id" and u[1] in fs
        if isinstance(x, tuple) and x and x[0] == "seq" and isinstance(x[1], list) and any(opens(a) and any(spread(b) for b in x[1][i + 1:]) or unb(a)[:2] == ("post", "~") and any(opens(b) for b in x[1][i + 1:]) for i, a in enumerate(x[1])): return True
        return any(pours(y) for y in x if isinstance(y, (tuple, list)))
    FLOWS[0] = S.STRICT_GATES and "('post', '~', " in repr(nodes) and pours(list(nodes))
    if not FLOWS[0]: return nodes
    r = Rows(nodes); info = r.info
    if DULL[0] and info.chars: return nodes                     # 文字の並びは文字列に繋がる。粗い見立てでは、文字の字面が 1 つでもあれば書き直さない
    KEEN[0] = KEEN[0] or info.chars; ink = Ink(nodes, info) if info.chars else None              # 文字の並びは文字列に繋がる。書き直した形は、後の段がまだ正しく読めないので、文字の来うる呼びは書き直さない
    def wet(z, loc): return ink is not None and ink.has(z, loc)
    ch = [False]; risk = []; defs, made, taken = [], {}, set(info.fns) | set(info.vals); void = ("block", ("id", "__")); gone, forks, turns = [frozenset()], [0], [0]      # gone: 今の枝では `!_` と分かっている式
    def flow(a): u = unb(a); return u[2] if u[:2] == ("post", "~") and len(u) == 3 else None
    def solid(z, loc):
        """関数でないか、口が開いたままかどうかが器の長さや `!_` で決まる呼び `g r` か(開いた関数は撒けない。G7)"""
        u = unb(z)
        return not info.mayfn(z, loc) or r.calls(u, loc) and not info.short(u, loc) and all(solid(a, loc) for a in u[1][1:]) and any(info.kind(a, loc) != "s" or info.level(a, loc) == 2 for a in u[1][1:])
    def plain(z, loc):
        """数か、数だけを並べた器と分かる式か"""
        return unb(z)[0] != "post" and info.kind(z, loc) in ("s", "l", "?", "f") and solid(z, loc) and info.even(z, loc) and not info.noisy(z) and not wet(z, loc)
    def bare(z): u = unb(z); return u if u[0] == "id" else ("block", u)      # 名前だけの括り `(r)` は、丸ごと 1 つの項になる(R24)
    def vacant(X, loc):
        """今の枝では空と分かっている項か。空の項だけを書き並べた器 `(r r)` と、空の器の残り `tl r` も"""
        u = unb(X)
        if repr(u) in gone[0] or u == ("id", "__"): return True
        if u[0] != "seq" or len(u) != 2 or not isinstance(u[1], list): return False
        return len(u[1]) == 2 and info.tails(unb(u[1][0])[1]) and vacant(u[1][1], loc) if r.calls(u, loc) else all(vacant(y if flow(y) is None else flow(y), loc) for y in u[1])
    def spread(X, loc):
        """器 X を撒いた項。書き並べた器 `(r z)~` は、項ごとに `r~ z`"""
        u = unb(X); return [("post", "~", bare(X))] if u[0] != "seq" or len(u) != 2 or not isinstance(u[1], list) or r.calls(u, loc) or info.mayfn(u, loc) else [y if info.kind(y, loc) == "s" else ("post", "~", bare(y)) for y in u[1]]
    def inside(c, on, go):
        """式 c が値(on)か `!_` の枝の中で go を読む"""
        if c is None or not r.dup(c): return go()
        k = repr(unb(c)); old = info.sure, gone[0]; u = unb(c); have, none = {k} if on else set(), set() if on else {k}
        while r.calls(u, loc_[0]) and len(u[1]) == 2 and flow(u[1][1]) is None:      # 実引数 1 つの呼び `tl r` が値なら、r は空でない
            g = unb(u[1][0])[1]; ps = info.fns[g][0]; x = u[1][1]; cuts = [repr(("cmp", [("norm", bare(x)), ("lit", j + 1)], ["="])) for j in range(len(ps[0][1]))] if info.tails(g) else []
            if len(ps) != 1 or optional(ps[0]) or ps[0][0] == "destr" and not ps[0][1]: break
            if not on:
                if len(cuts) == 1 and repr(unb(x)) in info.sure: have.add(cuts[0])      # `tl r`(`tl : [a ~q] ? q`)が空で r が空でなければ、r の要素は 1 つ
                break
            have.add(repr(unb(x))); none.update(cuts); u = unb(x)
        info.sure, gone[0] = info.sure | have, gone[0] | none
        try: return go()
        finally: info.sure, gone[0] = old
    def wants(f): return sum(not optional(q) for q in info.fns[f][0])      # 閉じるまでに要る、口に来る物の数
    loc_, after_, calm, shut_ = [{}], [None], [False], [frozenset()]      # loc_: 今読んでいる所の仮引数。shut_: 今の枝で、器の長さから、口が埋まっていると分かった呼び。after_: 並びの途中の呼び(drain)を読んでいる間、その関数。calm: 並びの後ろの項を全部飲んで残った関数が、消える所か
    def split(c, yes, no):
        """c が値の時と `!_` の時。今の枝で分かっていれば、その方だけ"""
        k = repr(unb(c))
        if k in info.sure or k in gone[0]: return yes() if k in info.sure else no()
        if not r.dup(c): raise GiveUp
        forks[0] += 1
        if forks[0] > FORKS: raise Refuse(TOO_MANY)
        def part(on, go):
            try: return inside(c, on, go)
            except Refuse as e:
                if str(e) == TOO_MANY: raise
                return e
            except GiveUp:
                if not after_[0]: raise
                return Refuse(MAY_OPEN % after_[0])
        vs = [part(True, yes), part(False, no)]; bad = [isinstance(v, Refuse) or halts(v) for v in vs]
        why_[0] = next((v for v in vs if isinstance(v, Refuse)), why_[0])
        if all(bad) or bad[0] and unb(c)[0] != "cmp": raise why_[0]
        if any(bad): vs[bad[1]] = halt(c, info.kind(vs[bad[0]], loc_[0]) == "s")      # 出せない読みになる長さの枝は、走らせる時に止める(空でない時に出せなければ、断る)
        return ("cases", [(c, vs[0]), (None, vs[1])], "nofall")
    why_ = [None]                                               # 枝を止める物にした断りの訳
    def halts(v):
        """必ず止まる呼びか"""
        u = unb(v); return u[0] == "seq" and isinstance(u[1], list) and unb(u[1][0])[0] == "id" and unb(u[1][0])[1] in HALTS
    def halted(v): u = unb(v); return any(halted(w) for _, w in u[1]) if forked(u) else halts(u)
    def halt(c, one):
        """必ず止まる呼び `_st1 (1 1 r)`。長さの確かめ(SURCHK)を 0 個にして、空でない器を渡す(1 つだけでは、数になる)。one: 答えが数か(隣の枝の種類に合わせる)"""
        if one not in made:
            n = 1
            while "_st%d" % n in taken: n += 1
            made[one] = nm = "_st%d" % n; taken.add(nm); ps = [("destr", ["_fh_"], "_ft_", {}, [])]; body = ("id", "_fh_") if one else ("seq", [("id", "_fh_"), ("post", "~", ("id", "_ft_"))])
            defs.append(("def", nm, ("lam", ps, body))); MADE.add(nm); HALTS.add(nm); info.fns[nm] = (ps, body); info.fnarg[nm] = set(); info.nums |= {nm}; info.rv[nm], info.rk[nm] = 0, "s" if one else "l"
        x = next(y for y in unb(c)[1:] for y in (y if isinstance(y, list) else [y]) if isinstance(y, tuple)) if unb(c)[0] == "cmp" else c
        return ("seq", [("id", made[one]), ("block", ("seq", [("lit", 1), ("lit", 1), bare(unb(x)[1] if unb(x)[0] == "norm" else x)]))])
    def over(u, go):
        """分けた枝 u のそれぞれの値を、go で直した枝"""
        (c, v), (_, w) = u[1]; return split(c, lambda: go(v), lambda: go(w))
    def forked(u): return u[0] == "cases" and u[2:] == ("nofall",) and len(u[1]) == 2 and u[1][0][0] is not None and u[1][1][0] is None and r.dup(u[1][0][0])
    def wrap(f, skip, how):
        """関数 f の前の口を数で埋める包み(skip: そのうち `!_` の来た口)
        - "w" 畳み込みの 1 歩
        - "l" 残る口に器の頭の要素を渡し、続く要素は答えの後ろに積む
        - "t" "l" と同じで、答えが `!_` になりうる。撒いた要素は書き並べた項なので、答えが消えて要素が 1 つだけ残れば、器でなくその数(`f : v ? v > 6 & v` の `f (5 9)~` は 9)
        - "j" 数 1 つと、後ろの項(1 つはある)を並べた答え(呼びの答えなので、長さの見えない器。R143)
        - "s" 畳み込みの全部(後の段が畳むのは答えの所だけなので、式の中に置く時と、途中の答えが `!_` になりうる `ku : [a] y ? y > 6 & a * 10 + y`)。続きは "v" """
        if (f, skip, how) not in made:
            n = 1
            while "_f%s%d" % (how, n) in taken: n += 1
            made[f, skip, how] = nm = "_f%s%d" % (how, n); taken.add(nm); ns = ["_fp%d_" % i for i, g in enumerate(skip) if not g]; it = iter(ns); call = [("id", f)] + [void if g else ("id", next(it)) for g in skip]
            ps, rest = [("name", p, None) for p in ns], [("destr", ["_fh_"], "_ft_", {}, [])]; one = ("block", ("seq", call + [("id", "_fh_")])); body = ("seq", [one, ("post", "~", ("id", "_ft_"))]); keep = [("id", p) for p in ns]
            if how == "w": ps, body = ps + [("name", p, None) for p in ("_fa_", "_fe_")], ("seq", call + [("id", "_fa_"), ("id", "_fe_")])
            elif how == "j": ps, body = [("name", "_fa_", None)] + rest, ("seq", [("id", "_fa_"), ("id", "_fh_"), ("post", "~", ("id", "_ft_"))])
            elif how == "s": ps, body = ps + rest, ("cases", [(("id", "_ft_"), ("seq", [wrap(f, skip, "v")] + keep + [("id", "_fh_"), ("id", "_ft_")])), (None, ("id", "_fh_"))], "nofall")
            elif how == "v":
                box = info.rv.get(f, 2) < 2 and any(q[0] != "name" for q in info.fns[f][0])      # 括りの口へ渡す数は、器の置き場を取る。輪の外の関数で
                step = ("seq", ([wrap(f, skip, "w")] + keep if box else call) + [("id", "_fa_"), ("id", "_fh_")])
                ps, body = ps + [("destr", ["_fa_"], None, {}, [])] + rest, ("cases", [(("id", "_ft_"), ("seq", [("id", nm)] + keep + [("block", step), ("id", "_ft_")])), (None, step)], "nofall")
            else:
                ps = ps + rest
                if how == "t": body = ("cases", [(("cmp", [("norm", ("id", "_ft_")), ("lit", 1)], ["="]), ("seq", [one, ("block", ("bin", "'", ("id", "_ft_"), ("lit", 0)))])), (None, body)], "nofall")
            defs.append(("def", nm, ("lam", ps, body))); MADE.add(nm); info.rv[nm], info.rk[nm] = 0, "s"; info.fns[nm] = (ps, body); info.fnarg[nm] = set(); info.nums |= {nm}; info.notes.pop(("locs", nm), None)
            for _ in range(3): info.rv[nm], info.rk[nm] = info.level(body, info.locs(nm)), info.kind(body, info.locs(nm))
            if info.numb is not None: info.numb.ins.add(nm); info.numb.outs.add(nm)
        return ("id", made[f, skip, how])
    def items(X, loc):
        """要素の数が決まった流れの要素。決まらなければ None"""
        u, c = unb(X), info.count(X, loc)
        if c is None or c > 16: return None
        if u[0] == "seq" and len(u) == 2 and len(u[1]) == c and not r.calls(u, loc) and all(info.kind(y, loc) == "s" for y in u[1]): return list(u[1])
        return info.elems(X, loc) or (None if not r.dup(X) else [("block", ("bin", "'", bare(X), ("lit", j)), "inrange") for j in range(c)])
    def thins(a, loc):
        """口が埋まるかが、数の実引数が `!_` かどうかで決まる所のある呼びか"""
        u = unb(a)
        return not r.calls(u, loc) or any(info.kind(b, loc) == "s" and info.level(b, loc) == 2 or info.mayfn(b, loc) and thins(b, loc) for b in u[1][1:])
    def drown(z, loc):
        """呼び z が、長さの見えない器を決まった口 2 つ以上へ配って、丸ごと `!_` になるか(R143)。"無": なる、"不": 走らせる時に決まる、None: ならない"""
        u = unb(z); lo = hi = 0                                 # 埋まっている口の数の幅
        if not r.calls(u, loc): return None
        g = unb(u[1][0])[1]; ps, far = info.fns[g][0], info.reach(g)
        for b in u[1][1:]:
            if far - lo < 2: return None
            X = flow(b); w = drown(b, loc) if X is None else None; Y = b if X is None else X; there = info.level(Y, loc) < 2 and w is None
            if w == "不": return w
            if X is None and w is None and info.kind(b, loc) != "s" and r.hid(b):
                return "無" if there and far - hi >= 2 and ((info.count(b, loc) or 0) >= 2 or r.calls(unb(b), loc) and info.tails(unb(unb(b)[1][0])[1])) else "不"
            lo += there or ps[lo][0] == "destr" or optional(ps[lo]); hi += 1 if info.kind(Y, loc) == "s" else info.count(Y, loc) or far
        return None
    def alone(u, loc):
        """値の口だけの関数へ器 1 つと数を渡した呼び `add r 5`: 器の長さが k なら数 1 つ、長ければ長さの見えない器。(器, k, その数を答える呼び `add (r ' 0) 5`) か、違えば None"""
        if not r.calls(u, loc): return None
        g = unb(u[1][0])[1]; qs, as_ = info.fns[g][0], u[1][1:]; box = [i for i, b in enumerate(as_) if info.kind(b, loc) != "s"]
        if not all(q[0] == "name" and not optional(q) for q in qs) or info.rk.get(g) != "s" or info.rv.get(g, 2) == 2 or len(box) != 1 or any(flow(b) is not None or info.mayfn(b, loc) or i != box[0] and info.level(b, loc) == 2 for i, b in enumerate(as_)): return None
        i = box[0]; k = len(qs) - len(as_) + 1
        if k < 1 or info.kind(as_[i], loc) != "l" or not r.dup(as_[i]) or not plain(as_[i], loc) or r.hid(as_[i]) and len(qs) - i > 1: return None
        return as_[i], k, ("block", ("seq", [u[1][0]] + as_[:i] + [("block", ("bin", "'", bare(as_[i]), ("lit", j)), "inrange") for j in range(k)] + as_[i + 1:]))
    def pour(x, loc, place, arg, after=None):
        """after: 並びの項の呼び x の、後ろの項(drain)。place: True 答えがそのまま返る所・"項" 演算の項・"辺" `,` の辺(どれも、残った関数は `!_`)・False ほか。arg: 長さの見えない器が来ると丸ごと `!_` になる実引数か(R143。呼びの答えの器は見えない器なので、書き並べた形には直せない)"""
        loc_[0] = loc; f = unb(x[1][0]); ps = info.fns[f[1]][0]; n = len(ps); last = ps[-1]; far = info.reach(f[1]); thin = last[0] == "name" and info.rv.get(f[1], 2) == 2; full = n if optional(last) or thin else n - 1      # thin: 答えが `!_` になりうる。full: 前から埋めれば、流れの読みがもう変わらない口の数
        def doubt():
            """流れの前に、関数か、口が開いたまま残りうる呼びがあって、合成になるか、並びに残るかが、走らせる時に決まるか"""
            ys = x[1][1:]; ys = ys[:max((i for i, a in enumerate(ys) if flow(a) is not None), default=0)]
            return any(flow(a) is None and info.mayfn(a, loc) and (not isfn(a, loc) or any(flow(b) is not None or info.kind(b, loc) != "s" or info.level(b, loc) == 2 for b in ys[:i])) for i, a in enumerate(ys))
        if any(q[0] not in ("name", "destr") or q[0] == "destr" and any(q[3:5]) for q in ps) or not all(plain(flow(a), loc) for a in x[1][1:] + (after or []) if flow(a) is not None) or wet(x, loc) or wet(after or [], loc):
            if doubt(): risk.append(f[1]); raise Refuse(MAY_OPEN % f[1])      # 直せないなら断る
            return x
        old, seen_ = after_[0], len(risk)
        easy = all(q[0] == "name" and not optional(q) for q in ps); vague = info.rv.get(f[1], 2) == 2
        def level(X): return 2 if info.kind(X, loc) == "f" else info.level(X, loc)      # 項の数が口より少ない呼び `bt r r` は、器の長さで口が埋まるかが決まる
        if vague and place is not True and any(info.kind(flow(a), loc) != "s" and info.count(flow(a), loc) is None for a in x[1][1:] if flow(a) is not None): risk.append(f[1])      # 式の中の、答えが `!_` になりうる呼び: 流れの無い呼びなら、並びを読む段が枝に分ける
        if place == "項" and sum(level(a if flow(a) is None else flow(a)) < 2 and not info.mayfn(a, loc) for a in x[1][1:]) < sum(not optional(q) for q in ps): risk.append(f[1])      # 演算の項で、口が開いたまま残りうる呼び `(bl 5 r~) + 1`: 残った関数は `!_`(R76)。`,` の辺は、後の段が自分で断る
        def stuck(why):
            """後の段が違う答えを出しうるのに、ここでも直せない形"""
            risk.append(f[1]); raise Refuse(why)
        def call(h, kept, rest):
            """撒いた物を器のまま並べた呼び。最後の括りの口へは、口の数より後ろの項を 1 つの並びにまとめて渡す(sign_asm.rest_args と同じ)"""
            ys = [h] + [a for a, _ in kept] + [a if flow(a) is None else bare(flow(a)) for a in rest if flow(a) is None or not easy or not vacant(flow(a), loc)]; qs = info.fns[h[1]][0] if h[0] == "id" and h[1] in info.fns and h[1] not in loc else ()
            if qs and qs[-1][0] == "destr" and len(ys) > len(qs) + 1:
                if any(info.mayfn(y, loc) for y in ys[len(qs):]): stuck(MAY_OPEN % f[1])      # 並びにまとめると、残った関数が後ろの項を取る
                ys[len(qs):] = [("block", ("seq", ys[len(qs):]))]
            return ("seq", ys) if len(ys) > 1 else h
        def line(y, rest):
            """y の後ろに項 rest を積んだ並び。流れは並びに積む項だが、残りうる関数の後ろなら、その関数が受ける(drain)"""
            i = next((i for i, b in enumerate(rest) if flow(b) is None and info.mayfn(b, loc)), len(rest)); keep = place is True and i == len(rest)      # keep: 答えの所の並びは、撒いたままの方が後の段で読める
            ys = [y] + [c for b in rest[:i] if flow(b) is None or not vacant(flow(b), loc) for c in ([b] if flow(b) is None else spread(flow(b), loc) if keep else [bare(flow(b))])]
            return drain(("seq", ys + rest[i:]), loc, False, False, len(ys)) if any(flow(b) is not None for b in rest[i:]) else ("seq", ys + rest[i:]) if rest else y
        def tail(y, more):
            """答え y の後ろに、流れの後の項 more を積んだ並び"""
            if arg and more: stuck(ROW_ARG % f[1])
            return line(("block", y) if y[0] in ("seq", "cases") else y, more)
        def either(X, yes, no):
            """器 X が空でない時と空の時。書き並べた器 `(r z)` は、項のどれかがあれば空でない"""
            u = unb(X); its = {repr(unb(y)): y for y in u[1]} if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and not r.calls(u, loc) and not info.mayfn(u[1][0], loc) else {repr(u): X}
            def nest(ys): return no() if not ys else yes() if level(ys[0]) < 2 else split(ys[0], yes, lambda: nest(ys[1:]))
            return nest(list(its.values()))
        def certain(kept, build):
            """括りの口・既定値の口に来た、`!_` になりうる数を、値の時と `!_` の時に分ける"""
            i = next((i for i, (_, m) in enumerate(kept) if m), None)
            if i is None: return build(kept)
            def put(v): return lambda: certain(kept[:i] + [(v, False)] + kept[i + 1:], build)
            return split(kept[i][0], put(kept[i][0]), put(void))
        def go(kept, p, todo, nums=True):
            """前の p 個の口を kept が埋めた後の、todo の読み。kept: (実引数, 口に来た `!_` でありうるか) の並び。nums: kept は数だけか"""
            cut = todo.index(END) if END in todo else None
            def unsure(a):
                """口が開いたままかが、器の長さで決まる実引数 `(g r)`・`(ca r)` を、口が埋まる長さの時に読む。埋まらなければ関数で、合成になる"""
                u = unb(a); as_ = u[1][1:] if r.calls(u, loc) else []
                def no(): stuck(MAY_OPEN % f[1])
                def closed(): shut_[0], old = shut_[0] | {repr(u)}, shut_[0]; y = go(kept, p, todo, nums); shut_[0] = old; return y
                b = next((b for b in as_ if flow(b) is None and info.level(b, loc) == 2 and not info.mayfn(b, loc) and r.dup(b) and repr(unb(b)) not in gone[0]), None)
                if b is not None: risk.append(f[1]); return either(b, lambda: go(kept, p, todo, nums), no)
                bs = [b for b in as_ if flow(b) is not None or info.mayfn(b, loc) or info.kind(b, loc) != "s" or info.level(b, loc) == 2]; m = as_ and wants(unb(u[1][0])[1]) - len(as_) + 1
                if len(bs) != 1 or m < 2 or flow(bs[0]) is not None or info.mayfn(bs[0], loc) or info.kind(bs[0], loc) != "l" or not r.dup(bs[0]) or not info.even(bs[0], loc): no()
                def nest(i): return closed() if i == m else split(("cmp", [("norm", bare(bs[0])), ("lit", i)], ["="]), no, lambda: nest(i + 1))
                risk.append(f[1]); return nest(1)
            if cut is not None:
                here = call(f, kept, todo[:cut])
                if p >= n or not info.mayfn(here, loc): return line(("block", here), todo[cut + 1:])      # 口が埋まった呼び: 後ろの流れは、並びに積む項
                if not cut:                                      # 口の開いたままの関数は、後ろの項を取る
                    if FLOWN[0] == "止": raise Refuse(MAY_OPEN % f[1])
                    return go(kept, p, todo[1:], nums)
            elif not any(flow(a) is not None for a in todo): return call(f, kept, todo)
            if cut is None and p >= full:
                last_ = max(i for i, a in enumerate(todo) if flow(a) is not None)
                for a in todo[:last_]:                           # 流れの前に関数が立てば合成で、残る口の数が変わる `g add vs~`
                    if flow(a) is None and info.mayfn(a, loc):
                        if isfn(a, loc) and a is todo[0] and not any(flow(b) is None and info.mayfn(b, loc) for b in todo[1:]) and not (last[0] == "destr" and any(optional(q) for q in info.fns[unb(a)[1] if unb(a)[0] == "id" else unb(unb(a)[1][0])[1]][0])): raise GiveUp      # 最後の括りの口に来た、既定値の口のある関数 `db (fd) z~` は、後の段が読み違える
                        if isfn(a, loc): stuck(MAY_OPEN % f[1])      # 前の項で口が埋まれば、合成ではなく、並びに残った関数 `nl 5 r (add z) z~`
                        if thins(a, loc): stuck(MAY_OPEN % f[1])
                        if repr(unb(a)) not in shut_[0]: return unsure(a)
                if not nums and any(optional(q) for q in ps): raise GiveUp
                return call(f, kept, todo)
            a, more, q = todo[0], todo[1:], ps[p]; hold = q[0] == "destr" or optional(q); X = flow(a); none = [(void, False)] if hold else []
            def skip(): return go(kept + none, p + hold, more, nums)
            w = drown(a if X is None else X, loc)
            if w is not None and not (X is None and alone(unb(a), loc)):      # 呼びの答えが `!_` なら、口には何も来ない
                risk.append(f[1])
                if w == "無": return skip()
                stuck(HID_FLOW % f[1])
            if X is not None:
                if vacant(X, loc): return skip()
                if arg and more and (n - p == 2 or level(X) == 2): risk.append(f[1])      # X が空かどうかで、答えが数か器か関数かが変わる。畳んだ答えと後ろの項を並べた物は、長さの見えない器
                es = None if info.kind(X, loc) == "s" else items(X, loc)
                if n - p == 1 and thin and info.kind(X, loc) != "s" and not (es and len(es) == 1):
                    if not any(flow(b) is None and info.least(b, loc) for b in more): risk.append(f[1])
                    if es: return call(f, kept + [(e, False) for e in es], more)
                if n - p == 2 and vague and info.kind(X, loc) != "s" and not (es and len(es) < 3) and (more or not place or ps[p][0] == "destr" or optional(ps[p]) or optional(last)): risk.append(f[1])
                if n - p == 2 and more and info.kind(X, loc) != "s" and any(q[0] == "destr" or optional(q) for q in (ps[p], last)): risk.append(f[1])      # 括りの口・既定値の口のある関数の畳み込みの後ろの項 `ca r~ (kk (tl r))`: 後の段は、流れを項 1 つと読む
                if n - p == 2 and vague and es and info.rk.get(f[1]) == "s":
                    y = es[0]
                    for e in es[1:]: y = ("block", call(f, kept + [(y, False), (e, False)], []))
                    return tail(unb(y), more)
                if n - p > 2: raise Refuse("G19: 撒いた並び `x~` を受ける %s の残りの口が、3 つ以上になりえます(R51)。要素を書き並べるか、括りの関数の最後の口で受けてください" % f[1])
                one = info.kind(X, loc) == "s"
                def yes():
                    def close(y):
                        """式の中に置いた、畳んだ答え y と後ろの項。口が 2 つ以上残りうる所の実引数なら、後ろの項が 1 つでもあれば長さの見えない器で、全部消えれば数"""
                        if not more: return None
                        if not arg: return line(("block", unb(y)) if unb(y)[0] != "id" else y, more)
                        ys = [b if flow(b) is None else flow(b) for b in more]
                        if any(info.mayfn(b, loc) for b in ys): stuck(MAY_OPEN % f[1])
                        def nest(i): return unb(y) if i == len(ys) else row() if info.level(ys[i], loc) < 2 else either(ys[i], row, lambda: nest(i + 1))
                        def row(): return call(wrap(f[1], (), "j"), [(bare(y), False)], more)
                        return row() if any(info.level(b, loc) < 2 for b in ys) else nest(0)
                    if one and n - p == 2: return close(X) or bare(X)      # 要素が 1 つの流れ
                    if one: return go(kept + [(bare(X), False)], n, more, nums)
                    if not nums or n - p == 2 and info.rk.get(f[1]) != "s" and not (easy and place): raise GiveUp      # 答えが器の関数の畳み込み: 途中の答えが 1 つの項で、全体の答えは、要素が 1 つの時だけ数
                    shuts = vague and (ps[p][0] == "destr" or optional(ps[p]) or optional(last)); how = ("s" if shuts else "w") if n - p == 2 else "t" if thin else "l"      # shuts: 途中の答えが `!_` でも、口は閉じる
                    if how == "w" and vague and (more or not place): stuck(OPEN_FOLD % f[1])
                    if how == "w" and any(flow(b) is None and info.mayfn(b, loc) and not isfn(b, loc) for b in more): risk.append(f[1])      # 畳み込みの後ろの、口の残りうる項 `n2 r~ (add 2 (3 < 2)) 7`: 後の段は、後ろの項を渡さない
                    join = how == "l" or how == "t" and all(flow(b) is None and info.kind(b, loc) == "s" and not info.mayfn(b, loc) for b in more)      # 後ろの項も包みが受ける。答えが消えて、後ろの器 1 つだけが残りうる時は、受けない(要素が 1 つでも器)
                    def pack(kp):
                        ks, fold = [z for z in kp if z[0] is not void], how == "w"; direct = fold and place is True and all(flow(b) is None and info.kind(b, loc) == "s" and not info.mayfn(b, loc) for b in more)      # 後の段が畳むのは、答えの所の、後ろに器も、口の残りうる `(add 2 (3 < 2))` も無い物だけ
                        h = f if direct and easy else wrap(f[1], tuple(b is void for b, _ in kp), "s" if fold and not direct else how)
                        if direct: return call(h, ks + [(("post", "~", bare(X)), False)], more)
                        if not fold: return call(h, ks + [(bare(X), False)], more) if join else tail(call(h, ks + [(bare(X), False)], []), more)
                        y = call(h, ks + [(bare(X), False)], []); return close(y) or y
                    return certain(kept, pack)
                if level(X) < 2 or place and not one and not more and isfn(call(f, kept + none, []), loc): return yes()      # 答えの所では、X が空なら、口が開いたままの関数で `!_`。畳み込みも包みも、空の器には `!_` を答える
                return either(X, yes, skip)
            def sunk():
                """長さの見えない器を口 2 つ以上へ配る呼びは、丸ごと `!_`(R143)"""
                if any(b is not END and flow(b) is None and info.mayfn(b, loc) for b in (more if cut is None or cut == 1 and len(kept) + 1 < n else more[:cut - 1])): stuck(HID_FLOW % f[1])      # 飲まれる項の中の関数は、飲まれずに残る
                if cut == 1 and len(kept) + 1 < n and calm[0] and not any(info.noisy(b) for b in more[cut:]): return ("id", "__")      # 書いた項で口が埋まらない `1 (add (tl r)) z~ 4` は、並びの後ろの項も全部飲む
                if (not place or cut is not None) and len(kept) + 1 + sum(map(sized, more if cut is None else more[:cut - 1])) < n: stuck(HID_FLOW % f[1])      # 口が埋まらなければ、並びの後ろの項も飲む
                return ("id", "__") if cut is None else line(void, more[cut:])
            def sized(b):
                """項 b の、必ずある要素の数(今の枝で分かるだけ)"""
                X = b if flow(b) is None else flow(b); j = 1
                if level(X) == 2: return 0
                if flow(b) is None or info.kind(X, loc) == "s": return 1
                if info.count(X, loc) is not None: return info.count(X, loc)
                while repr(("cmp", [("norm", bare(X)), ("lit", j)], ["="])) in gone[0]: j += 1
                return j
            if far - p >= 2 and r.hid(a) and not isfn(a, loc):       # 長さの見えない器(R143)の後ろの流れ
                risk.append(f[1]); fit = alone(unb(a), loc)
                if fit is not None:
                    box, k, one = fit; at = bare(box)
                    def many(i): return split(("cmp", [("norm", at), ("lit", i)], ["="]), lambda: go(kept + [(one, False)], p + 1, more, nums) if i == k else stuck(MAY_OPEN % f[1]), sunk if i == k else lambda: many(i + 1))
                    return many(1) if info.level(box, loc) < 2 else either(box, lambda: many(1), lambda: stuck(MAY_OPEN % f[1]))
            if isfn(a, loc) and takes(a, loc):                       # 関数を渡した合成 `ca (ca) r~`: 空の流れは、中の関数の値の口に着いて消える
                while more and flow(more[0]) is not None and vacant(flow(more[0]), loc): more = more[1:]
                if not any(flow(b) is not None for b in more): return call(f, kept, [a] + more)
            filled = repr(unb(a)) in shut_[0]
            if info.mayfn(a, loc) and not filled and not isfn(a, loc) and unb(a)[0] == "seq":      # 口が開いたままかが、器や数が空かどうかで決まる実引数 `(g r)`
                return unsure(a)
            if info.mayfn(a, loc) and not filled or unb(a)[0] in ("lift", "lift1", "hole", "sec", "lam", "addr", "struct"): raise GiveUp
            if vacant(a, loc): return skip()
            kind, lev, u = info.kind(a, loc), info.level(a, loc), unb(a)
            if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and not r.calls(u, loc) and not optional(q) and all(q[0] == "name" and not optional(q) or q is last for q in ps[p:]) \
                    and (last[0] == "name" and not optional(last) or all(info.level(b, loc) < 2 and (last[0] == "destr" or info.kind(b, loc) == "s") for b in u[1])) and all(info.kind(b, loc) in ("s", "l") and unb(b)[0] != "post" and not info.mayfn(b, loc) and not r.hid(b) for b in u[1]):
                return go(kept, p, list(u[1]) + more, nums)          # 書き並べた器 `(r 5)` は、値の口では、項を 1 つずつ渡すのと同じ(括りの口と既定値の口は、空の項でも席を取る。既定値の口に来た器は、丸ごと入る)
            if kind == "s":
                if hold or lev < 2: return go(kept + [(a, lev == 2)], p + 1, more, nums)
                return split(a, lambda: go(kept + [(a, False)], p + 1, more, nums), skip)
            need, c = (full if cut is None else n) - p, info.count(a, loc)
            if optional(q) or kind != "l" and not (kind == "?" and need == 1 and lev < 2 and far - p < 2) or not info.even(a, loc): raise GiveUp      # 数か器かが走らせる時に決まる物も、要る口が 1 つなら、どちらでも埋まる
            def whole(): return go(kept + [(a, False)], p + need, more, False)      # 要素が、流れの読みを決めるだけある
            def some(i): return go(kept + [(("block", ("bin", "'", bare(a), ("lit", j)), "inrange"), False) for j in range(i)], p + i, more, nums)
            def least(i): return whole() if i >= need else split(("cmp", [("norm", bare(a)), ("lit", i)], ["="]), lambda: some(i), lambda: least(i + 1))
            if hold and need == 1: return whole()                    # 空の器でも席を取る
            if need > 1 and far - p >= 2 and r.hid(a):               # 長さの見えない器を口 2 つ以上へ配る呼びは、丸ごと `!_`(R143)
                if not (r.calls(unb(a), loc) and info.tails(unb(unb(a)[1][0])[1]) or c is not None and c >= 2): stuck(HID_FLOW % f[1])
                return sunk() if lev < 2 else either(a, sunk, skip)
            if c is not None and c < need:
                if not r.dup(a): raise GiveUp
                return some(c) if c else skip()
            def yes(): return whole() if c is not None else least(1)
            return yes() if lev < 2 else either(a, yes, skip)
        after_[0] = after and f[1]
        try: y = go([], 0, list(x[1][1:]) + ([END] + after if after else []))
        except GiveUp:
            if after: stuck(MAY_OPEN % f[1])
            if arg and any(flow(a) is not None and info.kind(flow(a), loc) != "s" and info.count(flow(a), loc) is None for a in x[1][1:]): stuck(NUM_OR_BOX % f[1])
            ys = x[1][1:]; tail_ = easy and (place is not True or flow(ys[-1]) is None)      # tail_: 合成 `g (add z) (tl r)~` の、空の流れの後ろに、残った関数が取る項がある `1 (g (add z) (tl r)~) 9`
            if len(risk) > seen_ or doubt() or gone[0] or any(flow(a) is None and drown(a, loc) is not None or tail_ and flow(a) is not None and info.kind(flow(a), loc) != "s" and level(flow(a)) == 2 and any(flow(b) is None and info.mayfn(b, loc) for b in ys[:i]) for i, a in enumerate(ys)): stuck((HID_FLOW if any(flow(a) is None and info.kind(a, loc) != "s" and r.hid(a) for a in x[1][1:]) else MAY_OPEN) % f[1])
            return x
        finally: after_[0] = old
        ch[0] = True; return y
    def rows(x, loc, place):
        """器を撒いた並びを実引数に持つ呼び `nl (f z) (5 r~)` の並びを、撒かない `(5 r)` に(並びの中では同じ要素)。どの項がどの口に来るかが決まっていれば、後の段が撒いたまま読む"""
        f = unb(x[1][0])[1]
        def spread(a): u = unb(a); return u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and not r.calls(u, loc) and any(flow(b) is not None for b in u[1]) and all(plain(b if flow(b) is None else flow(b), loc) for b in u[1])
        if not any(spread(a) for a in x[1][1:]) or FLOWN[0] != "全部" and not any(flow(a) is not None for a in x[1][1:]) and all(spread(a) or info.kind(a, loc) == "s" and info.level(a, loc) < 2 for a in x[1][1:]) and (place or info.rv.get(f, 2) < 2): return x
        if not all(flow(a) is not None or spread(a) or info.kind(a, loc) == "s" and info.level(a, loc) < 2 for a in x[1][1:]) or not place and info.rv.get(f, 2) == 2: risk.append(f)
        ch[0] = True
        return ("seq", [x[1][0]] + [a if not spread(a) else ("block", ("seq", [b if flow(b) is None else bare(flow(b)) for b in unb(a)[1]])) for a in x[1][1:]])
    def shed(z, loc):
        """今の枝で空の項は消える: 並び `r (ca)` は、r が空なら ca だけ"""
        u = unb(z)
        if u[0] != "seq" or len(u) != 2 or not isinstance(u[1], list) or r.calls(u, loc): return z
        left = [y for y in u[1] if repr(unb(y if flow(y) is None else flow(y))) not in gone[0]]; return z if len(left) != 1 else left[0] if flow(left[0]) is None else flow(left[0])
    def loose(z, loc):
        """分けた枝に、口の開いたままの関数が残りうるか"""
        u = unb(shed(z, loc))
        if u[0] == "cases": return forked(u) and (inside(u[1][0][0], True, lambda: loose(u[1][0][1], loc)) or inside(u[1][0][0], False, lambda: loose(u[1][1][1], loc)))
        return u[0] == "id" and u[1] in info.fns and u[1] not in loc or u[0] == "seq" and info.mayfn(u, loc)
    def lacks(z, loc):
        """口の開いたままの関数 z が、あと幾つの数を要るか(0 なら閉じている)。決められなければ 0。関数を渡した合成 `add 1 (fd) 9` は、`add 1` の答えを fd に渡す(`fd (add 1 9)`)。
        既定値の口だけが開いた適用は、評価する所で埋まって値になる(R107)。器は口を幾つも埋めうるので、決めない"""
        u = unb(z)
        if u[0] == "id": return wants(u[1]) if u[1] in info.fns and u[1] not in loc else 0
        if not r.calls(u, loc): return 0
        n = wants(unb(u[1][0])[1]); flat = all(q[0] == "name" and not optional(q) for q in info.fns[unb(u[1][0])[1]][0])
        for a in u[1][1:]:
            if n <= 0: return 0                                  # 口は埋まっている: 後ろの関数 `kb 5 7 (add)` は、余って消える
            if flat and repr(unb(a)) in gone[0]: continue        # 今の枝で空の実引数は、値の口では消える
            k = lacks(a, loc)
            if not k and (info.kind(a, loc) != "s" or info.mayfn(a, loc)): return 0
            n += k - 1
        return max(n, 0)
    def takes(z, loc):
        """口の開いたままの関数 z の、次に埋まる口が、既定値の無い値の口か"""
        u = unb(z)
        if u[0] == "id": q = info.fns[u[1]][0][0]; return q[0] == "name" and not optional(q)
        return all(q[0] == "name" and not optional(q) for q in info.fns[unb(u[1][0])[1]][0])
    def isfn(z, loc):
        """評価する所に残れば `!_` になる(R125)、口の開いたままの関数か"""
        return lacks(z, loc) > 0
    def shut(z, loc):
        """分けた枝のうち、答えの所・条件に残った関数を `!_` に置いた物(R125)。分けていない式は、書いた関数 `w : add 5` かもしれないので触らない"""
        def leaf(v): return over(unb(v), leaf) if forked(unb(v)) else ("id", "__") if isfn(v, loc) else v
        return over(unb(z), leaf) if forked(unb(z)) else z
    def fan(x, loc, place=False, arg=False):
        """器が空の時に口の開いた関数が残る枝を持つ項 `1 (ca r~) 9` は、式ごと枝に分ける(残った関数は、後ろの項を取る)。枝ごとに数か器かが違う並びの項も"""
        loc_[0] = loc; ys = x[1] if x[0] in ("seq", "prod", "cmp") and isinstance(x[1], list) else list(x[2:4]) if x[0] == "bin" and len(x) == 4 else [x[1]] if x[0] in ("neg", "abs", "norm", "input", "lift") and len(x) == 2 else []
        i = next((i for i, y in enumerate(ys) if isinstance(y, tuple) and (forked(unb(y)) and (x[0] in ("seq", "prod") and info.kind(y, loc) != "s" or loose(y, loc) or halted(y) or info.level(y, loc) == 2 and r.calls(x, loc) and any(flow(z) is not None for z in ys)) or flow(y) is not None and forked(unb(flow(y))))), None)
        if i is not None and x[0] in ("seq", "prod") and wet(ys, loc): raise Refuse("文字を並べた並びの項に、実行で長さの決まる流れ `f xs~` の答えを置く形は、まだ出せません(R51)")
        if i is None:
            if not r.calls(x, loc): return drain(x, loc, place, arg) if not wet(x, loc) else x
            x = rows(x, loc, place); return pour(x, loc, place, arg) if any(flow(a) is not None for a in x[1][1:]) else x
        def put(v):
            if forked(unb(v)): return over(unb(v), put)
            v = shed(v, loc)
            if halts(v): return unb(v)                               # 項が止まれば、式ごと止まる(後の段が、使わない項として落とさないように)
            if x[0] != "seq" and isfn(v, loc):                       # 演算の項に残った関数は `!_`(R76)
                if x[0] == "norm" or x[:2] == ("bin", "&"): return ("id", "__")
                v = ("id", "__")
            after = ys[i + 1:]; u = unb(v)
            if x[0] == "seq" and not r.calls(x, loc) and flow(ys[i]) is None and (isfn(v, loc) or r.calls(u, loc) and info.fills(u, loc)) and not (u[0] == "seq" and any(info.mayfn(a, loc) for a in u[1][1:])):      # 合成 `(bq 5 _ (g)) 9` は、書いた順に当てるので、後の段に任せる。並びに残った関数は、後ろの数を取る `1 (fd) 9` → `1 (fd 9)`
                if any(info.mayfn(y, loc) for y in ys[:i]): raise Refuse(MAY_OPEN % unb(u[1][0] if u[0] == "seq" else u)[1])      # `[+] (fd r~) 5` の `5` は `[+]` の実引数
                u = list(u[1]) if u[0] == "seq" else [u]; qs = info.fns[unb(u[0])[1]][0]
                while after and (len(u) <= len(qs) or qs[-1][0] == "destr") and info.kind(after[0], loc) == "s" and info.level(after[0], loc) < 2 and not info.mayfn(after[0], loc) and unb(after[0])[0] != "post": u.append(after[0]); after = after[1:]
                if qs[-1][0] == "destr" and len(u) > len(qs) + 1: u[len(qs):] = [("block", ("seq", u[len(qs):]))]
                if not after and all(optional(q) for q in qs[len(u) - 1:]) and all(info.kind(a, loc) == "s" and flow(a) is None for a in u[1:]):      # 並びの終わりでは、開いた既定値の口は埋まる(R107)。器の実引数は、口を幾つ埋めるかが長さで決まる
                    front = [y if flow(y) is None else flow(y) for y in ys[:i]]
                    if place or any(info.level(y, loc) < 2 and not info.mayfn(y, loc) for y in front): u += [void] * (len(qs) + 1 - len(u))
                    elif not all(vacant(y, loc) for y in front): raise Refuse(MAY_OPEN % unb(u[0])[1])      # 前の項が全部消えれば、括りの中はこの関数だけ。開いた口は、括りの外の項を取る `1 (r~ (ft 5) r~) 9`
                v = ("seq", u) if len(u) > 1 else u[0]
            v = v if v[0] == "block" else ("block", v); zs = ys[:i] + [("post", "~", v) if flow(ys[i]) is not None else v] + after
            return fan((x[0], zs) + tuple(x[2:]) if x[0] in ("seq", "prod", "cmp") else x[:2] + tuple(zs) if x[0] == "bin" else (x[0], zs[0]), loc, place, arg)
        return over(unb(ys[i] if flow(ys[i]) is None else flow(ys[i])), put)
    def drain(x, loc, place, arg, start=0):
        """並びの途中の、口が開いたまま残りうる呼び `(add r)` の後ろの流れ `1 (add r) xs~`。開いた関数は後ろの項を取るので `1 (add r xs~)` と同じで、閉じていれば、流れは並びに積む項。
        開いている口が多くても 1 つなら、流れは書き並べた要素と同じ(既定値の口だけは、頭の要素しか受けない)"""
        if x[0] != "seq" or len(x) != 2 or not isinstance(x[1], list): return x
        lead = False; k = next((i for i, y in enumerate(x[1]) if flow(y) is None and info.mayfn(y, loc)), 0); its = [flow(y) for y in x[1][:k] if flow(y) is not None]
        if its:                                                  # 関数より前の流れ `r~ (bp (f z)) 5` は、並びに積む項: 撒かない `r (bp (f z)) 5` と同じ。撒いたままでは、後の段が、残った関数に後ろの項を渡さなかったり、閉じた呼び `r~ (ba r (f z))` を落としたりする
            u = unb(x[1][k])
            ok = all(plain(z, loc) for z in its); h, as_ = (u, []) if u[0] == "id" else (unb(u[1][0]), u[1][1:]) if r.calls(u, loc) else (("",), [])
            next_ = [b for b in x[1][k + 1:] if flow(b) is None]; lone = not place and not any(info.level(b if flow(b) is None else flow(b), loc) < 2 and not info.mayfn(b, loc) for b in x[1][:k])      # lone: 前の項が全部消えれば、残った関数が、括りの外の項を取る `1 (r~ (add z)) 9`
            name = h[0] == "id" and h[1] in info.fns and (lone or place == "項" or any(info.level(a, loc) == 2 for a in as_) or next_ and any(q[0] != "name" or optional(q) for q in info.fns[h[1]][0])
                                                         or any(info.kind(b, loc) != "s" or info.level(b, loc) == 2 or info.mayfn(b, loc) for b in next_)) and h[1]      # 値の口だけの関数の後ろに数が続く `r~ (add z) 5` は、後の段が読める
            if name: risk.append(name)
            if name and FLOWN[0] and not ok: raise Refuse(MAY_OPEN % name)      # 直せないなら断る
            if FLOWN[0] and ok: DRAIN[0] = lead = True; ch[0] = True; x = ("seq", [b if flow(b) is None or i > k else bare(flow(b)) for i, b in enumerate(x[1])])
        for j, y in enumerate(x[1][:-1]):
            if j < start or flow(y) is not None or not info.mayfn(y, loc): continue      # start: 前の項は、閉じていると分かっている
            u, after = unb(y), x[1][j + 1:]; h, as_ = (u, []) if u[0] == "id" else (unb(u[1][0]), list(u[1][1:])) if r.calls(u, loc) else (("",), [])
            if h[0] != "id" or h[1] not in info.fns or h[1] in loc or not (lead and FLOWN[0] == "止") and not any(flow(b) is not None for b in after) or any(flow(a) is not None or isfn(a, loc) for a in as_): return x      # 関数を渡した合成 `(inc add) xs~` は、後ろの関数の口も数える
            ps, seats = info.fns[h[1]][0], 0; its = [b for b in after if flow(b) is not None]
            if not all(plain(flow(b), loc) for b in its):
                if any(info.kind(a, loc) == "s" and info.level(a, loc) == 2 for a in as_) or any(flow(b) is None and info.mayfn(b, loc) for b in after) or any(flow(b) is not None for b in x[1][:j]): risk.append(h[1]); raise Refuse(MAY_OPEN % h[1])      # 直せないなら断る
                return x
            for a in as_: seats += seats < len(ps) and (ps[seats][0] == "destr" or optional(ps[seats]) or info.level(a, loc) < 2 and not info.mayfn(a, loc))
            calm[0] = place is True or place and not j or any(info.level(b if flow(b) is None else flow(b), loc) < 2 and not info.mayfn(b, loc) for b in x[1][:j])      # 答えの所・演算の項では `!_` で、前に必ずある値があれば余る。ほかは、括りの外の項も取る
            risk.append(h[1]); DRAIN[0] = True; tight = len(ps) - seats <= 1 and not any(optional(q) for q in ps) and not any(info.mayfn(a, loc) for a in as_ + after[:max((i for i, b in enumerate(after) if flow(b) is not None), default=0)] if flow(a) is None)
            try:
                if arg and not j: raise Refuse(ROW_ARG % h[1])
                z = pour(("seq", [h] + as_), loc, False if j else place, False, after)
            except Refuse:
                if not tight: raise
                z = None
            if tight and (z is None or halted(z)): ch[0] = True; return ("seq", x[1][:j + 1] + [b if flow(b) is None else bare(flow(b)) for b in after])      # 書き並べた形の方が、止まる長さが少ない
            turns[0] += 1                                        # 書き直しても、同じ関数が開いたまま残り続ける形 `(kd (tw z)) (tl r)~`(器が既定値の口まで埋めうる)は、いつまでも終わらない
            if turns[0] > FORKS: raise Refuse(MAY_OPEN % h[1])
            return fan(("seq", x[1][:j] + [("block", z)]) if j else z, loc, place, arg)
        return x
    def walk(x, loc, place=False, arg=False):
        """place: True 答えがそのまま返る所・"項" 演算の項・"辺" `,` の辺。arg: ほかの関数の、口が 2 つ以上残りうる所の実引数か"""
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x or x[0] in ("lit", "addr"): return x
        if x[0] == "struct" and isinstance(x[1], list):
            l2 = {**loc, **{q[0]: ("?", 2, True) for q in x[1] if isinstance(q, tuple) and q and isinstance(q[0], str)}}
            return (x[0], [q[:1] + tuple(shut(walk(z, l2, True), l2) if isinstance(z, tuple) else z for z in q[1:]) if isinstance(q, tuple) else q for q in x[1]]) + tuple(x[2:])
        o = x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        if x[0] == "cases" and isinstance(x[1], list): x = (x[0], [(walk(c, loc, "項"), walk(v, loc, place, arg)) for c, v in x[1]]) + tuple(x[2:])
        elif x[0] in ("cmp", "prod") or x[0] == "bin" and len(x) == 4 and x[1] not in ("'", "@", "#", "~"): at = "辺" if x[0] == "prod" else "項"; x = tuple([walk(z, loc, at) for z in y] if isinstance(y, list) else walk(y, loc, at) if isinstance(y, tuple) else y for y in x)
        elif r.calls(x, loc):
            ys, reach = [x[1][0]], info.reach(unb(x[1][0])[1])
            for y in x[1][1:]: ys.append(walk(y, loc, False, reach >= 2)); reach -= info.level(y, loc) < 2 and not info.mayfn(y, loc)
            x = (x[0], ys)
        else: x = tuple(walk(y, loc, x[0] == "block" and place or x[0] == "lam" and k == 2 or x[0] in ("neg", "abs") and "項", arg and x[0] in ("block", "post")) if isinstance(y, (tuple, list)) else y for k, y in enumerate(x))
        if x[0] == "cases" and isinstance(x[1], list): return (x[0], [(c if c is None else shut(c, loc), shut(v, loc)) for c, v in x[1]]) + tuple(x[2:])
        if x[0] == "lam" and len(x) > 2: return x[:2] + (shut(x[2], loc),) + x[3:]
        if x[:2] == ("post", "~") and len(x) == 3: return x[:2] + (shut(x[2], loc),)      # 開いた関数は撒けない(G7)
        if x[0] == "lift" and x != o: raise Refuse("1 段上げた器 `~(f xs~)` の中の、撒いた器の呼びは、まだ出せません(R51)")
        return fan(x, loc, place, arg)
    def top(nd):
        d = nd[1] if nd[0] == "export" else nd; r.cur = None; forks[0] = turns[0] = 0      # 場合分けの数の上限は、定義ごとに見る
        if d[0] == "def" and d[1] in info.fns and unb(d[2])[0] == "lam": r.cur = d[1]; b = unb(d[2]); l = info.locs(d[1]); new = (d[0], d[1], ("lam", b[1], shut(walk(b[2], l, True), l)) + tuple(b[3:])) + tuple(d[3:])
        elif d[0] == "def" and len(d) > 2 and isinstance(d[2], tuple): new = d[:2] + (shut(walk(d[2], {}, True), {}),) + tuple(d[3:])
        else: new = d if d[0] in ("import", "importspread", "opdef", "def") else shut(walk(d, {}, True), {})
        return ("export", new) + tuple(nd[2:]) if nd[0] == "export" else new
    if FLOWN[0]: out = [top(nd) for nd in nodes]; return defs + out if ch[0] else nodes
    for nd in nodes:
        try: top(nd)
        except Refuse: pass                                     # 口が 3 つ以上残る流れ(G19)などは、後の段が断る
    MADE.clear(); HALTS.clear()
    if risk: raise Refuse(MAY_OPEN % risk[0])                   # 出し直し(FLOWN)で直せなければ、この訳で断る
    return nodes


def smooth(nodes):
    """呼びの実引数の、撒いた器を並べた `g ((ev x)~ (f x))` を、撒かずに並べた `g ((ev x) (f x))` に、持ち上げた数 `g (~(f x))` を、その数 `g (f x)` に直した節の並び。
    空白の並びは同じ階に積むので、数だけの器なら、並びの中の `X~` は X と同じ要素を並べる(list_model §2.2。並びの括りは、撒く印を閉じる)。
    前から要素を取る口と最後の括りの口では、長さ 1 の器 `~x` は x と同じ(R142・R24)。器を丸ごと受ける既定値の口(R107)に来る物は、長さ 1 の器(lift1)にする"""
    SPARE[0] = False
    if not S.STRICT_GATES or not any(w in repr(nodes) for w in ("('post', '~', ", "('lift', ")): return nodes
    r = Rows(nodes); info = r.info; ch = [False]; fat = whole_params(nodes, info)
    def num(z, loc):
        """必ず数か、数か `!_` の式か(1 段上げた器 `f (~l)` の来うる仮引数は、器でもありうる)"""
        of = getattr(loc, "of", None); return info.kind(z, loc) == "s" and not info.mayfn(z, loc) and not any(n in loc and (n if of is None else (of, n)) in fat for n in _names(z))
    def level_(z, loc, busy=()):
        """数か、数だけを並べた器か(後置 `~` で下ろしても、並びに積む要素は同じ)。busy: 中を見ている関数・名前"""
        if info.mayfn(z, loc): return False
        k, u = info.kind(z, loc), unb(z)
        if k == "s" or k == "l" and (info.flat or info.elems(z, loc) is not None): return True
        if u[0] == "cases": return all(unb(v) == ("id", "__") or level_(v, loc, busy) for _, v in u[1])
        if u[0] == "id": return u[1] in info.vals and u[1] not in loc and u[1] not in busy and level_(info.vals[u[1]], {}, busy + (u[1],))
        if u[0] != "seq" or len(u) != 2: return False
        h = unb(u[1][0])
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc: return all(level_(y, loc, busy) for y in u[1])
        ps, as_ = info.fns[h[1]][0], u[1][1:]
        return h[1] not in busy and len(ps) == len(as_) and all(q[0] == "name" and not optional(q) for q in ps) and all(info.kind(a, loc) == "s" for a in as_) and level_(info.fns[h[1]][1], info.locs(h[1]), busy + (h[1],))
    def text(z, loc, busy=()):
        """必ず文字列(文字だけの器)か、`!_` と分かる式か。`fn s~` の要素はどれも文字なので、器を渡した `fn s` と同じ要素を受ける"""
        u = unb(z)
        if u[0] == "lit": return isinstance(u[1], str) and not isinstance(u[1], S.Char)
        if u[0] == "id": return u[1] in info.vals and u[1] not in loc and u[1] not in busy and text(info.vals[u[1]], {}, busy + (u[1],))
        if u[0] == "cases": return any(text(v, loc, busy) for _, v in u[1]) and all(unb(v) == ("id", "__") or text(v, loc, busy) for _, v in u[1])
        if u[0] == "bin" and len(u) == 4 and u[1] == "'": k = unb(u[3]); return (k[:2] == ("post", "~") or k[:2] == ("bin", "~")) and text(u[2], loc, busy)      # 切り出し `s ' 1~`・`s ' [1 ~ 3]`
        if u[0] != "seq" or len(u) != 2 or not isinstance(u[1], list): return False
        h = unb(u[1][0])
        if h[0] == "id" and h[1] in info.fns and h[1] not in loc:      # 口の数だけ渡した呼びで、本体が必ず文字列か、文字列の残り `tl s`(`tl : [a ~q] ? q`)
            ps, as_ = info.fns[h[1]][0], u[1][1:]
            if info.tails(h[1]) and len(as_) == 1: return text(unb(as_[0])[2] if unb(as_[0])[:2] == ("post", "~") else as_[0], loc, busy)
            return h[1] not in busy and len(ps) == len(as_) and all(q[0] == "name" and not optional(q) for q in ps) and all(num(a, loc) for a in as_) and text(info.fns[h[1]][1], info.locs(h[1]), busy + (h[1],))
        return any(text(y, loc, busy) for y in u[1]) and all(text(y, loc, busy) or num(y, loc) for y in u[1])      # 文字列と、文字・数を並べた文字列
    wide = {}
    def letters(z, loc):
        """文字列の来うる仮引数の残り `t`(`cn c [h ~t]` の `cn c t~`)など、要素がどれも文字か数 1 つの器か"""
        if info.mayfn(z, loc) or info.kind(z, loc) not in ("l", "?"): return False
        n = info.flat or info.even(z, loc)                      # 数か文字と分かっている: 文字の来うる物だけ
        if n and not info.chars: return False
        if n not in wide: wide[n] = Ink(nodes, info) if n else Nums(nodes, info, True)
        return wide[n].has(z, loc) if n else wide[n].flat(z, loc, getattr(loc, "of", None))
    def even(u, loc):
        """値の並び u の、撒いた項を開いた並び(開けない項があれば、元のまま)"""
        its = []
        for y in u[1]:
            v = unb(y); w = unb(v[2]) if v[:2] == ("post", "~") and len(v) == 3 else v
            if w[0] == "lift" and len(w) == 2 and num(w[1], loc): its.append(("block", unb(w[1]))); continue      # 並びの中の `~5`・`(~5)~` は、数 5 と同じ 1 つの要素
            if w[0] == "lift" and len(w) == 2 and w is not v and unb(w[1])[0] != "lift" and level_(w[1], loc): its.append(w[1]); continue      # 上げて撒いた `(~vs)~` は、器 vs の要素
            if v[:2] == ("post", "~") and len(v) == 3:
                z = v[2]
                if not level_(z, loc) or unb(z)[0] == "id" and unb(z)[1] in loc: return u      # 仮引数を撒く `f (n - 1) (acc~ n)` は、器を伸ばす輪。後の段が、その形で見つける
                its.append(z if unb(z)[0] == "id" else ("block", unb(z))); continue
            if info.mayfn(y, loc): return u                  # 関数の後ろの `X~` は、その関数が受ける流れ(R51)
            its.append(y)
        return ("seq", its)
    def spread(u): return u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 and any(unb(y)[:2] == ("post", "~") or unb(y)[0] == "lift" for y in u[1])
    def arg(a, i, f, as_, loc):
        u = unb(a); ps, body = info.fns[f]
        def cell(z):
            """数 1 つの、長さ 1 の器か: 持ち上げた数 `~x` と、数 1 つを写した `[< 5,] x`・`db x`(`db : [* 2,]`)"""
            z = unb(z); m = unb(z[1][0]) if z[0] == "seq" and len(z) == 2 and isinstance(z[1], list) and len(z[1]) == 2 else ("",)
            if m[0] == "id" and m[1] in info.vals and m[1] not in loc: m = unb(info.vals[m[1]])
            if r.calls(z, loc) and unb(z[1][0])[1] not in info.busy and len(z[1]) - 1 == len(info.fns[unb(z[1][0])[1]][0]):      # 本体が、数 1 つに当てた写像の関数 `sl : v ? [> 5,] v`
                f_ = unb(z[1][0])[1]; b = unb(info.fns[f_][1]); m = unb(b[1][0]) if b[0] == "seq" and len(b) == 2 and isinstance(b[1], list) and len(b[1]) == 2 else ("",)
                y = b[1][1] if is_map(m) else b[1] if b[0] == "lift" else None
                return y is not None and all(info.kind(w, loc) == "s" for w in z[1][1:]) and info.kind(y, info.locs(f_)) == "s" and not info.mayfn(y, info.locs(f_)) and not any((f_, n) in fat for n in _names(y))
            return z[0] == "lift" and num(z[1], loc) or is_map(m) and num(z[1][1], loc)
        if u[0] == "lift" and len(u) == 2 and cell(u[1]) and i < len(ps) and ps[i][0] == "name" and not optional(ps[i]):      # 2 段上げた数 `~(~x)`: 値の口に入るのは、長さ 1 の器 [x]
            ls = [{**info.locs(f), ps[i][1]: (k, 0, False)} for k in "sl"]
            if len({(info.inside(f, info.kind, l), info.inside(f, info.level, l)) for l in ls}) > 1: raise Refuse(DEEP)
        if u[0] == "lift" and len(u) == 2 and i < len(ps) and ps[i][0] == "name" and not optional(ps[i]) and r.calls(unb(u[1]), loc) and (info.kind(u[1], loc) == "?" and not info.mayfn(u[1], loc, True) or info.kind(u[1], loc) == "f" and any(optional(q) for q in info.fns[unb(unb(u[1])[1][0])[1]][0])):
            ls = [{**info.locs(f), ps[i][1]: (k, 0, False)} for k in "sl"]; w = unb(u[1]); g_ = unb(w[1][0])[1]; ns = [info.count(y, loc) for y in w[1][1:]]
            fits = None not in ns and sum(ns) <= len(info.fns[g_][0]) and info.rk.get(g_) == "s" and all(level_(y, loc) for y in w[1][1:])      # 要素の数の分かる器が、口に収まって余らない `fd (tw x)` は、数
            if not fits and len({(info.inside(f, info.kind, l), info.inside(f, info.level, l)) for l in ls}) > 1: raise Refuse(EITHER)
        if u[0] == "lift" and len(u) == 2 and i < len(ps) and ps[i][0] == "name" and chosen(unb(u[1])) and info.kind(u[1], loc) == "?" and not info.single(u[1], loc) and not info.mayfn(u[1], loc):      # 数か器かの決まらない、選ぶ形 `~((x > 5) & vs | 4)`
            if len({(info.inside(f, info.kind, l), info.inside(f, info.level, l)) for l in [{**info.locs(f), ps[i][1]: (k, 0, False)} for k in "sl"]}) > 1: raise Refuse(EITHER)
        if spread(u):
            firm = all(info.level(b, loc) < 2 for b in as_[:i])
            if ps and i >= len(ps) - 1 and ps[-1][0] == "destr" and firm: return a      # 最後の括りの口は並びを丸ごと受ける(前に消えうる実引数があれば、前の口へも配られる)
            v = even(u, loc)
            if v is u or all(y is z for y, z in zip(v[1], u[1])): return a
            if any(optional(q) for q in ps) and any("lift" in (unb(y)[0], unb(unb(y)[2])[0] if unb(y)[:2] == ("post", "~") else "") for y in u[1]) and info.least(("block", v), loc) < 2: return a      # `fd 5 ((~9) (f x))`: 1 つだけ残れば、数でなく長さ 1 の器。既定値の口は、器を丸ごと受ける
            if unb(v[1][0])[0] == "input" and unb(u[1][0])[0] != "input":      # 開いて頭に出たメモリの読み: `(@p) 2` と書いた並びは長さの見えない器(R143)なので、見える `(@p) , 2` に
                return ("block", ("prod", v[1])) if all(info.kind(y, loc) == "s" for y in v[1]) else a
            if firm and all(info.level(b, loc) < 2 for b in as_[i + 1:]) and not any(optional(q) for q in ps) and info.least(("block", v), loc) >= len(ps) - i:      # 必ずある項だけで口が埋まる並びは、後の段が撒いたまま読む。止まる所が残れば、開いて出し直す(OPEN)
                SPARE[0] = True
                if not OPEN[0]: return a
                SURN[0] += 1
            return ("block", v)
        if u[0] == "lift" and len(u) == 2 and num(u[1], loc):
            if not any(optional(q) for q in ps): return ("block", unb(u[1]))
            if all(info.kind(b, loc) == "s" and info.level(b, loc) < 2 and not info.mayfn(b, loc) for b in as_[:i]) and i < len(ps): return ("block", ("lift1", unb(u[1])) if optional(ps[i]) else unb(u[1]))      # どの口に来るかが決まっている時だけ
        return a
    def topped(z, loc):
        """既定値の口だけが開いた適用を、埋めた形。違えば None"""
        y = r.fill(z, loc); f = info.fills(z, loc) if y is None and unb(z)[0] == "seq" else None
        if f is None: return y and y[0]
        ps, as_ = info.fns[f[0]][0], list(f[1]); rest = ps[len(as_):]
        if not rest or any(q[0] != "name" for q in ps) or any(info.mayfn(a, loc) or info.kind(a, loc) != "s" or info.level(a, loc) == 2 for a in as_) or not all(unb(q[2])[0] == "lit" and type(unb(q[2])[1]) is int for q in rest): return None
        return ("seq", [("id", f[0])] + as_ + [("block", unb(q[2])) for q in rest])      # 器を答える関数の、数の字面の既定値
    def only(z, loc):
        """必ず要素 1 つの流れの、その要素: 数そのものか、数 1 つを写した計算の写像 `[* 2,] (x + 5)`。違えば None"""
        if num(z, loc): return z if info.level(z, loc) < 2 else None
        y = info.alone(z, loc); return y if y is not None and num(y, loc) and info.level(z, loc) < 2 else None
    def opened(its, loc):
        """数だけを渡した、口の残る適用の後ろに流れが続く並び `(ba 9) xs~`・`1 (ba 9) xs~` を、開いた `ba 9 xs~`・`1 (ba 9 xs~)` に"""
        for i, y in enumerate(its[:-1]):
            u = unb(y)
            if r.calls(u, loc) and unb(its[i + 1])[:2] == ("post", "~") and len(u[1]) <= len(info.fns[unb(u[1][0])[1]][0]) and all(unb(a)[0] != "post" and info.kind(a, loc) == "s" and not info.mayfn(a, loc) for a in u[1][1:]):
                ch[0] = True; z = list(u[1]) + list(its[i + 1:]); return its[:i] + [("block", walk(("seq", z), loc))] if i else z
            if info.mayfn(y, loc): break
        return its
    def walk(x, loc):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        if r.closes(x, loc): ch[0] = True; return ("id", "__")
        o = x; x = tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x)
        if r.calls(o, loc):                                      # 実引数の呼びを、見える並びに書き開いた所(R143)
            for i, y in enumerate(x[1]):
                if i and r.calls(unb(o[1][i]), loc) and not r.calls(unb(y), loc):
                    x = r.veiled(("seq", x[1][:i] + [o[1][i]] + x[1][i + 1:]), i, y, loc)
                    if x[0] != "seq": ch[0] = True; return x
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1: x = ("seq", opened(x[1], loc))
        if x[0] == "lift" and len(x) == 2:                       # `~(fb 5)`: 持ち上げる中は評価する所なので、開いた既定値の口は埋まる(R107)
            y = topped(x[1], loc)
            if y is not None: ch[0] = True; return ("lift", y if y[0] == "block" else ("block", y))
        if x[:2] == ("post", "~") and len(x) == 3 and unb(x[2])[0] == "lift1": ch[0] = True; return ("post", "~", ("block", unb(x[2])[1]))      # 前もって解いた長さ 1 の器 `([/ 2,] 8)~` の流れは、中の数の流れ
        if x[0] == "prod" and len(x) == 2 and isinstance(x[1], list):      # `,` の辺の `~` は 1 段下ろすだけで、撒かない(list_model §3.2)
            new = [("block", unb(y)[2]) if unb(y)[:2] == ("post", "~") and level_(unb(y)[2], loc) else y for y in x[1]]
            if any(a is not b for a, b in zip(new, x[1])): ch[0] = True; return ("prod", new)
            return x
        h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc: return x
        ps = info.fns[h[1]][0]
        while True:                                              # 流れの前にある、いつも `!_` の実引数は消える
            p = r.slide(x, ps, loc)
            if p is None or p[0] is not None: break
            ch[0] = True; x = p[1]
            if x[0] != "seq" or unb(x[1][0]) != h or len(x[1]) < 2: return x
        as_ = x[1][1:]; new = [arg(a, i, h[1], as_, loc) for i, a in enumerate(as_)]
        def named(z): return unb(z)[0] == "id" and not (unb(z)[1] in info.vals and unb(z)[1] not in loc and info.elems(z, loc) is not None)      # 値の決まった名前 `vk~` のほかの名前
        def left(k):
            """k 番目の実引数が来る時に、残っている口の数。前の実引数の埋める口の数が決まらなければ None"""
            p, n = 0, len(ps); rest = ps[-1][0] == "destr"
            for z in new[:k]:
                if info.mayfn(z, loc) or unb(z)[0] in ("post", "lift"): return None
                if info.reach(h[1]) - p >= 2 and info.kind(z, loc) != "s" and r.hid(z): return None      # 長さの見えない器が決まった口 2 つ以上へ届けば、後ろの流れは、要素の数だけ飲まれる(R143)
                if p < n - rest and optional(ps[p]): p += 1; continue      # 既定値の口には、器も丸ごと入る(R107)
                c = 1 if info.kind(z, loc) == "s" and ps[min(p, n - 1)][0] == "destr" else info.count(z, loc)
                if c is None: return None
                p += max(c, p < n - rest and ps[p][0] == "destr")      # 括りの口 `[a]` は、`!_`・空の器でも席を取り(R122)、器なら続く要素も後ろの口へ配る
            return max(n - p, 1 if rest else 0)
        def pour(a): return unb(a)[:2] == ("post", "~") and len(unb(a)) == 3
        for k in [i for i, a in enumerate(new) if pour(a)]:
            z = unb(new[k])[2]; m = left(k)
            if ps[-1][0] == "destr" and len(new) > len(ps) and k >= len(ps) - 1: continue      # 最後の括りの口へ、ほかの項と並んで来る流れは、後の段が繋ぐ
            if spread(unb(z)): z = ("block", even(unb(z), loc))          # 流れの中の並び `g (x (ev x)~)~`
            if m == 0 and unb(z)[0] == "seq" and is_map(unb(unb(z)[1][0])): continue      # 余りとして積むだけの写像の答えは、撒いたまま(計算の項に置いた並びで、後の段が器と見分ける)
            if m is not None and m <= 1 and (m == 0 or not optional(ps[-1])) and unb(z)[0] != "lit" and not named(z) and level_(z, loc):
                new[k] = ("block", unb(z))      # 残る口が 1 つか、口の埋まった関数へ来た流れ `g (ev x)~` は、器を渡した `g (ev x)` と同じに、前から口へ入り、余りは答えの後ろに積む(R51・R142)
            elif m is not None and m <= 1 and ps[-1][0] == "destr" and (m == 0 or not optional(ps[-1])) and (text(z, loc) or letters(z, loc)): new[k] = unb(z) if unb(z)[0] in ("id", "lit") else ("block", unb(z))      # 最後の括りの口へ撒いた文字列 `cn 1 s~` も同じ
        k = next((i for i, a in enumerate(new) if pour(a)), None)
        z = only(unb(new[k])[2], loc) if k is not None and len(ps) - k == 2 and all(q[0] == "name" for q in ps[:-1]) and all(num(z, loc) and info.level(z, loc) < 2 for z in new[:k]) else None
        if z is not None and (z is not unb(new[k])[2] or any(optional(q) or q[0] == "destr" for q in ps[k:])):
            ch[0] = True; return ("seq", [z] + new[k + 1:]) if new[k + 1:] else ("block", unb(z))      # 口 2 つに来た長さ 1 の流れ `fd x~` の畳み込みは、その 1 つ(R51)。口が既定値でも同じ
        if all(a is b for a, b in zip(new, as_)): return x
        ch[0] = True; return ("seq", [x[1][0]] + new)
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        if d[0] == "def" and d[1] in info.fns and unb(d[2])[0] == "lam": b = unb(d[2]); new = (d[0], d[1], ("lam", b[1], walk(b[2], info.locs(d[1]))) + tuple(b[3:])) + tuple(d[3:])
        else: new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) + tuple(nd[2:]) if nd[0] == "export" else new)
    if ch[0]: r.notes()
    return out if ch[0] else nodes


def lone(nodes):
    """`,` の積で、いつも `!_` の辺が消えて 1 つだけ残る物を、その辺に直した節の並び(V4)。残った辺が関数でありうれば、関数そのものとして後ろの項を取る(`g ((g (x > 5)) , vn) 7`)。
    既定値の口だけが開いた適用は、`,` の辺で埋まって値になる(R107)ので、そのまま"""
    if not S.STRICT_GATES or "('prod', " not in repr(nodes): return nodes
    r = Rows(nodes); ch = [False]
    def walk(x, loc):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **r.info.plocs(x[1], ())}
        if x[0] == "prod" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1:
            es = [y for y in x[1] if not r.dying(y, loc) or r.pins(y) or r.info.mayfn(y, loc)]
            if len(es) == 1 and r.info.mayfn(es[0], loc) and r.info.kind(es[0], loc) in ("s", "f") and not r.pend(es[0], loc): ch[0] = True; return walk(("block", unb(es[0])), loc)      # 値の辺は、読む所(parts・Solve.sym)が片付ける
        return tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x)
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        if d[0] == "def" and d[1] in r.info.fns and unb(d[2])[0] == "lam": b = unb(d[2]); new = (d[0], d[1], ("lam", b[1], walk(b[2], r.info.locs(d[1]))) + tuple(b[3:])) + tuple(d[3:])
        else: new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) if nd[0] == "export" else new)
    return out if ch[0] else nodes


def keyless(nodes):
    """要素の見えている並びを裸の名前で引いた `vs ' x`(欄の名前の鍵で、並びに欄は無いので、いつも `!_`。R26)と、必ず器になる並びの符号・絶対値 `-(x x)`・`|x x|` を、字面の `__` に置く。後の段ごとに気づく所が違うと、それを渡した呼び `add 2 (vs ' x)` の口の残り方の読みがずれる"""
    def key(x): return x[:2] == ("bin", "'") and len(x) == 4 and x[3][:1] == ("id",) and x[3][1] != "__"
    def sign(x): return x[:1] in (("neg",), ("abs",)) and unb(x[1])[0] == "seq"
    def hit(x): return isinstance(x, (tuple, list)) and (key(x) or sign(x) or any(hit(y) for y in x))
    if not S.STRICT_GATES or not hit(nodes): return nodes
    info = Info(nodes, True); ch = [False]
    def walk(x, loc):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        if (key(x) and info.elems(x[2], loc) is not None or sign(x) and info.void_op(x, loc)) and not info.noisy(x): ch[0] = True; return ("id", "__")
        return tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x)
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) if nd[0] == "export" else new)
    return out if ch[0] else nodes


def hushed(es):
    """式の並び es を順に計算して、`!_` を答える式。`!_` は計算の物(字面の `__` は、並びの項に置くと、席を取る物と読まれる)"""
    return pay(es, S.NOFLOW)


def pay(es, x):
    """式の並び es を順に計算して捨て、x を答える式。計算する式 `e : 1 ⏎ 1` は、e が値でも `!_`・関数でも、いつも数 1"""
    for e in reversed(es): x = ("block", ("bin", "&", ("block", ("cases", [(("block", unb(e)), ("lit", 1)), (None, ("lit", 1))], "nofall")), ("block", x)))
    return x


def busy(nodes):
    """外へ働く(書き込み・装置の読み)式がある源の Info。無ければ None"""
    def loud(x, top=False): return isinstance(x, (tuple, list)) and (x[:2] == ("bin", "#") and not top or any(loud(y) for y in x))
    return Info(nodes, True) if any(loud(nd, True) for nd in nodes) or devs(list(nodes)) else None


def ahead(nodes):
    """並びの項は、全部計算してから関数を当てる(処理系と同じ)。口の埋まった関数の後ろにも働く項が続く `wb 1 (wb 2)`(wb は書く関数)・`wb 1 (@a)` は、呼びごとに分けて出すと、後ろの項を計算する前に wb 1 が走るので、
    項を先に受ける関数の呼びに直す"""
    info = busy(nodes)
    if not info: return nodes
    made = {}; taken = set(info.fns) | set(info.vals)           # made: 足した関数
    def act(y): return info.noisy(y), info.reads(y)
    def clash(its, fs, loc):
        """関数の項 fs のどれかを当てる働き(書き込み・メモリの読み)が、その口を埋めた後ろの項の働きと、順を替えられないか。読みどうしは替えてよい"""
        for i in fs:
            wr, rd = act(its[i])
            if not wr and not rd: continue
            f = unb(its[i])[1]; ps = info.fns[f][0]; n = len(ps) if all(q[0] == "name" for q in ps) else 0 if i != fs[-1] else len(its)
            for y in (y for j, y in enumerate(its) if j > i and j not in fs):
                if n <= 0 and (wr and any(act(y)) or info.noisy(y)): return True
                n = n - 1 if info.kind(y, loc) == "s" else 0    # 器は、口を一度に埋めうる
        return False
    def late(x, loc):
        """働く項を先に計算する呼び。直さなくてよければ None。値の項が全部必ず数なら、並びごと関数にして、字面でない項を渡す(`wb 1 (wb 2)` → `_ord1 (wb 2)`、`_ord1 : q ? wb 1 q`)。
        そうでなくても、関数が頭だけなら、後ろの項を残りの口で受ける(`_ord1 : p [~q] ? (wb p) q`)。ほかは、後の段(owes)が順を確かめる"""
        its = [y for y in x[1] if not info.void(y, loc)] if len(x) == 2 and isinstance(x[1], list) else []
        fs = [i for i, y in enumerate(its) if unb(y)[0] == "id" and unb(y)[1] in info.fns and unb(y)[1] not in loc]
        if not fs or any(info.mayfn(y, loc) for i, y in enumerate(its) if i not in fs) or not clash(its, fs, loc): return None
        def sure(y): return info.kind(y, loc) == "s" and info.level(y, loc) < 2
        h = unb(its[0])[1]
        if all(sure(y) for i, y in enumerate(its) if i not in fs):
            as_ = [i for i, y in enumerate(its) if i not in fs and unb(y)[0] != "lit"]; qs = {i: "_ordp%d" % j for j, i in enumerate(as_)}
            ps, body, as_ = [("name", q, None) for q in qs.values()], ("seq", [("id", qs[i]) if i in qs else y for i, y in enumerate(its)]), [its[i] for i in as_]
        elif fs == [0] and all(q[0] == "name" for q in info.fns[h][0]):
            n = len(info.fns[h][0]); qs = ["_ordp%d" % j for j in range(n)]; as_ = its[1:]
            if any(optional(q) for q in info.fns[h][0]) and not all(sure(y) for y in as_[:n]): raise Refuse(ORDER)      # 既定値の口に来た `!_` は、席を取る
            ps, body = [("name", q, None) for q in qs] + [("destr", [], "_ordq", {}, [])], ("seq", [("block", ("seq", [("id", h)] + [("id", q) for q in qs])), ("id", "_ordq")])
        else: raise Refuse(ORDER)
        i = len(made) + 1
        while "_ord%d" % i in taken: i += 1
        nm = "_ord%d" % i; taken.add(nm); made[nm] = info.fns[nm] = (ps, body); info.fnarg[nm] = set(); info.rv[nm], info.rk[nm] = info.level(body, info.locs(nm)), info.kind(body, info.locs(nm))
        return ("seq", [("id", nm)] + as_)
    def walk(x, loc):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        y = tuple(walk(z, loc) if isinstance(z, (tuple, list)) else z for z in x)
        return late(y, loc) or y if y[0] == "seq" and (info.noisy(y) or info.reads(y)) else y
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) if nd[0] == "export" else new)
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
        out.append(("export", new) if nd[0] == "export" else new)
    for f in sorted(said): unsized_note(f)
    return out if said else nodes


def _items(x):
    """並びの項に置いた名前の集まり。そこに置いた呼び `w : fo (gt 2) 3` の開いた口は、後ろの項を取りうる"""
    out = {unb(y)[1] for y in x[1] if unb(y)[:1] == ("id",)} if isinstance(x, tuple) and x[:1] == ("seq",) and isinstance(x[1], list) else set()
    if isinstance(x, (tuple, list)):
        for y in x: out |= _items(y)
    return out


def last_call(nodes):
    """既定値の口の開いた呼びは、並びの後ろの項を取り、項が足りなければ、残りの口は既定値で埋まって値になる(R107・R124)。`1 (fo x)`・`1 (fp x) 4` の、足りない口に `__` を置いて(既定値の口の `!_` は既定値)、口の埋まった
    呼び `1 (fo x __)`・`1 (fp x 4 __)` にする。後の段は、口の開いた項で終わる並びを断る。前の項に関数でありうる物があれば、その関数が呼びを取るので、そのまま"""
    if not S.STRICT_GATES: return nodes
    fs = {d[1]: unb(d[2])[1] for nd in nodes for d in [nd[1] if nd[0] == "export" else nd] if d[0] == "def" and unb(d[2])[0] == "lam" and isinstance(unb(d[2])[1], list)}
    fs = {f: (next(i for i, q in enumerate(ps) if optional(q)), len(ps)) for f, ps in fs.items() if all(q[0] == "name" for q in ps) and any(optional(q) for q in ps)}
    def opened(x):
        """並び x の、後ろの項では口の埋まらない、既定値の口の開いた呼びの (位置, 値の口の数, 口の数)"""
        if x[:1] != ("seq",) or len(x) != 2 or not isinstance(x[1], list) or len(x[1]) < 2: return None
        for i, a in enumerate(x[1]):
            u = unb(a); h = unb(u[1][0]) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) and len(u[1]) > 1 else ("",); p = fs.get(h[1]) if h[0] == "id" else None
            if p and p[0] <= len(u[1]) - 1 < p[1]: return (i,) + p if len(u[1]) + len(x[1]) - i - 2 < p[1] else None
        return None
    def hit(x): return isinstance(x, (tuple, list)) and (isinstance(x, tuple) and opened(x) is not None or any(hit(y) for y in x))
    if not fs or not hit(nodes): return nodes
    info = Info(nodes, True); ch = [False]; named = _items(nodes)
    def num(a, loc): return info.kind(a, loc) == "s" and not info.mayfn(a, loc) and unb(a)[0] not in ("post", "hole", "not", "lift", "input")
    def walk(x, loc, inner=False):
        """inner: 並びの項・呼びの実引数。中の並びに値が 1 つも残らなければ、開いた口は、外の並びの後ろの項を取る `1 ((fp x) 3) 2`"""
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        if x[0] == "block" and len(x) == 2: return ("block", walk(x[1], loc, inner))
        if x[0] == "cases" and isinstance(x[1], list): return (x[0], [(c if c is None else walk(c, loc), walk(v, loc, inner)) for c, v in x[1]]) + tuple(x[2:])
        p = opened(x)
        if p is not None:
            i, n, m = p; u = unb(x[1][i]); as_, more = u[1][1:], x[1][i + 1:]; lost = sum(info.level(a, loc) == 2 for a in as_[:n])      # 値の口で消えうる実引数があれば、その分も `__` を置く
            if unb(u[1][0])[1] not in loc and not any(info.fnform(y, loc) or info.mayfn(y, loc) or info.kind(y, loc) not in "sl" or unb(y)[0] in ("post", "hole", "not", "input") for y in x[1][:i]) \
                    and all(num(a, loc) for a in as_ + more) and not any(info.level(a, loc) == 2 for a in more) and not (lost and more) and (not inner or any(info.level(y, loc) < 2 for y in x[1][:i])):
                ch[0] = True; new = ("block", ("seq", u[1] + more + [("id", "__")] * (m - len(as_) - len(more) + lost))); x = ("seq", x[1][:i] + [new]) if i else new
                if not i: return walk(x, loc, inner)
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list): return ("seq", [walk(y, loc, True) for y in x[1]])
        return tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x)
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd; new = d if d[0] in ("import", "importspread", "opdef") else (d[0], d[1], walk(d[2], {}, d[1] in named)) + tuple(d[3:]) if d[0] == "def" else walk(d, {})
        out.append(("export", new) if nd[0] == "export" else new)
    return out if ch[0] else nodes


def cut_early(x):
    """前の段(streams・slips)が、条件の式の値と `!_` に分けた枝か"""
    return x[2:3] == ("nofall",) and bool(FLOWN[0] or SLIPPED[0])


SLIP = [True]                                            # slips を使うか(使って出せなければ、使わずに出し直す)
SLIPPED = [False]                                        # slips が呼びを分けたか

def slips(nodes):
    """既定値の口か、最後の括りの口のある関数の呼びで、値の口に来た、計算が溢れうる数 `g3 (f x) 3 4`・`fo (f x) 3` を、値の時と `!_` の時に分ける: `!_` の実引数は消えて、後ろの項の口がずれる(V3・V5)。
    比べなどで消えうる物は、並びを読む段(Rows)が分けるので、既定値の口のある関数へ渡す呼び `fo (gt x) 3` だけ(後の段は、軽い式だけを分ける)。
    分けるのは、後ろに残る項だけで口が埋まる時だけ(埋まらなければ、関数が残って、どちらも `!_`)。自分へ戻る関数の輪の中の呼びは分けない(呼ぶたびの確かめと、範囲の見立てが増える)"""
    SLIPPED[0] = False
    if not S.STRICT_GATES or not SLIP[0]: return nodes
    def front(ps): return next((i for i, q in enumerate(ps) if q[0] != "name" or optional(q)), len(ps))
    fs = {d[1]: unb(d[2])[1] for nd in nodes for d in [nd[1] if nd[0] == "export" else nd] if d[0] == "def" and unb(d[2])[0] == "lam" and isinstance(unb(d[2])[1], list)}
    fs = {f: 1 if front(ps) < len(ps) else len(ps) for f, ps in fs.items() if 0 < front(ps) and (all(q[0] == "name" and optional(q) for q in ps[front(ps):]) or front(ps) == len(ps) - 1 and ps[-1][0] == "destr" and not optional(ps[-1]))}      # 値の口だけの関数は、口より多い実引数の呼び `add (f x) 3 4` だけ
    def hit(x): return isinstance(x, (tuple, list)) and (x[:1] == ("seq",) and isinstance(x[1], list) and unb(x[1][0])[:1] == ("id",) and len(x[1]) > 1 + fs.get(unb(x[1][0])[1], len(x[1])) or any(hit(y) for y in x))
    if not fs or not hit(nodes): return nodes
    r = Rows(nodes); info = r.info; ch = [False]; memo = {}; named = _items(nodes); rest = [48]      # rest: 分けてよい残りの数(入れ子の呼びは、段ごとに倍になる)
    def reach(f):
        if f not in memo:
            seen, todo = set(), [f]
            while todo:
                for n in _names(info.fns[todo.pop()][1]):
                    if n in info.fns and n not in seen: seen.add(n); todo.append(n)
            memo[f] = seen
        return memo[f]
    def size(x): return 1 + sum(size(y) for y in x) if isinstance(x, (tuple, list)) else 0
    def walk(x, loc, cur, inner=False):
        """inner: 並びの項・呼びの実引数(評価する所でないので、口の開いた既定値は埋まらずに、後ろの項を取る。R107・R124)"""
        if isinstance(x, list): return [walk(y, loc, cur) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        if x[0] == "block" and len(x) == 2: return ("block", walk(x[1], loc, cur, inner))
        if x[0] == "cases" and x[2:] == ("nofall",):             # 組み分けた枝の中では、条件の式は値
            rows = []
            for c, v in x[1]:
                c_ = c if c is None else walk(c, loc, cur); old = info.sure; info.sure = old | {repr(unb(c))} if c is not None else old
                try: rows.append((c_, walk(v, loc, cur, inner)))
                finally: info.sure = old
            return ("cases", rows, "nofall")
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list):
            y = split(x, loc, cur, 0, inner)
            if y is None or y[2] and inner: y = None if inner else deep(x, loc, cur)
            if y is not None and rest[0] and not info.hasty(y[0], x): rest[0] -= 1; ch[0] = True; return walk(("block", ("cases", [(y[0], ("block", x)), (None, ("block", y[1]))], "nofall")), loc, cur, inner)
            return ("seq", [walk(z, loc, cur, True) for z in x[1]])
        if (x[0] == "norm" or x[:2] == ("bin", "'") and len(x) == 4 and not inner) and unb(x[i1 := 1 if x[0] == "norm" else 2])[0] == "seq":      # 長さ・添字: 器を組む所を枝に置けないので、式ごと分ける
            u = unb(x[i1]); y = split(u, loc, cur) if len(u) == 2 and isinstance(u[1], list) else False; y = deep(u, loc, cur) if y is None else y if y and y[2] else None
            if y is not None and rest[0] and not info.hasty(y[0], x): rest[0] -= 1; ch[0] = True; return walk(("block", ("cases", [(y[0], ("block", x)), (None, ("block", x[:i1] + (("block", y[1]),) + x[i1 + 1:]))], "nofall")), loc, cur)
        if x[0] == "bin" and len(x) == 4 and x[1] in SECOPS[:5] or x[0] in ("cmp", "neg", "abs"):      # 余りのある呼びの答えは並びで、計算・比べは、ふだんいつも `!_`: 分けるなら、計算ごと
            n = {"bin": 2, "cmp": 1}.get(x[0], 1); zs = list(x[1] if x[0] == "cmp" else x[n:])
            def put(zs): return ("cmp", zs) + tuple(x[2:]) if x[0] == "cmp" else x[:n] + tuple(zs)
            for i, z in enumerate(zs):
                u = unb(z); y = split(u, loc, cur, 1) if u[0] == "seq" and len(u) == 2 and isinstance(u[1], list) else None
                if y is None or y[2] != 2: zs[i] = walk(z, loc, cur); continue
                if inner or not rest[0] or info.hasty(y[0], x): zs[i] = ("block", ("seq", [walk(a, loc, cur, True) for a in u[1]])); continue      # 項・実引数の中の計算は分けない(いつも `!_` と分からなくなると、口のずれを読み違える)
                rest[0] -= 1; ch[0] = True; new = list(x[1] if x[0] == "cmp" else x[n:]); new[i] = ("block", y[1])
                return walk(("block", ("cases", [(y[0], ("block", x)), (None, ("block", put(new)))], "nofall")), loc, cur)
            return put(zs)
        return tuple(walk(y, loc, cur) if isinstance(y, (tuple, list)) else y for y in x)
    def deep(x, loc, cur):
        """並び x の中の、消えれば既定値の口が開いたまま残る呼び `1 (fo (gt x) 3) 4` と、余りのある呼び `inc (add (f x) 3 4)`: 並びごと分ける"""
        h = unb(x[1][0]); op = 2 if h[0] == "id" and h[1] in info.fns and h[1] not in loc else 0
        for i, z in enumerate(x[1]):
            u = unb(z)
            if u[0] != "seq" or len(u) != 2 or not isinstance(u[1], list): continue
            y = split(u, loc, cur, op); y = y if y is not None and y[2] else deep(u, loc, cur)
            if y is not None: return y[0], ("seq", x[1][:i] + [("block", y[1])] + x[1][i + 1:]), True
        return None
    def split(x, loc, cur, op=0, inner=False):
        """分ける呼びなら、(消えうる実引数, それを除いた呼び, 1: 除くと既定値の口が開いたまま・2: 口より後ろに余りがある)。
        op: 余りも見る。1 は計算・比べの項(余りが全部消えれば、答えは数 1 つ)、2 は関数の実引数(余りが消えれば、後ろの項の口がずれる)。
        inner: 並びの項・呼びの実引数。比べなどで消えうる実引数もある呼びを枝にすると、外の並びを読む段(Rows)が、中の呼びの口の残り方を読めなくなるので、分けない"""
        h, as_ = unb(x[1][0]), x[1][1:]
        if h[0] != "id" or h[1] not in fs or h[1] not in info.fns or h[1] in loc or not as_ or cur is not None and (h[1] == cur or cur in reach(h[1])) or len(as_) <= fs[h[1]]: return None
        ps = info.fns[h[1]][0]; n = front(ps); box = ps[-1][0] == "destr"; w = unb(as_[-1])
        if box and len(as_) == len(ps) and w[0] in ("seq", "prod") and len(w) == 2 and isinstance(w[1], list) and len(w[1]) > 1 and not r.calls(w, loc): as_ = as_[:-1] + w[1]      # 最後の括りの口へまとめた項(rest_args)
        if len(as_) <= n + box or any(unb(a)[0] in ("post", "lift", "hole", "not") or info.mayfn(a, loc) or info.kind(a, loc) != "s" for a in as_): return None
        levs = [0 if repr(unb(a)) in info.sure else info.level(a, loc) for a in as_]
        flat = box or n == len(ps); upto = n                    # flat: どの項も、消えれば後ろが詰まるだけ(既定値の口は、`!_` でも席を取る)
        for i, a in enumerate(as_):
            u = unb(a)
            if i >= upto: break
            if levs[i] == 0 or u[0] in ("input", "lit", "neg", "id"): continue
            if levs[i] == 2 and (flat or not r.calls(u, loc) and u[:2] != ("bin", "'")): upto += flat; continue      # 後の段が分ける。消えれば、次の項が値の口へ来る
            if size(u) > 240 or not r.dup(a) or levs[i] == 1 and (sum(v < 2 for v in levs) <= n + box or inner and box and 2 in levs): return None
            ys = as_[:i] + as_[i + 1:]; ys = ys[:n] + [ys[n] if len(ys) == n + 1 else ("block", ("seq", ys[n:]))] if box else ys
            return a, ("seq", [x[1][0]] + ys), not box and (2 if len(as_) > len(ps) else len(ys) < len(ps))
        i = next((i for i in range(len(ps), len(as_)) if levs[i] == 1), None) if op and not box and (op == 2 or all(levs[len(ps):])) else None
        return (as_[i], ("seq", [x[1][0]] + as_[:i] + as_[i + 1:]), 2) if i is not None and size(as_[i]) <= 240 and r.dup(as_[i]) else None
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd; r.cur = d[1] if d[0] == "def" else None
        if d[0] == "def" and d[1] in info.fns and unb(d[2])[0] == "lam": b = unb(d[2]); new = (d[0], d[1], ("lam", b[1], walk(b[2], info.locs(d[1]), d[1])) + tuple(b[3:])) + tuple(d[3:])
        else: new = d if d[0] in ("import", "importspread", "opdef") else (d[0], d[1], walk(d[2], {}, None, d[1] in named)) + tuple(d[3:]) if d[0] == "def" else walk(d, {}, None)      # 並びの項に置く名前 `w : fo (gt 2) 3` は、後ろの項を取りうる
        out.append(("export", new) if nd[0] == "export" else new)
    SLIPPED[0] = ch[0]; return out if ch[0] else nodes


def unlift(nodes):
    """関数でありうる物を 1 段上げて渡した実引数 `inc (~(inc (f x))) 3` の `~` を外す: 関数を上げても関数のまま(口が開いたまま後ろの項を取る)で、数 1 つなら、前から要素を取る口では `~n` は n と同じ(R142)。
    後の段は、1 段上げた物をいつも値と見て、口に 1 つ入れてしまう"""
    if not S.STRICT_GATES or "('lift', " not in repr(nodes): return nodes
    info = Info(nodes, True); ch = [False]
    def walk(x, loc):
        if isinstance(x, list): return [walk(y, loc) for y in x]
        if not isinstance(x, tuple) or not x: return x
        if x[0] == "lam" and x[1] is not None: loc = {**loc, **info.plocs(x[1], ())}
        x = tuple(walk(y, loc) if isinstance(y, (tuple, list)) else y for y in x); h = unb(x[1][0]) if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1 else ("",)
        if h[0] != "id" or h[1] not in info.fns or h[1] in loc: return x
        as_, ps, one = [], info.fns[h[1]][0], True            # one: 前の実引数がどれも必ず 1 つの口を埋める(この実引数は、書いた番号の口に来る)
        for i, a in enumerate(x[1][1:]):
            u = unb(a)
            if u[0] == "lift" and len(u) == 2 and not (unb(u[1])[0] == "id" and unb(u[1])[1] in loc) and info.mayfn(u[1], loc):      # 仮引数 `g f (~l)` の l は、番地 `$sq` の後ろに書いただけで、関数とは限らない
                if not info.whole(u[1], loc) and (info.kind(u[1], loc) != "s" or any(optional(q) for q in ps) and not (one and i < len(ps) and ps[i][0] == "name" and not optional(ps[i]))):
                    raise Refuse("1 段上げた `~x` を実引数に渡す形で、x が、実引数が消えれば口の開いた関数、消えなければ器になる物は、まだ出せません")
                ch[0] = True; a = ("block", unb(u[1]))
            one = one and info.kind(a, loc) == "s" and info.level(a, loc) < 2 and not info.mayfn(a, loc); as_.append(a)
        return ("seq", [x[1][0]] + as_)
    out = []
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        if d[0] == "def" and d[1] in info.fns and unb(d[2])[0] == "lam": b = unb(d[2]); new = (d[0], d[1], ("lam", b[1], walk(b[2], info.locs(d[1]))) + tuple(b[3:])) + tuple(d[3:])
        else: new = d if d[0] in ("import", "importspread", "opdef") else walk(d, {})
        out.append(("export", new) if nd[0] == "export" else new)
    return out if ch[0] else nodes


def whole_items(nodes, info):
    """名前だけの括り `(r)` が、丸ごと 1 つの項で最後の括りの口 `[~t]` に入り、t が形を保って読まれる所(R24)で、答えの変わる形を断る。
    `ca z (r)` の t は器 r なので、長さ・添字・`t~` は同じでも、並びの項に置いた `t a` は `[[5 6] [4]]` で、点なしの畳み `[+] t` は 1 項のまま。後の段は、どれも平らな器で運ぶ"""
    def uses(x, t, ok):
        """本体の中の t の使い方: (形の見える所に置いたか, 答えに返すか)"""
        if not isinstance(x, tuple) or not x: return False, False
        if x[0] == "id": return x[1] == t and ok is False, x[1] == t and ok is None
        if x[0] == "block": return uses(x[1], t, ok)
        if x[0] == "cases": rs = [uses(c, t, True) for c, _ in x[1] if c is not None] + [uses(v, t, ok) for _, v in x[1]]
        elif x[0] == "norm" or x[0] == "post": rs = [uses(x[-1], t, True)]
        elif x[0] == "bin" and len(x) == 4 and x[1] == "'": rs = [uses(x[2], t, True), uses(x[3], t, False)]
        elif x[0] == "lam": rs = [uses(x[2], t, False)]
        else: rs = [uses(y, t, False) for z in x[1:] if isinstance(z, (tuple, list)) for y in (z if isinstance(z, list) else [z])]
        return any(a for a, _ in rs), any(b for _, b in rs)
    def there(x, t): return isinstance(x, (tuple, list)) and (x == ("id", t) or any(there(y, t) for y in x))
    def walk(x, loc, ok):
        """ok: x の値が、丸ごとの器でも平らな器でも、同じに読まれる所か"""
        if isinstance(x, list):
            for y in x: walk(y, loc, False)
            return
        if not isinstance(x, tuple) or not x: return
        if x[0] == "lam" and x[1] is not None: return walk(x[2], {**loc, **info.plocs(x[1], ())}, ok)
        if x[0] == "block": return walk(x[1], loc, ok)
        if x[0] == "cases":
            for c, v in x[1]: walk(c, loc, True); walk(v, loc, ok)
            return
        if x[0] in ("norm", "post"): return walk(x[-1], loc, True)
        if x[0] == "bin" and len(x) == 4 and x[1] == "'": walk(x[2], loc, True); return walk(x[3], loc, False)
        if x[0] == "seq" and len(x) == 2 and isinstance(x[1], list) and len(x[1]) > 1:
            h = unb(x[1][0])
            if h[0] == "id" and h[1] in info.fns and h[1] not in loc:
                k = info.lump(h[1], x[1][1:], loc); t, b = info.fns[h[1]][0][-1][2] if k else None, info.fns[h[1]][1]
                seen, back = uses(b, t, None) if k else (False, False)
                if k == 2 and there(b, t) or seen or back and not ok: raise Refuse("名前だけの括り `(%s)` は、最後の括りの口 `[~%s]` に丸ごと 1 つの項で入り、%s は形を保って読まれます(R24)。その器を、並びの項・実引数・畳みに置いた形は、まだ出せません(要素を渡すなら、括らずに `%s` と書きます)" % (unb(x[1][-1])[1], t, t, unb(x[1][-1])[1]))
        for y in x: walk(y, loc, False) if isinstance(y, (tuple, list)) else None
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd
        if d[0] == "def": walk(info.fns[d[1]][1], info.locs(d[1]), True) if d[1] in info.fns else walk(d[2], {}, True)

def stuck(nodes, info):
    """書き込みや装置の読みのある実引数が消えると、残った関数が後ろの項を取る並び `1 (wb (wv x)) 3` のうち、後の段が読めない形を断る。そういう実引数は 2 度読めないので、消える時を分けて書けない。
    並びの答えなら、後の段が走らせる時に 1 つだけ詰めて読む。計算・比べ・添字の項、文字や長さの見えない器が後ろに続く形、2 つ以上消えうる形、括りの中に残る形は読めない"""
    ink, cur = [], [None]
    def call(u, loc): h = unb(u[1][0]) if u[0] == "seq" and isinstance(u[1], list) and len(u[1]) > 1 else ("",); return h[0] == "id" and h[1] in info.fns and h[1] not in loc
    def gone(u, loc): return [a for a in u[1][1:] if info.noisy(a) and info.level(a, loc) == 2 and info.kind(a, loc) == "s" and may_void(info, a, cur[0])] if call(u, loc) else []
    def open_(u, loc): return call(u, loc) and any(info.noisy(a) and info.mayfn(a, loc) and bool(gone(unb(a), loc) or open_(unb(a), loc)) for a in u[1][1:])      # 実引数の呼びの口も残りうる `wb (inc (wv x))`
    def over(u, loc): return len(u[1]) - 1 > sum(q[0] == "destr" or not optional(q) for q in info.fns[unb(u[1][0])[1]][0])
    def row(u): return u[0] == "seq" and isinstance(u[1], list) and len(u[1]) > 1 and len(u) == 2
    def bad(y, loc):
        u = unb(y); return row(u) and len(u[1]) > 2 and (over(u, loc) and bool(gone(u, loc)) if call(u, loc) else any(gone(unb(z), loc) for z in u[1][:-1]))
    def lone(w, loc, f):
        u = unb(w); u = unb(u[2]) if u[0] == "post" and len(u) == 3 else u
        if row(u) and not call(u, loc): return all(lone(z, loc, f) for z in u[1])
        if not ink: ink.append(Ink(nodes, info))
        return info.kind(u, loc) == "s" and not ink[0].has(u, f)
    def ends_open(u, loc): return row(u) and not call(u, loc) and (lambda z: bool(gone(z, loc)) or open_(z, loc) or ends_open(z, loc))(unb(u[1][-1]))
    def lost(u, loc, f):
        """後ろに項の続く並びの、読めない形"""
        if call(u, loc): return over(u, loc) and (len(gone(u, loc)) > 1 or open_(u, loc)) or any(info.kind(a, loc) == "l" for a in u[1][1:]) and any(gone(unb(a), loc) or open_(unb(a), loc) for a in u[1][1:])
        return any(len(gone(z, loc)) > 1 or gone(z, loc) and not lone(u[1][k + 1], loc, f) or open_(z, loc) or ends_open(z, loc) for k, z in enumerate(map(unb, u[1][:-1])))
    def walk(x, loc, f):
        if isinstance(x, list): return any(walk(y, loc, f) for y in x)
        if not isinstance(x, tuple) or not x or x[0] == "lam": return False
        ops = x[1] if x[0] == "cmp" else x[2:3] if x[:2] == ("bin", "'") else x[2:] if x[0] == "bin" and len(x) == 4 and x[1] in ("+", "-", "*", "/", "%", "^") else x[1:] if x[0] in ("neg", "abs") else ()
        return any(bad(y, loc) for y in ops) or row(x) and lost(x, loc, f) or any(walk(y, loc, f) for y in kids(x) if isinstance(y, (tuple, list)))
    for nd in nodes:
        d = nd[1] if nd[0] == "export" else nd; f = d[1] if d[0] == "def" and d[1] in info.fns else None; b = unb(d[2]) if f else None
        cur[0] = f
        if walk(b[2] if f and b[0] == "lam" else d[2] if d[0] == "def" else d, info.locs(f) if f else {}, f):
            raise Refuse("書き込みや装置の読みがあって、消えうる実引数の後ろに、文字・長さの見えない器などの項が続く並びと、そういう並びを計算・比べ・添字の項に置く形は、まだ出せません(実引数が消えると、後ろの項が前の口へ入ります)。並びを、別の関数の本体にしてください")

def lower(nodes):
    """並びを読んだ後の節の並び(直す所が無ければ、元のまま)"""
    LEFT[0] = CAME[0] = False; HIT[0] = PART[0]; EXACT.clear(); STOPS.clear(); RISKS.clear()
    if not S.STRICT_GATES: return nodes
    r = Rows(nodes); whole_items(nodes, r.info); out = r.run()
    if out is not nodes: r.notes()
    if LEFT[0]: stuck(out, r.info)
    return out
