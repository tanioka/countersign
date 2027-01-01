"""sign_where.py — コンパイラが断った所(関数と行)と直し方を、断りの文の下に添える【実装】。
断った時にだけ動く(sign_asm.main_ が、どの出し直しでも断った後に tell を呼ぶ)。出す機械語・断るかどうかには関わらない。
- 所: 同じ源を、節に行の印を付けてもう一度読ませ(sign_asm の SEEK)、断りの例外の積みが、その時に見ていた節の印から行を引く。
- 訳: 初めの読みの断りは、出し直せば出せる形のことがある。断った文だけを残した源が出せれば、残りの文の断りを言う。
- 直し方: 源を書き換えて、それが出せることを確かめてから言う。
見当の付かない時は何も言わない。中の誤りは、断りの文だけを残して黙る(SIGN_TB=1 で見える)。"""
import contextlib, copy, io, linecache, os, re, sys

SHOW = 8                                       # 並べる行の数の上限
MANY = 12                                      # 出し直しがこれより多い源は、文ごとに分けて試さない(もう一度全部を試すと長い)
TRIES = 5                                      # 確かめる直し方の数の上限
DEBUG = os.environ.get("SIGN_TB") == "1"


# ==================== 印 ====================
class At(str):
    """源の行 at・桁 col を持つ、節の札と名前(値は、ただの文字列と同じ)。head は定義の左の名前(行は、その関数の始まりの行)"""
    at = col = 0; head = False
def at_(s, p, head=False): r = At(s); r.at, r.col = p; r.head = head; return r
OWN = []                                       # 印を付けて読んだ源の、いちばん外の文 (始まりの行, 元の節)
def place(x, pos):
    """節 x の、源の中の (行, 桁)。自分に場所が無ければ、中のいちばん前の節の"""
    p = pos.get(id(x))
    if p: return p[1:]
    return next(filter(None, (place(y, pos) for y in x if isinstance(y, (tuple, list)))), None) if isinstance(x, (tuple, list)) else None
def mark(nodes, pos, keep, text):
    """読んだばかりの木の写し。節の札と名前に、書いてあった行を付ける。pos は sign_interp.POS、keep はその節を生かしておく並び、text は源"""
    def go(x, p0):
        if isinstance(x, list):
            r = [] if type(x) is list else copy.copy(x)
            r[:] = [go(y, p0) for y in x]; return r
        if not isinstance(x, tuple) or not x: return x
        own = pos.get(id(x)); p = own[1:] if own else place(x, pos) or p0
        r = tuple(go(y, p) if isinstance(y, (tuple, list)) else y for y in x)
        if type(x) is tuple and type(x[0]) is str and p:
            r = (at_(x[0], p),) + ((at_(x[1], p, x[0] == "def"),) + r[2:] if len(x) > 1 and type(x[1]) is str and x[0] in ("id", "def") else r[1:])
        elif type(x) is not tuple:
            r = type(x)(r)
            if hasattr(r, "__dict__"): r.__dict__.update(x.__dict__)
        if own: pos[id(r)] = own; keep.append(r)
        return r
    rows = split(text); OWN.clear(); keep.extend(nodes)
    for n in nodes:
        l = (place(n, pos) or (0,))[0]
        while l > 1 and rows[l - 1][:1] in ("\t", " ", ""): l -= 1      # 構造体の定義の節は、欄の行しか持たない
        if l: OWN.append((l, n[1] if n[0] == "export" else n))
    return [go(n, None) for n in nodes]
def split(text): return text.replace("\r\n", "\n").replace("\r", "\n").split("\n")


# ==================== 例外の積みから行を引く ====================
def lines(x, cap=20000):
    """節の中の印の行"""
    out, todo = set(), [x[0] if isinstance(x, list) and x and type(x[0]) is At else x]      # 名前の並びは先頭(断りの文が名指す物)だけ
    while todo and cap:
        y = todo.pop(); cap -= 1
        if type(y) is At: out.add(y.at)
        elif isinstance(y, (tuple, list)): todo.extend(y)
    return out - {0}
def program(v):
    """定義の並ぶ、プログラムの木の全体か"""
    return isinstance(v, (list, tuple)) and any(isinstance(y, tuple) and y[:1] == ("def",) for y in v)
def node(v):
    """式の節か、節の並びか、使う所の名前(プログラムの全体は、どこを見ていたかを言わない)"""
    if type(v) is At: return not v.head
    return isinstance(v, (tuple, list)) and bool(v) and not program(v) and (isinstance(v, tuple) or all(isinstance(y, (tuple, list)) for y in v) or type(v[0]) is At and not v[0].head)
def chain(e, stop=None):
    """e と、同じ断りを文を足して投げ直した元の例外。いちばん内から。stop は、読み直しを始めた時に扱っていた例外(読み直しの物ではない)"""
    out = [e]
    while True:
        c = e.__cause__ or e.__context__
        if c is None or c is stop or c in out or not str(c) or str(c) not in str(e): return out[::-1]
        out.append(c); e = c
NAME = re.compile(r"(?<![\w.\"'])[A-Za-z_]\w*")
def names(text, loc):
    return [n for n in dict.fromkeys(NAME.findall(re.sub(r'"(?:[^"\\]|\\.)*"', '""', text))) if n in loc]
def groups(frame, tb):
    """積みの 1 段が、その時に見ていた物の名前。近い順: 走らせていた式 → 同じ行の前 → 囲む if・for の行 → 受け取った口"""
    co, ln, loc = frame.f_code, tb.tb_lineno, frame.f_locals; line = linecache.getline(co.co_filename, ln)
    try:
        a, b, c, d = list(co.co_positions())[tb.tb_lasti // 2]; raw = line.encode("utf-8")      # Python 3.11 から
        here, before = raw[c:d if a == b else None].decode("utf-8", "ignore"), raw[:c].decode("utf-8", "ignore")
    except (AttributeError, IndexError, TypeError): here, before = line, ""
    yield names(here, loc)
    if ";" in before and not re.search(r"\b(if|for|while|elif)\b[^;]*:", before.rsplit(";", 1)[1]) and not re.match(r"\s*(if|for|while|elif)\b", before): before = before.rsplit(";", 1)[1]
    yield names(before, loc)
    deep = len(line) - len(line.lstrip())
    for k in range(ln - 1, co.co_firstlineno - 1, -1):
        if not deep: break
        t = linecache.getline(co.co_filename, k); i = len(t) - len(t.lstrip())
        if t.strip() and t.lstrip()[0] != "#" and i < deep:
            deep = i
            if re.match(r"\s*(if|elif|for|while|with)\b", t): yield names(t, loc)
    yield list(co.co_varnames[:co.co_argcount])
class Place:
    """断った所。lines は源の行、frame はその時の積みの段、nodes は見ていた節"""
    def __init__(self, lines, frame=None, nodes=()): self.lines, self.frame, self.nodes = sorted(lines), frame, list(nodes)
def whole(loc):
    """積みの段が持つプログラムの木。Program の段なら、段が足した関数(`_secm_1` など)も入った木"""
    s = loc.get("self"); p = getattr(getattr(s, "prog", s), "nodes", None)
    return p if program(p) else next((v for v in loc.values() if program(v)), None)
def bodies(loc, tree):
    """(名前, 本体)の並び。見ている段の Program が持つ物(本体は木の写しのことがある)と、木の定義"""
    s = loc.get("self"); b = getattr(getattr(s, "prog", s), "bodies", None)
    return list(b.items() if isinstance(b, dict) else ()) + [(d[1], d[2]) for d in tree or () if isinstance(d, tuple) and d[:1] == ("def",) and len(d) > 2]
def inside(defs, x):
    """節 x(その物)を持つ定義の名前"""
    for name, body in defs:
        todo = [body]
        while todo:
            y = todo.pop()
            if y is x: return str(name)
            if isinstance(y, (tuple, list)): todo.extend(y)
    return None
def above(d, x):
    """木 d の中で、節 x(その物)を持つ、印のあるいちばん小さい節の行。x が無ければ None、印が無ければ空"""
    if d is x: return lines(d)
    if not isinstance(d, (tuple, list)): return None
    r = next((r for y in d if isinstance(y, (tuple, list)) for r in [above(y, x)] if r is not None), None)
    return r if r is None or r else set() if program(d) else lines(d)
def near(d, f):
    """木 d の中の、名前 f を持ついちばん小さい印のある節の行。f が無ければ None、印が無ければ空"""
    if isinstance(d, tuple) and len(d) == 2 and d[0] == "id" and d[1] == f: return {d[1].at} if type(d[1]) is At and d[1].at else set()
    if not isinstance(d, (tuple, list)): return None
    found = None
    for y in (d[2:] if isinstance(d, tuple) and d[:1] == ("def",) else d):
        r = near(y, f)
        if r is not None: found = (found or set()) | r
    if found is None or found: return found
    ls = lines(d); return ls if len(ls) == 1 else set()
def uses(tree, fn):
    """中で作った関数・取り込んだ関数 fn を使う、源の行。使う側も源に無い関数なら、その使う所をたどる"""
    seen, todo = {fn}, [fn]
    while todo:
        f, out = todo.pop(0), set()
        for d in tree:
            hit = near(d, f) if isinstance(d, tuple) and d else None
            if hit: out |= hit
            elif hit is not None and d[0] == "def" and str(d[1]) not in seen: seen.add(str(d[1])); todo.append(str(d[1]))
        if out: return out
    return set()
def find(e, stop=None):
    """断りの例外から、断った所(Place)か None"""
    tree = None
    for x in chain(e, stop):
        tbs, tb = [], x.__traceback__
        while tb: tbs.append(tb); tb = tb.tb_next
        named = getattr(x, "at", None)                 # 断った所が名指した節
        if named is not None:
            ls = lines(named) or next(filter(None, (above(v, named) for tb in reversed(tbs) for v in tb.tb_frame.f_locals.values() if program(v))), None)
            if ls: return Place(ls, None, [named])
        seen, fn, heads = [], None, []                 # 印の無い節と、それを持つ関数、見ていた定義
        for tb in reversed(tbs):
            f = tb.tb_frame; loc = f.f_locals
            for ns in groups(f, tb):
                vs = [loc[n] for n in ns if node(loc.get(n))]
                if any(v[0] in ("def", "lam") for v in vs):      # 定義・関数の節は、引いて来た相手の関数のことが多い: 式の節が無い時だけ見る
                    vs, defs_ = [v for v in vs if v[0] not in ("def", "lam")], [v for v in vs if v[0] in ("def", "lam")]
                    if not any(map(lines, vs)): heads += [(f, defs_)]
                ls = [lines(v) for v in vs]
                if any(ls): return Place(set().union(*ls), f, [v for v, l in zip(vs, ls) if l])
                seen += [v for v in vs if isinstance(v, tuple)]
            tree = tree or whole(loc)
            if seen and not fn: defs = bodies(loc, tree); fn = next(filter(None, (inside(defs, v) for v in seen[:20])), None) if defs else None
            if tree is not None and (seen or heads): break
        for f, vs in heads[:1]:
            ls = [lines(v) for v in vs]
            if any(ls): return Place(set().union(*ls), f, [v for v, l in zip(vs, ls) if l])
        if tree is None: continue
        ls = next(filter(None, (above(tree, v) for v in seen[:20])), None) or (uses(tree, fn) if fn else None)
        if ls: return Place(ls)
    m = re.match(r"([\w$]+)(?: の第 \d+ 引数|: )", str(e))
    if m and tree is not None:
        d = next((d for d in tree if isinstance(d, tuple) and d[:1] == ("def",) and d[1] == m.group(1)), None)
        ls = (lines(d) if d else set()) or uses(tree, m.group(1))
        if ls: return Place(ls)
    return None


# ==================== 読み直し ====================
def bare(argv):
    """argv から、書き出す先を除いた物"""
    out, it = [], iter(argv)
    for a in it:
        if a == "-o": next(it, None)
        elif a.startswith("--elf="): out.append("--target=linux")
        elif a.startswith("--pi-bundle="): out.append("--real-db")
        else: out.append(a)
    return out
def again(argv, src=None, seek=None, quick=False):
    """main をもう一度、黙って呼ぶ。src は代わりに読む源、seek は断りの例外を入れる並び。(終わりの値, 断った読みの並び)
    quick: 直し方を確かめる時。断った時の出し直しを減らし、器の長さが口に合わなければ止まる所の残る物は、駄目とする"""
    import sign_asm as A, sign_interp as S
    cells = [A.SRC_NOW, A.SEEK, A.QUICK, A.MIX_OUT, A.STRICT, A.DVS_ASM, A.DVS_EFF, A.LOOSE_WHY, S.BLANK_OK, S.VEC_SHAPE]; was = [c[0] for c in cells], S.STRICT_GATES, list(A.TRIED)
    A.SRC_NOW[0], A.SEEK[0], A.QUICK[0], A.MIX_OUT[0] = src, seek, quick, io.StringIO(); A.TRIED.clear(); out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()): rc = A.main(bare(argv))
        return rc or int(quick and ".Ltrap_spread" in out.getvalue()), list(A.TRIED)
    finally:
        for c, v in zip(cells, was[0]): c[0] = v
        S.STRICT_GATES = was[1]; A.TRIED[:] = was[2]
def seek(argv, way, why, src=None):
    """旗 way の出し直しを、節に印を付けて読み直し、同じ文 why で断った所(Place)を返す"""
    import sign_asm as A
    cells = A.ways_(); was = [c[0] for c in cells]; got = []
    for c, v in zip(cells, way): c[0] = v
    try: again(argv, src, got)
    finally:
        for c, v in zip(cells, was): c[0] = v
    return find(got[0], sys.exc_info()[1]) if got and A.old_name(str(got[0])) == A.old_name(why) else None


# ==================== どの文の断りか ====================
def ids(x):
    """節の中の名前"""
    out, todo = set(), [x]
    while todo:
        y = todo.pop()
        if isinstance(y, (tuple, list)):
            if isinstance(y, tuple) and len(y) == 2 and y[0] == "id" and isinstance(y[1], str): out.add(str(y[1]))
            else: todo.extend(y)
    return out
def tops():
    """最上位の式の番号"""
    return {i for i, (_, n) in enumerate(OWN) if n[0] not in ("def", "opdef", "import", "importspread")}
def owner(l): return max((i for i, (k, _) in enumerate(OWN) if k <= l), default=0)      # 行 l を持つ、いちばん外の文の番号
def runs(own):
    """文 own を使う、最上位の式の番号"""
    known, todo = set(), [str(OWN[i][1][1]) for i in own if OWN[i][1][0] == "def"]
    while todo:
        f = todo.pop(); known.add(f)
        todo += [str(n[1]) for _, n in OWN if n[0] == "def" and str(n[1]) not in known and f in ids(n[2:])]
    return {i for i in tops() if i in own or ids(OWN[i][1]) & known}
def only(text, keep):
    """源の行 text から、最上位の式のうち keep の番号の物と、それが使う定義だけを残した源(行の番号は変えない)"""
    need, todo = set(), [n for i, (_, n) in enumerate(OWN) if i in keep]
    while todo:
        new = ids(todo.pop()) - need; need |= new; todo += [n[2:] for _, n in OWN if n[0] == "def" and str(n[1]) in new]
    out = list(text)
    for i, (l, n) in enumerate(OWN):
        if n[0] == "def" and str(n[1]) not in need or i in tops() - keep:
            for k in range(l, OWN[i + 1][0] if i + 1 < len(OWN) else len(text) + 1): out[k - 1] = ""
    return "\n".join(out)
def choose(argv, src, why, tried, deep=0):
    """(断りの文, 所, その文だけなら出せるか, 断る文だけを残した源)"""
    first = next((w for w, t in reversed(tried) if t == why), tried[-1][0]); p = seek(argv, first, why, src)
    if p is None or "--list-v2" in argv: return why, p, False, src
    every, at = tops(), {owner(l) for l in p.lines}; keep = runs(at)
    if not keep or keep == every: return why, p, False, src
    text = split(src); own, rest = list(OWN), []
    for w, t in tried[::-1]:                             # 出し直しのうち、ほかの文の所で断った物
        if len(rest) < 3 and t != why and all(t != t_ for t_, _ in rest):
            q = seek(argv, w, t, src)
            if q is not None and not {owner(l) for l in q.lines} & at: rest.append((t, runs({owner(l) for l in q.lines})))
    OWN[:] = own; mine = only(text, keep)
    if not rest and len(tried) > MANY: return why, p, False, mine
    rc, tr = again(argv, mine)
    if rc:
        if tr and tr[-1][1] != why and deep < 2: return choose(argv, mine, tr[-1][1], tr, deep + 1)
        return why, p, False, mine
    for some in [k for _, k in rest if k and k != every] + [every - keep]:
        OWN[:] = own; s = only(text, some); rc, tr = again(argv, s)
        if rc and tr:
            r = choose(argv, s, tr[-1][1], tr, deep + 1) if deep < 2 else (tr[-1][1], seek(argv, tr[-1][0], tr[-1][1], s), False, s)
            if r[1] is not None: return r
    seek(argv, first, why, src); return why, p, True, src


# ==================== 直し方(源の書き換え) ====================
class Text:
    """源の行と、節の書いてある所(行・桁は 0 から)"""
    def __init__(self, text):
        import sign_interp as S
        self.rows, self.pos = text, S.POS
    def start(self, x):
        p = place(x, self.pos); return (p[0], p[1] - 1) if p else None
    def close(self, l, c):
        """行 l の桁 c から始まる、1 つの項の終わり(1 行に収まらなければ None)"""
        s = self.rows[l - 1]; ch = s[c:c + 1]
        if ch in ("(", "[", "{"):
            deep, k = 0, c
            while k < len(s):
                if s[k] == "`": k = s.find("`", k + 1)
                elif s[k] == "\\": k += 1
                elif s[k] in "([{": deep += 1
                elif s[k] in ")]}":
                    deep -= 1
                    if not deep: return k + 1
                if k < 0: return None
                k += 1
            return None
        if ch in ("|", "`"):
            m = "||" if s.startswith("||", c) else ch; k = s.find(m, c + len(m)); return k + len(m) if k >= 0 else None
        if ch == "\\": return c + 2
        m = re.compile(r"[@$~!-]+").match(s, c)
        if m: return self.close(l, m.end())
        m = re.compile(r"[\w.]+").match(s, c); return m.end() if m else None
    def end(self, x):
        """節 x の終わりの (行, 桁)"""
        if isinstance(x, tuple) and x and isinstance(x[0], str):
            p = self.pos.get(id(x))
            if x[0] == "post":
                e = self.end(x[2]); return e and (e[0], e[1] + len(x[1]))
            if p and x[0] in ("block", "norm", "abs", "sec", "id", "lit", "struct"):
                e = self.close(p[1], p[2] - 1); return e and (p[1], e)
        return max(filter(None, (self.end(y) for y in x if isinstance(y, (tuple, list)))), default=None) if isinstance(x, (tuple, list)) else None
    def span(self, x, y=None):
        """節 x(から y まで)の (行, 始まり, 終わり)。2 行にまたがれば None"""
        a, b = self.start(x), self.end(x if y is None else y)
        return (a[0], a[1], b[1]) if a and b and a[0] == b[0] and a[1] < b[1] else None
    def said(self, x, y=None):
        s = self.span(x, y); return self.rows[s[0] - 1][s[1]:s[2]] if s else None
class Fix:
    """直し方。why: 何をするか、edits: [(行, 始まり, 終わり, 新しい文)]、more: 足す関数の行、top: 足す関数の代わりに頭に置く行"""
    def __init__(self, why, edits, more=(), top=False): self.why, self.edits, self.more, self.top = why, edits, list(more), top
    def rows(self, text):
        out = list(text)
        for l, a, b, new in sorted(self.edits, reverse=True): out[l - 1] = out[l - 1][:a] + new + out[l - 1][b:]
        return out
    def before(self): return 1 if self.top else OWN[owner(min(e[0] for e in self.edits))][0]      # 足す行を、どの行の前に置くか
    def source(self, text):
        out = self.rows(text); k = self.before() - 1
        return "\n".join(out[:k] + self.more + ([""] if self.more and not self.top else []) + out[k:])
    def show(self, text):
        out = self.rows(text); ls = sorted({e[0] for e in self.edits})
        return ["  直し方: " + self.why] + ["     + | " + l for l in self.more] + ["  %4d | %s" % (l, out[l - 1]) for l in ls[:SHOW]] + (["       | …(ほか %d 行)" % (len(ls) - SHOW)] if len(ls) > SHOW else [])
def walk(x, up=()):
    """(節, 親の節の並び。近い順)"""
    if isinstance(x, tuple) and x and isinstance(x[0], str): yield x, up; up = (x,) + up
    if isinstance(x, (tuple, list)):
        for y in x:
            if isinstance(y, (tuple, list)): yield from walk(y, up)
def unb(x):
    while isinstance(x, tuple) and x[:1] == ("block",) and len(x) == 2: x = x[1]
    return x
def atom(s): return s if re.fullmatch(r"[\w.]+|\(.*\)|\[.*\]", s) and (s[0] not in "([" or Text([s]).close(1, 0) == len(s)) else "(%s)" % s
def fresh(name):
    """源に無い名前"""
    have = {str(n[1]) for _, n in OWN if n[0] == "def"} | set().union(*(ids(n) for _, n in OWN)); k = 2
    if name not in have: return name
    while name + str(k) in have: k += 1
    return name + str(k)
def params(f):
    """源の関数 f の仮引数。無ければ None"""
    d = next((n for _, n in OWN if n[0] == "def" and n[1] == f), None); return d[2][1] if d and d[2][0] == "lam" else None
def fold(nm, given, call, tail):
    """1 つずつ進む再帰の行。given: 先に渡す口、call: 要素 x の答え"""
    return ["%s : %s[x ~q] ?" % (nm, "".join(g + " " for g in given)), "\t||q|| = 0 : " + call, "\t%s %s" % (atom(call), tail % " ".join([nm] + given + ["q~"]))]
SEC = {"+": "plus", "-": "minus", "*": "times", "/": "div", "%": "mod", "^": "pow", "&&": "band", "||": "bor", ";;": "bxor", "<<": "shl", ">>": "shr"}
def fixes(text, p, why):
    """直し方の候補。どれも、書き換えた源が出せることを確かめてから見せる"""
    t = Text(text); ls = set(p.lines); here = [(x, up) for i in sorted({owner(l) for l in p.lines}) for x, up in walk(OWN[i][1]) if (t.start(x) or (0,))[0] in ls]
    yield from renamed(t, here)
    yield from counted(t, here)
    if "枝の値の種類が揃って" in why: yield from mixed(t, p, here)
    for x, up in here:
        call = up[0] if up and up[0][0] == "seq" and isinstance(up[0][1], list) else None; its = call[1] if call else []
        if x[0] == "post" and x[1] == "~" and x[2][0] in ("block", "id") and call and unb(its[0])[0] == "id" and its[-1] is x:
            ps = params(unb(its[0])[1]); s = t.span(x)
            if ps and s and len(ps) == len(its) - 1 and ps[-1][0] == "destr" and all(q[0] == "name" for q in ps[:-1]):
                yield Fix("`~` で撒かずに、器のまま渡します(最後の括りの口 `[~x]` は、器を丸ごと受けます)", [(s[0], s[2] - 1, s[2], "")])
        if x[0] == "sec" and x[-1] is True and call and its[0] is x and len(its) > 1: yield from mapped(t, x, its)
    if re.search("種類の違う物|裸の口|どの項がどの口に", why):
        near_ = {str(OWN[owner(l)][1][1]) for l in ls if OWN[owner(l)][1][0] == "def"}
        for _, n in OWN:
            for x, _ in walk(n):
                if x[0] == "seq" and isinstance(x[1], list) and unb(x[1][0])[0] == "id" and (unb(x[1][0])[1] in near_ or (t.start(x) or (0,))[0] in ls): yield from raised(t, x)
    if any(tally(x) for x, _ in here):                   # 同じ書き方は全部まとめて直す
        edits = [t.span(x) + ("||%s||" % t.said(tally(x)),) for _, n in OWN for x, _ in walk(n) if tally(x) and t.span(x)]
        yield Fix("文字の比べが成り立ったかを 1 か 0 にするなら、答えの長さを見ます(成り立てば左の文字で長さ 1、外れれば `!_` で長さ 0)", edits)
    yield from handed(t, here)
    m = re.match(r"([\w]+): 値が字面でない定義は", why)
    if m: yield from late(t, m.group(1))
def renamed(t, here):
    """取り込んだファイルにもある名前(どの定義も使えず `!_` になる)を、別の名前にする"""
    import sign_asm as A
    for f in sorted({unb(x)[1] for x, _ in here if x[0] == "id" and x[1] in A.DUP_SAID}):
        to, edits = fresh(f + "2"), []
        for l, n in OWN:
            if n[0] == "def" and n[1] == f: edits.append((l, 0, len(f), to))
            edits += [t.span(x) + (to,) for x, _ in walk(n[2:] if n[0] == "def" else n) if x == ("id", f) and t.span(x)]
        if edits: yield Fix("`%s` は取り込んだファイルにもある名前で、どちらの定義も使えません。別の名前にします" % f, edits)
def counted(t, here):
    """数の文字列に計算を当てた `(int_to_str n) + 1` を、計算してから文字列にする `int_to_str (n + 1)` に"""
    def num(y): y = unb(y); return y[1][1] if y[0] == "seq" and isinstance(y[1], list) and len(y[1]) == 2 and unb(y[1][0]) == ("id", "int_to_str") else None
    for x, up in here:
        if x[0] != "bin" or len(x) != 4 or x[1] not in ("+", "-", "*", "/", "%", "^") or not (num(x[2]) or num(x[3])) or any(unb(y)[0] == "lit" and isinstance(unb(y)[1], str) for y in x[2:]): continue
        s, a, b = t.span(x), t.said(num(x[2]) or x[2]), t.said(num(x[3]) or x[3])
        if s and a and b: yield Fix("数のまま計算してから、`int_to_str` で文字列にします", [s + (("int_to_str (%s %s %s)" if not up or up[0][0] in ("block", "lam", "def", "cases") else "(int_to_str (%s %s %s))") % (a, x[1], b),)])
def tally(x):
    """`(x = c) & 1 | 0` の比べ"""
    a = unb(x[2]) if x[0] == "bin" and x[1] == "|" and unb(x[3]) == ("lit", 0) else ("",)
    return unb(a[2]) if a[:2] == ("bin", "&") and unb(a[3]) == ("lit", 1) and unb(a[2])[0] == "cmp" else None
def handed(t, here):
    """関数の名前を実引数に書いた呼び `tw inc 5` を、`tw $inc 5` にして、受けた側で `@f x` と呼ぶ"""
    for x, _ in here:
        f = unb(x[1][0]) if x[0] == "seq" and isinstance(x[1], list) else ("",); ps = params(f[1]) if f[0] == "id" else None
        if not ps: continue
        got = [(a, q[1]) for a, q in zip(x[1][1:], ps) if q[0] == "name" and unb(a)[0] == "id" and params(unb(a)[1])]
        body = next(n[2][2] for _, n in OWN if n[0] == "def" and n[1] == f[1]); heads = [y[1][0] for y, _ in walk(body) if y[0] == "seq" and isinstance(y[1], list) and y[1][0] in [("id", q) for _, q in got]]
        edits = [t.span(a) + ("$" + t.said(a),) for a, _ in got] + [t.span(h) + ("@" + t.said(h),) for h in heads]
        if got and heads: yield Fix("関数を渡すなら `$名前` と書き、受けた側で `@f x` と呼びます", edits)
def boxed(x):
    """書いてあるだけで器(長さ 2 以上の文字列・並び)と分かる項か。名前は定義をたどる"""
    x = unb(x)
    if x[0] == "id": x = unb(next((n[2] for _, n in OWN if n[0] == "def" and n[1] == x[1]), ("",)))
    return x[0] == "lit" and isinstance(x[1], str) and len(x[1]) > 1 or x[0] == "prod" or x[0] == "seq" and len(x[1]) > 1 and all(unb(y)[0] in ("lit", "neg") for y in x[1])
def raised(t, x):
    """自分の関数の裸の口へ渡した文字列・並びを、`(~x)` で丸ごと渡す"""
    ps = params(unb(x[1][0])[1]) if unb(x[1][0])[0] == "id" else None
    if not ps: return
    edits = [t.span(a) + ("(~%s)" % t.said(a),) for a, q in zip(x[1][1:], ps) if q[0] == "name" and boxed(a) and t.span(a)]
    if edits: yield Fix("裸の口へ渡した文字列・並びは、前から 1 つずつ口に入ります。丸ごと渡すなら `~` を前に付けます", edits)
def mapped(t, x, its):
    """写像の点なし `[f,] 並び`・`[* n,] 並び` を、1 つずつ進む再帰に書く"""
    s, sec, args = t.span(x, its[-1]), t.said(x), t.said(its[1], its[-1])
    if not (s and sec and args): return
    one = len(its) == 2; flow = args if not one or args.endswith("~") else args + "~"
    if x[1] == "mapf":
        f = unb(x[3]); its_ = f[1] if f[0] == "seq" else [f]; g = unb(its_[0])
        if g[0] != "id" or params(g[1]) is not None and len(params(g[1])) != len(its_): return      # 残りの口が 1 つでない関数は写せない
        given = ["k%d" % i if len(its_) > 2 else "k" for i in range(1, len(its_))]; vals = [t.said(y) for y in its_[1:]]; nm, call = fresh(str(g[1]) + "_all"), " ".join([str(g[1])] + given + ["x"])
        rows = unb(next((n[2] for _, n in OWN if n[0] == "def" and unb(its[1]) == ("id", n[1])), ("",)))      # 行の並び `m : a , b` の名前
        if one and not given and rows[0] == "prod":
            at = fresh(str(g[1]) + "_at"); a = t.span(x); b = t.span(its[1])
            ed, more = [a + ("[%s,]" % at,), b + ("[0 ~ %d]" % (len(rows[1]) - 1),)] if a and b else [], ["%s : i ? %s (%s ' (i))" % (at, g[1], unb(its[1])[1])]
            if ed: yield Fix("行の並びは、行の番号へ写します", ed, more)
            ps = params(g[1]); l = next((l for l, n in OWN if n[0] == "def" and n[1] == g[1]), 0); m = re.match(r"\w+ : (\w+) \?", t.rows[l - 1]) if l else None
            if ed and m and ps and len(ps) == 1 and ps[0][0] == "name": yield Fix("行の並びは、行の番号へ写します。行を丸ごと受ける口は `[~%s]` と書きます" % m.group(1), ed + [(l, m.start(1), m.end(1), "[~%s]" % m.group(1))], more)
    elif x[1] in ("left", "right") and x[2] in SEC:
        inner = sec[1:-1].rstrip()[:-1].strip(); given = ["k"]
        vals = [inner[len(x[2]):].strip() if x[1] == "right" else inner[:-len(x[2])].strip()]; nm, call = fresh(SEC[x[2]] + "_all"), "x %s k" % x[2] if x[1] == "right" else "k %s x" % x[2]
    else: return
    if not all(vals): return
    for tail in ("(%s)~", "(%s)"):
        for a in dict.fromkeys((flow, args)):
            yield Fix("写像 `%s` を、1 つずつ進む再帰に書きます" % sec, [s + (" ".join([nm] + [atom(v) for v in vals] + [a]),)], fold(nm, given, call, tail))
    if x[1] == "mapf" and not given: yield Fix("写像 `%s` を、1 つずつ進む再帰に書きます(間に入れる文字列を `, ` にしてあります)" % sec, [s + (nm + " " + flow,)], fold(nm, given, call, "`, ` (%s)"))
def kinds(p):
    """枝の値の種類 [(値の行の集まり, 種類)]。自分を呼ぶ枝と `!_` の枝は除く"""
    loc = p.frame.f_locals if p.frame else {}; s, n, env = loc.get("self"), loc.get("n"), loc.get("env"); out = []
    if not isinstance(n, tuple) or n[:1] != ("cases",) or not hasattr(s, "kind"): return out
    own = next((x[1] for i in sorted({owner(l) for l in p.lines}) for x, _ in walk(OWN[i][1]) if x[0] == "cases" and len(x[1]) == len(n[1])), None)      # 源の枝(段が書き換えて、印の残らない値のため)
    for i, (_, v) in enumerate(n[1]):
        u = unb(v)
        if u == ("id", "__") or u[0] == "seq" and u[1] and unb(u[1][0]) == ("id", loc.get("cf_")): continue
        ls = lines(v) or {q[0] for q in [own and place(own[i][1], sys.modules["sign_interp"].POS)] if q}
        try: out.append((ls, s.kind(v, env)))
        except Exception: pass
    return [(l, k) for l, k in out if k != "?"]
KIND = {"I": "数", "D": "小数", "Q": "数", "L": "数の並び", "G": "小数の並び", "S": "文字列", "C": "文字", "N": "入れ子の並び", "R": "範囲", "V": "Vector"}
def mixed(t, p, here):
    """数の枝と文字列の枝: 数を `int_to_str` で文字列にする"""
    ks = kinds(p); nums = set().union(*(l for l, k in ks if k == "I")) if any(k in ("S", "C") for _, k in ks) else set(); edits = []
    for x, _ in here:
        if x[0] == "cases" and isinstance(x[1], list):
            for _, v in x[1]:
                s, w = t.span(v), t.said(v)
                if s and s[0] in nums and unb(v)[0] != "cases": edits.append(s + ("int_to_str " + atom(w),))
        if x[0] == "bin" and x[1] in ("|", ";") and not edits and nums:
            for a, b in ((x[2], x[3]), (x[3], x[2])):
                if unb(b)[0] == "lit" and isinstance(unb(b)[1], str) and t.span(a): edits.append(t.span(a) + ("(int_to_str %s)" % atom(t.said(a)),))
    std = any(n[0] == "importspread" and "std" in str(n[1]) for _, n in OWN)
    if edits: yield Fix("数を `int_to_str` で文字列にすると、種類が揃います", list(dict.fromkeys(edits)), [] if std else ["std@~"], not std)
def late(t, f):
    """値が走らせる時に決まる定義 `v : @p` を、関数 `v : z ? @p` にして `(v 0)` で使う"""
    d = next((n for _, n in OWN if n[0] == "def" and n[1] == f), None); s = t.start(d[2]) if d and d[2][0] != "lam" else None
    if s is None: return
    edits = [(s[0], s[1], s[1], "z ? ")]
    for _, n in OWN:
        for x, _ in walk(n[2:] if n[0] == "def" else n):
            if x == ("id", f):
                if not t.span(x): return
                edits.append(t.span(x) + ("(%s 0)" % f,))
    if len(edits) > 1: yield Fix("値が走らせる時に決まる定義は、関数にして、使う所で呼びます(使うたびに計算し直します)", edits)


def ends(x):
    """関数の本体 x の、答えになる所の節"""
    x = unb(x); return [y for _, v in x[1] for y in ends(v)] if x[0] == "cases" and isinstance(x[1], list) else [x]
def word(x):
    """節の中の、いちばん前の名前の節"""
    if isinstance(x, tuple) and len(x) == 2 and x[0] == "id": return x
    return next(filter(None, (word(y) for y in x if isinstance(y, (tuple, list)))), None) if isinstance(x, (tuple, list)) else None
def misused(t, p):
    """文字列・並びを答える関数の、答えの所で断った時(答えを数と見て出そうとした): その答えを計算に使った所 [(計算の節, 呼びの節)]"""
    d = OWN[owner(p.lines[0])][1]; v = word(p.nodes[0]) if len(p.nodes) == 1 and isinstance(p.nodes[0], tuple) and p.nodes[0][0] == "seq" else None
    if v is None or type(v[1]) is not At or d[0] != "def" or d[2][0] != "lam" or (v[1].at, v[1].col - 1) not in [t.start(word(y)) for y in ends(d[2][2]) if y[0] == "seq" and word(y)]: return []
    return [(x, a) for _, n in OWN for x, _ in walk(n) if x[0] == "bin" and x[1] in ("+", "-", "*", "/", "%", "^") for a in x[2:4]
            if unb(a)[0] == "seq" and isinstance(unb(a)[1], list) and unb(unb(a)[1][0]) == ("id", d[1]) and t.span(x)]
def advice(t, p, why, here):
    """書き換えて確かめる形にならない時の、言葉だけの直し方"""
    values = {str(n[1]): unb(n[2]) for _, n in OWN if n[0] == "def"}; said = set().union(*(ids(x) for x, _ in here)) if here else set()
    if "いちばん外で定義した、仮引数が 1 つの関数だけです" in why:
        for x, _ in here:
            g = unb(x[3]) if x[0] == "sec" and x[1] == "mapf" else ("",); g, k = (unb(g[1][0]), len(g[1]) - 1) if g[0] == "seq" else (g, 0)
            if g[0] == "id" and params(g[1]) and len(params(g[1])) != k + 1: return "`%s` の口は %d つです。写せるのは、残りの口が 1 つの関数だけです" % (g[1], len(params(g[1])))
    if "文字か文字列かが実行で決まる値の" in why and len(p.nodes) == 1 and isinstance(p.nodes[0], tuple) and type(p.nodes[0][0]) is At:
        k = (p.nodes[0][0].at, p.nodes[0][0].col - 1); a = next((t.said(x) for x, _ in here if x[0] in ("block", "seq") and t.start(x) == k and t.said(x)), None)
        if a: return "`%s` の答えは、1 文字なら文字、長ければ文字列です。計算には使えません。中の 1 文字を使うなら `%s ' 0` と引きます" % (a, atom(a))
    if "長さが見積もれません" in why:
        for x, _ in here:
            if x[:2] == ("bin", "'") and unb(x[2])[0] == "id" and values.get(unb(x[2])[1], ("",))[0] == "prod" and unb(x[3])[0] != "lit":
                return "`%s` から番号で引いた文字列は、長さが走らせる時に決まるので、まだつなげません。続けて出すだけなら、`print` を 2 回に分けます" % unb(x[2])[1]
    if "文字の欄と、数の欄の両方がある" in why: return "文字の欄を、文字の番号の数で持つと出せます(`\\a` は 97)。文字と数を、別々の実引数で渡しても出せます"
    if "構造体を組む呼びで、消えうる実引数" in why: return "構造体は数ではないので、計算には使えません。欄を引いて使います(例: `(mk 3 4) ' x + 1`)"
    if "構造体かもしれない物で、欄の並びが前もって決まらない" in why: return "構造体を受ける口を、括りのない名前の口にすると出せます(例: `f : [~p] ? p` を `f : p ? p` に)"
    makers = [f for f, v in values.items() if v[0] == "lam" and unb(v[2])[0] == "struct"]; boxes = [f for f, v in values.items() if v[0] == "struct"]
    near_ = said | {str(OWN[owner(l)][1][1]) for l in p.lines if OWN[owner(l)][1][0] == "def"}; near_ |= set().union(*(ids(values[f]) for f in near_ if f in values and values[f][0] != "lam"), set())
    f = next((f for f in makers if f in near_), None)
    if f: return "構造体を答える関数(`%s`)は、まだ出せません。欄の値を並べて答え、番号で引くと出せます(例: `mk : a b ? a b` と `(mk 3 4) ' 0`)" % f
    row = next((f for f, v in values.items() if v[0] in ("prod", "seq") and isinstance(v[1], list) and any(unb(y)[0] == "id" and unb(y)[1] in boxes for y in v[1]) and not (v[0] == "seq" and unb(v[1][0])[0] == "id" and params(unb(v[1][0])[1]))), None)
    if row and (row in near_ or near_ & set(boxes)): return "構造体を並べた物(`%s`)は、まだ出せません。欄ごとの並びにすると出せます(例: `names : `ken` , `mai`` と `names ' 1`)" % row
    return None


# ==================== 書き出し ====================
TAGS = {"post": "器を `~` で撒く形", "sec": "点なしの関数 `[+ 1]`・`[* n,]`", "lam": "名前の無い関数 `[x ? …]`", "struct": "構造体", "not": "`!x` か、恒等射 `_`", "abs": "絶対値 `|x|`", "lift": "前置の `~`", "addr": "関数の番地 `$f`",
        "prod": "積 `a , b`", "input": "番地の読み `@p`", "norm": "長さ `||x||`", "cases": "枝", "bnot": "ビットの反転 `!!x`"}
def plain(why, at=False):
    """断りの文の、中の言葉と、中で作った名前を外した物。at: 所を下の行で言うので、関数の名前も外す"""
    m = re.match(r"NEON: .*? / Float の道: (.*)", why, re.S); why = m.group(1) if m else why; have = {str(n[1]) for _, n in OWN if n[0] == "def"}
    why = re.sub(r" ?\[関数 ([^\]]*) の中\]", lambda m: m.group(0) if not at and m.group(1).split("$")[0] in have else "", why)
    m = re.match(r"([A-Za-z_][A-Za-z0-9_$]*): ", why)
    if m and m.group(1).split("$")[0] not in have and not re.fullmatch(r"[GR]\d+", m.group(1)): why = why[m.end():]
    why = re.sub(r"(\w+?)\$[\w$?]+", lambda m: m.group(1), why)
    return re.sub(r"まだ出せない形です\((\w+)\)", lambda m: "まだ出せない形です(%s)" % TAGS.get(m.group(1), m.group(1)), why)
def head(p, alone):
    """場所の 1 行"""
    at = sorted({owner(l) for l in p.lines}); names_ = {i: str(OWN[i][1][1]) for i in at if OWN[i][1][0] == "def"}
    used = {i for i, f in names_.items() if any(f in ids(OWN[j][1][2:] if OWN[j][1][0] == "def" else OWN[j][1]) for j in at if j != i)}      # ほかの行から使われている定義
    out = []
    for i in [i for i in at if i not in used] + sorted(used):
        ls = [l for l in p.lines if owner(l) == i]; where = "%d 行目" % ls[0] if len(ls) == 1 else "%d〜%d 行目" % (ls[0], ls[-1])
        kind = "関数" if i in names_ and OWN[i][1][2][:1] == ("lam",) else "定義"
        out.append(("%s `%s` の %s" % (kind, names_[i], where)) if i in names_ else where)
    if not out: return ""
    return "  場所: " + out[0] + ("(使っている%s)" % "、".join(out[1:]) if len(out) > 1 else "") + ("。ここだけなら出せます。ほかの式と合わせた時に断ります" if alone else "")
def show(text, ls, notes=None, caret=None):
    """源の行。notes は行 → 右に書く言葉、caret は (行, 桁)"""
    out = []
    for n in ls[:SHOW]:
        if not 0 < n <= len(text): continue
        out.append("  %4d | %s%s" % (n, text[n - 1], "      ← " + notes[n] if notes and notes.get(n) else ""))
        if caret and caret[0] == n and 0 < caret[1] <= len(text[n - 1]): out.append("       | " + "".join(c if c == "\t" else " " for c in text[n - 1][:caret[1] - 1]) + "^")
    return out + (["       | …(ほか %d 行)" % (len(ls) - SHOW)] if len(ls) > SHOW else [])
def tell(argv, src, why, tried):
    """(断りの文, 下に添える行)"""
    out = []
    try:
        why, p, alone, part = choose(argv, src, why, tried)
        if p is None: return plain(why), out
        text = split(src); t = Text(text); bad = misused(t, p) if why.startswith("リスト・文字列・文字を値として使う形(返す・足す・比べる)") else []
        if bad:                                          # 答えを使う側の誤り: 断った関数でなく、使った所を言う
            x, a = bad[0]; k = t.start(a); ls = sorted({t.span(x)[0] for x, _ in bad})
            return plain(why, True), [head(Place(ls), False)] + show(text, ls, None, (k[0], k[1] + 1) if len(ls) == 1 else None) + [
                "  直し方: `%s` の答えは文字列か並びです。計算には使えません(1 文字の文字列なら文字の計算、ほかは `!_`)。中の 1 つを使うなら `%s ' 0` と引きます" % (t.said(unb(a)), atom(t.said(a)))]
        one = [v for v in p.nodes if isinstance(v, tuple) and type(v[0]) is At and v[0].col]
        ks = kinds(p) if "枝の値の種類が揃って" in why else []; p.lines = sorted(set(p.lines).union(*(ls for ls, _ in ks)))      # 値の決まった枝は、印が消えていることがある
        caret = (one[0][0].at, one[0][0].col) if len(one) == 1 and p.lines == [one[0][0].at] else None
        notes = {l: "と".join(dict.fromkeys(KIND.get(k, k) for ls, k in ks if l in ls)) for l in p.lines}
        out = [head(p, alone)] + show(text, p.lines, notes, caret); said = plain(why, True); rows = split(part)
        if "--list-v2" in argv: return said, out          # 読みの違いを確かめる段は、源を書き換えて呼べない
        for f in list(fixes(rows, p, why))[:TRIES]:
            if again(argv, f.source(rows), quick=True)[0] == 0: return said, out + f.show(rows)
        say = advice(t, p, why, [(x, up) for i in sorted({owner(l) for l in p.lines}) for x, up in walk(OWN[i][1]) if (t.start(x) or (0,))[0] in p.lines])
        return said, out + (["  直し方: " + say] if say else [])
    except Exception:                                  # 案内の補助。失敗しても、断りの文はそのまま出す
        if DEBUG: raise
        return why, out
