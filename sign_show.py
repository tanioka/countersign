"""sign_show.py — 試験用の印字(SIGN_SHOW_LAST=1)で、数でない欄のある構造体の答えを、欄の名前を付けて出す

【仕様】コンパイルしたプログラムは、最後の行の値を出さない(value_spec V9)。ここは、インタープリタの答えと比べるための印字だけの段で、ふつうのプログラムには働かない。
【実装】欄が数だけの構造体は、葉の値を並べた 1 本の器で持つので、sign_asm の印字が名前を付ける。文字列・文字・器・`!_` の欄があると、1 本の器には並べられない
(並べると `x : 1 2` と `y : 4` が `1 2 4` に繋がる)。最後の行がそういう構造体の名前 `p` なら、葉の欄を並べた積に直し(fields)、要素の印(数・文字列・器)を見て、欄の名前を付けて
出す(printer)。欄が全部字面なら字面の積、ほかは欄を 1 つずつ引いた積 `(p ' a) , (p ' b) , …`。積の要素にまだ置けない物(メモリから読んだ値など)は、積を出す所が断る。
綴りは docs/external_form.md。
"""
import os
import sign_interp as S

SHAPE = [None]      # いま出しているプログラムの、直した最後の行の形(fields の答え。無ければ None)


def unb(x):
    while isinstance(x, tuple) and len(x) == 2 and x[0] == "block" and isinstance(x[1], tuple): x = x[1]
    return x


def fields(nodes, old=str):
    """(木, 形)。最後の行が、数でない欄のある構造体の名前なら、葉の欄を並べた積に直した木と、その形。ほかは、そのままと None。old: 名前を元の綴りに戻す関数。
    形は [(欄の名前, 葉の印か、下の構造体の形)]。葉の印は "値"(要素の印を見て出す)・"無"(いつも `!_`)・(前, 後)(文字と 1 文字の文字列。頭の 1 文字を、前と後の綴りで挟む)"""
    if os.environ.get("SIGN_SHOW_LAST") != "1" or not nodes or unb(nodes[-1])[:1] != ("id",) or any(n[0] == "opdef" for n in nodes): return nodes, None
    defs = {}
    for n in nodes:
        d = n[1] if n[0] == "export" else n
        if d[0] == "def" and isinstance(d[1], str): defs[d[1]] = d[2]
    def follow(x, env):
        """名前をたどった右辺と、そこで見える欄。欄の名前は、外の名前より先に見える"""
        x = unb(x); seen = []
        while x[:1] == ("id",) and (x[1] in env or x[1] in defs):
            at = env[x[1]] if x[1] in env else (defs[x[1]], {})
            if any(at[0] is y for y in seen): break           # 輪
            seen.append(at[0]); x, env = unb(at[0]), at[1]
        return x, env
    def literal(x, env):
        x, env = follow(x, env); return x[:1] == ("lit",) or x[:1] == ("neg",) and literal(x[1], env) or x[:1] in (("seq",), ("prod",)) and all(literal(y, env) for y in x[1])
    def plain(x, env):
        """字面 x の中の名前を、その右辺に置き換えた物。文字の混ざる並びは、1 つの文字列にする"""
        x, env = follow(x, env)
        if x[0] == "bin": x = x[:2] + (plain(x[2], env), plain(x[3], env)); v = value(x); return ("seq", [("lit", n) for n in v]) if isinstance(v, list) and len(v) > 1 and all(type(n) is int for n in v) else x
        if x[0] == "neg": y = plain(x[1], env); return ("lit", -y[1]) if y[:1] == ("lit",) and type(y[1]) is int and len(y) == 2 else x      # 積の字面の読みは、符号の付いた数と器の混ざる積を、まだ読めない
        if x[0] not in ("seq", "prod"): return x
        ys = [plain(y, env) for y in x[1]]; x = (x[0], [("block", y) if y[0] in ("seq", "prod") else y for y in ys]); v = value(x) if x[0] == "seq" else None
        return ("lit", str(v)) if isinstance(v, str) else x
    def value(x):
        try: return S.quiet_ev(x, S.Env())
        except Exception: return None
    def used(nm, x): return isinstance(x, (tuple, list)) and (tuple(x[:2]) == ("id", nm) or any(used(nm, y) for y in x))
    top, env0 = follow(nodes[-1], {}); leaves = []; single = [False]
    if top[:1] != ("struct",): return nodes, None
    def walk(fs, box, env):
        out = []; here = dict(env); here.update((nm, (v, here)) for nm, v in fs)
        for nm, v in fs:
            mine = {k: w for k, w in here.items() if k != nm}; mine.update({nm: env[nm]} if nm in env else {})      # 欄の右辺の自分の名前は、外の名前
            x, e = follow(v, mine); at = ("block", ("bin", "'", box, ("id", nm)))
            if x[:1] == ("struct",): single[0] |= len(x[1]) == 1 or len(fs) == 1; out.append((old(nm), walk(x[1], at, e))); continue      # 欄が 1 つの構造体は、値 1 つと見分けられない
            word = str(x[1]) if x[:1] == ("lit",) and isinstance(x[1], str) else None
            flat = literal(x, e) or x[:2] == ("bin", "~") and literal(x[2], e) and literal(x[3], e)      # 字面か、字面の範囲 `[1 ~ 3]`
            never = x[:1] == ("cmp",) and all(literal(y, e) for y in x[1]) and isinstance(value(x), S._Unit)      # 外れる字面の比べ `(3 < 2)`
            mark = "無" if never else "値" if word is None or len(word) > 1 else ("\\", "") if isinstance(x[1], S.Char) else ("`", "`")
            leaves.append((mark, word, plain(x, e) if flat else None, at, word is not None or never or flat and x[0] not in ("lit", "neg"))); out.append((old(nm), mark))
        return out
    shape = walk(top[1], unb(nodes[-1]), env0)
    if not single[0] and not any(odd for *_, odd in leaves): return nodes, None      # 数だけの欄は、sign_asm の印字が名前を付ける
    whole = all(mark != "値" or x is not None for mark, _, x, _, _ in leaves); new = []; out = []
    for mark, word, x, at, _ in leaves + [("字", "_", None, None, None)]:      # 終わりの文字列は、数だけの積にならないための物(数だけの積は、要素の印の無い 1 本の器になる)
        if mark == "無": out.append(("lit", 0))
        elif mark == "値": out.append(("block", x) if whole else at)
        elif whole: out.append(("lit", word + "_"))
        else: new.append(("def", "show_s%d" % len(new), ("lit", word + "_"))); out.append(("id", new[-1][1]))      # 名前と文字列の字面の混ざる積と、1 文字の文字列を置いた積は、まだ出せない
    name = unb(nodes[-1])[1]; rest = [n for n in nodes[:-1] if n[:2] != ("def", name)]
    return (rest if whole and not used(name, rest) else nodes[:-1]) + new + [("prod", out)], shape      # 欄を字面で並べて、ほかで使わない定義は要らない


STOP = [".Lshowx:", "\twfi  // 欄の数と合わない(消えた欄か、繋がった欄がある)。違う物を出さずに止まる", "\tb .Lshowx"]


def text(t, wide):
    """字面の綴りを標準出力へ出す命令の並び"""
    out = []
    for c in map(ord, t) if wide else t.encode("utf-8"): out += ["\tmov x0, #%d" % c, "\tbl _sign_putc"]
    return out


def printer(wide):
    """直した最後の行の印字。x0 = 要素の表({印の付いた番地, 長さ} の並び)、x1 = 要素の数。葉の欄が書いた順に並び、最後は捨てる文字列。
    _sign_pn_one(x19 = 番地、x20 = 長さ の 1 つを出す)は x21・x22 を壊し、x23 より上を保つ"""
    at = [0]
    def walk(shape):
        out = []
        for i, (nm, sub) in enumerate(shape):
            out += text((", " if i else "[") + nm + ": ", wide)
            if isinstance(sub, list): out += walk(sub); continue
            k = at[0]; at[0] += 1
            if sub == "無": out += text("!_", wide); continue
            out += ["\tldr x19, [x23, #%d]" % (16 * k), "\tldr x20, [x23, #%d]" % (16 * k + 8), "\tlsr x22, x19, #3", "\tlsl x22, x22, #3"]
            if sub != "値": out += text(sub[0], wide) + ["\tldr w0, [x22]" if wide else "\tldrb w0, [x22]", "\tbl _sign_putc"] + text(sub[1], wide)
            else: out += ["\ttbz x19, #0, .Lshow%d" % k, "\tldr x0, [x22]", "\tbl _sign_put_int", "\tb .Lshow%de" % k, ".Lshow%d:" % k, "\tbl _sign_pn_one", ".Lshow%de:" % k]
        return out + text("]", wide)
    body = walk(SHAPE[0])
    return ["// 欄に数でない値のある構造体を `[a: `ab`, b: 7]` の綴りで 1 行(試験用の印字。sign_show.py)", "_sign_print_struct:",
            "\tadrp x27, _sign_pn_stack", "\tadd x27, x27, :lo12:_sign_pn_stack", "\tadd x27, x27, #2048", "\tmov x28, x30", "\tmov x23, x0",
            "\tcmp x1, #%d" % (at[0] + 1), "\tb.eq .Lshow", *STOP, ".Lshow:", *body, *text("\n", wide), "\tmov x30, x28", "\tret", ""]


def chars(shape, wide):
    """欄が文字だけの構造体(1 本の文字列で持つ。x0 = 先頭、x1 = 文字の数)を `[x: \\a, y: \\b]` の綴りで 1 行。0 文字なら `!_`"""
    at = [0]
    def walk(sh):
        out = []
        for i, (nm, sub) in enumerate(sh):
            out += text((", " if i else "[") + nm + ": ", wide)
            if sub is not None: out += walk(sub); continue
            out += text("\\", wide) + ["\tldr w0, [x19, #%d]" % (4 * at[0]) if wide else "\tldrb w0, [x19, #%d]" % at[0], "\tbl _sign_putc"]; at[0] += 1
        return out + text("]", wide)
    body = walk(shape)
    return ["// 欄が文字だけの構造体を `[x: \\a, y: \\b]` の綴りで 1 行(試験用の印字。sign_show.py)", "_sign_print_str:", "\tmov x22, x30", "\tmov x19, x0", "\tcmp x1, #%d" % at[0], "\tb.eq .Lshow",
            "\tcbnz x1, .Lshowx", *text("!_", wide), "\tb .Lshowe", *STOP, ".Lshow:", *body, ".Lshowe:", *text("\n", wide), "\tmov x30, x22", "\tret", ""]
