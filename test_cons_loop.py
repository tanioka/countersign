#!/usr/bin/env python3
"""test_cons_loop.py — 並びの最後に自分を呼んで撒く再帰 `e (f t)~` を、機械語が輪で出す(写像 `[f,] xs` の補助も)。長い器でもスタックに積まない
【実装】答えは、呼びを積む形(--no-consloop)とインタープリタの両方と同じ。変わるのは、使うスタックの量と速さだけ
- 例: 答えを名指しした例。--strict で、インタープリタ = 輪 = 呼びのまま = 書いた答え
- 端: 字面の番号で引く `v ' k` と、残り `v ' k~`。長さ 1〜5 の器・範囲・文字列 × 番号 -6〜6。範囲は刻みと向きも変える。答えは Python で数える
- 小数: Float のリストを組む再帰(模擬機 a64emu で走らせて、ビット列を読む)
- 長さ: 5,000 個・20,000 個の器と範囲を写す。答えが正しく、使うスタックが「答えの器の分 + 少し」に収まる(要素ごとの呼びなら 64 バイト以上)
- 打切: 底に届かない再帰・スタックに入らない長さは、その行だけ `!_` にして知らせ、次の行は走る(value_spec V10・V11)
- 乱: 種を決めて作った再帰。3 つの答えが同じか、断るか
使い方: python3 test_cons_loop.py [例|端|小数|長さ|打切|乱 [件数] [種]] …"""
import contextlib, io, multiprocessing as mp, os, random, struct, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import test_slots as T
import sign_asm as A, sign_interp as S, a64emu
MEM = "0x10000 # %d\n"; B = "b : n ?\n\tn > 0 : n (b (n - 1))~\n\t0\n\n"; G = "g : n ? n (n * 2)\n"; EV = "ev : n ?\n\tn % 2 = 0 : n\n\n"
CASE = [("d : [h ~t] ? (h * 2) (d t)~\n\nd (1 2 (@0x10000))", "[2, 4, 6]"), (B + "b (@0x10000)", "[3, 2, 1, 0]"),
        # 底の枝: 字面・受けた器・ほかの関数の答え・`!_`
        ("f : [h ~t] ?\n\t||t|| = 0 : 7 8\n\th (f t)~\n\nf (1 2 (@0x10000))", "[1, 2, 7, 8]"), ("f : k [h ~t] ?\n\t||t|| = 0 : k\n\th (f k t)~\n\nf 9 (1 2 (@0x10000))", "[1, 2, 9]"), ("f : [h ~t] ?\n\th > 2 : t\n\th (f t)~\n\nf (1 2 (@0x10000) 9 8)", "[1, 2, 9, 8]"),
        ("id : [~v] ? v\nf : [h ~t] ?\n\t||t|| = 0 : (id h 8)\n\th (f t)~\n\nf (1 2 (@0x10000))", "[1, 2, 3, 8]"),
        (G + "f : [h ~t] ?\n\t||t|| = 0 : g h\n\th (f t)~\n\nf (1 2 (@0x10000))", "[1, 2, 3, 6]"), ("f : [h ~t] ?\n\th > 2 : 3 < 2\n\th (f t)~\n\nf (1 2 (@0x10000) 9)", "[1, 2]"),
        # 要素が消える・2 つ以上・ほかの器を先に撒く・前の要素が組む呼び
        (EV + "f : [h ~t] ? (ev h) (f t)~\n\nf (1 2 (@0x10000) 4)", "[2, 4]"), (EV + "f : [h ~t] ? h (ev h) (h * 10) (f t)~\n\nf (1 (@0x10000) 4)", "[1, 10, 3, 30, 4, 4, 40]"),
        (G + "f : [h ~t] ? (g h)~ (f t)~\n\nf (1 (@0x10000) 4)", "[1, 2, 3, 6, 4, 8]"), (G + "f : [h ~t] ? (g h)~ 0 (g 5)~ (f t)~\n\nf (1 (@0x10000))", "[1, 2, 0, 5, 10, 3, 6, 0, 5, 10]"),
        # 飛ばす枝(ふつうの末尾の呼び)と混ざる・実引数が入れ替わる・回っても変わらない式(輪の外へ出した式)が、次の回で変わる
        ("f : [h ~t] ?\n\t||t|| = 0 : h\n\th > 2 : f t\n\th (f t)~\n\nf (1 (@0x10000) 2 5)", "[1, 2, 5]"), ("f : a c n ?\n\tn < 1 : a c\n\ta (f c a (n - 1))~\n\nf 1 2 (@0x10000)", "[1, 2, 1, 2, 1]"),
        ("f : n k ?\n\tn < 1 : 0\n\tk * 3 > 20 : f (n - 1) k\n\tn (k * 3) (f (n - 1) (k + (@0x10000)))~\n\nf 4 1", "[4, 3, 3, 12, 0]"),
        # 範囲を食う・刻みつき・逆向き・一度に 2 つ食う
        ("f : [h ~t] ? (h * h) (f t)~\n\nf [1 ~ (@0x10000)]", "[1, 4, 9]"), ("f : [h ~t] ? h (f t)~\n\nf [9 ~+ -2 ~ (@0x10000)]", "[9, 7, 5, 3]"), ("f : [h ~t] ? h (f (t ' 1~))~\n\nf [1 ~ (@0x10000)]", "[1, 3]"),
        ("f : n ? [* 2,] [1 ~ n]\n\nf (@0x10000)", "[2, 4, 6]"), ("f : [~v] ? [> 1,] v\n\n||f [1 ~ (@0x10000)]||", "2"),
        # 文字列(前の項が組む呼びの時も)
        ("f : [c ~t] ?\n\t||t|| = 0 : `z`\n\tc \\- (f t)\n\nf `abcd`", "`a-b-c-z`"), ("up : c ? c - 32\n[up,] `abca`", "`ABCA`"),
        ("std@~\n\njn : [h ~t] ?\n\t||t|| = 0 : (int_to_str h)\n\t(int_to_str h) `, ` (jn t)\n\njn (1 (@0x10000) 25)", "`1, 3, 25`"),
        # 組んだ器を読んで回る(回るたびに捨てる)
        ("m : 1 2 , 3 4\ng : a n ?\n\tn < 1 : ||m a||\n\tg a (n - 1)\n\ng 1 (@0x10000)", "3"),
        (G + "f : [h ~t] ? ([+] (g h)) (f t)~\n\nf (1 2 (@0x10000))", "[3, 6, 9]")]
def go(p):
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()      # 働き手ごとに別のフォルダ
    src, want = p; w = T.interp(src + "\n"); r = []
    for on in (True, False): A.CONSLOOP[0] = on; r.append(T.comp(src + "\n"))
    A.CONSLOOP[0] = True; no = [c == "罠" or c.startswith("断り") or c.startswith("sign: stopped") for c in r]
    return src, want, w, r, all(T.norm(c) == T.norm(w) == T.norm(want) for c in r), no[0]
def plain(v):
    """答えの印字を、数の並びか文字列に(長さ 1 の器 `[2]` と 2、`\\a` と `a` は、同じ物の見せ方の違い)"""
    v = T.norm(v).strip().replace("[]", "__")
    if v[:1] == "\\": return v[1:]
    if v[:1] == "`": return v[1:-1]
    try: return [float(x) for x in v.strip("[]").split(",")]
    except ValueError: return v
def both(p):
    """乱数の源: 小数も動く模擬機 a64emu で、輪と呼びのままを走らせる"""
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()
    src, _ = p; w = T.interp(src + "\n"); r = []; A.CONS_STEPS[0] = 1 << 12
    for opts in ((), ("--no-consloop",)): r.append(shown(src + "\n", opts)); A.CONSLOOP[0] = True
    no = [c.startswith(("断り", "止")) for c in r]
    if w.startswith("断り"): return src, None, w, r, no[0] == no[1] and (no[0] or r[0] == r[1]), no[0]      # インタープリタが走らせながら断る形(G7)を、機械語は見分けない: 2 つの機械語だけを比べる
    return src, None, w, r, all(n or plain(c) == plain(w) for c, n in zip(r, no)) and no[0] <= no[1], no[0]
# ---- 長さ: 写す物 × 出どころ。答えは Python で数える
KINDS = [("[* 2,] V", lambda x: 2 * x), ("[> 40,] V", lambda x: x if x > 40 else None), ("[inc,] V", lambda x: x + 1), ("[ev,] V", lambda x: x if x % 2 == 0 else None), ("[10 /,] V", lambda x: 10 // x if x else None), ("d V", lambda x: x * 3)]
DEFS = {"inc": "inc : n ? n + 1\n", "ev": EV, "d ": "d : [h ~t] ? (h * 3) (d t)~\n"}
def edges():
    """(源, 答え)。番地 0x10000 の n が、器の長さか範囲の終わりを決める"""
    out = []; ks = range(-6, 7); at = "".join(" (v ' %d)" % k for k in ks); got = lambda xs: [xs[k] for k in ks if -len(xs) <= k < len(xs)]
    for n in range(1, 6):
        lo = n - 3 * n + 2
        for src, xs in (("(b (@0x10000))", list(range(n, -1, -1))), ("[1 ~ (@0x10000)]", list(range(1, n + 1))), ("[(@0x10000) ~ 1]", list(range(n, 0, -1))), ("[%d ~+ 3 ~ (@0x10000)]" % lo, list(range(lo, n + 1, 3))), ("[9 ~+ -2 ~ (@0x10000)]", list(range(9, n - 1, -2)))):
            out.append((MEM % n + B + "f : [~v] ?%s 77\n\nf %s" % (at, src), got(xs) + [77]))
            for k in (1, 2, 3): out.append((MEM % n + B + "f : [~v] ? ||v ' %d~|| 5 ((v ' %d~) ' 0) 77\n\nf %s" % (k, k, src), [max(len(xs) - k, 0), 5] + xs[k:k + 1] + [77]))
        t = "abcde"[:n]; out.append((MEM % n + "s : `%s`\nf : [~v] ?%s `z`\n\nf s" % (t, at), "".join(got(t)) + "z"))
    return out
def edge(p):
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()
    src, want = p; w = T.interp(src + "\n"); c = shown(src + "\n", ()); want = str(want) if isinstance(want, list) else "`%s`" % want
    return src, want, w, c, T.norm(c) == T.norm(w) == T.norm(want), c.startswith(("断り", "止"))
FLOAT = [("f : [h ~t] ? (h + 0.5) (f t)~\n\nf (1 (@0x10000))", [1.5, 3.5]), ("f : [h ~t] ?\n\t||t|| = 0 : 0.25 8.5\n\t(h / 2.0) (f t)~\n\nf [1 ~ (@0x10000)]", [0.5, 1.0, 0.25, 8.5]), ("f : [h ~t] ? (h > 1.0 & h) (h * 2.0) (f t)~\n\nf (0.5 1.5)", [1.0, 1.5, 3.0])]
def float_(p):
    src, want = p; r = []
    for opts in ((), ("--no-consloop",)):
        x, why = machine(src + "\n", opts, floats=True); A.CONSLOOP[0] = True
        r.append(x if x is not None else why)
    return src, want, None, r, r == [want, want], any(isinstance(x, str) for x in r)
def shown(src, opts):
    """機械語の答えを、インタープリタの印字の形で"""
    m, why = machine(src, opts, 6_000_000, raw=True)
    if m is None: return "断り " + why
    m, why, k = m; x, n = m.r[0], m.r[1]
    if why != "ret": return "止 " + str(why)[:80]
    w = lambda a: int.from_bytes(bytes(m.mem.get(a + i, 0) for i in range(8)), "little"); d = lambda b: 0.0 if b == 1 << 63 else struct.unpack("<d", struct.pack("<Q", b))[0]
    if k in "LG": return "[%s]" % ", ".join(str(a64emu.s64(w(x + 8 * i)) if k == "L" else d(w(x + 8 * i))) for i in range(n)) if n else "__"
    if k == "S": return "`%s`" % bytes(m.mem.get(x + i, 0) for i in range(n)).decode() if n else "__"
    if k == "C": return "__" if x in (0, 1 << 63) else "`%s`" % chr(x)      # 打ち切った行の文字は、Int と同じ印
    if k not in "ID": return "止 種類 " + k
    return "__" if x == 1 << 63 and m.r[2] != 0x56 else str(d(x) if k == "D" else a64emu.s64(x))
def machine(src, opts=(), lim=400_000_000, floats=False, raw=False):
    f = tempfile.mkdtemp() + "/s.sn"; open(f, "w", encoding="utf-8").write(src); o, e = io.StringIO(), io.StringIO(); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = True
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([f, "--no-lint", "--strict", *opts])
    if rc: return None, e.getvalue()[-300:]
    m = a64emu.Emu(o.getvalue(), b"", lim); sp0 = low = m.sp
    if raw: why = m.run(); return (m, why, o.getvalue().split("// TOPKIND: ")[1][:1]), ""
    class Mem(dict):                                       # いちばん下に書いた番地(スタックだけ)を覚える
        def __setitem__(self, k, v):
            nonlocal low
            if k < low and k > 0x60000000: low = k
            dict.__setitem__(self, k, v)
    m.mem = Mem(m.mem); why = m.run(); x = m.r[0]
    if floats: return ([struct.unpack("<d", bytes(m.mem[x + 8 * i + j] for j in range(8)))[0] for i in range(m.r[1])] if why == "ret" else why), ""
    return (why, x - (1 << 64) if x >> 63 else x, sp0 - low), ""
def long_(p):
    k, rule, n = p; text, fn = KINDS[k]; e = text.replace("V", "v"); xs = list(range(1, n + 1)) if rule else list(range(n, -1, -1)); out = [y for y in map(fn, xs) if y is not None]
    src = MEM % n + "".join(d for k, d in DEFS.items() if k in text) + "f : [~v] ? [+] (%s)\n" % e + (B + "f (b (@0x10000))\n" if not rule else "\nf [1 ~ (@0x10000)]\n")
    r, why = machine(src); most = 8 * n * 2 + 2000                      # 元の器と答えの器(8 バイトずつ)と、決まった数の枠
    ok = r is not None and r[0] == "ret" and r[1] == sum(out) and r[2] <= (most if not rule else 8 * n + 2000)
    return "%s %s %d 個" % (text, "範囲" if rule else "器", n), sum(out), None, r or why, ok, False
LONG = [(k, rule, 5000) for k in range(len(KINDS)) for rule in (0, 1)] + [(0, 1, 20000), (3, 0, 20000)]
# ---- 打ち切り
CUT = "information resource-work"
STOP = [("何も書かずに回り続ける", MEM % 3 + "f : n ? (n > 100 & n) (f (n - 1))~\n\n||f (@0x10000)||\n7", True), ("書きながら回り続ける", MEM % 3 + "f : n ? n (f (n - 1))~\n\n||f (@0x10000)||\n7", True),
        ("長すぎる範囲", MEM % 10 ** 12 + "f : [~v] ? [+] ([* 2,] v)\n\nf [1 ~ (@0x10000)]\n7", True), ("長すぎる範囲(定義の行)", MEM % 10 ** 12 + "a : [+] ([* 2,] [1 ~ (@0x10000)])\n\na\n7", True), ("長すぎる範囲を読む定義を、ほかの定義が読む", MEM % 10 ** 12 + "sm : [~v] ? [+] v\na : sm ([* 2,] [1 ~ (@0x10000)])\nb : a + 1\n\nb", False), ("`|` でも受けない", MEM % 10 ** 12 + "f : [~v] ? ||[* 2,] v||\n\n(f [1 ~ (@0x10000)]) | 5", False),
        ("見積もった置き場に入らない写像", MEM % 9000 + "f : a ? [* 2,] [1 ~ (@a)]\n\n||f 0x10000||", False)]
def stop_(p):
    name, src, next_ = p; import emu_cpu
    f = tempfile.mkdtemp() + "/s.sn"; open(f, "w", encoding="utf-8").write(src + "\n"); o, e = io.StringIO(), io.StringIO(); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = True; env = os.environ.get("SIGN_SHOW_LAST"); os.environ["SIGN_SHOW_LAST"] = "1"
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([f, "--no-lint", "--strict", "--target=linux"])
    finally: os.environ.pop("SIGN_SHOW_LAST") if env is None else None
    if rc: return name, None, None, "断り " + e.getvalue()[-300:], False, True
    c = emu_cpu.Cpu(o.getvalue())
    try: c.run("_start", 30_000_000)
    except BaseException as x: return name, None, None, repr(x)[:200], False, False
    ls = c.out.decode().strip().split("\n"); ok = c.exit == 0 and sum(l.startswith(CUT) for l in ls) == 1 and ls[-1] == ("7" if next_ else "__")
    return name, "知らせ 1 つと " + ("7" if next_ else "!_"), None, "\n".join(ls), ok, False
# ---- 乱数の再帰
HELP = {"ev": EV, "inc": "inc : n ? n + 1\n", "dv": "dv : n ? 10 / n\n", "pr": "pr : n ? n (n * 2)\n", "id": "id : [~v] ? v\n", "ln": "ln : [~v] ? ||v||\n", "up": "up : c ? c - 32\n", "kp": "kp : c ? (c != \\b) & c\n", "b": B}
def rnd(r):
    kind = r.choice("LLLLSF"); src = r.choice(["str", "str", "int", "list"] if kind == "S" else ["list", "rule", "int", "both", "two", "str"]); use = set()
    def E(names, d=0):                                     # 数の式
        a = lambda: r.choice(names + ["1", "2", "(@0x10000)"] + names); k = r.randrange(14 if d < 2 else 3)
        if k < 5: return a()
        if k < 8: return "(%s %s %s)" % (E(names, d + 1), r.choice(("+", "-", "*")), E(names, d + 1))
        if k == 8: return "(%s / %s)" % (E(names, d + 1), a())
        if k == 9: return "(%s > %s & %s)" % (a(), a(), E(names, d + 1))
        if k == 10: return "((%s %% 2 = 0) & %s)" % (a(), a())
        h = ("ev", "inc", "dv")[k - 11]; use.add(h); return "(%s %s)" % (h, a())
    base = "||t|| = 0"
    if src in ("list", "rule"): ps = ["[h ~t]"]; names = ["h"]; rec = ["(t ' 1~)" if r.random() < .15 else "t"]
    elif src == "str": ps = ["[c ~t]"]; names = []; rec = ["t"]
    elif src == "int": ps = ["n"]; names = ["n"]; rec = ["(n - 1)"]; base = r.choice(("n < 1", "n = 0", "n < 2"))
    elif src == "both": ps = ["n", "[h ~t]"]; names = ["n", "h"]; rec = [r.choice(("n", "(n + 1)", "h", "(n - 1)")), r.choice(("t", "t", "t", "t", "(id t~)"))]
    else: ps = ["[h ~t]", "k"]; names = ["h", "k"]; rec = ["t", r.choice(("k", "(k + h)", "h", "(k - 1)", "(ev k)"))]
    use |= {k for k in ("ev", "id") if any("(%s " % k in x for x in rec)}; call = "(f %s)" % " ".join(rec)
    def ch():
        k = r.randrange(6)
        if src != "str" or k < 2: return r.choice(("\\a", "\\x", "\\-"))
        if k < 4: use.add(("up", "kp")[k - 2]); return "(%s c)" % ("up", "kp")[k - 2]
        return "c"
    def row():
        m = r.choice((1, 1, 1, 2, 2, 3)); it = []
        for _ in range(m):
            x = r.random()
            if kind == "S": it.append(ch() if x < .8 else r.choice(("`ab`", "`-`")))
            elif x < .8: it.append(E(names) if kind != "F" else "(%s + 0.5)" % E(names))
            elif x < .87: it.append("[7 8]~")
            elif x < .93: use.add("pr"); it.append("(pr %s)~" % r.choice(names or ["1"]))
            else: it.append(r.choice(("5", "(3 < 2)", "0")))
        return " ".join(it + [call + "~" * (kind != "S")])
    def last():
        if kind == "S": return r.choice(("`z`", "`end`", ch(), "`pq`"))
        if kind == "F": return r.choice(("0.5", "1.5 2.5", "[0.5]"))
        return r.choice((E(names), "7", "4 5", "[9]", "[1 ~ 3]", E(names) + " 6", "(3 < 2)", "t" if src != "int" else "8 9"))
    rows = ["%s : %s" % (base, last())] if r.random() < .85 else []
    for _ in range(r.choice((0, 0, 1, 2))): rows.append("%s %s %s : %s" % (r.choice(names or ["||t||"]), r.choice(("<", ">", "=", "!=")), r.choice(["2", "3", "4"] + names), r.choice((row, row, row, last, lambda: call[1:-1]))()))
    rows.append(row() if r.random() < .9 else last()); av = []
    for p in ps:
        if p == "[c ~t]": av.append(r.choice(("`abca`", "`b`", "`bbb`", "`hello`")))
        elif p[0] != "[": av.append(r.choice(("(@0x10000)", "4", "6", "3")))
        elif src == "rule": av.append(r.choice(("[1 ~ (@0x10000)]", "[(@0x10000) ~ 4]", "[1 ~ 5]", "[6 ~+ -2 ~ (@0x10000)]")))
        else: av.append(r.choice(("((@0x10000) 5 8)", "(1 2 3 4 5)", "(b 4)", "(b (@0x10000))", "(9 (@0x10000))", "(4 0 6)")))
    use |= {"b"} if any("(b " in a for a in av) else set(); c0 = "f " + " ".join(av)
    e = r.choice(("F0", "F0", "||F||", "F ' 0", "ln F") if kind == "S" else ("F0", "F0", "||F||", "F ' 0", "F ' -1", "1 F~ 9", "ln F~", "ln F", "F0")); use |= {"ln"} if "ln" in e else set()
    return MEM % r.choice((0, 1, 3, 5, -2)) + "".join(HELP[k] for k in HELP if k in use) + "f : %s ?\n\t%s\n\n" % (" ".join(ps), "\n\t".join(rows)) + e.replace("F0", c0).replace("F", "(%s)" % c0)
if __name__ == "__main__":
    args = sys.argv[1:]; nums = [int(a) for a in args if a.isdigit()]; what = [a for a in args if not a.isdigit()] or ["例", "端", "小数", "長さ", "打切", "乱"]; r = random.Random(nums[1] if len(nums) > 1 else 1); bad = 0
    jobs = {"例": (go, [(MEM % 3 + s, w) for s, w in CASE]), "端": (edge, edges()), "小数": (float_, [(MEM % 3 + s, w) for s, w in FLOAT]), "長さ": (long_, LONG), "打切": (stop_, STOP), "乱": (both, [(rnd(r), None) for _ in range(nums[0] if nums else 400)])}
    with mp.Pool(min(3, os.cpu_count() or 1), maxtasksperchild=60) as pool:
        for k in what:
            fn, src = jobs[k]; res = pool.map(fn, src, chunksize=2); ng = [x for x in res if not x[4]]; bad += len(ng); no = sum(x[5] for x in res)
            for s, want, w, c, _, _ in ng: print("NG  %s%s 機械語 %s\n    %s" % ("" if want is None else "はず %r / " % want, "" if w is None else "インタープリタ %r /" % w, str(c)[:300], s.replace("\n", "\n    ")))
            if k == "乱" and no > .3 * len(res): bad += 1; print("NG  断る形・止まる形が多すぎます: %d / %d" % (no, len(res)))
            print("%s: %d 件、違い %d、出せない %d" % (k, len(res), len(ng), no))
    print("全部 ok" if not bad else "NG(%d)" % bad); sys.exit(bad > 0)
