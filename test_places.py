"""alpha1 の R116・R64・R24・R62・V9(D2): `#` は場所に書く。インタープリタの答えと、コンパイラが断ること。

場所は `:` で定義した名前・欄・場所を `'` で切り出した物・番地の指す先と、括りの仮引数が丸ごと受けた場所。
番地でない演算子の答え(`a + 0`・2段からの `m~`)・字面・名前を括った `[us]` は場所でなく、書けば `!_` で外は変わらない。
トップレベルの `:` は値を写すので、写した名前は後の `#` で変わらない(D2)。
`#` は場所の生まれた種類の中で値を替えるだけで、種類や形の違う値は何も書かず `!_`。鍵で引いた中身が番地なら、番地の先へ書く(R62・R87)。
- 例: 仕様の見本
- 表: 生まれ × 鍵 × 書く値の全部の組を、規則から作った小さな模型の答えと比べる(インタープリタ)
- 番地: 番地を持つ欄・表・計算で決まる名前への書き込みを、コンパイルした物と比べる(違う値は許さない。出せないなら断る)
- 速い道: 関数の本体の中の書き込みを、式を Python に直す速い道と普通の道・`--opt`(部分計算)で走らせて比べる
使う: python3 test_places.py"""
import collections, contextlib, copy, io, itertools, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
Q = "'"
CASES = [      # (源, 最後の行の値)  見本は仕様の R116・R64・R24・V9 の物
    ("a : 3\nwr : [~q] ? q # 7\nwr a\na", "7"),
    ("a : 3\na # 7\na", "7"),
    ("a : 3\nwr : [~q] ? q # 7\nwr (a + 0)\na", "3"),
    ("wr : [~q] ? q # 7\nwr 3", "!_"),
    ("m : 1 2 , 3 4\nwr : [~q] ? q # 7\nwr m~", "!_"),
    (f"m : 1 2 , 3 4\nwr : [~q] ? q # 7\nwr m~\nm {Q} 0", "[1, 2]"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr [us]\nus {Q} 0", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr (us)\nus {Q} 0", "1"),
    (f"us : 1 2 3\ng : [~t] ? t\nwr : [~q] ? q # [7 8 9]\nwr (g us)\nus {Q} 0", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr us~\nus {Q} 0", "7"),
    (f"m : 1 2 , 3 4\ng : [~t] ? t {Q} 0\ng m~", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nd : us\nwr us\nd {Q} 0", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nd : us\nwr us\nus {Q} 0", "7"),
    (f"us : 1 2 3\ntwo : [~xs] ? xs xs\nwr : [~q] ? q # [7 8 9]\nd : two us\nwr us\nd {Q} 0", "1"),
    (f"us : 1 2 3\nhd : [~x] ? x {Q} 0\nhd us", "1"),
    (f"us : 1 2 3\nhd : [~x] ? x {Q} 0\nhd [us]", "[1, 2, 3]"),
    (f"us : 1 2 3\nhd : [~x] ? x {Q} 0\nhd ~us", "[1, 2, 3]"),
    (f"f : [~x] ? x {Q} 0\nf 3", "3"),
    (f"us : 1 2 3\nus {Q} 1 # 5\nus", "[1, 5, 3]"),
    (f"p : [a : 1]\np {Q} a # 9\np {Q} a", "9"),
    (f"us : 1 2 3\nwr2 : [~q] ? (q {Q} 0) # 9\nwr2 us\nus", "[9, 2, 3]"),
    ("us : 1 2 3\nw1 : [~q] ? q # [7 8 9]\nw2 : [~q] ? w1 q\nw2 us\nus", "[7, 8, 9]"),
    ("i : _\ni # 5", "!_"),
]
sys.path.insert(0, HERE)
import spec_audit as A
fails = []
def ok(name, cond, info=""):
    print(("ok  " if cond else "NG  ") + name + ("" if cond else "  " + str(info)))
    if not cond: fails.append(name)
for src, want in CASES:
    out, err, ws = A.run(src + "\n")
    ok(repr(src), out == want and not err, (out, err))
out, err, ws = A.run(f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr us~\nus {Q} 0\n")
ok("1段の `us~` に書くと spread-write", "spread-write" in ws, ws)
out, err, ws = A.run(f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr us\nus {Q} 0\n")
ok("名前に書くのは知らせ無し", "spread-write" not in ws, ws)
# コンパイラ: 場所への書き込みは断る(まだ)
if shutil.which("qemu-aarch64") and shutil.which("ld.lld"):
    D = tempfile.mkdtemp()
    for k, src in enumerate(["a : 3\nwr : [~q] ? q # 7\nwr a\na", "a : 3\na # 7\na", f"us : 1 2 3\nus {Q} 1 # 5\nus"]):
        f = os.path.join(D, f"p{k}.sn"); open(f, "w").write(src + "\n")
        a = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "--target=linux", "--elf=" + os.path.join(D, f"p{k}.elf"), "-o", os.path.join(D, f"p{k}.s"), f],
                           capture_output=True, text=True, timeout=300)
        ok(f"{src!r} --asm は断る", a.returncode != 0 and "まだコンパイルできません" in a.stderr, a.stderr[-300:])
# ---- 表: 生まれ × 鍵 × 書く値。答えは模型から
import sign_interp as S, sign_asm, emu_cpu
AD, FN = (lambda n: ("番地", n)), (lambda f: ("関数", f))
PRE = "inc : x ? x + 1\ndbl : x ? x * 2\nsv : [\n\ty : 6\n\tx : 5\n]\nsz : [\n\ty : $dbl\n\tx : 5\n]\n"
BORN = {"0": 0, "1.5": 1.5, "\\a": "a", "`ab`": "ab", "0x10000": AD(0x10000), "$inc": FN("inc"), "1 2 3": [1, 2, 3], "1 2 , 3 4": [[1, 2], [3, 4]], "$inc , $dbl , 3": [FN("inc"), FN("dbl"), 3], "0x10000 , 0x10008": [AD(0x10000), AD(0x10008)],
        "[\n\tx : 1\n\ty : 2\n]": {"x": 1, "y": 2}, "[\n\tx : 1 2\n\ty : 0x10000\n]": {"x": [1, 2], "y": AD(0x10000)}, "[\n\tx : $inc\n\ty : 4\n]": {"x": FN("inc"), "y": 4}}
KEYS = {"": None, "0": 0, "1": 1, "-1": -1, "5": 5, "x": "x", "y": "y", "z": "z", "[0 ~ 0]": (0, 0), "[0 ~ 1]": (0, 1), "[1 ~ 0]": (1, 0), "[1 ~ 9]": (1, 9), "1~": (1, None), "~1": (1, 1)}      # 組は切り出し
VALS = {"5": 5, "2.5": 2.5, "0x20000": AD(0x20000), "$dbl": FN("dbl"), "(8 9)": [8, 9], "(7 8 9)": [7, 8, 9], "(8 9 , 6 7)": [[8, 9], [6, 7]], "($dbl , $inc , 4)": [FN("dbl"), FN("inc"), 4], "sv": {"y": 6, "x": 5}, "sz": {"y": FN("dbl"), "x": 5}, "(3 < 2)": None}
def shape(v):
    """種類と形: 数・文字・文字列は同じ「値」、番地、関数の番地。器は要素ごと(長さ 1 の器は中身と同じ)、構造体は欄の名前ごと"""
    if isinstance(v, tuple): return v[0]
    if isinstance(v, list): return shape(v[0]) if len(v) == 1 else [shape(x) for x in v]
    return {k: shape(x) for k, x in v.items()} if isinstance(v, dict) else "値"
def write(c, k, v, mem):
    """(`#` の行の答え, 書いた後の c, どうなったか)。番地の先へ書いた物は mem に入れる(`#` の答えは番地)"""
    def through(a):
        if a[0] == "関数": return None, c, "関数"
        if v is not None: mem[a[1]] = v
        return a, c, "番地の先"
    def put(cur, new): return (None, c, "`!_`") if v is None else (None, c, "種類") if shape(cur) != shape(v) else (v, new(), "書いた")
    if k is None: return through(c) if isinstance(c, tuple) else put(c, lambda: {n: v[n] for n in c} if isinstance(c, dict) else v)
    ns = list(c) if isinstance(c, dict) else list(range(len(c))); new = copy.deepcopy(c)
    if isinstance(k, tuple):                                        # 切り出し: 要素の場所を並べた物
        hi = len(ns) - 1 if k[1] is None else k[1]; ps = list(range(k[0], hi + 1)) if k[0] <= hi else list(range(k[0], hi - 1, -1))
        if not all(p < len(ns) for p in ps): return None, c, "無い"
        def cut():
            for p, x in v.items() if isinstance(c, dict) else zip(ps, [v] if len(ps) == 1 else v): new[p] = x
            return new
        return put({ns[p]: c[ns[p]] for p in ps} if isinstance(c, dict) else [c[p] for p in ps], cut)
    p = k if isinstance(k, str) and isinstance(c, dict) and k in c else ns[k] if type(k) is int and -len(ns) <= k < len(ns) else None
    if p is None: return None, c, "無い"
    def one(): new[p] = v; return new
    return through(c[p]) if isinstance(c[p], tuple) else put(c[p], one)
def text(v, word=False):
    """印字。word はメモリから読んだ語(種類を持たないので、番地も数で出る)"""
    if v is None: return "!_"
    if isinstance(v, tuple): return "$" + v[1] if v[0] == "関数" else str(v[1]) if word else "0x%X" % v[1]
    if isinstance(v, dict): return "[" + ", ".join("%s: %s" % (k, text(x)) for k, x in v.items()) + "]"
    return "[" + ", ".join(text(x) for x in v) + "]" if isinstance(v, list) else str(v)
def plain(s): return re.sub(r"\[([^\[\],:]+)\]", r"\1", re.sub(r"0x([0-9A-Fa-f]+)", lambda m: "0x%X" % int(m.group(1), 16), s.replace("`", "").replace("\\", "").replace("__", "!_")))
def interp(src):
    S.STRICT_GATES = True; S.MEMORY.clear(); S.WARNINGS.clear(); S.STORE_ROWS.clear()
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): r = S.run(src)
    return [S.show(x) for x in r], [w[0] for w in S.WARNINGS]
n = collections.Counter()
for (b, bv), (k, kv), (s, sv) in itertools.product(BORN.items(), KEYS.items(), VALS.items()):
    if kv is not None and not isinstance(bv, (list, dict)) or isinstance(bv, dict) and k[:1] == "[": continue      # 番地や数を鍵で引く形と、構造体の `[a ~ b]`(読みがまだ)は見ない
    mem = {}; r, after, why = write(bv, kv, sv, mem); at = [a for a in (0x10000, 0x10008) if a in mem]; n[why] += 1
    src = "xx : " + b + "\n" + ("(xx ' %s)" % k if k else "xx") + " # " + s + "\nxx\n" + "".join("@0x%X\n" % a for a in at); want = [text(r), text(after)] + [text(mem[a], True) for a in at]
    out, ws = interp(PRE + src)
    if [plain(x) for x in out[-len(want):]] != [plain(x) for x in want]: ok("表 " + src.replace("\n", "⏎"), False, (out[-len(want):], want))
    if (ws.count("address-cross-kind"), ws.count("level-mismatch")) != (int(why == "種類"), int(why == "関数")): ok("知らせ " + src.replace("\n", "⏎"), False, (why, ws))
ok("表: %s" % dict(n), sum(n.values()) > 900 and min(n.values()) > 20, n)
# ---- 番地: 中身が番地と分かる所への書き込みは番地の先へ書いて出せ、番地でない名前・要素への書き込みは断る(前は、値を番地と読んで書く形があった)
import test_slots as T
U = "uart :\n\tDR : 0x10000\n\tFR : 0x10008\n\tn : 3\n\n"; TB = "tb : 0x10000 , 0x10008\n"; US = "us : 1 2 3\n"; F1 = "f : x ? x + 1\n"
AT = [      # (源, 答え, 出せるか)
    (U + "(uart ' DR) # 65\n(@0x10000) + 0", "65", 1), (U + "uart ' DR # 65\n(@0x10000) + 0", "65", 1), (U + "(DR @ uart) # 65\n(@0x10000) + 0", "65", 1), (U + "(uart ' 1) # 65\n(@0x10008) + 0", "65", 1),
    (U + "send : c ? (uart ' DR) # c\nsend 66\n(@0x10000) + 0", "66", 1), (U + "(uart ' DR) # (uart ' n)\n(@0x10000) + 0", "3", 1), (U + "(uart ' n) # 9\n(uart ' n) + 0", "9", 0),
    ("regs :\n\tled :\n\t\tset : 0x10000\n\t\tclr : 0x10008\n\tn : 4\n\n(regs ' led ' clr) # (regs ' n)\n(@0x10008) + 0", "4", 1),
    (TB + "(tb ' 1) # 5\n(@0x10008) + 0", "5", 1), (TB + "(1 @ tb) # 5\n(@0x10008) + 0", "5", 1), (TB + "i : 1\n(tb ' i~) # 5\n(@0x10008) + 0", "5", 1), (TB + "st : i v ? (tb ' i~) # v\nst 0 4\nst 1 6\n(@0x10000) * 10 + (@0x10008)", "46", 1),
    ("a : 0x10000\nb : 0x10008\ntb : a b\n(tb ' 1) # 5\n(@0x10008) + 0", "5", 1), (TB + "wr : p ? p # 7\nwr (tb ' 1)\n(@0x10008) + 0", "7", 1), ("pick : c ?\n\tc > 1 : 0x10000\n\t0x10008\n\np : pick 1\np # 5\n(@0x10008) + 0", "5", 1),
    ("cnt : 0\ng : cnt ? cnt # 5\ng 0x10000\n(@0x10000) + 0", "5", 1), (F1 + "cnt : f 3\ncnt # 5\ncnt + 0", "5", 0), (F1 + "cnt : f 3\ncnt # (cnt + 1)\ncnt + 0", "5", 0), ("0x10000 # 7\np : @0x10000\np # 5\np + 0", "5", 0),
    ("mk : n ? n (n + 1)\nxs : mk 3\n(xs ' 0) # 5\n(xs ' 0) + 0", "5", 0), ("xs : (@0x10000) (@0x10008)\n(xs ' 0) # 5\n(xs ' 0) + 0", "5", 0), ("cnt : 0\nbump : x ? cnt # (cnt + x)\nbump 5\nbump 6\ncnt + 0", "11", 0),
    (US + "st : i v ? (us ' i~) # v\nst 1 9\n(us ' 1) + 0", "9", 0), (US + "st : i v ? (us ' @i) # v\nst 1 9\n(us ' 1) + 0", "9", 0), (US + "wr : [~q] ? q # [7 8]\nwr (us ' [0 ~ 1])\n(us ' 1) + (us ' 2)", "11", 0), (US + "wr : [~q] ? (q ' 1) # 9\nwr (us ' 1~)\n(us ' 2) + 0", "9", 0),
    (US + "wr : [~q] ? q # [7 8]\nwr us\n||us|| + (us ' 0)", "4", 0), ("m : 1 2 , 3 4\n((m ' 1) ' 0) # 9\n((m ' 1) ' 0) + 0", "9", 0), ("a : 3\nb : a\na # 7\nb + a", "10", 0),
]
for src, want, can in AT:
    i, c = T.interp(src + "\n"), T.comp(src + "\n")
    ok("番地 " + src.replace("\n", "⏎"), T.norm(i) == T.norm(want) and (T.norm(c) == T.norm(want) if can else c.startswith("断り")), (want, i, c))
# ---- R29・R116: `#` の右に残った恒等射(`_`・`i`)は `(unit _)` の `!_`。何も書かず、知らせない(前は恒等射で書き潰していた)
_U = "i : _\nbox : 7\nvs : 1 2 3\nst : [a : 7]\n0x10000 # 5\n"
for w_, look_, was_, ans_ in (("box # R", "box", "7", "!_"), ("(vs ' 1) # R", "vs", "[1, 2, 3]", "!_"), ("(vs ' [0 ~ 0]) # R", "vs", "[1, 2, 3]", "!_"), ("(st ' a) # R", "st", "[a: 7]", "!_"), ("0x10000 # R", "@0x10000", "5", "0x10000")):
    for r_ in ("_", "i", "(_)", "[_]", "(3 < 2)"):
        o_ = S.STRICT_GATES; S.STRICT_GATES = True; S.WARNINGS.clear()
        try: v_ = [S.show(x) for x in S.run(_U + w_.replace("R", r_) + "\n" + look_ + "\n")][-2:]; n_ = [k[0] for k in S.WARNINGS]
        except Exception as e: v_ = type(e).__name__; n_ = [str(e)[:80]]
        finally: S.STRICT_GATES = o_
        ok("恒等射を書かない " + w_.replace("R", r_), v_ == [ans_, was_] and not n_, (v_, n_))
# ---- 速い道: 名前や要素に書く式を、値を番地と読んで走らせていた(`cnt : 0` の `cnt # x` が番地 0 への書き込みになった)。乱数で組を選ぶ
import random, sign_pe
sys.setrecursionlimit(200000)
G = "cnt : 0\ncf : 1.5\nus : 1 2 3\nm : 1 2 , 3 4\nad : 0x10000\naw : 04x10000\ntb : 0x10000 , 0x10008\npt :\n\tx : 1\n\ty : 0x10010\n\n0x10000 # 7\n"
LEFT = ["cnt", "cf", "us", "ad", "aw", "(us ' 0)", "(us ' i~)", "(us ' @i)", "(0 @ us)", "((m ' 1) ' 0)", "(tb ' 1)", "(tb ' i~)", "(pt ' x)", "(pt ' y)", "(y @ pt)", "i", "(i ' 0)", "(@i)", "(@ad)", "(us ' [0 ~ i])", "(us~)", "3", "(cnt + 1)"]
RIGHT = ["i", "(i + 1)", "9", "(cnt + i)", "2.5", "0x10008", "(i i)", "(7 8 9)", "(i > 5)"]; WRAP = ["L # R", "(L # R) + 1", "(L # R) & cnt", "cnt + (L # R)"]; ARG = ["1", "0", "0x10008", "2.5", "us", "(1 2)", "cnt", "ad"]
FORM = ["w : i ? B\nw A\nw A\n", "w : [i] ? B\nw A\n", "w : [~i] ? B\nw A\n", "w : [i ~r] ? B\nw A 5\nw A\n", "w : i n ?\n\tn > 0 : (B) | (w i (n - 1))\n\tcnt\n\nw A 3\n", "w : i n ?\n\tn > 0 : (B) & (w i (n - 1))\n\tcnt\n\nw A 3\n", "w : i n ?\n\tn > 0 : w (B) (n - 1)\n\tcnt\n\nw A 3\n",
        "g : y ? cnt + y\nw : i ? B\ng 1\nw A\ng 1\nw A\ng 1\n", "h : y ? cnt + (us ' 0) + y\nw : i ?\n\tB\n\th i\n\nw A\nw A\n"]
def way(src, fast, opt=False):
    S.PURE[0] = S.FAST[0] = fast; S.OPT = opt
    try: r, _ = interp(src); return r[-9:], {k: S.show(v) for k, v in S.MEMORY.items()}
    except (S.SignError, SyntaxError, NotImplementedError) as e: return "断り " + type(e).__name__
    finally: S.PURE[0] = S.FAST[0] = True; S.OPT = False
R = random.Random(20261225); n = collections.Counter()
for _ in range(2500):
    b = R.choice(WRAP).replace("L", R.choice(LEFT)).replace("R", R.choice(RIGHT)); src = G + R.choice(FORM).replace("B", b).replace("A", R.choice(ARG)) + "cnt\nus\npt\nm\ncf\n"
    x, y = way(src, True), way(src, False); z = way(src, True, True) if n["同じ"] % 5 == 0 else y; n["同じ" if x == y == z else "違い"] += 1
    if not x == y == z: ok("速い道 " + src[len(G):].replace("\n", "⏎"), False, (x, y, z))
ok("速い道・普通の道・--opt: %s" % dict(n), n["同じ"] == 2500, n)
print(f"{len(fails)} 件 NG" if fails else "全部 ok")
sys.exit(1 if fails else 0)
