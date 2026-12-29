#!/usr/bin/env python3
"""test_float_four.py — Float がちょうど 4 つの器の試験。

処理系は、4 つの Float の字面を括った `[1.5 2.5 3.5 4.5]` を Vector(1 つの値)と読む(type_system.md §2 の表。何を「ベクトル指定」とするかは設計者への質問 N2)。
コンパイラの段は、書き並べた実引数 `p 1.5 2.5 3.5 4.5` を括って 1 つの器にまとめるので、ちょうど 4 つの時だけ Vector と取り違え、`[z ~r]` の残りが空になっていた。
ここで見る事:
  1. 4 つの時も、3 つ・5 つの時と同じに受ける(両方のモード)。書いた Vector は、どこに書いても 1 つの値のまま
  2. 空白で並べた Float の器 `(1.5 2.5) 3.5` は同じ階に積む。残りが 1 つの Float の器も出せる
  3. 処理系の速い道・末尾の道でも、書いた Vector を List と読まない
python test_float_four.py"""
import contextlib, io, os, re, struct, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.pop("SIGN_SHOW_LAST", None)
import a64emu, sign_asm as A, sign_interp as S
bad = n_ok = 0
def check(name, got, want):
    global bad, n_ok
    if got == want: n_ok += 1
    else: bad += 1; print("NG  %s\n    得た: %r\n    期待: %r" % (name.replace("\n", "⏎"), got, want))
F_ = os.path.join(tempfile.mkdtemp(), "t.sn"); NI = 1 << 63; M64 = (1 << 64) - 1
def quiet(): return contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO())
def interp(src, strict=True):
    """処理系の答え(Python の値。`!_` は None、Vector は ("vec", …))"""
    S.STRICT_GATES = strict; S.DVS[0] = strict; S.MEMORY.clear(); e, o = quiet()
    try:
        with e, o: r = S.run(src) if strict else S.run_default(src, "t.sn")[0]
    except (S.SignError, SyntaxError) as x: return "断り " + str(x)[:60]
    finally: S.STRICT_GATES = False; S.DVS[0] = False
    def val(v): return None if S.is_unit(v) else ("vec",) + tuple(v) if isinstance(v, S.Vec) else [val(x) for x in v] if isinstance(v, list) else v
    return val(r[-1]) if r else None
def comp(src, strict=True):
    """出した機械語を a64emu で走らせた答え(印 TOPKIND で読む)。断れば "断り …" """
    open(F_, "w", encoding="utf-8").write(src); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False; o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([F_, "--no-lint"] + ["--strict"] * strict)
    if rc: return "断り " + e.getvalue().strip().split("\n")[-1]
    m = a64emu.Emu(o.getvalue(), b"", 20_000_000); why = m.run()
    if why != "ret": return "止まる " + why
    k = re.search(r"// TOPKIND: (\S+)", o.getvalue()); k = k.group(1) if k else "I"; x, n, fl = m.r[0] & M64, m.r[1] & M64, m.r[2] & M64
    def word(a): return sum(m.mem.get(a + i, 0) << (8 * i) for i in range(8))
    def f(w): return None if w == NI else -0.0 if w == 0x7FF0000000000002 else struct.unpack("<d", struct.pack("<Q", w))[0]
    def i(w): return None if w == NI else w - (1 << 64) if w > NI else w
    if re.search(r"bl _neon_\S+\n\tldp x29, x30", o.getvalue()): return None if x == 1 else f(m.fr[0] & M64)
    if k in ("D", "I", "C"): return f(x) if k == "D" else i(x)
    if k == "Q": return f(x) if n == 1 else i(x)
    if k in ("G", "V", "L"):
        ws = [(i if k == "L" else f)(word(x + 8 * j)) for j in range(n)]
        if n == 0: return None
        return ("vec",) + tuple(ws) if k == "V" else ws[0] if k == "L" and "// FLAGGED:" in o.getvalue() and fl == 1 and n == 1 else ws
    if k == "N": return [[f(word(p + 8 * q)) for q in range(l)] for p, l in ((word(x + 16 * j), word(x + 16 * j + 8)) for j in range(n))]
    return "形 " + k
def same(src, want):
    """処理系もコンパイラも、両方のモードで want になる(長さ 1 の器は、その要素と同じ)"""
    one = lambda v: one(v[0]) if isinstance(v, list) and len(v) == 1 else v
    for st in (True, False):
        check("処理系%s %s" % ("(厳しく)" * st, src), one(interp(src, st)), one(want)); check("コンパイラ%s %s" % ("(厳しく)" * st, src), one(comp(src, st)), one(want))
def refuse(src, why):
    for st in (True, False): g = comp(src, st); check("断る%s %s" % ("(厳しく)" * st, src), isinstance(g, str) and g.startswith("断り") and why in g or g, True)

# 1. 受け方 × 本体 × 長さ。4 つの時も、3 つ・5 つの時と同じに答える(断り方も同じ)
PS = ["[z ~r]", "[~r]", "z [~r]", "[a b ~r]", "z [a ~r]"]
BODY = ["r", "z", "||r||", "[+] r", "r ' 0", "r ' 1", "r ' 1~", "r * 2.0", "r r", "r 9.5", "9.5 r", "r , 9.5", "tl r", "sm r", "[* 2.0,] r", "r | 5.0"]
H = {"tl": "[a ~q] ? q", "sm": "[~v] ? [+] v"}
def flat(v): return flat(v[0]) if isinstance(v, list) and len(v) == 1 else [flat(x) for x in v] if isinstance(v, list) else v
for ps in PS:
    for b in BODY:
        if not set(re.findall(r"\b[a-z]\b", b)) <= set(re.findall(r"[a-z]", ps)): continue
        for way in ("p %s", "q : x ? p %s\nq 1", "q : x ? p x %s\nq 0.5"):
            st = {}
            for xs in ("1.5 2.5 3.5", "1.5 2.5 3.5 4.5", "0.5 1.5 2.5 3.5 4.5", "-1.5 2.5 3.5 4.5", "1 2.5 3.5 4.5"):
                s = "".join("%s : %s\n" % (h, H[h]) for h in H if h in b) + "p : %s ? %s\n" % (ps, b) + way % xs + "\n"; g, w = comp(s), interp(s); no = isinstance(g, str) and g.startswith("断り")
                if not no: check("格子 " + s, flat(g), flat(w))
                st.setdefault(no, []).append(xs)
            check("長さで断り方が変わらない p : %s ? %s ⏎ %s" % (ps, b, way), len(st), 1)

# 2. 4 つの Float の器の、いろいろな作り方・渡し方
P = "p : [z ~r] ? r\n"; R = [2.5, 3.5, 4.5]
for s in ("p 1.5 2.5 3.5 4.5", "v : 1.5 2.5 3.5 4.5\np v", "v : 1.5 2.5 3.5 4.5\np v~", "w : 1.5 , 2.5 , 3.5 , 4.5\np w", "p (1.5 , 2.5 , 3.5 , 4.5)", "p 1.5 (2.5 3.5 4.5)", "p (1.5 2.5) (3.5 4.5)", "p (1.5 2.5) 3.5 4.5",
          "id : [~v] ? v\np (id 1.5 2.5 3.5 4.5)", "mk : x ? x 2.5 3.5 4.5\np (mk 1.5)", "p (p 0.5 1.5 2.5 3.5 4.5)", "p ([* 1.0,] 1.5 2.5 3.5 4.5)", "s : [a : 1.5 2.5 3.5 4.5]\np (s ' a)", "q : x ? p x 2.5 3.5 4.5\nq 1.5"): same(P + s + "\n", R if "p (p" not in s else [2.5, 3.5, 4.5])
same("p : [a b c d] ? d\np 1.5 2.5 3.5 4.5\n", 4.5); same("p : [a b c ~r] ? r\np 1.5 2.5 3.5 4.5\n", [4.5]); same("[+] 1.5 2.5 3.5 4.5\n", 12.0); same("p : [~v] ? v v\np 1.5 2.5 3.5 4.5\n", [1.5, 2.5, 3.5, 4.5] * 2)

# 3. 空白で並べた Float の器は、同じ階に積む。`,` の行は、1 つの Float でも行のまま
V3 = "v3 : 1.5 2.5 3.5\n"
for s, w in (("(1.5 2.5) 3.5", [1.5, 2.5, 3.5]), ("(1.5 2.5) (3.5 4.5)", [1.5, 2.5, 3.5, 4.5]), ("(1.5 2.5) (3 4)", [1.5, 2.5, 3.0, 4.0]), (V3 + "v3 5.5", [1.5, 2.5, 3.5, 5.5]), (V3 + "v3 v3", [1.5, 2.5, 3.5] * 2), ("i3 : 1 2 3\ni3 0.5", [1.0, 2.0, 3.0, 0.5]),
             ("||(1.5 2.5) 3.5||", 3), ("((1.5 2.5) 3.5) ' 2", 3.5), ("(1.5 2.5) , 3.5", [[1.5, 2.5], [3.5]]), ("p : [z ~r] ? r , 9.5\np 1.5 2.5", [[2.5], [9.5]]), ("p : [z ~r] ? z , r\np 1.5 2.5", [[1.5], [2.5]]), ("p : [z ~r] ? r , 9.5\n(p 1.5 2.5) ' 0", [2.5]),
             ("p : [z ~r] ? r , 9.5\n||p 1.5 2.5||", 2), ("p : [z ~r] ? r , 9.5\nw : p 1.5 2.5\nq : x ? w ' (x)\nq 1", [9.5])): same(s + "\n", w)

# 4. 残りが 1 つの Float の器
for s, w in (("p 1.5 2.5", [2.5]), ("p 1.5 -2.5", [-2.5]), ("||p 1.5 2.5||", 1), ("(p 1.5 2.5) + 1.0", None), ("(p 1.5 2.5) ' 1", None), ("(p 1.5 2.5) 9.5", [2.5, 9.5]), ("(p 1.5 2.5) , (p 3.5 4.5 5.5)", [[2.5], [4.5, 5.5]]), ("(p 1.5 2.5) | 5.0", [2.5]),
             ("0x10000 # 1\nq : x ?\n\tx > 0 : p 1.5 2.5\n\tp 1.5 2.5 3.5\n\nq (@0x10000)", [2.5]), ("0x10000 # 1\nq : x ?\n\tx > 5 : p 1.5 2.5\n\tp 1.5 2.5 3.5\n\nq (@0x10000)", [2.5, 3.5])): same(P + s + "\n", w)
# 残りを計算に使う形。Float 1 つでも器なので、数との算術・大小の比べは `!_`、Int を掛ければ繰り返し(Int の器と同じ)
ONE = ["r + 1.0", "1.0 + r", "r - 1.0", "r * 2.0", "r / 2.0", "r * 2", "-r", "r + r", "r = r", "r < 9.0", "r = 2.5", "||r||", "r ' 0", "(r ' 0) + 1.0", "r ' 0~", "r ' 1~", "r 9.5", "r r", "r | 5.0", "r & 5.0", "(r + 1.0) | 7.5",
       "\n\t||r|| = 1 : r\n\t9.5\n", "\n\tr > 0.0 : 1\n\t2\n"]
for ps, a in (("z [~r]", "1.5 X"), ("[~r]", "X"), ("[z ~r]", "1.5 X"), ("[a b ~r]", "0.5 1.5 X")):
    for b in ONE:
        for way in ("p %s" % a.replace("X", "2.5"), "q : x ? p %s\nq 2.5" % a.replace("X", "x"), "0x10000 # 1\nq : x ? p %s\nq ((@0x10000) * 2.5)" % a.replace("X", "x")):
            s = "p : %s ?%s%s\n%s\n" % (ps, "" if b[0] == "\n" else " ", b, way); g, w = comp(s), interp(s); no = isinstance(g, str) and g.startswith("断り")
            if not no: check("残り 1 つ " + s, flat(g), flat(w))
            elif way[0] == "p" and b[0] != "\n": check("残り 1 つを断らない " + s, g, "")      # 枝のある形は、`[z ~r]` ならまだ断る

# 5. 書いた Vector は 1 つの値。どこに書いても、名前を付けても、関数を通しても同じ
U = "u : [1.5 2.5 3.5 4.5]\n"; V = ("vec", 1.5, 2.5, 3.5, 4.5); L = "[1.5 2.5 3.5 4.5]"
for s, w in (("u", V), ("p u", None), ("p " + L, None), ("p u 5.5", [5.5]), ("pz : [z ~r] ? z\npz u", V), ("||u||", 4), ("u ' 1", 2.5), ("u ' -1", None), ("u ' 1~", None), ("u + 1.0", ("vec", 2.5, 3.5, 4.5, 5.5)), ("f : v ? v + v\nf u", ("vec", 3.0, 5.0, 7.0, 9.0)),
             ("q : x ? u ' (x)\nq 2", 3.5), ("q : x ? u ' (x)\nq 9", None), ("q : x ? u ' (x)\nq -1", None), ("q : x ? u ' x\nq 2", None), ("s : [a : %s]\n||s ' a||" % L, 4), ("s : [a : %s]\n(s ' a) ' 2" % L, 3.5), ("||([* 2.0,] u)||", 1),
             ("0x10000 # 1\nq : x ? u + u\nq (@0x10000)", ("vec", 3.0, 5.0, 7.0, 9.0)), ("q : x ? %s\nq 1" % L, V), ("q : x ? %s\n(q 1) ' 1~" % L, None), ("q : x ? %s\n(q 1) + (q 2)" % L, ("vec", 3.0, 5.0, 7.0, 9.0))): same(P + U + s + "\n", w)
for s in ("u 5.5", "u u", "1 u 9", "0x10000 # 1\nq : x ? u + x\nq (@0x10000)"): refuse(P + U + s + "\n", "Vector(4 つの Float の字面の括り")
E_ = ["q : x ? E\nq 1", "q : x ? (E)\nq 1", "q : x ? p E\nq 1", "q : x ? (x > 5) | E\nq 1", "q : x ?\n\tx > 0 : E\n\t3\n\nq 1", "q : x ?\n\tx > 5 : 3\n\tE\n\nq 1", "q : x ? [y ? E] x\nq 1", "[x ? E] 1", "q : x ?\n\tE\n\nq 1", "E", "(E)", "p E", "E + 1.0", "||E||", "E E", "E , 5.5", "[+] E", "E~", "s : [a : E]\ns ' a"]
for e in E_:
    src = P + U + e + "\n"; want = interp(src.replace("E", "u"))
    for fast, pure in ((True, True), (True, False), (False, False)):
        f0, p0 = S.FAST[0], S.PURE[0]; S.FAST[0], S.PURE[0] = fast, pure
        try: check("書いた Vector と名前 (速い道 %s %s) %s" % (fast, pure, e), interp(src.replace("E", L)), want)
        finally: S.FAST[0], S.PURE[0] = f0, p0
check("読んだままの木を直に渡す入口でも Vector", ["// TOPKIND: V" in A.generate(S.parse_source(U + "u\n")), S.VEC_SHAPE[0]], [True, True])

# 6. 器を答える 2 つの口の関数で、撒いた並びを畳む形(途中の答えの器を、口に配らない)。段が撒きを外した名前 `(us)` を前もって解く形
B = "bl : [a] y ? a y a\ncat : a b ? a b\nad : a b ? a + b\nsm : [~v] ? [+] v\nf3 : [~v] ? v 9\ni4 : 1 2 3 4\n"
for s, w in (("bl i4~", [1, 4, 1]), ("(bl i4~) (sm 3 1)", [1, 4, 1, 4]), ("(cat i4~) (sm 3 1)", [1, 2, 3, 4, 4]), ("(ad i4~) (sm 3 1)", [10, 4]), ("((1.5 2.5) , (bl i4~)) ' 1", [1, 4, 1]), ("5 6 ([+] (f3 i4~))", [5, 6, 19])): same(B + s + "\n", w)
refuse(B + "(f3 i4~) `ab`\n", "文字と数の混ざるリスト"); refuse(B + U + "u ([+] (f3 i4~))\n", "Vector(4 つの Float の字面の括り")

print("%d 件 ok" % n_ok if not bad else "NG %d 件(ok %d 件)" % (bad, n_ok)); print("全部通った" if not bad else ""); sys.exit(1 if bad else 0)
