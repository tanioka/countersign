#!/usr/bin/env python3
"""値の外部表現(docs/external_form.md)の試験。
1. 型ごとの綴り(表のとおり)。既定と --strict で同じ
2. 正規化: 同じ値は、どう書いても・どう計算しても同じ綴り(番地の幅・別名・桁の書き方)
3. 読み戻し: 表示をそのまま源に書くと、同じ型の同じ値になる(読み戻せない物は NOT_BACK に書く)
4. 乱数の値で 3 と、綴りが違えば `==` が成り立たない事
python3 test_external_form.py [種] [件数]"""
import contextlib, io, os, random, struct, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as S
S.LAYER_CLI[0] = 1
bad = n_ok = 0
def ok(name, got, want):
    global bad, n_ok
    if got == want: n_ok += 1
    else: bad += 1; print("NG  %s\n    得た: %s\n    期待: %s" % (name.replace("\n", "⏎"), got, want))
def value(src, strict=False):
    S.MEMORY.clear(); S.STRICT_GATES = strict; S.DVS[0] = strict
    try:
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            r = S.run(src) if strict else S.run_default(src, os.path.join(HERE, "t.sn"))[0]
    except (S.SignError, SyntaxError) as e: return "断り " + str(e)[:80]
    finally: S.STRICT_GATES = False; S.DVS[0] = False
    return r[-1] if r else S.UNIT
def form(src, strict=False):
    v = value(src, strict); return v if isinstance(v, str) and v.startswith("断り") else S.show(v)
PRE = "inc : x ? x + 1\nadd : a b ? a + b\ni : inc\nj : i\np : add 1\nh : [~v] ? v\ns : `a`\n"
YX = "t : [\n\ty : 3\n\tx : [\n\t\tb : `q`\n\t\ta : \\c\n\t]\n]\n\n"
XY = "t : [\n\tx : [\n\t\ta : \\c\n\t\tb : `q`\n\t]\n\ty : 3\n]\n\n"
TABLE = [      # (源, 外部表現)
    ("5", "5"), ("-5", "-5"), ("007", "7"), ("2 - 5", "-3"), ("-9223372036854775807", "-9223372036854775807"),
    ("0r5", "0r5"), ("0r0a", "0rA"), ("0b101", "0r5"), ("0r0 - 0r1", "0rFFFFFFFFFFFFFFFF"), ("0r0", "0r0"),
    ("1.5", "1.5"), ("1.50", "1.5"), ("2.0 * 50", "100.0"), ("0.00001 * 1.0", "0.00001"), ("100000000000000000000000.0", "100000000000000000000000.0"), ("0.1 + 0.2", "0.30000000000000004"), ("0.0 * -1.0", "-0.0"), ("-2.5", "-2.5"),
    ("1.0 / 0.0", "inf"), ("-1.0 / 0.0", "-inf"), ("0.0 / 0.0", "nan"),
    ("0x10", "0x10"), ("0x0010", "0x10"), ("0xabcdef", "0xABCDEF"), ("4x100", "0x100"), ("0x10 + 0x4", "0x14"),
    ("\\a", "\\a"), ("s", "`a`"), ("x : `abc`\nx", "`abc`"), ("x : `a` \\` `b`\nx", "`a` \\` `b`"), ("x : `a` \\\n `b`\nx", None), ("x : \\a \\b\nx", "`ab`"), ("x : ``\nx", "!_"),
    ("3 < 2", "!_"), ("nosuch", "!_"), ("i2 : _\n$i2", "$_"), ("$_", "$_"),
    ("$inc", "$inc"), ("$i", "$inc"), ("$j", "$inc"), ("$[i]", "$inc"), ("$p", "$p"), ("$[add 1]", "$p"), ("$[add 2]", "$[add 2]"), ("$[x ? x * 2]", "$<fn/1>"),
    ("1 2 3", "[1 2 3]"), ("[1 2 3]", "[1 2 3]"), ("1 , 2 , 3", "[1 2 3]"), ("[1 ~ 3]", "[1 2 3]"), ("[5]", "5"), ("h 5", "[5]"), ("~[1 2]", "[[1 2]]"), ("1 2 , 3 4", "[[1 2] [3 4]]"),
    ("0r3 , 0r4", "[0r3 0r4]"), ("0x10 , 0x20", "[0x10 0x20]"), ("1 , 2.5", "[1.0 2.5]"), ("1 , \\a", "[1 \\a]"), ("`ab` , `c`", "[`ab` `c`]"), ("x : `a` \\` , `b`\nx", "[(`a` \\`) `b`]"), ("$i , $inc", "[$inc $inc]"),
    ("[1.0 2.0 3.0 4.0]", "[1.0 2.0 3.0 4.0]"), ("1.0 , 2.0 , 3.0 , 4.0", "[1.0 2.0 3.0 4.0]"),
    (YX + "t", "[y: 3, x: [b: `q`, a: \\c]]"), (XY + "t", "[x: [a: \\c, b: `q`], y: 3]"), (YX + "t , t", "[[y: 3, x: [b: `q`, a: \\c]] [y: 3, x: [b: `q`, a: \\c]]]"), (YX + "t ' 0", "3"),
    ("[1 ~+ 2]", "[1 ~+ 2]"), ("[1 ~- 2]", "[1 ~+ -2]"), ("[1 ~+ -2]", "[1 ~+ -2]"), ("[3 ~* 2]", "[3 ~* 2]"),
]
NOT_BACK = {"h 5", "~[1 2]", "1.0 / 0.0", "-1.0 / 0.0", "0.0 / 0.0", "3 < 2", "nosuch", "x : ``\nx", "$[x ? x * 2]", YX + "t", XY + "t", YX + "t , t", "1 , \\a", "x : `a` \\` , `b`\nx"}      # 長さ 1 の器・∞・NaN・`!_`・名前の無い関数・構造体(1 行では書けない)・文字と数の混ざる List・区切りの文字を含む文字列の List
V2 = ("[[", "[`", "[(")      # 入れ子・文字列の List は、括りの中を要素の席と読む時(--list-v2。チートシートの読み)に読み戻る
def back(text, strict=False):
    S.LIST_V2[0] = text.startswith(V2)
    try: return form(PRE + "w__ : " + text + "\nw__", strict)
    finally: S.LIST_V2[0] = False
def table():
    for src, want in TABLE:
        for strict in (False, True):
            if strict and src == "x : ``\nx": continue                # --strict は書いた空の器を断る(R138)
            got = form(PRE + src, strict)
            if want is None: want = "`a` \\\n `b`"
            ok("%r%s" % (src, " --strict" if strict else ""), got, want)
        if src not in NOT_BACK and "\n `b`" not in want: ok("読み戻し %r" % want, back(want), want)
def rnd_float(r):
    while True:
        x = struct.unpack("<d", struct.pack("<Q", r.getrandbits(64)))[0] if r.random() < .5 else round(r.uniform(-1000, 1000), r.randint(0, 6))
        if x == x and abs(x) != float("inf"): return x
def rnd_atom(r, k):
    return {"I": lambda: r.randint(-10 ** r.randint(1, 18), 10 ** r.randint(1, 18)), "U": lambda: S.UInt(r.getrandbits(r.randint(1, 64))), "F": lambda: rnd_float(r), "A": lambda: S.Addr(r.getrandbits(r.randint(1, 63))),
            "C": lambda: S.Char(r.choice("az09 `_-+~\\[]{}!?:,")), "S": lambda: "".join(r.choice("ab1 `\\:,[]~") for _ in range(r.randint(1, 6))).replace("`", "`x", 1)}[k]()      # 区切りの文字 1 つだけの文字列は、文字 `\\`` と同じ綴りになる(docs/external_form.md の例外)
def rnd_value(r):
    k = r.choice("IUFACS"); d = r.choice([0, 1, 1, 2])
    if k == "C" and d: k = "S"                                 # 文字の並びは文字列になる
    if d == 0: return rnd_atom(r, k)
    row = lambda: [rnd_atom(r, k) for _ in range(r.randint(2, 5))]
    return row() if d == 1 or k == "S" else [row() for _ in range(r.randint(2, 3))]
def same(a, b):
    if isinstance(a, list): return isinstance(b, list) and len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and a == b and (not isinstance(a, float) or struct.pack("<d", a) == struct.pack("<d", b))
def rows(seed, n):
    r = random.Random(seed); seen = {}
    for _ in range(n):
        v = rnd_value(r); t = S.show(v)
        if isinstance(v, list) and (any(isinstance(x, str) and "`" in x for x in v) or any(isinstance(x, list) and len(x) == 4 and type(x[0]) is float for x in v)): continue      # 区切りの文字を含む文字列の List・Float 4 つの行
        S.LIST_V2[0] = t.startswith(V2); w = value("w__ : " + t + "\nw__"); S.LIST_V2[0] = False
        if isinstance(w, S.Vec): ok("Float 4 つの List は Vector に読み戻る", isinstance(v, list) and len(v) == 4 and list(w) == v, True); continue
        ok("乱数 %s の読み戻し(型と値)" % t, same(v, w) or (type(w).__name__, w), True)
        ok("乱数 %s をもう一度表示" % t, S.show(w) if not (isinstance(w, str) and w.startswith("断り")) else w, t)
        if t in seen: ok("同じ綴り %s は同じ値" % t, same(seen[t], v), True)
        seen[t] = v
    for _ in range(n // 4):                                    # 構造体: 欄は書いた順
        fs = [(k, r.randint(0, 99)) for k in r.sample(["a", "b", "ab", "x1", "zz", "k", "_q"], r.randint(2, 5))]
        ok("構造体 %r" % fs, form("t : [\n" + "".join("\t%s : %d\n" % f for f in fs) + "]\n\nt"), "[" + ", ".join("%s: %d" % f for f in fs) + "]")
if __name__ == "__main__":
    table(); rows(int(sys.argv[1]) if len(sys.argv) > 1 else 1, int(sys.argv[2]) if len(sys.argv) > 2 else 400)
    print("%d 件 ok、%d 件 NG" % (n_ok, bad)); sys.exit(1 if bad else 0)
