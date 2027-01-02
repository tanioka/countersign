#!/usr/bin/env python3
"""答えが構造体の源の、機械語の試験用の印字(SIGN_SHOW_LAST=1。sign_show.py)と、構造体と並べた項が消える形。
コンパイルしたプログラムは最後の行の値を出さない(value_spec V9)ので、印字の間違いは、ふつうのプログラムには出ない。だが、印字が間違っていると、答えが構造体の形を比べられず、値の違いも隠れる。
前は、数でない欄のある構造体 `name : `abc`` ⏎ `age : 7` が 0、`x : 1 2` ⏎ `y : 4` が `!_`、文字列の並び `s , t` が別の文字になっていた(2027-01-02)。比べられるようにして見つけた値の違いが、
`(pt , (x > 9) , qt) ' 1`: 消えうる項の後ろに数と構造体があると、構造体の 1 つ目の欄 7 を答えていた。
- 例: docs/external_form.md の綴りから手で出した答え
- 断: まだ印字できない形。違う物を出さずに、断るか止まる
- 消: 構造体と並べた項が消える形 × 取り出し方。違う値は 1 件も許さない
- 乱数: 字面の欄を混ぜた構造体の印字
使い方: python3 test_struct_show.py [例|断|消|乱数] …"""
import itertools, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T
A = "(@0x10000)"; M = "0x10000 # 6\n"; MK = "mk : a b ? [\n\tx : a\n\ty : b\n]\n"
def st(*fs, name="p"): return name + " :\n" + "".join("\t" + f.replace("\n", "\n\t") + "\n" for f in fs) + "\n"
CASES = [      # (源, 答え)
    (st("name : `abc`", "age : 7") + "p", "[name: `abc`, age: 7]"), (st("a : \\q", "b : 7") + "p", "[a: \\q, b: 7]"), (st("x : 1 2", "y : 4") + "p", "[x: [1 2], y: 4]"), (st("y : 4", "x : 1 2") + "p", "[y: 4, x: [1 2]]"),
    (st("a : \\q", "b : \\r") + "p", "[a: \\q, b: \\r]"), (st("a : `ab`") + "p", "[a: `ab`]"), (st("a : `ab`", "b : `cd`") + "p", "[a: `ab`, b: `cd`]"), (st("a : `q`", "b : \\r", "c : `xyz`", "d : -5", "e : 1 2 3", "f : (3 < 2)") + "p", "[a: `q`, b: \\r, c: `xyz`, d: -5, e: [1 2 3], f: !_]"),
    (st("name : `abc`", "pos :\n\tx : 3\n\ty : 4") + "p", "[name: `abc`, pos: [x: 3, y: 4]]"), (st("name : `abc`", "pos :\n\tx : 3\n\ttag : `zz`", "z : \\!") + "p", "[name: `abc`, pos: [x: 3, tag: `zz`], z: \\!]"),
    (st("a : `ab`", "b : 7", name="q") + "p : q\np", "[a: `ab`, b: 7]"), ("n : 9\ns : `text`\n" + st("a : s", "b : n") + "p", "[a: `text`, b: 9]"), (st("a : `ab` `cd`", "b : 7") + "p", "[a: `abcd`, b: 7]"), (st("a : [1 ~ 3]", "b : 7") + "p", "[a: [1 2 3], b: 7]"),
    (st("a : 1 , 2", "b : 2 + 3") + "p", "[a: [1 2], b: 5]"), (st("a : 1 2", "b : a") + "p", "[a: [1 2], b: [1 2]]"), ("p : [\n\ta : `ab`\n\tb : 7\n]\n(p)", "[a: `ab`, b: 7]"),
    ("a : 9\n" + st("a : 5", "b : a", "c : `xy`") + "p", "[a: 5, b: 5, c: `xy`]"), ("a : 3\n" + st("a : a", "c : `xy`") + "p", "[a: 3, c: `xy`]"),      # 欄の名前は外の名前より先に見え、欄の右辺の自分の名前は外の名前
    (MK + "mk \\a \\b", "[x: \\a, y: \\b]"), (MK + "mk 3 4", "[x: 3, y: 4]"), (M + st("a : " + A, "b : 7") + "p", "[a: 6, b: 7]"), (st("x : 3", "y : 4") + "u : z ? p\nu 1", "[x: 3, y: 4]"),
    ("s : `ab`\nt : `cde`\ns , t", "[`ab` `cde`]"), ("q : `ab` , `cde`\nq", "[`ab` `cde`]"), ("s : `abcd`\ns , `ef` , s", "[`abcd` `ef` `abcd`]"),      # 文字列だけの並び
]
STOP = [      # まだ印字できない形: 違う物を出さない
    st("a : 1.5", "b : 7") + "p", "inc : v ? v + 1\n" + st("a : inc", "b : 7") + "p", "tl : [a ~r] ? r\n" + st("a : tl 1 2 3", "b : 7") + "p", st("a : [* 2,] 1 2 3", "b : 7") + "p", st("a : (1 2) | 3", "b : 7") + "p", M + st("a : `ab`", "b : " + A) + "p",
    M + st("a : " + A + " > 9", "b : 7") + "p", M + st("a : " + A + " 2", "b : 7") + "p", st("a : (1 2) , (3 4)", "b : 7") + "p", "mk : a [~b] ? [\n\tx : a\n\ty : b\n]\nmk 1 2 3", MK + "mk \\a 4", st("a : `ab`", "b : 7") + "p | 9", st("a : `ab`", "b : 7") + "p , 5",
    st("a : `ab`", "b : 7") + "u : x ? p\nu 1", st("x : 1 2", "y : 4") + "(p 5) ' 0", st("x : 1 2", "y : 4") + "u : x ? p\nu 1", st("a : a", "c : `xy`") + "p", st("a : b", "b : a", "c : `xy`") + "p",
]
S = "pt :\n\tx : 3\n\ty : 4\n\nqt :\n\tx : 7\n\ty : @0x10000\n\n"; K = {"k0": "k0 : v ? v > 9\n", "mk": MK, "wt": "wt :\n\tx : 3\n\ty : (@0x10000) > 9\n\n"}
GONE = ["(1 > 2)", "(" + A + " > 9)", "(" + A + " > 3)", "(1 / 0)", "(" + A + " / (" + A + " - 6))", "(pt ' q)", "(pt ' 7)", "(k0 " + A + ")", "(wt ' y)", "((" + A + " > 9) & 3)", "((" + A + " > 9) & qt)", A, "(pt ' x)", "9"]
ROW = ["5 , %s , pt", "pt , %s , qt", "pt , %s , 5", "%s , pt , 5", "5 %s pt", "pt %s qt", "pt , 5 , %s , qt", "pt , %s", "(mk 1 2) , %s , pt"]
PICK = ["%s", "(%s) ' 0", "(%s) ' 1", "(%s) ' 2", "(%s) ' -1", "(%s) ' 1 ' y", "||%s||", "((%s) ' 1) + 1", "(%s) ' 1~", "nn : %s\nnn ' 1", "nn : %s\n(nn ' 1) ' y", "u : k ? %s\n(u 1) ' 1", "u : k ? %s\n((u 1) ' 1) ' x", "u : k ? (%s) ' 1\nu 1", "g : [a ~r] ? r ' 0\ng (%s)", "g : [~r] ? r ' 1\ng (%s)",
        "g : [a b] ? b\ng (%s)", "g : v ? v ' x\ng ((%s) ' 1)", "g : v ? v + 1\ng ((%s) ' 1)", "g : [~v] ? ||v||\ng ((%s) ' 1)"]
def gone(k, seed):
    out = []
    for r, g, p in itertools.product(ROW, GONE, PICK): s = p.replace("%s", r % g); out.append(("%s | %s" % (r % g, p.replace("\n", "⏎")), M + "".join(d for n, d in K.items() if n in s) + S + s))
    return random.Random(seed).sample(out, k) if k else out
def rnd(seed, n):
    R = random.Random(seed)
    def text(k): return "".join(R.choice("abcxyz 01") for _ in range(k))
    def leaf(seen):
        c = R.random()
        if c < .25: return str(R.randint(0, 99))
        if c < .32: return "-%d" % R.randint(1, 99)
        if c < .5: return "`%s`" % text(R.randint(1, 5))
        if c < .62: return "\\" + R.choice("abcxyz")
        if c < .78: return " ".join(str(R.randint(0, 9)) for _ in range(R.randint(2, 4)))
        if c < .84: return "(3 < 2)"
        if c < .9: return "[%d ~ %d]" % (R.randint(0, 3), R.randint(4, 6))
        return R.choice(seen + ["nn", "ss"])
    def fields(d):
        out = []; seen = []
        for nm in R.sample(["a", "b", "c", "name", "x_1"], R.randint(1, 4)):
            if d and R.random() < .2: out.append(nm + " :\n\t" + "\n".join(fields(d - 1)).replace("\n", "\n\t"))
            else: out.append("%s : %s" % (nm, leaf(seen))); seen.append(nm)
        return out
    for i in range(n): yield "r%d" % i, "nn : 12\nss : `text`\n" + st(*fields(2)) + "p"
def main(what):
    bad = 0
    if "例" in what:
        for src, want in CASES:
            w, c = T.interp(src + "\n"), T.comp(src + "\n")
            if w != want or T.norm(c) != T.norm(want): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, src))
        print("例: %d 件" % len(CASES))
    if "断" in what: bad += T.both([("断%d" % i, s) for i, s in enumerate(STOP)], len(STOP), "断")
    if "消" in what: k, seed = ([int(z) for z in what if z.isdigit()] + [600, 1][len([z for z in what if z.isdigit()]):])[:2]; bad += T.both(gone(k, seed), .8 * (k or 2520), "消")
    if "乱数" in what: k, seed = ([int(z) for z in what if z.isdigit()] + [250, 1][len([z for z in what if z.isdigit()]):])[:2]; bad += T.both(rnd(seed, k), .1 * k, "乱数")
    return bad
if __name__ == "__main__":
    b = main(sys.argv[1:] or ["例", "断", "消", "乱数"]); print("%d 件 NG" % b if b else "全部 ok"); sys.exit(1 if b else 0)
