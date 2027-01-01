#!/usr/bin/env python3
"""構造体を、欄を引く・位置で引く・範囲で切り出す・別名を付ける・括りの仮引数へ渡す・並べる形(coproduct_spec R26・R115、guide/reference.md §5)。
コンパイラは、構造体を欄の値の並びで持つ。欄が器や構造体だと並びが潰れて、別の欄の値を出していた(`x : 3 9` ⏎ `y : 4` の `(pt ' 1~) ' 0` が 9)。
- 例: 仕様から手で出した答え
- 表: 構造体の作り(数の欄だけ・器の欄・入れ子・欄 1 つ × 字面・メモリ・関数の答え)× 使い方。コンパイラの値を処理系の値と比べ、違う値は 1 件も許さない(出せないなら断る)
- 数と: 構造体と数を `,` で並べた積 × 取り出し方 × 使い方(前は [+] ((pt , 1 , 2) ' 1~) が 3 でなく `!_`)
使い方: python3 test_struct_use.py [例|表|数と] [件数] [種]"""
import itertools, os, random, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T
PT = "pt :\n\tx : 3\n\ty : 4\n\n"; P3 = "pt :\n\tx : 3\n\ty : 4\n\tz : 5\n\n"; RG = "pt :\n\tx : [0 ~ 2]\n\ty : [1 ~ 3]\n\n"; MK = "mk : a b ? [\n\tx : a\n\ty : b\n]\n"
CASES = [      # (源, 処理系の答え)
    (PT + "pt ' 1~", "[y: 4]"), (PT + "(pt ' 1~) ' y", "4"), (PT + "(pt ' 1~) ' 0", "4"), (PT + "(pt ' 1~) ' x", "!_"), (PT + "pt ' 0~", "[x: 3, y: 4]"), (PT + "pt ' [0 ~ 1]", "[x: 3, y: 4]"), (PT + "pt ' ~1", "[y: 4]"),
    (P3 + "pt ' [1 ~ 2]", "[y: 4, z: 5]"), (P3 + "pt ' [2 ~ 1]", "[y: 4, z: 5]"), (P3 + "(pt ' [2 ~ 1]) ' 0", "5"), (P3 + "[0 ~ 1] @ pt", "[x: 3, y: 4]"), (P3 + "pt ' [1 ~ 5]", "!_"), (P3 + "pt ' -2~", "[y: 4, z: 5]"), (P3 + "(pt ' [1 ~ 2]) ' 0", "4"), (P3 + "||pt ' [0 ~ 1]||", "2"),
    (P3 + "||1 pt||", "2"), (P3 + "||pt||", "3"), (P3 + "g : [z x] ? z * 10 + x\ng pt", "53"), (P3 + "g : [x ~r] ? ||r||\ng pt", "3"),
    (RG + "g : [y] ? y\ng pt", "[1, 2, 3]"), (RG + "g : [~p] ? (p ' 1~) ' 0\ng pt", "[1, 2, 3]"), (RG + "g : [x y] ? ||x|| + y ' 1\ng pt", "5"), ("pt :\n\tx : 0 1 2\n\ty : 1 2 3\n\ng : [~p] ? ||(p ' 1~)||\ng pt", "1"),
    (PT + "(((pt , 1 , 2) ' 1~) ' 0) + 1", "2"), (PT + "[+] ((pt , 1 , 2) ' 1~)", "3"), (PT + "((1 , 2 , pt) ' 1) + 1", "3"), (PT + "||((pt , 1 , 2) ' 1~)||", "2"), ("0x10010 # 1\n" + PT + "(1 , 2 , pt) ' (@0x10010)", "2"),
    ("pt :\n\tx : 1 2\n\ty : 4\n\npt", "[x: [1, 2], y: 4]"), (MK + "ln : p q ? [\n\ts : p\n\te : q\n]\n(ln (mk 1 2) (mk 4 6)) ' 1 ' 0", "4"), (MK + "ln : p q ? [\n\ts : p\n\te : q\n]\n||(ln (mk 1 2) (mk 4 6)) ' s||", "2"),
]
M = "0x10000 # 6\n0x10008 # 7\n"; A, B = "(@0x10000)", "(@0x10008)"
SHAPE = {"数・字面": P3, "数・メモリ": M + "pt :\n\tx : @0x10000\n\ty : 4\n\tz : @0x10008\n\n", "数・関数": M + "mk : a b ? [\n\tx : a\n\ty : b\n\tz : a + b\n]\npt : mk " + A + " 4\n", "2 欄": M + "pt :\n\tx : @0x10000\n\ty : 4\n\n", "1 欄": M + "pt :\n\tx : @0x10000\n\n",
         "名前の欄": M + "w : @0x10000\npt :\n\tx : w\n\ty : 4\n\tz : 5\n\n", "器・字面": "pt :\n\tx : 3 9\n\ty : 4\n\tz : 5\n\n", "器・メモリ": M + "pt :\n\tx : " + A + " 9\n\ty : @0x10008\n\tz : 5\n\n", "器が中": M + "pt :\n\tx : 3\n\ty : " + A + " 8\n\tz : 5\n\n",
         "器が 2 つ": "pt :\n\tx : 3 9\n\ty : 4 8\n\n", "器・関数": M + "mk : a b ? [\n\tx : a b\n\ty : b\n]\npt : mk " + A + " 4\n", "入れ子・字面": "pt :\n\tx :\n\t\ta : 1\n\t\tb : 2\n\ty : 4\n\n", "入れ子・メモリ": M + "pt :\n\tx :\n\t\ta : @0x10000\n\t\tb : 2\n\ty : @0x10008\n\n",
         "器が 2 つ・長さ違い": M + "pt :\n\tx : 3 9\n\ty : 4 " + B + " 7\n\n", "範囲が 2 つ": "pt :\n\tx : [0 ~ 2]\n\ty : [1 ~ 3]\n\n", "範囲と数": "pt :\n\tx : [0 ~ 2]\n\ty : 4\n\n", "入れ子が 2 つ": M + "pt :\n\tx :\n\t\ta : 1\n\t\tb : @0x10000\n\ty :\n\t\ta : 4\n\t\tb : 5\n\n"}
CUT = ["[0 ~ 1]", "[1 ~ 1]", "[1 ~ 2]", "[2 ~ 1]", "[1 ~ 5]", "1~", "~1", "~2", "-1~"]
USE = ["pt ' 0", "pt ' 1", "pt ' -1", "pt ' y", "pt ' x", "pt ' q", "pt ' 7", "||pt||", "(pt ' x) ' 1", "(pt ' 1) + 1", "1 @ pt", "y @ pt", "0 @ (1~ @ pt)", "pt == pt", "(pt == pt) ' y", "(pt | 5) ' y", "((3 < 5) & pt) ' y", "||(3 < 5) & pt||", "pt + 1", "(pt + 1) | 9",
       "g : [~p] ? p ' 1\ng pt", "g : [~p] ? ||p||\ng pt", "g : [~p] ? p ' y\ng pt", "g : [~p] ? (p ' 1~) ' 0\ng pt", "g : [~p] ? ||(p ' 1~)||\ng pt", "g : [~p] k ? p ' k~\ng pt 1", "g : [~p] ? p\n(g pt) ' y", "g : [~p] ? p\n||g pt||", "s : [~p] ? p ' x + p ' y\ns pt",
       "g : [y] ? y\ng pt", "g : [x y] ? y\ng pt", "g : [y x] ? y\ng pt", "g : [a ~r] ? ||r||\ng pt", "g : [x ~r] ? ||r||\ng pt", "g : [x ~r] ? r ' y\ng pt", "g : [x y ~r] ? y + ||r||\ng pt", "g : [y x ~r] ? ||x|| + ||r||\ng pt", "g : p ? p ' y\ng pt", "g : p ? p ' 1\ng pt", "g : p ? ||p||\ng pt",
       "q : pt\nq ' 1", "q : pt\nq ' y", "q : pt\n(q ' 1~) ' 0", "q : pt\n||q||", "||1 pt||", "(1 pt) ' 1", "||pt 1||", "||pt , 1||", "(pt , 1) ' 1", "((pt , 1) ' 1) ' 0", "((pt , 1) ' 0) ' y", "||pt pt||", "((pt pt) ' 1) ' y", "ps : pt , pt\n(ps ' 1) ' y", "ps : pt , pt\n||ps||", "qs : pt pt\n||qs||", "qs : [k : 1] pt\n||qs||",
       "u : k ? pt ' y\nu 1", "u : k ? (pt ' 1~) ' 0\nu 1", "u : k ? pt\n(u 1) ' y", "u : k ? pt\n(u 1) ' 1", "u : k ? pt\n||u 1||", "i : 1\npt ' i~", "i : 1\npt ' @i", "inc : v ? v + 1\ninc pt", "y : pt\n(y ' y) + 1", "h : [~p] ? p ' x\nh pt", "||(pt ' 1~) pt||", "((pt ' 1~) == pt) | 3", "0x10000 # 1\n(pt ' x) ' 0", "0x10000 # 1\ng : [y x] ? x\ng pt"] \
      + [f % k for k in CUT for f in ("||(pt ' %s)||", "(pt ' %s) ' 0", "(pt ' %s) ' y", "g : [y] ? y\ng (pt ' %s)", "q : pt ' %s\nq ' 0")]
# ---- 構造体と数を `,` で並べた積(数は 1 要素の器で持つので、切り出し・残り・畳みで取り出した数は、出せないなら断る)
SD = {"pt": "pt :\n\tx : @0x10000\n\ty : 4\n\n", "qt": "qt :\n\tx : 3\n\ty : @0x10008\n\tz : 5\n\n"}
ROW = ["pt , 1", "1 , pt", "pt , 1 , 2", "1 , pt , 2", "1 , 2 , pt", "pt , qt , 1", "pt , (@0x10008)", "pt , 1 , (@0x10008)", "pt , 1 , qt", "pt , 1 , 2 , 3"]
PICK = ["%s", "(%s) ' 0", "(%s) ' 1", "(%s) ' -1", "(%s) ' 1~", "(%s) ' ~1", "(%s) ' ~0", "(%s) ' 2~", "(%s) ' [1 ~ 2]", "(%s) ' [0 ~ 1]", "(%s) ' -2~", "rs (%s)", "rt (%s)", "hd (%s)", "sd (%s)", "(%s) ' (@0x10010)", "(%s) ' (@0x10010)~"]
THEN = ["%s", "(%s) ' 1", "((%s) ' 0) ' 0", "((%s) ' 1) ' 0", "((%s) | 9) ' 0", "(%s) + 1", "((%s) ' 0) + 1", "((%s) ' 1) + 1", "||%s||", "[+] (%s)", "[* 2] (%s)", "(%s) = 1", "((%s) = 9) | 8", "(%s) ' x", "((%s) ' 0) ' x", "((%s) ' 0) ' y", "-(%s)", "g (%s)", "ad (%s)", "(%s) , 9", "||(%s) , 9||", "1 (%s)", "||1 (%s)||", "sm (%s)", "(sm (%s)) + 1", "ln (%s)", "||(%s) ' 1~||"]
FD = {"rs": "rs : [~r] ? r\n", "rt": "rt : [a ~r] ? r\n", "hd": "hd : [a ~r] ? a\n", "sd": "sd : [a b ~r] ? b\n", "g": "g : v ? v + 1\n", "ad": "ad : [a b] ? a * 10 + b\n", "sm": "sm : [~r] ? [+] r\n", "ln": "ln : [~r] ? ||r||\n"}
def beside(k, seed):
    """構造体と数の積 × 取り出し方 × 使い方 × 置き場(その場・名前・関数の中)。答えに構造体が残る物は除く"""
    out = []
    for r, a, b, w, nm in itertools.product(ROW, PICK, THEN, ["%s", "w : %s\nw", "u : k ? %s\nu 1"], (0, 1)):
        t = ("ps : " + r + "\n" if nm else "") + w.replace("%s", b.replace("%s", a.replace("%s", "ps" if nm else r))); ws = set(re.findall(r"[a-z]+", t))
        out.append(("%s | %s | %s" % (r, a, b), M + ("0x10010 # 1\n" if "0x10010" in t else "") + "".join(SD[z] for z in SD if z in ws) + "".join(FD[z] for z in FD if z in ws) + t))
    return [p for p in random.Random(seed).sample(out, k) if ": " not in T.interp(p[1] + "\n")]
def main(what):
    bad = 0
    if "例" in what:
        for src, want in CASES:
            w, c = T.interp(src + "\n"), T.comp(src + "\n"); shown = want.startswith("[")      # 構造体そのものの印字は、コンパイラの綴りが違うので処理系だけ見る
            if w != want or not shown and T.norm(c) != T.norm(want) and not c.startswith("断り"): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, src))
        print("例: %d 件" % len(CASES))
    if "表" in what:
        ps = [("%s | %s" % (s, u.replace("\n", "⏎")), d + u) for (s, d), u in itertools.product(SHAPE.items(), USE)]
        bad += T.both([p for p in ps if ": " not in T.interp(p[1] + "\n")], 850, "表(答えが構造体の物は除く)")
    if "数と" in what:
        k, seed = ([int(z) for z in what if z.isdigit()] + [600, 1][len([z for z in what if z.isdigit()]):])[:2]; bad += T.both(beside(k, seed), .97 * k, "数と並べた積")
    return bad
if __name__ == "__main__":
    b = main(sys.argv[1:] or ["例", "表", "数と"]); print("%d 件 NG" % b if b else "全部 ok"); sys.exit(1 if b else 0)
