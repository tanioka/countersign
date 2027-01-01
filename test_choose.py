#!/usr/bin/env python3
"""test_choose.py — 条件で文字列や器を選ぶ形 ``(c & a) | b`` の試験。

仕様(value_spec V7・V8): `c & a` は、c が `!_` なら a を読まずに `!_`、そうでなければ a。`l | r` は、l が `!_` でなければ l、`!_` なら r。
コンパイラは、答えが数 1 つと限らない物を、値が `!_` なら次へ進む枝(印 "fall")に直して出す(sign_rows.choose)。ソースに書いた枝は、選んだ枝の値が `!_` でも答え。
ここで見る事:
  1. 例: 答えを仕様から手で出した源。選ぶ形を、答え・並びの項・実引数・長さ・添字・畳み・写像・条件・名前の右辺・再帰に置く
  2. 同じ: 選ぶ形と、同じ答えの枝を持つ関数で、処理系の答えもコンパイラの答えも同じか
  3. 表: 選ぶ物の種類 × 書き方 × 置く所 × 走らせる時に読む数
  4. 直した違い: 消えうる文字・文字列(`1 (c & \\y) 2` は、消えれば数の並び)、空になりうる畳み(`([+] v) a`)など、違う値を出していた形。断るのはよい
  5. 乱数の源
処理系の答えと、機械語を emu_cpu で走らせた答えを比べる(--strict)。
python test_choose.py [件数] [種]"""
import collections, random, re, sys
import test_flow_items as F, test_slots as T
bad = 0
H = {"st": "[~v] ? `<` v `>`", "ln": "[~v] ? ||v||", "hd": "[a ~q] ? a", "tl": "[a ~q] ? q", "id": "[~v] ? v", "sm": "[~v] ? [+] v", "ad": "a b ? a * 10 + b", "k1": "a ? a", "w1": "x [~v] ? x v", "ap": "g x ? @g x",
     "tw": "n ? n (n + 1)", "ev": "n ?\n\tn > 5 : n (n + 1)\n", "h3": "a b c ? a * 100 + b * 10 + c", "vd": "a [b c] ? a * 100 + b * 10 + c", "ks": "3 4 5", "nm": "`name`", "up": "[a ~q] ?\n\ta : (a + 1) (up q~)~\n", "ds": "n ?\n\tn > 9 : (ds (n / 10)) (\\0 + (n % 10))\n\t\\0 + n\n", "ys": "n ?\n\tn = 2 : yt (n - 1)\n\tn > 5 : `ab`\n", "yt": "n ?\n\tn > 5 : `ab`\n", "py": "n ?\n\tn > 2 : \\y\n", "sn": "n ?\n\tn > 2 : `yes`\n\t\\n\n"}
def words(t): return re.findall(r"(?<!\\)\b[a-z][a-z0-9]*", re.sub(r"`[^`]*`|\\.", "", t))
def src(body, x=3, call=None, y=5):
    """本体が body の関数 p の源。A・B は走らせる時に読む数(x・y)。body が `:` を含む定義なら、そのまま置く"""
    if body[0] == "\n" or " : " not in body.split("?")[0]: body = "p : x ?%s%s" % ("" if body[0] == "\n" else " ", body)
    call = call or "p A"; need = []
    def add(z):
        if z in H and z not in need: need.append(z); [add(w) for w in words(H[z])]
    for z in words(body + " " + call): add(z)
    s = "0x10000 # %d\n0x10008 # %d\n" % (x, y) + "".join("%s : %s\n" % (z, H[z]) for z in H if z in need) + body + ("\n" if "\n\t" in body else "") + "\n" + call
    return s.replace("A", "(@0x10000)").replace("B", "(@0x10008)")
def same(w, g): return T.norm(w) == T.norm(g) or len(w) == 2 and w[0] == "\\" and g == "`%s`" % w[1] or len(g) == 2 and g[0] == "\\" and w == "`%s`" % g[1]      # 文字の枝と文字列の枝を持つ答えの文字は、長さ 1 の文字列(R24)
def both(s, want=None, may=False):
    """may: 断ってもよい(罠で止まるのも)"""
    global bad
    w, g = F.run(T.interp, s + "\n"), F.run(T.comp, s + "\n")
    if want is not None and T.norm(w) != T.norm(want): bad += 1; print("NG   処理系の答え %s は %s のはず\n%s" % (w, want, s))
    if w.startswith("断り"): return "処"
    if (g.startswith("断り") or g == "罠") and may: return "断"
    if not same(w, g): bad += 1; print("NG   処理系 %s / コンパイラ %s\n%s" % (w, g, s)); return "違"
    return "同"
CASES = [      # (本体か定義, x, 答え, 呼び)
    # 答えの所
    ("x > 2 & `yes` | `no`", 3, "`yes`"), ("x > 2 & `yes` | `no`", 1, "`no`"), ("(x > 2) & (1 2) | (3 4 5)", 3, "[1, 2]"), ("(x > 2) & (1 2) | (3 4 5)", 1, "[3, 4, 5]"), ("x > 2 & \\y | \\n", 1, "\\n"), ("x > 2 & ks", 1, "!_"),
    ("x > 5 & `big` | x > 2 & `mid` | `low`", 3, "`mid`"), ("x > 5 & `big` | x > 2 & `mid` | `low`", 1, "`low`"), ("x > 2 & (x > 5 & (1 2) | (3 4)) | (5 6)", 3, "[3, 4]"), ("p : [a ~q] ? q | (8 9)", 3, "[8, 9]"), ("p : [a ~q] ? q | (8 9)", 3, "[5]", "p A B"),
    # 並びの項・連結・撒く
    ("9 (x > 2 & (1 2) | (3 4 5)) 8", 1, "[9, 3, 4, 5, 8]"), ("9 (x > 2 & (1 2) | (3 4 5))~ 8", 3, "[9, 1, 2, 8]"), ("9 (x > 2 & (1 2)) 8", 1, "[9, 8]"), ("`<` (x > 2 & `yes` | `no`) `>`", 3, "`<yes>`"), ("`<` (x > 2 & `yes` | `no`) `>`", 1, "`<no>`"),
    ("x ` item` (x > 1 & \\s)", 3, "`3 items`"), ("x ` item` (x > 1 & \\s)", 1, "`1 item`"), ("(x < 0 & `-` | `+`) x", 3, "`+3`"), ("(x > 2 & (1 2) | ks) (x > 5 & (6 7) | ks)", 3, "[1, 2, 3, 4, 5]"),
    # 実引数・長さ・添字・畳み・写像
    ("ln (x > 2 & (1 2) | (3 4 5))", 1, "3"), ("st (x > 2 & `yes` | `no`)", 1, "`<no>`"), ("tl (x > 2 & ks | (8 9))", 3, "[4, 5]"), ("hd (x > 2 & `yes` | `no`)", 1, "\\n"), ("ad (x > 2 & (1 2) | (3 4))", 1, "34"), ("ad (x > 2 & (1 2) | (3 4))~", 3, "12"),
    ("w1 x (x > 2 & (1 2) | (3 4 5))", 3, "[3, 1, 2]"), ("||x > 2 & (1 2) | (3 4 5)||", 1, "3"), ("||x > 2 & `yes` | `no`||", 3, "3"), ("(x > 2 & ks | (8 9)) ' 1", 3, "4"), ("(x > 2 & `yes` | `no`) ' 1", 1, "\\o"), ("[+] (x > 2 & ks | (8 9))", 1, "17"),
    ("[* 2,] (x > 2 & ks | (8 9))", 3, "[6, 8, 10]"), ("(x > 2 & (1 2) | (3 4 5)) , 9", 1, "[[3, 4, 5], [9]]"), ("(x > 2 & (1 2) | (3 4 5)) = 5", 3, "!_"), ("(tl (x > 2 & ks | (8 9)))~ (hd (x > 5 & ks | (6 7)))", 3, "[4, 5, 6]"),
    # 条件の所・選ぶ形の中
    ("\n\t(x > 2 & ks) : 5\n\t6\n", 3, "5"), ("\n\t(x > 2 & ks) : 5\n\t6\n", 1, "6"), ("(x > 2 & `yes` | (1 < 0)) & 5 | 6", 1, "6"), ("(x > 2 & \\y | \\n) & 5 | 6", 1, "5"), ("((x > 2 & ks) | (8 9)) & `ab` | `cd`", 1, "`ab`"),
    # 残りの器・`!_` の来る名前
    ("p : [a b ~q] ? ||a > 2 & (1 2) | (b 7 8)||", 3, "2"), ("p : [a b ~q] ? ||a > 9 & (1 2) | (b 7 8)||", 3, "2"), ("p : [a ~q] ? 9 (a > 9 & q | (a a))", 3, "[9, 3, 3]"), ("p : [a ~q] ? ||q | (7 8)||", 3, "2"), ("p : [a ~q] ? (q~ | (7 8))~ a", 3, "[7, 8, 3]"),
    ("p : x [~v] ? x > 9 & (7 8) | (x > 1 & v | x)", 3, "[5]", "p A B"), ("p : x [~v] ? x > 9 & (7 8) | (x > 5 & v | x)", 3, "3", "p A B"), ("p : x [~v] ? x > 2 & v~ | (1 2)", 3, "[5, 6]", "p A B 6"),
    # 名前の右辺・いちばん外の式・関数に包んだ選ぶ形
    ("sel : A > 2 & ks | (8 9)", 1, "[8, 9]", "sel"), ("sel : A > 2 & nm | `none`", 3, "4", "||sel||"), ("k : 2", 3, "`name`", "A > k & nm | `none`"), ("se : c [~a] [~b] ? c & a | b", 1, "`b`", "se (A > 2) `ab` `cd`"),
    # 再帰
    ("up2 : [a ~q] ? a & ((a + 1) (up2 q~)~)", 3, "[4, 6, 7]", "up2 A 5 6"), ("rv : [a ~q] ? a & ((rv q~)~ a)", 3, "[7, 5, 3]", "rv A 5 7"), ("cd : n ? n > 0 & (n (cd (n - 1))~)", 3, "[3, 2, 1]", "cd A"), ("dg : n ? n > 9 & ((dg (n / 10)) (n % 10)) | n", 123, "[1, 2, 3]", "dg A"),
    ("ac : n [~s] ? n > 0 & (ac (n - 1) (s~ n)) | s", 3, "[9, 3, 2, 1]", "ac A 9"), ("rp : n [~s] ? n > 1 & (s (rp (n - 1) s)) | s", 3, "`ababab`", "rp A `ab`"),
    # 書き込みは、選んだ辺だけ
    ("p : x ? x > 2 & ((0x10010 # 6) & (1 2)) | ((0x10010 # 7) & (3 4))", 3, "[1, 2, 6]", "(p A) (@0x10010)"), ("p : x ? x > 2 & ((0x10010 # 6) & (1 2)) | ((0x10010 # 7) & (3 4))", 1, "[3, 4, 7]", "(p A) (@0x10010)"),
    # 番地で渡した関数・掴んだ値のある関数の答え
    ("p : x ? ap $(y ? 9 (y > 2 & ks | (x y))) (x + 2)", 1, "[9, 3, 4, 5]"), ("p : x [~v] ? ap $(y ? 3 (y > x & v | (7 y))) 2", 3, "[3, 7, 2]", "p A B 6"), ("g : x y ? 5 ((x > y) & (x y) | (y x))", 3, "[5, 3, 2]", "ap $(g 2) A"),
    # 枝・答えに、そのまま書いた流れ `v~` は、閉じた器 `(v~)` と同じ値
    ("p : x [~v] ?\n\tx > 2 : v~\n\t1 2\n", 3, "[5, 6]", "p A B 6"), ("p : x ? (tl x 7 8)~", 3, "[7, 8]"), ("p : [~v] ?\n\t||v|| > 9 : v~\n\t(v 1)\n", 3, "[3, 5, 1]", "p A B"),
    # 枝は、条件が成り立てば、値が空でもそれが答え(2026-12-31 の決め)。`(c & a) | b` は、値が空なら b(V7)
    ("p : [~v] ?\n\t9 > 5 : tl v\n\t1 2\n", 3, "!_"), ("\n\t9 != 4 : tl \\p\n\t`ax`\n", 3, "!_"), ("(9 > 5) & (tl x) | (1 2)", 3, "[1, 2]"), ("\n\t1 : (x < 2) & \\p\n\t`ax`\n", 3, "!_"),
    # 空の畳みは `!_`。後ろの項を取らず、実引数なら消えて後ろが詰まる(V3)
    ("p : [~v] ? ([+] v) ||v||", 3, "[15, 3]", "p A B 7"), ("p : [a ~v] ? ([+] v) a", 3, "3"), ("p : [a ~v] ? ([+] v) a 1", 3, "[12, 3, 1]", "p A B 7"), ("p : [a ~v] ? w1 ([+] (tl v)) 4 5", 3, "[4, 5]", "p A B"), ("p : [a ~v] ? w1 ([+] (tl v)) (4 5)", 3, "[7, 4, 5]", "p A B 7"),
    ("p : [a ~v] ? 1 ([+] (tl v)) 4", 3, "[1, 4]", "p A B"), ("w1 ([+] (x > 9 & (1 x))) (4 5)", 3, "[4, 5]"), ("p : [~v] ?\n\tv : ([* 2,] v)\n\t(sm v) 7 8 9\n", 4, "[8]"),
    # 処理系: 本体の `|` の左が、空かもしれない文字列・番地(速い道が、空の文字列を値と見ていた)
    ("(tl `a`) | \\r", 3, "\\r", "p 3"), ("(tl `a`) | 7", 3, "7", "p 3"), ("||(tl `a`) | (1 2)||", 3, "2"), ("ag : n ?\n\tn > 5 : 0x10000\n\np : x ? (ag x) | 7", 3, "7", "p 3"), ("(tl `ab`) | \\r", 3, "`b`"),
    # 並びの途中の関数は、要素に数えない(`(x g)` は x、`(x g x)` は x と g x)
    ("h3 A (ad 1 (x k1)) 7", 3, "437"), ("h3 A (k1 (x k1)) 7", 3, "337"), ("h3 A (ad (x k1 x)) 7", 3, "637"), ("h3 A (ad 1 (x ad)) 7", 3, "437"),
    # 数 1 つだけが来る `[~v]` の v は、長さ 1 の器(`[5] + 1` は `!_`)。ほかの枝の数と混ざっても、器のまま
    ("p : x [~v] ?\n\tx > 5 : v\n\tsm v\n", 8, "!_", "(p A B) + 1"), ("p : x [~v] ?\n\tx > 5 : v\n\tsm v\n", 3, "6", "(p A B) + 1"), ("p : x [~v] ? x > 5 & v | (sm v)", 8, "[5]", "p A B"), ("p : [~v] ? (v~ ([+] v > 7))", 4, "!_", "(p A) + 1"), ("p : [~v] ? (v~ ([+] v > 7))", 4, "[4]"),
    ("p : [~v] ? ([+] v) & ((2 > 3 & v | v)~ (2 > 7 & 3)) | (tw ||v||)", 4, "!_", "(p A) + 1"), ("p : [~v] ?\n\t||v|| > 9 : v\n\tsm v\n", 8, "8"), ("p : [~v] ? 9 > 5 & (7 + 1) | (sm v)", 3, "[8]", "id (p A B)"),
    # 積の器の辺が消えれば、`,` も消えて数(V4)
    ("((x + 2) , (ev x)) + 1", 1, "4"), ("h : x ? (x + 2) , (ev x)\np : x ? (h x) + 1", 1, "4"), ("h : x ? (x + 2) , (ev x)\np : x ? (h x) + 1", 6, "!_"), ("h : x ? (ev x) , (x + 2)\np : x ? 1 + (h x)", 1, "4"),
    # 消えうる文字列を並べ、何も残らなければ右: FizzBuzz(ds は数を十進の文字列にする)
    ("(x % 3 = 0 & `fizz`) (x % 5 = 0 & `buzz`) | (ds x)", 15, "`fizzbuzz`"), ("(x % 3 = 0 & `fizz`) (x % 5 = 0 & `buzz`) | (ds x)", 9, "`fizz`"), ("(x % 3 = 0 & `fizz`) (x % 5 = 0 & `buzz`) | (ds x)", 10, "`buzz`"), ("(x % 3 = 0 & `fizz`) (x % 5 = 0 & `buzz`) | (ds x)", 14, "`14`"), ("(x % 3 = 0 & `fizz`) (x % 5 = 0 & `buzz`) | (ds x)", 7, "\\7"),
    # 枝の中の呼びが答える文字列と数の計算: 空なら `!_` で消えて数、空でなければ `!_`
    ("(ys x) + 1", 3, "1"), ("(ys x) + 1", 9, "!_"), ("((ys x) + 1) | (7 8)", 3, "1"), ("((ys x) + 1) | (7 8)", 9, "[7, 8]"), ("2 ^ (ys x)", 3, "2"), ("(9 - (ys x)) | 7", 9, "7"),
    # 来なかった文字を `[~v]` で受ける
    ("ln (py x)", 1, "0"), ("st (py x)", 1, "`<>`"), ("st (py x)", 3, "`<y>`"), ("ln (x > 2 & \\y)", 1, "0")]
MAY = [      # 種類が実行で決まるので、断ってよい(違う値は出さない)
    ("9 (py x) 8", 1), ("9 (x > 2 & \\y)~ 8", 1), ("w1 5 (py x)", 1), ("(py x) | 7", 1), ("x (x > 2 & `ab`) x", 1), ("(9 (py x)) + 1", 1), ("(sn x) + 1", 1), ("(x > 2 & `yes` | \\n) + 1", 1), ("st (x > 2 & 9 | (4 4))", 3), ("(x > 2 & `yes`) , 9", 1), ("x > 2 & 5 | `no`", 1),
    ("vd (x > 2 & x | (2 6)) (7 9)", 1), ("vd (x > 2 & x | (2 6)) (7 9)", 3), ("vd (x > 2 & (6 2 3) | ks) (x 9)", 1), ("1 (py x) 2", 1), ("1 (id (tl `a`)) 2", 3), ("p : [a b ~q] ? (q ' 2) >= a & (\\r \\r) | (id (tl `a`))", 3, "1 (p A) 2"),
    ("((x + 2) , ((k1 (x > 5)) & (ev x))) + 1", 1), ("[+] ((x + 2) , (x > 5 & ks)) 1", 1), ("h : x ? (x + 2) , (x > 5 & ks)\np : x ? (h x) + 1", 1),
    ("w1 (4 < 1) (x > 7 & (up (x x)) | (tl x))", 9), ("p : [a b ~q] ? w1 (sm q) (q | (5 b))", 4), ("p : [a ~q] ? ln (a > 9 & (7 8) | ([* 2,] q))", 3), ("k1 (x > 2 & 5 | (1 2))", 1), ("ad (x > 2 & 5 | (1 2))", 3), ("\n\t3 < 4 : 9\n\t`ab`\n", 3)]
KIND = {"文字列": ("`yes`", "`no`"), "文字": ("\\y", "\\n"), "名前の文字列": ("nm", "`no`"), "組む文字列": ("(st `a`)", "(st `bc`)"), "器": ("(1 2)", "(3 4 5)"), "名前の器": ("ks", "(1 2)"), "関数の答え": ("(tl 7 8 9)", "(id 1 2)"), "組む": ("(x 8)", "(x 9 7)"),
        "入れ子": ("[[1 2] [3]]", "[[4] [5 6]]"), "数と器": ("5", "(1 2)")}
WAY = {"選": "x > 2 & %s | %s", "括": "((x > 2) & %s) | %s", "右無": "(x > 2) & %s", "三": "x > 5 & %s | x > 2 & %s | %s", "中": "x > 1 & (x > 2 & %s | %s) | %s"}
PLACE = {"答え": "%s", "項": "9 (%s) 8", "撒く": "9 (%s)~", "長さ": "||%s||", "口": "ln (%s)", "残り": "tl (%s)", "頭": "hd (%s)", "添字": "(%s) ' 0", "写像": "[* 2,] (%s)", "畳": "[+] (%s)", "裸": "ad (%s)~", "後": "w1 x (%s)", "条件": "\n\t(%s) : 5\n\t6\n", "左": "(%s) | (7 7)"}
TEXT = {"答え": "%s", "連結": "`<` (%s) `>`", "後": "`-` (%s)", "長さ": "||%s||", "口": "ln (%s)", "組む": "st (%s)", "頭": "hd (%s)", "添字": "(%s) ' 0", "条件": "\n\t(%s) : 5\n\t6\n", "左": "(%s) | `zz`", "二つ": "`:` (%s) (%s)"}
def table():
    for kn, (a, b) in KIND.items():
        for wn, w in WAY.items():
            e = w % (a, b, a)[:w.count("%s")]
            for pn, p in (TEXT if "文字" in kn else PLACE).items():
                for x in (3, 1): yield src(p.replace("%s", e), x)
def chance(n, seed):
    """乱数の源。型(数・器・文字列)をそろえて、選ぶ形を深い所にも置く"""
    r = random.Random(seed)
    def num(d):
        k = r.randrange(11) if d > 0 else r.randrange(2)
        if k < 2: return r.choice(nums + [str(r.randint(0, 9))])
        return ["(%s + 1)" % num(d - 1), "||%s||" % lst(d - 1), "(%s ' %d)" % (lst(d - 1), r.randrange(3)), "(sm %s)" % lst(d - 1), "([+] %s)" % lst(d - 1), "(hd %s)" % lst(d - 1), "(ln %s)" % lst(d - 1), "(ad %s %s)" % (num(d - 1), num(d - 1)), pick(num, d)][k - 2]
    def cond(d): return "(%s %s %s)" % (num(d), r.choice(["<", ">", "=", "<=", "!="]), r.choice(nums + [str(r.randint(1, 8))])) if r.random() < .85 or not lists else r.choice(lists)
    def pick(t, d):
        k = r.randrange(5)
        return "(%s & %s | %s)" % (cond(d - 1), t(d - 1), t(d - 1)) if k < 2 else "(%s | %s)" % (t(d - 1), t(d - 1)) if k == 2 else "(%s & %s)" % (cond(d - 1), t(d - 1)) if k == 3 else "(%s & %s | %s & %s | %s)" % (cond(d - 1), t(d - 1), cond(d - 1), t(d - 1), t(d - 1))
    def lst(d):
        k = r.randrange(13) if d > 0 else r.randrange(2)
        if k < 2: return r.choice(lists + ["ks", "(%s %s)" % (num(0), num(0))])
        return ["(tl %s)" % lst(d - 1), "(%s %s~)" % (num(d - 1), lst(d - 1)), "(%s~ %s)" % (lst(d - 1), num(d - 1)), "(id %s)" % lst(d - 1), "(tw %s)" % num(d - 1), "([* 2,] %s)" % lst(d - 1), "(w1 %s %s)" % (num(d - 1), lst(d - 1)), "(up %s)" % lst(d - 1), pick(lst, d), pick(lst, d), pick(lst, d)][k - 2]
    def txt(d):
        k = r.randrange(9) if d > 0 else r.randrange(2)
        if k < 2: return r.choice(["`%s`" % r.choice(["ab", "c", "xyz"]), "nm", "\\" + r.choice("pqr")])
        return ["(st %s)" % txt(d - 1), "(%s %s)" % (txt(d - 1), txt(d - 1)), "(`#` %s)" % num(d - 1), "(id %s)" % txt(d - 1), pick(txt, d), pick(txt, d), pick(txt, d)][k - 2]
    for _ in range(n):
        ps, nums, lists, call = r.choice([("x", ["x"], [], "p A"), ("[a ~q]", ["a"], ["q"], "p A" + r.choice(["", " B", " 7 B 9"])), ("[a b ~q]", ["a", "b"], ["q"], "p A" + r.choice(["", " B", " B 6"])), ("x [~v]", ["x"], ["v"], "p A " + r.choice(["B", "B 4", "ks"]))])
        t = r.choice([lst, lst, txt]); e = pick(t, 3) if r.random() < .6 else t(3)
        if r.random() < .3: e = "\n\t%s : %s\n\t%s\n" % (cond(1), t(1), e)
        if r.random() < .3: call = r.choice(["ln (%s)", "id (%s)", "tl (%s)"] if t is lst else ["st (%s)", "ln (%s)", "`-` (%s) `-`"]) % call
        yield src("p : %s ?%s%s" % (ps, "" if e[0] == "\n" else " ", e), r.randint(1, 9), call, r.randint(1, 9))
def main(argv):
    global bad
    n, seed = ([int(a) for a in argv] + [200, 1][len(argv):])[:2]
    for b, x, want, *call in CASES: both(src(b, x, *call), want)
    print("例: %d 件" % len(CASES)); c = collections.Counter(both(src(b, x, *call), may=True) for b, x, *call in MAY); print("種類が実行で決まる形: %s" % dict(c))
    c = collections.Counter(both(s, may=True) for s in table()); print("表: %s" % dict(c))
    if c["断"] > CAP: bad += 1; print("NG   表: 出せない形が %d 件(上限 %d)" % (c["断"], CAP))
    c = collections.Counter(both(s, may=True) for s in chance(n, seed)); print("乱数: %s" % dict(c))
    if c["断"] > .2 * n: bad += 1; print("NG   乱数: 出せない形が多すぎます")
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
CAP = 60
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
