#!/usr/bin/env python3
"""test_mixed_values.py — 数や器の来る所に、関数・構造体・写像の答え・1 段上げた器が混ざる時も、機械語はインタープリタと違う答えを出さない
【仕様】論理の辺・演算の項に丸ごと残った関数は `!_`(value_spec V4・V7)。構造体は 1 つの項で、器のように前から要素を取られない。1 段上げた器 `~xs` は口に丸ごと入る。写像の答えは、要素 1 つでも器
【実装】決められない形は、断る(違う答えは出さない)
- 例: 答えを名指しした例。機械語 = インタープリタ = 書いた答え(断りは不可)
- 断: まだ出せない形。違う答えを出さずに断る(出せるようになれば、書いた答えであること)
- 名: 関数の値(節・別名・口の残る適用・合成・畳み・写像・恒等射。名前を付けた物と、じかに書いた物)× 置く所 × 使い方 から、種を決めて選んだ組
- 溢: 計算の溢れ・比べで消える実引数 × 既定値の口や括りの口のある関数・口より多い実引数 × 置く所 の表から、種を決めて選んだ組
- 度: 溢れうる実引数を、値の時と `!_` の時に分けても、機械語で計算するのは 1 度だけ
- 乱: 種を決めて作った源(既定値の口・写像を並べた器・残りの口を重ねた関数・構造体・書き込みのある項)
使い方: python3 test_mixed_values.py [度|例|断|溢|名|乱 [件数] [種]] …"""
import contextlib, io, itertools, multiprocessing as mp, os, random, re, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import test_slots as T
D = {"inc": "inc : v ? v + 1", "dbl": "dbl : v ? v * 2", "add": "add : a b ? a + b", "tl": "tl : [a ~r] ? r", "ln": "ln : [~v] ? ||v||", "id": "id : [~v] ? v", "sm": "sm : [~v] ? [+] v", "hd": "hd : [a ~r] ? a", "nm": "nm : a ? a",
     "ev": "ev : n ?\n\tn % 2 = 0 : n\n", "gt": "gt : n ?\n\tn > 5 : n\n", "db": "db : v ? [* 2,] v", "dr": "dr : [~v] ? [* 2,] v", "pk": "pk : v ? [> 3,] v", "s2": "s2 : v ?\n\tv > 6 : [- 7,] v\n\t[* 2,] v\n", "mi": "mi : v ? [inc,] v", "vs": "vs : 4 5 6", "tw": "tw : n ? n (n + 1)",
     "fo": "fo :\n\t\ta\n\t\tb : a + 1\n\t? a * 10 + b\n", "fp": "fp :\n\t\ta\n\t\tb : 7\n\t\tc : b\n\t? a * 100 + b * 10 + c\n", "fq": "fq :\n\t\ta\n\t\tb : a\n\t? b\n", "fr": "fr : x [~v] ? sm (id v)\n",
     "mk": "mk : a b ? [\n\tx : a\n\ty : b\n]", "m1": "m1 : a b ? [\n\ty : b\n]", "zt": "zt :\n\tx : 7\n\ty : 1\n\tz : 4\n", "px": "px : p ? p ' x", "py": "py : p ? p ' y", "pw": "pw : a ? mk a 1", "pq": "pq : a b ? mk b a", "f0": "f0 : [~p] ? p", "h1": "h1 : [p ~r] ? p", "t1": "t1 : [p ~r] ? r", "l1": "l1 : [p ~r] ? ||r||",
     "ff": "ff : n ?\n\tn > 7 : mk n 2\n", "gg": "gg : n ?\n\tn > 7 : mk n 2\n\tmk 1 n\n", "kk": "kk : n ?\n\tn > 7 : mk n (gt n)\n\tmk n 1\n", "st": "st : `ab`", "s3": "s3 : `abc`", "v2": "v2 : 7 8",
     "wa": "wa : v ? (0x10008 # v) & (v + 1)", "wb": "wb : v ? (0x10010 # v) & (v * 2)", "wv": "wv : v ? (0x10018 # v) & (v > 9)",
     "ov": "ov : n ? n * 4611686018427387904", "g3": "g3 : a [b ~r] ? a + b", "h2": "h2 : [a b ~r] ? a * 10 + b", "l3": "l3 : p [~r] ? ||r||", "ow": "ow : n ? n * 1844674407370955162", "ab": "ab : v ?\n\tv < 0 : 0 - v\n\tv\n",
     "ss": "ss : p ? p ' x + p ' y", "sw": "sw : p ? mk (p ' y) (p ' x)", "lp": "lp : p ? ||p||", "ad": "ad : p q ? mk (p ' x + q ' x) (p ' y + q ' y)"}
def close(src, more=()):
    """使う定義だけを、呼ばれる物から先に並べる"""
    need, work = set(), [src] + [t for _, t in more]
    while work:
        for w in re.findall(r"[a-z]\w*", work.pop()):
            if w in D and w not in need and w not in dict(more): need.add(w); work.append(D[w])
    return "\n".join([D[w] for w in D if w in need] + [t for _, t in more])
def fn(e, more=(), x=5): return "0x10000 # %d\n%s\nu : x ? %s\nu (@0x10000)" % (x, close(e, more), e)      # 関数の中で、走らせる時に決まる数 x を使う
def top(e, more=(), x=5): return "0x10000 # %d\n%s\n%s" % (x, close(e, more), e)
MT, FC = [("mt", "mt : p q ? (p * 4611686018427387904) q")], [("fc", "fc :\n\t\ta\n\t\tb : 4\n\t? a * 10 + b\n")]
P1, P2 = [("p1", "p1 : [+ 1]")], [("p1", "p1 : _")]; QS = [("q", "q : (mk 5 6) (mk 7 8)")]; SL = [("sl", "sl : v ? [> 6,] v"), ("f", "f : [p ~r] ? (sl p) r~")]
CASE = [# 左が必ずある `&` の右に残った恒等射・節(関数の長さは `!_`、計算で来た `!_` の長さは 0)
        (top("||((3 4) & _)||"), "0"), (top("||(3 & _)|| + 1"), "1"), (top("||(5 & [+ 1])||"), "0"),
        # 関数の値に付けた名前・括りの口の関数を、論理の辺・`,` の辺・演算の項に置く
        (fn("||(p1 & (x x))||", P1), "0"), (fn("inc (p1 & (tl (tl vs)))", P1, 6), "!_"), (fn("(p1 & (x x)) | 7", P1), "7"), (fn("(p1 , x) + 1", P1), "6"), (fn("(x , p1) + 1", P1), "6"), (fn("(p1 | (x > 9)) 8", [("p1", "p1 : ([* 2])")]), "16"),
        (fn("(tl & (x x)) | 9"), "9"), (fn("(p1 | x) + 1", P1), "6"), (fn("ln (x | p1)", P1), "1"), (fn("(3 p1) + 1", P2), "4"), (fn("1 (x p1) 8", P2), "[1, 5, 8]"), (fn("(x _) + 1"), "6"), (fn("(x + p1) 8", [("p1", "p1 : ([* 2])")]), "[5, 8]"), (fn("add ((tl vs) _) 8"), "[11, 8]"),
        # 合成も丸ごとの関数。`,` の辺に値が残れば消え、残らなければ、後ろの項に左から順に当たる
        (fn("(x , (fq dbl)) + 1"), "6"), (fn("add (vs , (inc dbl)) 8"), "[9, 6, 8]"), (fn("((inc (add 1)) , 3) 8"), "[3, 8]"), (fn("((inc fo) , (x > 9)) 8"), "100"), (fn("((fo dbl) , (x > 9)) 8"), "178"),
        # 長さ 1 の器を答える関数を、数で運ぶ残りの口へ通す
        ("0x10008 # 8\n" + close("sm id") + "\np : x [~v] ? sm (id v) > 2\np 1 @0x10008", "8"), ("0x10008 # 8\n" + close("id") + "\np : x [~v] ? ([+] (id v)) + 2\np 1 @0x10008", "10"),
        # 残りの口の関数へ、口より多い実引数。必ず値を答える呼びは消えない
        (top("||sm 1 (inc (ln @0x10000))||"), "1"), (top("(sm 1 (inc (ln @0x10000))) + 1"), "4"), (fn("sm (ev x) (ev 4) 3"), "7"),
        # 1 段上げた器は、値の口に丸ごと入る。後ろの `!_` は既定値の口を埋める
        (top("fq (~(7 2)) (1 / 0) 5"), "[7, 2, 5]"), (top("fq (7 2) (1 / 0) 5"), "[2, 5]"), (fn("(fp (~(vs ' 1~)) (x + 1)) - 1"), "5"), (fn("fq (~(add 5)) 3"), "8"), (fn("inc (~(inc (gt x))) 3"), "5"), (fn("sm (fq (vs ' 1~) 5 (~3) (add x (3 < 2)))"), "14"),
        # 既定値の口に来た、器か数かが走らせる時に決まる並び
        (fn("inc (fq 1 (1 (ev (x + 1))))"), "[2, 6]"), (fn("inc (fq 1 (1 (ev x)))"), "2"),
        # 写像の答えを並べた行: 1 つだけ残っても器で、計算の項では `!_`
        (top("(db (@0x10000) (gt (@0x10000))) + 1"), "!_"), (top("(db (@0x10000) 3) * 2"), "[10, 3, 10, 3]"), (top("-((dr ((@0x10000) > 9)) (@0x10000))"), "-5"), (fn("((db 1) (db (ev x))) - 1"), "!_"), (fn("(db (ev x) 3) + 1"), "!_"), (fn("(f x) + 1", SL), "1"), (fn("(f (tw x)) + 1", SL), "!_"), (fn("2 * (sl (tw x))", SL), "!_"),
        # 書いた並びは、関数に包んで運んでも、長さの見えない器(R143)ではない
        (top("add (1 (pk (add (hd 1) (ev 4))) 1) 8"), "[6, 1, 8]"), (fn("add ((db (ev x)) 1) 8"), "10"), (fn("add ((s2 (sm (tw 7))) (x + 1)) 8", (), 8), "[17, 8]"), (fn("add (tw x) 8"), "!_"),
        # 構造体は 1 つの項: 名前の口・関数の答えを通しても、前から要素を取られない
        (top("(mk (nm (mk 1 5)) 1) ' y"), "1"), (top("(pw (mk 1 5)) ' y"), "1"), (top("(pw (pw (mk 1 5))) ' x ' x ' y"), "5"), (top("(mk (nm (mk 1 5)) (nm (mk 3 4))) ' y ' x"), "3"), (fn("(mk x x) + 1"), "!_"),
        # 構造体を組む呼びの実引数が消えると、口の開いた関数が残る。枝に当たらない関数の答えは `!_` で、長さは 0
        (fn("(mk (gt x) x) + 1"), "1"), (fn("(mk (gt x) x) + 1", (), 8), "!_"), (top("3 - (mk (ev (@0x10000)) 1)"), "3"), (fn("-(mk (gt x) x)"), "!_"), (fn("(mk (gt x) x) * (mk x (gt x))"), "!_"), (fn("||ff x||"), "0"), (fn("||ff x||", (), 8), "2"), (fn("(ff x) + 1"), "1"),
        # 文字列・長さの見える器は、要素が前から口へ入り、余りは答えの隣に並ぶ
        (fn("||mk `ab` 3||"), "2"), (fn("(mk `ab` 3) ' 1"), "3"), (fn("(mk s3) ' 1"), "\\c"), (fn("(mk st) ' y"), "\\b"), (fn("(mk v2) ' y"), "8"), (top("||mk ((@0x10000) 3) 1||"), "0"),
        # 構造体を並べた名前 `q : (mk 5 6) (mk 7 8)` から、構造体を丸ごと引く
        (top("||q ' 1||", QS), "2"), (top("(q ' 1) ' x", QS), "7"), (top("(q ' 1) + 1", QS), "!_"), (top("ln q", [("q", "q : 5 7 (nm zt)")]), "3"), (top("||q||", QS), "2"), (top("ln q", QS), "2"),
        # 写像の答えを畳んだ物は数、選んだ物 `[|]`・`[&]` は器のまま(中置と同じ)
        (top("(sd (@0x10000)) + 1", [("sd", "sd : v ? [+] ([* 2,] v)")]), "11"), (fn("([|] ([* 2,] x) 3) + 1"), "!_"), (top("([&] 3 ([* 2,] (@0x10000))) + 1"), "!_"), (fn("[|] (x > 9) (tl (x x x))"), "[5, 5]"),
        # 答えが `!_` と決まる計算でも、項の中の書き込みは起きる(呼んだ関数の中の物も)
        ("u : a ? (1 2) + (0x10008 # a)\nu 7\n@0x10008", "7"), ("u : a ? (a 3) > (0x10008 # a)\nw : b ? (u b) * 2\nw 7\n@0x10008", "7"), (close("mk") + "\nu : a ? (mk a 1) + (0x10008 # a)\nu 7\n@0x10008", "7"), (close("m1") + "\nu : a ? -(m1 1 (0x10008 # a))\nu 7\n@0x10008", "7"),
        (close("zt") + "\nu : a ? zt + (0x10008 # a)\nu 7\n@0x10008", "7"), (close("m1") + "\nw : a ? (0x10008 # a) & (a + 1)\nu : a ? (m1 1 (w a)) > 1\nu 7\n@0x10008", "7"),
        ("0x10008 # 1\nu : a ? (0x4 + 1) + ((a > 5) & (0x10008 # a))\nu 3\n@0x10008", "1"), ("w : a ? (0x10008 # a) + 1\nu : a ? (w a) + (0x10010 # a)\nu 7\n(@0x10008) (@0x10010)", "[7, 7]"), (close("inc wb") + "\nu : a ? ($inc + 1) + (wb a)\nu 7\n@0x10010", "7"),
        (close("add wb") + "\nu : a ? ((add 3 (a > 3)) 1 3) + (wb a)\nu 7\n@0x10010", "7"), (close("add wb") + "\nu : a ? ||add (a > 9) (wb a)||\n(u 7) + (@0x10010)", "7"), (fn("(wb x) / `ab` | 9"), "9"), (fn("1 (wb (wv x)) 3"), "[1, 6]"),
        # 残りの口へ、構造体と続きの項。中の長さが違う器・構造体を並べた名前から、1 つを取り出す
        (top("ln (mk `ab`) 3"), "2"), (fn("ln (mk st) 3"), "2"), (top("ln 3 (mk st)"), "2"), (close("hd mk zt") + "\nq : zt (mk 1 5)\nu : x ? hd q\nu 1", "[x: 7, y: 1, z: 4]"), (close("hd") + "\nn2 : n ? n (n + 1)\nq : (7 1 4) , (n2 5)\nu : x ? hd q\nu 1", "[7, 1, 4]"),
        # 数 1 つを写した器・器を答える関数の写像は、1 段上げて値の口へ渡しても、名前を付けても、要素 1 つの器のまま
        (top("(fq (~([* 2,] 3))) - 1"), "!_"), (fn("(fq (~([> 2,] 3))) - x"), "!_"), (top("(fq (~(dm 3))) - 1", [("dm", "dm : [* 2,]")]), "!_"), (top("(fq (~p)) - 1", [("p", "p : [* 2,] 3")]), "!_"), (top("add (~p) 4", [("p", "p : [inc,] 3")]), "!_"),
        (top("p ' 0", [("wd", "wd : v ? v v"), ("p", "p : [wd,] 3")]), "[3, 3]"), (top("||nm (~p)||", [("wd", "wd : v ? v v"), ("p", "p : [wd,] 3")]), "1"), (fn("||[mx,] 6 x 7||", [("mx", "mx : v ?\n\tv > 5 : v v\n")]), "2"),
        # いつも `!_` の実引数(`vs ' x` は欄の名前の鍵)が消えた呼びは口が残り、後ろの項を取る・合成になる
        (fn("fo (x 3)~ (add 2 (vs ' x)) 7"), "[53, 9]"), (fn("add (x 3)~ (add 2 (3 < 2)) 7"), "[8, 9]"), (fn("1 (add 2 (vs ' x)) (~7)"), "[1, 9]"),
        # 1 段上げた器と並ぶ余りは、答えと組のまま 1 行。上げた並びの項が消えて 1 つだけ残れば、器でなくその数
        (fn("||fq vs 1 (~(5 6))||"), "3"), (fn("||fq vs vs (~(5 6))||"), "3"), (fn("(fp (~(x (ev x)))) + 1"), "578"), (fn("(fp (~(x (ev x)))) + 1", (), 4), "8"), (fn("inc (~((gt x) x))"), "6"),
        # 計算が溢れた実引数・要素は消えて、後ろの項が前の口へ詰まる。既定値の口なら既定値(V3・V5)
        (top("hd (ov 5) 3"), "3"), (top("hd ([ov,] 0 5)"), "0"), (fn("hd (mt x 3)", MT), "3"), (fn("g3 (ov x) 3 4"), "7"), (fn("g3 3 (ov x) 4"), "7"), (fn("g3 (x * 4611686018427387904) 3 4"), "7"), (fn("l3 (ov x) 3 4"), "1"), (fn("h2 3 (ov x)"), "30"), (fn("h2 (ov x) (ov x) 3"), "30"),
        (fn("fo (ov x) 3"), "34"), (fn("fo 3 (ov x)"), "34"), (fn("fo 3 (ov x) 4"), "[34, 4]"), (fn("fp (ov x) 3 4"), "344"), (fn("fp 3 (ov x) 4"), "374"), (fn("(fo (ov x) 3) + 1"), "35"), (fn("1 (fo (ov x) 3) 4"), "[1, 34]"), (fn("fo (ov 1) 3"), "3"), (fn("fo (ov 0) 3"), "3"),
        # 口より多い実引数の呼び: 溢れた実引数が消えれば、余りが口へ入る。溢れた余りは消える(計算の項・実引数・並びの項に置いた時も)
        (fn("inc (add (ov x) 3 4)"), "8"), (fn("(add (ov x) 3 4) + 1"), "8"), (fn("(add x 3 (ov x)) + 1"), "9"), (fn("add (add x 3 (ov x)) 2"), "10"), (fn("1 (fo (ov x) 3 x x) 4"), "[1, 35, 5, 4]"), (fn("inc (fo (ov x) (ab x) x (ab x))"), "[56, 5]"), (fn("(fo x x (ov x)) + 1"), "56"), (fn("2 * (fo (ov x) 3 x)"), "70"),
        (fn("1 (fo (ov x) (gt x) (x - 7) 3) 4"), "[1, -17, 4]"), (fn("inc (add (ov x) 3 4)", (), 1), "[4611686018427387908, 4]"), (fn("(add (ov x) 3 4) + 1", (), 1), "!_"),
        # 既定値の口のある関数の値の口へ、`!_` になりうる呼び・枝のある関数の呼びを渡す
        (fn("fo (ab (x - 9)) 3"), "43"), (fn("1 (fo (ab x) 3) 4"), "[1, 53, 4]"), (fn("fo (fo x (dbl x)) 7"), "607"), (fn("fp (ab x) (ab (x - 9)) 1"), "541"), (fn("(fc (ab x) 3) + (fc (ab x))", FC), "107"),
        (fn("fo (gt x) 3"), "34"), (fn("fo (gt (x + 1)) 3"), "63"), (fn("fo (vs ' (x)) 3"), "34"), (fn("inc (fo (gt x) 3) 4"), "35"), (top("w 5", [("w", "w : fo (gt 2) 3")]), "35"), (fn("fo (gt x) 3 4"), "34"),
        # 溢れうる計算と器を一緒に渡した呼びを、並びの中に置く(溢れない時)
        (fn("add ((fq (x + 1) vs) 3)"), "[9, 6, 3]"), (fn("add ((fq (x + 1)) vs 3)"), "[9, 6, 3]"), (fn("g3 ((fq (x + 1) vs) 3)"), "9"), (fn("1 (fq (x + 1) vs) 2"), "[1, 4, 5, 6, 2]"),
        # 呼びの中と外の両方に、比べで消える実引数がある(溢れない時)
        (fn("g3 (x > 9) (l1 (x > 9) (inc x) (x + 1) 3) (x * 2)"), "12"), (fn("(g3 (3 < 2) (l1 (3 < 2) (inc x) (x + 1) 3) (x * 2)) , 2"), "[12, 2]"), (fn("||g3 (x > 9) ((x > 9) (x + 1))||"), "!_"),
        # 余りのある呼びの計算は、ふだんいつも `!_` で消える。項・実引数に置いた時も(溢れない時)
        (fn("l1 ((fc (inc x) 0 0) + 3) 3 4", FC), "1"), (fn("(l1 ((fc (inc x) 0 0) + 3) 3 4) , 2", FC), "[1, 2]"), (fn("add ((add (inc x) 3 4) + 1) 2 3"), "5"), (fn("((add (inc x) 3 4) + 1) * 2"), "2"), (fn("fo 1 ((add (inc x) 3 4) + 1)"), "12"), (fn("1 (||1 (fc (inc x) 3)||) 2", FC), "[1, 2, 2]"),
        # 口より多い実引数の呼びの長さを、並びの途中・実引数に置く(枝で組み立てる器は、枝ごとに数える)
        (fn("3 ||fo 0 ((x + 1) - (dbl x)) x||"), "[3, 2]"), (fn("||fo 0 ((x + 1) - (dbl x)) x||"), "2"), (fn("(x + 1) 9 ||fo 0 (x * (dbl x)) x|| (dbl x)"), "[6, 9, 2, 10]"), (fn("l3 3 ||fo 0 ((x + 1) - (dbl x)) x|| (x > 9)"), "1"), (fn("(1 x) , (4 ||fo 0 ((x + 1) - (dbl x)) x||)"), "[[1, 5], [4, 2]]"),
        # 答えの器の長さが、溢れた時だけ変わる関数の答えを、値の口へ配る(溢れない時)
        ("0x10000 # 2\n" + close("inc") + "\nu : x ? (inc (x + 1) 2) | 9\ninc (u (@0x10000))", "[5, 2]"), ("0x10000 # 3\n" + close("inc add") + "\nu : x ? add (inc x) 2 (x > 9) (inc x)\ninc (u (@0x10000))", "[7, 4]"),
        # 必ず器になる並びの符号・絶対値は `!_`
        (fn("fc 1 (-(x x) 3)", FC), "13"), (fn("fc 1 (|x x|)", FC), "14"), (fn("1 (-(x x)) 3"), "[1, 3]"), (fn("inc (-(x x)) 3"), "4"), (fn("||(-(x x)) 3||"), "1"), (fn("(-(x x)) + 3"), "3"),
        # 欄が 1 つの構造体も、数ではない。構造体は、ほかの欄の構造体・数と等しくない
        (top("(m1 1 (@0x10000)) > 1"), "!_"), (fn("((mk x x) == x) | 7"), "7"), (fn("((mk x 1) == (pw x)) & 7"), "7"), (fn("(mk (1 2) 3) > 2"), "!_")]
STOP = [(fn("(sm (mk x 1)) + 1"), "!_"), (fn("(1 (wb (wv x)) 3) ' 1"), "6"), (fn("1 (wb (wv x)) `ab`"), "`1aab`"), (fn("||inc (wv x)|| | 9"), "9"), (fn("((mk x 1) == (m2 x 1)) | 7", [("m2", "m2 : a b ? [\n\tp : a\n\tq : b\n]")]), "7"), (top("||q ' 1||", [("s1", "s1 : sw zt"), ("q", "q : s1 zt")]), "3"), (fn("([|] ([* 2,] 5) (0x10008 # x)) & 7"), "7"), (fn("(([* 2,] x) ; (x > 9)) + 1"), "!_"), (top("(f0 zt (@0x10000)) + 1", [("f0", "f0 : [p ~r] ? (r 8) ' 1")]), "9"), (top("(mk (f0 (mk (@0x10000) 5)) 9) ' y"), "9"), (fn("(pq (f0 (mk 1 3)) x) ' 0"), "5"), (top("(pw (mk 1 5)) ' y", [("g", "g : [~p] ? mk p 1")]), "1"), (fn("(mk (h1 (mk 7 1) x) x) ' y"), "5"),
        (fn("(pw (tl vs)) * 2"), "[[x: 5, y: 1], 6, [x: 5, y: 1], 6]"), (fn("(mk \\a x) ' y"), "5"), (fn("-((mk 1 `a`) ' x)"), "-1"), (fn("((mk x x) == (x x)) | 7"), "7"), (fn("(m1 1 x) == 5"), "!_"), (top("(s2 (@0x10000) (gt (@0x10000))) * 2", (), 3), "[6, 6]"), (fn("ln (p1 | (x > 9))", P1), "!_"), (fn("1 (p1 | (x > 9)) 8", P1), "[1, 9]"), (fn("||((x > 9) , p1)||", P1), "!_"), (fn("inc ((x > 9) p1)", P2), "1"),
        (fn("fq (add 7 (vs ' x)) 5 (~3)"), "10"), (fn("||fq vs (gt x) (~(5 6))||"), "2"), (top("(fc (~([inc,] (@0x10000)))) + 1", FC), "1"), (fn("fo (fo (gt x) 3) 4"), "75"),
        ("0x10010 # 0\n" + fn("inc (add (wb x) ((@0x10010) > 3)) 1"), "[16, 1]"), ("0x10010 # 0\n" + fn("fo (wb x) ((@0x10010) > 3)"), "105"), ("0x10010 # 0\n" + fn("fo (wb x) (x * (@0x10010))"), "125"), ("0x10010 # 0\n" + fn("1 (add (wb x) (gt (1 + (@0x10010)))) 2"), "[1, 16, 2]"), ("0x10010 # 0\n" + fn("inc (add (wb x) (gt (1 + (@0x10010)))) 1"), "[17, 1]"),      # 先に読むと、書く前の値を見る
        (fn("1 (g3 (gt x) (ov x) 3 (ab x)) 4"), "[1, 8, 4]"),
        (fn("fo (~(7 2)) (vs ' x) (2~)", (), 7), "2"), (fn("fq (~(tw (gt x))) 3"), "[3, 4]"), (fn("((dr (gt x)) (gt x)) + 1"), "1")]
# ---- 関数の値(名前を付けた物と、じかに書いた物)× 置く所 × 使い方
FN = ["[+ 1]", "[1 +]", "inc", "add 1", "inc dbl", "[+]", "[* 2,]", "_", "(inc)", "([* 2])", "tl", "[> 3]", "[inc,]", "q ? q + 1", "[-_]"]
BARE = ["(fo dbl)", "(fq inc)", "(inc fo)", "(inc dbl)", "fo", "(fo inc dbl)", "(nm dbl)", "(add 1)", "(inc (add 1))", "(fo (add 1))", "fq", "(fq 3)", "(fo x)", "(nm 3)", "[+ x]", "(inc [+ 1])", "(add inc)"]
AT = ["(p1 & V)", "(V & p1)", "(p1 | V)", "(V | p1)", "(p1 ; V)", "(V ; p1)", "(p1 , V)", "(V , p1)", "(V p1)", "(p1 + V)", "(p1 == V)", "(p1 < V)", "((p1 & V) | 7)", "((p1 | V) & 7)", "(p1 & p1)", "(p1 | p1)", "(p1 & 7 & V)", "(V & p1 | 7)"]
USE = ["E", "||E||", "inc E", "E + 1", "1 E", "ln E", "E | 9", "E 8", "add E 8"]
VAL = ["x", "(x x)", "vs", "(x > 9)", "(tl vs)", "3"]
def names():
    for f, c, u, v in itertools.product(FN + BARE, AT, USE, VAL):
        e = u.replace("E", c.replace("V", v))
        if "V" in c or v == "x": yield fn(e, [("p1", "p1 : " + f)]) if f in FN else fn(e.replace("p1", f))
# ---- 乱数の源
def prog(r, kind):
    N = lambda: r.choice(("x", "3", "1", "7", "(x + 1)", "(@0x10000)"))
    def num(d=0):
        k = r.randrange(12)
        if k < 5 or d > 1: return N()
        if k < 7: return r.choice(("(x > 9)", "(x > 3)", "(1 / 0)", "(ev x)", "(gt x)", "(ev 4)", "(vs ' x)", "(vs ' 1)", "(3 < 2)"))
        if k < 9: return "(inc %s)" % num(d + 1)
        return "(add %s %s)" % (num(d + 1), num(d + 1)) if k < 10 else r.choice(("(ln %s)", "(sm %s)", "(hd %s)")) % box(d + 1)
    def box(d=0):
        k = r.randrange(12)
        if k < 2 or k == 10: return ("vs", "(vs ' 1~)")[k > 2]
        if k < 5: return "(%s)" % " ".join(num(d + 1) for _ in range(r.randint(2, 3)))
        if k < 9: return ("(tl %s)" % r.choice(("vs", "(x x)", "(x 2 3)")), "(id %s)" % r.choice((num(d + 1), "vs", "(x 3)")), "(tw %s)" % N(), "([* 2,] %s)" % r.choice(("vs", num(d + 1), "(x 3)")))[k - 5]
        return num(d + 1)
    def use(e):
        return r.choice(("E", "E", "||E||", "E + 1", "(E) * 2", "1 (E)", "(E) 8", "E | 9", "(E) ' 0", "(E) ' 1", "inc (E)", "add 1 (E)", "ln (E)", "sm (E)", "E > 2", "(E) == 5", "E & 7", "-(E)", "add (E) 8", "(E) , 8", "||1 (E)||", "(E) - 1")).replace("E", e)
    if kind == "既定値":
        arg = lambda: r.choice((num, num, box, lambda: "(~%s)" % box(), lambda: "(~%s)" % num(), lambda: "(%s~)" % r.choice(("vs", "x", "(x 3)")) if r.random() < .5 else num()))()
        e = use("(%s %s)" % (r.choice(("fo", "fp", "fq")), " ".join(arg() for _ in range(r.randint(1, 4)))))
    elif kind == "写像":
        m = lambda: r.choice(("(db %s)" % num(), "(pk %s)" % num(), "(s2 %s)" % num(), "(mi %s)" % num(), "(dr %s)" % r.choice((num(), box())), "([* 2,] %s)" % num(), "([> 3,] %s)" % r.choice((num(), box())), "([inc,] %s)" % num()))
        its = [r.choice((m, m, num))() for _ in range(r.randint(1, 3))]; e = use("(%s)" % " ".join(its) if len(its) > 1 else its[0])
    elif kind == "残り":
        def go(d): return "(%s %s)" % (r.choice(("id", "sm", "ln", "hd", "tl", "nm", "dr", "fr")), " ".join([go(d + 1) if d < 2 and r.random() < .6 else r.choice((num, num, box))() for _ in range(r.randint(1, 2))]))
        e = use(go(0))
        if r.random() < .5:
            e = use(r.choice(("(id v)", "(sm v)", "(sm (id v))", "(ln (id v))", "([+] v)", "([+] (id v))", "(hd v)", "(tl v)", "(id (tl v))", "(sm (tl v))", "v", "(v 3)", "(1 v)"))); a = r.choice(("(@0x10000)", "5", "(@0x10000) 3", "vs", "((@0x10000) > 9)", "(tw 3)", "(ev (@0x10000))"))
            return "0x10000 # %d\n%s\nu : x [~v] ? %s\nu 1 %s" % (r.choice((5, 8, 0)), close(e + " " + a), e, a)
    else:
        V = lambda: r.choice(("(gt x)", "(x > 9)", "(ev x)", "(vs ' x)", "(vs ' 1)", "(inc x)", "(x / 2)", "(3 < 2)")); B = lambda: r.choice(("st", "`ab`", "v2", "(x 3)", "(1 2)", "s3", "vs", "(tw x)", "(tl vs)", "`a`", "`abc`"))
        def st(d=0):
            k = r.randrange(18)
            if d > 2 or k < 3: return r.choice(("zt", "(mk %s %s)" % (N(), N()), "(m1 1 %s)" % N(), "(%s %s)" % (r.choice(("gg", "ff", "kk")), N())))
            if k < 6: return "(mk %s %s)" % ((st(d + 1), N()) if r.random() < .5 else (N(), st(d + 1)))
            if k < 9: return "(%s %s)" % (r.choice(("nm", "f0", "pw", "h1", "sw", "pw")), st(d + 1))
            if k < 11: return "(%s %s %s)" % (r.choice(("h1", "t1", "pq", "f0", "ad")), st(d + 1), N()) if k < 10 else "(ad %s %s)" % (st(d + 1), st(d + 1))
            if k < 12: return "(%s ' x)" % st(d + 1)
            if k < 15: return "(mk %s %s)" % ((V(), N()) if r.random() < .5 else (N(), V()))
            return r.choice(("(mk %s)", "(pw %s)", "(mk %s 1)", "(mk 1 %s)", "(pq %s 3)")) % B() if k < 17 else "(mk %s %s)" % (N(), N())
        e = r.choice(("E ' x", "E ' y", "E ' y", "E ' x ' y", "E ' y ' x", "||E||", "(E ' y) + 1", "px E", "py E", "l1 E 5", "l1 E", "(t1 E 5) ' 0", "(E ' x) + (E ' y)", "1 (E ' y)", "inc (E ' y)", "E ' 0", "E ' 1", "ln E", "ln E 3", "(E) + 1", "(h1 E 5) ' y",
            "E * 2", "3 - E", "-E", "E > 1", "E | 9", "E & 9", "(E | 9) ' x", "||E|| + 1", "||E|| > 1", "ss E", "lp E", "||1 E||", "(E 1) ' 1", "(1 E) ' 0", "||E E||", "E ' 5", "(E & 1) | 7", "((E ' x) > 1) | 7", "(E == 5) | 7", "(E == (x 3)) | 7")).replace("E", st())
    x = r.choice((5, 8))
    return top(re.sub(r"(?<!' )\bx\b(?! :)", "(@0x10000)", e), (), x) if r.random() < .3 else fn(e, (), x)
def writes(r):
    """書き込みのある項(答えの消えうる物も)を、計算・論理・関数・器・構造体・写像の中に置いた源。最後にメモリの中身も見る"""
    def num(d):
        k = r.randrange(14)
        if k < 4 or d > 3: return r.choice(("x", "3", "1", "(x + 1)"))
        if k < 7: return "(%s %s)" % (r.choice(("wa", "wb", "wv")), num(d + 1))
        if k < 8: return "((0x10020 # %s) & %s)" % (num(d + 2), num(d + 2))
        if k < 9: return r.choice(("(gt x)", "(x > 9)", "(x > 3)", "(1 / 0)"))
        if k < 10: return "(%s %s %s)" % (num(d + 1), r.choice("+-*"), num(d + 1))
        if k < 12: return "(%s %s)" % (r.choice(("inc", "nm")), num(d + 1)) if k < 11 else "(add %s %s)" % (num(d + 1), num(d + 1))
        return "(%s %s)" % (r.choice(("ln", "sm", "hd")), box(d + 1)) if k < 13 else "||%s||" % box(d + 1)
    def box(d):
        k = r.randrange(9)
        if k < 4: return "(%s)" % " ".join(num(d + 1) for _ in range(r.randint(2, 3)))
        if k < 7: return "(tl %s)" % (box(d + 1) if d < 4 else "(1 2)") if k < 5 else r.choice(("([* 2,] %s)", "(db %s)")) % num(d + 1)
        return r.choice(("(mk %s %s)" % (num(d + 1), num(d + 1)), "(m1 1 %s)" % num(d + 1), "zt"))
    def fnv(d): return r.choice(("inc", "(add 1)", "[* 2]", "($inc + 1)", "(0x4 + 1)", "(add %s)" % num(d + 1), "(inc (wv x))", "[+ 1,]", "(add (wv x) %s)" % num(d + 1), "`ab`", "(tl %s)" % num(d + 1)))
    while True:
        k = r.randrange(12); a, b = (r.choice((num, num, box, fnv))(1) for _ in range(2))
        e = "%s %s %s" % (a, r.choice("+-*/%" if k < 4 else ("<", ">", "=", "!=", "==") if k < 6 else "&|;,"), b) if k < 9 else "-" + a if k < 10 else "%s %s %s" % (r.choice(("add", "1", "x")), a, b) if k < 11 else "(%s %s %s) %s %s" % (a, r.choice("+*&|"), b, r.choice("+&|>"), num(1))
        if re.search(r"\bw[abv]\b|#", e): break
    zero = "".join("0x%x # 0\n" % a for a in range(0x10008, 0x10028, 8)); return zero + fn(e, (), r.choice((5, 8))) + r.choice(("", "\n(@0x10008) (@0x10010) (@0x10018) (@0x10020)"))
KINDS = ("既定値", "写像", "残り", "構造体", "書き込み")
def same(w, c):
    """長さ 1 の器 `[x]` と x(`[[7], [8]]` と `[7, 8]`)、構造体 `[x: 1, y: 2]` と欄の値の並び(文字の欄だけなら文字列)は、同じ物の見せ方の違い"""
    one = lambda v: re.sub(r"\[([^,:\[\]]*)\]", r"\1", v)
    def flat(v):                                                # 欄の値の並び。文字と数は分ける
        return [x for c, s, n in re.findall(r"\\(.)|`([^`]*)`|(-?\d+(?:\.\d+)?|__)", re.sub(r"(?<![\\\w`])[a-z]\w*:", "", v)) for x in (["字" + c] if c else ["字" + y for y in s] if s else [n])]
    w, c = T.norm(w), T.norm(c); return one(w) == one(c) or ":" in w and ":" not in c and flat(w) == flat(c)      # 双方に欄の名前があれば、名前と入れ子まで比べる
def go(p):
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()      # 働き手ごとに別のフォルダ
    src, want = p; alarm = getattr(T.signal, "alarm", lambda n: 0); alarm(60)
    try: w, c = T.interp(src + "\n"), T.comp(src + "\n")
    except T.TO: return src, want, "", "時間切れ", False, False
    finally: alarm(0)
    no = c == "罠" or c.startswith(("断り", "sign: stopped"))
    return src, want, w, c, (want is None and w.startswith("断り") or no or same(w, c)) and (want is None or T.norm(w) == T.norm(want)), no      # 答えを書いた例は、インタープリタの断りも違い
# ---- 消える実引数の表。x が 5 なら、`ow x` と掛け算は溢れ、`gt x` は `!_`。1 なら、溢れない
SEATS = {"hd": 1, "g3": 2, "h2": 2, "l3": 1, "fo": 1, "fp": 1, "fc": 1, "add": 2, "inc": 1}      # 関数と、値の口の数
GOES = {"x": 1, "3": 1, "(ow x)": 0, "(ow 1)": 1, "(ab x)": 1, "(gt x)": 0, "(x * 1844674407370955162)": 0, "(x - 7)": 1, "(dbl x)": 1}      # 実引数と、x が 5 でも残るか
def lost():
    """残る実引数だけで値の口が埋まる呼び。まだ違う・出せない形(溢れと比べの両方で消える呼び、長さの中の既定値の口、並びの中で空になる `[~r]`)は除く"""
    for f, k in SEATS.items():
        for n in (1, 2, 3):
            for as_ in itertools.product(GOES, repeat=n):
                sure = sum(GOES[a] for a in as_)
                if sure < k or sure == n or "(gt x)" in as_ and sure < n - 1: continue
                for p in ("%s", "(%s) + 1", "1 (%s) 4", "inc (%s)", "add (%s) 3", "||1 (%s)||"):
                    if not (f in ("fo", "fp", "fc") and p[0] == "|" or f == "l3" and p == "1 (%s) 4"): yield p % " ".join((f,) + as_)
# ---- 溢れうる実引数を、値の時と `!_` の時に分けても、計算は 1 度だけ
FA = [("fa", "fa : n ?\n\tn < 1 : 1\n\tn * (fa (n - 1))\n")]; ONCE = ["hd (fa x) 3", "g3 (fa x) 3 4", "fo (fa x) 3", "fo (fo (fa x) 3) 4", "1 (fo (fa x) 3) 4"]
def times(e):
    """式 e の機械語に、関数 fa を呼ぶ命令が出る数(fa の中の 1 つを除く)"""
    f, o = os.path.join(T.D, "once.sn"), io.StringIO(); open(f, "w", encoding="utf-8").write(fn(e, FA) + "\n")
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): T.A.main([f, "--no-lint", "--target=linux", "--strict"])
    return len(re.findall(r"\bbl fa\b", o.getvalue())) - 1
if __name__ == "__main__":
    args = sys.argv[1:]; nums = [int(a) for a in args if a.isdigit()]; what = [a for a in args if not a.isdigit()] or ["度", "例", "断", "溢", "名", "乱"]; n = nums[0] if nums else 0; bad = 0
    if "度" in what:
        ng = [(e, k) for e in ONCE for k in [times(e)] if k != 1]; bad += len(ng); what = [k for k in what if k != "度"]
        for e, k in ng: print("NG  `%s` の中の fa x を %d 度計算しています" % (e, k))
        print("度: %d 件、違い %d" % (len(ONCE), len(ng)))
    def rnd(k): return random.Random("%s %d" % (k, nums[1] if len(nums) > 1 else 1))      # 組ごとに種を分ける(1 組だけ流しても、同じ源)
    def some(k):
        if k in ("例", "断"): return CASE if k == "例" else STOP
        r = rnd(k); every = list(names()) if k == "名" else []
        if k == "溢": return [(fn(e, FC, r.choice((5, 5, 1))), None) for e in r.sample(list(lost()), n or 500)]
        return [(s, None) for s in r.sample(every, min(n or 500, len(every)))] if k == "名" else [(writes(r) if kind == "書き込み" else prog(r, kind), None) for kind in KINDS for _ in range((n or 500) // len(KINDS))]
    with mp.Pool(min(3, os.cpu_count() or 1), maxtasksperchild=60) as pool:
        for k in what:
            res = pool.map(go, some(k), chunksize=4); ng = [x for x in res if not x[4] or k == "例" and x[5]]; bad += len(ng); no = sum(x[5] for x in res)
            for s, want, w, c, _, _ in ng: print("NG  %sインタープリタ %r / 機械語 %s\n    %s" % ("" if want is None else "はず %r / " % want, w[:120], c[-300:], s.replace("\n", "\n    ")))
            lim = {"名": .2, "乱": .55, "溢": .05}.get(k, 1)
            if no > lim * len(res): bad += 1; print("NG  断る形・止まる形が多すぎます: %d / %d" % (no, len(res)))
            print("%s: %d 件、違い %d、出せない %d" % (k, len(res), len(ng), no))
    print("全部 ok" if not bad else "NG(%d)" % bad); sys.exit(bad > 0)
