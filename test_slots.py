"""並びの中の呼びの当て方(どの項がどの口に入るか。value_spec V2・V3、R27・R64・R76・R83・R122・R125・R143)。コンパイラ(--strict)の値を、処理系の値と比べる。
- 例: 仕様から手で出した答えと、解釈器・コンパイラの答え
- 表: 関数の形 × 実引数の種類(数・メモリ・字面の `!_`・実行時の `!_`・器・長さの見えない器・関数・部分適用・関数の余る並び …) × 置く場所
- 論理: `|`・`;`・`&` の左に実行時に `!_` になる呼び、右に関数か値を置いた並び。頭の関数と後ろの項を変える
- 混ざる: 答えが数か器か `!_` かが走らせる時に決まる関数を、当て方の決まる所へ置く
- 名前: 並びに名前を付けて(`vq : (@p) 2 3`)、口へ渡す
- 選ぶ: `|`・`;`・`&` の答えの器を、口へ渡す(`ad (3 & vk)`)
- 余る: 口より多い項を持つ呼びで、消えうる項が幾つもある物(`add (x + 1) (x > 5) 7`)
- 空演算: いつも `!_` の演算(`3 - (0 , x)`)と、消えうる項を混ぜた器を渡す
- 既定値: 既定値の口だけが開いた適用(`f1 x`)を、並びの項・器の要素・演算の辺・名前の右辺に置く
- 乱数: 並び・積・比べ・論理・添字・既定値を混ぜた式
違う値は 1 件も許さない。断り・罠は数えて、上限を超えたら失敗にする(出せていた形が出せなくなったら気づく)。
表は 4,095 件(実引数 1 つ)・86,000 件(2 つ)、論理は 40,572 件、混ざるは 5,587 件あるので、種を決めて抜き出す。
使い方: python3 test_slots.py [例|表|論理|混ざる|名前|選ぶ|余る|空演算|既定値|乱数] …   乱数は `乱数 件数 種 [fn]`(fn: 関数の項も混ぜる)、全部は `表 全部`・`論理 全部`・`混ざる 全部`"""
import collections, contextlib, io, itertools, os, random, re, signal, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import emu_cpu, sign_asm as A, sign_interp as S
M = "0x10000 # 6\n"; a, no = "(@0x10000)", "((@0x10000) > 9)"      # a は 6、no は実行時の `!_`
TW = "tw : x ? x (x + 1)\n"; V1 = "f : x ? x * 10\n"; V2 = "f : a b ? a * 10 + b\n"; BA = "f : [a] [b] ? a\n"; BB = "f : [a] [b] ? b\n"; INC = "inc : x ? x + 1\n"; SB = "sb : a b ? a - b\n"
I582 = INC + "dbl : x ? x * 2\nadd : x y ? x + y\nsub : x y ? x - y\n"
def F(ps, body, n="f"): return n + " :\n" + "".join("\t\t%s\n" % p for p in ps) + "\t? " + body + "\n\n"
FV = "fv : x ? x > 10 & x\n"; HD = "hd : [a ~r] ? a\n"; TL = "tl : [a ~r] ? r\n"; KP = "kp : [~r] ? r\n"; AD = "add : a b ? a + b\n"; QR = "q : x [~r] ? x\n"
CASES = [      # (源, 答え)
    # 値の並びの中の並びは 1 本に積む(V2)
    ("vv : 4\nvv (7 9)", "[4 7 9]"), ("vv : 4\n||vv (7 9)||", "3"),
    # 括りの口に来た `!_` は席を取り(R122)、値の口に来た `!_` は消えて後ろの項が入る(V3・R83)
    (M + BB + f"f {no} 5", "5"), (M + BA + f"(f {no} 5) | 7", "7"), (M + "f : [a] [b] ? (a | 1) + b\nf " + no + " 5", "6"), (M + V2 + f"f {no} 3 4", "34"), (M + V2 + f"1 (f {no} 3) 4", "[1 34]"),
    (M + V1 + f"1 (f {no}) 2", "[1 20]"), (M + V1 + f"1 (f ({a} > 3)) 2", "[1 60 2]"), (M + V2 + INC + f"1 (inc {no}) 2", "[1 3]"), (M + V1 + INC + f"inc (f {no}) 3", "40"),
    # `[~xs]` は 0 個も受ける。括りに名前があれば、空は本体を読まない(R64)
    (M + "f : [~xs] ? ||xs||\nf " + no, "0"), (M + "f : a [~xs] ? a + ||xs||\n1 - (f " + a + " (3 < 2))", "-5"), (M + "f : a [~xs] ? a + ||xs||\n(f " + a + " " + no + ") + 1", "7"), (M + "f : [a ~r] ? 5\n(f " + no + ") | 8", "8"),
    # 器は前から口に入り、余りは答えの後ろに積む
    ("d : x ? x * 2\nd (3 & (2 , 7))", "[4 7]"), (M + V2 + f"0 (f ({a} , 4) 8 9)", "[0 64 8 9]"), (M + "add : a b ? a + b\nu : x ? x add (" + a + " , 5) 2\nu 5", "[5 11 2]"),
    # 消えうる実引数が 2 つ以上: 溢れうるだけの `x + 1` の後ろの `(x > 5)` が消えても、余りの項が口に入る
    (M + V2 + "u : x ? f (x + 1) (x > 9) 7\nu " + a, "77"), (M + V2 + "u : x ? f (x + 1) (x > 5) 7\nu " + a, "[76 7]"), (M + V2 + INC + "u : x ? f (inc x) (x > 9) 7\n(u " + a + ") + 1", "78"), (M + V2 + "u : x ? f (6 / (x - 6)) (x > 9) 1 2\n(u " + a + ") + 1", "13"),
    (M + V2 + "u : x ? (f (x > 9) x 7 8) , 5\nu " + a, "[[67 8] [5]]"), (M + V2 + "u : x ? (f (x > 9) (x + 1) 2 3) ' 0\nu " + a, "72"), (M + V2 + "u : x ? 5 , (f x (x > 9) 7 8)\nu " + a, "[[5] [67 8]]"),
    (M + "f : a b c ? a * 100 + b * 10 + c\nu : x ? f (x + 1) (x > 9) (x * 2) (x > 8) 1\n(u " + a + ") + 1", "822"), (M + "f : a b c ? a * 100 + b * 10 + c\nu : x ? f (x > 9) (x + 1) (x > 8) (x + 2) 3\n(u " + a + ") * 2", "1566"),
    # 口の埋まった呼びの後ろに余った関数: 呼びの答えが `!_` なら残って、後ろの項を取る
    (M + INC + "cs : n ? n > 7 & n\nu : x ? (cs x (inc (x > 9))) 8\nu " + a, "9"), (M + INC + "cs : n ? n > 5 & n\nu : x ? (cs x (inc (x > 9))) 8\nu " + a, "[6 8]"), (M + "add : a b ? a * 10 + b\nlt : a b ? a < b\nu : x ? 7 (lt 9 1 (add (x > 9) x)) 8\nu " + a, "[7 68]"),
    # 既定値のある関数: 解くと `!_` の実引数が消えて口が開いたまま・書き並べた器が埋める口の数
    (F(["x", "p : 3"], "x * 10 + p", "f1") + "w : f1 (6 / 0) 7\n1 w 2", "[1 72]"), (F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q", "f2") + "cd : n ? n + 1\nvv : 4\nvn : (3 < 2)\nf2 (0 (3 < 2) vv) ((cd vn) < 5)", "44"),
    # 並びの項の `(f1 1)` は、既定値の口が開いたままの関数(R107)。口を 1 つ埋める数ではなく、後ろの項を取る合成になる
    (F(["x", "p : 3"], "x * 10 + p", "f1") + "sub : a b ? a - b\n||(sub 5 (f1 2))||", "!_"), (F(["x", "p : 3"], "x * 10 + p", "f1") + F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q", "f2") + "h3 : a b c ? a * 100 + b * 10 + c\nvk : 1 2\nw : h3 (f1 1) (f2 5 5) vk\nw", "!_"),
    # 実引数が消えて既定値の口だけが開いた適用は、実引数の所では関数のまま(R107)。埋めた値を外の口へ入れない
    (F(["x", "p : 3"], "x * 10 + p", "f1") + "g : x ? x + 1\nu : x ? g (f1 (x > 5) 5)\nu 3", "!_"), (M + F(["x", "p : 3"], "x * 10 + p", "f1") + "g : x ? x + 1\nu : x ? g (f1 (x > 6) 5)\nu " + a, "!_"), (M + F(["x", "p : 3"], "x * 10 + p", "f1") + "g : x ? x + 1\nu : x ? g (f1 (x > 5) 5)\nu " + a, "66"),
    # 本体の根は評価する所(R107)。消えた実引数の後ろで値の口が埋まり、既定値の口だけが開いた物も埋める。処理系が、`&` の右で残った関数と読んで `!_` にしていた
    (F(["x", "p : 3"], "x + p", "fv") + "u : x ? x & (fv (3 < 2) 6)\nu 2", "9"), (F(["x", "p : 3"], "x + p", "fv") + "u : x ? (3 < 2) | (fv (3 < 2) 6)\nu 2", "9"), (F(["x", "p : 3"], "x + p", "fv") + "u : x ? x & (fv (3 < 2))\nu 2", "!_"),
    # 長さの見えない器で閉じた適用(R143)が後ろの項ごと `!_` になるのは、同じ並びの中だけ。関数の答えとしては値の `!_`
    ("add : a b ? a + b\ntw : x ? x (x + 1)\n1 (add (tw 6)) 3", "1"),
    # 項の `(lt 9 x x)` は、`lt 9 x` が `!_` なら余りの x が 1 つ残る。長さの見えない器(R143)ではなく数なので、口に入る
    (M + "h3 : a b c ? a * 100 + b * 10 + c\nlt : a b ? a < b\nu : x ? h3 2 (lt 9 x x) x\nu " + a, "266"), (M + "h3 : a b c ? a * 100 + b * 10 + c\nlt : a b ? a < b\nu : x ? h3 2 (lt 9 x x) x\nu (" + a + " + 9)", "!_"),
    # 並びの途中の、組み分けた項の答えが器。前は、枝で組む器をいま組んでいる置き場の頭に書いて、前の項を壊していた
    (M + "sub : a b ? a - b\n4 5 (sub (" + a + " - (3 < 2)) (7 6 3))", "[4 5 -1 6 3]"), (M + "sub : a b ? a - b\nu : x ? x x (sub (x - (3 < 2)) (7 6 3)) 5\nu " + a, "[6 6 -1 6 3 5]"),
    # 必ず成り立つと畳んだ条件の枝の値が `!_` なら、それが答え(2026-12-31 の決め)
    (M + "u : x ?\n\t45 != 0 : (x > 9)\n\tx 7\n\nu " + a, "!_"), (M + "vn : (3 < 2)\nu : x ?\n\t45 != 0 : vn\n\tx 7\n\nu " + a, "!_"), (M + "u : x ?\n\t45 != 0 : (x > 9) (x > 8)\n\tx 7\n\nu " + a, "!_"),
    # 辺が全部字面の `!_` の `|`・`;`・`,` の長さは 0(`!_` の長さ)。残った関数の長さの `!_` ではない
    ("||((3 < 2) | (4 < 2))||", "0"), ("vn : (3 < 2)\nu : x ?\n\t||(vn ; vn)|| : 3\n\t4\n\nu 5", "3"),
    # 長さの見えない器(関数の答え・`(@p) 9`)が決まった口 2 つ以上に届けば、後ろの項ごと `!_`(R143)。括って閉じていれば、その項だけ
    (TW + V2 + "f (tw 3)", "!_"), (TW + V2 + "1 (f (tw 3) 4) 2", "[1 2]"), ("h : a b c ? a\nsub : a b ? a - b\nsub (h (2 , 1 , 1) 7 6) 1", "!_"),
    # `,` の辺の `!_` は消える(V4)。後ろの項を隣の辺の口に入れない
    (M + V1 + f"(f {no}) , 1 , 2", "[1 2]"), (M + "f : a b c ? a * 100 + b * 10 + c\nvs : 1 2 3\n(f vs) , 1", "[123 1]"),
    # 関数の長さは `!_`(R27)、演算子の辺に残った関数は `!_`(R76)
    (M + INC + f"||inc {no}||", "!_"), (M + INC + f"||inc {a}||", "1"), (M + V2 + f"||f {no} 5||", "!_"), (M + V2 + f"w : f {no} 5\n||w||", "!_"), (M + V2 + INC + f"((f {a}) | inc) 3", "3"), (M + INC + f"((inc {no}) | inc) 3", "3"),      # 渡した物の解が無い関数も辺では関数で、2 つ残れば `!_`(alpha2・core0.2、2027-01-01)
    (INC + "5 != inc", "5"), (M + "lt : a b ? a < b\nu : x ? (lt 7) % x\nu " + a, "6"),
    # 値の後ろに余った関数は、前の値があれば消え、前が全部 `!_` なら後ろの項を取る
    (M + INC + f"({no} inc) 3", "4"), (M + INC + f"(({a} > 3) inc) 3", "[6 3]"), (M + INC + f"1 ({no} inc) 7 8", "[1 8 8]"), (M + INC + f"||{no} inc||", "!_"), (M + BA + f"({no} (f 3)) 4", "3"),
    # 関数の後ろの関数は合成(左から実行する)
    (V1 + INC + "inc (f inc) 3", "41"), (V1 + INC + SB + "inc (f (sb 3)) 3", "-37"), (V1 + INC + "f inc (3 < 2) 3", "31"), ("f : [~xs] ? ||xs||\n" + INC + "f inc 3", "2"), (SB + "f : [~xs] ? ||xs||\n(f (sb 3) (3 < 2)) | 77", "3"),
    # 関数でありうる値の定義も、使う所で後ろの項を取る
    (BA + "w : f 5\nw 3", "5"), (M + BA + f"w : f {no}\nw 3", "!_"), (M + V1 + INC + f"w : f ({no} inc)\nw 3", "31"), (M + V2 + f"w : f ({a} 9)\nw 3", "3"),
    # 既定値の口に来た `!_` は席を取る
    # 器が来た算術の答えは `!_`(`fe ([+ 5,] x) (2 9)` の `b * 10 + c`)。文字列のある源で、`!_` になりうると見ずに、既定値を立てていなかった
    *[(M + "qst : `ab`\nfe :\n\t\tb : 3\n\t\tc : 4\n\t? b * 10 + c\n\nfn :\n\t\ta\n\t\tb : 3\n\t? " + b_ + "\n\nfn 5 (fe ([+ 5,] (@0x10000)) (2 9))", w_) for b_, w_ in (("(||b||) * 10 + a", "15"), ("b * 10 + a", "35"))],
    (M + F(["x", "p : 3"], "x * 10 + p") + "vn : (3 < 2)\nf 0 vn 5", "[3 5]"),
    # 細かい見立て(#704)が選んだ直し方では断り、前の見立てでは出せる形: 断ったら、粗い見立て(sign_rows.DULL)でもう一度出す
    ("0x10000 # 7\nqst : `ab`\nbc : [a] [b] y ? a * 100 + b * 10 + y\nbt : [a] y [~t] ? t a y\ntl : [a ~q] ? q\np : [~r] ? bt r r (bc (tl r) 5 r r)\np (@0x10000) 9 8 5", "[8 5 7 9 8 5 7 9]"),
    ("0x10000 # 7\nqst : `ab`\ng : v ? v + 1\nf : v ? v > 6 & v\nca : a [~q] ? a + ||q||\ntl : [a ~q] ? q\ndb : [~v] ? v\ntw : n ? n (n + 1)\np : [z ~r] ? g (ca (db (f z)) (tl r) r)\np (@0x10000) (tl (tl (tw 3)))", "8"),
    ("0x10000 # 7\nqst : `ab`\ntl : [a ~r] ? r\nbc : [a] [b] y ? a * 100 + b * 10 + y\nbq : y [a] [~q] ? a * 10 + y + ||q||\np : z [~r] ? bq (bq (r~) (tl r) (tl r))~ (bc 0 r~ (r~) 0)~ z\np (@0x10000)", "!_"),
    ("0x10000 # 7\nf : v ? v > 6 & v\nca : a [~q] ? a + ||q||\ntl : [a ~q] ? q\ndb : [~v] ? v\ntw : n ? n (n + 1)\np : [z ~r] ? ca (db (f z)) (tl r) r\np (tw (@0x10000)) 5", "10"),
    # Int と Float の混ざる並びは Float に揃える(断ってよいが、2 と答えてはいけない)
    (M + BB + "f [1.5 2] 3", "2.0"),
    # 答えが数か器か空かが走らせる時に決まる関数
    (M + "f : a b ? a + b\nr : z ?\n\tz > 9 : z 2\n\tf z 2\n\n(r " + a + ") < 9", "8"), (M + "u : x ?\n\tx > 9 : x 9\n\n(u " + a + ") + 1", "1"), (M + "u : x ?\n\tx > 9 : x 9\n\nw : u " + a + "\nw + 1", "1"),
    # 条件に立つ並びは、空(`!_`)かどうかだけを見る(返値の置き場より長くても、空に見えない)
    (M + "f : a b c ? a\nu : x ?\n\tf (x - 1) x (1 x x x) : 7\n\t9\n\nu " + a, "7"), (M + "u : x ?\n\t(x > 9) (x < 3) : 7\n\t9\n\nu " + a, "9"), (M + "u : x ?\n\t(x > 9) (x > 3) : 7\n\t9\n\nu " + a, "7"),
    (M + SB + "bc : a [b c] ? a * 100 + b * 10 + c\nu : x ? ||(bc (sb 7) [(3 < 2) , x , (x > 9)])||\n(u " + a + ") | 9", "9"),
    # 数だけの器の要素は数、いつも `!_` の辺の無い側は値そのもの
    (M + "bc : a [b c] ? a * 100 + b * 10 + c\nvs : 10 20 30\nu : x ? bc ((7 , " + a + ") ' 2) vs\nu 2", "1230"), ("h3 : a b c ? a * 100 + b * 10 + c\nu : x ? h3 x ((2 6 3 (3 < 2)) ; (3 < 2)) (3 < 2)\nu 5", "[526 3]"),
    (M + SB + f"(((sb 3) ({a} 9)) ; (3 < 2)) 3", "[-3 9 3]"),
    # 値の定義の右辺で、既定値の口だけが開く(値の口に来た `!_` は消えて口を使わない)
    (INC + F(["x", "p : 3"], "x * 10 + p") + "w : f (3 < 2) 0\ninc w", "!_"), (INC + F(["x", "p : 3"], "x * 10 + p") + "w : f (3 < 2) 0\ninc w 5", "6"),
    (F(["x", "p : 3"], "x * 10 + p") + "lt : a b ? a < b\ntl : [a ~r] ? r\nvs : 10 20 30\nvn : (3 < 2)\nu : x ? f (vn (lt 2)) (tl vs)\n(u 7) + 1", "3"),
    # `,` の辺の、余った関数の消える呼び
    (M + "add : a b ? a + b\nsub : a b ? a - b\nsec : [a] [b] ? b\nvn : (3 < 2)\nsec ((sub " + a + ") <= (0 , 3 , vn)) [(3 < 2) , 2 , (add " + a + " 3 (sec 4))]", "2"),
    # `!_` の辺しか残らない積は、残った関数の辺そのもの(V4)
    (V1 + INC + "f (inc , (3 < 2)) 3", "31"), (V1 + INC + "1 (inc , (3 < 2)) 3", "[1 4]"), (INC + "ar : a [~xs] ? a + ||xs||\nar 1 (inc , (3 < 2))", "!_"),
    # 既定値のある関数に渡した器が、既定値の口まで埋める(器の長さで、値か、口の開いた適用かが決まる。R107・R124)
    (M + INC + TW + F(["x", "p : 3"], "x * 10 + p") + "inc (f (tw " + a + "))", "68"), (M + INC + TW + F(["x", "p : 3"], "x * 10 + p") + "inc (f (tw " + a + ")) 5", "[68 5]"), (M + TW + F(["x", "p : 3"], "x * 10 + p") + "(f (tw " + a + ")) 5", "[67 5]"),
    (INC + F(["x", "p : 3"], "x * 10 + p") + "tl : [a ~r] ? r\nvs : 10 20 30\ninc (f (tl vs))", "231"), (INC + F(["x", "p : 3"], "x * 10 + p") + "tl : [a ~r] ? r\nvs : 10 20\ninc (f (tl vs))", "!_"),
    (M + F(["x", "p : 3"], "x * 10 + p") + "u : x ? f 9 (x " + a + ")\n(u 7) + 1", "1"),
    # 最後の括りの口に来た項が全部 `!_` なら、呼び全体が `!_`(R64)。論理の演算子の左なら、右の関数が後ろの項を取る(V7。`((3 < 2) | inc) 5` は 6)
    (INC + FV + HD + "((hd (fv 5) (fv 6)) | inc) 3", "4"), (INC + FV + HD + "((hd (fv 5) (fv 6)) ; inc) 3", "4"), (INC + FV + HD + "((hd (fv 5) (fv 6)) & inc) 3", "3"), (INC + FV + HD + "((hd (fv 5) (fv 6) (fv 7)) | inc) 3", "4"),
    (INC + FV + HD + "((hd (fv 5) (fv 16)) | inc) 3", "[16 3]"), (INC + FV + HD + "((hd (fv 5) (fv 6)) inc) 3", "4"), (INC + FV + HD + "((hd (hd (fv 5) (fv 6)) (fv 7)) | inc) 3", "4"), (FV + HD + "g : [a] b ? (a | 50) + b\ng (hd (fv 5) (fv 6)) 3", "53"),
    (FV + "vd : a [b c] ? a * 100 + b * 10 + c\nadd : a b ? a + b\n((vd 1 (fv 5) (fv 6)) | add) 3 4", "7"), (INC + FV + HD + "u : z ? ((hd (fv z) (fv (z + 1))) | inc) 3\n(u 5) (u 10) (u 20)", "[4 11 3 20 3]"),
    # 合成で渡った器(前の関数の答え)は R143 の外で、要素が次の関数の口へ入る。長さの決まった器の余りは、答えの後ろに積む
    (KP + AD + "kp add 3 4", "7"), (KP + AD + "kp 1 add 3 4", "[4 4]"), (KP + AD + FV + "kp ((fv 5) | add) 3 4", "7"), (TW + AD + "tw add 3", "7"), (TW + INC + "inc (tw 3)", "[4 4]"),
    (TW + AD + QR + "add (q (tw 3)) 5", "8"), (FV + KP + "((fv 5 6) & (kp 3 4)) (3 4)", "[3 4 3 4]"),
    # 値の口に来た項が `!_` なら、口の開いた関数が残って後ろの項を取る(残りを受ける括りの口の前でも)。空になりうる器も、空なら消える・算術では単位
    (INC + FV + QR + "q 1 (inc (fv 5)) 9", "2"), (TW + FV + QR + "q 1 (tw (fv 5)) 9", "[1 2]"), (INC + FV + TL + "((tl (1 (fv 5))) inc) 3", "4"), (FV + TL + "(tl (1 (fv 5))) + 1", "1"), (FV + TL + "(tl (1 2)) + 1", "!_"),
    # 器の要素の `!_` は席を取らない(実引数の `!_` は括りの口の席を取る)。器で口が埋まれば、後ろの関数は余って消える
    (FV + QR + "q (7 (fv 5))", "!_"), (FV + QR + "q 7 (fv 5)", "7"), (INC + AD + TL + "add (7 (tl (1 2))) inc", "9"), (INC + AD + TL + "add 7 inc 2", "10"),
    (TW + INC + QR + "inc q (tw 3)", "4"), (TW + INC + QR + "q (inc (tw 3))", "4"), (TW + INC + QR + FV + "inc ((fv 5) | q) (tw 3)", "4"),
    (M + "u : x ? (x 9) == (3 < 2)\n(u " + a + ") + 1", "1"), (M + "w : x ? x (x > 9)\nu : x ? (x > 9) - (w x)\nu " + a, "6"), ("w : (3 < 2) ' 0\n(w ' 0) + 1", "1"), ("w : 5 ' 2\nw ' 0", "!_"),
    # 合成(関数の後ろの関数)の間や前後の `!_` は、口を使わずに消える(R47・R83・R137。#582)。字面の 0 で割る式も、いつも `!_`
    *((I582 + e, w) for v in ("(3 < 2)", "(1 / 0)", "(5 % 0)") for e, w in (
        (f"inc dbl {v} 5 6", "[12 6]"), (f"dbl inc {v} 5 6", "[11 6]"), (f"add dbl {v} 5 6", "22"), (f"sub {v} inc 3 7", "-3"), (f"add 3 dbl {v} 7", "20"),
        (f"inc {v} dbl 5 6", "[12 6]"), (f"{v} inc dbl 5 6", "[12 6]"), (f"inc {v} 5", "6"))),
    (I582 + "w : 1 / 0\ninc dbl w 5 6", "[12 6]"), (I582 + "inc dbl ((1 / 0) + 4) 5 6", "[10 5 6]"), (I582 + "inc dbl (6 / 2) 5 6", "[8 5 6]"),
    # 器のある算術はいつも `!_` で、値の口に来れば消えて、後ろの器の項が入る。関数の本体の中でも同じ
    ("sub : a b ? a - b\nu : x ? sub (3 - (0 , x , x)) (1 , x , 0)\nu 7", "[-6 0]"), (M + "sub : a b ? a - b\nu : x ? sub ((0 , x) - 3) (1 , x , " + a + ")\nu 7", "[-6 6]"), ("add : a b ? a * 10 + b\nu : x ? add ((1 , x) + (add 3)) (1 , x , 0)\nu 7", "[17 0]"),
    (INC + "mk : n ? n , (n + 1)\nu : x ? inc ((inc x) , 2 , ((mk x) - 1))\nu 1", "[3 2]"), ("u : x ? 9 ((1 , x) != 3)\nu 2", "9"),
    # `,` の辺に残った関数は消えて、隣の項を取らない(V4)
    (INC + "add : a b ? a * 10 + b\nu : x ? add 3 4 ((inc (x > 5)) , 11)\nu 1", "[34 11]"), (INC + "add : a b ? a * 10 + b\nu : x ? add 3 4 (11 , (inc (x > 5)) , 12)\nu 1", "[34 11 12]"), ("add : a b ? a * 10 + b\nu : x ? add 3 4 ((add (x > 5) 1) , 11)\nu 1", "[34 11]"),
    (M + INC + "bc : a [b c] ? a * 100 + b * 10 + c\nbc (3 < 2) [4 , 5 , (inc (6 % " + a + "))]", "451"), (F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q") + "bc : a [b c] ? a * 100 + b * 10 + c\nbc (3 < 2) [4 , 6 , (f 1 9)]", "654"),
    # 残りを受ける口へまとめる時、関数の辺のある積を並びの頭に置くと、当てる積と読まれる
    ("hd : [x ~xs] ? x\nadd : a b ? a * 10 + b\nu : x ? hd ((add (x > 5) x) , 2 , x) (3 < 2)\nu 3", "2"),
    # 値の口の `!_` は消えて後ろが詰まる(既定値の口が残っても、`,` の辺なら値)。外れた `==` は掛け算でも単位
    (F(["x", "p : 3"], "x * 10 + p") + "9 ((f (3 < 2) 1) , (f 1) , 7)", "[9 13 13 7]"), (M + "tl : [a ~r] ? r\nu : x ? " + a + " * ((tl [x 2 3]) == x)\nu 6", "6"),
    # いつも成り立つ条件の枝の値が `!_` なら、それが答え(2026-12-31 の決め)
    ("u : x ?\n\t5 != 6 : x ' 2\n\tx > 2 : 8\n\t7\n\nu 3", "!_"), ("u : x ?\n\t5 != 6 : (x 4) == (x 5)\n\t7\n\nu 3", "!_"),
    # いつも `!_` の項でも、書き込みは残る
    ("0x10000 # 1\nadd : a b ? a * 10 + b\nu : x ? add 1 ((0x10000 # 5) & (3 < 2)) 3\n(u 2) + (@0x10000)", "18"), ("0x10000 # 1\nadd : a b ? a * 10 + b\nu : x ? add 1 (((0x10000 # x) , 2) - 1) 3\n(u 2) + (@0x10000)", "15"),
]
REFUSE = {"2.0"}      # 出せないなら断ってよい例の答え
MAY = [("add : a b ? a + b\ntw : x ? x (x + 1)\nu : x ? add (tw x)\n1 (u 6) 3", "[1 3]"),       # (源, 答え)。まだ出せなくてよいが、違う値を出してはいけない例
    ("0x10000 # 1\nadd : a b ? a * 10 + b\nu : x ? add 1 ((0x10000 # 5) & (3 < 2)) (3 , 4)\n(u 2) , (@0x10000)", "[[13 4] [5]]"), ("0x10000 # 1\nadd : a b ? a * 10 + b\nu : x ? add 1 (((0x10000 # x) , 2) - 1) (3 , 4)\n(u 2) , (@0x10000)", "[[13 4] [2]]"), ("0x10000 # 1\nwr : x ? 0x10000 # x\nadd : a b ? a * 10 + b\nu : x ? add 1 (((wr x) , 2) - 1) (3 , 4)\n(u 2) , (@0x10000)", "[[13 4] [2]]"),
    # 既定値の口の残る適用が並ぶ合成。`|` が深く重なる形を、段ごとに 3 度ずつ見て、終わらなくなっていた
    (M + F(["x", "p : 3"], "x * 10 + p", "f1") + F(["x", "p : x + 1"], "x * p", "fo") + F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q", "f2") + "ln : [~xs] ? ||xs||\nu : x ? ln (f1 2) (fo " + a + ") 7 ((f2 x " + a + ") * (f1 1))\nu 7", "132"),
    # 字面の器の分けを畳んだ `(3 , 1)` に括りを重ねて残すと、「丸ごと渡す」印に見える
    ("cs : n ?\n\tn > 5 : n\n\tn < 2 : 7\n\nu : x ? cs ((3 , 1) / x)\nu 6", "[1]"), ("cs : n ?\n\tn > 5 : n\n\tn < 2 : 7\n\nu : x ? cs ((8 , 1) / x)\n1 (u 6) 3", "[1 8 1 3]"),
    # 器をまとめて渡した呼びが答えに残らない時も、器の長さと口の数の違いを見落とさない(d が 20 を、sec が 40 と 30 を取る)
    ("d : x ? x * 2\ntl : [a ~r] ? r\nsec : [a] [b] ? b\nvs : 10 20 30\nd sec (tl vs)", "30"),
    # `,` の値の辺が全部消えると、残った関数の辺は関数そのもの(V4)
    (M + "d : x ? x * 2\nadd : a b ? a + b\nar : a [~xs] ? a + ||xs||\nvv : 4\nd (ar " + a + " [(add vv) , ((1) ' 1)])", "!_"),
    (M + "add : a b ? a + b\nsec : [a] [b] ? b\nu : x ? sec ((2 ; 6) > (3 < 2)) [(3 < 2) ((x != x) , add) 20]\nu " + a, "!_"),
    # 答えが既定値の口の残る適用になる定義。右辺を埋めた値にすると、後ろの項が口に入らない(R107)
    (F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q", "f2") + "sec : [a] [b] ? b\nw : sec 6 2 (f2 7)\n1 w 2", "[1 722]"),
    # 既定値のある関数の、値の口が開いたまま残れば、長さは `!_`(関数の長さ)。`!_` の長さの 0 ではない
    (M + F(["x", "p : 3"], "x * 10 + p", "f1") + "u : x ? ||f1 (x > 6)||\nu " + a, "!_"), (F(["x", "p : (x > 5)"], "x + p", "f1") + "lt : a b ? a < b\n||(f1 (lt 1 0))||", "!_"),
    # 口 2 つ以上へ届く、関数の答えの器(R143)。呼びを書き開いて出し直す時に、見える器に変えない
    ("tw : x ? x (x + 1)\nsb : a b ? a - b\nf : a b ? a * 10 + b\n(f (sb 3) (sb 3) (tw 3)) | 77", "77"),
    # 書いた積は、辺が 1 つだけ残っても長さの見えない器(R143)に数えない
    (M + "h3 : a b c ? a * 100 + b * 10 + c\nmk : n ? n , (n + 1)\nh3 ((mk " + a + ") , (3 < 2)) 8", "678"),
    # 1 行 1 列の入れ子 `[[6]]` を枝に持つ関数。前もって解いた答えを読み直す時に、器の段が 1 つ減っていた
    ("t : [a ~r] ? r\nu : x ?\n\tx : t [(3 3) , 6]\n\t7\n\n((u 3) ' 0) + 1", "!_"),
    # いつも空の器の実引数。補助の関数に切り出しては畳んで戻し、作り直しが終わらなくなっていた
    (M + "t : [a ~r] ? r\no : [~r] ? r ' [0 ~ 0]\n(o (t (o " + a + " 5))) = 4", "!_"),
]
class TO(BaseException): pass
def al(*_): raise TO()
if hasattr(signal, "SIGALRM"): signal.signal(signal.SIGALRM, al)
D = tempfile.mkdtemp()
def interp(t):
    t = emu_cpu.known(t)
    S.STRICT_GATES = True; S.MEMORY.clear(); S.WARNINGS.clear()
    try:
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): r = S.run(t)
        return S.show(r[-1]) if r else "!_"
    except TO: raise
    except BaseException as e: return "断り %s %s" % (type(e).__name__, str(e)[:80])
def comp(t):
    t = emu_cpu.known(t)
    f = os.path.join(D, "s.sn"); open(f, "w", encoding="utf-8").write(t); o, e = io.StringIO(), io.StringIO()
    A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False      # 前の呼びの指定を持ち越さない
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([f, "--no-lint", "--target=linux", "--strict"])
    if rc: return "断り " + A.refusal_line(e.getvalue())[-120:]
    if "組み分けずに出しました" in e.getvalue(): return "断り 見立てで `!_` になりうるだけの実引数の当て方を、組み分けずに出した(知らせがある)"
    r = emu_cpu.run_asm(o.getvalue(), linux=True)
    return "罠" if r[0] == "trap" else "\n".join(l for l in r[1].strip().split("\n") if not l.startswith(("知らせ", "警告")))
def norm(v):
    """比べる形。長さ 1 の器 `[x]` と値 `x` は分ける(2026-12-26 まで同じと見ていて、`[2, 7]` と `[[2], [7]]` の違いが隠れていた)。空の器の `[]` は `!_`、番地は十進。
    器の要素の `!_`(`[/ 0,] 5 6` は [!_, !_])を、試験用の印字は `!_` の印のビット列の数で出すことがある"""
    return re.sub(r"-9223372036854775808(?=[,\]])", "!_", re.sub(r"0x[0-9a-fA-F]+", lambda m: str(int(m[0], 16)), v).replace("[]", "!_").replace(": ", ":")).replace(", ", ",").replace(" ", ",")
def tree(v):
    """答えの綴りを木に: 構造体は {欄の名前: 木} の組の並び ("構", …)、器は ("器", …)、ほかは綴り"""
    at = [0]
    def one():
        if v[at[0]] != "[":
            m = re.compile(r"`[^`]*`|\\.|[^\s\[\],]+|.").match(v, at[0]); at[0] = m.end(); return m[0]
        at[0] += 1; out = []; names = []
        while at[0] < len(v) and v[at[0]] != "]":
            m = re.compile(r"[,\s]*([^\W\d]\w*): ?").match(v, at[0])
            if m: names.append(m[1]); at[0] = m.end()
            out.append(one()); at[0] = re.compile(r"[,\s]*").match(v, at[0]).end()
        at[0] += 1; return ("構",) + tuple(zip(names, out)) if names else ("器",) + tuple(out)
    return one() if v else v
def same(w, g):
    """処理系の答え w と、機械語の試験用の印字 g が同じか。機械語の印字は、形が字面で決まる所でだけ構造体の欄の名前を出す(`(pt qt) ' 0` は `[3 4]`)ので、名前が無ければ値だけを比べる。
    欄が 1 つの構造体は値だけを出し、構造体と並ぶ数は `5` でなく `[5]` と出す"""
    if norm(w) == norm(g): return True
    def eq(a, b, near=False):
        if a[:1] == ("構",):
            a = [v for _, v in a[1:]]
            return eq(a[0], b) if len(a) == 1 and b[:1] != ("器",) else b[:1] == ("器",) and len(a) == len(b) - 1 and all(map(eq, a, b[1:]))
        if a[:1] == ("器",): return b[:1] == ("器",) and len(a) == len(b) and all(eq(x, y, any(z[:1] == ("構",) for z in a[1:])) for x, y in zip(a[1:], b[1:]))
        return a == b or near and b == ("器", a)
    def named(t): return isinstance(t, tuple) and (t[0] == "構" or any(map(named, t[1:])))
    a, b = tree(norm(w).replace(",", " ")), tree(norm(g).replace(",", " ")); return named(a) and not named(b) and eq(a, b)
def both(progs, cap, what):
    """(名前, 源) を全部照合する。違いは 0 件、出せない物(断り・罠)は cap 件まで"""
    cnt, bad = collections.Counter(), 0
    for nm, src in progs:
        if hasattr(signal, "SIGALRM"): signal.alarm(60)
        try: w, g = interp(src + "\n"), comp(src + "\n")
        except TO: w, g = "", "時間"
        finally:
            if hasattr(signal, "SIGALRM"): signal.alarm(0)
        k = "処理系の断り" if w.startswith("断り") else "出せない" if g.startswith("断り") or g in ("罠", "時間") else "一致" if same(w, g) else "違い"
        cnt[k] += 1
        if k == "違い": bad += 1; print("NG   %s 処理系 %s / コンパイラ %s\n%s" % (nm, w, g, src))
    if cnt["出せない"] > cap: bad += 1; print("NG   %s: 出せない形が %d 件(上限 %d)" % (what, cnt["出せない"], cap))
    print("%s: %s" % (what, dict(cnt))); return bad

# ---- 表
SH = [("v1", "x ? x * 10"), ("v2", "a b ? a * 10 + b"), ("v3", "a b c ? a * 100 + b * 10 + c"), ("ba", "[a] [b] ? a"), ("bb", "[a] [b] ? b"), ("bv", "[a] b ? b"), ("vb", "a [b] ? a"), ("vB", "a [b] ? b"),
      ("vd", "a [b c] ? a * 100 + b * 10 + c"), ("r0", "[~xs] ? ||xs||"), ("vr", "a [~xs] ? a + ||xs||"), ("hd", "[a ~r] ? a"), ("tl", "[a ~r] ? ||r||")]
AV = [("n", "5"), ("c", "vv"), ("m", a), ("Z", "(3 < 2)"), ("z", "vn"), ("Y", f"({a} & (3 < 2))"), ("y", no), ("s", f"({a} > 3)"), ("R", "(7 9)"), ("r", "vs"), ("q", f"({a} 9)"), ("t", "(tw 3)"), ("e", "(em 3)")]
AF = [("i", "inc"), ("p", "(sb 3)"), ("P", f"(sb {no})"), ("T", f"({no} inc)"), ("X", f"(({a} > 3) inc)"), ("U", f"({no} (sb 3))"), ("O", f"({no} | inc)"), ("Q", f"(({a} > 3) | inc)")]
DF = [("vv", "vv : 4\n"), ("vn", "vn : (3 < 2)\n"), ("vs", "vs : 10 20 30\n"), ("tw", TW), ("em", "em : [a ~r] ? r\n"), ("inc", INC), ("sb", SB)]
POS = {"root": "%s", "item": "1 (%s) 2", "opnd": "(%s) + 1", "or": "(%s) | 77", "len": "||%s||", "app": "(%s) 3", "and": "5 & (%s)", "prod": "(%s) , 8", "low": "((%s) | inc) 3", "xor": "((%s) ; (3 < 2)) 3", "eq": "(%s) = 50",
       "body": "u : z ? %s\nu 1", "branch": "u : z ?\n\tz > 0 : %s\n\t88\n\nu 1", "def": "w : %s\nw", "defapp": "w : %s\nw 3"}
def prog(sh, args, pos):
    s = POS[pos] % " ".join(["f"] + [x[1] for x in args]); pre = "".join(d for n, d in DF if re.search(r"\b%s\b" % n, s))
    return "%s_%s_%s" % (sh[0], "".join(x[0] for x in args), pos), (M if "@" in s else "") + pre + "f : " + sh[1] + "\n" + s
def table(n, k, seed):
    out = [prog(sh, ar, p) for sh in SH for ar in itertools.product(AV + AF, repeat=n) for p in POS]
    return random.Random(seed).sample(out, k) if k and k < len(out) else out

# ---- 論理の演算子の表
LD = {"inc": INC, "add": AD, "f": "f : x ? x > 10 & x\n", "g": "g : [x] ? x\n", "h": "h : [x ~r] ? x\n", "k": "k : [~r] ? r\n", "p": "p : x [y] ? x + y\n", "q": QR, "t": "t : [a b] ? a + b\n", "u": "u : x [a b] ? x + a + b\n",
      "w": "w : 1 2 3\n", "pr": "pr : x ? x (x + 1)\n", "ba": "ba : [x] ? x > 10 & x\n", "bs": "bs : [~r] ? (r ' 0) > 10 & (r ' 0)\n", "bp": "bp : x [y] ? x > 10 & y\n"}
LL = ["f 5", "ba 5", "bs 5", "bs 5 6", "bp 5 6", "ba w", "bs w", "f 5 6", "ba 5 6", "bp 5", "f (f 5)", "add (f 5) (f 6)", "g (f 5)", "k (f 5)", "h (f 5)", "h (f 5) (f 6)", "k (f 5) (f 6)", "q (f 5) (f 6)", "t (f 5) (f 6)", "p 1 (f 5)",
      "u 1 (f 5) (f 6)", "h ((f 5) (f 6))", "h (h (f 5) (f 6)) (f 7)"]
LR = ["inc", "(inc)", "(add 1)", "add", "g", "k", "h", "p", "q", "t", "u", "(p 1)", "(u 1)", "[inc]", "(inc 3)", "inc 3", "(g 3)", "(k 3 4)", "(t 3 4)", "(p 1 3)", "(u 1 3 4)"]
LT = ["", " 3", " 3 4", " (3 4)", " (pr 3)", " (f 5) 3", " w"]
def logic(k, seed):
    out = ["%s((%s) %s %s)%s" % z for z in itertools.product(["", "inc ", "k ", "add 1 "], LL, "|;&", LR, LT)]
    if k and k < len(out): out = random.Random(seed).sample(out, k)
    return [("論理 " + s, "".join(d for n, d in LD.items() if re.search(r"\b%s\b" % n, s)) + s) for s in out]

# ---- 答えが数か器か `!_` かが走らせる時に決まる関数
XD = {"inc": INC, "add": AD, "h3": "h3 : a b c ? a * 100 + b * 10 + c\n", "k": "k : [~r] ? r\n", "q": QR, "t": "t : [a b] ? a * 10 + b\n", "u": "u : x [a b] ? x * 100 + a * 10 + b\n", "g": "g : [a] y ? (a | 50) + y\n",
      "mx": "mx : n ?\n\tn > 5 : n (n + 1)\n\tn\n\n", "my": "my : n ?\n\tn > 5 : n (n + 1)\n\tn > 2 : n\n\tn < 0 : 9\n\n", "mz": "mz : n ? (n > 5 & n (n + 1)) | n\n", "tl": TL, "hd": HD, "pr": "pr : x ? x (x + 1)\n", "f": "f : x ? x > 10 & x\n", "w3": "w3 : x ? x (x + 1) (x + 2)\n"}
XM = ["mx 3", "mx 7", "my 1", "my 3", "my 7", "mz 3", "mz 7", "tl (1 2)", "tl (1 2 3)", "tl (1 (f 5) 3)", "tl (1 (f 5))", "tl (f 5)", "hd [(1 2) , 3]", "hd (3 4)", "k (f 5) 3", "k (f 5) (f 6)", "k 3 4", "pr 3", "w3 3", "k (f 15) (f 6) 4", "pr (f 5)", "pr (f 15)"]
XH = ["", "inc ", "add 1 ", "add ", "h3 ", "h3 1 ", "k ", "q ", "q 1 ", "t ", "u 1 ", "u ", "g "]
XP = ["H(M)", "H(M) 9", "1 (H(M)) 2", "(H(M)) | 77", "((H(M)) | inc) 3", "((H(M)) ; inc) 3", "((H(M)) inc) 3", "||H(M)||", "(H(M)) + 1", "H(M) (M)", "inc (H(M)) 5", "g (H(M)) 5", "H((M) | inc) 3", "H(M) inc", "H(M) add 4", "H(7 (M))", "H(7 (M)) 9", "H(7 (M)) inc", "1 (H(7 (M))) inc 4"]
XC = ["M inc 3", "M inc 7", "M add 3", "M add 7", "M add 7 9", "M k 7", "M q 7", "M t 7", "M h3 7", "M g 7", "1 (M add 7) 2", "(M add 7) | 77", "((M add 3) | inc) 3", "((f 5) | M) add 7", "M ((f 5) | add) 7", "M inc add 7", "M inc k 7"]
def mixed(k, seed):
    out = [p.replace("H", h).replace("M", m) for h, m, p in itertools.product(XH, XM, XP)] + [c.replace("M", m) for m, c in itertools.product(["mx", "my", "mz", "pr", "w3", "k", "tl", "hd", "inc"], XC)]
    if k and k < len(out): out = random.Random(seed).sample(out, k)
    return [("混ざる " + s, "".join(d for n, d in XD.items() if re.search(r"\b%s\b" % n, s)) + s) for s in out]

# ---- 名前を付けた並び(頭がメモリの読みなら長さの見えない器(R143)、中に読みがあるだけなら要素を口へ配る)と、関数の項
NQ = [("Q", "vq"), ("K", "vk")]; NO = [("n", "5"), ("m", a), ("R", "(7 9)"), ("r", "vs"), ("Z", "(3 < 2)"), ("t", "(tw 3)"), ("i", "inc"), ("p", "(sb 3)")]
NDEF = "vq : " + a + " 2 3\nvk : 2 " + a + "\n"; NPOS = {**POS, "mul": "(%s) * 2", "cmp": "((%s) > 1) | 8", "arg": "inc (%s)", "two": "(%s) + (%s)"}
def named(k, seed):
    out = []
    for sh in SH:
        for n in (1, 2, 3):
            for ar in itertools.product(NQ + NO, repeat=n):
                ks = "".join(x[0] for x in ar)
                if not (set(ks) & set("QK") or set(ks) & set("ip") and set(ks) & set("tRr")): continue
                for p, form in NPOS.items():
                    s = form.replace("%s", " ".join(["f"] + [x[1] for x in ar])); pre = "".join(d for m, d in DF if re.search(r"\b%s\b" % m, s))
                    out.append(("%s_%s_%s" % (sh[0], ks, p), M + pre + (NDEF if set(ks) & set("QK") else "") + "f : " + sh[1] + "\n" + s))
    return random.Random(seed).sample(out, k) if k else out

# ---- 選ぶ演算(`|`・`;`・`&`)の答えの器を、口へ配る
SL = ["3", a, "(" + a + " > 3)", no, "vk", "vs", "(3 < 2)"]; SR = ["vk", "vq", "vs", "(2 " + a + ")", "(7 9)", "(tw 3)", "(" + a + " 2)", "5", "(3 < 2)"]
SF = {"g": "g : x ? x + 1\n", "ad": "ad : a b ? a * 10 + b\n", "h3": "h3 : a b c ? a * 100 + b * 10 + c\n", "bv": "bv : [a] b ? b\n", "vd": "vd : a [b c] ? a * 100 + b * 10 + c\n", "r0": "r0 : [~l] ? ||l||\n", "vr": "vr : a [~l] ? a + ||l||\n"}
def picks(k, seed):
    out = []
    for l, op, r, f, (p, form), tail in itertools.product(SL, "&|;", SR, SF, enumerate(["%s", "(%s) + 1", "(%s) | 77", "||%s||", "u : z ? %s\nu 1"]), ["", " 5", " (7 9)"]):
        out.append(("%s%s%s_%s_%d%s" % (l, op, r, f, p, tail), M + "tw : x ? x x\nvs : 10 20 30\n" + NDEF + SF[f] + form % ("%s (%s %s %s)%s" % (f, l, op, r, tail))))
    return random.Random(seed).sample(out, k) if k else out

# ---- 口より多い項を持つ呼びで、消えうる項が幾つもある物(溢れうるだけの `x + 1` も、消えうる項に数える)
XF = {"g": "g : v ? v + 1\n", "add": "add : a b ? a * 10 + b\n", "h3": "h3 : a b c ? a * 100 + b * 10 + c\n", "f": "f : x ?\n\tx > 5 : x\n\n", "d": "d : v ? v * 2\n", "q": "q : a b ? b / a\n", "cs": "cs : n ?\n\tn > 5 : n\n\tn < 2 : 7\n\n"}
def extra(k, seed):
    r = random.Random(seed); c = r.choice
    for i in range(k):
        fn, n = c([("add", 2), ("add", 2), ("h3", 3), ("q", 2), ("g", 1), ("cs", 1)]); v = c([3, 7, 2])
        its = [c(["1", "2", "x", "4"]) if r.random() < .3 else c(["(x + 1)", "(x * 2)", "(g x)", "(d x)", "(x - 1)", "(g (g x))"]) if r.random() < .55 else c(["(x > 5)", "(x = 3)", "(x < 5)", "(6 / (x - 3))", "(f x)", "(g (x > 5))", "(x > 5 & 8)", "(add 1 (f x))", "(3 < 2)"]) for _ in range(n + c([1, 1, 2, 0]))]
        s = "u : x ? " + c(["%s", "%s", "%s", "(%s) + 1", "1 (%s)", "(%s) | 9", "||%s||", "(%s) 8", "g (%s)", "(%s) , 5", "(%s) , (5 6)", "(%s) ' 0", "[+] (%s)"]) % (fn + " " + " ".join(its)) + "\n" + c(["%s", "%s", "(%s) + 1", "g (%s)", "(%s) * 2", "3 - (%s)", "(%s) > 1", "(%s) = 1", "||%s||", "(%s) ' 0", "(%s) | 9", "1 (%s) 2", "(%s) , 5", "[+] (%s)", "w : %s\nw + 1"]) % ("u " + c(["(@0x10000)", str(v)]))
        ws = set(re.findall(r"[a-z][a-z0-9]*", s)); yield "余る%d_%d" % (seed, i), "0x10000 # %d\n" % v + "".join(XF[z] for z in XF if z in ws) + s

# ---- いつも `!_` の演算(`3 - (0 , x)`)・消えうる項を混ぜた器と、既定値の口だけが開いた適用(`f1 x`)を、いろいろな所に置く
VD = {"g": "g : x ? x + 1\n", "add": "add : a b ? a * 10 + b\n", "h3": "h3 : a b c ? a * 100 + b * 10 + c\n", "bc": "bc : a [b c] ? a * 100 + b * 10 + c\n", "cb": "cb : [b c] a ? a * 100 + b * 10 + c\n", "lt": "lt : a b ? a < b\n",
      "tl": "tl : a [x ~xs] ? xs\n", "hd": "hd : [x ~xs] ? x\n", "sm": "sm : [~xs] ? [+] xs\n", "ln": "ln : [~xs] ? ||xs||\n", "f1": F(["x", "p : 3"], "x * 10 + p", "f1"), "f2": F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q", "f2"),
      "fo": F(["x", "p : x + 1"], "x * p", "fo"), "fa": F(["x", "y", "p : 2"], "x * 100 + y * 10 + p", "fa"), "vk": "vk : 1 2\n", "mk": "mk : n ? n , (n + 1)\n", "w1": "w1 : f1 6\n", "w2": "w2 : f2 6 1\n"}
def vain(k, seed, dfl):
    """dfl: 既定値の口だけが開いた適用を主に置く。でなければ、いつも `!_` の演算と器を主に置く"""
    r = random.Random(seed); c = r.choice; m = "(@0x10000)"
    def num(d):
        z = r.random()
        if z < .5 or d <= 0: return c(["1", "2", "5", "7", "x", "x", m])
        if z < .8: return "(%s %s)" % (c(["g", "f1", "add " + num(d - 1), "f1 " + num(d - 1), "f2 " + num(d - 1)]), num(d - 1))
        return "(%s %s %s)" % (num(d - 1), c("+-*"), num(d - 1))
    def may(d):
        z = r.random()
        if z < .5 or d <= 0: return c(["(x > 5)", "(%s %s %s)" % (num(d - 1), c(["<", ">", "=", "!=", "<="]), num(d - 1)), "(6 %s (@0x10008))" % c("/%")])
        return "(%s %s)" % (c(["g", "f1", "add " + num(d - 1)]), may(d - 1)) if z < .85 else "(add %s %s)" % (may(d - 1), num(d - 1))
    def box(d):
        z = r.random()
        if z < .25: return c(["vk", "vk", "(mk %s)" % num(d - 1)])
        its = [num(d - 1) if r.random() < .65 else may(d - 1) if r.random() < .75 else nil(d - 1) for _ in range(r.randint(2, 3))]; return c(["(%s)", "[%s]"]) % c([" , ", " , ", " "]).join(its)
    def nil(d):
        z = r.random()
        if z < .2 or d <= 0: return "(3 < 2)"
        if z < .6: return "(%s %s %s)" % (box(d - 1), c(["+", "-", "%", "&&", "<<"]), num(d - 1))
        return "(%s %s %s)" % ((num(d - 1), c("+-*/%^"), box(d - 1)) if z < .85 else (box(d - 1), c(["<", ">", "=", "!="]), num(d - 1)))
    def lit(): return c(["1", "2", "5", "7", "x", "x", m])
    def item(d):
        z = r.random()
        if z < .35 or d <= 0: return lit()
        if z < .7: return c(["(f1 %s)", "(f1 %s)", "(f2 %s)", "(fo %s)", "(f2 %s " + lit() + ")", "(fa %s " + lit() + ")", "(fa %s)", "w1", "w2"]).replace("%s", lit())
        if z < .8: return "(%s %s)" % (c(["g", "add " + lit(), "f1 " + lit()]), item(d - 1))
        if z < .86: return "(%s %s %s)" % (item(d - 1), c(["+", "-", "*", ">", "=", "&", "|", ";"]), item(d - 1))
        return "(%s)" % " , ".join(item(d - 1) for _ in range(r.randint(2, 3))) if z < .93 else c(["vk", "(mk %s)" % lit(), "(3 < 2)", "(x > 5)"])
    N1 = {"g": 1, "add": 2, "h3": 3, "bc": 2, "cb": 2, "tl": 2, "hd": 2, "sm": 3, "ln": 3, "f1": 2, "f2": 3, "fo": 2, "fa": 3}; N2 = {"g": 1, "add": 2, "h3": 3, "bc": 2, "cb": 2, "lt": 2, "hd": 1, "f1": 2, "f2": 3}
    for i in range(k):
        f = c(list(N1 if dfl else N2)); n = max(1, (N1 if dfl else N2)[f] + c([0, 0, 0, 1, -1]))
        as_ = [item(2) if dfl else (lambda z: num(2) if z < .35 else nil(2) if z < .6 else may(2) if z < .75 else box(2))(r.random()) for _ in range(n)]
        e = c(["%s"] * 7 + ["(%s) + 1", "7 (%s) 8", "g (%s)"]) % (f + " " + " ".join(as_)); words = set(re.findall(r"\b[a-z][a-z0-9]*\b", e.replace("0x", "")))
        b = "u : x ? %s\nu %d" % (e, c([1, 3, 7])) if "x" in words else c(["%s", "w : %s\nw"]) % e; used, todo = set(), words
        while todo: z = todo.pop(); new = z in VD and z not in used; used |= {z} & set(VD); todo |= set(re.findall(r"\b[a-z][a-z0-9]*\b", VD[z])) - used if new else set()
        yield "%s%d_%d" % ("既定値" if dfl else "空演算", seed, i), ("0x10000 # %d\n0x10008 # %d\n" % (c([0, 1, 5]), c([0, 1, 2])) if "@0x" in b else "") + "".join(VD[z] for z in VD if z in used) + b

# ---- 乱数
RD = {"g": "g : x ? x + 1\n", "d": "d : x ? x * 2\n", "add": "add : a b ? a + b\n", "sub": "sub : a b ? a - b\n", "h3": "h3 : a b c ? a * 100 + b * 10 + c\n", "lt": "lt : a b ? a < b\n",
      "f1": F(["x", "p : 3"], "x * 10 + p", "f1"), "f2": F(["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q", "f2"), "fv": F(["x", "p : (x > 5)"], "x + p", "fv"), "fo": F(["x", "p : x + 1"], "x * p", "fo"),
      "gb": "gb : [x] ? x + 1\n", "len": "len : [~xs] ? ||xs||\n", "hd": "hd : [a ~r] ? a\n", "tl": "tl : [a ~r] ? r\n", "sec": "sec : [a] [b] ? b\n", "ar": "ar : a [~xs] ? a + ||xs||\n", "bc": "bc : a [b c] ? a * 100 + b * 10 + c\n",
      "cs": "cs : n ?\n\tn > 5 : n\n\tn == 3 : (3 < 2)\n\tn < 2 : 7\n\n", "cd": "cd : n ?\n\tn > 5 : n\n\tn + 1\n\n", "ap": "ap : f x ? @f x\n", "vv": "vv : 4\n", "vs": "vs : 10 20 30\n", "vn": "vn : (3 < 2)\n"}
AR = {"g": 1, "d": 1, "add": 2, "sub": 2, "h3": 3, "lt": 2, "f1": (1, 2), "f2": (1, 3), "fv": (1, 2), "fo": (1, 2), "gb": 1, "len": 1, "hd": 1, "tl": 1, "sec": 2, "ar": 2, "bc": 2, "cs": 1, "cd": 1}
def rand(n, seed, fn=False):
    r = random.Random(seed)
    def atom(ps):
        c = r.random()
        if ps and c < .35: return r.choice(ps)
        return str(r.choice([0, 1, 2, 3, 5, 6, 7, 9])) if c < .72 else "(3 < 2)" if c < .8 else "vv" if c < .85 else "vn" if c < .9 else "(@0x%x)" % r.choice([0x10000, 0x10008, 0x10010])
    def lst(ps, d):
        c = r.random(); return "vs" if c < .3 else "[" + (" " if c < .75 else " , ").join(arg(ps, d - 1) for _ in range(r.randint(2, 3))) + "]"
    def call(ps, d):
        f = r.choice(list(AR)); k = AR[f]
        if isinstance(k, tuple): k = r.randint(*k)
        elif r.random() < .06: k += r.choice([-1, 1])
        if f in ("len", "hd", "tl", "gb") and r.random() < .6: return f + " " + lst(ps, d)
        if f in ("ar", "bc", "sec") and r.random() < .6: return f + " " + arg(ps, d - 1) + " " + lst(ps, d)
        return " ".join([f] + [arg(ps, d - 1) for _ in range(max(k, 0))])
    def fnitem(ps, d):
        c = r.random()
        if c < .45: return r.choice(["g", "d", "gb", "cs", "cd", "add", "sub", "sec"])
        return "(" + (r.choice(["add", "sub", "sec", "lt"]) + " " + arg(ps, d - 1) if c < .8 else arg(ps, d - 1) + " " + r.choice(["g", "d", "cs"])) + ")"
    def arg(ps, d):
        if fn and d > 0 and r.random() < .12: return fnitem(ps, d)
        return atom(ps) if d <= 0 or r.random() < .5 else "(" + ex(ps, d) + ")"
    def ex(ps, d):
        if d <= 0: return atom(ps)
        c = r.random()
        if c < .34: return call(ps, d)
        if c < .66: return arg(ps, d - 1) + " " + r.choice(["+", "-", "*", "/", "%"] if c < .50 else ["<", ">", "<=", ">=", "==", "!=", "="] if c < .58 else ["|", "&", "|", "&", ";"]) + " " + arg(ps, d - 1)
        if c < .74: return " , ".join(arg(ps, d - 1) for _ in range(r.randint(2, 3)))
        if c < .86: return " ".join([atom(ps)] + [arg(ps, d - 1) for _ in range(r.randint(1, 3))])
        if c < .92: return "||" + (arg(ps, d - 1) if r.random() < .5 else lst(ps, d)) + "||"
        if c < .98: return "(" + r.choice([lst(ps, d), ex(ps, d - 1)]) + ") ' " + r.choice(["0", "1", "-1", "2", "(@0x10010)"])
        return "ap $" + r.choice(["g", "d", "cs"]) + " " + arg(ps, d - 1)
    for i in range(n):
        e = ex([], 3); body = ""; c = r.random()
        if c < .4: body = "u : x ? " + ex(["x"], 3) + "\n"; e = r.choice(["u 5", "u (@0x10000)", "u 2", "1 (u 6) 3", "(u 7) + 1", "(u 3) | 9"])
        elif c < .55: body = "u : x ?\n\t" + ex(["x"], 2) + " : " + ex(["x"], 2) + "\n\t" + ex(["x"], 2) + "\n\n"; e = r.choice(["u 5", "u (@0x10000)", "u 3"])
        elif c < .65: body = "w : " + ex([], 2) + "\n"; e = r.choice(["w", "w + 1", "g w", "1 w 2", "w , 3", "w ' 0", "||w||"])
        src = body + e; toks = set(re.findall(r"[a-z][a-z0-9]*", src))
        yield "乱数%d_%d" % (seed, i), ("0x10000 # 5\n0x10008 # 0\n0x10010 # 1\n" if "@0x" in src else "") + "".join(RD[k] for k in RD if k in toks) + src

def main(argv):
    if argv[:1] == ["乱数"] and len(argv) > 1: return both(rand(int(argv[1]), int(argv[2]) if len(argv) > 2 else 1, "fn" in argv), 10 ** 9, "乱数")
    if argv == ["表", "全部"]: return both(table(1, 0, 0), 10 ** 9, "表(実引数 1 つ、全部)")
    if argv == ["論理", "全部"]: return both(logic(0, 0), 10 ** 9, "論理(全部)")
    if argv[:1] == ["名前"] and len(argv) > 1: return both(named(int(argv[1]), int(argv[2]) if len(argv) > 2 else 1), 10 ** 9, "名前")
    if argv == ["混ざる", "全部"]: return both(mixed(0, 0), 10 ** 9, "混ざる(全部)")
    if argv[:1] == ["余る"] and len(argv) > 1: return both(extra(int(argv[1]), int(argv[2]) if len(argv) > 2 else 1), 10 ** 9, "余る")
    if argv[:1] in (["空演算"], ["既定値"]) and len(argv) > 1: return both(vain(int(argv[1]), int(argv[2]) if len(argv) > 2 else 1, argv[0] == "既定値"), 10 ** 9, argv[0])
    if argv[:1] == ["選ぶ"] and len(argv) > 1: return both(picks(int(argv[1]), int(argv[2]) if len(argv) > 2 else 1), 10 ** 9, "選ぶ")
    what = argv or ["例", "表", "論理", "混ざる", "名前", "選ぶ", "余る", "空演算", "既定値", "乱数"]; bad = 0
    if "例" in what:
        for i, (src, want) in enumerate(CASES + MAY):
            w, g = interp(src + "\n"), comp(src + "\n"); ok = norm(w) == norm(want) and (norm(g) == norm(want) or (want in REFUSE or i >= len(CASES)) and (g.startswith("断り") or g == "罠"))
            if not ok: bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, g, src))
        print("例: %d 件" % len(CASES + MAY))
    if "表" in what: bad += both(table(1, 2000, 1), 105, "表(実引数 1 つ)") + both(table(2, 1000, 1), 120, "表(実引数 2 つ)")
    if "論理" in what: bad += both(logic(1500, 1), 45, "論理")
    if "混ざる" in what: bad += both(mixed(600, 1), 150, "混ざる")
    if "名前" in what: bad += both(named(700, 1), 80, "名前")
    if "選ぶ" in what: bad += both(picks(500, 1), 310, "選ぶ")
    if "余る" in what: bad += both(extra(500, 1), 100, "余る")
    if "空演算" in what: bad += both(vain(400, 1, False), 140, "空演算")
    if "既定値" in what: bad += both(vain(400, 1, True), 130, "既定値")
    if "乱数" in what: bad += both(rand(500, 2), 70, "乱数") + both(rand(500, 8, True), 70, "乱数(関数の項も)")
    return bad
if __name__ == "__main__":
    n = main(sys.argv[1:]); print("%d 件 NG" % n if n else "全部 ok"); sys.exit(1 if n else 0)
