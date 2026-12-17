"""--strict --asm(別の道: sign_asm.strict_rewrite)の試験。strict の読みの値と、書き換えた木から出した asm の値が同じこと。"""
import sys, os, io
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
src = open(os.path.join(HERE, "test_asm.py"), encoding="utf-8").read()
ns = {"__file__": os.path.join(HERE, "test_asm.py"), "__name__": "emu"}
exec(compile(src[:src.index("# ---------------- 処理系の答え")], "emu", "exec"), ns)
import sign_asm, sign_interp as S
sign_asm.STRICT[0] = True                 # コード生成の終わりの断り(strict_call_check)は --strict のときだけ働く
def strict_val(t):
    S.STRICT_GATES = True
    try:
        r = S.run(t); v = S.show(r[-1]) if r else "!_"
    finally: S.STRICT_GATES = False
    return ("ok", "__") if v == "!_" else ("ok", int(v))
CASES = [   # (源, strict の値)
    ("f : x y ?\n\t5 : ((x % y) > (y % x))\n\ty : 2\n\t7\n\nf 100 1\n", ("ok", 2)),                       # 4. 行の左が名前だけは条件の行
    ("h : a ? (a < 7) + 1\n\nf : x y ? ((x h) ' 0) + x\n\nf 3 0\n", ("ok", 6)),                               # 2. 逆適用は値のまま
    ("f : i ? ([9 9 3] ' i)\n\nf 1\n", ("ok", "__")),                                                      # 1. 鍵が名前は !_
    ("g : n ? (n < 1 & 4)\n\nf : n ?\n\tn > 1 : g n\n\tn < 0 : 8\n\t6\n\nf 3\n", ("ok", 6)),            # 3. 値が !_ なら次の行へ
    ("f : x y ?\n\t(7) : ((x / 0))\n\t((x <= 100)) : x\n\t5\n\nf 5 2\n", ("ok", 5)),
    ("f : n ?\n\tn < 1 : 9\n\tf (n - 1)\n\nf 5\n", ("ok", 9)),                                              # 何も変わらない形
    ("[>] 3 5\n", ("ok", 5)),                                                                              # 5. 順序の比べの畳みは最大・最小
    ("[<] 5 3\n", ("ok", 3)),
    ("[>=] 1 5 3\n", ("ok", 5)),
    ("[<=] 4 2 9\n", ("ok", 2)),
    ("f : a b c ?\n\t[>] a b c\n\nf 7 2 9\n", ("ok", 9)),
    ("f : a b ?\n\t[<] a b\n\nf 7 2\n", ("ok", 2)),
    ("1 & _\n", ("ok", "__")),                                                                          # 9. 値の位置の `_` は単位と同じ値(V7・R87)
    ("_ + 1\n", ("ok", 1)),
    ("(1 & _) | 5\n", ("ok", 5)),
    ("_ , 5\n", ("ok", 5)),                                                                              # 積の単位律
    ("5 , _\n", ("ok", 5)),
    ("_ ' 0\n", ("ok", "__")),                                                                          # 単位からは取り出せない
]
bad = 0
for t, want in CASES:
    sv = strict_val(t)
    tree, rest = sign_asm.strict_rewrite(S.parse_source(t))
    try: got = ns["run_asm"](sign_asm.generate(tree)) if not rest else ("断り", rest[0][0])
    except sign_asm.StrictRefusal: got = ("断り", 6)
    except Exception as e: got = ("例外", str(e)[:50])
    if sv != want or got != want: bad += 1; print("NG", repr(t), "strict", sv, "asm", got, "のはず", want)

# 9. の続き: 単位の後ろに値が続く形は、bare では読めない(前から。`__ 5`)ので linux の出力で突き合わせる
PRE_ = "inc : x ? x + 1\ndouble : x ? x * 2\n\n"
for t_, want_ in [(PRE_ + "3 ; 4\n", "__"), (PRE_ + "inc ; 3\n", "3"), (PRE_ + "3 ; inc\n", "3"), (PRE_ + "(inc ; double) 5\n", "5"),
                  (PRE_ + "(inc ; double ; double) 5\n", "10"), (PRE_ + "5 ; _\n", "5"), (PRE_ + "_ ; _\n", "__")]:     # 10. `;`(V7)
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    sv_ = "__" if sv_ == "!_" else sv_
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)
for t_, want_ in [(PRE_ + "|inc| 5\n", "5"), (PRE_ + "|_| inc\n", "__"), (PRE_ + "|$inc|\n", "__"), (PRE_ + "|0 - 5|\n", "5"), (PRE_ + "|3 - 5|\n", "2"), (PRE_ + "|7|\n", "7"), (PRE_ + "|(3 < 2)|\n", "__")]:     # 11. `|…|`
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    sv_ = "__" if sv_ == "!_" else sv_
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)
PRE2_ = "vs : 5\n\ninc : x ? x + 1\n\ndouble : x ? x * 2\n\n"
for t_, want_ in [(PRE2_ + "$vs\n", "__"), (PRE2_ + "$inc + 1\n", "__"), (PRE2_ + "$inc * 2\n", "__"), (PRE2_ + "$inc < $double\n", "__"), (PRE2_ + "$vs + 0x10\n", "__"),
                  (PRE2_ + "$vs + 1\n", "1"), (PRE2_ + "$vs | 5\n", "5"), (PRE2_ + "v : $inc + 1\n\nv + 2\n", "__"), (PRE2_ + "t : y ? $inc + 1\n\n(t 1) + 2\n", "__"),
                  (PRE2_ + "$vs ' 0\n", "__"), (PRE2_ + "$inc ; 3\n", "__"), (PRE2_ + "$inc == 5\n", "__"), ("pt :\n\tx : 3\n\ty : 4\n\nn2 : s ?\n\t(s ' x) * (s ' x) + (s ' y) * (s ' y)\n\nn2 pt\n", "25"), ("pt :\n\tx : 3\n\ty : 4\n\nqt :\n\ty : 1\n\tx : 9\n\nn2 : s ?\n\t(s ' x) - (s ' y)\n\nn2 pt\n", "-1"), (PRE2_ + "pw : [a : 1]\n\ninc (b @ pw) 5\n", "6"), (PRE2_ + "pw : [a : 1]\n\ninc (pw ' _) 5\n", "6"), (PRE2_ + "$inc == $double\n", "__"), (PRE2_ + "($inc == $double) + 1\n", "1"), (PRE2_ + "i2 : x ? x + 1\n\n$inc !== $i2\n", "__"), (PRE2_ + "i2 : x ? x + 1\n\n($inc == $i2) + 1\n", "__"), (PRE2_ + "g9 : $inc\n\ng9 + 1\n", "__"), (PRE2_ + "g9 : $inc\n\n$g9 + 1\n", "__"), (PRE2_ + "$inc # 5\n", "__"), (PRE2_ + "inc $vs 5\n", "6"), (PRE2_ + "inc (5 ' 1) 5\n", "6"), (PRE2_ + "inc ($inc + 1) 5\n", "6"), (PRE2_ + "5 ' 0\n", "5"), (PRE2_ + "-($inc)\n", "__"), (PRE2_ + "$inc = $inc\n", "__"), (PRE2_ + "$inc ' 1\n", "__"), (PRE2_ + "$[inc , double]\n", "__"), (PRE2_ + "$[inc + 1]\n", "__"), (PRE2_ + "$$vs\n", "__"), (PRE2_ + "$[inc , 1]\n", "__"), (PRE2_ + "inc 3 4\n", "[4, 4]"), (PRE2_ + "inc 3 4 5\n", "[4, 4, 5]"), ("pw : [a : 1]\n\npw ' 0\n", "1"), ("pw : [a : 7]\n\npw ' a\n", "7"), (PRE2_ + "inc + 1\n", "1"), (PRE2_ + "1 + inc\n", "1"), (PRE2_ + "inc * 3\n", "3"), (PRE2_ + "inc - 2\n", "2"), (PRE2_ + "inc ' 0\n", "__"), (PRE2_ + "inc # 5\n", "__"), (PRE2_ + "inc + $inc\n", "__"), (PRE2_ + "inc + inc\n", "__"), (PRE2_ + "(inc , double) 5\n", "5"), (PRE2_ + "(inc , double , double) 5\n", "5"), (PRE2_ + "inc , 2\n", "2"), (PRE2_ + "(inc , (double , double)) 5\n", "6"), (PRE2_ + "((inc , double) , double) 5\n", "10"), (PRE2_ + "5 == $inc\n", "__"), (PRE2_ + "$inc !== 5\n", "__"), (PRE2_ + "$inc = 5\n", "__"), (PRE2_ + "($inc == $inc) + 1\n", "__"),
                  ("W : 0x4\n\nb : 0x620000\n\nn : 2\n\n(b + (W * n)) # 7\n\n@(b + (W * n))\n", "7"),
                  (PRE2_ + "[+ 1] $vs\n", "__"), (PRE2_ + "[+ 1] 5\n", "6"), (PRE2_ + "$5 + 0x10\n", "__"), (PRE2_ + "$5 + 1\n", "1"), (PRE2_ + "$$inc + 1\n", "__"),
                  (PRE2_ + "0x10 + 0r5\n", "__"), (PRE2_ + "0r5 + 1\n", "6")]:     # 24(signet-ring の法則の試験から)。14. 関数の番地・値の名前への `$` と算術(R62・R99)
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    sv_ = "__" if sv_ == "!_" else sv_
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)
try:                                                                                                              # 循環(name-cycle)は `$` を単位に変えて隠さない
    t_ = "v : f9 1\n\nf9 : x ? @[$v]\n\nv\n"; tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_)); sign_asm.generate(tree_, "linux"); got_ = "出た"
except Exception: got_ = "断り"
if got_ != "断り": bad += 1; print("NG 循環を隠した")
for t_, want_ in [("0x10 + 1\n", "__"), ("0x10 - 0x20\n", "__"), ("0x20 - 0x10\n", "16"), ("0x4 * 0x2\n", "__"), ("(0x4 * 0x2) + 1\n", "__"), ("(0x10 + 1) * 2\n", "__"),
                  ("-(0x10)\n", "__"), ("0x4 * 3\n", "12"), ("(0x20 - 0x10) / 0x8\n", "2"), ("(0x20 - 0x10) / 0x3\n", "__"), ("0x10 / 2\n", "__"), ("0x4 * (3 < 2)\n", "__"),
                  ("[+] 0x10 (3 < 2)\n", "__"), ("p : 0x10\n\nq : 0x20\n\n(q - p) / 0x8\n", "2"), ("p : 0x10\n\np + 1\n", "__")]:     # 14. 番地(Address)の算術(R62・R98)
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    sv_ = "__" if sv_ == "!_" else (str(int(sv_, 16)) if sv_.startswith("0x") else sv_)       # 番地は 10 進で比べる(機械語は番地を数で出す)
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)
for t_, want_ in [("0x600000 # (3 < 2)\n", "__"), ("(3 < 2) # 7\n", "__"), ("(0x600010 # (3 < 2)) | 4\n", "4"),                         # 書く値が void の `#` は void(alpha1。番地は返らない)
                  ("((3 < 2) # (0x610000 # 5)) | (@0x610000)\n", "5")]:                                                    # `#` の右は、左が void でも評価する(R116)
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    sv_ = "__" if sv_ == "!_" else sv_
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)
for t_, want_ in [("i : _\n\n1 & i\n", "__"), ("i : _\n\ni + 1\n", "1"), ("i : _\n\ni ' 0\n", "__"), ("i : _\n\nf : x ? x + 1\n\nf i\n", "__"),
                  ("i : _\n\nf : i ? i + 1\n\nf 4\n", "5")]:     # 13. `i : _`(恒等射の名前)。仮引数の i は別
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    sv_ = "__" if sv_ == "!_" else sv_
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)
for t_, want_ in [("[&] 1 2 3\n", "3"), ("[&] 1 (3 < 2) 3\n", "__"), ("[|] 4 5\n", "4"), ("[|] (3 < 2) 5\n", "5"), ("[|] (3 < 2) (4 < 2) 5\n", "5"), ("[' 0] 5\n", "5")]:     # 12. 点なしの畳み・区間
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    sv_ = "__" if sv_ == "!_" else sv_
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)
for t_, want_ in [("-_ 5\n", "5"), ("(_ | _) 5\n", "5"), ("(_ | (3 < 2)) 5\n", "5"), ("(_ | 3) 5\n", "[3, 5]")]:
    S.STRICT_GATES = True
    try: r_ = S.run(t_); sv_ = S.show(r_[-1]) if r_ else "!_"
    finally: S.STRICT_GATES = False
    tree_, rest_ = sign_asm.strict_rewrite(S.parse_source(t_))
    got_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)[1].strip() if not rest_ else "断り"
    if sv_ != want_ or got_ != want_: bad += 1; print("NG", repr(t_), "strict", sv_, "asm", got_, "のはず", want_)

# ---- V10: 末尾呼びの行の値が __ になりうるとき(linux の出力で突き合わせる。strict の読みの値と同じこと) ----
# 実引数が溢れて __ になったら、その行の値は __ なので次の行へ落ちる(既定の行が最後の形は、末尾呼びのまま出す)。
# 呼び先の返値が __ になりうる末尾呼びは(呼び先が自分へ戻らなければ)末尾にせず呼び、返値が __ なら次の行へ落とす。
MX_ = "9223372036854775807"
V10G = "g : n a ?\n\tn < 1 : a\n\tn > 0 : g (n - 1) (a + %s)\n\t77\n\n" % MX_
V10H = "h : x ? x + %s\n\nk : x ?\n\tx > 5 : h (x - 6)\n\tx > 0 : 42\n\t3\n\n" % MX_
V10N = "g : n a ?\n\tn < 1 : a\n\tn > 0 : g (n - 1) (a + %s)\n\n" % MX_                  # 既定の行が無い: 最後の行の値が __ のままで良い
V10C = "g : n a ?\n\tn < 1 : a\n\tn > 5 : g (n - 1) (a + %s)\n\tg (n - 1) (a + %s)\n\n" % (MX_, MX_)    # 回る形
for t_, want_ in [(V10G + "g 1 0\n", MX_), (V10G + "g 2 1\n", "77"), (V10G + "g 3 0\n", "77"),
                  (V10H + "k 6\n", MX_), (V10H + "k 7\n", "42"), (V10H + "k 0\n", "3"),
                  (V10N + "g 0 5\n", "5"), (V10N + "g 2 1\n", "__"),
                  (V10C + "g 0 5\n", "断り"), (V10C + "g 7 0\n", "断り")]:
    sv_ = strict_val(t_)[1]
    if want_ not in (None, "断り") and str(sv_) != want_: bad += 1; print("NG strict の値が想定と違う", repr(t_[-12:]), sv_, want_)
    for nop_ in ("", "3"):                  # "3" = 書き換え 3(行から後ろを `(c & v) | 次` にする)を切る。取り込んだ std.sn などは書き換えを通らないので、その道(gen_cases の V10)をここで通す
        os.environ["SIGN_NOPATCH"] = nop_
        try:
            try: tree_, _r = sign_asm.strict_rewrite(S.parse_source(t_)); r_ = ns["run_asm"](sign_asm.generate(tree_, "linux"), linux=True)
            except sign_asm.AsmError as e: r_ = ("断り", str(e))
            except Exception as e: r_ = ("例外", str(e)[:40])
        finally: os.environ.pop("SIGN_NOPATCH", None)
        if r_[0] == "断り":
            if want_ != "断り" or "V10" not in r_[1]: bad += 1; print("NG 断り", repr(t_[-12:]), nop_, r_)
            continue
        if want_ == "断り":
            if nop_ == "3": bad += 1; print("NG 回る形が断られない", repr(t_[-12:]), r_)
            continue                                    # 書き換え 3 が効く道(nop_ = "")では、行が `|` の形になり別の道で出せる
        got_ = r_[1].strip() if r_[0] == "exit" else r_
        if str(got_) != str(sv_) and not (str(sv_) == "__" and got_ in ("", "!_", "__")): bad += 1; print("NG V10 末尾呼び", repr(t_[-12:]), nop_, "strict", sv_, "asm", r_)

# ---- 部分適用(`!_` の実引数が消えて、関数が後ろの値を受け取る。R83・R84)。流れの値を、strict の読みと文字列で突き合わせる ----
# 後ろに値が続く呼びは、`!_` の実引数が実行時に決まるなら、条件の行で枝を分けて出す(strict_call_check)。分けられない形(後ろが 1 つだけ・`~` が付く・実引数の途中で余る)は、
# 実引数が実際に `!_` になったときだけ罠(x16=3)で止める(出ない入力は strict と同じ答え)。出せない形は断る。余った関数は関数の境界を越えない。
G_ = "g : x ? x + 1\nk : x y ? x + y\np : x ? g (x > 5)\nm : s ? (s ' 0)\nn : xs ? ||xs||\n"
FLOWS = [   # (源, 'ok' か '断り')
    ("f : x ? 1 (g (x > 5)) 7 8\n\nf 3", "ok"), ("f : x ? 1 (g (x > 5)) 7 8\n\nf 9", "ok"),                          # 部分適用が実際に起きる枝(3)と起きない枝(9)
    ("f : x ? 1 (k 4 (x > 5)) 7 8\n\nf 3", "ok"), ("f : x ? 1 (k 4 (x > 5)) 7 8\n\nf 9", "ok"),
    ("f : s ? `a` (m (s ' 1~)) `zz` `b`\n\nf `x`", "ok"), ("f : s ? `a` (m (s ' 1~)) `zz` `b`\n\nf `xyz`", "ok"),     # 末尾の切り出しは ||s|| > 1 の枝
    ("f : s ? `a` (m (s ' 2~)) `zz` `b`\n\nf `xy`", "ok"), ("f : s ? `a` (m (s ' 2~)) `zz` `b`\n\nf `xyz`", "ok"),
    ("f : xs ? 1 (n (xs ' 1~)) 7 8\n\nf (4 5 6)", "ok"),
    ("q : x ? (p x) 7\n\nq 3", "ok"), ("q : x ? (p x) 7\n\nq 9", "ok"),                                              # 関数の戻り値に、余った関数は残らない
    ("r : x ? 4 (p x)\n\nr 3", "ok"), ("r : x ? 4 (p x)\n\nr 9", "ok"),                                            # 末尾の余った関数は消える
    ("w : x ? 1 + (p x)\n\nw 3", "ok"), ("w : x ? 1 + (p x)\n\nw 9", "ok"),                                        # 演算子の項では `!_` と同じ
    ("w : x ? [1 (p x) 2]\n\nw 3", "ok"), ("w : x ? ||(p x)||\n\nw 3", "ok"),
    ("w : x ? k 4 (g (x > 5))\n\nw 3", "ok"),
    ("a : xs ?\n\t||xs|| = 1 : (xs ' 0) 9\n\t(xs ' 0) (a (xs ' 1~))~\n\na (1 2 3)", "ok"),                          # `||xs|| = 1` が偽なら ||xs|| ≥ 2 なので、`xs ' 1~` は `!_` にならない(`~` の呼びも通る)
    ("a : xs ?\n\t||xs|| < 1 : (xs ' 0) 9\n\t(xs ' 0) (a (xs ' 1~))~\n\na (1 2 3)", "罠"),                         # ||xs|| = 1 で `xs ' 1~` が `!_`: `~` で余った関数が値になる
    ("f : x ? (g (x > 5)) 7\n\nf 3", "ok"), ("f : x ? (g (x > 5)) 7\n\nf 9", "ok"),                                                                         # 後ろが 1 つだけ: 枝の値の種類(Int と並び)が揃わない
    ("w : x ? 3 (g (x > 5))~\n\nw 3", "断り"),                                                                      # `~` は余った関数が値として残る(asm に関数値は無い)
    ("w : x ? k (g (x > 5)) 4\n\nw 3", "罠"), ("w : x ? k (g (x > 5)) 4\n\nw 9", "ok"),                                                                      # 実引数の途中で余る
]
for t, want in FLOWS:
    t = G_ + "\n" + t + "\n"
    sv = None
    if want == "ok":                                        # 断る形は、strict の読みが値を出さなくてもよい(例: 関数を含む器は撒けない)
        S.STRICT_GATES = True
        try:
            S.MEMORY.clear(); S.WARNINGS.clear()
            _o = sys.stdout; sys.stdout = io.StringIO()
            try: r = S.run(t)
            finally: sys.stdout = _o
            sv = S.show(r[-1]) if r else "!_"
        finally: S.STRICT_GATES = False
    try:
        tree, rest = sign_asm.strict_rewrite(S.parse_source(t))
        got = ("断り", None) if rest else ns["run_asm"](sign_asm.generate(tree, "linux"), linux=True)
    except (sign_asm.StrictRefusal, sign_asm.AsmError): got = ("断り", None)
    if want == "罠":                                        # 余った関数が生きる形で、実引数が実際に `!_` になる入力: 罠で止める(答えを間違えない)
        if got[0] != "trap": bad += 1; print("NG 罠のはずの形", repr(t[-50:]), got)
    elif want == "断り":
        if got[0] != "断り": bad += 1; print("NG 断るはずの形", repr(t[-50:]), got)
    elif got[0] == "断り": bad += 1; print("NG 断った", repr(t[-50:]))
    elif (got[0], got[1].strip()) != ("exit", ("__" if sv == "!_" else sv)): bad += 1; print("NG", repr(t[-50:]), "strict", sv, "asm", got)

# 罠を出せなかった呼びが残れば断る(安全装置 part_seen)。strict_call_check が余計な呼びを記録した形で確かめる。
_orig_scc = sign_asm.Program.strict_call_check
def _scc_fake(self):
    r = _orig_scc(self)
    if r is None: self.part_trap[-1] = (("seq", []), "(試験: 記録だけで罠を出さない呼び)", None)
    return r
sign_asm.Program.strict_call_check = _scc_fake
try:
    _t = "g : x ? x + 1\n\nf : x ? 1 (g x)\n\nf 3\n"
    try: sign_asm.generate(sign_asm.strict_rewrite(S.parse_source(_t))[0], "linux"); bad += 1; print("NG 罠を出せない呼びが残るのに断らない")
    except sign_asm.StrictRefusal: pass
finally: sign_asm.Program.strict_call_check = _orig_scc

# ---- test_asm.py の整数の表(CASES)を全部、strict の読みと突き合わせる ----
# 溢れだけは、strict の読み(value_spec V5)が `!_`、asm は documents(integer_overflow.md)どおり罠(wfi)で、仕様どうしの食い違い(OPEN_QUESTIONS)。それ以外は一致する。
i_ = src.index("MAX, MIN1 = "); j_ = src.index("\n]\n", src.index("CASES = [")) + 3
exec(src[i_:j_], ns)
from fixblank import fix
tally = {"一致": 0, "溢れ(仕様どうしの食い違い)": 0, "strict が断る": 0, "断る": 0}
for name, t in ns["CASES"]:
    t2 = fix(t)
    try: sv = strict_val(t2)
    except Exception: tally["strict が断る"] += 1; continue
    tree, rest = sign_asm.strict_rewrite(S.parse_source(t2))
    try: got = ns["run_asm"](sign_asm.generate(tree)) if not rest else ("断り", rest[0][0])
    except sign_asm.StrictRefusal: got = ("断り", 6)
    except Exception as e: got = ("例外", str(e)[:50])
    if got == sv: tally["一致"] += 1
    elif got[0] == "断り": tally["断る"] += 1                      # 断りは合っていない答えより良い
    elif got == ("trap", None) and sv[0] == "ok" and ("溢" in name or "罠" in name): tally["溢れ(仕様どうしの食い違い)"] += 1
    else: bad += 1; print("NG", name, repr(t), "strict", sv, "asm", got)
print("整数の表:", tally)
if tally["一致"] < 150: bad += 1; print("NG 一致が少なすぎる", tally)

# ---- test_asm.py の文字列・リストの表(STR_CASES、667 件)を strict の読みと突き合わせる ----
# 全件は遅い(約 25 分)ので、strict と既定で値が違う物は全部、それ以外は 10 件に 1 件を走らせる。全件は /tmp/q の探索用の走らせ方で確かめた(IMPLEMENTATION_NOTES)。
# 期待は strict の値(void は `__`)。asm が答えを出すなら、それと同じでなければならない。断るのは許す(断りは合っていない答えより良い)。
import ast, io, signal
_tree = ast.parse(src)
def _upper(n):
    t = n.targets[0] if isinstance(n, ast.Assign) else n.target
    return isinstance(t, ast.Name) and t.id.isupper() or (isinstance(t, ast.Tuple) and all(isinstance(e, ast.Name) and e.id.isupper() for e in t.elts))
_keep = [n for n in _tree.body if (isinstance(n, (ast.Assign, ast.AugAssign)) and _upper(n) and not any(isinstance(x, ast.Call) for x in ast.walk(n.value))) or (isinstance(n, ast.FunctionDef) and n.name == "interp_out")]
exec(compile(ast.Module(body=_keep, type_ignores=[]), "t", "exec"), ns)
class _TO(BaseException): pass
def _h(sig, fr): raise _TO()
signal.signal(signal.SIGALRM, _h)
def _val(t, strict):
    S.STRICT_GATES = strict
    try:
        S.MEMORY.clear(); S.WARNINGS.clear()
        old = sys.stdout; sys.stdout = io.StringIO()
        try: r = S.run(t)
        finally: sys.stdout = old
        return S.show(r[-1]) if r else "!_"
    finally: S.STRICT_GATES = False
KNOWN = {   # 出す答えが strict と違う、既知の物。規則 6(計算で `!_` になりうる実引数の呼びを断る)を足してから、どちらも断られるので今は空振り
    "食う 文字列 逆順": "strict は `~` の付いた計算の void を空の流れにしないので、終わりの無い再帰が深さの上限で止まる(R83・R84)。asm は終わりで止まる",
    "段54: 入れ子の要素の先頭 (m ' i) ' 0": "器の要素が void の積み上げ。strict は消え、asm は `__` の印を残す",
}
tally2 = {"一致": 0, "断る": 0, "strict が断る": 0, "既知の違い": 0}
for idx, (name, t) in enumerate(ns["STR_CASES"]):
    signal.alarm(40)
    try:
        t2 = fix(t)
        try: vs = _val(t2, True)
        except BaseException: tally2["strict が断る"] += 1; continue
        try: vd = _val(t, False)
        except BaseException: vd = None
        nv = lambda v: "!_" if v in ("__", "!_") else v
        if nv(vs) == nv(vd) and idx % 10: continue                      # 値が同じ物は 10 件に 1 件
        tree, rest = sign_asm.strict_rewrite(S.parse_source(t2))
        if rest: tally2["断る"] += 1; continue
        try: got = ns["run_asm"](sign_asm.generate(tree, "linux"), linux=True)
        except sign_asm.AsmError: tally2["断る"] += 1; continue
        want = ("exit", ("__" if nv(vs) == "!_" else vs) + "\n")
        if (got[0], got[1]) == want: tally2["一致"] += 1
        elif name in KNOWN: tally2["既知の違い"] += 1
        else: bad += 1; print("NG", name, repr(t)[:100], "strict", want[1][:40], "asm", repr(got[1])[:40])
    except _TO: bad += 1; print("NG 時間切れ", name)
    finally: signal.alarm(0)
print("文字列・リストの表:", tally2)
# 添付の std.sn / font.sn は、--strict の V10(値が __ になりうる末尾呼び)を避けた形で書く。
# font_demo.sn / std_demo.sn が --strict で出せることを守る(リポジトリの SN 本体を読む)
# font_demo.sn は外した(2026-12-17): 字形の表が `0x…`(番地の型)なので、strict では字形の計算が `!_` になり、元から正しく描けない。sign_guard が名指しで断る
import subprocess
for demo in ("std_demo.sn", "life.sn", "lt.sn", "morse_led.sn", "rot13.sn", "se.sn", "sort_viz.sn"):      # 後ろの 7 つは signet-ring の見本(2026-12-16 取り込み)
    r = subprocess.run([sys.executable, "sign.py", "--asm", "--strict", demo, "--charset=utf32",
                        "--target=linux", "-o", "/tmp/_v10_demo.s"], capture_output=True, text=True, timeout=300)
    if "出せません" in r.stdout + r.stderr or r.returncode:
        bad += 1; print("NG strict で出せない:", demo, (r.stdout + r.stderr)[-200:])
    else: print("ok  strict で出せる:", demo)

# 補正 23: 構造体を仮引数に受ける関数は、既定の読みでも同じ答え(struct_lower_tree は既定の --asm も通す)
sign_asm.STRICT[0] = False
for t, want in [("pt :\n\tx : 3\n\ty : 4\n\nn2 : s ?\n\t(s ' x) * (s ' x) + (s ' y) * (s ' y)\n\nn2 pt\n", ("ok", 25)), ("pt :\n\tx : 3\n\ty : 4\n\npt ' y\n", ("ok", 4))]:
    got = ns["run_asm"](sign_asm.generate(sign_asm.struct_lower_tree(S.parse_source(t))))
    if got != want: bad += 1; print("NG 既定の構造体", repr(t[:40]), got, want)
sign_asm.STRICT[0] = True
print("全部 ok" if not bad else "NG %d 件" % bad)
sys.exit(1 if bad else 0)
