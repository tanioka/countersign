#!/usr/bin/env python3
"""test_retry_same.py — 断った時だけ使う出し直しの書き直し(関数の呼びを書き開く・括った並びを開くなど)が、答えを変えないか
出し直しは、ふだんの道が断った源を、別の書き方に直して出す。直した書き方の意味が違えば、黙って違う値を出す。書き直しは源の全体に掛かるので、
断った所と関係の無い所の意味も変わりうる。そこで、書き直しの働く源を集め、旗を最初から立てて(断らない源でも書き直して)、インタープリタの答えと比べる
- 例: 前に違う値を出していた源。ふだんの使い方(旗を立てない)で、答えが同じか、断るか
- 記: 記録してある例(tests/cases*.txt)のうち、書き直しの働く物
- 乱: test_slots.py の作り手(口への配り方の表と乱数)の源のうち、書き直しの働く物
使い方: python3 test_retry_same.py [例|記|乱] …"""
import glob, itertools, multiprocessing as mp, os, re, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import test_slots as T
import sign_asm as A, sign_interp as S
P5 = "0x10000 # 5\nf : [~xs] ? xs ^ 2\n"; P2 = "0x10000 # 2\nf : n ? `ab` * n\n"; P1 = "0x10000 # 1\nf : c ? c - 1\n"; INC = "inc : x ? x + 1\n"      # ふだんの道が断って、書き直しで出る源に、書き直すと意味の変わる呼びを足した物
CASE = [("mk : n ? [n (n + 1)]\ntl : [x ~r] ? r\n\n([* 2,] (tl (mk 3))) ; 7", "!_"),      # 書き開いた括りが三重に重なって、丸ごと渡す `~x` の印と同じ形になっていた
        (P5 + INC + "h : n ? inc\n\n(f (@0x10000)) ((h 1) 3)", "[[5], [5], [4]]"),      # 答えが関数の呼びは、関数のまま返って後ろの 3 を取る(#313 の問3 ウ)
        (P2 + "k : [~xs] b ? b\n\n0x10008 # (||f (@0x10000)||)\nk [1 2] 9", "[2, 9]"),      # 最後でない `[~xs]` は、器の要素を 1 つだけ取る
        ("0x10000 # 3\nf : [~xs] ? xs ^ 2\nbq : y [a] [~q] ? a * 10 + y + ||q||\np : [~r] ? (bq r r 5) + 1\n\n(f (@0x10000)) (p (@0x10000) 5)", "[[3], [3], [57]]"),      # 書いた並び `(@0x10000) 5` を受けた r は、書き開いても長さの見える器(番地を呼ぶ答えではない)
        (P5 + "c : a b ? a\nw : n ? `abc`\n\n(f (@0x10000)) (c (w 1))", "[[5], [5]]"), (P5 + "ad : a b ? a * 10 + b\nw : n ? [n 7]\n\n(f (@0x10000)) (ad (w 1))", "[[5], [5]]"),      # 関数の答えの器は、口 2 つ以上へ配れない(R143)
        (P1 + "add : a b ? a + b\n\n((@0x10000) (f \\b) (add 5)) 9", "`1a9`"), (P1 + INC + "\n((@0x10000) (f \\b) (inc (3 < 2))) 9", "`1a9`"), (P1 + "\n((@0x10000) (f \\b)) 9", "`1a9`")]      # 口の開いた関数の残る並びは、括りを開くと後ろの項を取る
REWRITE = {"NEST_INLINE": lambda n: A.inline_nest_ret(n) is not n, "STR_FLAT": lambda n: A.str_flat_(n) is not None, "STACK_LIST": lambda n: A.stack_list_(n) is not None,
           "STR_LIFT": lambda n: A.str_lift_(n) is not None, "SPREAD_INLINE": lambda n: A.spread_inline_(n) is not None, "STRUCT_SPLIT": lambda n: A.struct_split_(n) is not None}
SKIP = {"casesP1:sq6", "casesP1:vd18", "casesP1:yc13"}      # 最後の行の印字だけの違い(構造体・値の定義の行・Int と Float の行が並ぶ器)
def recorded():
    S.STRICT_GATES = True; seen = set(); out = []
    for f in sorted(glob.glob(os.path.join(HERE, "tests", "cases*.txt"))):
        for line in open(f, encoding="utf-8"):
            if "§" not in line: continue
            k, src = line.rstrip("\n").split("§", 1); src = src.replace("⏎", "\n").replace("⇥", "\t"); name = "%s:%s" % (os.path.basename(f)[:-4], k)
            if src in seen or name in SKIP: continue
            seen.add(src)
            try: nodes = S.parse_source(src + "\n")
            except BaseException: continue
            out += [(fl, src) for fl, g in REWRITE.items() if g(nodes)]
    return out
def slots(seed):
    S.STRICT_GATES = True; out = []
    for p in itertools.chain(T.table(2, 700, seed), T.named(700, seed), T.extra(400, seed), T.vain(300, seed, False), T.rand(700, seed), T.rand(700, seed + 1, True)):
        src = (p if isinstance(p, str) else p[1]).rstrip("\n"); nodes = S.parse_source(src + "\n"); out += [(fl, src) for fl, g in REWRITE.items() if g(nodes)]
    return out
def same(v): return re.sub(r"^`(.)`$", r"\\\1", re.sub(r"^\[([^,\[\]]*)\]$", r"\1", T.norm(v)))      # 長さ 1 の器・文字列の印字の違い
MAIN, DEEP = A.main, [None]
def forced(argv, *a, **k):
    """DEEP の旗を立てて出す(中の出し直しは、そのまま)"""
    fl, DEEP[0] = DEEP[0], None
    if fl is None: return MAIN(argv, *a, **k)
    getattr(A, fl)[0] = True
    try: return MAIN(argv, *a, **k)
    finally: getattr(A, fl)[0] = False
A.main = forced
def comp(src, fl):
    DEEP[0] = fl
    try: return T.comp(src + "\n")
    except RuntimeError as e:
        if "エミュレータに無い命令" in str(e): return "断り 試験のエミュレータに無い命令"
        raise
def go(p):
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()      # 働き手ごとに別のフォルダ
    fl, src, *want = p; w = T.interp(src + "\n"); c = comp(src, fl); no = c == "罠" or c.startswith(("断り", "sign: stopped"))
    ok = no or w.startswith("断り") or same(w) == same(c)
    if not ok and fl: ok = same(comp(src, None)) == same(c)      # 旗を立てなくても同じ違い(印字だけの違いなど)
    return fl, src, w, c, ok and (not want or want[0] is None or same(w) == same(want[0])), no
if __name__ == "__main__":
    what = sys.argv[1:] or ["例", "記", "乱"]; bad = 0
    with mp.Pool(min(3, os.cpu_count() or 1), maxtasksperchild=60) as pool:
        for k in what:
            jobs = [(None, s, w) for s, w in CASE] + [(fl, s, w) for s, w in CASE for fl in ("NEST_INLINE", "STR_FLAT")] if k == "例" else recorded() if k == "記" else slots(5); res = pool.map(go, jobs, chunksize=8)
            ng = [r for r in res if not r[4]]; bad += len(ng); no = sum(r[5] for r in res)
            for fl, s, w, c, _, _ in ng: print("NG  %s インタープリタ %r / 機械語 %r\n    %s" % (fl or "ふだん", w, c[:200], s.replace("\n", "\n    ")))
            print("%s: %d 件、違い %d、断る・止まる %d%s" % (k, len(res), len(ng), no, "" if k == "例" else "(" + "、".join("%s %d" % (f, sum(r[0] == f for r in res)) for f in REWRITE) + ")"))
    print("全部 ok" if not bad else "NG(%d)" % bad); sys.exit(bad > 0)
