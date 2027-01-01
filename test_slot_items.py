#!/usr/bin/env python3
"""口へ渡す物の形: 既定値の口のある関数へ渡す器・消えうる物、`,` の積を実引数や計算の項に置いた形、条件や計算に置いた器の比べ。値はメモリから読むので、コンパイラは前もって解けない。
- 既定値の口に来た器は丸ごと入り、`!_` は席を取って既定値になる(R107)。値の口に来た器は要素が前から口へ入り(R142)、`!_` は消える(V3)
- 積は、`!_` の辺が消えて 1 つだけ残れば、その物(V4)。2 つ以上残って器の辺があれば、どの辺も器で、口には丸ごと入る(`g (5 , vk)` は `(g [5]) vk` で、vk)
- 器どうしの `==`・`!==` は、長さと要素を比べる。`=`・`<` などは、いつも `!_`
- 例: 確かめた答え(コンパイラは `--intmin` でも)
- 既(既定値の口)・積(実引数に置いた積)・項(計算の項に置いた積)・比(器の比べ)の表: 処理系(--strict)とコンパイラ(emu_cpu)の印字が同じか。コンパイラが断るのは数えるだけ
使い方: python3 test_slot_items.py [例|既|積|項|比] [件数] [種]"""
import random, re, signal, sys
import test_slots as T
from test_rest_row import comp_min
def dfl(n, ps, body): return "%s :\n%s\t? %s\n\n" % (n, "".join("\t\t%s\n" % p for p in ps), body)      # 仮引数のブロックで書く関数(`b : 3` は既定値)
H = {"vk": "vk : 1 2\n", "vs": "vs : 4 5 6\n", "f": "f : v ? v > 6 & v\n", "g": "g : v ? v + 1\n", "tw": "tw : n ? n (n + 1)\n", "tl": "tl : [a ~r] ? r\n", "ev": "ev : n ?\n\tn > 5 : n (n + 1)\n\n", "db": "db : [~v] ? v\n", "sm": "sm : [~xs] ? [+] xs\n", "hh": "hh : [a ~r] ? (g a) r\n",
     "add": "add : a b ? a * 10 + b\n", "kb": "kb : a b ? b\n", "ki": "ki : a ? a\n", "fd": dfl("fd", ["a", "b : 3"], "a * 10 + b"), "ft": dfl("ft", ["x", "p : 3", "q : 4"], "x * 100 + p * 10 + q"), "fb": dfl("fb", ["a", "b : 3"], "a b"), "fl": dfl("fl", ["a", "b : 3"], "||b|| + a"),
     "fc": dfl("fc", ["a", "b", "c : 7"], "a * 100 + b * 10 + c"), "fe": dfl("fe", ["a", "b : a"], "a * 10 + b"), "fv": dfl("fv", ["a", "b : vs"], "a b")}
def src(e, v, out=False):
    """式 e の x に v を渡す源。out: 関数の中でなく、いちばん外の式に書く。`:` のある e は枝の行"""
    ws = set(re.findall(r"[a-z]+", e)); ws |= {"vs"} if "fv" in ws else {"g"} if "hh" in ws else set(); ds = "0x10000 # %d\n" % v + "".join(H[z] for z in H if z in ws)
    return ds + (re.sub(r"\bx\b", "(@0x10000)", e) if out else "u : x ?\n\t%s\n\t0\n\nu (@0x10000)" % e if " : " in e else "u : x ? %s\nu (@0x10000)" % e)
CASES = [(src(e, v, o), w) for e, v, w, o in [
    # 既定値の口に来た器は丸ごと入る。空・`!_` なら既定値
    ("fd x (ev x)", 1, "13", 0), ("fd x (ev x)", 1, "13", 1), ("fd x (ev x)", 6, "!_", 0), ("fb x (ev x)", 6, "[6, 6, 7]", 0), ("fb 3 (ev x)", 1, "[3, 3]", 0), ("fd 3 ([> 9,] vs)", 1, "33", 0), ("fl x ([> 9,] vs)", 1, "2", 1), ("ft 3 (ev x) 7", 1, "337", 0),
    ("fd x (vs ' 2~) 9", 5, "9", 0), ("fd x (tl (tw x)) 9", 5, "9", 0), ("[+] (fd x (tl (tw x)) (vs ' 1~))", 5, "11", 0), ("(fd x vs) + 1", 5, "1", 0), ("g (ft 3 (ev x))", 5, "!_", 0),
    # 消えうる実引数が、既定値の口の 2 つ以上へ
    ("ft x (f x) (f x)", 5, "534", 0), ("ft x (f x) (f x)", 7, "777", 0), ("ft x (ev x) (f x)", 5, "534", 1), ("ft x ([> 9,] vs) (ev x)", 5, "534", 0), ("ft x (x > 5) (f x)", 6, "664", 0), ("fv x ([> 9,] vs)", 5, "[5, 4, 5, 6]", 0),
    # 値の口に来た器の要素が、既定値の口まで埋めた後ろの、消える実引数・余り。既定値の口に来た、要素 1 つの器は、数でなく器
    ("ft (x 7) (3 < 2) 9", 5, "[574, 9]", 0), ("ft vk (f x) 9", 5, "[124, 9]", 1), ("ft vk (f x) 9", 7, "[127, 9]", 0), ("ft (tw x) (f x) 9", 5, "[564, 9]", 0), ("ft (tw x) (f x) 9", 7, "[787, 9]", 1), ("fe (vs ' 2~) (vs ' 2~)", 5, "!_", 0),
    # 点なしの畳みの答えも、外れれば `!_`。累乗は右から畳む
    ("fd 5 ([=] x 4)", 5, "53", 0), ("fd 5 ([/] 8 (x - 5))", 5, "53", 1), ("([^] x 2) + 1", 5, "26", 0), ("[^] 2 (x - 2) 2", 5, "512", 0), ("([;] x (f x)) + 1", 5, "6", 0),
    # 値の口に来た `!_` は消える。長さの見えない器が値の口 2 つ以上へ届けば、並びごと `!_`(R143。既定値の口で止まる)
    ("(fc (3 < 2) (tw x)) + 1", 6, "1", 0), ("fc (vs ' x) (tw x)", 6, "!_", 0), ("(fb (f x)) + 1", 1, "1", 0), ("10 - (fv (f x))", 1, "10", 1), ("[* 2,] (6 / (x - 5))", 6, "[12]", 0),
    # 実引数に置いた積: 1 つだけ残れば、その物
    ("ft x 5 ((vk % x) , 5)", 7, "755", 0), ("ft x ((vk % x) , 5)", 7, "754", 0), ("add x ((vk % x) , 5)", 7, "75", 1), ("fd (vs , (3 < 2))", 5, "[45, 6]", 0), ("sm (((g x) - (tl (tw x))) , vk)", 6, "3", 0), ("(fd ((vs ' 1~) , ((tl (tl (tw x))) - (tw x)))) | 7", 1, "56", 0),
    ("g (db (x , (x ^ (f x))))", 5, "[6, 5]", 0), ("g (db (x , (x / (f x))))", 7, "[8, 1]", 1), ("(ft ((vs ' 2~) , ((tw x) + (vs ' 1~)))) ' 0", 1, "634", 0), ("(fd 5 ((g x) , (tl (tl (tw x))))) + 1", 6, "58", 0), ("fd 5 ((g x) , (ev x))", 6, "!_", 0), ("(fd x (vs , (g x))) + 1", 6, "1", 0),
    # 計算の項に置いた積・呼び。要素 1 つの器を渡した呼びは、余りが出ない
    ("((g x) , (ev x)) + 1", 1, "3", 0), ("((g x) , (ev x)) + 1", 6, "!_", 0), ("10 - (((g x) & x) , (ev x))", 1, "9", 0), ("((tl (tl (tw x))) , ((f x) ^ x)) + 1", 7, "823544", 0), ("(add x (vs ' 2~)) + 1", 5, "57", 0), ("(add (vs ' 2~) x) + 1", 5, "66", 1),
    # 積の辺が関数でありうる物 1 つだけ残れば、その物(口が開けば、後ろの項を取る)。器と器の計算の辺は消える
    ("g ((g (x > 5)) , (3 < 2)) 7", 5, "9", 0), ("g ((g (x > 5)) , (3 < 2)) 7", 6, "[8, 7]", 1), ("add (((vs ' 1~) & (vs ' 2~)) , (vs ^ (vs ' 1~))) x", 5, "65", 0),
    # 繰り返しの回数が 0 以下なら空の器。条件がいつも `!_` の枝は通らない
    ("g ((x x) * (x - 6))", 5, "!_", 0), ("add 1 ((x x) * (x - 5))", 7, "[17, 7, 7, 7]", 0), ("(x 7 x) + 1 : 5 , (2 7)", 5, "0", 0),
    # 必ずある器の繰り返し `vs * 2` は器で、読んで `!_` になった項は並びから消える
    ("kb (vs * 2) (f x)", 1, "[5, 6, 4, 5, 6]", 0), ("9 , ([- 3] (tw x) 5)", 5, "[9, 5]", 0),
    # 器の比べ
    ("(tw x) == (tw x) : 1", 6, "1", 0), ("(ev x) == (tw x) : 1", 6, "1", 0), ("(ev x) == (tw x) : 1", 5, "0", 0), ("(tw x) !== (tw x) : 1", 6, "0", 0), ("(tw x) !== vk : 1", 6, "1", 0), ("(tw x) == vk : 1", 1, "1", 0),
    ("((tw x) == (tw x)) + 1", 6, "!_", 0), ("((ev x) == (ev x)) + 1", 5, "1", 0), ("10 - ((x < 5) , ((ev x) == (ev x)))", 6, "!_", 0)]] + [(H["vk"] + H["ft"] + "u : x ? ft vk vk ((x > 5) , (3 < 2))\nu 3", "!_"), ("0x10000 # 5\nw : (6 , (@0x10000)) == 5\nw + 1", "1"),
    ("0x10000 # 7\n" + H["f"] + H["g"] + H["add"] + "u : x ? add (x = 3) (6 / (x - 3)) (add 1 (f x)) (g (g x))\nu (@0x10000)", "[27, 9]")]      # 字面で呼ぶ関数を前もって解く時も、余りの `!_` に既定値を置かない
DEEP = [("g", "x", "29"), ("add 1", "x", "245"), ("fd 1", "x", "245"), ("g", "((3 < 2) , x)", "29"), ("g", "(x , (f x))", "29"), ("g", "(f x)", "!_")]      # 24 重の呼び `(g (g … x))`: 見立てを覚えないと、組み立てが、深さに対して倍々に遅くなる
def deep(f, e, n=24):
    for _ in range(n): e = "(%s %s)" % (f, e)
    return e
R, V = random.Random, (1, 5, 6, 7)
AD = ["x", "3", "(f x)", "(ev x)", "(ev x)", "(tl (tw x))", "(tl (tl (tw x)))", "vs", "(vs ' 1~)", "(vs ' 9~)", "([> 5,] vs)", "([> 9,] vs)", "(tw x)", "(x > 5)", "(x 7)", "(g x)", "(vs ' x)", "(6 / (x - 5))", "((f x) + 1)", "((ev x) | 2)", "(vs * x)", "((tw x) * (f x))", "(g (f x))", "(add 4 (x > 5))", "([=] x 5)", "([^] x 2)", "(vs * (x - 5))"]
UD = ["%s", "%s", "%s", "(%s) + 1", "||%s||", "1 (%s) 9", "(%s) | 7", "[+] (%s)", "g (%s)", "(%s) ' 0", "2 , (%s)", "sm (%s)", "(%s) = 5", "[* 2,] (%s)"]
def defaults(r):
    fn, n = r.choice([("fd", 2), ("ft", 3), ("fb", 2), ("fl", 2), ("fc", 3), ("fe", 2), ("fv", 2)]); k = r.choice([n, n, n, n - 1, n - 1, n + 1]); return r.choice(UD) % " ".join([fn] + [r.choice(AD) for _ in range(max(1, k))])
AP = ["x", "5", "vk", "vs", "(vs * (x - 5))", "((g (x > 5)) , (3 < 2))", "(ev x)", "(tl (tw x))", "(x > 5)", "(f x)", "(vs ' x~)", "(vs ' 1~)", "(tw x)", "(vs ' 2~)", "(g x)", "(tl (tl (tw x)))", "(vs * 2)"]
def comma(r):
    def side(): return "(%s %s %s)" % (r.choice(AP), r.choice(["+", "-", "*", "/", "%", "^", "|", "&", ";", "<", "==", "="]), r.choice(AP)) if r.random() < .65 else r.choice(AP)
    return "(%s)" % " , ".join(side() for _ in range(r.choice([2, 2, 2, 3])))
def args(r):
    fn, n = r.choice([("g", 1), ("add", 2), ("ft", 3), ("fd", 2), ("fd", 1), ("ft", 1), ("ft", 2), ("sm", 1), ("hh", 1), ("kb", 2), ("db", 1), ("tl", 1), ("add", 1)]); at = r.randrange(n)
    return r.choice(["%s", "%s", "(%s) + 1", "||%s||", "1 (%s) 9", "(%s) | 7", "[+] (%s)", "g (%s)", "(%s) ' 0", "2 , (%s)"]) % " ".join([fn] + [comma(r) if j == at else r.choice(["x", "5", "(f x)", "3"]) for j in range(n)])
def terms(r): return r.choice(["%s + 1", "10 - %s", "%s * 2", "||%s||", "%s | 7", "%s = 5", "%s ' 0", "%s", "1 %s 9", "[+] %s", "[* 2,] %s", "2 , %s", "-%s", "%s < 9", "3 * %s"]) % comma(r)
def compares(r): return r.choice(["%s : 1", "(%s) + 1", "(%s) & 3"]) % " ".join(r.choice(z) for z in (AC, ["==", "!==", "=", "!=", "<", "<=", ">", ">="], AC))
AC = ["x", "7", "vk", "(tw x)", "(ev x)", "(tl (tw x))", "(vs ' 2~)", "(f x)", "(tl (tl (tw x)))", "([> 5,] vs)", "([* 1,] vk)"]
def surplus(r):
    """口より多い実引数に、1 段上げた器 `~l` の混ざる呼び。余りは組のまま残る(`kb vs 7 (~vs)` は [5 6] [7] [4 5 6])"""
    as_ = [r.choice(AS) for _ in range(r.choice([1, 2, 2]))]; as_.insert(r.randint(0, len(as_)), r.choice(["(~(5 9 8))", "(~vs)", "(~vs)"])); return " ".join([r.choice(["kb", "add", "ki"])] + as_)
AS = ["vs", "vs", "7", "x", "(5 9 8)", "(6 4 2)", "(~vs)"]
TABLES = {"既": (defaults, .8, "既定値の口のある関数へ渡す物"), "積": (args, .85, "実引数に置いた積"), "項": (terms, .75, "計算の項に置いた積"), "比": (compares, .2, "器の比べ"), "余": (surplus, .3, "1 段上げた器と並べた余り")}
def table(w, k, seed):
    r = R("%s%d" % (w, seed))
    for i in range(k): e, v = TABLES[w][0](r), r.choice(V); out = i % 4 == 0 and " : " not in e or w == "余" and i % 4 < 3; yield "%s%d_%d %s %d%s" % (w, seed, i, e, v, " 外" * out), src(e, v, out)
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", *TABLES]; k, seed = ([int(a) for a in argv if a.isdigit()] + [300, 3][len([a for a in argv if a.isdigit()]):])[:2]; bad = 0
    if "例" in what:
        for s, want in CASES + [(src(deep(f, e), 5), w) for f, e, w in DEEP]:
            if hasattr(signal, "SIGALRM"): signal.alarm(60)
            try: w, c, m = T.interp(s + "\n"), T.comp(s + "\n"), comp_min(s + "\n")
            except T.TO: w = c = m = "時間切れ"
            finally:
                if hasattr(signal, "SIGALRM"): signal.alarm(0)
            if any(T.norm(z) != T.norm(want) for z in (w, c, m)): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s / --intmin %s\n%s" % (want, w, c, m, s))
        print("例: %d 件(と、24 重の呼び %d 件)" % (len(CASES), len(DEEP)))
    for w in TABLES:
        if w in what: bad += T.both(table(w, k, seed), TABLES[w][1] * k, TABLES[w][2])
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
