#!/usr/bin/env python3
"""長さが走らせる時に決まる器の、残り(余り)を並びに置く形。値はメモリから読むので、コンパイラは前もって解けない。
- 書いた残り `[a ~r] ? (g a) r`・`5 (c ' 1~)`: 残りは空のことがあり、空なら並びから消える(1 つだけ残れば、器でなくその値)
- 値の口だけの関数へ器を渡す `g (ev x)`: 器の要素が前から口へ入り、余りは答えの後ろに積まれる(R142)。要素が足りなければ、口の開いたまま残る
- 例: 確かめた答え(コンパイラは `--intmin` でも)
- 表(書いた残り)・口(値の口へ渡す器): 関数の形 × 渡す物 × 使い方。処理系(--strict)とコンパイラ(emu_cpu)の印字が同じか。コンパイラが断るのは数えるだけ
- 道: 同じ源で、処理系の速い道(純粋な関数を Python の関数にして走らせる道)を切っても、答えが同じか
使い方: python3 test_rest_row.py [例|表|口|道] [件数] [種]"""
import contextlib, io, os, random, re, sys
import test_slots as T
D = {"g": "g : v ? v + 1\n", "f": "f : v ? v > 6 & v\n", "tw": "tw : n ? n (n + 1)\n", "tl": "tl : [a ~r] ? r\n", "ev": "ev : n ?\n\tn > 5 : n (n + 1)\n\n", "sm": "sm : [~xs] ? [+] xs\n", "add": "add : a b ? a * 10 + b\n", "vs": "vs : 4 5 6\n"}
def comp(s, old=T.comp):
    """式が深すぎて読めないと言う断りは、出す側が同じ所を回り続けた誤りなので、違いに数える"""
    g = old(s); return "回り続けた " + g if "深すぎて" in g else g
T.comp = comp
def comp_min(s):
    """`--intmin`(Int の最小値も値として運ぶ)で出して走らせた答え"""
    f, o = os.path.join(T.D, "m.sn"), io.StringIO(); open(f, "w", encoding="utf-8").write(s); T.A.STRICT[0] = T.A.DVS_ASM[0] = T.S.STRICT_GATES = False
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): rc = T.A.main([f, "--no-lint", "--target=linux", "--strict", "--intmin"])
    finally: T.A.INTMIN[0] = T.A.W1MIN[0] = False
    r = T.emu_cpu.run_asm(o.getvalue(), linux=True) if not rc else ("断り",); return r[0] if r[0] in ("trap", "断り") else r[1].strip()
def src(b, e, v, out=False):
    """関数 `h : b` を定義し、式 e の x に v を渡す源。out: いちばん外の式に書く"""
    ws = set(re.findall(r"[a-z]+", b + " " + e)); ds = "0x10000 # %d\n" % v + "".join(D[z] for z in D if z in ws) + "h : %s\n" % b
    return ds + (re.sub(r"\bx\b", "(@0x10000)", e) if out else "u : x ? %s\nu (@0x10000)" % e)
CASES = [(src(b, e, v), w) for b, e, v, w in [
    # 残りの前後に物を置く
    ("[a ~r] ? 5 r", "h (x 7 8)", 6, "[5, 7, 8]"), ("[a ~r] ? r 5", "h (x 7 8)", 6, "[7, 8, 5]"), ("[a ~r] ? (g a) r", "h (x 7 8)", 6, "[7, 7, 8]"), ("[a ~r] ? r a", "h (x 7 8)", 6, "[7, 8, 6]"), ("[~c] ? 5 (c ' 1~)", "h (x 7 8)", 6, "[5, 7, 8]"),
    # 長さが走らせる時に決まる器
    ("[a ~r] ? (g a) r", "h (ev x)", 6, "[7, 7]"), ("[a ~r] ? (g a) r", "h (ev x)", 5, "!_"), ("[a ~r] ? (g a) r", "h (ev x) 9", 6, "[7, 7, 9]"), ("[a ~r] ? (g a) r", "h (ev x) 9", 5, "10"),
    # 残りが空: 1 つだけ残れば、その値
    ("[a ~r] ? 5 r", "h (tl (tw x))", 6, "5"), ("[a ~r] ? 5 r", "(h (tl (tw x))) + 1", 6, "6"), ("[a ~r] ? (g a) r", "(h (tl (tw x))) - 3", 6, "5"), ("[a ~r] ? 5 r", "||h (tl (tw x))||", 6, "1"),
    ("[a ~r] ? 5 r", "(h (tw x)) + 1", 6, "!_"), ("[a ~r] ? 5 r", "1 (h (tl (tw x))) 9", 6, "[1, 5, 9]")]]
B = ["[a ~r] ? 5 r", "[a ~r] ? r 5", "[a ~r] ? a r", "[a ~r] ? r a", "[a ~r] ? (g a) r", "[a ~r] ? r (g a)", "[a ~r] ? (f a) r", "[a ~r] ? r r", "[a ~r] ? 1 r 2", "[a ~r] ? 1 2 r", "[a b ~r] ? b a r", "[a b ~r] ? (a + b) r", "p [a ~r] ? p r", "p [a ~r] ? (add p a) r",
     "[~c] ? 5 (c ' 1~)", "[~c] ? (c ' 1~) (c ' 0)", "[a ~r] ? 5 r~", "[a ~r] ? (tl r) a", "[a ~r] ? a (tl r)", "[a ~r] ? (sm r) r", "[a ~r] ? (a > 5) r", "[a ~r] ?\n\ta > 5 : 5 r\n\tr\n", "[a ~r] ?\n\ta > 5 : r a\n\n"]
B += ["p q ? p q", "p ? p p", "p q ? p (ev q)", "p q ? q p", "p q ? (p + q) p", "p ? ev p", "p q ? tw p", "p ? (f p) p"]      # 器を答える関数。消えうる実引数と余りがあれば、口に入る物がずれる
A = ["x", "(x 7)", "(x 7 8)", "(ev x)", "(tw x)", "(tl (tw x))", "(tl (tl (tw x)))", "vs", "(vs ' 1~)", "(vs ' 2~)", "(f x)", "(tl vs)", "(x , 7)", "((ev x) 9)", "(vs * 2)", "((tw x) * (f x))"]
U = ["%s", "%s", "(%s) + 1", "||%s||", "1 (%s) 9", "5 (%s)", "g (%s)", "(%s) ' 0", "[+] (%s)", "(%s) | 7", "(%s) & 7", "(%s) = 5", "sm (%s)", "tl (%s)", "[* 2,] (%s)", "h (%s)", "(%s) * 2", "||[(%s) 3]||", "(%s) == 5", "1 < (%s) < 9", "-(%s)", "(%s) && 6"]
def table(k, seed):
    r = random.Random(seed)
    for i in range(k):
        b = r.choice(B); c = "h " + " ".join(r.choice(A + ["(f x)", "x", "3"] if b[0] == "p" else A) for _ in range(r.choice([1, 1, 2]) + (b[0] == "p"))); e = r.choice(U) % c; v = r.choice([1, 5, 6, 7])
        yield "残り%d_%d %s / %s %d%s" % (seed, i, b.replace("\n", "⏎"), e, v, " 外" * (i % 3 == 0)), src(b, e, v, i % 3 == 0)
H = {**D, "dd": "dd : a b c ? a * 100 + b * 10 + c\n", "gz": "gz : v ?\n\tv > 5 : v * 2\n\t9\n\n", "ka": "ka : a b ? a\n", "kb": "kb : a b ? b\n", "pq": "pq : p q ? p q\n", "mx": "mx : n ?\n\tn > 5 : n (n + 1)\n\tn\n\n", "gm": "gm : v ?\n\tv > 5 : v (v * 2)\n\tv\n\n", "ba": "ba : [a] y ? a * 10 + y\n", "pr": "pr : p [a ~r] ? (p + a) r\n"}
def call(e, v, out=False):
    """値の口の関数を呼ぶ式 e の x に v を渡す源"""
    ws = set(re.findall(r"[a-z]+", e)); ds = "0x10000 # %d\n" % v + "".join(H[z] for z in H if z in ws)
    return ds + (re.sub(r"\bx\b", "(@0x10000)", e) if out else "u : x ? %s\nu (@0x10000)" % e)
CALLS = [(call(e, v, o), w) for e, v, w, o in [
    # 余りは答えの後ろ。器が空なら、後ろの項が口に入る
    ("g (ev x)", 6, "[7, 7]", 0), ("g (ev x)", 5, "!_", 0), ("g (ev x) 9", 6, "[7, 7, 9]", 0), ("g (ev x) 9", 5, "10", 0), ("add 1 (ev x)", 6, "[16, 7]", 0), ("1 (g (ev x)) 9", 6, "[1, 7, 7, 9]", 0), ("1 (g (ev x)) 9", 5, "[1, 10]", 0),
    ("||g (ev x)||", 6, "2", 0), ("(g (ev x)) + 1", 6, "!_", 0), ("(g (ev x)) + 1", 5, "1", 0), ("(g (tl (tw x))) + 1", 6, "9", 0), ("g (gz (ev 7))", 1, "[15, 8]", 0), ("(gz (x (ev x))) + 1", 1, "10", 0), ("[* 2,] (g (ev x))", 7, "[16, 16]", 0), ("gm (ev x)", 7, "[7, 14, 8]", 0), ("(gm (tl (tw x))) + 1", 4, "6", 0),
    # 器の前の実引数が `!_`: 器の要素がその口に入る
    ("g (f x) vs", 5, "[5, 5, 6]", 0), ("add (f x) 1 vs", 5, "[14, 5, 6]", 0), ("g (ev x) vs", 5, "[5, 5, 6]", 1), ("g (f x) vs", 5, "[5, 5, 6]", 1),
    # 要素が口より少ない: 口の開いたまま残った適用は、演算の項・返る所では `!_`
    ("add ([> 5,] vs)", 1, "!_", 0), ("(add ([> 5,] vs)) + 1", 1, "1", 0), ("(add 1 (ev x)) + 1", 5, "1", 0), ("(add ([> 4,] vs)) + 1", 1, "57", 0), ("1 (dd (x (ev x))) 9", 6, "[1, 667, 9]", 0),
    # 答えが消えて余りが 1 つ: 器の要素なら長さ 1 の器、書いた項ならその値
    ("f (([> 5,] vs) x)", 5, "[5]", 0), ("(f (([> 5,] vs) x)) + 1", 5, "!_", 0), ("f 6 x", 5, "5", 0),
    # 長さの見えない器(関数の答え)を口 2 つ以上へ: 並びごと `!_`(R143)。器でなければ、残りの項で答えが出る
    ("kb (ev x) 3", 7, "!_", 0), ("ka 3 (ev x)", 7, "[3, 8]", 0), ("add ([> 5,] vs) (tw x)", 1, "[61, 2]", 0), ("1 (kb (x 7) (vs ' 2~)) 9", 1, "[1, 9]", 1), ("(kb (x 7) (vs ' 2~)) 9 8", 1, "[9, 8]", 1), ("add (vs ' x~) (ev (x + 1)) 3", 6, "!_", 0),
    # 答えを、計算・畳み・写像の中で使う
    ("(add (f x) vs) * 2", 6, "[45, 6, 45, 6]", 0), ("(add (f x) vs) * 2", 7, "[74, 5, 6, 74, 5, 6]", 0), ("(pq (f x) (x 7)) * 2", 1, "[1, 7, 1, 7]", 0), ("(pq (f x) (vs ' 2~)) + 1", 5, "1", 0), ("[+] (tw (f x) ([> 5,] vs))", 6, "13", 0),
    ("[+] (g (ev x))", 7, "16", 0), ("[+] (g (ev x))", 5, "!_", 0), ("([+] (add 1 (ev x))) + 1", 5, "1", 0), ("([+] ([> 4,] vs)) * 2", 5, "22", 0), ("[* 2,] (add 1 (ev x))", 7, "[34, 16]", 0),
    # 呼びの長さを、項ごとの長さの和で出すのは、数の実引数だけ
    ("||tw vs||", 1, "4", 0), ("||tw vs||", 1, "4", 1), ("||tw x||", 1, "2", 0),
    # 数 1 つに当てた写像の点なしの答えは、長さ 1 の器
    ("[* 2,] x", 5, "[10]", 0), ("[* 2,] (g x)", 5, "[12]", 1), ("([* 2,] x) ' 0", 5, "10", 0)]]
AH = ["x", "3", "(f x)", "(ev x)", "(ev x)", "(ev 7)", "(tl (tw x))", "(tl (x 7 8))", "(tl vs)", "(vs ' 1~)", "(vs ' x~)", "([> 5,] vs)", "([> x,] vs)", "(tw x)", "(tl (ev x))", "((ev x) 9)", "(x (ev x))", "(tl (tl (tw x)))", "vs", "(mx x)", "(vs * x)", "(vs * 2)", "(vs / 2)", "(vs * (x - 5))", "((x x) * (x - 5))"]
UH = ["%s", "%s", "%s", "(%s) + 1", "||%s||", "1 (%s) 9", "5 (%s)", "(%s) 9", "g (%s)", "add 1 (%s)", "(%s) ' 0", "[+] (%s)", "(%s) | 7", "(%s) & 7", "(%s) = 5", "sm (%s)", "tl (%s)", "[* 2,] (%s)", "(%s) * 2", "[(%s) 3]", "ba (%s) 3", "pr 1 (%s)", "pr (%s)", "(%s) == 5", "1 < (%s) < 9", "-(%s)", "(%s) && 6"]
def slots(k, seed):
    r = random.Random(seed)
    for i in range(k):
        e = r.choice(UH) % (r.choice(["g", "f", "add", "dd", "gz", "kb", "tw", "pq", "gm"]) + " " + " ".join(r.choice(AH) for _ in range(r.choice([1, 1, 1, 2, 2, 3])))); v = r.choice([1, 5, 6, 7])
        yield "口%d_%d %s %d%s" % (seed, i, e, v, " 外" * (i % 3 == 0)), call(e, v, i % 3 == 0)
def paths(progs):
    """処理系の速い道を切った答えと比べる(速い道は、対象外の形なら普通の道へ戻る約束)"""
    n = bad = 0; I = T.S; old = I.PURE[0], I.FAST[0]
    try:
        for nm, s in progs:
            r = []
            for on in (True, False): I.PURE[0] = I.FAST[0] = on; [z.clear() for z in (I.PURE_PLANS, I.PURE_TRIES, I.PURE_BODYSTAT)]; r.append(T.interp(s + "\n"))
            n += 1
            if r[0] != r[1]: bad += 1; print("NG   %s: 速い道 %s / 普通の道 %s\n%s" % (nm, r[0], r[1], s))
    finally: I.PURE[0], I.FAST[0] = old
    print("速い道: %d 件" % n); return bad
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "表", "口", "道"]; k, seed = ([int(a) for a in argv if a.isdigit()] + [500, 3][len([a for a in argv if a.isdigit()]):])[:2]; bad = 0
    if "例" in what:
        for s, want in CASES + CALLS:
            w, c, m = T.interp(s + "\n"), T.comp(s + "\n"), comp_min(s + "\n")
            if any(T.norm(z) != T.norm(want) for z in (w, c, m)): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s / --intmin %s\n%s" % (want, w, c, m, s))
        print("例: %d 件" % len(CASES + CALLS))
    if "表" in what: bad += T.both(table(k, seed), .3 * k, "残りの器を置いた並び")
    if "口" in what: bad += T.both(slots(k, seed), .35 * k, "値の口へ渡す、長さが実行で決まる器")
    if "道" in what: bad += paths([*table(3 * k, seed), *slots(3 * k, seed)])
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
