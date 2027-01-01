#!/usr/bin/env python3
"""器と数の計算を入れ子にした形: 器の計算(`vs * ws`・`vs + 1`)は `!_` で、外の計算では単位元として消える(V5)。器の繰り返し・分け(`vs * n`・`vs ^ n`・`vs / n`)は器で、
外の計算では `!_`。どちらになるかが、走らせる時に決まる物が多い(n が正の数か・器が空か)。値はメモリから読むので、コンパイラは前もって解けない。
- 例: 確かめた答え
- 表: 項 24 × 演算子 × 深さ 2 までの式 × 置き場(3 本に 1 本は、いちばん外の式)。処理系(--strict)とコンパイラ(emu_cpu)の印字が同じか。コンパイラが断るのは数えるだけ
使い方: python3 test_box_arith.py [例|表] [件数] [種]"""
import random, re, sys
import test_slots as T
D = {"f": "f : v ?\n\tv > 5 : v\n\n", "g": "g : v ? v + 1\n", "tw": "tw : n ? n (n + 1)\n", "tl": "tl : [a ~r] ? r\n", "vs": "vs : 4 5 6\n", "ws": "ws : 7 8\n", "ev": "ev : n ?\n\tn > 5 : n (n + 1)\n\n",
     "db": "db : [~v] ? v\n", "hd": "hd : [a ~r] ? a\n", "tm": "tm : n ? n (n + 1) 3\n", "add": "add : a b ? a * 10 + b\n"}
def src(e, v, out=False):
    """式 e の x に v を渡す源。out: 関数の中でなく、いちばん外の式に書く(前もって解く段が違う)"""
    ws = set("".join(c if c.isalnum() else " " for c in e).split()); ds = "0x10000 # %d\n" % v + "".join(D[z] for z in D if z in ws)
    return ds + (re.sub(r"\bx\b", "(@0x10000)", e) if out else "u : x ? %s\nu (@0x10000)" % e)
CASES = [(src(e, v), w) for e, v, w in [
    # 器どうしの計算は `!_` で、外では消える
    ("1 + ((0 x) * (tl vs))", 5, "1"), ("1 + ((0 x) * (tl ws))", 5, "1"), ("(vs * ws) + x", 5, "5"), ("x / (vs * (tl vs))", 5, "5"),
    # 鍵が字面でない `vs ' x~` は、切り出しでなく 1 つの要素
    ("((vs ' x~) / 5) + 1", 1, "2"), ("((vs ' x~) / 5) + 1", 3, "6"), ("(vs ' x~) * 2", 1, "10"),
    # n が正の数でなければ、繰り返し・分けは空
    ("(vs ^ (x > 5)) + 1", 1, "1"), ("(vs ^ (x > 5)) + 1", 6, "!_"), ("(vs ^ x) + 1", 0, "1"), ("1 + ((tl ws) / (x > 5))", 1, "1"), ("1 + ((tl (tl ws)) ^ 5)", 1, "6"), ("1 + ((tl (tl ws)) / x)", 1, "2"), ("5 ^ (vs ^ (x > 5))", 1, "5"),
    # n が器なら器どうしの計算で、いつも `!_`。n が `!_` なら、左に置いた繰り返しも消える
    ("(vs ^ (ev x)) + 1", 1, "1"), ("(vs ^ (ev x)) + 1", 6, "1"), ("-(((vs ' 2~) ^ (ev x)) - 1)", 5, "-1"), ("(2 - (ev x)) * ((vs ' 1~) * (tl (tw x)))", 1, "2"), ("((ev x) ^ vs) + x", 1, "1"), ("(((g x) + (6 / (x - 5))) * ((tl ws) ^ (ev x))) < 9", 1, "1"),
    # いつも `!_` の計算と、器(必ずある器の繰り返しも)の計算は `!_`。左の器が消えうる `(ev x) ^ (g x)` は数になりうるので、消さない
    ("((tl (tw x)) * (vs ' x~)) * ((vs ' 1~) / (tl (tw x)))", 1, "!_"), ("(((vs ' 2~) * (vs ' x~)) ^ ((vs ' 2~) * (db vs))) + 1", 1, "1"), ("((tl ws) - 1) - ((ev x) ^ (g x))", 2, "3"), ("((tl ws) - 1) - ((ev x) ^ (g x))", 6, "!_"),
    # 書いた並びの繰り返しの余り: 必ず `!_` なのに「`!_` になりえない」と見て、印のビット列を Int の最小値として出していた
    ("((x 2) * x) % 4", 1, "!_"), ("(((x , 2) * x) % (vs ' 0)) | 7", 1, "7"),
    # 括りの重ね `((…))` は 1 重と同じ
    ("g ((tl ws))", 1, "9"), ("g (((tl ws)))", 1, "9"), ("g ((tw x))", 6, "[7, 7]"), ("add ((x 3))", 6, "63"), ("(((g x))) + ((4))", 6, "11"),
    # 裸の名前の鍵 `vs ' x` は欄の名前(R26)で、器には無い
    ("(tl ws) * (vs ' x)", 1, "!_"), ("(tl ws) + (vs ' x)", 1, "!_"), ("(vs ' x) + 1", 1, "1")]]
CASES += [(src(e, v, True), w) for e, v, w in [("(vs * (f x)) * 3", 2, "3"), ("(vs * (f x)) * 1", 6, "[%s]" % ", ".join(["4", "5", "6"] * 6)), ("((tl ws) * (f x)) * (g x)", 2, "3"), ("(vs ^ (ev x)) + 1", 2, "1")]]
# 名前を付けた分け・繰り返し(値の定義)を、いちばん外の計算に使う
CASES += [("0x10000 # %d\n" % v + "".join(D[z] for z in D if z in ("vs", "f")) + "w : %s\n%s" % (d.replace("x", "(@0x10000)"), e), a) for d, e, v, a in [
    ("vs / (x - 5)", "w + 1", 5, "1"), ("vs / (x - 5)", "10 - w", 5, "10"), ("vs / (x - 5)", "(w + 1) * 3", 5, "3"), ("vs ^ (f x)", "w + 1", 2, "1"), ("vs ^ (f x)", "w + 1", 6, "!_"), ("vs ^ (3 < 2)", "w + 1", 5, "1"), ("vs / (2 ; 5)", "w + 1", 5, "1"), ("vs / 9", "w * 2", 5, "[4, 5, 6, 4, 5, 6]")]]
A = ["1", "x", "2", "(0 x)", "(x x)", "(tw x)", "(tl vs)", "(tl (tw x))", "vs", "(vs ' 1~)", "(vs ' 2~)", "(vs ' x~)", "(ev x)", "(f x)", "(x > 5)", "(g x)", "(vs ' 0)", "(db vs)", "(hd vs)", "(tl ws)", "(tl (tm x))", "(vs ' x)", "(6 / (x - 5))", "(x , 2)"]
OP = ["+", "-", "*", "/", "%", "^", "*", "+"]
PUT = ["%s", "%s", "(%s) | 7", "||%s||", "g (%s)", "(%s) & 4", "(%s) < 9", "1 (%s) 9", "[+ 1] (%s)", "-(%s)"]
def expr(r, d): return r.choice(A) if d == 0 or r.random() < .25 else "(%s %s %s)" % (expr(r, d - 1), r.choice(OP), expr(r, d - 1))
def table(k, seed):
    r = random.Random(seed)
    for i in range(k): e = r.choice(PUT) % expr(r, 2); v = r.choice([1, 2, 5, 6]); yield "計算%d_%d %s %d%s" % (seed, i, e, v, " 外" * (i % 3 == 0)), src(e, v, i % 3 == 0)
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "表"]; k, seed = ([int(a) for a in argv if a.isdigit()] + [700, 3][len([a for a in argv if a.isdigit()]):])[:2]; bad = 0
    if "例" in what:
        for s, want in CASES:
            w, c = T.interp(s + "\n"), T.comp(s + "\n")
            if T.norm(w) != T.norm(want) or T.norm(c) != T.norm(want): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, s))
        print("例: %d 件" % len(CASES))
    if "表" in what: bad += T.both(table(k, seed), .25 * k, "器の計算")
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
