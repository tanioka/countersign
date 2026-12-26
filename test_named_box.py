#!/usr/bin/env python3
"""計算で決まる値の定義(`w : mk 2` のように、関数の答えの器か数)を、関数の中や最上位から使う形。
コンパイラは前、器の名前の種類を数と見て本体を解き(`u : x ? sum w` の sum を、数を受けて返す関数に畳む)、名前を右辺に置き換えるのはその後だった。
`sum w` は [2, 3]、`[a b] ? b` に渡すと `!_` になっていた。
- 例: 確かめた答え
- 表: 名前 × 使い方 × 置き場。処理系(--strict)とコンパイラ(emu_cpu)の印字が同じか。コンパイラが断るのは数えるだけ
使い方: python3 test_named_box.py [例|表] [件数] [種]"""
import random, re, sys
import test_slots as T
D = {"mk": "mk : n ? n , (n + 1)\n", "m3": "m3 : n ? n (n + 1) (n * 2)\n", "tl": "tl : [a ~r] ? r\n", "hd": "hd : [a ~r] ? a\n", "sm": "sm : [~xs] ? [+] xs\n", "ln": "ln : [~xs] ? ||xs||\n", "sec": "sec : [a b] ? b\n",
     "add": "add : a b ? a * 10 + b\n", "h3": "h3 : a b c ? a * 100 + b * 10 + c\n", "g": "g : v ? v + 1\n", "db": "db : v ? [* 2,] v\n", "ar": "ar : a [~xs] ? a + ||xs||\n", "bc": "bc : a [b c] ? a * 100 + b * 10 + c\n",
     "f1": "f1 :\n\t\tx\n\t\tp : 3\n\t? x * 10 + p\n\n", "ev": "ev : n ?\n\tn > 5 : n (n + 1)\n\n", "at": "at : v i ? v ' i\n", "rs": "rs : [a ~r] n ?\n\tn > 0 : rs r (n - 1)\n\ta\n\n",
     "vs": "vs : 4 5 6\n", "a1": "a1 : mk 2\n", "a2": "a2 : m3 1\n", "a3": "a3 : tl vs\n", "a4": "a4 : tl a2\n", "a5": "a5 : mk (add 1 2)\n", "a6": "a6 : (mk 2) (mk 5)\n", "a7": "a7 : (mk 2) , (mk 5)\n", "a8": "a8 : vs ' 1~\n", "a9": "a9 : ev 7\n", "b1": "b1 : ev 3\n",
     "b2": "b2 : a1\n", "b3": "b3 : db vs\n", "b4": "b4 : (mk 2) , (3 < 2)\n", "b5": "b5 : tl (mk 2)\n", "n1": "n1 : add 2 3\n", "n2": "n2 : sm vs\n", "n3": "n3 : a1 ' 0\n", "n4": "n4 : hd a2\n", "n5": "n5 : g (3 < 2)\n",
     "pr": "pr : v ? v v\n", "fa": "fa :\n\t\tx\n\t\ty\n\t\tp : 2\n\t? x * 100 + y * 10 + p\n\n", "vk": "vk : 2 3\n"}
BOX = ["a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "a9", "b2", "b3", "b4", "b5"]; NUM = ["n1", "n2", "n3", "n4", "n5"]
USE = ["sm B", "tl B", "hd B", "ln B", "sec B", "||B||", "B ' 0", "B ' 1", "B ' -1", "B ' 1~", "B ' x", "[+] B", "[* 2,] B", "db B", "1 B 2", "B , 5", "B , C", "B C", "add B", "add B 5", "add x (sm B)", "h3 B 5", "h3 5 B", "ar x B", "ar 1 2 B", "bc x B", "f1 B",
       "g (sm B)", "(sm B) + x", "x + (B ' 0)", "(x > 5) | B", "(x > 1) & B", "B | 5", "sm (1 B)", "tl (B , 5)", "tl (B 5)", "mk (sm B)", "at B 1", "rs B 1", "B == C", "B = C", "sm (tl B)", "sm (db B)", "hd (tl B)", "add B~", "sm B~", "(B , 1) ' 0", "B", "sm N", "N + x", "add N x", "mk N", "N B", "B N",
       "sm (B N)", "||N||", "N ' 0", "(N > 3) & B", "sm (B , N)", "add (hd B) N", "g N", "ln N", "N | B"]
PUT = ["%s", "%s", "%s", "(%s) + 1", "1 (%s) 9", "||%s||", "(%s) | 7", "(%s) , 8", "g (%s)", "sm (%s)", "(%s) ' 0", "tl (%s)"]
def table(k, seed):
    r = random.Random(seed); c = r.choice
    for i in range(k):
        b, b2, n, use = c(BOX), c(BOX), c(NUM), c(USE); z = r.random(); x = c([1, 2, 7])
        if b == "b5" and ("db" in use or "2,]" in use): b = "a1"      # 長さ 1 の器の写像 `[* 2,] [3]` の印字は、まだ [6] でなく 6
        e = c(PUT) % re.sub(r"\b[BCN]\b", lambda m: {"B": b, "C": b2, "N": n}[m[0]], use)
        if z < .5: s = "u : x ? %s\nu %d" % (e, x)
        elif z < .62: s = "u : x ?\n\tx > %d : %s\n\t%s\n\nu %d" % (c([0, 3]), e, c(["0", b2, n]), x)
        elif z < .72: s = "u : x ? %s\nu %d\nu %d" % (e, x, c([3, 6]))
        elif z < .8: s = "v : x ? %s\nu : x ? v (x + 1)\nu %d" % (e, x)
        elif z < .9: s = "x : %d\n%s" % (x, e)
        else: s = "x : %d\nw : %s\n%s" % (x, e, c(["w", "sm w", "||w||", "u : z ? sm w\nu 1", "u : z ? z w\nu 1", "w ' 0"]))
        yield "名前の器%d_%d" % (seed, i), defs(s)
def defs(s):
    """s が(定義を通しても)使う名前の定義を、前に付ける"""
    used, todo = set(), set(re.findall(r"[a-z][a-z0-9]*", s))
    while todo:
        q = todo.pop()
        if q in D and q not in used: used.add(q); todo |= set(re.findall(r"[a-z][a-z0-9]*", D[q]))
    return "".join(D[q] for q in D if q in used) + s
CASES = [(defs(s), w) for s, w in [
    # 名前を関数の中で、括りの口・畳み・枝の条件に使う
    ("u : x ? sm a1\nu 1", "5"), ("u : x ? sec a1\nu 1", "3"), ("u : x ? tl a1\nu 1", "[3]"), ("u : x ? x + (sec a1)\nu 1", "4"), ("u : x ? (tl a1) + 1\nu 1", "__"), ("u : x ? ||sm (tl a1)||\nu 1", "1"),
    ("u : x ?\n\t||a1|| > 1 : x + 10\n\tx\n\nu 1", "11"), ("u : x ?\n\t(a1 ' 1) = 3 : 7\n\tx\n\nu 1", "7"), ("u : x ?\n\tx > 0 : a4\n\ta2\n\nu 2", "[2, 2]"), ("u : x ?\n\tx > 0 : 1 (sm a4) 9\n\ta2\n\nu 2", "[1, 4, 9]"), ("u : x ? a4 n4\nu 2", "[2, 2, 1]"),
    # 長さの見えない器(R143)かは、書いたままの右辺で決まる: 関数の答えは畳んで字面になっても見えず、書いた積・切り出しは辺が 1 つに減っても見える
    ("u : x ? add b3 5\nu 2", "__"), ("add b3 5", "__"), ("u : x ? add b4\nu 2", "23"), ("add b4", "23"), ("u : x ? h3 b4 5\nu 2", "235"), ("u : x ? add a8\nu 2", "56"), ("||add a8||", "1"), ("||h3 5 a8||", "1"),
    ("u : x ? add ((mk 2) , (3 < 2))\nu 1", "23"), ("u : x ? add ((mk 2) , (add 7)) 5\nu 1", "[23, 5]"), ("u : x ? h3 ((mk 2) , add) 5\nu 1", "235"), ("u : x ? h3 ((3 < 2) , (mk 2)) 5 6\nu 1", "[235, 6]"), ("u : x ? h3 ((mk 2) , (3 < 2))\nu 1", "__"),
    ("u : x ? add ((x > 5) | (mk 2))\nu 1", "23"), ("u : x ? h3 ((mk 2) | 5) 5\nu 1", "235"), ("u : x ? add ((x > 5) ; (mk 2))\nu 1", "23"), ("u : x ? add ((x > 0) & a1)\nu 1", "23"), ("u : x ? h3 5 ((x > 0) & a1)\nu 1", "523"),
    # 既定値の口の手前に値の口が 2 つある関数へ渡した、長さの見えない器
    ("u : x ? fa (mk x) 7\nu 2", "__"), ("w : fa (mk 2) 7\nw", "__"), ("u : x ? 1 (fa (mk x)) 5\nu 2", "1"), ("u : x ? fa ((mk x) , (3 < 2)) 7\nu 2", "237"), ("fa vk 7", "237"),
    # 器の名前が、走らせる時に `!_`: 値の口に来れば消える
    ("u : x ? 1 (add b1 5) 9\nu 7", "[1, 59]"), ("||add b1 5||", "__"), ("u : x ? (pr (ev x)) + 1\nu 1", "1"), ("u : x ? 1 + (pr b1)\nu 1", "1"),
    # 名前の先が文字列・構造体・入れ子・範囲
    ("cat : c ? `ab` c\ns1 : cat `cd`\nu : x ? ln s1\nu 1", "4"), ("rg : n ? [1 ~ n]\nr1 : rg 4\nu : z ? sm r1\nu 1", "10"), ("nst : n ? (n (n + 1)) , (n 5)\nm1 : nst 2\nu : z ? sm (hd m1)\nu 1", "5"), ("pt : a b ? [\n\tx : a\n\ty : b\n]\nq : pt 3 n1\ngy : p ? p ' y\nv : k ? gy q\nv 1", "23")]]
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "表"]; k, seed = ([int(a) for a in argv if a.isdigit()] + [700, 1][len([a for a in argv if a.isdigit()]):])[:2]; bad = 0
    if "例" in what:
        for s, want in CASES:
            w, c = T.interp(s + "\n"), T.comp(s + "\n")
            if T.norm(w) != T.norm(want) or T.norm(c) != T.norm(want): bad += 1; print("NG   答え %s / 処理系 %s / コンパイラ %s\n%s" % (want, w, c, s))
        print("例: %d 件" % len(CASES))
    if "表" in what: bad += T.both(table(k, seed), .5 * k, "名前の器")
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
