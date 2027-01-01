#!/usr/bin/env python3
"""口へ渡す物の形(2): 撒いた流れ `xs~`、1 段上げた器 `~x`、写像の点なし `[> 5,] x`、空の器。値はメモリから読むので、コンパイラは前もって解けない。
- 並びに直に書いた `xs~` だけが流れ(R51)。残りの口が 1 つなら前から口へ、2 つなら左からの畳み込み。並びの括りは撒く印を閉じる(法則16)。空の流れは、着いた口で計算の `!_` と同じ(R112)
- 既定値の口は、器なら長さ 1 でも丸ごと受ける(R107): `fd 5 ([> 5,] x)` の口に来るのは、数でなく器 `[x]`
- 最後でない括りの口は、`!_` にも空の器にも席を取らせる(R122)。値の口では、どちらも消える(R83)
- 長さの見えない器(関数の答え。余りを積む呼び `add xs~ 7` も)が決まった口 2 つ以上へ届けば、書いた項ごと `!_`(R143)。空の器は `!_` なので当たらない
- 例: 確かめた答え。処理系は、いちばん外の式・関数の本体・並びの項の 3 か所で同じ。コンパイラも同じ
- 断: コンパイラがまだ出せない形。断るか、走らせて止まるか、同じ答えのどれか(違う値を出さない)
- 表: 上の形を混ぜた乱数の式で、処理系(--strict)とコンパイラ(emu_cpu)の印字が同じか。コンパイラが断るのは数えるだけ
使い方: python3 test_flow_items.py [例|断|表] [件数] [種]"""
import random, re, signal, sys
import test_slots as T
def dfl(n, ps, body): return "%s :\n%s\t? %s\n\n" % (n, "".join("\t\t%s\n" % p for p in ps), body)      # 仮引数のブロックで書く関数(`b : 3` は既定値)
H = {"vk": "vk : 1 2\n", "vs": "vs : 4 5 6\n", "f": "f : v ? v > 6 & v\n", "g": "g : v ? v + 1\n", "tw": "tw : n ? n (n + 1)\n", "tl": "tl : [a ~r] ? r\n", "ev": "ev : n ?\n\tn > 5 : n (n + 1)\n\n", "db": "db : [~v] ? v\n", "sm": "sm : [~xs] ? [+] xs\n",
     "mp": "mp : v ? [* 2,] v\n", "sl": "sl : v ? [> 5,] v\n", "lf": "lf : v ? ~v\n", "h": "h : [a ~r] ? (a + 1) r\n", "add": "add : a b ? a * 10 + b\n", "kb": "kb : a b ? b\n", "ff": "ff : a b c ? a * 100 + b * 10 + c\n", "ba": "ba : [a] y ? a * 10 + y\n",
     "ab": "ab : [a b] y ? a * 100 + b * 10 + y\n", "ca": "ca : x [~r] ? x + ||r||\n", "fd": dfl("fd", ["a", "b : 3"], "a * 10 + b"), "fb": dfl("fb", ["a", "b : 3"], "a b"), "ft": dfl("ft", ["a", "b : 3", "c : 4"], "a * 100 + b * 10 + c"),
     "fn": dfl("fn", ["a", "b : 3"], "(||b||) * 10 + a"), "fo": dfl("fo", ["a", "b : a + 1"], "a * 10 + b"), "fx": dfl("fx", ["a", "b : 3"], "b")}
def src(e, v, form="%s"):
    """式 e の x に v を渡す源。form が空なら、関数の中でなく、いちばん外の式に書く"""
    ws = set(re.findall(r"[a-z]+", e)); ds = "0x10000 # %d\n" % v + "".join(H[z] for z in H if z in ws)
    return ds + ("u : x ? %s\nu (@0x10000)" % (form % e) if form else re.sub(r"\bx\b", "(@0x10000)", e))
CASES = [
    # 撒いた物を並べた器が、空になる・1 つだけ残る
    ("1 (g ((ev x)~ (f x))) 9", {3: "[1, 10]", 7: "[1, 8, 8, 7, 9]"}), ("g ((tl (tw x))~ (f x))", {3: "5", 7: "[9, 7]"}), ("add ((ev x)~ vk~) 7", {3: "[12, 7]", 7: "[78, 1, 2, 7]"}), ("g ((~x)~ (f x))", {3: "4", 7: "[8, 7]"}),
    # 括りが撒く印を閉じる: 1 つだけ残った `vs~` も、流れでなく器
    ("add (vs~ (f x)) 7", {3: "[45, 6, 7]", 7: "[45, 6, 7, 7]"}),
    # 数 1 つに当てた写像・1 段上げた数は、長さ 1 の器。既定値の口には丸ごと入る。空なら既定値
    ("fd 5 ([> 5,] x)", {3: "53", 7: "!_"}), ("fd 5 ([* 2,] x)", {3: "!_"}), ("fd 5 (~x)", {3: "!_"}), ("fd 5 (~(f x))", {3: "53", 7: "!_"}), ("ft 5 ([> 5,] x) (f x)", {3: "534", 7: "7"}), ("fb 5 ([* 2,] x)", {3: "[5, 6]"}), ("1 (fd 5 (sl x)) 9", {3: "[1, 53, 9]", 7: "[1, 9]"}),
    # 1 段上げた器 `~vs` は 1 つの項: 値の口には器のまま入る。同じ関数を数でも呼ぶ
    ("ft (~vs)", {3: "4"}), ("fx (~vs)", {3: "3"}), ("ft (~vk) 5~", {3: "5"}), ("ca (~(ev x)) vs", {3: "6", 7: "!_"}), ("1 (ca (~vs) vs) (ca vs)", {3: "[1, 6]"}), ("kb (~(ev x)) 5", {3: "!_", 7: "5"}), ("g (~x)", {3: "4"}),
    # 流れ: 残りの口が 1 つ(既定値の口にも要素を 1 つずつ)・2 つ(左からの畳み込み。要素が 1 つなら、その値)
    ("fd 5 vk~", {3: "[51, 2]"}), ("ft x 5 vk~", {3: "[351, 2]"}), ("fd vs~ 7", {3: "[456, 7]"}), ("fd x~ 7", {3: "[3, 7]"}), ("add x~", {3: "3"}), ("add vs~ 7", {3: "[456, 7]"}), ("g (add 5~ x)", {3: "[6, 3]"}), ("ff 1 vk~", {3: "112"}), ("ft 9 (add 5) 9 0~", {3: "1040"}),
    # 合成の残りの口は、後ろの関数ごとに「口 - 1」増える
    ("g add x~", {3: "3"}), ("g add 5~", {3: "5"}), ("add g x~ 7", {3: "[3, 7]"}), ("g add 1 x~ 9", {3: "[23, 9]"}), ("g tw x~", {3: "[4, 5]"}),
    # 流れの前の実引数が消えれば、残りの口が 1 つ増える。空の流れは、値の口で消える
    ("add (f x) 5~ 7", {3: "[5, 7]", 7: "[75, 7]"}), ("add (f x) vs~ 7", {3: "[456, 7]", 7: "[74, 5, 6, 7]"}), ("add (ev x) vs~", {3: "456", 7: "!_"}), ("add (ev x) 5~ 7", {3: "[5, 7]", 7: "!_"}), ("ff 14 (ev x) vs~ 8", {3: "[15856, 8]", 7: "!_"}),
    ("add (ev x)~ 5 7", {3: "57", 7: "[78, 5, 7]"}), ("add 3 (ev x)~ 5", {3: "35", 7: "[37, 8, 5]"}), ("1 (kb (ev x) x~) 9", {3: "[1, 3, 9]", 7: "[1, 9]"}),
    # 口の残る適用の後ろに来た流れ
    ("(ba 9) vs~", {3: "[94, 5, 6]"}), ("1 (ba 9) x~ 5", {3: "[1, 93, 5]"}), ("1 2 (ba 9) vs~", {3: "[1, 2, 94, 5, 6]"}), ("(ba (f x)) (tw x)~", {3: "[13, 4]", 7: "[77, 8]"}), ("(ca 9) vs~", {3: "12"}),
    # 最後でない括りの口: `!_` も空の器も席を取り、名前は `!_`(R122)
    ("ba ([> 9,] vs) 5", {3: "15"}), ("ba (sl x) x", {3: "13", 7: "!_"}), ("ab (sl x) x", {3: "113", 7: "!_"}), ("ba ((x > 5) , (x > 6)) x", {3: "13", 7: "[77, 7]"}), ("ba ([= 2,] vs) vk~", {3: "[11, 2]"}), ("ba (tl ([= 2,] vs)) vk~", {3: "[11, 2]"}),
    ("ba (f x) vs~", {3: "[14, 5, 6]", 7: "[74, 5, 6]"}), ("ba (ev x) x~", {3: "13", 7: "!_"}), ("ba (tl (ev x)) x~", {3: "13", 7: "!_"}),
    # 値の口では、関数の答えの空の器も消える(R83。器があれば R143)
    ("add (sl x) 7 x", {3: "73", 7: "!_"}), ("ff (sl x) 7 x 8", {3: "738", 7: "!_"}), ("ff (sl x) x ((~vs)~ 7)", {3: "[345, 6, 7]", 7: "!_"}),
    # 余りを積む呼びの答えは、長さの見えない器(R143)
    ("add (add x~ 7) 3", {3: "!_"}), ("1 (add (add vs~ 7) 3) 9", {3: "[1, 9]"}), ("ab (fd x~ x) 5", {3: "!_"}), ("ff 1 2 (add x~ 7) 3", {3: "[123, 7, 3]"}), ("add (add (f x) x~) 3", {3: "33", 7: "773"}), ("ff (tw x) (~vk) 7 9", {3: "!_"}), ("1 (add (tw x) (~vk) 9 8) 7", {3: "[1, 7]"}), ("1 (ff (g x) (tw 0) 7) 9", {3: "[1, 9]"}),
    # 必ずある左の後ろの器は、書いた器と同じ
    ("g (0 & (vs 7))", {3: "[5, 5, 6, 7]"}), ("||x (0 & (7 7))||", {3: "3"})]
HARD = ["g add vs~", "g x ([f,] x)", "db ([f,] x)", "ca 7 ([f,] 2) (5 > 7)", "ca (([f,] vs) 7)", "kb (f x) (7 ([f,] vs) 8)", "add (f 0) (([f,] vs)~ (5 2))", "g (~(~x))", "g (~([* 2,] x))", "add 5 (~(sl x))", "g (~(fd (ev x)))", "add (add x~ (f x)) 3", "1 (add (add x~ 7)) 9", "ff (ev x) (~vs) (vs 7)",
        "10 (kb (tw 5) ([g,] (ev x))~) 0", "ba (tl ([> 9,] vs)) (vk~ (tw x))~", "ba (x (ev x)) (f x)", "ba ((ev x)~ (ev 7) vk~) (f x)", "fd 5 (ev x)~", "1 (ff (tw 7) (tw x)~) 9", "ab (f x) ((sl x) 4 7)"]
R = random.Random
def num(r, d):
    """数(か `!_`)の式"""
    k = r.random()
    if d <= 0 or k < .35: return r.choice(["x", "x", "5", "9", "2", "0", "7"])
    if k < .5: return "(%s %s %s)" % (num(r, d - 1), r.choice("+-*/%"), num(r, d - 1))
    if k < .62: return "(%s %s %s)" % (num(r, 0), r.choice(["<", ">", "=", ">="]), num(r, 0))
    if k < .75: return "(f %s)" % num(r, 0)
    return "(vs ' %s)" % r.choice(["0", "2", "x", "9"]) if k < .85 else "(%s)" % call(r, d - 1)
def box(r, d):
    """器でありうる式"""
    k = r.random()
    if k < .12: return r.choice(["vs", "vk"])
    if k < .27: return "(%s %s)" % (r.choice(["tw", "ev", "ev"]), num(r, 0))
    if k < .42: return "([%s %s,] %s)" % (r.choice([">", "*", "+", "/", "=", "<"]), r.choice(["5", "2", "x"]), r.choice([num(r, 1), num(r, 0), "vs", "(tw x)"]))
    if k < .5: return "([%s,] %s)" % (r.choice(["g", "f"]), r.choice([num(r, 0), "vs", "(ev x)"]))
    if k < .58: return "(~%s)" % (num(r, 1) if d <= 0 or r.random() < .7 else box(r, d - 1))
    if k < .66: return "(tl %s)" % (box(r, d - 1) if d > 0 else "(tw x)")
    if k < .7: return "(%s %s)" % (r.choice(["sl", "mp", "lf"]), num(r, 0))
    if d <= 0: return "(%s %s)" % (num(r, 0), num(r, 0))
    if k < .92: return "(%s)" % " ".join(r.choice([lambda: num(r, 1), lambda: box(r, d - 1) + "~", lambda: box(r, d - 1) + "~", lambda: box(r, d - 1)])() for _ in range(r.randint(2, 3)))
    return "(%s , %s)" % (num(r, 1), num(r, 1)) if k < .96 else "(%s %s %s)" % (num(r, 0), r.choice(["|", "&"]), box(r, d - 1))
def arg(r, d): k = r.random(); return num(r, d) if k < .42 else box(r, d) if k < .88 else box(r, d) + "~"
FN = {"g": 1, "add": 2, "kb": 2, "ba": 2, "h": 1, "sm": 1, "db": 1, "ca": 2, "ab": 2, "ff": 3, "fd": 2, "fb": 2, "ft": 3, "fn": 2, "fo": 2, "fx": 2}
def call(r, d): f = r.choice(list(FN) + ["fd", "ft"]); return " ".join([f] + [arg(r, d) for _ in range(max(1, FN[f] + r.choice([-1, 0, 0, 0, 0, 1])))])
def top(r): k = r.random(); c = call(r, 1); return c if k < .5 else "1 (%s) 9" % c if k < .65 else "(%s) + 1" % c if k < .75 else "||%s||" % c if k < .85 and not c.endswith("~") else "[+] (%s) 5" % c if k < .9 else "%s %s" % (c, num(r, 0))
def table(k, seed):
    r = R(seed)
    for i in range(k):
        e = top(r)
        while len(e) > 90: e = top(r)
        v = r.choice([0, 3, 5, 6, 7]); out = r.random() < .2; yield "撒%d_%d %s %d%s" % (seed, i, e, v, " 外" * out), src(e, v, "" if out else "%s")
def run(f, *a):
    if hasattr(signal, "SIGALRM"): signal.alarm(60)
    try: return f(*a)
    except T.TO: return "時間切れ"
    finally:
        if hasattr(signal, "SIGALRM"): signal.alarm(0)
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "断", "表"]; ns = [int(a) for a in argv if a.isdigit()]; k, seed = (ns + [400, 3][len(ns):])[:2]; bad = 0
    if "例" in what:
        for e, ws in CASES:
            for v, want in ws.items():
                got = {"処理系(根)": run(T.interp, src(e, v, "") + "\n"), "処理系(本体)": run(T.interp, src(e, v) + "\n"), "コンパイラ": run(T.comp, src(e, v) + "\n"), "コンパイラ(根)": run(T.comp, src(e, v, "") + "\n")}
                no = {n: g for n, g in got.items() if T.norm(g) != T.norm(want)}
                if no: bad += 1; print("NG   %s(x は %d)の答えは %s / %s" % (e, v, want, no))
        print("例: %d 件" % sum(len(ws) for _, ws in CASES))
    if "断" in what:
        for e in HARD:
            for v in (3, 7):
                w, c = run(T.interp, src(e, v) + "\n"), run(T.comp, src(e, v) + "\n")
                if not (c.startswith("断り") or c == "罠" or T.norm(c) == T.norm(w)): bad += 1; print("NG   %s(x は %d)の答えは %s だが、コンパイラは %s" % (e, v, w, c))
        print("断: %d 件" % len(HARD))
    if "表" in what: bad += T.both(table(k, seed), .5 * k, "撒いた流れ・1 段上げた器・写像の点なし")
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
