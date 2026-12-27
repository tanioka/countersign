#!/usr/bin/env python3
"""撒いた項 1 つだけの括り `(xs~)`・`[xs~]`。括りが撒く印を閉じる(R51。設計者の試験の法則16 の注「括りの値は器」)ので、流れでなく器 xs で、数 1 つなら、その数。
- 節(点なし)なのは、演算子の片側が空いた `(vs ~)`・`[1 ~]`(`~` の前に空白)だけ。詰めて書いた `~` は後置の印
- 器の入った器は、撒いて 1 段下りてから閉じる。関数は撒けない(G7)。書いた流れなので、関数の答えの器でも、長さの見えない器(R143)に数えない
- 名前だけの括り `(xs)` は、括りの仮引数に丸ごと 1 つの項として来る(R24)が、`(xs~)` は器のまま来る
- 鍵の位置の括り `xs ' (1~)` は、仕様に読みが無い(R26 は裸の名前・字面の整数・字面の範囲だけ)。括った鍵は中の値で引くので、`xs ' (1)` と同じ
- 例: 確かめた答え。処理系とコンパイラで同じ。関係の無い文字列の定義が足されても同じ(器の要素が数だけと決まらないプログラムでは、コンパイラは別の道で出す)
- 断: 処理系が G7 で断る形。コンパイラも出さない
- 表: test_flow_items の乱数の式の、括りと項をでたらめに `(…~)` で閉じて、処理系(--strict)とコンパイラ(emu_cpu)の印字が同じか
使い方: python3 test_closed_flow.py [例|断|表] [件数] [種]"""
import random, re, sys
import test_flow_items as F, test_slots as T
H = {"m": "m : [1 2] , [3 4]\n", "mx": "mx : [1 2] , 3\n", "w1": "w1 : [9]\n", "n": "n : 3\n", "st": "st : `ab`\n", "ys": "ys : 0 2\n", "hd": "hd : a b ? a\n", "wf": "wf : vs~\n", "wc": "wc : (vs~)\n", "wt": "wt : ((tw 3)~)\n", "wu": "wu : tw 3\n",
     "u": "u : x ? add (x~) 7\n", "ur": "ur : [~r] ? add (r~) 7\n", "uh": "uh : [a ~r] ? add (r~) a\n", "ug": "ug : x ? g (x~)\n", "un": "un : x ? ||(x~)||\n", "ud": "ud : x ? db (x~)\n", "uk": "uk : k ? vs ' (k~)\n",
     "ra": "ra : [~r] ? add r\n", "rb": "rb : [~r] ? add (r)\n", "rc": "rc : [a ~r] ? add (r)\n", "rg": "rg : [a ~r] ? g (r)\n", "rn": "rn : a [~r] ? g (r)\n", "rh": "rh : [a ~r] ? hd (r) 9\n", "rf": "rf : [~r] ? ff r\n"}
def prog(e, q):
    """式 e が使う名前の定義を付けた源。q なら、関係の無い文字列の定義も足す"""
    ws, more = set(), set(re.findall(r"[a-z]\w*", e))
    while more - ws: ws |= more; more = set(re.findall(r"[a-z]\w*", "".join(d[z].split(" : ", 1)[-1] for d in (F.H, H) for z in d if z in ws)))
    return ("qst : `ab`\n" if q else "") + "".join(d[z] for d in (F.H, H) for z in d if z in ws) + e
CASES = [
    # 器: 流れ `add vs~ 7`(左からの畳み込み)でなく、前から口へ配る `add vs 7` と同じ
    ("g (vs~)", "[5, 5, 6]"), ("g [vs~]", "[5, 5, 6]"), ("add (vs~) 7", "[45, 6, 7]"), ("add vs~ 7", "[456, 7]"), ("add (vs~)", "[45, 6]"), ("add 1 (vs~)", "[14, 5, 6]"), ("ca (vs~)", "6"), ("ca (vs~) 7", "7"), ("ba (vs~) 7", "[45, 6, 7]"),
    ("fd 5 (vs~)", "__"), ("fd (vs~)", "[45, 6]"), ("0 (vs~)", "[0, 4, 5, 6]"), ("(vs~) 7", "[4, 5, 6, 7]"), ("1 (vs~) 7", "[1, 4, 5, 6, 7]"), ("(vs~) (vk~)", "[4, 5, 6, 1, 2]"), ("(vs~) , 7", "[[4, 5, 6], [7]]"), ("||(vs~)||", "3"),
    ("(vs~) ' 1", "5"), ("(vs~) + 1", "__"), ("[+] (vs~)", "15"), ("[* 2,] (vs~)", "[8, 10, 12]"), ("(vs~) & 5", "5"), ("5 | (vs~)", "5"), ("~(vs~)", "[[4, 5, 6]]"), ("add ((vs~)~) 7", "[45, 6, 7]"), ("([vs~])", "[4, 5, 6]"),
    # 数 1 つ・要素 1 つの器・定義の無い名前
    ("(n~)", "3"), ("g (5~)", "6"), ("(n~) 5", "[3, 5]"), ("add (n~) 5", "35"), ("add n~ 5", "[3, 5]"), ("add (w1~) 2", "92"), ("-(n~)", "-3"), ("(n~)!", "6"), ("(nope~) 5", "5"), ("add (nope~) 5 2", "52"),
    # 括りの仮引数: `(vs)` は丸ごと 1 つの項、`(vs~)` は器のまま
    ("db (vs~)", "[4, 5, 6]"), ("db (n~)", "[3]"), ("db (st~)", "`ab`"), ("(st~)", "`ab`"), ("db (vs~) (vk~)", "[4, 5, 6, 1, 2]"),
    # 器の入った器は、1 段下りる
    ("(m~)", "[1, 2, 3, 4]"), ("m", "[[1, 2], [3, 4]]"), ("(mx~)", "[1, 2, 3]"), ("g (m~)", "[2, 2, 3, 4]"), ("add (m~) 7", "[12, 3, 4, 7]"), ("||(m~)||", "4"), ("db (m~)", "[1, 2, 3, 4]"), ("(m~) ' 0", "1"),
    # 関数の答え: 書いた流れは、長さの見える器(R143 に当たらない)
    ("add (tw 3) 7", "__"), ("add ((tw 3)~) 7", "[34, 7]"), ("add ((tl vs)~) 7", "[56, 7]"), ("add ((tw 3)~)", "34"), ("ca ((tw 3)~) 7", "5"), ("((tw 3)~) 9", "[3, 4, 9]"), ("add (wu~) 7", "[34, 7]"), ("add wu 7", "__"),
    ("add ((ev 7)~) 5", "[78, 5]"), ("add ((ev 3)~) 5 2", "52"), ("((ev 3)~) 7", "7"), ("[+] ((tw 3)~)", "7"), ("[+] ((tw 3)~) 5", "__"), ("add ((f 7)~) 5", "75"),
    # 定義の右辺: `w : vs~` は撒く項のまま、`w : (vs~)` は器
    ("add wf 7", "[456, 7]"), ("add wc 7", "[45, 6, 7]"), ("add (wf~) 7", "[45, 6, 7]"), ("add wt 7", "[34, 7]"), ("wt ' 1", "4"), ("||wc||", "3"),
    # 仮引数: 数でも器でも同じ本体
    ("u 3", "37"), ("u (~vs)", "[45, 6, 7]"), ("u vs", "[47, 5, 6]"), ("ur vs", "[45, 6, 7]"), ("ur 5", "57"), ("uh vs", "[56, 4]"), ("ug (~vs)", "[5, 5, 6]"), ("ug (~m)", "[2, 2, 3, 4]"), ("un (~m)", "4"), ("un (~vs)", "3"), ("ud (~vs)", "[4, 5, 6]"), ("ud 3", "[3]"),
    # 鍵: `1~` は 1 番目から終わりまで、`[1 ~]` は節、括った鍵は中の値
    ("vs ' 1~", "[5, 6]"), ("vs ' [1 ~]", "__"), ("vs ' (1~)", "5"), ("vs ' (1)", "5"), ("vs ' (ys~)", "[4, 6]"), ("uk 1", "5"),
    # 残りの器 `[~r]` の r を、名前だけの括り `(r)` や、口に足りない呼び `add r` で渡す(要素が口を埋める。R142)
    ("ra vs", "[45, 6]"), ("ra 4 5", "45"), ("ra 4", "__"), ("rb vs", "[45, 6]"), ("rc vs", "56"), ("rg vs", "[6, 6]"), ("rn 5 6", "7"), ("rn 5 6 7", "[7, 7]"), ("rh vs", "[5, 9]"), ("rf 4 5 6 7", "[456, 7]"), ("rf vs", "456"), ("rf vk", "__"),
    # 空白のある `~` は節
    ("(vs ~)", "__"), ("g (vs ~)", "__")]
LATER = {(e, q) for e in ("(vs ~)", "g (vs ~)") for q in (False, True)} | {("uh vs", True)}      # コンパイラがまだ断るか止まってよい形(文字列のあるプログラムでは、`[a ~r]` の a を数と見られない)
STOP = ["(g~) 5", "5 (g~)", "(_~) 5", "g (_~) 5", "((g)~) 5"]
ATOM = re.compile(r"(?<![\w`'@#~$.\\])(x|vs|vk|\d+)(?![\w`~.])")
def shut(r, s):
    """源 s の最後の本体の、括り 1 つか項 1 つを `(…~)` で閉じる。閉じる所が無ければ None"""
    ls = s.split("\n"); k = -2 if ls[-1].startswith("u (@") else -1; h = ls[k].index(" ? ") + 3 if " ? " in ls[k] else 0; pre, b = ls[k][:h], ls[k][h:]; st, at = [], [m.span() for m in ATOM.finditer(b)]
    if "@0x" in b: return None
    for i, c in enumerate(b):
        if c in "([": st.append(i)
        elif c in ")]" and st:
            j = st.pop(); t = b[j + 1:i].strip()
            if not (re.match(r"[*+\-/%<>=!&|;,'~^]", t) or re.search(r"[*+\-/%<>=!&|;,'~^],?$", t) or j and (b[j - 1] in "'@#$~`" or b[:j].rstrip().endswith("'")) or b[i + 1:i + 2] == "~"): at.append((j, i + 1))
    if not at: return None
    i, j = r.choice(at); ls[k] = pre + b[:i] + r.choice(["(%s~)", "[%s~]"]) % b[i:j] + b[j:]; return "\n".join(ls)
def table(n, seed):
    r, k = random.Random(seed), 0
    for nm, s in F.table(20 * n, seed + 100):
        s = shut(r, s); s = shut(r, s) or s if s and r.random() < .3 else s
        if s is None: continue
        ls = s.split("\n"); ls[1:1] = ["qst : `ab`"] * (r.random() < .5); k += 1; yield "閉%s" % nm.split(" ")[0][1:], "\n".join(ls)
        if k == n: return
def main(argv):
    what = [a for a in argv if not a.isdigit()] or ["例", "断", "表"]; ns = [int(a) for a in argv if a.isdigit()]; n, seed = (ns + [300, 3][len(ns):])[:2]; bad = 0
    if "例" in what:
        for e, want in CASES:
            for q in (False, True):
                w, c = F.run(T.interp, prog(e, q) + "\n"), F.run(T.comp, prog(e, q) + "\n"); ok = [T.norm(z) == T.norm(want) for z in (w, c)]
                if not ok[0] or not ok[1] and not ((c.startswith("断り") or c == "罠") and (e, q) in LATER): bad += 1; print("NG   %s%s の答えは %s / 処理系 %s / コンパイラ %s" % (e, "(文字列つき)" * q, want, w, c))
        print("例: %d 件" % (2 * len(CASES)))
    if "断" in what:
        for e in STOP:
            w, c = F.run(T.interp, prog(e, False) + "\n"), F.run(T.comp, prog(e, False) + "\n")
            if "G7" not in w or not c.startswith("断り"): bad += 1; print("NG   %s は断るはずが、処理系 %s / コンパイラ %s" % (e, w, c))
        print("断: %d 件" % len(STOP))
    if "表" in what: bad += T.both(table(n, seed), .6 * n, "撒いた項 1 つだけの括り")
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
