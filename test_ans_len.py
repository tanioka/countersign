#!/usr/bin/env python3
"""test_ans_len.py — 答えの長さ: 字面・名前の器・ほかの関数の答えをそのまま返す枝のある関数の答えを、呼ぶ側が写す形の試験。

ここで見る事(どれもコンパイラが、置き場に足りない長さを取り、違う答えを出すか、スタックを壊していた):
  1. 自分の答えを続けて並べる再帰 `1 (f q~)` の底が、長い字面・名前の器・ほかの関数の答え(底の長さを数えていなかった)
  2. 答えをそのまま渡すだけの関数 `r : v ? g v` をはさんだ写し `(r x) 5`・`[* 2,] (r x)`・`1 v , r v`
  3. 文字列の再帰の底が、字面を返すほかの関数の答え ``||q|| = 0 : g x``
  4. たがいに呼び合う関数の、片方だけが並べる形
  5. 数え下げの底が `n < 0`・`n < -3`・`n < k` の時の段の数(見積もりが 1 段以上足りなかった)
  6. 再帰 × 底 × 使い方の表から、乱数で選んだ源
処理系の答えと、機械語を emu_cpu で走らせた答えを比べる(--strict)。
python test_ans_len.py [件数] [種]"""
import collections, random, sys
import test_flow_items as F, test_slots as T
bad = 0; cnt = collections.Counter()
LONG = "7 8 9 7 8 9 7 8 9"; L9 = "7, 8, 9, 7, 8, 9, 7, 8, 9"
G = {"g": "g : v ?\n\tv > 3 : %s\n\tv 6\n\n" % LONG,                         # 字面か、組んだ並び
     "k": "k : v ?\n\tv > 3 : %s\n\t5 6\n\n" % LONG,                         # どちらも字面
     "c": "c : v ? %s\n" % LONG, "xs": "xs : %s\n" % LONG, "r": "r : v ? g v\n",
     "s": "s : v ?\n\tv > 3 : `bigbigbig`\n\t`st`\n\n", "nn": "nn : v ?\n\tv > 3 : 7 8 9 , 7 8 9 1 2 3 4 , 5 6\n\t1 v , 2 3\n\n", "nr": "nr : v ? nn v\n"}
def src(use, body, x=3): return "0x10000 # %d\n" % x + "".join(G[z] for z in use.split()) + body + "\n"
def both(s, want=None, may=False):
    """may: 断ってもよい"""
    global bad
    def go(f):
        try: return F.run(f, s)
        except Exception as e: return "例外 %s" % e            # 足りない置き場にはみ出して書くと、戻り番地が壊れて走り続ける
    w, g = go(T.interp), go(T.comp)
    if want is not None and T.norm(w) != T.norm(want): bad += 1; print("NG   処理系の答え %s は %s のはず\n%s" % (w, want, s))
    if w.startswith("断り"): return "処"
    if g.startswith("断り") and may: return "断"
    if T.norm(w) != T.norm(g): bad += 1; print("NG   処理系 %s / コンパイラ %s\n%s" % (w, g, s)); return "違"
    return "同"
Q, N = "f : [x ~q] ?\n\t||q|| = 0 : %s\n\t%s\n\n", "f : n ?\n\t%s : %s\n\t%s\n\n"
CASES = [      # (使う定義, 源, 答え[, 読む数])
    ("", Q % (LONG, "(f q~) 1") + "f (@0x10000) 4 5", "[%s, 1, 1]" % L9), ("", Q % (LONG, "1 (f q~) 2") + "(f (@0x10000) 4 5) 5", "[1, 1, %s, 2, 2, 5]" % L9),
    ("xs", Q % ("xs", "1 (f q~)") + "f (@0x10000) 4 5", "[1, 1, %s]" % L9), ("c", Q % ("c x", "x (f q~)") + "f (@0x10000) 4 5", "[3, 4, %s]" % L9),
    ("k", Q % ("k x", "1 (f q~)") + "f (@0x10000) 4 5", "[1, 1, %s]" % L9), ("g", Q % ("g x", "f q~") + "p : v ? f v 4 5\n(p (@0x10000)) 5", "[%s, 5]" % L9),
    ("", Q % ("[1 ~ 9]", "1 (f q~) 2") + "||f (@0x10000) 4 5||", "13"), ("xs", N % ("n < 1", "xs ' [2 ~ 7]", "(f (n - 1))~ 1") + "[+] (f (@0x10000))", "51"),
    ("c", N % ("n < 1", "c n", "(f (n - 1)) 1") + "f (@0x10000)", "[%s, 1, 1, 1]" % L9), ("g r", "f : v ? (r v) 1\nf (@0x10000)", "[%s, 1]" % L9, 5),
    ("g r", "[* 2,] (r (@0x10000))", "[14, 16, 18, 14, 16, 18, 14, 16, 18]", 5), ("g r", "y : r (@0x10000)\ny 1", "[%s, 1]" % L9, 5), ("g", "f : v ? 1 v , g v\nf (@0x10000)", "[[1, 5], [%s]]" % L9, 5),
    ("g r", "f : v ? r v , r v\n(f (@0x10000)) ' 1", "[%s]" % L9, 5), ("nn nr", "(nr (@0x10000)) ' 1", "[7, 8, 9, 1, 2, 3, 4]", 5), ("nn nr", "||nr (@0x10000)||", "3", 5),
    ("", "g : v ?\n\tv > 3 : [(7 8 9) (7 8 9 1 2 3 4)]\n\t[(1 v) (2 3)]\n\nh : v ? g v\nf : v ? 1 (h v)\nf (@0x10000)", "[1, 7, 8, 9, 7, 8, 9, 1, 2, 3, 4]", 5),
    ("", Q % ("[(7 8 9) (7 8 9 1 2 3 4)]", "[(1 2)] (f q~)") + "f (@0x10000) 4 5", "[1, 2, 1, 2, 7, 8, 9, 7, 8, 9, 1, 2, 3, 4]"),
    ("s", Q % ("s x", "(f q~) `a`") + "f (@0x10000) 4 5", "`bigbigbigaa`"), ("s", Q % ("s x", "`<` (f q~) `a`") + "f (@0x10000) 4 5", "`<<bigbigbigaa`"),
    ("s", "e : [x ~q] ?\n\t||q|| = 0 : s x\n\tf q~\n\n" + Q % ("s x", "(e q~) `a`") + "e (@0x10000) 4 5", "`bigbigbiga`"),
    ("", "e : [x ~q] ?\n\t||q|| = 0 : `bigbigbig`\n\t(f q~) `c`\n\n" + Q % ("`st`", "(e q~) `a`") + "e (@0x10000) 4 5", "`bigbigbigac`"),
    ("", "e : [x ~q] ?\n\t||q|| = 0 : %s\n\t1 (f q~)\n\n" % LONG + Q % ("5 6", "2 (e q~)") + "e (@0x10000) 4 5", "[1, 2, %s]" % L9),
    ("", "e : [x ~q] ?\n\t||q|| = 0 : %s\n\tf q~\n\n" % LONG + Q % ("5 6", "(e q~) 1") + "e (@0x10000) 4 5", "[%s, 1]" % L9),
    ("", "e : [x ~q] ?\n\t||q|| = 0 : %s\n\tf q~\n\n" % LONG + Q % ("5 6", "e q~") + "(e (@0x10000) 4 5) 1", "[%s, 1]" % L9),
    ("", N % ("n < 0", "n 5", "(f (n - 1)) 1") + "f (@0x10000)", "[-1, 5, 1, 1, 1, 1]"), ("", N % ("n < 0", "5", "1 (f (n - 1)) 2") + "(f (@0x10000)) ' 3", "1"),
    ("", N % ("n < -3", LONG, "(f (n - 1)) 1") + "f (@0x10000)", "[%s, 1, 1, 1, 1, 1, 1, 1]" % L9), ("", N % ("n + 3 < 0", "n 5", "(f (n - 1)) 1") + "||f (@0x10000)||", "9"),
    ("", N % ("n >= -3", "(f (n - 1)) 1", "7 8") + "f (@0x10000)", "[7, 8, 1, 1, 1, 1, 1, 1, 1]"),
    ("", "f : n k ?\n\tn < k : 7 8\n\t1 (f (n - 1) k)\n\nf (@0x10000) -5", "[1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 8]"), ("", "f : n k ?\n\tk > n : n 5\n\tn (f (n - 1) k)\n\nf 4 (0 - (@0x10000))", "[4, 3, 2, 1, 0, -1, -2, -3, -4, 5]")]
BASE = ["7 8", LONG, "xs", "c K", "k K", "g K", "r K", "[1 ~ 9]", "xs ' [2 ~ 7]", "5", "K 5", "xs~ K", "xs ' 1~"]
ROW1 = ["1 (f (n - 1))", "(f (n - 1)) 1", "1 (f (n - 1)) 2", "(f (n - 1))~ 1", "n (f (n - 1))", "(f (n - 1)) n n", "f (n - 1)"]
ROW2 = ["1 (f q~)", "(f q~) 1", "1 (f q~) 2", "(f q~)~ 1", "x (f q~)", "(f q~) x x", "f q~"]
SB = ["`bigbigbig`", "`b`", "s K", "K", "`n=` K", "\\z"]; SR = ["(f q~) `a`", "`<` (f q~) `>`", "x `,` (f q~) `a`", "f q~"]
USE = ["C", "(C) 5", "||C||", "(C) ' 3", "p K", "(p K) 5", "[+] (C)"]; SU = ["C", "`<` (C) `>`", "||C||", "p K", "`<` (p K)"]
def table(n, seed):
    rd = random.Random(seed)
    for _ in range(n):
        text = rd.random() < .25; b, u = rd.choice(SB if text else BASE), rd.choice(SU if text else USE)
        if text or rd.random() < .5: call, body, var = "f v 4 5", Q % (b.replace("K", "x"), rd.choice(SR if text else ROW2)), "f (@0x10000) 4 5"
        else: call, body, var = "f v", N % (rd.choice(["n < 1", "n < 0", "n < 3", "n < -2"]), b.replace("K", "n"), rd.choice(ROW1)), "f (@0x10000)"
        ws = b.replace("~", " ").split() if b not in SB[:1] + SB[1:2] + SB[4:] else []
        use = " ".join(z for z in ("g", "k", "c", "xs", "r", "s") if z in ws or z == "g" and "r" in ws)
        cnt[both(src(use, body + ("p : v ? %s\n" % call if "p K" in u else "") + (u.replace("C", var).replace("K", "(@0x10000)"))), may=True)] += 1
def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for use, body, want, *x in CASES: both(src(use, body, *x), want)
    print("決まった源 %d 件" % len(CASES)); table(n, seed); print("乱数の源 %d 件(種 %d): %s" % (n, seed, dict(cnt)))
    if cnt["同"] * 2 < n: globals().__setitem__("bad", bad + 1); print("NG   出せた源が少なすぎる")
    print("違い %d 件" % bad if bad else "全部通った"); sys.exit(1 if bad else 0)
if __name__ == "__main__": main()
