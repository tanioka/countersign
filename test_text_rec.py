#!/usr/bin/env python3
"""test_text_rec.py — 文字列を組む再帰の形の試験。

ここで見る事:
  1. 自分への呼びを並びの右に置く形 ``(int_to_str x) `, ` (jn q~)``(前は、数の並びの再帰と同じ形に直してから断っていた)
  2. 底の枝を書かない 1 行の形 `rv : [c ~s] ? (rv s~) c`(流れが尽きれば自分への呼びが消える)
  3. 並びの中の、条件で消える部品 `((n > 9) & (dg (n / 10))) (\\0 + n % 10)`
  4. 数の部品しか確かでない並び `(f s~) 7`(文字列の枝に着かずに流れが尽きれば、答えは数の並び): 文字列として出さずに断る
  5. 頭 × 並び × 底 × 渡す物 × 使い方の表から、乱数で選んだ源
処理系の答えと、機械語を emu_cpu で走らせた答えを比べる(--strict)。1 文字の文字列と文字は同じ値(R24)なので、印字の綴りの違いは見ない。
python test_text_rec.py [件数] [種]"""
import collections, random, re, sys
import test_flow_items as F, test_slots as T
bad = 0; cnt = collections.Counter()
DS = "ds : n ?\n\tn > 9 : (ds (n / 10)) (\\0 + n % 10)\n\t\\0 + n\n\n"
def nm(v): v = T.norm(v); return "`" + v[1:] + "`" if re.fullmatch(r"\\[^\\]", v) else v
def both(s, want=None, may=False):
    """want: 処理系の答え。may: 断ってもよい。want が None で may でなければ、断るはずの形"""
    global bad
    def go(f):
        try: return F.run(f, s)
        except Exception as e: return "例外 %s" % e
    w, g = go(T.interp), go(T.comp)
    if want is not None and nm(w) != nm(want): bad += 1; print("NG   処理系の答え %s は %s のはず\n%s" % (w, want, s))
    if w.startswith("断り"): return "処"
    if g.startswith("断り") and (may or want is None): return "断"
    if want is None and not may: bad += 1; print("NG   断るはずが %s\n%s" % (g, s)); return "違"
    if nm(w) != nm(g): bad += 1; print("NG   処理系 %s / コンパイラ %s\n%s" % (w, g, s)); return "違"
    return "同"
M = "0x10000 # %d\n"
CASES = [      # (読む数, 源, 答え。None は断る形)
    (3, DS + "jn : [x ~q] ?\n\t||q|| = 0 : ds x\n\t(ds x) `, ` (jn q~)\n\njn 1 20 (@0x10000)", "`1, 20, 3`"), (3, DS + "jn : [x ~q] ? (ds x) ((||q|| > 0) & `, `) (jn q~)\njn 1 20 (@0x10000)", "`1, 20, 3`"),
    (42, DS + "pd : n w ?\n\t||ds n|| >= w : ds n\n\t` ` (pd n (w - 1))\n\npd (@0x10000) 6", "`    42`"), (3, "st : n ?\n\tn > 1 : `*-` (st (n - 1))\n\t`*`\n\nst (@0x10000)", "`*-*-*`"),
    (5, "rv : [c ~s] ? (rv s~) c\nf : n ? rv (`ab` n `bc`)\nf (@0x10000)", "`cb5ba`"), (5, "rv : [c ~s] ? (rv s~) c\ns : `hello`\nrv s~", "`olleh`"), (5, "rv : [c ~s] ? (rv s~) c\n||rv `abc`~||", "3"),
    (5, "rv : [c ~s] ? (rv s~) c\nrv `abc`~\nrv 1 2 (@0x10000)", "[5, 2, 1]"), (5, "cv : [c ~s] ? (c + 1) (cv s~)\ncv `HAL`~", "`IBM`"), (5, "kv : k [c ~s] ? (c + k) (kv k s~)\nkv (@0x10000) `abc`", "`fgh`"),
    (5, "cv : [c ~s] ?\n\tc = \\a : \\A (cv s~)\n\t(c + 1) (cv s~)\n\ncv `abca`~", "`AcdA`"), (5, "up : [c ~s] ? ((c >= \\a & c <= \\z) & (c - 32) | c) (up s~)\nup `aBc`~", "`ABC`"),
    (5, "sp : [c ~s] ? c ((||s|| > 0) & `-`) (sp s~)\nsp `abc`~", "`a-b-c`"), (5, "fl : [c ~s] ? ((c != \\b) & c) (fl s~)\nfl `abcb`~", "`ac`"), (5, "db : [c ~s] ? (db s~) c c\ndb `abc`~", "`ccbbaa`"),
    (2, "tk : n [c ~s] ? (n > 0) & (c (tk (n - 1) s~))\ntk (@0x10000) `abcdef`~", "`ab`"), (345, "dg : n ? ((n > 9) & (dg (n / 10))) (\\0 + n % 10)\ndg (@0x10000)", "`345`"),
    (48879, "hx : d ? (d < 10) & (\\0 + d) | (\\a + d - 10)\nhs : n ? ((n > 15) & (hs (n / 16))) (hx (n % 16))\n`0x` (hs (@0x10000))", "`0xbeef`"), (5, "bn : n ? ((n > 1) & (bn (n / 2))) (\\0 + n % 2)\nbn (@0x10000)", "`101`"),
    (5, "f : [c ~s] ? c ((c > \\b) & `!`) ((c < \\b) & `?`) ((c = \\b) & `.`) (f s~)\ng : n ? f (`ab` n `cd`)\ng (@0x10000)", "`a?b.5?c!d!`"),
    (5, "tr : n ?\n\tn < 2 : `*;`\n\t(tr (n - 1)) (bx n) `;`\n\nbx : n ?\n\tn < 2 : `*`\n\t`*` (bx (n - 1))\n\ntr (@0x10000)", "`*;**;***;****;*****;`"),
    (3, "f : [x ~q] ?\n\t||q|| = 0 : `z`\n\t(`b` x) (f q~)\n\nf (@0x10000) 4 5", "`b3b4z`"), (5, "f : [c ~s] ?\n\t||s|| > 0 : (f s~) c\n\t`.`\n\nf 1 2 (@0x10000)", "`.21`"), (5, "f : [c ~s] ?\n\t0 = ||s|| : `.`\n\tc (f s~)\n\nf 1 2 (@0x10000)", "`12.`"),
    (5, "f : [c ~s] ?\n\tc = 9 : `.`\n\t(f s~) c\n\nf 1 2 (@0x10000)", None), (5, "f : [c ~s] ?\n\tc = \\d : `.`\n\t(f s~) 7 8\n\nf `abc`~", None), (5, "f : [c ~s] ?\n\tc = 9 : `.`\n\tc (f s~)\n\ng : n ? `<` (f 1 2 n) `>`\ng (@0x10000)", None)]
ITEM = ["c", "(c + 1)", "`-`", "\\z", "(c c)", "((c = \\b) & `_` | c)", "((c != \\b) & c)", "((c = \\b) & \\_ | c)", "(up c)", "(st c)", "((||s|| > 0) & `,`)", "7", "(c = \\b)"]
UP = "up : c ? (c >= \\a & c <= \\z) & (c - 32) | c\n"; ST = "st : [~v] ? `<` v `>`\n"
HEAD = [("[c ~s]", "f s~", ""), ("k [c ~s]", "f k s~", "2 "), ("k [c ~s]", "f (k + 1) s~", "2 ")]
BASE = [None, None, "||s|| = 0 : c", "||s|| = 0 : `.`", "c = \\d : `.`", "c = \\b : f s~"]
ARG = ["`abcd`~", "`abcd`", "`b`~", "(`ab` n `b`)", "`bbb`~"]; USE = ["C", "`[` (C) `]`", "||C||", "(C) ' 1", "w (C)"]
def table(n, seed):
    rd = random.Random(seed)
    for _ in range(n):
        (ps, call, k0), b, a, u = rd.choice(HEAD), rd.choice(BASE), rd.choice(ARG), rd.choice(USE); row = [rd.choice(ITEM) for _ in range(rd.choice([1, 1, 2, 2, 3]))]
        row.insert(rd.randrange(len(row) + 1), "(" + call + ")"); r = " ".join(row)
        if k0: r = r.replace("(c + 1)", "(c + k)")
        body = "f : %s ? %s\n" % (ps, r) if not b else "f : %s ?\n\t%s\n\t%s\n\n" % (ps, b.replace("f s~", call), r)
        e = u.replace("C", "f " + k0 + a); s = M % 5 + (UP if "up " in r else "") + (ST if "st " in r else "") + ("w : [~v] ? v `!`\n" if "w (" in u else "") + body
        cnt[both(s + ("p : n ? %s\np (@0x10000)\n" % e if " n " in a or rd.random() < .5 else ("(" + e + ")" if e[0] == "`" else e) + "\n"), may=True)] += 1
def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for x, body, want in CASES: both(M % x + body + "\n", want)
    print("決まった源 %d 件" % len(CASES)); table(n, seed); print("乱数の源 %d 件(種 %d): %s" % (n, seed, dict(cnt)))
    if cnt["同"] * 5 < 3 * n: globals().__setitem__("bad", bad + 1); print("NG   出せた源が少なすぎる")
    print("違い %d 件" % bad if bad else "全部通った"); sys.exit(1 if bad else 0)
if __name__ == "__main__": main()
