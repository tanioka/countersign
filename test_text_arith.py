#!/usr/bin/env python3
"""test_text_arith.py — 文字列・文字を計算に使う形で、インタープリタと機械語の答えが同じか。
文字列の値は、走らせると文字 1 つになることがある(`int_to_str 3` は `\\3`、`((n > 5) & \\a) \\b` は `\\b`)。文字 1 つなら足し引きは文字の計算(`\\3 + 1` は `\\4`)、文字列なら `!_`。
機械語は、どちらになるかが実行で決まる計算を断る(前は、いつも `!_` を答えにしていた)。
- 表: 文字列の作り方 × 計算の形。答えが同じか、断るか
- 畳む: 畳む点なし `[+] s`・`[=] s~` は、文字を並べた物と同じ(R31・R51・R84。文字列は文字の List)
- 器: 括りの口 `[~s]` に来た文字 1 つは長さ 1 の器なので、計算は `!_`
- 左: 左が `!_` の、数と文字の計算は `!_`
使い方: python3 test_text_arith.py [表|畳む|器|左] …"""
import collections, multiprocessing as mp, os, re, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import test_slots as T
M = "0x10000 # %d\n\n"; X = "(@0x10000)"; S4 = "s4 : `abcd`\n\n"
G = "g : n ?\n\tn > 9 : (g (n / 10)) (\\0 + n % 10)\n\t\\0 + n\n\n"; R = "r : n ? ((n > 5) & \\a) \\b\n\n"; RV = "rv : [c ~s] ? (rv s~) c\n\nq : n ?\n\tn > 5 : rv `ab`~\n\trv `c`~\n\n"
SRC = [("std@~\n\n", "(int_to_str X)", (3, 34)), (G, "(g X)", (3, 34)), (RV, "(q X)", (3, 7)), (R, "(r X)", (3, 7)), ("", "((X > 5) & `ab` | \\c)", (3, 7)), (S4, "(s4 ' (X~))", (2, 3)), (S4, "(s4 ' X)", (2, 9)), ("g2 : n ?\n\tn > 5 : `ab`\n\t`c`\n\n", "(g2 X)", (3, 7)),
       (G, "((g X) = `3`)", (3, 34)), (G, "((X > 5) & (g X) | `q`)", (3, 7, 34)), (G, "((X > 9 & \\-) (g X))", (3, 12)), ("up : c ? c - 32\n\n" + G, "([up,] (g X))", (3, 34)), ("", "(`a` * X)", (1, 3))]
OPS = ["S + 1", "1 + S", "S - 1", "\\z - S", "S - \\a", "2 * S", "S * 2", "200 / S", "200 % S", "[+ 1] S", "S + S", "(S + 1) | 5", "||S|| + 1", "(S ' 0) + 1", "(S `!`) + 1", "[+] S~", "[=] S~", "[+] 1 S~", "S `!`"]
def table():
    for pre, e, vs in SRC:
        for k, op in enumerate(OPS):
            v = vs[k % len(vs)]; w = vs[(k + 1) % len(vs)]
            yield M % v + pre + op.replace("S", e).replace("X", X), None
            yield pre + "f : n ? " + op.replace("S", e).replace("X", "n") + "\n\nf %d" % w, None
F = "f : [~s] ? "
FOLD = [("[+] `34`", r"\g"), ("[+] `34`~", r"\g"), ("[+] `abc`", "__"), ("[-] `43`", "1"), ("[=] `333`~", r"\3"), ("[=] `334`", "__"), ("[<] `cab`", r"\a"), ("[>] `cab`~", r"\c"), ("[|] `cab`~", r"\c"), ("[&] `cab`~", r"\b"), ("[+] 1 `34`~", "104"), ("[+] (\\3 , \\4)", r"\g"), ("[+] [3 4]", "7"),
        ("s : `34`\n\n[+] s", r"\g"), ("s : `34`\n\n[+] s~", r"\g"), (F + "[+] s~\n\nf `34`~", r"\g"), (F + "[+] s\n\nf \\3 \\4", r"\g"), (F + "[=] s~\n\nf `334`~", "__"), (F + "[<] s~\n\nf `cab`~", r"\a"), ("std@~\n\nf : n ? [+] (int_to_str n)~\n\nf 34", r"\g"), ("std@~\n\nf : n ? [=] (int_to_str n)~\n\nf 333", r"\3"),
        (M % 34 + G + "[+] (g %s)" % X, r"\g"), (M % 345 + G + "[+] (g %s)~" % X, "__"), ("add : a b ? a + b\n\nadd `34`~", r"\g"), ("[+] `ab` , `cd`", "`cd`")]
CH = M + "ch : n ? \\0 + (n - 48)\n\nk : [~s] ? "; K = "\n\nk (ch %s)" % X
BOX = [(CH % 97 + b + K, w) for b, w in [("s + 1", "__"), ("1 + s", "__"), ("s - 1", "__"), ("2 * s", "__"), ("200 / s", "__"), ("s - s", "__"), ("(s ' 0) + 1", r"\b"), ("(s ' 0) - \\a", "0"), ("s \\x", "`ax`"), ("||s|| + 1", "2")]] + [
       (M % 2 + S4 + "k : a [~s] ? a * s\n\nk 5 (s4 ' %s)" % X, "__"), (M % 9 + S4 + "k : [~s] ? 1 + s\n\nk (s4 ' %s)" % X, "1"), (M % 5 + "k : [~s] ? s + 1\n\nk %s" % X, "__")]
P = "p : n ?\n\tn > 5 : n\n\tn < 2 : 7\n\n"
LEFT = [(M % v + "(%s > 2) %s \\a" % (X, op), w) for v, op, w in [(1, "-", "__"), (1, "+", "__"), (1, "*", "__"), (1, "/", "__"), (1, "%", "__"), (500, "-", "403"), (500, "/", "5"), (500, "%", "15")]] + [
        (M % 1 + "((%s > 2) - \\a) + 5" % X, "5"), (M % 1 + "((%s > 2) / \\a) | 7" % X, "7"), (M % 3 + P + "(p %s) + \\a" % X, "__"), (M % 300 + P + "f : n c ? ((p n) - c) * 2\n\nf %s \\a" % X, "406"), (M % 1 + "(%s > 2) - 5" % X, "5"), (M % 1 + "s : `ab`\n\n(%s > 2) + (s ' %s)" % (X, X), "__")]
def same(v): return re.sub(r"^`(.)`$", r"\\\1", T.norm(v))      # 長さ 1 の文字列と文字は、出した字が同じ
def go(p):
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()      # 働き手ごとに別のフォルダ
    src, want = p; w, c = T.interp(src + "\n"), T.comp(src + "\n")
    no = c == "罠" or c.startswith("断り"); return src, want, w, c, (want is None or same(w) == same(want)) and (no and want is None or same(w) == same(c)), no
if __name__ == "__main__":
    what = sys.argv[1:] or ["表", "畳む", "器", "左"]; bad = 0
    with mp.Pool(min(3, os.cpu_count() or 1), maxtasksperchild=80) as pool:
        for k in what:
            res = pool.map(go, {"表": list(table()), "畳む": FOLD, "器": BOX, "左": LEFT}[k], chunksize=4); ng = [r for r in res if not r[4]]; bad += len(ng); no = sum(r[5] for r in res)
            for src, want, w, c, _, _ in ng: print("NG  インタープリタ %s / 機械語 %s%s\n    %s" % (w, c[:200], "" if want is None else " / はず " + want, src.replace("\n", "\n    ")))
            if k == "表" and no > .55 * len(res): bad += 1; print("NG  断る形が多すぎます: %d / %d" % (no, len(res)))
            print("%s: %d 件、違い %d、出せない %d" % (k, len(res), len(ng), no))
    print("全部 ok" if not bad else "NG(%d)" % bad); sys.exit(bad > 0)
