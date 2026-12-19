#!/usr/bin/env python3
"""--strict・--check-int(と既定)の速い道(run_pure)は、切った時(SIGN_NO_PURE=1)と、値・知らせ・メモリ・計算の量(V10)の数まで同じ。
溢れ(V5)・器の余り(R64)・0 で割る・桁送り・番地の読み書き・末尾の輪・枝の答えが `!_` の時・深い入れ子・量の上限を突く乱数のプログラムで比べる。
使い方: python3 test_strict_fast.py [本数(既定 250)] [種]"""
import contextlib, io, os, random, sys, tempfile, threading, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as S
S.DEF_END_BLANK[0] = True
N = int(sys.argv[1]) if len(sys.argv) > 1 else 250; SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
d = tempfile.mkdtemp(); os.chdir(d); open("option.ms", "w").write("layer : 1\n"); PATH = os.path.join(d, "t.sn"); open(PATH, "w").write("")
ARITH, LIMIT = S.arith, S.WORK_LIMIT[0]; HITS = [0]; run_pure = S.run_pure
def counted(g):
    v = run_pure(g); HITS[0] += v is not None
    return v
S.run_pure = counted


class Log(list):                                  # 行ごとに 0 へ戻る WORK の、戻る前の数を残す
    log = ()
    def __setitem__(self, i, v):
        if v == 0 and self[0]: self.log.append(self[0])
        list.__setitem__(self, i, v)


def go(src, mode, pure, limit=None):
    S.PURE[0] = pure; S.WORK_LIMIT[0] = limit or LIMIT; S.MEMORY.clear(); S.WARNINGS.clear(); S.WARN_LINES.clear(); S.WARN_MORE.clear(); S.CUT_SEEN.clear(); S.NOTE_SEEN.clear(); S.STORE_ROWS.clear(); S.OVF_SEEN.clear(); S.UNSIZED_SEEN.clear()
    S.STRICT_GATES = mode == "strict"; S.DVS[0] = False; S.INTCHK[0] = mode == "check-int"; S.arith = S.arith_checked if mode == "check-int" else ARITH
    S.DEPTH[0] = 0; S.ACTIVE.clear(); S.PARSE_FILE = S.CURFILE[0] = PATH; w = S.WORK = Log([0]); w.log = []; n = len(S.IMPORT_STACK); err = io.StringIO()
    with contextlib.redirect_stderr(err), contextlib.redirect_stdout(err):
        try:
            if mode == "strict": S.IMPORT_STACK.append(PATH); r = S.run(src)
            else: r = S.run_default(src, PATH)[0]
            r = ["!_" if S.is_unit(v) else S.show(v) for v in r]
        except (S.SignError, S.WorkLimit) as e: r = "ERR " + str(e)
        finally: del S.IMPORT_STACK[n:]
        S.print_notes()
    return r, err.getvalue(), sorted((int(a), int(v)) for a, v in S.MEMORY.items() if isinstance(v, int)), (w.log + [w[0]]) if mode == "strict" else None


BIG = ["9223372036854775807", "9223372036854775806", "4611686018427387904", "3037000500", "4294967296", "1000003"]
def expr(r, vs, deep, calls=()):
    k = r.random()
    if deep <= 0 or k < 0.25: return r.choice(vs) if r.random() < 0.7 else r.choice(BIG if r.random() < 0.25 else ["0", "1", "2", "3", "7", "63", "64"])
    if calls and k < 0.45:
        f, n = r.choice(calls); return "(%s %s)" % (f, " ".join("(%s)" % expr(r, vs, deep - 1) for _ in range(n)))
    if k < 0.5: return "(@(0x500000 + 0x8 * ((%s) %% 8)))" % r.choice(vs)
    return "(%s %s %s)" % (expr(r, vs, deep - 1, calls), r.choice(["+", "-", "*", "+", "-", "*", "/", "%", "<<", ">>", "&&", "||", ";;"]), expr(r, vs, deep - 1, calls))
def cond(r, vs, calls=()): return "%s %s %s" % (expr(r, vs, 1, calls), r.choice(["<", "<=", ">", ">=", "=", "!="]), expr(r, vs, 1))
def program(r):
    out = []; calls = []
    for i in range(r.randint(1, 3)):              # 戻りの無い関数。既定の行が無い物は `!_` を返しうる
        rows = ["\t%s : %s" % (cond(r, ["a", "b"], calls), expr(r, ["a", "b"], 2, calls)) for _ in range(r.randint(0, 2))]
        last = ["\t" + expr(r, ["a", "b"], 2, calls)] if not rows or r.random() < 0.7 else []
        out.append("f%d : a b ?\n%s\n" % (i, "\n".join(rows + last))); calls.append(("f%d" % i, 2))
    n = r.choice([3, 20, 300, 700]); w = "(0x500000 + 0x8 * (n %% 8)) # (%s)" % expr(r, ["n", "s"], 1)
    out.append("g : n s ?\n\tn <= 0 : s\n%s\tg (n - 1) (%s)\n" % ("\t(%s) & (%s) : g (n - 2) s\n" % (w, cond(r, ["n", "s"])) if r.random() < 0.5 else "", expr(r, ["n", "s"], 2, calls)))      # 末尾の輪
    out.append("h : n ?\n\tn <= 0 : %s\n\t%s (h (n - 1)) %s (%s)\n" % (expr(r, ["n"], 1), r.choice(["", "1 +", "2 *"]), r.choice(["+", "-", "*"]), expr(r, ["n"], 1, calls)))      # 入れ子
    out.append("e : n ?\n\tn < 2 : n\n\t(e (n - 1)) %s (e (n - 2))\n" % r.choice(["+", "-", "*"]))                                          # 二重の呼び
    tops = ["f%d %d %s" % (r.randrange(len(calls)), r.randint(0, 9), r.choice(BIG + ["5", "(0 - 3)"])) for _ in range(2)]
    return "\n".join(out + tops + ["g %d %d" % (n, r.randint(0, 5)), "h %d" % r.choice([3, 30, 400]), "e %d" % r.randint(5, 12), "@0x500008"]) + "\n"


FIX = {"深さの上限": "deep : n ?\n\tn = 0 : 0\n\t1 + (deep (n - 1))\n\ndeep 100\ndeep 100000\n", "止まらない輪": "lp : n ? lp n\n\nlp 3\n", "溢れる輪": "p : n s ?\n\tn = 0 : s\n\tp (n - 1) (s * 3)\n\np 10 1\np 100 1\n",
       "最後でない枝の輪": "q : n ?\n\tn > 0 : q (n - 1)\n\t5\n\nq 100\nq 20000\n", "負の端": "m : a b ? a - b\n\nm (0 - 9223372036854775807) 1\nm (0 - 9223372036854775806) 1\n", "器の `=`": "b : [~p] [~q] ?\n\tp = q : 1\n\t0\n\nc : [~p] [~q] ?\n\tp != q : 1\n\t0\n\nb (~[1 2]) [1 2]\nc (~[1 2]) [1 3]\n", "並び": "r : n [~s] ?\n\tn = 0 : s\n\tr (n - 1) (s~ (n * 4611686018427387904))\n\nr 3 1\n"}
WD = ["0x4", "0x4", "0x8", "0x2", "0x1", "0x3", "((0x4 * 1) | 4)"]          # 幅の倍数の物も、倍数でない物も
LST = ["[1 2 3]", "[1 2]", "[5 5 5 5]", "[9223372036854775807 1]", "7"]
def again(r):                                     # メモリを読む関数(引数は整数だけ。答えを覚える形)を、書き換えを挟んでもう一度呼ぶ: 古い答えを使い回さない
    p = r.choice(["4x00500100", "4x00500100", "0x500100", "8x00500100"]); rd = r.choice(["@(PB + (0x8 * n))", "(@(PB + 0x8)) + n", "@PB", "at2 PB n"]); call = ["q1 1", "q2 4", "q3 1"]
    return ["", "PB : %s" % p, "at2 : a n ? @(a + (0x8 * n))", "q0 : n ? %s" % rd, "q1 : n ? (q0 n) + (q0 (n + 1)) + (q0 n)", "q2 : n ?\n\tn < 1 : q0 1\n\t(q2 (n - 1)) + (q2 (n - 1))\n", "q3 : n ? (PB # ((@PB) + n)) | 0",
            *call, "(PB + 0x8) # 5", "(PB + 0x10) # 9", *call, "(PB + 0x8) # 6", *call, *call]
def lists(r):                                     # 器・番地を受ける関数。余る要素(R64)・器の `=`・番地をしまう書き込み・幅つき番地・連結
    fs = ["a1 : [x y] k ? x + y * k", "a1 : [x y z] k ? (x - y) * (z + k)", "a1 : [x ~xs] k ? x + ||xs|| * k", "a1 : [~xs] k ? (xs ' (k % 2)) + k"]
    gs = ["b1 : [~p] [~q] ?\n\tp %s q : 1\n\t0\n" % r.choice(["=", "==", "!="]), "b1 : [~p] [~q] ?\n\t||p|| %s ||q|| : p\n\tq\n" % r.choice(["<", "=", ">"]), "b1 : [~p] [~q] ? p~ q~", "b1 : [~p] [~q] ? p q", "b1 : [x ~xs] [~q] ? (q~ x) xs~"]
    hs = ["c1 : a v ? a # v", "c1 : a v ? @(a # v)", "c1 : a v ?\n\t(a # v) & (v > 2) : @a\n\ta + 0x8\n", "c1 : a v ? a # (a + 0x8)", "c1 : a v ?\n\tv <= 0 : @a\n\tc1 (a # (@a + v)) (v - 1)\n", "c1 : a v ?\n\ta > 0x500010 : v\n\tc1 (a + 0x8) (v * 3)\n", "c1 : a v ? (a + v)", "c1 : a v ?\n\ta = v : 1\n\t-v\n"]
    hs += ["c1 : a v ? @(a + (%s * v))" % r.choice(WD), "c1 : a v ? @(a - (%s * v))" % r.choice(WD), "c1 : a v ?\n\tv <= 0 : @(a + %s)\n\t((a + (%s * v)) # (v * %s)) : c1 a (v - 1)\n" % (r.choice(WD), r.choice(WD), r.choice(["70000", "(0 - 3)", "300", "v"])),
           "c1 : a v ? (a + (%s * v)) # v" % r.choice(WD), "c1 : a v ? (a %s a) + %s" % (r.choice("+-"), r.choice(WD)), "c1 : a v ? a - (0x400000 * v)", "c1 : a v ? (%s + a) # v" % r.choice(WD),
           "c1 : a v ?\n\tv <= 0 : a\n\tc1 (a %s %s) (v - 1)\n" % (r.choice("+-"), r.choice(WD)), "c1 : a v ?\n\t(a + %s) > a : @a\n\tv\n" % r.choice(WD)]      # 幅つきの番地の足し引き(R62)
    f, g, h = r.choice(fs), r.choice(gs), r.choice(hs); rec = "w : n [~s] ?\n\tn <= 0 : s\n\tw (n - 1) (s~ (n %s))\n" % r.choice(["* 4611686018427387904", "* 2", "+ ||s||", ""]); sm = "m : [x ~xs] ? x %s (m xs)" % r.choice(["+", "*", "-"])
    L = lambda: r.choice(LST)
    return "\n\n".join([f, g.rstrip("\n"), h.rstrip("\n"), rec.rstrip("\n"), sm]) + "\n\n" + "\n".join(["a1 %s %d" % (L(), r.randint(0, 5)), "b1 %s %s" % (L(), L()), "b1 [1 2] [1 2]", "c1 %s %d" % (r.choice(["0x500000", "4x00500000", "4x00500002", "2x00500006", "1x00500003", "8x00500000", "4x00500000", "4x00500000"]), r.randint(0, 5)), "w %d %s" % (r.choice([1, 2, 5]), L()), "m %s" % L(), "@0x500000"] + again(r)) + "\n"
def main():
    bad = []; r = random.Random(SEED); progs = list(FIX.items()) + [("乱数 %d" % i, (lists if i % 3 == 2 else program)(r)) for i in range(N)]
    for nm, src in progs:
        for mode, lim in (("strict", None), ("strict", r.choice([5, 40, 300, 2000])), ("check-int", None)) + ((("既定", None),) if "e : n" not in src and "* 3)\n\np" not in src else ()):      # 既定は桁無しなので、桁が爆発しうる物は除く
            a = go(src, mode, True, lim); b = go(src, mode, False, lim)
            if mode != "strict" and "resource-depth" in b[1]: continue                  # --check-int は既定と同じく、速い道なら上限より深く入れる
            if a != b: bad.append(nm); print("NG  %s %s 上限=%s\n%s\n速い道: %s\n普通の道: %s" % (nm, mode, lim, src, str(a)[:700], str(b)[:700])); break
    print("%s  速い道と普通の道が同じ(%d 本、速い道に乗った呼び %d 回)" % ("NG" if bad else "ok", len(progs), HITS[0]))
    if HITS[0] < 5 * N: bad.append("乗った数"); print("NG  速い道にほとんど乗っていない")
    src = "lp : n s ?\n\tn = 0 : s\n\tlp (n - 1) ((s + n) % 1000003)\n\nlp 400000 0\n"
    for mode in ("strict", "check-int"):
        t = time.time(); v = go(src, mode, True)[0]; t = time.time() - t; ok = v[-1] == str(sum(range(400001)) % 1000003) and t < 3; print("%s  %s: 40 万回の輪が 3 秒より速い(%.2f 秒)" % ("ok" if ok else "NG", mode, t))
        if not ok: bad.append(mode)
    print("落ちた: " + " ".join(bad[:20]) if bad else "全部通った"); os._exit(1 if bad else 0)


S.run_with_big_stack(main)
