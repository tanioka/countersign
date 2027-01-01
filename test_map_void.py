#!/usr/bin/env python3
"""test_map_void.py — 写像 `[F,] 並び` で、答えが `!_` の要素は、器に残らずに消える。インタープリタと機械語の両方で見る
【仕様】`[F,] a b` は `F a , F b`(R50)。`!_` の辺は積の単位で消え、辺が全部消えた鎖は `!_`(V4)。設計者のコンパイラ(alpha2/compiler)の試験も、素数だけを答える関数の写像を `2 3 5 …` と読む
- 例: 答えを名指しした例。--strict で、インタープリタ = 機械語 = 書いた答え
- 印字: std.sn の関数へ渡して印字した物。既定のモード
- 組: 写像 × 受ける物 × 使い方を、種を決めて選んだ物。答えが同じか、断るか
使い方: python3 test_map_void.py [例|印字|組] …"""
import contextlib, io, itertools, multiprocessing as mp, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import test_slots as T
import sign_asm as A, sign_interp as S, a64emu
EV = "ev : n ?\n\tn % 2 = 0 : n\n\n"; TL = "tl : [x ~r] ? r\n"; XS = "xs : (@0x10000) 5 8\n"; KP = "kp : c ? (c != \\a) & c\n"; DV = "dv : n ? 10 / n\n"
LN = "ln : [~v] ? ||v||\n"; SM = "sm : [x ~r] ?\n\t||r|| = 0 : x\n\tx + (sm r~)\n\n"; MEM = "0x10000 # %d\n"; FX = "f : x ?\n\tx > 5 : x\n\n"
PRIME = "prime : n d ?\n\td * d > n : n\n\tn %% d = 0 : 0\n\tprime n (d + 1)\n\np : n ? %s\n\n[p,] [2 ~ 30]"
CASE = [(EV + "[ev,] 1 2 3 4", "[2, 4]"), (EV + "||[ev,] 1 2 3 4||", "2"), (EV + "([ev,] 1 2 3 4) ' 1", "4"), (EV + "([ev,] 1 2 3 4) ' 2", "!_"), (PRIME % "(prime n 2 > 0) & n", "[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]"),
        # 全部消えれば `!_`: 足し算では単位、`|` では右、枝の条件では外れ、長さは 0
        ("[/ 0,] 1 2", "!_"), ("||[/ 0,] 1 2||", "0"), ("([/ 0,] 1 2) + 1", "1"), ("([/ 0,] 1 2) | 7", "7"), ("([/ 0,] 1 2) & 7", "!_"), ("f : n ? (([/ n,] 6 8) & 5) | 9\n\nf 0", "9"), ("f : n ? (([/ n,] 6 8) & 5) | 9\n\nf 2", "5"), (MEM % 1 + XS.replace("8", "7") + EV + "ys : [ev,] xs\ng : [~v] ?\n\tys : 5\n\t9\n\ng 1", "9"), (EV + "||[ev,] 1 3||", "0"),
        # 0 で割るのは一部の要素だけ
        ("[10 /,] 0 5 2", "[2, 5]"), ("([10 /,] 0 5 2) ' 0", "2"), ("||[10 %,] 0 5 0||", "1"), (MEM % 0 + "[6 /,] (@0x10000) 2 3", "[3, 2]"), (MEM % 0 + "f : n ? [/ n,] 6 8\n\n||f (@0x10000)||", "0"), (DV + "f : [~v] ? [dv,] v\n\nf 1 0 5", "[10, 2]"),
        # 何も受けなかった写像は、関数のまま残る(R95)。長さは `!_`
        (EV + TL + "||[ev,] (tl [1])||", "!_"), (MEM % 1 + XS.replace("8", "7") + EV + "||[* 10,] ([ev,] xs)||", "!_"), (EV + "[* 10,] ([ev,] 1 2 3 4)", "[20, 40]"), (MEM % 1 + XS.replace("8", "7") + EV + LN + "ln ([* 10,] ([ev,] xs))", "!_"), (EV + LN + "ln ([ev,] 1 3)", "0"),
        # `!_` の実引数は、写す前に消える。0 で割っても、答えの 0(`!_ / 0`)が残ることはない
        (MEM % 3 + FX + "u : x ? ||([/ 0,] 3 (f x))|| + 1\n\nu (@0x10000)", "1"), (MEM % 3 + FX + "u : x ? ([/ 0,] (f x) 3) && 6\n\nu (@0x10000)", "6"), (MEM % 3 + FX + "u : x ? ([/ 0,] (f x)) + 1\n\nu (@0x10000)", "1"), (MEM % 8 + FX + "u : x ? ||([- 1,] 3 (f x))|| + 1\n\nu (@0x10000)", "3"),
        # 並び・撒き・口への配り方: 残った要素だけが並ぶ
        (EV + "1 ([ev,] 1 2 3 4) 9", "[1, 2, 4, 9]"), (EV + SM + "sm ([ev,] 1 2 3 4)~", "6"), (EV + "[+] ([ev,] 1 2 3 4)~", "6"), (MEM % 4 + XS + EV + "add : a c ? a * 10 + c\n\nadd ([ev,] xs)~", "48"), (MEM % 3 + XS + EV + "add : a c ? a * 10 + c\n\nadd ([!= 5,] xs~)", "38"),
        (MEM % 4 + XS + EV + "one : v ? v\n\none ([ev,] xs~)", "[4, 8]"), (EV + "g : a [~r] ? a * 100 + ||r||\n\ng ([ev,] 1 2 3 4 6)", "202"), (EV + "q : [ev,] 1 2 3 4\nq ' 0", "2"), (EV + "q : [ev,] 1 2 3 4\n||q||", "2"),
        # 文字: 残った文字の文字列
        (KP + "[kp,] `banana`", "`bnn`"), (KP + "||[kp,] `banana`||", "3"), (KP + "([kp,] `banana`)~ `!`", "`bnn!`"), (KP + "||[kp,] `aaa`||", "0"), (KP + "s : `banana`\nr : [kp,] s\nr ' 0", "\\b"),
        # 64 bit からの溢れも `!_`
        ("[* 4611686018427387904,] 1 2", "[4611686018427387904]"), ("||[* 4611686018427387904,] 1 2 3||", "1"), ("([* 4611686018427387904,] 2 3) + 1", "1")]
PRINT = [("偶数だけ", EV + "print_int_list ([ev,] 1 2 3 4)", "[2 4]"), ("数えて足す", EV + SM + "println_int ||[ev,] 1 2 3 4||\nprintln_int (sm ([ev,] 1 2 3 4)~)", "2\n6\n"), ("歯抜けの文字", KP + "println ([kp,] `banana`)\nprint ([kp,] `aaa`)\nprintln ([kp,] `ab`)", "bnn\nb\n"),
         ("素数", (PRIME % "(prime n 2 > 0) & n").replace("[p,] [2 ~ 30]", "print_int_list ([p,] [2 ~ 30])"), "[2 3 5 7 11 13 17 19 23 29]"), ("0 で割る", "f : n ? [60 /,] n (n - 1) (n - 2)\n\nprint_int_list (f 2)\nprintln_int ||f 2||", "[30 60]2\n")]
# ---- 組
DEF = {"ev": EV, "ev2": "ev2 : n ? (n % 2 = 0) & n\n", "dv": DV, "inc": "inc : n ? n + 1\n", "mk": "mk : n ? [n (n + 1)]\n", "b": "b : n ?\n\tn > 0 : n (b (n - 1))~\n\t0\n\n", "tl": TL, "sm": SM, "ln": LN, "hd": "hd : [x ~r] ? x\n", "add": "add : a c ? a * 10 + c\n",
       "id": "id : [~v] ? v\n", "one": "one : v ? v\n", "g3": "g3 : a [~r] ? a * 100 + ||r||\n", "pk": "pk : v ?\n\tv : 1\n\t0\n\n", "xs": XS}
MAPS = ["[ev,]", "[ev2,]", "[dv,]", "[inc,]", "[/ 0,]", "[10 /,]", "[% 0,]", "[/ 2,]", "[> 4,]", "[!= 5,]", "[* 2,]"]
SRCS = ["1 2 3 4", "0 5", "(@0x10000) 4", "(@0x10000)", "xs", "(b 4)", "(b (@0x10000))", "[0 ~ 4]", "(tl xs)", "xs~", "(b 3)~", "(mk (@0x10000))", "[1 3]", "([ev,] xs)", "([10 /,] 0 5 2)"]
USES = ["M0", "||M||", "M ' 0", "M ' 1", "M ' -1", "||M ' 1~||", "M ' 1~", "[+] M~", "[+] M", "[<] M~", "sm M~", "sm M", "ln M~", "ln M", "hd M~", "hd M", "add M~", "add M", "g3 M~", "g3 M", "g3 1 M~", "g3 1 M", "id M~", "one M", "1 M 9", "1 M~ 9", "M~ 9", "M 9",
        "||1 M 9||", "M | 7", "M & 7", "M + 1", "M = 4", "M == (2 4)", "-M", "[* 10,] M", "[ev,] M", "[> 2,] M~", "||M|| + 1", "[||M|| 5]", "pk M", "id (1 M)"]
def prog(m, s, u, v):
    e = u.replace("M0", "%s %s" % (m, s)).replace("M", "(%s %s)" % (m, s)); ws = set(re.findall(r"[a-z]\w*", e))
    return MEM % v + "".join(d for k, d in DEF.items() if k in ws) + "\n" + e
def mixed(seed, n):
    P = list(itertools.product(MAPS, SRCS, USES)); r = random.Random(seed); r.shuffle(P)
    return [(prog(*p, r.choice((3, 4, 1))), None) for p in P[:n]]
def same(v): return re.sub(r"^\[([^,\[\]]*)\]$", r"\1", T.norm(v))      # 長さ 1 の器の印字 `[2]` と `2` は、写した数が 1 つの時の見せ方の違い
def go(p):
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()      # 働き手ごとに別のフォルダ
    src, want = p; w, c = T.interp(src + "\n"), T.comp(src + "\n"); no = c == "罠" or c.startswith("断り")
    return src, want, w, c, (want is None or T.norm(w) == T.norm(want)) and (want is None and no or same(w) == same(c)), no
def shown(p):
    """既定のモードで、印字を比べる"""
    name, src, want = p; d = tempfile.mkdtemp(); f = d + "/t.sn"; src = "std@~\n\n" + src + "\n"; open(f, "w", encoding="utf-8").write(src); open(d + "/std.sn", "w", encoding="utf-8").write(open(HERE + "/std.sn", encoding="utf-8").read())
    r = subprocess.run([sys.executable, HERE + "/sign_interp.py", f], capture_output=True, text=True, errors="replace", timeout=120, env={k: v for k, v in os.environ.items() if k != "SIGN_SHOW_LAST"}); o, e = io.StringIO(), io.StringIO(); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([f, "--no-lint"])
    if rc: return src, want, r.stdout, "断り " + e.getvalue()[:200], False, True
    m = a64emu.Emu(o.getvalue(), b"", 20_000_000); why = m.run(); c = m.out if isinstance(m.out, str) else bytes(m.out).decode("utf-8", "replace")
    return src, want, r.stdout, c + ("" if why == "ret" else " 止まった"), r.stdout == want == c and why == "ret", False
if __name__ == "__main__":
    what = sys.argv[1:] or ["例", "印字", "組"]; bad = 0; jobs = {"例": (go, CASE), "印字": (shown, PRINT), "組": (go, mixed(1, 500))}
    with mp.Pool(min(3, os.cpu_count() or 1), maxtasksperchild=60) as pool:
        for k in what:
            fn, src = jobs[k]; res = pool.map(fn, src, chunksize=4); ng = [r for r in res if not r[4]]; bad += len(ng); no = sum(r[5] for r in res)
            for s, want, w, c, _, _ in ng: print("NG  インタープリタ %r / 機械語 %r%s\n    %s" % (w, c[:200], "" if want is None else " / はず %r" % want, s.replace("\n", "\n    ")))
            if k == "組" and no > .25 * len(res): bad += 1; print("NG  断る形・止まる形が多すぎます: %d / %d" % (no, len(res)))
            print("%s: %d 件、違い %d、出せない %d" % (k, len(res), len(ng), no))
    print("全部 ok" if not bad else "NG(%d)" % bad); sys.exit(bad > 0)
