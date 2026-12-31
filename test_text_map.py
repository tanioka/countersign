#!/usr/bin/env python3
"""test_text_map.py — 文字列への写像 `[f,] s` と、計算した器を撒いて渡す `f (計算)~` を、書き換えなくても機械語へ出せるか。出した答えがインタープリタと同じか(sign_last.py)
- 本: 初めて書く人の源のうち、断っていた 11 本。印字が同じ
- 表: 源 × 関数 × 使い方。答えが同じか、断るか、知らせて止まる(写した答えに `!_` がある時だけ)
- 重: 写像・撒き・文字列の並びを重ねた乱数
- 穴: 写した答えの文字が `!_` の時。じかに println へ渡せば読み飛ばし、ほかの所では知らせて止まる
- 直: 一緒に直した違い(写像の答えと文字列の比べ・器の繰り返しを写す写像・無い文字の書き込み・種類を決める途中で文字列に広げた枝)と、文字の並び `\\a , \\b` は文字列
- 断: 器の入った器を撒く・前の実引数が `!_` になりうる、などは直さない(直すと答えが変わる)
使い方: python3 test_text_map.py [本|表|重|穴|直|断] …"""
import contextlib, io, itertools, multiprocessing as mp, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import test_slots as T
import sign_asm as A, sign_interp as S, a64emu
STOP = "sign: stopped: in a map over text"
SUM = "sum : [~v] ? [+] v~\n"; M23 = "m : [1 2 3] , [4 5 6]\n"; LEN = "len : [~s] ? ||s||\n"
BOOK = [("評価を並べる", "grade : p ?\n\tp >= 80 : \\A\n\tp >= 60 : \\B\n\t\\C\n\nprintln ([grade,] (90 70 50))", "ABC\n"), ("大文字", "up : c ? (c >= \\a & c <= \\z) & (c - 32) | c\n\nprintln ([up,] `Hello`)", "HELLO\n"),
        ("行の和", M23 + SUM + "println_int (sum (m ' 0)~)\nprintln_int (sum (m ' 1)~)", "6\n15\n"), ("母音を数える", "vowel : c ? (c = \\a | c = \\e | c = \\i | c = \\o | c = \\u) & 1 | 0\n" + SUM + "count : [~s] ? sum ([vowel,] s)~\n\nprintln_int (count `education`~)", "5\n"),
        ("文字の番号", "code : c ? c - \\0\n\nprint_int_list ([code,] `0123`)", "[0 1 2 3]"), ("内積", "xs : 1 2 3\nys : 4 5 6\nd : i ? (xs ' (i)) * (ys ' (i))\n" + SUM + "\nprintln_int (sum ([d,] [0 ~ 2])~)", "32\n"),
        ("シーザー暗号", "shift : c ? c + 3\n\nprintln ([shift,] `abc`)", "def\n"), ("シーザー暗号(回り込み)", "shift : c ? (c + 3 > \\z) & (c - 23) | c + 3\n\nprintln ([shift,] `xyz`)", "abc\n"),
        ("文字列から文字を除く", "keep : c ? (c != \\a) & c\n\nprintln ([keep,] `banana`)", "bnn\n"), ("積み木", "push : x [~s] ? x s~\ntop : [x ~s] ? x\n\ns1 : push 3 (push 2 [1])~\nprintln_int (top s1~)", "3\n"),
        ("文字列のリストの長さ", "ws : `ab` , `cde` , `f`\n" + LEN + "println_int (len (ws ' 1)~)", "3\n")]
# ---- 表
RV = "rv : [x ~r] ?\n\t||r|| = 0 : x\n\t(rv r) x\n\n"; MK = "mk : n ?\n\tn > 0 : (\\a + n) (mk (n - 1))\n\t\\z\n\n"
TEXT = [("", "`abca`"), ("s : `hello`\n", "s"), ("s : `hello`\n", "(s ' [1 ~ 3])"), ("s : `hel`\n", "(s~ `lo`)"), (MK, "(mk 3)"), (None, "q")]
NUMS = [("", "(90 70 50)"), ("xs : 95 60 85 20\n", "xs"), ("", "[78 ~ 81]")]
TF = [("up : c ? c - 32\n", "[up,]"), ("kp : c ? (c != \\a) & c\n", "[kp,]"), ("sw : c ?\n\tc = \\a : \\o\n\tc\n\n", "[sw,]"), ("cd : c ? c - \\a\n", "[cd,]"), ("dg : c ? (c < \\e) & (c - \\a)\n", "[dg,]"), ("", "[+ 1,]"), ("", "[- \\a,]"), ("", "[> \\b,]")]
NF = [("gr : p ?\n\tp >= 80 : \\A\n\t\\C\n\n", "[gr,]"), ("ch : p ? \\0 + (p / 10)\n", "[ch,]"), ("gk : p ? (p >= 60) & \\P\n", "[gk,]")]
USE = [("", "M"), ("", "||M||"), ("", "M ' 1"), ("", "M ' [1 ~ 2]"), ("tl : [x ~r] ? r\n", "tl M"), ("ln : [~r] ? ||r||\n", "ln M~"), ("", "M~ M~"), ("", "M~ `!`"), ("t : M\n", "t ' 0"), (RV, "rv M"), ("", "M = M"), ("", "M = `BCDB`"), ("", "[+] M~"), ("", "F M")]
def table():
    for (S1, F1), k in zip(((TEXT, TF), (NUMS, NF)), (3, 1)):
        for i, ((sd, s), (fd, f), (ud, u)) in enumerate(itertools.product(S1, F1, USE)):
            if i % k: continue                                  # 文字列の方は 3 つに 1 つ
            m = "(%s %s)" % (f, s); e = u.replace("M", m).replace("F ", f + " ")
            if sd is not None: yield sd + fd + ud.replace("M", m) + "\n" + e, None
            elif "M" not in ud: yield fd + ud + "go : [~q] ? %s\n\ngo `hello`" % e, None
# ---- 重(撒いて渡す形・写像・文字列の並びの乱数)
CON = {"sum": ("[~v]", "[+] v~", "n"), "ln": ("[~v]", "||v||", "n"), "hd": ("[x ~v]", "x", "e"), "tl": ("[x ~v]", "v", "l"), "ad": ("a [~v]", "a + ||v||", "n"), "adh": ("a [x ~v]", "(a * 100) + x", "n"), "id": ("[~v]", "v", "l"), "app": ("a [~v]", "v~ a", "l"), "cn": ("[~v]", "([+] v~) + ||v||", "n")}
TCON = {k: CON[k] for k in ("ln", "hd", "tl", "id", "app")}; TCON.update({"rv": ("[x ~v]", None, "l"), "qt": ("[~v]", "\\< v~ \\>", "l")})
EL = {"nn": {"sq": "x * x", "hl": "(x > 2) & x", "od": "((x % 2) = 1) & (x * 10)", "df": "10 / (x - 2)"}, "cc": {"up": "x - 32", "kp": "(x != \\b) & x", "sw": "((x = \\a) & \\z) | x"}, "cn": {"cd": "x - \\a", "dg": "(x < \\d) & (x - \\a)"}, "nc": {"ch": "\\a + x", "gk": "(x >= 2) & \\Q"}}
DEFS = {"xs": "xs : 3 1 4 1", "m": "m : [1 2 3] , [4 5]", "s": "s : `abcab`", "ws": "ws : `bca` , `ad`", "mk": "mk : n ?\n\tn > 0 : n (mk (n - 1))~\n", "mt": "mt : n ?\n\tn > 1 : (\\a + n) (mt (n - 1))\n\t\\b\n"}
def layered(seed, N):
    R = random.Random(seed)
    def pick(k, use): f = R.choice(sorted(EL[k])); use.add(f); return f
    def name(n, use): use.add(n); return n
    def nums(d, use):
        k = R.randrange(11 if d else 6)
        return ("(%s)" % " ".join(str(R.randrange(1, 6)) for _ in range(R.randrange(2, 5))) if k == 0 else name("xs", use) if k == 1 else "(%s ' %d)" % (name("m", use), R.randrange(2)) if k == 2 else "[%d ~ %d]" % (R.randrange(1, 3), R.randrange(3, 6)) if k == 3
                else "(%s %d)" % (name("mk", use), R.randrange(4)) if k == 4 else "(%s ' [1 ~ 2])" % name("xs", use) if k == 5 else "([%s,] %s)" % (pick("nn", use), nums(d - 1, use)) if k in (6, 7) else "([%s,] %s)" % (R.choice(["* 2", "- 1", "> 2", "/ 2", "<= 3"]), nums(d - 1, use)) if k == 8
                else "([%s,] %s)" % (pick("cn", use), text(d - 1, use)) if k == 9 else "(%s %s%s)" % (name(R.choice(["tl", "id"]), use), nums(d - 1, use), R.choice(["", "~"])))
    def text(d, use):
        k = R.randrange(11 if d else 5)
        return ("`%s`" % "".join(R.choice("abcde") for _ in range(R.randrange(2, 5))) if k == 0 else name("s", use) if k == 1 else "(%s ' %d)" % (name("ws", use), R.randrange(2)) if k == 2 else "(%s %d)" % (name("mt", use), R.randrange(1, 4)) if k == 3 else "(%s ' [1 ~ 2])" % name("s", use) if k == 4
                else "([%s,] %s)" % (pick("cc", use), text(d - 1, use)) if k in (5, 6) else "([%s,] %s)" % (R.choice(["+ 1", "> \\b", "!= \\a"]), text(d - 1, use)) if k == 7 else "([%s,] %s)" % (pick("nc", use), nums(d - 1, use)) if k == 8
                else "(%s~ %s%s)" % (text(d - 1, use), text(0, use), R.choice(["", "~"])) if k == 9 else "(%s %s%s)" % (name(R.choice(["rv", "qt", "tl", "id"]), use), text(d - 1, use), R.choice(["", "~", "~"])))
    for _ in range(N):
        use = set(); t = R.random() < .6; src = (text if t else nums)(2, use); C = TCON if t else CON; f = R.choice(sorted(C)); use.add(f); ps, body, rk = C[f]
        e = "%s %s%s%s" % (f, ((R.choice(["\\y", "\\z"]) if t else str(R.randrange(1, 9))) + " ") * ps.startswith("a "), src, R.choice(["", "~", "~", "~"])); w = R.randrange(6); go = []
        if w == 0 and rk == "l": e = "||%s||" % e
        if w == 1: e = "(%s) | %s" % (e, "\\n" if t and rk != "n" else "77")
        if w == 2 and rk == "l": e = "(%s)~ %s" % (e, "`!`" if t else "9")
        if w in (3, 4): go = ["go : [~q] ? " + e.replace(src, "q", 1)]; e = "go " + src
        ds = [DEFS[u] for u in DEFS if u in use] + ["%s : x ? %s" % (n, b) for M in EL.values() for n, b in M.items() if n in use]
        ds += [RV.rstrip("\n") + "\n" if n == "rv" else "%s : %s ? %s" % (n, p, b) for n, (p, b, _) in {**CON, **TCON}.items() if n in use]
        yield "\n".join(ds + go) + "\n\n" + e, None
# ---- 穴・直・断
KP = "kp : c ? (c != \\a) & c\n\n"; UP = "up : c ? c - 32\n\n"
HOLE = [(KP + "r : [kp,] `banana`\n||r||", STOP), (KP + "([kp,] `banana`) ' 0", STOP), (KP + LEN + "len ([kp,] `banana`)", STOP), (KP + "([kp,] `banana`)~ `!`", STOP), (UP + "||[up,] `a b`||", STOP), (KP + "||[kp,] `bond`||", "4"),
        (KP + LEN + "len ([kp,] `banana`)~", "3"), (KP + RV + "rv ([kp,] `banana`)~", "`nnb`"), ("||[> \\m,] `banana`||", "2")]
SHOW = [("歯抜け", KP + "println ([kp,] `banana`)\nprint ([kp,] `aaa`)\nprintln ([kp,] `aaa`)\nprintln ([kp,] `ab`)", "bnn\n\nb\n"), ("空白は 32 を引くと無い文字", UP + "println ([up,] `a b`)", "AB\n"),
        ("出すだけの名前と関数", KP + "r : [kp,] `banana`\ncl : [~s] ? [kp,] s\n\nprintln r\nprintln (cl `aab`)\nprintln ([kp,] `aaa`)~", "bnn\nb\n\n")]
MEND = [("([+ 1,] `abca`) = `bcdb`", "`bcdb`"), ("s : `abca`\n`bc` = ([> \\a,] s)", "`bc`"), (UP + "([up,] `ab`) = `AB`", "`AB`"), (UP + "([up,] `ab`) = `AC`", "__"), ("([* 2,] 1 2) = (2 4)", "__"), ("([* 2,] 5) = 10", "__"), (RV + "rv ([- \\a,] `abca`)", "[0, 2, 1, 0]"),
        ("rp : n ? [n 1] * 2\nnx : n ? n + 1\n\n[nx,] (rp 3)", "[4, 2, 4, 2]"), ("0x10000 # 3\nrp : n ? [n 1] * 2\n\n[+ 1,] (rp (@0x10000))", "[4, 2, 4, 2]"),
        ("0x10000 # 65\n0x10000 # (`abc` ' 9)\n@0x10000", "65"), ("tl : [x ~r] ? r\n\ntl (\\a , \\b , \\c)", "`bc`"), (UP + "[up,] \\a \\b", "`AB`")]
KEEP = [("m : [1 2 3] , [4 5 6]\nid : [~v] ? ||v||\n\n(id m~) + (id m)", "8"), ("dv : x ? 6 / (x - 2)\n" + LEN + "\n(len ([dv,] 1 2 3)) + (len ([dv,] 1 2 3)~)", "5"), ("ad : a [~v] ? a + ||v||\nmk : n ? [n (n + 1)]\nev : x ? (x % 2 = 0) & x\n\nad (ev 3) (mk 7)~", "8"), ("dup : c ? c c\n\n||[dup,] `ab`||", "2"),
        ("s : `hello`\n" + UP + "r : [up,] (s ' [8 ~ 9])\n\n||r||", "__"), ("s : `hello`\ndg : c ? (c < \\e) & (c - \\a)\ngo : [~q] ? [dg,] q\n\n||go (s ' 1)||", "1"), (LEN + "mk : n ? [n (n + 1)] , [n n]\nap : f n ? len (@f n)~\n\nap $mk 3", "4")]
def same(v): return re.sub(r"^`(.)`$", r"\\\1", T.norm(v))      # 長さ 1 の文字列と文字は、出した字が同じ
def go(p):
    if getattr(T, "PID", None) != os.getpid(): T.PID = os.getpid(); T.D = tempfile.mkdtemp()      # 働き手ごとに別のフォルダ
    src, want = p[:2]; w, c = T.interp(src + "\n"), T.comp(src + "\n"); stop = c.startswith(STOP); no = c == "罠" or c.startswith("断り")
    if want == STOP: return src, want, w, c, stop, False
    if stop: ok = want is None and ("__" in T.interp(src + "\n") or bool(re.search(r"kp|gk|up|ch|\[\+ 1|\[-", src)))      # 止まるのは、写した答えに `!_` がありうる源だけ
    else: ok = (want is None or same(w) == same(want)) and (no and (want is None or len(p) > 2) or same(w) == same(c))
    return src, want, w, c, ok, no or stop
def shown(p):
    """既定のモードで、印字を比べる"""
    name, src, want = p; d = tempfile.mkdtemp(); f = d + "/t.sn"; src = "std@~\n\n" + src + "\n"; open(f, "w", encoding="utf-8").write(src); open(d + "/std.sn", "w", encoding="utf-8").write(open(HERE + "/std.sn", encoding="utf-8").read())
    r = subprocess.run([sys.executable, HERE + "/sign_interp.py", f], capture_output=True, text=True, errors="replace", timeout=120, env={k: v for k, v in os.environ.items() if k != "SIGN_SHOW_LAST"}); o, e = io.StringIO(), io.StringIO(); A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([f, "--no-lint"])
    if rc: return src, want, r.stdout, "断り " + e.getvalue()[:200], False, True
    m = a64emu.Emu(o.getvalue(), b"", 20_000_000); why = m.run(); c = m.out if isinstance(m.out, str) else bytes(m.out).decode("utf-8", "replace")
    return src, want, r.stdout, c + ("" if why == "ret" else " 止まった"), r.stdout == want == c and why == "ret", False
if __name__ == "__main__":
    what = sys.argv[1:] or ["本", "表", "重", "穴", "直", "断"]; bad = 0
    jobs = {"本": (shown, BOOK), "表": (go, list(table())), "重": (go, [p for i in (1, 2) for p in layered(i, 160)]), "穴": (go, HOLE), "直": (go, MEND), "断": (go, [(s_, w_, "断ってもよい") for s_, w_ in KEEP])}
    with mp.Pool(min(3, os.cpu_count() or 1), maxtasksperchild=60) as pool:
        for k in what:
            fn, src = jobs[k]; res = pool.map(fn, src, chunksize=4) + (pool.map(shown, SHOW) if k == "穴" else []); ng = [r for r in res if not r[4]]; bad += len(ng); no = sum(r[5] for r in res)
            for s, want, w, c, _, _ in ng: print("NG  インタープリタ %r / 機械語 %r%s\n    %s" % (w, c[:200], "" if want is None else " / はず %r" % want, s.replace("\n", "\n    ")))
            if k in ("表", "重") and no > .3 * len(res): bad += 1; print("NG  断る形・止まる形が多すぎます: %d / %d" % (no, len(res)))
            print("%s: %d 件、違い %d、出せない・止まる %d" % (k, len(res), len(ng), no))
    print("全部 ok" if not bad else "NG(%d)" % bad); sys.exit(bad > 0)
