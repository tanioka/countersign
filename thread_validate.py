"""thread_validate.py — `!_` かの確かめを飛ばす段(sign_thread.py)の前と後を、関数ごとに Lean の検査(formal/divmagic/Thread.lean の check)に渡す。

使い方: python3 thread_validate.py 〈プログラム.sn〉…
段が使った事実は見ない。前と後の命令の列だけから、2 つを並べて歩く対応の表(証明書)を作り直し、Lean が `check … = true` を判定する
(thread_ok により、終わるかどうか・終わり方・終わった時の状態が同じ)。
"""
import contextlib, io, os, re, shutil, subprocess, sys, tempfile
import sign_asm, sign_thread
from early_validate import split, code
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
THEORY = os.path.join(HERE, "formal", "divmagic", "Thread.lean")
M64 = (1 << 64) - 1; MIN = 1 << 63; TMP = 0x1fe00; ALL = (1 << 31) - 1
CC = {"cs": "hs", "cc": "lo"}; CCS = {"eq", "ne", "lt", "ge", "gt", "le", "lo", "hs", "hi", "ls", "vs", "vc", "mi", "pl"}
PUR = {"add", "sub", "mul", "lsl", "lsr", "asr", "and", "orr", "eor", "neg", "mvn", "smulh", "umulh", "smull", "umull", "sbfx", "ubfx", "sdiv", "udiv", "madd", "msub", "sxtw", "adrp", "adr", "movn"}
FLAGR = {"cset", "csetm", "csel", "csinc", "csinv", "csneg", "cneg", "cinc", "ccmp", "ccmn", "adc", "sbc"}
FLAGW = {"cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp", "adds", "subs", "ands"}


class Bad(Exception): pass


def opd(o):
    """項 → ("r", n)・("i", v)。ほかは None"""
    if re.fullmatch(r"x([12]?\d|30)", o): return ("r", int(o[1:]))
    if o == "xzr": return ("i", 0)
    if re.fullmatch(r"#-?(0x[0-9a-fA-F]+|\d+)", o): return ("i", int(o[1:], 0) & M64)
    return None
def regs(c): return sum(1 << n for n in {int(x) for x in re.findall(r"(?<![\w.:])[xw](\d+)\b", c)})


def entries(lines, label):
    """ほかの関数から呼ばれうる札(`.` で始まらない物)のうち、label のほかの物"""
    return [l[:-1] for l in map(code, lines) if re.fullmatch(r"[A-Za-z_$][\w.$]*:", l) and l[:-1] != label]


def program(lines, label, tag):
    """アセンブリの列 → 模型の命令の並び(飛び先は番号)。tag は、名前だけの命令の番号(前と後で同じ文なら同じ番号)"""
    cs = [code(l) for l in lines]; cs = [c for c in cs if c]; label, _, entry = label.partition("@"); cs = cs[cs.index(label + ":"):]; cs = (["b " + entry] if entry else []) + cs; out = []; where = {}; fix = []
    def T(s): return tag.setdefault(s, len(tag))
    known = {}; done = 0                                # この一続きで入れた字面(movk で継ぎ足す大きな字面を、1 つの字面として見る)
    for c in cs:
        for x in out[done:]:
            if x[0] in ("mov", "pur"): known.pop(x[1] if x[0] == "mov" else x[3], None)
            if x[0] == "act": known = {d: v for d, v in known.items() if not x[3] >> d & 1}
            if x[0] == "mov" and x[2][0] == "i": known[x[1]] = x[2][1]
        done = len(out)
        if c.endswith(":"): where[c[:-1]] = len(out); known = {}; continue
        mn, p = split(c)
        if mn.startswith("."): raise Bad("指示 " + c)
        if mn == "ret": out.append(("hlt", T("ret"))); continue
        if mn == "br": out += [("act", T(c), regs(c), 0, False, False), ("hlt", T("br"))]; continue
        if mn == "b": out.append(("b", p[0])); continue
        if mn[:2] == "b.":
            k = CC.get(mn[2:], mn[2:])
            if k not in CCS: raise Bad("条件 " + c)
            out.append(("bcc", k, p[0])); continue
        if mn in ("cbz", "cbnz", "tbz", "tbnz"): out.append(("br", T(mn + " " + ", ".join(p[:-1])), regs(" ".join(p[:-1])), p[-1])); continue
        if mn in ("bl", "blr"): out.append(("act", T(c), ALL & ~TMP | (regs(c) if mn == "blr" else 0), 0x7ffff | 1 << 30, False, True)); continue
        d = opd(p[0]) if p else None
        if mn in ("mov", "movz") and d and d[0] == "r":
            o = opd(p[1])
            if len(p) == 3: m = re.fullmatch(r"lsl #(\d+)", p[2]); o = ("i", o[1] << int(m.group(1)) & M64) if m and o and o[0] == "i" else None
            if o: out.append(("mov", d[1], o)); continue
        if mn == "cmp" and len(p) == 2 and opd(p[0]) and opd(p[1]): out.append(("cmp", opd(p[0]), opd(p[1]))); continue
        if mn == "ccmp" and p[0] == "xzr" and p[2] == "#1" and opd(p[1]) and opd(p[1])[0] == "r" and CC.get(p[3], p[3]) in CCS: out.append(("ccn", opd(p[1])[1], CC.get(p[3], p[3]))); continue
        if mn in PUR and d and d[0] == "r" and "sp" not in p and "[" not in c: out.append(("pur", T(c), regs(" ".join(p[1:])), d[1])); continue
        if mn == "movk" and d and d[1] in known:
            q = int(p[2][5:]) if len(p) == 3 else 0; out.append(("mov", d[1], ("i", known[d[1]] & ~(0xFFFF << q) & M64 | int(p[1][1:], 0) << q))); continue
        if mn == "movk" and d: out.append(("pur", T(c), 1 << d[1], d[1])); continue
        # ほかの全部: 書く先の分かる形は、そこだけを書く。分からなければ、全部を読み書きするとする
        rf, wf = mn in FLAGR, mn in FLAGW; back = regs(re.search(r"\[(x\d+)", c).group(1)) if "[" in c and ("!" in c or c[-1] != "]") and re.search(r"\[(x\d+)", c) else 0
        if mn in sign_thread._NOWRITE: out.append(("act", T(c), regs(c), back, rf, wf)); continue
        if mn == "ldp": out.append(("act", T(c), regs(", ".join(p[2:])), regs(", ".join(p[:2])) | back, rf, wf)); continue
        if mn in sign_thread._KNOWN or mn in ("mov", "csetm"): out.append(("act", T(c), regs(", ".join(p[1:])), regs(p[0]) | back, rf, wf)); continue
        out.append(("act", T(c), ALL, ALL, True, True))
    n = len(out); ext = {}
    res = []
    for x in out:
        if x[0] in ("b", "bcc", "br"):
            t = x[-1]
            if t not in where:
                if t not in ext: ext[t] = n + len(ext)
                where_ = ext[t]
            else: where_ = where[t]
            x = x[:-1] + (where_,)
        res.append(x)
    return res + [("hlt", T("外へ " + t)) for t in ext]


# ---- 分かっている事(Lean の側の定義と同じ規則)。K: レジスタ → ("eq", v)・("nm",)。F: None・("nm", n)・("cmp", a, b)
def get(K, o): return ("eq", o[1]) if o[0] == "i" else K.get(o[1])
def dec2(K, a, b):
    x, y = get(K, a), get(K, b)
    if x and y and x[0] == y[0] == "eq": return x[1] == y[1]
    if x and y and {x, y} == {("nm",), ("eq", MIN)}: return False
    return None
def kill(S, K): return {n: f for n, f in K.items() if not S >> n & 1}
def killF(S, F):
    if F is None: return None
    if F[0] == "nm": return None if S >> F[1] & 1 else F
    return None if any(o[0] == "r" and S >> o[1] & 1 for o in F[1:]) else F
def refine(K, F, c, taken):
    if F is None: return K
    def add(n, f): return K if K.get(n, ("",))[0] == "eq" and f == ("nm",) else {**K, n: f}
    if F[0] == "nm": return add(F[1], ("nm",)) if c == "vs" and not taken or c == "vc" and taken else K
    if c not in ("eq", "ne"): return K
    same = (c == "eq") == taken
    for x, y in (F[1:], F[:0:-1]):
        g = get(K, y)
        if x[0] == "r" and g and g[0] == "eq": return add(x[1], g) if same else add(x[1], ("nm",)) if g[1] == MIN else K
    return K
def meet(a, b):
    D, fd, K, F = a; D2, fd2, K2, F2 = b; out = {}
    for n, f in K.items():
        g = K2.get(n)
        if f == g: out[n] = f
        elif f and g and all(x != ("eq", MIN) for x in (f, g)): out[n] = ("nm",)
    return D | D2, fd or fd2, out, F if F == F2 else None


def options(P, Q, i, j, st):
    """節 (i, j) で使える規則 [(規則, 次の節の並び [(i, j, 状態)], 目印か)]。目印 = 作業用でない所が並んだ(ここまで来れば、並べ方は合っている)"""
    D, fd, K, F = st; p, q = P[i], Q[j]; out = []
    if p[0] == "b": return [("p", [(p[1], j, st)], False)]
    if q[0] == "b": return [("q", [(i, q[1], st)], False)]
    same = p == q if p[0] not in ("bcc", "br") else p[:-1] == q[:-1]
    bit = lambda o: o[0] == "r" and D >> o[1] & 1
    if p[0] in ("mov", "pur"):
        d = p[1] if p[0] == "mov" else p[3]; S = 1 << d; g = get(K, p[2]) if p[0] == "mov" else None; K2 = kill(S, K); F2 = killF(S, F)
        if g: K2 = {**K2, d: g}
        if same and not (bit(p[2]) if p[0] == "mov" else p[2] & D): out.append(("m", [(i + 1, j + 1, (D & ~S, fd, K2, F2))], not S & TMP))
        if S & TMP: out.append(("p", [(i + 1, j, (D | S, fd, K2, F2))], False))
    elif p[0] == "cmp":
        if same and not bit(p[1]) and not bit(p[2]): out.append(("m", [(i + 1, j + 1, (D, False, K, p))], False))
        out.append(("p", [(i + 1, j, (D, True, K, p))], False))
    elif p[0] == "bcc":
        if same and not fd: out.append(("m", [(p[2], q[2], (D, False, refine(K, F, p[1], True), F)), (i + 1, j + 1, (D, False, refine(K, F, p[1], False), F))], True))
        if F and F[0] == "cmp" and p[1] in ("eq", "ne"):
            z = dec2(K, F[1], F[2])
            if z is not None: out.append(("p", [(p[2] if (p[1] == "eq") == z else i + 1, j, st)], False))
    elif same:
        if p[0] == "ccn" and not fd and not D >> p[1] & 1: out.append(("m", [(i + 1, j + 1, (D, False, K, ("nm", p[1])))], True))
        if p[0] == "br" and not p[2] & D: out.append(("m", [(p[3], q[3], st), (i + 1, j + 1, st)], True))
        if p[0] == "act" and not p[2] & D and not (p[4] and fd): out.append(("m", [(i + 1, j + 1, (D & ~p[3], not p[5] and fd, kill(p[3], K), None if p[5] else killF(p[3], F)))], True))
        if p[0] == "hlt": out.append(("m", [], True))
    return out


def reach(P, Q, i, j, st, n, left):
    """ここから先で、目印が left 個出るまで(か n 命令先まで)並べられるか"""
    for _, nx, anchor in options(P, Q, i, j, st):
        k = left - anchor
        if k == 0 or n == 0 or not nx or all(reach(P, Q, *x, n - 1, k) for x in nx): return True
    return False


def go(P, Q, i, j, st):
    """節 (i, j) の規則と、次の節の並び。幾つか使えるなら、先で並ぶ物を選ぶ(作業用の字面は、目印 1 つ先まででは取り違えることがあるので 3 つ先まで見る)"""
    os_ = options(P, Q, i, j, st)
    for r, nx, anchor in os_:
        if len(os_) == 1 or all(reach(P, Q, *x, 24, 3) for x in nx): return r, nx
    raise Bad("並ばない: 前の %d %r と後の %d %r" % (i, P[i], j, Q[j]))


def cert(label, a, b):
    """段の前の列 a と後の列 b から、Lean に渡す (P, Q, N) の文を作る。対応が作れなければ Bad"""
    tag = {}; P, Q = program(a, label, tag), program(b, label, tag); at = {(0, 0): (0, False, {}, None)}; work = [(0, 0)]; n = 0
    while work:
        x = work.pop(); n += 1
        if n > 200000: raise Bad("終わらない")
        if x[0] >= len(P) or x[1] >= len(Q): raise Bad("列の外へ出る")
        for i, j, st in go(P, Q, *x, at[x])[1]:
            new = st if (i, j) not in at else meet(at[i, j], st)
            if (i, j) not in at or new != at[i, j]: at[i, j] = new; work.append((i, j))
    ks = [(0, 0)] + [k for k in at if k != (0, 0)]; no = {k: z for z, k in enumerate(ks)}; rule = {k: go(P, Q, *k, at[k]) for k in ks}; fuel = {}
    def fu(k, seen=()):
        if k in fuel: return fuel[k]
        if k in seen: raise Bad("片方だけが回り続ける")
        r, nx = rule[k]; fuel[k] = 0 if r == "m" else 1 + fu((nx[0][0], nx[0][1]), seen + (k,)); return fuel[k]
    for k in ks: fu(k)
    O = lambda o: "(.r %d)" % o[1] if o[0] == "r" else "(.i 0x%x#64)" % o[1]
    B = lambda x: str(bool(x)).lower()
    def ins(x):
        k = x[0]
        if k == "mov": return ".mov %d %s" % (x[1], O(x[2]))
        if k == "pur": return ".pur %d 0x%x %d" % x[1:]
        if k == "cmp": return ".cmp %s %s" % (O(x[1]), O(x[2]))
        if k == "ccn": return ".ccn %d .%s" % x[1:]
        if k == "bcc": return ".bcc .%s %d" % x[1:]
        if k == "br": return ".br %d 0x%x %d" % x[1:]
        if k == "act": return ".act %d 0x%x 0x%x %s %s" % (*x[1:4], B(x[4]), B(x[5]))
        return ".%s %d" % x
    def nd(k):
        D, fd, K, F = at[k]; r, nx = rule[k]; s = [no[y[0], y[1]] for y in nx] + [0, 0]
        ks_ = ", ".join("(%d, %s)" % (q, ".nm" if f[0] == "nm" else ".eq 0x%x#64" % f[1]) for q, f in sorted(K.items()))
        fs = ".none" if F is None else ".nm %d" % F[1] if F[0] == "nm" else ".cmp %s %s" % (O(F[1]), O(F[2]))
        return "⟨%d, %d, 0x%x, %s, [%s], %s, %d, .%s, %d, %d⟩" % (*k, D, B(fd), ks_, fs, fuel[k], r, s[0], s[1])
    def tree(xs): return ".nil" if not xs else "(.node %s\n    (%s) %s)" % (tree(xs[1::2]), xs[0], tree(xs[2::2]))      # Thread.lean の T.get の並べ方
    return tuple(tree(list(map(f, xs))) for f, xs in ((ins, P), (ins, Q), (nd, ks)))


def capture(path, *flags):
    """プログラムを訳し、段が変えた関数の (名前, 前, 後) を集める"""
    got = []; f0 = sign_thread.thread
    def hook(lines, label, *t):
        a = list(lines); r = f0(lines, label, *t)
        if r != a: got.append((label, a, list(r)))
        if r != a: got.extend(("%s@%s" % (label, e), a, list(r)) for e in entries(a, label))      # 再帰の時だけ使う入口など、2 つ目からの入口
        return r
    sign_thread.thread = hook; t0 = sign_asm.THREAD[0]; sign_asm.THREAD[0] = True
    try:
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): sign_asm.main([path, "--no-lint", *flags])
    except SystemExit: pass
    finally: sign_thread.thread = f0; sign_asm.THREAD[0] = t0
    return got


NODES = 3000                                   # これより大きい表は Lean に渡さない(記憶が 8 GB では足りない)。渡さなかった関数は、名前を出す
def nodes(c): return c[2].count("⟨")
def prove(certs, batch=3000):
    """(名前, (P, Q, N), 期待) の並びを Lean に判定させる。(全部そのとおりか, Lean の出力)。表の大きさの和が batch を超えない組に分けて渡す(記憶を使い過ぎない)"""
    groups = []
    for x in certs:
        if groups and sum(nodes(y[1]) for y in groups[-1]) + nodes(x[1]) <= batch: groups[-1].append(x)
        else: groups.append([x])
    with tempfile.TemporaryDirectory() as d:
        shutil.copy(THEORY, os.path.join(d, "Thread.lean")); lean = lambda *a: subprocess.run([LEAN, *a], capture_output=True, text=True, encoding="utf-8", cwd=d, env={**os.environ, "LEAN_PATH": d})
        r = lean("-o", "Thread.olean", "Thread.lean")
        if r.returncode or "sorry" in r.stdout: return False, r.stdout + r.stderr
        for g in groups:
            txt = "import Thread\nopen Thread\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
            for k, (n, (p, q, t), w) in enumerate(g): txt += "-- %s\ndef P%d : T I := %s\ndef Q%d : T I := %s\ndef N%d : T Nd := %s\nexample : check P%d Q%d N%d = %s := by decide +kernel\n" % (n, k, p, k, q, k, t, k, k, k, str(w).lower())
            open(os.path.join(d, "Cases.lean"), "w", encoding="utf-8").write(txt); r = lean("Cases.lean")
            if r.returncode or "error" in r.stdout or "sorry" in r.stdout: return False, "%s: rc=%d %s" % (", ".join(x[0] for x in g), r.returncode, r.stdout + r.stderr)
    return True, ""


def main(files):
    certs, seen, bad, n = [], set(), 0, 0
    for p in files:
        for lab, a, b in capture(p, "--target=linux"):
            n += 1
            try: c = cert(lab, a, b)
            except Bad as e: bad += 1; print("NG  %s の %s: %s" % (os.path.basename(p), lab, e)); continue
            if c not in seen: seen.add(c); certs.append(("%s の %s" % (os.path.basename(p), lab), c, True))
    print("段が変えた関数 %d、違う証明書 %d、作れない物 %d" % (n, len(certs), bad), flush=True)
    if LEAN is None: print("lean が無いので、判定は飛ばす"); return bool(bad)
    big = [n for n, c, _ in certs if nodes(c) > NODES]
    if big: print("大きいので Lean に渡さない: " + ", ".join(big))
    ok, out = prove([x for x in certs if nodes(x[1]) <= NODES]); print("Lean: 全部 check = true" if ok else "NG  Lean\n" + out[:3000]); return bool(bad) or not ok


if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
