"""copies_validate.py — レジスタの写しを減らす段(sign_copy.py)の前と後を、関数ごとに Lean の検査(formal/divmagic/Copies.lean の check)に渡す。

使い方: python3 copies_validate.py 〈プログラム.sn〉…
段がどこを直したかは見ない。前と後の命令の列だけから、「前の xa と後の xb は同じ値」という対の表を作り直し、Lean が `check … = true` を判定する
(copies_ok により、終わるかどうか・終わり方・後で読まれるレジスタ・ほかの全部の状態が同じ)。
"""
import contextlib, io, os, re, shutil, subprocess, sys, tempfile
import sign_asm, sign_copy
from early_validate import split, code
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
THEORY = os.path.join(HERE, "formal", "divmagic", "Copies.lean")
TMP = 0x1fe00; ALL = (1 << 31) - 1; NODES = 3000
_R = re.compile(r"(?<![\w.:#])([xw])(\d+)\b")
# ほかに何も起こさず、行き先が 1 つの計算(旗を読む物は「ほかの全部の状態」から読むとする)
PUR = {"mov", "movz", "movn", "add", "sub", "mul", "lsl", "lsr", "asr", "and", "orr", "eor", "neg", "mvn", "smulh", "umulh", "smull", "umull", "sbfx", "ubfx", "sdiv", "udiv", "madd", "msub", "cset", "csel", "csinc", "csneg", "cneg", "cinc", "sxtw"}
ACTD = {"adds", "subs", "ands", "ldr", "ldrb", "ldrh", "ldrsw"}                         # 旗を書く・メモリを読む: 行き先は 1 つ
ACT = {"cmp", "cmn", "tst", "ccmp", "ccmn", "str", "strb", "strh", "stp", "nop"}        # 行き先のレジスタは無い
FP = {"fmov", "fcvtzs", "scvtf", "fadd", "fsub", "fmul", "fdiv", "fneg", "fabs", "fsqrt"}


class Bad(Exception): pass


class Prog(list): dead = frozenset()


def nums(s): return [int(m.group(2)) for m in _R.finditer(s)]
def mask(s): return sum(1 << n for n in set(nums(s)))
def shape(mn, ops): return mn + " " + _R.sub(lambda m: m.group(1) + "#", ops)


def entries(lines, label):
    """ほかの関数から呼ばれうる札(`.` で始まらない物)のうち、label のほかの物"""
    return [l[:-1] for l in map(code, lines) if re.fullmatch(r"[A-Za-z_$][\w.$]*:", l) and l[:-1] != label]


def program(lines, label, tag):
    """アセンブリの列 → 模型の命令の並び(飛び先は番号)。tag は、計算の名前の番号(レジスタの番号を除いた形が同じなら、同じ番号)"""
    cs = [c for c in map(code, lines) if c]; label, _, entry = label.partition("@"); cs = cs[cs.index(label + ":"):]; cs = (["b " + entry] if entry else []) + cs; out = []; where = {}; T = lambda s: tag.setdefault(s, len(tag))
    for c in cs:
        if c.endswith(":"): where[c[:-1]] = len(out); continue
        mn, p = split(c); wb = "[" in c and ("!" in c or c[-1] != "]"); rest = ", ".join(p[1:]); x0 = bool(p) and re.fullmatch(r"[xw]\d+", p[0]) is not None
        if mn.startswith("."): raise Bad("指示 " + c)
        if mn == "ret": out.append(("hlt", T("ret"), ALL & ~TMP))
        elif mn == "br" or mn == "adr" and p[1].startswith(".L"): raise Bad("飛び先の分からない形 " + c)
        elif mn == "b": out.append(("b", p[0]))
        elif mn[:2] == "b.": out.append(("br", T(mn), [], p[0]))
        elif mn in ("cbz", "cbnz", "tbz", "tbnz"): out.append(("br", T(shape(mn, ", ".join(p[:-1]))), nums(", ".join(p[:-1])), p[-1]))
        elif mn == "mov" and len(p) == 2 and re.fullmatch(r"x\d+", p[0]) and re.fullmatch(r"x\d+", p[1]): out.append(("mov", nums(p[0])[0], nums(p[1])[0]))
        elif mn in PUR and x0 and not wb: out.append(("op", T(shape(mn, p[0][0] + ", " + rest)), nums(rest), nums(p[0])[0]))
        elif mn == "movk": out.append(("op", T(shape(mn, c)), nums(p[0]), nums(p[0])[0]))
        elif mn in ACTD and x0 and not wb: out.append(("act", T(shape(mn, p[0][0] + ", " + rest)), nums(rest), 0, 0, nums(p[0])[0]))
        elif mn in ACT and not wb: out.append(("act", T(shape(mn, ", ".join(p))), nums(", ".join(p)), 0, 0, None))
        elif mn in ("bl", "blr"): out.append(("act", T(c), [], ALL, 0x7ffff | 1 << 30, None))
        elif mn in ("adrp", "adr"): out.append(("act", T(c), [], 0, mask(p[0]), None))
        elif mn in ("ldp", "ldr") and "[" in c: b = mask(re.search(r"\[(\w+)", c).group(1)); out.append(("act", T(c), [], b, mask(", ".join(p[:2 if mn == "ldp" else 1])) | (b if wb else 0), None))
        elif mn in ("stp", "str") and wb: b = mask(re.search(r"\[(\w+)", c).group(1)); out.append(("act", T(c), [], mask(c), b, None))
        elif mn in ("mov", "add", "sub") and p[0] == "sp": out.append(("act", T(c), [], mask(rest), 0, None))
        elif mn in FP: out.append(("act", T(c), [], mask(c), mask(p[0]), None))
        elif mn == "fcmp": out.append(("act", T(c), [], 0, 0, None))
        else: out.append(("act", T(c), [], ALL, ALL, None))                          # 知らない命令
    n = len(out); ext = {}; res = []
    for x in out:
        if x[0] in ("b", "br"):
            t = x[-1]; x = x[:-1] + (where[t] if t in where else ext.setdefault(t, n + len(ext)),)
        res.append(x)
    return Prog(res + [("hlt", T("外へ " + t), 0 if t.startswith(".Ltrap") else ALL) for t in ext])


def dead(P):
    """後で読まれない計算の番号(並べ方を選ぶ目安。正しさは Lean が見る)"""
    n = len(P); live = [0] * (n + 1); ch = True; B = lambda l: sum(1 << x for x in set(l)); u = []
    for x in P:
        k = x[0]; u.append((1 << x[2], 1 << x[1]) if k == "mov" else (B(x[2]), 1 << x[3]) if k == "op" else (B(x[2]) | x[3], x[4] | (0 if x[5] is None else 1 << x[5])) if k == "act" else (B(x[2]), 0) if k == "br" else (x[2], 0) if k == "hlt" else (0, 0))
    after = lambda i: 0 if P[i][0] == "hlt" else live[P[i][1]] if P[i][0] == "b" else live[P[i][3]] | live[i + 1] if P[i][0] == "br" else live[i + 1]
    while ch:
        ch = False
        for i in range(n - 1, -1, -1):
            o = after(i); v = o & ~u[i][1] | (0 if P[i][0] in ("mov", "op") and not o & u[i][1] else u[i][0])      # 読まれない写しが読む物は、読まれるうちに入れない
            if v != live[i]: live[i] = v; ch = True
    return {i for i in range(n) if P[i][0] == "op" and not after(i) >> P[i][3] & 1}


# ---- 対の集まり(Lean の側の定義と同じ意味)。状態は (D, X): D は同じ番号どうしが同じとは言えない集まり、X はほかの対
def norm(D, X):
    for a, b in X:
        if a == b: D &= ~(1 << a)
    return D, frozenset(p for p in X if p[0] != p[1])
def has(s, a, b): return a == b and not s[0] >> a & 1 or (a, b) in s[1]
def kp(s, d): return s[0] | 1 << d, frozenset(p for p in s[1] if p[0] != d)
def kq(s, d): return s[0] | 1 << d, frozenset(p for p in s[1] if p[1] != d)
def add(s, l): return norm(s[0], s[1] | set(l))
def both(s, wr): return s[0] & ~wr, frozenset(p for p in s[1] if not wr >> p[0] & 1 and not wr >> p[1] & 1)
def meet(a, b): return a[0] | b[0], a[1] & b[1]


def options(P, Q, i, j, s):
    """節 (i, j) で使える規則 [(規則, 次の節の並び [(i, j, 状態)], 目印か)]"""
    p, q = P[i], Q[j]
    if p[0] == "b": return [("p", [(p[1], j, s)], 0)]
    if p[0] == "mov":
        d, a = p[1:]; return [("p", [(i + 1, j, add(kp(s, d), [(d, b) for b in ([a] if not s[0] >> a & 1 else []) + [y for x, y in s[1] if x == a]]))], 0)]
    if q[0] == "b": return [("q", [(i, q[1], s)], 0)]
    if q[0] == "mov":
        d, a = q[1:]; return [("q", [(i, j + 1, add(kq(s, d), [(b, d) for b in ([a] if not s[0] >> a & 1 else []) + [x for x, y in s[1] if y == a]]))], 0)]
    out = []; pr = lambda l, m: len(l) == len(m) and all(has(s, a, b) for a, b in zip(l, m))
    if p[0] == q[0] and p[1] == q[1]:
        if p[0] == "op" and pr(p[2], q[2]): out.append(("m", [(i + 1, j + 1, add(kq(kp(s, p[3]), q[3]), [(p[3], q[3])]))], 1))
        if p[0] == "act" and pr(p[2], q[2]) and p[3:5] == q[3:5] and not p[3] & s[0] and (p[5] is None) == (q[5] is None):
            t = both(s, p[4]); out.append(("m", [(i + 1, j + 1, t if p[5] is None else add(kq(kp(t, p[5]), q[5]), [(p[5], q[5])]))], 1))
        if p[0] == "br" and pr(p[2], q[2]): out.append(("m", [(p[3], q[3], s), (i + 1, j + 1, s)], 1))
        if p[0] == "hlt" and p == q and not p[2] & s[0]: out.append(("m", [], 1))
    if p[0] == "op": out.insert(0 if i in P.dead else len(out), ("p", [(i + 1, j, kp(s, p[3]))], 0))
    return out


def reach(P, Q, i, j, s, n, left):
    """ここから先で、同じ計算が left 個並ぶまで(か n 命令先まで)続けられるか"""
    for _, nx, anchor in options(P, Q, i, j, s):
        k = left - anchor
        if k == 0 or n == 0 or not nx or all(reach(P, Q, *x, n - 1, k) for x in nx): return True
    return False


def go(P, Q, i, j, s):
    os_ = options(P, Q, i, j, s)
    for r, nx, _ in os_:
        if len(os_) == 1 or all(reach(P, Q, *x, 30, 4) for x in nx): return r, nx
    raise Bad("並ばない: 前の %d %r と後の %d %r" % (i, P[i], j, Q[j]))


def cert(label, a, b):
    """段の前の列 a と後の列 b から、Lean に渡す (P, Q, N) の文を作る。対応が作れなければ Bad"""
    tag = {}; P, Q = program(a, label, tag), program(b, label, tag); P.dead = dead(P); at = {(0, 0): (0, frozenset())}; work = [(0, 0)]; n = 0
    while work:
        x = work.pop(); n += 1
        if n > 400000: raise Bad("終わらない")
        if x[0] >= len(P) or x[1] >= len(Q): raise Bad("列の外へ出る")
        for i, j, s in go(P, Q, *x, at[x])[1]:
            new = s if (i, j) not in at else meet(at[i, j], s)
            if (i, j) not in at or new != at[i, j]: at[i, j] = new; work.append((i, j))
    ks = [(0, 0)] + [k for k in at if k != (0, 0)]; no = {k: z for z, k in enumerate(ks)}; rule = {k: go(P, Q, *k, at[k]) for k in ks}; fuel = {}
    for k in ks:                                       # 片方だけ進む続きの長さ
        path = []; seen = set()
        while k not in fuel and rule[k][0] != "m":
            if k in seen: raise Bad("片方だけが回り続ける")
            seen.add(k); path.append(k); k = rule[k][1][0][:2]
        f = fuel.setdefault(k, 0)
        for y in reversed(path): f += 1; fuel[y] = f
    L = lambda l: "[" + ", ".join(map(str, l)) + "]"
    def ins(x):
        if x[0] == "op": return ".op %d %s %d" % (x[1], L(x[2]), x[3])
        if x[0] == "act": return ".act %d %s 0x%x 0x%x %s" % (x[1], L(x[2]), x[3], x[4], "none" if x[5] is None else "(some %d)" % x[5])
        if x[0] == "br": return ".br %d %s %d" % (x[1], L(x[2]), x[3])
        if x[0] == "hlt": return ".hlt %d 0x%x" % x[1:]
        return ".%s %s" % (x[0], " ".join(map(str, x[1:])))
    def nd(k):
        D, X = at[k]; r, nx = rule[k]; s = [no[y[0], y[1]] for y in nx] + [0, 0]
        return "⟨%d, %d, 0x%x, [%s], %d, .%s, %d, %d⟩" % (*k, D, ", ".join("(%d, %d)" % p for p in sorted(X)), fuel[k], r, s[0], s[1])
    def tree(xs): return ".nil" if not xs else "(.node %s\n    (%s) %s)" % (tree(xs[1::2]), xs[0], tree(xs[2::2]))      # Copies.lean の T.get の並べ方
    return tuple(tree(list(map(f, xs))) for f, xs in ((ins, P), (ins, Q), (nd, ks)))


def capture(path, *flags):
    """プログラムを訳し、段が変えた関数の (名前, 前, 後) を集める"""
    got = []; f0 = sign_copy.copies
    def hook(lines, label, *t):
        a = list(lines); r = f0(lines, label, *t)
        if r != a: got.append((label, a, list(r)))
        if r != a: got.extend(("%s@%s" % (label, e), a, list(r)) for e in entries(a, label))      # 再帰の時だけ使う入口など、2 つ目からの入口
        return r
    sign_copy.copies = hook; t0 = sign_asm.COPIES[0]; sign_asm.COPIES[0] = True
    try:
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): sign_asm.main([path, "--no-lint", *flags])
    except SystemExit: pass
    finally: sign_copy.copies = f0; sign_asm.COPIES[0] = t0
    return got


def nodes(c): return c[2].count("⟨")
def prove(certs, batch=3000):
    """(名前, (P, Q, N), 期待) の並びを Lean に判定させる。(全部そのとおりか, Lean の出力)。表の大きさの和が batch を超えない組に分けて渡す"""
    groups = []
    for x in certs:
        if groups and sum(nodes(y[1]) for y in groups[-1]) + nodes(x[1]) <= batch: groups[-1].append(x)
        else: groups.append([x])
    with tempfile.TemporaryDirectory() as d:
        shutil.copy(THEORY, os.path.join(d, "Copies.lean")); lean = lambda *a: subprocess.run([LEAN, *a], capture_output=True, text=True, encoding="utf-8", cwd=d, env={**os.environ, "LEAN_PATH": d})
        r = lean("-o", "Copies.olean", "Copies.lean")
        if r.returncode or "sorry" in r.stdout: return False, r.stdout + r.stderr
        for g in groups:
            txt = "import Copies\nopen Copies\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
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
