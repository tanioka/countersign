"""early_validate.py — すぐ返る呼びを枠の前に返す段(sign_early.py)の前と後を、関数ごとに Lean の検査(formal/divmagic/Early.lean の check)に渡す。

使い方: python3 early_validate.py 〈プログラム.sn〉…
段の中で使う記号の値は見ない。前と後のアセンブリだけから証明書(Cert)を作り直し、Lean が `check … = true` を判定する(early_ok により、
分かれ道の向きと、見えるレジスタが同じ)。すぐ返らない側は、消した比べのほかに違いが無いことを、ここで列を比べて確かめる。
"""
import contextlib, io, os, re, shutil, subprocess, sys, tempfile
import sign_asm, sign_early
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
THEORY = os.path.join(HERE, "formal", "divmagic", "Early.lean")
BIN = {"add": "add", "sub": "sub", "mul": "mul", "and": "and", "orr": "or", "eor": "xor", "lsl": "shl", "lsr": "shr", "asr": "sar"}
M64 = (1 << 64) - 1; TMP = 99      # TMP: ずらしてから足す命令を 2 つに分ける時の、模型だけのレジスタ


class Bad(Exception): pass


def code(l): return l.split("//")[0].strip()
def split(c):
    m = re.match(r"(\S+)\s*(.*)$", c); return m.group(1), [x.strip() for x in re.split(r",\s*(?![^\[]*\])", m.group(2))] if m.group(2) else []
def opd(o):
    if re.fullmatch(r"x([12]?\d|30)", o): return ".r %s" % o[1:]
    if o == "xzr": return ".i 0"
    if re.fullmatch(r"#-?(0x[0-9a-fA-F]+|\d+)", o): return ".i 0x%x" % (int(o[1:], 0) & M64)
    raise Bad("項 " + o)
def reg(o):
    if not re.fullmatch(r"x([12]?\d|30)", o): raise Bad("書く先 " + o)
    return o[1:]
def slot(o):
    m = re.fullmatch(r"\[x29(?:, #(\d+))?\]", o)
    if not m or int(m.group(1) or 0) % 8: raise Bad("枠の外 " + o)
    return int(m.group(1) or 0) // 8


def instr(c, cnt):
    """アセンブリ 1 行 → 模型の命令の並び。知らない計算は「任意の値」(hav)、外へ何かを起こす命令は Bad"""
    mn, p = split(c)
    sh = lambda i: int(re.fullmatch(r"lsl #(\d+)", p[i]).group(1)) if len(p) > i else 0
    if mn in ("mov", "movz"): return [".mov %s (%s)" % (reg(p[0]), opd(p[1]) if len(p) == 2 else ".i 0x%x" % (int(p[1][1:], 0) << sh(2) & M64))]
    if mn == "movn": return [".mov %s (.i 0x%x)" % (reg(p[0]), ~(int(p[1][1:], 0) << sh(2)) & M64)]
    if mn == "movk": return [".bin .and %s (.r %s) (.i 0x%x)" % (reg(p[0]), reg(p[0]), M64 & ~(0xFFFF << sh(2))), ".bin .or %s (.r %s) (.i 0x%x)" % (reg(p[0]), reg(p[0]), int(p[1][1:], 0) << sh(2))]
    if mn in ("str", "stp"): return [".str (%s) %d" % (opd(o), slot(p[-1]) + i) for i, o in enumerate(p[:-1])]
    if mn in ("ldr", "ldp"): return [".ldr %s %d" % (reg(o), slot(p[-1]) + i) for i, o in enumerate(p[:-1])]
    if mn == "neg": mn, p = "sub", [p[0], "xzr"] + p[1:]
    if mn in BIN and len(p) == 3 and not (p[2].startswith("w")): return [".bin .%s %s (%s) (%s)" % (BIN[mn], reg(p[0]), opd(p[1]), opd(p[2]))]
    if mn in BIN and len(p) == 4 and re.fullmatch(r"(lsl|lsr|asr) #\d+", p[3]):
        k, n = p[3].split(" #"); return [".bin .%s %d (%s) (.i %s)" % (BIN[k], TMP, opd(p[2]), n), ".bin .%s %s (%s) (.r %d)" % (BIN[mn], reg(p[0]), opd(p[1]), TMP)]
    if mn in sign_early._PURE: cnt[0] += 1; return [".hav %s %d" % (reg(p[0]), cnt[0])]
    raise Bad("命令 " + c)


def is_bcc(c): return re.match(r"b\.(\w+)\s+(\S+)$", c)
def cert(label, a, b):
    """段の前の列 a と後の列 b から、Lean の証明書の文を作る。列の比べに外れれば Bad"""
    a = [l for l in a if code(l)]; b = [l for l in b if code(l)]; cnt = [0]; I = lambda ls: [x for c in ls for x in instr(c, cnt)]
    at = [code(l) for l in a].index(label + ":"); bt = [code(l) for l in b].index(label + ":"); ca, cb = [code(l) for l in a], [code(l) for l in b]
    if ca[:at] != cb[:bt]: raise Bad("前が違う")
    m = re.fullmatch(r"stp x29, x30, \[sp, #-(\d+)\]!", ca[at + 1])
    if not m or ca[at + 2] != "mov x29, sp": raise Bad("枠の積み方")
    size = m.group(1); k = next(i for i in range(at, len(ca)) if is_bcc(ca[i])); e = ca[at + 3:k]
    qs = [i for i, c in enumerate(e) if split(c)[0] in ("cmp", "cmn")]
    if len(qs) != 1: raise Bad("比べの数")
    q = qs[0]; cc, tgt = is_bcc(ca[k]).groups()
    h = is_bcc(cb[bt + 2])
    if not h or split(cb[bt + 1])[0] not in ("cmp", "cmn"): raise Bad("頭の形")
    cc2, go = h.groups(); side = cc2 == cc
    if cb.count(go + ":") != 1 or sum(go in re.findall(r"[\w.$]+", c) for c in cb) != 2: raise Bad("すぐ返る側への道")
    g = cb.index(go + ":"); o = cb[g + 1:]
    if not o or o[-1] != "ret" or not cb[g - 1].startswith(("ret", "b ")): raise Bad("すぐ返る側の終わり")
    # すぐ返る側を、元の列でたどる
    t, j, n = [], ca.index(tgt + ":") if side else k + 1, 0
    while ca[j] != "ldp x29, x30, [sp], #" + size:
        n += 1
        if n > 60: raise Bad("すぐ返る側が長い")
        if ca[j].startswith("b "): j = ca.index(ca[j][2:].strip() + ":"); continue
        if not ca[j].endswith(":"): t.append(ca[j])
        j += 1
    j += 1
    while ca[j] != "ret":
        if ca[j].startswith("b "): j = ca.index(ca[j][2:].strip() + ":")
        elif ca[j].endswith(":"): j += 1
        else: raise Bad("降ろした後 " + ca[j])
    # すぐ返らない側: 比べと分かれ道を消したほかは同じ
    slow = cb[bt + 3:g]; pre = ca[at + 1:at + 3] + e[:q] + e[q + 1:]; rest = ca[k + 1:]
    if slow[:len(pre)] != pre: raise Bad("続けて進む側の頭")
    slow = slow[len(pre):]
    if side:
        if slow != rest: raise Bad("続けて進む側")
    else:
        d = next(i for i, c in enumerate(rest) if c.endswith(":")); rest = rest[d:]      # 札の無い一続きだけが消える
        if slow[:1] == ["b " + tgt] and rest[0] != tgt + ":": slow = slow[1:]
        elif rest[0] != tgt + ":": raise Bad("続けて進む側の行き先")
        if slow != rest: raise Bad("続けて進む側")
    if sign_early._flags_read(a, k + 1 if side else ca.index(tgt + ":")): raise Bad("消した比べの旗が読まれる")
    f = lambda ls: "[" + ", ".join(I(ls)) + "]"; cm = lambda c: (split(c)[0], *map(opd, split(c)[1]))
    x, y = cm(e[q]), cm(cb[bt + 1])
    return ("{ size := %s, e1 := %s, kind := .%s, a := %s, b := %s, e2 := %s, cc := .%s, side := %s, t := %s,\n    kind' := .%s, a' := %s, b' := %s, cc' := .%s, o := %s }"
            % (size, f(e[:q]), *x, f(e[q + 1:]), cc, str(side).lower(), f(t), *y, cc2, f(o[:-1])))


def capture(path, *flags):
    """プログラムを訳し、段が当たった関数の (名前, 前, 後) を集める"""
    got = []; f0 = sign_early.early
    def hook(lines, label):
        a = list(lines); r = f0(lines, label)
        if r[1] is not None: got.append((label, a, list(r[0])))
        return r
    sign_early.early = hook; key = os.environ.get("SIGN_ASM_CACHE")
    try:
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): sign_asm.main([path, "--no-lint", *flags])
    except SystemExit: pass
    finally: sign_early.early = f0
    return got


def prove(certs):
    """(名前, 証明書の文, 期待) の並びを Lean に判定させる。(全部そのとおりか, Lean の出力)"""
    if not certs: return True, ""
    txt = open(THEORY, encoding="utf-8").read().split("#print axioms")[0] + "open Early\n"
    for n, c, w in certs: txt += "-- %s\nexample : check\n  %s = %s := by decide +kernel\n" % (n, c, str(w).lower())
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "Cases.lean"); open(p, "w", encoding="utf-8").write(txt)
        r = subprocess.run([LEAN, p], capture_output=True, text=True, encoding="utf-8")
    return r.returncode == 0 and "error" not in r.stdout and "sorry" not in r.stdout, r.stdout + r.stderr


def main(files):
    seen, certs, bad = {}, [], 0
    for p in files:
        for lab, a, b in capture(p, "--target=linux"):
            try: c = cert(lab, a, b)
            except (Bad, ValueError, StopIteration, IndexError) as e: bad += 1; print("NG  %s の %s: %r" % (os.path.basename(p), lab, e)); continue
            if c not in seen: seen[c] = 1; certs.append(("%s の %s" % (os.path.basename(p), lab), c, True))
            else: seen[c] += 1
    print("段が当たった関数 %d、違う証明書 %d、作れない物 %d" % (sum(seen.values()) + bad, len(certs), bad), flush=True)
    if LEAN is None: print("lean が無いので、判定は飛ばす"); return bool(bad)
    ok, out = prove(certs); print("Lean: 全部 check = true" if ok else "NG  Lean\n" + out[:3000]); return bool(bad) or not ok


if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
