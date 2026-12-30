"""sign_asm.py の既定の形(Int の最小値を値の語と印 x17 の対で運ぶ。2026-12-29 から)の算術の命令列を取り出し、
formal/lean/SirZP.lean の `J` の配列(Lean の文字)に写す。sirzt_gen.py(前の既定 `--no-intmin` の形)の既定版。
  * 取り出すのは、算術の命令(`adds` など)から合流点(`ret` の前のラベル)までと、関数の後ろの冷たい道。
  * 合流点は `J.done`、冷たい道から合流点へ戻る `b` は `J.back`、罠 7 へ飛ぶ `cbz` は `J.cbzT`。
  * `--no-peephole --no-opt --no-range`、深さの検査なし(SIGN_DEPTH_CHECK=0)。
使い方: python3 sirzp_gen.py        (Lean の文字を出す)
        python3 sirzp_gen.py --check (formal/lean/SirZP.lean の GENERATED と同じか確かめる。違えば exit 1)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"
import contextlib, io, re, sys, tempfile
import sign_asm as A

FLAGS = ["--no-peephole", "--no-opt", "--no-range"]
# 最小値を 1 語で返す関数 m(`!_` を返さない。答えの最小値は 1 語の値: 処理系の w1)
M = "m : k ?\n\tk < 1 : (0 - 9223372036854775807) - 1\n\tk\n\n"
# 名前 → (式, 算術の最初の命令)
TEMPLATES = [("tplWW_add", "(m x) + (m y)", "adds x9, x9, x10"), ("tplWW_sub", "(m x) - (m y)", "subs x9, x9, x10")]


def compile_text(src):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write(src)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
            A.main([p] + FLAGS)
    ls = [re.sub(r"//.*", "", l).strip() for l in buf.getvalue().split("\n")]
    return [l for l in ls if l]


def func(ls, name="f"):
    a = ls.index(name + ":")
    z = next((i for i in range(a + 1, len(ls)) if ls[i].startswith(".global") or (ls[i].endswith(":") and not ls[i].startswith(".L"))), len(ls))
    return ls[a + 1:z]


def tail(ls, first):
    """算術の命令から合流点まで(ラベルを含む)と、`ret` の後ろの冷たい道。合流点のラベルを返す"""
    a = ls.index(first)
    r = ls.index("ret", a)
    hot = ls[a:r - 1]                     # `ldp x29, x30, …` の前まで
    if not hot[-1].endswith(":"): raise SystemExit("合流点のラベルが無い: %r" % hot[-1])
    return hot, ls[r + 1:], hot[-1][:-1]


def to_lean(hot, cold, join):
    seq = hot[:-1] + [join + ":"] + cold   # 合流点のラベルの所に J.done を置く
    pos, n = {}, 0
    for l in seq:
        if l.endswith(":"):
            pos[l[:-1]] = n
            if l[:-1] == join: n += 1
        else: n += 1
    out, k = [], 0
    def rel(lab):
        t = pos[lab] - k
        return ("back %d" % -t) if t < 0 else t
    for l in seq:
        if l.endswith(":"):
            if l[:-1] == join: out.append("J.done"); k += 1
            continue
        m = None
        def g(p):
            nonlocal m
            m = re.fullmatch(p, l); return m
        if g(r"adds x(\d+), x(\d+), x(\d+)"): s = "J.i (I.adds %s %s %s)" % m.groups()
        elif g(r"subs x(\d+), x(\d+), x(\d+)"): s = "J.i (I.subs %s %s %s)" % m.groups()
        elif g(r"ccmp xzr, x(\d+), #1, vc"): s = "J.i (I.ccmpVc %s)" % m.group(1)
        elif g(r"ccmp xzr, x(\d+), #1, eq"): s = "J.i (I.ccmpEq %s)" % m.group(1)
        elif g(r"b\.(vs|eq|ne) (\S+)"):
            t = rel(m.group(2))
            if isinstance(t, str): raise SystemExit("後ろへの条件つきの分岐: %s" % l)
            s = "J.i (I.bc Cond.%s %d)" % (m.group(1), t)
        elif g(r"mov x(\d+), x(\d+)"): s = "J.i (I.mov %s %s)" % m.groups()
        elif g(r"mov x(\d+), #0"): s = "J.mov0 %s" % m.group(1)
        elif g(r"mov x(\d+), #1"): s = "J.mov1 %s" % m.group(1)
        elif g(r"movz x(\d+), #0x8000, lsl #48"): s = "J.i (I.movz %s)" % m.group(1)
        elif g(r"(tbnz|tbz) x(\d+), #63, (\S+)"): s = "J.%s %s %d" % (m.group(1), m.group(2), rel(m.group(3)))
        elif g(r"cbz x(\d+), \.Ltrap_intmin"): s = "J.cbzT %s" % m.group(1)
        elif g(r"(cbz|cbnz) x(\d+), (\S+)"): s = "J.%s %s %d" % (m.group(1), m.group(2), rel(m.group(3)))
        elif g(r"sub x(\d+), x(\d+), x(\d+)"): s = "J.subR %s %s %s" % m.groups()
        elif g(r"add x(\d+), x(\d+), x(\d+)"): s = "J.addR %s %s %s" % m.groups()
        elif g(r"b (\S+)"):
            t = rel(m.group(1)); s = ("J." + t) if isinstance(t, str) else "J.i (I.b %d)" % t
        elif l == "adrp x12, _sign_iovf": s = "J.i I.adrpI"
        elif l == "str x13, [x12, :lo12:_sign_iovf]": s = "J.i I.strF"
        else: raise SystemExit("知らない命令: %s" % l)
        out.append(s); k += 1
    return out


def generate():
    blocks = []
    for name, e, first in TEMPLATES:
        ls = func(compile_text(M + "f : x y ? %s\n\nf (@0x10000) (@0x10008)\n" % e))
        hot, cold, join = tail(ls, first)
        body = to_lean(hot, cold, join)
        blocks.append("def %s : Array J := #[\n%s]\n" % (name, ",\n".join("  " + x for x in body)))
    return "\n".join(blocks)


if __name__ == "__main__":
    g = generate()
    if "--check" in sys.argv:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "formal", "lean", "SirZP.lean")
        t = open(path, encoding="utf-8").read()
        m = re.search(r"-- BEGIN GENERATED\n(.*?)-- END GENERATED", t, re.S)
        if m is None: print("SirZP.lean に GENERATED の区切りがありません"); sys.exit(1)
        if m.group(1).strip() != g.strip():
            print("SirZP.lean の GENERATED が今の sign_asm.py の出力と違います。python3 sirzp_gen.py の出力で置き換えてください")
            print(g); sys.exit(1)
        print("SirZP: %d 個のテンプレートが今の sign_asm.py の出力と同じ" % len(TEMPLATES))
    else: print(g)
