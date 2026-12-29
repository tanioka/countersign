"""sign_asm.py が出す整数 `+ - * / %` の命令列(`bin_tail`)を取り出し、formal/lean/SirZT.lean の `I` の配列(Lean の文字)に写す。
SirZAsm.lean(前の版の処理系 old/ の照合)の sirzasm_gen.py を、今の処理系に合わせた物。
  * 溢れの道: 今の処理系は `b.vs 冷` で関数の後ろの冷たい道(`adrp x12, _sign_iovf; mov x13, #1; str x13, …; movz x0, …; b 戻り`)へ飛ぶ。
    戻り先は `b.vs` の 2 つ先(次の `mov x0, …` の後)。この形を確かめてから、`b.vs` を `I.bvsC`(冷たい道を通って 2 つ先へ)に写す。
    冷たい道を後ろに置いた実の配置と `I.bvsC` が同じに動くことは SirZTOut.lean。
  * 呼び方: 字面の実引数だと、今の処理系は呼びを畳む(関数が残らない)。番地の読み `@0x10000` を渡す(値は分からない・`!_` にならない)。
  * `--no-peephole --no-opt --no-range --no-intmin`、深さの検査なし(SIGN_DEPTH_CHECK=0。証明は検査を除いた命令列について)。
使い方: python3 sirzt_gen.py        (Lean の文字を出す)
        python3 sirzt_gen.py --check (formal/lean/SirZT.lean の GENERATED と同じか確かめる。違えば exit 1)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"
import contextlib, io, re, sys, tempfile
import sign_asm as A

OPS = [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/"), ("mod", "%")]
FLAGS = ["--no-peephole", "--no-opt", "--no-range", "--no-intmin"]      # 模型は前の既定の形(2026-12-29 に最小値の対を既定にした。対の冷たい道の見張りの正しさは SirZW1)
COLD = ["adrp x12, _sign_iovf", "mov x13, #1", "str x13, [x12, :lo12:_sign_iovf]", "movz x0, #0x8000, lsl #48"]

def compile_text(src):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write(src)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(io.StringIO()):
            A.main([p] + FLAGS)
    ls = [re.sub(r"//.*", "", l).strip() for l in buf.getvalue().split("\n")]
    return A.drop_min_guards([l for l in ls if l])        # 冷たい道の頭の最小値の見張りは模型では `I.minG`(SirZTOut の Lowered.site)。外すと前からの形

def compile_op(op):
    return compile_text("f : x y z ? (x / y) %s (x / z)\nf (@0x10000) (@0x10008) (@0x10010)\n" % op)

VARIANTS = {"N": "x {op} y", "L": "(x * y) {op} y", "R": "x {op} (x * y)"}
ZVARIANTS = {"N": "x {op} 3", "L": "(x * y) {op} 3"}

def compile_src(src):
    return compile_text("f : x y ? %s\nf (@0x10000) (@0x10008)\n" % src)

def func(ls):
    """関数 f の行(ラベル f: の次から、次の大域の名前の前まで)。ret の後ろが冷たい道"""
    a = ls.index("f:")
    z = next((i for i in range(a + 1, len(ls)) if ls[i].startswith(".global") or (ls[i].endswith(":") and not ls[i].startswith(".L"))), len(ls))
    return ls[a + 1:z]

def cold_blocks(fn):
    """冷たい道: ラベル → 中身(ret の後ろ)"""
    r = fn.index("ret"); out = {}; cur = None
    for l in fn[r + 1:]:
        if l.endswith(":"): cur = l[:-1]; out[cur] = []
        elif cur: out[cur].append(l)
    return out

def tail_block(fn):
    """最後の演算の尾(最後に `x9`/`x10` を置く行の後から、枠を戻す行の前まで)"""
    a = fn.index("mov x29, sp")
    z = next(i for i, l in enumerate(fn) if l.startswith("ldp x29, x30") and i > a)
    body = fn[a + 1:z]
    last = max(i for i, l in enumerate(body) if re.fullmatch(r"(ldr|mov) x(9|10), .*", l))
    return body[last + 1:]

def block(fn):
    for k in range(len(fn) - 1):
        if fn[k] == "movz x13, #0x8000, lsl #48" and fn[k + 1] == "cmp x9, x13": break
    else: raise SystemExit("テンプレートの始まりが見つからない")
    out, end = [], None
    for l in fn[k:]:
        if end and l == end + ":": out.append(l); break
        out.append(l)
        m = re.fullmatch(r"b (\.L\d+)", l)
        if m and end is None: end = m.group(1)
    return out

def to_lean(name, blk, cold):
    labels, idx = {}, 0
    for l in blk:
        if l.endswith(":"): labels[l[:-1]] = idx
        else: idx += 1
    r = lambda s: int(s.strip()[1:])
    ins, cur = [], -1
    for l in blk:
        if l.endswith(":"): continue
        cur += 1
        op, _, rest = l.partition(" ")
        a = [x.strip() for x in rest.split(",")]
        if op == "b.vs":                                   # 冷たい道へ。中身と戻り先(2 つ先)を確かめる
            c = cold[rest.strip()]
            assert c[:4] == COLD and len(c) == 5 and c[4].startswith("b "), c
            assert labels.get(c[4][2:].strip()) == cur + 2, (l, c, cur)
            ins.append("I.bvsC")
        elif op == "movz": assert a[1:] == ["#0x8000", "lsl #48"], l; ins.append(f"I.movz {r(a[0])}")
        elif op == "mov": ins.append(f"I.mov {r(a[0])} {r(a[1])}")
        elif op == "cmp" and len(a) == 3: assert a[2] == "asr #63", l; ins.append(f"I.cmpAsr {r(a[0])} {r(a[1])} 63")
        elif op == "cmp" and a[1].startswith("#"): ins.append(f"I.cmpI {r(a[0])} {int(a[1][1:])}")
        elif op == "cmp": ins.append(f"I.cmpR {r(a[0])} {r(a[1])}")
        elif op == "ccmp": assert a[0] == "xzr" and a[2] == "#1" and a[3] in ("vc", "eq"), l; ins.append(f"I.ccmp{a[3].capitalize()} {r(a[1])}")
        elif op in ("adds", "subs", "mul", "smulh", "sdiv"): ins.append(f"I.{op} {r(a[0])} {r(a[1])} {r(a[2])}")
        elif op == "msub": ins.append(f"I.msub {r(a[0])} {r(a[1])} {r(a[2])} {r(a[3])}")
        elif op.startswith("b."): ins.append(f"I.bc Cond.{op[2:]} {labels[rest.strip()] - cur}")
        elif op == "b": ins.append(f"I.b {labels[rest.strip()] - cur}")
        else: raise SystemExit("知らない命令: " + l)
    return f"def {name} : Array I := #[\n  " + ",\n  ".join(f"({x})" for x in ins) + "]\n"

def generated():
    g = ""
    for n, o in OPS:
        fn = func(compile_op(o)); g += to_lean("tpl_" + n, block(fn), cold_blocks(fn)) + "\n"
    for v, pat in VARIANTS.items():
        for n, o in OPS:
            fn = func(compile_src(pat.format(op=o))); g += to_lean("tpl" + v + "_" + n, tail_block(fn), cold_blocks(fn)) + "\n"
    for v, pat in ZVARIANTS.items():
        for n, o in (("div", "/"), ("mod", "%")):
            fn = func(compile_src(pat.format(op=o))); g += to_lean("tplZ" + v + "_" + n, tail_block(fn), cold_blocks(fn)) + "\n"
    return g

if __name__ == "__main__":
    g = generated()
    if "--check" in sys.argv:
        s = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "formal/lean/SirZT.lean")).read()
        m = re.search(r"-- BEGIN GENERATED\n(.*?)-- END GENERATED", s, re.S)
        if not m or m.group(1) != g: print("SirZT.lean の GENERATED が、いまの sign_asm.py の出力と違う"); sys.exit(1)
        print("ok: 24 個の命令列が sign_asm.py の出力と同じ"); sys.exit(0)
    print(g)
