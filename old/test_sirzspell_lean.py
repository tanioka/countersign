"""`gen_build_str` の数の項の 10 進の綴り(`add x9,x29,#end` から `sub x12,x12,x9` まで)が、`sign_asm.py` の実際の出力
(--no-peephole --no-opt)で、Lean の `spellCode`(formal/lean/SirZHeap.lean。`spell_ok` が意味を示した命令列)と同じ並びか、
1 命令ずつ `I3` に写して `rfl` で比べる。数の項の位置(2 番目・先頭・後ろに文字列)を変えた形でも見る。
使い方: SIRZ_LEAN=<lean の実行ファイル> python3 test_sirzspell_lean.py   (lean が無ければ飛ばす。SIRZ_OLEAN で olean の作り直しを省く)"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"          # 証明は、深さの検査(V10)を除いた命令列について。既定の出力との差が検査の命令だけなことは test_depth.py で見る
import contextlib, io, os, re, shutil, subprocess, sys, tempfile
import sign_asm as A

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
CASES = ["f : s n ? s n\nf `ab` 7\n", "f : n s ? n s\nf 7 `ab`\n", "f : s n t ? s n t\nf `ab` 7 `c`\n",
         "f : s n ? s (n + 1)\nf `ab` 7\n", "f : n s ? (n + 1) s\nf 7 `ab`\n"]

def compile_src(src):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write(src)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            A.main([p, "--no-peephole", "--no-opt"])
    return buf.getvalue().split("\n")

def spell_block(lines):
    ls = [re.sub(r"//.*", "", l).strip() for l in lines]
    ls = [l for l in ls if l]
    a = next(i for i, l in enumerate(ls) if re.fullmatch(r"add x9, x29, #\d+", l))
    z = next(i for i, l in enumerate(ls) if l == "sub x12, x12, x9" and i > a)
    return ls[a:z + 1]

def to_lean(block):
    ins, lab = [], {}
    for l in block:
        if l.endswith(":"): lab[l[:-1]] = len(ins)
        else: ins.append(l)
    en = int(re.fullmatch(r"add x9, x29, #(\d+)", ins[0]).group(1))
    out = []
    for j, a in enumerate(ins):
        def rel(L): return lab[L] - j
        m = None
        if re.fullmatch(r"add x(9|12), x29, #%d" % en, a): out.append("bb (I.movi %s %d)" % (a.split()[1][1:-1], en)); continue
        for pat, f in [
            (r"mov x(\d+), x(\d+)", lambda g: "bb (I.mov %s %s)" % g),
            (r"movz x13, #0x8000, lsl #48", lambda g: "bb (I.movz 13)"),
            (r"cmp x0, x13", lambda g: "bb (I.cmpR 0 13)"),
            (r"mov x(\d+), #(\d+)", lambda g: "bb (I.movi %s %s)" % g),
            (r"mov w(\d+), #(\d+)", lambda g: "bb (I.movi %s %s)" % g),
            (r"cmp x(\d+), #(\d+)", lambda g: "bb (I.cmpI %s %s)" % g),
            (r"cneg x(\d+), x(\d+), lt", lambda g: "I3.cnegLt %s %s" % g),
            (r"udiv x(\d+), x(\d+), x(\d+)", lambda g: "I3.udiv %s %s %s" % g),
            (r"msub x(\d+), x(\d+), x(\d+), x(\d+)", lambda g: "bb (I.msub %s %s %s %s)" % g),
            (r"add x(\d+), x(\d+), #(\d+)", lambda g: "I3.addI %s %s %s" % g),
            (r"sub x(\d+), x(\d+), #(\d+)", lambda g: "I3.subI %s %s %s" % g),
            (r"sub x(\d+), x(\d+), x(\d+)", lambda g: "I3.subR %s %s %s" % g),
            (r"strb w(\d+), \[x(\d+)\]", lambda g: "I3.strC 0 %s %s" % g)]:
            m = re.fullmatch(pat, a)
            if m: out.append(f(m.groups())); break
        else:
            m = re.fullmatch(r"cbnz x(\d+), (\.L\d+)", a)
            if m: out.append("I3.cbnzB %s %d" % (m.group(1), -rel(m.group(2)))); continue
            m = re.fullmatch(r"tbz x(\d+), #(\d+), (\.L\d+)", a)
            if m: out.append("I3.tbzI %s %s %d" % (m.group(1), m.group(2), rel(m.group(3)))); continue
            m = re.fullmatch(r"b\.eq (\.L\d+)", a)
            if m: out.append("bb (I.bc Cond.eq %d)" % rel(m.group(1))); continue
            m = re.fullmatch(r"b (\.L\d+)", a)
            if m: out.append("bb (I.b %d)" % rel(m.group(1))); continue
            raise SystemExit("写せない命令: " + a)
    return en, "#[" + ", ".join(out) + "]"

def main():
    if not LEAN: print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    rows = []
    for src in CASES:
        en, arr = to_lean(spell_block(compile_src(src)))
        rows.append((src, "example : %s %d = %s := by rfl\n" % ("spellMuCode" if "I.movz 13" in arr else "spellCode", en, arr)))
    bad = 0
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, LEAN_PATH=os.environ.get("SIRZ_OLEAN") or d)
        if not os.environ.get("SIRZ_OLEAN"):
            for n in ("SirZAsm", "SirZHeap"):
                subprocess.run([LEAN, "-o", os.path.join(d, n + ".olean"), os.path.join(HERE, "formal/lean/%s.lean" % n)], check=True, capture_output=True, env=env)
        for src, ex in rows:
            f = os.path.join(d, "T.lean")
            open(f, "w").write("import SirZAsm\nimport SirZHeap\nopen SirZAsm SirZH\nset_option maxRecDepth 100000\n" + ex)
            r = subprocess.run([LEAN, f], capture_output=True, text=True, env=env)
            if r.returncode != 0 or "error" in r.stdout:
                bad += 1; print("食い違い:", repr(src), "\n", (r.stdout + r.stderr)[:600])
    print("綴り %d 個、食い違い %d" % (len(rows), bad)); return 1 if bad else 0

if __name__ == "__main__": sys.exit(main())
