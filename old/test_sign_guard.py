"""test_sign_guard.py — 評価器と違う値になる形を名指しで断ること(sign_guard)、断らない形では評価器と同じ答えを出すこと。"""
import sys, os, io, contextlib, tempfile, subprocess
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); sys.path.insert(0, here); sys.setrecursionlimit(30000)
import sign_asm, sign_interp, emu_dev
run = emu_dev.load_cpu_class()["run_asm"]; T = tempfile.mkdtemp(); FAIL = []
def check(name, ok, got=""):
    print("ok " if ok else "NG ", name, "" if ok else got)
    if not ok: FAIL.append(name)
def interp(src, strict):
    if strict:                                                                  # strict の評価器(SIR の照合と同じ呼び方)
        sign_interp.STRICT_GATES = True; sign_interp.MEMORY.clear(); sign_interp.WARNINGS.clear()
        try:
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): return sign_interp.show(sign_interp.run(src)[-1]).replace("!_", "__")
        finally: sign_interp.STRICT_GATES = False
    p = os.path.join(T, "i.sn"); open(p, "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, "sign.py", p, "--check-int"], capture_output=True, text=True, timeout=120)
    return (r.stdout.strip().split("\n")[-1] or "__").replace("!_", "__")
def asm(src, strict):
    p = os.path.join(T, "a"); open(p + ".sn", "w", encoding="utf-8").write(src); e = io.StringIO(); sign_asm.STRICT[0] = False; sign_asm.PAR[0] = None
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(e): rc = sign_asm.main([p + ".sn", "--target=linux", "-o", p + ".s"] + (["--strict"] if strict else []))
    sign_asm.STRICT[0] = False
    if rc: return None, e.getvalue()
    r = run(open(p + ".s", encoding="utf-8").read(), linux=True); return (r[1].strip().split("\n")[-1] if r[0] != "trap" else "罠") or "__", e.getvalue()
X = "xs : 2 3 4\n\ng : n ? n + 1\n\ns3 : a b c ? c\n\n"; H = "g : a b ? a * b\nh : x ? x > 5\n"; D = "gd :\n\t\tx\n\t\ty\n\t\tp : -3\n\t? x + y\n\n"
# (式, 既定, strict) の True は「断る」、False は「出して、評価器と同じ」、"罠" は「罠で止まってもよい」、None は見ない
for src, dflt, st in [
    ("u : 0r8000000000000000\nu * 2", True, True), ("u : 0rFFFFFFFFFFFFFFFF\nu > 1", True, True), ("0r10 + 1", False, None),      # UInt
    ("(0x4 * 1) | 4", False, None), ("f : p ? p * 4\n\nf 0x10", False, None), ("4 * 5", False, False), ("f : p ? p + 4\n\nf 0x10", False, True),   # 番地と数
    ("f : p n ? p * n\n\n(f 0x10 2) | (f 3 2)", True, None),
    ("f : [~xs] ? xs + 1\n\nf 5", True, None),                                                                              # `[~xs]` に 1 つだけ
    ("xs : 1 2 3\n\nf : k ? xs ' @k\n\nf 2", True, True),                                                                      # 添字の `@k`
    (X + "f : i ? s3 1 (g (xs ' (i + 0))) 7\n\nf 1", False, False), (X + "f : i ? s3 1 (g (xs ' (i + 0))) 7\n\nf 9", None, "罠"),  # 実引数の位置の `!_`
    (X + "f : n ? xs ' (n)\n\nf 2", False, False),                                                                              # 括弧つきの名前の鍵は値
    (H + "(g (h 1) 3) 4", None, True), ("inc : x ? x + 1\n(inc (3 < 2)) 5", None, False), ("add : x y ? x + y\n(add 1) 5", None, False), (H + "(g 2 3) 4", False, False),                                                         # 残った関数が後ろの値を受け取る(R83)
    (D + "gd 10 (|(3 < 2)|) 100", None, True), (D + "gd 10 5 100", False, False),
    ("q :\n\t\tx\n\t\ty : 1\n\t? x + y\n\n(q 1) 5", None, True),
    (H + "k : x ? (g (x > 5) 3) 4\n\nk 1", None, False), (H + "k : x ? (g (x > 5) 3) 4\n\nk 9", None, False)]:                                              # 既定値つきの仮引数
    for strict, refuse in ((False, dflt), (True, st)):
        if refuse is None: continue
        got, why = asm(src + "\n", strict); want = None if refuse is True else interp(src + "\n", strict)
        check(repr(src[-34:]) + (" --strict" if strict else ""), (got is None and "出せません" in why or got is None and "出せます" in why) if refuse is True else got in (want, refuse), (want, got, why[:200]))
print("全部 ok" if not FAIL else "失敗 %d 件" % len(FAIL)); sys.exit(1 if FAIL else 0)
