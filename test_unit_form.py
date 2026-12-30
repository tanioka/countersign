#!/usr/bin/env python3
"""test_unit_form.py — 単位の形(設計者の答え 2026-12-30、Discussion #313 のオ): `0 < x`・`1 <= x` は、成り立てば右の x を答える。
細かい範囲は core0.2 の evaluate.test.ts「the unit form」(2026-12-06)に合わせる。インタープリタ(既定・--check-int・--strict)とコンパイラの答えを見る。
使い方: python3 test_unit_form.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import sign_asm, emu_cpu
D = tempfile.mkdtemp(); bad = 0
def write(src): p = os.path.join(D, "t.sn"); open(p, "w", encoding="utf-8").write(src + "\n"); return p
def interp(src, *flags):
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *flags, write(src)], capture_output=True, text=True); return r.stdout.strip() or "出力なし " + r.stderr[-200:]
def strict(src):
    """--strict は最後の行の値を出さないので、値の段をじかに呼ぶ"""
    code = "import sys; sys.path.insert(0, %r); import sign_interp as S; S.STRICT_GATES = True; v = S.run(open(%r, encoding='utf-8').read())[-1]; print('__' if S.is_unit(v) else S.show(v))" % (HERE, write(src))
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True); return r.stdout.strip() or "出力なし " + r.stderr[-200:]
def machine(src):
    o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([write(src), "--no-lint", "--target=linux"])
    return "断り " + e.getvalue().strip()[-200:] if rc else emu_cpu.run_asm(o.getvalue(), linux=True)[1].strip()
def check(src, want, asm=True):
    global bad
    got = {"既定": interp(src), "--check-int": interp(src, "--check-int"), "--strict": strict(src)}
    if asm: got["コンパイラ"] = machine(src)
    ng = {k: v for k, v in got.items() if v != want}
    print(("NG  " if ng else "ok  ") + repr(src) + " → " + want, ng or ""); bad += bool(ng)
P, N, Z = "x : 5\n", "x : 0 - 3\n", "x : 0\n"
for s, w in ((P + "0 < x", "5"), (P + "0 <= x", "5"), (P + "1 <= x", "5"), (P + "1 >= x", "__"), (N + "0 > x", "-3"), (N + "0 >= x", "-3"), (N + "1 >= x", "-3"), (N + "0 < x", "__"),
             (Z + "0 < x", "__"), (Z + "0 <= x", "0"), (Z + "1 <= x", "__"), (Z + "0 < x + 1", "1"), (P + "(0) < x", "5"), (P + "-0 < x", "5"), (P + "0.0 < x", "5"), (P + "1.0 <= x", "5"),
             # 単位の形でない物は、左のまま
             (P + "1 < x", "1"), (N + "1 > x", "1"), (P + "2 < x", "2"), ("0 < 5", "0"), ("0 < (5)", "0"), ("0 > -5", "0"), ("1 <= 5", "1"), (Z + "y : 5\n\nx < y", "0"), (P + "-(0) < x", "0"), ("u : 0r5\n0r0 < u", "0"),
             # 右が UInt・並び、`=` は単位の形に入らない
             ("u : 0r5\n0 < u", "5"), (P + "0 = x", "__"), ("0 < 5 (3 < 2)", "5"), (P + "0 < (3 < 2)", "__"),
             # 3 項の範囲は真ん中、畳みの点なしは min・max のまま
             (P + "0 < x < 9", "5"), (P + "(0 < x) < 9", "5"), (P + "[<] 0 x", "0"), (N + "[>] 0 x", "0"),
             # 答えは使う側へ流れる
             (P + "(0 < x) + 1", "6"), (N + "(0 < x) + 1", "1"), (P + "(0 < x) | 7", "5"), (N + "(0 < x) | 7", "7"), (P + "(0 < x) & 9", "9"), ("f : y ? y * 10\nx : 5\n\nf (0 < x)", "50"),
             ("g : n ? 0 < n\n\ng 4", "4"), ("g : n ? 1 <= n\n\n(g 0) | 8", "8"), ("k : n ?\n\t0 < n : n + 100\n\t7\n\nk 3", "103"), ("k : n ?\n\t0 < n : n + 100\n\t7\n\nk (0 - 3)", "7"),
             # 点なし
             ("[0 <] 5", "5"), ("[1 <=] 7", "7"), ("[2 <] 5", "2"), ("[0 <] [+ 1] 5", "6")): check(s, w)
check("x : 5.5\n0 < x", "5.5", asm=False)                                  # コンパイラは Float の答えの印字をまだ持たない
m = machine("x : 5.5\n0 < x"); ok = "Float の答えの印字はまだ出せません" in m; bad += not ok; print(("ok  " if ok else "NG  ") + "Float の答えの印字は、内部エラーでなく断る", "" if ok else m)
check(P + "[0 < _] x", "5", asm=False)
# Int の最小値も字面なので左を答える(コンパイラは式の木で読む)。コンパイラは答えるか、最小値を運べないと止まる(main からの制限)か。右の最小値を答えてはならない
for s, w in (("(0 > -9223372036854775808) + 1", "1"), ("(1 >= (-9223372036854775808)) + 1", "2")):
    check(s, w, asm=False); m = machine(s); ok = m == w or "Int minimum" in m; bad += not ok
    print(("ok  " if ok else "NG  ") + "コンパイラ " + repr(s), "" if ok else m)
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
