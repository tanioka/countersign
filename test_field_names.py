#!/usr/bin/env python3
"""構造体の欄の名前が、木の節の種類(`seq`・`def`・`id`・`lam` …)と同じ綴りの時。
欄は `(名前, 値)` の組で持つので、木をたどる段が節と取り違えて、断ったり落ちたりしていた。`seq`・`id`・`addr` は通信の組などで普通に使う名前。
処理系・コンパイラの答えを、同じ形を当たり前の名前(`zz1`)で書いた時と比べる。使い方: python3 test_field_names.py"""
import os, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T, sign_asm, sign_interp
P2 = "p :\n\tN : 4\n\tzz : 5\n\n"
FORM = {"欄 1 つ": ("p : [N : 4]\n(p ' N) + 0", "4"), "欄 2 つ": (P2 + "(p ' N) * 10 + (p ' zz)", "45"), "後ろの欄": ("p :\n\tzz : 5\n\tN : 4\n\n(p ' N) * 10 + (p ' zz)", "45"),
        "入れ子": ("p :\n\tq :\n\t\tN : 4\n\t\tzz : 5\n\ty : 6\n\n((p ' q) ' N) * 10 + (p ' y)", "46"), "メモリ": ("0x10000 # 4\np :\n\tN : @0x10000\n\tzz : 5\n\n(p ' N) * 10 + (p ' zz)", "45"),
        "関数の答え": ("0x10000 # 4\nmk : a b ? [\n\tN : a\n\tzz : b\n]\n(mk (@0x10000) 5) ' N", "4"), "括りの名前": (P2 + "g : [N] ? N + 1\ng p", "5"), "式の欄": ("f : x ? x + 1\np :\n\tN : f 3\n\tzz : 5\n\n(p ' N) * 10 + (p ' zz)", "45"),
        "値の名前": ("N : 4\nN + 1", "5"), "仮引数": ("f : N ? N + 1\nf 4", "5"), "関数の名前": ("N : x ? x + 1\nN 4", "5"), "長さ": (P2 + "||p||", "2"), "欄と同じ名前の定義": (P2 + "N : 7\n(p ' N) * 10 + N", "47"), "印字": (P2 + "p", "[N: 4, zz: 5]")}
bad = 0
def ng(what, src, got, want): global bad; bad += 1; print("NG  %s 答え %s / %s\n%s" % (what, want, got, src))
for n in ["zz1"] + sorted(sign_asm.NODE_KINDS):
    for f, (s, want) in FORM.items():
        src, want = s.replace("N", n) + "\n", want.replace("N", n)
        i = T.interp(src)
        if i != want: ng("処理系 " + f, src, i, want)
        if f == "印字": continue                                      # 構造体そのものの印字は、コンパイラの綴りが違う
        try: c = T.comp(src)
        except Exception as e: c = "落ちた %s %s" % (type(e).__name__, e)
        if T.norm(c) != T.norm(want): ng("コンパイラ " + f, src, c, want)
# 取り込むファイルの欄(付け替えは、取り込むファイルにもそろって掛かる)
D = tempfile.mkdtemp(); open(os.path.join(D, "lib.sn"), "w").write("pkt :\n\tseq : 4\n\tlam : 5\n\nmkp : a b ? [\n\tseq : a\n\tdef : b\n]\n")
def comp_at(src, *fl):
    import contextlib, io, emu_cpu
    f = os.path.join(D, "a.sn"); open(f, "w").write(src); o, e = io.StringIO(), io.StringIO(); sign_asm.STRICT[0] = sign_asm.DVS_ASM[0] = sign_interp.STRICT_GATES = False
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([f, "--no-lint", "--target=linux", "--strict"])
    return "断り " + e.getvalue().strip().split("\n")[-1] if rc else emu_cpu.run_asm(o.getvalue(), linux=True)[1].strip()
for s, want in [("(pkt ' seq) * 10 + (pkt ' lam)", "45"), ("seq : 9\n(pkt ' seq) * 100 + seq", "409"), ("(mkp 1 2) ' def", "2")]:
    g = comp_at("`lib.sn`@~\n\n" + s + "\n")
    if g != want: ng("取り込み", s, g, want)
# 付け替えられない時(同じ綴りの文字列がある・外へ出す名前)は、落ちずに理由を言って断るか、正しい答え
for s in ["p :\n\tseq : (@0x10000)\n\tzz : 5\n\ns : `seq`\n(p ' seq) + ||s||", "#seq : 3\np :\n\tseq : (@0x10000)\n\tzz : 5\n\n(p ' seq) + 1"]:
    g = comp_at("0x10000 # 4\n" + s + "\n")
    if not (g in ("7", "5") or g.startswith("断り") and "`seq`" in g): ng("付け替えられない欄", s, g, "断るか正しい答え")
print("%d 件 NG" % bad if bad else "全部 ok(名前 %d × 形 %d)" % (len(sign_asm.NODE_KINDS) + 1, len(FORM))); sys.exit(1 if bad else 0)
