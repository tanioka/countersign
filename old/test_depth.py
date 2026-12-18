"""test_depth.py — 入れ子の深さの上限(value_spec V10): 再帰する関数の入口でスタックの残りを見て、足りなければ**走っているいちばん外の行を打ち切る**。
行の答えは `!_` で、information を出し、次の行は走る。`|`・`,` でも捕まらない。打ち切られた定義は覚えず、読んだ行も打ち切られる。
上限の値は実装の都合(R)で、機械語は RLIMIT_STACK(上限 64 MiB)から余白を引いた分。疑似カーネルの上限は 8 MiB(fake_kernel.rlimit_stack)。"""
import sys, os
src_ = open("test_inline.py", encoding="utf-8").read().split("SAME = [")[0]
exec(src_)

DEEP = "s : n ?\n\tn = 0 : 0\n\tn + (s (n - 1))\n"
# 浅い再帰は今まで通り(上限に届かない)
a, text = asm_run(DEEP + "s 1000\n")
check("浅い再帰の答え", a.splitlines()[-1] == "500500" and "resource-depth" not in a, a[-120:])
check("再帰する関数の入口に検査が入る", "b.lo _sign_deep" in text)
# 深い再帰: 行の答えが `!_`(途中まで足した数を答えにしない)。知らせは打ち切った行ごとに 1 回
N = 400000
a, text = asm_run(DEEP + "s %d\n" % N, limit=400_000_000)
check("深い再帰: 行の答えは `!_`", a.splitlines()[-1] == "__" and a.count("resource-depth") == 1, a[-200:])
def run(name, prog, last, told):
    a, text = asm_run(prog, limit=400_000_000)
    check(name, a.splitlines()[-1] == last and a.count("resource-depth") == told, "%r %d" % (a[-80:], a.count("resource-depth")))
    return text
run("`|` でも捕まらない", DEEP + "(s 400000) | 0\n", "__", 1)
run("`,` の単位として消えない", DEEP + "(s 400000) , 1\n", "__", 1)
run("読まない右は打ち切らない", DEEP + "5 | (s 400000)\n", "5", 0)
run("次の行は走る", DEEP + "s 400000\ns 4\n", "10", 1)
run("行ごとに別々", DEEP + "s 400000\ns 400000\n0x100 # 9\n@0x100\n", "9", 2)
run("打ち切られた定義を読む行も打ち切り", DEEP + "v : s 400000\nv | 3\n", "__", 2)
run("打ち切られた定義を読まない行は走る", DEEP + "v : s 400000\n5 | v\n", "5", 1)
run("関数の中で読む", DEEP + "v : s 400000\nf : x ? x + v\nf 3\n", "__", 2)
run("定義を読む定義", DEEP + "v : s 400000\nw : v + 1\nw | 3\n", "__", 3)
run("文字列を返す再帰", "mk : n ?\n\tn < 1 : `a`\n\t`b` (mk (n - 1))\n\nmk 300000\n", "__", 1)
run("文字列を返す再帰(浅い)", "mk : n ?\n\tn < 1 : `a`\n\t`b` (mk (n - 1))\n\nmk 3\n", "`bbba`", 0)
run("器を返す再帰", "up : n ?\n\tn < 1 : 0 0\n\t(up (n - 1))~ n\n\nup 300000\n", "__", 1)
run("器を返す再帰のあとの行", "up : n ?\n\tn < 1 : 0 0\n\t(up (n - 1))~ n\n\n||(up 300000)||\nup 3\n", "[0, 0, 1, 2, 3]", 1)
# 末尾再帰は深さを使わない(検査も要らない)
a, text = asm_run("loop : n acc ?\n\tn = 0 : acc\n\tloop (n - 1) (acc + n)\nloop 300000 0\n", limit=400_000_000)
check("末尾再帰は上限に届かない", a.splitlines()[-1] == "45000150000" and "resource-depth" not in a, a[-100:])
# 相互再帰(非末尾)
M = "ev : n ?\n\tn = 0 : 0\n\t1 + (od (n - 1))\nod : n ?\n\tn = 0 : 0\n\t1 + (ev (n - 1))\n"
a, text = asm_run(M + "ev 1000\n")
check("相互再帰(浅い)", a.splitlines()[-1] == "1000" and "resource-depth" not in a, a[-100:])
a, text = asm_run(M + "ev 600000\n", limit=400_000_000)
check("相互再帰(深い): 知らせが出て、正常に終わる", "resource-depth" in a and a.splitlines()[-1] == "__", a[:200])
# 再帰しない関数・非再帰の呼びには検査が入らない
a, text = asm_run("f : x ? x + 1\nf 5\n")
check("再帰しない関数に検査は入らない", "_sign_deep" not in text and "_sign_row_mark" not in text, "")
a, text = asm_run("loop : n acc ?\n\tn = 0 : acc\n\tloop (n - 1) (acc + n)\nloop 30 0\n")
check("末尾再帰だけの行に戻り先は要らない", "_sign_row_mark" not in text, "")
# 知らせの行番号(V11): 走っている行と、入れなかった所の行。実コマンドと同じ入口(sign_asm.main)で出す
import tempfile, contextlib, io, re
def cli(src, *opt):
    d = tempfile.mkdtemp(); p, o = os.path.join(d, "t.sn"), os.path.join(d, "t.s"); open(p, "w", encoding="utf-8").write(src)
    with contextlib.redirect_stderr(io.StringIO()) as e: rc = sign_asm.main([p, "--target=linux", "-o", o, *opt])
    sign_asm.STRICT[0] = False
    if rc: return "出せない " + e.getvalue()
    k = fake_kernel.Kernel(); k.thread_limit = 400_000_000
    class KC(CPU):
        def syscall(self, n): return k.handle(self, n)
    cpu = KC(open(o, encoding="utf-8").read())
    try: cpu.run("_start", limit=400_000_000)
    except SystemExit: pass
    return cpu.out.decode("utf-8", "replace")
def notes(a): return [(m.group(1), m.group(2)) for m in re.finditer(r"row \(line (\d+)\).*?(?: \[line ([^\]]*)\])?\n", a)]
for opt in (["--strict"], ["--strict", "--no-sir"], []):
    for name, src, want, last in (
            ("式の行", "s : n ?\n\tn = 0 : 0\n\tn + (s (n - 1))\n\ns 3\n\ns 400000\n", [("7", "3")], "__"),
            ("定義の行と、それを読む行", "s : n ?\n\tn = 0 : 0\n\tn + (s (n - 1))\n\nv : s 400000\ns 4\nv | 3\n", [("5", "3"), ("7", None)], "__"),
            ("2 つの行から呼ぶ", "s : n ?\n\tn = 0 : 0\n\tn = 7 : 1 + (s (n - 1))\n\tn + (s (n - 1))\n\ns 400000\n5\n", [("6", "3 or 4")], "5"),
            ("相互再帰", "ev : n ?\n\tn = 0 : 0\n\t1 + (od (n - 1))\n\nod : n ?\n\tn = 0 : 0\n\t1 + (ev (n - 1))\n\n\nev 600001\n", None, "__")):
        if name == "2 つの行から呼ぶ" and opt == ["--strict"]: want = []      # SIR の道は、答えを使わない途中の行を走らせない(知らせも出ない)
        a = cli(src, *opt); got = notes(a)
        ok = got == want if want is not None else len(got) == 1 and got[0][0] == "10" and got[0][1] in ("3", "7")
        check("知らせの行: %s %s" % (name, opt), ok and a.strip().splitlines()[-1] == last, "%r %r" % (got, a[-160:]))
a, text = asm_run(DEEP + "s 400000\n", limit=400_000_000)
check("位置の分からない木では行番号を出さない", "(line" not in a and "[line" not in a and "resource-depth" in a, a[:300])
# --work-limit=N(V10・V11): 計算の量の上限。付けなければ数えない
W = "up : x ?\n\tup (x + 1)\n\ncnt : n ?\n\tn = 0 : 0\n\tcnt (n - 1)\n\nsm : n ?\n\tn < 1 : 0\n\tn + (sm (n - 1))\n\nev : n ?\n\tn = 0 : 0\n\tod (n - 1)\n\nod : n ?\n\tn = 0 : 1\n\tev (n - 1)\n\n"
for opt in (["--strict"], ["--strict", "--no-sir"], []):
    for src, last, told in (("up 0", "__", 1), ("(up 0) | 3", "__", 1), ("3 | (up 0)", "3", 0), ("up 0\n0x100 # 5\n@0x100", "5", 1), ("cnt 900", "0", 0), ("cnt 1100", "__", 1), ("sm 900", "405450", 0), ("sm 1100", "__", 1),
                            ("ev 600", "0", 0), ("ev 1200", "__", 1), ("v : up 0\nv | 3", "__", 2), ("v : up 0\n5 | v", "5", 1), ("(cnt 700) + (cnt 700)", "__", 1), ("0x100 # (cnt 700)\ncnt 700", "0", 0)):
        a = cli(W + src + "\n", "--work-limit=1000", *opt)
        check("--work-limit %r %s" % (src, opt), a.strip().splitlines()[-1] == last and a.count("resource-work") == told and "resource-depth" not in a, a[-200:])
a = cli(DEEP + "v : s 400000\nv | 3\n", "--strict", "--work-limit")
check("--work-limit があっても、深さの打ち切りは深さの知らせ", a.count("resource-depth") == 2 and "resource-work" not in a and a.strip().endswith("__"), a[-300:])
a = cli(W + "cnt 5\n", "--strict"); check("付けなければ前のまま", a.strip() == "0", a[-100:])
for o in ("--work-limit=0", "--work-limit=x", "--work-limit=-3"): check("N の誤り " + o, cli("3\n", o).startswith("出せない エラー: --work-limit"), o)
check("--par とは併せられない", cli(W + "cnt 5\n", "--work-limit=9", "--par=2").startswith("出せない") and "--par" in cli(W + "cnt 5\n", "--work-limit=9", "--par=2"), "")
# 打ち切りの要る行が 1 つも無くても、数える命令の置き場と飛び先が出ていること(疑似機械は読まない名前を見逃すので、.s の字面で見る)
import re
for opt in (["--strict", "--no-sir"], ["--strict"], []):
    for src in ("3 | (up 0)", "up 0", "3"):
        open("/tmp/_wl.sn", "w", encoding="utf-8").write(W + src + "\n")
        import sign_asm, contextlib, io
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): sign_asm.main(["/tmp/_wl.sn", "--target=linux", "--work-limit=1000", "-o", "/tmp/_wl.s", *opt])
        t = open("/tmp/_wl.s", encoding="utf-8").read()
        lost = sorted(n for n in set(re.findall(r"(?<![\w.])_sign_\w+", re.sub(r"//.*", "", t))) if not re.search(r"(?m)^\s*%s:|\.(?:comm|lcomm|set|equ)\s+%s\b" % (n, n), t))
        check("指す名前がすべて出ている: %r %s" % (src, opt), not lost, lost)
# --target=bare: 限界は起動部の `_stack_limit`(無ければ検査しない)。知らせは `_sign_cut`(+0 回数、+8 行の文、+16 入れなかった所の文)に残す。答えの `!_` は Int なら印の値、ほかは長さ 0
import emu_dev, sign_interp, sign_asm
sign_asm.WORK_LIMIT[0] = None; sign_asm.STRICT[0] = False          # 上の cli が立てた設定を戻す
BCPU = emu_dev.load_cpu_class()["Cpu"]
def bare(src, limit):
    class B(BCPU): externs = {"_stack_limit": limit} if limit else {}
    cpu = B(sign_asm.generate(sign_interp.parse_source(src), "bare")); sp0 = cpu.r["sp"]; cpu.run("_.main", limit=60_000_000)
    at = cpu.data.get("_sign_cut"); ld = lambda a: cpu.load(a, 8)
    txt = lambda a: bytes(cpu.mem.get(a + 8 + i, 0) for i in range(ld(a))).decode() if a else ""
    return cpu.r["x0"], cpu.r["x1"], (ld(at), txt(ld(at + 8))) if at else (0, ""), cpu.r["sp"] == sp0, ld(cpu.data["_sign_stack_limit"]) if "_sign_stack_limit" in cpu.data else 0
V_ = 1 << 63; TOP_ = 0x7FFF0000; LIM_ = TOP_ - 65536
MK_ = "mk : n ?\n\tn < 1 : `a`\n\t`b` (mk (n - 1))\n\n"; UP_ = "up : n ?\n\tn < 1 : 0 0\n\t(up (n - 1))~ n\n\n"
for name, src, x0, told in (("浅い", "s 100\n", 5050, 0), ("深い", "s 5000\n", V_, 1), ("次の行", "s 5000\ns 5000\ns 4\n", 10, 2), ("`|`", "(s 5000) | 3\n", V_, 1), ("読まない右", "3 | (s 5000)\n", 3, 0), ("定義", "v : s 5000\nv | 3\n", V_, 2), ("関数を通す定義", "v : s 5000\nf : x ? x + v\nf 3\n", V_, 2)):
    r = bare(DEEP + src, LIM_); check("bare: " + name, (r[0], r[2][0]) == (x0, told) and r[3] and r[4] == 0, r)
for name, src in (("文字列", MK_ + "mk 5000\n"), ("器", UP_ + "up 5000\n")):
    r = bare(src, LIM_); check("bare: %sを返す再帰" % name, r[1] == 0 and r[2][0] == 1 and r[3], r)
check("bare: 打ち切った行の文", "running row is cut off" in bare(DEEP + "s 5000\n", LIM_)[2][1])
r = bare(DEEP + "s 5000\n", None); check("bare: `_stack_limit` が無ければ検査しない", (r[0], r[2][0]) == (12502500, 0), r)
check("bare: 再帰が無ければ何も足さない", "_sign_" not in sign_asm.generate(sign_interp.parse_source("f : x ? x + 1\nf 3\n"), "bare"))
# Lean の証明(test_sirz*_lean.py)は検査を除いた命令列についての物。既定の出力から、検査のために足した命令だけを除くと、検査なしの出力と 1 行も違わないこと
def plain(text):
    """検査つきの bare の出力から、足した命令を除く(関数の入口の 6 行・打ち切りへ跳ぶ口・行の頭と打ち切りの後・実行環境)"""
    t = text[:text.index("\n\t.text\n// 入れ子の深さの上限")] if "\n\t.text\n// 入れ子の深さの上限" in text else text
    L = [re.sub(r"\s*//.*", "", l) for l in t.splitlines()]; out = []; i = 0
    while i < len(L):
        if L[i:i + 1] == ["\tmov x9, sp"] and L[i + 1:i + 5] == ["\tadrp x10, _sign_stack_limit", "\tadd x10, x10, :lo12:_sign_stack_limit", "\tldr x10, [x10]", "\tcmp x9, x10"]: i += 6; continue
        if L[i] == "\tbl _sign_depth_init": i += 1; continue
        if L[i] == "\tadrp x13, _sign_stack_limit": i += 3; continue
        m = re.match(r"\tadrp x0, _sign_note_\d+$", L[i])
        if m and L[i + 2] == "\tbl _sign_row_mark":                                   # 行: 頭の 4 行と、終わりの `b 終わり / 打ち切りの口: … / 終わり:`
            c = L[i + 3].split(", ")[1]; j = L.index(c + ":"); e = L[j - 1].split()[1]; k = L.index(e + ":", j)
            L[j - 1:k + 1] = []; i += 4; continue
        if L[i].startswith("_sign_note_"): L[i - 1:i + 3] = []; out.pop(); i -= 1; continue
        out.append(L[i]); i += 1
    names = {}; r = []                                                               # 番号だけが違うラベルをそろえる。空の節の切り替えは除く
    for l in out:
        if l.strip() in ("", ".text", ".section .rodata"): continue
        r.append(re.sub(r"\.L\d+\b", lambda m: names.setdefault(m.group(0), ".L#%d" % len(names)), l))
    return r
P_ = [DEEP + "s 10\n", DEEP + "s 10\ns 11\n", "fact : n ?\n\tn <= 1 : 1\n\tn * (fact (n - 1))\nfact 9\n", "fib : n ?\n\tn < 2 : n\n\t(fib (n - 1)) + (fib (n - 2))\nfib 9\n",
      "g : n a ?\n\tn = 0 : a\n\tg (n - 1) (a + n)\ng 9 0\n", "ev : n ?\n\tn = 0 : 0\n\t1 + (od (n - 1))\nod : n ?\n\tn = 0 : 0\n\t1 + (ev (n - 1))\nev 8\n", "f : x ? x * 2 + 1\nf 4\n"]
for src in P_:
    nodes = lambda: sign_interp.parse_source(src)
    on = sign_asm.generate(nodes(), "bare"); sign_asm.DEPTH_CHECK[0] = False; off = sign_asm.generate(nodes(), "bare"); sign_asm.DEPTH_CHECK[0] = True
    a_, b_ = plain(on), plain(off); d_ = next(((x, y) for x, y in zip(a_, b_) if x != y), (len(a_), len(b_)))
    check("検査を除くと証明した命令列: %r" % src[-12:], a_ == b_, d_)
print("全部 ok" if not FAIL else "失敗 %d 件: %s" % (len(FAIL), ", ".join(FAIL)))
sys.exit(1 if FAIL else 0)
