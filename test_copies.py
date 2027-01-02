#!/usr/bin/env python3
"""test_copies.py — レジスタの写しを減らす段(sign_copy.py、--copies)。
使い方: python3 test_copies.py [乱数の種] [プログラムの本数] [命令の列の本数]"""
import contextlib, io, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a64emu, sign_asm, sign_copy
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); NP = int(sys.argv[2]) if len(sys.argv) > 2 else 50; NL = int(sys.argv[3]) if len(sys.argv) > 3 else 600; NR = 120; bad = 0
D = tempfile.mkdtemp(); P = os.path.join(D, "t.sn")
def check(nm, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + nm, "" if c else why); bad += not c
def asm(src, *a):
    open(P, "w", encoding="utf-8").write("`std.sn`@~\n" + src); o = io.StringIO(); e = io.StringIO(); t0, u0 = sign_asm.COPIES[0], sign_asm.TRACE[0]
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([P, "--no-lint", *a])
    finally: sign_asm.COPIES[0], sign_asm.TRACE[0] = t0, u0
    return o.getvalue() if rc == 0 else None
def run(t):
    m = a64emu.Emu(t, b"", 3_000_000); m.prof = {}; why = m.run(); return bytes(m.out).decode(errors="replace"), why, sum(m.prof.values())
def interp(): return subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True, encoding="utf-8").stdout

# 1. 形: コラッツの奇数の道から、値を写すだけの命令が消える
L = "len : n c ?\n\tn < 2 : c\n\tn % 2 = 0 : len (n / 2) (c + 1)\n\tlen (n * 3 + 1) (c + 1)\n\nprintln_int (len 27 0)\n"
t1, t0 = asm(L, "--copies"), asm(L, "--no-copies"); a1, a0 = run(t1), run(t0)
check("コラッツ 27: 答えが同じ 111 で、走る命令が 8 %% より多く減る(%d → %d)" % (a0[2], a1[2]), a1[:2] == a0[:2] and a1[0] == "111\n" and a1[2] < a0[2] * 0.92, str((a1, a0)))

# 2. 溢れを通るプログラム(旗なし・インタープリタと比べる)
V = [0, 1, 2, 5, -1, -3, 2**31, 2**61, 2**62, 2**63 - 1, -2**62, -2**63 + 1, 3074457345618258602, 3074457345618258603, 4611686018427387903]
def ex(d):
    if d == 0: return r.choice(["a", "b", "a", "b", "1", "2", "3", "7"])
    return "(%s %s %s)" % (ex(d - 1), r.choice(["*", "*", "+", "-", "+"]), ex(r.randrange(d)))
ng = []; used = n = 0
for k in range(NP):
    c = r.choice(["a < b", "%s < %s" % (ex(1), ex(1)), "%s = %s" % (ex(1), ex(0)), "%s != 0" % ex(1)])
    src = "g : a b ?\n\t%s : %s\n\t%s\n\nh : i a b ?\n\ti < 1 : (a | 11) + (b | 22)\n\th (i - 1) (%s) (%s)\n\n" % (c, ex(2), ex(3), ex(2), r.choice(["a", "b + 1", ex(1)]))
    src += "".join("0x%x # %d\n" % (0x20000 + 8 * i, r.choice(V)) for i in range(6))
    src += "".join("println_int ((%s) | 12345)\n" % q for q in ["g (@0x20000) (@0x20008)", "g (@0x20010) (@0x20018)", "h 3 (@0x20020) (@0x20028)", "h 2 (@0x20000) (@0x20018)", "g 3 5", "h 4 1 2"])
    t1, t0 = asm(src, "--copies", *(["--trace"] if k % 2 else ["--no-trace"])), asm(src, "--no-copies", "--no-trace")
    if t1 is None or t0 is None:
        if (t1 is None) != (t0 is None): ng.append((src, "出せる・出せないが違う"))
        continue
    n += 1; used += t1 != t0; a1, a0 = run(t1), run(t0)
    if a1[:2] != a0[:2] or a1[1] == "ret" and a1[0] != interp() or a1[2] > a0[2] + 40: ng.append((src, a1, a0, interp()))
for b in ng[:2]: print(*b, sep="\n---\n")
check("答え: %d 本(列が変わった物 %d 本)が、旗なし・インタープリタと同じ" % (n, used), not ng and n >= NP * 0.8 and used >= n // 2, "違い %d 本" % len(ng))

# 3. 命令の列に直に当てる: 写し・計算・枝・札・呼びを乱数で並べ、段の前と後を模擬機で走らせて、x0〜x8・x19〜x28 を比べる
R = [0, 1, 2, 3, 4, 9, 10, 11, 19, 20]
def block(labs):
    out = []
    for _ in range(r.randrange(2, 7)):
        d, a, b = r.choice(R), r.choice(R), r.choice(R)
        out += r.choice([["mov x%d, x%d" % (d, a)]] * 5 + [["mov x%d, #%d" % (d, r.randrange(4))], ["add x%d, x%d, x%d" % (d, a, b)], ["add w%d, w%d, #3" % (d, a)], ["sub x%d, x%d, #1" % (d, a)], ["mul x%d, x%d, x%d" % (d, a, b)], ["movz x%d, #7" % d, "movk x%d, #9, lsl #16" % d],
                         ["adds x%d, x%d, x%d" % (d, a, b), "ccmp xzr, x%d, #1, vc" % d, "b.vs %s" % r.choice(labs)], ["cmp x%d, x%d" % (a, b), "b.%s %s" % (r.choice(["eq", "ne", "lt", "ge"]), r.choice(labs))], ["csel x%d, x%d, x%d, lt" % (d, a, b)],
                         ["str x%d, [x29, #%d]" % (a, 8 * r.randrange(4)), "ldr x%d, [x29, #%d]" % (d, 8 * r.randrange(4))], ["stp x%d, x%d, [x29, #16]" % (a, b)], ["cbz x%d, %s" % (a, r.choice(labs))], ["bl h"]])
    return out
def emu_regs(ls, regs):
    t = ["\t.text", "\t.global _.main", "_.main:", "\tsub sp, sp, #64", "\tmov x29, sp"]
    for q, v in regs.items(): t += ["\tmovz x%d, #0x%x" % (q, v & 0xFFFF)] + ["\tmovk x%d, #0x%x, lsl #%d" % (q, v >> s & 0xFFFF, s) for s in (16, 32, 48)]
    for q in range(4): t += ["\tstr x%d, [x29, #%d]" % (q, 8 * q)]
    m = a64emu.Emu("\n".join(t + ["\tb f"] + ls + ["h:", "\tadd x0, x0, x1", "\tmov x1, x2", "\tmov x3, #5", "\tmov x9, #6", "\tmov x11, x0", "\tret"]) + "\n", b"", 4000); why = m.run(); return why, [m.r[q] for q in (*range(9), 19, 20, 21)]
ng = []; ch = ran = gone = 0
for k in range(NL):
    labs = [".L%d" % q for q in range(1, r.randrange(3, 7))] + [".Lend"]; ls = ["f:", "\tmov x28, x30", "\tmov x6, #30"]
    for q in labs[:-1]:
        ls += ["%s:" % q] + ["\t" + x for x in block(labs)]
        if r.random() < 0.35: ls += ["\tsub x6, x6, #1", "\tcbz x6, .Lend", "\tb %s" % r.choice(labs)]
    ls += [".Lend:", "\tmov x30, x28", "\tret"]; new = sign_copy.copies(list(ls), "f", k % 2 == 1); ch += new != ls; gone += len(ls) - len(new)
    for _ in range(3):
        g = {q: r.choice([0, 1, 2, 3, 5, 1 << 63, (1 << 63) - 1, (1 << 64) - 1, 1 << 62]) for q in R}
        try: w0, w1 = emu_regs(ls, g), emu_regs(new, g)
        except Exception as e: ng.append((repr(e), "\n".join(ls), "\n".join(new))); break
        if "ret" not in (w0[0], w1[0]): continue                      # どちらも終わらない輪
        ran += 1
        if w0 != w1: ng.append((g, w0, w1, "\n".join(ls), "\n".join(new))); break
for b in ng[:1]: print(*b, sep="\n---\n")
check("命令の列: %d 本(変わった物 %d 本、消えた命令 %d、終わった実行 %d 回)で、終わりのレジスタが同じ" % (NL, ch, gone, ran), not ng and ch >= NL // 2 and ran >= NL, "違い %d 本" % len(ng))
# 4. 再帰の時だけ使う入口(`<名前>.rec`)を持つ関数: 伸びる器を渡して自分を呼ぶ形を乱数で作り、段を全部切った物と比べる(2027-01-02。入口を 1 つと見ていて、誤った答えが出た)
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def rec(src, *a):
    open(P, "w", encoding="utf-8").write(src); o = io.StringIO(); F = [sign_asm.THREAD, sign_asm.COPIES, sign_asm.TRACE]; k0 = [f[0] for f in F]
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): rc = sign_asm.main([P, "--no-lint", *a])
    finally:
        for f, v in zip(F, k0): f[0] = v
    if rc: return None, False
    t = o.getvalue(); m = a64emu.Emu(t, b"", 300_000); why = m.run(); n = m.r[1]
    return (why, [m.rmem(m.r[0] + 8 * i, 8) for i in range(n)] if why == "ret" and 0 < n < 100 else n if why == "ret" else None), "bl ac.rec" in t
ng = []; cn = cr = 0
for k in range(NR):
    e = r.choice(["s~ n", "s~ (n * n)", "s~ (n * 3)", "s~ n n", "n s~", "s~ (n + b)", "s~ b"]); c = r.choice(["n > 0", "n > b", "n != 0", "n > 0 & n < 50"]); nx = r.choice(["n - 1", "n - 2", "n - b"])
    two = "b" in e + c + nx or r.random() < 0.3; ps, ar = ("n b [~s]", "(%s) b (%s)" % (nx, e)) if two else ("n [~s]", "(%s) (%s)" % (nx, e))
    body = r.choice(["%s & (ac %s) | s" % (c, ar), "\n\t%s : ac %s\n\ts" % (c, ar), "%s & (ac %s) | (s~ 7)" % (c, ar)])
    src = "0x10000 # %d\n0x10008 # 1\nac : %s ? %s\nac (@0x10000) %s9\n" % (r.choice([0, 1, 3, 6]), ps, body, "(@0x10008) " if two else "")
    (x, h), (y, _) = rec(src), rec(src, "--no-thread", "--no-copies", "--no-trace")
    cn += x is not None; cr += h
    if x != y: ng.append((src, x, y))
for b in ng[:2]: print(*b, sep="\n---\n")
check("再帰の入口を持つ関数: %d 本(その入口を呼ぶ物 %d 本)で、段を切った物と同じ" % (cn, cr), not ng and cr >= NR // 4, "違い %d 本" % len(ng))
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
