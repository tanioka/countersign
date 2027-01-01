#!/usr/bin/env python3
"""test_align.py — 輪の頭の位置をそろえる段(sign_align.py)。組み立てた後の番地まで見る。"""
import contextlib, io, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import a64emu, sign_align, sign_asm
bad = 0; D = tempfile.mkdtemp(); P = os.path.join(D, "t.sn")
def check(nm, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + nm, "" if c else why); bad += not c
def asm(src, *a):
    open(P, "w", encoding="utf-8").write("`std.sn`@~\n" + src); o = io.StringIO(); k = sign_asm.LOOPALIGN[0]
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): rc = sign_asm.main([P, "--no-lint", "--target=linux", *a])
    finally: sign_asm.LOOPALIGN[0] = k
    return o.getvalue() if rc == 0 else ""
def run(t): m = a64emu.Emu(t, b"", 3_000_000); m.prof = {}; w = m.run(); return bytes(m.out), w, sum(m.prof.values())

PROGS = [("up", "up : i n ?\n\ti < n : up (i + 1) n\n\ti\n\nprintln_int (up 0 300)\n"),
         ("len", "len : n c ?\n\tn < 2 : c\n\tn % 2 = 0 : len (n / 2) (c + 1)\n\tlen (n * 3 + 1) (c + 1)\n\nprintln_int (len 27 0)\n"),
         ("hit", "hit : n d ?\n\td * d > n : 1\n\tn % d = 0 : 0\n\thit n (d + 1)\n\nprintln_int (hit 9973 2)\n"),
         ("go", "go : i n acc ?\n\ti >= n : acc\n\tgo (i + 1) n (acc + (dn i))\n\ndn : n ? n * n + 1\n\nprintln_int (go 0 50 0)\n")]
for f, src in PROGS:
    t, t0 = asm(src), asm(src, "--no-loopalign"); a, b = run(t), run(t0)
    check("%s: 答えも、走る命令の数も同じ" % f, a == b and a[1] == "ret", str((a, b)))
    check("%s: 変わるのは、関数の前の指示と nop だけ" % f, [l for l in t.split("\n") if l != "\tnop" and ".p2align 4  // 輪" not in l] == [l for l in t0.split("\n") if l != "\tnop"] and t != t0)
t = asm("f : n ? n * 3 + 1\n\ng : n ?\n\tn < 2 : n\n\t(g (n - 1)) * 5 + (f n)\n\nprintln_int (g 9)\n")
check("輪の無い関数は、冷たい道から戻る飛びがあっても、そろえない", not re.search(r"// 輪の頭.*\n(\tnop\n)*(f|g):", t) and re.search(r"(?m)^f:", t) is not None, t[:300])

clang = next((c for c in ("clang", "clang-18", "clang-19", "clang-17", "aarch64-linux-gnu-as") if shutil.which(c)), None)
dump = next((c for c in ("llvm-objdump", "llvm-objdump-18", "llvm-objdump-19", "llvm-objdump-17", "aarch64-linux-gnu-objdump") if shutil.which(c)), None)
if not clang or not dump: print("組み立てる道具が無いので、番地は見ない")
else:
    for f, src in PROGS:
        # 札は消えるので、輪の頭に名前を足してから組み立てる
        ls = asm(src).split("\n"); at = ls.index(f + ":"); end = next((k for k in range(at + 1, len(ls)) if re.match(r"[A-Za-z_][\w$.]*:", ls[k])), len(ls)); h = sign_align.loop_head(ls[:end], at)
        ls[h] = "zz_head:\n" + ls[h]; s, o = os.path.join(D, "a.s"), os.path.join(D, "a.o"); open(s, "w", encoding="utf-8").write("\n".join(ls))
        r = subprocess.run([clang, *(["--target=aarch64-linux-gnu", "-c"] if "clang" in clang else []), s, "-o", o], capture_output=True, text=True)
        q = subprocess.run([dump, "-t", o], capture_output=True, text=True).stdout; m = re.search(r"^([0-9a-f]+) .*\bzz_head$", q, re.M)
        check("%s: 組み立てた後の輪の頭が、16 で割った余り 8 の番地" % f, m is not None and int(m.group(1), 16) % 16 == 8, (m.group(0) if m else r.stderr[:300]))
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
