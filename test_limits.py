#!/usr/bin/env python3
"""コンパイラの資源の上限(value_spec V10・V11): --work-limit(計算の量)と、--par の深さの打ち切り。  python3 test_limits.py [--par の回数]
打ち切った行の答えは `!_`(書いた `|` でも受けない)、知らせを出し、次の行は走る。
--work-limit は a64emu で、--par は本物のスレッドが要るので qemu-aarch64 と aarch64 の as・ld で確かめる(無ければ、飛ばしたと言う)。"""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); T = tempfile.mkdtemp(); FAIL = []; N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
UNIT = -(1 << 63)
LOOP = "loop : n acc ?\n\tn = 0 : acc\n\tloop (n - 1) (acc + 1)\n\n"; FIB = "fib : n ?\n\tn < 2 : n\n\t(fib (n - 1)) + (fib (n - 2))\n\n"
EVEN = "ev : n ?\n\tn = 0 : 1\n\tod (n - 1)\nod : n ?\n\tn = 0 : 0\n\tev (n - 1)\n\n"; BLD = "bld : n acc ?\n\tn = 0 : acc\n\tbld (n - 1) (acc~ n)\n\n"


def check(name, ok, got=""):
    print("ok " if ok else "NG ", name, "" if ok else repr(got)[:300]); None if ok else FAIL.append(name)


def asm(src, *opt):
    p = os.path.join(T, "t.sn"); s = os.path.join(T, "t.s"); open(p, "w", encoding="utf-8").write(src)
    if os.path.exists(s): os.remove(s)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", p, "--target=linux", "-o", s, *opt], capture_output=True, text=True, timeout=300)
    return open(s, encoding="utf-8").read() if os.path.exists(s) else "断り " + r.stderr


def x0(text):                                                       # 行の値は表示しない(V9)ので、_.main から戻った所で止めて x0 を見る(test_row_cut.py と同じ)
    if text.startswith("断り"): return text, ""
    s = os.path.join(T, "u.s"); open(s, "w", encoding="utf-8").write(text.replace("\tbl _.main\n", "\tbl _.main\n\twfi\n", 1))
    e = subprocess.run([sys.executable, os.path.join(HERE, "a64emu.py"), s, "/dev/null", "30000000"], capture_output=True, text=True, env={**os.environ, "START": "1"})
    m = re.search(r"end=wfi x0=(-?\d+)", e.stdout); return int(m.group(1)) if m else e.stdout[-200:] + e.stderr[-200:], e.stdout


for src, lim, want, told, name in [
    (LOOP + "loop 900 0\n", 1000, 900, 0, "上限に届かない輪"), (LOOP + "loop 5000 0\n", 1000, UNIT, 1, "末尾の輪の打ち切り"),
    (LOOP + "(loop 5000 0) | 7\n", 1000, UNIT, 1, "書いた | でも受けない"), (LOOP + "loop 5000 0\nloop 10 0\n", 1000, 10, 1, "次の行は走る"),
    (LOOP + "loop 900 0\nloop 901 0\n", 1000, 901, 0, "量は行ごとに数え直す"), (FIB + "fib 20\n", 1000, UNIT, 1, "木の再帰"), (FIB + "fib 10\n", 1000, 55, 0, "木の再帰(届かない)"),
    (EVEN + "ev 5000\nev 10\n", 1000, 1, 1, "互いに呼び合う輪"), (BLD + "||(bld 50 1)||\n", 1000, 51, 0, "器を伸ばす輪(届かない)")]:
    got, err = x0(asm(src, "--work-limit=%d" % lim)); check("--work-limit " + name, got == want and err.count("resource-work") == told, (got, err[:200]))
check("--work-limit を付けなければ数えない", "_sign_work_left" not in asm(LOOP + "loop 9 0\n"))
check("--work-limit は --par と併せられない", asm(FIB + "fib 9\n", "--work-limit", "--par=2").startswith("断り"))
for bad in ("0", "x", "-1"): check("--work-limit=%s は断る" % bad, asm(LOOP + "loop 9 0\n", "--work-limit=" + bad).startswith("断り"))

tools = [shutil.which(a) or shutil.which(b) for a, b in (("qemu-aarch64-static", "qemu-aarch64"), ("aarch64-linux-gnu-as", "aarch64-linux-gnu-as"), ("aarch64-linux-gnu-ld", "aarch64-linux-gnu-ld"))]
if not all(tools): print("飛ばし  --par の打ち切り(qemu-aarch64 か aarch64 の as・ld が無い)")
else:
    IMP = "`std.sn`@~\n\ndeep : n ?\n\tn < 1 : 0\n\t1 + (deep (n - 1))\n\n" + FIB; Z = 30_000_000
    for src, want, cuts, name in [
        ("println_int ((fib 22) + (fib 21))\n", "28657\n", 0, "打ち切りの無い並列"), ("println_int ((deep 1000) + (deep 2000))\n", "3000\n", 0, "限界に届かない深さ"),
        ("lp : i acc ?\n\ti < 1 : acc\n\tlp (i - 1) (acc + i)\n\nprintln_int ((lp 2000 0) + (lp 2000 0))\n", "4002000\n", 0, "深さの検査の要らない末尾の輪"),
        ("println_int ((deep %d) | 5)\nprintln_int (deep 100)\n" % Z, "100\n", 1, "分ける所が無い(直列の形で出す)"),
        ("println_int (((deep %d) + (deep 10)) | 5)\nprintln_int ((fib 20) + (fib 19))\n" % Z, "10946\n", 1, "左で尽きる"),
        ("println_int (((deep 10) + (deep %d)) | 5)\nprintln_int ((fib 20) + (fib 19))\n" % Z, "10946\n", 1, "右で尽きる"),
        ("println_int ((deep %d) + (deep %d))\nprintln_int ((fib 20) + (fib 19))\nprintln_int ((deep %d) + (fib 20))\nprintln_int 7\n" % (Z, Z, Z), "10946\n7\n", 2, "両方・2 回")]:
        for opt in ([], ["--par=2"], ["--par=4"], ["--par=4", "--par-spec"]):
            text = asm(IMP + src, "--real-dev", *opt); bad = text[:200] if text.startswith("断り") else None
            if bad is None:
                subprocess.run([tools[1], "-o", T + "/t.o", T + "/t.s"], check=True); subprocess.run([tools[2], "-Ttext-segment=0x10000000", "-o", T + "/t", T + "/t.o"], check=True)
                for _ in range(N if opt else 1):
                    r = subprocess.run([tools[0], T + "/t"], capture_output=True, text=True, timeout=120)
                    if r.stdout != want or r.returncode or bool(r.stderr.count("resource-depth")) != bool(cuts) or opt and r.stderr.count("resource-depth") != cuts: bad = (r.returncode, r.stdout, r.stderr[:200]); break
            check("%s %s" % (name, " ".join(opt) or "直列"), bad is None, bad)
shutil.rmtree(T); print("全部 ok" if not FAIL else "失敗 %d 件" % len(FAIL)); sys.exit(1 if FAIL else 0)
