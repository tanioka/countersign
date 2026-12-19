#!/usr/bin/env python3
"""コンパイラの小数: 装置つき(--real-dev)で小数が使える事と、小数の仮引数に `!_` が来た呼びが走らない事(処理系と同じ)。
前の半分は a64emu で、後ろの半分は clang・ld.lld・qemu-aarch64 がある所だけ。"""
import os, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0; SIGN = os.path.join(HERE, "sign.py")
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def ok(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name + ("" if c else "\n" + str(why)[:900])); bad += not c
def sh(*a, t=120): return subprocess.run(list(a), cwd=D, capture_output=True, text=True, input="", timeout=t)
def put(src): open(os.path.join(D, "t.sn"), "w", encoding="utf-8").write(src)
U = "0x9000000 # "; V = "v : x ?\n\tx > 1.0 : x\n\n"
for nm, src, want in [("本体が読まない口", V + f"g : x ? {U}65\n\ng (v 0.5)\ng (v 1.5)\n", "A"), ("足し算で消えない", V + f"g : x ?\n\t(x + 1.0) < 9.0 : {U}65\n\ng (v 0.5)\ng (v 1.5)\n", "A"),
                      ("2 つの口", V + f"g : x y ? (x + y) < 9.0 & ({U}65)\n\ng (v 0.5) 1.0\ng 1.0 (v 0.5)\ng (v 2.5) (v 2.5)\n", "A"), ("末尾の呼び", V + f"g : n x ?\n\tn = 0 : {U}66\n\t({U}65) : g (n - 1) (v x)\n\ng 3 2.0\ng 3 0.5\n", "AAABA"),
                      ("-0.0 は値", f"g : x ? {U}65\n\ng (0.0 * (0.0 - 1.0))\n", "A")]:
    put(src); i = sh(sys.executable, SIGN, "t.sn"); a = sh(sys.executable, SIGN, "--asm", "t.sn"); open(os.path.join(D, "t.s"), "w").write(a.stdout)
    e = sh(sys.executable, os.path.join(HERE, "a64emu.py"), "t.s").stdout
    ok("小数の口に `!_`: " + nm, i.stdout == want and f"out=b'{want}'" in e, (i.stdout, e, a.stderr[-300:]))
qemu = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")
def elf(src):
    put(src); return sh(sys.executable, SIGN, "--asm", "t.sn", "--target=linux", "--real-dev", "--elf=" + os.path.join(D, "x"))
if not (qemu and shutil.which("clang") and shutil.which("ld.lld")): print("見送り: clang・ld.lld・qemu-aarch64 が要る")
else:
    P = "`std.sn`@~\n"
    for nm, src in [("式", "println_float 1.5\nprintln_float ((7 / 2.0) - 4.0)\n"), ("関数と繰り返し", "sq : x n ?\n\tn = 0 : x\n\tsq (((x * x) + 2.0) / (x + x)) (n - 1)\n\nprintln_float (sq 1.0 5)\n"), ("整数と混ぜる", "t : 2243\nprintln_float ((t * 1.0) / 100)\nprintln_int t\n"),
                    ("`!_`", V + "println_float (v 0.5)\nprintln_float (v 2.5)\n"), ("メモリ", "0x00600000 # 2.5\nprintln_float (@0x00600000)\n")]:
        c = elf(P + src); i = sh(sys.executable, SIGN, "t.sn"); q = sh(qemu, "./x") if c.returncode == 0 else c
        ok("--real-dev の小数: " + nm, c.returncode == 0 and i.stdout and q.stdout == i.stdout, (c.stderr[-300:], i.stdout, q.stdout))
    c = elf(P + "N : 0x00600000\nV : 0x00600010\ninit : z ? (N # 0) & (V # 0)\navg : s n ? (s * 1.0) / n\ntick : z ?\n\t(@N) >= 4 : 0\n\t((N # ((@N) + 1)) & (V # ((@V) + 5))) : seq2 (println_int (@V)) (println_float ((avg (@V) (@N)) / 2))\n")
    try: o = subprocess.run([qemu, "./x"], cwd=D, stdin=subprocess.DEVNULL, capture_output=True, timeout=4).stdout if c.returncode == 0 else b""
    except subprocess.TimeoutExpired as e: o = e.stdout or b""
    ok("--real-dev の小数: `tick` の中", o.decode().split() == "5 2.5 10 2.5 15 2.5 20 2.5".split() and "zz_" not in c.stderr, (c.stderr[-300:], o))
print("全部通った" if not bad else f"{bad} 件 NG"); sys.exit(bool(bad))
