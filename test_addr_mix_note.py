#!/usr/bin/env python3
"""番地と数の混ぜ(R62。答えは `!_`)を、既定のモードの評価器もコンパイラも知らせること。混ぜていないプログラムには出さないこと。
  python3 test_addr_mix_note.py"""
import os, sys, subprocess, tempfile, signal, time
R = os.path.dirname(os.path.abspath(__file__)); D = tempfile.mkdtemp(); bad = 0
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def check(name, got, want):
    global bad; ok = got == want; bad += not ok
    print("%s  %s" % ("ok " if ok else "NG ", name) + ("" if ok else ": %r 期待 %r" % (got, want)))
def run(s, *a):
    open(os.path.join(D, "t.sn"), "w", encoding="utf-8").write(s)
    return subprocess.run([sys.executable, os.path.join(R, "sign.py"), *a, "t.sn"], capture_output=True, text=True, cwd=D, timeout=300)
def asm(s): return run(s, "--asm", "--no-lint", "-o", "t.s").stderr
K = "警告: address-number-mix"
H = "`std.sn`@~\nL : 0x500000\n"
r = run(H + "L + 4 # 7\nprintln_int 1\nL + 8 # 7\nL - 4 # 7\n").stderr
check("評価器: 演算子ごとに 1 つ、ほかの行も言う", (r.count(K), "[3 行目](ほかに 5 行目)" in r, "[6 行目]" in r), (2, True, True))
for nm, s, want in [
  ("いちばん外の行", H + "L + 4 # 7\n", "いちばん外の行の `+`"),
  ("関数の仮引数", H + "f : i ? (L + i) # 7\nf 4\n", "関数 f の中の `+`"),
  ("関数の中の比べ", H + "f : p ?\n\tp > 5 : 1\n\t0\n\nprintln_int (f 0x10)\n", "関数 f の中の `>`"),
  ("数 * 番地", H + "f : i ? L + (4 * 0x2)\nf 4\n", "`*`")]:
    e = asm(s); check("コンパイラ: " + nm, K in e and want in e, True)
for nm, s in [("番地の差を足す", H + "f : i ? (L + (0x4 * i)) # 7\nf 2\nL + 0x8 # 1\nprintln_int (@(L + 0x8))\n"), ("std.sn の並び", "`std.sn`@~\nseq2 (arr_set 0x500000 1 5) (println_int (arr_get 0x500000 1))\n"),
              ("番地どうしの比べ", H + "f : p ?\n\tp > 0x5 : 1\n\t0\n\nprintln_int (f 0x10)\n")]:
    check("混ぜていない(%s): 出ない" % nm, (K in run(s).stderr, K in asm(s)), (False, False))
for f in ("se.sn", "led_pure_run.sn", "suika_flat.sn"):
    e = subprocess.run([sys.executable, os.path.join(R, "sign.py"), "--asm", os.path.join(R, "samples", f), "--no-lint", "-o", os.path.join(D, "x.s")], capture_output=True, text=True, timeout=300)
    check("見本 %s: 組めて、出ない" % f, (e.returncode, K in e.stderr), (0, False))
if os.name == "posix":                                   # 止まらないプログラムを Ctrl+C で止めた時も出る
    open(os.path.join(D, "t.sn"), "w").write("L : 0x500000\nf : n ? f (n + 1)\nL + 4 # 3\nf 0\n")
    p = subprocess.Popen([sys.executable, os.path.join(R, "sign.py"), "t.sn"], cwd=D, stderr=subprocess.PIPE, text=True)
    time.sleep(3); p.send_signal(signal.SIGINT); e = p.communicate(timeout=60)[1]
    check("Ctrl+C で止めた時も知らせる", ("中断しました" in e, K in e), (True, True))
print("\n全部通った" if not bad else "\n%d 件 食い違い" % bad); sys.exit(1 if bad else 0)
