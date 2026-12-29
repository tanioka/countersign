"""--par と Int の最小値(既定の --intmin): 答えを値の語と印の対で返す関数の呼びも仕事に出し、包みが印を入れ物の +24 に書く。
処理系(--check-int。64 ビットの Int)・直列・並列(いくつかの順番)の答えが同じかを見る。"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
code = open(os.path.join(HERE, "test_asm_par.py"), encoding="utf-8").read()
ns = {"__name__": "test_asm_par_parts", "__file__": os.path.join(HERE, "test_asm_par.py")}
exec(compile(code[:code.index("progs = {")], "test_asm_par.py", "exec"), ns)
FIB = "f : n ?\n\tn < 2 : n\n\t(f (n - 1)) + (f (n - 2))\n"
M = "m : k ?\n\tk < 1 : (0 - 9223372036854775807) - 1\n\t(m (k - 1)) + 0\n"
U = "u : k ? (m k) - 1\n"         # 最小値から引いて溢れ: `!_`
cases = {
    "左が最小値": FIB + M + "(m 3) + (f 18)\n",
    "右が最小値": FIB + M + "(f 18) + (m 3)\n",
    "両方が対": M + "(m 3) - (m 4)\n",
    "最小値に足して溢れ": FIB + M + "(m 3) - (f 18)\n",
    "比べの項": FIB + M + "((m 3) + (f 18)) < 0\n",
    "枝の値が最小値": FIB + M + "g : n ?\n\tn > 5 : (m 2) + (f n)\n\t0\ng 15\n",
    "`!_` の呼び": FIB + M + U + "(u 3) + (f 18)\n",
}
def interp(src):
    import subprocess, tempfile
    d = tempfile.mkdtemp(); p = os.path.join(d, "x.sn"); open(p, "w", encoding="utf-8").write(ns["blank"](src))
    return subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", p], capture_output=True, text=True).stdout
fails = 0
for name, src in cases.items():
    want = interp(src).encode()
    outs = []
    for par, seed, every in ((None, None, None), (4, 1, None), (4, 2, 7), (4, 3, 13)):
        cpu, k, text = ns["run"](src, par, seed=seed, every=every)
        o_ = b"".join(l for l in cpu.out.splitlines(True) if not l.startswith("知らせ:".encode()))      # 溢れの知らせ(処理系は標準エラーへ出す)は比べない
        outs.append(o_ if cpu.exit == 0 else ("exit", cpu.exit, cpu.out))
    sub = text.count("bl _sign_par_submit")
    ok = all(o == want for o in outs) and sub >= 1
    if not ok: fails += 1
    print(("ok  " if ok else "NG  ") + name, want, "" if ok else (outs, sub))
print("\n全部 ok" if not fails else "\n失敗 %d 件" % fails); sys.exit(1 if fails else 0)
