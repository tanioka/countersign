"""test_asm_silent.py — コンパイラが黙って違う値を出していた形(2026-12-17 に、signet-ring の試験を両方の処理系へ通して見つけた物)。
評価器(既定のモード、--check-int)の答えと、出した機械語の答えが同じであること。断った形は「出せるはず」の一覧に無い限り数えるだけ。"""
import sys, os, io, contextlib, tempfile, subprocess
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); sys.path.insert(0, here); sys.setrecursionlimit(30000)
import sign_asm, emu_dev
run = emu_dev.load_cpu_class()["run_asm"]; T = tempfile.mkdtemp(); FAIL = []
def check(name, ok, got=""):
    print("ok " if ok else "NG ", name, "" if ok else got)
    if not ok: FAIL.append(name)
def interp(src):
    p = os.path.join(T, "i.sn"); open(p, "w", encoding="utf-8").write(src)
    return subprocess.run([sys.executable, "sign.py", p, "--check-int"], capture_output=True, text=True, timeout=120).stdout.strip().split("\n")[-1]
def asm(src, *opt):
    p = os.path.join(T, "a"); open(p + ".sn", "w", encoding="utf-8").write(src); e = io.StringIO(); sign_asm.STRICT[0] = False; sign_asm.PAR[0] = None
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(e): rc = sign_asm.main([p + ".sn", "--target=linux", "-o", p + ".s", *opt])
    sign_asm.STRICT[0] = False
    if rc: return None, e.getvalue()
    r = run(open(p + ".s", encoding="utf-8").read(), linux=True); return (r[1].strip() if r[0] != "trap" else "罠"), e.getvalue()
G = "g : n acc x ?\n\tn = 0 : acc\n\tg (n - 1) (acc~ x) x\n\n"                          # 輪の外へ出した命令が、入口の片方にだけ置かれていた(sign_opt.licm)
F = "f : xs acc n ?\n\tn = 0 : acc\n\tf xs (acc~ n) (n - 1)\n\n"                        # 回る回数を、減っていくカウンタで見積もっていなかった
R = "a : xs ?\n\t||xs|| = 1 : (xs ' 0) 1\n\t(xs ' 0) (b xs)~\n\nb : xs ?\n\t||xs|| = 1 : (xs ' 0) 2\n\t(xs ' 0) (a (xs ' 1~))~\n\n"      # 食わない辺のある輪の置き場が足りず、並びが途中で切れていた
for src in [G + e for e in ("g 2 [1] 7", "g 5 [1] 1", "g 9 [1 2] (0 - 4)", "g 1 [3 4 5] 0")] + [F + e for e in ("f (1 2) (3 3) 4", "f (1 2) (3 3) 20", "f (1 2) (3 3) 0")] \
        + [R + e for e in ("a (1 2 3)", "a (1 2)", "a (1 2 3 4 5 6 7)", "b (1 2 3)", "b (9 8 7 6)")]:
    want = interp(src + "\n")
    for opt in ([], ["--no-opt"], ["--strict", "--no-sir"]):
        got, why = asm(src + "\n", *opt); check(repr(src[-22:]) + " " + " ".join(opt), got == want, (want, got, why[:200]))
# 見積もりが外れたら、切れた並びを答えにせず、行を打ち切って知らせる(V10)
E = "f : xs i acc ?\n\ti * i > 50 : acc\n\tf xs (i + 1) (acc~ i)\n\nf (1 2) 0 (9 9)\n"
for opt in ([], ["--par=2"]):
    got, why = asm(E, *opt); check("見積もりが外れたら打ち切る " + " ".join(opt), got is not None and "resource-size" in got and got.endswith("__"), got)
E2 = "a : xs i ?\n\ti * i > 50 : 7 7\n\ti (a xs (i + 1))~\n\n"
got, why = asm(E2 + "a (1 2) 0\n"); check("内側で足りなくても、途中で切れた並びを出さない", got is None or got == interp(E2 + "a (1 2) 0\n") or ("resource-size" in got and got.endswith("__")), got)
print("全部 ok" if not FAIL else "失敗 %d 件" % len(FAIL)); sys.exit(1 if FAIL else 0)
