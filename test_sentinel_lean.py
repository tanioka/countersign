"""Sign Sentinel の判定 `judge`(sentinel/judge.sn)を、Lean の証明の範囲に照らす(論文 1 の応用例)。

1. 最適化なし(`--no-peephole --no-opt --no-range`): 関数 `judge` の全体の命令列が、模型の翻訳
   `fcodeG 2 (compileR 2 0 (fun _ => none) ROWS)` の出力と一字一句同じか。同じなら、模型の意味保存の定理がこの命令列に当てはまる。
2. 既定(最適化あり): `sign_opt` の段の鎖の始めが最適化前の出力、終わりが既定の出力と同じで、`judge` を変えた段がすべて
   peep_validate の窓の検査(Lean で検証した検査器)を通るか。
言えないこと: 既定の出力では、最適化の前の段の値域の解析が `0 - 4000` の溢れの検査を省く。この解析は証明の外(論文 11 章)。
使い方: SIRZ_LEAN=<lean> SIRZ_OLEAN=<olean の場所> python3 test_sentinel_lean.py"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"          # 証明は、深さの検査(V10)を除いた命令列について
import shutil, subprocess, sys, tempfile
import test_sirzt_lean as T
import peep_validate as V
import sign_opt as SO

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "sentinel", "judge.sn")
DRIVER = "\njudge (@0x10000) (@0x10008)\nsweepall (@0x10000) (@0x10008) (@0x10010) (@0x10018)\n"   # judge.sn だけだと関数が使われず消える
JUDGE = """judge : t limit ?
\tt < (0 - 4000) : 2
\tt > 8500 : 2
\tt > limit : 1
\t0
"""
# JUDGE と同じ物を模型の項で(t = 変数 0、limit = 変数 1)。judge.sn を変えたら、ここも直す
ROWS = ("(Rows.row (Cn.val (E.cmp .lt (E.var 0) (E.op .sub (E.lit 0) (E.lit 4000)))) (E.lit 2) "
        "(Rows.row (Cn.val (E.cmp .gt (E.var 0) (E.lit 8500))) (E.lit 2) "
        "(Rows.row (Cn.val (E.cmp .gt (E.var 0) (E.var 1))) (E.lit 1) (Rows.dflt (E.lit 0)))))")

def unoptimized(lean, olean, src):
    old_env, old_drop, old_peep = dict(os.environ), T.A.DROP_CHECKS[0], T.A.PEEP[0]
    try: want, _ = T.asm_body(None, rsrc=src, rar=2, fname="judge")
    finally:                                # --no-opt・--no-range は大域の印と環境変数を変えたままにするので戻す(後の既定のコンパイルのため)
        os.environ.clear(); os.environ.update(old_env); T.A.DROP_CHECKS[0], T.A.PEEP[0] = old_drop, old_peep
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "J.lean")
        open(p, "w").write(T.HEAD + "#eval out2 (fcodeG 2 ((compileR 2 0 (fun _ => none) %s).map I2.base))\n" % ROWS)
        r = subprocess.run([lean, p], env=dict(os.environ, LEAN_PATH=olean), capture_output=True, text=True, timeout=1800)
    got = r.stdout.strip().splitlines()[-1] if r.returncode == 0 and r.stdout.strip() else None
    if got is None: print("Lean が失敗:\n" + (r.stdout + r.stderr)[:3000]); return 1
    n = len(want.split(";"))
    if got != want: print("最適化なし: 食い違い\n コンパイラ: %s\n 模型:       %s" % (want, got)); return 1
    print("最適化なし: 関数全体の %d 命令が模型の翻訳と同じ" % n)
    return 0

def optimized(lean, olean, src):
    V.SRC_DIR[0] = os.path.dirname(SRC)
    fb = lambda x: V.fn_bodies(x).get("judge")
    SO.STAGE[0] = []
    try: final = V.compile_src(src, []); trs = SO.STAGE[0]
    finally: SO.STAGE[0] = None
    pre = V.compile_src(src, ["--no-peephole", "--no-opt"])
    tr = [t for t in trs if [n for n in V.fn_bodies(t[0][1]) if not n.startswith(".L")] == ["judge"]]
    if len(tr) != 1: print("judge の段の記録が見つからない"); return 1
    tr = tr[0]
    if fb(tr[0][1]) != fb(pre): print("段の鎖の始めが最適化前の出力と違う"); return 1
    if fb(tr[-1][1]) != fb(final): print("段の鎖の終わりが既定の出力と違う"); return 1
    changed = [n1 for (_, a), (n1, b) in zip(tr, tr[1:]) if a != b]
    stmts = []
    for st in dict.fromkeys(changed):
        r = V.collect_dce(src, st, V.SRC_DIR[0]).get("judge")
        if r is None or r[1] is not None: print("%s 段: judge を検査できない(%s)" % (st, r and r[1])); return 1
        stmts += r[0]
    print("最適化あり: judge を変えた段 %s、文 %d" % ("・".join(dict.fromkeys(changed)) or "なし", len(stmts)))
    if not stmts: return 0
    ok, msg = V.run_lean(stmts, olean, lean)
    print("Lean:", "OK" if ok else "NG\n" + msg[:3000])
    return 0 if ok else 1

def main():
    src = open(SRC).read()
    if JUDGE not in src: print("sentinel/judge.sn の judge が、この試験の JUDGE・ROWS と違う。両方を直す"); return 1
    lean = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
    if not lean:
        if os.environ.get("SIRZ_REQUIRE_LEAN"): print("lean が無い"); return 1
        print("lean が無いので飛ばす"); return 0
    olean = os.environ.get("SIRZ_OLEAN")
    if not olean: print("SIRZ_OLEAN が必要"); return 1
    src += DRIVER
    return unoptimized(lean, olean, src) or optimized(lean, olean, src)

if __name__ == "__main__": sys.exit(main())
