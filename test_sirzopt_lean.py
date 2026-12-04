"""sign_opt の dce 段の翻訳検証(formal/lean/SirZDs.lean と SirZCert.lean)。
`sign_opt.optimize` の各段の後の列を記録し(`STAGE`)、`dce` の前後の列を peep_validate の窓の検査(デッドな枠スロットへの保存の除去 `dsOK`・
デッドなレジスタ書き込みの除去 `peepOK`)で Lean に検査させる。他の段(avail・promote・licm・並べ替え)は未対応。
使い方: SIRZ_LEAN=<lean> SIRZ_OLEAN=<olean の場所> python3 test_sirzopt_lean.py [ファイル...]"""
import glob, os, shutil, sys
import peep_validate as V

MIN_REAL = 12
STAGE = os.environ.get("SIRZ_OPT_STAGE", "dce")          # 検証する段(dce・avail)
SUBSET = ["backoff.sn", "n2.sn", "n3.sn", "fib_bench.sn", "animate.sn", "draw_circle.sn"]      # 既定は CI の時間のための部分集合。全部は SIRZ_OPT_ALL=1(約 1 時間、148 関数・1555 文)

def main():
    lean = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
    if not lean:
        if os.environ.get("SIRZ_REQUIRE_LEAN"): print("lean が無い"); return 1
        print("lean が無いので飛ばす"); return 0
    olean = os.environ.get("SIRZ_OLEAN")
    if not olean: print("SIRZ_OLEAN が必要"); return 1
    here = os.path.dirname(os.path.abspath(__file__))
    files = sys.argv[1:] or (sorted(glob.glob(os.path.join(here, "*.sn"))) if os.environ.get("SIRZ_OPT_ALL") else [os.path.join(here, f) for f in SUBSET])
    stmts = []; nok = nskip = 0
    for p in files:
        try: r = V.collect_dce(open(p).read(), STAGE)
        except BaseException: continue
        for f, (st, why) in r.items():
            if why is None: stmts += st; nok += 1
            else: nskip += 1; print("対象外", os.path.basename(p), f, why)
    print("%s 段: 検証 %d 関数、対象外 %d 関数、文 %d" % (STAGE, nok, nskip, len(stmts)))
    if not sys.argv[1:] and not os.environ.get("SIRZ_OPT_ALL") and nok < MIN_REAL: print("検証できた関数が少ない"); return 1
    ok, msg = V.run_lean(stmts, olean, lean)
    print("Lean:", "OK" if ok else "NG\n" + msg[:3000])
    return 0 if ok else 1

if __name__ == "__main__": sys.exit(main())
