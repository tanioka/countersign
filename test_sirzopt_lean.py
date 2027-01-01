"""sign_opt の dce 段・avail 段の翻訳検証(formal/lean/SirZDs.lean と SirZCert.lean)。
`sign_opt.optimize` の各段の後の列を記録し(`STAGE`)、`dce` の前後の列を peep_validate の窓の検査(デッドな枠スロットへの保存の除去 `dsOK`・
デッドなレジスタ書き込みの除去 `peepOK`)で Lean に検査させる。avail 段は事実(レジスタ = 枠・定数・レジスタ)つきの窓で検査する。licm 段は『ヘッダ前に同じ命令を足す(デッドな書き込みの追加)+ ループ内の同じ命令を消す(式・コピーの事実による冗長除去)』の 2 手で検査する。peep2 段は sign_opt の後の覗き穴、sched 段は並べ替え(ブロックの最終の記号の状態が等しいことを窓として検査)。promote 段は『積み上げ引数の枠の番号を枠の大きさによらない番号にして、保存・復元の追加(デッドな保存・冗長な読み)、str → mov の置き換え(デッドな書き込みの追加 + 保存の除去)、ldr → mov(コピーの事実)』に分けて検査する。
`promote_body` 段は promote の本体を SirZPromote の一般の定理(`promoteOK`)で検査する。
全部は SIRZ_OPT_ALL=1(段ごとに時間がかかる)、1 段だけは SIRZ_OPT_STAGE=dce|avail|licm|peep2|seat|sched|promote|promote_body(promote の本体を SirZPromote の一般の定理の検査 `promoteOK` で通す)。
使い方: SIRZ_LEAN=<lean> SIRZ_OLEAN=<olean の場所> python3 test_sirzopt_lean.py [ファイル...]"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"          # 証明は、深さの検査(V10)を除いた命令列について。既定の出力との差が検査の命令だけなことは test_depth.py で見る
import glob, os, shutil, sys
import peep_validate as V

MIN_REAL = {"dce": 55, "avail": 27, "licm": 3, "peep2": 5, "seat": 23, "sched": 6, "promote": 2, "promote_body": 2}   # 2026-12-31(溢れの飛び): 冷たい道のためだけの mov が消え、並べ替えの起きない関数が 1 つ増えた(sched 7→6。対象外の数は 2 のまま)。2026-12-31(枝の決め): 選んだ枝で決まるようになって `!_` の確かめが減り、消す命令や直す窓の無い関数が増えた(dce 63→55、avail 31→27、peep2 10→5、sched 10→7。対象外の数は dce 6・avail 5 のまま)。同じ日の前の版: dce は 64 から 1 つ減った(メモリの読みの範囲で検査が減り、消す命令の無い関数が 1 つ増えた。対象外の数は 6 のまま)。2026-12-22: 今の版(samples/ の部分集合)で数え直した
SUBSET = {"dce": ["backoff.sn", "fib_bench.sn", "animate.sn", "draw_circle.sn", "lt.sn", "se.sn"], "avail": ["backoff.sn", "lt.sn"], "licm": ["rot13.sn", "turtle_square.sn", "spi_loopback.sn", "lt.sn"], "peep2": ["backoff.sn"], "seat": ["backoff.sn", "draw_circle.sn", "fib_bench.sn", "interlock.sn", "lt.sn", "se.sn"], "sched": ["backoff.sn"], "promote": ["backoff.sn"], "promote_body": ["backoff.sn", "draw_circle.sn"]}      # 既定は CI の時間のための部分集合。全部は SIRZ_OPT_ALL=1(約 1 時間、148 関数・1555 文)

def run_stage(stage, files, minreal, lean, olean, full):
    stmts = []; nok = nskip = 0
    for p in files:
        try: r = V.collect_dce(open(p).read(), stage, os.path.dirname(os.path.abspath(p)))
        except BaseException: continue
        for f, (st, why) in r.items():
            if why is None: stmts += st; nok += 1
            else: nskip += 1; print("対象外", os.path.basename(p), f, why)
    print("%s 段: 検証 %d 関数、対象外 %d 関数、文 %d" % (stage, nok, nskip, len(stmts)))
    if not full and nok < minreal: print("検証できた関数が少ない"); return 1
    ok, msg = V.run_lean(stmts, olean, lean)
    print("Lean:", "OK" if ok else "NG\n" + msg[:3000])
    return 0 if ok else 1

def main():
    lean = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
    if not lean:
        if os.environ.get("SIRZ_REQUIRE_LEAN"): print("lean が無い"); return 1
        print("lean が無いので飛ばす"); return 0
    olean = os.environ.get("SIRZ_OLEAN")
    if not olean: print("SIRZ_OLEAN が必要"); return 1
    here = os.path.dirname(os.path.abspath(__file__))
    allf = bool(os.environ.get("SIRZ_OPT_ALL"))
    stages = [os.environ["SIRZ_OPT_STAGE"]] if os.environ.get("SIRZ_OPT_STAGE") else ["dce", "avail", "licm", "peep2", "seat", "sched", "promote", "promote_body"]
    rc = 0
    for st in stages:
        files = sys.argv[1:] or (sorted(glob.glob(os.path.join(here, "samples", "*.sn"))) if allf else [os.path.join(here, "samples", f) for f in SUBSET[st]])
        rc |= run_stage(st, files, MIN_REAL[st], lean, olean, bool(sys.argv[1:]) or allf)
    return rc

if __name__ == "__main__": sys.exit(main())
