"""覗き穴最適化の翻訳検証(formal/lean/SirZCert.lean の `peepOK`)。
sign_asm.py の最適化前(--no-peephole --no-opt)と覗き穴のみ(SIGN_OPT=0)の出力を関数ごとに窓へ分け、
各窓を Lean の `peepOK ... := by decide` に検査させる。`peepOK` が真なら `peep_valid` により観測同値。
未対応の命令を含む関数は検証の対象外(数を出す)。
使い方: SIRZ_LEAN=<lean> SIRZ_OLEAN=<olean の場所> python3 test_sirzpeep_lean.py"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"          # 証明は、深さの検査(V10)を除いた命令列について。既定の出力との差が検査の命令だけなことは test_depth.py で見る
import os, shutil, sys
import peep_validate as V

SRC = """f : a b ? a * 3 + b - 1
g : a b ? a * b + a - b
h : a ? a * 7 + a * 7
f 4 5
g 4 5
h 3
"""
MUST = ["f"]
MIN_REAL = 500   # 2027-01-01: 範囲・先頭・残りの出し方が短くなり、覗き穴が変えない(検証の要らない)関数が 2 つ増え、大きすぎて外れていた関数が 1 つ検証できるようになって、1 つ減った。その前の 501 は、2026-12-31: メモリの読みの範囲で検査が減り、覗き穴が変えない(検証の要らない)関数が 2 つ増え、検証できる関数が 1 つ増えて 502 から 1 つ減った。その前は、最小値を値の語と印の対で受ける所が増え、507 から 5 つ減った(大きさの上限を超えた物 2、模型に無い命令の入った物 3。証明が落ちた物は無い)。2026-12-22 は 507 関数(3054 文)。400 行を超える関数は対象外

def main():
    lean = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
    if not lean:
        if os.environ.get("SIRZ_REQUIRE_LEAN"): print("lean が無い"); return 1
        print("lean が無いので飛ばす"); return 0
    olean = os.environ.get("SIRZ_OLEAN")
    if not olean: print("SIRZ_OLEAN が必要(SirZCert.olean のある場所)"); return 1
    res = V.collect(SRC)
    stmts, ok_fns = [], []
    for f, (st, why) in res.items():
        print(f, "検証" if why is None else why, len(st))
        if why is None: stmts += st; ok_fns.append(f)
    # 実プログラム(リポジトリの *.sn)。検証できた関数は全部 Lean に検査させ、できた数が下限を割ったら失敗(退行の検出)
    import glob
    here = os.path.dirname(os.path.abspath(__file__)); nreal = nskip = 0
    for p in sorted(glob.glob(os.path.join(here, "samples", "*.sn"))):
        V.SRC_DIR[0] = os.path.dirname(p)          # 取り込み(`@ sqlite.sn` など)は同じ場所から
        try: r = V.collect(open(p).read())
        except BaseException: continue
        for f, (st, why) in r.items():
            if why is None: stmts += st; nreal += 1
            elif why != "変化なし": nskip += 1
    print("実プログラム: 検証 %d 関数、対象外 %d 関数" % (nreal, nskip))
    if nreal < MIN_REAL: print("検証できた関数が少ない(下限 %d)" % MIN_REAL); return 1
    miss = [f for f in MUST if f not in ok_fns]
    if miss: print("検証できなかった:", miss); return 1
    nall = len(stmts)
    sh = os.environ.get("SIRZ_SHARD")          # 例 "1/3": 文を 3 つに分けた 2 番目(並列の CI 用。文ごとに独立)
    if sh:
        i, n = map(int, sh.split("/")); assert 0 <= i < n
        stmts = stmts[i::n]
        print("分割 %s: %d 文のうち %d 文" % (sh, nall, len(stmts)))
    ok, msg = V.run_lean(stmts, olean, lean)
    print("Lean:", "OK(%d 文)" % len(stmts) if ok else "NG\n" + msg[:3000])
    return 0 if ok else 1

if __name__ == "__main__": sys.exit(main())
