"""samples/*.sn がコンパイラで出せること(出せなくなる退行を捕まえる)。

サンプルは実機で動かすデモで、ソースの形は試験の組(tests/cases*.txt)より大きく混ざっている。
前に出せていたサンプルが断られるようになったら失敗にする(2026-12-04: 本体の並びの末尾の自分への呼びを
撒く形に直す処理が、読み込む std.sn の関数 `seq2` を値の名前と取り違え、mt.sn など 4 本を断るようになった)。
まだ出せないサンプルは NOT_YET に名前と理由を書く。出せるようになったら NOT_YET から外す(外さないと失敗にする)。
"""
import glob
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

NOT_YET = {
    # suika_flat.sn は 2026-12-04 に出せるようになった(`!_` になりうる軽くない実引数を先に 1 度だけ計算して預け、V3 の組み分け・罠で確かめる)
}


def compile_one(path, out):
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "--asm", path, "-o", out],
                       capture_output=True, text=True, timeout=600, cwd=HERE)
    last = (r.stdout + r.stderr).strip().split("\n")[-1] if (r.stdout + r.stderr).strip() else ""
    if "書きました" in last and shutil.which("clang"):          # 組み立ても通る(2026-12-18: フレームが 512 バイトを超える `stp …, [sp, #-560]!` を clang が断っていた)
        a = subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", out, "-o", out + ".o"], capture_output=True, text=True, timeout=600)
        if a.returncode: return False, "組み立て: " + a.stderr.strip()[:300]
    return "書きました" in last, next((l for l in r.stderr.split("\n") if "出せません: " in l), last)      # 断りの下には、所と直し方の行が続く


def main():
    bad = []
    with tempfile.TemporaryDirectory() as d:
        for path in sorted(glob.glob(os.path.join(HERE, "samples", "*.sn"))):
            name = os.path.basename(path)
            if name == "std.sn": continue
            ok, last = compile_one(path, os.path.join(d, "out.s"))
            if name in NOT_YET:
                if ok: bad.append("%s: 出せるようになりました。NOT_YET から外してください" % name)
                continue
            if not ok: bad.append("%s: %s" % (name, last[:200]))
    if bad:
        print("サンプルのコンパイル: 失敗 %d 件" % len(bad))
        for b in bad: print("  " + b)
        sys.exit(1)
    print("サンプルのコンパイル: すべて期待どおり")


if __name__ == "__main__":
    main()
