#!/usr/bin/env python3
"""既定のモードの速い道(整数の輪・器を足す輪・Python に写した純粋な関数)が、速い道を切った時と同じ答えを出すこと。
  python3 test_fast_paths.py
速い道は、器を裸の口へ撒いて余りを積む読み(R142)・番地の算術(R62・R98)・裸の名前の鍵(R26)を持たないので、そういう形では普通の道へ戻る。"""
import os, sys, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
import sign_interp as S

def run(src, fast):
    S.FAST[0] = fast; S.STRICT_GATES = False; S.INTCHK[0] = False
    S.MEMORY.clear(); S.DVS[0] = False
    S.PARSE_FILE = os.path.abspath("t.sn"); S.CURFILE[0] = S.PARSE_FILE      # layer はファイルの置き場で決まる(option.ms が無ければ L4)
    try:
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            r = S.run_default(src, "t.sn")[0]
        v = r[-1] if r else None
        return "!_" if S.is_unit(v) else S.show(v)
    except Exception as e: return "ERR " + type(e).__name__
    finally: S.FAST[0] = True

CASES = [
 ("器を足す輪(撒いて余りを積む)", "bd : n acc ?\n\t\tn = 0 : acc\n\t\tbd (n - 1) (acc~ n)\n\nbd 5 [0]\n", "[0, 1, 2, 3, 4, 5]"),
 ("器を足す輪(初めが長い器)", "bd : n acc ?\n\t\tn = 0 : acc\n\t\tbd (n - 1) (acc~ n)\n\nbd 3 [7 8]\n", "[7, 1, 2, 3, 8]"),
 ("器を足す輪(途中で値を返す)", "bz : n acc ?\n\t\tn = 3 : 77\n\t\tn = 0 : acc\n\t\tbz (n - 1) (acc~ n)\n\nbz 5 [0]\n", "[77, 4, 5]"),
 ("純粋な関数: 字面の器を裸の口へ", "p : i v ? (v ' 0) + (v ' 2) + i\ng : x ? p x [x (x + 1) 3]\ng 5\n", "[10, 6, 3]"),
 ("純粋な関数: 器を1つの口へ", "u : v ? (v ' 0) + ||v||\ng : x ? u [x x x]\ng 2\n", "[3, 2, 2]"),
 ("layer 4: 番地どうしの足し算", "f : p q ? p + q\n\nf 0x1000 0x10\n", "!_"),
 ("layer 4: 数と番地", "f : p q ? p + q\n\nf 16 0x1000\n", "!_"),
 ("layer 4: 番地の輪", "c : n a ?\n\t\tn <= 0 : a\n\t\tc (n - 1) (a + 0x2)\n\nc 3 0x1\n", "!_"),
 ("番地と数の混ぜ(R62)", "f : p q ? p + q\n\nf 0x1000 16\n", "!_"),
 ("裸の名前の鍵は欄の名前(R26)", "f : i ? ([9 9 3] ' i)\n\nf 1\n", "!_"),
 ("最後でない枝で自分を呼び、答えが !_(それが答え)", "f : n ?\n\tn = 0 : __\n\tn > 0 : f (n - 1)\n\tn\n\nf 3\n", "!_"),
 ("最後でない枝で自分を呼び、どの枝も選ばれない", "f : n ?\n\tn > 5 : f (n - 1)\n\tn = 9 : 1\n\tn = 7 : 2\n\nf 9\n", "!_"),
 ("残りだけの口 `[~s]` へ空の器: 本体を読む(R64)", "f : [~s] ?\n\t(s ' 0) = 1 : f (s ' 1~)\n\t7\n\nf [1 1]\n", "7"),
 ("最後でない枝で自分を呼び、答えがある", "f : n ?\n\tn > 5 : f (n - 1)\n\tn = 5 : 40\n\t3\n\nf 9\n", "40"),
 ("枝の条件の !s は成り立たない(R48・V8。List)", "sum : acc [x ~xs] ?\n\t!xs : acc + x\n\tsum (acc + x) xs\n\nsum 0 [1 2 3 4 5]\n", "!_"),
 ("枝の条件の !s は成り立たない(R48・V8。String)", "cnt : n [c ~r] ?\n\t!r : n + 1\n\tcnt (n + 1) r\n\ncnt 0 `hello`\n", "!_"),
 ("残りがあれば続ける", "cnt : n [c ~r] ?\n\tr : cnt (n + 1) r\n\tn + 1\n\ncnt 0 `hello`\n", "5"),
 ("整数の輪(変わらない)", "loop : n acc ?\n\tn > 0 : loop (n - 1) (acc + n)\n\tacc\n\nloop 1000 0\n", "500500"),
]

def main():
    bad = 0
    for name, src, want in CASES:
        a, b = run(src, True), run(src, False)
        ok = a == b == want
        if not ok: bad += 1
        print("%s  %s: 速い道=%s 普通の道=%s 期待=%s" % ("ok " if ok else "NG ", name, a, b, want))
    print("\n全部通った (%d)" % len(CASES) if not bad else "\n%d 件が違う" % bad)
    return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
