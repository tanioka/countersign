"""strict の形の見本: `--strict` のコンパイラの値が、処理系の値と同じか、断ること(違う値をすり抜けさせない)。
前は書き換えの表(sign_asm.STRICT_RULES)を見る試験で、関数を定義するだけで走らせてもいなかった。表は処理系の入れ替え(#522)で無くなったので、値で照らす(2026-12-25)。"""
import contextlib, io, os, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import emu_cpu, sign_asm as A, sign_interp as S
from fixblank import fix
SAMPLES = [      # (形, 源, 答え)。答えが None なら、処理系もコンパイラも断る
    ("名前の添字", "l : 1 2 3\nk : 1\nl ' k\n", "__"),
    ("値の後ろに余った関数", "f : x ? x\nn : 4\nn f\n", "4"), ("値に挟まれた関数", "f : x ? x\n5 f 1\n", "[5, 1]"),
    ("枝の値が `!_` でも答え", "f : x ?\n\tx < 3 : 5 / 0\n\t7\n(f 1) | 9\n", "9"),
    ("条件に立つ名前", "f : x ?\n\tx : 5\n\t7\nf 1\n", "5"), ("条件に立つ、定義の無い名前", "f : x ?\n\tzz : 5\n\t7\nf 1\n", None),
    ("比べの答え", "f : x y ? x != y\nf 3 4\n", "3"),
    ("点なしの比べ", "[>] 3 5 4\n", "5"), ("点なしの比べと `!_`", "[>] 3 __\n", "3"), ("点なしの等しさと `!_`", "[==] 3 __ 3\n", "3"), ("点なしの比べと式", "[<] (1 + 2) 5\n", "3"),
    # 欄が 1 つの構造体は、中身の数ではない
    ("欄 1 つの構造体の算術", "[k : 1] * 2\n", "__"), ("その名前", "p :\n\tk : 1\np * 2\n", "__"), ("その別名", "p :\n\tk : 1\nx : p\nx + 1\n", "__"), ("それを返す関数", "mk : x ? [k : x]\n(mk 3) + 1\n", "__"),
    ("それが入った欄", "p :\n\tk :\n\t\tj : 1\n(p ' k) + 1\n", "__"), ("値の口へ渡す", "f : x ? x + 1\nf [a : 1]\n", "__"), ("欄を引けば数", "mk : x ? [k : x]\n((mk 3) ' k) + 1\n", "4"),
]
def interp(t):
    S.STRICT_GATES = True; S.MEMORY.clear()
    try:
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): r = S.run(t)
        return S.show(r[-1]).replace("!_", "__")
    except Exception: return None
def comp(t):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "s.sn"); open(f, "w", encoding="utf-8").write(t); o, e = io.StringIO(), io.StringIO()
        A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([f, "--no-lint", "--target=linux", "--strict"])
    return None if rc else emu_cpu.run_asm(o.getvalue(), linux=True)[1].strip()
bad = no = 0
for name, src, want in SAMPLES:
    t = fix(src); i, c = interp(t), comp(t)
    if i != want: bad += 1; print("NG ", name, "処理系", i, "期待", want)
    elif c is None: no += want is not None; print("ok ", name, i, "(コンパイラは断る)")
    elif c != want: bad += 1; print("NG ", name, "コンパイラ", c, "処理系", i)
    else: print("ok ", name, i)
print("全部 ok(%d 本、値を出せない物 %d)" % (len(SAMPLES), no) if not bad else "%d 件 NG" % bad); sys.exit(1 if bad else 0)
