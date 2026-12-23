"""alpha1 の D1(仕様 P2・V9・Q137): トップレベルは上の行から順に走る手続き。インタープリタとコンパイラが同じ答えか。

- 同じ名前の2つ目は新しく同じ名前を付ける(後の行は新しい定義、右辺の同じ名前は前の定義)
- 定義の行より上で評価した名前は、その行の `!_`(既定のモードは name-later と言い添える【実装】)
- 関数の本体の名前は呼ぶ時に引く
コンパイラは、走らせる時に決まる形(2回定義した名前を本体から引く・呼ぶ本体を通って下の定義に届く)を断り、処理系で前もって解いて出す。
使い方: python3 test_d1.py   (qemu-aarch64 と ld.lld があればコンパイラも照らす)"""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = [
    ("a : 1\na : 2\na + 100", "102"),
    ("x : 5\nx : 6\nx", "6"),
    ("x : 5\nx : x + 1\nx * 10", "60"),
    ("x : 5\nx : x\nx", "5"),
    ("x : 5\nf : y ? x\nx : x + 1\nf 0", "6", "まだ"),
    ("g : x ? x + 1\nf : x ? g x\ng : x ? x + 10\nf 1", "11", "まだ"),
    ("y : x + 1\nx : 5\ny + 1", "1"),
    ("a : b\nb : 5\na | 7", "7"),
    ("x : x\nx | 3", "3"),
    ("f : x ? x + k\nk : 5\nf 1", "6"),
    ("f : x ? x + k\nf 1\nk : 5\nf 1", "6"),
    ("(g 1) | 9\ng : x ? x + 1\ng 1", "2"),
    ("(g 1) | 9", "1"),
    ("v : 3 + (w 1)\nw : x ? x * 2\nv | 4", "4"),
]
fails = []
def ok(name, cond, info=""):
    print(("ok  " if cond else "NG  ") + name + ("" if cond else "  " + str(info)))
    if not cond: fails.append(name)
env = dict(os.environ, SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
D = tempfile.mkdtemp()
asm_ok = shutil.which("qemu-aarch64") and shutil.which("ld.lld")
for k, (src, want, *asm_) in enumerate(CASES):
    f = os.path.join(D, f"c{k}.sn"); open(f, "w").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), f], capture_output=True, text=True, env=env, timeout=60)
    got = (r.stdout.strip().split("\n") or [""])[-1]
    ok(f"{src!r}", got == want, (got, r.stderr[-200:]))
    if asm_ok:
        elf = os.path.join(D, f"c{k}.elf")
        a = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "--target=linux", "--elf=" + elf, "-o", os.path.join(D, f"c{k}.s"), f],
                           capture_output=True, text=True, env=env, timeout=300)
        if asm_:                                           # 走らせる時に決まる形は、コンパイラが断る(まだ)
            ok(f"{src!r} --asm は断る", a.returncode != 0 and asm_[0] in a.stderr, a.stderr[-300:]); continue
        if a.returncode or not os.path.exists(elf): ok(f"{src!r} --asm", False, a.stderr[-300:]); continue
        q = subprocess.run(["qemu-aarch64", elf], capture_output=True, text=True, timeout=20)
        got = (q.stdout.strip().split("\n") or [""])[-1]
        ok(f"{src!r} --asm", got == want, (got, a.stderr[-200:]))
# 知らせ: 既定は name-later を言い添え、--strict は黙る(仕様の知らせでない)
f = os.path.join(D, "n.sn"); open(f, "w").write("a : b\nb : 5\na\n")
r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), f], capture_output=True, text=True, env=env, timeout=60)
ok("既定は name-later を言い添える", "name-later" in r.stderr and "`b`" in r.stderr, r.stderr)
r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", f], capture_output=True, text=True, env=env, timeout=60)
ok("--strict は name-later を出さない", "name-later" not in r.stderr, r.stderr)
print(f"{len(fails)} 件 NG" if fails else "全部 ok")
sys.exit(1 if fails else 0)
