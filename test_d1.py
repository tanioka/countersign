"""ファイルのいちばん外の定義(設計者の答え 2026-12-31・2027-01-01、Discussion #313 の問1 ア・問3 ク。alpha1 の D1 を改める)。インタープリタとコンパイラが同じ答えか。

- 同じ名前の定義は、先の定義を残す(2つ目からは使わず、name-duplicate と知らせる)
- 下の行の定義も引ける(値も関数も。引く行の前に走る)
- 輪になる値の定義は、先に引いた行が `!_`(既定のモードは name-later と言い添える【実装】)
使い方: python3 test_d1.py   (qemu-aarch64 と ld.lld があればコンパイラも照らす)"""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = [
    ("a : 1\na : 2\na + 100", "101"),
    ("x : 5\nx : 6\nx", "5"),
    ("x : 5\nx : x + 1\nx * 10", "50"),
    ("x : 5\nx : x\nx", "5"),
    ("x : 5\nf : y ? x\nx : x + 1\nf 0", "5"),
    ("g : x ? x + 1\nf : x ? g x\ng : x ? x + 10\nf 1", "2"),
    ("y : x + 1\nx : 5\ny + 1", "7"),
    ("a : b\nb : 5\na | 7", "5"),
    ("x : x\nx | 3", "3"),
    ("f : x ? x + k\nk : 5\nf 1", "6"),
    ("f : x ? x + k\nf 1\nk : 5\nf 1", "6"),
    ("(g 1) | 9\ng : x ? x + 1\ng 1", "2"),
    ("x : _\nx : 5\nx | 3", "3"), ("x : 3 < 2\nx : 6\nx | 3", "3"), ("x : y ? y\nx : 5\nx 3", "3"),            # 先の定義が恒等射・`!_`・関数でも、先の定義
    ("k + 1\nk : 5\nj : 0\nk + 1", "6"), ("w : 1 k 2\nk : 5\nw", "[1, 5, 2]"), ("w : (f 1) + 0\nf : x ? x + k\nk : j * 2\nj : 3\nw", "7"),      # 下の行の下の行
    ("w : k | 9\nk : 3 < 2\nw", "9"), ("w : s ' x\ns :\n\tx : k\n\nk : 4\nw", "4"), ("w : [* k] 3\nk : 5\nw", "15"), ("w : (x ? x + k) 1\nk : 5\nw", "6"),
    ("a : b + 1\nb : a\nc : d\nd : 7\nc", "7"), ("g : k 2\nk : x ? x + 1\ng", "3"),
    ("(g 1) | 9", "1"),
    ("v : 3 + (w 1)\nw : x ? x * 2\nv | 4", "5"),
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
f = os.path.join(D, "n.sn"); open(f, "w").write("a : b + 1\nb : a + 1\na\n")
r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), f], capture_output=True, text=True, env=env, timeout=60)
ok("既定は name-later を言い添える", "name-later" in r.stderr and "`b`" in r.stderr, r.stderr)
r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", f], capture_output=True, text=True, env=env, timeout=60)
ok("--strict は name-later を出さない", "name-later" not in r.stderr, r.stderr)
print(f"{len(fails)} 件 NG" if fails else "全部 ok")
sys.exit(1 if fails else 0)
