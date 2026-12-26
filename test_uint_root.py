"""--target=linux の機械語が、最後の行の UInt の答えを符号なしで出すか(インタープリタと同じ)。
UInt の算術は 2^64 で回る数で、答えが 2^63 以上でも UInt の値(value_representation.md §3.5)。読んだ語は相手が UInt なら UInt(type_system.md §1)。
前は機械語の試験用の表示(SIGN_SHOW_LAST)がいつも符号つきで、`0r0 - 0r1` を -1 と出していた(2026-12-26 に直した)"""
import os, sys, subprocess, tempfile, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
CASES = [
    ("0r0 - 0r1", "18446744073709551615"),
    ("0r3 - 0r5", "18446744073709551614"),
    ("0r1 << 63", "9223372036854775808"),
    ("u : 0r0 - 0r1\nu + 0r0", "18446744073709551615"),
    ("0x20000 # (0 - 5)\n(@0x20000) + 0r1", "18446744073709551612"),
    ("0x20000 # (0 - 5)\n0r1 + (@0x20000)", "18446744073709551612"),
    ("0x20000 # (0 - 5)\n((@0x20000) + 0r1) + 1", "18446744073709551613"),
    ("0x20000 # (0 - 5)\n(@0x20000)", "-5"),                       # 相手の無い読んだ語は Int の読み
    ("g : x ? x | 0r7\ng (0r1 << 63)", "9223372036854775808"),
    ("f : x ? x > 0r0 & x\nf (0r1 << 63)", "9223372036854775808"),    # `!_` になりうる UInt(値の語と印の対)
    ("f : x ? x > 0r5 & x\nf 0r1", "__"),
    ("(0r1 << 63) / 0r0", "__"),
    ("5 - 9", "-4"),
]
fails = []
def ok(name, cond, info=""):
    print(("ok  " if cond else "NG  ") + name + ("" if cond else "  " + str(info)))
    if not cond: fails.append(name)
D = tempfile.mkdtemp()
env = dict(os.environ, SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
qemu = shutil.which("qemu-aarch64") and shutil.which("ld.lld")
for k, (src, want) in enumerate(CASES):
    f = os.path.join(D, f"m{k}.sn"); open(f, "w").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), f], capture_output=True, text=True, env=env, timeout=60)
    ok(f"{src!r} インタープリタ", (r.stdout.strip().split("\n") or [""])[-1] == want, (r.stdout[-100:], r.stderr[-200:]))
    if not qemu: continue
    e = os.path.join(D, f"m{k}.elf")
    a = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "--target=linux", "--real-dev", "--elf=" + e, f], capture_output=True, text=True, env=env, timeout=300)
    if a.returncode: ok(f"{src!r} コンパイル", False, a.stderr[-300:]); continue
    q = subprocess.run(["qemu-aarch64", e], capture_output=True, text=True, timeout=20)
    ok(f"{src!r} 機械語", q.returncode == 0 and (q.stdout.strip().split("\n") or [""])[-1] == want, (q.returncode, q.stdout[-100:], q.stderr[-200:]))
print(f"{len(fails)} 件 NG" if fails else "全部 ok")
sys.exit(1 if fails else 0)
