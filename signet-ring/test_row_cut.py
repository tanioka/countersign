#!/usr/bin/env python3
"""行の打ち切り(value_spec V10・V11)の試験: --target=linux の深さの上限と、--target=bare の数え下げの見積もりの外れ。
  python3 test_row_cut.py
打ち切りは値にせず走っている行まで抜け、その行の答えは `!_`(書いた `|` でも受けない)、次の行は走る。
linux は a64emu で走らせる(getrlimit はスタックの上限 1 MiB と答える)。行の値は表示しない(V9)ので、_.main から戻った所で止めて x0 を見る。"""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
UNIT = -(1 << 63)
DEEP = "deep : n ?\n\tn < 1 : 0\n\t1 + (deep (n - 1))\n\n"
CASES = [
 ("linux", DEEP + "(deep 100000) | 7\n", UNIT, "打ち切りは書いた | でも受けない"),
 ("linux", DEEP + "5 | (deep 100000)\n", 5, "右を読まない | は左"),
 ("linux", DEEP + "deep 100000\ndeep 10\n", 10, "打ち切った行の次の行は走る"),
 ("linux", DEEP + "deep 1000\n", 1000, "上限に届かない深さ"),
 ("bare", "f : n ?\n\tn = 0 : 0\n\t(f (n - 2))~ n\n\ng : k ? ||f k|| + 1\ng 3\ng 4\n", 4, "見積もりの外れの次の行は走る"),
 ("bare", "f : n ?\n\tn = 0 : 0\n\t(f (n - 2))~ n\n\ng : k ? ||f k|| + 1\ng 4\ng 3\n", UNIT, "見積もりの外れの行は !_"),
]

def run(target, src):
    d = tempfile.mkdtemp()
    sn, s = os.path.join(d, "t.sn"), os.path.join(d, "t.s")
    open(sn, "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "--asm", sn, "--target=" + target, "-o", s], capture_output=True, text=True, cwd=d)
    if not os.path.exists(s): return "ASMERR " + r.stderr.strip()[:200]
    t = open(s, encoding="utf-8").read()
    env = dict(os.environ)
    if target == "linux":
        t = t.replace("\tbl _.main\n", "\tbl _.main\n\twfi\n", 1); env["START"] = "1"
    open(s, "w", encoding="utf-8").write(t)
    e = subprocess.run([sys.executable, os.path.join(HERE, "a64emu.py"), s, "/dev/null", "300000000"], capture_output=True, text=True, env=env)
    m = re.search(r"end=(\S+) x0=(-?\d+)", e.stdout)
    if not m: return "EMU " + (e.stdout + e.stderr)[-200:]
    if m.group(1) != "wfi" and target == "linux": return "END " + m.group(1)
    return int(m.group(2))

def main():
    bad = 0
    for target, src, want, name in CASES:
        got = run(target, src)
        ok = got == want
        bad += not ok
        print("%s  %s(%s): %s 期待 %s" % ("ok " if ok else "NG ", name, target, "!_" if got == UNIT else got, "!_" if want == UNIT else want))
    print("\n全部通った (%d)" % len(CASES) if not bad else "\n%d 件が違う" % bad)
    return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
