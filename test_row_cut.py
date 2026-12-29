#!/usr/bin/env python3
"""行の打ち切り(value_spec V10・V11)の試験: --target=linux の深さの上限と、--target=bare の数え下げの見積もりの外れ。
  python3 test_row_cut.py
打ち切りは値にせず走っている行まで抜け、その行の答えは `!_`(書いた `|` でも受けない)、次の行は走る。
値の定義の行も同じ: 打ち切られた定義は覚えず、引いた行でまた走る(その行も打ち切られる)。知らせは打ち切った行ごとに 1 回。
linux は a64emu で走らせる(getrlimit はスタックの上限 1 MiB と答える)。行の値は表示しない(V9)ので、_.main から戻った所で止めて x0 を見る。"""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
UNIT = -(1 << 63)
DEEP = "deep : n ?\n\tn < 1 : 0\n\t1 + (deep (n - 1))\n\n"
SHAPE = "f : [x ~xs] ? f [xs , xs]\n\n"      # R22: 実体の形が深くなり続ける関数。呼んだ行を打ち切る(resource-shape)
CASES = [
 ("linux", DEEP + "(deep 100000) | 7\n", UNIT, "打ち切りは書いた | でも受けない"),
 ("linux", DEEP + "5 | (deep 100000)\n", 5, "右を読まない | は左"),
 ("linux", DEEP + "deep 100000\ndeep 10\n", 10, "打ち切った行の次の行は走る"),
 ("linux", DEEP + "deep 1000\n", 1000, "上限に届かない深さ"),
 ("linux", DEEP + "(deep 100000) | 7\ndeep 100000\n1 + (deep 100000)\ndeep 10\n", 10, "3 行を打ち切る(知らせも 3 回)", 3),
 ("linux", DEEP + "a : deep 100000\nf : x ? x + a\nf 1\n", UNIT, "打ち切られた定義を読む行(途中までの和で走らせない)", 2),
 ("linux", DEEP + "a : deep 100000\nf : x ? x + a\n(f 1) | 7\nf 2\n5 | (f 3)\n", 5, "打ち切られた定義を 2 行が読む", 3),
 ("linux", DEEP + "a : deep 100000\nb : deep 300\nc : deep 100000\nb\n", 300, "読まない定義の打ち切りは、ほかの行に響かない", 2),
 ("linux", DEEP + "a : deep 100000\nb : a + 1\nf : x ? x + a + b\nf 1\n", UNIT, "打ち切られた定義を読む定義", 3),
 ("linux", DEEP + "a : deep 300\nb : (deep 200) + a\nf : x ? x + a + b\nf 1\n", 801, "上限に届かない定義", 0),
 ("bare", "f : n ?\n\tn = 0 : 0\n\t(f (n - 2))~ n\n\ng : k ? ||f k|| + 1\ng 3\ng 4\n", 4, "見積もりの外れの次の行は走る"),
 ("bare", "f : n ?\n\tn = 0 : 0\n\t(f (n - 2))~ n\n\ng : k ? ||f k|| + 1\ng 4\ng 3\n", UNIT, "見積もりの外れの行は !_"),
 ("linux", "f : n ?\n\tn = 0 : 0\n\t(f (n - 2))~ n\n\ng : k ? ||f k|| + 1\ng 3\ng 5\ng 4\n", 4, "見積もりの外れの知らせも行ごと", 2),
 ("linux", SHAPE + "(f [1]) | 9\n", UNIT, "R22: 書いた | でも受けない", 1),
 ("linux", SHAPE + "5 | (f [1])\n", 5, "R22: 読まない右は打ち切らない", 0),
 ("linux", SHAPE + "f [1]\n\nf [1 2]\n\n2 + 2\n", 4, "R22: 次の行は走る。知らせは行ごと", 2),
 ("linux", SHAPE + "g : y ?\n\ty > 5 : 8\n\tf [y]\n\ng 1\n\ng 9\n", 8, "R22: 呼んだ時だけ打ち切る", 1),
 ("linux", SHAPE + "v : f [1]\n\ng : y ? y + v\n\n(g 2) | 5\n", UNIT, "R22: 打ち切られた定義を読む行", 2),
 ("linux", "h : [x ~xs] ?\n\tx > 5 : 0\n\th [xs , xs]\n\n(h [9]) + 1\n", UNIT, "R22: 止まる枝があっても、呼んだ行は !_", 1),
 ("linux", SHAPE + DEEP + "f [1]\n\ndeep 100000\n\n9\n", 9, "R22: 深さの打ち切りと混ざる", 2),
 ("linux", SHAPE + "2 + 2\n", 4, "R22: 呼ばなければ何も起きない", 0),
 ("bare", SHAPE + "(f [1]) | 9\n", UNIT, "R22: 素の的"),
 ("bare", SHAPE + "f [1]\n\n2 + 2\n", 4, "R22: 素の的で次の行は走る"),
]

TOLD = [0]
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
    TOLD[0] = e.stdout.count("information resource-")
    return int(m.group(2))

def main():
    bad = 0
    d_ = tempfile.mkdtemp(); p_ = os.path.join(d_, "t.sn")      # R22: 打ち切りの前に起きる事が変わりうる呼び方は断る
    for src in (SHAPE + "$f\n\n2\n", SHAPE + "wr : x ? 0x500000 # x\n\nf [(wr 5) 1]\n"):
        open(p_, "w", encoding="utf-8").write(src)
        r = subprocess.run([sys.executable, os.path.join(HERE, "sign_interp.py"), "--asm", p_, "--target=linux"], capture_output=True, text=True, cwd=d_)
        ok = r.returncode == 1 and "R22" in r.stderr; bad += not ok
        print("%s  R22 断る形: %r" % ("ok " if ok else "NG ", src[-24:]))
    for target, src, want, name, *told in CASES:
        got = run(target, src)
        ok = got == want and (not told or TOLD[0] == told[0])
        bad += not ok
        print("%s  %s(%s): %s 期待 %s%s" % ("ok " if ok else "NG ", name, target, "!_" if got == UNIT else got, "!_" if want == UNIT else want, " 知らせ %d 期待 %d" % (TOLD[0], told[0]) if told else ""))
    print("\n全部通った (%d)" % len(CASES) if not bad else "\n%d 件が違う" % bad)
    return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
