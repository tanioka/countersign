#!/usr/bin/env python3
"""番地が `!_` の時の読み `@…`。番地と数の混ぜ(`0x10000 + n`、R62・R98)や、成り立たない比べを番地にした読みの答えは `!_`。
コンパイラは、読みの答えを必ず値があると見ていて、`!_` の印を数として出していた(`get : x ? @(0x10000 + x)` ⏎ `get 0` が -9223372036854775808)。
- 表: 番地 × 使い方 × 書く所(根・関数)。既定の層(4)で、処理系の値と比べる
- L0: 番地の算術ができる層(tests/L0/option.ms)で、dt.py を通して比べる
使い方: python3 test_read_void.py"""
import itertools, os, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(200000)
import test_slots as T
PRE = "0x10000 # 6\n0x10008 # 7\nad : a b ? a * 10 + b\ninc : v ? v + 1\n"
ADDR = ["0x10000", "0x10000 + n", "0x10000 + 0x8", "n > 5", "n < 5", "(3 < 2)", "0x10000 + (n * 8)", "(n > 5) & 0x10000", "(n < 5) & 0x10000", "(n > 5) | 0x10008"]
USE = ["%s", "(%s) + 1", "(%s) * 2", "(%s) | 9", "(%s) & 5", "||(%s) 5||", "ad (%s) 5", "(ad (%s) 5) | 77", "inc (%s)", "-(%s)", "((%s) > 2) | 8", "w : %s\nw + 1", "||%s||"]
L0 = ["0x10008 # 5⏎get : x ? @(0x10000 + x)⏎get 0x8", "0x10008 # 5⏎get : x ? @(0x10000 + x)⏎get 8", "0x10010 # 7⏎get : i ? @(0x10000 + (0x8 * i))⏎get 2", "0x10000 # 7⏎get : p ? @(p - 0x8)⏎get 0x10008", "get : p ? (@(p - 0x8)) | 3⏎get 0x4",
      "0x10000 # 3⏎(@(0x10000 + 0x0)) * 2", "0x10000 # 3⏎f : p ? ||(@(p + 0x0)) 5||⏎f 0x10000", "0x10000 # 3⏎f : p ? ||(@(p + 0)) 5||⏎f 0x10000", "g : a b ? a * 10 + b⏎0x10000 # 3⏎f : p ? g (@(p + 0x0)) 5⏎f 0x10000", "g : a b ? a * 10 + b⏎0x10000 # 3⏎f : p ? g (@(p + 0)) 5⏎(f 0x10000) | 77",
      "get : p ? (@(p + 0x8)) + 1⏎get 0x10000", "get : p ? (@(p + 1)) + 1⏎get 0x10000"]
def main():
    ps = []
    for a, u in itertools.product(ADDR, USE):
        rd = "@(%s)" % a
        ps.append(("根 %s | %s" % (a, u.replace("\n", "⏎")), PRE + "n : 0\n" + u % rd))
        if "\n" not in u: ps.append(("関数 %s | %s" % (a, u), PRE + "f : n ? " + u % rd + "\nf 0"))
    bad = T.both(ps, 30, "表")
    d = tempfile.mkdtemp()
    try:
        for f in os.listdir(HERE):
            if f.endswith(".py") or f == "std.sn": shutil.copy(os.path.join(HERE, f), d)
        shutil.copy(os.path.join(HERE, "tests", "L0", "option.ms"), d)
        open(os.path.join(d, "c.txt"), "w", encoding="utf-8").write("".join("q%02d§%s\n" % (i, s) for i, s in enumerate(L0)))
        for m in ("strict", "default"):
            r = subprocess.run([sys.executable, "dt.py", "c.txt", m], cwd=d, capture_output=True, text=True, env={**os.environ, "DT_CHECKINT": "1"}); ls = [l for l in r.stdout.split("\n") if l.startswith("q")]
            ng = [l for l in ls if "<<<" in l] or ([] if len(ls) == len(L0) else ["行が足りない " + r.stderr[-300:]]); bad += len(ng); print("\n".join(ng) or "L0 %s: %d 件" % (m, len(ls)))
    finally: shutil.rmtree(d, ignore_errors=True)
    return bad
if __name__ == "__main__":
    b = main(); print("%d 件 NG" % b if b else "全部 ok"); sys.exit(1 if b else 0)
