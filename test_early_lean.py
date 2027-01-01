#!/usr/bin/env python3
"""test_early_lean.py — すぐ返る呼びを枠の前に返す段の出力を、Lean の検査(early_validate.py)に通す。わざと壊した物は断ること。
使い方: python3 test_early_lean.py [乱数の種] [本数]   (lean が無ければ、列の比べだけ)"""
import glob, os, random, re, sys, tempfile
import early_validate as V
HERE = os.path.dirname(os.path.abspath(__file__)); r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); N = int(sys.argv[2]) if len(sys.argv) > 2 else 60; bad = 0
def check(nm, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + nm, "" if c else why); bad += not c

got = []                                              # (名前, 前, 後)
for p in sorted(glob.glob(os.path.join(HERE, "tools", "pi-kit", "src", "speed_*.sn")) + glob.glob(os.path.join(HERE, "samples", "*.sn")) + glob.glob(os.path.join(HERE, "examples", "*.sn"))):
    got += [(os.path.basename(p) + " の " + l, l, a, b) for l, a, b in V.capture(p, "--target=linux")]
n0 = len(got)
with tempfile.TemporaryDirectory() as d:
    q = os.path.join(d, "t.sn")
    for k in range(N):
        c = r.choice(["n < 2", "n = 0", "n <= 1", "1 > n", "n < a", "!(n > 1)", "a > n", "n < (-4)", "n = (-7)", "n >= (-1)", "n < 100000"])
        v = r.choice(["n", "a", "7", "0", "(-3)", "(3 < 2)", "a + 1", "n * 2", "100000", "0x123456789"])
        rec = r.choice(["(f (n - 1) a) + (f (n - 2) a)", "(f (n - 1) (a + 1)) * 3", "(f (n - 1) (f (n - 2) a)) + 1", "1 + (f (n - 1) (n - a))"])
        open(q, "w", encoding="utf-8").write("f : n a ?\n\t%s : %s\n\t%s\n\n(f (@0x20000) (@0x20008)) | 5\n" % (c, v, rec))
        got += [("乱数 %d (%s : %s) の %s" % (k, c, v, l), l, a, b) for l, a, b in V.capture(q, "--target=linux")]
check("段が当たった関数: 手元の例 %d、乱数 %d" % (n0, len(got) - n0), n0 >= 20 and len(got) - n0 >= N // 4)

certs, ng, seen = [], [], set()
for nm, l, a, b in got:
    try: c = V.cert(l, a, b)
    except (V.Bad, ValueError, StopIteration, IndexError) as e: ng.append((nm, repr(e))); continue
    if c not in seen: seen.add(c); certs.append((nm, c, True))
check("全部から証明書が作れる(続けて進む側は、消した比べのほか同じ)", not ng, str(ng[:3]))

# わざと壊す: 返す値・比べの字面・分かれ道の向き・返す先のレジスタ
SWAP = {"lt": "le", "le": "lt", "ge": "gt", "gt": "ge", "eq": "ne", "ne": "eq", "lo": "ls", "ls": "lo", "hs": "hi", "hi": "hs"}
brk = []
for nm, c, _ in certs:
    i = c.index("kind' :="); x, y = c[:i], c[i:]
    brk.append((nm + " 向き", x + re.sub(r"cc' := \.(\w+)", lambda m: "cc' := ." + SWAP[m.group(1)], y), False))
    brk.append((nm + " 比べの相手", x + re.sub(r"a' := \.r (\d+)", lambda m: "a' := .r %d" % (int(m.group(1)) + 1), y), False))
    j = y.index("o := ["); o = y[j:]
    brk.append((nm + " 余計な書き", x + y[:j] + o.replace("o := [", "o := [.bin .add 19 (.r 19) (.i 1)" + ("" if o.startswith("o := []") else ", "), 1), False))
    if not o.startswith("o := []"): brk.append((nm + " 返す値が無い", x + y[:j] + "o := [] }", False))
check("壊した物を %d 個作った" % len(brk), len(brk) >= 3 * len(certs) > 0)
if V.LEAN is None: print("lean が無いので、判定は飛ばす")
else:
    ok, out = V.prove(certs); check("Lean: %d 個の違う証明書が、全部 check = true" % len(certs), ok, out[:2000])
    ok, out = V.prove(brk); check("Lean: 壊した物は、全部 check = false", ok, out[:2000])

# 列の側: 続けて進む側から命令を 1 つ抜いた・変えた物は、証明書にならない
miss = 0
for nm, l, a, b in got[:40]:
    k = [i for i, x in enumerate(b) if x.startswith("\t") and V.code(x)]; h = next(i for i, x in enumerate(b) if x == l + ":"); k = [i for i in k if i > h + 2 and i < len(b) - 8]
    i = r.choice(k)
    try: V.cert(l, a, b[:i] + b[i + 1:]); miss += 1
    except (V.Bad, ValueError, StopIteration, IndexError): pass
check("続けて進む側から 1 行抜いた物は断る", not miss, "%d 個が通った" % miss)
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
