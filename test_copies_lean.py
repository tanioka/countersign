#!/usr/bin/env python3
"""test_copies_lean.py — レジスタの写しを減らす段の出力を、Lean の検査(copies_validate.py)に通す。わざと壊した物は断ること。
使い方: python3 test_copies_lean.py [乱数の種] [本数]   (lean が無ければ、並べられるかだけ)"""
import glob, os, random, re, sys, tempfile
import copies_validate as V
HERE = os.path.dirname(os.path.abspath(__file__)); r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); N = int(sys.argv[2]) if len(sys.argv) > 2 else 12; bad = 0
def check(nm, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + nm, "" if c else why, flush=True); bad += not c
def every(l, a, b):
    """どの入口から始めても、前後が並ぶか"""
    for x in [l] + ["%s@%s" % (l, e) for e in V.entries(a, l)]: V.cert(x, a, b)
def ex(d):
    if d == 0: return r.choice(["a", "b", "1", "3", "7"])
    return "(%s %s %s)" % (ex(d - 1), r.choice("**+-+"), ex(r.randrange(d)))

got = []                                              # (名前, 札, 前, 後)
for p in sorted(glob.glob(os.path.join(HERE, "tools", "pi-kit", "src", "*.sn")) + glob.glob(os.path.join(HERE, "samples", "*.sn")) + glob.glob(os.path.join(HERE, "examples", "*.sn"))):
    got += [(os.path.basename(p) + " の " + l, l, a, b) for l, a, b in V.capture(p, "--target=linux")]
n0 = len(got)
with tempfile.TemporaryDirectory() as d:
    q = os.path.join(d, "t.sn")
    for k in range(N):
        src = "g : a b ?\n\t%s < %s : %s\n\t%s\n\nh : i a b ?\n\ti < 1 : a + b\n\th (i - 1) (%s) (%s)\n\n" % (ex(1), ex(1), ex(2), ex(3), ex(2), ex(1))
        open(os.path.join(d, "option.ms"), "w").write("layer : 1\n"); open(q, "w", encoding="utf-8").write(src + "g (@0x20000) (@0x20008)\nh 3 (@0x20000) (@0x20008)\n")
        got += [("乱数 %d の %s" % (k, l), l, a, b) for l, a, b in V.capture(q, "--target=linux")]
        src = "ac : n [~s] ? n > 0 & (ac (n - 1) (%s)) | s\nac (@0x10000) 9\n" % r.choice(["s~ n", "n s~", "s~ (n * n) 3", "s~ (n * 3)"])      # 再帰の時だけ使う入口(ac.rec)を持つ関数
        open(q, "w", encoding="utf-8").write(src); got += [("再帰の入口 %d の %s" % (k, l), l, a, b) for l, a, b in V.capture(q, "--target=linux")]
check("2 つ目の入口から始めた形: %d" % sum("@" in x[1] for x in got), sum("@" in x[1] for x in got) >= 4)
check("段が変えた関数: 手元の例 %d、乱数 %d" % (n0, len(got) - n0), n0 >= 100 and len(got) - n0 >= N)

certs, ng, seen = [], [], set()
for nm, l, a, b in got:
    try: c = V.cert(l, a, b)
    except V.Bad as e: ng.append((nm, str(e))); continue
    if c not in seen: seen.add(c); certs.append((nm, c, True))
check("全部、前と後を並べて歩ける", not ng, str(ng[:3]))
print("    違う証明書 %d、対応の表の節 %d" % (len(certs), sum(V.nodes(x[1]) for x in certs)))
big = [x[0] for x in certs if V.nodes(x[1]) > V.NODES]; certs = [x for x in certs if V.nodes(x[1]) <= V.NODES]
print("    大きいので Lean に渡さない(並べられることだけを見た): %s" % (", ".join(big) or "無し")); check("渡さない物は 3 つまで", len(big) <= 3)

# わざと壊す 1: 後の列の、読むレジスタ・行き先を 1 つ替える → 並べられない(替えても同じ値を読む時だけは、並べてよい)
passed = []; nb = 0
for nm, l, a, b in r.sample([x for x in got if "@" not in x[1]], 150):
    h = next(i for i, x in enumerate(b) if x == l.split("@")[0] + ":"); ks = [i for i in range(h + 1, len(b)) if re.match(r"\t(add|adds|sub|cmp|str|mul) ", b[i]) and "sp" not in b[i].split("//")[0]]
    if not ks: continue
    i = r.choice(ks); c = V.code(b[i]); ms = list(V._R.finditer(c)); m = r.choice(ms); new = c[:m.start(2)] + str(r.choice([n for n in (3, 4, 5, 21, 25) if str(n) != m.group(2)])) + c[m.end(2):]; nb += 1
    try: every(l, a, b[:i] + [new] + b[i + 1:]); passed.append((nm, c.strip(), new.strip()))
    except (V.Bad, KeyError): pass
check("列を壊した %d 個のうち、断らない物は 1 割まで(同じ値を持つレジスタに当たった・読まれない計算に当たった)" % nb, nb > 80 and len(passed) <= nb // 10, str(passed[:8]))
print("    断らなかった物 %d: %s" % (len(passed), passed[:4]))

# わざと壊す 2: 証明書の側。成り立たない対を書く・次の節を違える → Lean が断る
brk = []
for nm, (p, q, n), _ in certs:
    if V.nodes((p, q, n)) > 150: continue
    z = "⟨0, 0, 0x0, []"; assert n.count(z) == 1
    brk.append((nm + " 入口で前の x0 と後の x1 が同じと書く", (p, q, n.replace(z, "⟨0, 0, 0x0, [(0, 1)]")), False))
    m = re.search(r"⟨(\d+, \d+), 0x([1-9a-f][0-9a-f]*), ", n)
    if m: brk.append((nm + " 食い違うレジスタを隠す", (p, q, n[:m.start()] + "⟨%s, 0x0, " % m.group(1) + n[m.end():]), False))
    m = re.search(r", \.[pq], \d+, 0⟩", n)
    if m: brk.append((nm + " 片方だけ進む節の次を違える", (p, q, n[:m.start()] + m.group(0)[:4] + ", 0, 0⟩" + n[m.end():]), False))
if V.LEAN is None: print("lean が無いので、判定は飛ばす")
else:
    ok, out = V.prove(certs); check("Lean: %d 個の違う証明書が、全部 check = true" % len(certs), ok, out[:2000])
    ok, out = V.prove(brk); check("Lean: 壊した証明書 %d 個は、全部 check = false" % len(brk), ok and len(brk) >= 50, out[:2000])
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
