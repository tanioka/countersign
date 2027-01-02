#!/usr/bin/env python3
"""test_thread_lean.py — `!_` かの確かめを飛ばす段の出力を、Lean の検査(thread_validate.py)に通す。わざと壊した物は断ること。
使い方: python3 test_thread_lean.py [乱数の種] [本数]   (lean が無ければ、並べられるかだけ)"""
import glob, os, random, re, sys, tempfile
import thread_validate as V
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
check("2 つ目の入口から始めた形: %d" % sum("@" in x[1] for x in got), sum("@" in x[1] for x in got) >= 1)
check("段が変えた関数: 手元の例 %d、乱数 %d" % (n0, len(got) - n0), n0 >= 40 and len(got) - n0 >= N // 2)

certs, ng, seen = [], [], set()
for nm, l, a, b in got:
    try: c = V.cert(l, a, b)
    except V.Bad as e: ng.append((nm, str(e))); continue
    if c not in seen: seen.add(c); certs.append((nm, c, True))
check("全部、前と後を並べて歩ける", not ng, str(ng[:3]))
print("    違う証明書 %d、対応の表の節 %d" % (len(certs), sum(V.nodes(x[1]) for x in certs)))

big = [x[0] for x in certs if V.nodes(x[1]) > V.NODES]; certs = [x for x in certs if V.nodes(x[1]) <= V.NODES]
print("    大きいので Lean に渡さない(並べられることだけを見た): %s" % (", ".join(big) or "無し")); check("渡さない物は 3 つまで", len(big) <= 3)

# わざと壊す 1: 後の列の、枝を 1 つ反す・命令を 1 つ抜く・字面を 1 つ変える → 並べられないか、並べても Lean に渡す前に断る
NEG = {"eq": "ne", "ne": "eq", "lt": "ge", "ge": "lt", "gt": "le", "le": "gt", "vs": "vc", "vc": "vs"}; passed = []; nb = 0
for nm, l, a, b in [x for x in got if "@" not in x[1]]:
    h = next(i for i, x in enumerate(b) if x == l.split("@")[0] + ":"); ins = [i for i in range(h + 1, len(b)) if b[i].startswith("\t") and V.code(b[i])]
    for kind in ("枝", "抜く", "字面"):
        if kind == "枝": ks = [i for i in ins if re.match(r"\tb\.(%s) " % "|".join(NEG), b[i])]; f = lambda x: [re.sub(r"\tb\.(\w+)", lambda m: "\tb." + NEG[m.group(1)], x)]
        elif kind == "抜く": ks = [i for i in ins if re.match(r"\t(str|add|adds|mul|ldr|bl|ccmp) (?!x(9|1[0-6])\b)", b[i])]; f = lambda x: []
        else: ks = [i for i in ins if re.match(r"\tmov x[0-8], #\d+$", V.code(b[i]) and "\t" + V.code(b[i]))]; f = lambda x: [re.sub(r"#(\d+)", lambda m: "#%d" % (int(m.group(1)) + 1), V.code(x) and "\t" + V.code(x))]
        if not ks: continue
        i = r.choice(ks); nb += 1
        try: every(l, a, b[:i] + f(b[i]) + b[i + 1:]); passed.append((nm, kind, b[i]))
        except (V.Bad, KeyError): pass
check("列を壊した %d 個を、全部断る" % nb, nb > 50 and not passed, str(passed[:5]))

# わざと壊す 2: 証明書の側。分かっていない事を分かっていると書く・食い違いを隠す → Lean が断る
brk = []
for nm, (p, q, n), _ in certs:
    if V.nodes((p, q, n)) > 150: continue
    z = "⟨0, 0, 0x0, false, []"; assert n.count(z) == 1
    brk.append((nm + " 入口で x19 が最小値でないと書く", (p, q, n.replace(z, z[:-2] + "[(19, .nm)]")), False))
    m = re.search(r", \.q, \d+, 0⟩", n)
    if m: brk.append((nm + " 飛びの次の節を違える", (p, q, n[:m.start()] + ", .q, 0, 0⟩" + n[m.end():]), False))
    m = re.search(r"⟨(\d+, \d+), 0x([1-9a-f][0-9a-f]*), ", n)
    if m: brk.append((nm + " 食い違うレジスタを隠す", (p, q, n[:m.start()] + "⟨%s, 0x0, " % m.group(1) + n[m.end():]), False))
if V.LEAN is None: print("lean が無いので、判定は飛ばす")
else:
    ok, out = V.prove(certs); check("Lean: %d 個の違う証明書が、全部 check = true" % len(certs), ok, out[:2000])
    ok, out = V.prove(brk); check("Lean: 壊した証明書 %d 個は、全部 check = false" % len(brk), ok and len(brk) >= 15, out[:2000])
print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
