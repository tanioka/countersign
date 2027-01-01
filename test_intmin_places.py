#!/usr/bin/env python3
"""test_intmin_places.py — Int の最小値 -2^63 は値(設計者の答え 2027-01-01、Discussion #313 の問6。alpha1 V5)。機械語の `!_` の印と同じビット列だが、`!_` に化けてはならない。
値の出るいろいろな所(比べ・`|`・`;`・`!=`・符号・絶対値・添字・器・点なし・関数の答え・メモリ)に最小値と `!_` を置いて、インタープリタ(--check-int)とコンパイラを照らす。
コンパイラは、まだ運べない所では止まってよい(STOP の形だけ)。使い方: python3 test_intmin_places.py [乱数の本数] [種]"""
import contextlib, io, os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import sign_asm, emu_cpu
PRE = ("0x10000 # -9223372036854775808\n0x10008 # 1\nmn : -9223372036854775808\nf : x ? (x < 2) & x\nid1 : x ? x\ndec : x ? x - 1\ng : a b ? a | b\nhd : [a ~q] ? a\nsw : a b ? b a\n"
       "sm : [~v] ? [+] v\ncs : x ?\n\tx < 0 : x\n\t5\n\n")
V = ["mn", "(@0x10000)", "(f (@0x10000))", "(id1 mn)", "(dec -9223372036854775807)", "(dec (1 + (@0x10000)))", "(mn + 0)", "(cs (@0x10000))"]; O = ["3", "(@0x10008)", "(f 9)", "(3 < 2)"]
T = ["{}", "{} | 7", "{} & 7", "({}) + 1", "({}) * 1", "[{} {}]", "hd [{} {}]", "sw {} {}", "[{} {}] ' 0", "([{} {}] ' 1) + 1", "|{}|", "-({})", "{} = {}", "{} != {}", "{} !== {}", "{} < {}", "g {} {}",
     "h : x ? x + 1\nh {}", "h : x ?\n\tx = mn : x\n\t0\n\nh {}", "0x20000 # {}\n@0x20000", "[+] {} {}", "sm [{} {}]", "[* 1,] {} {}", "[+ 0,] [{} {}]", "{} / 1", "{} % 10", "{} && {}", "{} || {}", "{} ;; {}",
     "{} >> 1", "{} / (0 - 1)", "||{} {}||", "{} ; {}", "p : [a : {}]\np ' a", "xs : {} {}\nxs", "h : n a ?\n\tn < 1 : a\n\th (n - 1) a\n\nh 3 {}", "h : n a ?\n\tn < 1 : a\n\th (n - 1) (a + 0)\n\nh (@0x10008) {}",
     "[>] {} {}", "[<] {} {}", "[=] {} {}", "w : {}\nw w", "(f {}) ({})", "1 [2 {}] 3"]
STOP = {"w : {}\nw w", "(f {}) ({})", "sm [{} {}]"}
FIX = ["h : n a ?\n\tn < 1 : a\n\th (n - 1) a\n\nh 3 (@0x10000)", "[>] (@0x10000) (mn + 0)", "(mn + 0) != (f 9)", "(f 9) != mn", "|(cs (@0x10000))|", "-((f (@0x10000)))", "(@0x10000) ; (3 < 2)", "mn ; (mn + 0)",
       "[(3 < 2) (mn + 0)] ' 0", "[+ 0,] mn 3", "(id1 mn) ; (f 9)", "3 = (dec (1 + (@0x10000)))", "[<] 5 (f (@0x10000)) (f 9)"]
def run(src):
    with open(P, "w", encoding="utf-8") as h: h.write(PRE + src + "\n")
    i = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", P], capture_output=True, text=True).stdout.strip(); o = io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): rc = sign_asm.main([P, "--no-lint", "--target=linux"])
    if rc: return i, "断り"
    x = emu_cpu.run_asm(o.getvalue(), linux=True)
    if x[0] == "trap" or "sign: stopped" in (x[1] or ""): return i, "止まる"
    return i, "\n".join(l for l in x[1].split("\n") if not l.startswith("知らせ")).strip()
P = os.path.join(tempfile.mkdtemp(), "t.sn"); N = int(sys.argv[1]) if len(sys.argv) > 1 else 150; r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1); bad = stop = ref = 0
jobs = [(s, None) for s in FIX]
for _ in range(N):
    t = r.choice(T); s = t
    while "{}" in s: s = s.replace("{}", r.choice(V) if r.random() < .7 else r.choice(O), 1)
    jobs.append((s, t))
n = lambda v: v.replace("[", "").replace("]", "").replace(",", "")
for s, t in jobs:
    i, m = run(s); stop += m == "止まる"; ref += m == "断り"
    if m == "断り" and t or m == "止まる" and t in STOP or n(i) == n(m): continue
    bad += 1; print("NG  %r インタープリタ %s / コンパイラ %s" % (s, i, m))
print("%d 件、止まる %d、断る %d" % (len(jobs), stop, ref)); print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
