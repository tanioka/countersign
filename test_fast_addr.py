#!/usr/bin/env python3
"""既定のモードの速い道が、番地・番地から読んだ語・`0r…`・幅つきの番地・丸ごと渡す器 `(~xs)` でも、速い道を切った時と同じ答え・同じメモリになること。
  python3 test_fast_addr.py [本数] [種]
決まった例と、乱数で作ったプログラム(種類の合わない組も混ぜる)で比べる。"""
import os, sys, io, random, contextlib, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
import sign_interp as S
D = tempfile.mkdtemp()
open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
PATH = os.path.join(D, "t.sn")
HITS = [0]
_rp = S.run_pure
def _count(g):
    r = _rp(g); HITS[0] += r is not None; return r
S.run_pure = _count

def run(src, fast):
    S.FAST[0] = fast; S.STRICT_GATES = False; S.INTCHK[0] = False; S.DVS[0] = False
    S.MEMORY.clear(); S.PARSE_FILE = PATH; S.CURFILE[0] = PATH
    try:
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()): r = S.run_default(src, PATH)[0]
        out = ["!_" if S.is_unit(v) else S.show(v) for v in r]
    except Exception as e: out = ["ERR " + type(e).__name__]
    finally: S.FAST[0] = True
    return out, {int(k): (int(v) if isinstance(v, int) else S.show(v)) for k, v in S.MEMORY.items()}

PRE = "seq2 : a b ? b\nget : a ? @a\nput : a v ? a # v\nW8 : 0x8\nB : 0x500000\nC : 0r10\nT : [1 2 3]\n"
CASES = [
 ("書いた番地が答え(数にならない)", "f : x ? 0x500000 # x\n(f 3) + 0x4\n", "0x500004"),
 ("番地と数の比べは成り立たない(R62)", "f : p ?\n\tp > 5 : 1\n\t0\n\nf 0x10\n", "0"),
 ("番地どうしの比べ", "f : p ?\n\tp > 0x5 : 1\n\t0\n\nf 0x10\n", "1"),
 ("読んだ語は番地とも足せる", "B # 16\n(get B) + 0x4\n", "0x14"),
 ("読んだ語を関数を通して番地と足す", "g : x ? x\nf : a ? g (@a)\nB # 16\n(f B) + 0x4\n", "0x14"),
 ("読んだ語と数", "B # 16\nf : a ? (@a) + 4\nf B\n", "20"),
 ("書いていない所は 0", "f : a ? (@a) + 1\nf 0x600000\n", "1"),
 ("番地 * 数・番地 / 番地", "f : i ? ((B + (W8 * i)) - B) / 0x8\nf 5\n", "5"),
 ("割り切れない番地の割り算", "f : i ? (W8 * i) / 0x3\nf 5\n", "!_"),
 ("負の数を掛ける", "f : i ? W8 * i\nf (0 - 1)\n", "!_"),
 ("番地が負になる", "f : i ? 0x10 - (W8 * i)\nf 5\n", "!_"),
 ("幅つきの番地: 下位だけ書く", "Q : 1x500000\nf : v ? Q # v\nseq2 (f 4660) (@Q)\n", "52"),
 ("0r を渡して書く", "f : p c ? p # c\nseq2 (f B C) (@B)\n", "16"),
 ("0r を返す", "f : k ?\n\tk = 0 : 0rFF\n\t0r10\n\n(f 0) + 0r1\n", "0r100"),
 ("丸ごと渡す器", "s3 : a b ? (a ' 0) + (b ' 1)\nf : [~v] ? s3 (~v) (~v)\nf (1 2 3)\n", "3"),
 ("末尾で裸の口へ器を渡す(撒かれる)", "lp : a n ?\n\tn <= 0 : a ' 0\n\tlp a (n - 1)\n\nlp (~T) 2\n", None),
 ("末尾で裸の口へ丸ごと渡す", "lp : a n ?\n\tn <= 0 : a ' 2\n\tlp (~a) (n - 1)\n\nlp (~T) 2\n", "3"),
 ("積み残しのあるメモリ(途中で断る)", "f : i ? seq2 (put (B + (W8 * i)) i) (W8 * (0 - 1))\nf 2\n@(B + 0x10)\n", "2"),
 ("書きながら回る輪(止まらない輪と間違えない)", "tick : z ? put B ((@B) + 1)\nlp : z ?\n\t(@B) >= 5 : @B\n\tseq2 (tick 0) (lp z)\n\nlp 0\n", "5"),
 ("同じ実引数で末尾に回る輪", "st : z ?\n\t(put B ((@B) + 1)) = B : 0\n\t1\n\nlp : z ?\n\t(@B) >= 300 : @B\n\tlp (st z)\n\nlp 0\n", "300"),
 ("答えを覚える関数に、数と読んだ語", "id1 : x ? x\nh : x ? (id1 x) | (id1 x)\nB # 16\nh 16\n(h (get B)) + 0x4\n", "0x14"),
]

def gen(r):
    """i・j は数、p は番地、c は 0r、w は読んだ語。ときどき種類の合わない組を置く"""
    def num(d):
        k = r.random()
        if d <= 0 or k < .25: return r.choice(["i", "j", "1", "2", "7", "w", "(0 - 3)"])
        if k < .6: return "(%s %s %s)" % (num(d - 1), r.choice("+-*/%"), num(d - 1))
        if k < .72: return "(@%s)" % adr(d - 1)
        if k < .8: return "(g1 %s)" % num(d - 1)
        if k < .86: return "(get %s)" % adr(d - 1)
        if k < .92: return "(%s / %s)" % (adr(d - 1), adr(d - 1))
        return r.choice([adr, uns, num])(d - 1)
    def adr(d):
        k = r.random()
        if d <= 0 or k < .3: return r.choice(["p", "B", "0x10", "0x8", "W8"])
        if k < .6: return "(%s %s %s)" % (adr(d - 1), r.choice(["+", "-", "+", "&&", "||", ";;", "%"]), adr(d - 1))
        if k < .85: return "(W8 * %s)" % num(d - 1)
        if k < .93: return "(%s # %s)" % (adr(d - 1), r.choice([num, num, uns])(d - 1))
        return r.choice([num, adr])(d - 1)
    def uns(d): return r.choice(["C", "0rFF", "c"])
    def cond(d):
        k = r.random()
        if k < .15 and d > 0: return "(%s) %s (%s)" % (cond(d - 1), r.choice("&|"), cond(d - 1))
        o = r.choice(["<", "<=", "=", ">", ">="])
        return "%s %s %s" % ((num(d), o, num(d)) if k < .7 else (adr(d), o, adr(d)) if k < .92 else (adr(d), o, num(d)))
    any_ = lambda d: r.choice([num, num, adr, uns])(d)
    ps = "i j p c w"
    src = PRE + "g1 : x ?\n\tx > 3 : x - 1\n\tx\n\n"
    src += "f2 : %s ?\n\t%s : %s\n\t%s\n\n" % (ps, cond(1), any_(2), any_(2))
    src += "f : %s ?\n\t%s : %s\n\t%s : %s\n\t%s\n\n" % (ps, cond(2), any_(2), cond(1), "f2 %s %s %s c %s" % (num(1), num(1), adr(1), num(1)), r.choice([any_(3), "seq2 (%s) (%s)" % (any_(2), any_(2))]))
    src += "B # 24\n(B + 0x8) # 5\n"
    for _ in range(3):
        call = "(f %s %s %s %s (get B))" % (r.choice("0123579"), r.choice(["1", "4", "(0 - 2)"]), r.choice(["B", "0x10", "(B + 0x8)"]), r.choice(["C", "0r3"]))
        src += r.choice(["%s\n", "%s\n", "%s + 0x8\n", "%s + 1\n", "%s + 0r1\n"]) % call
    return src

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1500; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    bad = 0
    for name, src, want in CASES:
        a, b = run(PRE + src, True), run(PRE + src, False)
        ok = a == b and (want is None or a[0][-1:] == [want])
        bad += not ok
        print("%s  %s: %s" % ("ok " if ok else "NG ", name, a[0][-1:]) + ("" if ok else " 普通の道=%s 期待=%s\n%s %s" % (b[0][-1:], want, a, b)))
    import subprocess, re          # スイカゲームの重い関数が速い道に乗り続けること(乗らないと 10 倍ほど遅い。2026-12-18 に見落とした)
    H = os.path.dirname(os.path.abspath(__file__))
    q = subprocess.run([sys.executable, os.path.join(H, "sign.py"), os.path.join(H, "samples", "suika_flat.sn"), "--display=null", "--timer=virtual", "--input=200:kd:32,1400:kd:113"],
                       capture_output=True, text=True, timeout=300, env=dict(os.environ, SIGN_PURE_DEBUG="1"))
    miss = set(re.findall(r"速い道に乗らない: (\S+)", q.stderr)) & {"passes", "pairs_all", "fence_all", "mv_all", "quiet", "render_body", "erase_all", "draw_all", "drawruns", "rect"}
    ok = q.returncode == 0 and "速い道に乗らない" in q.stderr and not miss
    bad += not ok; print("%s  スイカゲームの重い関数が速い道に乗る%s" % ("ok " if ok else "NG ", "" if ok else ": 乗らない物 %s rc=%d" % (sorted(miss), q.returncode)))
    r = random.Random(seed); HITS[0] = 0; vals = 0; nb = 0
    for k in range(n):
        src = gen(r); a, b = run(src, True), run(src, False)
        vals += sum(x != "!_" for x in a[0][-3:])
        if a != b:
            nb += 1
            if nb <= 3: print("NG  乱数 %d\n%s\n速い道=%s\n普通の道=%s" % (k, src[len(PRE):], a, b))
    print("乱数 %d 本(種 %d): 違い %d、速い道が答えた呼び %d、値の出た行 %d" % (n, seed, nb, HITS[0], vals))
    if not HITS[0] or not vals: bad += 1; print("NG  速い道が 1 度も使われていない")
    bad += nb
    print("\n全部通った" if not bad else "\n%d 件が違う" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
