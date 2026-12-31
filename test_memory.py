#!/usr/bin/env python3
"""test_memory.py — プログラムが終わった後のメモリを、インタープリタと機械語で比べる(乱数)。
値と出力が合っていても、書く番地・回数・順が違えば見えない。速くする段(式の使い回し・置き場・枝の畳み・速い道)が、書き込みを増やす・落とす・やり直すと、ここで分かる。
 比べる道: インタープリタ 4 通り(既定・速い道なし・整数の輪なし・両方なし。どれも --check-int)と、機械語 2 通り(既定・--no-opt)
 比べる物: 答え(答えの帯へ書く)、終わった後のメモリ(8・4・2・1 バイトの帯)、書いた順(番地と値の並び。速い道は最後にまとめて書くので、速い道なしの道と機械語の間で比べる)
使い方: python3 test_memory.py [個数=600] [種=1]"""
import collections, contextlib, io, os, random, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import sign_interp as S, sign_asm, a64emu
S.DEF_END_BLANK[0] = True
D = tempfile.mkdtemp(); open(os.path.join(D, "option.ms"), "w").write("layer : 1\n"); os.chdir(D)      # 番地の計算は layer 1 から
BAND = {8: 0x500000, 4: 0x500100, 2: 0x500200, 1: 0x500300}; N = 8; LO, HI, OUT = 0x500000, 0x500600, 0x500400
bad = 0
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def width(a): return 8 if a >= OUT else next(w for w, b in sorted(BAND.items(), key=lambda x: -x[1]) if a >= b)

# --- 走らせる
class Log(dict):
    """書いた順を覚えるメモリ"""
    def __init__(self): super().__init__(); self.log = []
    def __setitem__(self, a, v): self.log.append((a, v)); dict.__setitem__(self, a, v)
def interp(src, pure, fast):
    old = S.MEMORY; S.MEMORY = m = Log(); S._PURE_OV.clear(); S.DEVICES.clear(); S.WARNINGS.clear()
    S.PURE[0] = pure; S.FAST[0] = fast; S.STRICT_GATES = False; S.INTCHK[0] = True; ar, S.arith = S.arith, S.arith_checked
    S.DVS[0] = False; S.PARSE_FILE = os.path.join(D, "t.sn"); S.CURFILE[0] = S.PARSE_FILE; out = io.StringIO(); k = len(S.IMPORT_STACK); err = None
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()): S.run_default(src, "t.sn")
    except Exception as e: err = str(e)[:80]
    finally: del S.IMPORT_STACK[k:]; S.MEMORY = old; S.arith = ar; S.INTCHK[0] = False; S.DVS[0] = False; S.PURE[0] = S.FAST[0] = True
    def word(a, v): return (a, (v if type(v) is int else S.NICHE_ if S.is_unit(v) else repr(v)) if not isinstance(v, int) else int(v) & ((1 << (8 * width(a))) - 1))
    return err, out.getvalue(), {a: word(a, v)[1] for a, v in m.items() if LO <= a < HI}, [word(a, v) for a, v in m.log if LO <= a < HI]
S.NICHE_ = "void"
class Cpu(a64emu.Emu):
    def wmem(self, a, v, w):
        if LO <= a < HI: self.log.append((a, v & ((1 << (8 * w)) - 1)))
        super().wmem(a, v, w)
def machine(src, *flags):
    open("t.sn", "w").write(src); o = io.StringIO(); e = io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main(["t.sn", "--no-lint", *flags])
    if rc: return None, e.getvalue().strip()
    c = Cpu(o.getvalue(), b"", 3_000_000); c.log = []; why = c.run()
    return (why, bytes(c.out).decode("utf-8", "replace"), c, c.log), ""

# --- 作る
class Gen:
    def __init__(self, r): self.r = r
    def slot(self, w): return "%s%X" % ("0x" if w == 8 else "%dx" % w, BAND[w] + w * self.r.randrange(N))
    def addr(self, vs):
        r = self.r; w = r.choice([8, 8, 8, 4, 4, 2, 1])
        if "i" in vs and w in (8, 4) and r.random() < .5: return "(%s + (%s * (i %% 8)))" % ("A8" if w == 8 else "B4", "0x8" if w == 8 else "0x4")
        return self.slot(w)
    def num(self, vs, d=0):
        r = self.r; k = r.random()
        if vs and k < .4: return r.choice(vs)
        if k < .6 or d > 1: return str(r.choice([0, 1, 2, 3, 7, 10, 100, 255, 70000, 255, 70000, 9223372036854775807]))
        if k < .78: return "(@%s)" % self.addr(vs)
        return "(%s %s %s)" % (self.num(vs, d + 1), r.choice("+-*+"), self.num(vs, d + 1))
    def cond(self, vs): return "%s %s %s" % (self.num(vs, 1), self.r.choice(["<", ">", "<=", ">=", "="]), self.num(vs, 1))
    def write(self, vs):                    # 書き込み。値が `!_` なら書かないので、`| 0` で受ける
        r = self.r; k = r.random()
        if k < .15: v = "(%s)" % self.cond(vs)
        elif k < .25: v = "((%s) | %s)" % (self.cond(vs), self.num(vs, 1))
        else: v = self.num(vs)
        return "((%s # %s) | 0)" % (self.addr(vs), v)
    def eff(self, vs, d=0):                 # 書き込みを含む整数の式
        r = self.r; k = r.random()
        if r.random() < .12:                # 実引数の 1 つが `!_` の呼び: 呼ばれないが、ほかの実引数の書き込みは残る。`!_` は、前もって分かる物と、走らせて分かる物
            a = [self.write(vs), r.choice(["(3 < 2)", "(255 + 9223372036854775807)", "((@0x5005F8) = 1)", "((@0x5005F8) / 0)", "(%s)" % self.cond(vs)])]; r.shuffle(a)
            return "(seq2 %s %s)" % tuple(a)
        if k < .5 or d > 1: return "(seq2 %s %s)" % (self.write(vs), self.eff(vs, d + 1) if d < 2 and r.random() < .35 else self.num(vs, 1))
        if k < .65: return "((%s) & %s)" % (self.cond(vs), self.eff(vs, d + 1))
        if k < .8: return "((%s) | %s)" % (self.cond(vs), self.eff(vs, d + 1))
        if k < .9: return "(%s + %s)" % (self.eff(vs, d + 1), self.eff(vs, d + 1))
        return "(%s | %s)" % (self.eff(vs, d + 1), self.eff(vs, d + 1))
    def val(self, vs, self_=None):
        r = self.r; k = r.random()
        if self_ and k < .4: return self_()
        if k < .55: return "(%s)" % self.cond(vs)
        if k < .9: return self.eff(vs)
        return self.num(vs)
    def program(self):
        r = self.r; L = ["seq2 : a b ? b", "", "A8 : 0x%X" % BAND[8], "B4 : 4x%X" % BAND[4], "put : a v ? a # v", "bump : a ? a # ((@a) + 1)",
             "swap : p q ? sw2 p q (@p) (@q)", "sw2 : p q x y ? seq2 ((p # y) | 0) (seq2 ((q # x) | 0) 0)", "", "row : i k [~s] ?", "\ti >= ||s|| : k", "\t(s ' (i)) > %s : seq2 (((A8 + (0x8 * (i %% 8))) # (s ' (i))) | 0) (row (i + 1) (k + 1) s)" % r.choice([0, 3, 50]),
             "\tseq2 (((B4 + (0x4 * (i %% 8))) # %s) | 0) (row (i + 1) k s)" % self.num(["i", "k"]), ""]; out = [0]
        def pr(e): out[0] += 1; return "0x%X # %s" % (OUT + 8 * out[0], e)          # 答えは、答えの帯へ書く(std.sn を取り込まないので組み立てが速い)
        vs = ["n", "m"]; L.append("f : n m ?")
        for _ in range(r.randint(0, 3)): L.append("\t%s : %s" % (self.cond(vs), self.val(vs)))
        L += ["\t" + self.val(vs), ""]
        vs = ["i", "a"]; step = lambda: "(lp (i + 1) n %s)" % self.num(vs, 1); L.append("lp : i n a ?")
        L.append("\ti >= n : (%s | 7)" % self.val(vs))          # 止まる枝は必ず値を持たせる(`!_` だと次の枝へ進み、止まらない。R128)
        for _ in range(r.randint(0, 2)): L.append("\t%s : %s" % (self.cond(vs), self.val(vs, lambda: r.choice([step()[1:-1], "seq2 %s %s" % (self.write(vs), step())]))))
        L += ["\t" + r.choice([step()[1:-1], "seq2 %s %s" % (self.write(vs), step()), "f a i"]), ""]
        for _ in range(r.randint(2, 7)):
            k = r.random(); a = str(r.choice([0, 1, 5, 9])); b = str(r.choice([0, 2, 3, 100]))
            if k < .25: L.append("%s # %s" % (self.slot(r.choice([8, 4, 2, 1])), self.num([])))
            elif k < .4: L.append(r.choice(["put %s %s" % (self.slot(8), self.num([], 1)), "bump %s" % self.slot(8)]))
            elif k < .48: L.append(pr("((swap %s %s) | 12345)" % (self.slot(8), self.slot(8))))
            elif k < .56: L.append(pr("((row 0 %s [%s]) | 12345)" % (b, " ".join(str(r.choice([0, 1, 2, 5, 40, 99, 70000])) for _ in range(r.randint(2, 9))))))
            elif k < .7: L.append(pr("((f %s %s) | 12345)" % (a, b)))
            elif k < .9: L.append(pr("((lp 0 %d %s) | 12345)" % (r.randint(0, 9), b)))
            else: L.append(pr("(%s | 12345)" % self.eff([])))
        return "\n".join(L) + "\n"

def compare(src):
    """None(コンパイラが断る)か、違いの説明の並び(空なら一致)"""
    base = interp(src, False, False); diff = []
    if base[0]: return "インタープリタが断る: " + base[0]
    for nm, p, f in [("既定", True, True), ("速い道なし", False, True), ("整数の輪なし", True, False)]:
        o = interp(src, p, f)
        if o[0] or o[1] != base[1] or o[2] != base[2]: diff.append("インタープリタ(%s): %r %r / 基準 %r %r" % (nm, o[0] or o[1], o[2], base[1], base[2]))
    for nm, fl in [("既定", ()), ("--no-opt", ("--no-opt",))]:
        m, e = machine(src, *fl)
        if m is None: return "コンパイラが断る: " + e
        why, out, c, log = m
        if why != "ret" or out != base[1]: diff.append("機械語(%s): %s %r / 基準 %r" % (nm, why, out, base[1]))
        mem = {a: c.rmem(a, width(a)) for a in sorted(set(base[2]) | {a for a, _ in log})}
        if mem != base[2]: diff.append("機械語(%s)のメモリ: %r / 基準 %r" % (nm, mem, base[2]))
        elif log != base[3]: diff.append("機械語(%s)の書いた順: %r / 基準 %r" % (nm, log, base[3]))
    return diff

def main(argv):
    H = "seq2 : a b ? b\n\nput : a v ? a # v\n\n"
    for nm, src, want in [("呼ばれない呼びの、ほかの実引数の書き込みは残る(前もって分かる `!_`)", "f : n ?\n\tn > 0 : seq2 (put 0x500000 n) (255 + 9223372036854775807)\n\t5\n\n0x500400 # ((f 7) | 5)\n", {0x500000: 7, 0x500400: 5}),
                          ("同じ(本体が丸ごと値の足りない呼び)", "h : n ?\n\tseq2 (0x500010 # n) (3 < 2)\n\n0x500400 # ((h 7) | 8)\n", {0x500010: 7, 0x500400: 8}),
                          ("前もって `!_` と分かる呼びは、前の呼びが残した印を読ませない", "g : n ?\n\tn > 5 : 1\n\tn - (@0x500030)\n\n0x500408 # ((seq2 (g 1) (g 2)) | 1)\n0x500400 # ((seq2 ((0x500010 # 10) | 0) (seq2 (255 + 9223372036854775807) ((0x500020 # 3) | 0))) | 12345)\n", {0x500408: 2, 0x500010: 10, 0x500020: 3, 0x500400: 12345}),
                          ("番地を返す呼びが `!_` なら、足し算は数だけ(V3)", "0x500400 # ((253 + (seq2 ((@0x500008) = 1) (0x500010 # 5))) | 12345)\n", {0x500010: 5, 0x500400: 253}),
                          ("番地を返せば混ぜで `!_`(R62)", "0x500400 # ((253 + (seq2 ((@0x500008) = 0) (0x500010 # 5))) | 12345)\n", {0x500010: 5, 0x500400: 12345})]:
        d = compare(H + src); m = interp(H + src, True, True)[2]; check(nm, d == [] and m == want, "%r %r" % (d, m))
    n = int(argv[0]) if argv else 600; seed = int(argv[1]) if len(argv) > 1 else 1; g = Gen(random.Random(seed)); t = collections.Counter(); w = 0
    for q in range(n):
        src = g.program(); d = compare(src)
        if isinstance(d, str): t[d.split(":")[0]] += 1; t["  " + d[:90].replace("\n", " ")] += 1; continue
        t["食い違い" if d else "一致"] += 1; w += "#" in src
        if d: check("乱数の %d" % q, False, "\n%s%s" % (src, "\n".join(x[:700] for x in d)))
    for k, v in t.most_common(12): print("  %s: %d" % (k, v))
    check("乱数 %d 本: 答え・終わった後のメモリ・書いた順が一致" % n, not t["食い違い"] and t["一致"] > n * .5)
    print("全部通った" if not bad else "NG %d 件" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
