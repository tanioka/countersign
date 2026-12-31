#!/usr/bin/env python3
"""test_reuse.py — コンパイラが、変わっていない物の解析を使い回しても、出力が 1 文字も違わないこと。
 1. sign_opt.py: 使い回した解析(analysis)が、今の命令列から作り直した物と同じか。生きている値を、定義どおりの素朴な数え方とも比べる
 2. sign_rows.py: Info の表の写し・見直す関数を絞った解き方(answers)が、作り直し・全部の見直しと同じか
 3. sign_asm.py: 仮引数と答えの範囲を決める間の覚え(recall)が、数え直した物と同じか
使い方: python3 test_reuse.py"""
import contextlib, glob, io, os, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.setrecursionlimit(20000)
import sign_asm, sign_opt, sign_rows
bad = 0; D = tempfile.mkdtemp(); F = os.path.join(D, "t.sn"); open(os.path.join(D, "option.ms"), "w").write("layer : 1\n")
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def asm(path):
    o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([path, "--target=linux"])
    return rc, o.getvalue(), "\n".join(l for l in e.getvalue().split("\n") if "definition-end-blank-line" not in l)      # この知らせは、同じ処理の中で 2 度目に出す時は出ない(前から)
SRC = [os.path.join(HERE, "samples", x + ".sn") for x in ("fib_bench", "lt", "mt", "backoff", "interlock", "turtle_square", "aht25_demo")] + sorted(glob.glob(os.path.join(HERE, "tools", "pi-kit", "src", "regress*.sn")))[:4]
CASES = [l.rstrip("\n").split("§", 1)[1].replace("⏎", "\n").replace("⇥", "\t") + "\n" for c in ("cases91", "cases100", "cases118") for l in open(os.path.join(HERE, "tests", c + ".txt"), encoding="utf-8") if "§" in l][::3]

# 1. 命令列の解析
seen = [0, 0]; wrong = []
def view(a): return (a.idx, a.succ, a.webof, a.wbit, a.live_in, a.live_out, {n: tuple(getattr(e, k) for k in e.__slots__) for n, e in a.eff.items()})
def plain(a):                                          # 素朴な数え方: 変わらなくなるまで、全部の命令を見る
    li = {n: 0 for n in a.idx}; lo = {n: 0 for n in a.idx}; ch = True
    while ch:
        ch = False
        for n in reversed(a.idx):
            o = 0
            for t in a.succ[n]: o |= li[t]
            i = a.eff[n].use | (o & ~a.eff[n].defs)
            if (i, o) != (li[n], lo[n]): li[n], lo[n] = i, o; ch = True
    return li, lo
old = sign_opt.analysis
def watched(fn):
    kept = fn.an is not None; a = old(fn); seen[kept] += 1
    if kept and view(a) != view(sign_opt.Analysis(fn)): wrong.append("使い回した解析が、作り直した物と違う")
    if not kept and (a.live_in, a.live_out) != plain(a): wrong.append("生きている値が違う")
    return a
sign_opt.analysis = watched
try: ref = [asm(p) for p in SRC]
finally: sign_opt.analysis = old
check("命令列の解析(作った %d 回、使い回した %d 回)" % tuple(seen), not wrong and all(seen), str(wrong[:3]))
check("解析を見張らない時と同じ出力", [asm(p) for p in SRC] == ref)

# 2. 並びの読みの表
class Never(list):                                     # 何も覚えない表の置き場
    def insert(self, *a): pass
def answers(self):                                     # 全部の関数を、変わらなくなるまで見直す
    self.rv = {f: 0 for f in self.fns}; self.rk = {f: None for f in self.fns}; self.notes.clear()
    for _ in range(12):
        ch = False
        for f in self.fns:
            v, k = self.level(self.fns[f][1], self.locs(f)), self.kind(self.fns[f][1], self.locs(f))
            if v > self.rv[f]: self.rv[f] = v; ch = True; self.notes.clear()
            k = k if self.rk[f] in (None, k) else "?"
            if k != self.rk[f]: self.rk[f] = k; ch = True; self.notes.clear()
        if not ch: break
    else:
        for f in self.fns: self.rv[f] = 2; self.rk[f] = "?"
        self.notes.clear()
def cases():
    out = []
    for s in CASES: open(F, "w", encoding="utf-8").write(s); out.append(asm(F))
    return out
got = cases(); T, A = sign_rows.TABLES, sign_rows.Info.answers; sign_rows.TABLES, sign_rows.Info.answers = Never(), answers
try: want = cases(); full = [asm(p) for p in SRC]
finally: sign_rows.TABLES, sign_rows.Info.answers = T, A
diff = [s for s, a, b in zip(CASES, got, want) if a != b]
check("試験の源 %d 本(出せた %d 本)" % (len(CASES), sum(g[0] == 0 for g in got)), not diff, "\n".join(diff[:3]))
check("見本 %d 本" % len(SRC), full == ref)
# 3. 仮引数と答えの範囲(sign_asm.py の recall・known)
P = sign_asm.Program; kept = [0, 0]; R = P.recall
def fresh(self, now, key, ask):                         # 覚えを使う所で、いつも数え直して、覚えと比べる
    n = 0 if self._known is None else len(self._known.get((now, key), [])); r = R(self, now, key, ask)
    if self._known is not None:
        again = len(self._known[now, key]) == n; kept[again] += 1
        if again:
            up = self._reads; self._reads = None
            try: s = ask()
            finally: self._reads = up
            if s != r: wrong.append((key, r, s))
    return r
wrong.clear(); P.recall = fresh
try: now3 = [asm(p) for p in SRC]
finally: P.recall = R
check("範囲の答え(数えた %d 回、使い回した %d 回)" % tuple(kept), not wrong and all(kept) and now3 == ref, str(wrong[:2]))
print("失敗 %d" % bad); sys.exit(bool(bad))
