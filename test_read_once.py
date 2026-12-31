#!/usr/bin/env python3
"""test_read_once.py — コンパイラが、取り込むファイル(std.sn など)を 1 回の出力で 1 度だけ読み、木の写しを使い回す事の試験。

前は、取り込みを開くたびに読み直していた(1 回の出し方で 3 回、出し直しのたびにまた 3 回)。断る源では std.sn を数十回読み、待ち時間のほとんどがそれだった。
ここで見る事:
  1. 読み方の写し(sign_interp.read_state)が数えない表は、ソースを読む関数から届かない(新しく届くようになったら、ここで分かる)
  2. 覚えを使っても使わなくても、機械語も知らせも 1 文字も違わない
  3. 何十回も開く源でも、読むのは 1 度
  4. 写しは毎回別の木で、行の位置も付いている(段は木を書き換え、節の id で表を引く)。読んだ時に知らせの出るファイルは覚えない
python test_read_once.py"""
import contextlib, io, os, shutil, sys, tempfile, types
import sign_asm as A, sign_interp as S
HERE = os.path.dirname(os.path.abspath(__file__)); bad = 0
def check(ok, what, more=""):
    global bad
    if not ok: bad += 1; print("NG   %s %s" % (what, more))
def reach(starts):
    """starts の関数から、名前をたどって届くモジュールの表の名前"""
    def codes(c):
        yield c
        for k in c.co_consts:
            if isinstance(k, types.CodeType): yield from codes(k)
    G, seen, todo, data = vars(S), set(), list(starts), set()
    while todo:
        n = todo.pop(); v = G.get(n)
        if n in seen: continue
        seen.add(n); fs = [v] if isinstance(v, types.FunctionType) else [getattr(f, "fget", None) or getattr(f, "__func__", f) for f in vars(v).values()] if isinstance(v, type) else []
        for m in {m for f in fs if isinstance(f, types.FunctionType) for c in codes(f.__code__) for m in c.co_names if m in G}:
            if isinstance(G[m], (types.FunctionType, type)): todo.append(m)
            elif not isinstance(G[m], types.ModuleType): data.add(m)
    return data
class Off(dict):
    """何も覚えない表"""
    def get(self, k, d=None): return None
    def __setitem__(self, k, v): pass
LIBS = {      # 取り込まれるファイル
    "lib.sn": "dbl : x ? x * 2\n\nk : 7\n", "pub.sn": "#dbl : x ? hid x + 1\n\nhid : x ? x * 2\n", "deep.sn": "std@~\n\nshow2 : n ? println (int_to_str (n * 2))\n",
    "flds.sn": "seq : 3\n\nw :\n\tseq : 5\n\tlit : 4\n\n", "tail.sn": "one : x ?\n\tx > 1 : 1\n\t2\ntwo : x ? x + 2\n", "odd.sn": "f1 : x ? x + nope\n\nf2 : x ? x 1\n"}
PROGS = {      # 源
    "出る": "std@~\n\nf : n ? int_to_str (n * 2)\nprintln (f 21)\nprintln_int 5\n", "出し直して出る": "std@~\n\nrv : [c ~s] ? (rv s~) c\nprintln (rv `abc`)\n",
    "断る": "std@~\n\njn : [x ~q] ?\n\t||q|| = 0 : x\n\tx `, ` (jn q~)\n\nprintln (jn 1 20 300)\n", "断る 2": "std@~\n\ndb : [c ~s] ? (db s~) c (db s~)\nprintln (db `abc`)\n",
    "自分の lib": "lib@~\n\ndbl k\n", "公開だけ": "pub@~\n\ndbl 5\n", "二段": "deep@~\n\nshow2 21\n", "二つ": "std@~\nlib@~\n\nprintln_int (dbl k)\n", "同じ物を 2 度": "lib@~\nlib@~\n\ndbl 4\n",
    "欄の名前": "flds@~\n\n(w ' seq) + seq\n", "空行が無い": "tail@~\n\none (two 1)\n", "無い名前": "odd@~\n\nf1 3\n", "重なる名前": "lib@~\n\ndbl : x ? x\n\ndbl 3\n", "無いファイル": "gone@~\n\n1 + 2\n",
    "開かずに断る": "lib@~\n\n(dbl 3) + + 4\n"}
def emit(name, flags):
    A.STRICT[0] = A.DVS_ASM[0] = S.STRICT_GATES = False; A.DUP_SAID.clear(); S.NOTE_SEEN.clear(); S.POS.clear(); S.WARNINGS.clear(); S.WARN_LINES.clear(); S.IMPORT_STACK.clear(); A._PRIV[0] = 0
    o, e = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = A.main([name] + flags)
    return rc, o.getvalue(), e.getvalue()
def main():
    own = {"POS", "POS_KEEP", "SRC_LINES", "PARSE_FILE", "IMPORT_STACK"}                 # 写しが自分で移す物(read_import)
    hit = reach(["parse_source", "vec_nodes"]) & (S._NOT_READING - own)
    check(not hit, "読み方の写しが数えない表に、ソースを読む関数から届く:", ", ".join(sorted(hit)))
    check(S._NOT_READING <= set(vars(S)), "無い名前がある:", ", ".join(sorted(S._NOT_READING - set(vars(S)))))
    old = os.getcwd(); tmp = tempfile.mkdtemp(); shutil.copy(os.path.join(HERE, "std.sn"), tmp); os.chdir(tmp); n = 0; memo, real = A.IMPORT_MEMO, S._parse_source
    try:
        for k, v in LIBS.items(): open(k, "w", encoding="utf-8").write(v)
        std = open("std.sn", encoding="utf-8").read(); count = [0, 0]
        def parse(src, defer=False): count[0] += src == std; return real(src, defer)
        def opened(full, shown, go=A.read_import): count[1] += full.endswith("std.sn"); return go(full, shown)
        for k, v in PROGS.items():
            open("t.sn", "w", encoding="utf-8").write(v)
            for fl in ([], ["--strict"]):
                A.IMPORT_MEMO = Off(); a = emit("t.sn", fl); A.IMPORT_MEMO = memo; count[:] = [0, 0]; S._parse_source, A.read_import, keep = parse, opened, A.read_import
                try: b = emit("t.sn", fl)
                finally: S._parse_source, A.read_import = real, keep
                n += 1; check(a == b, "覚えを使うと違う: %s %s" % (k, fl), "\n%r\n%r" % ((a[0], a[2][-300:]), (b[0], b[2][-300:])))
                check((b[0] == 0) == (not k.startswith(("断る", "無いファイル", "開かずに断る")) and not (fl and k == "空行が無い")), "出る・断るの見込みと違う: %s %s" % (k, fl), b[2][-300:])
                check(count[0] == (count[1] > 0), "std.sn を読んだ回数: %s %s" % (k, fl), "%d(開いた回数 %d)" % tuple(count))
                if k.startswith("断る"): check(count[1] >= 9, "出し直しで何度も開くはず: %s %s" % (k, fl), "%d" % count[1])
        full = os.path.abspath("std.sn"); memo.clear(); S.STRICT_GATES = True; (x, ux), (y, uy) = A.read_import(full, "std.sn"), A.read_import(full, "std.sn")
        def nodes(t):
            if isinstance(t, (tuple, list, dict)) and len(t):
                yield t
                for z in t.values() if isinstance(t, dict) else t: yield from nodes(z)
        xs, ys = list(nodes(x)), list(nodes(y)); at = lambda ns: [S.POS.get(id(z)) for z in ns]
        check(len(memo) == 1 and all(memo.values()), "std.sn を覚えていない"); check(x == y and ux == uy, "写しが元と違う"); check(not {id(z) for z in xs} & {id(z) for z in ys}, "写しが元と同じ節を持つ")
        check(at(xs) == at(ys) and sum(p is not None for p in at(ys)) > 1000, "行の位置が移っていない")
        S.BLANK_OK[0] = True; full = os.path.abspath("tail.sn"); said = []; S.BLANK_SAY[0] = set()      # 読んだ時に知らせの出るファイルは覚えない: 2 度目に読む時も、知らせは出る
        for _ in range(2):
            S.BLANK_SAY[0].clear(); S.WARNINGS.clear(); S.WARN_LINES.clear(); e = io.StringIO()
            with contextlib.redirect_stderr(e): A.read_import(full, "tail.sn")
            said.append((e.getvalue().count("definition-end-blank-line"), len(S.WARNINGS)))
        check(said == [(1, 1)] * 2, "知らせの出るファイルを覚えて、知らせが消えた", "%s" % said)
    finally: S.STRICT_GATES = False; A.IMPORT_MEMO = memo; os.chdir(old); shutil.rmtree(tmp)
    print("%d 本の出力を比べた" % n); print("違い %d 件" % bad if bad else "全部通った"); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
