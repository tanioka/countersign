#!/usr/bin/env python3
"""test_spread_fields.py — 撒く行のある構造体 `[p~ ⏎ x : x + 1]` の名前の読み。
【仕様】設計者の答え 2027-01-01(Discussion #313): 名前は順番でなくブロックで決まる。右辺で、これから定義する名前を使えば、古い定義を指す。上書きする欄の古い定義は、撒いた欄(core0.2 と同じ)。
【実装】名前だけの行 `x`(`x : x` の略)の右の x は、撒いた x でなく 1 つ外(問1 イの例 `update : [~this] bar ? [this~ ⏎ bar]` の読み)。撒く物が 2 つ以上なら、先に撒いた方の欄が残る。
インタープリタ(--check-int)とコンパイラを照らす。コンパイラは断ってよいが、違う値は出さない。使い方: python3 test_spread_fields.py"""
import contextlib, io, multiprocessing, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import sign_asm, emu_cpu
D = tempfile.mkdtemp(); P = "p : [\n\tx : 1\n\tz : 7\n]\nr : [x : 20]\n"
def q(rows, e, pre=""): return pre + P + "q : [\n" + "".join("\t%s\n" % r for r in rows.split(" / ")) + "]\n" + e
def up(rows, e): return P + "up : t x ? [\n" + "".join("\t%s\n" % r for r in rows.split(" / ")) + "]\n(up p 9) ' " + e
X = "x : 5\nw : 9\n"
# (源, 答え, コンパイラが断ってよいか)
CASES = [(q("p~ / x : x + 1", "q ' x"), "2"), (q("x : x + 1 / p~", "q ' x"), "2"), (q("p~ / x : x + 1", "q ' x", X), "2", 1), (q("p~ / x : x + 1", "p ' x"), "1"), (q("p~ / x : 3", "q ' x"), "3"), (q("p~ / y : 3", "q ' x"), "1"),
         (q("p~ / y : x + 1", "q ' y"), "2"), (q("p~ / y : x + 1", "q ' y", X), "2", 1), (q("p~ / y : x / x : x + 1", "q ' y"), "2"), (q("p~ / x : z", "q ' x"), "7"), (q("p~ / w : w + 1", "q ' w", X), "10", 1),
         (q("p~ / g : n ? n + x", "(q ' g) 1", X), "2", 1), (q("p~ / x : [x : x]", "(q ' x) ' x"), "1", 1), (q("p~ / r~ / x : x + 1", "q ' x"), "2"), (q("r~ / p~ / x : x + z", "q ' x"), "27"), (q("p~ / x / k : 3", "q ' x", X), "5", 1),
         (q("p~ / x : x + 1", "||q||"), "2"), (q("p~ / x : x + 1", "v : [\n\tq~\n\tx : x * 5\n]\nv ' x"), "10", 1), ("q : [\n\tp~\n\tx : x + 1\n]\np : [x : 1]\nq ' x", "2"), ("p : [x : 1]\nq : [\n\tp~\n\tx : x + 1\n]\nx : q ' x\nx", "2"),
         (up("t~ / x : x + 1", "x"), "2", 1), (up("t~ / y : x + 1", "y"), "2", 1), (up("t~ / x / k : 3", "x"), "9", 1), (up("t~ / k : 3", "z"), "7", 1), ("mk : a ? [x : a]\nq : [\n\t(mk 3)~\n\tx : x + 1\n]\nq ' x", "4", 1),
         ("x : 5\np : [x : 1]\ns : [\n\tx : [\n\t\tp~\n\t\tx : x + 1\n\t]\n]\n(s ' x) ' x", "2", 1),
         (q("p~ / x : [r~ ⏎ x : x + 1]".replace("[r~ ⏎ x : x + 1]", "[\n\t\tr~\n\t\tx : x + 1\n\t]"), "(q ' x) ' x"), "21", 1), ("p : [x : 1]\nr : p\nx : q ' x\nq : [\n\tr~\n\tx : x + 1\n]\nx", "2", 1),
         ("x : q ' y\nq : [\n\ta~\n\ty : x\n]\na : [\n\tb~\n\tk : 0\n]\nb : [\n\tc~\n\tk : 0\n]\nc : [\n\tp~\n\tk : 0\n]\np : [x : 1]\nx", "1", 1),
         # 撒く行の無い所: 裸の鍵と、内側の構造体の同じ名前の欄は、外の名前ではない
         ("s : [x : 5]\nx : s ' x\nx", "5"), ("s : [x : 5]\nx : (s ' x) + 1\nx", "6"), ("s : [x : 5]\nx : x @ s\nx", "5"), ("s : [x : 5]\nq : [\n\tx : s ' x\n\ty : x\n]\nq ' y", "5"), ("q : [\n\tq : 1\n\tx : q\n]\nq ' x", "1"),
         ("x : 5\ns : [\n\tx : [\n\t\tx : x + 1\n\t\ty : x\n\t]\n]\n(s ' x) ' y", "6"), ("x : 5\ns : [\n\tx : x + 1\n\ty : x\n]\ns ' y", "6"), ("x : 5\ns : [\n\ty : x\n\tx : 1\n]\ns ' y", "1")]
def run(k):
    f = os.path.join(D, "t%d.sn" % k); open(f, "w", encoding="utf-8").write(CASES[k][0] + "\n")
    i = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", f], capture_output=True, text=True).stdout.strip(); o, er = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(o), contextlib.redirect_stderr(er): rc = sign_asm.main([f, "--no-lint", "--target=linux"])
    return i, None if rc else emu_cpu.run_asm(o.getvalue(), linux=True)[1].strip(), er.getvalue()[-200:]
if __name__ == "__main__":
    bad = refused = 0
    with multiprocessing.get_context("fork").Pool(2, maxtasksperchild=1) as pool:      # 断った後の読みの設定が次へ残らないよう、1 本ずつ別の処理で
        for (src, w, *no), (i, m, er) in zip(CASES, pool.imap(run, range(len(CASES)), chunksize=1)):
            good = i == w and (m == w or m is None and bool(no)); bad += not good; refused += m is None; print("ok  " if good else "NG  ", repr(src[len(P):] if src.startswith(P) else src), "" if good else (w, i, m or er))
    print("断った形", refused); print("全部 ok" if not bad else "NG %d 件" % bad); sys.exit(1 if bad else 0)
