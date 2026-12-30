#!/usr/bin/env python3
"""test_named_value.py — 上の行で名前を付けた値を、下の関数で使う形の試験。
1. 引く枝: `ks : 3 4 5` の下の `x > 2 : ks ' 1`。読む段の門(G22: `!_` と分かる枝)は、関数の行で見る。処理系では、その時までに上の行の値の定義が済んでいる(D1)。
   コンパイラの前の読む段は行を走らせないので、前は `ks` を定義の無い名前と同じに見て、`ks ' 1` を「`!_` と分かる値」と断っていた。書いてあるだけで分かる値は束ね、分からない値(関数の答えなど)は門が見ない。
   値の書き方 × 引き方 × 枝の値か条件 × 定義が上か下、の表で、処理系が答える源を門が断らず、答えも同じ事。処理系が断る源は、値が分かるなら同じ門で断る事
2. 関数の値: `ks : f`・`ks : $f`・`ks : [+ 1]`・`ks : add 3` の `$ks` は、関数の番地(`$f`・`$[+ 1]`・`$(add 3)`)。前は `!_` にしていた(`@$ks 3` が 4 でなく 3)
python test_named_value.py"""
import collections, contextlib, io, itertools, os, sys, tempfile
import sign_interp as S, test_flow_items as F, test_slots as T
bad = 0
DEFS = {"字面の並び": "ks : 3 4 5", "字面 1 つ": "ks : 7", "文字列": "ks : `abc`", "読む並び": "ks : (@0x10000) 4 5", "計算の並び": "ks : (1 + 2) 4 5", "範囲": "ks : [1 ~ 4]", "入れ子": "ks : [[1 2] [3 4]]", "構造体": "ks : {a : 1 ; b : 2}",
        "負": "ks : -1 -2 -3", "Float": "ks : 1.5 2.5 3.5", "別名": "k0 : 3 4 5\nks : k0", "関数の答え": "tw : n ? n (n + 1) 9\nks : tw 3", "比べ": "ks : (@0x10000) > 5", "字面の比べ": "ks : 3 < 2", "読む範囲": "ks : [1 ~ (@0x10000)]", "読む計算": "ks : ((@0x10000) - 1) 4", "2 度": "ks : 1 2\nks : 3 4 5", "空": "ks : 5 / 0", "空の器": "ks : []", "恒等射": "ks : _", "点なし": "ks : [+ 1]", "番地": "f : n ? n + 1\nks : $f", "部分適用": "ad : a b ? a + b\nks : ad 3", "無し": ""}
LOOK = ["ks ' 1", "ks ' 0", "ks ' 9", "ks ' -1", "ks ' 1~", "ks ' b", "ks ' z", "(ks ' 1) + 1", "(ks ' 0) == 3", "(ks ' 0) == 1", "$ks", "ks", "||ks||", "ks ' 1 ' 0", "ks ' x"]
BODY = {"値": "p : x ?\n\tx > 2 : %s\n\t7\n", "条件": "p : x ?\n\t%s : 5\n\t7\n"}
P = os.path.join(tempfile.mkdtemp(), "s.sn")
def gate(s):
    """コンパイラの前の読む段が断るか"""
    open(P, "w", encoding="utf-8").write(s)
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): return not S.strict_read(s, P)[0]
FNS = {"点なし": "ks : [+ 1]", "番地": "f : n ? n + 1\nks : $f", "番地の番地": "f : n ? n + 1\nk0 : $f\nks : $k0", "部分適用": "ad : a b ? a + b\nks : ad 1", "別名": "f : n ? n + 1\nks : f", "別名の別名": "f : n ? n + 1\nk0 : f\nks : k0", "関数": "ks : n ? n + 1"}
USE = ["ap $ks 3", "ap $ks A", "p : x ? ap $ks x\np A", "p : x ? 1 (ap $ks x)\np A", "p : x ? (ap $ks x) + 1\np A", "p : x ? (@($ks)) x\np A", "p : x ? @$ks x\np A", "(@$ks) 3", "($ks) & 5 | 7", "p : x ?\n\t(x > 2) & ($ks) : 5\n\t7\n\np A", "ln $ks", "||$ks||",
       "p : x ? $ks\n(@(p 1)) 3", "t : $ks\n(@t) 3", "m : {a : $ks}\n(@(m ' a)) 3", "p : x ? mp $ks x 4\np A", "p : ks ? ||$ks||\np A"]
def fns():
    """関数の値に付けた名前の番地"""
    global bad
    c = collections.Counter()
    for (dn, d), u in itertools.product(FNS.items(), USE):
        s = ("0x10000 # 3\nap : g x ? @g x\nln : [~v] ? ||v||\nmp : g [a ~q] ? (@g a) (mp g q~)~\n%s\n%s\n" % (d, u)).replace("A", "(@0x10000)")
        w, g = F.run(T.interp, s), F.run(T.comp, s); k = "処理系が断る" if w.startswith("断り") else "まだ出せない形" if g.startswith("断り") else "同じ" if T.norm(w) == T.norm(g) else "違い"; c[k] += 1
        if k == "違い": bad += 1; print("NG   処理系 %s / コンパイラ %s\n%s" % (w, g, s))
    print("関数の値の名前: %s" % dict(c))
    if c["まだ出せない形"] > CAP: bad += 1; print("NG   出せない形が %d 件(上限 %d)" % (c["まだ出せない形"], CAP))
CAP = 40
def main():
    global bad
    fns(); c = collections.Counter()
    for (dn, d), l, (bn, b), low in itertools.product(DEFS.items(), LOOK, BODY.items(), (False, True)):
        d_ = d + "\n" if d else ""; s = "0x10000 # 3\n" + ("" if low else d_) + b % l + "\n" + (d_ if low else "") + "p (@0x10000)\n"
        w, no = F.run(T.interp, s), gate(s); deny = w.startswith("断り"); unsure = dn in ("関数の答え", "比べ", "読む範囲", "読む計算", "2 度", "部分適用") and not low      # 走らせないと分からない値
        k = "門が断る" if no else "通る"; c["処理系が" + ("断る" if deny else "答える"), k] += 1
        if no and not deny: bad += 1; print("NG   処理系は %s と答えるのに、門が断る\n%s" % (w, s))
        if deny and not no and not unsure: bad += 1; print("NG   処理系が断るのに、門が通す\n%s" % s)
        if no: continue
        try: g = F.run(T.comp, s)
        except RuntimeError: c["エミュレータが走らせない(Float)"] += 1; continue
        if not deny and not g.startswith("断り") and T.norm(w) != T.norm(g): bad += 1; print("NG   処理系 %s / コンパイラ %s\n%s" % (w, g, s))
        if not deny and g.startswith("断り"): c["まだ出せない形"] += 1
    print(", ".join("%s: %d" % ("・".join(k) if isinstance(k, tuple) else k, n) for k, n in sorted(c.items(), key=str)))
    print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
