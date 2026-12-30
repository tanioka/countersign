#!/usr/bin/env python3
"""密に呼び合う関数(状態機械・字句の読みなど): 13 個の関数が、返す所で互いに呼び合う源を、コンパイラが短い時間で出し終わるか。
関数の答えの見立て(空になりうるか・長さ 1 の器か・大きさの上界)を、呼ぶ道ごとにたどると、道の数が階乗で増えて終わらない。着ける関数を 1 度ずつ見る。
答えも処理系と比べる(コンパイラが断るのと、長さが合わずに罠で止まるのは数えるだけ)。
使い方: python3 test_dense.py"""
import signal, sys, time
import test_slots as T
N, LIMIT = 13, 30
LAST = ["x", "x (x + 1)", "x , 3", "[* 2,] x", "[> 3,] x", "f x"]      # それぞれの関数の、最後の枝の値
USE = ["1 (s0 x) 5", "||s0 x||", "[+ 1] (s0 x)", "[* 2,] (s0 x) 3", "g (s0 x)", "add (s0 x) 5", "1 (g (s0 x)) 9", "(s0 x) < 5", "((s0 x) | 7) & 1", "(s0 x) , 7", "((s0 x) ' 0) + 1", "[+] (s0 x) 3", "((s0 x) + 1) | 7"]
CHOICE = [("(x > 5) & (x , 3)", "1 (((x > 2) & (s0 x)) | (7 8)) 9"), ("((x > 5) & (x , 3)) | x", "((s0 x) & (7 8)) | 9"), ("(x > 5) & `ab`", "((s0 x) + 1) | (7 8)"), ("((x > 5) & `ab`) | `c`", "((s0 x) & (7 8)) | 9"), ("x", "((x > 2) & (s0 x)) | (7 8)")]      # 条件で器や文字列を選ぶ形
def dense(last, use, n=N):
    return "".join("s%d : x ?\n%s\t%s\n\n" % (i, "".join("\tx = %d : s%d (x - 1)\n" % (j + 1, j) for j in range(n) if j != i), last) for i in range(n)) \
        + "f : v ? v > 5 & v\ng : v ? v + 1\nadd : a b ? a * 10 + b\nu : x ? %s\nu 5\n" % use
# 流れの書き直しが終わらなかった形: 要素が 2 つある器 `(tw z)` を、既定値の口・括りの口のある関数に渡し、後ろに流れを撒く(書き直しても、同じ関数が開いたまま残りうる)
HB = "0x10000 # 3\ntl : [a ~q] ? q\ntw : n ? n (n + 1)\nca : a [~q] ? a + ||q||\nkd :\n\t\ta\n\t\tb : 6\n\t? a > b & a\n\n"
ENDLESS = [HB + b for b in ("p : z [~r] ? (kd (tw z)) (tl r)~\np 3 8 9\n", "p : [z ~r] ? (ca (tw z)) r~\np (@0x10000) 5 7\n", "p : [z ~r] ? (ca (tw z)) (tl r)~\np 3\n", "p : [z ~r] ? (kd (tw z)) (r 5)~ (z 9)~ (ca r r)~\np 3 8\n")]
class Late(BaseException): pass
def late(*_): raise Late()
def main():
    bad = no = 0
    if hasattr(signal, "SIGALRM"): signal.signal(signal.SIGALRM, late)
    cases = [(last, use) for last in LAST for use in USE] + CHOICE + [(None, src) for src in ENDLESS]
    for last, use in cases:
        src = use if last is None else dense(last, use); w = T.interp(src); t = time.time()
        if hasattr(signal, "alarm"): signal.alarm(LIMIT if last else 5)
        try: c = T.comp(src)
        except Late: c = None
        finally:
            if hasattr(signal, "alarm"): signal.alarm(0)
        if c is None: bad += 1; print("NG   最後の枝 %s、使い方 %s: %d 秒で終わらない" % (last, use, LIMIT if last else 5))
        elif c.startswith("断り") or c == "罠": no += 1
        elif T.norm(c) != T.norm(w): bad += 1; print("NG   最後の枝 %s、使い方 %s: 処理系 %s / コンパイラ %s" % (last, use, w, c))
    print("%d 件(出せない %d)" % (len(cases), no)); print("全部 ok" if not bad else "%d 件 NG" % bad); return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
