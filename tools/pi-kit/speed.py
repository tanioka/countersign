#!/usr/bin/env python3
"""速さの比べ(sh run.sh speed)。同じプログラムを 3 通りに組んだ物を、順番に 5 周走らせる。
  今     : 既定のまま
  検査残し: --no-range(溢れないと分かる計算でも、溢れの検査を残す。2026-12-20 より前に近い)
  最適化無: --no-opt(命令列の最適化を全部切る)
周ごとに 3 通りを続けて走らせるので、温度や周波数の変化は 3 通りに同じようにかかる。時間は起動も含む 1 本ぶん(秒)。
並列の比べ(sh run.sh par)は、直列・--par=2・--par=4・--par=4 --par-spec・--par=4 --par-light=0。
割り算の比べ(sh run.sh div)は、字面で割る所を sdiv(--no-rangediv)・掛け算とずらし(--divconst)・今(既定。割られる数の範囲が分かる時だけ、短い掛け算 1 つ。2026-12-31 から)にした 3 通り。
最小値の比べ(sh run.sh intmin)は、--no-intmin(前の既定)と既定(Int の最小値を値の語と印の対で運ぶ。2026-12-29 から)の 2 通り。8 つのプログラム。
  div10  桁の和(10 で割る商と余り。割られる数は 0 以上)        div7    7 で割る商と -3 で割る余り(負の数も)
  mod    1000000007 で割る余り(掛ける数が 2^63 以上の並び)      time60  3600 と 60 で割る(時・分・秒)
掛け算の比べ(sh run.sh mul)は、短い掛け算なし(--no-mul32)・2 乗と余りなどだけ(--mul32=1)・今(既定。小さい字面との積も)の 3 通り。wide2 は、字面でない数との積で、値がいつも 32 ビットを超えるので、損だけをする形。
  lcg    48271 を掛けて 2147483647 で割った余り                wide   10^13 くらいの数の 3 倍と 2 倍(字面)
  wide2  同じ数の、字面でない 2〜3 倍と 1〜2 倍
呼び出しの比べ(sh run.sh call)は、今(既定。すぐ返る呼びを、枠を作る前に返す)と、そうしない版(--no-early)。
  tree   二分木の形の呼び(半分がすぐ返る)                     deep   500 段の再帰(すぐ返るのは最後の 1 回だけ。得がほとんど無い形)
並ぶ位置の比べ(sh run.sh align)は、fib・deep・tree の関数を 0・4・8・12 バイトずらした物(layout.py)。命令は同じで、位置だけが違う。
確かめを飛ばす段の比べ(sh run.sh thread)は、同じ測り方で、どちらもなし・小さい字面との短い掛け算・`!_` かの確かめを飛ばす段・両方(今の既定)を、3 つのプログラムで比べる。
輪の頭の位置の比べ(sh run.sh loop)は、輪の頭を 64 バイトの境目から 0〜56 バイトの所に置いた物を並べる。命令は同じ。
割り算の幅の比べ(sh run.sh sdiv)は、割り算の命令 1 つの待ち時間(sdiv x と sdiv w。divlat.py)と、素数の割り算を手で sdiv w に替えた物。コンパイラにはまだ入れていない。
使い方: python3 speed.py [par|div|intmin|mul|sdiv|call|copies|trace|align|thread|loop] [周の数 5] [走らせる前に置く命令(qemu-aarch64 など)]"""
import os, statistics, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); PAR = "par" in sys.argv[1:2]; DIV = "div" in sys.argv[1:2]; IMIN = "intmin" in sys.argv[1:2]; MUL = "mul" in sys.argv[1:2]; SDIV = "sdiv" in sys.argv[1:2]; CALL = "call" in sys.argv[1:2]; COPY = "copies" in sys.argv[1:2]; TRC = "trace" in sys.argv[1:2]; THR = "thread" in sys.argv[1:2]; LOOP = "loop" in sys.argv[1:2]; ALIGN = THR or LOOP or "align" in sys.argv[1:2]; ARGS = sys.argv[2:] if PAR or DIV or IMIN or MUL or SDIV or CALL or COPY or TRC or ALIGN else sys.argv[1:]
RUN = ARGS[1:]; N = int(ARGS[0]) if ARGS else 5
WANT = {"fib": "14930352", "count": "300000000", "primes": "78498", "collatz": "524"}
KIND = [("今", ""), ("検査残し", "_norange"), ("最適化無", "_noopt")]
if PAR:                       # 並列の比べ(sh run.sh par): スレッドの数、投機、軽さの判定を切った時
    WANT = {"fib": "14930352", "pick": "3524578\n5702887"}
    KIND = [("直列", ""), ("2本", "_par2"), ("4本", "_par4"), ("4本+投機", "_spec4"), ("4本・軽さ見ず", "_light0")]
if DIV:                       # 割り算の比べ(sh run.sh div): sdiv・掛け算とずらし・今(範囲の掛け算)。答えは Python で求めた値
    WANT = {"div10": "84000003", "div7": "35714292142857", "mod": "146685056", "time60": "56725534548"}
    KIND = [("sdiv", "_sdiv"), ("掛け算とずらし", "_dc"), ("今", "")]
if IMIN:                      # 最小値の比べ(sh run.sh intmin): --no-intmin(前の既定)と既定
    WANT = {"fib": "14930352", "count": "300000000", "primes": "78498", "collatz": "524", "div10": "84000003", "div7": "35714292142857", "mod": "146685056", "time60": "56725534548"}
    KIND = [("--no-intmin", "_nointmin"), ("既定", "")]
if MUL:                       # 掛け算の比べ(sh run.sh mul): --no-mul32・--mul32=1・今
    WANT = {"primes": "78498", "collatz": "524", "lcg": "1141913883", "wide": "10000060000000", "wide2": "10000060000000"}
    KIND = [("短い掛け算なし", "_nomul"), ("2 乗だけ", "_sq"), ("今", "")]
if TRC:                       # 溢れない道を、溢れた道と分ける段の比べ(sh run.sh trace)。collatz・fib は、この段で命令が変わらない物(ゆれの目安)
    KIND = [("道を分けない", "_notrace"), ("今", "")]; WANT = {"wide": "10000060000000", "wide2": "10000060000000", "poly": "300000001", "collatz": "524", "fib": "14930352"}
if COPY:                      # レジスタの写しを減らす段の比べ(sh run.sh copies)
    KIND = [("写しを残す", "_nocopies"), ("今", "")]; WANT = {"collatz": "524", "wide": "10000060000000", "wide2": "10000060000000", "lcg": "1141913883", "primes": "78498", "fib": "14930352", "tree": "419430400", "deep": "50000000", "mod": "146685056", "time60": "56725534548"}
if CALL:                      # 呼び出しの比べ(sh run.sh call)
    WANT = {"fib": "14930352", "tree": "419430400", "deep": "50000000"}
    KIND = [("今", ""), ("枠の後で返る", "_noearly")]
if ALIGN: WANT = {}           # 並ぶ位置の比べ(sh run.sh align): 下で別に測る
if SDIV:                      # 割り算の幅の比べ(sh run.sh sdiv)
    WANT = {"primes": "78498"}
    KIND = [("sdiv w(手で替えた)", "_divw"), ("今(sdiv x)", "")]
def state():
    o = []
    for c in (["vcgencmd", "get_throttled"], ["vcgencmd", "measure_temp"], ["vcgencmd", "measure_clock", "arm"]):
        try: o.append(subprocess.run(c, capture_output=True, text=True, timeout=5).stdout.strip())
        except (OSError, subprocess.TimeoutExpired): pass
    return "  ".join(x for x in o if x) or "(vcgencmd なし)"
def model():
    try: return open("/proc/device-tree/model").read().strip("\0\n")
    except OSError: return os.uname().machine
for f in os.listdir(os.path.join(HERE, "bin")):      # Windows などから写すと、実行の許可が落ちる(run.sh を通さずに走らせた時のため)
    p = os.path.join(HERE, "bin", f)
    if not os.access(p, os.X_OK): os.chmod(p, 0o755)
bad = 0
print("機種: %s" % model()); print("始め: " + state(), flush=True)
for p, want in WANT.items():
    T = {s: [] for _, s in KIND}
    for _ in range(N):
        for _, s in KIND:
            b_ = "speed_" + p + s
            t = time.perf_counter(); r = subprocess.run(RUN + [os.path.join(HERE, "bin", b_)], stdin=subprocess.DEVNULL, capture_output=True, text=True); T[s].append(time.perf_counter() - t)
            if r.stdout.strip() != want or r.returncode: bad += 1; print("DIFF  speed_%s%s rc=%d %r(正しくは %s) %s" % (p, s, r.returncode, r.stdout[:80], want, r.stderr[:200]))
    base = statistics.median(T[""])
    print("%-8s" % p + "  ".join("%s 中央 %.3f 最速 %.3f 最遅 %.3f(%.2f 倍)" % (n, statistics.median(T[s]), min(T[s]), max(T[s]), statistics.median(T[s]) / base) for n, s in KIND), flush=True)
if ALIGN:
    import layout
    ans = {"fib": "14930352", "deep": "50000000", "tree": "419430400", "collatz": "524", "wide": "10000060000000", "wide2": "10000060000000"}
    ans.update(primes="78498", count="300000000", mod="146685056"); SH = layout.HEADS if LOOP else layout.SHIFTS
    LAB = {"t0": "どちらもなし ", "tm": "字面の掛け算", "tt": "確かめを飛ばす", "tb": "両方(今)    "} if THR else {"l": "今"} if LOOP else {"now": "早く返らない", "old": "早く返る・前の検査", "new": "早く返る・短い検査"}
    for p, _ in layout.TPROGS if THR else layout.LPROGS if LOOP else layout.PROGS:
        T = {(v, s): [] for v in LAB for s in SH}
        for _ in range(N):
            for v, s in T:
                t = time.perf_counter(); r = subprocess.run(RUN + [os.path.join(HERE, "bin", layout.name(p, v, s))], stdin=subprocess.DEVNULL, capture_output=True, text=True); T[v, s].append(time.perf_counter() - t)
                if r.stdout.strip() != ans[p] or r.returncode: bad += 1; print("DIFF  %s rc=%d %r" % (layout.name(p, v, s), r.returncode, r.stdout[:80]))
        print("%-7s ずらし  %s     平均   (中央、秒)" % (p, "  ".join("%5d" % s for s in SH))); base = None
        for v, n in LAB.items():
            m = [statistics.median(T[v, s]) for s in SH]; a = statistics.mean(m); base = base or a
            print("  %s  %s    %.3f(%+.1f%%)" % (n, "  ".join("%.3f" % x for x in m), a, 100 * a / base - 100), flush=True)
if SDIV:
    import divlat
    T = {j: [] for j in divlat.jobs()}
    for _ in range(N):
        for i, k in T:
            t = time.perf_counter(); r = subprocess.run(RUN + [os.path.join(HERE, "bin", divlat.name(i, k))]); T[i, k].append(time.perf_counter() - t)
            if r.returncode: bad += 1; print("DIFF  %s: 商が違う" % divlat.name(i, k))
    m = {j: statistics.median(v) for j, v in T.items()}; b0 = m[0, "none"]
    print("割り算 1 つの待ち時間(サイクル。物差しの輪 %.3f 秒)" % b0)
    for i, (n, x, y) in enumerate(divlat.CASES): print("  %s(%d ÷ %d): sdiv x %.1f  sdiv w %.1f" % (n, x, y, divlat.cycles(m[i, "x"], b0), divlat.cycles(m[i, "w"], b0)))
print("終り: " + state()); print("答えは全部正しい" if not bad else "違う答え %d 件" % bad); sys.exit(1 if bad else 0)
