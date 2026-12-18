"""Raspberry Pi 実機の確認キット(実機の上で合否まで出す)。
  python3 pi_kit.py DIR    DIR に cases/NAME.s・cases/NAME.want・cases/NAME.sn・bench/*.s・run.sh を作る
実機では `sh run.sh` だけ。as・ld(無ければ gcc)で組み、標準出力と標準エラーと終了コードを NAME.want と比べ、result.txt にまとめる。
  cut-*   深さの打ち切り(value_spec V9〜V11。行の頭へ戻る道・次の行・打ち切られた定義・行番号)
  work-*  計算の量の打ち切り(--work-limit)
  norm-*  関数・恒等射・`!_` の混じる式(sign_norm.py。期待は評価器の答え)
  par-*   --par の深さの打ち切り(本物のスレッドの順は毎回違うので、1 本を 20 回ずつ)
  bare-*  --target=bare の深さの打ち切り(小さな起動部 BARE_START が `_stack_limit` を出し、x0・x1・打ち切った行の数を 16 進で出す)
  misc-*  前からの固定の形(test_asm_strict.py)
  bench   --work-limit を付ける前と後の時間
cut-*・work-* の期待は手で書いた答えで、疑似機械の出力から写した物ではない(知らせは種類・行番号・回数まで見る)。"""
import sys, os, io, json, contextlib
sys.setrecursionlimit(30000)
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import sign_asm, sign_interp as S

def compile_(src, path, *opt):
    """実コマンドと同じ入口で .s を作る。断れば False"""
    open(path + ".sn", "w", encoding="utf-8", newline="\n").write(src)
    with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
        rc = sign_asm.main([path + ".sn", "--target=linux", "-o", path + ".s", *opt])
    sign_asm.STRICT[0] = False
    if rc:
        for e in (".sn", ".s"):
            if os.path.exists(path + e): os.remove(path + e)
    return not rc

# 深さ: 1 段 48 バイトほどなので、限界(64 MiB)を必ず超える段数にする
N = 9000000
DEEP = "s : n ?\n\tn = 0 : 0\n\tn + (s (n - 1))\n\n"                                 # 再帰の呼びは 3 行目。5 行目から
MK = "mk : n ?\n\tn < 1 : `a`\n\t`b` (mk (n - 1))\n\n"
UP = "up : n ?\n\tn < 1 : 0 0\n\t(up (n - 1))~ n\n\n"
EV = "ev : n ?\n\tn = 0 : 0\n\t1 + (od (n - 1))\n\nod : n ?\n\tn = 0 : 0\n\t1 + (ev (n - 1))\n\n"
D, W = "resource-depth", "resource-work"
CUT = [  # (名前, 源, 最後の行の答え, [(知らせの種類, 行)])
    ("plain", DEEP + "s %d\n" % N, "__", [(D, 5)]), ("shallow", DEEP + "s 1000\n", "500500", []), ("or", DEEP + "(s %d) | 0\n" % N, "__", [(D, 5)]),
    ("comma", DEEP + "(s %d) , 1\n" % N, "__", [(D, 5)]), ("skip", DEEP + "5 | (s %d)\n" % N, "5", []),
    ("next", DEEP + "s %d\ns 4\n" % N, "10", [(D, 5)]), ("twice", DEEP + "s %d\ns %d\ns 4\n" % (N, N), "10", [(D, 5), (D, 6)]),
    ("many", DEEP + ("s %d\n" % N) * 20 + "s 100\n", "5050", [(D, 5 + i) for i in range(20)]),
    ("def", DEEP + "v : s %d\nv | 3\n" % N, "__", [(D, 5), (D, 6)]), ("defskip", DEEP + "v : s %d\n5 | v\n" % N, "5", [(D, 5)]),
    ("deffn", DEEP + "v : s %d\nf : x ? x + v\nf 3\n" % N, "__", [(D, 5), (D, 7)]), ("defdef", DEEP + "v : s %d\nw : v + 1\nw | 3\n" % N, "__", [(D, 5), (D, 6), (D, 7)]),
    ("str", MK + "mk %d\n" % N, "__", [(D, 5)]), ("strok", MK + "mk 3\n", "`bbba`", []), ("list", UP + "||(up %d)||\nup 3\n" % N, "[0, 0, 1, 2, 3]", [(D, 5)]),
    ("mutual", EV + "ev %d\nev 10\n" % N, "10", [(D, 9)]), ("tail", "c : n ?\n\tn = 0 : 7\n\tc (n - 1)\n\nc 50000000\n", "7", [])]
WP = "up : x ?\n\tup (x + 1)\n\ncnt : n ?\n\tn = 0 : 0\n\tcnt (n - 1)\n\nsm : n ?\n\tn < 1 : 0\n\tn + (sm (n - 1))\n\n"      # 12 行目から
WORK = [("loop", "up 0\n", "__", [(W, 12)]), ("or", "(up 0) | 3\n", "__", [(W, 12)]), ("skip", "3 | (up 0)\n", "3", []), ("next", "up 0\ncnt 5\n", "0", [(W, 12)]),
        ("under", "cnt 99000\n", "0", []), ("over", "cnt 101000\n", "__", [(W, 12)]), ("reset", "v : cnt 70000\nv + (cnt 70000)\n", "0", []), ("sum", "(cnt 70000) + (cnt 70000)\n", "__", [(W, 12)]),
        ("rec", "sm 101000\n", "__", [(W, 12)]), ("def", "v : up 0\nv | 3\n", "__", [(W, 12), (W, 13)]), ("defskip", "v : up 0\n5 | v\n", "5", [(W, 12)])]

F = "fib : n ?\n\tn < 2 : n\n\t(fib (n - 1)) + (fib (n - 2))\n\n"
PARC = [("left", DEEP + "(s %d) + (s 10)\n(s 4) + (s 5)\n" % N, "25", 1), ("right", DEEP + "(s 10) + (s %d)\n(s 4) + (s 5)\n" % N, "25", 1), ("both", DEEP + "(s %d) + (s %d)\n" % (N, N), "__", 1),
        ("many", DEEP + F + ("(s %d) + (fib 20) + (s %d) + (fib 22)\n(fib 24) + (fib 25)\n" % (N, N)) * 10, "121393", 10), ("defs", DEEP + "a : s %d\nb : s 300\nc : s %d\nb\n" % (N, N), "45150", 2), ("heavy", DEEP + F + "(fib 27) + (s %d)\nfib 20\n" % N, "6765", 1)]
BARE = [("shallow", DEEP + "s 100\n", 5050, 0, 0), ("deep", DEEP + "s %d\n" % N, 1 << 63, 0, 1), ("next", DEEP + ("s %d\n" % N) * 2 + "s 4\n", 10, 0, 2), ("or", DEEP + "(s %d) | 3\n" % N, 1 << 63, 0, 1), ("def", DEEP + "v : s %d\nv | 3\n" % N, 1 << 63, 0, 2), ("str", MK + "mk %d\n" % N, 0, 0, 1)]
BARE_START = """
\t.text
\t.global _start
_start:
\tldr x9, =stk_top
\tmov sp, x9
\tbl _.main
\tmov x21, x0
\tmov x22, x1
\tldr x9, =stk_top
\tmov x10, sp
\tcmp x10, x9
\tb.ne 9f
\tmov x0, x21
\tbl hex
\tmov x0, x22
\tbl hex
\t.weak _sign_cut
\tldr x9, =_sign_cut
\tcbz x9, 1f
\tldr x9, [x9]
1:\tmov x0, x9
\tbl hex
\tmov x0, #0
8:\tmov x8, #93
\tsvc #0
9:\tmov x0, #9
\tb 8b
hex:\tsub sp, sp, #32
\tmov x3, #60
\tmov x4, sp
1:\tlsr x5, x0, x3
\tand x5, x5, #15
\tcmp x5, #10
\tadd x6, x5, #48
\tadd x7, x5, #87
\tcsel x6, x6, x7, lo
\tstrb w6, [x4], #1
\tsubs x3, x3, #4
\tb.pl 1b
\tmov w6, #10
\tstrb w6, [x4]
\tmov x0, #1
\tmov x1, sp
\tmov x2, #17
\tmov x8, #64
\tsvc #0
\tadd sp, sp, #32
\tret
\t.section .bss
\t.balign 4096
\t.global _stack_limit
_stack_limit:
\t.skip 1048576
stk_top:
\t.skip 64
"""

def want_lines(last, notes): return ["%s %d" % n for n in notes] + [last, "exit=0"]

def make(d):
    c, b = os.path.join(d, "cases"), os.path.join(d, "bench"); os.makedirs(c, exist_ok=True); os.makedirs(b, exist_ok=True); made = {}
    def put(name, src, want, *opt):
        p = os.path.join(c, name)
        if not compile_(src, p, *opt): return False
        open(p + ".want", "w", encoding="utf-8", newline="\n").write("\n".join(want) + "\n"); made[name.split("-")[0]] = made.get(name.split("-")[0], 0) + 1; return True
    for nm, src, last, notes in CUT:
        for tag, opt in (("a", ["--strict", "--no-sir"]), ("b", ["--strict"]), ("c", [])):
            if tag == "b" and nm in ("next", "twice", "many", "list", "mutual"): continue      # SIR の道は、答えを使わない途中の行を走らせない(知らせが出ない)
            if not put("cut-%s-%s" % (nm, tag), src, want_lines(last, notes), *opt): print("出せない: cut", nm, opt)
    for nm, src, last, notes in WORK:
        for tag, opt in (("a", ["--strict", "--no-sir"]), ("c", [])):
            if not put("work-%s-%s" % (nm, tag), WP + src, want_lines(last, notes), "--work-limit=100000", *opt): print("出せない: work", nm, opt)
    for nm, src, last, told in PARC:                          # どのスレッドで尽きるかで「入れなかった所」は変わるので、知らせは回数だけ見る
        for tag, opt in (("2", ["--par=2"]), ("4", ["--par=4"]), ("4s", ["--par=4", "--par-spec"])):
            if not put("par-%s-%s" % (nm, tag), src, ["cut=%d" % told, last, "exit=0"], "--strict", "--no-sir", *opt): print("出せない: par", nm, opt)
    sign_asm.PAR[0] = None; sign_asm.WORK_LIMIT[0] = None
    for nm, src, x0, x1, told in BARE:
        p = os.path.join(c, "bare-" + nm); open(p + ".sn", "w", encoding="utf-8", newline="\n").write(src)
        open(p + ".s", "w", encoding="utf-8", newline="\n").write(sign_asm.generate(S.parse_source(src), "bare") + BARE_START)
        open(p + ".want", "w", newline="\n").write("%016x\n%016x\n%016x\nexit=0\n" % (x0, x1, told)); made["bare"] = made.get("bare", 0) + 1
    k = 0; J = json.load(open(os.path.join(here, "norm_cases.json"), encoding="utf-8"))
    for i, (p, w) in enumerate(J["cases"]):
        if k >= 300: break
        if put("norm-%04d" % i, J["pre"] + p + "\n", [w.replace("!_", "__"), "exit=0"], "--strict", "--no-sir"): k += 1
    import pi_check
    for nm, t in pi_check.load_fixed_cases():
        if "0x" in t: continue                                    # 決まった番地のメモリは、Linux のプロセスでは使えない
        S.STRICT_GATES = True; S.MEMORY.clear(); S.WARNINGS.clear()
        try:
            with contextlib.redirect_stdout(io.StringIO()): w = S.show(S.run(t)[-1])
        except (S.SignError, SyntaxError, IndexError): continue
        finally: S.STRICT_GATES = False
        put("misc-" + nm, t, [w.replace("!_", "__"), "exit=0"], "--strict", "--no-sir")
    BENCH = [("cnt", "cnt : n ?\n\tn = 0 : 0\n\tcnt (n - 1)\n\ncnt 300000000\n"), ("fib", "fib : n ?\n\tn < 2 : n\n\t(fib (n - 1)) + (fib (n - 2))\n\nfib 36\n")]
    for nm, src in BENCH:
        compile_(src, os.path.join(b, nm + "-0off"), "--strict", "--no-sir"); compile_(src, os.path.join(b, nm + "-1on"), "--strict", "--no-sir", "--work-limit=1000000000")
    for n_ in ("0", "1"):                                        # --par の入口の検査の有り無し
        sign_asm.DEPTH_CHECK[0] = n_ == "1"; compile_(BENCH[1][1].replace("fib 36", "(fib 36) + (fib 36)"), os.path.join(b, "par4fib-%s%s" % (n_, ("nocheck", "check")[int(n_)])), "--strict", "--no-sir", "--par=4")
    sign_asm.DEPTH_CHECK[0] = True
    open(os.path.join(d, "run.sh"), "w", newline="\n").write(RUN_SH)
    print(made)

RUN_SH = r'''#!/bin/sh
# Raspberry Pi(64 ビットの OS)で: sh run.sh   → 最後に合否と時間を出す(result.txt にも残す)
cd "$(dirname "$0")" || exit 1
if [ "$(uname -m)" != aarch64 ] && [ -z "$RUN" ]; then echo "64 ビットの OS(aarch64)が要ります: $(uname -m)"; exit 2; fi
AS=${AS:-as}; LD=${LD:-ld}
if command -v "$AS" >/dev/null 2>&1 && command -v "$LD" >/dev/null 2>&1; then MODE=as
elif command -v gcc >/dev/null 2>&1; then MODE=gcc
else echo "as・ld か gcc が要ります: sudo apt install binutils"; exit 2; fi
mkdir -p build out; : > ng.txt
link() { if [ $MODE = as ]; then "$AS" -o "build/$2.o" "$1" 2>"build/$2.err" && "$LD" -o "build/$2" "build/$2.o" 2>>"build/$2.err"; else gcc -nostdlib -static -o "build/$2" "$1" 2>"build/$2.err"; fi; }
for g in cut work par bare norm misc; do
  ok=0; ng=0
  for s in cases/$g-*.s; do
    b=$(basename "$s" .s)
    if link "$s" "$b"; then
      timeout 60 $RUN "./build/$b" > "out/$b.raw" 2>&1; rc=$?
      # 知らせは「種類 行番号」に縮める。ほかの行はそのまま
      sed -E 's/^information (resource-[a-z]+): .*the running row \(line ([0-9]+)\).*$/\1 \2/' "out/$b.raw" > "out/$b.got"; echo "exit=$rc" >> "out/$b.got"
      if [ $g = par ]; then
        i=0; while [ $i -lt 20 ]; do
          timeout 60 $RUN "./build/$b" > "out/$b.raw" 2> "out/$b.e"; rc=$?; i=$((i+1))
          { echo "cut=$(grep -c resource-depth "out/$b.e")"; cat "out/$b.raw"; echo "exit=$rc"; } > "out/$b.got"
          cmp -s "out/$b.got" "cases/$b.want" || break
        done
      fi
      if cmp -s "out/$b.got" "cases/$b.want"; then ok=$((ok+1)); else ng=$((ng+1)); echo "$b: $(tr '\n' ' ' < "out/$b.got" | cut -c1-160) / want $(tr '\n' ' ' < "cases/$b.want" | cut -c1-120)" >> ng.txt; fi
    else ng=$((ng+1)); echo "$b: 組めない $(head -1 "build/$b.err")" >> ng.txt; fi
  done
  echo "$g: 合格 $ok 不合格 $ng"
done > result.txt
now() { date +%s%N; }
C=/sys/devices/system/cpu/cpu0/cpufreq
speed() { echo "$1: 周波数 $(cat $C/scaling_cur_freq 2>/dev/null)/$(cat $C/cpuinfo_max_freq 2>/dev/null) kHz $(cat $C/scaling_governor 2>/dev/null) 温度 $(cat /sys/class/thermal/thermal_zone0/temp 2>/dev/null) $(vcgencmd get_throttled 2>/dev/null)"; }      # 時間を比べる前に見る(throttled が 0x0 でなければ、熱か電圧で遅くされている)
speed "測る前" >> result.txt
for s in bench/*.s; do
  b=$(basename "$s" .s); link "$s" "$b" || { echo "bench $b: 組めない" >> result.txt; continue; }
  best=
  for i in 1 2 3; do t0=$(now); a=$($RUN "./build/$b" 2>&1); t1=$(now); t=$(( (t1-t0)/1000000 )); if [ -z "$best" ] || [ $t -lt $best ]; then best=$t; fi; done
  echo "bench $b: $best ms (答え $a)" >> result.txt
done
speed "測った後" >> result.txt
{ echo "機械: $( (tr -d '\0' < /proc/device-tree/model) 2>/dev/null) $(uname -r) stack=$(ulimit -s) 組み立て=$MODE"; head -20 ng.txt; } >> result.txt
cat result.txt
'''
if __name__ == "__main__":
    if len(sys.argv) != 2: print(__doc__); raise SystemExit(1)
    make(sys.argv[1])
