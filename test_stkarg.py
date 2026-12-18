"""スタックで渡す実引数(9 語目から)の呼び出し規約の照合(formal/lean/SirZStkArg.lean の算術と実 asm が同じ形か)。
Lean の定理が言う形: 呼ぶ側 `sub sp,sp,#area; str x9,[sp,#8j]…; bl f; add sp,sp,#area`(area = 16·⌈k/2⌉)、
呼ばれる側 `stp x29,x30,[sp,#-frame]!` のあと `ldr x9,[x29,#frame+8j]`(j = 0..k-1 の順)。
frame は 16 の倍数で、自分のスロット(`[x29,#16+8i]`)は frame の下に収まる。
使い方: python3 test_stkarg.py"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import contextlib, io, os, re, sys, tempfile
import sign_asm as A

def compile_src(src):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write(src)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            A.main([p, "--no-peephole", "--no-opt"])
    return buf.getvalue().split("\n")

def src_for(n):
    ps = " ".join("a%d" % i for i in range(n))
    body = " + ".join("a%d" % i for i in range(n))
    args = " ".join(str(i + 2) for i in range(n - 1))
    return "g : %s ? %s\nf : x ? g x %s\nf 1\n" % (ps, body, args)

def check(n):
    ls = compile_src(src_for(n)); k = n - 8
    fail = []
    # 呼ばれる側 g
    i0 = next(i for i, l in enumerate(ls) if l.startswith("g:"))
    m = re.search(r"stp x29, x30, \[sp, #-(\d+)\]!", ls[i0 + 1]); frame = int(m.group(1))
    if frame % 16: fail.append("frame が 16 の倍数でない: %d" % frame)
    reads = []
    slots = []
    for l in ls[i0 + 1:]:
        if l.startswith("f:"): break
        mm = re.search(r"ldr x9, \[x29, #(\d+)\]\s+// スタックで渡された仮引数", l)
        if mm: reads.append(int(mm.group(1)))
        ms = re.match(r"\s*str x\d+, \[x29, #(\d+)\]", l)
        if ms: slots.append(int(ms.group(1)))
    if reads != [frame + 8 * j for j in range(k)]: fail.append("読む番地が frame+8j でない: %s (frame %d)" % (reads, frame))
    if any(not (16 <= s and s + 8 <= frame) for s in slots): fail.append("スロットが frame に収まらない")
    # 呼ぶ側 f
    area = 16 * ((k + 1) // 2)
    j0 = next(i for i, l in enumerate(ls) if l.startswith("f:"))
    body = ls[j0:]
    bl = next(i for i, l in enumerate(body) if re.match(r"\s*bl g\b", l))
    sub = [i for i, l in enumerate(body[:bl]) if re.match(r"\s*sub sp, sp, #%d\b" % area, l)]
    if len(sub) != 1: fail.append("sub sp,sp,#%d が 1 つでない" % area)
    else:
        sts = [int(mm.group(1)) for mm in (re.match(r"\s*str x9, \[sp, #(\d+)\]", l) for l in body[sub[0]:bl]) if mm]
        if sts != [8 * j for j in range(k)]: fail.append("書く番地が 8j でない: %s" % sts)
    if not re.match(r"\s*add sp, sp, #%d\b" % area, body[bl + 1]): fail.append("bl の直後が add sp,sp,#%d でない: %s" % (area, body[bl + 1]))
    return fail

SHAPE_LEAN = '''import SirZAsm
import SirZArgN
import SirZArgU
open SirZAsm
def lits : Nat → Nat → E
  | 0, _ => .anil
  | n+1, v => .acons (.lit v) (lits n (v+1))
def sh : I2 → String
  | .base (.movi d n) => s!"mov x{d} #{n}" | .base (.ldr d k) => s!"ldr x{d} s{k}" | .base (.str a k) => s!"str x{a} s{k}" | .alloca => "sp" | .sto a j => s!"str x{a} {8*j}" | .bl _ => "bl" | .enter => "enter" | .ldo d j => s!"ldo x{d} {j}" | _ => "?"
#eval (List.range 4).map fun k => (String.intercalate ";" ((compileS2 (fun _ _ _ => false) 0 (fun _ => 100) 0 0 (.callN 0 (lits (9+k) 2))).toList.map sh))
def vars : Nat → E
  | 0 => .anil
  | n+1 => .acons (.var 0) (vars n)
#eval (List.range 3).map fun k => (String.intercalate ";" ((compileS2 (fun _ _ _ => false) 1 (fun _ => 100) 0 0 (.callN 0 (vars (9+k)))).toList.map sh))
open SirZArgU in
#eval (List.range 3).map fun k => (String.intercalate ";" (((fcodeG 8 (ldoCode (k+1))).toList.take (1 + 8 + 2 * (k+1))).map sh))
'''

def shape_asm(n):
    """実 asm の f の呼び元(引数の積み込みから bl の後の add sp まで)を、Lean の模型の `sh` と同じ記法の列にする"""
    ls = compile_src("g : %s ? a0\nf : x ? g %s\nf 1\n" % (" ".join("a%d" % i for i in range(n)), " ".join(str(i + 2) for i in range(n))))
    j0 = next(i for i, l in enumerate(ls) if l.startswith("f:"))
    out = []
    for l in ls[j0:]:
        t = l.split("//")[0].strip()
        if m := re.match(r"mov (x\d+), #(\d+)$", t): out.append("mov %s #%s" % m.groups())
        elif re.match(r"(sub|add) sp, sp, #\d+$", t): out.append("sp")
        elif m := re.match(r"str (x9), \[sp, #(\d+)\]$", t): out.append("str %s %s" % m.groups())
        elif t.startswith("bl g"): out.append("bl")
        if t.startswith("add sp") : break
    return ";".join(out)

def shape_asm_vars(n):
    """引数がすべて変数 x の呼び(9 個以上)。実 asm の枠の位置 `[x29,#o]` は、枠の番号 (o-16)/8 に直して Lean の `ldr/str xD sK` と並べる"""
    ls = compile_src("g : %s ? a0\nf : x ? g %s\nf 1\n" % (" ".join("a%d" % i for i in range(n)), " ".join("x" for _ in range(n))))
    j0 = next(i for i, l in enumerate(ls) if l.startswith("f:"))
    out, started = [], False
    for l in ls[j0:]:
        t = l.split("//")[0].strip()
        if not started:
            started = t.startswith("str x0, [x29, #16]"); continue   # 仮引数の保存まで読み飛ばす
        if m := re.match(r"(ldr|str) (x\d+), \[x29, #(\d+)\]$", t): out.append("%s %s s%d" % (m.group(1), m.group(2), (int(m.group(3)) - 16) // 8))
        elif re.match(r"(sub|add) sp, sp, #\d+$", t): out.append("sp")
        elif m := re.match(r"str (x9), \[sp, #(\d+)\]$", t): out.append("str %s %d" % (m.group(1), int(m.group(2))))
        elif t.startswith("bl g"): out.append("bl")
        if t.startswith("add sp"): break
    return ";".join(out)

def shape_callee(n):
    """呼ばれる側 g の入口(stp から、スタック引数を枠へ取り込む列の終わりまで)を、Lean の `fcodeG 8 (ldoCode k)` の `sh` と同じ記法にする。
    `ldr x9,[x29,#frame+8j]` は `ldo x9 j`、`str xD,[x29,#o]` は `str xD s((o-16)/8)`"""
    ls = compile_src("g : %s ? a0\nf : x ? g %s\nf 1\n" % (" ".join("a%d" % i for i in range(n)), " ".join(str(i + 2) for i in range(n))))
    i0 = next(i for i, l in enumerate(ls) if l.startswith("g:"))
    frame = int(re.search(r"stp x29, x30, \[sp, #-(\d+)\]!", ls[i0 + 1]).group(1))
    out = ["enter"]
    for l in ls[i0 + 2:]:
        t = l.split("//")[0].strip()
        if t == "mov x29, sp": continue
        if m := re.match(r"str (x\d+), \[x29, #(\d+)\]$", t): out.append("str %s s%d" % (m.group(1), (int(m.group(2)) - 16) // 8))
        elif m := re.match(r"ldr (x9), \[x29, #(\d+)\]$", t): out.append("ldo %s %d" % (m.group(1), (int(m.group(2)) - frame) // 8))
        else: break
        if len(out) == 1 + 8 + 2 * (n - 8): break
    return ";".join(out)

def check_shape():
    """Lean の模型(compileS2 の callN、引数 9〜12 個の字面)の出力が実 asm と命令の並びまで同じ(SIRZ_LEAN・SIRZ_OLEAN があるときだけ)"""
    import subprocess
    lean, ol = os.environ.get("SIRZ_LEAN"), os.environ.get("SIRZ_OLEAN")
    if not (lean and ol): print("(模型の形の照合は SIRZ_LEAN・SIRZ_OLEAN がないので省略)"); return 0
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "S.lean"); open(f, "w").write(SHAPE_LEAN)
        r = subprocess.run([lean, f], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=ol))
    got = re.findall(r'"([^"]*)"', r.stdout)
    bad = 0
    if len(got) != 10: print("Lean の出力が読めない:", r.stdout[:300], r.stderr[:300]); return 1
    for k, g in enumerate(got[7:]):
        w = shape_callee(9 + k)
        ok = (g == w)
        print("引数 %d 個: 呼ばれる側の入口(ldo と枠への取り込み)の形 %s" % (9 + k, "一致" if ok else "NG\n  asm :" + w + "\n  lean:" + g)); bad += not ok
    for k, g in enumerate(got[4:7]):
        w = shape_asm_vars(9 + k)
        ok = (g == w)
        print("引数 %d 個(変数): 模型と実 asm の形 %s" % (9 + k, "一致" if ok else "NG\n  asm :" + w + "\n  lean:" + g)); bad += not ok
    got = got[:4]
    for k, g in enumerate(got):
        w = shape_asm(9 + k)
        # Lean の字面は右から左(先頭の引数が x0 でなく…)の並びではなく、実 asm と同じ引数の順に並べてある
        ok = (g == w)
        print("引数 %d 個: 模型と実 asm の積み込みの形 %s" % (9 + k, "一致" if ok else "NG\n  asm :" + w + "\n  lean:" + g)); bad += not ok
    return bad

def main():
    bad = 0
    for n in range(9, 16):
        f = check(n)
        print("引数 %d 個(スタック %d 語): %s" % (n, n - 8, "OK" if not f else "NG " + "; ".join(f)))
        bad += bool(f)
    bad += check_shape()
    print("食い違い %d" % bad)
    return 1 if bad else 0

if __name__ == "__main__": sys.exit(main())
