"""スタックで渡す実引数(9 語目から)の呼び出し規約の照合(formal/lean/SirZStkArg.lean の算術と実 asm が同じ形か)。
Lean の定理が言う形: 呼ぶ側 `sub sp,sp,#area; str x9,[sp,#8j]…; bl f; add sp,sp,#area`(area = 16·⌈k/2⌉)、
呼ばれる側 `stp x29,x30,[sp,#-frame]!` のあと `ldr x9,[x29,#frame+8j]`(j = 0..k-1 の順)。
frame は 16 の倍数で、自分のスロット(`[x29,#16+8i]`)は frame の下に収まる。
使い方: python3 test_stkarg.py"""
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

def main():
    bad = 0
    for n in range(9, 16):
        f = check(n)
        print("引数 %d 個(スタック %d 語): %s" % (n, n - 8, "OK" if not f else "NG " + "; ".join(f)))
        bad += bool(f)
    print("食い違い %d" % bad)
    return 1 if bad else 0

if __name__ == "__main__": sys.exit(main())
