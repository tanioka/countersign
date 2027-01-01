"""layout.py — 命令の並ぶ位置だけで、時間がどれだけ変わるかを測る(build.py が組み、speed.py の align が走らせる)。

同じ関数の始まりを、64 バイトの境目から 0・4・8・12 バイトずらした物を作る(関数の前に、通らない nop を置く。関数の中の命令は同じ)。
これを 3 つの版で作る: 早く返らない版(now。--no-early)、すぐ返る呼びを枠の前に返す版で深さの検査が前の形(old)、同じ版で深さの検査が短い形(new。今の既定)。
版の違いが、ずらした時の違いより小さければ、その版の良し悪しは、この測り方では言えない。"""
import re
PROGS = [("fib", "fib"), ("deep", "dn"), ("tree", "tr")]      # (プログラム, ずらす関数)
# 同じ測り方で、確かめを飛ばす段(--thread)と、小さい字面との短い掛け算(--mul32)を比べる(run.sh thread)
TPROGS = [("collatz", "len"), ("wide", "wide"), ("wide2", "wide2")]
TVERS = {"t0": ["--no-thread", "--mul32=1"], "tm": ["--no-thread"], "tt": ["--mul32=1"], "tb": []}
# 輪の頭の位置を、64 バイトの境目から 0〜56 バイトに置いて比べる(run.sh loop)
LPROGS = [("collatz", "len"), ("wide", "wide"), ("primes", "hit"), ("count", "up"), ("mod", "h")]
HEADS = [0, 4, 8, 16, 24, 32, 40, 48, 56]
SHIFTS = [0, 4, 8, 12]
VERS = ["now", "old", "new"]
NEW = "\tadrp x10, _sign_stack_limit  // 深さの上限の検査(V10)\n\tldr x10, [x10, :lo12:_sign_stack_limit]\n\tmov x9, sp\n"
OLD = "\tmov x9, sp  // 深さの上限の検査(V10)\n\tadrp x10, _sign_stack_limit\n\tadd x10, x10, :lo12:_sign_stack_limit\n\tldr x10, [x10]\n"


def name(p, v, s): return "layout_%s_%s_%d" % (p, v, s)
def flags(v): return TVERS[v] if v in TVERS else ["--no-early"] if v == "now" else ["--early"]


def make_loop(asm, fn, s):
    """関数 fn の最初の輪の頭(後ろから飛んで戻る札)が、64 バイトの境目から s バイトの所に来るように、関数の前に nop を置く"""
    a, b = asm.split("\n%s:\n" % fn); ls = b.split("\n"); n = 0
    for k, l in enumerate(ls):
        c = l.split("//")[0].rstrip()
        if c.endswith(":") and any(re.search(r"\tb(\.\w+)? %s$" % re.escape(c[:-1]), x.split("//")[0].rstrip()) for x in ls[k + 1:]
                                   ) and not any(re.search(r"%s$" % re.escape(c[:-1]), x.split("//")[0].rstrip()) for x in ls[:k]): break
        n += c.startswith("\t") and not c.startswith("\t.")
    else: raise AssertionError("輪が無い: " + fn)
    return a + "\n\t.p2align 6\n" + "\tnop\n" * ((s // 4 - n) % 16) + "%s:\n" % fn + b


def make(asm, fn, v, s):
    """アセンブリの文の関数 fn を、64 バイトの境目から s バイトずらす。old は、深さの検査を前の形に戻す"""
    head = "\n%s:\n" % fn
    assert asm.count(head) == 1, fn
    a, b = asm.split(head)
    if v == "old":
        assert NEW in b[:600], "深さの検査の形が変わった"
        b = b.replace(NEW, OLD, 1)
    return a + "\n\t.p2align 6\n" + "\tnop\n" * (s // 4) + "%s:\n" % fn + b
