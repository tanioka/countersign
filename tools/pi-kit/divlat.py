"""divlat.py — 割り算の命令 1 つの待ち時間を、実機で測る小さなプログラム(build.py が組み、speed.py の sdiv が走らせる)。

1 周は「割り算 → add → sub → 次の割り算」の一続きで、前の答えが出るまで次は始まらない。割り算を add に替えた物(none)は、1 周がちょうど 3 サイクルの一続きなので、
その時間を物差しにして、割り算のサイクル数を 3 × (時間 ÷ none の時間) − 2 と出す(周波数を知らなくてよい)。
終わりに商が正しいかを確かめ、違えば終わりの値を 1 にする。"""
LOOPS = 60000000
CASES = [("商1ビット", 999983, 500009), ("商10ビット", 999983, 997), ("商19ビット", 999983, 2), ("商30ビット", 2147483647, 2)]      # (名前, 割られる数, 割る数)。素数の輪は 10〜19 ビットが多い
KINDS = [("none", "add x3, x1, #0"), ("x", "sdiv x3, x1, x2"), ("w", "sdiv w3, w1, w2")]


def name(i, kind): return "divlat_%s" % kind if kind == "none" else "divlat_%d_%s" % (i, kind)


def imm(r, v): return ["\tmovz %s, #%d" % (r, v & 0xFFFF), "\tmovk %s, #%d, lsl #16" % (r, v >> 16)]


def source(i, kind):
    _, n, d = CASES[i]; ins = dict(KINDS)[kind]; q = n // d
    if kind == "none": q = n
    return "\n".join(["\t.global _start", "_start:"] + imm("x0", LOOPS) + imm("x1", n) + imm("x2", d) + imm("x5", q) + ["\t.p2align 6", "1:", "\t" + ins, "\tadd x1, x1, x3", "\tsub x1, x1, x3", "\tsubs x0, x0, #1", "\tb.ne 1b",
                      "\tcmp x3, x5", "\tcset x0, ne", "\tmov x8, #93", "\tsvc #0", ""])


def jobs(): return [(0, "none")] + [(i, k) for i in range(len(CASES)) for k in ("x", "w")]


def cycles(t, base): return 3 * t / base - 2


def narrow(asm):
    """素数のプログラムのアセンブリで、hit の中の割り算を 32 ビットにする(割られる数も割る数も 100 万以下と、人が知っている。コンパイラはまだ言えない)"""
    a, b = asm.split("\nhit:\n", 1); h, rest = b.split("\tret", 1)
    assert h.count("\tsdiv x11, x20, x19") == 1, "hit の割り算の形が変わった"
    return a + "\nhit:\n" + h.replace("\tsdiv x11, x20, x19", "\tsdiv w11, w20, w19") + "\tret" + rest
