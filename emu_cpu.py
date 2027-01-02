"""emu_cpu.py — 試験用の小さな AArch64 の模擬機(Cpu)。emu_dev.py が仮想の装置をつないで使う(a64emu.py は --target=bare の答えを見る別の模擬機)。"""
import os, re, struct, subprocess, sys, tempfile
import sign_asm, sign_interp
HERE = os.path.dirname(os.path.abspath(__file__))
NICHE = 0x8000000000000000
M64 = (1 << 64) - 1


class Trap(Exception): pass

def s64(x): x &= M64; return x - (1 << 64) if x >> 63 else x

def d_val(w): return struct.unpack("<d", struct.pack("<Q", w & M64))[0]
def d_bits(v): return struct.unpack("<Q", struct.pack("<d", v))[0]
def d_op(op, a, b):
    """binary64 の四則(0 で割った答えは IEEE 754 の ±∞ か NaN)"""
    if op != "fdiv": return a + b if op == "fadd" else a - b if op == "fsub" else a * b
    if b: return a / b
    return float("nan") if a == 0 or a != a else math.copysign(float("inf"), a) * math.copysign(1.0, b)
class Cpu:
    def __init__(self, text):
        self.prog, self.labels, self.locals = [], {}, []
        self.mem, self.data = {}, {}
        in_data, dptr, fix = False, 0x200000, []
        for raw in text.splitlines():
            line = raw.split("//")[0].strip()
            if line.startswith(".section"): in_data = ".text" not in line; continue      # .rodata・.bss・.data(--par の行の打ち切りの印)
            if line == ".text": in_data = False; continue                    # 2 つの出力をつなげた物(Int の道 + NEON の道)では .text に戻る
            if in_data:
                if line.startswith(".weak"): self.data.setdefault(line.split()[1], getattr(type(self), "externs", {}).get(line.split()[1], 0))      # 弱い参照: 起動部が出していれば(externs)その番地、無ければ 0
                elif line.startswith(".balign"):
                    _al = int(line.split()[1]); dptr = (dptr + _al - 1) & ~(_al - 1)
                elif line.startswith(".word"):                     # 4 バイト(utf32 の文字)
                    for v in line.split(None, 1)[1].split(","):
                        for i in range(4): self.mem[dptr + i] = (int(v, 0) >> (8 * i)) & 0xFF
                        dptr += 4
                elif line.startswith((".float", ".double")):                       # NEON Sign(sign_neon.py)の字面
                    _fmt = "<f" if line.startswith(".float") else "<d"
                    for v in line.split(None, 1)[1].split(","):
                        for b in struct.pack(_fmt, float(v)): self.mem[dptr] = b; dptr += 1
                elif line.startswith((".skip", ".zero")): dptr += int(line.split()[1], 0)       # .bss(--real-dev の影レジスタ)
                elif line.startswith(".byte"):
                    for v in line.split(None, 1)[1].split(","): self.mem[dptr] = int(v, 0); dptr += 1
                elif line.startswith(".quad"):
                    tok = line.split()[1]
                    if re.fullmatch(r"-?(0x[0-9a-fA-F]+|\d+)", tok):
                        for i in range(8): self.mem[dptr + i] = (int(tok, 0) >> (8 * i)) & 0xFF
                    else: fix.append((dptr, tok))                  # 別のラベルの番地(入れ子の記述子の表)。あとで埋める
                    dptr += 8
                elif line.endswith(":"): self.data[line[:-1]] = dptr
                continue
            if not line or line.startswith("."  ) and not line.endswith(":"): continue
            if line.endswith(":"):
                if line[:-1].isdigit(): self.locals.append((line[:-1], len(self.prog)))
                else: self.labels[line[:-1]] = len(self.prog)
                continue
            self.prog.append(line)
        for a, tok in fix:
            add = 0
            if "+" in tok: tok, _a = tok.rsplit("+", 1); add = int(_a, 0)           # `ラベル+1`(入れ子のスカラー要素: ptr の bit0)
            for i in range(8): self.mem[a + i] = ((self.data[tok] + add) >> (8 * i)) & 0xFF
        self.r = {("x%d" % i): 0 for i in range(31)}
        self.r["sp"] = 0x7FFF0000
        self.nzcv = [0, 0, 0, 0]
        self.out = b""
        self.exit = None
        self.steps = 0

    def reg(self, name, w=False):
        if name in ("xzr", "wzr"): return 0
        if name[0] == "w": return self.r["x" + name[1:]] & 0xFFFFFFFF
        return self.r[name]

    def setreg(self, name, v):
        if name in ("xzr", "wzr"): return
        if name[0] == "w": self.r["x" + name[1:]] = v & 0xFFFFFFFF
        else: self.r[name] = v & M64

    def val(self, tok):                      # レジスタか #即値(asr 付きも)
        tok = tok.strip()
        m = re.fullmatch(r"(\w+),\s*asr\s*#(\d+)", tok)
        if m: return (s64(self.reg(m.group(1))) >> int(m.group(2))) & M64
        m = re.fullmatch(r"(\w+),\s*lsr\s*#(\d+)", tok)
        if m: return (self.reg(m.group(1)) & M64) >> int(m.group(2))
        m = re.fullmatch(r"(\w+),\s*lsl\s*#(\d+)", tok)
        if m: return (self.reg(m.group(1)) << int(m.group(2))) & M64
        m = re.fullmatch(r"(\w+),\s*sxtw", tok)
        if m: v = self.reg(m.group(1)) & 0xFFFFFFFF; return (v - ((v >> 31) << 32)) & M64
        if tok.startswith("#"): return int(tok[1:], 0) & M64
        if tok.startswith(":lo12:"): return self.data[tok[6:]] & 0xFFF
        return self.reg(tok)

    def addflags(self, a, b, sub=False):
        if sub: b2 = (~b) & M64; carry_in = 1
        else: b2, carry_in = b, 0
        full = a + b2 + carry_in
        res = full & M64
        n = res >> 63; z = int(res == 0); c = int(full >> 64)
        v = int(((a >> 63) == (b2 >> 63)) and ((a >> 63) != (res >> 63)))
        self.nzcv = [n, z, c, v]
        return res

    def cond(self, c):
        n, z, cc, v = self.nzcv
        t = {"eq": z, "ne": not z, "cs": cc, "hs": cc, "cc": not cc, "lo": not cc, "mi": n, "pl": not n,
             "vs": v, "vc": not v, "hi": cc and not z, "ls": (not cc) or z, "ge": n == v, "lt": n != v,
             "gt": (not z) and n == v, "le": z or n != v, "al": 1}
        return bool(t[c])

    def memaddr(self, s):
        m = re.fullmatch(r"\[(\w+),\s*([xw]\d+)(?:,\s*lsl\s*#(\d+))?\]", s.strip())
        if m: return (self.reg(m.group(1)) + (self.reg(m.group(2)) << int(m.group(3) or 0))) & M64
        m = re.fullmatch(r"\[(\w+),\s*:lo12:([\w.$]+)\]", s.strip())
        if m: return (self.reg(m.group(1)) + (self.data[m.group(2)] & 0xFFF)) & M64
        m = re.fullmatch(r"\[(\w+)(?:,\s*#(-?\w+))?\]", s.strip())
        return (self.reg(m.group(1)) + (int(m.group(2), 0) if m.group(2) else 0)) & M64

    def syscall(self, n): return -38

    def store(self, a, v, n=8):
        for i in range(n): self.mem[a + i] = (v >> (8 * i)) & 0xFF

    def load(self, a, n=8):
        return sum(self.mem.get(a + i, 0) << (8 * i) for i in range(n))

    def target(self, tok, pc):
        m = re.fullmatch(r"(\d+)([bf])", tok)
        if not m: return self.labels[tok]
        if m.group(2) == "b": return max(i for n, i in self.locals if n == m.group(1) and i <= pc - 1)
        return min(i for n, i in self.locals if n == m.group(1) and i >= pc)

    fp_enabled = False
    def fp_op(self, op, args): return False

    epoch = [0]                              # スレッドを切り替えた回数(排他の書き込みの成否に使う)
    CODE_TAG = 0x500000000000                # 関数の番地(adr・blr 用。命令の番号にこの印を足した値)

    def run(self, entry, limit=2_000_000, pc0=None):
        if pc0 is None:
            pc = self.labels[entry]
            self.r["x30"] = -1
        else: pc = pc0                         # 子スレッド(clone の直後から始める)
        hook = getattr(self, "tick_hook", None)               # 取り替え(スレッドの強制切り替え。疑似カーネルが付ける)
        while True:
            self.steps += 1
            if self.steps > limit: raise RuntimeError("命令数の上限")
            if hook is not None and self.steps % self.tick_every == 0: hook(self)
            if pc == -1 or pc >= len(self.prog): return
            line = self.prog[pc]; pc += 1
            op, _, rest = line.partition(" ")
            args = [a.strip() for a in re.split(r",\s*(?![^\[]*\])", rest)] if rest else []
            if self.fp_enabled and self.fp_op(op, args): continue                # 浮動小数・NEON の命令(test_neon.py の NeonCpu が受ける)
            if op[:3] in ("ldr", "str") and (len(args) == 3 or args[1].endswith("!")):              # 前置・後置の更新([xN, #n]!・[xN], #n)
                m = re.fullmatch(r"\[(\w+)(?:,\s*#(-?\w+))?\]!?", args[1]); bn = m.group(1); b0 = self.reg(bn)
                b1 = (b0 + int(m.group(2) if len(args) == 2 else args[2][1:], 0)) & M64
                if bn == "sp": self.r["sp"] = b1
                else: self.setreg(bn, b1)
                a = b0 if len(args) == 3 else b1; w = {"b": 1, "h": 2}.get(op[3:], 4 if args[0][0] == "w" else 8)
                if op[0] == "s": self.store(a, self.reg(args[0]) & ((1 << (8 * w)) - 1), w)
                else: self.setreg(args[0], self.load(a, w))
                continue
            if re.match(r"b\.\w+$", op):
                if self.cond(op[2:]): pc = self.target(args[0], pc)
            elif op == "b": pc = self.target(args[0], pc)
            elif op == "bl" and args[0] not in self.labels and hasattr(self, "extern_" + args[0]): self.r["x0"] = getattr(self, "extern_" + args[0])() & M64      # 外の関数(試験が与える。x0..x5 が引数、戻りは x0)
            elif op == "bl": self.r["x30"] = pc; pc = self.target(args[0], pc)
            elif op == "ret":
                pc = self.r["x30"]
                if pc == M64 or pc == -1: return
            elif op == "wfi": raise Trap()
            elif op == "svc":
                n = self.r["x8"]; self.pc = pc
                if n == 64 and self.r["x0"] in (1, 2):
                    self.out += bytes(self.mem.get(self.r["x1"] + i, 0) for i in range(self.r["x2"])); self.r["x0"] = self.r["x2"]      # 戻りは書いたバイト数(本物の write と同じ)
                elif n == 93: self.exit = self.r["x0"]; return
                elif n == 94:                                           # exit_group: 全スレッドを終える
                    self.exit = self.r["x0"]
                    if hasattr(self, "exit_group"): self.exit_group()
                    return
                else: self.r["x0"] = self.syscall(n) & M64                  # 他のシステムコールは疑似カーネル(fake_kernel.py。既定は ENOSYS)
            elif op == "adrp": self.setreg(args[0], self.data[args[1]] & ~0xFFF)
            elif op in ("mov", "movz", "movn", "movk"): self.mov(op, args)
            elif op in ("add", "sub", "adds", "subs"):
                a = self.reg(args[1]) if args[1] != "sp" else self.r["sp"]
                b = self.val(args[2] if len(args) < 4 else args[2] + "," + args[3])
                res = self.addflags(a, b, op.startswith("sub")) if op.endswith("s") else ((a + b) if op.startswith("add") else (a - b)) & M64
                if args[0] == "sp": self.r["sp"] = res
                else: self.setreg(args[0], res)
            elif op == "eor": self.setreg(args[0], self.reg(args[1]) ^ self.val(args[2]))
            elif op == "tbnz":
                if (self.reg(args[0]) >> int(args[1][1:])) & 1: pc = self.target(args[2], pc)
            elif op == "lsr":
                n = int(args[2][1:], 0) if args[2].startswith("#") else self.reg(args[2]) & 63
                self.setreg(args[0], self.reg(args[1]) >> n)
            elif op == "lsl":
                n = int(args[2][1:], 0) if args[2].startswith("#") else self.reg(args[2]) & 63
                self.setreg(args[0], (self.reg(args[1]) << n) & M64)
            elif op == "asr":
                n = int(args[2][1:], 0) if args[2].startswith("#") else self.reg(args[2]) & 63
                v = self.reg(args[1]); v = v - (1 << 64) if v >> 63 else v
                self.setreg(args[0], (v >> n) & M64)
            elif op == "orr": self.setreg(args[0], self.reg(args[1]) | self.val(args[2]))
            elif op == "and": self.setreg(args[0], self.reg(args[1]) & self.val(args[2]))
            elif op == "neg": self.setreg(args[0], (-self.reg(args[1])) & M64)
            elif op == "cneg":
                v = self.reg(args[1]); self.setreg(args[0], (-v) & M64 if self.cond(args[2]) else v)
            elif op == "mul": self.setreg(args[0], (self.reg(args[1]) * self.reg(args[2])) & M64)
            elif op == "tst":
                v = self.reg(args[0]) & self.val(args[1]); self.nzcv = [(v >> 63) & 1, int(v == 0), 0, 0]
            elif op == "sbfx":
                q_, n_ = int(args[2][1:], 0), int(args[3][1:], 0); v = (self.reg(args[1]) >> q_) & ((1 << n_) - 1)
                self.setreg(args[0], (v - ((v >> (n_ - 1)) << n_)) & M64)
            elif op == "smull":
                a_, b_ = self.reg(args[1]) & 0xFFFFFFFF, self.reg(args[2]) & 0xFFFFFFFF
                self.setreg(args[0], ((a_ - ((a_ >> 31) << 32)) * (b_ - ((b_ >> 31) << 32))) & M64)
            elif op == "smulh": self.setreg(args[0], ((s64(self.reg(args[1])) * s64(self.reg(args[2]))) >> 64) & M64)
            elif op == "umulh": self.setreg(args[0], ((self.reg(args[1]) * self.reg(args[2])) >> 64) & M64)
            elif op == "sdiv":
                a, b = s64(self.reg(args[1])), s64(self.reg(args[2]))
                q = 0 if b == 0 else abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
                self.setreg(args[0], q & M64)
            elif op == "udiv":
                b = self.reg(args[2]); self.setreg(args[0], 0 if b == 0 else self.reg(args[1]) // b)
            elif op == "msub": self.setreg(args[0], (self.reg(args[3]) - self.reg(args[1]) * self.reg(args[2])) & M64)
            elif op == "madd": self.setreg(args[0], (self.reg(args[3]) + self.reg(args[1]) * self.reg(args[2])) & M64)
            elif op == "cmp":
                self.addflags(self.reg(args[0]), self.val(args[1] if len(args) < 3 else args[1] + "," + args[2]), True)
            elif op == "cmn":
                self.addflags(self.reg(args[0]), self.val(args[1] if len(args) < 3 else args[1] + "," + args[2]), False)
            elif op == "ccmp":
                if self.cond(args[3]): self.addflags(self.reg(args[0]), self.val(args[1]), True)
                else: f = int(args[2][1:], 0); self.nzcv = [(f >> 3) & 1, (f >> 2) & 1, (f >> 1) & 1, f & 1]
            elif op == "csel": self.setreg(args[0], self.reg(args[1]) if self.cond(args[3]) else self.reg(args[2]))
            elif op == "csinc": self.setreg(args[0], self.reg(args[1]) if self.cond(args[3]) else (self.reg(args[2]) + 1) & M64)
            elif op == "cset": self.setreg(args[0], 1 if self.cond(args[1]) else 0)
            elif op == "cbz":
                if not self.reg(args[0]): pc = self.target(args[1], pc)
            elif op == "cbnz":
                if self.reg(args[0]): pc = self.target(args[1], pc)
            elif op == "tbz":
                if not (self.reg(args[0]) >> int(args[1][1:])) & 1: pc = self.target(args[2], pc)
            elif op in ("stp", "ldp"):
                m = re.fullmatch(r"\[(\w+)(?:,\s*#(-?\w+))?\](!?)", args[2]); off = int(m.group(2) or "0", 0); bn = m.group(1); b0 = self.reg(bn)      # [xN, #n]・前置 [xN, #n]!・後置 [xN], #n(sp でも、ほかのレジスタでも)
                a = b0 if len(args) == 4 else (b0 + off) & M64; w = 4 if args[0][0] == "w" else 8
                if op == "stp": self.store(a, self.reg(args[0]), w); self.store(a + w, self.reg(args[1]), w)
                if m.group(3) or len(args) == 4:
                    b1 = (b0 + (int(args[3][1:], 0) if len(args) == 4 else off)) & M64
                    if bn == "sp": self.r["sp"] = b1
                    else: self.setreg(bn, b1)
                if op == "ldp": self.setreg(args[0], self.load(a, w)); self.setreg(args[1], self.load(a + w, w))
            elif op == "str" and args[0].startswith("w"): self.store(self.memaddr(args[1]), self.reg(args[0]) & 0xFFFFFFFF, 4)
            elif op == "ldr" and args[0].startswith("w"): self.setreg(args[0], self.load(self.memaddr(args[1]), 4))
            elif op == "strh": self.store(self.memaddr(args[1]), self.reg(args[0]) & 0xFFFF, 2)
            elif op == "ldrh": self.setreg(args[0], self.load(self.memaddr(args[1]), 2))
            elif op == "str": self.store(self.memaddr(args[1]), self.reg(args[0]))
            elif op == "ldr": self.setreg(args[0], self.load(self.memaddr(args[1])))
            elif op == "ldrb": self.setreg(args[0], self.load(self.memaddr(args[1]), 1))
            elif op == "strb": self.store(self.memaddr(args[1]), self.reg(args[0]) & 0xFF, 1)
            elif op == "blr": self.r["x30"] = pc; pc = self.reg(args[0]) - self.CODE_TAG
            elif op == "br": pc = self.reg(args[0]) - self.CODE_TAG
            elif op == "adr": self.setreg(args[0], self.labels[args[1]] + self.CODE_TAG)
            elif op in ("ldar", "ldaxr", "ldxr"):                      # 排他・取得の読み。排他の読みは、そのときの切り替えの回数を覚える
                a = self.memaddr(args[1]); self.setreg(args[0], self.load(a, 4 if args[0].startswith("w") else 8))
                if op != "ldar": self.excl = Cpu.epoch[0]
            elif op == "stlr": self.store(self.memaddr(args[1]), self.reg(args[0]) & (0xFFFFFFFF if args[0].startswith("w") else M64), 4 if args[0].startswith("w") else 8)
            elif op in ("stlxr", "stxr"):                              # 排他の書き込み: 読んでから切り替えが起きていれば失敗(戻り 1)
                if getattr(self, "excl", None) == Cpu.epoch[0]:
                    self.store(self.memaddr(args[2]), self.reg(args[1]) & (0xFFFFFFFF if args[1].startswith("w") else M64), 4 if args[1].startswith("w") else 8); self.setreg(args[0], 0)
                else: self.setreg(args[0], 1)
                self.excl = None
            elif op == "yield":
                if hook is not None: hook(self)
            elif op in ("dmb", "dsb", "isb", "nop"): pass
            elif op == "mrs":
                self.setreg(args[0], getattr(self, "tpidr", 0) if args[1] == "tpidr_el0" else self.steps)       # cntvct_el0 は実行した命令の数
            elif op == "msr": self.tpidr = self.reg(args[1])
            elif op == "fmov": self.setreg(args[0], self.reg(args[1]))      # 1 つの Float(d0〜)の命令。Vector と NEON の道は fp_op が受ける
            elif op in ("fadd", "fsub", "fmul", "fdiv"): self.setreg(args[0], d_bits(d_op(op, d_val(self.reg(args[1])), d_val(self.reg(args[2])))))
            elif op == "fneg": self.setreg(args[0], self.reg(args[1]) ^ (1 << 63))
            elif op == "fabs": self.setreg(args[0], self.reg(args[1]) & ~(1 << 63))
            elif op == "scvtf": self.setreg(args[0], d_bits(float(s64(self.reg(args[1])))))
            elif op == "ucvtf": self.setreg(args[0], d_bits(float(self.reg(args[1]))))
            elif op == "fcmp":
                a, b = d_val(self.reg(args[0])), d_val(self.reg(args[1]))
                self.nzcv = [0, 0, 1, 1] if a != a or b != b else [0, 1, 1, 0] if a == b else [1, 0, 0, 0] if a < b else [0, 0, 1, 0]
            else: raise RuntimeError("エミュレータに無い命令: " + line)

    def mov(self, op, args):
        d = args[0]
        if op == "mov":
            if args[1] == "sp": self.setreg(d, self.r["sp"]); return
            if d == "x29" and args[1] == "sp": self.r["x29"] = self.r["sp"]; return
            self.setreg(d, self.val(args[1])); return
        sh = 0
        if len(args) > 2: sh = int(args[2].split("#")[1])
        imm = int(args[1][1:], 0)
        if op == "movz": self.setreg(d, imm << sh)
        elif op == "movn": self.setreg(d, ~(imm << sh))
        else: self.setreg(d, (self.reg(d) & ~(0xFFFF << sh)) | (imm << sh))


def run_asm(text, entry="_.main", linux=False):
    cpu = Cpu(text)
    try:
        cpu.run("_start" if linux else entry)
    except Trap:
        return ("trap", None)
    if linux: return ("exit", cpu.out.decode(), cpu.exit)
    return ("ok", "__" if cpu.r["x0"] == 0x8000000000000000 else s64(cpu.r["x0"]))


def known(s):
    """値を隠すために番地から読んだ数 `(@0x…)` を、`val : x ? x` に通す。--strict が断る形(読んだ物の見える並びを `~` で撒く。G7、test_spread_unknown.py)の時だけ。ほかの源はそのまま"""
    import re, sign_interp as S
    keep = S.STRICT_GATES, list(S.WARNINGS), S.PARSE_FILE; S.STRICT_GATES = True
    try: hit = S.static_spread(S.parse_source(s)) is not None
    except Exception: hit = False                       # 読めない源は、そのまま渡して断りを見る
    finally: S.STRICT_GATES, S.WARNINGS[:], S.PARSE_FILE = keep
    return "val : x ? x\n\n" + re.sub(r"\(@(0x[0-9A-Fa-f]+)\)", r"(val (@\1))", s) if hit else s

def interp(src):
    d = tempfile.mkdtemp(); p = os.path.join(d, "t.sn"); open(p, "w", encoding="utf-8").write(src)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), p, "--check-int"], capture_output=True, text=True, timeout=60)
    if r.returncode != 0 or "罠" in r.stderr + r.stdout: return ("trap", None)
    last = r.stdout.strip().splitlines()[-1]
    return ("ok", "__" if last == "!_" else int(last))


def asm_of(src, target="bare"):
    return sign_asm.generate(sign_interp.parse_source(src), target)
