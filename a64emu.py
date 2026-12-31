"""a64emu.py — sign_asm が出す AArch64 の .s(--target=bare)を、文字の段で走らせる小さな模擬機。
走らせた結果(x0・UART に書いた文字・装置の番地への書き込みの列・罠)を比べるための物。
使い方: python3 a64emu.py prog.s [入力の文字列ファイル] [最大の歩数]"""
import sys, re, os, math

M64 = (1 << 64) - 1
UART = 0x9000000
NICHE = 0x8000000000000000


def _f(b):
    import struct
    return struct.unpack("<d", struct.pack("<Q", b & ((1 << 64) - 1)))[0]

def _fb(x):
    import struct
    return struct.unpack("<Q", struct.pack("<d", x))[0]

def s64(v):
    v &= M64
    return v - (1 << 64) if v >> 63 else v


class Emu:
    def __init__(self, text, inp=b"", maxsteps=20_000_000):
        self.inp, self.ip = inp, 0
        self.out = bytearray()
        self.devw = []                      # 装置(0x9000000 以上)への書き込み
        self.mem = {}                       # 8 バイトの語ではなく 1 バイトずつ
        self.r = [0] * 31
        self.fr = [0] * 32                         # d0〜d31(binary64 のビット列)
        self.sp = 0x7F000000
        self.n = self.z = self.c = self.v = 0
        self.maxsteps = maxsteps
        self.labels, self.ins, self.data = {}, [], {}
        self.prof = {} if os.environ.get("PROF") else None
        self.load(text)

    # ---- 読み込み
    def load(self, text):
        self.nlab = {}
        sec = "text"
        daddr = 0x100000                    # データの置き場
        pending = []
        for raw in text.split("\n"):
            line = raw.split("//")[0].strip()
            if not line: continue
            m = re.match(r"^([.\w$]+):\s*(.*)$", line)
            if m:
                lab, rest = m.group(1), m.group(2)
                if sec == "text":
                    self.labels[lab] = ("t", len(self.ins))
                    if lab.isdigit(): self.nlab.setdefault(lab, []).append(len(self.ins))
                else: self.labels[lab] = ("d", daddr)
                line = rest
                if not line: continue
            if line.startswith(".section"):
                sec = "data" if (".rodata" in line or ".data" in line or ".bss" in line) else "text"; continue
            if line.startswith(".text"): sec = "text"; continue
            if line.startswith(".data"): sec = "data"; continue
            if line.startswith(".global") or line.startswith(".globl") or line.startswith(".type") or line.startswith(".size"): continue
            if line.startswith(".balign") or line.startswith(".align"):
                a = int(line.split()[1], 0)
                if line.startswith(".align"): a = 1 << a
                if sec == "data": daddr = (daddr + a - 1) // a * a
                continue
            if line.startswith(".word") or line.startswith(".quad") or line.startswith(".byte") or line.startswith(".hword"):
                w = {".word": 4, ".quad": 8, ".byte": 1, ".hword": 2}[line.split()[0]]
                for v in line.split(None, 1)[1].split(","):
                    v = v.strip()
                    pending.append((daddr, w, v))
                    daddr += w
                continue
            if line.startswith(".double") or line.startswith(".float"):          # Float の字面(NEON の道)
                import struct
                w = 8 if line.startswith(".double") else 4
                for v in line.split(None, 1)[1].split(","):
                    bits = struct.unpack("<Q", struct.pack("<d", float(v)))[0] if w == 8 else struct.unpack("<I", struct.pack("<f", float(v)))[0]
                    pending.append((daddr, w, str(bits))); daddr += w
                continue
            if line.startswith(".zero") or line.startswith(".space") or line.startswith(".skip"):
                daddr += int(line.split()[1].split(",")[0], 0); continue
            if line.startswith(".ascii") or line.startswith(".asciz") or line.startswith(".string"):
                s = eval(line.split(None, 1)[1]).encode("latin-1") if False else bytes(line.split(None, 1)[1].strip()[1:-1], "utf-8").decode("unicode_escape").encode("latin-1")
                if not line.startswith(".ascii "): s += b"\0"
                for i, b in enumerate(s): self.mem[daddr + i] = b
                daddr += len(s); continue
            if line.startswith("."): continue
            if sec != "text": continue
            mn, _, ops = line.partition(" ")
            self.ins.append((mn.strip(), self.split_ops(ops.strip()), raw))
        for addr, w, v in pending:
            if re.fullmatch(r"-?(0x[0-9a-fA-F]+|\d+)", v): val = int(v, 0)
            else: val = self.label_addr(v)
            self.wmem(addr, val, w)
        self.dend = daddr

    @staticmethod
    def split_ops(s):
        out, cur, d = [], "", 0
        for ch in s:
            if ch == "[": d += 1
            elif ch == "]": d -= 1
            if ch == "," and d == 0: out.append(cur.strip()); cur = ""
            else: cur += ch
        if cur.strip(): out.append(cur.strip())
        return out

    def tgt(self, lab, pc):
        m = re.fullmatch(r"(\d+)([fb])", lab)
        if not m: return self.labels[lab][1]
        xs = self.nlab[m.group(1)]
        if m.group(2) == "f": return min(i for i in xs if i >= pc)
        return max(i for i in xs if i < pc)

    def label_addr(self, lab):
        m = re.fullmatch(r"(.+?)([+-]\d+)", lab)
        if m and m.group(1) in self.labels: return self.label_addr(m.group(1)) + int(m.group(2))
        k, v = self.labels[lab]
        return v if k == "d" else 0x10_0000_0000 + v * 4

    # ---- 記憶
    def rmem(self, a, w):
        a &= M64
        if UART <= a < UART + 8 and a == UART:
            if self.ip < len(self.inp):
                b = self.inp[self.ip]; self.ip += 1; return b
            return NICHE if w == 8 else 0
        return int.from_bytes(bytes(self.mem.get(a + i, 0) for i in range(w)), "little")

    def wmem(self, a, v, w):
        a &= M64
        if a == UART:
            self.out += bytes([v & 0xFF]) if v < 256 else chr(v & 0x1FFFFF).encode("utf-8", "replace")
            self.devw.append((a, v & ((1 << (8 * w)) - 1))); return
        if 0x9000000 <= a < 0xA000000: self.devw.append((a, v & ((1 << (8 * w)) - 1)))
        for i, b in enumerate((v & ((1 << (8 * w)) - 1)).to_bytes(w, "little")): self.mem[a + i] = b

    # ---- レジスタ
    def reg(self, name):
        if name in ("sp", "wsp"): return self.sp
        if name in ("xzr", "wzr"): return 0
        if name[0] == "d": return self.fr[int(name[1:])]
        n = int(name[1:])
        v = self.r[n]
        return v & 0xFFFFFFFF if name[0] == "w" else v

    def setreg(self, name, v):
        if name in ("sp", "wsp"): self.sp = v & M64; return
        if name in ("xzr", "wzr"): return
        if name[0] == "d": self.fr[int(name[1:])] = v & M64; return
        n = int(name[1:])
        self.r[n] = (v & 0xFFFFFFFF) if name[0] == "w" else (v & M64)

    def width(self, name): return 4 if name[0] == "w" else 8

    def imm(self, s):
        s = s.strip()
        if s.startswith("#"): s = s[1:]
        if s.startswith(":lo12:"): return self.label_addr(s[6:]) & 0xFFF
        if re.fullmatch(r"-?(0x[0-9a-fA-F]+|\d+)", s): return int(s, 0)
        return self.label_addr(s)

    def operand(self, ops, i):
        """3 つめの被演算子: レジスタ(シフト付きもある)か即値"""
        o = ops[i]
        if re.fullmatch(r"[xw]\d+|sp|xzr|wzr", o):
            v = self.reg(o)
            if len(ops) > i + 1 and re.match(r"(lsl|lsr|asr) #", ops[i + 1]):
                k, n = ops[i + 1].split(); n = int(n[1:], 0)
                if k == "lsl": v = (v << n) & M64
                elif k == "lsr": v = v >> n
                else: v = (s64(v) >> n) & M64
            elif len(ops) > i + 1 and ops[i + 1] == "sxtw": v &= 0xFFFFFFFF; v = (v - ((v >> 31) << 32)) & M64
            return v
        v = self.imm(o)
        if len(ops) > i + 1 and ops[i + 1].startswith("lsl #"): v <<= int(ops[i + 1][5:], 0)
        return v & M64

    def addsub(self, a, b, sub, w):
        mask = (1 << (8 * w)) - 1
        a &= mask; b &= mask
        if sub: b2 = (~b) & mask; res = a + b2 + 1
        else: b2 = b; res = a + b2
        r = res & mask
        sa, sb, sr = a >> (8 * w - 1), b2 >> (8 * w - 1), r >> (8 * w - 1)
        c = 1 if res > mask else 0
        v = 1 if (sa == sb and sr != sa) else 0
        return r, (sr, int(r == 0), c, v)

    def cond(self, cc):
        n, z, c, v = self.n, self.z, self.c, self.v
        return {"eq": z == 1, "ne": z == 0, "hs": c == 1, "cs": c == 1, "lo": c == 0, "cc": c == 0, "mi": n == 1, "pl": n == 0,
                "vs": v == 1, "vc": v == 0, "hi": c == 1 and z == 0, "ls": not (c == 1 and z == 0), "ge": n == v, "lt": n != v,
                "gt": z == 0 and n == v, "le": not (z == 0 and n == v), "al": True}[cc]

    def addr_of(self, ops, i):
        """[base, #off] / [base, #off]! / [base], #off / [base, idx, lsl #n]。返すのは (番地, 後で base に書く値か None)"""
        m = ops[i]
        pre = m.endswith("!")
        inner = m.rstrip("!")[1:-1]
        parts = [p.strip() for p in inner.split(",")]
        base = self.reg(parts[0])
        if len(parts) == 1: off = 0
        elif parts[1].startswith("#") or parts[1].startswith(":lo12:"): off = self.imm(parts[1])
        else:
            off = self.reg(parts[1])
            if len(parts) > 2:
                k, n = parts[2].split(); n = int(n[1:], 0)
                off = (off << n) if k == "lsl" else off
        if len(ops) > i + 1:                        # 後置
            return base, (base + self.imm(ops[i + 1])) & M64, parts[0]
        a = (base + s64(off)) & M64
        return a, (a if pre else None), parts[0]

    def run(self):
        self.r[30] = 0xDEAD0000
        pc = self.labels["_start" if os.environ.get("START") and "_start" in self.labels else "_.main"][1]
        self.err = bytearray()
        steps = 0
        while True:
            steps += 1
            if steps > self.maxsteps: return "steps"
            mn, ops, raw = self.ins[pc]
            if self.prof is not None: self.prof[pc] = self.prof.get(pc, 0) + 1
            pc += 1
            if mn in ("mov",):
                d, s = ops
                if re.fullmatch(r"[xw]\d+|sp|xzr|wzr", s): self.setreg(d, self.reg(s))
                else: self.setreg(d, self.imm(s))
            elif mn == "fmov": self.setreg(ops[0], self.reg(ops[1]))
            elif mn in ("fadd", "fsub", "fmul", "fdiv"):
                a, b = _f(self.reg(ops[1])), _f(self.reg(ops[2]))
                if mn == "fadd": r = a + b
                elif mn == "fsub": r = a - b
                elif mn == "fmul": r = a * b
                else:
                    try: r = a / b
                    except ZeroDivisionError: r = float("nan") if a == 0 or a != a else math.copysign(float("inf"), a) * math.copysign(1.0, b)
                self.setreg(ops[0], _fb(r))
            elif mn == "fneg": self.setreg(ops[0], self.reg(ops[1]) ^ (1 << 63))
            elif mn == "fabs": self.setreg(ops[0], self.reg(ops[1]) & ~(1 << 63))
            elif mn == "scvtf": self.setreg(ops[0], _fb(float(s64(self.reg(ops[1])))))
            elif mn == "ucvtf": self.setreg(ops[0], _fb(float(self.reg(ops[1]) & M64)))
            elif mn == "fcmp":
                a, b = _f(self.reg(ops[0])), _f(self.reg(ops[1]))
                if a != a or b != b: self.n, self.z, self.c, self.v = 0, 0, 1, 1
                elif a == b: self.n, self.z, self.c, self.v = 0, 1, 1, 0
                elif a < b: self.n, self.z, self.c, self.v = 1, 0, 0, 0
                else: self.n, self.z, self.c, self.v = 0, 0, 1, 0
            elif mn == "movz": self.setreg(ops[0], self.operand(ops, 1))
            elif mn == "movk":
                v = self.imm(ops[1]); sh = int(ops[2][5:], 0) if len(ops) > 2 else 0
                old = self.reg(ops[0]); self.setreg(ops[0], (old & ~(0xFFFF << sh)) | (v << sh))
            elif mn == "movn": self.setreg(ops[0], ~self.operand(ops, 1))
            elif mn in ("add", "adds", "sub", "subs", "cmp", "cmn"):
                if mn in ("cmp", "cmn"): d, a, bi = None, ops[0], 1
                else: d, a, bi = ops[0], ops[1], 2
                w = self.width(a if a not in ("sp",) else "x0")
                av = self.reg(a)
                bv = self.operand(ops, bi)
                sub = mn in ("sub", "subs", "cmp")
                r, fl = self.addsub(av, bv, sub, w)
                if mn in ("adds", "subs", "cmp", "cmn"): self.n, self.z, self.c, self.v = fl
                if d: self.setreg(d, r)
            elif mn == "ccmp":
                a, b, nzcv, cc = ops
                if self.cond(cc):
                    _, fl = self.addsub(self.reg(a), self.operand([b], 0) if not b.startswith("#") else self.imm(b), True, self.width(a))
                    self.n, self.z, self.c, self.v = fl
                else:
                    f = self.imm(nzcv); self.n, self.z, self.c, self.v = (f >> 3) & 1, (f >> 2) & 1, (f >> 1) & 1, f & 1
            elif mn == "mul": self.setreg(ops[0], self.reg(ops[1]) * self.operand(ops, 2))
            elif mn == "smulh": self.setreg(ops[0], (s64(self.reg(ops[1])) * s64(self.reg(ops[2]))) >> 64)
            elif mn == "sbfx":                               # 下の n ビットを符号つきで取り出す(#lsb, #幅)
                q, n = self.imm(ops[2]), self.imm(ops[3]); v = (self.reg(ops[1]) >> q) & ((1 << n) - 1)
                self.setreg(ops[0], v - ((v >> (n - 1)) << n))
            elif mn == "smull":                              # 32 ビットどうしの符号つきの積(64 ビット)
                a, b = self.reg(ops[1]) & 0xFFFFFFFF, self.reg(ops[2]) & 0xFFFFFFFF
                self.setreg(ops[0], (a - ((a >> 31) << 32)) * (b - ((b >> 31) << 32)))
            elif mn == "umulh": self.setreg(ops[0], ((self.reg(ops[1]) & M64) * (self.reg(ops[2]) & M64)) >> 64)
            elif mn in ("adc", "sbc"):                       # 桁上がり(C)を足す・借り(not C)を引く
                a, b = self.reg(ops[1]) & M64, self.reg(ops[2]) & M64
                self.setreg(ops[0], (a + b + self.c) if mn == "adc" else (a - b - (1 - self.c)))
            elif mn == "msub": self.setreg(ops[0], self.reg(ops[3]) - self.reg(ops[1]) * self.reg(ops[2]))
            elif mn == "madd": self.setreg(ops[0], self.reg(ops[3]) + self.reg(ops[1]) * self.reg(ops[2]))
            elif mn in ("sdiv", "udiv"):
                a, b = self.reg(ops[1]), self.operand(ops, 2)
                if mn == "sdiv":
                    a, b = s64(a), s64(b)
                    q = 0 if b == 0 else (abs(a) // abs(b)) * (1 if (a < 0) == (b < 0) else -1)
                else: q = 0 if b == 0 else a // b
                self.setreg(ops[0], q)
            elif mn in ("and", "orr", "eor", "ands"):
                a, b = self.reg(ops[1]), self.operand(ops, 2)
                r = a & b if mn in ("and", "ands") else a | b if mn == "orr" else a ^ b
                self.setreg(ops[0], r)
                if mn == "ands": self.n, self.z, self.c, self.v = (r >> 63) & 1, int(r & M64 == 0), 0, 0
            elif mn == "tst":
                r = self.reg(ops[0]) & self.operand(ops, 1); self.n, self.z, self.c, self.v = (r >> 63) & 1, int(r == 0), 0, 0
            elif mn in ("lsl", "lsr", "asr"):
                a, n = self.reg(ops[1]), self.operand(ops, 2) & 63
                r = (a << n) if mn == "lsl" else (a >> n) if mn == "lsr" else (s64(a) >> n)
                self.setreg(ops[0], r)
            elif mn in ("neg",): self.setreg(ops[0], -self.operand(ops, 1))
            elif mn in ("mvn",): self.setreg(ops[0], ~self.operand(ops, 1))
            elif mn in ("tbz", "tbnz"):
                bit = (self.reg(ops[0]) >> self.imm(ops[1])) & 1
                if (bit == 0) == (mn == "tbz"): pc = self.tgt(ops[2], pc)
            elif mn == "cneg":
                v = self.reg(ops[1]); w = self.width(ops[0])
                self.setreg(ops[0], ((-v) & ((1 << (8 * w)) - 1)) if self.cond(ops[2]) else v)
            elif mn in ("csel", "csinc", "cset"):
                if mn == "cset": self.setreg(ops[0], 1 if self.cond(ops[1]) else 0)
                elif mn == "csel": self.setreg(ops[0], self.reg(ops[1]) if self.cond(ops[3]) else self.reg(ops[2]))
                else: self.setreg(ops[0], self.reg(ops[1]) if self.cond(ops[3]) else self.reg(ops[2]) + 1)
            elif mn in ("ldr", "ldrb", "ldrh", "ldrsw", "str", "strb", "strh"):
                rt = ops[0]
                w = {"ldrb": 1, "strb": 1, "ldrh": 2, "strh": 2, "ldrsw": 4}.get(mn, self.width(rt))
                if ops[1].startswith("[") or len(ops) > 1 and ops[1].startswith("["):
                    a, wb, bn = self.addr_of(ops, 1)
                else:                                   # ldr x, =label など
                    a, wb, bn = self.imm(ops[1].lstrip("=")), None, None
                if mn.startswith("ldr"):
                    v = self.rmem(a, w)
                    if mn == "ldrsw" and v >> 31: v -= 1 << 32
                    self.setreg(rt, v)
                else: self.wmem(a, self.reg(rt), w)
                if wb is not None: self.setreg(bn, wb)
            elif mn in ("stp", "ldp"):
                a, wb, bn = self.addr_of(ops, 2)
                w = self.width(ops[0])
                if mn == "stp": self.wmem(a, self.reg(ops[0]), w); self.wmem(a + w, self.reg(ops[1]), w)
                else: self.setreg(ops[0], self.rmem(a, w)); self.setreg(ops[1], self.rmem(a + w, w))
                if wb is not None: self.setreg(bn, wb)
            elif mn == "adrp": self.setreg(ops[0], self.imm(ops[1]) & ~0xFFF)
            elif mn == "adr": self.setreg(ops[0], self.imm(ops[1]))
            elif mn == "b": pc = self.tgt(ops[0], pc)
            elif mn.startswith("b.") :
                if self.cond(mn[2:]): pc = self.tgt(ops[0], pc)
            elif mn == "bl": self.r[30] = pc; pc = self.tgt(ops[0], pc)
            elif mn == "blr": self.r[30] = pc; pc = (self.reg(ops[0]) - 0x10_0000_0000) // 4
            elif mn == "br": pc = (self.reg(ops[0]) - 0x10_0000_0000) // 4
            elif mn == "cbz":
                if self.reg(ops[0]) == 0: pc = self.tgt(ops[1], pc)
            elif mn == "cbnz":
                if self.reg(ops[0]) != 0: pc = self.tgt(ops[1], pc)
            elif mn == "ret":
                t = self.r[30] if not ops else self.reg(ops[0])
                if t == 0xDEAD0000: return "ret"
                pc = t
            elif mn == "wfi":
                if "Ltrap" in raw or self.ins[pc][0] == "b" and "trap" in self.ins[pc][1][0]: return "trap"
                return "wfi"
            elif mn in ("nop", "dmb", "dsb", "isb", "yield"): pass
            elif mn == "svc":                                   # linux の read(63)・write(64)・exit(93)・exit_group(94)だけ
                n8 = self.r[8]
                if n8 == 63:                                    # read: 標準入力(fd 0)は入力のファイルから。ほかの fd は 0(終わり)
                    n_ = 0
                    if self.r[0] == 0:
                        while n_ < self.r[2] and self.ip < len(self.inp):
                            self.wmem(self.r[1] + n_, self.inp[self.ip], 1); self.ip += 1; n_ += 1
                    self.r[0] = n_
                elif n8 == 64:
                    bs = bytes(self.rmem(self.r[1] + i, 1) for i in range(self.r[2]))
                    (self.out if self.r[0] == 1 else self.err).extend(bs); self.r[0] = self.r[2]
                elif n8 in (93, 94): return "exit"
                elif n8 in (132, 134, 135): self.r[0] = 0          # sigaltstack・rt_sigaction・rt_sigprocmask(--target=linux の起動の受け皿)は何もしない
                elif n8 == 163:                                     # getrlimit: スタックの上限は 1 MiB と答える(深さの上限の検査を小さく試す)
                    for i in range(8): self.mem[self.r[1] + i] = (0x100000 >> (8 * i)) & 0xff
                    self.r[0] = 0
                else: raise RuntimeError(f"知らない svc: {n8}")
            else: raise RuntimeError(f"知らない命令: {raw.strip()}")


if __name__ == "__main__":
    text = open(sys.argv[1]).read()
    inp = open(sys.argv[2], "rb").read() if len(sys.argv) > 2 and sys.argv[2] != "-" else b""
    mx = int(sys.argv[3]) if len(sys.argv) > 3 else 20_000_000
    e = Emu(text, inp, mx)
    try: why = e.run()
    except Exception as ex: why = f"error: {ex}"
    import hashlib
    import hashlib
    if os.environ.get("DEVN"): n_ = int(os.environ["DEVN"]); print("prefix", hashlib.md5(repr(e.devw[:n_]).encode()).hexdigest()[:10], len(e.devw))
    if e.prof:
        fl = sorted((v[1], k) for k, v in e.labels.items() if v[0] == "t" and not k.startswith(".L"))
        import bisect
        agg = {}
        for pc_, c_ in e.prof.items():
            i_ = bisect.bisect_right([x[0] for x in fl], pc_) - 1
            agg[fl[i_][1] if i_ >= 0 else "?"] = agg.get(fl[i_][1] if i_ >= 0 else "?", 0) + c_
        for k_, v_ in sorted(agg.items(), key=lambda t: -t[1])[:12]: print("prof", k_, v_)
    if getattr(e, "err", None): print("err=" + bytes(e.err).decode("utf-8", "replace").strip())
    print(f"end={why} x0={s64(e.r[0])} x2={e.r[2] & M64} x16={e.r[16]} out={bytes(e.out)!r:.300} devw={len(e.devw)} devhash={hashlib.md5(repr(e.devw).encode()).hexdigest()[:10]} x1={e.r[1] & M64} m0={s64(int.from_bytes(bytes(e.mem.get(e.r[0] + i, 0) for i in range(8)), 'little')) if all((e.r[0] + i) in e.mem for i in range(8)) else 'na'} s0={bytes(e.mem.get(e.r[0] + i, 0) for i in range(e.r[1] & M64)).hex() if 0 < (e.r[1] & M64) <= 256 and all((e.r[0] + i) in e.mem for i in range(e.r[1] & M64)) else 'na'} w0={','.join(str(s64(int.from_bytes(bytes(e.mem.get(e.r[0] + 8 * j + i, 0) for i in range(8)), 'little'))) for j in range(e.r[1] & M64)) if 0 < (e.r[1] & M64) <= 200000 and all((e.r[0] + i) in e.mem for i in range(8 * (e.r[1] & M64))) else 'na'} f0={e.fr[0]} t0={bytes(e.mem.get(e.r[2] + i, 0) for i in range(e.r[1] & M64)).hex() if 0 < (e.r[1] & M64) <= 200000 and all((e.r[2] + i) in e.mem for i in range(e.r[1] & M64)) else 'na'}")      # x1 と [x0](旗つきの長さ1の器を値として読む: dt.py)
