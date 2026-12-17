"""sign_opt の並べ替え(`schedule`)の依存解析を、ランダムな直線の本体で検査する(翻訳検証)。
ランダムな関数(`mov`/`add`/`sub`/`mul`/`ldr`/`str`/`cmp`/`csel`/`adds`(旗)/`ldr`・`str` の `[xN]`(別名の分からないポインタ)、枠スロット [x29,#16..]、レジスタ x0〜x3・x9〜x12)を作り、`sign_opt.schedule` で並べ替え、
前後を peep_validate の並べ替え窓の検査(SirZSwap の `schedOK`)で Lean に通す。並べ替えが依存を落としていれば、検査が通らない。
使い方: SIRZ_LEAN=<lean> SIRZ_OLEAN=<olean の場所> [SIRZ_FUZZ_N=60] python3 test_sirzsched_fuzz.py"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"          # 証明は、深さの検査(V10)を除いた命令列について。既定の出力との差が検査の命令だけなことは test_depth.py で見る
import os, random, shutil, sys
import peep_validate as V
import sign_opt as SO

REGS = [0, 1, 2, 3, 9, 10, 11, 12]
SLOTS = [16, 24, 32, 40, 48]

def gen_body(rng, n):
    out = []
    for _ in range(n):
        k = rng.randrange(12)
        d, a, b = rng.choice(REGS), rng.choice(REGS), rng.choice(REGS)
        o = rng.choice(SLOTS)
        if k == 0: out.append("mov x%d, #%d" % (d, rng.randrange(1, 50)))
        elif k == 1: out.append("mov x%d, x%d" % (d, a))
        elif k == 2: out.append("add x%d, x%d, x%d" % (d, a, b))
        elif k == 3: out.append("sub x%d, x%d, x%d" % (d, a, b))
        elif k == 4: out.append("mul x%d, x%d, x%d" % (d, a, b))
        elif k == 5: out.append("ldr x%d, [x29, #%d]" % (d, o))
        elif k == 6: out.append("str x%d, [x29, #%d]" % (d, o))
        elif k == 7: out.append("cmp x%d, x%d" % (a, b))
        elif k == 8: out.append("csel x%d, x%d, x%d, %s" % (d, a, b, rng.choice(["eq", "ne", "lt", "ge"])))
        elif k == 9: out.append("adds x%d, x%d, x%d" % (d, a, b))
        elif k == 10: out.append("ldr x%d, [x%d]" % (d, a))        # 別名の分からない読み(ポインタ)
        else: out.append("str x%d, [x%d]" % (d, a))                # 別名の分からない書き(ポインタ)
    return out

def gen_fn(rng, n):
    return (["f:", "\tstp x29, x30, [sp, #-64]!", "\tmov x29, sp"] + ["\t" + l for l in gen_body(rng, n)]
            + ["\tldp x29, x30, [sp], #64", "\tret"])

M64 = (1 << 64) - 1

def run_asm(lines, regs, mem):
    """前の列と後の列の意味の一致を確かめる独立の小さな解釈器(Lean の検査とは別の見張り)"""
    import re
    r = dict(regs); m = dict(mem); fl = {"z": False, "n": False, "v": False, "c": False}
    sg = lambda x: x - (1 << 64) if x >> 63 else x
    def setf(a, b, sub):
        res = ((a - b) if sub else (a + b)) & M64
        fl["z"] = res == 0; fl["n"] = bool(res >> 63)
        t = (sg(a) - sg(b)) if sub else (sg(a) + sg(b))
        fl["v"] = not (-(1 << 63) <= t < (1 << 63))
        fl["c"] = (a >= b) if sub else ((a + b) >> 64 != 0)
        return res
    for l in lines:
        l = l.strip()
        if m_ := re.fullmatch(r"mov x(\d+), #(\d+)", l): r[int(m_.group(1))] = int(m_.group(2))
        elif m_ := re.fullmatch(r"mov x(\d+), x(\d+)", l): r[int(m_.group(1))] = r[int(m_.group(2))]
        elif m_ := re.fullmatch(r"(add|sub|mul) x(\d+), x(\d+), x(\d+)", l):
            a, b = r[int(m_.group(3))], r[int(m_.group(4))]
            r[int(m_.group(2))] = ((a + b) if m_.group(1) == "add" else (a - b) if m_.group(1) == "sub" else (a * b)) & M64
        elif m_ := re.fullmatch(r"(add|sub) x(\d+), x(\d+), #(\d+)", l):
            a, b = r[int(m_.group(3))], int(m_.group(4))
            r[int(m_.group(2))] = ((a + b) if m_.group(1) == "add" else (a - b)) & M64
        elif m_ := re.fullmatch(r"adds x(\d+), x(\d+), #(\d+)", l): r[int(m_.group(1))] = setf(r[int(m_.group(2))], int(m_.group(3)), False)
        elif m_ := re.fullmatch(r"cmp x(\d+), #(\d+)", l): setf(r[int(m_.group(1))], int(m_.group(2)), True)
        elif m_ := re.fullmatch(r"cmp x(\d+), x(\d+)", l): setf(r[int(m_.group(1))], r[int(m_.group(2))], True)
        elif m_ := re.fullmatch(r"adds x(\d+), x(\d+), x(\d+)", l): r[int(m_.group(1))] = setf(r[int(m_.group(2))], r[int(m_.group(3))], False)
        elif m_ := re.fullmatch(r"csel x(\d+), x(\d+), x(\d+), (\w+)", l):
            c = {"eq": fl["z"], "ne": not fl["z"], "lt": fl["n"] != fl["v"], "ge": fl["n"] == fl["v"]}[m_.group(4)]
            r[int(m_.group(1))] = r[int(m_.group(2))] if c else r[int(m_.group(3))]
        elif m_ := re.fullmatch(r"ldr x(\d+), \[x(\d+)\]", l): r[int(m_.group(1))] = m.get(("p", r[int(m_.group(2))]), (r[int(m_.group(2))] * 0x9E3779B97F4A7C15 + 12345) & M64)
        elif m_ := re.fullmatch(r"str x(\d+), \[x(\d+)\]", l): m[("p", r[int(m_.group(2))])] = r[int(m_.group(1))]
        elif m_ := re.fullmatch(r"ldr x(\d+), \[x29, #(\d+)\]", l): r[int(m_.group(1))] = m[int(m_.group(2))]
        elif m_ := re.fullmatch(r"str x(\d+), \[x29, #(\d+)\]", l): m[int(m_.group(2))] = r[int(m_.group(1))]
        else: raise ValueError("解釈できない命令: " + l)
    return r, m, fl

def same_semantics(rng, pre, post):
    body = lambda ls: [l for l in ls if l.strip() and not l.endswith(":") and not l.strip().startswith(("stp", "ldp", "ret", "mov x29"))]
    for _ in range(8):
        regs = {x: rng.randrange(1 << 64) for x in range(0, 31)}; mem = {o: rng.randrange(1 << 64) for o in SLOTS}
        if run_asm(body(pre), regs, mem) != run_asm(body(post), regs, mem): return False
    return True

def check_uses():
    """回帰: 同じレジスタが 2 度出る命令(`str x3, [x3]`・`cmp x1, x1`)の使用レジスタを数え落とさない(以前は和で数えていて桁が上がった)"""
    for text, want in (("str x3, [x3]", {3}), ("cmp x1, x1", {1}), ("str x3, [x4]", {3, 4})):
        fn = SO.Fn(["f:", "\tstp x29, x30, [sp, #-64]!", "\tmov x29, sp", "\t" + text, "\tldp x29, x30, [sp], #64", "\tret"])
        a = SO.Analysis(fn)
        e = a.eff[a.idx[2]]
        got = {i for i in range(31) if e.use >> i & 1}
        assert got == want, (text, got, want)

def check_optimize(N=120, seed=20261207):
    """最適化全体(SO.optimize)の意味保存を、乱数の関数と独立な解釈器で見る。"""
    rng = random.Random(seed); changed = 0
    body = lambda ls: [l for l in ls if l.strip() and not l.strip().endswith(":") and not l.strip().startswith(("stp", "ldp", "ret", "mov x29", "sub sp", "add sp"))]
    obs = list(range(9)) + list(range(19, 31))
    for i in range(N):
        pre = gen_fn(rng, rng.randrange(6, 24))
        post = SO.optimize(pre)
        if post == pre: continue
        changed += 1
        for _ in range(6):
            regs = {x: rng.randrange(1 << 64) for x in range(31)}; mem = {o: rng.randrange(1 << 64) for o in SLOTS}
            r1, m1, _f = run_asm(body(pre), regs, mem); r2, m2, _f = run_asm(body(post), regs, mem)
            p1 = {k: v for k, v in m1.items() if isinstance(k, tuple)}; p2 = {k: v for k, v in m2.items() if isinstance(k, tuple)}
            if any(r1[x] != r2[x] for x in obs) or p1 != p2:
                print("optimize が意味を変えた", i); print("\n".join(pre)); print("---"); print("\n".join(post)); return False
    print("optimize 全体: 変わったもの %d / %d(意味は全部一致)" % (changed, N))
    return changed >= N // 6

def main():
    check_uses()
    if not check_optimize(): return 1
    lean = os.environ.get("SIRZ_LEAN") or shutil.which("lean")
    if not lean:
        if os.environ.get("SIRZ_REQUIRE_LEAN"): print("lean が無い"); return 1
        print("lean が無いので飛ばす"); return 0
    olean = os.environ.get("SIRZ_OLEAN")
    if not olean: print("SIRZ_OLEAN が必要"); return 1
    N = int(os.environ.get("SIRZ_FUZZ_N", "60")); rng = random.Random(20261206)
    stmts = []; moved = bad = 0
    for i in range(N):
        pre = gen_fn(rng, rng.randrange(6, 20))
        try: post = SO.schedule(pre)
        except BaseException as e: print("schedule が落ちた", i, e); return 1
        if post == pre: continue
        moved += 1
        xa, xb = V.body_only(V.fn_bodies(pre)["f"]), V.body_only(V.fn_bodies(post)["f"])
        V.OBS[0] = 18
        try: st, why = V.validate_function(xa, xb)
        finally: V.OBS[0] = 12
        if not same_semantics(rng, pre, post): print("意味が変わった!", i); print("\n".join(pre)); print("---"); print("\n".join(post)); return 1
        if why: bad += 1; continue                  # 検査側の限界(窓の順序がつけられない)。意味は上の解釈器で確認済み
        stmts += st
    print("並べ替わったもの %d / %d(意味は全部一致)、Lean の検査に載らなかったもの %d、文 %d" % (moved, N, bad, len(stmts)))
    ok, msg = V.run_lean(stmts, olean, lean)
    print("Lean:", "OK" if ok else "NG\n" + msg[:3000])
    return 0 if (ok and bad <= N // 5 and moved >= max(1, N // 6)) else 1

if __name__ == "__main__": sys.exit(main())
