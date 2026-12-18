"""`gen_build_str`(文字列・文字・数・器を返す呼びの項の連結)が `sign_asm.py` の実際の出力(--no-peephole --no-opt)でどう並ぶかを、
Lean の `buildCode`(formal/lean/SirZHeap.lean。`build_ok` が意味保存を示した命令列)と突き合わせる。
読み込みの命令(`s.ptr`・`s.len` の `ldr`、文字の評価)は `LdOk` が抽象にしているので、同じ命令数の置き物 `movi` に替える
(飛び先の距離は本物の命令数で数える)。残りの骨組み(初期化・数える段・入る個数の判定・書く段・結果・`b done`・`__`)は、
1 命令ずつ `I3` に写して `buildCode` と `rfl` で比べる。
使い方: SIRZ_LEAN=<lean の実行ファイル> python3 test_sirzbuild_lean.py   (lean が無ければ飛ばす)
        SIRZ_OLEAN=<SirZAsm.olean と SirZHeap.olean のある場所> を渡すと、olean の作り直しを省く"""
import os; os.environ["SIGN_DEPTH_CHECK"] = "0"          # 証明は、深さの検査(V10)を除いた命令列について。既定の出力との差が検査の命令だけなことは test_depth.py で見る
import contextlib, io, os, re, shutil, subprocess, sys, tempfile
import sign_asm as A

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.environ.get("SIRZ_LEAN") or shutil.which("lean")

def compile_src(src, charset):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "t.sn"); open(p, "w").write(src)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            A.main([p, "--no-peephole", "--no-opt", "--charset=" + charset])
    return buf.getvalue().split("\n")

def fn_lines(lines, fn):
    """関数 `fn:` の本体の行(次の関数の前まで)。fn が None なら全体"""
    if fn is None: return lines
    st = next(i for i, l in enumerate(lines) if l.startswith(fn + ":"))
    en = next((i for i in range(st + 1, len(lines))
               if lines[i].lstrip().startswith(".global") or re.match(r"[A-Za-z_][A-Za-z0-9_.]*:", lines[i]) and not lines[i].startswith(".L")), len(lines))
    return lines[st:en]

def body_of(lines):
    """関数 f の `mov x9, #0` + `str x9, [x29, #T] // 要る長さ` から、`ldp x29` の前(`done` の印の前)まで。(命令, 印)の並び"""
    ls = [(re.sub(r"//.*", "", l).strip(), l) for l in lines]
    ls = [(a, l) for a, l in ls if a]
    st = next(i for i, (a, l) in enumerate(ls) if a == "mov x9, #0" and "要る長さ" in ls[i + 1][1])
    en = next(i for i, (a, l) in enumerate(ls) if a.startswith("ldp x29, x30") and i > st)
    return ls[st:en]

def make_tr(ins, lab, ph):
    def tr(j):
        if j in ph: return "bb (I.movi 0 0)"
        a, l = ins[j]
        nxt = ins[j + 1][0] if j + 1 < len(ins) else ""
        def reg(x): return int(x[1:])
        if a == "movz x13, #0x8000, lsl #48": return "bb (I.movz 13)"
        if a == "cmp x0, x13": return "bb (I.cmpR 0 13)"
        m = re.fullmatch(r"b\.(eq|ne|vs|lt|ge|gt|le) (\.L\d+)", a)      # 前向きの条件つき分岐(`I.bc`)
        if m: return "bb (I.bc Cond.%s %d)" % (m.group(1), lab[m.group(2)] - j)
        m = re.fullmatch(r"adrp x(\d+), [.\w]+", a)
        if m: return "bb (I.movi %s 0)" % m.group(1)   # 番地 `a` はリンクで決まる値。2 命令(adrp・add :lo12)の和を `a` に取り、ここでは 0
        m = re.fullmatch(r"add x(\d+), x(\d+), :lo12:[.\w]+", a)
        if m: return "I3.addI %s %s 0" % m.groups()
        m = re.fullmatch(r"add x(9|12), x29, #(\d+)", a)
        if m: return "bb (I.movi %s %s)" % m.groups()
        m = re.fullmatch(r"mov x(\d+), x(\d+)", a)
        if m: return "bb (I.mov %s %s)" % m.groups()
        m = re.fullmatch(r"mov [xw](\d+), #(-?\d+)", a)
        if m: return "bb (I.movi %s %s)" % m.groups()
        m = re.fullmatch(r"cmp x(\d+), #(\d+)", a)
        if m: return "bb (I.cmpI %s %s)" % m.groups()
        m = re.fullmatch(r"cneg x(\d+), x(\d+), lt", a)
        if m: return "I3.cnegLt %s %s" % m.groups()
        m = re.fullmatch(r"udiv x(\d+), x(\d+), x(\d+)", a)
        if m: return "I3.udiv %s %s %s" % m.groups()
        m = re.fullmatch(r"msub x(\d+), x(\d+), x(\d+), x(\d+)", a)
        if m: return "bb (I.msub %s %s %s %s)" % m.groups()
        m = re.fullmatch(r"sub x(\d+), x(\d+), #(\d+)", a)
        if m: return "I3.subI %s %s %s" % m.groups()
        m = re.fullmatch(r"cbnz x(\d+), (\.L\d+)", a)
        if m and lab[m.group(2)] > j: return "I3.cbnzF %s %d" % (m.group(1), lab[m.group(2)] - j)     # 検査の飛び先(前向き)
        if m: return "I3.cbnzB %s %d" % (m.group(1), j - lab[m.group(2)])
        m = re.fullmatch(r"umulh x(\d+), x(\d+), x(\d+)", a)
        if m: return "I3.umulh %s %s %s" % m.groups()
        m = re.fullmatch(r"adds x(\d+), x(\d+), x(\d+)", a)
        if m and nxt.startswith("b.cs"): return "I3.addsC %s %s %s" % m.groups()      # 桁上がりの検査つきの足し算
        m = re.fullmatch(r"tbz x(\d+), #(\d+), (\.L\d+)", a)
        if m: return "I3.tbzI %s %s %d" % (m.group(1), m.group(2), lab[m.group(3)] - j)
        m = re.fullmatch(r"mov x(\d+), #(-?\d+)", a)
        if m: return "bb (I.movi %s %s)" % m.groups()
        m = re.fullmatch(r"movn x(\d+), #(\d+)", a)       # `movn xd, #k` は `mov xd, #(-(k+1))`(負の定数)
        if m: return "bb (I.movi %s (-%d))" % (m.group(1), int(m.group(2)) + 1)
        m = re.fullmatch(r"str x(\d+), \[x29, #(\d+)\]", a)
        if m: return "bb (I.str %s %s)" % m.groups()
        m = re.fullmatch(r"ldr x(\d+), \[x29, #(\d+)\]", a)
        if m: return "bb (I.ldr %s %s)" % m.groups()
        m = re.fullmatch(r"add x(\d+), x(\d+), x(\d+)", a)
        if m: return "I3.addR %s %s %s" % m.groups()
        m = re.fullmatch(r"add x(\d+), x(\d+), #(\d+)", a)
        if m: return "I3.addI %s %s %s" % m.groups()
        m = re.fullmatch(r"sub x(\d+), x(\d+), x(\d+)", a)
        if m: return "I3.subR %s %s %s" % m.groups()
        m = re.fullmatch(r"lsr x(\d+), x(\d+), #(\d+)", a)
        if m: return "I3.lsrI %s %s %s" % m.groups()
        m = re.fullmatch(r"(smulh|sdiv|subs) x(\d+), x(\d+), x(\d+)", a)
        if m: return "bb (I.%s %s %s %s)" % m.groups()
        m = re.fullmatch(r"cmp x(\d+), x(\d+), asr #(\d+)", a)
        if m: return "bb (I.cmpAsr %s %s %s)" % m.groups()
        m = re.fullmatch(r"adds x(\d+), x(\d+), x(\d+)", a)          # 溢れ検査つきの足し算(旗 `v` を立てる)
        if m: return "bb (I.adds %s %s %s)" % m.groups()
        m = re.fullmatch(r"csel x(\d+), x(\d+), x(\d+), (vs|ne|eq|lt|ge|gt|le)", a)      # 条件つきの選択(溢れたら `__` など)
        if m: return "bb (I.csel %s %s %s Cond.%s)" % m.groups()
        m = re.fullmatch(r"cmp x(\d+), x(\d+)", a)
        if m and (nxt.startswith("b.eq") or nxt.startswith("b.ge")): return "bb (I.cmpR %s %s)" % m.groups()
        m = re.fullmatch(r"cmp x(\d+), x(\d+)", a)
        if m: return ("I3.cmpH %s %s" if nxt.startswith("b.hi") else "I3.cmpU %s %s") % m.groups()
        m = re.fullmatch(r"(b\.hi|b\.hs|cbz x(\d+),|b) (\.L\d+)", a.replace("cbz x", "cbz x"))
        m = re.fullmatch(r"(b\.hi|b\.hs|b\.cs|b) (\.L\d+)", a)
        if m:
            t = lab[m.group(2)] - j
            if m.group(1) == "b.hi": return "I3.bhi %d" % t
            if m.group(1) in ("b.hs", "b.cs"): return "I3.bhs %d" % t
            return "bb (I.b %d)" % t if t > 0 else "I3.base (I2.bk %d)" % (-t)
        m = re.fullmatch(r"cbz x(\d+), (\.L\d+)", a)
        if m: return "I3.cbzI %s %d" % (m.group(1), lab[m.group(2)] - j)
        m = re.fullmatch(r"ldr(b)? w(\d+), \[x(\d+), x(\d+)(, lsl #2)?\]", a)
        if m: return "I3.ldrS %d %s %s %s" % (2 if m.group(5) else 0, m.group(2), m.group(3), m.group(4))
        m = re.fullmatch(r"str(b)? w(\d+), \[x(\d+), x(\d+)(, lsl #2)?\]", a)
        if m: return "I3.strS %d %s %s %s" % (2 if m.group(5) else 0, m.group(2), m.group(3), m.group(4))
        m = re.fullmatch(r"str x(\d+), \[x(\d+)\]", a)          # 語(8 バイト)の要素の書き込み(L)
        if m: return "I3.strC 3 %s %s" % m.groups()
        m = re.fullmatch(r"str(b)? w(\d+), \[x(\d+)\]", a)
        if m: return "I3.strC %d %s %s" % (0 if m.group(1) else 2, m.group(2), m.group(3))
        m = re.fullmatch(r"add x(\d+), x(\d+), x(\d+), lsl #(\d)", a)
        if m: return "I3.addL %s %s %s %s" % m.groups()
        m = re.fullmatch(r"mul x(\d+), x(\d+), x(\d+)", a)
        if m: return "bb (I.mul %s %s %s)" % m.groups()
        m = re.fullmatch(r"ldr x(\d+), \[x29, #(\d+)\]", a)
        if m: return "bb (I.ldr %s %s)" % m.groups()
        if a == "mov x8, sp": return "I3.spAdd 8 0"
        if a == "mov sp, x29": return "I3.spMov 29"
        m = re.fullmatch(r"sub sp, sp, x(\d+)", a)
        if m: return "I3.subSp %s" % m.group(1)
        m = re.fullmatch(r"and x(\d+), x(\d+), #0xfffffffffffffff0", a)
        if m: return "I3.alnC %s %s" % m.groups()
        m = re.fullmatch(r"lsl x(\d+), x(\d+), #(\d+)", a)
        if m: return "I3.lslI %s %s %s" % m.groups()
        if re.fullmatch(r"bl \w+", a): return "I3.base (I2.bl 0)"
        raise SystemExit("写せない命令: " + a)
    return tr

def lean_text(lines, kinds, fn=None):
    ls = body_of(fn_lines(lines, fn))
    ins = []; lab = {}                       # ins: (text, comment, 行きたい印 or None)
    for a, l in ls:
        if a.endswith(":") : lab[a[:-1]] = len(ins)
        else: ins.append((a, l))
    pos = 0
    tot = int(re.search(r"#(\d+)\]", ins[1][0]).group(1))
    def off(a): return int(re.search(r"#(\d+)\]", a).group(1))
    def find(pred, s):
        for i in range(s, len(ins)):
            if pred(i): return i
        raise SystemExit("骨組みが見つからない: %d から" % s)
    out = ["bb (I.movi 9 0)", "bb (I.str 9 %d)" % tot]
    # 位置 → 出力する文字(置き物は 'PH')。まず骨組みの印を付ける
    kind = {}     # 命令の添字 → ('ld', 項番号, 段) など
    i = 2; items = []; cc = {}; ic = {}
    lds = {}
    for k, kd in enumerate(kinds):
        if kd == "str":
            e = find(lambda j: ins[j][0] == "ldr x9, [x29, #%d]" % tot and ins[j + 1][0] == "add x9, x9, x12", i)
            lds[(k, 0)] = (i, e); i = e + 3
        elif kd == "int":
            e = find(lambda j: re.fullmatch(r"add x9, x29, #\d+", ins[j][0]) and "綴りの終わり" in ins[j][1], i)
            lds[(k, 0)] = (i, e)
            mu = ins[e + 1][0].startswith("movz x13")
            sz = 23 if mu else 20
            ic[k] = (off(ins[e + sz][0]), off(ins[e + sz + 1][0]), int(re.search(r"#(\d+)", ins[e][0]).group(1)), "true" if mu else "false")
            i = e + sz + 5
        elif kd == "call":
            pass                                  # 数える段では何もしない(直に書かせる呼びは数に入らない)
        else:
            e = find(lambda j: ins[j][0].startswith("str x0, [x29, #") and "1 度だけ" in ins[j][1], i)
            lds[(k, 0)] = (i, e); cc[k] = off(ins[e][0]); i = e + 5
    fit = i
    hc = "call" in kinds
    slim = off(ins[fit + 1][0])
    if hc: cap = off(ins[fit + 5][0])
    ex = 2 if hc else 0
    sdest = off(ins[fit + 4 + ex][0]); scur = off(ins[fit + 5 + ex][0])
    i = fit + 6 + ex
    for k, kd in enumerate(kinds):
        if kd == "str":
            e = find(lambda j: ins[j][0] == "ldr x9, [x29, #%d]" % scur and ins[j + 1][0] == "mov x14, #0", i)
            lds[(k, 1)] = (i, e); i = e + 10
        elif kd == "int": i += 12
        elif kd == "call":
            e = find(lambda j: ins[j][0] == "ldr x9, [x29, #%d]" % scur and ins[j + 1][0].startswith("add x9, x9, x1, lsl"), i)
            lds[(k, 1)] = (i, e); i = e + 3
        else: i += 6
    res = i
    ph = {}                                   # 添字 → 置き物
    for (s, e) in lds.values():
        for j in range(s, e): ph[j] = True
    tr = make_tr(ins, lab, ph)
    got = [tr(j) for j in range(len(ins))]
    sh = 2 if any(a == "lsr x1, x1, #2" for a, _ in ins) else 0
    def phs(k, ph_):
        s, e = lds[(k, ph_)]; return "(Array.replicate %d (bb (I.movi 0 0)))" % (e - s)
    its = []
    for k, kd in enumerate(kinds):
        if kd == "str":
            if (lds[(k, 0)][1] - lds[(k, 0)][0]) != (lds[(k, 1)][1] - lds[(k, 1)][0]): raise SystemExit("読み込みの長さが段で違う")
            its.append("BIt.str %s 0 0" % phs(k, 0))
        elif kd == "int": its.append("BIt.int %s %d %d %d ⟨0, %s⟩" % ((phs(k, 0),) + ic[k]))
        elif kd == "call": its.append("BIt.call %s 0 [] (fun _ => none)" % phs(k, 1))
        else: its.append("BIt.chr %s %d 0" % (phs(k, 0), cc[k]))
    return sh, tot, scur, sdest, slim, (cap if hc else tot), "[" + ", ".join(its) + "]", "#[" + ", ".join(got) + "]"

def frame_text(lines, fn, kinds, nlv=False):
    """呼ばれる関数 `fn` の枠全体(`fnFrame`): `enter`(`stp x29,x30` + `mov x29,sp`)・仮引数の `str`・`str x8`・`str x15`・本体・`leave`(`ldp`)・`ret`。
`fnFrame ev' body = #[enter] ++ (ev' ++ (body ++ #[leave, ret]))` を本物の並びと比べる"""
    sh, tot, scur, sdest, slim, cap, its, got = lean_text(lines, kinds, fn)
    ls = [(re.sub(r"//.*", "", l).strip()) for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a]
    assert re.fullmatch(r"stp x29, x30, \[sp, #-\d+\]!", ls[1]) and ls[2] == "mov x29, sp", ls[:4]
    j = 3; ev = []
    while True:
        m = re.fullmatch(r"str x(\d+), \[x29, #(\d+)\]", ls[j])
        if not m or m.group(1) in ("8", "15"): break
        ev.append("bb (I.str %s %s)" % m.groups()); j += 1
    assert ls[j] == "str x8, [x29, #%d]" % sdest and ls[j + 1] == "str x15, [x29, #%d]" % slim, ls[j:j + 2]
    assert ls[-2].startswith("ldp x29, x30, [sp], #") and ls[-1] == "ret", ls[-2:]
    ex = "fnFrame (#[%s] ++ #[bb (I.str 8 %d), bb (I.str 15 %d)]) (buildCode %d %d %d %d %d %d %s) = #[I3.base I2.enter] ++ (#[%s] ++ #[bb (I.str 8 %d), bb (I.str 15 %d)]) ++ %s ++ #[I3.base I2.leave, I3.base I2.ret]" % (
        ", ".join(ev), sdest, slim, sh, tot, scur, sdest, slim, cap, its, ", ".join(ev), sdest, slim, got)
    if nlv:
        # 呼び先の鎖の 1 段 `NLv`(`stkFn_ok` の `c.G`)の枠 `fnFrame G.pre (G.body sh)` が実 asm の呼ばれる関数の全体と一致する
        assert len(ev) == 2 and ev[0].startswith("bb (I.str 0 ") and ev[1].startswith("bb (I.str 1 "), ev
        a_c, l_c = int(ev[0].split()[-1].rstrip(")")), int(ev[1].split()[-1].rstrip(")"))
        G = "(⟨%d, %d, %d, %d, %d, %d, %d, 0, 0, 0, 0, %s⟩ : NLv)" % (tot, scur, sdest, slim, cap, a_c, l_c, its)
        frame_text.last_G = (sh, G)
        rhs = ex.split(" = ", 1)[1]
        ex = "fnFrame (NLv.pre %s) (NLv.body %d %s) = %s" % (G, sh, G, rhs)
    return ex

def rec_frame_check(lines, fn):
    """自分を末尾でない位置で呼ぶ再帰の関数 `fn`(`g : n ? n < 1 : `a` / (g (n - 1)) `a``)の全体が `gFrame` と一致する。
本物の並び: `stp; mov x29,sp; str x0 [n]; str x8; str x15; ldr x9,[n]; mov x10,#1; cmp x9,x10; b.ge .L3`(枝の判定 `brGuard`)+ 底の枝(字面だけの `buildCode`: 器を作って置き場へ書く)
+ `b .L2` + `.L3:` 本体(`buildCode`、呼びの中身は置き物)+ `.L2:` `ldp; ret`。"""
    rl = [l for l in fn_lines(lines, fn) if re.sub(r"//.*", "", l).strip()]
    ls = [re.sub(r"//.*", "", l).strip() for l in rl]
    assert re.fullmatch(r"stp x29, x30, \[sp, #-\d+\]!", ls[1]) and ls[2] == "mov x29, sp", ls[:4]
    j = 3; ev = []
    while True:
        m = re.fullmatch(r"str x(\d+), \[x29, #(\d+)\]", ls[j])
        if not m or m.group(1) in ("8", "15"): break
        ev.append("bb (I.str %s %s)" % m.groups()); j += 1
    m8 = re.fullmatch(r"str x8, \[x29, #(\d+)\]", ls[j]); m15 = re.fullmatch(r"str x15, \[x29, #(\d+)\]", ls[j + 1]); assert m8 and m15, ls[j:j + 2]
    sdest, slim = int(m8.group(1)), int(m15.group(1))
    j += 2
    m = re.fullmatch(r"ldr x9, \[x29, #(\d+)\]", ls[j]); assert m, ls[j]
    a_c = int(m.group(1))
    assert ls[j + 1] == "mov x10, #1" and ls[j + 2] == "cmp x9, x10", ls[j + 1:j + 3]
    mg = re.fullmatch(r"b\.ge (\.L\d+)", ls[j + 3]); assert mg, ls[j + 3]
    j += 4
    assert ls[j] == "mov x9, #0", ls[j]                                  # 底の枝は字面だけの `buildCode`
    k = next(i for i in range(j, len(ls) - 1) if re.fullmatch(r"b \.L\d+", ls[i]) and ls[i + 1] == mg.group(1) + ":")
    lend = ls[k].split()[1]
    assert ls[k + 1] == mg.group(1) + ":" and ls[k + 2] == "mov x9, #0", ls[k:k + 3]     # `.L3:` が本体の頭
    assert ls[-3] == lend + ":" or ls[-2] == lend + ":", ls[-4:]
    assert ls[-2].startswith("ldp x29, x30, [sp], #") and ls[-1] == "ret", ls[-2:]
    fake = ["\tldp x29, x30, [sp], #0"]
    sh0, tot0, scur0, sd0, sl0, cap0, its0, got0 = lean_text(rl[j:k] + fake, ["str"], None)
    sh, tot, scur, sdest2, slim2, cap, its, got = lean_text(rl[k + 2:len(rl) - 2] + fake, ["call", "str"], None)
    assert (sh0, tot0, scur0, sd0, sl0) == (sh, tot, scur, sdest, slim) and sdest2 == sdest and slim2 == slim, (sh0, tot0, scur0, sd0, sl0)
    ev_s = ", ".join(ev)
    guard = "#[bb (I.ldr 9 %d), bb (I.movi 10 1), bb (I.cmpR 9 10), bb (I.bc Cond.ge (%s.size + 2))]" % (a_c, "(" + got0 + ")")
    blk0 = "buildCode %d %d %d %d %d %d %s" % (sh0, tot0, scur0, sd0, sl0, cap, its0)
    blk = "buildCode %d %d %d %d %d %d %s" % (sh, tot, scur, sdest, slim, cap, its)
    return ("gFrame %d (#[%s] ++ #[bb (I.str 8 %d), bb (I.str 15 %d)]) (%s) (%s) = #[I3.base I2.enter] ++ (#[%s] ++ #[bb (I.str 8 %d), bb (I.str 15 %d)]) ++ %s ++ %s ++ #[bb (I.b ((%s).size + 1))] ++ %s ++ #[I3.base I2.leave, I3.base I2.ret]"
            % (a_c, ev_s, sdest, slim, blk0, blk, ev_s, sdest, slim, guard, got0, got, got))

def self_bl_dist(lines, fn):
    """関数 `fn` の中の自分への `bl fn` の距離(頭の `stp`・`mov x29,sp` は `enter` 1 命令。ラベルは数えない)。頭へ戻る分なので負"""
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a][1:]
    assert re.fullmatch(r"stp x29, x30, \[sp, #-\d+\]!", ls[0]) and ls[1] == "mov x29, sp", ls[:2]
    body = [a for a in ls[2:] if not a.endswith(":")]
    ibl = [j + 1 for j, a in enumerate(body) if a == "bl " + fn]
    assert len(ibl) == 1, ibl
    return -ibl[0]

def l_frame_check(lines, fn, cb, ct, sh=3, var=False):
    """L(リスト)を返す再帰の関数 `fn`(`g : n ? n < 1 : 7 8 / (g (n - 1))~ 5`)の全体が `lFrame`(`SirZL.lean`)と一致する。
    実 asm の全命令を 1 つずつ Lean の形へ移して比べる(`bl` の距離 `t` は任意)。底の枝の要素 `cb`・本体の呼びの後の要素 `ct` は定数の並び"""
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a][1:]
    assert re.fullmatch(r"stp x29, x30, \[sp, #-\d+\]!", ls[0]) and ls[1] == "mov x29, sp", ls[:2]
    ins = [("ENTER", "")]; lab = {}
    for a in ls[2:]:
        if a.endswith(":"): lab[a[:-1]] = len(ins)
        else: ins.append((a, ""))
    tr = make_tr(ins, lab, {})
    out = []
    # 自分を呼ぶ `bl` の距離 = 関数の頭(ENTER は添字 0)へ戻る分。実 asm の並びから数え、Lean の `lT`(`SirZL.lean`)と一致することを見る
    ibl = [j for j, (a, _) in enumerate(ins) if a == "bl " + fn]
    assert len(ibl) == 1, ibl
    for j, (a, _) in enumerate(ins):
        if a == "ENTER": out.append("I3.base I2.enter")
        elif a.startswith("ldp x29, x30, [sp], #"): out.append("I3.base I2.leave")
        elif a == "ret": out.append("I3.base I2.ret")
        elif j == ibl[0]: out.append("I3.base (I2.bl (%d))" % (-j))
        else: out.append(tr(j))
    lst = lambda xs: "[" + ", ".join(str(x) for x in xs) + "]"
    # 底の要素に変数 `n` を含む形: `cb` の `None` が変数(目印 `varMark = 2^64`。`ldr x0,[x29,#16]` で読む)
    cb = [2 ** 64 if c is None else c for c in cb]
    return "example : lFrame %d %s %s (lT %d %s) = #[%s] := by decide +kernel\n" % (sh, lst(cb), lst(ct), sh, lst(cb), ", ".join(out))

def l_prog_check(lines, cb, ct, n, sh=3):
    """実 asm 全体(`g` → `h` → `_.main` の並び)が `lProg`(`SirZL.lean`。`lProgFinal` の対象)と一致する。
`g` は `l_frame_check`、`h` は `rec_caller_check`、`main` は `enter; mov x0,#n; bl h; ldp; ret` を 1 命令ずつ Lean の形へ移し、
`bl` の距離は実 asm の並びから数える(`h → g` は g の命令数 + 26 戻り、`main → h` は 37 戻る)。上界の定数は `c = |cb| + |ct|`、積の係数は `k = |ct|`"""
    cb = [2 ** 64 if c is None else c for c in cb]
    pos = {f: next(i for i, l in enumerate(lines) if l.strip() == f + ":") for f in ("g", "h", "_.main")}
    assert pos["g"] < pos["h"] < pos["_.main"], pos
    gtxt = l_frame_check(lines, "g", cb, ct, sh)
    garr = gtxt[gtxt.index("#[") + 2: gtxt.rindex("] := by")]
    gn = garr.count("), ") + garr.count("I3.") + 0  # 数え直しは下で行う
    # 命令数: トップレベルのカンマで数える
    def count(a):
        d = 0; c = 1
        for ch in a:
            if ch in "([": d += 1
            elif ch in ")]": d -= 1
            elif ch == "," and d == 0: c += 1
        return c
    F = count(garr)
    k = len(ct); c = len(cb) + k
    htxt = rec_caller_check(lines, "h", sh, "hCodeG")  # k = 1 は `lCode`(積なし 31 命令)、k ≥ 2 は `lCodeK`(積の 4 命令入り 35 命令)
    harr = htxt[htxt.index("#[") + 2: htxt.rindex("] := by")]
    assert count(harr) == (35 if k >= 2 else 31), count(harr)
    assert "I3.base (I2.bl t)" in harr
    blpos = (26 if k >= 2 else 22)
    harr = harr.replace("I3.base (I2.bl t)", "I3.base (I2.bl (%d))" % (-(F + blpos)))
    ml = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, "_.main")]
    ml = [a for a in ml if a][1:]
    assert re.fullmatch(r"stp x29, x30, \[sp, #-\d+\]!", ml[0]) and ml[1:] == ["mov x29, sp", "mov x0, #%d" % n, "bl h"] + [m for m in ml[4:]], ml
    assert ml[4].startswith("ldp x29, x30, [sp], #") and ml[5] == "ret" and len(ml) == 6, ml
    hl = 35 if k >= 2 else 31
    marr = "I3.base I2.enter, bb (I.movi 0 %d), I3.base (I2.bl (-%d)), I3.base I2.leave, I3.base I2.ret" % (n, hl + 2)
    lst = lambda xs: "[" + ", ".join(str(x) for x in xs) + "]"
    if k >= 2:
        return "example : lProg %d %d %d %s %s %d = #[%s, %s, %s] := by decide +kernel\n" % (c, k, sh, lst(cb), lst(ct), n, garr, harr, marr)
    return "example : lProg1 %d %d %s %s %d = #[%s, %s, %s] := by decide +kernel\n" % (c, sh, lst(cb), lst(ct), n, garr, harr, marr)

def rec_caller_check(lines, fn, sh, name="hCodeG"):
    """再帰する関数を呼ぶ呼び元 `fn`(`h : n ? ||g n||`)の全体が Lean の `hCode`(`hCaller_ok` の対象)と一致する。
本物の並び: `enter`・仮引数の写し(`str/ldr`)・上界(`mov x11,#c; ldr x9,[arg]; cmp x9,#0; b.ge; mov x9,#0; add x11,x11,x9`)・
置き場を取る前半(`stkPreL`)・`bl`・後半(`mov x9,x0; mov x0,x1; mov sp,x29`)・`ldp`・`ret`。命令ごとに Lean の形へ移して比べる(`bl` の距離 `t` は任意)"""
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a][1:]
    out = []; i = 0; lab = {}
    while i < len(ls):
        a = ls[i]
        if re.fullmatch(r"\.L\d+:", a): lab[a[:-1]] = len(out); i += 1; continue
        if re.fullmatch(r"stp x29, x30, \[sp, #-\d+\]!", a): assert ls[i + 1] == "mov x29, sp"; out.append("I3.base I2.enter"); i += 2; continue
        m = re.fullmatch(r"(str|ldr) x(\d+), \[x29, #(\d+)\]", a)
        if m: out.append("bb (I.%s %s %s)" % m.groups()); i += 1; continue
        m = re.fullmatch(r"mov x(\d+), #(\d+)", a)
        if m: out.append("bb (I.movi %s %s)" % m.groups()); i += 1; continue
        m = re.fullmatch(r"cmp x(\d+), #(\d+)", a)
        if m: out.append("bb (I.cmpI %s %s)" % m.groups()); i += 1; continue
        m = re.fullmatch(r"b\.ge (\.L\d+)", a)
        if m: out.append(("GE", m.group(1), len(out))); i += 1; continue
        m = re.fullmatch(r"add x(\d+), x(\d+), x(\d+)", a)
        if m: out.append("I3.addR %s %s %s" % m.groups()); i += 1; continue
        m = re.fullmatch(r"adds x(\d+), x(\d+), x(\d+)", a)
        if m: out.append("I3.addsC %s %s %s" % m.groups()); i += 1; continue
        m = re.fullmatch(r"umulh x(\d+), x(\d+), x(\d+)", a)
        if m: out.append("I3.umulh %s %s %s" % m.groups()); i += 1; continue
        m = re.fullmatch(r"mul x(\d+), x(\d+), x(\d+)", a)
        if m: out.append("bb (I.mul %s %s %s)" % m.groups()); i += 1; continue
        m = re.fullmatch(r"adrp x(\d+), [.\w]+", a)
        if m: out.append("bb (I.movi %s 0)" % m.group(1)); i += 1; continue
        m = re.fullmatch(r"add x(\d+), x(\d+), :lo12:[.\w]+", a)
        if m: out.append("I3.addI %s %s 0" % m.groups()); i += 1; continue
        m = re.fullmatch(r"b\.cs (\.L\d+)", a)
        if m: out.append(("CS", m.group(1), len(out))); i += 1; continue
        m = re.fullmatch(r"lsr x(\d+), x(\d+), #(\d+)", a)
        if m: out.append("I3.lsrI %s %s %s" % m.groups()); i += 1; continue
        m = re.fullmatch(r"cbnz x(\d+), (\.L\d+)", a)
        if m: out.append(("CB", m.group(1), m.group(2), len(out))); i += 1; continue
        m = re.fullmatch(r"b (\.L\d+)", a)
        if m: out.append(("B", m.group(1), len(out))); i += 1; continue
        if a == "mov x9, x11": out.append("bb (I.mov 9 11)"); i += 1; continue
        m = re.fullmatch(r"lsl x9, x11, #(\d+)", a)
        if m: out.append("I3.lslI 9 11 %s" % m.group(1)); i += 1; continue
        m = re.fullmatch(r"add x9, x9, #15", a)
        if m: out.append("I3.addI 9 9 15"); i += 1; continue
        if a == "and x9, x9, #0xfffffffffffffff0": out.append("I3.alnC 9 9"); i += 1; continue
        if a == "sub sp, sp, x9": out.append("I3.subSp 9"); i += 1; continue
        if a == "mov x8, sp": out.append("I3.spAdd 8 0"); i += 1; continue
        if a == "mov x15, x11": out.append("bb (I.mov 15 11)"); i += 1; continue
        if re.fullmatch(r"bl \w+", a): out.append("I3.base (I2.bl t)"); i += 1; continue
        m = re.fullmatch(r"mov x(\d+), x(\d+)", a)
        if m: out.append("bb (I.mov %s %s)" % m.groups()); i += 1; continue
        if a == "mov sp, x29": out.append("I3.spMov 29"); i += 1; continue
        if a.startswith("ldp x29, x30, [sp], #"): out.append("I3.base I2.leave"); i += 1; continue
        if a == "ret": out.append("I3.base I2.ret"); i += 1; continue
        raise AssertionError("未対応の命令: " + a)
    res = []
    for k, o in enumerate(out):
        if isinstance(o, tuple):
            if o[0] == "GE":
                _, l, at = o; assert lab[l] - at == 2, (l, lab[l], at)
                res.append("bb (I.bc Cond.ge 2)")
            elif o[0] == "CS": res.append("I3.bhs %d" % (lab[o[1]] - o[2]))
            elif o[0] == "CB": res.append("I3.cbnzF %s %d" % (o[1], lab[o[2]] - o[3]))
            else: res.append("bb (I.b %d)" % (lab[o[1]] - o[2]))
        else: res.append(o)
    return "example (t : Int) : %s %d t = #[%s] := by rfl\n" % (name, sh, ", ".join(res))

def int_call_check(lines, fn):
    """再帰する関数 `fn` の自己呼びの中身(`書く位置` の保存の次から `ldr x9,[書く位置]; add x9,x9,x1,lsl` の前まで)が
Lean の `pre0 ++ intCall n arg (callSite args scur cap t)` と一致する。`pre0` は実引数の器の写し(あれば)、`args` は呼び先へ渡す実引数の読み込み。
Int の実引数の計算(`subs`・`csel … vs`)・`__` の判定・`bl`・`b +3`・`x0 = x1 = 0` までが `intCall_ok` の形そのもの。"""
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a]
    st = next(i for i, a in enumerate(ls) if a.startswith("bl ")) 
    # 書く位置の保存(`str x9, [x29, #sc]` の直前が `ldr x9, [x29, #sd]`)のうち、`bl` の直前のもの
    k = max(i for i in range(st) if re.fullmatch(r"str x9, \[x29, #\d+\]", ls[i]) and re.fullmatch(r"ldr x9, \[x29, #\d+\]", ls[i - 1]))
    sc = int(re.search(r"#(\d+)", ls[k]).group(1))
    en = next(i for i in range(st, len(ls)) if ls[i] == "ldr x9, [x29, #%d]" % sc and ls[i + 1].startswith("add x9, x9, x1, lsl"))
    reg = ls[k + 1:en]
    lab = {}; ins = []
    for a in reg:
        if re.fullmatch(r"\.L\d+:", a): lab[a[:-1]] = len(ins)
        else: ins.append(a)
    lab_end = len(ins)
    out = []
    for i, a in enumerate(ins):
        m = re.fullmatch(r"(str|ldr) x(\d+), \[x29, #(\d+)\]", a)
        if m: out.append("bb (I.%s %s %s)" % m.groups()); continue
        m = re.fullmatch(r"mov x(\d+), #(\d+)", a)
        if m: out.append("bb (I.movi %s %s)" % m.groups()); continue
        m = re.fullmatch(r"mov x(\d+), x(\d+)", a)
        if m: out.append("bb (I.mov %s %s)" % m.groups()); continue
        m = re.fullmatch(r"movz x(\d+), #0x8000, lsl #48", a)
        if m: out.append("bb (I.movz %s)" % m.group(1)); continue
        m = re.fullmatch(r"subs x(\d+), x(\d+), x(\d+)", a)
        if m: out.append("bb (I.subs %s %s %s)" % m.groups()); continue
        m = re.fullmatch(r"csel x(\d+), x(\d+), x(\d+), vs", a)
        if m: out.append("bb (I.csel %s %s %s Cond.vs)" % m.groups()); continue
        m = re.fullmatch(r"cmp x(\d+), x(\d+)", a)
        if m: out.append("bb (I.cmpR %s %s)" % m.groups()); continue
        m = re.fullmatch(r"b\.eq (\.L\d+)", a)
        if m: out.append("bb (I.bc Cond.eq %d)" % (lab[m.group(1)] - i)); continue
        m = re.fullmatch(r"b (\.L\d+)", a)
        if m: out.append("bb (I.b %d)" % (lab.get(m.group(1), lab_end) - i)); continue
        if re.fullmatch(r"bl \w+", a): out.append("I3.base (I2.bl t)"); continue
        raise AssertionError("未対応の命令: " + a)
    i0 = next(i for i in range(len(ins) - 1) if re.fullmatch(r"ldr x0, \[x29, #\d+\]", ins[i]) and ins[i + 1] == "mov x9, x0")
    n_c = int(re.search(r"#(\d+)", ins[i0]).group(1))
    ia = next(i for i, a in enumerate(ins) if re.fullmatch(r"str x0, \[x29, #\d+\]", a) and i > i0)
    arg_c = int(re.search(r"#(\d+)", ins[ia]).group(1))
    ib = next(i for i, a in enumerate(ins) if a.startswith("b.eq"))
    ibl = next(i for i, a in enumerate(ins) if a.startswith("bl "))
    scur_c = int(re.search(r"#(\d+)", ins[ibl - 2]).group(1)); cap_c = int(re.search(r"#(\d+)", ins[ibl - 1]).group(1))
    assert scur_c == sc, (scur_c, sc)
    args = out[ib + 1:ibl - 2]
    pre0 = out[:i0]
    lhs = ("#[%s] ++ " % ", ".join(pre0) if pre0 else "") + "intCall %d %d (callSite #[%s] %d %d t)" % (n_c, arg_c, ", ".join(args), scur_c, cap_c)
    t0 = "(-5 : Int)"       # `bl` の距離は任意(ここでは決定可能にするため具体の値)
    return "example : %s = #[%s] := by decide +kernel\n" % (lhs.replace("callSite", "callSite").replace(" t)", " %s)" % t0), ", ".join(out).replace("(I2.bl t)", "(I2.bl %s)" % t0))

def call_site_check(lines, fn, kinds):
    """呼び元 `fn` の呼びの末尾が `callSite` の `ldr x8,[scur]`・`ldr x15,[cap]`・`bl` であること"""
    sh, tot, scur, sdest, slim, cap, its, got = lean_text(lines, kinds, fn)
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a]
    k = [i for i, a in enumerate(ls) if a.startswith("bl ")]
    assert k, "bl が無い"
    for i in k:
        assert ls[i - 2] == "ldr x8, [x29, #%d]" % scur and ls[i - 1] == "ldr x15, [x29, #%d]" % cap, ls[i - 2:i + 1]
        # 実引数列は Lean の `argsCode p q u v`(`ldr x0,[p]; ldr x1,[q]; str x0,[u]; str x1,[v]; ldr x0,[u]; ldr x1,[v]`)そのもの
        m = [re.fullmatch(r"(ldr|str) x([01]), \[x29, #(\d+)\]", a) for a in ls[i - 8:i - 2]]
        assert all(m), ls[i - 8:i - 2]
        ops = [(g.group(1), g.group(2)) for g in m]
        assert ops == [("ldr", "0"), ("ldr", "1"), ("str", "0"), ("str", "1"), ("ldr", "0"), ("ldr", "1")], ops
        cp, cq, cu, cv, cu2, cv2 = [int(g.group(3)) for g in m]
        assert cu == cu2 and cv == cv2 and cu != cv and cp != cq, (cp, cq, cu, cv)
    return len(k)

def layout_check(lines):
    """全体の並び(`FnEnv_of_layout`・`FnEnvOn_of_layout`): プログラム全体の命令列で、各 `bl X` の相対距離 `t` が `X` の実際の置き場 `g` から
`t = g - (b0 + 6 + 2)`(`b0` は呼び元の命令列の先頭)になっていること、`g` が関数の入り(`stp x29, x30`)であること、
`bl` の相対距離まで込めた呼び元の 9 命令の並びが、その呼び元の関数の範囲の中でただ 1 つ(`FnEnvOn_of_layout` の `huniq`)であることを確かめ、
Lean の等式の例を返す。別の関数に同じ並びがあってもよい(`FnEnv` は呼びの位置ごと)"""
    ins = []; lab = {}; fn_of = []; cur = None
    for l in lines:
        a = re.sub(r"//.*", "", l).strip()
        if not a: continue
        if a.endswith(":"):
            lab[a[:-1]] = len(ins)
            if not a.startswith(".L") and not a.startswith("."): cur = a[:-1]
            continue
        if a.startswith("."): continue
        ins.append(a); fn_of.append(cur)
    rel = []
    for i, a in enumerate(ins):
        m = re.fullmatch(r"bl (\S+)", a)
        if not m: continue
        g = lab[m.group(1)]
        assert ins[g].startswith("stp x29, x30, [sp, #-") and ins[g + 1] == "mov x29, sp", (m.group(1), ins[g:g + 2])
        rel.append((i - 8, i, g, g - i))
    wins = [(fn_of[i], tuple(ins[b0:i]) + ("bl %+d" % t,)) for b0, i, g, t in rel]
    out = []
    for (b0, i, g, t), w in zip(rel, wins):
        assert wins.count(w) == 1, "呼び元の並びが同じ関数の中で重複: " + repr(w)
        out.append("example : (%d : Int) = (%d : Int) - ((%d + 6 + 2 : Nat) : Int) := by decide\n" % (t, g, b0))
    return out

def multi_call_shape(lines, fn="f"):
    """1 つの関数に呼びが 2 つ以上あるとき、`sign_asm.py` は `buildCode`(`gen_build_str`)でなく、呼びごとに `sub sp`・`mov x8, sp` で
置き場をスタックに取る別の道を通る。`buildMixedCalls_ok` が扱う形(置き場は `[scur]` から読む)とは違うので、いまは実 asm と照合できない。
その違い(`bl` の前が `mov x8, sp`)を確かめて、限界として固定する"""
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a]
    k = [i for i, a in enumerate(ls) if a.startswith("bl ") and a != "bl " + fn]
    assert len(k) >= 2
    for i in k:
        assert ls[i - 2] == "mov x8, sp" and ls[i - 1].startswith("mov x15, "), ls[i - 3:i + 1]
        assert not any(a.startswith("ldr x8, [x29") for a in ls[i - 3:i]), ls[i - 3:i + 1]
    return len(k)

def stk_whole_check(lines, sh, fn="f"):
    """スタックに置き場を取る道の関数全体(`stkBuildCode`・`stkCntBlk`・`stkWrBlk`): 呼びが 2 つの関数 `fn` の `mov x9, #0` から `.L3` の前までの
実 asm の全命令が、`stkBuildCode` に呼びごとの `stkCntBlk`(実引数の列は実 asm のまま)・`stkWrBlk` を渡したものと `rfl` で一致する例を返す。
`bl` の距離は `layout_check` の領分なので、ここでは 0 に揃える"""
    ls = body_of(fn_lines(lines, fn))
    ins = []; lab = {}
    for a, l in ls:
        if a.endswith(":"): lab[a[:-1]] = len(ins)
        else: ins.append((a, l))
    tr = make_tr(ins, lab, set())
    def off(a): return int(re.search(r"#(\d+)\]", a).group(1))
    tot = off(ins[1][0])
    cnts = []; rps = []; intidx = set(); i0 = 2; extra = []; scs = []; ncall = 0; has_int = False
    GG = "G := ⟨0,0,0,0,0,0,0,0,0,0,0,[]⟩, R := [], ob := [], sr := fun _ => none"
    while not ins[i0][0].startswith("ldr x9,"):
        if ins[i0][0].startswith("ldr x11,") and ins[i0 + 1][0].startswith("ldr x12,"):
            # 変数の文字列の項(`varBlk`): `ldr x11,[rp]; ldr x12,[rl]` + 長さを足す 3 命令
            rp, rl = off(ins[i0][0]), off(ins[i0 + 1][0]); rps.append((rp, rl))
            assert [ins[i0 + k][0].split()[0] for k in range(2, 5)] == ["ldr", "add", "str"]
            scs.append("{ isVar := true, lit := false, isInt := false, la := 0, ll := 0, p := 0, q := 0, u := 0, v := 0, d := 0, els := [], rp := %d, rl := %d, t := 0, g := 0, %s }" % (rp, rl, GG))
            cnts.append("varBlk %d %d %d" % (tot, rp, rl))
            i0 += 5
            continue
        if ins[i0][0].startswith("mov x0, #") and ins[i0 + 1][0].startswith("add x9, x29, #"):
            # 定数の整数の項(`cntBlk` の `BIt.int`): `mov x0,#n` + 綴り(`spellCode en`、20 命令)+ `str x9,[c0]; str x12,[c1]` + 長さを足す 3 命令。
            # 書く段は ascii は `copyBytesCode`、utf32 は綴りを 1 文字 4 バイトへ広げる `copyBytesNCode`(`stkWrBlkI`)
            n = int(ins[i0][0].split("#")[1]); en = int(ins[i0 + 1][0].split("#")[1])
            e = i0 + 1 + 20 - 1 + 1                      # 綴りの終わりの次(`spellCode` は 20 命令で `mov x0,#n` の次から)
            c0, c1 = off(ins[e][0]), off(ins[e + 1][0])
            assert ins[e][0].startswith("str x9,") and ins[e + 1][0].startswith("str x12,")
            assert [ins[e + k][0].split()[0] for k in range(2, 5)] == ["ldr", "add", "str"]
            assert off(ins[e + 2][0]) == tot and off(ins[e + 4][0]) == tot
            has_int = True
            scs.append("{ isVar := true, lit := false, isInt := true, la := %d, ll := 0, p := 0, q := 0, u := 0, v := 0, d := 0, els := [], rp := %d, rl := %d, t := %d, g := 0, %s }" % (
                en, c0, c1, n, GG.replace("ob := []", "ob := widenL %d ((spl ⟨BitVec.ofInt 64 %d, false⟩).map (fun n => BitVec.ofNat 8 n))" % (2 ** sh, n))))
            cnts.append("cntBlk %d (BIt.int #[bb (I.movi 0 %d)] %d %d %d ⟨BitVec.ofInt 64 %d, false⟩)" % (tot, n, c0, c1, en, n))
            intidx.add(len(rps))
            rps.append((c0, c1))
            i0 = e + 5
            continue
        if ins[i0][0].startswith("adrp x11,"):
            # 定数の文字列の項(`litBlk`): `adrp x11; add x11,:lo12; mov x12,#l` + 長さを足す 3 命令
            assert ins[i0 + 1][0].startswith("add x11, x11, :lo12:") and ins[i0 + 2][0].startswith("mov x12, #")
            assert [ins[i0 + k][0].split()[0] for k in range(3, 6)] == ["ldr", "add", "str"]
            ll = int(ins[i0 + 2][0].split("#")[1])
            scs.append("{ isVar := true, lit := true, isInt := false, la := 0, ll := %d, p := 0, q := 0, u := 0, v := 0, d := 0, els := [], rp := %d, rl := %d, t := 0, g := 0, %s }" % (ll, 1000 + 2 * len(scs), 1001 + 2 * len(scs), GG))  # rp・rl は使われないダミーの空きセル(互いに素)
            cnts.append("litBlk %d 0 %d" % (tot, ll))
            rps.append(("lit", ll))
            i0 += 6
            continue
        chlit = ins[i0][0].startswith("mov x0, #") and ins[i0 + 1][0].startswith("str x0, [x29, #") and ins[i0 + 2][0].startswith("cbz x0,")   # 定数の文字 `0u61`
        # 文字の項は、`bl` より前に `cbz x0,`(U+0000 は並びから消える)が来る(呼びの塊には来ない)。読み込み列は添字の式ごとに長さが違う
        jz0 = next((i for i in range(i0, len(ins)) if ins[i][0].startswith("cbz x0,")), None)
        b0 = next((i for i in range(i0, len(ins)) if ins[i][0].startswith("bl ")), len(ins))
        if chlit or (jz0 is not None and jz0 < b0 and ins[jz0 - 1][0].startswith("str x0, [x29, #")):
            # 文字の項 `(t ' i)`(`cntBlk` の `BIt.chr`): 読み込み列 `ld`(添字を `x11` に置き、符号つきの範囲検査 `cmp; b.ge; add`・上の検査 `cmp; b.hs` で `ldrb`、外れたら `mov x0,#0`)
            # + `str x0,[cc]; cbz x0,..; ldr x9,[tot]; add x9,x9,#1; str x9,[tot]`。書く段は `blockS`(`cc` の文字が 0 でなければ 1 文字を書く)
            jz = next(i for i in range(i0, len(ins)) if ins[i][0].startswith("cbz x0,"))
            assert ins[jz - 1][0].startswith("str x0,")
            cc = off(ins[jz - 1][0])
            assert [ins[jz + 1][0].split()[0], ins[jz + 2][0], ins[jz + 3][0].split()[0]] == ["ldr", "add x9, x9, #1", "str"] and off(ins[jz + 1][0]) == tot and off(ins[jz + 3][0]) == tot
            assert lab[ins[jz][0].split()[-1]] == jz + 4
            ld = ", ".join(tr(j) for j in range(i0, jz - 1))
            chv = int(ins[i0][0].split("#")[1].split()[0]) if chlit else 0
            scs.append("{ isVar := true, lit := true, isInt := false, la := 0, ll := %d, p := 0, q := 0, u := 0, v := 0, d := 0, els := [], rp := %d, rl := %d, t := 0, g := 0, isChr := true, ch := %d, ld := #[%s], %s }" % (1 if chv else 0, cc, 1001 + 2 * len(scs), chv, ld, GG))
            cnts.append("cntBlk %d (BIt.chr #[%s] %d %d)" % (tot, ld, cc, chv))
            rps.append(("chr", cc))
            i0 = jz + 4
            continue
        b = next(i for i in range(i0, len(ins)) if ins[i][0].startswith("bl "))
        ncall += 1
        a_ = ", ".join(tr(j) for j in range(i0, b - 6))
        # 実引数の列(argsCode)+ 上界(boundL)と一致する例
        cells = [off(ins[i0 + k][0]) for k in range(6)]
        assert [ins[i0 + k][0].split()[0] for k in range(6)] == ["ldr", "ldr", "str", "str", "ldr", "ldr"]
        assert ins[i0 + 6][0] == "mov x11, #0" and ins[i0 + 7][0] == "mov x16, #0"
        els_ = []; dd = None; j = i0 + 8
        while ins[j][0].startswith("ldr x9,"):          # 器ごとの検査入りの 7 命令(`bndG`)
            els_.append(off(ins[j][0])); dd = int(ins[j + 1][0].split("#")[1])
            assert ins[j + 2][0].startswith("umulh x12, x9, x10") and ins[j + 3][0].startswith("cbnz x12,") and ins[j + 4][0] == "mul x9, x9, x10" and ins[j + 5][0] == "adds x11, x11, x9" and ins[j + 6][0].startswith("b.cs "); j += 7
        assert ins[j][0] == "lsr x9, x11, #40" and ins[j + 1][0].startswith("cbnz x9,") and j + 2 == b - 6, (j, b)
        extra.append("example : (argsCode %d %d %d %d ++ (boundL %d [%s]).toArray) = #[%s] := by rfl\n" % (
            cells[0], cells[1], cells[2], cells[3], dd, ", ".join(map(str, els_)), a_))
        rp, rl = off(ins[b + 6][0]), off(ins[b + 7][0]); rps.append((rp, rl))
        scs.append("{ isVar := false, lit := false, isInt := false, la := 0, ll := 0, p := %d, q := %d, u := %d, v := %d, d := %d, els := [%s], rp := %d, rl := %d, t := 0, g := 0, %s }" % (
            cells[0], cells[1], cells[2], cells[3], dd, ", ".join(map(str, els_)), rp, rl, GG))
        cnts.append("stkCntBlk %d %d %d %d 0 #[%s]" % (sh, tot, rp, rl, a_))
        i0 = b + 11
    assert ncall >= 2
    fit = i0
    slim = off(ins[fit + 1][0]); sdest = off(ins[fit + 4][0]); scur = off(ins[fit + 5][0])
    wrs = [("SItem.wblk %d %d ⟨#[], 0, 0, 0, true, true, 0, 0, false, true, %d, 0⟩" % (sh, scur, rl)) if rp == "chr" else
           ("SItem.wblk %d %d ⟨#[], 0, 0, 0, true, true, 0, %d, false, false, 0, 0⟩" % (sh, scur, rl)) if rp == "lit" else
           ("stkWrBlkI %d %d %d %d" % (sh, scur, rp, rl)) if i in intidx else ("stkWrBlk %d %d %d %d" % (sh, scur, rp, rl)) for i, (rp, rl) in enumerate(rps)]
    end = lab[".L3"]
    got = ", ".join(tr(j) for j in range(0, end))
    # エピローグ: `.L3` の先頭が `mov sp, x29`(`stkBuildEpi_ok` の `spMov 29`)で、本体は `x29` を書かない(`mov x29, sp` は入りだけ)
    full = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    full = [a for a in full if a]
    assert full[-4] == ".L3:" and full[-3] == "mov sp, x29" and full[-2].startswith("ldp x29, x30, [sp], #") and full[-1] == "ret", full[-4:]
    for a, _ in ins:
        if a in ("mov x29, sp",) or a.startswith("stp x29") or a.startswith("ldp x29"): continue
        assert not re.match(r"(mov|add|sub|ldr|and|lsl|lsr|mul|udiv|movz|movk|mvn|neg|csel|cneg) x29\b", a), "x29 を書く命令: " + a
    first = "example : stkBuildCode %d %d %d %d %d (%s) (%s) = #[%s] := by rfl\n" % (
        sh, tot, scur, sdest, slim, " ++ ".join(cnts), " ++ ".join(wrs), got) + "example : %s = I3.spMov 29 := rfl\n" % tr(end)
    if has_int:
        # 整数の項(`isInt := true` の `SCall`)を含む呼びの列 `cs` から組んだ `stkBuildCode`(`SCall.item` の `a` は `#[bb (I.movi 0 t)]`)が、実 asm の全命令と一致する。
        # 項が多く `rfl` の展開が重いので、命令の等号を決定可能にして kernel に決めさせる
        return "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n" + (first + (
            "example : stkBuildCode %d %d %d %d %d (stkCntCode %d %d (([%s] : List SCall).map SCall.item)) (stkWrCode %d %d (([%s] : List SCall).map SCall.item)) = #[%s] := by rfl\n" % (
                sh, tot, scur, sdest, slim, sh, tot, ", ".join(scs), sh, scur, ", ".join(scs), got)) + struct_ex(scs, tot, scur, sdest, slim) + int_ex(scs, sh)).replace(" := by rfl", " := by decide +kernel")
    return first + (
        # `stkFn_ok` の呼びの列 `cs`(`SCall`)から組んだ `stkBuildCode`(`cs.map SCall.item`)が、実 asm の全命令と `rfl` で一致する
        "example : stkBuildCode %d %d %d %d %d (stkCntCode %d %d (([%s] : List SCall).map SCall.item)) (stkWrCode %d %d (([%s] : List SCall).map SCall.item)) = #[%s] := by rfl\n" % (
            sh, tot, scur, sdest, slim, sh, tot, ", ".join(scs), sh, scur, ", ".join(scs), got)) + "".join(extra) + struct_ex(scs, tot, scur, sdest, slim)

def struct_ex(scs, tot, scur, sdest, slim):
    """`stkFn_ok` の置き場所の前提(セルの素・一時セル・保護するセル)が、実 asm のセルの値で成り立つことの例(前提が空でない証拠)。
鎖・足跡・桁あふれなど呼び先に関わる前提は含めない"""
    cs = "([%s] : List SCall)" % ", ".join(scs)
    return ("example : let cs := %s; let tot := %d; let scur := %d; let sdest := %d; let slim := %d;\n"
            "    (∀ c ∈ cs, c.rp ≠ c.rl ∧ c.rp ≠ tot ∧ c.rl ≠ tot ∧ ¬ SCall.W cs c.rp ∧ ¬ SCall.W cs c.rl ∧ ¬ SCall.W cs tot) ∧\n"
            "    (∀ c ∈ cs, c.rp ≠ scur ∧ c.rl ≠ scur ∧ c.rp ≠ slim ∧ c.rl ≠ slim ∧ c.rp ≠ sdest ∧ c.rl ≠ sdest) ∧\n"
            "    (¬ SCall.W cs slim ∧ ¬ SCall.W cs sdest) ∧\n"
            "    (cs.map SCall.item).Pairwise (fun a b : SItem => (a.cw ∨ b.cw) → a.rp ≠ b.rp ∧ a.rp ≠ b.rl ∧ a.rl ≠ b.rp ∧ a.rl ≠ b.rl) ∧\n"
            "    (∀ c ∈ cs, c.isVar = false → c.u ≠ c.v) ∧ (∀ c ∈ cs, c.isVar = false → tot ≠ c.u ∧ tot ≠ c.v) ∧\n"
            "    (∀ c ∈ cs, ∀ k, c.S k → ¬ SCall.W cs k ∧ k ≠ tot ∧ ∀ c' ∈ cs, c'.isVar = false → k ≠ c'.rp ∧ k ≠ c'.rl) := by\n"
            "  intro cs tot scur sdest slim\n"
            "  simp [cs, tot, scur, sdest, slim, SCall.W, SCall.S, SCall.item, SItem.cw]\n") % (cs, tot, scur, sdest, slim)

def int_ex(scs, sh):
    """整数の呼びを含む `cs` で、`stkFn_ok` の整数の呼びの前提(`hvI`・`hshI`・`hobI`・`henI`・`hsrI`・`hdrI` の後半・`hLn`・`hdD`)が、
実 asm の値で成り立つことの例(前提が空でない証拠)。`hdD`(綴りの範囲 `[en - 長さ, en)` が整数の項どうしで重ならない)は
`SItem.drB` を `decide +kernel` で決めて `drB_sound` で出す。`hdrI` の前半(綴りの範囲が入口の `sp` 以上)は実行時の前提なので含めない"""
    cs = "([%s] : List SCall)" % ", ".join(scs)
    n = len(scs)
    return ("example : let cs := %s;\n"
            "    (∀ c ∈ cs, c.isInt = true → c.isVar = true ∧ c.lit = false) ∧ (∀ c ∈ cs, c.isInt = true → %d = 0 ∨ %d = 2) ∧\n"
            "    (∀ c ∈ cs, c.isInt = true → c.ob = widenL %d ((spl ⟨BitVec.ofInt 64 c.t, false⟩).map (fun n => BitVec.ofNat 8 n))) ∧\n"
            "    (∀ c ∈ cs, c.isInt = true → 21 ≤ c.item.en ∧ c.item.en < 2 ^ 63 ∧ c.item.dl ≤ c.item.en ∧ c.item.dl < 2 ^ 50) ∧\n"
            "    cs.length * 2 ^ 50 < 2 ^ 64 ∧ (cs.map SCall.item).Pairwise (fun a b : SItem => SItem.drB a b = true) := by\n"
            "  intro cs\n  decide +kernel\n") % (cs, sh, sh, 2 ** sh) + (
            "example : let cs := %s;\n"
            "    (∀ c ∈ cs, ∀ k, c.sr k = none) ∧ (cs.map SCall.item).Pairwise (fun a b : SItem => ∀ k, a.dr k → ¬ b.dr k) := by\n"
            "  intro cs\n  refine ⟨?_, ?_⟩\n"
            "  · intro c hc k\n    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc\n    rcases hc with %s <;> rfl\n"
            "  · have h : (cs.map SCall.item).Pairwise (fun a b : SItem => SItem.drB a b = true) := by decide +kernel\n"
            "    exact h.imp (fun h => SItem.drB_sound _ _ h)\n") % (cs, " | ".join(["rfl"] * n))

def chain_ex(lines, fn, kinds):
    """呼ばれる関数 `fn`(本体が変数の文字列の項だけ)の鎖 `[G]` が、実 asm のセルの値で `ChainOk`(`stkFn_ok` の `hC`)を満たす例。
`G` の項は `ldr x11,[a]; ldr x12,[l]` の読み込みで、先頭・長さは仮引数のセルの値 `V0`・`V1`。呼びが無いので鎖は 1 段。
`cap`・`u2`・`v2` は使われないダミーの空きセル(互いに素)"""
    assert all(k == "str" for k in kinds), kinds
    sh, tot, scur, sdest, slim, cap, its, got = lean_text(lines, kinds, fn)
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a]
    m0 = re.fullmatch(r"str x0, \[x29, #(\d+)\]", ls[3]); m1 = re.fullmatch(r"str x1, \[x29, #(\d+)\]", ls[4])
    a_c, l_c = int(m0.group(1)), int(m1.group(1))
    ld = "#[bb (I.ldr 11 %d), bb (I.ldr 12 %d)]" % (a_c, l_c)
    items = ", ".join("BIt.str %s V0 V1" % ld for _ in kinds)
    G = "(⟨%d, %d, %d, %d, 1000, %d, %d, 1001, 1002, 0, 0, [%s]⟩ : NLv)" % (tot, scur, sdest, slim, a_c, l_c, items)
    return ("example (V0 V1 : W) : ChainOk %d V0 V1 [%s] := by\n"
            "  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, ?_⟩\n"
            "  · intro it hit\n"
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit\n"
            "    rcases hit with rfl | rfl <;> exact ldStrMem_ok _ _ %d %d (Or.inl rfl) (Or.inr rfl) (by decide)\n"
            "  all_goals first | (intros; simp_all; done) | (intros; simp_all; omega) | (intros; simp_all [FrC]; done) | (simp [ccs]; done) | (simp [IntDisj]; done)\n") % (sh, G, a_c, l_c) + (
            # 足跡 `hFrK` と入口の条件 `hPrK`(`K ≤ D ≤ sp` の置き場 `D` で成り立つ。入力の文字列が `K` より下にあるとき)も、同じ `G` で満たせる
            "example (V0 V1 : W) (K sp0 : Nat) (hs : V0.toNat + V1.toNat * %d ≤ K) (hsp : sp0 + %d * V1.toNat + %d < 2 ^ 64) :\n"
            "    let G := %s\n"
            "    (∀ k, FrC [G] k → k < K) ∧ (∀ D, K ≤ D → D ≤ sp0 → PrC %d [G] D) := by\n"
            "  intro G\n  refine ⟨?_, ?_⟩\n  · intro k hk\n    simp [FrC, IntBuf, G] at hk\n"
            "  · intro D hD hDs\n    simp [PrC, NestPr, FrC, LeafPr, G, tw]\n    refine ⟨by omega, ?_⟩\n    intro ld s l _ h2 h3\n    subst h2 h3\n    omega\n") % (
            2 ** sh, len(kinds) * 2 ** sh, 2 ** sh, G, sh) + (
            # 結果の列 `ob`(`hobsr`・`hob`): 呼び先の結果は文字列 `V0`・`V1` を項の数だけ並べたもの(`strOb`)で、頼る `hb` の番地は `strSr`
            "example (V0 V1 : W) (hb0 : Nat → BitVec 8) :\n"
            "    let G := %s\n"
            "    (∀ hb : Nat → BitVec 8, (∀ k v, strSr %d hb0 V0 V1 k = some v → hb k = v) → outB %d hb G.items = strOb %d hb0 V0 V1 %d) ∧\n"
            "    (strOb %d hb0 V0 V1 %d).length = tw G.items * 2 ^ %d := by\n"
            "  intro G\n"
            "  have hit : ∀ it ∈ G.items, ∃ ld, it = BIt.str ld V0 V1 := by\n"
            "    intro it h; simp only [G, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact ⟨_, rfl⟩\n"
            "  exact ⟨fun hb h => strOb_outB %d hb0 V0 V1 G.items hit hb h, strOb_length %d hb0 V0 V1 G.items hit⟩\n") % (
            G, sh, sh, sh, len(kinds), sh, len(kinds), sh, sh, sh) + (
            # 実行時の算術の前提(`hd`・`hlen0`・`hBmax0`): `g` を呼ぶ呼び(`d = 項の数`・食う器は長さのコピー `v`)は、入力の長さ `V1 × 項の数 < 2^40` だけで満たされる
            "example (x0 : HSt) (p q u v : Nat) (huv : u ≠ v) (V0 V1 : W) (hq : x0.s.m q = V1) (hb : V1.toNat * %d < 2 ^ 40) :\n"
            "    let G := %s\n"
            "    let c : SCall := { isVar := false, lit := false, isInt := false, la := 0, ll := 0, p := p, q := q, u := u, v := v, d := %d, els := [v], rp := 0, rl := 0, t := 0, g := 0, G := G, R := [], ob := [], sr := fun _ => none }\n"
            "    c.d < 2 ^ 40 ∧ (tw c.G.items ≤ c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum ∧\n"
            "      c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum < 2 ^ 40) ∧\n"
            "    c.d * (c.els.map (fun e => (mEff c.p c.q c.u c.v x0 e).toNat)).sum * 2 ^ %d + 15 ≤ 2 ^ 52 + 15 := by\n"
            "  intro G c\n"
            "  have hit : ∀ it ∈ c.G.items, ∃ ld, it = BIt.str ld V0 V1 := by\n"
            "    intro it h; simp only [c, G, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact ⟨_, rfl⟩\n"
            "  exact strCall_arith %d (by decide) x0 c %d V0 V1 v hit rfl rfl rfl (by show mEff p q u v x0 v = V1; simp [mEff, Ne.symm huv, hq]) (by omega) hb\n") % (
            len(kinds), G, len(kinds), sh, sh, len(kinds))

def stk_layout_ex(lines, fn="f"):
    """プログラム全体の並び(`hG`・`hg'`): 関数 `fn` の各呼び `bl X`(スタックの道)について、
(1) `hg'` の `b + args.size + 6 + t = g`: `bl` の位置 `i`(= `b + args.size + 6`、`b` は実引数の列の先頭)に相対距離 `t = g - i` を足すと、
`X` の入り(`stp x29, x30`)の位置 `g` になる。(2) `hG`: 呼び先の枠 `fnFrame G.pre (G.body sh)` が、`g` より前の命令列 `A`(`A.size = g`)の直後に置かれていれば、
全体の命令列 `A ++ 枠 ++ C` の `g + k` の位置にある(`frame_in_prog`)。`g` は実 asm の命令の通し番号"""
    ins = []; lab = {}
    for l in lines:
        a = re.sub(r"//.*", "", l).strip()
        if not a: continue
        if a.endswith(":"): lab[a[:-1]] = len(ins); continue
        if a.startswith("."): continue
        ins.append(a)
    out = []; seen = set()
    f0 = lab[fn]; fend = min([v for k, v in lab.items() if v > f0 and not k.startswith(".")] + [len(ins)])
    for i in range(f0, fend):
        m = re.fullmatch(r"bl (\S+)", ins[i])
        if not m or m.group(1) == fn: continue
        X = m.group(1); g = lab[X]
        assert ins[g].startswith("stp x29, x30, [sp, #-") and ins[g + 1] == "mov x29, sp", (X, ins[g:g + 2])
        # 実引数の列 `argsCode ++ boundL`(6 + 1 + 4 × 要素数 命令)の先頭 `b` を後ろから探す
        found = None
        for n in range(0, 8):
            size = 10 + 7 * n; b = i - 6 - size
            if b < f0: break
            if [ins[b + k].split()[0] for k in range(6)] == ["ldr", "ldr", "str", "str", "ldr", "ldr"] and ins[b + 6] == "mov x11, #0":
                found = (b, size); break
        assert found, ins[i - 20:i + 1]
        b, size = found
        out.append("example : (Int.ofNat (%d + %d + 6) + (%d : Int)).toNat = %d := by decide\n" % (b, size, g - i, g))
        seen.add((X, g))
    return out, sorted(seen, key=lambda s: s[1])

def frame_slice_ex(g, G, sh):
    return ("example (A C : Array I3) (hA : A.size = %d) : ∀ k z, (fnFrame (NLv.pre %s) (NLv.body %d %s))[k]? = some z → "
            "(A ++ fnFrame (NLv.pre %s) (NLv.body %d %s) ++ C)[%d + k]? = some z := by\n"
            "  intro k z h; rw [← hA]; exact frame_in_prog A _ C k z h\n") % (g, G, sh, G, G, sh, G, g)

def stk_block_check(lines, sh, fn="f"):
    """スタック置き場の道(`stkPreL`・`stkPostL`・`stkCall_ok`): 各 `bl` の前 6 命令と後 4 命令を I3 の語へ写し、
Lean の `stkPreL sh` / `stkPostL rp rl` と一致することの例を返す(写せない命令があれば失敗)"""
    ls = [re.sub(r"//.*", "", l).strip() for l in fn_lines(lines, fn)]
    ls = [a for a in ls if a]
    k = [i for i, a in enumerate(ls) if a.startswith("bl ") and a != "bl " + fn]
    def reg(a): return int(a.strip().lstrip("x"))
    def num(a): return int(a.strip().lstrip("#"))
    def cell(a): return int(re.search(r"#(\d+)", a).group(1))
    def tr(a):
        if a == "mov x8, sp": return "I3.spAdd 8 0"
        m = re.match(r"(\w+) (.*)", a); op, r = m.group(1), [t.strip() for t in m.group(2).split(",", 2)]
        if op == "mov": return "bb (I.mov %d %d)" % (reg(r[0]), reg(r[1]))
        if op == "lsl": return "I3.lslI %d %d %d" % (reg(r[0]), reg(r[1]), num(r[2]))
        if op == "add": return "I3.addI %d %d %d" % (reg(r[0]), reg(r[1]), num(r[2]))
        if op == "and": assert r[2] == "#0xfffffffffffffff0", a; return "I3.alnC %d %d" % (reg(r[0]), reg(r[1]))
        if op == "sub" and r[0] == "sp": return "I3.subSp %d" % reg(r[2])
        if op == "str": return "bb (I.str %d %d)" % (reg(r[0]), cell(r[2]))
        raise AssertionError(a)
    out = []
    for i in k:
        out.append("example : stkPreL %d = [%s] := by rfl\n" % (sh, ", ".join(tr(a) for a in ls[i - 6:i])))
        skip = ls[i + 1:i + 6]          # 呼びの後ろの `b done; !_ の置き場(mov x0,#0; mov x1,#0); done:`(`stkSkipL`)
        assert re.fullmatch(r"b (\.L\d+)", skip[0]) and re.fullmatch(r"\.L\d+:", skip[1]) and skip[2] == "mov x0, #0" and skip[3] == "mov x1, #0" and skip[4] == skip[0].split()[1] + ":", skip
        out.append("example : stkSkipL = [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] := by rfl\n")
        post = ls[i + 6:i + 10]
        out.append("example : stkPostL %d %d = [%s] := by rfl\n" % (cell(post[2]), cell(post[3]), ", ".join(tr(a) for a in post)))
    return out

CASES = [
    ("f : s t ? s t\nf `ab` `cd`\n", ["str", "str"]),
    ("f : s t ? s (t ' 0) s\nf `ab` `cd`\n", ["str", "chr", "str"]),
    ("f : s t ? (t ' 0) (t ' 1) s\nf `ab` `cd`\n", ["chr", "chr", "str"]),
    ("f : s t u ? s t u\nf `ab` `cd` `e`\n", ["str", "str", "str"]),
    ("f : s i ? (s ' i) s\nf `ab` 1\n", ["chr", "str"]),
    ("f : s n ? s n\nf `ab` 7\n", ["str", "int"]),
    ("f : n s ? n s\nf 7 `ab`\n", ["int", "str"]),
    ("f : s n t ? s n t\nf `ab` 7 `c`\n", ["str", "int", "str"]),
    ("f : s n m ? s n s m\nf `ab` 7 8\n", ["str", "int", "str", "int"]),
    ("f : s n ? s (n + 1)\nf `ab` 7\n", ["str", "int"]),
    ("f : n s ? (n + 1) s\nf 7 `ab`\n", ["int", "str"]),
    ("f : s n m ? s (n + 1) s m\nf `ab` 7 8\n", ["str", "int", "str", "int"]),
    ("f : s n ? s (s ' 0) n\nf `ab` 7\n", ["str", "chr", "int"]),
    ("f : s t ? (g s) t\ng : s ? s s\nf `ab` `cd`\n", ["call", "str"]),
    ("f : s t ? s (g t)\ng : s ? s s\nf `ab` `cd`\n", ["str", "call"]),
    ("f : s t ? s (g t) s\ng : s ? s s\nf `ab` `cd`\n", ["str", "call", "str"]),
    ("f : s t i ? (g s) (t ' 0) i\ng : s ? s s\nf `ab` `cd` 5\n", ["call", "chr", "int"]),
]

# 2 段の呼び f→g→h: 呼ぶ側 f・g の呼びの前の実引数列と、呼ばれる側 g・h の枠を、実 asm と照合する
NEST_CASES = [
    ("f : s t ? (g s) t\ng : s ? (h s) s\nh : s ? s s\nf `ab` `cd`\n",
     [("f", ["call", "str"]), ("g", ["call", "str"])], [("g", ["call", "str"]), ("h", ["str", "str"])]),
    # 3 段(f→g→h→k): 呼ぶ側 f・g・h の実引数列と、呼ばれる側 g・h・k の枠(`callChain_ok`・`buildChainCalls_ok` の実コードの形)。
    # g→h と h→k の呼びは枠の並びも `bl` の距離も同じで、全体では並びが重複する(呼びの位置ごとの `FnEnv` なので、各関数の中で 1 つならよい)
    ("f : s t ? (g s) t\ng : s ? (h s) s\nh : s ? (k s) s\nk : s ? s s\nf `ab` `cd`\n",
     [("f", ["call", "str"]), ("g", ["call", "str"]), ("h", ["call", "str"])], [("g", ["call", "str"]), ("h", ["call", "str"]), ("k", ["str", "str"])]),
]

FRAME_CASES = [
    ("f : s t ? (g s) t\ng : s ? s s\nf `ab` `cd`\n", "f", ["call", "str"], "g", ["str", "str"]),
    ("f : s t ? s (g t)\ng : s ? s s\nf `ab` `cd`\n", "f", ["str", "call"], "g", ["str", "str"]),
]

def main():
    if not LEAN: print("lean が無いので飛ばす"); return 1 if os.environ.get("SIRZ_REQUIRE_LEAN") else 0
    rows = []
    for src, kinds in CASES:
        for cs in ("ascii", "utf32"):
            try: lines = compile_src(src, cs)
            except Exception as e: print("コンパイルできない:", repr(src), cs, e); continue
            sh, tot, scur, sdest, slim, cap, its, got = lean_text(lines, kinds)
            rows.append((src, cs, "example : buildCode %d %d %d %d %d %d %s = %s := by rfl\n" % (sh, tot, scur, sdest, slim, cap, its, got)))
    for src, fk, fkinds, gn, gkinds in FRAME_CASES:
        for cs in ("ascii", "utf32"):
            lines = compile_src(src, cs)
            call_site_check(lines, fk, fkinds)
            for ex in layout_check(lines): rows.append((src, cs, ex))
            rows.append((src, cs, "example : " + frame_text(lines, gn, gkinds) + " := by rfl\n"))
    for src, callers, frames in NEST_CASES:
        for cs in ("ascii", "utf32"):
            lines = compile_src(src, cs)
            for ex in layout_check(lines): rows.append((src, cs, ex))
            for fk, fkinds in callers:
                assert call_site_check(lines, fk, fkinds) == 1, (fk, cs)
            for gn, gkinds in frames:
                rows.append((src, cs, "example : " + frame_text(lines, gn, gkinds) + " := by rfl\n"))
    for cs in ("ascii", "utf32"):
        for ex in stk_block_check(compile_src("f : s t ? (g s) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs), 0 if cs == "ascii" else 2):
            rows.append(("stkblock", cs, ex))
        sl = compile_src("f : s t ? (g s) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)
        rows.append(("stkwhole", cs, stk_whole_check(sl, 0 if cs == "ascii" else 2)))
        # 呼びと変数の文字列の項の混在(`varBlk`): `(g s) t (h t)`
        sv = compile_src("f : s t ? (g s) t (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)
        rows.append(("stkwholevar", cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n" + stk_whole_check(sv, 0 if cs == "ascii" else 2).replace(" := by rfl", " := by decide +kernel")))
        # 定数の文字列の項の混在(`litBlk`・`SItem.wblk`): `(g s) `ab` (h t)`
        sl2 = compile_src("f : s t ? (g s) `ab` (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)
        rows.append(("stkwholelit", cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n" + stk_whole_check(sl2, 0 if cs == "ascii" else 2).replace(" := by rfl", " := by decide +kernel")))
        # 定数の整数の項の混在(数える段 `cntBlk` の `BIt.int`・書く段 `stkWrBlkI`。utf32 は綴りを 4 バイトへ広げる): `(g s) 123 (h t)`
        if True:
            si = compile_src("f : s t ? (g s) 123 (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)
            rows.append(("stkwholeint", cs, stk_whole_check(si, 0 if cs == "ascii" else 2)))
            # 整数の項が 2 つ(綴りの範囲 `hdD` が自明でない例): `(g s) 123 456 (h t)`
            si2 = compile_src("f : s t ? (g s) 123 456 (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)
            # 項が 4 つだと `rfl` の展開が重く落ちるので、命令の等号を決定可能にして kernel に決めさせる(`stkwholevar2` と同じ)
            rows.append(("stkwholeint2", cs, stk_whole_check(si2, 0 if cs == "ascii" else 2)))
        # 同じ仮引数の変数の項が 2 つ: `(g s) s s (h t)`
        sv2 = compile_src("f : s t ? (g s) s s (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)
        # 項が 4 つだと `rfl` の展開が重く落ちるので、命令の等号を決定可能にして kernel に決めさせる
        rows.append(("stkwholevar2", cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n"
                     + stk_whole_check(sv2, 0 if cs == "ascii" else 2).replace(" := by rfl", " := by decide +kernel")))
        # 形を広げた照合(実 asm と一致することだけを見る): 3 呼び、整数・定数の文字列・変数が先頭や末尾に来る形、混在。
        # 項が多いので `rfl` の展開が重く落ちる。命令の等号を決定可能にして kernel に決めさせる
        for tag, body in (("stkshape3", "(g s) (h t) (g t)"), ("stkshapeintF", "123 (g s) (h t)"), ("stkshapeintL", "(g s) (h t) 123"),
                          ("stkshapelitF", "`ab` (g s) (h t)"), ("stkshapevarF", "t (g s) (h t)"), ("stkshapemix", "t (g s) `ab` 7 (h t) s")):
            sx = compile_src("f : s t ? %s\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n" % body, cs)
            rows.append((tag, cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n"
                         + stk_whole_check(sx, 0 if cs == "ascii" else 2).replace(" := by rfl", " := by decide +kernel")))
        # 文字の項 `(t ' 0)` を呼びと混ぜた形(数える段 `cntBlk` の `BIt.chr`・書く段 `blockS`。実 asm の `b.ge` は `I.bc Cond.ge`)
        sc = compile_src("f : s t ? (g s) (t ' 0) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)
        rows.append(("stkshapechr", cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n"
                     + stk_whole_check(sc, 0 if cs == "ascii" else 2).replace(" := by rfl", " := by decide +kernel")))
        # 添字が変数の文字の項 `(s ' n)`(添字を `ldr x0,[n のセル]` で読む)を呼びと混ぜた形
        scv = compile_src("f : s n ? (g s) (s ' n) (h s)\ng : s ? s s\nh : s ? s s\nf `ab` 1\n", cs)
        rows.append(("stkshapechrv", cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n"
                     + stk_whole_check(scv, 0 if cs == "ascii" else 2).replace(" := by rfl", " := by decide +kernel")))
        # 文字の項の並びの変種: 先頭に置く・2 つ並べる(定数と変数の添字)・定数の文字列の添字
        for nm, src in (("first", "f : s t ? (t ' 0) (g s) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("two", "f : s t ? (g s) (t ' 0) (t ' 1) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("conststr", "f : s t ? (g s) (`ab` ' 0) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("twov", "f : s n ? (g s) (s ' n) (s ' 1) (h s)\ng : s ? s s\nh : s ? s s\nf `ab` 1\n"),
                        ("lit", "f : s t ? (g s) 0u61 (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("litfirst", "f : s t ? 0u61 (g s) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("litmix", "f : s t ? (g s) 0u61 (t ' 0) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("three", "f : s t ? (g s) (t ' 0) (t ' 1) (t ' 2) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("threemix", "f : s t ? (t ' 0) (g s) 0u61 (h t) (t ' 1)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("withint", "f : s t ? (g s) (t ' 0) 12 (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("withstr", "f : s t ? (g s) (t ' 0) `xy` (h t) t\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("lastchr", "f : s t ? (g s) (h t) (t ' 0)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("negidx", "f : s t ? (g s) (t ' -1) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("same", "f : s t ? (g s) (t ' 0) (t ' 0) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n"),
                        ("exadd", "f : s n ? (g s) (s ' (n + 1)) (h s)\ng : s ? s s\nh : s ? s s\nf `ab` 1\n"),
                        ("exmul", "f : s n ? (g s) (s ' (n * 2 - 1)) (h s)\ng : s ? s s\nh : s ? s s\nf `ab` 1\n"),
                        ("exdiv", "f : s n ? (g s) (s ' (n / 2)) (h s)\ng : s ? s s\nh : s ? s s\nf `ab` 1\n"),
                        ("exmod", "f : s n ? (g s) (s ' (n % 2)) (h s)\ng : s ? s s\nh : s ? s s\nf `ab` 1\n"),
                        ("exsub", "f : s n ? (g s) (s ' (n - 1)) (h s)\ng : s ? s s\nh : s ? s s\nf `ab` 1\n")):
            scx = compile_src(src, cs)
            rows.append(("stkshapechr_" + nm, cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n"
                         + stk_whole_check(scx, 0 if cs == "ascii" else 2).replace(" := by rfl", " := by decide +kernel")))
        # 自分を末尾でない位置で呼ぶ再帰(段 A)の関数 `g : n ? n < 1 : `a` / (g (n - 1)) `a`` の全体が `gFrame`(枝の判定 + 底の枝 + `buildCode` の本体)と一致する
        srec = compile_src("g : n ?\n\tn < 1 : `a`\n\t(g (n - 1)) `a`\nh : n ? ||g n||\nh 2\n", cs)
        rows.append(("recframe", cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\nexample : " + rec_frame_check(srec, "g") + " := by decide +kernel\n"))
        # 自己呼びの中身(Int の実引数の計算・`__` の判定・`bl`)が `intCall` の形そのもの。器の引数を持つ形(段 B)は実引数の器の写し `pre0` つき
        srecB = compile_src("g : s n ?\n\tn < 1 : s\n\t(g s (n - 1)) s\nh : n ? ||g `ab` n||\nh 2\n", cs)
        _dd = "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n"
        # 自己呼びの `bl` の距離が、証明の模型の `gT`・`bT`(`gOff`・`bOff` から数えた値)と一致する(一致しないと証明が実 asm に当たらない)
        _shs = 0 if cs == "ascii" else 2
        rows.append(("selfblA", cs, "example : gT %d = %d := by decide +kernel\n" % (_shs, self_bl_dist(srec, "g"))))
        rows.append(("selfblB", cs, "example : bT %d = %d := by decide +kernel\n" % (_shs, self_bl_dist(srecB, "g"))))
        rows.append(("intcall", cs, _dd + int_call_check(srec, "g")))
        rows.append(("intcallB", cs, _dd + int_call_check(srecB, "g")))
        rows.append(("recframeB", cs, _dd + "example : " + rec_frame_check(srecB, "g") + " := by decide +kernel\n"))
        rows.append(("reccaller", cs, "deriving instance DecidableEq for I\nderiving instance DecidableEq for I2\nderiving instance DecidableEq for I3\n" + rec_caller_check(srec, "h", 0 if cs == "ascii" else 2)))
        # 段 B(器の長さの積)の呼び元 `h : n ? ||g `ab` n||` の全体が `hCodeB`(`hCallerB_ok`・`hFinalB` の対象)と一致する
        rows.append(("reccallerB", cs, _dd + rec_caller_check(srecB, "h", 0 if cs == "ascii" else 2, "hCodeB")))
        # 呼び元が文字列の仮引数 `s` をそのまま渡す形 `h : s n ? ||g s n||` の全体が `hCodeV`(`hCallerV_ok`・`hFinalV` の対象)と一致する
        srecV = compile_src("g : s n ?\n\tn < 1 : s\n\t(g s (n - 1)) s\nh : s n ? ||g s n||\nh `ab` 2\n", cs)
        rows.append(("reccallerV", cs, _dd + rec_caller_check(srecV, "h", 0 if cs == "ascii" else 2, "hCodeV")))
        # リスト(L)を返す再帰の呼び元 `h : n ? ||g n||`: 要素は 1 語(8 バイト)なので `sh = 3`
        if cs == "ascii":
            srecL = compile_src("g : n ?\n\tn < 1 : 7 8\n\t(g (n - 1))~ 5\nh : n ? ||g n||\nh 2\n", cs)
            # 違いは上界の定数 1 命令だけ(文字列版は 2 = 底 1 + 1 段。L は底 2 要素 + 1 段 = 3 = |cb| + 1)。`lCode 3 3 t`(`lCaller_ok`・`lFinal` の対象)と一致する
            _chk = rec_caller_check(srecL, "h", 3)
            assert "hCodeG 3 t =" in _chk
            rows.append(("reccallerL", cs, _dd + _chk.replace("hCodeG 3 t =", "lCode 3 3 t =")))
            # L の `g` の全体(底 `7 8`・本体 `(g (n - 1))~ 5`)が `lFrame`(`SirZL.lean`)と一致する。底が変数を含む形(`7 n`)は要素の写しが違うので別
            rows.append(("reclframeL", cs, _dd + l_frame_check(srecL, "g", [7, 8], [5])))
            srecL2 = compile_src("g : n ?\n\tn < 1 : 3 4 9\n\t(g (n - 1))~ 1 2\nh : n ? ||g n||\nh 2\n", cs)
            rows.append(("reclframeL2", cs, _dd + l_frame_check(srecL2, "g", [3, 4, 9], [1, 2])))
            # 底が変数を含む形 `7 n`(要素 `n` は `ldr x0,[x29,#16]` で読む)の `g` が `lFrame sh [7, varMark] …` と一致する
            srecLV = compile_src("g : n ?\n\tn < 1 : 7 n\n\t(g (n - 1))~ 5\nh : n ? ||g n||\nh 2\n", cs)
            rows.append(("reclframeLV", cs, _dd + l_frame_check(srecLV, "g", [7, None], [5], var=True)))
            # 実 asm 全体(`g` → `h` → `main`)も `lProg`(`lProgFinal`・`lProgTotal` の対象)と一致する
            rows.append(("lprogLV", cs, _dd + l_prog_check(srecLV, [7, None], [5], 2)))
            # 末尾が 2 語(k = 2)の呼び元は、上界に積を取る 4 命令が入る形 `lCodeK c k 3 t`(c = |cb| + k = 5)。`lCallerK_ok`・`lFinalK` の対象
            _chk2 = rec_caller_check(srecL2, "h", 3)
            assert "hCodeG 3 t =" in _chk2
            rows.append(("reccallerL2", cs, _dd + _chk2.replace("hCodeG 3 t =", "lCodeK 5 2 3 t =")))
            # 実 asm 全体(`g` → `h` → `main`)が `lProg`(`lProgFinal` の対象)と一致する。`|ct| = 1` の形と `|ct| = 2` の形
            rows.append(("lprogL", cs, _dd + l_prog_check(srecL, [7, 8], [5], 2)))
            rows.append(("lprogL2", cs, _dd + l_prog_check(srecL2, [3, 4, 9], [1, 2], 2)))
        for gn in ("g", "h"):
            rows.append(("stkwhole", cs, "example : " + frame_text(sl, gn, ["str", "str"], nlv=True) + " := by rfl\n"))
            rows.append(("stkchain", cs, chain_ex(sl, gn, ["str", "str"])))
            exs, called = stk_layout_ex(sl)
            gpos = dict(called)
            frame_text(sl, gn, ["str", "str"], nlv=True)
            shG, GG_ = frame_text.last_G
            rows.append(("stklayout", cs, "".join(exs) + frame_slice_ex(gpos[gn], GG_, shG)))
        assert multi_call_shape(compile_src("f : s t ? (g s) (h t)\ng : s ? s s\nh : s ? s s\nf `ab` `cd`\n", cs)) == 2, cs
    sh = os.environ.get("SIRZ_SHARD")          # 例 "1/4": 連結の行を 4 つに分けた 2 番目(並列の CI 用。行ごとに独立)
    if sh:
        i, n = map(int, sh.split("/")); assert 0 <= i < n
        rows = rows[i::n]
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, LEAN_PATH=os.environ.get("SIRZ_OLEAN") or d)
        if not os.environ.get("SIRZ_OLEAN"):
            for n in ("SirZAsm", "SirZHeap", "SirZB", "SirZL"):
                subprocess.run([LEAN, "-o", os.path.join(d, n + ".olean"), os.path.join(HERE, "formal/lean/%s.lean" % n)], check=True, capture_output=True, env=env)
        bad = 0
        for src, cs, ex in rows:
            f = os.path.join(d, "T.lean")
            open(f, "w").write("import SirZAsm\nimport SirZHeap\nimport SirZB\nimport SirZL\nopen SirZAsm SirZH\nset_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\n" + ex)
            r = subprocess.run([LEAN, f], capture_output=True, text=True, env=env)
            if r.returncode != 0 or "error" in r.stdout:
                bad += 1; print("食い違い:", repr(src), cs, "\n", (r.stdout + r.stderr)[:600], "rc=%s" % r.returncode)
    print("連結 %d 個(ascii・utf32)、食い違い %d" % (len(rows), bad)); return 1 if bad else 0

if __name__ == "__main__": sys.exit(main())
