"""test_alpha1_ids.py — 恒等射・丸ごとの関数・計算の `!_` が `,`・`|`・`;`・並びに混ざる形と、深さの打ち切り(value_spec V3・V4・V7・V10、coproduct_spec R48・R61・R74)。
期待値 alpha1_ids.json は alpha1 の処理系(johnny-shaman/Sign 3abcd345 の alpha1/javascript/interpret.js)の答えを控えた物。
  評価器(strict): 値を出すなら alpha1 と同じ(断りは数えるだけ)。
  コンパイラ(--asm --strict): 出せるなら alpha1 と同じ(断りは数えるだけ。深さ・長い再帰の形は評価器だけ)。"""
import sys, os, io, json, re, contextlib, signal
here = os.path.dirname(os.path.abspath(__file__))
if os.environ.get("ALPHA1_IDS_CHILD") != "1":              # 深さの上限は再帰の上限から決まるので、実コマンドと同じ大きさのスタックで走らせる
    try:
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK); want = 512 * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_STACK, (want if hard == resource.RLIM_INFINITY or hard >= want else hard, hard))
    except (ImportError, ValueError, OSError): pass
    os.environ["ALPHA1_IDS_CHILD"] = "1"; os.execv(sys.executable, [sys.executable, os.path.abspath(__file__)] + sys.argv[1:])
os.chdir(here); sys.path.insert(0, here); sys.setrecursionlimit(200000)
import sign_interp as S, sign_asm
D = json.load(open("alpha1_ids.json", encoding="utf-8")); PRE = D["pre"]
nz = lambda v: re.sub(r"[\[\],]", " ", v.replace("__", "!_")).split()
src = open("test_asm.py", encoding="utf-8").read()
emu = {"__file__": os.path.join(here, "test_asm.py"), "__name__": "emu"}
exec(compile(src[:src.index("# ---------------- 処理系の答え")], "emu", "exec"), emu)
sign_asm.STRICT[0] = True
def interp(p):
    S.STRICT_GATES = True; S.MEMORY.clear(); S.WARNINGS.clear()
    try:
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()): r = S.run(PRE + p)
        return "!_" if S.is_unit(r[-1]) else S.show(r[-1])
    except (S.SignError, SyntaxError, S.WorkLimit): return None
    finally: S.STRICT_GATES = False
def asm(p):
    S.STRICT_GATES = True
    try:
        tree, rest = sign_asm.strict_rewrite(S.parse_source(PRE + p + "\n"))
        if rest: return None
        r = emu["run_asm"](sign_asm.generate(tree, "linux"), linux=True)
        return None if r[0] == "trap" else r[1].strip()
    except (sign_asm.AsmError, S.SignError, SyntaxError): return None
    finally: S.STRICT_GATES = False
bad = 0; n = {"評価器 一致": 0, "評価器 断り": 0, "コンパイラ 一致": 0, "コンパイラ 断り": 0}
for p, want in D["cases"]:
    for who, f in (("評価器", interp), ("コンパイラ", asm)):
        if f is asm and re.search(r"\d{4}", p): continue
        got = f(p)
        if got is None: n[who + " 断り"] += 1
        elif nz(got) == nz(want): n[who + " 一致"] += 1
        else: bad += 1; print("NG", who, repr(p), "alpha1", want, "こちら", got)
print(n)
if n["評価器 一致"] < 555 or n["コンパイラ 一致"] < 140: bad += 1; print("NG 一致の数が減った(断りが増えている)")
# V10: 深さの打ち切りは知らせる。次の行は走る
S.STRICT_GATES = True; S.WARNINGS.clear(); r = S.run("deep : n ?\n\tn < 1 : 0\n\t1 + (deep (n - 1))\n\ndeep 100000\ndeep 3\n"); S.STRICT_GATES = False
if not (S.is_unit(r[-2]) and r[-1] == 3 and [w[0] for w in S.WARNINGS] == ["resource-depth"]): bad += 1; print("NG 打ち切りの知らせ", r[-2:], S.WARNINGS)
# R122: 計算の `!_` を空の器で受けた括りの関数の、知らせのための試し読みは入れ子にしない(前は止まらず、深さの打ち切りに隠れていた)
S.STRICT_GATES = True; S.WARNINGS.clear(); r = S.run("sum : [x ~xs] ? x + (sum xs)\nsum [1 2 3]\n"); S.STRICT_GATES = False
if not (r[-1] == 6 and not S.WARNINGS): bad += 1; print("NG 試し読み", r[-1], S.WARNINGS)
print("全部 ok" if not bad else "失敗 %d 件" % bad)
sys.exit(1 if bad else 0)
