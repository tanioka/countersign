#!/usr/bin/env python3
"""定義の無い名前(打ち間違い)の知らせ name-undefined(alpha1 §4 R21・P2)と、無い欄の知らせ field-undefined(【実装】)。既定・--strict・--check-int・REPL・ゲーム機で出る事と、正しい源では出ない事。"""
import contextlib, glob, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as S
D = tempfile.mkdtemp(); bad = 0
def ok(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name + ("" if c else "\n" + str(why)[:900])); bad += not c
def put(f, s): open(os.path.join(D, f), "w", encoding="utf-8").write(s)
def run(f, *a, prog="sign.py", inp=""):
    r = subprocess.run([sys.executable, os.path.join(HERE, prog), *a] + ([f] if f else []), cwd=D, capture_output=True, text=True, input=inp, timeout=120)
    return r.stdout.strip(), [l for l in (r.stderr + r.stdout).split("\n") if "name-undefined" in l], r
STD = "`std.sn`@~\n"
CASES = {                                       # 源, 最後の値, 名前, 行, 添える言葉
 "本体": (STD + "f : k ? k + typo\nprintln_int (f 1)\n", "1", "typo", 2, ""),
 "関数の名前": (STD + "println_itn 5\n", None, "println_itn", 2, "もしかして: `println_int`"),
 "呼ばない関数": (STD + "f : k ? k + typo\nprintln_int 1\n", "1", "typo", 2, ""),
 "値の定義": (STD + "x : yy + 1\nprintln_int x\n", "1", "yy", 2, ""),
 "取り込み忘れ": ("println_int 5\n", None, "println_int", 1, "`std.sn` の名前です"),
 "取り込み無し": ("x : 5\nx + y\n", None, "y", 2, ""),
}
for nm, (src, val, name, ln, more) in CASES.items():
    put("t.sn", src)
    for m in ([], ["--strict"], ["--check-int"]):
        out, w, r = run("t.sn", *m)
        ok(f"{nm} {m}", len(w) == 1 and f"名前 `{name}`" in w[0] and f"[{ln} 行目]" in w[0] and more in w[0] and (val is None or out.split("\n")[-1] == val), (out, r.stderr))
put("t.sn", STD + "f : k ?\n\tk = 1 : typo\n\tk + 4\n\nprintln_int ((f 1) | 5)\n")          # --strict は G22 で断る源。既定は前からの読みで走り、知らせる
out, w, r = run("t.sn"); ok("既定: 枝の値", len(w) == 1 and "[3 行目]" in w[0] and out == "5", (out, r.stderr))
put("t.sn", "zz\nzz + 1\nzz\n"); out, w, r = run("t.sn"); ok("同じ名前はまとめる", len(w) == 1 and "(ほかに 2・3 行目)" in w[0], r.stderr)
put("lib.sn", "#pubf : a ? a + 1\n\nhid : 3\n\nq : zork + 1\n"); put("lib2.sn", "`lib3.sn`@~\naa : 1\n"); put("lib3.sn", "bb : 2\n")
put("t.sn", "`lib.sn`@~\npubf 2\nhid\n"); out, w, r = run("t.sn")
ok("撒かれない名前と、取り込んだ先の中", len(w) == 2 and any("`hid`" in l and "[3 行目]" in l for l in w) and any("`zork`(取り込んだ `lib.sn` の中)" in l for l in w), r.stderr)
put("t.sn", "`lib2.sn`@~\naa + bb\n"); out, w, r = run("t.sn"); ok("取り込みの取り込み", not w, r.stderr)
put("t.sn", "`none.sn`@~\nfoo 2\n"); out, w, r = run("t.sn"); ok("読めない取り込みでは出さない", not w and "import-not-found" in r.stderr, r.stderr)
out, w, r = run(None, inp="f : k ? g k\ng : k ? k + 1\nf 1\nh : k ? later k\nh 1\nh 2\naa\n")
ok("REPL", len(w) == 2 and "`later`" in w[0] and "`aa`" in w[1], r.stdout + r.stderr)
put("option.ms", "layer : 1\n")                 # コンパイラも同じ答え(取り込みのある源でも、定義の無い名前は `!_`)
put("lib.sn", "#pubf : a ? a + hid\n\nhid : 3\n\n#qq : b ? b + zork\n"); put("t.sn", STD + "`lib.sn`@~\nzork : 100\nf : k ? k + typo\nprintln_int (pubf 2)\nprintln_int (5 + hid)\nprintln_int (f 1)\nprintln_int (qq 2)\nprintln_int zork\n")
asm = run("t.sn", "--asm")[2]; put("t.s", asm.stdout)
out = subprocess.run([sys.executable, os.path.join(HERE, "a64emu.py"), os.path.join(D, "t.s")], capture_output=True, text=True, timeout=120).stdout
ok("コンパイラ", run("t.sn")[0].split() == ["5", "5", "1", "2", "100"] and "out=b'5\\n5\\n1\\n2\\n100\\n'" in out, (out, asm.stderr[-300:]))
put("g.sn", "`lib.sn`@~\ntick : z ? z + typo + hid\n")
r = run("g.sn", "--display=null", "--frames=1", prog="sign_console.py")[2]
put("m1.sn", STD + "one : b ? b + (abs b)\n"); put("m2.sn", STD + "two : b ? b + (abs b) + zork\n"); put("t.sn", "`m1.sn`@~\n`m2.sn`@~\n" + STD + "zork : 100\nprintln_int (one 2)\nprintln_int (two 2)\n")
put("t.s", run("t.sn", "--asm")[2].stdout)      # 2 つの取り込みが同じ `std.sn` を取り込む
out = subprocess.run([sys.executable, os.path.join(HERE, "a64emu.py"), os.path.join(D, "t.s")], capture_output=True, text=True, timeout=120).stdout
ok("コンパイラ: 2 つ目の取り込み", run("t.sn")[0].split() == ["4", "4"] and "out=b'4\\n4\\n'" in out, out + str(run("t.sn")))
ok("ゲーム機", "名前 `typo`" in r.stdout + r.stderr and "名前 `hid`" in r.stdout + r.stderr, r.stdout + r.stderr)
P = "p : [\n\theight : 3\n\tw : 4\n\tq : [\n\t\taa : 1\n\t]\n]\n"
def fld(src, *m, **k):
    put("t.sn", STD + P + src); out, _, r = run("t.sn", *m, **k)
    return out, [l for l in (r.stderr + "\n" + (r.stdout if k.get("prog") else "")).split("\n") if "field-undefined" in l], r
for nm, src, val, has in [("打ち間違い", "println_int ((p ' hieght) + 1)\n", "1", ["`p` に、欄 `hieght`", "もしかして: `height`", "[9 行目]"]), ("鏡", "println_int ((hieght @ p) + 1)\n", "1", ["欄 `hieght`"]),
                          ("別名・入れ子", "r : p\nprintln_int ((r ' q ' ab) + 1)\n", "1", ["`r ' q` に、欄 `ab`"]), ("関数が組む", "mk : a ? [\n\tx : a\n]\nv : mk 1\nprintln_int ((v ' y) + 1)\n", "1", ["`v` に、欄 `y`", "在る欄: `x`"]),
                          ("2 回の定義(先の定義が残る)", "s : [\n\ta : 1\n]\ns : [\n\tb : 1\n]\nprintln_int ((s ' b) + 1)\n", "1", ["`s` に、欄 `b`", "在る欄: `a`"]), ("値のつもりの鍵", "f : k ? p ' k\nprintln_int ((f 1) + 1)\n", "1", ["`(k)` と括ります"])]:
    for m in ([], ["--check-int"]): out, w, r = fld(src, *m); ok(f"無い欄: {nm} {m}", out == val and len(w) == 1 and all(h in w[0] for h in has), (out, r.stderr))
    out, w, r = fld(src, "--strict"); ok(f"無い欄: {nm} --strict は黙る", out == val and not w, (out, r.stderr))
for nm, src in [("在る欄", "println_int ((p ' height) + (p ' q ' aa))\n"), ("仮引数", "g : s ? s ' hieght\ng p\n"), ("隠した名前", "g : p ? p ' zz\ng [5 6]\n"), ("括った鍵", "f : k ? p ' (k)\nprintln_int (f 1)\n"),
                ("撒いた実引数", "mk : a ? [\n\tx : a\n]\n(mk [1]~) ' x\n")]:
    out, w, r = fld(src); ok(f"無い欄: {nm}では出ない", not w, r.stderr)
out, w, r = fld("println_int ((p ' hieght) + (tpyo + 1))\n", "--asm"); ok("コンパイラも既定で両方を言う", len(w) == 1 and r.stderr.count("name-undefined") == 1 and r.returncode == 0, r.stderr)
out, w, r = fld("tick : z ? p ' hieght\n", "--display=null", "--frames=1", prog="sign_console.py"); ok("無い欄: ゲーム機", len(w) == 1, r.stdout + r.stderr)
r = run(None, inp="p : [\n\ta : 1\n]\np ' bb\np ' a\n")[2]; ok("無い欄: REPL", r.stderr.count("field-undefined") + r.stdout.count("field-undefined") == 1, r.stdout + r.stderr)
bad_, n = [], 0                                 # 載せている源では、余計な知らせが出ない
for f in sorted(glob.glob(os.path.join(HERE, "**", "*.sn"), recursive=True)):
    if os.path.basename(f).startswith("regress3"): continue    # 定義の無い名前を、わざと書いた実機の確かめ
    if f.endswith("lex_big.sn") or os.path.relpath(f, HERE) == os.path.join("old", "pi_sched", "src", "memsum.sn"): continue   # memsum は並びを `xs ' i` で引く、前の処理系の源(今は本当に `!_`)       # 文字列の中のバッククォートの試し。`t` は本当に定義が無い
    S.WARNINGS.clear(); S.WARN_LINES.clear(); S.WARN_MORE.clear(); S.IMPORT_STACK[:] = [f]; S.CURFILE[0] = f
    try:
        with contextlib.redirect_stderr(io.StringIO()): S.static_undefined(S.parse_source(open(f, encoding="utf-8").read()), S.Env()); S.static_fields(S.parse_source(open(f, encoding="utf-8").read()), S.Env())
    except SyntaxError: continue
    n += 1; bad_ += [(os.path.relpath(f, HERE), m[:40]) for k, m in S.WARNINGS if k in ("name-undefined", "field-undefined")]
ok(f"載せている源 {n} 本で余計に出ない", n > 100 and not bad_, bad_)
print("全部通った" if not bad else f"{bad} 件 NG"); sys.exit(bool(bad))
