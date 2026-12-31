#!/usr/bin/env python3
"""test_asm_cache.py — コンパイルの結果の覚え(sign_ccache.py)。何も変わっていなければ前の結果を使い、出力・知らせが 1 文字も違わないこと。
何かが変わったら(源・取り込んだファイル・option.ms・オプション・環境変数・コンパイラ)、覚えた古い結果を使わないこと。使い方: python3 test_asm_cache.py"""
import os, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); bad = 0; D = tempfile.mkdtemp(); C = os.path.join(D, "memo")
try: sys.stdout.reconfigure(errors="replace")
except AttributeError: pass
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else str(why)[:600]); bad += not c
def run(*a, at=HERE, cwd=D, **env):
    e = {k: v for k, v in os.environ.items() if not k.startswith("SIGN_")}; e.update({"SIGN_CACHE_DIR": C, "PYTHONIOENCODING": "utf-8", **env})
    r = subprocess.run([sys.executable, os.path.join(at, "sign.py"), "--asm", *a], capture_output=True, cwd=cwd, env=e); return r.returncode, r.stdout, r.stderr
def kept(): return {n: os.stat(os.path.join(C, n)).st_mtime_ns for n in os.listdir(C) if n.endswith(".asm.z")} if os.path.isdir(C) else {}
def put(name, text):
    p = os.path.join(D, name); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w", encoding="utf-8").write(text); return p
def hit(*a, **k):
    """覚えた結果を使うか: 覚えの中のアセンブリを差し替えて、それが出るかを見る"""
    import json, zlib
    old = {n: open(os.path.join(C, n), "rb").read() for n in kept()}
    for n, b in old.items():
        e = json.loads(zlib.decompress(b).decode("utf-8", "surrogatepass")); e["text"] = "MEMO\n"; open(os.path.join(C, n), "wb").write(zlib.compress(json.dumps(e).encode()))
    try: return run(*a, **k)[1].replace(b"\r", b"") == b"MEMO\n"
    finally:
        for n, b in old.items(): open(os.path.join(C, n), "wb").write(b)

lib = put("p/lib.sn", "#sq : x ? x * x\n"); src = put("p/m.sn", "`lib.sn`@~\n\nf : n ?\n\tn > 0 : (sq n) + (f (n - 1))\n\t0\n\nf 10\n")
new = run(src, SIGN_NO_CACHE="1"); check("SIGN_NO_CACHE=1 では覚えない", new[0] == 0 and not kept(), new[2])
a = run(src); check("初めて: 出力・知らせは覚えない時と同じで、1 つ覚える", a == new and len(kept()) == 1, a[2])
b = run(src); check("2 度目: 覚えた結果を使い、出力・知らせは同じ", b == new and hit(src))
check("覚えない指定なら、2 度目も使わない", not hit(src, SIGN_NO_CACHE="1"))
o = os.path.join(D, "o.s"); x = run(src, "-o", o); t = open(o, "rb").read(); os.remove(o); y = run(src, "-o", o)
check("-o: 消したファイルをもう一度書く", x == y and open(o, "rb").read() == t and t.replace(b"\r", b"") == new[1].replace(b"\r", b""), y)
for name, change in (("源", lambda: put("p/m.sn", open(src, encoding="utf-8").read().replace("f 10", "f 11"))), ("取り込んだファイル", lambda: put("p/lib.sn", "#sq : x ? x * x + 1\n")),
                     ("近くに置いた option.ms", lambda: put("p/option.ms", "layer : 1\n")), ("親に置いた option.ms", lambda: (os.remove(os.path.join(D, "p", "option.ms")), put("option.ms", "charset : `utf32`\n")))):
    run(src); was = hit(src); change(); check("%sが変わったら使わない" % name, was and not hit(src)); check("  その答えは、覚えない時と同じ", run(src) == run(src, SIGN_NO_CACHE="1") and hit(src))
check("オプションが違えば使わない", not hit(src, "--no-opt") and not hit(src, "--target=linux") and not hit(src, "--layer=2") and hit(src))
check("環境変数 SIGN_… が違えば使わない", not hit(src, SIGN_OPT="0"))
other = shutil.copytree(os.path.join(D, "p"), os.path.join(D, "q")); check("別の場所の同じ源には使わない", not hit(os.path.join(other, "m.sn")))
run("m.sn", cwd=os.path.join(D, "p")); check("今いる場所が違う、同じ書き方の源を取り違えない", hit("m.sn", cwd=os.path.join(D, "p")) and not hit("m.sn", cwd=other))
ng = put("p/ng.sn", "`a` 1\nx : (\n"); n = len(kept()); r1 = run(ng); r2 = run(ng); check("断った結果は覚えない", r1 == r2 and r1[0] == 1 and len(kept()) == n, r1)
os.remove(src); r = run(src); check("源を消したら、前の結果を出さない", r[0] == 1 and not r[1], r); put("p/m.sn", "1 + 2\n")
run(src); [open(os.path.join(C, n), "wb").write(b"broken") for n in kept()]; r = run(src); [os.remove(os.path.join(C, n)) for n in kept() if open(os.path.join(C, n), "rb").read() == b"broken"]
check("壊れた覚えは捨てて出し直す", r == run(src, SIGN_NO_CACHE="1") and hit(src))
check("置き場に書けなくても出せる", run(src, SIGN_CACHE_DIR=put("file", "x")) == run(src, SIGN_NO_CACHE="1"))
# コンパイラが変わった時: 写した処理系を 1 文字変える
W = os.path.join(D, "w"); os.makedirs(W)
for f in os.listdir(HERE):
    if f.startswith("sign") and f.endswith((".py", ".c")) or f == "std.sn": shutil.copy(os.path.join(HERE, f), W)
run(src, at=W); was = hit(src, at=W); open(os.path.join(W, "sign_opt.py"), "a").write("# x\n"); check("コンパイラが変わったら使わない", was and not hit(src, at=W))
if shutil.which("clang") and shutil.which("ld.lld"):
    e = os.path.join(D, "prog"); r1 = run(src, "--elf=" + e); t = open(e, "rb").read(); os.remove(e); r2 = run(src, "--elf=" + e); check("--elf: 2 度目も同じ ELF を書く", r1 == r2 and r1[0] == 0 and open(e, "rb").read() == t, r2)
    e2 = os.path.join(D, "nodir", "prog"); check("--elf: 書けない先は、覚えがあっても誤りを言う", run(src, "--elf=" + e2)[0] == 1 == run(src, "--elf=" + e2)[0])
# 源を直した時: 直していない関数の最適化・取り込むファイルを読んだ木は使い回し、出る物は覚えない時と同じ
import json, re, zlib
def shelf(end): return {n: zlib.decompress(open(os.path.join(C, n), "rb").read()) for n in os.listdir(C) if n.endswith(end)}
BIG = "`std.sn`@~\n\n" + "".join("k%d : n a ?\n\tn > %d : (k%d (n - 1) (a + n * %d))\n\tn = 3 : a * a\n\ta - n\n\n" % (i, i, i, i + 2) for i in range(8)) + "".join("println_int (k%d 9 1)\n" % i for i in range(8))
def edits(t):
    yield "定義を前に足す(ラベルの番号がずれる)", "z : n ?\n\tn > 1 : z (n - 1)\n\tn < 0 : 5\n\t7\n\n" + t + "println_int (z 3)\n"
    yield "本体を直す", t.replace("a * a", "a * a + 1", 1)
    yield "呼ぶ所の値を変える(範囲が変わる)", t.replace("(k3 9 1)", "(k3 9 9223372036854775000)")
    yield "行を消す", t.replace("println_int (k7 9 1)\n", "")
    yield "元に戻す", t
shutil.rmtree(C); q = put("big.sn", BIG); run(q); f0 = json.loads(list(shelf(".fns.z").values())[0]); read0 = set(shelf(".read.z"))
check("関数ごとの最適化と、std.sn を読んだ木を覚える", len(f0) > 8 and len(read0) >= 1, (len(f0), read0))
for name, t in edits(BIG):
    put("big.sn", t); r = run(q); w = run(q, SIGN_NO_CACHE="1"); f1 = json.loads(list(shelf(".fns.z").values())[0]); check("直した時: " + name, r == w and r[0] == 0 and len(set(f1) & set(f0)) >= 6, (r[2], w[2], len(set(f1) & set(f0)))); f0 = f1
check("std.sn は読み直していない", set(shelf(".read.z")) == read0, (read0, set(shelf(".read.z"))))
fns = [n for n in os.listdir(C) if n.endswith(".fns.z")][0]; bent = {k: "\tnop" for k in f0}; put("big.sn", BIG + "1\n"); open(os.path.join(C, fns), "wb").write(zlib.compress(json.dumps(bent).encode()))
check("棚の答えを実際に使っている", run(q)[1].count(b"\tnop") >= 6)
for bad_ in (b"x", zlib.compress(b"[1]"), zlib.compress(b"{")):
    for n in os.listdir(C): open(os.path.join(C, n), "wb").write(bad_)
    check("壊れた棚は捨てる", run(q) == run(q, SIGN_NO_CACHE="1"))
# コンパイルの途中で書き換えた源
sys.path.insert(0, HERE); os.environ["SIGN_CACHE_DIR"] = C
import sign_ccache as M
w = M.Watch(); p = put("mid.sn", "1\n")
with w: open(p).read(); put("mid.sn", "2\n")
q = os.path.join(C, "z" + M.EXT); M.save(q, w.seen, "", "text", []); check("コンパイルの間に書き換わった源の結果は覚えない", p in w.seen and not os.path.exists(q))
M.KEEP = 3; [(M.save(os.path.join(C, "%d%s" % (i, M.EXT)), {lib: M.state(lib)}, "", "t", []), time.sleep(0.02)) for i in range(6)]
check("古い物から消し、数を限る", sorted(kept()) == ["%d%s" % (i, M.EXT) for i in (3, 4, 5)], kept())
shutil.rmtree(D, ignore_errors=True); print("失敗 %d" % bad); sys.exit(bool(bad))
