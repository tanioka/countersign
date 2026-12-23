"""test_spec_compile.py — 仕様(alpha1)の見本をコンパイルして、機械語の答えをインタープリタの答えと比べる。

spec_track.py と同じ見本(coproduct_spec と value_spec の、期待が値の物)を、前置きの定義と一緒にファイルにし、
既定のモードの `sign.py` と `sign.py --asm --target=linux --elf` で走らせて、最後の行の値(SIGN_SHOW_LAST=1)を比べる。
インタープリタは spec_track.py が仕様と照らしているので、ここではコンパイラがインタープリタと同じかだけを見る。

- 断る見本は数えるだけ(違う答えは出さない)。
- 違う答えが分かっている見本は KNOWN にわけと一緒に書く。新しく違う答えが出たら落ちる。直って一致したり断るようになったら、KNOWN から消すように落ちる。
- 試験用の最後の値の表示は、番地を 10 進で、関数の番地を数で出す(評価器は 0x… と `$名前`)。その違いは同じと見る。
使い方: python3 test_spec_compile.py [-v] [--save(見本の写しを作り直す)] [--snap(写しで照らす)]  (qemu-aarch64 と ld.lld が要る。2 本並べて 5 分ほど)"""
import concurrent.futures as cf, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import spec_audit as A

# (規則, 源) → わけ。違う答えを出すと分かっている見本(2026-12-21 の洗い出し。claude/spec-compile-gaps-2026-12-21.md)
KNOWN = {
    ("R26", "inc (([0x10 0x20] ' 1~) ' 1) 5"): "`[0x10 0x20]` の要素(番地)を受けると読んだ inc を、番地と数の混ぜ(R62)で `!_` に畳む。実行時には添字が範囲の外で実引数が `!_` になって消え、inc は 5 を受ける(V3)。実行時の `!_` の詰め方そのものは出せている(`add (v < 2) 5 6`)",
    ("R136", "g7 (3 < 2) 5"): "括りの口 `[a]` に実行時の `!_` が来た呼びを、呼び全体の `!_` にする。インタープリタは `(inc , a) 5` の `,` で `!_` の辺を消して inc 5 を走らせる。1 つの口 `g : [a] ? a + 1` の `g !_` は呼び全体が `!_` で、そこは一致している",
    ("R103", "v : 1 , $v"): "最後の行が定義で、試験用の最後の値の表示が出ない(定義の値は 1 で、手で `v` を出すと一致する)",
    ("R103", "v : inc , $v"): "同上(最後の行が定義。`$v` は下ろしていない自分で、値は `!_` と dollar-non-function)",
    ("R62", "r : 04x1000 + 0x3\n@r"): "番地を読む `@r` は、機械語では本物のメモリを読む(インタープリタは書いていない所を `!_` と読む)【実装】",
    ("V5", "(0 - 9223372036854775807) - 1"): "Int の最小値(alpha1 の V5 で値)。既定のモードの Int は桁無し【実装】で答えが出るが、機械語は最小値を `!_` の印に使っていて `!_`。印を別の所へ移す時に直す(利用者の決め 2026-12-23)",
    ("R62", "p : 04x1003\n@p"): "同上(読めない番地を読むとメモリの誤りで止まる)",
}

SNAP = os.path.join(HERE, "tests", "spec_examples.json")      # 見本の写し(仕様のリポジトリの無い所、CI はこれを使う)。`--save` で作り直す

def jobs():
    import json
    ns = {"__file__": os.path.join(HERE, "spec_track.py")}
    src_ = open(os.path.join(HERE, "spec_track.py"), encoding="utf-8").read().split("res = []; skips")[0]
    try: exec(src_, ns); docs_ok = os.path.isdir(ns["docs"])
    except Exception: docs_ok = False
    if not docs_ok or "--snap" in sys.argv:
        d = json.load(open(SNAP, encoding="utf-8")); print("仕様のリポジトリが無いので、見本の写し(%s、%s)で照らす" % (os.path.basename(SNAP), d["rev"]))
        return [tuple(j) for j in d["jobs"]]
    out = harvest(ns)
    if "--save" in sys.argv:
        rev = subprocess.run(["git", "-C", ns["docs"], "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
        json.dump({"rev": rev, "jobs": out}, open(SNAP, "w", encoding="utf-8"), ensure_ascii=False, indent=0); print("見本の写しを書いた: %d 本(%s)" % (len(out), rev))
    return out

def harvest(ns):
    out = []
    for doc in ns["HEAD"]:
        for n, rule, src, defs, right, kind, pre_skip in ns["items"](doc):
            if pre_skip: continue
            exp, warns, none_w = A.expect(right)
            if not exp or exp[0] != "val": continue
            names = {re.match(r"#?([\w']+)", d).group(1) for d in defs if re.match(r"#?([\w']+)", d)}
            pre = "".join(l + "\n" for l in A.PRE.splitlines() if l.split(" ")[0] not in names)
            out.append((doc, n, rule, src, A.fixblank(pre + "\n\n".join(defs) + ("\n\n" if defs else "") + src) + "\n"))
    return out

def same(i, a):
    if i == a: return True
    if re.fullmatch(r"0x[0-9A-F]+", i) and re.fullmatch(r"-?\d+", a): return int(i, 16) == int(a)
    if re.fullmatch(r"\$\w+", i) and re.fullmatch(r"\d+", a): return True
    if i == "__" and a == "[]": return True          # 空の器は `!_`(試験用の表示は `[]` と出す)
    return False

def one(job, W):
    doc, n, rule, src, prog = job
    d = os.path.join(W, "%s%d_%d" % (doc[:3], n, abs(hash(src)) % 10000)); os.makedirs(d, exist_ok=True)
    f = os.path.join(d, "v.sn"); open(f, "w", encoding="utf-8").write(prog)
    env = dict(os.environ, SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
    i = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), f], capture_output=True, text=True, env=env, timeout=120)
    iv = (i.stdout.strip().split("\n") or [""])[-1]
    elf = os.path.join(d, "v.elf")
    a = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "--target=linux", "--elf=" + elf, "-o", os.path.join(d, "v.s"), f],
                       capture_output=True, text=True, env=env, timeout=600)
    if a.returncode or not os.path.exists(elf): return ("refuse", rule, src, iv, "")
    try: q = subprocess.run(["qemu-aarch64", elf], capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return ("ng", rule, src, iv, "(止まらない)")
    qv = (q.stdout.strip().split("\n") or [""])[-1]
    if q.returncode and not q.stdout.strip(): qv = "(止まった: %s)" % q.stderr.strip()[:60]
    return ("ok" if same(iv, qv) else "ng", rule, src, iv, qv)

def main():
    if not shutil.which("qemu-aarch64") or not shutil.which("ld.lld"): print("qemu-aarch64 か ld.lld が無いので見ない"); return 0
    js = jobs(); W = tempfile.mkdtemp(prefix="spec_compile_")
    with cf.ThreadPoolExecutor(max(2, os.cpu_count() or 2)) as ex: rs = list(ex.map(lambda j: one(j, W), js))
    shutil.rmtree(W, ignore_errors=True)
    cnt = {"ok": 0, "refuse": 0, "ng": 0}; bad = 0; seen = set()
    for st, rule, src, iv, qv in rs:
        cnt[st] += 1; k = (rule, src)
        if st == "ng" and k in KNOWN: seen.add(k); "-v" in sys.argv and print("--  %s %r: %s(インタープリタ %s、機械語 %s)" % (rule, src, KNOWN[k], iv, qv)); continue
        if st == "ng": bad += 1; print("NG  %s %r: インタープリタ %s、機械語 %s" % (rule, src, iv, qv))
        elif k in KNOWN: bad += 1; seen.add(k); print("NG  %s %r: %s。KNOWN から消す" % (rule, src, "一致するようになった" if st == "ok" else "断るようになった"))
    for k in KNOWN:
        if k not in seen and k not in {(r[1], r[2]) for r in rs}: bad += 1; print("NG  KNOWN の %r が見本に無い(仕様が変わった?)。KNOWN を直す" % (k,))
    print("%s  仕様の見本 %d 本(一致 %d、断る %d、違う答え %d のうち分かっている物 %d)" % ("ok" if not bad else "NG", len(rs), cnt["ok"], cnt["refuse"], cnt["ng"], len(seen & set(KNOWN))))
    return 1 if bad else 0

if __name__ == "__main__": sys.exit(main())
