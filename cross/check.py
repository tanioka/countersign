"""check.py — 同じ源を 2 つの処理系(old/ = 前の countersign の処理系、根 = signet-ring から来た今の処理系)の評価器とコンパイラに通し、答えを照らして仕分ける。
使い方: python3 cross/check.py [オプション]
  --spec=DIR     仕様のリポジトリ(johnny-shaman/Sign)。付けると、仕様の見本(alpha1/docs)も試験に入れ、strict では設計者の alpha1 本体の答えを正解役に並べる(node と、alpha1/javascript での npm install が要る)
  --alpha1=FILE  alpha1 の試験を書き出した JSON 行(spec_track_alpha1.py と同じ物)も試験に入れる
  --core=DIR     設計者の実装 experimental/core0.2 を tsc --noCheck で組んだ場所。答えを参考に並べる(正解役ではない)
  --why          評価器どうしの違いを、原因の規則ごとに分ける(why.py)
  --part=K/N     N 分割の K 番目だけ(K は 0 から)
  --jobs=J       並列の数(既定は CPU の数)
  --out=FILE     1 件ずつの結果(JSON 行)
  --from=FILE    走らせずに、前の結果を仕分けるだけ
  --list=仕分け  その仕分けの源と答えを並べる(例 --list=評価器が違う)
  --check        cross/known.json に無い食い違いがあれば 1 で終わる
  --save         今の食い違いを cross/known.json に書く
今の処理系の試験(tests/cases*.txt)は、いつも入れる。"""
import sys, os, re, json, glob, hashlib, subprocess, collections, tempfile
here = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(here); sys.path.insert(0, here); KNOWN = os.path.join(here, "known.json")
from canon import canon
opt = dict((a[2:].split("=", 1) + [True])[:2] for a in sys.argv[1:] if a.startswith("--")); MODES = ("strict", "default")
if set(opt) - {"spec", "core", "why", "alpha1", "part", "jobs", "out", "from", "list", "check", "save", "help"} or "help" in opt: print(__doc__); sys.exit(0 if "help" in opt else 2)


def key(src): return hashlib.sha1(src.encode()).hexdigest()[:12]


def sources():
    seen = {}
    for f in sorted(glob.glob(os.path.join(ROOT, "tests", "cases*.txt"))):
        for l in open(f, encoding="utf-8"):
            if "§" not in l: continue
            n, s = l.rstrip("\n").split("§", 1); s = s.replace("⏎", "\n").replace("⇥", "\t"); seen.setdefault(key(s), ["ring:%s:%s" % (os.path.basename(f)[:-4], n), s])
    if "spec" in opt:
        src = open(os.path.join(ROOT, "old", "spec_track.py"), encoding="utf-8").read(); a0 = sys.argv; sys.argv = ["spec_track.py", os.path.abspath(opt["spec"])]; sys.path.insert(0, ROOT)
        ns = {"__name__": "st", "__file__": os.path.join(ROOT, "old", "spec_track.py")}; exec(compile(src[:src.index("res = []; skips")], "spec_track", "exec"), ns); sys.argv = a0; A = ns["A"]
        for doc in ns["HEAD"]:
            for n, rule, s, defs, right, kind_, skip in ns["items"](doc):
                if skip: continue
                names = {m.group(1) for m in (re.match(r"#?([\w']+)", d) for d in defs) if m}; words = set(re.findall(r"[A-Za-z_][\w']*", s + "\n" + "\n".join(defs))); pre = ""
                for b in re.split(r"\n(?=\S)", A.PRE.strip("\n")):                              # 前書きの定義は、使う物だけ付ける
                    nm = re.match(r"[\w']+", b)
                    if nm and nm.group(0) in words and nm.group(0) not in names: pre += b.rstrip("\n") + "\n\n"
                p = A.fixblank(pre + "\n\n".join(defs) + ("\n\n" if defs else "") + s); seen.setdefault(key(p), ["spec:%s:%d" % (rule, n), p])
    if "alpha1" in opt:
        for i, l in enumerate(open(opt["alpha1"], encoding="utf-8")):
            d = json.loads(l)
            if not d.get("limited"): seen.setdefault(key(d["src"]), ["alpha1:%d" % i, d["src"]])
    k, n = map(int, opt.get("part", "0/1").split("/"))
    return [{"k": h, "id": v[0], "src": v[1]} for i, (h, v) in enumerate(seen.items()) if i % n == k]


def run(Q):
    J = int(opt.get("jobs", os.cpu_count() or 1)); res = {d["k"]: {"k": d["k"], "id": d["id"], "src": d["src"]} for d in Q}; jobs = []; chunk = [Q[i:i + 100] for i in range(0, len(Q), 100)]
    for c in chunk: jobs += [("root", [sys.executable, os.path.join(here, "root.py")], c), ("ring", [sys.executable, os.path.join(here, "ring.py")], c)]
    if "spec" in opt: jobs.append(("a", ["node", "--stack-size=4000", os.path.join(here, "alpha1.mjs"), os.path.abspath(opt["spec"])], Q))
    if "core" in opt: jobs.append(("core", ["node", "--stack-size=4000", os.path.join(here, "core02.mjs"), os.path.abspath(opt["core"])], Q))
    work(jobs, res, J); return list(res.values())


def work(jobs, res, J):
    live = []; total = len(jobs); done = 0
    while jobs or live:
        while jobs and len(live) < J:
            w, cmd, c = jobs.pop(0); i = tempfile.TemporaryFile(); i.write("".join(json.dumps({x: d[x] for x in ("k", "src", "mode", "root") if x in d and (x != "root" or w == "why")}) + "\n" for d in c).encode()); i.seek(0); o = tempfile.TemporaryFile(); e = tempfile.TemporaryFile()
            live.append((subprocess.Popen(cmd, stdin=i, stdout=o, stderr=e), w, c, o, e))
        t = live.pop(0); t[0].wait(); t[3].seek(0); t[4].seek(0); got = 0; done += 1
        for l in t[3].read().decode("utf-8", "replace").splitlines():
            try: x = json.loads(l)
            except ValueError: continue
            if isinstance(x, dict) and x.get("k") in res:
                r = res[x["k"]]; got += 1
                if t[1] == "why": r.setdefault("why", {})[x["mode"]] = x["why"]
                else: r[t[1]] = x["a"] if "a" in x else {m: x[m] for m in MODES}
                if "end" in x: r["end"] = x["end"]
        if got != len(t[2]): print("%s: %d 件のうち %d 件しか答えが無い: %s" % (t[1], len(t[2]), got, t[4].read().decode("utf-8", "replace")[-300:]), file=sys.stderr)
        if done % 20 == 0: print("%d/%d" % (done, total), file=sys.stderr, flush=True)


def why(R):
    res = {d["k"]: d for d in R}; q = [{"k": d["k"], "src": d["src"], "mode": m, "root": d["root"][m][0][1]} for d in R for m in MODES if "root" in d and "ring" in d and any(x.startswith("評価器が違う") for x in judge(d, m))]
    work([("why", [sys.executable, os.path.join(here, "why.py")], q[i:i + 60]) for i in range(0, len(q), 60)], res, int(opt.get("jobs", os.cpu_count() or 1)))


NAMES = ("根の評価器", "根のコンパイラ", "signet の評価器", "signet のコンパイラ")          # 札の「根」は old/ の処理系、「signet」は今の処理系(known.json の札と合わせて、前の名前のまま)


def judge(d, m):
    """仕分けの名前の並び。4 つの答えと、strict なら alpha1 の答えから決める"""
    if d.get("end"): return ["対象外(最後が定義で、答えが無い)"]
    four = (d.get("root") or {m: [["壊れ", ""]] * 2})[m] + (d.get("ring") or {m: [["壊れ", ""]] * 2})[m]; a = d.get("a") if m == "strict" else None; out = []
    V = [canon(x[1]) if x[0] == "値" else None for x in four]; has = [x[0] == "値" for x in four]
    for e, c, nm in ((0, 1, "根"), (2, 3, "signet")):
        if four[c][0] == "違う" or has[e] and has[c] and V[e] != V[c]: out.append("%s: コンパイラが評価器と違う" % nm)
        for j in (e, c):
            if four[j][0] in ("壊れ", "時間切れ"): out.append("%s: %s" % (NAMES[j], four[j][0]))
        if four[c][0] == "罠" and has[e]: out.append("%s: コンパイラが罠で止まる" % nm)
    if has[0] and has[2] and V[0] != V[2]:
        w = ""
        if a and a[0] == "値": x = canon(a[1]); w = "(alpha1 は根と同じ)" if x == V[0] else "(alpha1 は signet と同じ)" if x == V[2] else "(alpha1 はどちらとも違う)"
        elif a: w = "(alpha1 は断る)"
        old = m == "default" and (d.get("why") or {}).get(m, "ほか") == "ほか" and d["root"]["strict"][0][0] == "値" and canon(d["root"]["strict"][0][1]) == V[2]
        out.append("評価器が違う: 根の既定だけが --strict の読みと違う" if old else "評価器が違う" + (": " + d["why"][m] if m in d.get("why", {}) else "") + w)
    elif a and a[0] == "値" and (has[0] or has[2]) and canon(a[1]) != (V[0] if has[0] else V[2]): out.append("評価器は同じで alpha1 と違う")
    if has[0] != has[2] and not {four[0][0], four[2][0]} & {"壊れ", "時間切れ"}: out.append("片方の評価器だけ断る: " + ("signet" if has[0] else "根") + ("" if not a else "(alpha1 は値)" if a[0] == "値" else "(alpha1 は断る)"))
    if has[0] and has[2] and V[0] == V[2]:
        r = [n for n, j in (("根", 1), ("signet", 3)) if four[j][0] == "断り"]
        if r: out.append("コンパイラが断る: " + "・".join(r))
    return out or ["すべて同じ" if all(has) else "どちらも断る" if not any(has) else "ほか"]


def main():
    if "from" in opt: R = [json.loads(l) for l in open(opt["from"], encoding="utf-8")]
    else:
        R = run(sources())
    if "why" in opt: why(R)
    if "out" in opt:
            with open(opt["out"], "w", encoding="utf-8") as f: f.writelines(json.dumps(d, ensure_ascii=False) + "\n" for d in R)
    now = {}
    for m in MODES:
        C = collections.Counter(); per = collections.Counter(d["id"].split(":")[0] for d in R)
        for d in R:
            j = judge(d, m); C.update(j); bad = sorted({re.sub(r"(評価器が違う).*", r"\1", x) for x in j if x.startswith(("根: ", "signet: ", "評価器が違う")) or "壊れ" in x})          # 原因と alpha1 の答えは、走らせ方で付いたり付かなかったりするので入れない
            if bad: now.setdefault(d["k"], {"id": d["id"]})[m] = bad
            if "list" in opt and any(x.startswith(opt["list"]) for x in j):
                f = [x[1] if x[0] == "値" else x[0] + " " + x[1][:50] for x in d.get("root", {m: [["", ""]] * 2})[m] + d.get("ring", {m: [["", ""]] * 2})[m]]
                print("%s [%s] %r\n    根 %s | %s  signet %s | %s%s" % (m, d["id"], d["src"][-220:], *f, "  alpha1 " + (d["a"][1] if d["a"][0] == "値" else "断り") if "a" in d and m == "strict" else "") + ("  core0.2 " + (d["core"][1] if d["core"][0] == "値" else "断り") if "core" in d else ""))
        print("== %s(%d 件: %s)" % ("--strict" if m == "strict" else "既定", len(R), "・".join("%s %d" % x for x in per.items())))
        for k, n in sorted(C.items(), key=lambda t: -t[1]): print("  %6d  %s" % (n, k))
    if "save" in opt: json.dump(dict(sorted(now.items())), open(KNOWN, "w", encoding="utf-8"), ensure_ascii=False, indent=0, sort_keys=True); print("書きました: cross/known.json(%d 件)" % len(now))
    if "check" in opt:
        old = json.load(open(KNOWN, encoding="utf-8")); new = [(v["id"], m, x) for k, v in now.items() for m in MODES for x in v.get(m, []) if x not in old.get(k, {}).get(m, [])]
        for x in new[:40]: print("新しい食い違い: %s %s %s" % x)
        print("新しい食い違い %d 件" % len(new)); return 1 if new else 0
    return 0


if __name__ == "__main__": sys.exit(main())
