"""設計者の実装(sign-spec の experimental/core0.2、TypeScript)の値の段を、仕様の見本と突き合わせる。spec_track.py(私たちの --strict)と同じ見本・同じ期待。
使い方: python3 spec_track_designer.py [仕様リポジトリのパス(既定 ../sign-spec)] [-v]
前提: node と、設計者の実装のビルド(仕様リポジトリで `cd experimental/core0.2 && tsc --noCheck`、または `npm install && npm run build`。dist/src/evaluate.js ができる)。
読み方: 設計者の実装は「alpha1 の置き換えではない」小さな核で、字下げの引数ブロックや `|…|` などは範囲外。alpha1 の R の例は、設計者の新しい裁定で上書きされていることがある。
 ここで測れるのは『alpha1 の見本にどれだけ合うか』だけで、優劣ではない。前書きの共通の定義は、設計者の読み取りが読めない形があるので、見本が名前で使う物だけを付ける。"""
import sys, os, re, json, subprocess, tempfile, collections
sys.setrecursionlimit(30000)
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
args = [a for a in sys.argv[1:] if not a.startswith("-")]; verbose = "-v" in sys.argv
repo = os.path.abspath(args[0] if args else os.path.join(here, "..", "sign-spec"))
ev = os.path.join(repo, "experimental", "core0.2", "dist", "src", "evaluate.js")
if not os.path.exists(ev): sys.exit("設計者の実装のビルドが無い: " + ev + "(experimental/core0.2 で tsc --noCheck)")
src_t = open(os.path.join(here, "spec_track.py"), encoding="utf-8").read()
sys.argv = ["spec_track.py", repo]
ns = {"__name__": "st", "__file__": os.path.join(here, "spec_track.py")}
exec(compile(src_t[:src_t.index("res = []; skips")], "spec_track_head", "exec"), ns)
A, items, rev = ns["A"], ns["items"], ns["rev"]

def used_pre(text, names):
    words = set(re.findall(r"[A-Za-z_][\w']*", text)); blocks = []; cur = None
    for l in A.PRE.splitlines():
        if not l.strip(): cur = None; continue
        if l[0] in " \t" and cur is not None: cur.append(l); continue
        cur = [l]; blocks.append(cur)
    o = ""
    for b in blocks:
        nm = re.match(r"[\w']+", b[0]).group(0)
        if nm in words and nm not in names: o += "\n".join(b) + "\n\n"
    return o

cases = []
for doc in ns["HEAD"]:
    for n, rule, srcx, defs, right, kind, pre_skip in items(doc):
        if pre_skip: continue
        exp, warns, none_w = A.expect(right)
        if exp is None and not warns and not none_w: continue
        names = {re.match(r"#?([\w']+)", d).group(1) for d in defs if re.match(r"#?([\w']+)", d)}
        full = A.fixblank("".join(l + "\n" for l in A.PRE.splitlines() if l.split(" ")[0] not in names) + "\n\n".join(defs) + ("\n\n" if defs else "") + srcx) + "\n"
        prog = A.fixblank(used_pre(srcx + "\n" + "\n".join(defs), names) + "\n\n".join(defs) + ("\n\n" if defs else "") + srcx) + "\n"
        o, e, ws = A.run(full); why = A.judge(exp, warns, none_w, o, e, ws)
        cases.append({"rule": rule, "line": n, "src": srcx[:60], "prog": prog, "exp": exp, "warns": sorted(warns), "ours": "ng" if why else "ok"})

MJS = """import fs from "fs";
import { evaluateProgram, printValue } from %s;
const cases = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const res = cases.map(c => { try { const r = evaluateProgram(c.prog); const last = r.values.length ? r.values[r.values.length - 1] : undefined;
  return { notYet: last && last.notYet !== undefined ? String(last.notYet) : null, out: last && last.notYet === undefined ? printValue(last.value) : "", reasons: r.notices.map(n => n.reason ?? n.kind ?? String(n)), threw: null };
 } catch (e) { return { notYet: null, out: "", reasons: [], threw: (e.name || "") + ": " + String(e.message).slice(0, 120) }; } });
fs.writeFileSync(process.argv[3], JSON.stringify(res));
"""
with tempfile.TemporaryDirectory() as d:
    open(os.path.join(d, "cases.json"), "w", encoding="utf-8").write(json.dumps(cases, ensure_ascii=False))
    open(os.path.join(d, "run.mjs"), "w", encoding="utf-8").write(MJS % json.dumps("file://" + ev))
    subprocess.run(["node", os.path.join(d, "run.mjs"), os.path.join(d, "cases.json"), os.path.join(d, "res.json")], check=True, timeout=900)
    res = json.load(open(os.path.join(d, "res.json"), encoding="utf-8"))

norm = lambda o: re.sub(r"[\[\],]", " ", o).split()
val = collections.Counter(); nm = collections.Counter(); ours = collections.Counter(); bad = []
for c, r in zip(cases, res):
    exp, warns, rs = c["exp"], set(c["warns"]), set(r["reasons"])
    if exp is None: k = "知らせだけ"
    elif r["notYet"] is not None: k = "未実装"
    elif exp[0] == "refuse": k = "一致" if (r["threw"] and exp[1] in r["threw"]) or any(exp[1] in x for x in rs) else "食い違い"
    else: k = "食い違い" if r["threw"] or (norm(r["out"]) != exp[1] and not (exp[1] == ["!_"] and norm(r["out"]) == ["!_"])) else "一致"
    val[k] += 1
    if exp is not None: ours["一致" if c["ours"] == "ok" else "食い違い"] += 1
    if k == "食い違い": bad.append((c["rule"], c["line"], c["src"][:40], (r["threw"] or r["out"])[:40], exp))
    if warns: nm["一致" if warns <= rs else ("未実装" if r["notYet"] else "食い違い")] += 1
tot = val["一致"] + val["食い違い"] + val["未実装"]
print("仕様リポジトリ HEAD %s、設計者の実装 experimental/core0.2" % rev)
print("設計者の実装: 値・断り %s  (%d 件のうち 一致 %.1f%%、未実装を除くと %.1f%%)" % (dict(val), tot, 100 * val["一致"] / tot, 100 * val["一致"] / max(1, tot - val["未実装"])))
print("設計者の実装: 知らせの名前を期待する見本 %s" % dict(nm))
print("私たちの --strict(同じ見本): 値・断り %s  (%.1f%%)" % (dict(ours), 100 * ours["一致"] / max(1, sum(ours.values()))))
if verbose:
    for b in bad: print(*b)
