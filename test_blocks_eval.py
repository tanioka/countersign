#!/usr/bin/env python3
"""test_blocks_eval.py — ブロックエディタ(sign_blocks.html)がページの中で出す値と、生成した Sign を処理系で走らせた値が同じかを見る。
ページは Sign を走らせず、自分の評価器(「値と評価」の節)で値を見せる。処理系の規則が変わると、ここが置いていかれる。
  1. 見本(EX)・決めた形: 単位の形の比べ(`0 < x`・`1 <= x` は右、ほかは左)、小数の剰余、けたの多い整数、「無い」の書き方
  2. 乱数のブロック: 演算・数・「無い」・関数(条件の行・仮引数・呼び)を組み、ページの値と、エディタのサーバーが走らせた答えを比べる
  3. 乱数の本体(集合と矢印の盤): 書いた本体 `g : x ? 〈本体〉` の値を、ページの読み(parseBody・evalAst)と処理系で比べる
ページの台本を node で走らせる(画面の部分は使わない)。node が無ければ飛ばす。
使い方: python3 test_blocks_eval.py [乱数の数]"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import concurrent.futures as cf, json, os, random, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
NODE = shutil.which("node")
fails = 0

def check(name, got, want):
    global fails
    if got == want: print("ok ", name)
    else: fails += 1; print("NG ", name, "\n    got ", got, "\n    want", want)

def page_js():
    """sign_blocks.html から、状態・値と評価・生成・見本・本体の読みの節を切り出す(画面に触る所は使わない)"""
    h = open(os.path.join(HERE, "sign_blocks.html"), encoding="utf-8").read()
    cut = lambda a, b: h[h.index(a):h.index(b)]
    core = cut("let S=null, selected=null, uid=1;", "/* ---------- 描画 ---------- */")
    core = core.replace('const $=s=>document.querySelector(s);', '')
    ex = cut("const EX={", "const exSel=")
    body = cut("/* --- 本体の式", "function infer(")
    return core + "\n" + ex + "\n" + body

RUNNER = r"""
const q = JSON.parse(require("fs").readFileSync(0, "utf8")); const out = [];
const valOf = () => { const m = S.tabs[0]; const rs = Object.values(m.nodes).filter(n => n.type === "result").sort((a, b) => a.y - b.y || a.x - b.x);
  const ev = evaluator(); return rs.map(r => show(ev(m, r.id, {}, new Map()))); };
for (const k of q.ex) { S = EX[k].build(); out.push({text: generate().text, vals: valOf()}); }
for (const s of q.boards) { S = s; out.push({text: generate().text, vals: valOf()}); }
for (const [b, x] of q.bodies) { const pb = parseBody(b); if (pb.err) { out.push(null); continue; }
  const xv = x.includes(".") ? new Flt(parseFloat(x)) : toI(x); out.push({val: show(evalAst(pb.ast, xv))}); }
process.stdout.write(JSON.stringify(out));
"""

def run_page(q):
    r = subprocess.run([NODE, "-e", page_js() + RUNNER], input=json.dumps(q), capture_output=True, text=True, timeout=300)
    if r.returncode: raise SystemExit("node が失敗しました:\n" + r.stderr[-2000:])
    return json.loads(r.stdout)

import sign_editor
def run_vals(src):
    """エディタのサーバーが走らせる道(sign_editor.py の作業プロセス。既定のモード)で、結果の行(定義でない行)の答え"""
    r = sign_editor.call_worker("run", {"code": src, "strict": False, "opt": False})
    return r["results"] if not r.get("error") else ["(エラー) " + str(r["error"])[:200]]

def last_vals(src, n):
    return run_vals(src)[-n:] if n else []

# ---------------------------------------------------------------- 板を組む(Python の側で。ページと同じ形の JSON)
class Board:
    def __init__(self):
        self.uid = 1; self.S = {"active": "main", "tabs": [{"id": "main", "name": "main", "params": [], "nodes": {}}]}
    def tab(self, name, params):
        t = {"id": "t%d" % len(self.S["tabs"]), "name": name, "params": params, "nodes": {}}; self.S["tabs"].append(t)
        for i, p in enumerate(params): self.node(t, "param", name=p, y=16 + 74 * i)
        return t
    def node(self, t, typ, y=0, **props):
        i = "n%d" % self.uid; self.uid += 1
        t["nodes"][i] = dict({"id": i, "type": typ, "x": 0, "y": y, "inputs": {}}, **props); return i
    def link(self, t, to, port, frm): t["nodes"][to]["inputs"][port] = frm
    def param(self, t, name): return next(k for k, n in t["nodes"].items() if n["type"] == "param" and n["name"] == name)

LEAF = ["0", "1", "2", "3", "5", "7", "-1", "-3", "0.5", "2.0", "1.5", "0.0", "1.0", "-0", "123456789012345", "U", "U"]
OPS = ["+", "-", "*", "/", "%", "<", "<=", ">", ">=", "=", "&", "|"]

def random_board(rnd):
    b = Board(); m = b.S["tabs"][0]
    use_f = rnd.random() < 0.5
    f = b.tab("f", ["a", "b"]) if use_f else None
    def mk(t, d, ps=False):
        if d == 0 or rnd.random() < 1 / 3:
            if ps and rnd.random() < 0.5: return b.param(t, rnd.choice("ab"))
            v = rnd.choice(LEAF)
            return b.node(t, "unit") if v == "U" else b.node(t, "num", value=v)
        o = b.node(t, "op", op=rnd.choice(OPS)); b.link(t, o, "a", mk(t, d - 1, ps)); b.link(t, o, "b", mk(t, d - 1, ps)); return o
    r = b.node(m, "result")
    if use_f:
        rows = rnd.randint(1, 2); cs = b.node(f, "cases", rows=rows)
        for i in range(rows): b.link(f, cs, "c%d" % i, mk(f, rnd.randint(1, 2), True)); b.link(f, cs, "v%d" % i, mk(f, rnd.randint(0, 1), True))
        if rnd.random() < 0.75: b.link(f, cs, "d", mk(f, rnd.randint(0, 1), True))
        b.link(f, b.node(f, "result"), "in", cs)
        c = b.node(m, "call", fn="f"); b.link(m, c, "a0", mk(m, rnd.randint(0, 1))); b.link(m, c, "a1", mk(m, rnd.randint(0, 1)))
        if rnd.random() < 0.6: b.link(m, r, "in", c)
        else: o = b.node(m, "op", op=rnd.choice(OPS)); b.link(m, o, "a", c); b.link(m, o, "b", mk(m, 1)); b.link(m, r, "in", o)
    else: b.link(m, r, "in", mk(m, rnd.randint(1, 3)))
    return b.S

def simple(expr_nodes):
    """main に 1 つの式。expr_nodes(b, m) が式の節を返す"""
    b = Board(); m = b.S["tabs"][0]; r = b.node(m, "result"); b.link(m, r, "in", expr_nodes(b, m)); return b.S

def op2(op, a, c):
    def f(b, m):
        mk = lambda v: b.node(m, "unit") if v == "U" else b.node(m, "num", value=v)
        o = b.node(m, "op", op=op); b.link(m, o, "a", mk(a)); b.link(m, o, "b", mk(c)); return o
    return f

def fall(b):
    """f : a b ? / b : 2 > (無い) / a  を f (0 - 1) 3 で呼ぶ"""
    m = b.S["tabs"][0]; f = b.tab("f", ["a", "b"]); cs = b.node(f, "cases", rows=1)
    g = b.node(f, "op", op=">"); b.link(f, g, "a", b.node(f, "num", value="2")); b.link(f, g, "b", b.node(f, "unit"))
    b.link(f, cs, "c0", b.param(f, "b")); b.link(f, cs, "v0", g); b.link(f, cs, "d", b.param(f, "a")); b.link(f, b.node(f, "result"), "in", cs)
    c = b.node(m, "call", fn="f"); b.link(m, c, "a0", b.node(m, "num", value="-1")); b.link(m, c, "a1", b.node(m, "num", value="3")); return c

def body_random(rnd):
    L = ["0", "1", "2", "3", "5", "x", "x", "0.5", "2.0", "1.0", "0.0", "-1", "-3", "123456789012345"]
    def mk(d): return rnd.choice(L) if d == 0 or rnd.random() < 1 / 3 else "(%s %s %s)" % (mk(d - 1), rnd.choice(OPS), mk(d - 1))
    s = mk(rnd.randint(1, 3)); return s[1:-1] if s.startswith("(") else s

def main():
    if not NODE: print("node が無いので見ない"); return 0
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 250
    rnd = random.Random(20261231)
    fixed = [("単位の形: 0 < 負の数(右は字面でない)は右", op2("<", "0", "-3"), "!_"), ("単位の形: 0 > 負の数は右の数", op2(">", "0", "-3"), "-3"),
             ("字面どうしの 0 < 5 は左の 0", op2("<", "0", "5"), "0"), ("1 < 5 は左の 1(単位の形は 1 の <= >= だけ)", op2("<", "1", "5"), "1"),
             ("1 <= 負の数でない字面は左", op2("<=", "1", "5"), "1"), ("1.0 >= 0 - 3 は右", op2(">=", "1.0", "-3"), "-3"),
             ("0 = 0 は左(= は単位の形でない)", op2("=", "0", "0"), "0"), ("0 < 無い は無い", op2("<", "0", "U"), "!_"),
             ("小数の剰余は割る数の符号(Python の %)", op2("%", "-1", "1.5"), "0.5"), ("小数を 0 で割った剰余は nan", op2("%", "1.5", "0"), "nan"),
             ("整数を 0 で割ると無い", op2("/", "7", "0"), "!_"), ("無い + 5 は 5", op2("+", "U", "5"), "5"),
             ("けたの多い整数(既定のモードは限りなし)", op2("*", "123456789012345", "123456789012345"), str(123456789012345 ** 2)),
             ("-0 は (0 - 0) と書く", op2("*", "-0", "1.5"), "0.0")]
    fixed.append(("条件が成り立てば、値が無くてもそれが答え", lambda b, m: fall(b), "!_"))
    q = {"ex": ["sum", "unit", "nest"], "boards": [simple(f) for _, f, _ in fixed] + [random_board(rnd) for _ in range(n)],
         "bodies": [[body_random(rnd), rnd.choice(["0", "1", "2", "-2", "0.5", "7"])] for _ in range(n)]}
    res = run_page(q)
    # 1. 見本
    for k, r in zip(q["ex"], res[:3]):
        nv = len(r["vals"]); got = last_vals(r["text"], nv)
        check("見本 %s: ページの値と処理系の答えが同じ" % k, r["vals"], got)
        check("見本 %s: 手で書いた !_・未定義の名前 __ を出さない" % k, ("!_" in r["text"], re.search(r"\b__\b", r["text"]) is not None), (False, False))
    off = 3
    # 決めた形
    for (name, _, want), r in zip(fixed, res[off:off + len(fixed)]):
        check(name, (r["vals"][0], last_vals(r["text"], 1)[0]), (want, want))
    off += len(fixed)
    # 2. 乱数のブロック
    boards = res[off:off + n]; off += n
    with cf.ThreadPoolExecutor(8) as ex: got = list(ex.map(lambda r: last_vals(r["text"], len(r["vals"])), boards))
    bad = [(r["text"], r["vals"], g) for r, g in zip(boards, got) if r["vals"] != g]
    for t, v, g in bad[:5]: print("   ", t.replace("\n", " ⏎ "), "ページ", v, "処理系", g)
    check("乱数のブロック %d 個: ページの値と処理系の答えが同じ" % n, len(bad), 0)
    # 3. 乱数の本体
    bodies = [(b, x, r) for (b, x), r in zip(q["bodies"], res[off:]) if r]
    def one(t):
        b, x, _ = t; xl = "(0 - %s)" % x[1:] if x.startswith("-") else x
        return last_vals("g : x ? %s\n\ng %s" % (b, xl), 1)[0]
    with cf.ThreadPoolExecutor(8) as ex: got = list(ex.map(one, bodies))
    bad = [(b, x, r["val"], g) for (b, x, r), g in zip(bodies, got) if r["val"] != g]
    for b, x, v, g in bad[:5]: print("    g : x ? %s   x=%s ページ %s 処理系 %s" % (b, x, v, g))
    check("乱数の本体 %d 個: ページの読みの値と処理系の答えが同じ" % len(bodies), len(bad), 0)
    print("\n全部通った" if not fails else "\n%d 個が違う" % fails)
    return 1 if fails else 0

if __name__ == "__main__": sys.exit(main())
