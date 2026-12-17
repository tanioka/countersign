"""評価器どうしの違いの原因を、signet-ring の規則を 1 つずつ切って確かめる。切ったら根の答えと同じになる規則が、違いの原因。
入力: {"k","src","mode","root"} の JSON 行 / 出力: {"k","mode","why"}。
  実引数 = 器を関数へ渡すと、裸の口が前から要素を取る(`add [1 2]` は 3)。根は器を 1 つの実引数として渡す
  並び   = 空白で並べた器は同じ階に平らに繋がる(`xs ys` は 1 2 3 4)。根は入れ子 `[[1, 2], [3, 4]]`
  積     = `,` は浅い項を深い階へ揃える(`1 , [2 3]` は [[1], [2, 3]])。根は揃えない
  Float  = 並べた数に Float があれば Int も Float へ上がる(`[1 2.5]` は [1.0, 2.5])。根は上げない
  layer  = option.ms の無いファイルは L4 で、番地の算術を書けない(R62)。根は layer を見ない"""
import sys, os, json, tempfile
here = os.path.dirname(os.path.abspath(__file__)); RING = os.path.join(os.path.dirname(here), "signet-ring"); Q = [json.loads(l) for l in sys.stdin]
import fork, canon
sys.path.remove(here) if here in sys.path else None
sys.path.insert(0, RING); W = tempfile.mkdtemp(); os.chdir(W); open("q.txt", "w").close(); os.environ["DT_CHECKINT"] = "1"
import sign_interp as S
sys.argv = ["dt.py", "q.txt", "noasm"]; ns = {"__name__": "dt", "__file__": os.path.join(RING, "dt.py")}
exec(compile(open(os.path.join(RING, "dt.py"), encoding="utf-8").read(), "dt.py", "exec"), ns)


def flat_off():
    def stack(items):
        items = [x for x in items if not (S.is_unit(x) or x is S.ID)]
        if not items: return S.UNIT
        if any(isinstance(x, str) for x in items) and all(isinstance(x, str) or S.is_num(x) for x in items): return "".join("%s" % x for x in items)
        return S.promote_flat(list(items)) if all(S.rank(x) == 0 for x in items) else list(items)
    def mu(v):
        if not (isinstance(v, list) and not isinstance(v, (S.Struct, dict)) and S.rank(v) >= 2): return v
        out = []
        for x in v: out.extend(x) if isinstance(x, list) and not isinstance(x, (S.Struct, dict)) else out.append(x)
        return out
    S.stack = stack; S.mu = mu


def args_off(): S.SPREAD_ARGS[0] = False
def prod_off(): S.align_rows = lambda vals: list(vals)
def float_off(): S.promote_flat = lambda r: r
def layer_off(): S.file_layer = lambda p: 0


import itertools
ONE = [("実引数", args_off), ("並び", flat_off), ("積", prod_off), ("Float", float_off), ("layer", layer_off)]
VAR = [("・".join(n for n, _ in c), [f for _, f in c]) for k in (1, 2, 3) for c in itertools.combinations(ONE, k)]
for d in Q:
    want = canon.canon(d["root"]); why = "ほか"
    for nm, offs in VAR:
        def go():
            for o in offs: o()
            print(ns["interp"](d["src"] + "\n", d["mode"] == "strict"))
        end, o, e = fork.call(go, 15)
        if end == "ok" and not o.startswith("ERR ") and canon.canon(o.strip()) == want: why = nm; break
    print(json.dumps({"k": d["k"], "mode": d["mode"], "why": why}, ensure_ascii=False), flush=True)
