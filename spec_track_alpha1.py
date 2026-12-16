"""alpha1 の値の段の試験(tools/alpha1_dump.mjs が書き出す JSON 行: src・last・limited)を、こちらの処理系に当てる。
使い方: python3 spec_track_alpha1.py alpha1_cases.jsonl [interp|asm] [-v] [-n 件数]
  interp: strict の評価器(sign_interp, STRICT_GATES)の最後の値(定義でない行)と alpha1 の答えを比べる
  asm   : コンパイラ(--asm --strict)の出力と比べる(出せないは断り扱い)
比べ方: 平たい並びは alpha1 の綴り(`3 5`)にそろえ、`__` は `!_`、0x・10 進は同じ数に読む。資源の上限を小さくした試験(limited)は数えるだけで食い違いに入れない。
alpha1 が最上位の拠り所(利用者の決め 2026-12-15)なので、食い違いは実装を直す側の宿題。"""
import sys, os, json, io, contextlib, signal, collections
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here); sys.setrecursionlimit(30000)
ARGV = [os.path.abspath(a) if a.endswith(".jsonl") else a for a in sys.argv[1:]]
args = [a for a in ARGV if not a.startswith("-")]; os.chdir(here); verbose = "-v" in sys.argv
mode = args[1] if len(args) > 1 else "interp"
lim_n = int(sys.argv[sys.argv.index("-n") + 1]) if "-n" in sys.argv else 10 ** 9
if "-n" in sys.argv: args = [a for a in args if a != sys.argv[sys.argv.index("-n") + 1]]
import fuzz_sir as F, sign_interp as S
def norm(v):
    v = (v or "").strip().replace("__", "!_")
    if v.startswith("[") and v.endswith("]") and "[" not in v[1:-1]: v = " ".join(x.strip() for x in v[1:-1].split(","))
    try: return str(int(v, 0))
    except Exception: return v
class TO(Exception): pass
def alarm(*_): raise TO()
signal.signal(signal.SIGALRM, alarm)
if mode == "asm":
    src = open("spec_track_asm.py", encoding="utf-8").read(); sys.argv = ["x"]
    g = {"__name__": "__main__", "__file__": os.path.join(here, "spec_track_asm.py")}
    with contextlib.redirect_stdout(io.StringIO()): exec(compile(src[:src.index("stat = {")], "s", "exec"), g)
def ours(prog):
    if mode == "asm":
        st, out = g["compile_run"](prog + "\n")
        return ("断り", out) if st in ("refuse", "trap") else (("壊れ", out) if st == "crash" else ("値", out))
    S.STRICT_GATES = True
    try:
        S.MEMORY.clear(); S.WARNINGS.clear()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            nodes = S.parse_source(prog); r = S.run(prog)
        if len(nodes) == len(r): r = [v for v, nd in zip(r, nodes) if (nd[1] if nd[0] == "export" else nd)[0] not in ("def", "opdef")]
        v = r[-1] if r else None
        return ("値", "!_" if v is None or S.is_unit(v) else S.show(v))
    except TO: raise
    except BaseException as e: return ("断り", type(e).__name__ + str(e)[:40].replace("\n", " "))
    finally: S.STRICT_GATES = False
cnt = collections.Counter(); shown = 0
def main():
    global shown
    for i, l in enumerate(open(args[0], encoding="utf-8")):
        if i >= lim_n: break
        d = json.loads(l)
        if d.get("limited"): cnt["上限つき(数えない)"] += 1; continue
        signal.alarm(10)
        try: k, got = ours(d["src"])
        except TO: k, got = "壊れ", "時間切れ"
        finally: signal.alarm(0)
        r = "一致" if k == "値" and norm(got) == norm(d["last"]) else ("断り" if k == "断り" else ("壊れ" if k == "壊れ" else "食い違い"))
        cnt[r] += 1
        if verbose and r in ("食い違い", "壊れ") and shown < 80: shown += 1; print(repr(d["src"][-90:]), "alpha1", d["last"], "こちら", got)
    print(dict(cnt))
# 深さの上限(V10)は再帰の上限から決まるので、実コマンドと同じ大きいスタックで走らせる。signal は主スレッドでしか使えないので、主スレッドのスタックを広げて自分を起動し直す
if __name__ == "__main__":
    import resource
    if os.environ.get("SPEC_ALPHA1_CHILD") != "1":
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK); want = 512 * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_STACK, (want if hard == resource.RLIM_INFINITY or hard >= want else hard, hard))
        os.environ["SPEC_ALPHA1_CHILD"] = "1"; os.execv(sys.executable, [sys.executable, os.path.join(here, "spec_track_alpha1.py")] + ARGV)
    sys.setrecursionlimit(200000)
    main()
