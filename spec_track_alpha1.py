"""【現行の処理系(根)用。old/ にも前の処理系用の同名の道具がある】alpha1 の値の段の試験(tools/alpha1_dump.mjs が書き出す JSON 行: src・last・limited)を、こちらの処理系に当てる。
使い方: python3 spec_track_alpha1.py alpha1_cases.jsonl [-v] [-n 件数]   (alpha1_cases.jsonl は old/tools/alpha1_dump.mjs が書く)
  interp: strict の評価器(sign_interp, STRICT_GATES)の最後の値(定義でない行)と alpha1 の答えを比べる
  (コンパイラの値は、この環境では qemu-aarch64 が無く擬似 CPU は印字しないので、ここでは比べない)
比べ方: 平たい並びは alpha1 の綴り(`3 5`)にそろえ、`__` は `!_`、0x・10 進は同じ数に読む。資源の上限を小さくした試験(limited)は数えるだけで食い違いに入れない。
alpha1 が最上位の拠り所(利用者の決め 2026-12-15)なので、食い違いは実装を直す側の宿題。"""
import sys, os, json, io, contextlib, signal, collections
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)      # 根の sign_interp(現行)を読む; sys.setrecursionlimit(30000)
ARGV = [os.path.abspath(a) if a.endswith(".jsonl") else a for a in sys.argv[1:]]
args = [a for a in ARGV if not a.startswith("-")]; os.chdir(here); verbose = "-v" in sys.argv
mode = "interp"
lim_n = int(sys.argv[sys.argv.index("-n") + 1]) if "-n" in sys.argv else 10 ** 9
if "-n" in sys.argv: args = [a for a in args if a != sys.argv[sys.argv.index("-n") + 1]]
import sign_interp as S
def norm(v):
    v = (v or "").strip().replace("__", "!_")
    if v.startswith("[") and v.endswith("]") and "[" not in v[1:-1]: v = " ".join(x.strip() for x in v[1:-1].split(","))
    try: return str(int(v, 0))
    except Exception: return v
class TO(Exception): pass
def alarm(*_): raise TO()
signal.signal(signal.SIGALRM, alarm)
def ours(prog):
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
# 設計者の実装(interpret.js)が、自分の仕様 value_spec.md の V9(下に定義のある名前を引いた行は `!_`)に届いていない所。
# 仕様どおり(こちらの `!_`)が正しい。alpha1/docs/value_spec.md の「実装が V9 に届いていない所」と同じ話なので、
# 食い違いには数えず「設計者の実装の遅れ」に分ける。見分け方は、alpha1 は値を答え、こちらは `!_`(か、`!_` を覚えた後の値)で、
# 入力が「使う行より下に定義のある名前」を含む形に限る(下の表に載せた物だけ)。
V9_LAG = {"k + 1\nk : 5", "f 1\nf : x ? x + 1", "f : x ? x + k\nf 1\nk : 5", "k | 0\nk : 5",
          "y : x + 1\nx : 5\ny\ny + 1", "add : x y ? x + y\nk2 + 1\nk2 : add 1 2",
          "add : x y ? x + y\nka2 5\nka2 : add 1 (3 < 2)", "y : x + 1\nx : 5\ny", "z : x = 5\nx : 5\nz"}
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
        if r == "食い違い" and d["src"] in V9_LAG: r = "設計者の実装の遅れ(V9)"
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
