"""signet-ring(tanioka/ring-of-signs)の法則ごとの期待値(signet_laws/*.json: 源 → 期待の値)を、コンパイラ(--asm --strict)に当てる。
使い方: python3 spec_track_laws.py [-v]   食い違い(出せて動いたが値が違う)が既知の数を超えたら exit 1。
値の比べは、`__` と `!_` を同じに、数は 0x・10 進を同じに読む(機械語は数を 10 進で出す)。signet-ring の読みであって仕様そのものではない(alpha1 の文面が先)。"""
import sys, os, json, io, contextlib
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here)
src = open("spec_track_asm.py", encoding="utf-8").read(); argv = sys.argv[:]; sys.argv = ["x"]
g = {"__name__": "__main__", "__file__": os.path.join(here, "spec_track_asm.py")}
with contextlib.redirect_stdout(io.StringIO()): exec(compile(src[:src.index("stat = {")], "s", "exec"), g)
def nz(x):
    x = x.strip().replace("__", "!_")
    try: return str(int(x, 0))
    except Exception: return x
KNOWN = 7                     # 既知の食い違い(`$vs + 8x00F8` の綴り・`$$inc ' 0`・inc を定義しない前書きなど。-v で一覧)
cnt = {"一致": 0, "断り": 0, "食い違い": 0}
for f in sorted(os.listdir("signet_laws")):
    for prog, exp in json.load(open(os.path.join("signet_laws", f), encoding="utf-8")).items():
        st, out = g["compile_run"](prog + "\n")
        k = "一致" if st == "ok" and nz(out) == nz(exp) else ("断り" if st in ("refuse", "trap") else "食い違い")
        cnt[k] += 1
        if k == "食い違い" and "-v" in argv: print(f, repr(prog[-60:]), "期待", exp, "実", out)
print(cnt)
sys.exit(1 if cnt["食い違い"] > KNOWN else 0)
