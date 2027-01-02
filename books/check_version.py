#!/usr/bin/env python3
"""中学生向けの本(books/junior/)の、値を書いた例を、設計者の処理系で走らせて比べる。
  python3 books/check_version.py <Sign の置き場> [--alpha | --alpha2] [--list]      (git clone https://github.com/johnny-shaman/Sign)
既定は alpha1(この本の版)。countersign の `--check-int --strict` が alpha1 と同じ答えになる組み合わせなので、alpha1 とはその答えを比べる。
--alpha は教材用に固めて残してある前の版、--alpha2 は今も動いている次の版。--list は、答えの違う例を並べる。この 2 つは、本に書いた答え(既定のモード)と比べる。
本と答えが違うと分かっている例は EXPECT に理由と一緒に書き、変わったら知らせる。alpha1・alpha2 の処理系が「まだ持っていない」と断る形は、違いではなく「まだ」と数える。
見るのは「=> 値」の例と「式」の表だけ。出力・画面・知らせの例は countersign の道具(std.sn・ゲーム機)を使うので、check_books.py だけが見る。
ブロックの見本は、その処理系が断りも警告も無く読むかだけを見る(alpha は型の段まで、alpha1・alpha2 は読む段まで)。値や動きは比べない。"""
import glob, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); sys.path[:0] = [HERE, ROOT]
import check_books

# 版 -> {(章, 最後の式): その版の答え}。「断る」は走らせる前に断る
EXPECT = {
    "alpha1": {},
    "alpha": {
        ("03", "@v"): "2097152",                              # インタープリタは番地の中身を持たず、番地のまま返す
        ("05", "[>] xs~"): "断る", ("05", "[<] xs~"): "断る",   # 比較の区間は、流れを取れない
        ("05", "[+] ([* 2,] xs~)~"): "断る",                   # 名前でない流れの要素の型が決まらない
        ("12", "2 ^ 70"): "0",                                # 64 ビットで計算し、上のけたを捨てる。本文にもそう書いた
    },
    "alpha2": {                                               # Sign 063d8a97(2027-01-02)。動いている途中の版なので、CI の版を進めたら見直す
        # 頭に何も付かない数は小数
        ("01", "7 / 2"): "3.5", ("08", "ahtdeg 2349"): "23.99", ("08", "ahtdeg 2760"): "28.1", ("12", "2 ^ 70"): "1.1805916207174113e+21",
        ("11", "di 30 70"): "81.38", ("11", "di 25 50"): "71.775", ("11", "di 28 60"): "77.032", ("11", "di 32 40"): "79.172", ("11", "di 26 80"): "76.512", ("11", "di 33 30"): "78.541",
        # 成り立った比べが返す辺が違う
        ("06", "hit 44 38"): "54", ("06", "hit 84 80"): "96",
    },
}
# 断りも警告も無く読む見本。流れは、道具の `lv` の形を alpha1・alpha2 が断る。alpha は番地の掛け算(0x8 * i)と、読み取りを実引数に渡す形((@x))で止まる
NINE = {"ball", "catch", "ghost", "watch", "shoot", "draw", "func", "net", "sense"}
SAMPLES = {"alpha1": NINE, "alpha2": NINE, "alpha": {"watch", "func"}}

def examples():
    """本の例 [(章, 行, 源, 本の答え)]"""
    out = []
    for f in sorted(glob.glob(os.path.join(HERE, "junior", "[01]*.md"))):
        ch, ctx = os.path.basename(f)[:2], ""
        for line, kind, arg, body in check_books.items(f):
            if kind in ("例", "続き"):
                ctx = ctx + "\n\n" + body if kind == "続き" else body
                m = re.search(r"=> (.+?)(?: 知らせ.*)?$", arg)
                if m and "知らせ" not in arg: out.append((ch, line, ctx, m[1].strip()))
            elif kind == "表":
                for row in body.split("\n"):
                    q = re.findall(r"`([^`]+)`", row)
                    if len(q) >= 2: out.append((ch, line, ctx + "\n\n" + q[0].replace("\\|", "|"), q[1].replace("\\|", "|")))
            elif kind == "式":
                for m in re.finditer(r"^(.*?)\s+`\s*=>\s*(.+)$", body, re.M): out.append((ch, line, ctx + "\n\n" + m[1].strip(), m[2].strip()))
    return out

def setup(src, d):
    """処理系を写して使えるようにする(元の置き場は汚さない)"""
    js = os.path.join(d, "javascript"); shutil.copytree(src, js, ignore=shutil.ignore_patterns("node_modules"))
    for c in (["npm", "ci", "--silent", "--ignore-scripts"], ["npx", "--no-install", "peggy", "-o", "parser.js", "--format", "es", "sign.pegjs"]): subprocess.run(c, cwd=js, check=True)
    return js

def run(js, version, items, *opt):
    r = subprocess.run(["node", "--stack-size=8000", os.path.join(HERE, "check_version.mjs"), js, version, *opt], input=json.dumps(items), capture_output=True, text=True, encoding="utf-8", timeout=600)
    got = [json.loads(l) for l in r.stdout.split("\n") if l]
    if r.returncode or len(got) != len(items): sys.exit(f"{version} の処理系が動きません:\n" + r.stderr[-2000:])
    return got

def strict(src):
    """countersign の REPL を `--check-int --strict` で走らせた、最後の答え"""
    src = re.sub(r"\n{3,}", "\n\n", re.sub(r"\n(?=\S)", "\n\n", src.strip()))      # REPL は空行で 1 つの入力が終わる
    r = subprocess.run([sys.executable, os.path.join(ROOT, "sign.py"), "--check-int", "--strict"], input=src + "\n\n\n", capture_output=True, text=True, encoding="utf-8", timeout=120)
    out = [l.strip() for l in re.sub(r"(sign|\.+)> ", "", r.stdout).split("\n")]
    out = [l for l in out if l and not re.match("知らせ|警告|情報", l)]
    return out[-1] if out else "答えが無い: " + r.stderr[-200:]

def main():
    args = sys.argv[1:]; version = next((v for v in ("alpha", "alpha2") if "--" + v in args), "alpha1"); show = "--list" in args
    args = [a for a in args if a not in ("--alpha", "--alpha1", "--alpha2", "--list")]
    if len(args) != 1 or args[0].startswith("-"): sys.exit(__doc__)
    same = diff = refused = yet = bad = 0; known = EXPECT[version]; base = "--check-int --strict" if version == "alpha1" else "本"; used = set()
    with tempfile.TemporaryDirectory() as d:
        js = setup(os.path.join(args[0], version, "javascript"), d); ex = examples()
        for (ch, line, s, want), r in zip(ex, run(js, version, [[f"{c}:{l}", s + "\n"] for c, l, s, _ in ex])):
            key = (ch, s.strip().split("\n")[-1]); got = r.get("value", "断る")
            if version == "alpha1": want = strict(s)
            if version != "alpha" and re.search("では、まだ.*持っていません", r.get("error", "")): yet += 1; continue
            if got == want: same += 1
            elif got == "断る": refused += 1
            else: diff += 1
            if key in known: used.add(key)
            if got != known.get(key, want): bad += 1; print(f"NG  {ch} 章 {line} 行 {key[1]}\n    {base}: {want}\n    {version}: {got[:200]} {r.get('error', '')[:200]}")
            elif show and got != want: print(f"  {ch} 章 {line} 行 {key[1]} | {base}: {want} | {version}: {got} {r.get('error', '')[:120]}")
        for k in known.keys() - used: bad += 1; print("NG  EXPECT にあるが、本に無い:", k)
        import test_blocks_native
        smp = test_blocks_native.examples(open(os.path.join(ROOT, "sign_scratch.html"), encoding="utf-8").read())
        res = run(js, version, [[i, s] for i, _, s in smp], "--read"); ok = {r["name"] for r in res if not r.get("error") and not r.get("notes")}
        if ok != SAMPLES[version]: bad += 1; print("NG  SAMPLES と違う。増えたなら直し、減ったなら生成コードを見直す:", sorted(ok ^ SAMPLES[version]))
    print(f"{version}: 本の例 {len(ex)} 個を{base}の答えと比べて、同じ {same}・違う {diff}・断る {refused}・処理系がまだ持たない {yet}。ブロックの見本 {len(res)} 個のうち、断りも警告も無く読む {len(ok)}。表と食い違い {bad}")
    sys.exit(bool(bad))

if __name__ == "__main__": main()
