#!/usr/bin/env python3
"""中学生向けの本(books/junior/)の、値を書いた例を、設計者の alpha の処理系で走らせ、本に書いた答えと比べる。
  python3 books/check_alpha.py <Sign の置き場>      (git clone https://github.com/johnny-shaman/Sign)
教材は、変えずに残してある alpha に合わせる。alpha と答えが違う例は DIFFER に理由と alpha の答えを書き、変わったら知らせる。
見るのは「=> 値」の例と「式」の表だけ。出力・画面・知らせの例は countersign の道具(std.sn・ゲーム機)を使うので、check_books.py だけが見る。
ブロックの見本は、alpha の読む所(Pass 1〜3)を、断りも警告も無く通るかだけを見る。値や動きは比べない。"""
import glob, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); sys.path[:0] = [HERE, ROOT]
import check_books

NO_MEMORY = "alpha のインタープリタは番地の中身を持たない(@v は番地のまま)"
DIFFER = {  # (章, 最後の式) -> (alpha の答え, 理由)
    ("03", "@v"): ("2097152", NO_MEMORY),
    ("12", "2 ^ 70"): ("0", "alpha は 64 ビットで計算し、上のけたを捨てる。本文にもそう書いた"),
}
SAMPLES_OK = {"watch", "func"}   # alpha が断りも警告も無く読む見本。ほかは番地の掛け算(0x8 * i)か、読み取りを実引数に渡す形((@x))で止まる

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

def run(js, items, *opt):
    r = subprocess.run(["node", "--stack-size=8000", os.path.join(HERE, "check_alpha.mjs"), js, *opt], input=json.dumps(items), capture_output=True, text=True, encoding="utf-8", timeout=600)
    got = [json.loads(l) for l in r.stdout.split("\n") if l]
    if r.returncode or len(got) != len(items): sys.exit("alpha の処理系が動きません:\n" + r.stderr[-2000:])
    return got

def main():
    if len(sys.argv) != 2: sys.exit(__doc__)
    src = os.path.join(sys.argv[1], "alpha", "javascript"); bad = 0
    with tempfile.TemporaryDirectory() as d:
        js = os.path.join(d, "javascript"); shutil.copytree(src, js)          # 置き場は汚さない
        for c in (["npm", "ci", "--silent", "--ignore-scripts"], ["npx", "--no-install", "peggy", "-o", "parser.js", "--format", "es", "sign.pegjs"]): subprocess.run(c, cwd=js, check=True)
        ex = examples(); used = set()
        for (ch, line, s, want), r in zip(ex, run(js, [[f"{c}:{l}", s + "\n"] for c, l, s, _ in ex])):
            last = s.strip().split("\n")[-1]; got = r.get("value", "断り: " + r.get("error", "")); exp = want
            if (ch, last) in DIFFER: exp = DIFFER[ch, last][0]; used.add((ch, last))
            if got != exp: bad += 1; print(f"NG  {ch} 章 {line} 行 {last}\n    本: {want}\n    alpha: {got[:300]}")
        for k in DIFFER.keys() - used: bad += 1; print("NG  DIFFER にあるが、本に無い:", k)
        print(f"本の例 {len(ex)} 個: alpha と同じ {sum(1 for c, _, s, _ in ex if (c, s.strip().split(chr(10))[-1]) not in DIFFER)}、違うと分かっている {sum(1 for c, _, s, _ in ex if (c, s.strip().split(chr(10))[-1]) in DIFFER)}、食い違い {bad}")
        import test_blocks_native
        smp = test_blocks_native.examples(open(os.path.join(ROOT, "sign_scratch.html"), encoding="utf-8").read())
        res = run(js, [[i, s] for i, _, s in smp], "--compile"); ok = {r["name"] for r in res if not r.get("error") and not r.get("notes")}
        print(f"ブロックの見本 {len(res)} 個: alpha が断りも警告も無く読む {len(ok)}({'・'.join(sorted(ok))})")
        if ok != SAMPLES_OK: bad += 1; print("NG  SAMPLES_OK と違う。増えたなら直し、減ったなら生成コードを見直す:", sorted(ok ^ SAMPLES_OK))
    sys.exit(bool(bad))

if __name__ == "__main__": main()
