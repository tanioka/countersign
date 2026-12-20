#!/usr/bin/env python3
"""test_books_compile.py — 本の例(books/ の `<!-- 例 … -->` と `<!-- 続き … -->`)をコンパイルし、qemu で走らせて、本に書いた出力と比べる。
books/check_books.py は処理系の答えを見る。ここではコンパイラを見る。印が 断り・(既定)・(--strict) の例は見ない。
  - 出力の書いてある例: 標準出力が本と同じ
  - 値の例(`=> 7`)と知らせの例: 出せて、終わりまで走る(値は、最後の行が印字できる形なら照合 dt.py が別に見ている)
出せない事が分かっている例は KNOWN に、わけと一緒に書く。出せるようになったら落ちるので、そこから消す。
使い方: python3 test_books_compile.py [巻の名前の一部]"""
import concurrent.futures as cf, os, shutil, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "books"))
import check_books as B
KNOWN = {("01_recipes.md", "age_at : i ?"): "自分への呼びで、器の引数を差し込み(ins)の答えに変える並べ替え",
         ("09_messages-and-errors.md", "nofile.sn"): "無いファイルの取り込みは、コンパイラでは断る",
         ("10_resource-limits.md", "println_int (deep 100000)"): "深さの上限が処理系と違う(コンパイラは答えが出る)【実装】",
         ("10_resource-limits.md", "println_int ((deep 100000) | 3)"): "同上"}
def main():
    if not shutil.which("qemu-aarch64") or not shutil.which("ld.lld"): print("qemu-aarch64 か ld.lld が無いので見ない"); return 0
    W = B.workdir(); jobs = []; pick = sys.argv[1] if len(sys.argv) > 1 else ""
    for f in B.DONE:
        if pick not in f: continue
        ctx = ""; its = B.items(os.path.join(HERE, "books", f))
        for q, (ln, kind, arg, body) in enumerate(its):
            if kind == "ファイル":
                p = os.path.join(W, arg.split()[0]); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w", encoding="utf-8").write(body + "\n")
            if kind == "例": ctx = body
            elif kind == "続き": ctx += "\n\n" + body
            else: continue
            w, only, _ = B.words(arg)
            if "断り" in w or only: continue
            want = None
            if "出力" in w: want = w["出力"].replace("\\n", "\n") or next((x[3] for x in its[q + 1:q + 2] if x[1] == "出力"), None)
            jobs.append((f, ln, ctx, want, "utf32" in w))
    def go(a):
        i, (f, ln, src, want, u32) = a; d = os.path.join(W, "日本語") if u32 else W; p = os.path.join(d, "zzq%d.sn" % i); open(p, "w", encoding="utf-8").write(src + "\n")
        _, e, rc = B.sh([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--real-dev", "--no-lint", "--elf=" + p + ".elf", "-o", p + ".s", p], d)
        if rc: return f, ln, src, "断り: " + " ".join(l for l in e.split("\n") if "出せません" in l or "読めません" in l)[:300] or e[-300:]
        r = subprocess.run(["qemu-aarch64", p + ".elf"], cwd=d, input=b"", capture_output=True, timeout=300); got = r.stdout.decode("utf-8", "replace")
        if r.returncode: return f, ln, src, "終了 %d: %s" % (r.returncode, r.stderr.decode("utf-8", "replace")[-200:])
        return f, ln, src, None if want is None or B.trim(got) == B.trim(want) else "違う: %r ← 本は %r" % (got[-200:], want[-200:])
    with cf.ThreadPoolExecutor(os.cpu_count() or 2) as ex: res = list(ex.map(go, enumerate(jobs)))
    bad = 0; seen = set()
    for f, ln, src, why in res:
        k = next((k for k in KNOWN if k[0] == f and k[1] in src), None)
        if k and why: seen.add(k); print("--  %s:%d %s" % (f, ln, KNOWN[k])); continue
        if why or k: bad += 1; print("NG  %s:%d %s" % (f, ln, why or "出せるようになった。KNOWN から消す"))
    print("%s本の例 %d 本(出力を比べた物 %d、出せないと分かっている物 %d)" % ("ok  " if not bad else "NG  ", len(res), sum(1 for j in jobs if j[3] is not None), len(seen)))
    return 1 if bad else 0
if __name__ == "__main__": sys.exit(main())
