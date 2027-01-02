#!/usr/bin/env python3
"""build.py — ブロックのエディタを、ブラウザだけで動く形(ファイルを置くだけの Web サイト)にまとめる。

    python3 web/build.py                 web/dist/ に作る
    python3 web/build.py --serve[=8770]  作って、この計算機の中で開けるように配る(http://127.0.0.1:8770/)
    python3 web/build.py --out=フォルダ
    python3 web/build.py --single=x.html HTML 1 個(約 9 MB)にまとめる。ファイルを開くだけで動く(サーバーも通信も要らない。URL が無い時や、USB メモリで配る時に)

中身: index.html(sign_scratch.html に web/run.js を入れた物)・worker.mjs・sign.zip(処理系。今のファイルのまま)・pyodide/(ブラウザで動く Python)。
Pyodide は、版と中身のハッシュを決めて npm の置き場から取り、web/.cache/ に残す(リポジトリには入れない)。"""
import base64, gzip, hashlib, io, json, os, shutil, sys, tarfile, urllib.request, zipfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
PYODIDE = "314.0.8"
SHA512 = "74Wq1kXOC+CCEzAfxuRAO701nAcCMLjf8NrwvWpu8S41dVMXwXmLQ05dYB+F4e46AdnGo0oq7YHSVUpHsoarLQ=="      # npm の integrity(pyodide-314.0.8.tgz)
PYFILES = ["pyodide.mjs", "pyodide.asm.mjs", "pyodide.asm.wasm", "python_stdlib.zip", "pyodide-lock.json"]
NOTICE = """このサイトに入っている物

- Sign ブロックでゲーム・Sign の処理系(countersign): https://github.com/tanioka/countersign
- Sign 言語: https://github.com/johnny-shaman/Sign(利用の条件は license/ の文書)
- Pyodide %s(pyodide/ の中): Mozilla Public License 2.0。源は https://github.com/pyodide/pyodide
- CPython の標準ライブラリ(pyodide/python_stdlib.zip): Python Software Foundation License。https://docs.python.org/3/license.html
- 英語の段の表: 『CEFR-J Wordlist Version 1.6』 東京外国語大学投野由紀夫研究室。http://www.cefr-j.org/download.html
""" % PYODIDE


def pyodide():
    """版を決めた Pyodide の、要るファイルだけを {名前: 中身} で返す。"""
    tgz = os.path.join(HERE, ".cache", f"pyodide-{PYODIDE}.tgz")
    ok = lambda b: base64.b64encode(hashlib.sha512(b).digest()).decode() == SHA512
    data = open(tgz, "rb").read() if os.path.exists(tgz) else b""
    if not ok(data):
        url = f"https://registry.npmjs.org/pyodide/-/pyodide-{PYODIDE}.tgz"; print("取っています:", url, flush=True)
        with urllib.request.urlopen(url, timeout=120) as r: data = r.read()
        if not ok(data): raise SystemExit("取った Pyodide の中身が、決めてあるハッシュと違います")
        os.makedirs(os.path.dirname(tgz), exist_ok=True)
        with open(tgz, "wb") as f: f.write(data)
    with tarfile.open(fileobj=io.BytesIO(data)) as t: return {n: t.extractfile("package/" + n).read() for n in PYFILES}


def engine():
    """処理系のファイル(install_manifest.txt と、ゲーム機・web/webrun.py)を 1 つの zip にする。中身が同じなら同じ zip になる。"""
    names = [l.strip() for l in open(os.path.join(ROOT, "install_manifest.txt"), encoding="utf-8") if l.strip() and not l.startswith("#")]
    files = {n: os.path.join(ROOT, n) for n in names + ["sign_console.py"]}; files["webrun.py"] = os.path.join(HERE, "webrun.py")
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for n in sorted(files): z.writestr(zipfile.ZipInfo(n), open(files[n], "rb").read(), zipfile.ZIP_DEFLATED)
    return buf.getvalue()


def page():
    html = open(os.path.join(ROOT, "sign_scratch.html"), encoding="utf-8").read(); mark = '<script id="webrun"></script>'
    assert html.count(mark) == 1, "sign_scratch.html に、run.js を入れる所がありません"
    js = open(os.path.join(HERE, "run.js"), encoding="utf-8").read(); assert "</script" not in js
    return html.replace(mark, '<script id="webrun">\n' + js + "</script>")


def build(out):
    shutil.rmtree(out, ignore_errors=True); os.makedirs(os.path.join(out, "pyodide"))
    for n, b in pyodide().items(): open(os.path.join(out, "pyodide", n), "wb").write(b)
    open(os.path.join(out, "sign.zip"), "wb").write(engine())
    shutil.copyfile(os.path.join(HERE, "worker.mjs"), os.path.join(out, "worker.mjs"))
    for n, s in (("index.html", page()), ("NOTICE.txt", NOTICE)): open(os.path.join(out, n), "w", encoding="utf-8", newline="\n").write(s)
    shutil.copytree(os.path.join(ROOT, "license"), os.path.join(out, "license"))
    open(os.path.join(out, ".nojekyll"), "w").close()                    # GitHub Pages に、置いたファイルをそのまま配らせる
    return out


def single(path):
    """サイトの中身を全部、HTML 1 個に埋める。"""
    files = {**pyodide(), "sign.zip": engine()}; work = open(os.path.join(HERE, "worker.mjs"), encoding="utf-8").read()
    a, b = work.index("// <load>"), work.index("// </load>"); work = work[:a] + open(os.path.join(HERE, "single.js"), encoding="utf-8").read() + work[b:]
    data = {n: base64.b64encode(gzip.compress(x, 9, mtime=0)).decode() for n, x in files.items()}
    js = """window.SIGN_WORKER = (() => {
  const D = %s, W = %s;
  let files = null;
  const open_ = async s => new Uint8Array(await new Response(new Blob([Uint8Array.from(atob(s), c => c.charCodeAt(0))]).stream().pipeThrough(new DecompressionStream("gzip"))).arrayBuffer());
  return () => { const w = new Worker("data:text/javascript;charset=utf-8," + encodeURIComponent(W), {type: "module"});
    files ||= (async () => { const F = {}; for (const n in D) { F[n] = await open_(D[n]); delete D[n]; } return F; })();
    files.then(files => w.postMessage({t: "files", files})); return w; };
})();
""" % (json.dumps(data), json.dumps(work, ensure_ascii=False).replace("</", "<\\/"))
    html = page().replace('<script id="webrun">\n', '<!--\n' + NOTICE + '-->\n<script>\n' + js + '</script>\n<script id="webrun">\n', 1)
    with open(path, "w", encoding="utf-8", newline="\n") as f: f.write(html)
    return path


def server(out, port):
    """配るだけの小さなサーバー(自分の計算機の中だけ)。"""
    import functools, http.server
    class H(http.server.SimpleHTTPRequestHandler):
        extensions_map = {**http.server.SimpleHTTPRequestHandler.extensions_map, ".mjs": "text/javascript", ".wasm": "application/wasm"}
        def log_message(self, *a): pass
        def end_headers(self): self.send_header("Cache-Control", "no-cache"); super().end_headers()
    return http.server.ThreadingHTTPServer(("127.0.0.1", port), functools.partial(H, directory=out))


def main(argv):
    out, port, one = os.path.join(HERE, "dist"), None, None
    for a in argv:
        if a.startswith("--out="): out = os.path.abspath(a[6:])
        elif a.startswith("--single="): one = os.path.abspath(a[9:])
        elif a == "--serve" or a.startswith("--serve="): port = int(a[8:] or 8770)
        else: print(__doc__); return 2
    if one: print("作りました:", single(one), f"({os.path.getsize(one) / 1e6:.1f} MB)"); return 0
    if os.path.isdir(out) and os.listdir(out) and not os.path.exists(os.path.join(out, "worker.mjs")):
        print(f"{out} には、ほかの物が入っています。空のフォルダを指定してください"); return 2       # 作り直す時に丸ごと消すので、前に作った物だけを消す
    build(out); print("作りました:", out, f"({sum(os.path.getsize(os.path.join(d, f)) for d, _, fs in os.walk(out) for f in fs) / 1e6:.1f} MB)")
    if port is not None:
        s = server(out, port); print(f"http://127.0.0.1:{port}/ を開いてください(止めるには Ctrl+C)")
        try: s.serve_forever()
        except KeyboardInterrupt: print()
    return 0


if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
