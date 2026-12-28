#!/usr/bin/env python3
"""build_pdf.py — 中学生向けの本(books/junior/)を 1 冊の PDF にする(この処理系の道具。本の中身ではない)。
使い方: python3 books/junior/build_pdf.py [出す PDF の名前]   (既定: 「Sign ではじめるプログラミング.pdf」をこのフォルダに)
要る物: pandoc(gfm → HTML)、Python の playwright と Chromium(HTML → PDF)、Noto Sans CJK JP のフォント。

- 目次(README.md)・第 1〜12 章・付録の順に並べ、章ごとに改ページする。
- 各章の頭と終わりの前後のリンク(<!-- nav -->)は外し、画面に出ない印(HTML の注釈)も外す。
- 章と章のリンク(01_first-picture.md、…#練習問題の答え)は、PDF の中の飛び先に直す。
  見出しの id は pandoc が作り、章ごとに頭(ch-01- など)を付けて重ならないようにする(pandoc の --id-prefix はリンクにも
  今の章の頭を付けてしまうので使わない)。"""
import os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = ["README.md"] + sorted(f for f in os.listdir(HERE) if re.match(r"\d\d_.*\.md$", f)) + ["appendix.md"]
KEY = {f: ("toc" if f == "README.md" else "apx" if f == "appendix.md" else "ch-" + f[:2]) for f in FILES}


def load(name):
    s = open(os.path.join(HERE, name), encoding="utf-8").read()
    s = re.sub(r"<!-- nav -->.*?<!-- /nav -->\n", "", s, flags=re.S)
    s = re.sub(r"<!--.*?-->\n?", "", s, flags=re.S)
    me = KEY[name]

    def link(m):
        text, target = m.group(1), m.group(2)
        if re.match(r"[a-z]+://", target): return m.group(0)
        path, _, frag = target.partition("#")
        if path == "":                                  # 同じ章の中の飛び先
            return f"[{text}](#{me}-{frag})"
        if path in KEY:                                 # ほかの章
            return f"[{text}](#{KEY[path]}-{frag})" if frag else f"[{text}](#{KEY[path]})"
        return text                                     # 本の外(../README.md など)は、PDF ではリンクにしない
    return re.sub(r"(?<!!)\[([^\]]+)\]\(([^)\s]+)\)", link, s)


def conv(name):
    html = subprocess.run(["pandoc", "-f", "gfm", "-t", "html"], input=load(name), capture_output=True, text=True, check=True).stdout
    html = re.sub(r' id="([^"]+)"', lambda m: f' id="{KEY[name]}-{m.group(1)}"', html)   # 見出しの id に章の頭を付ける(リンクは load で付けてある)
    if name == "README.md": html = html.replace("<table>", '<table class="toc">', 1)
    return f'<section id="{KEY[name]}">{html}</section>'


CSS = """
@page { size: A4; margin: 18mm 16mm 18mm 16mm; }
html { font-family: "Noto Sans CJK JP", "Noto Sans JP", sans-serif; font-size: 10.5pt; line-height: 1.75; color: #1b2430; }
h1 { font-size: 20pt; border-bottom: 3px solid #2155d4; padding-bottom: 4px; margin: 0 0 10px; }
h2 { font-size: 14pt; margin: 22px 0 8px; padding-left: 8px; border-left: 6px solid #2155d4; break-after: avoid; }
h3 { break-after: avoid; }
p, li { orphans: 3; widows: 3; }
a { color: #1f4fbf; text-decoration: none; }
table { border-collapse: collapse; width: 100%; margin: 8px 0 12px; font-size: 10pt; }
tr, th, td { break-inside: avoid; }
thead { display: table-header-group; }
th, td { border: 1px solid #c9d1db; padding: 3px 7px; vertical-align: top; line-height: 1.5; }
table.toc { font-size: 9pt; } table.toc td:first-child, table.toc td:last-child { white-space: nowrap; }
th { background: #eef1f5; }
pre { background: #f4f6f9; border: 1px solid #d6dde6; border-radius: 6px; padding: 8px 10px; font-family: "Noto Sans Mono CJK JP", monospace;
      font-size: 9pt; line-height: 1.5; tab-size: 4; white-space: pre-wrap; overflow-wrap: anywhere; break-inside: avoid; }
code { font-family: "Noto Sans Mono CJK JP", monospace; font-size: 0.92em; background: #f1f3f6; padding: 0 3px; border-radius: 3px; }
pre code { background: none; padding: 0; }
img { max-width: 100%; max-height: 230mm; display: block; margin: 8px auto; break-inside: avoid; border: 1px solid #d6dde6; border-radius: 4px; }
img[src$="_game.png"], img[src*="jr7_off"], img[src*="jr8_hot"], img[src*="jr8_cool"], img[src*="jr11_hot"], img[src*="jr11_dry"], img[src*="jr12_nosensor"]
  { width: 55mm; image-rendering: pixelated; }
img[src*="jr2_game"] { width: 110mm; }
blockquote { margin: 10px 0; padding: 6px 12px; background: #fff8e1; border-left: 5px solid #f2b400; border-radius: 4px; break-inside: avoid; }
blockquote table { background: #fff; }
section { break-after: page; }
section:last-child { break-after: auto; }
strong { color: #0f3a9e; }
"""


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "Sign ではじめるプログラミング.pdf")
    body = "".join(conv(f) for f in FILES).replace('src="images/', 'src="file://' + os.path.join(HERE, "images") + "/")
    html_path = os.path.join(HERE, ".book.html")
    open(html_path, "w", encoding="utf-8").write(f'<!doctype html><html lang="ja"><head><meta charset="utf-8"><style>{CSS}</style></head><body>{body}</body></html>')
    from playwright.sync_api import sync_playwright
    try:
        with sync_playwright() as p:
            b = p.chromium.launch(); pg = b.new_page()
            pg.goto("file://" + html_path); pg.wait_for_timeout(500)
            pg.pdf(path=out, format="A4", print_background=True, display_header_footer=True,
                   header_template='<div style="font-size:7pt;width:100%;text-align:right;padding-right:16mm;color:#888;font-family:Noto Sans CJK JP">Sign ではじめるプログラミング(下書き)</div>',
                   footer_template='<div style="font-size:8pt;width:100%;text-align:center;color:#666"><span class="pageNumber"></span> / <span class="totalPages"></span></div>',
                   margin={"top": "18mm", "bottom": "18mm", "left": "16mm", "right": "16mm"})
            b.close()
    finally:
        os.remove(html_path)
    print(out)


if __name__ == "__main__":
    main()
