#!/usr/bin/env python3
"""README の先頭の例が本当にそのとおり動き、README が指すファイル・見出しがあるか。"""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); bad = 0
def check(name, got, want):
    global bad
    ok = got == want; bad += not ok; print(("ok  " if ok else "NG  ") + name + ("" if ok else "\n    得た: %r\n    期待: %r" % (got, want)))


t = open("README.md", encoding="utf-8").read(); src = open("samples/readme_demo.sn", encoding="utf-8").read()
check("載せた源が samples/readme_demo.sn と同じ", "```\n" + src + "```" in t, True)
want = re.search(r"\$ python3 sign\.py samples/readme_demo\.sn\n(.*?)```", t, re.S).group(1)
for m in ([], ["--strict"]): check("載せた出力 " + " ".join(m), subprocess.run([sys.executable, "sign.py", *m, "samples/readme_demo.sn"], capture_output=True, text=True, env={**os.environ, "SIGN_SHOW_LAST": "0"}).stdout, want)
slug = lambda h: re.sub(r"[^\w\- ]", "", h.strip().lower()).replace(" ", "-")
heads = {slug(h) for h in re.findall(r"(?m)^#+ (.*)$", t)}
check("指す先がある", [x for x in re.findall(r"\]\(([^)\s]+)\)", t) if not x.startswith("http") and not (x[1:] in heads if x[0] == "#" else os.path.exists(x.split("#")[0]))], [])
check("載せた命令のファイルがある", [c for c in re.findall(r"(?m)^python3 \S+.*$", t) if not all(os.path.exists(w) for w in re.findall(r"(?:samples|tools|sign_projects|tests)/[\w./-]+|\bsign\w*\.py|\bdt\.py|\ba64emu\.py", c))], [])
print("全部通った" if not bad else "落ちた: %d 件" % bad); sys.exit(1 if bad else 0)
