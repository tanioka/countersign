#!/usr/bin/env python3
"""test_compile_cost.py — tools/compile_cost.py(コンパイルの時間とメモリを測る道具)が、測れた数を出し、測れない源では訳を言って続けること。Windows でも同じに走る(CI の install.ps1 の job)"""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); TOOL = os.path.join(HERE, "tools", "compile_cost.py"); bad = 0
sys.stdout.reconfigure(errors="replace")                # 英語版の Windows の文字の表でも止まらない
def check(name, c, why=""):
    global bad
    print(("ok  " if c else "NG  ") + name, "" if c else why); bad += not c
def run(*a):
    r = subprocess.run([sys.executable, TOOL, *a], capture_output=True, env=dict(os.environ, PYTHONIOENCODING="utf-8")); return r.returncode, r.stdout.decode("utf-8").replace("\r", ""), r.stderr.decode("utf-8")
def rows(t): return {m[1].strip(): (int(m[2]), float(m[3]), int(m[4])) for m in re.finditer(r"(?m)^(.+?) +(\d+) +(\d+\.\d\d) +(?:\d+\.\d\d-\d+\.\d\d|1 回だけ) +(\d+) +(?:-|\d+\.\d\d)$", t)}
with tempfile.TemporaryDirectory() as d:
    ok, ng = os.path.join(d, "足し算.sn"), os.path.join(d, "ng.sn")
    open(ok, "w", encoding="utf-8").write("f : n ?\n\tn > 0 : n + (f (n - 1))\n\t0\n\nf 10\n"); open(ng, "w", encoding="utf-8").write("x : (\n")
    rc, t, e = run("--rounds=2", ok); r = rows(t)
    check("源を測る", rc == 0 and set(r) == {"初回だけ", "1 + 2 だけ", "足し算.sn"}, t + e)
    check("版の行に、読めない書式が残らない", re.search(r"(?m)^版: (?:[0-9a-f]{7,} \d{4}-\d\d-\d\d|不明.*)$", t) is not None, t)
    check("数がありうる大きさ", bool(r) and all(20 < i < 5000 and 0 < s < 60 and 10 < mb < 2000 for i, s, mb in r.values()), str(r))
    check("初回は、コンパイラ自身の翻訳の分だけ重い", bool(r) and r["初回だけ"][2] > r["1 + 2 だけ"][2], str(r))
    check("一時フォルダに写しを残さない", not [x for x in os.listdir(d) if not x.endswith(".sn")], str(os.listdir(d)))
    rc, t, e = run("--rounds=1", ng, ok)
    check("測れない源は訳を言い、次へ進む", rc == 1 and "ng.sn: 測れません: " in t and "足し算.sn" in rows(t), t + e)
    r = subprocess.run([sys.executable, TOOL, "--rounds=1", ok], capture_output=True, env=dict(os.environ, PYTHONIOENCODING="ascii"))
    check("画面の文字の表に無い字があっても止まらない", r.returncode == 0 and b"fib" not in r.stdout and re.search(rb"\d+\.\d\d", r.stdout) is not None, str(r.stderr[-300:]))
rc, t, e = run("--なに"); check("知らないオプション", rc == 1 and "知らないオプション" in e and "Traceback" not in e, e)
print("失敗 %d" % bad); sys.exit(bool(bad))
