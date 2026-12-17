#!/usr/bin/env python3
"""formal/lean/*.lean を import の依存の順に、依存のないものを並列にコンパイルする(CI 用)。
エラー、`sorry`(sorryAx)、ファイル数が EXPECT 個でないこと、のどれかで失敗する。
使い方: LEAN_PATH=<olean の出力先> python3 ci_compile.py <olean の出力先> <EXPECT> [並列数]"""
import glob, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

out, expect = sys.argv[1], int(sys.argv[2])
jobs = int(sys.argv[3]) if len(sys.argv) > 3 else (os.cpu_count() or 2)
os.makedirs(out, exist_ok=True)
here = os.path.dirname(os.path.abspath(__file__))
files = sorted(os.path.basename(f)[:-5] for f in glob.glob(os.path.join(here, "*.lean")))
if len(files) != expect:
    print("ファイル数が %d 個でない: %d 個" % (expect, len(files))); sys.exit(1)
deps = {n: [m for m in re.findall(r"^import (\S+)", open(os.path.join(here, n + ".lean")).read(), re.M) if m in files] for n in files}
env = dict(os.environ, LEAN_PATH=out)

def build(n):
    t = time.time()
    r = subprocess.run(["lean", "-o", os.path.join(out, n + ".olean"), n + ".lean"], cwd=here, capture_output=True, text=True, env=env)
    log = r.stdout + r.stderr
    bad = r.returncode != 0 or re.search(r"declaration uses .sorry.|sorryAx", log)
    print("%-12s %5.0f 秒 %s" % (n, time.time() - t, "失敗" if bad else "ok"), flush=True)
    if bad: print(log[-3000:], flush=True)
    return n, not bad

done, running, failed = set(), {}, False
with ThreadPoolExecutor(jobs) as ex:
    while len(done) < len(files) and not failed:
        for n in files:
            if n not in done and n not in running and all(d in done for d in deps[n]) and len(running) < jobs:
                running[n] = ex.submit(build, n)
        if not running:
            print("循環か依存が解けない"); failed = True; break
        fin, _ = wait(list(running.values()), return_when=FIRST_COMPLETED)
        for n in [k for k, f in running.items() if f in fin]:
            _, ok = running.pop(n).result()
            if ok: done.add(n)
            else: failed = True
sys.exit(1 if failed else 0)
