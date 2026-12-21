"""formal/lean の .lean を import の順にすべて組み立てる(エラー・sorry があれば失敗)。

使い方: python3 build_tree.py [出力先] [並列数]
- 出力先(既定 /tmp/olean)に .olean を書き、ログは 出力先/logs に置く。
- どれか 1 つでもエラーか sorry があれば、終わりに一覧を出して 1 で終わる。
"""
import glob, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
out = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else "/tmp/olean"
jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
lean = os.environ.get("LEAN", "lean")
os.makedirs(os.path.join(out, "logs"), exist_ok=True)
files = sorted(os.path.basename(f)[:-5] for f in glob.glob(os.path.join(here, "*.lean")))
deps = {n: [m for m in re.findall(r"^import (\S+)", open(os.path.join(here, n + ".lean")).read(), re.M) if m in files] for n in files}
env = dict(os.environ, LEAN_PATH=out)


def build(n):
    t = time.time()
    r = subprocess.run([lean, "-o", os.path.join(out, n + ".olean"), n + ".lean"], cwd=here, capture_output=True, text=True, env=env)
    log = r.stdout + r.stderr
    open(os.path.join(out, "logs", n + ".log"), "w").write(log)
    bad = r.returncode != 0 or re.search(r"(^|\s)error[:(]|declaration uses .sorry.|sorryAx", log)
    return n, ("fail" if bad else "ok"), time.time() - t


status = {}
pending = set(files)
t0 = time.time()
with ThreadPoolExecutor(jobs) as ex:
    running = {}
    while pending or running:
        for n in sorted(pending):
            if len(running) >= jobs:
                break
            if any(status.get(d) in ("fail", "skip") for d in deps[n]):
                status[n] = "skip"; pending.discard(n); continue
            if all(status.get(d) == "ok" for d in deps[n]):
                running[n] = ex.submit(build, n); pending.discard(n)
        done = [k for k, f in running.items() if f.done()]
        for k in done:
            n, st, dt = running.pop(k).result(); status[n] = st
            print("%-14s %4s %6.1fs" % (n, st, dt), flush=True)
        if not done:
            time.sleep(0.5)
bad = [n for n, v in status.items() if v != "ok"]
print("%d ファイル、%.0f 秒。ok %d" % (len(files), time.time() - t0, len(files) - len(bad)))
for n in bad:
    print("  %s: %s" % (n, status[n]))
    if status[n] == "fail":
        print(open(os.path.join(out, "logs", n + ".log")).read()[-3000:])
sys.exit(1 if bad else 0)
