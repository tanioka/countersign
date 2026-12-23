#!/usr/bin/env python3
"""sign_asm.py は式の節を id() で引く表をいくつも持つ。作り捨ての節が解放されて id が別の節に再利用されると、表が違う節に当たり、
出る機械語が偶然に左右される。再利用が絶対に起きない場合(SIGN_KEEP_ALL=1: kind に入る節を全部生かす)と通常の場合で、
samples/ の機械語が 1 バイトも違わないことを見る。新しい id() の表を、節を生かさずに足すと、ここで落ちる。"""
import sample_path          # 試験の置き場を用意する(最初に取り込む)
import os, sys, glob, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
SAMP = sorted(glob.glob(os.path.join(HERE, "samples", "*.sn")))
d = tempfile.mkdtemp()
def build(arg):
    f, keep = arg
    out = os.path.join(d, os.path.basename(f) + (".k" if keep else ".n") + ".s")
    env = dict(os.environ); env.pop("SIGN_KEEP_ALL", None)
    if keep: env["SIGN_KEEP_ALL"] = "1"
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--strict", "--charset=utf32", "--target=linux", f, "-o", out],
                       capture_output=True, text=True, timeout=300, env=env)
    return open(out, "rb").read() if r.returncode == 0 and os.path.exists(out) else ("断り: " + (r.stderr.strip().splitlines() or [""])[-1][:100]).encode()
jobs = [(f, k) for f in SAMP for k in (False, True)]
with ThreadPoolExecutor(2) as ex: res = list(ex.map(build, jobs))
bad = 0; made = 0
for i, f in enumerate(SAMP):
    a, b = res[2 * i], res[2 * i + 1]; made += not a.startswith("断り".encode())
    if a != b: bad += 1; print("NG  %s: 全部生かすと機械語が変わる" % os.path.basename(f))
print("ok  samples %d 本(機械語が出たのは %d 本)の機械語が、節を全部生かす場合と同じ" % (len(SAMP), made) if not bad else "")
if made < 30: print("NG  機械語が出た samples が少なすぎる: %d 本" % made); bad += 1
print("\n" + ("全部通った" if not bad else "%d 件 食い違い" % bad)); sys.exit(1 if bad else 0)
