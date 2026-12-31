#!/usr/bin/env python3
"""sign_asm.py は式の節を id() で引く表をいくつも持つ。作り捨ての節が解放されて id が別の節に再利用されると、表が違う節に当たり、
出る機械語が偶然に左右される。再利用が絶対に起きない場合(SIGN_KEEP_ALL=1: kind に入る節を全部生かす)と通常の場合で、
samples/ の機械語が 1 バイトも違わないことを見る。新しい id() の表を、節を生かさずに足すと、ここで落ちる。"""
import sample_path          # 試験の置き場を用意する(最初に取り込む)
import os, sys, glob, subprocess, tempfile, random
try: import resource
except ImportError: resource = None             # Windows には無い(メモリの上限を付けずに走る)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "old"))
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
d = tempfile.mkdtemp()
SAMP = sorted(glob.glob(os.path.join(HERE, "samples", "*.sn")))
# samples/ 以外の入力: test_asm.py の Int の固定ケース、test_asm_strict.py の `$`・構造体の固定ケース、乱数の式(種を固定)
import pi_check as P, fuzz_sir as F
from fixblank import fix
_progs = [("case_" + nm, fix(t)) for nm, t in P.load_int_cases()] + [("fixed_" + nm, t) for nm, t in P.load_fixed_cases()]
_r = random.Random(20261224); F.FLOW_RATE[0] = 0.3; F.LIST_RATE[0] = 0.3
_progs += [("fuzz_%02d" % k, fix(F.program(_r))) for k in range(60)]

# 実引数が実行時に `!_` になりうる関数の呼びが並びの中にある式(V3 の組み分け。v3ok の表が id を鍵にする)。ふつうの乱数の式では出ない形で、
# 節を生かす修正を外すと、これらのうち数本で機械語が変わる(探して見つけた形)
_r3 = random.Random(5)
def _ex(ps, dep):
    if dep == 0 or _r3.random() < .25: return _r3.choice(ps + [str(_r3.randint(1, 9))]) if ps else str(_r3.randint(1, 9))
    return "(%s %s %s)" % (_ex(ps, dep - 1), _r3.choice(["+", "-", "*", ">", "<"]), _ex(ps, dep - 1))
def _v3prog():
    out = []; fs = []
    for i in range(_r3.randint(2, 3)):
        k = _r3.randint(1, 3); ps = ["a", "b", "c"][:k]
        out.append("g%d : %s ?\n\t%s > %s : %s\n\t%s" % (i, " ".join(ps), _ex(ps, 2), _ex(ps, 1), _ex(ps, 2), _ex(ps, 2))); fs.append(("g%d" % i, k))
    def item(ps, dep):
        x = _r3.random()
        if x < .5: g, gk = _r3.choice(fs); return "(" + g + " " + " ".join("(" + _ex(ps, 2) + ")" for _ in range(gk)) + ")"
        if x < .6 and dep > 0: return "(" + " ".join(item(ps, dep - 1) for _ in range(_r3.randint(2, 4))) + ")"
        return str(_r3.randint(1, 9))
    for i in range(_r3.randint(1, 3)):
        ps = ["x", "y"][:_r3.randint(1, 2)]
        out.append("h%d : %s ? %s" % (i, " ".join(ps), " ".join(item(ps, 1) for _ in range(_r3.randint(3, 7))))); fs.append(("h%d" % i, len(ps)))
    out.append(" ".join(item([], 1) for _ in range(_r3.randint(3, 8))))
    return "\n\n".join(out) + "\n"
_progs += [("v3_%03d" % k, _v3prog()) for k in range(240)]
EXTRA = []
for k_, (nm_, t_) in enumerate(_progs):
    f_ = os.path.join(d, "x%03d_%s.sn" % (k_, "".join(c if c.isalnum() else "_" for c in nm_))); open(f_, "w", encoding="utf-8").write(t_ if t_.endswith("\n") else t_ + "\n"); EXTRA.append(f_)
N_SAMP = len(SAMP); SAMP = SAMP + EXTRA
big = []
def cap(): resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
def build(arg):
    f, keep = arg
    out = os.path.join(d, os.path.basename(f) + (".k" if keep else ".n") + ".s")
    env = dict(os.environ); env.pop("SIGN_KEEP_ALL", None)
    if keep: env["SIGN_KEEP_ALL"] = "1"
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--strict", "--charset=utf32", "--target=linux", f, "-o", out],
                       capture_output=True, text=True, timeout=300, env=env, preexec_fn=cap if resource else None)
    if "MemoryError" in r.stderr: big.append("%s%s" % (os.path.basename(f), "(全部生かす)" if keep else ""))      # 枝分けが膨らむと 1 本で 5 GB を超え、CI の機械ごと落ちたことがある(v3_085)
    return open(out, "rb").read() if r.returncode == 0 and os.path.exists(out) else ("断り: " + next((l for l in r.stderr.splitlines() if "出せません: " in l), (r.stderr.strip().splitlines() or [""])[-1])[:100]).encode()
jobs = [(f, k) for f in SAMP for k in (False, True)]
with ThreadPoolExecutor(2) as ex: res = list(ex.map(build, jobs))
bad = 0; made = 0
for i, f in enumerate(SAMP):
    a, b = res[2 * i], res[2 * i + 1]; made += not a.startswith("断り".encode())
    if a != b: bad += 1; print("NG  %s: 全部生かすと機械語が変わる" % os.path.basename(f))
print("ok  samples %d 本 + そのほかの入力 %d 本(機械語が出たのは合わせて %d 本)の機械語が、節を全部生かす場合と同じ" % (N_SAMP, len(SAMP) - N_SAMP, made) if not bad else "")
if sum(1 for i in range(N_SAMP, len(SAMP)) if not res[2 * i].startswith("断り".encode())) < 130: print("NG  samples 以外で機械語が出た入力が少なすぎる"); bad += 1
if made < 30: print("NG  機械語が出た samples が少なすぎる: %d 本" % made); bad += 1
if big: print("NG  メモリが 4 GB を超えた: %s" % " ".join(big)); bad += 1
print("\n" + ("全部通った" if not bad else "%d 件 食い違い" % bad)); sys.exit(1 if bad else 0)
