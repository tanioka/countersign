#!/usr/bin/env python3
"""デモ「Sign の温度計」(tools/thermometer.py)の試験。部品なしの練習を通しに走らせ、Pi 用の源が組めることと、足りない物の案内を見る。実機では走らせない。"""
import os, signal, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "tools"))
import thermometer as T
bad = 0
def check(name, got, want):
    global bad
    ok = got == want; bad += not ok; print(("ok  " if ok else "NG  ") + name + ("" if ok else "\n    得た: %r\n    期待: %r" % (got, want)))


check("温度の読み", [T.celsius(x) for x in ("28", "25.5", "25.05", "-3.2", "-0.5", " 30℃ ", "abc", "", "1.234")], [2800, 2550, 2505, -320, -50, 3000, None, None, None])
d = tempfile.mkdtemp(); cmd = [sys.executable, os.path.join(HERE, "tools", "thermometer.py"), "--practice", "--dir=" + d]
p = subprocess.Popen(cmd + ["--count=5", "--every=2"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
lines = []
for l in p.stdout:
    lines.append(l.rstrip("\n"))
    if l.startswith("T=") and sum(x.startswith("T=") for x in lines) == 1: p.stdin.write("20\nだめ\n"); p.stdin.flush()
check("練習: 5 回測る、途中で温度を変えると LED が点く、記録が残る",
      (p.wait(), sum(x == "T=23.50 C RH=61.00 %" for x in lines), [x for x in lines if "LED: " in x], "しきい値を変えた(×100): 2000" in lines, any("のように打ちます" in x for x in lines), any(x.startswith("これまでの記録 5 件、最低 23.50 ℃") for x in lines)),
      (0, 5, ["  LED: 消灯", "  LED: 点灯"], True, True, True))
p = subprocess.Popen(cmd + ["--every=1", "--limit=20"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); lines = []
for l in p.stdout:
    lines.append(l.rstrip("\n"))
    if "LED: 点灯" in l: p.send_signal(signal.SIGINT)
check("Ctrl+C で止めると、LED を消してから終わる", (p.wait(), [x for x in lines if "LED: " in x], any("Traceback" in x for x in lines)), (0, ["  LED: 点灯", "  LED: 消灯"], False))

import pty
pid, fd = pty.fork()                              # 2026-12-19 に実機で SSH が切れ、道具だけが落ちて LED を消す手順を通らなかった
if pid == 0: os.execv(cmd[0], cmd + ["--every=60", "--limit=20"])
buf = b""
while "点灯".encode() not in buf: buf += os.read(fd, 4096)
os.close(fd); t0 = time.time(); _, st = os.waitpid(pid, 0)
check("端末が切れても(SIGHUP)、間隔が長くても、片付けて 10 秒以内に終わる", (os.waitstatus_to_exitcode(st), time.time() - t0 < 10, os.path.exists(os.path.join(d, "running"))), (0, True, False))
if os.path.exists("/dev/full"):                   # 書けなくなった端末でも、終わり際の書き残しで終了コード 120 にならない(CI で、時機しだいで出た)
    r = subprocess.run([sys.executable, "-c", "import sys; sys.path.insert(0, %r); import thermometer as T; T.say('a'); T.say('b')" % os.path.join(HERE, "tools")], stdout=open("/dev/full", "w"), stderr=subprocess.PIPE, text=True)
    check("書けない端末でも、ふつうに終わる", (r.returncode, r.stderr), (0, ""))
log = os.path.join(d, "t.log"); run = lambda *x: subprocess.run(cmd + list(x), capture_output=True, text=True)
a = run("--every=60", "--limit=20", "--log=" + log); t0 = time.time()
while time.time() - t0 < 30 and not (os.path.exists(log) and "点灯" in open(log, encoding="utf-8").read()): time.sleep(0.1)
b, c, e = run(), run("--stop"), run("--stop"); text = open(log, encoding="utf-8").read()
check("裏で動かす・二重に動かさない・止める・LED を消して終わる", (a.returncode, b.returncode, "もう動いています" in b.stdout, c.stdout, e.returncode, text.index("LED: 点灯") < text.index("LED: 消灯"), "Traceback" in text), (0, 1, True, "止めました\n", 1, True, False))

src = os.path.join(d, "pi.sn"); open(src, "w", encoding="utf-8").write(T.source(0, 2000, -50, 1883))
r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", src, "--target=linux", "--real-dev", "--real-db", "--charset=utf32", "--pi-bundle=" + os.path.join(d, "b")], capture_output=True, text=True)
check("Pi 用: 回数なし・0 ℃ より低い境でも組める", (r.returncode, sorted(os.listdir(os.path.join(d, "b")))), (0, ["build.sh", "prog.s", "sign_db.c"]))
asm = open(os.path.join(d, "b", "prog.s"), encoding="utf-8").read().split("\n"); calls = []; cur = None
LOOP = ("step", "step2", "step3", "next", "next2", "wait", "wait2", "wait3", "wait4")
for l in asm:
    if l.endswith(":") and not l.startswith((".", "\t", " ")): cur = l[:-1]
    w = l.split("//")[0].split()
    if cur in LOOP and len(w) == 2 and w[0] == "bl" and w[1] in LOOP: calls.append((cur, w[1]))
check("Pi 用: 測る輪は積みを増やさない(戻りのある呼びは next から wait だけ)", sorted(set(calls)), [("next", "wait")])      # 道を分ける段(--trace)が、同じ呼びを 2 か所に書くことがある

sys_, mach, which, exists, access = T.platform.system, T.platform.machine, T.shutil.which, T.os.path.exists, T.os.access
def lack(have, ok=True):
    T.platform.system = lambda: "Linux"; T.platform.machine = lambda: "aarch64"; T.shutil.which = lambda x: x if x in have else None; T.os.path.exists = lambda x: x in have; T.os.access = lambda x, m: ok
    try: return [how for _, how in T.problems()]
    finally: T.platform.system, T.platform.machine, T.shutil.which, T.os.path.exists, T.os.access = sys_, mach, which, exists, access
ALL = {"gcc", "/usr/include/sqlite3.h", T.I2C, T.GPIO}
check("案内: 全部そろっていれば何も言わない", lack(ALL), [])
check("案内: 組み立ての道具", lack({T.I2C, T.GPIO})[0], "sudo apt install gcc libsqlite3-dev")
check("案内: I2C が無効・権限なし", ("raspi-config" in lack(ALL - {T.I2C})[0], [("i2c" in x, "gpio" in x) for x in lack(ALL, False)]), (True, [(True, False), (False, True)]))
print("全部通った" if not bad else "落ちた: %d 件" % bad); sys.exit(1 if bad else 0)
