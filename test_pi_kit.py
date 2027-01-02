#!/usr/bin/env python3
"""実機の確認キット(tools/pi-kit)が作れて、基準(tools/pi-kit/exp)が今の処理系の答えと同じで、--elf で組んだ物が qemu でも同じ答えを出す。
clang か ld.lld が無ければ見送る。qemu が無ければ、走らせる所だけ見送る。"""
import os, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); KIT = os.path.join(HERE, "tools", "pi-kit"); sys.path.insert(0, KIT)
import build
ng = []


def check(name, ok, why=""):
    print(("ok  " if ok else "NG  ") + name + ("" if ok else ": " + why))
    if not ok: ng.append(name)


if not (shutil.which("clang") and shutil.which("ld.lld")): print("見送り: clang と ld.lld が要る"); sys.exit(0)
with tempfile.TemporaryDirectory() as d:
    r = subprocess.run([sys.executable, os.path.join(KIT, "build.py"), d], capture_output=True, text=True)
    check("キットが作れて、基準が今の答えと同じ", r.returncode == 0, (r.stdout + r.stderr)[-600:])
    sh = open(os.path.join(KIT, "run.sh"), encoding="utf-8").read()
    check("run.sh が比べる見本が build.py と同じ", "for b in %s; do" % " ".join(build.CHECK) in sh, "見本の並びが違う")
    check("見本ごとに基準がある", all(os.path.exists(os.path.join(KIT, "exp", n + ".out")) for n in build.CHECK), "exp/ に無い見本がある")
    qemu = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static"); k = os.path.join(d, "sign-pi-kit")
    if not qemu: print("見送り: qemu-aarch64 が無い")
    elif r.returncode == 0:
        for n in build.CHECK:
            if n == "sys_demo": continue                          # ファイルを openat2 で開く。古い qemu はこれを知らない(実機で確かめる)
            i = os.path.join(k, "in", n + ".in"); stdin = open(i, "rb").read() if os.path.exists(i) else b""
            try: p = subprocess.run([qemu, os.path.join(k, "bin", n)], input=stdin, capture_output=True, timeout=300)
            except subprocess.TimeoutExpired: check("qemu: " + n, False, "300 秒で終わらない"); continue
            check("qemu: " + n, p.stdout == open(os.path.join(k, "exp", n + ".out"), "rb").read(), "rc=%d %r %r" % (p.returncode, p.stdout[-200:], p.stderr[-200:]))
        p = subprocess.run([sys.executable, os.path.join(k, "speed.py"), "1", qemu], capture_output=True, text=True, timeout=900)      # 速さの比べの道具が動き、3 通りとも答えが正しい(時間は見ない)
        check("qemu: speed.py", p.returncode == 0 and "答えは全部正しい" in p.stdout, p.stdout[-400:] + p.stderr[-300:])
        p = subprocess.run([sys.executable, os.path.join(k, "speed.py"), "par", "1", qemu], capture_output=True, text=True, timeout=900)
        check("qemu: speed.py par", p.returncode == 0 and "答えは全部正しい" in p.stdout, p.stdout[-400:] + p.stderr[-300:])
        p = subprocess.run([sys.executable, os.path.join(k, "speed.py"), "div", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py div(sdiv・掛け算とずらし・今 の 3 通りとも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout, p.stdout[-400:] + p.stderr[-300:])
        p = subprocess.run([sys.executable, os.path.join(k, "speed.py"), "mul", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py mul(短い掛け算なし・字面も・今 の 3 通りとも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout, p.stdout[-400:] + p.stderr[-300:])
        p = subprocess.run([sys.executable, os.path.join(k, "speed.py"), "sdiv", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py sdiv(割り算の幅。商と答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout and "sdiv w" in p.stdout, p.stdout[-400:] + p.stderr[-300:])
        for f in os.listdir(os.path.join(k, "bin")): os.chmod(os.path.join(k, "bin", f), 0o644)      # 実行の許可が落ちた写しでも走る
        p = subprocess.run(["sh", os.path.join(k, "run.sh"), "call", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py call(早く返る・今 とも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout, p.stdout[-400:] + p.stderr[-300:])
        p = subprocess.run(["sh", os.path.join(k, "run.sh"), "align", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py align(位置をずらした 36 本とも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout and p.stdout.count("ずらし") == 3, p.stdout[-600:] + p.stderr[-300:])
        p = subprocess.run(["sh", os.path.join(k, "run.sh"), "thread", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py thread(48 本とも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout and p.stdout.count("ずらし") == 3, p.stdout[-600:] + p.stderr[-300:])
        p = subprocess.run(["sh", os.path.join(k, "run.sh"), "trace", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py trace(10 本とも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout and p.stdout.count("道を分けない") == 5, p.stdout[-600:] + p.stderr[-300:])
        p = subprocess.run(["sh", os.path.join(k, "run.sh"), "copies", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py copies(20 本とも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout and p.stdout.count("写しを残す") == 10, p.stdout[-600:] + p.stderr[-300:])
        p = subprocess.run(["sh", os.path.join(k, "run.sh"), "loop", "1", qemu], capture_output=True, text=True, timeout=1800)
        check("qemu: speed.py loop(45 本とも答えが正しい)", p.returncode == 0 and "答えは全部正しい" in p.stdout and p.stdout.count("ずらし") == 5, p.stdout[-600:] + p.stderr[-300:])
        for n in ("led_gpio", "morse_led"):                       # 輪を回し続ける見本(ピンの動きは test_asm_real.py)。2026-12-18 に morse_led が何もせず終わっていた
            try: p = subprocess.run([qemu, os.path.join(k, "bin", n)], stdin=subprocess.DEVNULL, capture_output=True, timeout=3); check("qemu: %s が回り続ける" % n, False, "rc=%d で終わった" % p.returncode)
            except subprocess.TimeoutExpired: check("qemu: %s が回り続ける" % n, True)
print("落ちた: " + " ".join(ng) if ng else "全部通った"); sys.exit(1 if ng else 0)
