#!/usr/bin/env python3
"""Sign の温度計: 温湿度センサー AHT25 で測り、暑くなったら LED を点け、MQTT で送り、SQLite に記録する(samples/ja/iot_demo.sn)。
  python3 tools/thermometer.py                 Raspberry Pi で、組み立てて動かす(つなぎ方は books/11_raspberry-pi.md の第5章)
  python3 tools/thermometer.py --practice      部品なしで試す(どのパソコンでも。模擬のセンサーをインタープリタで読む)
  python3 tools/thermometer.py --check         足りない物を調べるだけ
  --count=N   測る回数(既定 0 = Ctrl+C で止めるまで)   --every=秒  測る間隔(既定 2)   --limit=温度  LED を点ける温度(既定 28)
  --log=FILE  裏で動かし、出す行を FILE に書く(SSH を切っても動き続ける)。止めるのは  python3 tools/thermometer.py --stop
  --dir=DIR   組み立てた物と記録(iot.db)を置くフォルダ(既定 ~/sign-thermometer。練習は ~/sign-thermometer-practice)
動いている間に、温度(例 25.5)を打って Enter を押すと、LED を点ける温度が変わる(MQTT の命令で送る)。
プログラムは Sign で書いてあり、Pi の上で AArch64 の機械語に直して走らせる。Python は、組み立てと練習用のブローカー(127.0.0.1 だけ)に使う。"""
import sys
if sys.version_info < (3, 12): sys.exit("Python 3.12 以上が要ります(今は %d.%d)。Raspberry Pi OS なら、新しい版(Trixie 以降)に入っています。" % sys.version_info[:2])
import argparse, glob, hashlib, os, platform, re, shutil, signal, sqlite3, subprocess, threading, time
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); sys.path.insert(0, ROOT)
import iot_broker
I2C, GPIO = "/dev/i2c-1", "/dev/gpiochip0"


def problems():
    """Pi で動かすのに足りない物 → [(何が, どうする)]"""
    if platform.system() != "Linux" or platform.machine() != "aarch64":
        return [("64 ビットの Raspberry Pi OS ではありません(%s %s)" % (platform.system(), platform.machine()), "部品なしで試すなら --practice を付けます")]
    out = []; need = []
    if not shutil.which("gcc"): need.append("gcc")
    if not any(os.path.exists(p) for p in ["/usr/include/sqlite3.h"] + glob.glob("/usr/include/*/sqlite3.h")): need.append("libsqlite3-dev")
    if need: out.append(("組み立ての道具がありません: " + "・".join(need), "sudo apt install " + " ".join(need)))
    if not os.path.exists(I2C): out.append(("I2C が有効になっていません(%s が無い)" % I2C, "sudo raspi-config → Interface Options → I2C → Yes のあと、sudo reboot"))
    elif not os.access(I2C, os.R_OK | os.W_OK): out.append(("%s を使う権限がありません" % I2C, "sudo usermod -aG i2c $USER のあと、入り直す"))
    if not os.path.exists(GPIO): out.append(("%s がありません" % GPIO, "Raspberry Pi OS を新しくする"))
    elif not os.access(GPIO, os.R_OK | os.W_OK): out.append(("%s を使う権限がありません" % GPIO, "sudo usermod -aG gpio $USER のあと、入り直す"))
    return out


def source(count, every_ms, limit, port):
    """見本 iot_demo.sn の、回数・間隔・最初のしきい値・ポートだけを書き換えた源"""
    t = open(os.path.join(ROOT, "samples", "ja", "iot_demo.sn"), encoding="utf-8").read()
    for pat, new in ((r"(?m)^CYCLES : \d+$", "CYCLES : %d" % count), (r"(?m)^PERIOD : \d+$", "PERIOD : %d" % every_ms), (r"(?m)^PORT : \d+$", "PORT : %d" % port), (r"\(ST # 3000\)", "(ST # %s)" % (limit if limit >= 0 else "(0 - %d)" % -limit)),
                     (r"(?m)^`\.\./", lambda m: "`" + os.path.join(ROOT, "samples") + "/")):
        t, n = re.subn(pat, new, t)
        if not n: sys.exit("見本 iot_demo.sn の形が変わっています: " + pat)
    return t


def say(*a):
    """画面に出す。SSH が切れて端末が無くなっていても止まらない"""
    try: print(*a, flush=True)
    except OSError:                              # 以後の出力は捨てる(残りを終わり際に書こうとして、終了コードが 120 になるのも防ぐ)
        n = os.open(os.devnull, os.O_WRONLY); os.dup2(n, 1); os.dup2(n, 2); os.close(n)


def stopper(sig, frame):                          # SSH が切れた(SIGHUP)・kill(SIGTERM)も、Ctrl+C と同じに片付けて終わる
    raise KeyboardInterrupt


def running(pidfile):
    """裏で動いている温度計の番号か None"""
    try: pid = int(open(pidfile).read()); args = open("/proc/%d/cmdline" % pid, "rb").read() if os.path.isdir("/proc") else b"thermometer"
    except (OSError, ValueError): return None
    return pid if b"thermometer" in args else None


def stop(pidfile):
    pid = running(pidfile)
    if pid is None: say("裏で動いている温度計はありません"); return 1
    os.kill(pid, signal.SIGTERM); end = time.time() + 25
    while running(pidfile) == pid and time.time() < end: time.sleep(0.1)
    ok = running(pidfile) != pid; say("止めました" if ok else "まだ止まりません(番号 %d)" % pid); return 0 if ok else 1


def build(a, src, sign):
    """Pi の上で組み立てる。源と処理系が前と同じなら、前に組んだ物を使う → 実行ファイルか None"""
    b = os.path.join(a.dir, "build"); prog = os.path.join(b, "prog"); mark = os.path.join(b, "made-from"); h = hashlib.sha256()
    for f in [src] + sorted(glob.glob(os.path.join(ROOT, "sign*.py")) + glob.glob(os.path.join(ROOT, "*.sn")) + glob.glob(os.path.join(ROOT, "samples", "*.sn"))): h.update(open(f, "rb").read())
    if os.path.exists(prog) and os.path.exists(mark) and open(mark).read() == h.hexdigest(): return prog
    say("Sign のプログラムを機械語に直しています(Raspberry Pi 4 で 20 秒ほど)…"); t = time.time()
    r = subprocess.run(sign + ["--asm", src, "--target=linux", "--real-dev", "--real-db", "--charset=utf32", "--pi-bundle=" + b], capture_output=True, text=True)
    if r.returncode == 0: r = subprocess.run(["sh", "build.sh"], cwd=b, capture_output=True, text=True)
    if r.returncode: say("組み立てに失敗しました:\n" + (r.stderr or r.stdout)[-1500:]); return None
    open(mark, "w").write(h.hexdigest()); say("できました(%.0f 秒)。設定が同じなら、次からは組み立てません" % (time.time() - t)); return prog


class Watch:
    """ブローカーに届いた知らせのうち、LED の変化だけを画面に出す"""
    led = None
    def write(self, s):
        m = re.search(r"sign/iot/led = ([01])", s)
        if m and m.group(1) != self.led: self.led = m.group(1); say("  LED: " + ("点灯" if self.led == "1" else "消灯"))
    def flush(self): pass


HINTS = [(r"センサーが使えません: -(6|121)\b", "AHT25 が返事をしません。電源を切ってから、線(SDA = 3 番、SCL = 5 番、3.3V = 1 番、GND = 6 番)と差し込みを確かめてください"),
         (r"センサーのエラー: -(6|121)\b", "AHT25 の返事が途切れました。線が抜けかけていないか確かめてください")]
def show(stream):
    for raw in stream:
        line = raw.decode("utf-8", "replace").rstrip("\n"); say(line)
        for pat, hint in HINTS:
            if re.search(pat, line): say("  → " + hint)


def celsius(s):
    """「25.5」→ 2550。読めなければ None"""
    m = re.fullmatch(r"\s*(-?)(\d{1,3})(?:\.(\d{1,2}))?\s*(?:℃|C|c)?\s*", s)
    return None if not m else int(m.group(1) + "1") * (int(m.group(2)) * 100 + int((m.group(3) or "0").ljust(2, "0")))


def main():
    ap = argparse.ArgumentParser(description="Sign の温度計(AHT25・LED・MQTT・SQLite)", epilog="つなぎ方: books/11_raspberry-pi.md の第5章")
    ap.add_argument("--practice", action="store_true", help="部品なしで試す"); ap.add_argument("--check", action="store_true", help="足りない物を調べるだけ")
    ap.add_argument("--count", type=int, default=0); ap.add_argument("--every", type=float, default=2.0); ap.add_argument("--limit", default="28"); ap.add_argument("--dir"); ap.add_argument("--log", help="裏で動かし、出す行をこのファイルに書く"); ap.add_argument("--stop", action="store_true", help="裏で動いている温度計を止める")
    a = ap.parse_args(); limit = celsius(a.limit); a.dir = os.path.abspath(a.dir or os.path.expanduser("~/sign-thermometer" + ("-practice" if a.practice else "")))
    pidfile = os.path.join(a.dir, "running")
    if a.stop: return stop(pidfile)
    if limit is None: ap.error("--limit は 28 や 25.5 のように書きます")
    if a.count < 0 or not 0.2 <= a.every <= 3600: ap.error("--count は 0 以上、--every は 0.2〜3600 秒です")
    bad = [] if a.practice and not a.check else problems()
    for what, how in bad: print("足りない物: %s\n  → %s" % (what, how))
    if a.check or bad:
        if not bad: print("足りない物はありません")
        return 1 if bad else 0
    if running(pidfile): say("温度計はもう動いています(番号 %d)。止めるのは --stop です" % running(pidfile)); return 1
    os.makedirs(a.dir, exist_ok=True); watch = Watch()
    try: broker = iot_broker.Broker(port=18830 + a.practice, out=watch)      # いつも同じポートなら、組み立て直さずに済む
    except OSError: broker = iot_broker.Broker(port=0, out=watch)
    src = os.path.join(a.dir, "thermometer.sn"); open(src, "w", encoding="utf-8").write(source(a.count, int(a.every * 1000), limit, broker.port))
    open(os.path.join(a.dir, "option.ms"), "w", encoding="utf-8").write("layer : 1\ncharset : `utf32`\n"); sign = [sys.executable, os.path.join(ROOT, "sign.py")]
    if a.practice: cmd = sign + [src, "--i2c=aht25:23.5,61", "--gpio=fake:quiet", "--db", "--net=local"]
    else:
        prog = build(a, src, sign)
        if not prog: return 1
        cmd = [prog]
    if a.log:                                                                 # 裏へ: 自分をもう一度、端末から切り離して起こす
        broker.srv.close(); log = os.path.abspath(a.log)
        args = [x for x in sys.argv[1:] if x != "--log" and not x.startswith("--log=")]
        if "--log" in sys.argv[1:]: args.remove(a.log)
        with open(log, "ab") as f: q = subprocess.Popen([sys.executable, os.path.abspath(__file__)] + args + ["--dir=" + a.dir], stdin=subprocess.DEVNULL, stdout=f, stderr=f, start_new_session=True)
        time.sleep(1.5)
        if q.poll() is not None: say("裏で動かせませんでした。%s を見てください" % log); return 1
        say("裏で動かしました。SSH を切っても動き続けます。\n  様子を見る: tail -f %s\n  止める:     python3 tools/thermometer.py --stop%s" % (log, " --dir=" + a.dir if "--dir" in " ".join(args) else " --practice" if a.practice else "")); return 0
    for sg in ("SIGHUP", "SIGTERM"):
        if hasattr(signal, sg) and signal.getsignal(getattr(signal, sg)) != signal.SIG_IGN: signal.signal(getattr(signal, sg), stopper)
    open(pidfile, "w").write(str(os.getpid()))
    try: return run(a, cmd, broker, watch, limit)
    finally:
        try: os.remove(pidfile)
        except OSError: pass


def run(a, cmd, broker, watch, limit):
    say("%s℃ を超えると LED が点きます。温度を打って Enter で変えられます。止めるのは Ctrl+C です。" % ("%.2f" % (limit / 100)))
    p = subprocess.Popen(cmd, cwd=a.dir, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True, env={**os.environ, "PYTHONUNBUFFERED": "1", "SIGN_SHOW_LAST": "0"})
    out = threading.Thread(target=show, args=(p.stdout,), daemon=True); out.start()

    def keys():
        try:
            for line in sys.stdin:
                v = celsius(line)
                if v is None: say("  温度は 25 や 25.5 のように打ちます")
                else: broker.inject("sign/iot/cmd/threshold", str(v).encode())
        except (OSError, ValueError): pass                        # 端末が無くなった
    threading.Thread(target=keys, daemon=True).start()
    try: p.wait()
    except KeyboardInterrupt:
        say("\n止めます(LED を消しています…)")
        try:
            if watch.led == "1":                                  # しきい値を上げて、Sign の側に消させる(命令が届けばすぐ決め直す)
                broker.inject("sign/iot/cmd/threshold", b"12000"); end = time.time() + 5
                while watch.led == "1" and time.time() < end and p.poll() is None: time.sleep(0.05)
        except KeyboardInterrupt: pass
        p.send_signal(signal.SIGTERM)
        try: p.wait(5)
        except subprocess.TimeoutExpired: p.kill(); p.wait()
    out.join(3); f = os.path.join(a.dir, "iot.db")
    try:
        c = sqlite3.connect(f); n, lo, hi = c.execute("select count(*), min(t), max(t) from readings").fetchone(); c.close()
        if n: say("これまでの記録 %d 件、最低 %.2f ℃、最高 %.2f ℃(%s)" % (n, lo / 100, hi / 100, f))
    except sqlite3.Error: pass
    return 0 if p.returncode in (0, -signal.SIGTERM) else 1


if __name__ == "__main__": sys.exit(main())
