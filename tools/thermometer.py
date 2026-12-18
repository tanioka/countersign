#!/usr/bin/env python3
"""Sign の温度計: 温湿度センサー AHT25 で測り、暑くなったら LED を点け、MQTT で送り、SQLite に記録する(samples/ja/iot_demo.sn)。
  python3 tools/thermometer.py                 Raspberry Pi で、組み立てて動かす(つなぎ方は books/11_raspberry-pi.md の第5章)
  python3 tools/thermometer.py --practice      部品なしで試す(どのパソコンでも。模擬のセンサーをインタープリタで読む)
  python3 tools/thermometer.py --check         足りない物を調べるだけ
  --count=N   測る回数(既定 0 = Ctrl+C で止めるまで)   --every=秒  測る間隔(既定 2)   --limit=温度  LED を点ける温度(既定 28)
  --dir=DIR   組み立てた物と記録(iot.db)を置くフォルダ(既定 ~/sign-thermometer。練習は ~/sign-thermometer-practice)
動いている間に、温度(例 25.5)を打って Enter を押すと、LED を点ける温度が変わる(MQTT の命令で送る)。
プログラムは Sign で書いてあり、Pi の上で AArch64 の機械語に直して走らせる。Python は、組み立てと練習用のブローカー(127.0.0.1 だけ)に使う。"""
import sys
if sys.version_info < (3, 12): sys.exit("Python 3.12 以上が要ります(今は %d.%d)。Raspberry Pi OS なら、新しい版(Trixie 以降)に入っています。" % sys.version_info[:2])
import argparse, glob, os, platform, re, shutil, signal, sqlite3, subprocess, threading, time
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


class Watch:
    """ブローカーに届いた知らせのうち、LED の変化だけを画面に出す"""
    led = None
    def write(self, s):
        m = re.search(r"sign/iot/led = ([01])", s)
        if m and m.group(1) != self.led: self.led = m.group(1); print("  LED: " + ("点灯" if self.led == "1" else "消灯"), flush=True)
    def flush(self): pass


HINTS = [(r"センサーが使えません: -(6|121)\b", "AHT25 が返事をしません。電源を切ってから、線(SDA = 3 番、SCL = 5 番、3.3V = 1 番、GND = 6 番)と差し込みを確かめてください"),
         (r"センサーのエラー: -(6|121)\b", "AHT25 の返事が途切れました。線が抜けかけていないか確かめてください")]
def show(stream):
    for raw in stream:
        line = raw.decode("utf-8", "replace").rstrip("\n"); print(line, flush=True)
        for pat, hint in HINTS:
            if re.search(pat, line): print("  → " + hint, flush=True)


def celsius(s):
    """「25.5」→ 2550。読めなければ None"""
    m = re.fullmatch(r"\s*(-?)(\d{1,3})(?:\.(\d{1,2}))?\s*(?:℃|C|c)?\s*", s)
    return None if not m else int(m.group(1) + "1") * (int(m.group(2)) * 100 + int((m.group(3) or "0").ljust(2, "0")))


def main():
    ap = argparse.ArgumentParser(description="Sign の温度計(AHT25・LED・MQTT・SQLite)", epilog="つなぎ方: books/11_raspberry-pi.md の第5章")
    ap.add_argument("--practice", action="store_true", help="部品なしで試す"); ap.add_argument("--check", action="store_true", help="足りない物を調べるだけ")
    ap.add_argument("--count", type=int, default=0); ap.add_argument("--every", type=float, default=2.0); ap.add_argument("--limit", default="28"); ap.add_argument("--dir")
    a = ap.parse_args(); limit = celsius(a.limit); a.dir = os.path.abspath(a.dir or os.path.expanduser("~/sign-thermometer" + ("-practice" if a.practice else "")))
    if limit is None: ap.error("--limit は 28 や 25.5 のように書きます")
    if a.count < 0 or not 0.2 <= a.every <= 3600: ap.error("--count は 0 以上、--every は 0.2〜3600 秒です")
    bad = [] if a.practice and not a.check else problems()
    for what, how in bad: print("足りない物: %s\n  → %s" % (what, how))
    if a.check or bad:
        if not bad: print("足りない物はありません")
        return 1 if bad else 0
    os.makedirs(a.dir, exist_ok=True); watch = Watch(); broker = iot_broker.Broker(port=0, out=watch)
    src = os.path.join(a.dir, "thermometer.sn"); open(src, "w", encoding="utf-8").write(source(a.count, int(a.every * 1000), limit, broker.port))
    open(os.path.join(a.dir, "option.ms"), "w", encoding="utf-8").write("layer : 1\ncharset : `utf32`\n"); sign = [sys.executable, os.path.join(ROOT, "sign.py")]
    if a.practice: cmd = sign + [src, "--i2c=aht25:23.5,61", "--gpio=fake:quiet", "--db", "--net=local"]
    else:
        print("Sign のプログラムを機械語に直しています…", flush=True); b = os.path.join(a.dir, "build"); t = time.time()
        r = subprocess.run(sign + ["--asm", src, "--target=linux", "--real-dev", "--real-db", "--charset=utf32", "--pi-bundle=" + b], capture_output=True, text=True)
        if r.returncode == 0: r = subprocess.run(["sh", "build.sh"], cwd=b, capture_output=True, text=True)
        if r.returncode: print("組み立てに失敗しました:\n" + (r.stderr or r.stdout)[-1500:]); return 1
        print("できました(%.0f 秒)" % (time.time() - t)); cmd = [os.path.join(b, "prog")]
    print("%s℃ を超えると LED が点きます。温度を打って Enter で変えられます。止めるのは Ctrl+C です。" % ("%.2f" % (limit / 100)), flush=True)
    p = subprocess.Popen(cmd, cwd=a.dir, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True, env={**os.environ, "PYTHONUNBUFFERED": "1", "SIGN_SHOW_LAST": "0"})
    out = threading.Thread(target=show, args=(p.stdout,), daemon=True); out.start()

    def keys():
        for line in sys.stdin:
            v = celsius(line)
            if v is None: print("  温度は 25 や 25.5 のように打ちます")
            else: broker.inject("sign/iot/cmd/threshold", str(v).encode())
    threading.Thread(target=keys, daemon=True).start()
    try: p.wait()
    except KeyboardInterrupt:
        print("\n止めます(LED を消しています…)", flush=True)
        try:
            if watch.led == "1":                                  # しきい値を上げて、次の測定で Sign の側に消させる
                broker.inject("sign/iot/cmd/threshold", b"12000"); end = time.time() + min(a.every, 10) + 3
                while watch.led == "1" and time.time() < end and p.poll() is None: time.sleep(0.05)
        except KeyboardInterrupt: pass
        p.send_signal(signal.SIGTERM)
        try: p.wait(5)
        except subprocess.TimeoutExpired: p.kill(); p.wait()
    out.join(3); f = os.path.join(a.dir, "iot.db")
    try:
        c = sqlite3.connect(f); n, lo, hi = c.execute("select count(*), min(t), max(t) from readings").fetchone(); c.close()
        if n: print("これまでの記録 %d 件、最低 %.2f ℃、最高 %.2f ℃(%s)" % (n, lo / 100, hi / 100, f))
    except sqlite3.Error: pass
    return 0 if p.returncode in (0, -signal.SIGTERM) else 1


if __name__ == "__main__": sys.exit(main())
