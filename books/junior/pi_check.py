#!/usr/bin/env python3
"""pi_check.py — 中学生向けの本の第 8・11 章の作品を、画面の無い(ヘッドレスの)Raspberry Pi で確かめる(この処理系の道具)。
使い方(Raspberry Pi で、countersign のフォルダから):
    python3 books/junior/pi_check.py            全部の段を順に行う
    python3 books/junior/pi_check.py env        段 1 だけ(ほかに i2c・sensor・led・button・comfort)
つなぎ方は第 8 章の表のとおり: LED は GPIO17 →(330 Ω)→ LED → GND、ボタンは GPIO27 と GND の間、AHT25 は 3.3V・GND・SDA(GPIO2)・SCL(GPIO3)。
窓は開かない。作品の画面は、ゲーム機の「null」の画面(メモリの中だけの画面)に描かせ、決まった画素の色を読んで、文字で知らせる。
本物の装置が無い・つないでいない所は、止まらずに「NG」とわけを出して、次の段へ進む。"""
import importlib.util, io, os, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); os.chdir(ROOT)
import sign_interp as si, sign_console as sc

RESULTS = []
def say(ok, what, why=""):
    RESULTS.append((ok, what))
    print(("OK    " if ok else "NG    ") + what + (f"({why})" if why else ""), flush=True)


def run(sn, seconds, gpio="", i2c="", watch=None):
    """作品 sn を、本物の時計で seconds 秒動かす。watch(con, t) を毎こま呼ぶ。終わったら変数 4 つと画面を返す。"""
    box = {}
    def go():
        disp, timer, _ = sc.setup("null:96x96", False, "", gpio=gpio, i2c=i2c)
        out = io.StringIO(); con = sc.Console(sn, 60, False, out); con.display, con.timer = disp, timer
        t0 = time.time()
        while time.time() - t0 < seconds:
            if not con.frame(): break
            if watch: watch(con, time.time() - t0)
            timer.write(4, 16); time.sleep(0.016)
        box["vars"] = [si.MEMORY.get(0x200000 + 8 * i) for i in range(4)]
        box["pix"] = list(con.display.pix); box["log"] = out.getvalue()
        con.close() if hasattr(con, "close") else None
    si.run_with_big_stack(go)
    if "vars" not in box: raise RuntimeError("作品を動かせませんでした。上の「エラー」の行を見てください")
    return box


def px(box, x, y): return box["pix"][y * 96 + x] & 0xFFFFFF


def step_env():
    print("\n== 1. 環境")
    v = sys.version_info
    say(v >= (3, 12), f"Python {v.major}.{v.minor}", "" if v >= (3, 12) else "3.12 以上が要ります")
    for mod, use in (("gpiozero", "GPIO(LED・ボタン)"), ("smbus2", "I2C(AHT25)")):
        say(importlib.util.find_spec(mod) is not None, f"{mod} が入っている({use})", "" if importlib.util.find_spec(mod) else f"pip install {mod} などで入れます")
    say(os.path.exists("/dev/i2c-1"), "/dev/i2c-1 がある", "" if os.path.exists("/dev/i2c-1") else "sudo raspi-config の Interface Options で I2C を有効にして、入れ直します")


def step_i2c():
    print("\n== 2. I2C のバスで AHT25(アドレス 0x38)を探す")
    import subprocess
    r = subprocess.run([sys.executable, "sign_interp.py", "samples/i2c_scan.sn", "--i2c"], capture_output=True, text=True, timeout=60)
    found = r.stdout.split()
    print("    見つかったアドレス:", " ".join(found) or "(無し)")
    say(any(a.lower() in ("38", "0x38") for a in found), "AHT25(0x38)が応答した", "" if found else (r.stderr.strip().splitlines() or ["応答なし"])[-1][:120])


def step_sensor():
    print("\n== 3. 第 8 章の作品(本物の AHT25 と GPIO)を 3 秒動かす")
    b = run("sign_projects/jr8_sense.sn", 3.0, gpio="", i2c="smbus2")
    t, h = b["vars"][0], b["vars"][1]
    print(f"    画面の温度 {t} ℃・湿度 {h} %(右上の四角は {'赤(LED が点く)' if px(b, 76, 24) == 0xFF4040 else '暗い(LED が消える)'})")
    say(isinstance(t, int) and isinstance(h, int) and 0 < t < 60 and 0 < h <= 100, "温度と湿度が、ありそうな値で読めた", f"温度 {t}・湿度 {h}")
    want = 0xFF4040 if (isinstance(t, int) and t >= 28) else 0x402020
    say(px(b, 76, 24) == want, "右上の四角が、温度 28 ℃ を境に正しい色")


def step_led():
    print("\n== 4. LED(GPIO17): 偽のセンサーで 29.5 ℃ を 3 秒 → 23.4 ℃ を 3 秒。LED を見てください")
    print("    これから 3 秒、LED が点きます…", flush=True)
    a = run("sign_projects/jr8_sense.sn", 3.0, gpio="", i2c="aht25:29.5,61")
    print("    これから 3 秒、LED が消えます…", flush=True)
    b = run("sign_projects/jr8_sense.sn", 3.0, gpio="", i2c="aht25:23.4,61")
    say(a["vars"][0] == 30 and b["vars"][0] == 23, "作品は 30 ℃・23 ℃ と読んだ(LED が点いて消えたかは、目で確かめます)")


def step_button():
    print("\n== 5. ボタン(GPIO27): これから 10 秒のあいだに、ボタンを何回か押してください", flush=True)
    seen = {"press": 0, "prev": False}
    def watch(con, t):
        on = (con.display.pix[92 * 96 + 50] & 0xFFFFFF) == 0xFFCC00          # 押している間、作品は下に黄色い帯を描く
        if on and not seen["prev"]: seen["press"] += 1; print(f"    押した({t:.1f} 秒)", flush=True)
        seen["prev"] = on
    run("sign_projects/jr8_sense.sn", 10.0, gpio="", i2c="aht25:23.4,61", watch=watch)
    say(seen["press"] > 0, f"ボタンを押したのが {seen['press']} 回わかった", "" if seen["press"] else "配線(GPIO27 と GND)を確かめます")


def step_comfort():
    print("\n== 6. 第 11 章の作品(不快指数)を、本物の AHT25 で 3 秒動かす")
    b = run("sign_projects/jr11_comfort.sn", 3.0, gpio="", i2c="smbus2")
    t, h, d = b["vars"][0], b["vars"][1], b["vars"][2]
    print(f"    温度 {t} ℃・湿度 {h} %・不快指数 {d}")
    if all(isinstance(x, int) for x in (t, h, d)):
        want = ((81 * t) + ((h * ((99 * t) - 1430)) // 100) + 4630) // 100
        say(d == want, "不快指数が、本の式(REPL の di)と同じ", f"式では {want}")
    else:
        say(False, "温度・湿度・不快指数が読めた", "センサーを確かめます")


STEPS = {"env": step_env, "i2c": step_i2c, "sensor": step_sensor, "led": step_led, "button": step_button, "comfort": step_comfort}

if __name__ == "__main__":
    names = sys.argv[1:] or list(STEPS)
    for n in names:
        if n not in STEPS: print("知らない段:", n, "(", " ".join(STEPS), ")"); sys.exit(2)
        try: STEPS[n]()
        except Exception as e: say(False, f"段 {n}", f"{type(e).__name__}: {e}")
    ok = sum(1 for r in RESULTS if r[0])
    print(f"\n合わせて OK {ok} 個、NG {len(RESULTS) - ok} 個")
