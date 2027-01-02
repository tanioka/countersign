"""test_blocks_native.py — sign_scratch.html の「見本」の作品を、インタープリタと機械語(エミュレータ)で動かし、毎こまの画面を比べる。
ゲーム機(sign_console.py)の代わりに、init・tick・出来事の関数を呼ぶ行を足す。時計は 1 こまに 16 ミリ秒進める。
装置はソフトの模擬(emu_dev.py)で、実機の代わりではない。比べるのは画面(PNG)と標準出力で、音・通信・ピンの中身は比べない。"""
import sample_path          # 試験の置き場を用意する(最初に取り込む)
import json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault("EMU_LIMIT", "2000000000")
import emu_dev, sign_asm

bad = 0
def check(name, got, want):
    global bad
    ok = got == want
    if not ok: bad += 1
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {str(got)[:400]}\n    期待: {str(want)[:400]}"), flush=True)

# 見本ごとの装置
DEVICES = {"net": ["net=local"], "sense": ["gpio=fake:quiet", "i2c=aht25:31.5,61"], "draw": ["sound"]}
FRAMES = 70

def examples(html):
    """エディタのページから、見本(EXAMPLES)とコード生成(GEN)だけを取り出して node で走らせる。[(番号, 名前, Sign の源)]"""
    gen = re.search(r'<script id="gen">([\s\S]*?)</script>', html).group(1)
    lines = html.split("\n")
    at = lambda head: next(i for i, l in enumerate(lines) if l.startswith(head))
    def func(head):
        i = at(head); return "\n".join(lines[i:lines.index("}", i) + 1])
    js = "\n".join([gen, lines[at("const N = v")], lines[at("const C = v")], func("function ghostSprite()"),
                    *lines[at("function example()"):at("const EXAMPLES") + 1],
                    "console.log(JSON.stringify(EXAMPLES.map(([id, name, make]) => [id, name, GEN.generate(make())])));"])
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "ex.js"); open(p, "w", encoding="utf-8").write(js)
        return json.loads(subprocess.run([shutil.which("node"), p], capture_output=True, text=True, encoding="utf-8", timeout=60, check=True).stdout)

def drive(src):
    """ゲーム機の代わりに呼ぶ行を足す。こまの合計は FRAMES。"""
    has = lambda f: re.search(rf"^{f} :", src, re.M)
    out = ["", "zz_run : n ?", "\tn < 1 : 0", "\tzz_seq3 (4x9200004 # 16) (tick 0) (zz_run (n - 1))", "", "zz_seq3 : a b c ? c", "", "(init 0)"]
    keys = [int(k) for k in re.findall(r"^KEY_\w+ : (\d+)$", src, re.M)] if has("on_key") else []
    alarms = sorted({int(k) for k in re.findall(r"tmid # (\d+)", src)}) if has("on_timer") else []
    for i in range(7):                                     # 初めの 10 こまは出来事なし(測る前・押す前の画面も比べる)
        if i and keys: out.append(f"(on_key {keys[i % len(keys)]})")
        if has("on_click") and i % 3 == 1: out.append(f"(on_click {20 + 8 * i} {70 - 8 * i} 1)")
        out += [f"(on_timer {a})" for a in alarms if i] + [f"(zz_run {FRAMES // 7})"]
    return src + "\n".join(out) + "\n"

def run(src, devs):
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, "option.ms"), "w", encoding="utf-8").write("layer : 1\ncharset : `utf32`\n")      # sign_projects/option.ms と同じ
        p = os.path.join(d, "g.sn"); open(p, "w", encoding="utf-8").write(drive(src))
        moves = ",".join(f"{100 * i}:mm:{10 * i}:{90 - 9 * i}" for i in range(1, 9))
        return emu_dev.compare(p, ["display=png:s_{n}.png:96x96", "timer", "input=" + moves] + devs)

def main():
    ex = examples(open(os.path.join(HERE, "sign_scratch.html"), encoding="utf-8").read())
    check("見本は 10 個(増やしたら、この試験の装置の表も見直す)", len(ex), 10)
    for k, name, src in ex:
        try: want, got = run(src, DEVICES.get(k, []))
        except sign_asm.AsmError as e: check(f"{name}: 機械語に出せる", str(e), "出せた"); continue
        pics = re.findall(r"\[s_\d+\.png:(\w+)\]", want)
        check(f"{name}: 画面 {FRAMES} 枚が一致", got, want)
        if k == "sense":                                  # はじめにも測るので、温度が同じなら画面も同じ。温度を変えて、絵が変わるかを見る
            want2, got2 = run(src, ["gpio=fake:quiet", "i2c=aht25:20,40"])
            check(f"{name}: 別の温度でも {FRAMES} 枚が一致", got2, want2)
            check(f"{name}:   温度で画面が変わる", (len(pics), want != want2), (FRAMES, True)); continue
        check(f"{name}:   画面が {FRAMES} 枚あり、途中で変わる(違う絵 {len(set(pics))} 種類)", (len(pics), len(set(pics)) > 1), (FRAMES, True))

if __name__ == "__main__":      # books/check_version.py も examples を使う
    if not shutil.which("node"): print("(node が無いので飛ばします)")
    else: main()
    print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
